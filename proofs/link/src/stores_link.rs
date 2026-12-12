//! # L2-stores. The cells change only at the stores of the IR
//!
//! Track P, "The IR stores of the homes as built" (`docs/plan/core-ir.md`
//! 6), part 5 of the plan. `held_link.rs` proves the W0301 certificate for
//! the slot traces of a mirror: runs in which the cell of a root that a
//! load reads changes only at a node that binds a variable with that home,
//! or at a node that can change the storage of the root (`cell_next`). Up
//! to now the glue took that as a premise of the runs of the IR.
//!
//! This file states the runs of the IR with their stores (IR traces): the
//! glue gives the list of the stores of the IR at the nodes of the mirror
//! (`weft_sema::factgen::stores::ir_stores`, `ir_stores::IrStore`). In an
//! IR trace the cell of a root that a load reads changes only at a store
//! of the list into that root, or at a node that runs other code that can
//! change the root (`spec_touches`, as the B1 step of a call). A store
//! through the reference in a variable of the mirror can write each root
//! of the groups of the variable, as a `Write` of B1 through it. At a store,
//! a binding of a variable with that home puts the value of the variable
//! into the cell.
//!
//! * `thm_ir_trace_slot_trace`: if the verified check
//!   `ir_stores::stores_ok` accepts the list (`spec_stores_ok`), each IR
//!   trace is a slot trace. So the claim "each store of the IR into the
//!   storage of a root is a binding of a variable with that home, or a node
//!   that changes the root" is no premise now: the check decides it for
//!   the roots that a load reads. No load reads the cell of another root.
//! * `thm_glue_w0301_stores`: `thm_glue_w0301_homes` for the IR traces.
//! * `ex_stores_ok_not_vacuous`: a vacuity guard. The list of the guard of
//!   `held_link` passes the check, and an IR trace of one state meets the
//!   hypotheses. With no store at the binding, or with a store that can
//!   write each root or a store through a reference to the root, at a node
//!   that does not change the root, the check fails.
//!
//! What stays glue: the list is complete (each write of the IR into the
//! storage of a root at a node is a store of the list; the corpus test
//! `ir_stores` compares it with the bindings of the facts and with α), and
//! at a store the value of the binding is the value that the IR writes
//! (the instructions of the mirror against the IR, L2-glue).

use vstd::prelude::*;
use vstd::pervasive::arbitrary;
use crate::ir_embed::{EmbedBody, EmbedInstr, EmbedNode, spec_binds, spec_embed_ok, spec_bound_ok, spec_accepts};
use crate::ir_held::{spec_held_ok, spec_home_is, spec_touches, spec_homes_of};
use crate::ir_stores::{
    IrStore, StoreRoot, spec_load_root, spec_load_at, spec_hits, spec_store_at, spec_binds_home, spec_explains, spec_stores_ok,
    stores_ok,
};
use crate::ir_refine::{FactGraph, Refinement, spec_refines, spec_ir_rest, spec_covered, spec_mapped, spec_f_error};
use crate::model::{DState, SState, ub, step, dangling};
use crate::multi::sel;
use crate::soundness::inv;
use crate::embed_link::{embed, embed_instr, embed_ms0};
use crate::held_link::{
    Cells, cell_holds, same_cell, load_key, read_cell, stores, cell_next, slot_step, is_slot_trace, slot_start,
    thm_glue_w0301_homes, ex_node, ex_groups,
};

verus! {

/// The cell of `x` after node `n` of an IR trace: at a store of the list
/// into `x`, a binding of a variable with the home `x` puts its value into
/// the cell; with no store into `x` and no change of the storage of `x`,
/// the cell keeps its value.
pub open spec fn ir_cell_next(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    st: Seq<IrStore>,
    n: int,
    s2: DState,
    c: Cells,
    c2: Cells,
    x: usize,
) -> bool {
    &&& spec_store_at(b, st, n, x) ==> forall|v: usize|
        #[trigger] spec_binds(b.nodes@[n].instr, v) && spec_home_is(homes, v, x) ==> cell_holds(c2, x, s2.vars, v)
    &&& !spec_store_at(b, st, n, x) && !spec_touches(b, n, x) ==> same_cell(c, c2, x)
}

/// One step of an IR trace at node `n`: a load reads the cell of its root;
/// each other node is a B1 step. Then the cells of the roots that a load
/// reads change as the stores of the IR say (`ir_cell_next`).
pub open spec fn ir_step(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    st: Seq<IrStore>,
    n: int,
    s: DState,
    c: Cells,
    s2: DState,
    c2: Cells,
) -> bool {
    &&& match b.nodes@[n].instr {
        EmbedInstr::Load { dst, src, .. } => !dangling(s, src as nat) && s2 == read_cell(s, dst, c, load_key(b, src)),
        _ => step(s, embed_instr(b.nodes@[n].instr, n), s2),
    }
    &&& forall|x: usize| spec_load_root(b, x) ==> #[trigger] ir_cell_next(b, homes, st, n, s2, c, c2, x)
}

/// A run of the mirror with the stores `st` of the IR: node `path[k]` runs
/// in state `trace[k]` with the cells `cells[k]`.
pub open spec fn is_ir_trace(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    st: Seq<IrStore>,
    path: Seq<nat>,
    trace: Seq<DState>,
    cells: Seq<Cells>,
) -> bool {
    &&& 1 <= trace.len()
    &&& path.len() == trace.len()
    &&& cells.len() == trace.len()
    &&& path[0] == 0
    &&& forall|k: int| 0 <= k < path.len() ==> #[trigger] path[k] < b.nodes@.len()
    &&& forall|k: int|
        0 <= k < trace.len() - 1 ==> ir_step(b, homes, st, path[k] as int, #[trigger] trace[k], cells[k], trace[k + 1], cells[k + 1])
            && embed(b)[path[k] as int].succs.contains(path[k + 1])
}

/// The cells of one step: if the check accepts the stores, `ir_cell_next`
/// at a root that a load reads gives `cell_next`.
pub proof fn lemma_cell_next(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    st: Seq<IrStore>,
    n: int,
    s2: DState,
    c: Cells,
    c2: Cells,
    x: usize,
)
    requires
        spec_stores_ok(b, homes, st),
        0 <= n < b.nodes@.len(),
        spec_load_root(b, x),
        ir_cell_next(b, homes, st, n, s2, c, c2, x),
    ensures
        cell_next(b, homes, n, s2, c, c2, x),
{
    assert forall|v: usize| #[trigger] spec_binds(b.nodes@[n].instr, v) && spec_home_is(homes, v, x) implies cell_holds(
        c2,
        x,
        s2.vars,
        v,
    ) by {
        assert(spec_binds_home(b, homes, n, x));
        assert(spec_store_at(b, st, n, x));
    }
    if !spec_touches(b, n, x) && !stores(b, homes, n, x) {
        if spec_store_at(b, st, n, x) {
            let i = choose|i: int| 0 <= i < st.len() && st[i].node == n && #[trigger] spec_hits(b, st[i], x);
            assert(spec_explains(b, homes, st[i].node as int, x));
            if spec_binds_home(b, homes, n, x) {
                let v = choose|v: usize| #[trigger] spec_binds(b.nodes@[n].instr, v) && spec_home_is(homes, v, x);
                assert(stores(b, homes, n, x));
            }
        }
        assert(same_cell(c, c2, x));
    }
}

/// **The IR traces are slot traces.** If the verified check
/// `ir_stores::stores_ok` accepts the stores of the IR (`spec_stores_ok`),
/// each IR trace of the mirror is a slot trace (`held_link`): the cell of a
/// root that a load reads changes only at a binding of a variable with that
/// home or at a node that can change the root.
pub proof fn thm_ir_trace_slot_trace(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    st: Seq<IrStore>,
    path: Seq<nat>,
    trace: Seq<DState>,
    cells: Seq<Cells>,
)
    requires
        spec_stores_ok(b, homes, st),
        is_ir_trace(b, homes, st, path, trace, cells),
    ensures
        is_slot_trace(b, homes, path, trace, cells),
{
    assert forall|k: int| 0 <= k < trace.len() - 1 implies slot_step(
        b,
        homes,
        path[k] as int,
        #[trigger] trace[k],
        cells[k],
        trace[k + 1],
        cells[k + 1],
    ) && embed(b)[path[k] as int].succs.contains(path[k + 1]) by {
        let n = path[k] as int;
        assert(ir_step(b, homes, st, n, trace[k], cells[k], trace[k + 1], cells[k + 1]));
        assert(path[k] < b.nodes@.len());
        assert forall|x: usize| spec_load_root(b, x) implies #[trigger] cell_next(
            b,
            homes,
            n,
            trace[k + 1],
            cells[k],
            cells[k + 1],
            x,
        ) by {
            assert(ir_cell_next(b, homes, st, n, trace[k + 1], cells[k], cells[k + 1], x));
            lemma_cell_next(b, homes, st, n, trace[k + 1], cells[k], cells[k + 1], x);
        }
    }
}

/// **The W0301 certificate with the stores of the IR.**
/// `thm_glue_w0301_homes` for the IR traces: if the mirror passes
/// `embed_errors`, `accepts`, `refines`, `held_ok` and `stores_ok`, its
/// homes come from `mirror_homes`, and the component passes `ir_rest`,
/// then the facts of the checker have no W0301 error at a node of the body
/// or at a node in no body, and no IR trace of the mirror has UB.
pub proof fn thm_glue_w0301_stores(
    f: FactGraph,
    b: EmbedBody,
    r: Refinement,
    cover: Seq<bool>,
    unb: spec_fn(int, int) -> bool,
    pairs: Seq<(usize, Option<usize>)>,
    homes: Seq<Option<usize>>,
    st: Seq<IrStore>,
    ss0: SState,
    path: Seq<nat>,
    trace: Seq<DState>,
    cells: Seq<Cells>,
)
    requires
        spec_refines(f, b, r),
        spec_ir_rest(f, cover),
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        spec_accepts(b),
        spec_homes_of(b, pairs, homes),
        spec_held_ok(b, homes),
        spec_stores_ok(b, homes, st),
        inv(trace[0], ss0),
        sel(ss0, embed_ms0(b)),
        is_ir_trace(b, homes, st, path, trace, cells),
        slot_start(b, homes, trace[0], cells[0]),
    ensures
        forall|v: usize, n: int| spec_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_f_error(f, v, n),
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
{
    thm_ir_trace_slot_trace(b, homes, st, path, trace, cells);
    thm_glue_w0301_homes(f, b, r, cover, unb, pairs, homes, ss0, path, trace, cells);
}

/// Vacuity guard. The mirror of the guard of `held_link`: `o` is root `0`,
/// node 1 binds variable 0 (a version of `o`, home 0), node 2 binds `p =
/// &o`, node 3 loads through `p`. The stores of the IR: node 1 into `o`,
/// and node 2 into root 7, which no load reads. The check accepts them,
/// and an IR trace of one state meets the hypotheses of
/// `thm_ir_trace_slot_trace`. With no store at node 1, or with one more
/// store at node 2 that can write each root (node 2 binds no variable with
/// the home 0 and does not change root 0), or through the reference in
/// `p`, whose group has the root 0, the check fails.
pub fn ex_stores_ok_not_vacuous() {
    let mut nodes: Vec<EmbedNode> = Vec::new();
    nodes.push(ex_node(EmbedInstr::Nop, Some(1)));
    nodes.push(ex_node(EmbedInstr::Borrow { dst: 0, x: 5 }, Some(2)));
    nodes.push(ex_node(EmbedInstr::Borrow { dst: 1, x: 0 }, Some(3)));
    nodes.push(ex_node(EmbedInstr::Load { dst: 2, src: 1, held: 0 }, None));
    let b = EmbedBody { nodes, groups: ex_groups(3), params: Vec::new(), nl: 0, live: Vec::new(), clos: Vec::new() };
    let mut homes: Vec<Option<usize>> = Vec::new();
    homes.push(Some(0));
    homes.push(None);
    homes.push(None);
    let mut good: Vec<IrStore> = Vec::new();
    good.push(IrStore { node: 1, to: StoreRoot::Root(0) });
    good.push(IrStore { node: 2, to: StoreRoot::Root(7) });
    let ok = stores_ok(&b, homes.as_slice(), good.as_slice());
    proof {
        let h = homes@;
        let g = good@;
        assert(spec_load_at(b, 3, 0));
        assert(spec_load_root(b, 0));
        assert forall|x: usize| spec_load_root(b, x) implies x == 0 by {
            let n = choose|n: int| 0 <= n < b.nodes@.len() && #[trigger] spec_load_at(b, n, x);
            assert(n == 3);
        }
        assert(spec_binds(b.nodes@[1].instr, 0usize) && spec_home_is(h, 0, 0));
        assert(spec_binds_home(b, h, 1, 0));
        assert(spec_hits(b, g[0], 0));
        assert forall|i: int, x: usize|
            0 <= i < g.len() && spec_load_root(b, x) && #[trigger] spec_hits(b, g[i], x) implies spec_explains(
                b,
                h,
                g[i].node as int,
                x,
            ) by {
            assert(x == 0);
            if i == 1 {
                assert(!spec_hits(b, g[1], 0));
            }
        }
        assert forall|n: int, x: usize|
            0 <= n < b.nodes@.len() && spec_load_root(b, x) && #[trigger] spec_binds_home(b, h, n, x) implies spec_store_at(
                b,
                g,
                n,
                x,
            ) by {
            assert(x == 0);
            let v = choose|v: usize| #[trigger] spec_binds(b.nodes@[n].instr, v) && spec_home_is(h, v, x);
            assert(v == 0);
            assert(n == 1);
            assert(g[0].node == 1 && spec_hits(b, g[0], 0));
        }
        assert(spec_stores_ok(b, h, g));
        assert(ok);
        let s0: DState = arbitrary();
        let c0: Cells = Map::empty();
        assert(is_ir_trace(b, h, g, seq![0nat], seq![s0], seq![c0]));
        thm_ir_trace_slot_trace(b, h, g, seq![0nat], seq![s0], seq![c0]);
    }
    // No store at the binding of node 1.
    let none: Vec<IrStore> = Vec::new();
    let miss = stores_ok(&b, homes.as_slice(), none.as_slice());
    proof {
        let h = homes@;
        assert(spec_load_at(b, 3, 0));
        assert(spec_binds(b.nodes@[1].instr, 0usize) && spec_home_is(h, 0, 0));
        assert(spec_binds_home(b, h, 1, 0));
        assert(!spec_store_at(b, none@, 1, 0));
        assert(!miss);
    }
    // A store at node 2 that can write each root.
    let mut wide: Vec<IrStore> = Vec::new();
    wide.push(IrStore { node: 1, to: StoreRoot::Root(0) });
    wide.push(IrStore { node: 2, to: StoreRoot::Any });
    let bad = stores_ok(&b, homes.as_slice(), wide.as_slice());
    proof {
        let h = homes@;
        let w = wide@;
        assert(spec_load_at(b, 3, 0));
        assert(spec_load_root(b, 0));
        assert(spec_hits(b, w[1], 0));
        assert(crate::ir_embed::spec_eff_args(b.nodes@[2].instr, b.clos@).len() == 0);
        assert(!spec_touches(b, 2, 0));
        if spec_binds_home(b, h, 2, 0) {
            let v = choose|v: usize| #[trigger] spec_binds(b.nodes@[2].instr, v) && spec_home_is(h, v, 0);
            assert(v == 1);
        }
        assert(!spec_explains(b, h, w[1].node as int, 0));
        assert(!bad);
    }
    // A store at node 2 through the reference in `p` (variable 1): it hits
    // root 0, the root of the group of `p`.
    let mut via: Vec<IrStore> = Vec::new();
    via.push(IrStore { node: 1, to: StoreRoot::Root(0) });
    via.push(IrStore { node: 2, to: StoreRoot::Via(1) });
    let bad_via = stores_ok(&b, homes.as_slice(), via.as_slice());
    proof {
        let h = homes@;
        let w = via@;
        assert(spec_load_at(b, 3, 0));
        assert(spec_load_root(b, 0));
        assert(b.groups@[1]@[0].root == 0);
        assert(crate::ir_held::spec_root_at(b, 1, 0));
        assert(spec_hits(b, w[1], 0));
        assert(crate::ir_embed::spec_eff_args(b.nodes@[2].instr, b.clos@).len() == 0);
        assert(!spec_touches(b, 2, 0));
        if spec_binds_home(b, h, 2, 0) {
            let v = choose|v: usize| #[trigger] spec_binds(b.nodes@[2].instr, v) && spec_home_is(h, v, 0);
            assert(v == 1);
        }
        assert(!spec_explains(b, h, w[1].node as int, 0));
        assert(!bad_via);
    }
}

} // verus!
