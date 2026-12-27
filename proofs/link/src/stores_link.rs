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
//! into the cell. A call can change the storage behind a mutable argument
//! (`v.push(x)`), and the IR has no store of the new value. At a node right
//! after such calls (`spec_after_call`), a binding of a variable with that
//! home names the value that the call left in the cell.
//!
//! * `thm_ir_trace_slot_trace`: if the verified check
//!   `ir_stores::stores_ok` accepts the list (`spec_stores_ok`), each IR
//!   trace is a slot trace. So the claim "each store of the IR into the
//!   storage of a root is a binding of a variable with that home, or a node
//!   that changes the root" is no premise now: the check decides it for
//!   the roots that a load reads. No load reads the cell of another root.
//! * `thm_glue_w0301_stores`: `thm_glue_w0301_homes` for the IR traces.
//! * `ex_after_call_not_vacuous`: a vacuity guard for the bindings right
//!   after a call. A binding of the version of `o` after a call with a
//!   mutable reference to `o` passes the check with no store. With a node
//!   that is not a call (a `Nop`, or a `Write` through the reference)
//!   before the binding, it fails.
//! * `ex_stores_ok_not_vacuous`: a vacuity guard. The list of the guard of
//!   `held_link` passes the check, and an IR trace of one state meets the
//!   hypotheses. With no store at the binding, or with a store that can
//!   write each root or a store through a reference to the root, at a node
//!   that does not change the root, the check fails.
//!
//! * `thm_fact_trace_ir_trace`: the glue chooses the variable of the mirror
//!   of a store through a reference (`StoreRoot::Via`). A fact trace is an
//!   IR trace in which a store through a reference changes only the cells
//!   of the roots that the facts change at its node (`mutates_at` at a node
//!   of the facts that the map of the body gives that node), not the roots
//!   of the groups of the variable. If the verified check
//!   `ir_stores::via_ok` accepts the list (`spec_via_ok`), each fact trace
//!   is an IR trace. So the choice of the variable is no premise now: a
//!   wrong choice can not hide a change that the facts state.
//! * `thm_glue_w0301_via`: `thm_glue_w0301_stores` for the fact traces.
//! * `ex_via_ok_not_vacuous`: a vacuity guard. A store through `p` at the
//!   node where the facts change root 0 passes the check, and a fact trace
//!   of one state meets the hypotheses. When the facts change root 9 there,
//!   which no group of `p` has, the check fails.
//!
//! What stays glue: the list is complete (each write of the IR into the
//! storage of a root at a node is a store of the list; the corpus test
//! `ir_stores` compares it with the bindings of the facts and with α), and
//! at a store the value of the binding is the value that the IR writes
//! (the instructions of the mirror against the IR, L2-glue). Right after a
//! call that changes the storage of a root, a binding of a variable with
//! that home holds the value that the call left in the cell: the glue
//! gives a choice of a copy of the old value and of each reference
//! argument that the value can hold (`factgen::embed::call_stores`).

use vstd::prelude::*;
use vstd::pervasive::arbitrary;
use crate::ir_embed::{EmbedBody, EmbedInstr, EmbedNode, spec_binds, spec_embed_ok, spec_bound_ok, spec_accepts};
use crate::ir_held::{spec_held_ok, spec_home_is, spec_touches, spec_homes_of};
use crate::ir_stores::{
    IrStore, StoreRoot, spec_load_root, spec_load_at, spec_hits, spec_store_at, spec_binds_home, spec_explains, spec_stores_ok,
    spec_after_call, spec_call_touches, stores_ok, spec_facts_change, spec_change_row, spec_is_via, spec_via_ok, via_ok,
};
use crate::copies::{FactRows, RowPlace};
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
/// into `x`, or right after calls that can change the storage of `x`
/// (`spec_after_call`), a binding of a variable with the home `x` puts its
/// value into the cell; with no store into `x` and no change of the storage
/// of `x`, the cell keeps its value.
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
    &&& spec_store_at(b, st, n, x) || spec_after_call(b, n, x) ==> forall|v: usize|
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
        assert(spec_store_at(b, st, n, x) || spec_after_call(b, n, x));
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

/// The nodes of the guard `ex_after_call_not_vacuous` with node 3 `mid`:
/// `o` is root `0`, node 1 binds variable 0 (home 0), node 2 binds `p =
/// &o`, node 3 is `mid`, node 4 binds variable 0 again (a copy of itself),
/// and node 5 loads through `p`.
fn ex_after_call_nodes(mid: EmbedInstr) -> (r: Vec<EmbedNode>)
    ensures
        r@.len() == 6,
        r@[0].instr == EmbedInstr::Nop,
        r@[1].instr == (EmbedInstr::Borrow { dst: 0, x: 5 }),
        r@[2].instr == (EmbedInstr::Borrow { dst: 1, x: 0 }),
        r@[3].instr == mid,
        r@[4].instr == (EmbedInstr::Copy { dst: 0, src: 0 }),
        r@[5].instr == (EmbedInstr::Load { dst: 2, src: 1, held: 0 }),
        forall|n: int| 0 <= n < 5 ==> #[trigger] r@[n].succs@ == seq![(n + 1) as usize],
        r@[5].succs@.len() == 0,
{
    let mut nodes: Vec<EmbedNode> = Vec::new();
    nodes.push(ex_node(EmbedInstr::Nop, Some(1)));
    nodes.push(ex_node(EmbedInstr::Borrow { dst: 0, x: 5 }, Some(2)));
    nodes.push(ex_node(EmbedInstr::Borrow { dst: 1, x: 0 }, Some(3)));
    nodes.push(ex_node(mid, Some(4)));
    nodes.push(ex_node(EmbedInstr::Copy { dst: 0, src: 0 }, Some(5)));
    nodes.push(ex_node(EmbedInstr::Load { dst: 2, src: 1, held: 0 }, None));
    nodes
}

/// Vacuity guard for the bindings right after a call (`spec_after_call`).
/// In the mirror of `ex_after_call_nodes`, node 3 is a call with the mutable
/// argument `p`, so it can change the storage of `o`. Node 4 binds the
/// version of `o` with no store of the IR: the check accepts it, because
/// node 4 comes right after the call. With a `Nop` at node 3, or with a
/// `Write` through `p` (it changes `o`, but it is no call), the check
/// fails.
pub fn ex_after_call_not_vacuous() {
    let mut homes: Vec<Option<usize>> = Vec::new();
    homes.push(Some(0));
    homes.push(None);
    homes.push(None);
    let mut st: Vec<IrStore> = Vec::new();
    st.push(IrStore { node: 1, to: StoreRoot::Root(0) });
    let mut args: Vec<(usize, bool)> = Vec::new();
    args.push((1, true));
    let call = EmbedInstr::Call { args };
    let b = EmbedBody {
        nodes: ex_after_call_nodes(call),
        groups: ex_groups(3),
        params: Vec::new(),
        nl: 0,
        live: Vec::new(),
        clos: Vec::new(),
        wide: Vec::new(),
    };
    let ok = stores_ok(&b, homes.as_slice(), st.as_slice());
    proof {
        let h = homes@;
        let g = st@;
        assert(spec_load_at(b, 5, 0));
        assert(spec_load_root(b, 0));
        assert(crate::ir_embed::spec_eff_args(b.nodes@[3].instr, b.clos@)[0] == (1usize, true));
        assert(b.groups@[1]@[0].root == 0);
        assert(crate::ir_held::spec_root_at(b, 1, 0));
        let a = crate::ir_embed::spec_eff_args(b.nodes@[3].instr, b.clos@);
        assert(a.len() == 1 && a[0].1 && a[0].0 == 1);
        assert(crate::ir_held::spec_root_at(b, a[0].0, 0));
        assert(crate::ir_held::spec_mut_root(b, a, 0));
        assert(crate::ir_held::spec_touches(b, 3, 0));
        assert(spec_call_touches(b, 3, 0));
        assert forall|p: int, j: int|
            0 <= p < b.nodes@.len() && 0 <= j < b.nodes@[p].succs@.len() && #[trigger] b.nodes@[p].succs@[j] == 4
                implies spec_call_touches(b, p, 0) by {
            assert(b.nodes@[p].succs@ == seq![(p + 1) as usize]);
            assert(p == 3);
        }
        assert(spec_after_call(b, 4, 0));
        assert forall|i: int, x: usize|
            0 <= i < g.len() && spec_load_root(b, x) && #[trigger] spec_hits(b, g[i], x) implies spec_explains(
                b,
                h,
                g[i].node as int,
                x,
            ) by {
            assert(i == 0 && x == 0);
            assert(spec_binds(b.nodes@[1].instr, 0usize) && spec_home_is(h, 0, 0));
            assert(spec_binds_home(b, h, 1, 0));
        }
        assert forall|n: int, x: usize|
            0 <= n < b.nodes@.len() && spec_load_root(b, x) && #[trigger] spec_binds_home(b, h, n, x) implies spec_store_at(
                b,
                g,
                n,
                x,
            ) || spec_after_call(b, n, x) by {
            let v = choose|v: usize| #[trigger] spec_binds(b.nodes@[n].instr, v) && spec_home_is(h, v, x);
            assert(v == 0 && x == 0);
            assert(n == 1 || n == 4);
            if n == 1 {
                assert(g[0].node == 1 && spec_hits(b, g[0], 0));
            }
        }
        assert(spec_stores_ok(b, h, g));
        assert(ok);
    }
    // A `Nop` before the binding at node 4.
    let nop = EmbedBody {
        nodes: ex_after_call_nodes(EmbedInstr::Nop),
        groups: ex_groups(3),
        params: Vec::new(),
        nl: 0,
        live: Vec::new(),
        clos: Vec::new(),
        wide: Vec::new(),
    };
    let miss = stores_ok(&nop, homes.as_slice(), st.as_slice());
    proof {
        let h = homes@;
        assert(spec_load_at(nop, 5, 0));
        assert(spec_load_root(nop, 0));
        assert(spec_binds(nop.nodes@[4].instr, 0usize) && spec_home_is(h, 0, 0));
        assert(spec_binds_home(nop, h, 4, 0));
        assert(!spec_store_at(nop, st@, 4, 0));
        assert(crate::ir_embed::spec_eff_args(nop.nodes@[3].instr, nop.clos@).len() == 0);
        assert(!spec_call_touches(nop, 3, 0));
        assert(nop.nodes@[3].succs@[0] == 4);
        assert(!spec_after_call(nop, 4, 0));
        assert(!spec_stores_ok(nop, h, st@));
        assert(!miss);
    }
    // A `Write` through `p` before the binding at node 4.
    let write = EmbedBody {
        nodes: ex_after_call_nodes(EmbedInstr::Write { src: 1 }),
        groups: ex_groups(3),
        params: Vec::new(),
        nl: 0,
        live: Vec::new(),
        clos: Vec::new(),
        wide: Vec::new(),
    };
    let bad = stores_ok(&write, homes.as_slice(), st.as_slice());
    proof {
        let h = homes@;
        assert(write.nodes@[5].instr == EmbedInstr::Load { dst: 2, src: 1, held: 0 });
        assert(write.groups@[1]@.len() == 1 && write.groups@[1]@[0].root == 0);
        assert(spec_load_at(write, 5, 0));
        assert(spec_load_root(write, 0));
        assert(spec_binds(write.nodes@[4].instr, 0usize) && spec_home_is(h, 0, 0));
        assert(spec_binds_home(write, h, 4, 0));
        assert(!spec_store_at(write, st@, 4, 0));
        assert(!spec_call_touches(write, 3, 0));
        assert(write.nodes@[3].succs@[0] == 4);
        assert(!spec_after_call(write, 4, 0));
        assert(!spec_stores_ok(write, h, st@));
        assert(!bad);
    }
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
    let b = EmbedBody { nodes, groups: ex_groups(3), params: Vec::new(), nl: 0, live: Vec::new(), clos: Vec::new(), wide: Vec::new() };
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
        assert(b.nodes@[0].succs@[0] == 1);
        assert(!spec_call_touches(b, 0, 0));
        assert(!spec_after_call(b, 1, 0));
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

// ---------------------------------------------------------------------------
// The variables of the stores through a reference (`ir_stores::via_ok`)
// ---------------------------------------------------------------------------

/// Store `s` can write the storage of `x` as the facts say. A store through
/// a variable of the mirror writes a root that the facts change at its node
/// (`spec_facts_change`). Each other store is as `spec_hits` says.
pub open spec fn fact_hits(b: EmbedBody, rows: FactRows, map: Refinement, s: IrStore, x: usize) -> bool {
    match s.to {
        StoreRoot::Via(_) => spec_facts_change(rows, map, s.node as int, x),
        _ => spec_hits(b, s, x),
    }
}

/// A store of the list is at node `n` and can write the storage of `x` as
/// the facts say.
pub open spec fn fact_store_at(
    b: EmbedBody,
    rows: FactRows,
    map: Refinement,
    st: Seq<IrStore>,
    n: int,
    x: usize,
) -> bool {
    exists|i: int| 0 <= i < st.len() && st[i].node == n && #[trigger] fact_hits(b, rows, map, st[i], x)
}

/// The cell of `x` after node `n` of a fact trace. At a store of the list
/// into `x`, or right after calls that can change the storage of `x`, a
/// binding of a variable with the home `x` puts its value into the cell, as
/// in `ir_cell_next`. The cell keeps its value when no store can write it
/// as the facts say (`fact_store_at`) and the node does not change the
/// storage of `x`.
pub open spec fn fact_cell_next(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    rows: FactRows,
    map: Refinement,
    st: Seq<IrStore>,
    n: int,
    s2: DState,
    c: Cells,
    c2: Cells,
    x: usize,
) -> bool {
    &&& spec_after_call(b, n, x) || spec_store_at(b, st, n, x) ==> forall|v: usize|
        #[trigger] spec_binds(b.nodes@[n].instr, v) && spec_home_is(homes, v, x) ==> cell_holds(c2, x, s2.vars, v)
    &&& !fact_store_at(b, rows, map, st, n, x) && !spec_touches(b, n, x) ==> same_cell(c, c2, x)
}

/// One step of a fact trace at node `n`: as `ir_step`, with `fact_cell_next`.
pub open spec fn fact_step(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    rows: FactRows,
    map: Refinement,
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
    &&& forall|x: usize| spec_load_root(b, x) ==> #[trigger] fact_cell_next(b, homes, rows, map, st, n, s2, c, c2, x)
}

/// A run of the mirror with the stores `st` of the IR, in which a store
/// through a reference changes only the roots that the facts change at its
/// node.
pub open spec fn is_fact_trace(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    rows: FactRows,
    map: Refinement,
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
        0 <= k < trace.len() - 1 ==> fact_step(b, homes, rows, map, st, path[k] as int, #[trigger] trace[k], cells[k], trace[k + 1], cells[k + 1])
            && embed(b)[path[k] as int].succs.contains(path[k + 1])
}

/// With `spec_via_ok`, a store that can write `x` as the facts say can
/// write `x` as the list says.
pub proof fn lemma_fact_store_at(
    b: EmbedBody,
    rows: FactRows,
    map: Refinement,
    st: Seq<IrStore>,
    n: int,
    x: usize,
)
    requires
        spec_via_ok(b, rows, map, st),
        fact_store_at(b, rows, map, st, n, x),
    ensures
        spec_store_at(b, st, n, x),
{
    let i = choose|i: int| 0 <= i < st.len() && st[i].node == n && #[trigger] fact_hits(b, rows, map, st[i], x);
    match st[i].to {
        StoreRoot::Via(_) => {
            assert(spec_is_via(st[i]));
            assert(spec_facts_change(rows, map, st[i].node as int, x));
            assert(spec_hits(b, st[i], x));
        },
        _ => {
            assert(spec_hits(b, st[i], x));
        },
    }
}

/// **The fact traces are IR traces.** If the verified check
/// `ir_stores::via_ok` accepts the list (`spec_via_ok`), each fact trace of
/// the mirror is an IR trace: the variable that the glue chose for a store
/// through a reference has each root that the facts change at the node.
pub proof fn thm_fact_trace_ir_trace(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    rows: FactRows,
    map: Refinement,
    st: Seq<IrStore>,
    path: Seq<nat>,
    trace: Seq<DState>,
    cells: Seq<Cells>,
)
    requires
        spec_via_ok(b, rows, map, st),
        is_fact_trace(b, homes, rows, map, st, path, trace, cells),
    ensures
        is_ir_trace(b, homes, st, path, trace, cells),
{
    assert forall|k: int| 0 <= k < trace.len() - 1 implies ir_step(
        b,
        homes,
        st,
        path[k] as int,
        #[trigger] trace[k],
        cells[k],
        trace[k + 1],
        cells[k + 1],
    ) && embed(b)[path[k] as int].succs.contains(path[k + 1]) by {
        let n = path[k] as int;
        assert(fact_step(b, homes, rows, map, st, n, trace[k], cells[k], trace[k + 1], cells[k + 1]));
        assert forall|x: usize| spec_load_root(b, x) implies #[trigger] ir_cell_next(
            b,
            homes,
            st,
            n,
            trace[k + 1],
            cells[k],
            cells[k + 1],
            x,
        ) by {
            assert(fact_cell_next(b, homes, rows, map, st, n, trace[k + 1], cells[k], cells[k + 1], x));
            if fact_store_at(b, rows, map, st, n, x) {
                lemma_fact_store_at(b, rows, map, st, n, x);
            }
        }
    }
}

/// **The W0301 certificate with the facts of the stores through a
/// reference.** `thm_glue_w0301_stores` for the fact traces: with the
/// checks of `thm_glue_w0301_stores` and `via_ok`, the facts of the checker
/// have no W0301 error at a node of the body or at a node in no body, and
/// no fact trace of the mirror has UB.
pub proof fn thm_glue_w0301_via(
    f: FactGraph,
    b: EmbedBody,
    r: Refinement,
    cover: Seq<bool>,
    unb: spec_fn(int, int) -> bool,
    pairs: Seq<(usize, Option<usize>)>,
    homes: Seq<Option<usize>>,
    rows: FactRows,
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
        spec_via_ok(b, rows, r, st),
        inv(trace[0], ss0),
        sel(ss0, embed_ms0(b)),
        is_fact_trace(b, homes, rows, r, st, path, trace, cells),
        slot_start(b, homes, trace[0], cells[0]),
    ensures
        forall|v: usize, n: int| spec_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_f_error(f, v, n),
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
{
    thm_fact_trace_ir_trace(b, homes, rows, r, st, path, trace, cells);
    thm_glue_w0301_stores(f, b, r, cover, unb, pairs, homes, st, ss0, path, trace, cells);
}

/// The rows of the guard `ex_via_ok_not_vacuous`: one place, of the root
/// `root` (of ten roots), and the fact `mutates_at(0, 0)`.
fn ex_mut_rows(root: usize) -> (r: FactRows)
    ensures
        r.places@.len() == 1,
        r.places@[0].root == root,
        r.mutates_at@ == seq![(0usize, 0usize)],
{
    let mut places: Vec<RowPlace> = Vec::new();
    places.push(RowPlace { root, parent: None, steps: Vec::new(), wildcard: false, one_place: false });
    let mut mutates_at: Vec<(usize, usize)> = Vec::new();
    mutates_at.push((0, 0));
    let r = FactRows {
        nodes: 1,
        vars: 0,
        roots: 10,
        tasks: 0,
        caps: 0,
        places,
        linear: Vec::new(),
        has_on_abort: Vec::new(),
        once: Vec::new(),
        immovable: Vec::new(),
        cfg_edge: Vec::new(),
        points_into: Vec::new(),
        mutates_at,
        performs_at: Vec::new(),
        performs_once_at: Vec::new(),
        footprint: Vec::new(),
        rebound_at: Vec::new(),
        uses: Vec::new(),
        moved_at: Vec::new(),
        scope_end: Vec::new(),
        overwrites: Vec::new(),
        unset_at: Vec::new(),
        empty_at: Vec::new(),
        unwound_at: Vec::new(),
        owner: Vec::new(),
        moved_part: Vec::new(),
        rest_linear: Vec::new(),
        renews_at: Vec::new(),
        releases_at: Vec::new(),
        spared_at: Vec::new(),
        resumes_at: Vec::new(),
        spawned_at: Vec::new(),
        captures: Vec::new(),
        lends_mut: Vec::new(),
        writes_via: Vec::new(),
        call_arg: Vec::new(),
        may_abort: Vec::new(),
        multi_at: Vec::new(),
        clause_multi: Vec::new(),
        body_multi: Vec::new(),
    };
    proof {
        assert(r.mutates_at@ =~= seq![(0usize, 0usize)]);
    }
    r
}

/// Vacuity guard. The mirror of `ex_stores_ok_not_vacuous` (`p = &o` at
/// node 2, a load through `p` at node 3; the group of `p` has the root 0),
/// with a store through `p` at node 2. Node 0 of the facts is node 2 of the
/// mirror. When the facts change a place of root 0 there, the check accepts
/// the store, and a fact trace of one state meets the hypotheses of
/// `thm_fact_trace_ir_trace`. When the facts change a place of root 9 there,
/// the check fails: no group of `p` has the root 9.
pub fn ex_via_ok_not_vacuous() {
    let mut nodes: Vec<EmbedNode> = Vec::new();
    nodes.push(ex_node(EmbedInstr::Nop, Some(1)));
    nodes.push(ex_node(EmbedInstr::Borrow { dst: 0, x: 5 }, Some(2)));
    nodes.push(ex_node(EmbedInstr::Borrow { dst: 1, x: 0 }, Some(3)));
    nodes.push(ex_node(EmbedInstr::Load { dst: 2, src: 1, held: 0 }, None));
    let b = EmbedBody { nodes, groups: ex_groups(3), params: Vec::new(), nl: 0, live: Vec::new(), clos: Vec::new(), wide: Vec::new() };
    let mut node_of: Vec<Option<usize>> = Vec::new();
    node_of.push(Some(2));
    let map = Refinement { node_of, var_of: Vec::new(), inert: Vec::new() };
    let mut st: Vec<IrStore> = Vec::new();
    st.push(IrStore { node: 2, to: StoreRoot::Via(1) });
    let rows = ex_mut_rows(0);
    let ok = via_ok(&b, &rows, &map, st.as_slice());
    proof {
        let g = st@;
        assert(map.node_of@[0] == Some(2usize));
        assert forall|i: int, x: usize|
            0 <= i < g.len() && spec_is_via(g[i]) && #[trigger] spec_facts_change(rows, map, g[i].node as int, x)
                implies spec_hits(b, g[i], x) by {
            let k = choose|k: int| 0 <= k < rows.mutates_at@.len() && #[trigger] spec_change_row(rows, map, k, g[i].node as int, x);
            assert(k == 0);
            assert(x == 0);
            assert(b.groups@[1]@[0].root == 0);
            assert(crate::ir_held::spec_root_at(b, 1, 0));
        }
        assert(spec_via_ok(b, rows, map, g));
        assert(ok);
        let s0: DState = arbitrary();
        let c0: Cells = Map::empty();
        let h = seq![Some(0usize), None, None];
        assert(is_fact_trace(b, h, rows, map, g, seq![0nat], seq![s0], seq![c0]));
        thm_fact_trace_ir_trace(b, h, rows, map, g, seq![0nat], seq![s0], seq![c0]);
    }
    // The facts change a place of root 9 at node 2 of the mirror.
    let far = ex_mut_rows(9);
    let bad = via_ok(&b, &far, &map, st.as_slice());
    proof {
        let g = st@;
        assert(spec_change_row(far, map, 0, 2, 9));
        assert(spec_facts_change(far, map, g[0].node as int, 9));
        assert(spec_is_via(g[0]));
        assert(!crate::ir_held::spec_root_at(b, 1, 9));
        assert(!spec_hits(b, g[0], 9));
        assert(!bad);
    }
}

} // verus!
