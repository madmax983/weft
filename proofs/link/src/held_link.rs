//! # L2-held. The held reference of each load is the value of its slot
//!
//! Track P, "Held references as built" (`docs/plan/core-ir.md` 6). A load
//! of the mirror (`Load { dst, src, held }`) copies `held` into `dst`: the
//! heap of the borrowing model holds no references, so the glue selects a
//! variable that stands for the reference in the slot. The checker runs the
//! verified check `ir_held::held_ok` on each mirror. This file proves what
//! the check gives.
//!
//! The runs of this file have cells (`Cells`): the storage of each root
//! holds one reference (the value of a variable with references is one
//! reference with a set of groups, as in B1m). A load reads the cell of the
//! root of `src` (`load_key`), not `held`. A binding of a variable with a
//! home stores its value into the cell of the home. A node that can change
//! the storage of a root (`spec_touches`) can put any value into its cell.
//! Each other cell of a root that a load reads keeps its value. The runs
//! say nothing about the cell of a root that no load reads (no load reads
//! it). At the start, the cell of the home of
//! each parameter with a home holds the value of the parameter
//! (`slot_start`).
//!
//! * `thm_held_slot_trace`: if `spec_held_ok` holds, each such run (a slot
//!   trace) is a run of the B1 CFG of the mirror (`is_cfg_trace`). So the
//!   load reads the value of `held`.
//! * `thm_glue_w0301_held`: `thm_glue_w0301` for the slot traces. If a
//!   mirror passes `embed_errors`, `accepts`, `refines` and `held_ok`, and
//!   the component passes `ir_rest`, then the facts of the checker have no
//!   W0301 error in the body or at a node in no body, and no slot trace of
//!   the mirror has UB. The theorem does not assume that `held` is the
//!   value in the slot.
//! * `thm_homes_faithful`: the homes of the verified
//!   `ir_held::mirror_homes` (`spec_homes_of`) are the homes of the
//!   variables of the facts: a mirror variable has the home `x` exactly
//!   when its variables of the facts have the home `x`.
//! * `thm_glue_w0301_homes`: `thm_glue_w0301_held` with these homes.
//! * `ex_held_ok_not_vacuous`: a vacuity guard. A load of `o` through
//!   `p = &o` passes the check; with a second store into `o` between the
//!   borrow and the load, it does not. A slot trace of one state meets the
//!   hypotheses of `thm_held_slot_trace`. `mirror_homes` gives the homes of
//!   the guard from its pairs.
//!
//! What stays glue: the mirror variable of each variable of the facts.
//! The homes of the mirror variables are verified (`mirror_homes`,
//! `thm_homes_faithful`), and `homes_link.rs` checks the home of each
//! variable of the facts against the owner rows of the facts
//! (`ir_held::homes_owned`, `thm_homes_owned`). That the cells of the
//! IR change as a slot trace says is no premise now: `stores_link.rs`
//! proves it from the stores of the IR and the verified check
//! `ir_stores::stores_ok` (`thm_ir_trace_slot_trace`).

use vstd::prelude::*;
use vstd::pervasive::arbitrary;
use crate::dataflow::{spec_in_lfp, spec_closed, spec_edge};
use crate::ir_embed::{
    EmbedBody, EmbedInstr, EmbedNode, EmbedGroup, spec_binds, spec_succ_view, spec_accepts, spec_embed_ok,
    spec_bound_ok,
};
use crate::ir_stores::{spec_load_root, spec_load_at};
use crate::ir_held::{
    spec_held_ok, spec_load_held, spec_home_is, spec_touches, spec_param_home, spec_stores_other, spec_held_gen,
    spec_held_kill, spec_one_root, spec_homes_of, spec_named, spec_fresh_root, spec_pairs_agree,
};
use crate::ir_refine::{FactGraph, Refinement, spec_refines, spec_ir_rest, spec_covered, spec_mapped, spec_f_error};
use crate::model::{DState, SState, Ptr, Var, Ret, ub, step, dangling, call_step, call_result, callee_effect, consume, drop_local};
use crate::cfg::is_cfg_trace;
use crate::soundness::inv;
use crate::multi::sel;
use crate::embed_link::{embed, embed_instr, embed_succs, embed_ms0, hid};
use crate::refine_link::thm_glue_w0301;

verus! {

/// The cell of each root: the reference that its storage holds.
pub type Cells = Map<usize, Ptr>;

/// The cell of `x` holds the value of variable `v` (or both have none).
pub open spec fn cell_holds(c: Cells, x: usize, vars: Map<Var, Ptr>, v: usize) -> bool {
    &&& c.contains_key(x) == vars.contains_key(v as nat)
    &&& vars.contains_key(v as nat) ==> c[x] == vars[v as nat]
}

/// The cell of `x` is the same in `c` and `c2`.
pub open spec fn same_cell(c: Cells, c2: Cells, x: usize) -> bool {
    &&& c2.contains_key(x) == c.contains_key(x)
    &&& c.contains_key(x) ==> c2[x] == c[x]
}

/// The root whose cell a load through `src` reads: the root of the first
/// group of `src`.
pub open spec fn load_key(b: EmbedBody, src: usize) -> usize {
    b.groups@[src as int]@[0].root
}

/// The state after a load into `dst` of the cell of `x`.
pub open spec fn read_cell(s: DState, dst: usize, c: Cells, x: usize) -> DState {
    DState {
        vars: if c.contains_key(x) {
            s.vars.insert(dst as nat, c[x])
        } else {
            s.vars.remove(dst as nat)
        },
        ..s
    }
}

/// Node `n` binds a variable with the home `x`.
pub open spec fn stores(b: EmbedBody, homes: Seq<Option<usize>>, n: int, x: usize) -> bool {
    exists|v: usize| #[trigger] spec_binds(b.nodes@[n].instr, v) && spec_home_is(homes, v, x)
}

/// The cell of `x` after node `n`: the value of a variable with the home
/// `x` that the node binds; any value if the node can change the storage
/// of `x`; else the value before.
pub open spec fn cell_next(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    n: int,
    s2: DState,
    c: Cells,
    c2: Cells,
    x: usize,
) -> bool {
    &&& forall|v: usize| #[trigger] spec_binds(b.nodes@[n].instr, v) && spec_home_is(homes, v, x) ==> cell_holds(c2, x, s2.vars, v)
    &&& !spec_touches(b, n, x) && !stores(b, homes, n, x) ==> same_cell(c, c2, x)
}

/// One step of a slot trace at node `n`: a load reads the cell of its
/// root; each other node is a B1 step. Then the cells of the roots that a
/// load reads change (`cell_next`). No load reads the cell of another
/// root, so the step says nothing about it.
pub open spec fn slot_step(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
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
    &&& forall|x: usize| spec_load_root(b, x) ==> #[trigger] cell_next(b, homes, n, s2, c, c2, x)
}

/// A run of the mirror in which a load reads the cell of its root: node
/// `path[k]` runs in state `trace[k]` with the cells `cells[k]`.
pub open spec fn is_slot_trace(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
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
        0 <= k < trace.len() - 1 ==> slot_step(b, homes, path[k] as int, #[trigger] trace[k], cells[k], trace[k + 1], cells[k + 1])
            && embed(b)[path[k] as int].succs.contains(path[k + 1])
}

/// At the start, the cell of the home of each parameter with a home holds
/// the value of the parameter.
pub open spec fn slot_start(b: EmbedBody, homes: Seq<Option<usize>>, s: DState, c: Cells) -> bool {
    forall|t: usize, x: usize| #[trigger] spec_param_home(b, homes, t, x) ==> cell_holds(c, x, s.vars, t)
}

/// A step of the fixpoint: a successor of a `gen` node, or of a node in the
/// fixpoint that does not `kill`, is in the fixpoint.
pub proof fn lemma_lfp_edge(succ: Seq<Seq<usize>>, gen: Seq<bool>, kill: Seq<bool>, p: int, q: int)
    requires
        spec_edge(succ, p, q),
        p < gen.len(),
        p < kill.len(),
        gen[p] || (!kill[p] && spec_in_lfp(succ, gen, kill, p)),
    ensures
        spec_in_lfp(succ, gen, kill, q),
{
    assert forall|s: Set<int>| #[trigger] spec_closed(succ, gen, kill, s) implies s.contains(q) by {
        if !gen[p] {
            assert(s.contains(p));
        }
    }
}

/// A call step keeps the reference variables, but for the result.
pub proof fn lemma_call_vars(s: DState, ps: Seq<(Ptr, bool)>, ret: Option<Ret>, s2: DState, v: Var)
    requires
        call_step(s, ps, ret, s2),
        ret is None || ret->0.dst != v,
    ensures
        s2.vars.contains_key(v) == s.vars.contains_key(v),
        s.vars.contains_key(v) ==> s2.vars[v] == s.vars[v],
{
    let (h2, n2) = choose|h2: crate::model::Heap, n2: nat| #[trigger] callee_effect(s, ps, h2, n2) && call_result(s, ps, ret, h2, n2, s2);
    match ret {
        None => {},
        Some(r) => {
            let (anc, down, route) = choose|anc: nat, down: crate::model::Route, route: crate::model::Route|
                #![trigger crate::model::anchored(s.heap, anc, down, ps[r.arg as int].0.addr, r.up), crate::model::resolve(h2, anc, route)]
                {
                    let res = crate::model::resolve(h2, anc, route);
                    &&& crate::model::anchored(s.heap, anc, down, ps[r.arg as int].0.addr, r.up)
                    &&& crate::model::labels(route) == crate::model::labels(down) + r.path
                    &&& res is Some
                    &&& h2.contains_key(res->0)
                    &&& s2 == DState { heap: h2, vars: s.vars.insert(r.dst, crate::model::ptr_to(h2, res->0)), next_stamp: n2, ..s }
                };
        },
    }
}

/// A B1 step of a node of the mirror that does not bind the variable `v`
/// of the mirror keeps its value. (A call with a result binds its hidden
/// variable, which is not a variable of the mirror.)
pub proof fn lemma_step_keeps(i: EmbedInstr, n: int, s: DState, s2: DState, v: usize)
    requires
        0 <= n,
        step(s, embed_instr(i, n), s2),
        !spec_binds(i, v),
    ensures
        s2.vars.contains_key(v as nat) == s.vars.contains_key(v as nat),
        s.vars.contains_key(v as nat) ==> s2.vars[v as nat] == s.vars[v as nat],
{
    match i {
        EmbedInstr::Call { args } => {
            lemma_call_vars(s, crate::model::arg_ptrs(s, crate::embed_link::embed_args(args@)), None, s2, v as nat);
        },
        EmbedInstr::Nop => {
            lemma_call_vars(s, crate::model::arg_ptrs(s, Seq::empty()), None, s2, v as nat);
        },
        EmbedInstr::CallRet { args, arg, up, path } => {
            assert(hid(n) != v as nat);
            lemma_call_vars(
                s,
                crate::model::arg_ptrs(s, crate::embed_link::embed_args(args@)),
                Some(Ret { dst: hid(n), arg: arg as nat, path: crate::embed_link::embed_path(path@), up: up as nat }),
                s2,
                v as nat,
            );
        },
        EmbedInstr::Ret { dst, call } => {
            assert(dst != v);
        },
        EmbedInstr::Free { x } => {
            let sm = choose|sm: DState|
                #[trigger] call_step(s, crate::model::free_ptrs(s, x as nat), None, sm) && s2 == drop_local(sm, x as nat);
            lemma_call_vars(s, crate::model::free_ptrs(s, x as nat), None, sm, v as nat);
        },
        EmbedInstr::Invoke { clo, args } => {
            let ps = crate::model::invoke_ptrs(s, clo as nat, crate::embed_link::embed_args(args@));
            lemma_call_vars(consume(s, clo as nat, false), ps, None, s2, v as nat);
        },
        EmbedInstr::InvokeRet { clo, arg, up, path } => {
            assert(hid(n) != v as nat);
            let ps = crate::model::invoke_ptrs(s, clo as nat, Seq::empty());
            lemma_call_vars(
                consume(s, clo as nat, false),
                ps,
                Some(Ret { dst: hid(n), arg: arg as nat, path: crate::embed_link::embed_path(path@), up: up as nat }),
                s2,
                v as nat,
            );
        },
        EmbedInstr::CallClo { args, clos } => {
            let ps = crate::model::hcall_ptrs(s, crate::embed_link::embed_args(args@), crate::embed_link::embed_cs(clos@));
            lemma_call_vars(s, ps, None, s2, v as nat);
        },
        EmbedInstr::Alloc { x } => {
            let (a, o) = choose|a: nat, o: crate::model::Obj| #[trigger] crate::model::fresh_obj(s, a, o) && s2 == DState {
                heap: s.heap.insert(a, o),
                locals: s.locals.insert(x as nat, a),
                next_stamp: s.next_stamp + 1,
                ..s
            };
        },
        EmbedInstr::Child { dst, src, label } => {
            let idx = choose|idx: nat| {
                let res = #[trigger] crate::model::kid_at(s.heap, s.vars[src as nat].addr, (label as nat, idx));
                res is Some && s2 == DState { vars: s.vars.insert(dst as nat, crate::model::ptr_to(s.heap, res->0)), ..s }
            };
        },
        EmbedInstr::BorrowPath { dst, x, path } => {
            let r = choose|r: crate::model::Route| {
                let res = #[trigger] crate::model::resolve(s.heap, s.locals[x as nat], r);
                crate::model::labels(r) == crate::embed_link::embed_path(path@) && res is Some && s2 == DState {
                    vars: s.vars.insert(dst as nat, crate::model::ptr_to(s.heap, res->0)),
                    ..s
                }
            };
        },
        _ => {},
    }
}

/// The cell invariant of one load: at step `k` of a slot trace, if the
/// node `path[k]` is not in the fixpoint of the load analysis of `held` in
/// the cell of `x` (and `k` is not the start, or `held` is a parameter with
/// the home `x`), then the cell of `x` holds the value of `held`.
pub proof fn lemma_cell_inv(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    path: Seq<nat>,
    trace: Seq<DState>,
    cells: Seq<Cells>,
    x: usize,
    held: usize,
    k: int,
)
    requires
        is_slot_trace(b, homes, path, trace, cells),
        slot_start(b, homes, trace[0], cells[0]),
        spec_home_is(homes, held, x),
        spec_load_root(b, x),
        0 <= k < trace.len(),
        !spec_in_lfp(spec_succ_view(b), spec_held_gen(b, homes, x, held), spec_held_kill(b, held), path[k] as int),
        k > 0 || spec_param_home(b, homes, held, x),
    ensures
        cell_holds(cells[k], x, trace[k].vars, held),
    decreases k,
{
    let succ = spec_succ_view(b);
    let gen = spec_held_gen(b, homes, x, held);
    let kill = spec_held_kill(b, held);
    if k == 0 {
        assert(spec_param_home(b, homes, held, x));
    } else {
        let j = k - 1;
        let n = path[j] as int;
        let m = path[k] as int;
        assert(slot_step(b, homes, n, trace[j], cells[j], trace[j + 1], cells[j + 1]));
        assert(embed(b)[n].succs.contains(path[j + 1]));
        assert(0 <= n < b.nodes@.len());
        let js = choose|js: int| 0 <= js < embed(b)[n].succs.len() && embed(b)[n].succs[js] == path[k];
        assert(embed(b)[n].succs == embed_succs(b.nodes@[n].succs@));
        assert(embed(b)[n].succs.len() == b.nodes@[n].succs@.len());
        assert(b.nodes@[n].succs@[js] as int == m);
        assert(succ[n] == b.nodes@[n].succs@);
        assert(0 <= js < succ[n].len() && succ[n][js] as int == m);
        assert(spec_edge(succ, n, m));
        if gen[n] {
            lemma_lfp_edge(succ, gen, kill, n, m);
        }
        assert(!gen[n]);
        assert(cell_next(b, homes, n, trace[k], cells[j], cells[k], x));
        if kill[n] {
            assert(spec_binds(b.nodes@[n].instr, held));
        } else {
            if spec_in_lfp(succ, gen, kill, n) {
                lemma_lfp_edge(succ, gen, kill, n, m);
            }
            assert(!spec_in_lfp(succ, gen, kill, n));
            if j == 0 {
                assert(n == 0);
                assert(spec_param_home(b, homes, held, x));
            }
            lemma_cell_inv(b, homes, path, trace, cells, x, held, j);
            assert(!spec_touches(b, n, x));
            assert(!spec_stores_other(b, homes, n, x, held));
            if stores(b, homes, n, x) {
                let w = choose|w: usize| #[trigger] spec_binds(b.nodes@[n].instr, w) && spec_home_is(homes, w, x);
                assert(w != held);
                assert(spec_home_is(homes, w, x));
                assert(spec_stores_other(b, homes, n, x, held));
            }
            assert(same_cell(cells[j], cells[k], x));
            match b.nodes@[n].instr {
                EmbedInstr::Load { dst, src, .. } => {
                    assert(spec_binds(b.nodes@[n].instr, dst));
                    assert(dst != held);
                },
                _ => {
                    lemma_step_keeps(b.nodes@[n].instr, n, trace[j], trace[k], held);
                },
            }
        }
    }
}

/// **The loads of a checked mirror read their held references.** If
/// `held_ok` accepts the mirror, each slot trace (a run in which each load
/// reads the cell of its root) is a run of the B1 CFG of the mirror.
pub proof fn thm_held_slot_trace(
    b: EmbedBody,
    homes: Seq<Option<usize>>,
    path: Seq<nat>,
    trace: Seq<DState>,
    cells: Seq<Cells>,
)
    requires
        spec_held_ok(b, homes),
        is_slot_trace(b, homes, path, trace, cells),
        slot_start(b, homes, trace[0], cells[0]),
    ensures
        is_cfg_trace(embed(b), path, trace),
{
    assert forall|k: int| 0 <= k < path.len() implies #[trigger] path[k] < embed(b).len() by {
        assert(path[k] < b.nodes@.len());
    }
    assert forall|k: int| 0 <= k < trace.len() - 1 implies step(
        #[trigger] trace[k],
        embed(b)[path[k] as int].instr,
        trace[k + 1],
    ) && embed(b)[path[k] as int].succs.contains(path[k + 1]) by {
        let n = path[k] as int;
        assert(slot_step(b, homes, n, trace[k], cells[k], trace[k + 1], cells[k + 1]));
        assert(0 <= n < b.nodes@.len());
        assert(embed(b)[n].instr == embed_instr(b.nodes@[n].instr, n));
        match b.nodes@[n].instr {
            EmbedInstr::Load { dst, src, held } => {
                assert(spec_load_held(b, homes, n, src, held));
                let x = load_key(b, src);
                if k == 0 {
                    assert(n == 0);
                }
                assert(spec_one_root(b, src, x));
                assert(spec_load_at(b, n, x));
                lemma_cell_inv(b, homes, path, trace, cells, x, held, k);
                let s = trace[k];
                let want = DState {
                    vars: if s.vars.contains_key(held as nat) {
                        s.vars.insert(dst as nat, s.vars[held as nat])
                    } else {
                        s.vars.remove(dst as nat)
                    },
                    ..s
                };
                assert(trace[k + 1] == want);
            },
            _ => {},
        }
    }
}

/// **The W0301 certificate with the loads checked.** `thm_glue_w0301` for
/// the slot traces: if the mirror passes `embed_errors`, `accepts`,
/// `refines` and `held_ok`, and the component passes `ir_rest`, then the
/// facts of the checker have no W0301 error at a node of the body or at a
/// node in no body, and no slot trace of the mirror has UB. No hypothesis
/// says that the held reference of a load is the value in its slot.
pub proof fn thm_glue_w0301_held(
    f: FactGraph,
    b: EmbedBody,
    r: Refinement,
    cover: Seq<bool>,
    unb: spec_fn(int, int) -> bool,
    homes: Seq<Option<usize>>,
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
        spec_held_ok(b, homes),
        inv(trace[0], ss0),
        sel(ss0, embed_ms0(b)),
        is_slot_trace(b, homes, path, trace, cells),
        slot_start(b, homes, trace[0], cells[0]),
    ensures
        forall|v: usize, n: int| spec_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_f_error(f, v, n),
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
{
    thm_held_slot_trace(b, homes, path, trace, cells);
    thm_glue_w0301(f, b, r, cover, unb, ss0, path, trace);
}

/// **The homes of the mirror are the homes of the facts.** If the homes
/// come from the verified `ir_held::mirror_homes` (`spec_homes_of`), a
/// mirror variable that a variable of the facts maps to has the home `x`
/// exactly when that variable of the facts has the home `x`. So a binding
/// of the mirror variable stores into the cell of `x` in a slot trace
/// exactly when the binding of each of its variables of the facts stores
/// into the storage of `x`. A mirror variable that no variable of the facts
/// maps to has a home only as the held reference of its loads, with the
/// one root of their sources (`spec_fresh_root`).
pub proof fn thm_homes_faithful(b: EmbedBody, pairs: Seq<(usize, Option<usize>)>, homes: Seq<Option<usize>>)
    requires
        spec_homes_of(b, pairs, homes),
    ensures
        forall|i: int, x: usize|
            0 <= i < pairs.len() ==> (#[trigger] spec_home_is(homes, pairs[i].0, x) <==> pairs[i].1 == Some(x)),
        forall|v: usize, x: usize|
            #[trigger] spec_home_is(homes, v, x) && !spec_named(pairs, v) ==> spec_fresh_root(b, v, x),
{
    assert forall|i: int, x: usize|
        0 <= i < pairs.len() implies (#[trigger] spec_home_is(homes, pairs[i].0, x) <==> pairs[i].1 == Some(x)) by {
        assert(pairs[i].0 < homes.len() && homes[pairs[i].0 as int] == pairs[i].1);
    }
}

/// **The W0301 certificate with the homes of the facts.**
/// `thm_glue_w0301_held` with the homes of the verified
/// `ir_held::mirror_homes` (`spec_homes_of`) from the pairs of the glue: the
/// mirror variable and the home of each variable of the facts. By
/// `thm_homes_faithful` the slot traces store into the cells as the
/// variables of the facts do. So the glue gives only the home of each
/// variable of the facts (`homes_of`), not the homes of the mirror.
pub proof fn thm_glue_w0301_homes(
    f: FactGraph,
    b: EmbedBody,
    r: Refinement,
    cover: Seq<bool>,
    unb: spec_fn(int, int) -> bool,
    pairs: Seq<(usize, Option<usize>)>,
    homes: Seq<Option<usize>>,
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
        inv(trace[0], ss0),
        sel(ss0, embed_ms0(b)),
        is_slot_trace(b, homes, path, trace, cells),
        slot_start(b, homes, trace[0], cells[0]),
    ensures
        forall|v: usize, n: int| spec_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_f_error(f, v, n),
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
        forall|i: int, x: usize|
            0 <= i < pairs.len() ==> (#[trigger] spec_home_is(homes, pairs[i].0, x) <==> pairs[i].1 == Some(x)),
{
    thm_homes_faithful(b, pairs, homes);
    thm_glue_w0301_held(f, b, r, cover, unb, homes, ss0, path, trace, cells);
}

/// The node of a vacuity guard: the instruction and one successor (or
/// none).
pub(crate) fn ex_node(instr: EmbedInstr, next: Option<usize>) -> (r: EmbedNode)
    ensures
        r.instr == instr,
        r.kill@.len() == 0,
        next is Some ==> r.succs@ == seq![next->0],
        next is None ==> r.succs@.len() == 0,
{
    let mut succs: Vec<usize> = Vec::new();
    if let Some(m) = next {
        succs.push(m);
    }
    proof {
        if next is Some {
            assert(succs@ =~= seq![next->0]);
        }
    }
    EmbedNode { instr, succs, kill: Vec::new(), uses: Vec::new(), gen: Vec::new() }
}

/// The groups of a vacuity guard: `count` variables, each with the one
/// group with the root `0`.
pub(crate) fn ex_groups(count: usize) -> (r: Vec<Vec<EmbedGroup>>)
    ensures
        r@.len() == count,
        forall|v: int| 0 <= v < count ==> #[trigger] r@[v]@.len() == 1 && r@[v]@[0].root == 0,
{
    let mut r: Vec<Vec<EmbedGroup>> = Vec::new();
    let mut k: usize = 0;
    while k < count
        invariant
            k <= count,
            r@.len() == k,
            forall|v: int| 0 <= v < k ==> #[trigger] r@[v]@.len() == 1 && r@[v]@[0].root == 0,
        decreases count - k,
    {
        let mut g: Vec<EmbedGroup> = Vec::new();
        g.push(EmbedGroup { root: 0, path: Vec::new(), wild: false });
        r.push(g);
        k += 1;
    }
    r
}

/// Vacuity guard. `o` is root `0`, and variable `0` is a version of `o`.
/// The body `o = ..; p = &o; dst = copy (*p).V.0` (node 1 binds variable 0,
/// node 2 binds `p`, node 3 loads with `held` 0) passes `spec_held_ok`, and
/// a slot trace of one state meets the hypotheses of
/// `thm_held_slot_trace`. With one more node that binds another version
/// of `o` (variable 3) between the borrow and the load, the body does not
/// pass: the load would read variable 3.
pub fn ex_held_ok_not_vacuous() {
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
    proof {
        let h = homes@;
        let succ = spec_succ_view(b);
        let gen = spec_held_gen(b, h, 0, 0);
        let kill = spec_held_kill(b, 0);
        assert(!b.params@.contains(0usize));
        assert forall|w: usize| w != 0 implies !#[trigger] spec_home_is(h, w, 0) by {}
        assert forall|n: int| 1 < n < 4 implies !spec_touches(b, n, 0) by {
            assert(crate::ir_embed::spec_eff_args(b.nodes@[n].instr, b.clos@).len() == 0);
        }
        assert forall|n: int| 1 < n < 4 implies !spec_stores_other(b, h, n, 0, 0) by {
            if spec_stores_other(b, h, n, 0, 0) {
                let w = choose|w: usize| w != 0 && #[trigger] spec_home_is(h, w, 0) && (spec_binds(b.nodes@[n].instr, w) || (n != 0 && b.nodes@[n].kill@.contains(w)));
            }
        }
        assert(!gen[2] && !gen[3] && kill[1]);
        let s1 = set![1int];
        assert forall|p: int, q: int| 0 <= p < gen.len() && gen[p] && #[trigger] spec_edge(succ, p, q) implies s1.contains(q) by {
            assert(p == 0 || p == 1);
            if p == 1 {
                assert(!gen[1]);
            }
            assert(succ[0] == seq![1usize]);
        }
        assert forall|p: int, q: int| 0 <= p < kill.len() && s1.contains(p) && !kill[p] && #[trigger] spec_edge(succ, p, q) implies s1.contains(q) by {}
        assert(spec_closed(succ, gen, kill, s1));
        assert(!spec_in_lfp(succ, gen, kill, 3));
        assert(spec_one_root(b, 1, 0));
        assert(spec_load_held(b, h, 3, 1, 0));
        assert(spec_held_ok(b, h));
        let s0: DState = arbitrary();
        let c0: Cells = Map::empty();
        assert(slot_start(b, h, s0, c0));
        assert(is_slot_trace(b, h, seq![0nat], seq![s0], seq![c0]));
    }
    // The homes come from the pairs of the facts: variable 0 has the home
    // 0, variables 1 and 2 have none. `mirror_homes` gives these homes.
    let mut pairs: Vec<(usize, Option<usize>)> = Vec::new();
    pairs.push((0, Some(0)));
    pairs.push((1, None));
    pairs.push((2, None));
    proof {
        assert(spec_pairs_agree(b, pairs@));
    }
    let got = crate::ir_held::mirror_homes(&b, pairs.as_slice());
    proof {
        assert(got is Some);
        thm_homes_faithful(b, pairs@, got->0@);
        let g = got->0@;
        assert(spec_homes_of(b, pairs@, g));
        assert(g.len() == 3);
        assert(pairs@[0].0 < g.len() && g[pairs@[0].0 as int] == pairs@[0].1);
        assert(pairs@[1].0 < g.len() && g[pairs@[1].0 as int] == pairs@[1].1);
        assert(pairs@[2].0 < g.len() && g[pairs@[2].0 as int] == pairs@[2].1);
        assert(spec_home_is(g, 0, 0));
        assert(g =~= homes@);
    }
    let mut nodes: Vec<EmbedNode> = Vec::new();
    nodes.push(ex_node(EmbedInstr::Nop, Some(1)));
    nodes.push(ex_node(EmbedInstr::Borrow { dst: 0, x: 5 }, Some(2)));
    nodes.push(ex_node(EmbedInstr::Borrow { dst: 1, x: 0 }, Some(3)));
    nodes.push(ex_node(EmbedInstr::Borrow { dst: 3, x: 6 }, Some(4)));
    nodes.push(ex_node(EmbedInstr::Load { dst: 2, src: 1, held: 0 }, None));
    let bad = EmbedBody { nodes, groups: ex_groups(4), params: Vec::new(), nl: 0, live: Vec::new(), clos: Vec::new(), wide: Vec::new() };
    let mut homes: Vec<Option<usize>> = Vec::new();
    homes.push(Some(0));
    homes.push(None);
    homes.push(None);
    homes.push(Some(0));
    proof {
        let h = homes@;
        let succ = spec_succ_view(bad);
        let gen = spec_held_gen(bad, h, 0, 0);
        let kill = spec_held_kill(bad, 0);
        assert(spec_binds(bad.nodes@[3].instr, 3usize) && spec_home_is(h, 3, 0));
        assert(spec_stores_other(bad, h, 3, 0, 0));
        assert(gen[3]);
        assert(succ[3] == seq![4usize]);
        assert(succ[3][0] as int == 4);
        assert(spec_edge(succ, 3, 4));
        lemma_lfp_edge(succ, gen, kill, 3, 4);
        assert(!spec_load_held(bad, h, 4, 1, 0));
        assert(bad.nodes@[4].instr == EmbedInstr::Load { dst: 2, src: 1, held: 0 });
        if spec_held_ok(bad, h) {
            assert(match bad.nodes@[4].instr {
                EmbedInstr::Load { src, held, .. } => spec_load_held(bad, h, 4, src, held),
                _ => true,
            });
        }
        assert(!spec_held_ok(bad, h));
    }
}

} // verus!
