//! # L2-multi. Dataflow with a set of places for each reference
//!
//! L2 (`dataflow_link.rs`) gives each reference one static group (`g`). The
//! Weft checker gives each reference a set of places (`points_into`), and
//! a reference can point into one of them: for example after a join of two
//! borrows of different locals. Rule 3 then invalidates the reference if a
//! mutable argument, with one of its places, invalidates one of the places
//! of the reference.
//!
//! This file proves the result of L2 for a static map of group sets
//! (`g: Map<Var, Set<Group>>`) on the B1m model (`proofs/borrowing/src/multi.rs`):
//!
//! * `thm_lfp_annotation_checks_m`: if the facts hold, W0301 accepts and
//!   each reference is bound before each use, the annotation that keeps
//!   `v` valid exactly outside the fixpoint (and outside `unb`), with all its
//!   static groups, passes `cfg_check_m`.
//! * `thm_w0301_no_ub_m`: with `cfg_soundness_m`, no run of such a CFG has
//!   UB, from each start state that selects the start state of the checker.
//!
//! B1+ (`Alloc`, `Free` and the locals `ls` of each node) is included.

use vstd::prelude::*;
use crate::dataflow::{spec_in_lfp, lemma_step_sound};
use crate::model::{Instr, SState, Group, Var, Local, DState, strict_child, ub, Ret};
use crate::cfg::{Cfg, is_cfg_trace};
use crate::soundness::inv;
use crate::multi::{
    MState, sel, sub_m, cfg_check_m, instr_ok_m, post_m, killed_m, arg_sets, ret_ok_m, child_set, ext_set,
    cfg_soundness_m,
};
use crate::dataflow_link::{
    grp_invalidates, fits, lemma_grp_invalidates, cfg_wf, cfg_succ, binds, uses, kill_seq, locals_ok, next_locals,
    lemma_cfg_succ,
};

verus! {

// ---------------------------------------------------------------------------
// The facts with sets of groups
// ---------------------------------------------------------------------------

/// A mutable argument, with one of its groups, invalidates one of the
/// groups of `v` (rule 3, `grp_invalidates`).
pub open spec fn call_invalidates_m(args: Seq<(Var, bool)>, g: Map<Var, Set<Group>>, v: Var) -> bool {
    exists|k: int, m: Group, p: Group|
        #![trigger args[k], grp_invalidates(m, p)]
        0 <= k < args.len() && args[k].1 && g[args[k].0].contains(m) && g[v].contains(p) && grp_invalidates(m, p)
}

/// `invalidated_at(v, n)` with sets of groups: a call as above, and a free
/// of `x` if one of the groups of `v` has the root `x`.
pub open spec fn invalidated_at_m(i: Instr, g: Map<Var, Set<Group>>, v: Var) -> bool {
    match i {
        Instr::Call { args, .. } => call_invalidates_m(args, g, v),
        Instr::Free { x } => exists|p: Group| #[trigger] g[v].contains(p) && p.root == x,
        _ => false,
    }
}

/// The `gen` vector of the checker for `v`.
pub open spec fn gen_seq_m(cfg: Cfg, g: Map<Var, Set<Group>>, v: Var) -> Seq<bool> {
    Seq::new(cfg.len(), |n: int| invalidated_at_m(cfg[n].instr, g, v))
}

/// `invalid(v, n)` of the checker: the least fixpoint that `propagate` computes.
pub open spec fn lfp_m(cfg: Cfg, g: Map<Var, Set<Group>>, v: Var, n: int) -> bool {
    spec_in_lfp(cfg_succ(cfg), gen_seq_m(cfg, g, v), kill_seq(cfg, v), n)
}

/// The group sets of the arguments, from the static map.
pub open spec fn sarg_sets(g: Map<Var, Set<Group>>, args: Seq<(Var, bool)>) -> Seq<(Set<Group>, bool)> {
    Seq::new(args.len(), |k: int| (g[args[k].0], args[k].1))
}

/// The static groups of each binding include each group that the
/// instruction can give it. Closures are not in this fragment.
pub open spec fn instr_groups_ok_m(i: Instr, g: Map<Var, Set<Group>>) -> bool {
    match i {
        Instr::Borrow { dst, x } => g.contains_key(dst) && g[dst].contains(Group { root: x, path: Seq::empty() }),
        Instr::Child { dst, src, label } => g.contains_key(dst) && g.contains_key(src) && child_set(
            g[src],
            label,
        ).subset_of(g[dst]),
        Instr::Copy { dst, src } => g.contains_key(dst) && g.contains_key(src) && g[src].subset_of(g[dst]),
        Instr::Read { src, .. } => g.contains_key(src),
        Instr::Write { src, .. } => g.contains_key(src),
        Instr::Call { args, ret } => {
            &&& forall|k: int| 0 <= k < args.len() ==> g.contains_key(#[trigger] args[k].0)
            &&& ret_ok_m(sarg_sets(g, args), ret)
            &&& match ret {
                None => true,
                Some(r) => r.arg < args.len() && g.contains_key(r.dst) && ext_set(
                    g[args[r.arg as int].0],
                    r.path,
                ).subset_of(g[r.dst]),
            }
        },
        Instr::Alloc { .. } => true,
        Instr::Free { .. } => true,
        _ => false,
    }
}

/// The static facts: the groups of each binding, and labels that fit.
pub open spec fn facts_ok_m(cfg: Cfg, g: Map<Var, Set<Group>>) -> bool {
    &&& cfg_wf(cfg)
    &&& forall|n: int| 0 <= n < cfg.len() ==> #[trigger] instr_groups_ok_m(cfg[n].instr, g)
    &&& forall|v: Var, p: Group| #[trigger] g.contains_key(v) && #[trigger] g[v].contains(p) ==> fits(p.path)
}

/// W0301 accepts the CFG: no node uses a reference in the fixpoint.
pub open spec fn w0301_ok_m(cfg: Cfg, g: Map<Var, Set<Group>>) -> bool {
    forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) ==> !lfp_m(cfg, g, v, n)
}

/// `unb(v, n)` covers each node where `v` can be unbound: the entry, if
/// the start state does not hold `v` with groups among its static groups,
/// and each successor of such a node that does not bind `v`. No node uses
/// `v` where `unb` holds.
pub open spec fn bound_before_use_m(
    cfg: Cfg,
    ms0: MState,
    g: Map<Var, Set<Group>>,
    unb: spec_fn(Var, int) -> bool,
) -> bool {
    &&& forall|v: Var|
        g.contains_key(v) && !(ms0.vars.contains_key(v) && ms0.vars[v].subset_of(g[v])) ==> #[trigger] unb(v, 0)
    &&& forall|v: Var, n: int, j: int|
        #![trigger unb(v, n), cfg[n].succs[j]]
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && unb(v, n) && !binds(cfg[n].instr, v) ==> unb(
            v,
            cfg[n].succs[j] as int,
        )
    &&& forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) ==> !unb(v, n)
}

/// No node both invalidates and rebinds `v`.
pub open spec fn no_gen_kill_m(cfg: Cfg, g: Map<Var, Set<Group>>, v: Var) -> bool {
    forall|n: int| 0 <= n < cfg.len() ==> !(#[trigger] invalidated_at_m(cfg[n].instr, g, v) && binds(cfg[n].instr, v))
}

// ---------------------------------------------------------------------------
// The annotation of the checker result
// ---------------------------------------------------------------------------

/// The checker treats `v` as valid at `n`.
pub open spec fn valid_at_m(cfg: Cfg, g: Map<Var, Set<Group>>, unb: spec_fn(Var, int) -> bool, v: Var, n: int) -> bool {
    g.contains_key(v) && !lfp_m(cfg, g, v, n) && !unb(v, n)
}

/// The valid references at `n`, with their static group sets.
pub open spec fn ann_vars_m(
    cfg: Cfg,
    g: Map<Var, Set<Group>>,
    unb: spec_fn(Var, int) -> bool,
    n: int,
) -> Map<Var, Set<Group>> {
    Map::new(g.dom().filter(|v: Var| valid_at_m(cfg, g, unb, v, n)), |v: Var| g[v])
}

/// The B1m annotation of the checker result, with the locals `ls`.
pub open spec fn lfp_ann_m(
    cfg: Cfg,
    ls: Seq<Set<Local>>,
    g: Map<Var, Set<Group>>,
    unb: spec_fn(Var, int) -> bool,
) -> Seq<MState> {
    Seq::new(cfg.len(), |n: int| MState { locals: ls[n], vars: ann_vars_m(cfg, g, unb, n), clos: Map::empty() })
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// The valid references of the annotation.
pub proof fn lemma_ann_vars_m(cfg: Cfg, g: Map<Var, Set<Group>>, unb: spec_fn(Var, int) -> bool, n: int)
    ensures
        forall|v: Var| #[trigger] ann_vars_m(cfg, g, unb, n).contains_key(v) == valid_at_m(cfg, g, unb, v, n),
        forall|v: Var| #[trigger] ann_vars_m(cfg, g, unb, n).contains_key(v) ==> ann_vars_m(cfg, g, unb, n)[v] == g[v],
{
}

/// The fixpoint is closed under the `gen` and `kill` rules.
pub proof fn lemma_lfp_step_m(cfg: Cfg, g: Map<Var, Set<Group>>, v: Var, n: int, j: int)
    requires
        cfg_wf(cfg),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
        invalidated_at_m(cfg[n].instr, g, v) || (lfp_m(cfg, g, v, n) && !binds(cfg[n].instr, v)),
    ensures
        lfp_m(cfg, g, v, cfg[n].succs[j] as int),
{
    let gen = gen_seq_m(cfg, g, v);
    let kill = kill_seq(cfg, v);
    lemma_cfg_succ(cfg, gen, kill);
    lemma_step_sound(cfg_succ(cfg), gen, kill, n, j);
    assert(cfg_succ(cfg)[n][j] as int == cfg[n].succs[j] as int);
}

/// A reference that is valid after an edge, at a node that does not rebind
/// it, was valid before the edge, and the node did not invalidate it.
pub proof fn lemma_valid_pred_m(
    cfg: Cfg,
    ms0: MState,
    g: Map<Var, Set<Group>>,
    unb: spec_fn(Var, int) -> bool,
    v: Var,
    n: int,
    j: int,
)
    requires
        cfg_wf(cfg),
        bound_before_use_m(cfg, ms0, g, unb),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
        valid_at_m(cfg, g, unb, v, cfg[n].succs[j] as int),
        !binds(cfg[n].instr, v),
    ensures
        valid_at_m(cfg, g, unb, v, n),
        !invalidated_at_m(cfg[n].instr, g, v),
{
    if invalidated_at_m(cfg[n].instr, g, v) || lfp_m(cfg, g, v, n) {
        lemma_lfp_step_m(cfg, g, v, n, j);
    }
    if unb(v, n) {
        assert(unb(v, cfg[n].succs[j] as int));
    }
}

/// The argument sets of a call are the static sets when each argument is valid.
pub proof fn lemma_arg_sets(ms: MState, g: Map<Var, Set<Group>>, args: Seq<(Var, bool)>)
    requires
        forall|k: int|
            0 <= k < args.len() ==> ms.vars.contains_key(#[trigger] args[k].0) && ms.vars[args[k].0] == g[args[k].0],
    ensures
        arg_sets(ms, args) == sarg_sets(g, args),
{
    assert(arg_sets(ms, args) =~= sarg_sets(g, args));
}

/// `invalidated_at_m` at a call is the B1m kill rule on the static argument sets.
pub proof fn lemma_invalidated_is_killed_m(g: Map<Var, Set<Group>>, args: Seq<(Var, bool)>, v: Var, ret: Option<Ret>)
    requires
        forall|w: Var, p: Group| #[trigger] g.contains_key(w) && #[trigger] g[w].contains(p) ==> fits(p.path),
        forall|k: int| 0 <= k < args.len() ==> g.contains_key(#[trigger] args[k].0),
        g.contains_key(v),
    ensures
        invalidated_at_m(Instr::Call { args, ret }, g, v) == killed_m(sarg_sets(g, args), g[v]),
{
    let gs = sarg_sets(g, args);
    if invalidated_at_m(Instr::Call { args, ret }, g, v) {
        let (k, m, p) = choose|k: int, m: Group, p: Group|
            #![trigger args[k], grp_invalidates(m, p)]
            0 <= k < args.len() && args[k].1 && g[args[k].0].contains(m) && g[v].contains(p) && grp_invalidates(m, p);
        assert(g.contains_key(args[k].0));
        lemma_grp_invalidates(m, p);
        assert(gs[k] == (g[args[k].0], args[k].1));
        assert(0 <= k < gs.len() && gs[k].1 && gs[k].0.contains(m) && g[v].contains(p) && strict_child(p, m));
    }
    if killed_m(gs, g[v]) {
        let (k, m, p) = choose|k: int, m: Group, p: Group|
            #![trigger gs[k], strict_child(p, m)]
            0 <= k < gs.len() && gs[k].1 && gs[k].0.contains(m) && g[v].contains(p) && strict_child(p, m);
        assert(gs[k] == (g[args[k].0], args[k].1));
        assert(g.contains_key(args[k].0));
        lemma_grp_invalidates(m, p);
        assert(args[k].1 && g[args[k].0].contains(m) && g[v].contains(p) && grp_invalidates(m, p));
    }
}

/// The locals of the state after `i` are `next_locals`.
pub proof fn lemma_post_m_locals(ms: MState, i: Instr)
    ensures
        post_m(ms, i).locals == next_locals(ms.locals, i),
{
}

// ---------------------------------------------------------------------------
// Soundness: the checker result is an accepted B1m annotation
// ---------------------------------------------------------------------------

/// The annotation passes the edge condition of `cfg_check_m` on the edge `n -> succs[j]`.
pub proof fn lemma_edge_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Set<Group>>,
    unb: spec_fn(Var, int) -> bool,
    n: int,
    j: int,
)
    requires
        facts_ok_m(cfg, g),
        locals_ok(cfg, ss0, ls),
        w0301_ok_m(cfg, g),
        bound_before_use_m(cfg, ms0, g, unb),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
    ensures
        sub_m(lfp_ann_m(cfg, ls, g, unb)[cfg[n].succs[j] as int], post_m(lfp_ann_m(cfg, ls, g, unb)[n], cfg[n].instr)),
{
    let a = lfp_ann_m(cfg, ls, g, unb);
    let m = cfg[n].succs[j] as int;
    let i = cfg[n].instr;
    let an = a[n];
    let p = post_m(an, i);
    assert(m < cfg.len());
    lemma_ann_vars_m(cfg, g, unb, n);
    lemma_ann_vars_m(cfg, g, unb, m);
    assert(instr_groups_ok_m(i, g));
    lemma_post_m_locals(an, i);
    assert(a[m].locals == p.locals);
    assert forall|v: Var| #[trigger] a[m].vars.contains_key(v) implies p.vars.contains_key(v) && p.vars[v].subset_of(
        a[m].vars[v],
    ) by {
        assert(valid_at_m(cfg, g, unb, v, m));
        assert(a[m].vars[v] == g[v]);
        if !binds(i, v) {
            lemma_valid_pred_m(cfg, ms0, g, unb, v, n, j);
            assert(an.vars.contains_key(v));
            assert(an.vars[v] == g[v]);
        }
        match i {
            Instr::Borrow { dst, x } => {
                if v == dst {
                    assert(p.vars[v] =~= set![Group { root: x, path: Seq::empty() }]);
                }
            },
            Instr::Child { dst, src, label } => {
                if binds(i, v) {
                    assert(uses(i, src));
                    assert(valid_at_m(cfg, g, unb, src, n));
                    assert(an.vars[src] == g[src]);
                }
            },
            Instr::Copy { dst, src } => {
                assert(uses(i, src));
                assert(valid_at_m(cfg, g, unb, src, n));
                assert(an.vars[src] == g[src]);
            },
            Instr::Call { args, ret } => {
                assert forall|k: int| 0 <= k < args.len() implies an.vars.contains_key(#[trigger] args[k].0)
                    && an.vars[args[k].0] == g[args[k].0] by {
                    assert(uses(i, args[k].0));
                    assert(valid_at_m(cfg, g, unb, args[k].0, n));
                }
                lemma_arg_sets(an, g, args);
                let gs = arg_sets(an, args);
                if !binds(i, v) {
                    lemma_invalidated_is_killed_m(g, args, v, ret);
                    assert(!killed_m(gs, an.vars[v]));
                } else {
                    let r = ret->0;
                    assert(gs[r.arg as int].0 == g[args[r.arg as int].0]);
                }
            },
            Instr::Free { x } => {
                assert forall|q: Group| #[trigger] an.vars[v].contains(q) implies q.root != x by {
                    if q.root == x {
                        assert(g[v].contains(q));
                    }
                }
            },
            _ => {},
        }
    }
    assert forall|c: crate::model::CVar| #[trigger] a[m].clos.contains_key(c) implies false by {}
}

/// The annotation passes `instr_ok_m` at node `n`.
pub proof fn lemma_node_ok_m(
    cfg: Cfg,
    ss0: SState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Set<Group>>,
    unb: spec_fn(Var, int) -> bool,
    n: int,
)
    requires
        facts_ok_m(cfg, g),
        locals_ok(cfg, ss0, ls),
        w0301_ok_m(cfg, g),
        0 <= n < cfg.len(),
        forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) ==> !unb(v, n),
    ensures
        instr_ok_m(lfp_ann_m(cfg, ls, g, unb)[n], cfg[n].instr),
{
    let a = lfp_ann_m(cfg, ls, g, unb);
    let i = cfg[n].instr;
    lemma_ann_vars_m(cfg, g, unb, n);
    assert(instr_groups_ok_m(i, g));
    match i {
        Instr::Child { src, .. } => {
            assert(uses(i, src));
        },
        Instr::Read { src, .. } => {
            assert(uses(i, src));
        },
        Instr::Write { src, .. } => {
            assert(uses(i, src));
        },
        Instr::Call { args, ret } => {
            assert forall|k: int| 0 <= k < args.len() implies a[n].vars.contains_key(#[trigger] args[k].0)
                && a[n].vars[args[k].0] == g[args[k].0] by {
                assert(uses(i, args[k].0));
            }
            lemma_arg_sets(a[n], g, args);
        },
        _ => {},
    }
}

/// **Soundness of the fixpoint with sets of groups.** If the static facts
/// hold, W0301 accepts and each reference is bound before each use, then
/// the annotation of the checker result passes the B1m checker.
pub proof fn thm_lfp_annotation_checks_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Set<Group>>,
    unb: spec_fn(Var, int) -> bool,
)
    requires
        facts_ok_m(cfg, g),
        locals_ok(cfg, ss0, ls),
        ss0.locals == ms0.locals,
        w0301_ok_m(cfg, g),
        bound_before_use_m(cfg, ms0, g, unb),
    ensures
        cfg_check_m(cfg, ms0, lfp_ann_m(cfg, ls, g, unb)),
{
    let a = lfp_ann_m(cfg, ls, g, unb);
    lemma_ann_vars_m(cfg, g, unb, 0);
    assert forall|v: Var| #[trigger] a[0].vars.contains_key(v) implies ms0.vars.contains_key(v) && ms0.vars[v].subset_of(
        a[0].vars[v],
    ) by {
        assert(!unb(v, 0));
    }
    assert forall|c: crate::model::CVar| #[trigger] a[0].clos.contains_key(c) implies false by {}
    assert(sub_m(a[0], ms0));
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_ok_m(a[n], cfg[n].instr) by {
        lemma_node_ok_m(cfg, ss0, ls, g, unb, n);
    }
    assert forall|n: int, j: int| 0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() implies #[trigger] cfg[n].succs[j]
        < cfg.len() && sub_m(a[cfg[n].succs[j] as int], post_m(a[n], cfg[n].instr)) by {
        lemma_edge_m(cfg, ss0, ms0, ls, g, unb, n, j);
    }
}

/// **W0301 is sound with sets of groups (L2-multi).** If the checker
/// accepts, no run that follows the CFG edges has UB. The run starts in a
/// state with a B1 state `ss0` that selects the start state `ms0` of the
/// checker: each reference that is bound at the start points into one of
/// its groups.
pub proof fn thm_w0301_no_ub_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Set<Group>>,
    unb: spec_fn(Var, int) -> bool,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        facts_ok_m(cfg, g),
        locals_ok(cfg, ss0, ls),
        w0301_ok_m(cfg, g),
        bound_before_use_m(cfg, ms0, g, unb),
        inv(trace[0], ss0),
        sel(ss0, ms0),
        is_cfg_trace(cfg, path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], cfg[path[k] as int].instr),
{
    thm_lfp_annotation_checks_m(cfg, ss0, ms0, ls, g, unb);
    cfg_soundness_m(cfg, ss0, ms0, lfp_ann_m(cfg, ls, g, unb), path, trace);
}

} // verus!
