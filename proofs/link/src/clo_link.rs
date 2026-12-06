//! # L2-clo. Dataflow with closure values (track P stage P8)
//!
//! `dataflow_link.rs` proves L2 for B1 CFGs with no closure instructions.
//! This file adds the closure instructions of B2 and B2+: `MkClosure`,
//! `Invoke` (with no result and not one-shot), `CopyClo` and `CallClo`
//! (a call with closure values as arguments, with no result).
//!
//! The checker treats a closure value as a holder of references: it points
//! into each group of its captures (`points_into`), so it runs one more
//! W0301 analysis for each closure value, with the same `propagate`:
//!
//! * a closure value `c` is invalidated at a node if the node invalidates
//!   one of its captured groups (`cinvalidated_at`);
//! * it is rebound at a `MkClosure` or a `CopyClo` into `c` (`cbinds`);
//! * it is used at an `Invoke` of `c`, at a `CallClo` that passes `c`, and
//!   at a `CopyClo` from `c` (`cuses`).
//!
//! An `Invoke` and a `CallClo` are calls whose argument list has the
//! captured groups of the closure values (`call_sgroups`): their mutable
//! captures invalidate the references and the closure values below them.
//! A `MkClosure` uses its captured references.
//!
//! `thm_w0301_no_ub_c` is L2 for these CFGs, with `Alloc` and `Free`: if
//! W0301 accepts each reference and each closure value, the annotation of
//! the checker result passes `cfg_check`, so no run has UB.

use vstd::prelude::*;
use crate::dataflow::{spec_in_lfp, lemma_step_sound};
use crate::model::{
    Instr, SState, Group, Var, CVar, Local, DState, killed, arg_groups, post, instr_ok, ub, cat_clos,
    caps_killed, hcall_groups, invoke_groups,
};
use crate::cfg::{Cfg, cfg_check, sub_state, is_cfg_trace, cfg_soundness};
use crate::soundness::inv;
use crate::dataflow_link::{
    grp_invalidates, fits, lemma_grp_invalidates, cfg_wf, cfg_succ, lemma_cfg_succ, binds, uses, arg_uses,
    sarg_groups, instr_groups_ok, locals_ok, lemma_post_locals, lemma_arg_groups,
};

verus! {

/// The static captured groups of each closure value.
pub type CGroups = Map<CVar, Seq<(Group, bool)>>;

// ---------------------------------------------------------------------------
// The facts with closure values
// ---------------------------------------------------------------------------

/// The static groups that a call passes: the explicit arguments, then the
/// captured groups of the invoked closure value or of the closure arguments.
pub open spec fn call_sgroups(i: Instr, g: Map<Var, Group>, cg: CGroups) -> Seq<(Group, bool)> {
    match i {
        Instr::Call { args, .. } => sarg_groups(g, args),
        Instr::Invoke { clo, args, .. } => sarg_groups(g, args) + cg[clo],
        Instr::CallClo { args, clos, .. } => sarg_groups(g, args) + cat_clos(cg, clos),
        _ => Seq::empty(),
    }
}

/// Rule 3: a mutable argument of `gs` invalidates the place `p`.
pub open spec fn gs_invalidates(gs: Seq<(Group, bool)>, p: Group) -> bool {
    exists|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] grp_invalidates(gs[k].0, p)
}

/// The instruction invalidates the place `p`: rule 3 at a call, an invoke or
/// a call with closure arguments, and a free of the root of `p` (`frees_at`).
pub open spec fn grp_invalidated_at(i: Instr, g: Map<Var, Group>, cg: CGroups, p: Group) -> bool {
    match i {
        Instr::Free { x } => p.root == x,
        _ => gs_invalidates(call_sgroups(i, g, cg), p),
    }
}

/// `invalidated_at(v, n)` for a reference `v`.
pub open spec fn invalidated_at_c(i: Instr, g: Map<Var, Group>, cg: CGroups, v: Var) -> bool {
    grp_invalidated_at(i, g, cg, g[v])
}

/// `invalidated_at(c, n)` for a closure value `c`: the node invalidates one
/// of its captured groups.
pub open spec fn cinvalidated_at(i: Instr, g: Map<Var, Group>, cg: CGroups, c: CVar) -> bool {
    exists|j: int| 0 <= j < cg[c].len() && #[trigger] grp_invalidated_at(i, g, cg, cg[c][j].0)
}

/// `rebound_at(c, n)` for a closure value `c`.
pub open spec fn cbinds(i: Instr, c: CVar) -> bool {
    match i {
        Instr::MkClosure { clo, .. } => clo == c,
        Instr::CopyClo { cdst, .. } => cdst == c,
        Instr::JoinClo { cdst, .. } => cdst == c,
        _ => false,
    }
}

/// `uses(v, n)` for a reference `v`: the uses of L2, the captured
/// references of a `MkClosure`, and the explicit arguments of an `Invoke`
/// and of a `CallClo`.
pub open spec fn uses_c(i: Instr, v: Var) -> bool {
    match i {
        Instr::MkClosure { caps, .. } => arg_uses(caps, v),
        Instr::Invoke { args, .. } => arg_uses(args, v),
        Instr::CallClo { args, .. } => arg_uses(args, v),
        _ => uses(i, v),
    }
}

/// `c` is one of the closure arguments.
pub open spec fn clo_arg(clos: Seq<CVar>, c: CVar) -> bool {
    exists|j: int| 0 <= j < clos.len() && #[trigger] clos[j] == c
}

/// `uses(c, n)` for a closure value `c`.
pub open spec fn cuses(i: Instr, c: CVar) -> bool {
    match i {
        Instr::Invoke { clo, .. } => clo == c,
        Instr::CallClo { clos, .. } => clo_arg(clos, c),
        Instr::CopyClo { csrc, .. } => csrc == c,
        Instr::JoinClo { cs, .. } => clo_arg(cs, c),
        _ => false,
    }
}

/// The `gen` vector of the checker for the reference `v`: the nodes that
/// invalidate `v` and do not rebind it (as `gen_eff_seq` of L2). A call
/// that returns a reference can invalidate the variable that it binds.
pub open spec fn gen_seq_c(cfg: Cfg, g: Map<Var, Group>, cg: CGroups, v: Var) -> Seq<bool> {
    Seq::new(cfg.len(), |n: int| invalidated_at_c(cfg[n].instr, g, cg, v) && !binds(cfg[n].instr, v))
}

/// The `kill` vector of the checker for the reference `v`.
pub open spec fn kill_seq_c(cfg: Cfg, v: Var) -> Seq<bool> {
    Seq::new(cfg.len(), |n: int| binds(cfg[n].instr, v))
}

/// The `gen` vector of the checker for the closure value `c`.
pub open spec fn cgen_seq(cfg: Cfg, g: Map<Var, Group>, cg: CGroups, c: CVar) -> Seq<bool> {
    Seq::new(cfg.len(), |n: int| cinvalidated_at(cfg[n].instr, g, cg, c))
}

/// The `kill` vector of the checker for the closure value `c`.
pub open spec fn ckill_seq(cfg: Cfg, c: CVar) -> Seq<bool> {
    Seq::new(cfg.len(), |n: int| cbinds(cfg[n].instr, c))
}

/// `invalid(v, n)` of the checker for the reference `v`.
pub open spec fn lfp_c(cfg: Cfg, g: Map<Var, Group>, cg: CGroups, v: Var, n: int) -> bool {
    spec_in_lfp(cfg_succ(cfg), gen_seq_c(cfg, g, cg, v), kill_seq_c(cfg, v), n)
}

/// `invalid(c, n)` of the checker for the closure value `c`.
pub open spec fn clfp(cfg: Cfg, g: Map<Var, Group>, cg: CGroups, c: CVar, n: int) -> bool {
    spec_in_lfp(cfg_succ(cfg), cgen_seq(cfg, g, cg, c), ckill_seq(cfg, c), n)
}

// ---------------------------------------------------------------------------
// Hypotheses: what the facts give
// ---------------------------------------------------------------------------

/// The static groups of each binding are the groups that the model gives.
/// An `Invoke` and a `CallClo` have no result (the two-node call), and an
/// `Invoke` is not one-shot.
pub open spec fn instr_groups_ok_c(i: Instr, g: Map<Var, Group>, cg: CGroups) -> bool {
    match i {
        Instr::MkClosure { clo, caps } => {
            &&& forall|k: int| 0 <= k < caps.len() ==> g.contains_key(#[trigger] caps[k].0)
            &&& cg.contains_key(clo)
            &&& cg[clo] == sarg_groups(g, caps)
        },
        Instr::CopyClo { cdst, csrc } => cg.contains_key(cdst) && cg.contains_key(csrc) && cg[cdst] == cg[csrc],
        Instr::Invoke { clo, args, ret, once } => {
            &&& ret is None
            &&& !once
            &&& cg.contains_key(clo)
            &&& forall|k: int| 0 <= k < args.len() ==> g.contains_key(#[trigger] args[k].0)
        },
        Instr::CallClo { args, clos, ret } => {
            &&& ret is None
            &&& forall|k: int| 0 <= k < args.len() ==> g.contains_key(#[trigger] args[k].0)
            &&& forall|j: int| 0 <= j < clos.len() ==> cg.contains_key(#[trigger] clos[j])
        },
        Instr::Alloc { .. } => true,
        Instr::Free { .. } => true,
        Instr::BorrowPath { dst, x, path } => g.contains_key(dst) && g[dst] == Group { root: x, path },
        _ => instr_groups_ok(i, g),
    }
}

/// Each label of each group fits into a step id.
pub open spec fn all_fit(gs: Seq<(Group, bool)>) -> bool {
    forall|k: int| 0 <= k < gs.len() ==> fits(#[trigger] gs[k].0.path)
}

/// The static facts with closure values.
pub open spec fn facts_ok_c(cfg: Cfg, g: Map<Var, Group>, cg: CGroups) -> bool {
    &&& cfg_wf(cfg)
    &&& forall|n: int| 0 <= n < cfg.len() ==> #[trigger] instr_groups_ok_c(cfg[n].instr, g, cg)
    &&& forall|v: Var| #[trigger] g.contains_key(v) ==> fits(g[v].path)
    &&& forall|c: CVar| #[trigger] cg.contains_key(c) ==> all_fit(cg[c])
}

/// W0301 accepts: no node uses a reference or a closure value in its fixpoint.
pub open spec fn w0301_ok_c(cfg: Cfg, g: Map<Var, Group>, cg: CGroups) -> bool {
    &&& forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses_c(cfg[n].instr, v) ==> !lfp_c(cfg, g, cg, v, n)
    &&& forall|n: int, c: CVar| 0 <= n < cfg.len() && #[trigger] cuses(cfg[n].instr, c) ==> !clfp(cfg, g, cg, c, n)
}

/// `bound_before_use` of L2 with the uses of `uses_c`.
pub open spec fn bound_before_use_c(cfg: Cfg, ss0: SState, g: Map<Var, Group>, unb: spec_fn(Var, int) -> bool) -> bool {
    &&& forall|v: Var|
        g.contains_key(v) && !(ss0.vars.contains_key(v) && ss0.vars[v] == g[v]) ==> #[trigger] unb(v, 0)
    &&& forall|v: Var, n: int, j: int|
        #![trigger unb(v, n), cfg[n].succs[j]]
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && unb(v, n) && !binds(cfg[n].instr, v) ==> unb(
            v,
            cfg[n].succs[j] as int,
        )
    &&& forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses_c(cfg[n].instr, v) ==> !unb(v, n)
}

/// `cunb(c, n)` covers each node where the closure value `c` can be
/// unbound, and no node uses `c` there.
pub open spec fn cbound_before_use(cfg: Cfg, ss0: SState, cg: CGroups, cunb: spec_fn(CVar, int) -> bool) -> bool {
    &&& forall|c: CVar|
        cg.contains_key(c) && !(ss0.clos.contains_key(c) && ss0.clos[c] == cg[c]) ==> #[trigger] cunb(c, 0)
    &&& forall|c: CVar, n: int, j: int|
        #![trigger cunb(c, n), cfg[n].succs[j]]
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && cunb(c, n) && !cbinds(cfg[n].instr, c) ==> cunb(
            c,
            cfg[n].succs[j] as int,
        )
    &&& forall|n: int, c: CVar| 0 <= n < cfg.len() && #[trigger] cuses(cfg[n].instr, c) ==> !cunb(c, n)
}

// ---------------------------------------------------------------------------
// The annotation of the checker result
// ---------------------------------------------------------------------------

/// The checker treats the reference `v` as valid at `n`.
pub open spec fn valid_c(cfg: Cfg, g: Map<Var, Group>, cg: CGroups, unb: spec_fn(Var, int) -> bool, v: Var, n: int) -> bool {
    g.contains_key(v) && !lfp_c(cfg, g, cg, v, n) && !unb(v, n)
}

/// The checker treats the closure value `c` as valid at `n`.
pub open spec fn cvalid(cfg: Cfg, g: Map<Var, Group>, cg: CGroups, cunb: spec_fn(CVar, int) -> bool, c: CVar, n: int) -> bool {
    cg.contains_key(c) && !clfp(cfg, g, cg, c, n) && !cunb(c, n)
}

/// The annotation of the checker result: the locals `ls`, the valid
/// references and the valid closure values, with their static groups.
pub open spec fn lfp_ann_c(
    cfg: Cfg,
    ls: Seq<Set<Local>>,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
) -> Seq<SState> {
    Seq::new(
        cfg.len(),
        |n: int|
            SState {
                locals: ls[n],
                vars: Map::new(g.dom().filter(|v: Var| valid_c(cfg, g, cg, unb, v, n)), |v: Var| g[v]),
                clos: Map::new(cg.dom().filter(|c: CVar| cvalid(cfg, g, cg, cunb, c, n)), |c: CVar| cg[c]),
            },
    )
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// A step of the fixpoint: from a `gen` node, or from a node of the fixpoint
/// that does not `kill`.
pub proof fn lemma_in_lfp_step(cfg: Cfg, gen: Seq<bool>, kill: Seq<bool>, n: int, j: int)
    requires
        cfg_wf(cfg),
        gen.len() == cfg.len(),
        kill.len() == cfg.len(),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
        gen[n] || (spec_in_lfp(cfg_succ(cfg), gen, kill, n) && !kill[n]),
    ensures
        spec_in_lfp(cfg_succ(cfg), gen, kill, cfg[n].succs[j] as int),
{
    lemma_cfg_succ(cfg, gen, kill);
    lemma_step_sound(cfg_succ(cfg), gen, kill, n, j);
    assert(cfg_succ(cfg)[n][j] as int == cfg[n].succs[j] as int);
}

/// A reference that is valid after an edge, at a node that does not rebind
/// it, was valid before, and the node does not invalidate it.
pub proof fn lemma_valid_pred_c(
    cfg: Cfg,
    ss0: SState,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    v: Var,
    n: int,
    j: int,
)
    requires
        cfg_wf(cfg),
        bound_before_use_c(cfg, ss0, g, unb),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
        valid_c(cfg, g, cg, unb, v, cfg[n].succs[j] as int),
        !binds(cfg[n].instr, v),
    ensures
        valid_c(cfg, g, cg, unb, v, n),
        !invalidated_at_c(cfg[n].instr, g, cg, v),
{
    let gen = gen_seq_c(cfg, g, cg, v);
    let kill = kill_seq_c(cfg, v);
    if invalidated_at_c(cfg[n].instr, g, cg, v) || lfp_c(cfg, g, cg, v, n) {
        assert(gen[n] == (invalidated_at_c(cfg[n].instr, g, cg, v) && !binds(cfg[n].instr, v)));
        assert(kill[n] == binds(cfg[n].instr, v));
        lemma_in_lfp_step(cfg, gen, kill, n, j);
    }
    if unb(v, n) {
        assert(unb(v, cfg[n].succs[j] as int));
    }
}

/// The same for a closure value.
pub proof fn lemma_cvalid_pred(
    cfg: Cfg,
    ss0: SState,
    g: Map<Var, Group>,
    cg: CGroups,
    cunb: spec_fn(CVar, int) -> bool,
    c: CVar,
    n: int,
    j: int,
)
    requires
        cfg_wf(cfg),
        cbound_before_use(cfg, ss0, cg, cunb),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
        cvalid(cfg, g, cg, cunb, c, cfg[n].succs[j] as int),
        !cbinds(cfg[n].instr, c),
    ensures
        cvalid(cfg, g, cg, cunb, c, n),
        !cinvalidated_at(cfg[n].instr, g, cg, c),
{
    let gen = cgen_seq(cfg, g, cg, c);
    let kill = ckill_seq(cfg, c);
    if cinvalidated_at(cfg[n].instr, g, cg, c) || clfp(cfg, g, cg, c, n) {
        assert(gen[n] == cinvalidated_at(cfg[n].instr, g, cg, c));
        assert(kill[n] == cbinds(cfg[n].instr, c));
        lemma_in_lfp_step(cfg, gen, kill, n, j);
    }
    if cunb(c, n) {
        assert(cunb(c, cfg[n].succs[j] as int));
    }
}

/// `cat_clos` only reads the closure values of `cs`.
pub proof fn lemma_cat_clos_eq(m1: CGroups, m2: CGroups, cs: Seq<CVar>)
    requires
        forall|j: int| 0 <= j < cs.len() ==> m1[#[trigger] cs[j]] == m2[cs[j]],
    ensures
        cat_clos(m1, cs) == cat_clos(m2, cs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let init = cs.drop_last();
        assert forall|j: int| 0 <= j < init.len() implies m1[#[trigger] init[j]] == m2[init[j]] by {
            assert(init[j] == cs[j]);
        }
        lemma_cat_clos_eq(m1, m2, init);
        assert(m1[cs[cs.len() - 1]] == m2[cs[cs.len() - 1]]);
    }
}

/// Two lists of groups that fit give a list that fits.
pub proof fn lemma_all_fit_concat(a: Seq<(Group, bool)>, b: Seq<(Group, bool)>)
    requires
        all_fit(a),
        all_fit(b),
    ensures
        all_fit(a + b),
{
    assert forall|k: int| 0 <= k < (a + b).len() implies fits(#[trigger] (a + b)[k].0.path) by {
        if k < a.len() {
            assert((a + b)[k] == a[k]);
        } else {
            assert((a + b)[k] == b[k - a.len()]);
        }
    }
}

/// The captured groups of closure values that fit, one list after the
/// other, fit.
pub proof fn lemma_cat_clos_fit(cg: CGroups, cs: Seq<CVar>)
    requires
        forall|c: CVar| #[trigger] cg.contains_key(c) ==> all_fit(cg[c]),
        forall|j: int| 0 <= j < cs.len() ==> cg.contains_key(#[trigger] cs[j]),
    ensures
        all_fit(cat_clos(cg, cs)),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let init = cs.drop_last();
        assert forall|j: int| 0 <= j < init.len() implies cg.contains_key(#[trigger] init[j]) by {
            assert(init[j] == cs[j]);
        }
        lemma_cat_clos_fit(cg, init);
        assert(cg.contains_key(cs[cs.len() - 1]));
        lemma_all_fit_concat(cat_clos(cg, init), cg[cs.last()]);
    } else {
        assert(all_fit(cat_clos(cg, cs)));
    }
}

/// Rule 3 on a list of groups that fit is the B1 kill rule.
pub proof fn lemma_gs_invalidates(gs: Seq<(Group, bool)>, p: Group)
    requires
        all_fit(gs),
        fits(p.path),
    ensures
        gs_invalidates(gs, p) == killed(gs, p),
{
    if gs_invalidates(gs, p) {
        let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] grp_invalidates(gs[k].0, p);
        assert(fits(gs[k].0.path));
        lemma_grp_invalidates(gs[k].0, p);
        assert(crate::model::strict_child(p, gs[k].0));
    }
    if killed(gs, p) {
        let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] crate::model::strict_child(p, gs[k].0);
        assert(fits(gs[k].0.path));
        lemma_grp_invalidates(gs[k].0, p);
        assert(grp_invalidates(gs[k].0, p));
    }
}

/// The argument groups of the static map fit.
pub proof fn lemma_sarg_fit(g: Map<Var, Group>, args: Seq<(Var, bool)>)
    requires
        forall|v: Var| #[trigger] g.contains_key(v) ==> fits(g[v].path),
        forall|k: int| 0 <= k < args.len() ==> g.contains_key(#[trigger] args[k].0),
    ensures
        all_fit(sarg_groups(g, args)),
{
    let gs = sarg_groups(g, args);
    assert forall|k: int| 0 <= k < gs.len() implies fits(#[trigger] gs[k].0.path) by {
        assert(g.contains_key(args[k].0));
    }
}

/// At a call-like node whose explicit arguments and closure values are
/// valid in `an` with their static groups, the groups of the model are
/// `call_sgroups`, they fit, and the model state after the node is the
/// state after a call with these groups.
pub proof fn lemma_call_groups(an: SState, i: Instr, g: Map<Var, Group>, cg: CGroups)
    requires
        i is Call || i is Invoke || i is CallClo,
        instr_groups_ok_c(i, g, cg),
        forall|v: Var| #[trigger] g.contains_key(v) ==> fits(g[v].path),
        forall|c: CVar| #[trigger] cg.contains_key(c) ==> all_fit(cg[c]),
        forall|v: Var| #[trigger] uses_c(i, v) ==> an.vars.contains_key(v) && an.vars[v] == g[v],
        forall|c: CVar| #[trigger] cuses(i, c) ==> an.clos.contains_key(c) && an.clos[c] == cg[c],
    ensures
        all_fit(call_sgroups(i, g, cg)),
        post(an, i) == crate::model::post_call(an, call_sgroups(i, g, cg), match i {
            Instr::Call { ret, .. } => ret,
            _ => None,
        }),
{
    match i {
        Instr::Call { args, ret } => {
            assert forall|k: int| 0 <= k < args.len() implies an.vars.contains_key(#[trigger] args[k].0)
                && an.vars[args[k].0] == g[args[k].0] by {
                assert(uses_c(i, args[k].0));
            }
            lemma_arg_groups(an, g, args);
            lemma_sarg_fit(g, args);
        },
        Instr::Invoke { clo, args, ret, once } => {
            assert forall|k: int| 0 <= k < args.len() implies an.vars.contains_key(#[trigger] args[k].0)
                && an.vars[args[k].0] == g[args[k].0] by {
                assert(uses_c(i, args[k].0));
            }
            lemma_arg_groups(an, g, args);
            lemma_sarg_fit(g, args);
            assert(cuses(i, clo));
            lemma_all_fit_concat(sarg_groups(g, args), cg[clo]);
            assert(invoke_groups(an, clo, args) == call_sgroups(i, g, cg));
            assert(crate::model::consume_s(an, clo, once) == an);
        },
        Instr::CallClo { args, clos, ret } => {
            assert forall|k: int| 0 <= k < args.len() implies an.vars.contains_key(#[trigger] args[k].0)
                && an.vars[args[k].0] == g[args[k].0] by {
                assert(uses_c(i, args[k].0));
            }
            lemma_arg_groups(an, g, args);
            lemma_sarg_fit(g, args);
            assert forall|j: int| 0 <= j < clos.len() implies an.clos[#[trigger] clos[j]] == cg[clos[j]] by {
                assert(clo_arg(clos, clos[j]));
                assert(cuses(i, clos[j]));
            }
            lemma_cat_clos_eq(an.clos, cg, clos);
            lemma_cat_clos_fit(cg, clos);
            lemma_all_fit_concat(sarg_groups(g, args), cat_clos(cg, clos));
            assert(hcall_groups(an, args, clos) == call_sgroups(i, g, cg));
        },
        _ => {},
    }
}

/// The valid items of the annotation.
pub proof fn lemma_ann_c(
    cfg: Cfg,
    ls: Seq<Set<Local>>,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    n: int,
)
    requires
        0 <= n < cfg.len(),
    ensures
        lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].locals == ls[n],
        forall|v: Var| #[trigger] lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].vars.contains_key(v) == valid_c(cfg, g, cg, unb, v, n),
        forall|v: Var| #[trigger] lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].vars.contains_key(v) ==> lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].vars[v] == g[v],
        forall|c: CVar| #[trigger] lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].clos.contains_key(c) == cvalid(cfg, g, cg, cunb, c, n),
        forall|c: CVar| #[trigger] lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].clos.contains_key(c) ==> lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].clos[c] == cg[c],
{
}

/// The hypotheses of one node `n` for the annotation.
pub open spec fn node_hyps(
    cfg: Cfg,
    ss0: SState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
) -> bool {
    &&& facts_ok_c(cfg, g, cg)
    &&& locals_ok(cfg, ss0, ls)
    &&& w0301_ok_c(cfg, g, cg)
    &&& bound_before_use_c(cfg, ss0, g, unb)
    &&& cbound_before_use(cfg, ss0, cg, cunb)
}

/// The items that the instruction at `n` uses are valid in the annotation
/// at `n`, with their static groups.
pub proof fn lemma_used_valid(
    cfg: Cfg,
    ss0: SState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    n: int,
)
    requires
        node_hyps(cfg, ss0, ls, g, cg, unb, cunb),
        0 <= n < cfg.len(),
    ensures
        forall|v: Var| #[trigger] uses_c(cfg[n].instr, v) && g.contains_key(v) ==> lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].vars.contains_key(v)
            && lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].vars[v] == g[v],
        forall|c: CVar| #[trigger] cuses(cfg[n].instr, c) && cg.contains_key(c) ==> lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].clos.contains_key(c)
            && lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n].clos[c] == cg[c],
{
    lemma_ann_c(cfg, ls, g, cg, unb, cunb, n);
}

/// Each item that the instruction uses has a static group.
pub proof fn lemma_used_in_g(i: Instr, g: Map<Var, Group>, cg: CGroups)
    requires
        instr_groups_ok_c(i, g, cg),
    ensures
        forall|v: Var| #[trigger] uses_c(i, v) ==> g.contains_key(v),
        forall|c: CVar| #[trigger] cuses(i, c) ==> cg.contains_key(c),
{
    assert forall|v: Var| #[trigger] uses_c(i, v) implies g.contains_key(v) by {
        match i {
            Instr::MkClosure { caps, .. } => {
                let k = choose|k: int| 0 <= k < caps.len() && #[trigger] caps[k].0 == v;
            },
            Instr::Invoke { args, .. } => {
                let k = choose|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v;
            },
            Instr::CallClo { args, .. } => {
                let k = choose|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v;
            },
            Instr::Call { args, .. } => {
                let k = choose|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v;
            },
            _ => {},
        }
    }
    assert forall|c: CVar| #[trigger] cuses(i, c) implies cg.contains_key(c) by {
        if let Instr::CallClo { clos, .. } = i {
            let j = choose|j: int| 0 <= j < clos.len() && #[trigger] clos[j] == c;
        }
    }
}

// ---------------------------------------------------------------------------
// Soundness: the checker result is an accepted model annotation
// ---------------------------------------------------------------------------

/// The reference part of the edge condition.
pub proof fn lemma_edge_vars_c(
    cfg: Cfg,
    ss0: SState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    n: int,
    j: int,
)
    requires
        node_hyps(cfg, ss0, ls, g, cg, unb, cunb),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
    ensures
        lfp_ann_c(cfg, ls, g, cg, unb, cunb)[cfg[n].succs[j] as int].vars.submap_of(
            post(lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n], cfg[n].instr).vars,
        ),
{
    let a = lfp_ann_c(cfg, ls, g, cg, unb, cunb);
    let m = cfg[n].succs[j] as int;
    let i = cfg[n].instr;
    let an = a[n];
    let p = post(an, i);
    assert(m < cfg.len());
    lemma_ann_c(cfg, ls, g, cg, unb, cunb, n);
    lemma_ann_c(cfg, ls, g, cg, unb, cunb, m);
    lemma_used_valid(cfg, ss0, ls, g, cg, unb, cunb, n);
    assert(instr_groups_ok_c(i, g, cg));
    lemma_used_in_g(i, g, cg);
    assert forall|v: Var| #[trigger] a[m].vars.dom().contains(v) implies p.vars.dom().contains(v) && a[m].vars[v]
        == p.vars[v] by {
        assert(a[m].vars.contains_key(v));
        assert(valid_c(cfg, g, cg, unb, v, m));
        if !binds(i, v) {
            lemma_valid_pred_c(cfg, ss0, g, cg, unb, v, n, j);
            assert(an.vars.contains_key(v));
        }
        match i {
            Instr::Borrow { dst, x } => {},
            Instr::Child { dst, src, label } => {
                if binds(i, v) {
                    assert(uses_c(i, src));
                }
            },
            Instr::Copy { dst, src } => {
                assert(uses_c(i, src));
            },
            Instr::Call { .. } => {
                lemma_call_groups(an, i, g, cg);
                let gs = call_sgroups(i, g, cg);
                if !binds(i, v) {
                    lemma_gs_invalidates(gs, g[v]);
                    assert(!killed(gs, an.vars[v]));
                }
            },
            Instr::Invoke { .. } => {
                lemma_call_groups(an, i, g, cg);
                let gs = call_sgroups(i, g, cg);
                lemma_gs_invalidates(gs, g[v]);
                assert(!killed(gs, an.vars[v]));
            },
            Instr::CallClo { .. } => {
                lemma_call_groups(an, i, g, cg);
                let gs = call_sgroups(i, g, cg);
                lemma_gs_invalidates(gs, g[v]);
                assert(!killed(gs, an.vars[v]));
            },
            Instr::Free { x } => {
                assert(g[v].root != x);
            },
            _ => {},
        }
    }
}

/// The closure part of the edge condition.
pub proof fn lemma_edge_clos_c(
    cfg: Cfg,
    ss0: SState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    n: int,
    j: int,
)
    requires
        node_hyps(cfg, ss0, ls, g, cg, unb, cunb),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
    ensures
        lfp_ann_c(cfg, ls, g, cg, unb, cunb)[cfg[n].succs[j] as int].clos.submap_of(
            post(lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n], cfg[n].instr).clos,
        ),
{
    let a = lfp_ann_c(cfg, ls, g, cg, unb, cunb);
    let m = cfg[n].succs[j] as int;
    let i = cfg[n].instr;
    let an = a[n];
    let p = post(an, i);
    assert(m < cfg.len());
    lemma_ann_c(cfg, ls, g, cg, unb, cunb, n);
    lemma_ann_c(cfg, ls, g, cg, unb, cunb, m);
    lemma_used_valid(cfg, ss0, ls, g, cg, unb, cunb, n);
    assert(instr_groups_ok_c(i, g, cg));
    lemma_used_in_g(i, g, cg);
    assert forall|c: CVar| #[trigger] a[m].clos.dom().contains(c) implies p.clos.dom().contains(c) && a[m].clos[c]
        == p.clos[c] by {
        assert(a[m].clos.contains_key(c));
        assert(cvalid(cfg, g, cg, cunb, c, m));
        if !cbinds(i, c) {
            lemma_cvalid_pred(cfg, ss0, g, cg, cunb, c, n, j);
            assert(an.clos.contains_key(c));
            assert(an.clos[c] == cg[c]);
        }
        match i {
            Instr::MkClosure { clo, caps } => {
                if c == clo {
                    assert forall|k: int| 0 <= k < caps.len() implies an.vars.contains_key(#[trigger] caps[k].0)
                        && an.vars[caps[k].0] == g[caps[k].0] by {
                        assert(uses_c(i, caps[k].0));
                    }
                    lemma_arg_groups(an, g, caps);
                }
            },
            Instr::CopyClo { cdst, csrc } => {
                if c == cdst {
                    assert(cuses(i, csrc));
                }
            },
            Instr::Call { .. } | Instr::Invoke { .. } | Instr::CallClo { .. } => {
                lemma_call_groups(an, i, g, cg);
                let gs = call_sgroups(i, g, cg);
                assert(!caps_killed(gs, an.clos[c])) by {
                    if caps_killed(gs, an.clos[c]) {
                        let k = choose|k: int| 0 <= k < cg[c].len() && killed(gs, #[trigger] cg[c][k].0);
                        assert(all_fit(cg[c]));
                        assert(fits(cg[c][k].0.path));
                        lemma_gs_invalidates(gs, cg[c][k].0);
                        assert(grp_invalidated_at(i, g, cg, cg[c][k].0));
                    }
                }
            },
            Instr::Free { x } => {
                assert forall|k: int| 0 <= k < an.clos[c].len() implies (#[trigger] an.clos[c][k]).0.root != x by {
                    if cg[c][k].0.root == x {
                        assert(grp_invalidated_at(i, g, cg, cg[c][k].0));
                    }
                }
            },
            _ => {},
        }
    }
}

/// The annotation passes `instr_ok` at node `n`.
pub proof fn lemma_node_ok_c(
    cfg: Cfg,
    ss0: SState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    n: int,
)
    requires
        node_hyps(cfg, ss0, ls, g, cg, unb, cunb),
        0 <= n < cfg.len(),
    ensures
        instr_ok(lfp_ann_c(cfg, ls, g, cg, unb, cunb)[n], cfg[n].instr),
{
    let a = lfp_ann_c(cfg, ls, g, cg, unb, cunb);
    let i = cfg[n].instr;
    lemma_ann_c(cfg, ls, g, cg, unb, cunb, n);
    lemma_used_valid(cfg, ss0, ls, g, cg, unb, cunb, n);
    assert(instr_groups_ok_c(i, g, cg));
    lemma_used_in_g(i, g, cg);
    match i {
        Instr::Borrow { x, .. } => {
            assert(locals_ok(cfg, ss0, ls));
        },
        Instr::BorrowPath { x, .. } => {
            assert(locals_ok(cfg, ss0, ls));
        },
        Instr::Child { src, .. } => {
            assert(uses_c(i, src));
        },
        Instr::Read { src, .. } => {
            assert(uses_c(i, src));
        },
        Instr::Write { src, .. } => {
            assert(uses_c(i, src));
        },
        Instr::Call { args, ret } => {
            assert forall|k: int| 0 <= k < args.len() implies a[n].vars.contains_key(#[trigger] args[k].0)
                && a[n].vars[args[k].0] == g[args[k].0] by {
                assert(uses_c(i, args[k].0));
            }
            lemma_arg_groups(a[n], g, args);
        },
        Instr::MkClosure { caps, .. } => {
            assert forall|k: int| 0 <= k < caps.len() implies a[n].vars.contains_key(#[trigger] caps[k].0) by {
                assert(uses_c(i, caps[k].0));
            }
        },
        Instr::Invoke { clo, args, .. } => {
            assert(cuses(i, clo));
            assert forall|k: int| 0 <= k < args.len() implies a[n].vars.contains_key(#[trigger] args[k].0) by {
                assert(uses_c(i, args[k].0));
            }
        },
        Instr::CallClo { args, clos, .. } => {
            assert forall|k: int| 0 <= k < args.len() implies a[n].vars.contains_key(#[trigger] args[k].0) by {
                assert(uses_c(i, args[k].0));
            }
            assert forall|k: int| 0 <= k < clos.len() implies a[n].clos.contains_key(#[trigger] clos[k]) by {
                assert(clo_arg(clos, clos[k]));
                assert(cuses(i, clos[k]));
            }
        },
        Instr::Alloc { .. } => {
            assert(locals_ok(cfg, ss0, ls));
        },
        Instr::Free { .. } => {
            assert(locals_ok(cfg, ss0, ls));
        },
        _ => {},
    }
}

/// **Soundness of the fixpoint with closure values (L2-clo).** If the
/// static facts hold, W0301 accepts each reference and each closure value,
/// and each one is bound before each use, then the annotation of the
/// checker result passes the B1 checker.
pub proof fn thm_lfp_annotation_checks_c(
    cfg: Cfg,
    ss0: SState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
)
    requires
        facts_ok_c(cfg, g, cg),
        locals_ok(cfg, ss0, ls),
        w0301_ok_c(cfg, g, cg),
        bound_before_use_c(cfg, ss0, g, unb),
        cbound_before_use(cfg, ss0, cg, cunb),
    ensures
        cfg_check(cfg, ss0, lfp_ann_c(cfg, ls, g, cg, unb, cunb)),
{
    let a = lfp_ann_c(cfg, ls, g, cg, unb, cunb);
    lemma_ann_c(cfg, ls, g, cg, unb, cunb, 0);
    assert forall|v: Var| #[trigger] a[0].vars.dom().contains(v) implies ss0.vars.dom().contains(v) && a[0].vars[v]
        == ss0.vars[v] by {
        assert(a[0].vars.contains_key(v));
        assert(!unb(v, 0));
    }
    assert forall|c: CVar| #[trigger] a[0].clos.dom().contains(c) implies ss0.clos.dom().contains(c) && a[0].clos[c]
        == ss0.clos[c] by {
        assert(a[0].clos.contains_key(c));
        assert(!cunb(c, 0));
    }
    assert(sub_state(a[0], ss0));
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_ok(a[n], cfg[n].instr) by {
        lemma_node_ok_c(cfg, ss0, ls, g, cg, unb, cunb, n);
    }
    assert forall|n: int, j: int| 0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() implies #[trigger] cfg[n].succs[j]
        < cfg.len() && sub_state(a[cfg[n].succs[j] as int], post(a[n], cfg[n].instr)) by {
        let m = cfg[n].succs[j] as int;
        lemma_ann_c(cfg, ls, g, cg, unb, cunb, n);
        lemma_ann_c(cfg, ls, g, cg, unb, cunb, m);
        lemma_post_locals(a[n], cfg[n].instr);
        assert(a[m].locals == post(a[n], cfg[n].instr).locals) by {
            assert(locals_ok(cfg, ss0, ls));
            assert(post(a[n], cfg[n].instr).locals == crate::dataflow_link::next_locals(a[n].locals, cfg[n].instr)) by {
                match cfg[n].instr {
                    Instr::CopyClo { .. } => {},
                    Instr::CallClo { .. } => {},
                    _ => {},
                }
            }
        }
        lemma_edge_vars_c(cfg, ss0, ls, g, cg, unb, cunb, n, j);
        lemma_edge_clos_c(cfg, ss0, ls, g, cg, unb, cunb, n, j);
    }
}

/// **W0301 is sound on B1 CFGs with closure values (L2-clo).** With
/// `MkClosure`, `Invoke`, `CopyClo`, `CallClo`, `Alloc` and `Free`: if the
/// checker accepts each reference and each closure value, no run that
/// follows the CFG edges has UB (an invoke of a dead closure value, or a
/// closure argument with a dead capture, included).
pub proof fn thm_w0301_no_ub_c(
    cfg: Cfg,
    ss0: SState,
    ls: Seq<Set<Local>>,
    g: Map<Var, Group>,
    cg: CGroups,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        facts_ok_c(cfg, g, cg),
        locals_ok(cfg, ss0, ls),
        w0301_ok_c(cfg, g, cg),
        bound_before_use_c(cfg, ss0, g, unb),
        cbound_before_use(cfg, ss0, cg, cunb),
        inv(trace[0], ss0),
        is_cfg_trace(cfg, path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], cfg[path[k] as int].instr),
{
    thm_lfp_annotation_checks_c(cfg, ss0, ls, g, cg, unb, cunb);
    cfg_soundness(cfg, ss0, lfp_ann_c(cfg, ls, g, cg, unb, cunb), path, trace);
}

} // verus!
