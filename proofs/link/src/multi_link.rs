//! # L2-multi. Dataflow with a set of places for each reference
//!
//! L2-clo (`clo_link.rs`) gives each reference one static group (`g`) and
//! each closure value one static group for each captured reference (`cg`).
//! The Weft checker gives each reference a set of places (`points_into`),
//! and a reference can point into one of them: for example after a join of
//! two borrows of different locals. Rule 3 then invalidates the reference
//! if a mutable argument, with one of its places, invalidates one of the
//! places of the reference.
//!
//! This file proves the result of L2-clo for static maps of group sets
//! (`g: Map<Var, ISet<Group>>`, and `cg` with a set for each captured
//! reference) on the B1m model (`proofs/borrowing/src/multi.rs`):
//!
//! * `thm_lfp_annotation_checks_m`: if the facts hold, W0301 accepts and
//!   each reference and closure value is bound before each use, the
//!   annotation that keeps an item valid exactly outside its fixpoint (and
//!   outside `unb`), with all its static groups, passes `cfg_check_m`.
//! * `thm_w0301_no_ub_m`: with `cfg_soundness_m`, no run of such a CFG has
//!   UB, from each start state that selects the start state of the checker.
//!
//! The fragment is the fragment of L2-clo: `Borrow`, `BorrowPath`,
//! `Child`, `Copy`, `Read`, `Write`, `Call` (with a result, also in the
//! `in` form), `Alloc`, `Free`, `MkClosure`, `CopyClo`, `Invoke` (with a
//! result, also below a captured set) and `CallClo` with no result.

use vstd::prelude::*;
use crate::dataflow::{spec_in_lfp, lemma_step_sound};
use crate::model::{Instr, SState, Group, Var, CVar, Local, DState, strict_child, ub, cat_clos, anchor_group};
use crate::cfg::{Cfg, is_cfg_trace};
use crate::soundness::inv;
use crate::multi::{
    MState, sel, sub_m, sub_seq_m, cfg_check_m, instr_ok_m, post_m, post_call_m, killed_m, caps_killed_m, arg_sets,
    killed_mo, is_own, arg_vars, ret_ok_m, child_set, ext_set, hcall_sets, invoke_sets, consume_m, anchor_set, cfg_soundness_m,
    clo_sub, sub_w, wide_ok, cfg_check_w, cfg_soundness_w, lemma_sub_m_w,
};
use crate::dataflow_link::{
    grp_invalidates, fits, lemma_grp_invalidates, cfg_wf, cfg_succ, lemma_cfg_succ, binds, uses, arg_uses, locals_ok,
    next_locals,
};
use crate::clo_link::{cbinds, uses_c, cuses, clo_arg, kill_seq_c, ckill_seq};

verus! {

/// The static captured group sets of each closure value, with the modes.
pub type CSets = Map<CVar, Seq<(ISet<Group>, bool)>>;

// ---------------------------------------------------------------------------
// The facts with sets of groups
// ---------------------------------------------------------------------------

/// The group sets of the arguments, from the static map.
pub open spec fn sarg_sets(g: Map<Var, ISet<Group>>, args: Seq<(Var, bool)>) -> Seq<(ISet<Group>, bool)> {
    Seq::new(args.len(), |k: int| (g[args[k].0], args[k].1))
}

/// The static group sets that a call passes: the explicit arguments, then
/// the captured sets of the invoked closure value or of the closure
/// arguments.
pub open spec fn call_ssets(i: Instr, g: Map<Var, ISet<Group>>, cg: CSets) -> Seq<(ISet<Group>, bool)> {
    match i {
        Instr::Call { args, .. } => sarg_sets(g, args),
        Instr::Invoke { clo, args, .. } => sarg_sets(g, args) + cg[clo],
        Instr::CallClo { args, clos, .. } => sarg_sets(g, args) + cat_clos(cg, clos),
        _ => Seq::empty(),
    }
}

/// The variables of the explicit arguments of a call-like instruction.
pub open spec fn call_vars(i: Instr) -> Seq<Var> {
    match i {
        Instr::Call { args, .. } => arg_vars(args),
        Instr::Invoke { args, .. } => arg_vars(args),
        Instr::CallClo { args, .. } => arg_vars(args),
        _ => Seq::empty(),
    }
}

/// Rule 3 on sets for the reference `own` (`None` for a captured reference
/// of a closure value): a mutable argument that is not `own` itself, with
/// one of its groups, invalidates the place `p`. `vs` are the variables of
/// the explicit arguments (rule 4 of W0301: a change through a reference
/// leaves it valid).
pub open spec fn gs_invalidates_m(gs: Seq<(ISet<Group>, bool)>, vs: Seq<Var>, own: Option<Var>, p: Group) -> bool {
    exists|k: int, m: Group|
        #![trigger gs[k], grp_invalidates(m, p)]
        0 <= k < gs.len() && gs[k].1 && !is_own(vs, own, k) && gs[k].0.contains(m) && grp_invalidates(m, p)
}

/// The instruction invalidates the place `p` of `own`: rule 3 at a call,
/// an invoke or a call with closure arguments, and a free of the root of
/// `p`.
pub open spec fn grp_invalidated_at_m(i: Instr, g: Map<Var, ISet<Group>>, cg: CSets, own: Option<Var>, p: Group) -> bool {
    match i {
        Instr::Free { x } => p.root == x,
        _ => gs_invalidates_m(call_ssets(i, g, cg), call_vars(i), own, p),
    }
}

/// The instruction invalidates one of the places of the set `s` of `own`.
pub open spec fn set_invalidated_at(i: Instr, g: Map<Var, ISet<Group>>, cg: CSets, own: Option<Var>, s: ISet<Group>) -> bool {
    exists|p: Group| #[trigger] s.contains(p) && grp_invalidated_at_m(i, g, cg, own, p)
}

/// `invalidated_at(v, n)` for a reference `v`: one of its places.
pub open spec fn invalidated_at_m(i: Instr, g: Map<Var, ISet<Group>>, cg: CSets, v: Var) -> bool {
    set_invalidated_at(i, g, cg, Some(v), g[v])
}

/// `invalidated_at(c, n)` for a closure value `c`: one place of one of its
/// captured references.
pub open spec fn cinvalidated_at_m(i: Instr, g: Map<Var, ISet<Group>>, cg: CSets, c: CVar) -> bool {
    exists|j: int| 0 <= j < cg[c].len() && #[trigger] set_invalidated_at(i, g, cg, None, cg[c][j].0)
}

/// The `gen` vector of the checker for the reference `v`: the nodes that
/// invalidate `v` and do not rebind it.
pub open spec fn gen_seq_m(cfg: Cfg, g: Map<Var, ISet<Group>>, cg: CSets, v: Var) -> Seq<bool> {
    Seq::new(cfg.len(), |n: int| invalidated_at_m(cfg[n].instr, g, cg, v) && !binds(cfg[n].instr, v))
}

/// The `gen` vector of the checker for the closure value `c`.
pub open spec fn cgen_seq_m(cfg: Cfg, g: Map<Var, ISet<Group>>, cg: CSets, c: CVar) -> Seq<bool> {
    Seq::new(cfg.len(), |n: int| cinvalidated_at_m(cfg[n].instr, g, cg, c))
}

/// `invalid(v, n)` of the checker for the reference `v`.
pub open spec fn lfp_m(cfg: Cfg, g: Map<Var, ISet<Group>>, cg: CSets, v: Var, n: int) -> bool {
    spec_in_lfp(cfg_succ(cfg), gen_seq_m(cfg, g, cg, v), kill_seq_c(cfg, v), n)
}

/// `invalid(c, n)` of the checker for the closure value `c`.
pub open spec fn clfp_m(cfg: Cfg, g: Map<Var, ISet<Group>>, cg: CSets, c: CVar, n: int) -> bool {
    spec_in_lfp(cfg_succ(cfg), cgen_seq_m(cfg, g, cg, c), ckill_seq(cfg, c), n)
}

// ---------------------------------------------------------------------------
// Hypotheses: what the facts give
// ---------------------------------------------------------------------------

/// The static groups of each binding include each group that the
/// instruction can give it. A `CallClo` has no result, an `Invoke` is not
/// one-shot, and the result of an `Invoke` is below one of its arguments
/// (the explicit arguments, then the captured sets). The captured sets of a
/// closure value that the instruction binds cover the sets that it gives,
/// and they are the same sets if the closure value is not wide (`w`,
/// `clo_sub`). The instruction keeps the wide closure values apart
/// (`wide_ok`).
pub open spec fn instr_groups_ok_m(i: Instr, g: Map<Var, ISet<Group>>, cg: CSets, w: Set<CVar>) -> bool {
    &&& wide_ok(i, w)
    &&& match i {
        Instr::Borrow { dst, x } => g.contains_key(dst) && g[dst].contains(Group { root: x, path: Seq::empty() }),
        Instr::BorrowPath { dst, x, path } => g.contains_key(dst) && g[dst].contains(Group { root: x, path }),
        Instr::Child { dst, src, label } => g.contains_key(dst) && g.contains_key(src) && child_set(
            g[src],
            label,
        ).subset_of(g[dst]),
        Instr::Copy { dst, src } => g.contains_key(dst) && g.contains_key(src) && g[src].subset_of(g[dst]),
        Instr::Load { dst, src, held } => {
            &&& g.contains_key(dst)
            &&& g.contains_key(src)
            &&& g.contains_key(held)
            &&& g[held].subset_of(g[dst])
        },
        Instr::Read { src, .. } => g.contains_key(src),
        Instr::Write { src, .. } => g.contains_key(src),
        Instr::Call { args, ret } => {
            &&& forall|k: int| 0 <= k < args.len() ==> g.contains_key(#[trigger] args[k].0)
            &&& ret_ok_m(sarg_sets(g, args), arg_vars(args), ret)
            &&& match ret {
                None => true,
                Some(r) => r.arg < args.len() && g.contains_key(r.dst) && ext_set(
                    g[args[r.arg as int].0],
                    r.path,
                ).subset_of(g[r.dst]),
            }
        },
        Instr::MkClosure { clo, caps } => {
            &&& forall|k: int| 0 <= k < caps.len() ==> g.contains_key(#[trigger] caps[k].0)
            &&& cg.contains_key(clo)
            &&& clo_sub(cg[clo], sarg_sets(g, caps), w.contains(clo))
        },
        Instr::CopyClo { cdst, csrc } => cg.contains_key(cdst) && cg.contains_key(csrc) && clo_sub(
            cg[cdst],
            cg[csrc],
            w.contains(cdst),
        ),
        Instr::JoinClo { cdst, cs } => {
            &&& cg.contains_key(cdst)
            &&& forall|j: int| 0 <= j < cs.len() ==> cg.contains_key(#[trigger] cs[j])
            &&& clo_sub(cg[cdst], cat_clos(cg, cs), w.contains(cdst))
        },
        Instr::Invoke { clo, args, ret, once } => {
            &&& !once
            &&& cg.contains_key(clo)
            &&& forall|k: int| 0 <= k < args.len() ==> g.contains_key(#[trigger] args[k].0)
            &&& ret_ok_m(sarg_sets(g, args) + cg[clo], arg_vars(args), ret)
            &&& match ret {
                None => true,
                Some(r) => r.arg < (sarg_sets(g, args) + cg[clo]).len() && g.contains_key(r.dst) && ext_set(
                    (sarg_sets(g, args) + cg[clo])[r.arg as int].0,
                    r.path,
                ).subset_of(g[r.dst]),
            }
        },
        Instr::CallClo { args, clos, ret } => {
            &&& ret is None
            &&& forall|k: int| 0 <= k < args.len() ==> g.contains_key(#[trigger] args[k].0)
            &&& forall|j: int| 0 <= j < clos.len() ==> cg.contains_key(#[trigger] clos[j])
        },
        Instr::Alloc { .. } => true,
        Instr::Free { .. } => true,
    }
}

/// Each label of each group of the set fits into a step id.
pub open spec fn set_fits(s: ISet<Group>) -> bool {
    forall|p: Group| #[trigger] s.contains(p) ==> fits(p.path)
}

/// Each label of each group of each set fits into a step id.
pub open spec fn all_fit_m(gs: Seq<(ISet<Group>, bool)>) -> bool {
    forall|k: int| 0 <= k < gs.len() ==> set_fits(#[trigger] gs[k].0)
}

/// The static facts with sets of groups.
pub open spec fn facts_ok_m(cfg: Cfg, g: Map<Var, ISet<Group>>, cg: CSets, w: Set<CVar>) -> bool {
    &&& cfg_wf(cfg)
    &&& forall|n: int| 0 <= n < cfg.len() ==> #[trigger] instr_groups_ok_m(cfg[n].instr, g, cg, w)
    &&& forall|v: Var| #[trigger] g.contains_key(v) ==> set_fits(g[v])
    &&& forall|c: CVar| #[trigger] cg.contains_key(c) ==> all_fit_m(cg[c])
}

/// W0301 accepts: no node uses a reference or a closure value in its fixpoint.
pub open spec fn w0301_ok_m(cfg: Cfg, g: Map<Var, ISet<Group>>, cg: CSets) -> bool {
    &&& forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses_c(cfg[n].instr, v) ==> !lfp_m(cfg, g, cg, v, n)
    &&& forall|n: int, c: CVar| 0 <= n < cfg.len() && #[trigger] cuses(cfg[n].instr, c) ==> !clfp_m(cfg, g, cg, c, n)
}

/// `unb(v, n)` covers each node where the reference `v` can be unbound:
/// the entry, if the start state does not hold `v` with groups among its
/// static groups, and each successor of such a node that does not bind
/// `v`. No node uses `v` where `unb` holds.
pub open spec fn bound_before_use_m(
    cfg: Cfg,
    ms0: MState,
    g: Map<Var, ISet<Group>>,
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
    &&& forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses_c(cfg[n].instr, v) ==> !unb(v, n)
}

/// `cunb(c, n)` covers each node where the closure value `c` can be
/// unbound, and no node uses `c` there.
pub open spec fn cbound_before_use_m(cfg: Cfg, ms0: MState, cg: CSets, cunb: spec_fn(CVar, int) -> bool) -> bool {
    &&& forall|c: CVar|
        cg.contains_key(c) && !(ms0.clos.contains_key(c) && sub_seq_m(cg[c], ms0.clos[c])) ==> #[trigger] cunb(c, 0)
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
pub open spec fn valid_m(cfg: Cfg, g: Map<Var, ISet<Group>>, cg: CSets, unb: spec_fn(Var, int) -> bool, v: Var, n: int) -> bool {
    g.contains_key(v) && !lfp_m(cfg, g, cg, v, n) && !unb(v, n)
}

/// The checker treats the closure value `c` as valid at `n`.
pub open spec fn cvalid_m(cfg: Cfg, g: Map<Var, ISet<Group>>, cg: CSets, cunb: spec_fn(CVar, int) -> bool, c: CVar, n: int) -> bool {
    cg.contains_key(c) && !clfp_m(cfg, g, cg, c, n) && !cunb(c, n)
}

/// The B1m annotation of the checker result: the locals `ls`, the valid
/// references and the valid closure values, with their static group sets.
pub open spec fn lfp_ann_m(
    cfg: Cfg,
    ls: Seq<Set<Local>>,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
) -> Seq<MState> {
    Seq::new(
        cfg.len(),
        |n: int|
            MState {
                locals: ls[n],
                vars: Map::new(g.dom().filter(|v: Var| valid_m(cfg, g, cg, unb, v, n)), |v: Var| g[v]),
                clos: Map::new(cg.dom().filter(|c: CVar| cvalid_m(cfg, g, cg, cunb, c, n)), |c: CVar| cg[c]),
            },
    )
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// A step of the fixpoint: from a `gen` node, or from a node of the fixpoint
/// that does not `kill`.
pub proof fn lemma_in_lfp_step_m(cfg: Cfg, gen: Seq<bool>, kill: Seq<bool>, n: int, j: int)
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
pub proof fn lemma_valid_pred_m(
    cfg: Cfg,
    ms0: MState,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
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
        valid_m(cfg, g, cg, unb, v, cfg[n].succs[j] as int),
        !binds(cfg[n].instr, v),
    ensures
        valid_m(cfg, g, cg, unb, v, n),
        !invalidated_at_m(cfg[n].instr, g, cg, v),
{
    let gen = gen_seq_m(cfg, g, cg, v);
    let kill = kill_seq_c(cfg, v);
    if invalidated_at_m(cfg[n].instr, g, cg, v) || lfp_m(cfg, g, cg, v, n) {
        assert(gen[n] == (invalidated_at_m(cfg[n].instr, g, cg, v) && !binds(cfg[n].instr, v)));
        assert(kill[n] == binds(cfg[n].instr, v));
        lemma_in_lfp_step_m(cfg, gen, kill, n, j);
    }
    if unb(v, n) {
        assert(unb(v, cfg[n].succs[j] as int));
    }
}

/// The same for a closure value.
pub proof fn lemma_cvalid_pred_m(
    cfg: Cfg,
    ms0: MState,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
    cunb: spec_fn(CVar, int) -> bool,
    c: CVar,
    n: int,
    j: int,
)
    requires
        cfg_wf(cfg),
        cbound_before_use_m(cfg, ms0, cg, cunb),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
        cvalid_m(cfg, g, cg, cunb, c, cfg[n].succs[j] as int),
        !cbinds(cfg[n].instr, c),
    ensures
        cvalid_m(cfg, g, cg, cunb, c, n),
        !cinvalidated_at_m(cfg[n].instr, g, cg, c),
{
    let gen = cgen_seq_m(cfg, g, cg, c);
    let kill = ckill_seq(cfg, c);
    if cinvalidated_at_m(cfg[n].instr, g, cg, c) || clfp_m(cfg, g, cg, c, n) {
        assert(gen[n] == cinvalidated_at_m(cfg[n].instr, g, cg, c));
        assert(kill[n] == cbinds(cfg[n].instr, c));
        lemma_in_lfp_step_m(cfg, gen, kill, n, j);
    }
    if cunb(c, n) {
        assert(cunb(c, cfg[n].succs[j] as int));
    }
}

/// `cat_clos` only reads the closure values of `cs`.
pub proof fn lemma_cat_clos_eq_m(m1: CSets, m2: CSets, cs: Seq<CVar>)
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
        lemma_cat_clos_eq_m(m1, m2, init);
        assert(m1[cs[cs.len() - 1]] == m2[cs[cs.len() - 1]]);
    }
}

/// Two lists of sets that fit give a list that fits.
pub proof fn lemma_all_fit_concat_m(a: Seq<(ISet<Group>, bool)>, b: Seq<(ISet<Group>, bool)>)
    requires
        all_fit_m(a),
        all_fit_m(b),
    ensures
        all_fit_m(a + b),
{
    assert forall|k: int| 0 <= k < (a + b).len() implies set_fits(#[trigger] (a + b)[k].0) by {
        if k < a.len() {
            assert((a + b)[k] == a[k]);
        } else {
            assert((a + b)[k] == b[k - a.len()]);
        }
    }
}

/// The captured sets of closure values that fit, one list after the other,
/// fit.
pub proof fn lemma_cat_clos_fit_m(cg: CSets, cs: Seq<CVar>)
    requires
        forall|c: CVar| #[trigger] cg.contains_key(c) ==> all_fit_m(cg[c]),
        forall|j: int| 0 <= j < cs.len() ==> cg.contains_key(#[trigger] cs[j]),
    ensures
        all_fit_m(cat_clos(cg, cs)),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let init = cs.drop_last();
        assert forall|j: int| 0 <= j < init.len() implies cg.contains_key(#[trigger] init[j]) by {
            assert(init[j] == cs[j]);
        }
        lemma_cat_clos_fit_m(cg, init);
        assert(cg.contains_key(cs[cs.len() - 1]));
        lemma_all_fit_concat_m(cat_clos(cg, init), cg[cs.last()]);
    } else {
        assert(all_fit_m(cat_clos(cg, cs)));
    }
}

/// The B1m kill rule on a list of sets that fit gives an invalidation of
/// the set by rule 3.
pub proof fn lemma_killed_inv(i: Instr, g: Map<Var, ISet<Group>>, cg: CSets, own: Option<Var>, s: ISet<Group>)
    requires
        !(i is Free),
        all_fit_m(call_ssets(i, g, cg)),
        set_fits(s),
        killed_mo(call_ssets(i, g, cg), call_vars(i), own, s),
    ensures
        set_invalidated_at(i, g, cg, own, s),
{
    let gs = call_ssets(i, g, cg);
    let vs = call_vars(i);
    let (k, m, p) = choose|k: int, m: Group, p: Group|
        #![trigger gs[k], strict_child(p, m)]
        0 <= k < gs.len() && gs[k].1 && !is_own(vs, own, k) && gs[k].0.contains(m) && s.contains(p) && strict_child(
            p,
            m,
        );
    assert(set_fits(gs[k].0));
    assert(fits(m.path));
    assert(fits(p.path));
    lemma_grp_invalidates(m, p);
    assert(gs_invalidates_m(gs, vs, own, p));
    assert(grp_invalidated_at_m(i, g, cg, own, p));
}

/// A rule 3 kill is a rule 3 kill for no reference (`own` is `None`).
pub proof fn lemma_killed_none(gs: Seq<(ISet<Group>, bool)>, vs: Seq<Var>, s: ISet<Group>)
    requires
        killed_m(gs, s),
    ensures
        killed_mo(gs, vs, None, s),
{
    let (k, m, p) = choose|k: int, m: Group, p: Group|
        #![trigger gs[k], strict_child(p, m)]
        0 <= k < gs.len() && gs[k].1 && gs[k].0.contains(m) && s.contains(p) && strict_child(p, m);
    assert(!is_own(vs, None, k));
}

/// The argument sets of the static map fit.
pub proof fn lemma_sarg_fit_m(g: Map<Var, ISet<Group>>, args: Seq<(Var, bool)>)
    requires
        forall|v: Var| #[trigger] g.contains_key(v) ==> set_fits(g[v]),
        forall|k: int| 0 <= k < args.len() ==> g.contains_key(#[trigger] args[k].0),
    ensures
        all_fit_m(sarg_sets(g, args)),
{
    let gs = sarg_sets(g, args);
    assert forall|k: int| 0 <= k < gs.len() implies set_fits(#[trigger] gs[k].0) by {
        assert(g.contains_key(args[k].0));
    }
}

/// The argument sets of a call are the static sets when each argument is
/// valid with its static set.
pub proof fn lemma_arg_sets(ms: MState, g: Map<Var, ISet<Group>>, args: Seq<(Var, bool)>)
    requires
        forall|k: int|
            0 <= k < args.len() ==> ms.vars.contains_key(#[trigger] args[k].0) && ms.vars[args[k].0] == g[args[k].0],
    ensures
        arg_sets(ms, args) == sarg_sets(g, args),
{
    assert(arg_sets(ms, args) =~= sarg_sets(g, args));
}

/// At a call-like node whose explicit arguments and closure values are
/// valid in `an` with their static sets, the sets of the model are
/// `call_ssets`, they fit, and the model state after the node is the state
/// after a call with these sets.
pub proof fn lemma_call_sets(an: MState, i: Instr, g: Map<Var, ISet<Group>>, cg: CSets, w: Set<CVar>)
    requires
        i is Call || i is Invoke || i is CallClo,
        instr_groups_ok_m(i, g, cg, w),
        forall|v: Var| #[trigger] g.contains_key(v) ==> set_fits(g[v]),
        forall|c: CVar| #[trigger] cg.contains_key(c) ==> all_fit_m(cg[c]),
        forall|v: Var| #[trigger] uses_c(i, v) ==> an.vars.contains_key(v) && an.vars[v] == g[v],
        forall|c: CVar| #[trigger] cuses(i, c) ==> an.clos.contains_key(c) && an.clos[c] == cg[c],
    ensures
        all_fit_m(call_ssets(i, g, cg)),
        post_m(an, i) == post_call_m(an, call_ssets(i, g, cg), call_vars(i), match i {
            Instr::Call { ret, .. } => ret,
            Instr::Invoke { ret, .. } => ret,
            _ => None,
        }),
{
    match i {
        Instr::Call { args, ret } => {
            assert forall|k: int| 0 <= k < args.len() implies an.vars.contains_key(#[trigger] args[k].0)
                && an.vars[args[k].0] == g[args[k].0] by {
                assert(uses_c(i, args[k].0));
            }
            lemma_arg_sets(an, g, args);
            lemma_sarg_fit_m(g, args);
        },
        Instr::Invoke { clo, args, ret, once } => {
            assert forall|k: int| 0 <= k < args.len() implies an.vars.contains_key(#[trigger] args[k].0)
                && an.vars[args[k].0] == g[args[k].0] by {
                assert(uses_c(i, args[k].0));
            }
            lemma_arg_sets(an, g, args);
            lemma_sarg_fit_m(g, args);
            assert(cuses(i, clo));
            lemma_all_fit_concat_m(sarg_sets(g, args), cg[clo]);
            assert(invoke_sets(an, clo, args) == call_ssets(i, g, cg));
            assert(consume_m(an, clo, once) == an);
        },
        Instr::CallClo { args, clos, ret } => {
            assert forall|k: int| 0 <= k < args.len() implies an.vars.contains_key(#[trigger] args[k].0)
                && an.vars[args[k].0] == g[args[k].0] by {
                assert(uses_c(i, args[k].0));
            }
            lemma_arg_sets(an, g, args);
            lemma_sarg_fit_m(g, args);
            assert forall|j: int| 0 <= j < clos.len() implies an.clos[#[trigger] clos[j]] == cg[clos[j]] by {
                assert(clo_arg(clos, clos[j]));
                assert(cuses(i, clos[j]));
            }
            lemma_cat_clos_eq_m(an.clos, cg, clos);
            lemma_cat_clos_fit_m(cg, clos);
            lemma_all_fit_concat_m(sarg_sets(g, args), cat_clos(cg, clos));
            assert(hcall_sets(an, args, clos) == call_ssets(i, g, cg));
        },
        _ => {},
    }
}

/// The valid items of the annotation.
pub proof fn lemma_ann_m(
    cfg: Cfg,
    ls: Seq<Set<Local>>,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    n: int,
)
    requires
        0 <= n < cfg.len(),
    ensures
        lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n].locals == ls[n],
        forall|v: Var| #[trigger] lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n].vars.contains_key(v) == valid_m(cfg, g, cg, unb, v, n),
        forall|v: Var| #[trigger] lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n].vars.contains_key(v) ==> lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n].vars[v] == g[v],
        forall|c: CVar| #[trigger] lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n].clos.contains_key(c) == cvalid_m(cfg, g, cg, cunb, c, n),
        forall|c: CVar| #[trigger] lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n].clos.contains_key(c) ==> lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n].clos[c] == cg[c],
{
}

/// The hypotheses of one node `n` for the annotation.
pub open spec fn node_hyps_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ls: Seq<Set<Local>>,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    w: Set<CVar>,
) -> bool {
    &&& facts_ok_m(cfg, g, cg, w)
    &&& locals_ok(cfg, ss0, ls)
    &&& w0301_ok_m(cfg, g, cg)
    &&& bound_before_use_m(cfg, ms0, g, unb)
    &&& cbound_before_use_m(cfg, ms0, cg, cunb)
}

/// Each item that the instruction uses has a static set.
pub proof fn lemma_used_in_g_m(i: Instr, g: Map<Var, ISet<Group>>, cg: CSets, w: Set<CVar>)
    requires
        instr_groups_ok_m(i, g, cg, w),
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
// Soundness: the checker result is an accepted B1m annotation
// ---------------------------------------------------------------------------

/// The reference part of the edge condition.
pub proof fn lemma_edge_vars_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ls: Seq<Set<Local>>,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    w: Set<CVar>,
    n: int,
    j: int,
)
    requires
        node_hyps_m(cfg, ss0, ms0, ls, g, cg, unb, cunb, w),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
    ensures
        forall|v: Var| #[trigger] lfp_ann_m(cfg, ls, g, cg, unb, cunb)[cfg[n].succs[j] as int].vars.contains_key(v)
            ==> post_m(lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n], cfg[n].instr).vars.contains_key(v) && post_m(
            lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n],
            cfg[n].instr,
        ).vars[v].subset_of(lfp_ann_m(cfg, ls, g, cg, unb, cunb)[cfg[n].succs[j] as int].vars[v]),
{
    let a = lfp_ann_m(cfg, ls, g, cg, unb, cunb);
    let m = cfg[n].succs[j] as int;
    let i = cfg[n].instr;
    let an = a[n];
    let p = post_m(an, i);
    assert(m < cfg.len());
    lemma_ann_m(cfg, ls, g, cg, unb, cunb, n);
    lemma_ann_m(cfg, ls, g, cg, unb, cunb, m);
    assert(instr_groups_ok_m(i, g, cg, w));
    lemma_used_in_g_m(i, g, cg, w);
    assert forall|v: Var| #[trigger] uses_c(i, v) implies an.vars.contains_key(v) && an.vars[v] == g[v] by {
        assert(g.contains_key(v));
    }
    assert forall|c: CVar| #[trigger] cuses(i, c) implies an.clos.contains_key(c) && an.clos[c] == cg[c] by {
        assert(cg.contains_key(c));
    }
    assert forall|v: Var| #[trigger] a[m].vars.contains_key(v) implies p.vars.contains_key(v) && p.vars[v].subset_of(
        a[m].vars[v],
    ) by {
        assert(valid_m(cfg, g, cg, unb, v, m));
        assert(a[m].vars[v] == g[v]);
        if !binds(i, v) {
            lemma_valid_pred_m(cfg, ms0, g, cg, unb, v, n, j);
            assert(an.vars.contains_key(v));
            assert(an.vars[v] == g[v]);
        }
        match i {
            Instr::Borrow { dst, x } => {
                if v == dst {
                    assert(p.vars[v] =~= iset![Group { root: x, path: Seq::empty() }]);
                }
            },
            Instr::BorrowPath { dst, x, path } => {
                if v == dst {
                    assert(p.vars[v] =~= iset![Group { root: x, path }]);
                }
            },
            Instr::Child { dst, src, label } => {
                if binds(i, v) {
                    assert(uses_c(i, src));
                }
            },
            Instr::Copy { dst, src } => {
                assert(uses_c(i, src));
            },
            Instr::Load { dst, src, held } => {
                assert(uses_c(i, held));
            },
            Instr::Call { args, ret } => {
                lemma_call_sets(an, i, g, cg, w);
                let gs = call_ssets(i, g, cg);
                if !binds(i, v) {
                    if killed_mo(gs, call_vars(i), Some(v), g[v]) {
                        lemma_killed_inv(i, g, cg, Some(v), g[v]);
                    }
                    assert(!killed_mo(gs, call_vars(i), Some(v), an.vars[v]));
                } else {
                    let r = ret->0;
                    assert(gs[r.arg as int].0 == g[args[r.arg as int].0]);
                }
            },
            Instr::Invoke { ret, .. } => {
                lemma_call_sets(an, i, g, cg, w);
                let gs = call_ssets(i, g, cg);
                if !binds(i, v) {
                    if killed_mo(gs, call_vars(i), Some(v), g[v]) {
                        lemma_killed_inv(i, g, cg, Some(v), g[v]);
                    }
                    assert(!killed_mo(gs, call_vars(i), Some(v), an.vars[v]));
                } else {
                    let r = ret->0;
                    assert(r.dst == v);
                }
            },
            Instr::CallClo { .. } => {
                lemma_call_sets(an, i, g, cg, w);
                let gs = call_ssets(i, g, cg);
                if killed_mo(gs, call_vars(i), Some(v), g[v]) {
                    lemma_killed_inv(i, g, cg, Some(v), g[v]);
                }
            },
            Instr::Free { x } => {
                assert forall|q: Group| #[trigger] an.vars[v].contains(q) implies q.root != x by {
                    if q.root == x {
                        assert(grp_invalidated_at_m(i, g, cg, Some(v), q));
                        assert(set_invalidated_at(i, g, cg, Some(v), g[v]));
                    }
                }
            },
            _ => {},
        }
    }
}

/// B2+: two maps with the same lists for each closure value of `cs` have
/// the same lists one after the other.
pub proof fn lemma_cat_same_m<A>(m1: Map<CVar, Seq<A>>, m2: Map<CVar, Seq<A>>, cs: Seq<CVar>)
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
        lemma_cat_same_m(m1, m2, init);
        assert(m1[cs[cs.len() - 1]] == m2[cs[cs.len() - 1]]);
    }
}

/// The closure part of the edge condition.
pub proof fn lemma_edge_clos_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ls: Seq<Set<Local>>,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    w: Set<CVar>,
    n: int,
    j: int,
)
    requires
        node_hyps_m(cfg, ss0, ms0, ls, g, cg, unb, cunb, w),
        0 <= n < cfg.len(),
        0 <= j < cfg[n].succs.len(),
    ensures
        forall|c: CVar| #[trigger] lfp_ann_m(cfg, ls, g, cg, unb, cunb)[cfg[n].succs[j] as int].clos.contains_key(c)
            ==> post_m(lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n], cfg[n].instr).clos.contains_key(c) && clo_sub(
            lfp_ann_m(cfg, ls, g, cg, unb, cunb)[cfg[n].succs[j] as int].clos[c],
            post_m(lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n], cfg[n].instr).clos[c],
            w.contains(c),
        ),
{
    let a = lfp_ann_m(cfg, ls, g, cg, unb, cunb);
    let m = cfg[n].succs[j] as int;
    let i = cfg[n].instr;
    let an = a[n];
    let p = post_m(an, i);
    assert(m < cfg.len());
    lemma_ann_m(cfg, ls, g, cg, unb, cunb, n);
    lemma_ann_m(cfg, ls, g, cg, unb, cunb, m);
    assert(instr_groups_ok_m(i, g, cg, w));
    lemma_used_in_g_m(i, g, cg, w);
    assert forall|v: Var| #[trigger] uses_c(i, v) implies an.vars.contains_key(v) && an.vars[v] == g[v] by {
        assert(g.contains_key(v));
    }
    assert forall|c: CVar| #[trigger] cuses(i, c) implies an.clos.contains_key(c) && an.clos[c] == cg[c] by {
        assert(cg.contains_key(c));
    }
    assert forall|c: CVar| #[trigger] a[m].clos.contains_key(c) implies p.clos.contains_key(c) && clo_sub(
        a[m].clos[c],
        p.clos[c],
        w.contains(c),
    ) by {
        lemma_clo_sub_refl(cg[c], w.contains(c));
        assert(cvalid_m(cfg, g, cg, cunb, c, m));
        if !cbinds(i, c) {
            lemma_cvalid_pred_m(cfg, ms0, g, cg, cunb, c, n, j);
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
                    lemma_arg_sets(an, g, caps);
                }
            },
            Instr::CopyClo { cdst, csrc } => {
                if c == cdst {
                    assert(cuses(i, csrc));
                }
            },
            Instr::JoinClo { cdst, cs } => {
                if c == cdst {
                    assert forall|k: int| 0 <= k < cs.len() implies an.clos.contains_key(#[trigger] cs[k])
                        && an.clos[cs[k]] == cg[cs[k]] by {
                        assert(cuses(i, cs[k]));
                    }
                    assert(crate::model::has_clos(an.clos, cs));
                    lemma_cat_same_m(an.clos, cg, cs);
                }
            },
            Instr::Call { .. } | Instr::Invoke { .. } | Instr::CallClo { .. } => {
                lemma_call_sets(an, i, g, cg, w);
                let gs = call_ssets(i, g, cg);
                assert(!caps_killed_m(gs, an.clos[c])) by {
                    if caps_killed_m(gs, an.clos[c]) {
                        let k = choose|k: int| 0 <= k < cg[c].len() && killed_m(gs, #[trigger] cg[c][k].0);
                        assert(all_fit_m(cg[c]));
                        assert(set_fits(cg[c][k].0));
                        lemma_killed_none(gs, call_vars(i), cg[c][k].0);
                        lemma_killed_inv(i, g, cg, None, cg[c][k].0);
                        assert(cinvalidated_at_m(i, g, cg, c));
                    }
                }
            },
            Instr::Free { x } => {
                assert forall|k: int, q: Group|
                    0 <= k < an.clos[c].len() && #[trigger] an.clos[c][k].0.contains(q) implies q.root != x by {
                    if q.root == x {
                        assert(grp_invalidated_at_m(i, g, cg, None, q));
                        assert(set_invalidated_at(i, g, cg, None, cg[c][k].0));
                        assert(cinvalidated_at_m(i, g, cg, c));
                    }
                }
            },
            _ => {},
        }
    }
}

/// The annotation passes `instr_ok_m` at node `n`.
pub proof fn lemma_node_ok_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ls: Seq<Set<Local>>,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    w: Set<CVar>,
    n: int,
)
    requires
        node_hyps_m(cfg, ss0, ms0, ls, g, cg, unb, cunb, w),
        0 <= n < cfg.len(),
    ensures
        instr_ok_m(lfp_ann_m(cfg, ls, g, cg, unb, cunb)[n], cfg[n].instr),
{
    let a = lfp_ann_m(cfg, ls, g, cg, unb, cunb);
    let i = cfg[n].instr;
    lemma_ann_m(cfg, ls, g, cg, unb, cunb, n);
    assert(instr_groups_ok_m(i, g, cg, w));
    lemma_used_in_g_m(i, g, cg, w);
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
        Instr::Load { src, .. } => {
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
            lemma_arg_sets(a[n], g, args);
        },
        Instr::MkClosure { caps, .. } => {
            assert forall|k: int| 0 <= k < caps.len() implies a[n].vars.contains_key(#[trigger] caps[k].0) by {
                assert(uses_c(i, caps[k].0));
            }
        },
        Instr::Invoke { clo, args, .. } => {
            assert(cuses(i, clo));
            assert forall|k: int| 0 <= k < args.len() implies a[n].vars.contains_key(#[trigger] args[k].0)
                && a[n].vars[args[k].0] == g[args[k].0] by {
                assert(uses_c(i, args[k].0));
            }
            lemma_arg_sets(a[n], g, args);
            assert(invoke_sets(a[n], clo, args) == sarg_sets(g, args) + cg[clo]);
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

/// **Soundness of the fixpoint with sets of groups.** If the static facts
/// hold, W0301 accepts each reference and each closure value, and each one
/// is bound before each use, then the annotation of the checker result
/// passes the B1m checker.
pub proof fn thm_lfp_annotation_checks_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ls: Seq<Set<Local>>,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    w: Set<CVar>,
)
    requires
        facts_ok_m(cfg, g, cg, w),
        locals_ok(cfg, ss0, ls),
        ss0.locals == ms0.locals,
        w0301_ok_m(cfg, g, cg),
        bound_before_use_m(cfg, ms0, g, unb),
        cbound_before_use_m(cfg, ms0, cg, cunb),
    ensures
        cfg_check_w(cfg, ms0, lfp_ann_m(cfg, ls, g, cg, unb, cunb), w),
{
    let a = lfp_ann_m(cfg, ls, g, cg, unb, cunb);
    lemma_ann_m(cfg, ls, g, cg, unb, cunb, 0);
    assert forall|v: Var| #[trigger] a[0].vars.contains_key(v) implies ms0.vars.contains_key(v) && ms0.vars[v].subset_of(
        a[0].vars[v],
    ) by {
        assert(!unb(v, 0));
    }
    assert forall|c: CVar| #[trigger] a[0].clos.contains_key(c) implies ms0.clos.contains_key(c) && sub_seq_m(
        a[0].clos[c],
        ms0.clos[c],
    ) by {
        assert(!cunb(c, 0));
    }
    assert(sub_m(a[0], ms0));
    lemma_sub_m_w(a[0], ms0, w);
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_ok_m(a[n], cfg[n].instr) by {
        lemma_node_ok_m(cfg, ss0, ms0, ls, g, cg, unb, cunb, w, n);
    }
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] wide_ok(cfg[n].instr, w) by {
        assert(instr_groups_ok_m(cfg[n].instr, g, cg, w));
    }
    assert forall|n: int, j: int| 0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() implies #[trigger] cfg[n].succs[j]
        < cfg.len() && sub_w(a[cfg[n].succs[j] as int], post_m(a[n], cfg[n].instr), w) by {
        let m = cfg[n].succs[j] as int;
        let p = post_m(a[n], cfg[n].instr);
        lemma_ann_m(cfg, ls, g, cg, unb, cunb, n);
        lemma_ann_m(cfg, ls, g, cg, unb, cunb, m);
        assert(a[m].locals == p.locals) by {
            assert(locals_ok(cfg, ss0, ls));
            assert(p.locals == next_locals(a[n].locals, cfg[n].instr)) by {
                match cfg[n].instr {
                    Instr::CopyClo { .. } => {},
                    Instr::CallClo { .. } => {},
                    _ => {},
                }
            }
        }
        lemma_edge_vars_m(cfg, ss0, ms0, ls, g, cg, unb, cunb, w, n, j);
        lemma_edge_clos_m(cfg, ss0, ms0, ls, g, cg, unb, cunb, w, n, j);
        assert forall|c: CVar| #[trigger] a[m].clos.contains_key(c) implies p.clos.contains_key(c) && clo_sub(
            a[m].clos[c],
            p.clos[c],
            w.contains(c),
        ) by {}
    }
}

/// `clo_sub` is reflexive.
pub proof fn lemma_clo_sub_refl(a: Seq<(ISet<Group>, bool)>, wide: bool)
    ensures
        clo_sub(a, a, wide),
{
    crate::multi::lemma_sub_seq_cov(a, a, 0);
}

/// **W0301 is sound with sets of groups (L2-multi).** If the checker
/// accepts each reference and each closure value, no run that follows the
/// CFG edges has UB. The run starts in a state with a B1 state `ss0` that
/// selects the start state `ms0` of the checker: each reference that is
/// bound at the start points into one of its groups.
pub proof fn thm_w0301_no_ub_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ls: Seq<Set<Local>>,
    g: Map<Var, ISet<Group>>,
    cg: CSets,
    unb: spec_fn(Var, int) -> bool,
    cunb: spec_fn(CVar, int) -> bool,
    w: Set<CVar>,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        facts_ok_m(cfg, g, cg, w),
        locals_ok(cfg, ss0, ls),
        w0301_ok_m(cfg, g, cg),
        bound_before_use_m(cfg, ms0, g, unb),
        cbound_before_use_m(cfg, ms0, cg, cunb),
        inv(trace[0], ss0),
        sel(ss0, ms0),
        is_cfg_trace(cfg, path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], cfg[path[k] as int].instr),
{
    thm_lfp_annotation_checks_m(cfg, ss0, ms0, ls, g, cg, unb, cunb, w);
    cfg_soundness_w(cfg, ss0, ms0, lfp_ann_m(cfg, ls, g, cg, unb, cunb), w, path, trace);
}

} // verus!
