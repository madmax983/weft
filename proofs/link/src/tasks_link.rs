//! L4-tasks: W0405 of the checker and the access rule of the task model.
//!
//! The checker computes W0405 for one task with `task_conflict::task_conflicts`
//! (`crates/weft-verified/src/task_conflict.rs`): `active` as a `propagate`
//! fixpoint, then the first conflict at each active node. The task model
//! (`proofs/borrowing/src/tasks_cfg.rs`) proves `task_soundness_spawn` for a
//! parent CFG with spawn and join nodes, any set `act` closed under the rules
//! of `active`, and the access rule `w0405` at the nodes of `act`.
//!
//! This file proves:
//!
//! * `lemma_act_closed`: the least fixpoint of `active` on a B1 CFG is closed
//!   (`act_closed`).
//! * `lemma_overlap_gsteps`: two model groups that overlap give weft places
//!   (`gsteps`) with the same root that `places::spec_overlaps` relates. So
//!   the core comparison of places meets the hypothesis `ov_sound`
//!   (`lemma_core_ov_sound`).
//! * `thm_w0405_model`: if no active node has a conflict, and the facts of
//!   the checker cover the accesses of the model (`tfacts_ok`), then `w0405`
//!   of the model holds on the least fixpoint.
//! * `w0405_check`: the exec function of the checker. Its result has no
//!   conflict only if the model rule `w0405` holds.
//! * `thm_w0405_no_race`: with `task_soundness_spawn`, if the checker finds no
//!   conflict, then no run of the parent and the task has UB and no run has
//!   a data race of the two.
//!
//! The hypotheses that this file does not prove (the facts):
//!
//! * `tfacts_ok`: the places of the reads and the mutations of each parent
//!   node cover the groups that the model instruction accesses and writes,
//!   and the places `task_writes` and `task_reads` cover the writes and the
//!   accesses of the child CFG.
//! * `ov_sound`: the overlap function of the checker is true on each pair of
//!   places whose model groups overlap. `lemma_overlap_gsteps` proves this
//!   for the core comparison of `gsteps` places. `footprint_link.rs` proves
//!   it for the overlap of the checker, with the rules of wildcard places
//!   (`lemma_w0301_ov_sound`, `thm_w0405_no_race_w0301`): then the
//!   hypothesis is `groups_ok`, the model groups are inside the places of the
//!   facts.
//! * The model premises `cfg_check` of the parent and of the child,
//!   `spawn_start` and `spawn_kill` (the spawn is a mutation of the task
//!   writes for W0301), and no `Alloc` or `Free` in the child or at a spawn
//!   or active node of the parent (`cfg_no_frees`, `pno_frees`). The link of
//!   W0301 is L2.

use vstd::prelude::*;
use crate::dataflow::{spec_in_lfp, spec_view, lemma_step_sound};
use crate::factgen::{spec_det, spec_rel};
use crate::task_conflict::{TaskHit, task_conflicts, spec_det1, spec_pred, spec_node_conflict, spec_any_left, spec_any_right};
use crate::model::{SState, Group, ub};
use crate::cfg::{Cfg, cfg_check};
use crate::soundness::inv;
use crate::places::{spec_overlaps, spec_may_prefix, spec_step_alias};
use crate::dataflow_link::{cfg_wf, cfg_succ, lemma_cfg_succ, gsteps, label_step, elem_step};
use crate::tasks::{TState, tview, overlap, mut_group};
use crate::tasks_cfg::*;

verus! {

/// The nodes where the task is active: the least fixpoint of `active`.
pub open spec fn act_lfp(cp: Cfg, sp: Seq<bool>, jn: Seq<bool>) -> spec_fn(int) -> bool {
    |n: int| spec_in_lfp(cfg_succ(cp), sp, jn, n)
}

/// Place `x` is in `s`, with the group `h`.
pub open spec fn has_place<P>(s: Seq<P>, pl: spec_fn(P) -> Group, h: Group) -> bool {
    exists|k: int| 0 <= k < s.len() && #[trigger] pl(s[k]) == h
}

/// The facts of the checker cover the model accesses. `pl` gives the model
/// group of each place.
pub open spec fn tfacts_ok<P>(
    cp: Cfg,
    annp: Seq<SState>,
    cc: Cfg,
    annc: Seq<SState>,
    reads: Seq<Seq<P>>,
    muts: Seq<Seq<P>>,
    tw: Seq<P>,
    tr: Seq<P>,
    pl: spec_fn(P) -> Group,
) -> bool {
    &&& reads.len() == cp.len()
    &&& muts.len() == cp.len()
    &&& forall|n: int, h: Group|
        0 <= n < cp.len() && #[trigger] acc_group(annp[n], cp[n].instr, h) ==> has_place(reads[n], pl, h)
            || has_place(muts[n], pl, h)
    &&& forall|n: int, g: Group|
        0 <= n < cp.len() && #[trigger] mut_group(annp[n], cp[n].instr, g) ==> has_place(muts[n], pl, g)
    &&& forall|g: Group| #[trigger] cwrites(cc, annc, g) ==> has_place(tw, pl, g)
    &&& forall|h: Group| #[trigger] caccs(cc, annc, h) ==> has_place(tr, pl, h) || has_place(tw, pl, h)
}

/// The overlap function is true on each pair of places whose groups overlap.
pub open spec fn ov_sound<P>(ov: spec_fn(P, P) -> bool, pl: spec_fn(P) -> Group) -> bool {
    forall|a: P, b: P| #[trigger] overlap(pl(a), pl(b)) ==> ov(a, b)
}

/// No node of the least fixpoint has a conflict.
pub open spec fn no_conflict<P, C>(
    cp: Cfg,
    sp: Seq<bool>,
    jn: Seq<bool>,
    ov: spec_fn(P, P) -> bool,
    kept: spec_fn(P) -> bool,
    reads: Seq<Seq<P>>,
    muts: Seq<Seq<P>>,
    lends: Seq<Seq<P>>,
    frees: Seq<Seq<(P, C)>>,
    tw: Seq<P>,
    tr: Seq<P>,
) -> bool {
    forall|n: int|
        0 <= n < cp.len() && #[trigger] spec_in_lfp(cfg_succ(cp), sp, jn, n) ==> !spec_node_conflict(
            ov,
            kept,
            reads[n],
            muts[n],
            lends[n],
            frees[n],
            tw,
            tr,
        )
}

/// The least fixpoint of `active` is closed under the rules of `active`.
pub proof fn lemma_act_closed(cp: Cfg, sp: Seq<bool>, jn: Seq<bool>)
    requires
        cfg_wf(cp),
        sp.len() == cp.len(),
        jn.len() == cp.len(),
    ensures
        act_closed(cp, sp, jn, act_lfp(cp, sp, jn)),
{
    lemma_cfg_succ(cp, sp, jn);
    let act = act_lfp(cp, sp, jn);
    assert forall|n: int, j: int|
        0 <= n < cp.len() && 0 <= j < cp[n].succs.len() && (sp[n] || (act(n) && !jn[n])) implies act(
            #[trigger] cp[n].succs[j] as int,
        ) by {
        lemma_step_sound(cfg_succ(cp), sp, jn, n, j);
        assert(cfg_succ(cp)[n][j] as int == cp[n].succs[j] as int);
    }
}

/// Overlapping groups give overlapping weft places with the same root.
pub proof fn lemma_overlap_gsteps(g: Group, h: Group)
    requires
        overlap(g, h),
    ensures
        g.root == h.root,
        spec_overlaps(gsteps(g.path), gsteps(h.path)),
{
    if g.path.is_prefix_of(h.path) {
        lemma_prefix_gsteps(g.path, h.path);
    } else {
        lemma_prefix_gsteps(h.path, g.path);
    }
}

/// The core comparison of the checker on `gsteps` places: the same root,
/// then `places::spec_overlaps`.
pub open spec fn core_ov<P>(pl: spec_fn(P) -> Group) -> spec_fn(P, P) -> bool {
    |a: P, b: P| pl(a).root == pl(b).root && spec_overlaps(gsteps(pl(a).path), gsteps(pl(b).path))
}

/// The core comparison meets `ov_sound`.
pub proof fn lemma_core_ov_sound<P>(pl: spec_fn(P) -> Group)
    ensures
        ov_sound(core_ov(pl), pl),
{
    assert forall|a: P, b: P| #[trigger] overlap(pl(a), pl(b)) implies core_ov(pl)(a, b) by {
        lemma_overlap_gsteps(pl(a), pl(b));
    }
}

/// A prefix of group paths gives a `may_prefix` of weft places.
proof fn lemma_prefix_gsteps(a: Seq<nat>, b: Seq<nat>)
    requires
        a.is_prefix_of(b),
    ensures
        spec_may_prefix(gsteps(a), gsteps(b)),
{
    let ga = gsteps(a);
    let gb = gsteps(b);
    assert forall|i: int|
        #![trigger ga[i]]
        #![trigger gb[i]]
        0 <= i < ga.len() implies spec_step_alias(ga[i], gb[i]) by {
        if i % 2 == 0 {
            assert(a[i / 2] == b.subrange(0, a.len() as int)[i / 2]);
            assert(ga[i] == label_step(a[i / 2]));
            assert(gb[i] == label_step(b[i / 2]));
        } else {
            assert(ga[i] == elem_step());
            assert(gb[i] == elem_step());
        }
    }
}

/// A place of `s` with group `h`, and no `k` with `ov(s[k], x)`, give no overlap of `h` and the group of `x`.
proof fn lemma_left_free<P>(ov: spec_fn(P, P) -> bool, pl: spec_fn(P) -> Group, s: Seq<P>, x: P, h: Group)
    requires
        ov_sound(ov, pl),
        has_place(s, pl, h),
        !spec_any_left(ov, s, x),
    ensures
        !overlap(h, pl(x)),
{
    let k = choose|k: int| 0 <= k < s.len() && #[trigger] pl(s[k]) == h;
    if overlap(pl(s[k]), pl(x)) {
        assert(ov(s[k], x));
    }
}

/// A place of `s` with group `h`, and no `k` with `ov(x, s[k])`, give no overlap of the group of `x` and `h`.
proof fn lemma_right_free<P>(ov: spec_fn(P, P) -> bool, pl: spec_fn(P) -> Group, x: P, s: Seq<P>, h: Group)
    requires
        ov_sound(ov, pl),
        has_place(s, pl, h),
        !spec_any_right(ov, x, s),
    ensures
        !overlap(pl(x), h),
{
    let k = choose|k: int| 0 <= k < s.len() && #[trigger] pl(s[k]) == h;
    if overlap(pl(x), pl(s[k])) {
        assert(ov(x, s[k]));
    }
}

/// **W0405 of the checker gives the model rule.** If no node of the least
/// fixpoint of `active` has a conflict, the facts cover the model accesses
/// and the overlap function is sound, then `w0405` holds on the least
/// fixpoint, and the fixpoint is closed.
pub proof fn thm_w0405_model<P, C>(
    cp: Cfg,
    annp: Seq<SState>,
    sp: Seq<bool>,
    jn: Seq<bool>,
    cc: Cfg,
    annc: Seq<SState>,
    ov: spec_fn(P, P) -> bool,
    kept: spec_fn(P) -> bool,
    reads: Seq<Seq<P>>,
    muts: Seq<Seq<P>>,
    lends: Seq<Seq<P>>,
    frees: Seq<Seq<(P, C)>>,
    tw: Seq<P>,
    tr: Seq<P>,
    pl: spec_fn(P) -> Group,
)
    requires
        cfg_wf(cp),
        sp.len() == cp.len(),
        jn.len() == cp.len(),
        tfacts_ok(cp, annp, cc, annc, reads, muts, tw, tr, pl),
        ov_sound(ov, pl),
        no_conflict(cp, sp, jn, ov, kept, reads, muts, lends, frees, tw, tr),
    ensures
        act_closed(cp, sp, jn, act_lfp(cp, sp, jn)),
        w0405(cp, annp, act_lfp(cp, sp, jn), cc, annc),
{
    lemma_act_closed(cp, sp, jn);
    let act = act_lfp(cp, sp, jn);
    // a parent write against an access of the child
    assert forall|n: int, g: Group, h: Group|
        0 <= n < cp.len() && act(n) && #[trigger] mut_group(annp[n], cp[n].instr, g) && #[trigger] caccs(cc, annc, h)
            implies !overlap(g, h) by {
        assert(spec_in_lfp(cfg_succ(cp), sp, jn, n));
        assert(has_place(muts[n], pl, g));
        let a = choose|a: int| 0 <= a < muts[n].len() && #[trigger] pl(muts[n][a]) == g;
        let m = muts[n][a];
        if has_place(tr, pl, h) {
            assert(!spec_any_right(ov, muts[n][a], tr));
            lemma_right_free(ov, pl, m, tr, h);
        } else {
            assert(has_place(tw, pl, h));
            assert(!spec_any_left(ov, tw, muts[n][a]));
            lemma_left_free(ov, pl, tw, m, h);
        }
    }
    // a parent access against a write of the child
    assert forall|n: int, g: Group, h: Group|
        0 <= n < cp.len() && act(n) && #[trigger] acc_group(annp[n], cp[n].instr, h) && #[trigger] cwrites(cc, annc, g)
            implies !overlap(g, h) by {
        assert(spec_in_lfp(cfg_succ(cp), sp, jn, n));
        assert(has_place(tw, pl, g));
        if has_place(reads[n], pl, h) {
            let a = choose|a: int| 0 <= a < reads[n].len() && #[trigger] pl(reads[n][a]) == h;
            assert(!spec_any_left(ov, tw, reads[n][a]));
            lemma_left_free(ov, pl, tw, reads[n][a], g);
        } else {
            let a = choose|a: int| 0 <= a < muts[n].len() && #[trigger] pl(muts[n][a]) == h;
            assert(!spec_any_left(ov, tw, muts[n][a]));
            lemma_left_free(ov, pl, tw, muts[n][a], g);
        }
    }
}

/// The views of the node lists of the checker.
pub open spec fn views<P>(v: &[Vec<P>]) -> Seq<Seq<P>> {
    Seq::new(v@.len(), |i: int| v@[i]@)
}

/// The W0405 analysis of the checker for one task, as `rules.rs::tasks` runs
/// it. If the result has no conflict, the model rule `w0405` holds on the
/// least fixpoint of `active`. The proof uses only the postcondition of
/// `task_conflicts`.
#[allow(clippy::too_many_arguments)]
pub fn w0405_check<P: Copy, C: Copy, F: Fn(P, P) -> bool, K: Fn(P) -> bool>(
    succ: &[Vec<usize>],
    gen: &[bool],
    kill: &[bool],
    reads: &[Vec<P>],
    muts: &[Vec<P>],
    lends: &[Vec<P>],
    frees: &[Vec<(P, C)>],
    tw: &[P],
    tr: &[P],
    ov: &F,
    kept: &K,
    Ghost(cp): Ghost<Cfg>,
    Ghost(annp): Ghost<Seq<SState>>,
    Ghost(cc): Ghost<Cfg>,
    Ghost(annc): Ghost<Seq<SState>>,
    Ghost(pl): Ghost<spec_fn(P) -> Group>,
) -> (out: Vec<Option<TaskHit<P, C>>>)
    requires
        cfg_wf(cp),
        spec_view(succ) == cfg_succ(cp),
        gen@.len() == cp.len(),
        kill@.len() == cp.len(),
        lends@.len() == cp.len(),
        frees@.len() == cp.len(),
        spec_det(*ov),
        spec_det1(*kept),
        tfacts_ok(cp, annp, cc, annc, views(reads), views(muts), tw@, tr@, pl),
        ov_sound(spec_rel(*ov), pl),
    ensures
        out.len() == cp.len(),
        (forall|i: int| 0 <= i < out.len() ==> #[trigger] out[i] is None) ==> act_closed(
            cp,
            gen@,
            kill@,
            act_lfp(cp, gen@, kill@),
        ) && w0405(cp, annp, act_lfp(cp, gen@, kill@), cc, annc),
{
    proof {
        lemma_cfg_succ(cp, gen@, kill@);
        assert(succ.len() == spec_view(succ).len());
        assert(views(reads).len() == cp.len());
        assert(views(muts).len() == cp.len());
    }
    let out = task_conflicts(succ, gen, kill, reads, muts, lends, frees, tw, tr, ov, kept);
    proof {
        if forall|i: int| 0 <= i < out.len() ==> #[trigger] out[i] is None {
            let vf = Seq::new(frees@.len(), |i: int| frees@[i]@);
            let vl = Seq::new(lends@.len(), |i: int| lends@[i]@);
            assert forall|n: int|
                0 <= n < cp.len() && #[trigger] spec_in_lfp(cfg_succ(cp), gen@, kill@, n) implies !spec_node_conflict(
                spec_rel(*ov),
                spec_pred(*kept),
                views(reads)[n],
                views(muts)[n],
                vl[n],
                vf[n],
                tw@,
                tr@,
            ) by {
                assert(out[n] is None);
            }
            thm_w0405_model(
                cp,
                annp,
                gen@,
                kill@,
                cc,
                annc,
                spec_rel(*ov),
                spec_pred(*kept),
                views(reads),
                views(muts),
                vl,
                vf,
                tw@,
                tr@,
                pl,
            );
        }
    }
    out
}

/// **No UB and no data race from W0405 of the checker.** The parent CFG `cp`
/// spawns the task at `sp` and joins it at `jn`. If the checker finds no
/// W0405 conflict (`no_conflict`), the facts cover the model accesses, the
/// overlap function is sound, and the model accepts the parent (with the
/// spawn as a mutation of the task writes) and the task, then no run has UB
/// and the pending steps of the parent and the task do not race.
pub proof fn thm_w0405_no_race<P, C>(
    cp: Cfg,
    ssp: SState,
    annp: Seq<SState>,
    sp: Seq<bool>,
    jn: Seq<bool>,
    cc: Cfg,
    annc: Seq<SState>,
    ov: spec_fn(P, P) -> bool,
    kept: spec_fn(P) -> bool,
    reads: Seq<Seq<P>>,
    muts: Seq<Seq<P>>,
    lends: Seq<Seq<P>>,
    frees: Seq<Seq<(P, C)>>,
    tw: Seq<P>,
    tr: Seq<P>,
    pl: spec_fn(P) -> Group,
    sched: Seq<nat>,
    trace: Seq<TState>,
)
    requires
        cfg_wf(cp),
        sp.len() == cp.len(),
        jn.len() == cp.len(),
        tfacts_ok(cp, annp, cc, annc, reads, muts, tw, tr, pl),
        ov_sound(ov, pl),
        no_conflict(cp, sp, jn, ov, kept, reads, muts, lends, frees, tw, tr),
        inv(tview(trace[0], 0), ssp),
        cfg_check(cp, ssp, annp),
        cfg_check(cc, annc[0], annc),
        spawn_start(cp, annp, sp, annc),
        spawn_kill(cp, annp, sp, wr(cc, annc)),
        cfg_no_frees(cc),
        pno_frees(cp, sp, act_lfp(cp, sp, jn)),
        is_strace(cp, cc, sp, jn, sched, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() && #[trigger] trace[k].t0.pc < cp.len() ==> !ub(
            tview(trace[k], 0),
            cp[trace[k].t0.pc as int].instr,
        ),
        forall|k: int| 0 <= k < trace.len() && #[trigger] running(cc, trace[k]) ==> !ub(
            tview(trace[k], 1),
            cc[trace[k].t1.pc as int].instr,
        ),
        forall|k: int|
            0 <= k < trace.len() && #[trigger] running(cc, trace[k]) && trace[k].t0.pc < cp.len() ==> {
                let i = cp[trace[k].t0.pc as int].instr;
                let j = cc[trace[k].t1.pc as int].instr;
                &&& acc_race_free(tview(trace[k], 0), i, tview(trace[k], 1), j)
                &&& acc_race_free(tview(trace[k], 1), j, tview(trace[k], 0), i)
            },
{
    thm_w0405_model(cp, annp, sp, jn, cc, annc, ov, kept, reads, muts, lends, frees, tw, tr, pl);
    task_soundness_spawn(cp, ssp, annp, sp, jn, act_lfp(cp, sp, jn), cc, annc, sched, trace);
}

} // verus!
