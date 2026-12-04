//! W0405 for one task: the nodes where the task is active, and the first
//! conflict at each of these nodes.
//!
//! The rules in `spec/weft.dl`:
//!
//! ```text
//! active(T, Q)        :- spawned_at(T, P), cfg_edge(P, Q).
//! active(T, Q)        :- active(T, P), cfg_edge(P, Q), !joined_at(T, P).
//! task_conflict(T, P) :- active(T, P), task_writes(T, M), accesses(P, A), overlaps(M, A).
//! task_conflict(T, P) :- active(T, P), task_reads(T, A), mutates_at(P, M), overlaps(M, A).
//! task_conflict(T, P) :- active(T, P), task_accesses(T, A), frees_at(P, M), overlaps(M, A),
//!                        !kept(T, M).
//! task_conflict(T, P) :- active(T, P), task_accesses(T, A), lends_mut(P, M), overlaps(M, A).
//! ```
//!
//! [`task_conflicts`] computes `active` with [`crate::dataflow::propagate`]
//! and then [`node_conflict`] at each active node. The postcondition is
//! exact: the result at node `i` is `Some` if and only if `i` is in the least
//! fixpoint of `active` and `spec_node_conflict` holds at `i`. The places are
//! of any type `P`. The caller gives `overlaps` and `kept` as functions with
//! no precondition and with one result for each argument
//! (`crate::factgen::spec_det`, `spec_det1`). The search order is the order
//! of the checker before this module, so the diagnostics do not change.
//!
//! `proofs/link` includes this file (`proofs/link/src/tasks_link.rs`). There
//! the result links to the access rule `w0405` of the task model
//! (`proofs/borrowing/src/tasks_cfg.rs`). `proofs/verify-all.sh` verifies it.

use crate::dataflow::propagate;
use vstd::prelude::*;

verus! {

/// The exec function `f` has no precondition, and its result depends only
/// on its argument.
pub open spec fn spec_det1<P, F: Fn(P) -> bool>(f: F) -> bool {
    &&& forall|m: P| #[trigger] f.requires((m,))
    &&& forall|m: P| #[trigger] f.ensures((m,), true) ==> !f.ensures((m,), false)
}

/// The predicate that a `spec_det1` function `f` computes.
pub open spec fn spec_pred<P, F: Fn(P) -> bool>(f: F) -> spec_fn(P) -> bool {
    |m: P| f.ensures((m,), true)
}

/// Some place `y` of `ys` has `ov(y, x)`.
pub open spec fn spec_any_left<P>(ov: spec_fn(P, P) -> bool, ys: Seq<P>, x: P) -> bool {
    exists|k: int| 0 <= k < ys.len() && #[trigger] ov(ys[k], x)
}

/// Some place `y` of `ys` has `ov(x, y)`.
pub open spec fn spec_any_right<P>(ov: spec_fn(P, P) -> bool, x: P, ys: Seq<P>) -> bool {
    exists|k: int| 0 <= k < ys.len() && #[trigger] ov(x, ys[k])
}

/// `task_conflict` at one node: the node reads `reads`, mutates `muts`,
/// lends `lends` to a function value and frees `frees`; the task writes `tw`
/// and reads `tr`.
pub open spec fn spec_node_conflict<P, C>(
    ov: spec_fn(P, P) -> bool,
    kept: spec_fn(P) -> bool,
    reads: Seq<P>,
    muts: Seq<P>,
    lends: Seq<P>,
    frees: Seq<(P, C)>,
    tw: Seq<P>,
    tr: Seq<P>,
) -> bool {
    ||| exists|a: int| 0 <= a < reads.len() && #[trigger] spec_any_left(ov, tw, reads[a])
    ||| exists|a: int| 0 <= a < muts.len() && #[trigger] spec_any_left(ov, tw, muts[a])
    ||| exists|m: int| 0 <= m < muts.len() && #[trigger] spec_any_right(ov, muts[m], tr)
    ||| exists|m: int|
        0 <= m < lends.len() && (#[trigger] spec_any_right(ov, lends[m], tr) || spec_any_right(ov, lends[m], tw))
    ||| exists|f: int|
        0 <= f < frees.len() && !kept(frees[f].0) && (#[trigger] spec_any_right(ov, frees[f].0, tr)
            || spec_any_right(ov, frees[f].0, tw))
}

/// The first conflict at a node: the place of the task, the place of the
/// node, whether the place of the task is a write of the task, the cause of
/// a free, and whether the node lends the place.
pub struct TaskHit<P, C> {
    /// The place that the task reads or writes.
    pub task_place: P,
    /// The place that the node accesses, mutates, lends or frees.
    pub node_place: P,
    /// The place of the task is a write of the task.
    pub task_writes: bool,
    /// The node frees the place, with this cause.
    pub free: Option<C>,
    /// The node lends the place to a function value.
    pub lends: bool,
}

/// The first `k` with `ov(ys[k], x)`.
fn find_left<P: Copy, F: Fn(P, P) -> bool>(ys: &[P], x: P, ov: &F) -> (r: Option<usize>)
    requires
        crate::factgen::spec_det(*ov),
    ensures
        r is None <==> !spec_any_left(crate::factgen::spec_rel(*ov), ys@, x),
        r matches Some(k) ==> k < ys.len(),
{
    let mut k: usize = 0;
    while k < ys.len()
        invariant
            k <= ys.len(),
            crate::factgen::spec_det(*ov),
            forall|j: int| 0 <= j < k ==> !(#[trigger] crate::factgen::spec_rel(*ov)(ys@[j], x)),
        decreases ys.len() - k,
    {
        if ov(ys[k], x) {
            assert(crate::factgen::spec_rel(*ov)(ys@[k as int], x));
            return Some(k);
        }
        assert(!crate::factgen::spec_rel(*ov)(ys@[k as int], x));
        k += 1;
    }
    None
}

/// The first `k` with `ov(x, ys[k])`.
fn find_right<P: Copy, F: Fn(P, P) -> bool>(x: P, ys: &[P], ov: &F) -> (r: Option<usize>)
    requires
        crate::factgen::spec_det(*ov),
    ensures
        r is None <==> !spec_any_right(crate::factgen::spec_rel(*ov), x, ys@),
        r matches Some(k) ==> k < ys.len(),
{
    let mut k: usize = 0;
    while k < ys.len()
        invariant
            k <= ys.len(),
            crate::factgen::spec_det(*ov),
            forall|j: int| 0 <= j < k ==> !(#[trigger] crate::factgen::spec_rel(*ov)(x, ys@[j])),
        decreases ys.len() - k,
    {
        if ov(x, ys[k]) {
            assert(crate::factgen::spec_rel(*ov)(x, ys@[k as int]));
            return Some(k);
        }
        assert(!crate::factgen::spec_rel(*ov)(x, ys@[k as int]));
        k += 1;
    }
    None
}

/// The first conflict of the task at one node.
///
/// The order of the rules: a write of the task against each read and then each mutation of the
/// node; a read of the task against each mutation; each lent place against
/// the reads and then the writes of the task; each free that the task does
/// not keep against the reads and then the writes of the task.
#[allow(clippy::too_many_arguments)]
pub fn node_conflict<P: Copy, C: Copy, F: Fn(P, P) -> bool, K: Fn(P) -> bool>(
    reads: &[P],
    muts: &[P],
    lends: &[P],
    frees: &[(P, C)],
    tw: &[P],
    tr: &[P],
    ov: &F,
    kept: &K,
) -> (r: Option<TaskHit<P, C>>)
    requires
        crate::factgen::spec_det(*ov),
        spec_det1(*kept),
    ensures
        r is Some <==> spec_node_conflict(
            crate::factgen::spec_rel(*ov),
            spec_pred(*kept),
            reads@,
            muts@,
            lends@,
            frees@,
            tw@,
            tr@,
        ),
{
    let ghost sov = crate::factgen::spec_rel(*ov);
    let ghost skept = spec_pred(*kept);
    let mut i: usize = 0;
    while i < reads.len()
        invariant
            i <= reads.len(),
            crate::factgen::spec_det(*ov),
            sov == crate::factgen::spec_rel(*ov),
            forall|j: int| 0 <= j < i ==> !(#[trigger] spec_any_left(sov, tw@, reads@[j])),
        decreases reads.len() - i,
    {
        let a = reads[i];
        if let Some(k) = find_left(tw, a, ov) {
            return Some(TaskHit { task_place: tw[k], node_place: a, task_writes: true, free: None, lends: false });
        }
        i += 1;
    }
    let mut i: usize = 0;
    while i < muts.len()
        invariant
            i <= muts.len(),
            crate::factgen::spec_det(*ov),
            sov == crate::factgen::spec_rel(*ov),
            forall|j: int| 0 <= j < reads@.len() ==> !(#[trigger] spec_any_left(sov, tw@, reads@[j])),
            forall|j: int| 0 <= j < i ==> !(#[trigger] spec_any_left(sov, tw@, muts@[j])),
        decreases muts.len() - i,
    {
        let a = muts[i];
        if let Some(k) = find_left(tw, a, ov) {
            return Some(TaskHit { task_place: tw[k], node_place: a, task_writes: true, free: None, lends: false });
        }
        i += 1;
    }
    let mut i: usize = 0;
    while i < muts.len()
        invariant
            i <= muts.len(),
            crate::factgen::spec_det(*ov),
            sov == crate::factgen::spec_rel(*ov),
            forall|j: int| 0 <= j < reads@.len() ==> !(#[trigger] spec_any_left(sov, tw@, reads@[j])),
            forall|j: int| 0 <= j < muts@.len() ==> !(#[trigger] spec_any_left(sov, tw@, muts@[j])),
            forall|j: int| 0 <= j < i ==> !(#[trigger] spec_any_right(sov, muts@[j], tr@)),
        decreases muts.len() - i,
    {
        let m = muts[i];
        if let Some(k) = find_right(m, tr, ov) {
            return Some(TaskHit { task_place: tr[k], node_place: m, task_writes: false, free: None, lends: false });
        }
        i += 1;
    }
    let mut i: usize = 0;
    while i < lends.len()
        invariant
            i <= lends.len(),
            crate::factgen::spec_det(*ov),
            sov == crate::factgen::spec_rel(*ov),
            forall|j: int| 0 <= j < reads@.len() ==> !(#[trigger] spec_any_left(sov, tw@, reads@[j])),
            forall|j: int| 0 <= j < muts@.len() ==> !(#[trigger] spec_any_left(sov, tw@, muts@[j])),
            forall|j: int| 0 <= j < muts@.len() ==> !(#[trigger] spec_any_right(sov, muts@[j], tr@)),
            forall|j: int|
                #![trigger lends@[j]]
                0 <= j < i ==> !spec_any_right(sov, lends@[j], tr@) && !spec_any_right(
                    sov,
                    lends@[j],
                    tw@,
                ),
        decreases lends.len() - i,
    {
        let m = lends[i];
        if let Some(k) = find_right(m, tr, ov) {
            return Some(TaskHit { task_place: tr[k], node_place: m, task_writes: false, free: None, lends: true });
        }
        if let Some(k) = find_right(m, tw, ov) {
            return Some(TaskHit { task_place: tw[k], node_place: m, task_writes: true, free: None, lends: true });
        }
        i += 1;
    }
    let mut i: usize = 0;
    while i < frees.len()
        invariant
            i <= frees.len(),
            crate::factgen::spec_det(*ov),
            spec_det1(*kept),
            sov == crate::factgen::spec_rel(*ov),
            skept == spec_pred(*kept),
            forall|j: int| 0 <= j < reads@.len() ==> !(#[trigger] spec_any_left(sov, tw@, reads@[j])),
            forall|j: int| 0 <= j < muts@.len() ==> !(#[trigger] spec_any_left(sov, tw@, muts@[j])),
            forall|j: int| 0 <= j < muts@.len() ==> !(#[trigger] spec_any_right(sov, muts@[j], tr@)),
            forall|j: int|
                #![trigger lends@[j]]
                0 <= j < lends@.len() ==> !spec_any_right(sov, lends@[j], tr@) && !spec_any_right(
                    sov,
                    lends@[j],
                    tw@,
                ),
            forall|j: int|
                #![trigger frees@[j]]
                0 <= j < i ==> skept(frees@[j].0) || (!spec_any_right(sov, frees@[j].0, tr@)
                    && !spec_any_right(sov, frees@[j].0, tw@)),
        decreases frees.len() - i,
    {
        let (m, cause) = frees[i];
        if kept(m) {
            assert(skept(frees@[i as int].0));
            i += 1;
            continue;
        }
        assert(!skept(frees@[i as int].0));
        if let Some(k) = find_right(m, tr, ov) {
            return Some(TaskHit { task_place: tr[k], node_place: m, task_writes: false, free: Some(cause), lends: false });
        }
        if let Some(k) = find_right(m, tw, ov) {
            return Some(TaskHit { task_place: tw[k], node_place: m, task_writes: true, free: Some(cause), lends: false });
        }
        i += 1;
    }
    None
}

/// The views of the node lists have one entry for each node.
pub open spec fn spec_nodes<P>(v: &[Vec<P>], n: int) -> bool {
    v@.len() == n
}

/// W0405 for one task.
///
/// `succ` is the CFG, `gen` marks the `spawned_at`
/// nodes and `kill` the `joined_at` nodes of the task. `reads`, `muts`,
/// `lends` and `frees` give the places of each node; `tw` and `tr` are the
/// writes and the reads of the task. The result at node `i` is `Some` if and
/// only if the task is active at `i` (the least fixpoint) and the node has a
/// conflict with the task.
#[allow(clippy::too_many_arguments)]
pub fn task_conflicts<P: Copy, C: Copy, F: Fn(P, P) -> bool, K: Fn(P) -> bool>(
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
) -> (out: Vec<Option<TaskHit<P, C>>>)
    requires
        crate::dataflow::spec_well_formed(crate::dataflow::spec_view(succ), gen@, kill@),
        spec_nodes(reads, succ@.len() as int),
        spec_nodes(muts, succ@.len() as int),
        spec_nodes(lends, succ@.len() as int),
        spec_nodes(frees, succ@.len() as int),
        crate::factgen::spec_det(*ov),
        spec_det1(*kept),
    ensures
        out.len() == succ.len(),
        forall|i: int|
            0 <= i < out.len() ==> (#[trigger] out[i] is Some <==> (crate::dataflow::spec_in_lfp(crate::dataflow::spec_view(succ), gen@, kill@, i)
                && spec_node_conflict(
                crate::factgen::spec_rel(*ov),
                spec_pred(*kept),
                reads@[i]@,
                muts@[i]@,
                lends@[i]@,
                frees@[i]@,
                tw@,
                tr@,
            ))),
{
    let active = propagate(succ, gen, kill);
    let n = active.len();
    let mut out: Vec<Option<TaskHit<P, C>>> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == active.len(),
            n == succ.len(),
            reads@.len() == n,
            muts@.len() == n,
            lends@.len() == n,
            frees@.len() == n,
            out.len() == i,
            crate::factgen::spec_det(*ov),
            spec_det1(*kept),
            forall|x: int|
                0 <= x < n ==> #[trigger] active[x] == crate::dataflow::spec_in_lfp(crate::dataflow::spec_view(succ), gen@, kill@, x),
            forall|x: int|
                0 <= x < i ==> (#[trigger] out[x] is Some <==> (crate::dataflow::spec_in_lfp(crate::dataflow::spec_view(succ), gen@, kill@, x)
                    && spec_node_conflict(
                    crate::factgen::spec_rel(*ov),
                    spec_pred(*kept),
                    reads@[x]@,
                    muts@[x]@,
                    lends@[x]@,
                    frees@[x]@,
                    tw@,
                    tr@,
                ))),
        decreases n - i,
    {
        if active[i] {
            let hit = node_conflict(
                reads[i].as_slice(),
                muts[i].as_slice(),
                lends[i].as_slice(),
                frees[i].as_slice(),
                tw,
                tr,
                ov,
                kept,
            );
            out.push(hit);
        } else {
            out.push(None);
        }
        i += 1;
    }
    out
}

} // verus!
