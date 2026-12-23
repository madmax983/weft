//! W0302, W0501, W0502, W0304 and W0604: moves and values that are not set,
//! as verified code.
//!
//! The spec rules:
//!
//! ```text
//! moved(V, Q)           :- moved_at(V, P), cfg_edge(P, Q), !renews_at(V, P).
//! moved(V, Q)           :- moved(V, P), cfg_edge(P, Q), !rebound_at(V, P).
//! use_after_move(V, P)  :- uses(V, P), moved(V, P).
//! unset(V, Q)           :- unset_at(V, P), cfg_edge(P, Q).
//! unset(V, Q)           :- unset(V, P), cfg_edge(P, Q), !rebound_at(V, P).
//! use_before_set(V, P)  :- uses(V, P), unset(V, P).
//! moved_immovable(V, P) :- moved_at(V, P), immovable(V).
//! ```
//!
//! `moved` and `unset` have the same form: a gen relation and the kill
//! relation `rebound_at`. The gen nodes of `moved` are the nodes of
//! `moved_at` that are not in `renews_at` (`spec_move_gen`, ADR 0026), and
//! the gen relation of `unset` is `unset_at`. `spec_flow_from` is the
//! least set that is closed under the two rules, for one variable and a
//! gen list. `spec_moved` is the same for the gen nodes of `moved`, and
//! `lemma_moved_gen` gives it from the gen list of [`moves_violations`]
//! (`minus` of `moved_at` and `renews_at`).
//! [`moves_violations`] gives exactly the pairs of `spec_use_after_move`,
//! `spec_use_before_set` and `spec_moved_immovable`. For each variable with
//! a gen node and a use, it runs `reach_targets` of `flows.rs`: two verified
//! propagations in the region of the uses.
//!
//! `proofs/link` includes this file. `cargo xtask verify` verifies it.

use crate::flows::{adjacency, check_monotone, falses, minus, reach_targets, zeros, FlowFacts};
use crate::flows_linear::rows_of;
use vstd::prelude::*;

verus! {

/// The set `s` is closed under the two rules of a flow from the gen
/// relation `g` for variable `v`: `moved` with `g` = `moved_at`, or `unset`
/// with `g` = `unset_at`.
pub open spec fn spec_flow_closed(
    f: &FlowFacts,
    g: Seq<(usize, usize)>,
    v: int,
    s: Set<int>,
) -> bool {
    &&& forall|p: int, q: int| crate::flows::spec_has(g, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q) ==> s.contains(q)
    &&& forall|p: int, q: int|
        s.contains(p) && !crate::flows::spec_rebound_at(f, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)
            ==> s.contains(q)
}

/// Node `q` is in each set that is closed under the rules.
pub open spec fn spec_flow_from(f: &FlowFacts, g: Seq<(usize, usize)>, v: int, q: int) -> bool {
    forall|s: Set<int>| #[trigger] spec_flow_closed(f, g, v, s) ==> s.contains(q)
}

/// A gen node of `moved(V, _)`: `moved_at(V, P)` and not `renews_at(V, P)`.
pub open spec fn spec_move_gen(f: &FlowFacts, v: int, p: int) -> bool {
    crate::flows::spec_moved_at(f, v, p) && !crate::flows::spec_has(f.renews_at@, v, p)
}

/// The set `s` is closed under the two rules of `moved(V, _)`.
pub open spec fn spec_moved_closed(f: &FlowFacts, v: int, s: Set<int>) -> bool {
    &&& forall|p: int, q: int| spec_move_gen(f, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q) ==> s.contains(q)
    &&& forall|p: int, q: int|
        s.contains(p) && !crate::flows::spec_rebound_at(f, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)
            ==> s.contains(q)
}

/// `moved(V, Q)`: `q` is in each set that is closed under the rules.
pub open spec fn spec_moved(f: &FlowFacts, v: int, q: int) -> bool {
    forall|s: Set<int>| #[trigger] spec_moved_closed(f, v, s) ==> s.contains(q)
}

/// The flow of a gen list with exactly the gen nodes of `moved` is
/// `moved`: the closed sets of the two are the same.
pub proof fn lemma_moved_gen(f: &FlowFacts, g: Seq<(usize, usize)>)
    requires
        forall|v: int, p: int| #[trigger] crate::flows::spec_has(g, v, p) == spec_move_gen(f, v, p),
    ensures
        forall|v: int, q: int| #[trigger] spec_flow_from(f, g, v, q) == spec_moved(f, v, q),
{
    assert forall|v: int, s: Set<int>| #[trigger] spec_flow_closed(f, g, v, s) == spec_moved_closed(f, v, s) by {
        if spec_flow_closed(f, g, v, s) {
            assert forall|p: int, q: int| spec_move_gen(f, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)
                implies s.contains(q) by {
                assert(crate::flows::spec_has(g, v, p));
            }
        }
        if spec_moved_closed(f, v, s) {
            assert forall|p: int, q: int| crate::flows::spec_has(g, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)
                implies s.contains(q) by {
                assert(spec_move_gen(f, v, p));
            }
        }
    }
    assert forall|v: int, q: int| #[trigger] spec_flow_from(f, g, v, q) == spec_moved(f, v, q) by {
        if spec_flow_from(f, g, v, q) {
            assert forall|s: Set<int>| #[trigger] spec_moved_closed(f, v, s) implies s.contains(q) by {
                assert(spec_flow_closed(f, g, v, s));
            }
        }
        if spec_moved(f, v, q) {
            assert forall|s: Set<int>| #[trigger] spec_flow_closed(f, g, v, s) implies s.contains(q) by {
                assert(spec_moved_closed(f, v, s));
            }
        }
    }
}

/// `unset(V, Q)`.
pub open spec fn spec_unset(f: &FlowFacts, v: int, q: int) -> bool {
    spec_flow_from(f, f.unset_at@, v, q)
}

/// `use_after_move(V, P)` (W0302, W0501, W0502).
pub open spec fn spec_use_after_move(f: &FlowFacts, v: int, p: int) -> bool {
    crate::flows::spec_uses(f, v, p) && spec_moved(f, v, p)
}

/// `use_before_set(V, P)` (W0304).
pub open spec fn spec_use_before_set(f: &FlowFacts, v: int, p: int) -> bool {
    crate::flows::spec_uses(f, v, p) && spec_unset(f, v, p)
}

/// `moved_immovable(V, P)` (W0604).
pub open spec fn spec_moved_immovable(f: &FlowFacts, v: int, p: int) -> bool {
    crate::flows::spec_moved_at(f, v, p) && crate::flows::spec_immovable(f, v)
}

/// The violations, as `(V, P)` pairs, and the work of the searches.
#[derive(Debug)]
pub struct MovesOut {
    /// `use_after_move(V, P)`.
    pub use_after_move: Vec<(usize, usize)>,
    /// `use_before_set(V, P)`.
    pub use_before_set: Vec<(usize, usize)>,
    /// `moved_immovable(V, P)`.
    pub moved_immovable: Vec<(usize, usize)>,
    /// The number of searches: two for each variable with a gen node and a
    /// use.
    pub searches: usize,
    /// The sum of the sizes of the search regions (at most `usize::MAX`).
    pub region: usize,
}

/// The propagation with these gen and kill nodes gives the flow of `g`.
pub proof fn lemma_flow(
    f: &FlowFacts,
    g: Seq<(usize, usize)>,
    sv: Seq<Seq<usize>>,
    gen: Seq<bool>,
    kill: Seq<bool>,
    v: int,
)
    requires
        crate::flows::spec_flow_wf(f),
        crate::flows::spec_pairs_in(g, f.vars as int, f.nodes as int),
        sv.len() == f.nodes,
        gen.len() == f.nodes,
        kill.len() == f.nodes,
        forall|p: int, q: int| #[trigger]
            crate::dataflow::spec_edge(sv, p, q) == (0 <= p < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
        forall|p: int| 0 <= p < f.nodes ==> #[trigger] gen[p] == crate::flows::spec_has(g, v, p),
        forall|p: int| 0 <= p < f.nodes ==> #[trigger] kill[p] == crate::flows::spec_rebound_at(f, v, p),
    ensures
        forall|q: int| #[trigger] crate::dataflow::spec_in_lfp(sv, gen, kill, q) == spec_flow_from(f, g, v, q),
{
    assert forall|s: Set<int>| #[trigger]
        crate::dataflow::spec_closed(sv, gen, kill, s) == spec_flow_closed(f, g, v, s) by {
        if crate::dataflow::spec_closed(sv, gen, kill, s) {
            assert forall|p: int, q: int|
                crate::flows::spec_has(g, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q) implies s.contains(q) by {
                let i = choose|i: int|
                    0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                        && f.cfg_edge@[i].1 as int == q;
                assert(crate::dataflow::spec_edge(sv, p, q));
                assert(gen[p]);
            }
            assert forall|p: int, q: int|
                s.contains(p) && !crate::flows::spec_rebound_at(f, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)
                    implies s.contains(q) by {
                let i = choose|i: int|
                    0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                        && f.cfg_edge@[i].1 as int == q;
                assert(crate::dataflow::spec_edge(sv, p, q));
                assert(!kill[p]);
            }
        }
        if spec_flow_closed(f, g, v, s) {
            assert forall|p: int, q: int|
                0 <= p < gen.len() && gen[p] && #[trigger] crate::dataflow::spec_edge(sv, p, q) implies s.contains(
                q,
            ) by {
                assert(crate::flows::spec_cfg_edge(f, p, q));
            }
            assert forall|p: int, q: int|
                0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(sv, p, q)
                    implies s.contains(q) by {
                assert(crate::flows::spec_cfg_edge(f, p, q));
            }
        }
    }
    assert forall|q: int| #[trigger] crate::dataflow::spec_in_lfp(sv, gen, kill, q) == spec_flow_from(f, g, v, q) by {
        if crate::dataflow::spec_in_lfp(sv, gen, kill, q) {
            assert forall|s: Set<int>| #[trigger] spec_flow_closed(f, g, v, s) implies s.contains(
                q,
            ) by {
                assert(crate::dataflow::spec_closed(sv, gen, kill, s));
            }
        }
        if spec_flow_from(f, g, v, q) {
            assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(sv, gen, kill, s) implies s.contains(
                q,
            ) by {
                assert(spec_flow_closed(f, g, v, s));
            }
        }
    }
}

/// The uses that the flow of `g` reaches.
///
/// The result has exactly the pairs `(V, P)` with `uses(V, P)` and
/// `spec_flow_from(f, g, V, P)`. The second result counts the searches, and
/// the third result adds the sizes of their regions.
// Verus removes the proof blocks, so the branches can end the same.
#[allow(clippy::branches_sharing_code)]
pub fn reached_uses(
    f: &FlowFacts,
    succ: &[Vec<usize>],
    pred: &[Vec<usize>],
    g: &Vec<(usize, usize)>,
    ub: &[Vec<usize>],
    rb: &[Vec<usize>],
    rank: &[usize],
) -> (r: (Vec<(usize, usize)>, usize, usize))
    requires
        rank@.len() == f.nodes,
        crate::flows::spec_monotone(crate::dataflow::spec_view(succ), rank@),
        crate::flows::spec_flow_wf(f),
        crate::flows::spec_graph(f, succ@, pred@),
        crate::flows::spec_pairs_in(g@, f.vars as int, f.nodes as int),
        crate::flows_linear::spec_rows_of(f, ub@, f.uses@),
        crate::flows_linear::spec_rows_of(f, rb@, f.rebound_at@),
    ensures
        forall|w: int, p: int| #[trigger]
            crate::flows::spec_has(r.0@, w, p) == (crate::flows::spec_uses(f, w, p) && spec_flow_from(f, g@, w, p)),
{
    let n = f.nodes;
    let nv = f.vars;
    let sl = succ;
    let pl = pred;
    let ghost sv = crate::dataflow::spec_view(sl);
    let ghost pv = crate::dataflow::spec_view(pl);
    proof {
        assert(sv =~= Seq::new(succ@.len(), |i: int| succ@[i]@));
        assert(pv =~= Seq::new(pred@.len(), |i: int| pred@[i]@));
    }
    let gb = rows_of(f, g);
    // The work space of `reach_targets`: it clears each flag again, so the
    // variables use one work space, and a variable costs as much as its
    // region.
    let mut killm = falses(n);
    let mut tgtm = falses(n);
    let mut back = falses(n);
    let mut fwd = falses(n);
    // No evidence: `reach_targets` does not use this work space.
    let mut no_lab: Vec<usize> = Vec::new();
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut searches: usize = 0;
    let mut region: usize = 0;
    let mut v: usize = 0;
    while v < nv
        invariant
            v <= nv,
            n == f.nodes,
            nv == f.vars,
            crate::flows::spec_flow_wf(f),
            crate::flows::spec_pairs_in(g@, f.vars as int, f.nodes as int),
            sl@ == succ@,
            pl@ == pred@,
            sv == crate::dataflow::spec_view(sl),
            pv == crate::dataflow::spec_view(pl),
            succ@.len() == n,
            pred@.len() == n,
            forall|p: int, q: int| #[trigger]
                crate::dataflow::spec_edge(sv, p, q) == (0 <= p < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
            forall|q: int, p: int| #[trigger]
                crate::dataflow::spec_edge(pv, q, p) == (0 <= q < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
            forall|p: int, j: int|
                0 <= p < sv.len() && 0 <= j < sv[p].len() ==> (#[trigger] sv[p][j]) < sv.len(),
            forall|p: int, j: int|
                0 <= p < pv.len() && 0 <= j < pv[p].len() ==> (#[trigger] pv[p][j]) < pv.len(),
            crate::flows_linear::spec_rows_of(f, gb@, g@),
            crate::flows_linear::spec_rows_of(f, ub@, f.uses@),
            crate::flows_linear::spec_rows_of(f, rb@, f.rebound_at@),
            rank@.len() == n,
            crate::flows::spec_monotone(sv, rank@),
            crate::flows::spec_clear(killm@, n as int),
            crate::flows::spec_clear(tgtm@, n as int),
            crate::flows::spec_clear(back@, n as int),
            crate::flows::spec_clear(fwd@, n as int),
            forall|w: int, p: int| #[trigger]
                crate::flows::spec_has(out@, w, p) == (0 <= w < v && crate::flows::spec_uses(f, w, p) && spec_flow_from(
                    f,
                    g@,
                    w,
                    p,
                )),
        decreases nv - v,
    {
        let ghost vi = v as int;
        if !gb[v].is_empty() && !ub[v].is_empty() {
            let ghost gen = crate::flows::spec_mask(n as int, gb@[vi]@);
            let ghost kill = crate::flows::spec_mask(n as int, rb@[vi]@);
            proof {
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] gen[p] == crate::flows::spec_has(
                    g@,
                    vi,
                    p,
                ) by {
                    assert(crate::flows::spec_row_has(gb@[vi]@, p) == crate::flows::spec_has(g@, vi, p));
                }
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] kill[p]
                    == crate::flows::spec_rebound_at(f, vi, p) by {
                    assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                }
                lemma_flow(f, g@, sv, gen, kill, vi);
                assert forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) == crate::dataflow::spec_edge(
                    pv,
                    q,
                    p,
                ) by {}
            }
            // The least rank of a gen node: a gen node reaches no node of a
            // lower rank.
            let grow = gb[v].as_slice();
            let mut low: usize = usize::MAX;
            let mut k: usize = 0;
            while k < grow.len()
                invariant
                    k <= grow.len(),
                    rank@.len() == n,
                    forall|kk: int| 0 <= kk < grow@.len() ==> (#[trigger] grow@[kk]) < n,
                    forall|kk: int| 0 <= kk < k ==> rank@[#[trigger] grow@[kk] as int] >= low,
                decreases grow.len() - k,
            {
                if rank[grow[k]] < low {
                    low = rank[grow[k]];
                }
                k += 1;
            }
            proof {
                assert(grow@ == gb@[vi]@);
                assert forall|kk: int| 0 <= kk < grow@.len() implies rank@[#[trigger] grow@[kk] as int] >= low by {};
            }
            let row = ub[v].as_slice();
            let krow = rb[v].as_slice();
            proof {
                assert(krow@ == rb@[vi]@);
                assert forall|kk: int| 0 <= kk < krow@.len() implies (#[trigger] krow@[kk]) < n by {};
                assert forall|kk: int| 0 <= kk < row@.len() implies (#[trigger] row@[kk]) < n by {};
                assert(sl@.len() == n);
                assert forall|p: int, j: int|
                    0 <= p < sl@.len() && 0 <= j < sl@[p]@.len() implies (#[trigger] sl@[p]@[j]) < sl@.len() by {
                    assert(sv[p] == sl@[p]@);
                }
                assert forall|p: int, j: int|
                    0 <= p < pl@.len() && 0 <= j < pl@[p]@.len() implies (#[trigger] pl@[p]@[j]) < pl@.len() by {
                    assert(pv[p] == pl@[p]@);
                }
            }
            let (hits, size, _) = reach_targets(
                sl,
                pl,
                grow,
                krow,
                row,
                rank,
                low,
                &mut killm,
                &mut tgtm,
                &mut back,
                &mut fwd,
                false,
                &mut no_lab,
            );
            proof {
                assert(crate::flows::spec_mask(sl@.len() as int, grow@) == gen);
                assert(crate::flows::spec_mask(sl@.len() as int, krow@) == kill);
            }
            if searches < usize::MAX - 2 {
                searches += 2;
            }
            if size <= usize::MAX - region {
                region += size;
            } else {
                region = usize::MAX;
            }
            let ghost before = out@;
            let mut j: usize = 0;
            while j < row.len()
                invariant
                    j <= row.len(),
                    vi == v as int,
                    v < nv,
                    n == f.nodes,
                    nv == f.vars,
                    row@ == ub@[vi]@,
                    hits@.len() == row@.len(),
                    crate::flows::spec_clear(killm@, n as int),
                    crate::flows::spec_clear(tgtm@, n as int),
                    crate::flows::spec_clear(back@, n as int),
                    crate::flows::spec_clear(fwd@, n as int),
                    forall|jj: int| 0 <= jj < row@.len() ==> (#[trigger] row@[jj]) < n,
                    forall|jj: int|
                        0 <= jj < row@.len() ==> #[trigger] hits@[jj] == crate::dataflow::spec_in_lfp(
                            sv,
                            gen,
                            kill,
                            row@[jj] as int,
                        ),
                    forall|w: int, p: int| #[trigger]
                        crate::flows::spec_has(out@, w, p) == (crate::flows::spec_has(before, w, p) || (w == vi && exists|
                            j2: int,
                        |
                            0 <= j2 < j && row@[j2] as int == p && hits@[j2])),
                decreases row.len() - j,
            {
                let p = row[j];
                let ghost b2 = out@;
                if hits[j] {
                    out.push((v, p));
                    proof {
                        crate::flows::lemma_has_push(b2, v, p);
                    };
                }
                proof {
                    assert forall|w: int, p2: int| #[trigger] crate::flows::spec_has(out@, w, p2) == (crate::flows::spec_has(
                        before,
                        w,
                        p2,
                    ) || (w == vi && exists|j2: int|
                        0 <= j2 < j + 1 && row@[j2] as int == p2 && hits@[j2])) by {
                        if exists|j2: int| 0 <= j2 < j + 1 && row@[j2] as int == p2 && hits@[j2] {
                            let j2 = choose|j2: int|
                                0 <= j2 < j + 1 && row@[j2] as int == p2 && hits@[j2];
                            if j2 < j {
                                assert(exists|j3: int|
                                    0 <= j3 < j && row@[j3] as int == p2 && hits@[j3]);
                            }
                        }
                        if exists|j3: int| 0 <= j3 < j && row@[j3] as int == p2 && hits@[j3] {
                            let j3 = choose|j3: int| 0 <= j3 < j && row@[j3] as int == p2 && hits@[j3];
                            assert(0 <= j3 < j + 1);
                        }
                        if w == vi && p2 == p as int && hits@[j as int] {
                            assert(row@[j as int] as int == p2);
                        }
                    }
                }
                j += 1;
            }
            proof {
                assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(out@, w, p) == (0 <= w < vi + 1
                    && crate::flows::spec_uses(f, w, p) && spec_flow_from(f, g@, w, p)) by {
                    if w == vi {
                        assert(crate::flows::spec_row_has(ub@[vi]@, p) == crate::flows::spec_uses(f, vi, p));
                        if exists|j2: int|
                            0 <= j2 < row@.len() && row@[j2] as int == p && hits@[j2] {
                            let j2 = choose|j2: int|
                                0 <= j2 < row@.len() && row@[j2] as int == p && hits@[j2];
                            assert(crate::flows::spec_row_has(ub@[vi]@, p));
                        }
                        if crate::flows::spec_uses(f, vi, p) && spec_flow_from(f, g@, vi, p) {
                            assert(crate::flows::spec_row_has(ub@[vi]@, p));
                            let j2 = choose|j2: int| 0 <= j2 < row@.len() && row@[j2] as int == p;
                            assert(hits@[j2]);
                        }
                    }
                }
            };
        } else {
            proof {
                assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(out@, w, p) == (0 <= w < vi + 1
                    && crate::flows::spec_uses(f, w, p) && spec_flow_from(f, g@, w, p)) by {
                    if w == vi && crate::flows::spec_uses(f, vi, p) && spec_flow_from(f, g@, vi, p) {
                        assert(crate::flows::spec_row_has(ub@[vi]@, p) == crate::flows::spec_uses(f, vi, p));
                        let j2 = choose|j2: int|
                            0 <= j2 < ub@[vi]@.len() && ub@[vi]@[j2] as int == p;
                        // With no gen node, the empty set is closed.
                        let e = Set::<int>::empty();
                        assert forall|p2: int, q: int|
                            crate::flows::spec_has(g@, vi, p2) && #[trigger] crate::flows::spec_cfg_edge(f, p2, q) implies e.contains(
                            q,
                        ) by {
                            assert(crate::flows::spec_row_has(gb@[vi]@, p2));
                            let k = choose|k: int|
                                0 <= k < gb@[vi]@.len() && gb@[vi]@[k] as int == p2;
                        }
                        assert(spec_flow_closed(f, g@, vi, e));
                    }
                }
            };
        }
        v += 1;
    }
    proof {
        assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(out@, w, p) == (crate::flows::spec_uses(f, w, p)
            && spec_flow_from(f, g@, w, p)) by {
            if crate::flows::spec_uses(f, w, p) {
                let k = choose|k: int|
                    0 <= k < f.uses@.len() && (#[trigger] f.uses@[k]).0 as int == w && f.uses@[k].1
                        as int == p;
            }
        }
    }
    (out, searches, region)
}

/// The violations of W0302, W0501, W0502, W0304 and W0604: exactly the
/// pairs of `spec_use_after_move`, `spec_use_before_set` and
/// `spec_moved_immovable`.
pub fn moves_violations(f: &FlowFacts, rank: &[usize]) -> (r: MovesOut)
    requires
        crate::flows::spec_flow_wf(f),
    ensures
        forall|v: int, p: int| #[trigger]
            crate::flows::spec_has(r.use_after_move@, v, p) == spec_use_after_move(f, v, p),
        forall|v: int, p: int| #[trigger]
            crate::flows::spec_has(r.use_before_set@, v, p) == spec_use_before_set(f, v, p),
        forall|v: int, p: int| #[trigger]
            crate::flows::spec_has(r.moved_immovable@, v, p) == spec_moved_immovable(f, v, p),
{
    let mut imm: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < f.moved_at.len()
        invariant
            i <= f.moved_at.len(),
            crate::flows::spec_flow_wf(f),
            forall|w: int, p: int| #[trigger]
                crate::flows::spec_has(imm@, w, p) == (exists|i2: int|
                    0 <= i2 < i && (#[trigger] f.moved_at@[i2]).0 as int == w && f.moved_at@[i2].1
                        as int == p && crate::flows::spec_immovable(f, w)),
        decreases f.moved_at.len() - i,
    {
        let (w, p) = f.moved_at[i];
        let ghost before = imm@;
        if f.immovable[w] {
            imm.push((w, p));
            proof {
                crate::flows::lemma_has_push(before, w, p);
            };
        }
        proof {
            assert forall|w2: int, p2: int| #[trigger] crate::flows::spec_has(imm@, w2, p2) == (exists|i2: int|
                0 <= i2 < i + 1 && (#[trigger] f.moved_at@[i2]).0 as int == w2 && f.moved_at@[i2].1
                    as int == p2 && crate::flows::spec_immovable(f, w2)) by {
                if exists|i2: int|
                    0 <= i2 < i + 1 && (#[trigger] f.moved_at@[i2]).0 as int == w2
                        && f.moved_at@[i2].1 as int == p2 && crate::flows::spec_immovable(f, w2) {
                    let i2 = choose|i2: int|
                        0 <= i2 < i + 1 && (#[trigger] f.moved_at@[i2]).0 as int == w2
                            && f.moved_at@[i2].1 as int == p2 && crate::flows::spec_immovable(f, w2);
                    if i2 < i {
                        assert(crate::flows::spec_has(before, w2, p2));
                    }
                }
                if crate::flows::spec_has(before, w2, p2) {
                    let i3 = choose|i3: int|
                        0 <= i3 < i && (#[trigger] f.moved_at@[i3]).0 as int == w2
                            && f.moved_at@[i3].1 as int == p2 && crate::flows::spec_immovable(f, w2);
                    assert(0 <= i3 < i + 1);
                }
                if w2 == w as int && p2 == p as int && f.immovable@[w as int] {
                    assert(f.moved_at@[i as int].0 as int == w2);
                }
            }
        }
        i += 1;
    }
    let (succ, pred) = adjacency(f);
    let ub = rows_of(f, &f.uses);
    let rb = rows_of(f, &f.rebound_at);
    // The ranks of the caller are a hint. They count only if each edge goes
    // to a node with the same rank or a higher rank. Else all ranks are 0.
    let zero = zeros(f.nodes);
    let ss = succ.as_slice();
    proof {
        let sv = crate::dataflow::spec_view(ss);
        let sg = Seq::new(succ@.len(), |i: int| succ@[i]@);
        assert forall|p: int, j: int|
            0 <= p < ss@.len() && 0 <= j < ss@[p]@.len() implies (#[trigger] ss@[p]@[j]) < ss@.len() by {
            assert(sg[p] == ss@[p]@);
        };
        assert(sv =~= Seq::new(succ@.len(), |i: int| succ@[i]@));
        assert forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) implies zero@[p] <= zero@[q] by {
            let j = choose|j: int| 0 <= j < sv[p].len() && sv[p][j] as int == q;
            assert(0 <= p < f.nodes && 0 <= q < f.nodes);
        };
    }
    let rk: &[usize] = if check_monotone(ss, rank) {
        rank
    } else {
        zero.as_slice()
    };
    // The gen nodes of `moved`: a node of `renews_at` gives the variable
    // a new value after its move (ADR 0026).
    let gm = minus(&f.moved_at, &f.renews_at);
    proof {
        assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(gm@, w, p) == spec_move_gen(f, w, p) by {}
        lemma_moved_gen(f, gm@);
    }
    let (uam, s1, r1) = reached_uses(f, ss, &pred, &gm, &ub, &rb, rk);
    let (ubs, s2, r2) = reached_uses(f, ss, &pred, &f.unset_at, &ub, &rb, rk);
    let searches = if s1 <= usize::MAX - s2 {
        s1 + s2
    } else {
        usize::MAX
    };
    let region = if r1 <= usize::MAX - r2 {
        r1 + r2
    } else {
        usize::MAX
    };
    proof {
        assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(imm@, w, p) == spec_moved_immovable(
            f,
            w,
            p,
        ) by {
            if spec_moved_immovable(f, w, p) {
                let i2 = choose|i2: int|
                    0 <= i2 < f.moved_at@.len() && (#[trigger] f.moved_at@[i2]).0 as int == w
                        && f.moved_at@[i2].1 as int == p;
                assert(0 <= i2 < f.moved_at@.len() && f.moved_at@[i2].0 as int == w
                    && f.moved_at@[i2].1 as int == p && crate::flows::spec_immovable(f, w));
            }
        }
    }
    MovesOut { use_after_move: uam, use_before_set: ubs, moved_immovable: imm, searches, region }
}

} // verus!
