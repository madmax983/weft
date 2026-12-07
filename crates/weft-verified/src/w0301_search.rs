//! The W0301 decision of the checker (track P, "The W0301 search as built"
//! in `docs/plan/core-ir.md` 6).
//!
//! The checker reports `error(R, P)` of `spec/weft.dl` (W0301): a use of a
//! reference after a node that invalidates it, on a path with no node that
//! rebinds it. [`errors`] makes this decision on the row form of the facts
//! ([`FactRows`]). Its postcondition is the relation of the spec on the rows
//! (`copies::spec_rows_error`): the result has a hit `(v, n)` if and only if
//! the spec has `error(v, n)`. The certificates are about the same relation
//! (`thm_copies_w0301_all`, `thm_copies_w0301_pruned`). So a body that the
//! checker accepts has no W0301 error of the spec, also where no
//! certificate ran.
//!
//! The search for one reference `v`:
//!
//! 1. **The gen nodes.** The witnesses of the verified indexes
//!    ([`W0301::witnesses`]) of the places of `v`, with the gen decision of
//!    the spec (`glue::spec_counts`, `writes_via`). For a reference with
//!    many candidate witnesses, the caller can give a region: a list of
//!    nodes. `closed_back` checks that the list holds each node that can
//!    reach a use of `v` with no node that rebinds `v` on the way. Then only
//!    the witnesses in the list count. A gen node outside the list reaches no
//!    use (`lemma_restrict`). If the check fails, all the witnesses count. The
//!    witnesses of all candidates are kept for the next reference with the
//!    same places.
//! 2. **The search.** `flows::reach_targets`: two searches in the region of
//!    the uses. The references with the same gen nodes share one search of
//!    the whole graph with no kill node, when their regions have cost as
//!    much as the graph. A reference with no kill node in the result of that
//!    search has that result (`lemma_kill_free`).
//!
//! The hints of the caller (the ranks, the regions) change only the work,
//! not the result. The evidence of each hit (the first gen node that reaches
//! the use alone) has no specification: only the diagnostic shows it.
//!
//! `proofs/link` includes this file (`proofs/link/src/search_link.rs`).

// The Verus code compares lengths in the form that the specs use, and
// returns early in the form that Verus reads.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::question_mark,
    clippy::ptr_arg,
    clippy::missing_const_for_fn,
    clippy::semicolon_if_nothing_returned,
    clippy::nonminimal_bool,
    clippy::single_match,
    clippy::single_match_else,
    clippy::collapsible_match
)]

use crate::copies::{rows_in, FactRows};
use crate::dataflow::propagate;
use crate::flows::{check_monotone, falses, group, mark, reach_targets, zeros};
use crate::w0301::{Witness, W0301};
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The result
// ---------------------------------------------------------------------------

/// One W0301 error of the checker: `error(var, node)`, and the evidence.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WHit {
    /// The reference.
    pub var: usize,
    /// The use.
    pub node: usize,
    /// The witness of the first gen node that reaches the use alone. It has
    /// no specification.
    pub first: Option<Witness>,
}

/// The result of [`errors`]: the hits and the work.
#[derive(Debug)]
pub struct WSearch {
    /// The hits, by reference, then in the order of the uses.
    pub hits: Vec<WHit>,
    /// The searches of the graph.
    pub searches: usize,
    /// The nodes of the regions of the searches, and the nodes of the
    /// searches of the whole graph.
    pub region: usize,
    /// The searches of the whole graph that references share.
    pub shared: usize,
    /// The witnesses that make the gen lists, and the gen nodes of the lists
    /// that find their sets. The references into the same places with no
    /// `writes_via` share one gen list, so this count does not grow with each
    /// such reference.
    pub gens: usize,
    /// The calls of `overlaps` of the witnesses.
    pub calls: u64,
}

/// The hits have the pair `(v, n)`.
pub open spec fn spec_hit(hits: Seq<WHit>, v: int, n: int) -> bool {
    exists|i: int| 0 <= i < hits.len() && (#[trigger] hits[i]).var as int == v && hits[i].node as int == n
}

/// The rows `r` have each index in range for the search: the nodes of
/// `cfg_edge`, and the variables and nodes of `uses` and `rebound_at`.
pub open spec fn spec_search_in(r: FactRows) -> bool {
    &&& crate::flows::spec_pairs_in(r.cfg_edge@, r.nodes as int, r.nodes as int)
    &&& crate::flows::spec_pairs_in(r.uses@, r.vars as int, r.nodes as int)
    &&& crate::flows::spec_pairs_in(r.rebound_at@, r.vars as int, r.nodes as int)
}

// ---------------------------------------------------------------------------
// The graph of the rows
// ---------------------------------------------------------------------------

/// The adjacency lists `succ` and `pred` are the graph of the rows of
/// `cfg_edge` of `r` and its reverse, with each node in range.
pub open spec fn spec_rows_graph(r: FactRows, succ: Seq<Vec<usize>>, pred: Seq<Vec<usize>>) -> bool {
    let sv = Seq::new(succ.len(), |i: int| succ[i]@);
    let pv = Seq::new(pred.len(), |i: int| pred[i]@);
    &&& succ.len() == r.nodes
    &&& pred.len() == r.nodes
    &&& forall|p: int, q: int| #[trigger]
        crate::dataflow::spec_edge(sv, p, q) == (0 <= p < r.nodes && crate::flows::spec_has(r.cfg_edge@, p, q))
    &&& forall|q: int, p: int| #[trigger]
        crate::dataflow::spec_edge(pv, q, p) == (0 <= q < r.nodes && crate::flows::spec_has(r.cfg_edge@, p, q))
    &&& forall|p: int, j: int| 0 <= p < sv.len() && 0 <= j < sv[p].len() ==> (#[trigger] sv[p][j]) < sv.len()
    &&& forall|p: int, j: int| 0 <= p < pv.len() && 0 <= j < pv[p].len() ==> (#[trigger] pv[p][j]) < pv.len()
}

/// The graph of the rows of `cfg_edge`.
fn rows_graph(r: &FactRows) -> (g: (Vec<Vec<usize>>, Vec<Vec<usize>>))
    requires
        crate::flows::spec_pairs_in(r.cfg_edge@, r.nodes as int, r.nodes as int),
    ensures
        spec_rows_graph(*r, g.0@, g.1@),
{
    proof {
        assert forall|i: int| 0 <= i < r.cfg_edge@.len() implies crate::flows::spec_key(#[trigger] r.cfg_edge@[i], false)
            < r.nodes && crate::flows::spec_val(r.cfg_edge@[i], false) < r.nodes by {}
        assert forall|i: int| 0 <= i < r.cfg_edge@.len() implies crate::flows::spec_key(#[trigger] r.cfg_edge@[i], true)
            < r.nodes && crate::flows::spec_val(r.cfg_edge@[i], true) < r.nodes by {}
    }
    let succ = group(r.nodes, r.nodes, r.cfg_edge.as_slice(), false);
    let pred = group(r.nodes, r.nodes, r.cfg_edge.as_slice(), true);
    proof {
        let sv = Seq::new(succ@.len(), |i: int| succ@[i]@);
        let pv = Seq::new(pred@.len(), |i: int| pred@[i]@);
        assert forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) == (0 <= p < r.nodes && crate::flows::spec_has(
            r.cfg_edge@,
            p,
            q,
        )) by {
            if 0 <= p < r.nodes {
                assert(sv[p] == succ@[p]@);
                assert(crate::flows::spec_row_has(succ@[p]@, q) == crate::dataflow::spec_edge(sv, p, q));
            }
        }
        assert forall|q: int, p: int| #[trigger] crate::dataflow::spec_edge(pv, q, p) == (0 <= q < r.nodes && crate::flows::spec_has(
            r.cfg_edge@,
            p,
            q,
        )) by {
            if 0 <= q < r.nodes {
                assert(pv[q] == pred@[q]@);
                assert(crate::flows::spec_row_has(pred@[q]@, p) == crate::dataflow::spec_edge(pv, q, p));
            }
            if crate::flows::spec_has(r.cfg_edge@, p, q) {
                let i = choose|i: int| 0 <= i < r.cfg_edge@.len() && (#[trigger] r.cfg_edge@[i]).0 as int == p && r.cfg_edge@[i].1 as int == q;
                assert(r.cfg_edge@[i].1 < r.nodes);
            }
        }
        assert forall|p: int, j: int| 0 <= p < sv.len() && 0 <= j < sv[p].len() implies (#[trigger] sv[p][j]) < sv.len() by {
            assert(sv[p] == succ@[p]@);
        }
        assert forall|p: int, j: int| 0 <= p < pv.len() && 0 <= j < pv[p].len() implies (#[trigger] pv[p][j]) < pv.len() by {
            assert(pv[p] == pred@[p]@);
        }
    }
    (succ, pred)
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// `n` ranks of 0.
pub open spec fn spec_zero(n: nat) -> Seq<usize> {
    Seq::new(n, |i: int| 0usize)
}

/// `n` false flags.
pub open spec fn spec_none(n: nat) -> Seq<bool> {
    Seq::new(n, |i: int| false)
}

/// The error of the spec on the rows is a use and the least fixpoint of the
/// dataflow core on the graph `sv` of the rows, with the gen flags of the
/// spec and the kill flags `kill` of `rebound_at`.
pub proof fn lemma_rows_lfp(r: FactRows, w: crate::w0301::WFacts, sv: Seq<Seq<usize>>, kill: Seq<bool>, v: usize, n: int)
    requires
        sv.len() == r.nodes,
        kill.len() == r.nodes,
        forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) == (0 <= p < r.nodes && crate::flows::spec_has(r.cfg_edge@, p, q)),
        forall|p: int| 0 <= p < r.nodes ==> #[trigger] kill[p] == crate::flows::spec_has(r.rebound_at@, v as int, p),
    ensures
        crate::copies::spec_rows_error(r, w, v, n) == (0 <= n < r.nodes && crate::flows::spec_has(r.uses@, v as int, n) && crate::dataflow::spec_in_lfp(
            sv,
            crate::glue::spec_wgen_of(w, r.nodes as nat, v),
            kill,
            n,
        )),
{
    let gw = crate::glue::spec_wgen_of(w, r.nodes as nat, v);
    assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(sv, gw, kill, s) == crate::copies::spec_rows_closed(r, gw, v, s) by {
        if crate::dataflow::spec_closed(sv, gw, kill, s) {
            assert forall|p: int, q: int|
                0 <= p < gw.len() && gw[p] && #[trigger] crate::flows::spec_has(r.cfg_edge@, p, q) implies s.contains(q) by {
                assert(crate::dataflow::spec_edge(sv, p, q));
            }
            assert forall|p: int, q: int|
                0 <= p < r.nodes && s.contains(p) && !crate::flows::spec_has(r.rebound_at@, v as int, p) && #[trigger] crate::flows::spec_has(
                    r.cfg_edge@,
                    p,
                    q,
                ) implies s.contains(q) by {
                assert(crate::dataflow::spec_edge(sv, p, q));
                assert(!kill[p]);
            }
        }
        if crate::copies::spec_rows_closed(r, gw, v, s) {
            assert forall|p: int, q: int|
                0 <= p < gw.len() && gw[p] && #[trigger] crate::dataflow::spec_edge(sv, p, q) implies s.contains(q) by {
                assert(crate::flows::spec_has(r.cfg_edge@, p, q));
            }
            assert forall|p: int, q: int|
                0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(sv, p, q) implies s.contains(q) by {
                assert(crate::flows::spec_has(r.cfg_edge@, p, q));
            }
        }
    }
    if crate::dataflow::spec_in_lfp(sv, gw, kill, n) {
        assert forall|s: Set<int>| #[trigger] crate::copies::spec_rows_closed(r, gw, v, s) implies s.contains(n) by {
            assert(crate::dataflow::spec_closed(sv, gw, kill, s));
        }
    }
    if forall|s: Set<int>| #[trigger] crate::copies::spec_rows_closed(r, gw, v, s) ==> s.contains(n) {
        assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(sv, gw, kill, s) implies s.contains(n) by {
            assert(crate::copies::spec_rows_closed(r, gw, v, s));
        }
    }
}

/// With no gen node, no node is in the least fixpoint.
pub proof fn lemma_no_gen(succ: Seq<Seq<usize>>, gen: Seq<bool>, kill: Seq<bool>, i: int)
    requires
        forall|p: int| 0 <= p < gen.len() ==> !#[trigger] gen[p],
    ensures
        !crate::dataflow::spec_in_lfp(succ, gen, kill, i),
{
    assert(crate::dataflow::spec_closed(succ, gen, kill, Set::<int>::empty()));
    assert(!Set::<int>::empty().contains(i));
}

/// The nodes of the least fixpoint are in range.
pub proof fn lemma_lfp_in(succ: Seq<Seq<usize>>, gen: Seq<bool>, kill: Seq<bool>, i: int)
    requires
        crate::dataflow::spec_well_formed(succ, gen, kill),
        crate::dataflow::spec_in_lfp(succ, gen, kill, i),
    ensures
        0 <= i < succ.len(),
{
    let n = succ.len() as int;
    let s = vstd::set_lib::set_int_range(0, n);
    vstd::set_lib::lemma_int_range(0, n);
    assert forall|p: int, q: int| 0 <= p < gen.len() && gen[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s.contains(q) by {
        let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
    }
    assert forall|p: int, q: int| 0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q)
        implies s.contains(q) by {
        let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
    }
    assert(crate::dataflow::spec_closed(succ, gen, kill, s));
}

/// A gen node reaches only nodes with a rank that is not less than its own
/// rank, when the ranks do not go down along an edge.
pub proof fn lemma_rank_floor(succ: Seq<Seq<usize>>, gen: Seq<bool>, kill: Seq<bool>, rank: Seq<usize>, low: int, t: int)
    requires
        crate::dataflow::spec_well_formed(succ, gen, kill),
        rank.len() == succ.len(),
        crate::flows::spec_monotone(succ, rank),
        forall|p: int| 0 <= p < gen.len() && #[trigger] gen[p] ==> rank[p] >= low,
        crate::dataflow::spec_in_lfp(succ, gen, kill, t),
    ensures
        0 <= t < succ.len(),
        rank[t] >= low,
{
    lemma_lfp_in(succ, gen, kill, t);
    let n = succ.len() as int;
    let s = vstd::set_lib::set_int_range(0, n).filter(|q: int| rank[q] >= low);
    vstd::set_lib::lemma_int_range(0, n);
    assert forall|p: int, q: int| 0 <= p < gen.len() && gen[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s.contains(q) by {
        let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
        assert(rank[p] <= rank[q]);
    }
    assert forall|p: int, q: int| 0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q)
        implies s.contains(q) by {
        let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
        assert(rank[p] <= rank[q]);
    }
    assert(crate::dataflow::spec_closed(succ, gen, kill, s));
}

/// If no kill node is in the least fixpoint with no kill node, the kill
/// nodes change nothing.
pub proof fn lemma_kill_free(succ: Seq<Seq<usize>>, gen: Seq<bool>, kill: Seq<bool>, t: int)
    requires
        crate::dataflow::spec_well_formed(succ, gen, kill),
        forall|p: int| 0 <= p < kill.len() && #[trigger] kill[p] ==> !crate::dataflow::spec_in_lfp(succ, gen, spec_none(succ.len()), p),
    ensures
        crate::dataflow::spec_in_lfp(succ, gen, kill, t) == crate::dataflow::spec_in_lfp(succ, gen, spec_none(succ.len()), t),
{
    let n = succ.len() as int;
    let none = spec_none(succ.len());
    // A set closed with no kill node is closed with the kill nodes.
    assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(succ, gen, none, s) implies crate::dataflow::spec_closed(succ, gen, kill, s) by {
        assert forall|p: int, q: int| 0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q)
            implies s.contains(q) by {
            assert(!none[p]);
        }
    }
    if crate::dataflow::spec_in_lfp(succ, gen, kill, t) {
        assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(succ, gen, none, s) implies s.contains(t) by {
            assert(crate::dataflow::spec_closed(succ, gen, kill, s));
        }
    }
    if crate::dataflow::spec_in_lfp(succ, gen, none, t) {
        let s = vstd::set_lib::set_int_range(0, n).filter(|q: int| crate::dataflow::spec_in_lfp(succ, gen, kill, q));
        vstd::set_lib::lemma_int_range(0, n);
        assert forall|p: int, q: int| 0 <= p < gen.len() && gen[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s.contains(q) by {
            let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
            crate::dataflow::lemma_step_sound(succ, gen, kill, p, j);
        }
        assert forall|p: int, q: int| 0 <= p < none.len() && s.contains(p) && !none[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q)
            implies s.contains(q) by {
            let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
            // `p` is in the fixpoint with the kill nodes, so in the fixpoint
            // with no kill node: it is not a kill node.
            assert forall|s2: Set<int>| #[trigger] crate::dataflow::spec_closed(succ, gen, none, s2) implies s2.contains(p) by {
                assert(crate::dataflow::spec_closed(succ, gen, kill, s2));
            }
            assert(!kill[p]);
            crate::dataflow::lemma_step_sound(succ, gen, kill, p, j);
        }
        assert(crate::dataflow::spec_closed(succ, gen, none, s));
        assert(s.contains(t));
    }
}

/// The gen nodes `gx` are gen nodes of `gen`, and they hold each gen node
/// of `gen` in the region of the targets (with no ranks). Then the two give
/// the same result at each target (`flows::lemma_region`).
pub proof fn lemma_restrict(
    sv: Seq<Seq<usize>>,
    pv: Seq<Seq<usize>>,
    gen: Seq<bool>,
    gx: Seq<bool>,
    kill: Seq<bool>,
    tgt: Seq<bool>,
    t: int,
)
    requires
        crate::dataflow::spec_well_formed(sv, gen, kill),
        crate::dataflow::spec_well_formed(sv, gx, kill),
        crate::dataflow::spec_well_formed(pv, tgt, crate::flows::spec_back_kill(tgt, kill, spec_zero(sv.len()), 0)),
        forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) == crate::dataflow::spec_edge(pv, q, p),
        forall|p: int| 0 <= p < sv.len() ==> (#[trigger] gx[p] ==> gen[p]),
        forall|p: int|
            0 <= p < sv.len() && gen[p] && #[trigger] crate::flows::spec_region(pv, tgt, kill, spec_zero(sv.len()), 0, p) ==> gx[p],
        0 <= t < sv.len(),
        tgt[t],
    ensures
        crate::dataflow::spec_in_lfp(sv, gx, kill, t) == crate::dataflow::spec_in_lfp(sv, gen, kill, t),
{
    let z = spec_zero(sv.len());
    assert(crate::flows::spec_monotone(sv, z)) by {
        assert forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) implies z[p] <= z[q] by {
            let j = choose|j: int| 0 <= j < sv[p].len() && sv[p][j] as int == q;
            assert(0 <= q < sv.len());
        }
    }
    crate::flows::lemma_region(sv, pv, gen, kill, tgt, z, 0, t);
    crate::flows::lemma_region(sv, pv, gx, kill, tgt, z, 0, t);
    assert(Seq::new(gen.len(), |k: int| gen[k] && crate::flows::spec_region(pv, tgt, kill, z, 0, k)) =~= Seq::new(
        gx.len(),
        |k: int| gx[k] && crate::flows::spec_region(pv, tgt, kill, z, 0, k),
    ));
}

/// The witnesses of the nodes `xs` (`W0301::witnesses_at`) give the gen
/// decision of the spec at the nodes of `xs`.
pub proof fn lemma_gen_at(s: W0301, v: int, ps: Seq<usize>, xs: Seq<usize>, ws: Seq<Witness>, m: int)
    requires
        s.inv(),
        forall|x: int| #[trigger] crate::w0301::in_ps(ps, x) == crate::w0301::s_points_into(s.facts, v, x),
        crate::w0301::witnesses_exact(s.facts, ps, xs, ws),
        0 <= m < s.facts.nodes,
    ensures
        (exists|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).node == m && crate::glue::spec_counts(s.facts, ws[j], m, v))
            == (xs.contains(m as usize) && crate::w0301::s_invalidated_at(s.facts, v, m)),
{
    let w = s.facts;
    crate::w0301::lemma_gen_exact(w, v, m, ps);
    if exists|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).node == m && crate::glue::spec_counts(w, ws[j], m, v) {
        let j = choose|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).node == m && crate::glue::spec_counts(w, ws[j], m, v);
        assert(crate::w0301::witness_ok(w, ps, ws[j]));
        assert(xs.contains(ws[j].node));
    }
    if xs.contains(m as usize) && crate::w0301::s_invalidated_at(w, v, m) {
        let i = choose|i: int| 0 <= i < xs.len() && xs[i] == m as usize;
        assert(crate::w0301::s_any(w, ps, xs[i] as int));
        assert(crate::w0301::nodes_of(ws).contains(xs[i]));
        let j = choose|j: int| 0 <= j < crate::w0301::nodes_of(ws).len() && crate::w0301::nodes_of(ws)[j] == xs[i];
        assert(ws[j].node == m);
        assert(crate::w0301::witness_ok(w, ps, ws[j]));
    }
}

/// The witnesses of all nodes for a reference into `ps`: the postcondition
/// of [`W0301::witnesses`].
pub open spec fn spec_all_witnesses(w: crate::w0301::WFacts, ps: Seq<usize>, ws: Seq<Witness>) -> bool {
    &&& forall|k: int| 0 <= k < ws.len() ==> crate::w0301::witness_ok(w, ps, #[trigger] ws[k])
    &&& forall|k: int| 0 <= k < ws.len() ==> crate::w0301::s_any(w, ps, (#[trigger] ws[k]).node as int)
    &&& forall|n: int| 0 <= n < w.nodes && #[trigger] crate::w0301::s_any(w, ps, n) ==> crate::w0301::nodes_of(ws).contains(n as usize)
}

/// The witnesses of all nodes give the gen decision of the spec at each node.
pub proof fn lemma_gen_all(s: W0301, v: int, ps: Seq<usize>, ws: Seq<Witness>, m: int)
    requires
        s.inv(),
        forall|x: int| #[trigger] crate::w0301::in_ps(ps, x) == crate::w0301::s_points_into(s.facts, v, x),
        spec_all_witnesses(s.facts, ps, ws),
        0 <= m < s.facts.nodes,
    ensures
        (exists|j: int| 0 <= j < ws.len() && (#[trigger] ws[j]).node == m && crate::glue::spec_counts(s.facts, ws[j], m, v))
            == crate::w0301::s_invalidated_at(s.facts, v, m),
{
    crate::w0301::thm_gen_set(s, v, ps, ws, m);
}

// ---------------------------------------------------------------------------
// Small helpers
// ---------------------------------------------------------------------------

/// `a + b`, or `usize::MAX` on overflow.
fn sat(a: usize, b: usize) -> (r: usize) {
    if a <= usize::MAX - b {
        a + b
    } else {
        usize::MAX
    }
}

/// The two lists are equal.
fn same(a: &[usize], b: &[usize]) -> (r: bool)
    ensures
        r == (a@ == b@),
{
    if a.len() != b.len() {
        return false;
    }
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            a@.len() == b@.len(),
            forall|j: int| 0 <= j < i ==> a@[j] == b@[j],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    assert(a@ =~= b@);
    true
}

/// A copy of the list.
fn copy_row(a: &[usize]) -> (r: Vec<usize>)
    ensures
        r@ == a@,
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            r@ == a@.subrange(0, i as int),
        decreases a@.len() - i,
    {
        r.push(a[i]);
        i += 1;
        assert(r@ =~= a@.subrange(0, i as int));
    }
    assert(r@ =~= a@);
    r
}

/// `n` entries of `usize::MAX`.
fn maxes(n: usize) -> (r: Vec<usize>)
    ensures
        r@.len() == n,
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            r@.len() == i,
        decreases n - i,
    {
        r.push(usize::MAX);
        i += 1;
    }
    r
}

/// The hash of a list, below `nb`. It changes only the work.
fn hash(key: &[usize], nb: usize) -> (h: usize)
    requires
        nb > 0,
    ensures
        h < nb,
{
    let mut h: usize = 0;
    let mut i: usize = 0;
    while i < key.len()
        invariant
            i <= key@.len(),
            nb > 0,
            h < nb,
        decreases key@.len() - i,
    {
        let a = h % 1_048_573;
        let b = key[i] % 1_048_573;
        assert(a * 31 <= 1_048_573 * 31) by (nonlinear_arith)
            requires
                a < 1_048_573,
        ;
        h = (a * 31 + b) % nb;
        i += 1;
    }
    h
}

/// The slot of `key` in the hash table `table` of the keys `keys`: the
/// index of the equal key, or else the free slot where it can go. The table
/// changes only the work: a key found is equal (`same`), and a key not found
/// gets a new entry.
fn find(table: &[usize], keys: &Vec<Vec<usize>>, key: &[usize]) -> (r: (Option<usize>, Option<usize>))
    ensures
        r.0 matches Some(i) ==> i < keys@.len() && keys@[i as int]@ == key@,
        r.1 matches Some(h) ==> h < table@.len(),
{
    let nb = table.len();
    if nb == 0 {
        return (None, None);
    }
    let mut h = hash(key, nb);
    let mut steps: usize = 0;
    while steps < nb
        invariant
            nb == table@.len(),
            h < nb,
        decreases nb - steps,
    {
        let k = table[h];
        if k == usize::MAX {
            return (None, Some(h));
        }
        if k < keys.len() && same(keys[k].as_slice(), key) {
            return (Some(k), None);
        }
        h = if h + 1 < nb {
            h + 1
        } else {
            0
        };
        steps += 1;
    }
    (None, None)
}

/// Some value of `row` has the root of some place of `ps`.
fn hits_root(s: &W0301, row: &[usize], ps: &[usize]) -> (r: bool)
    requires
        forall|k: int| 0 <= k < row@.len() ==> #[trigger] row@[k] < s.facts.places@.len(),
        crate::w0301::ps_ok(s.facts, ps@),
    ensures
        r == exists|k: int, i: int|
            0 <= k < row@.len() && 0 <= i < ps@.len() && crate::w0301::rt(s.facts, #[trigger] row@[k] as int) == crate::w0301::rt(
                s.facts,
                #[trigger] ps@[i] as int,
            ),
{
    let mut k: usize = 0;
    while k < row.len()
        invariant
            k <= row@.len(),
            forall|k2: int| 0 <= k2 < row@.len() ==> #[trigger] row@[k2] < s.facts.places@.len(),
            crate::w0301::ps_ok(s.facts, ps@),
            forall|k2: int, i: int|
                0 <= k2 < k && 0 <= i < ps@.len() ==> crate::w0301::rt(s.facts, #[trigger] row@[k2] as int) != crate::w0301::rt(
                    s.facts,
                    #[trigger] ps@[i] as int,
                ),
        decreases row@.len() - k,
    {
        let a = s.root(row[k]);
        let mut i: usize = 0;
        while i < ps.len()
            invariant
                i <= ps@.len(),
                k < row@.len(),
                a == crate::w0301::rt(s.facts, row@[k as int] as int),
                crate::w0301::ps_ok(s.facts, ps@),
                forall|i2: int| 0 <= i2 < i ==> a != crate::w0301::rt(s.facts, #[trigger] ps@[i2] as int),
            decreases ps@.len() - i,
        {
            if s.root(ps[i]) == a {
                return true;
            }
            i += 1;
        }
        k += 1;
    }
    false
}

/// Node `m` changes a root of a place of `ps`. Each node that changes such
/// a root gives true (`s_changes`).
fn changes(s: &W0301, m: usize, ps: &[usize]) -> (r: bool)
    requires
        s.inv(),
        m < s.facts.nodes,
        crate::w0301::ps_ok(s.facts, ps@),
    ensures
        (exists|i: int| 0 <= i < ps@.len() && #[trigger] crate::w0301::s_changes(s.facts, s.muts@, s.lends@, s.frees@, m as int, crate::w0301::rt(s.facts, ps@[i] as int))) ==> r,
{
    let ghost w = s.facts;
    let mr = s.muts(m);
    let lr = s.lends(m);
    let fr = s.frees(m);
    proof {
        assert forall|k: int| 0 <= k < mr@.len() implies #[trigger] mr@[k] < s.facts.places@.len() by {
            assert(crate::w0301::is_place(w, s.muts@[m as int]@[k] as int));
        }
        assert forall|k: int| 0 <= k < lr@.len() implies #[trigger] lr@[k] < s.facts.places@.len() by {
            assert(crate::w0301::is_place(w, s.lends@[m as int]@[k] as int));
        }
    }
    if hits_root(s, mr.as_slice(), ps) || hits_root(s, lr.as_slice(), ps) {
        return true;
    }
    let mut k: usize = 0;
    while k < fr.len()
        invariant
            s.inv(),
            w == s.facts,
            m < w.nodes,
            fr@ == s.frees@[m as int]@,
            k <= fr@.len(),
            crate::w0301::ps_ok(w, ps@),
            forall|k2: int, i: int|
                0 <= k2 < k && 0 <= i < ps@.len() ==> crate::w0301::rt(w, (#[trigger] fr@[k2]).place as int) != crate::w0301::rt(w, #[trigger] ps@[i] as int),
        decreases fr@.len() - k,
    {
        proof {
            assert(crate::w0301::free_ok(w, m as int, s.frees@[m as int]@[k as int]));
        }
        let a = s.root(fr[k].place);
        let mut i: usize = 0;
        while i < ps.len()
            invariant
                i <= ps@.len(),
                k < fr@.len(),
                a == crate::w0301::rt(w, fr@[k as int].place as int),
                crate::w0301::ps_ok(w, ps@),
                w == s.facts,
                forall|i2: int| 0 <= i2 < i ==> a != crate::w0301::rt(w, #[trigger] ps@[i2] as int),
            decreases ps@.len() - i,
        {
            if s.root(ps[i]) == a {
                return true;
            }
            i += 1;
        }
        k += 1;
    }
    proof {
        assert forall|i: int| 0 <= i < ps@.len() implies !#[trigger] crate::w0301::s_changes(w, s.muts@, s.lends@, s.frees@, m as int, crate::w0301::rt(w, ps@[i] as int)) by {
            if exists|k: int| 0 <= k < s.muts@[m as int]@.len() && crate::w0301::rt(w, #[trigger] s.muts@[m as int]@[k] as int) == crate::w0301::rt(w, ps@[i] as int) {
                let k = choose|k: int| 0 <= k < s.muts@[m as int]@.len() && crate::w0301::rt(w, #[trigger] s.muts@[m as int]@[k] as int) == crate::w0301::rt(w, ps@[i] as int);
                assert(crate::w0301::rt(w, mr@[k] as int) == crate::w0301::rt(w, ps@[i] as int));
            }
            if exists|k: int| 0 <= k < s.lends@[m as int]@.len() && crate::w0301::rt(w, #[trigger] s.lends@[m as int]@[k] as int) == crate::w0301::rt(w, ps@[i] as int) {
                let k = choose|k: int| 0 <= k < s.lends@[m as int]@.len() && crate::w0301::rt(w, #[trigger] s.lends@[m as int]@[k] as int) == crate::w0301::rt(w, ps@[i] as int);
                assert(crate::w0301::rt(w, lr@[k] as int) == crate::w0301::rt(w, ps@[i] as int));
            }
            if exists|k: int| 0 <= k < s.frees@[m as int]@.len() && crate::w0301::rt(w, (#[trigger] s.frees@[m as int]@[k]).place as int) == crate::w0301::rt(w, ps@[i] as int) {
                let k = choose|k: int| 0 <= k < s.frees@[m as int]@.len() && crate::w0301::rt(w, (#[trigger] s.frees@[m as int]@[k]).place as int) == crate::w0301::rt(w, ps@[i] as int);
                assert(crate::w0301::rt(w, fr@[k].place as int) == crate::w0301::rt(w, ps@[i] as int));
            }
        }
    }
    false
}

/// The nodes of `xs` that change a root of a place of `ps`, in the order
/// of `xs`.
fn changers_in(s: &W0301, xs: &[usize], ps: &[usize]) -> (ys: Vec<usize>)
    requires
        s.inv(),
        crate::w0301::ps_ok(s.facts, ps@),
        forall|i: int| 0 <= i < xs@.len() ==> #[trigger] xs@[i] < s.facts.nodes,
    ensures
        forall|j: int| 0 <= j < ys@.len() ==> #[trigger] ys@[j] < s.facts.nodes,
        forall|i: int|
            0 <= i < xs@.len() && (exists|k: int| 0 <= k < ps@.len() && #[trigger] crate::w0301::s_changes(s.facts, s.muts@, s.lends@, s.frees@, xs@[i] as int, crate::w0301::rt(s.facts, ps@[k] as int)))
                ==> ys@.contains(#[trigger] xs@[i]),
{
    let mut ys: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            s.inv(),
            crate::w0301::ps_ok(s.facts, ps@),
            i <= xs@.len(),
            forall|i2: int| 0 <= i2 < xs@.len() ==> #[trigger] xs@[i2] < s.facts.nodes,
            forall|j: int| 0 <= j < ys@.len() ==> #[trigger] ys@[j] < s.facts.nodes,
            forall|i2: int|
                0 <= i2 < i && (exists|k: int| 0 <= k < ps@.len() && #[trigger] crate::w0301::s_changes(s.facts, s.muts@, s.lends@, s.frees@, xs@[i2] as int, crate::w0301::rt(s.facts, ps@[k] as int)))
                    ==> ys@.contains(#[trigger] xs@[i2]),
        decreases xs@.len() - i,
    {
        let x = xs[i];
        let ghost before = ys@;
        if changes(s, x, ps) {
            ys.push(x);
            proof {
                assert(ys@[before.len() as int] == x);
                assert forall|y: usize| #[trigger] before.contains(y) implies ys@.contains(y) by {
                    let j = choose|j: int| 0 <= j < before.len() && before[j] == y;
                    assert(ys@[j] == y);
                }
            }
        }
        i += 1;
    }
    ys
}

/// The gen nodes of the witnesses `ws`, in their order, with their
/// witnesses. A witness counts by a mutation at a node with no flag in
/// `via` (`writes_via`), or by a lend or a free (`glue::spec_counts`).
fn gen_list(ws: &[Witness], via: &[bool]) -> (r: (Vec<usize>, Vec<Witness>))
    requires
        forall|j: int| 0 <= j < ws@.len() ==> (#[trigger] ws@[j]).node < via@.len(),
    ensures
        r.0@.len() == r.1@.len(),
        forall|k: int| 0 <= k < r.1@.len() ==> (#[trigger] r.1@[k]).node == r.0@[k],
        forall|k: int| 0 <= k < r.0@.len() ==> #[trigger] r.0@[k] < via@.len(),
        forall|m: int|
            #[trigger] crate::flows::spec_row_has(r.0@, m) <==> exists|j: int|
                0 <= j < ws@.len() && (#[trigger] ws@[j]).node as int == m && ((ws@[j].mutation is Some && !via@[m])
                    || ws@[j].other is Some),
{
    let mut gn: Vec<usize> = Vec::new();
    let mut gw: Vec<Witness> = Vec::new();
    let mut j: usize = 0;
    while j < ws.len()
        invariant
            j <= ws@.len(),
            forall|j2: int| 0 <= j2 < ws@.len() ==> (#[trigger] ws@[j2]).node < via@.len(),
            gn@.len() == gw@.len(),
            forall|k: int| 0 <= k < gw@.len() ==> (#[trigger] gw@[k]).node == gn@[k],
            forall|k: int| 0 <= k < gn@.len() ==> #[trigger] gn@[k] < via@.len(),
            forall|m: int|
                #[trigger] crate::flows::spec_row_has(gn@, m) <==> exists|j2: int|
                    0 <= j2 < j && (#[trigger] ws@[j2]).node as int == m && ((ws@[j2].mutation is Some && !via@[m])
                        || ws@[j2].other is Some),
        decreases ws@.len() - j,
    {
        let x = ws[j];
        let ghost before = gn@;
        if (x.mutation.is_some() && !via[x.node]) || x.other.is_some() {
            gn.push(x.node);
            gw.push(x);
        }
        proof {
            assert forall|m: int| #[trigger] crate::flows::spec_row_has(gn@, m) <==> exists|j2: int|
                0 <= j2 < j + 1 && (#[trigger] ws@[j2]).node as int == m && ((ws@[j2].mutation is Some && !via@[m])
                    || ws@[j2].other is Some) by {
                if crate::flows::spec_row_has(gn@, m) {
                    let k = choose|k: int| 0 <= k < gn@.len() && gn@[k] as int == m;
                    if k < before.len() {
                        assert(gn@[k] == before[k]);
                        assert(crate::flows::spec_row_has(before, m));
                    } else {
                        assert(ws@[j as int].node as int == m);
                    }
                }
                if exists|j2: int|
                    0 <= j2 < j + 1 && (#[trigger] ws@[j2]).node as int == m && ((ws@[j2].mutation is Some && !via@[m])
                        || ws@[j2].other is Some) {
                    let j2 = choose|j2: int|
                        0 <= j2 < j + 1 && (#[trigger] ws@[j2]).node as int == m && ((ws@[j2].mutation is Some && !via@[m])
                            || ws@[j2].other is Some);
                    if j2 < j {
                        assert(crate::flows::spec_row_has(before, m));
                        let k = choose|k: int| 0 <= k < before.len() && before[k] as int == m;
                        assert(gn@[k] == before[k]);
                    } else {
                        assert(gn@[before.len() as int] as int == m);
                    }
                }
            }
        }
        j += 1;
    }
    (gn, gw)
}

/// The evidence of a search of the whole graph from the gen nodes `gens`
/// with no kill node: for each node of `reached`, the index in `gens` of the
/// first gen node that reaches it alone, or `usize::MAX`. Only the bounds
/// are proved.
fn whole_labels(succ: &[Vec<usize>], gens: &[usize], reached: &[bool]) -> (lab: Vec<usize>)
    requires
        forall|p: int, j: int|
            0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j]) < succ@.len(),
        forall|j: int| 0 <= j < gens@.len() ==> (#[trigger] gens@[j]) < succ@.len(),
        reached@.len() == succ@.len(),
    ensures
        lab@.len() == succ@.len(),
{
    let n = succ.len();
    let mut lab = maxes(n);
    let mut fuel: usize = n;
    let mut k: usize = 0;
    while k < gens.len()
        invariant
            k <= gens@.len(),
            n == succ@.len(),
            lab@.len() == n,
            reached@.len() == n,
            forall|p: int, j: int|
                0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j]) < succ@.len(),
            forall|j: int| 0 <= j < gens@.len() ==> (#[trigger] gens@[j]) < n,
        decreases gens@.len() - k,
    {
        let mut work: Vec<usize> = Vec::new();
        let mut cur = gens[k];
        loop
            invariant
                cur < n,
                k < gens@.len(),
                n == succ@.len(),
                lab@.len() == n,
                reached@.len() == n,
                forall|p: int, j: int|
                    0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j]) < succ@.len(),
                forall|j: int| 0 <= j < work@.len() ==> (#[trigger] work@[j]) < n,
            decreases fuel,
        {
            let row = &succ[cur];
            let mut j: usize = 0;
            while j < row.len()
                invariant
                    j <= row@.len(),
                    cur < n,
                    row@ == succ@[cur as int]@,
                    n == succ@.len(),
                    lab@.len() == n,
                    reached@.len() == n,
                    forall|p: int, j2: int|
                        0 <= p < succ@.len() && 0 <= j2 < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j2]) < succ@.len(),
                    forall|j2: int| 0 <= j2 < work@.len() ==> (#[trigger] work@[j2]) < n,
                decreases row@.len() - j,
            {
                let q = row[j];
                if reached[q] && lab[q] == usize::MAX {
                    lab.set(q, k);
                    work.push(q);
                }
                j += 1;
            }
            if fuel == 0 {
                break;
            }
            match work.pop() {
                Some(p) => {
                    cur = p;
                    fuel -= 1;
                },
                None => {
                    break;
                },
            }
        }
        k += 1;
    }
    lab
}

// ---------------------------------------------------------------------------
// The region of a reference
// ---------------------------------------------------------------------------

/// The kill flags of the backward search of the region (no ranks): a kill
/// node that is not a target.
pub open spec fn spec_kb0(tgt: Seq<bool>, kill: Seq<bool>) -> Seq<bool> {
    crate::flows::spec_back_kill(tgt, kill, spec_zero(tgt.len()), 0)
}

/// Checks that the list `xs` holds the region of the targets: each target,
/// and each node that the backward search from the targets reaches, where a
/// kill node that is not a target stops the search. The work space `killm`,
/// `tgtm`, `regm` has false flags at the start and at the end. The check
/// costs as much as `xs`, the edges into its nodes, the targets and the kill
/// nodes.
fn closed_back(
    pred: &[Vec<usize>],
    xs: &[usize],
    targets: &[usize],
    kills: &[usize],
    killm: &mut Vec<bool>,
    tgtm: &mut Vec<bool>,
    regm: &mut Vec<bool>,
) -> (ok: bool)
    requires
        forall|p: int, j: int|
            0 <= p < pred@.len() && 0 <= j < pred@[p]@.len() ==> (#[trigger] pred@[p]@[j]) < pred@.len(),
        forall|j: int| 0 <= j < targets@.len() ==> (#[trigger] targets@[j]) < pred@.len(),
        forall|j: int| 0 <= j < kills@.len() ==> (#[trigger] kills@[j]) < pred@.len(),
        crate::flows::spec_clear(old(killm)@, pred@.len() as int),
        crate::flows::spec_clear(old(tgtm)@, pred@.len() as int),
        crate::flows::spec_clear(old(regm)@, pred@.len() as int),
    ensures
        crate::flows::spec_clear(final(killm)@, pred@.len() as int),
        crate::flows::spec_clear(final(tgtm)@, pred@.len() as int),
        crate::flows::spec_clear(final(regm)@, pred@.len() as int),
        ok ==> forall|j: int| 0 <= j < xs@.len() ==> #[trigger] xs@[j] < pred@.len(),
        ok ==> forall|m: int|
            0 <= m < pred@.len() && #[trigger] crate::flows::spec_region(
                crate::dataflow::spec_view(pred),
                crate::flows::spec_mask(pred@.len() as int, targets@),
                crate::flows::spec_mask(pred@.len() as int, kills@),
                spec_zero(pred@.len() as nat),
                0,
                m,
            ) ==> crate::flows::spec_row_has(xs@, m),
{
    let n = pred.len();
    let ghost pv = crate::dataflow::spec_view(pred);
    let ghost tgt = crate::flows::spec_mask(n as int, targets@);
    let ghost kill = crate::flows::spec_mask(n as int, kills@);
    let mut i: usize = 0;
    let mut inb = true;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            inb ==> forall|j: int| 0 <= j < i ==> #[trigger] xs@[j] < n,
        decreases xs@.len() - i,
    {
        if xs[i] >= n {
            inb = false;
        }
        i += 1;
    }
    if !inb {
        return false;
    }
    mark(killm, kills, true);
    mark(tgtm, targets, true);
    mark(regm, xs, true);
    proof {
        assert(killm@ =~= kill);
        assert(tgtm@ =~= tgt);
        assert forall|m: int| 0 <= m < n implies #[trigger] regm@[m] == crate::flows::spec_row_has(xs@, m) by {}
    }
    let mut ok = true;
    let mut k: usize = 0;
    while k < targets.len()
        invariant
            k <= targets@.len(),
            n == pred@.len(),
            regm@.len() == n,
            forall|j: int| 0 <= j < targets@.len() ==> (#[trigger] targets@[j]) < n,
            ok ==> forall|j: int| 0 <= j < k ==> regm@[#[trigger] targets@[j] as int],
        decreases targets@.len() - k,
    {
        if !regm[targets[k]] {
            ok = false;
        }
        k += 1;
    }
    let mut i: usize = 0;
    while i < xs.len()
        invariant
            i <= xs@.len(),
            n == pred@.len(),
            pv == crate::dataflow::spec_view(pred),
            regm@.len() == n,
            killm@.len() == n,
            tgtm@.len() == n,
            forall|j: int| 0 <= j < xs@.len() ==> #[trigger] xs@[j] < n,
            forall|p: int, j: int|
                0 <= p < pred@.len() && 0 <= j < pred@[p]@.len() ==> (#[trigger] pred@[p]@[j]) < pred@.len(),
            ok ==> forall|j: int| 0 <= j < targets@.len() ==> regm@[#[trigger] targets@[j] as int],
            forall|j: int| 0 <= j < targets@.len() ==> (#[trigger] targets@[j]) < n,
            ok ==> forall|i2: int, j: int|
                0 <= i2 < i && !(killm@[xs@[i2] as int] && !tgtm@[xs@[i2] as int]) && 0 <= j < pv[xs@[i2] as int].len()
                    ==> regm@[#[trigger] pv[xs@[i2] as int][j] as int],
        decreases xs@.len() - i,
    {
        let x = xs[i];
        if !(killm[x] && !tgtm[x]) {
            let row = &pred[x];
            let mut j: usize = 0;
            while j < row.len()
                invariant
                    j <= row@.len(),
                    row@ == pred@[x as int]@,
                    x < n,
                    n == pred@.len(),
                    regm@.len() == n,
                    forall|p: int, j2: int|
                        0 <= p < pred@.len() && 0 <= j2 < pred@[p]@.len() ==> (#[trigger] pred@[p]@[j2]) < pred@.len(),
                    ok ==> forall|j2: int| 0 <= j2 < j ==> regm@[#[trigger] row@[j2] as int],
                    i < xs@.len(),
                    x == xs@[i as int],
                    pv == crate::dataflow::spec_view(pred),
                    killm@.len() == n,
                    tgtm@.len() == n,
                    forall|j3: int| 0 <= j3 < xs@.len() ==> #[trigger] xs@[j3] < n,
                    ok ==> forall|j3: int| 0 <= j3 < targets@.len() ==> regm@[#[trigger] targets@[j3] as int],
                    ok ==> forall|i2: int, j3: int|
                        0 <= i2 < i && !(killm@[xs@[i2] as int] && !tgtm@[xs@[i2] as int]) && 0 <= j3 < pv[xs@[i2] as int].len()
                            ==> regm@[#[trigger] pv[xs@[i2] as int][j3] as int],
                decreases row@.len() - j,
            {
                if !regm[row[j]] {
                    ok = false;
                }
                j += 1;
            }
            proof {
                assert(pv[x as int] == row@);
                if ok {
                    assert forall|i2: int, j3: int|
                        0 <= i2 < i + 1 && !(killm@[xs@[i2] as int] && !tgtm@[xs@[i2] as int]) && 0 <= j3 < pv[xs@[i2] as int].len()
                            implies regm@[#[trigger] pv[xs@[i2] as int][j3] as int] by {
                        if i2 == i {
                            assert(regm@[row@[j3] as int]);
                        }
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        if ok {
            let kb = spec_kb0(tgt, kill);
            let s = vstd::set_lib::set_int_range(0, n as int).filter(|m: int| regm@[m]);
            vstd::set_lib::lemma_int_range(0, n as int);
            assert forall|p: int| 0 <= p < n && #[trigger] s.contains(p) && !kb[p] implies forall|j: int|
                0 <= j < pv[p].len() ==> s.contains(#[trigger] pv[p][j] as int) by {
                assert(crate::flows::spec_row_has(xs@, p));
                let i2 = choose|i2: int| 0 <= i2 < xs@.len() && xs@[i2] as int == p;
                assert(!(killm@[xs@[i2] as int] && !tgtm@[xs@[i2] as int]));
                assert forall|j: int| 0 <= j < pv[p].len() implies s.contains(#[trigger] pv[p][j] as int) by {
                    assert(regm@[pv[xs@[i2] as int][j] as int]);
                    assert(pv[p] == pred@[p]@);
                }
            }
            assert forall|p: int| 0 <= p < n && #[trigger] tgt[p] implies s.contains(p) by {
                let j = choose|j: int| 0 <= j < targets@.len() && targets@[j] as int == p;
                assert(regm@[targets@[j] as int]);
            }
            assert forall|p: int, q: int| 0 <= p < tgt.len() && tgt[p] && #[trigger] crate::dataflow::spec_edge(pv, p, q) implies s.contains(q) by {
                let j = choose|j: int| 0 <= j < pv[p].len() && pv[p][j] as int == q;
                assert(s.contains(p));
                assert(!kb[p]);
            }
            assert forall|p: int, q: int| 0 <= p < kb.len() && s.contains(p) && !kb[p] && #[trigger] crate::dataflow::spec_edge(pv, p, q)
                implies s.contains(q) by {
                let j = choose|j: int| 0 <= j < pv[p].len() && pv[p][j] as int == q;
            }
            assert(crate::dataflow::spec_closed(pv, tgt, kb, s));
            assert forall|m: int|
                0 <= m < n && #[trigger] crate::flows::spec_region(pv, tgt, kill, spec_zero(n as nat), 0, m) implies crate::flows::spec_row_has(xs@, m) by {
                assert(kb =~= crate::flows::spec_back_kill(tgt, kill, spec_zero(n as nat), 0));
                if !tgt[m] {
                    assert(crate::dataflow::spec_in_lfp(pv, tgt, kb, m));
                }
                assert(s.contains(m));
            }
        }
    }
    mark(regm, xs, false);
    mark(tgtm, targets, false);
    mark(killm, kills, false);
    proof {
        assert forall|i2: int| 0 <= i2 < n implies !(#[trigger] killm@[i2]) by {}
        assert forall|i2: int| 0 <= i2 < n implies !(#[trigger] tgtm@[i2]) by {}
        assert forall|i2: int| 0 <= i2 < n implies !(#[trigger] regm@[i2]) by {}
    }
    ok
}

// ---------------------------------------------------------------------------
// The search of one reference
// ---------------------------------------------------------------------------

/// The gen sets of the references, with the search of the whole graph of
/// each set when it has one.
#[derive(Debug)]
pub struct Sets {
    /// The gen nodes of each set.
    pub nodes: Vec<Vec<usize>>,
    /// The nodes of the regions of the searches of each set.
    pub spent: Vec<usize>,
    /// Each set has its search of the whole graph.
    pub whole: Vec<bool>,
    /// The nodes that the gen nodes of each set reach with no kill node.
    pub reach: Vec<Vec<bool>>,
    /// The evidence of `reach`.
    pub first: Vec<Vec<usize>>,
    /// The hash table of the sets.
    pub table: Vec<usize>,
}

/// The invariant of the sets: the result of each search of the whole graph
/// is the least fixpoint of the gen nodes of its set with no kill node.
pub open spec fn spec_sets_ok(c: &Sets, sv: Seq<Seq<usize>>, n: int) -> bool {
    &&& c.spent@.len() == c.nodes@.len()
    &&& c.whole@.len() == c.nodes@.len()
    &&& c.reach@.len() == c.nodes@.len()
    &&& c.first@.len() == c.nodes@.len()
    &&& forall|i: int, j: int| 0 <= i < c.nodes@.len() && 0 <= j < c.nodes@[i]@.len() ==> #[trigger] c.nodes@[i]@[j] < n
    &&& forall|i: int| 0 <= i < c.nodes@.len() && #[trigger] c.whole@[i] ==> c.reach@[i]@.len() == n && c.first@[i]@.len() == n
    &&& forall|i: int, p: int|
        0 <= i < c.nodes@.len() && c.whole@[i] && 0 <= p < n ==> #[trigger] c.reach@[i]@[p] == crate::dataflow::spec_in_lfp(
            sv,
            crate::flows::spec_mask(n, c.nodes@[i]@),
            spec_none(n as nat),
            p,
        )
}

/// The work space of the searches.
#[derive(Debug)]
pub struct Space {
    /// The kill nodes.
    pub killm: Vec<bool>,
    /// The targets.
    pub tgtm: Vec<bool>,
    /// The backward search.
    pub back: Vec<bool>,
    /// The forward search.
    pub fwd: Vec<bool>,
    /// The region of the caller.
    pub regm: Vec<bool>,
    /// The nodes with `writes_via` of the reference.
    pub viam: Vec<bool>,
    /// The evidence.
    pub lab: Vec<usize>,
}

/// Each flag of the work space is false, and it has `n` entries.
pub open spec fn spec_space_ok(sp: &Space, n: int) -> bool {
    &&& crate::flows::spec_clear(sp.killm@, n)
    &&& crate::flows::spec_clear(sp.tgtm@, n)
    &&& crate::flows::spec_clear(sp.back@, n)
    &&& crate::flows::spec_clear(sp.fwd@, n)
    &&& crate::flows::spec_clear(sp.regm@, n)
    &&& crate::flows::spec_clear(sp.viam@, n)
    &&& sp.lab@.len() == n
}

/// The work counters.
#[derive(Debug)]
pub struct Tally {
    /// The searches of the graph.
    pub searches: usize,
    /// The nodes of the searches.
    pub region: usize,
    /// The shared searches of the whole graph.
    pub shared: usize,
    /// The witnesses that make the gen lists, and the gen nodes of the lists
    /// that find their sets.
    pub gens: usize,
}

/// The graph `succ` and its reverse `pred`, with each node in range, and
/// ranks that do not go down along an edge.
pub open spec fn spec_graph_ok(succ: &[Vec<usize>], pred: &[Vec<usize>], rank: &[usize]) -> bool {
    &&& forall|p: int, j: int| 0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j]) < succ@.len()
    &&& forall|p: int, j: int| 0 <= p < pred@.len() && 0 <= j < pred@[p]@.len() ==> (#[trigger] pred@[p]@[j]) < pred@.len()
    &&& pred@.len() == succ@.len()
    &&& forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(crate::dataflow::spec_view(succ), p, q) == crate::dataflow::spec_edge(crate::dataflow::spec_view(pred), q, p)
    &&& rank@.len() == succ@.len()
    &&& crate::flows::spec_monotone(crate::dataflow::spec_view(succ), rank@)
}

/// Each value of the list is below `n`.
pub open spec fn spec_in(row: Seq<usize>, n: int) -> bool {
    forall|j: int| 0 <= j < row.len() ==> #[trigger] row[j] < n
}

/// For each target of `used`, if the gen nodes `gn` reach it with the kill
/// nodes `kl`, and the evidence. It uses the search of the whole graph of
/// the gen set of `gn` when no kill node is in its result, else
/// `flows::reach_targets`.
#[allow(clippy::too_many_arguments)]
fn var_reach(
    succ: &[Vec<usize>],
    pred: &[Vec<usize>],
    rank: &[usize],
    gn: &[usize],
    kl: &[usize],
    used: &[usize],
    known: Option<(usize, usize)>,
    c: &mut Sets,
    sp: &mut Space,
    t: &mut Tally,
) -> (r: (Vec<bool>, Vec<usize>, Option<(usize, usize)>))
    requires
        spec_graph_ok(succ, pred, rank),
        spec_in(gn@, succ@.len() as int),
        known matches Some(kn) ==> kn.0 < old(c).nodes@.len() && old(c).nodes@[kn.0 as int]@ == gn@
            && forall|k: int| 0 <= k < gn@.len() ==> rank@[#[trigger] gn@[k] as int] >= kn.1,
        spec_in(kl@, succ@.len() as int),
        spec_in(used@, succ@.len() as int),
        spec_sets_ok(old(c), crate::dataflow::spec_view(succ), succ@.len() as int),
        spec_space_ok(old(sp), succ@.len() as int),
    ensures
        spec_sets_ok(final(c), crate::dataflow::spec_view(succ), succ@.len() as int),
        spec_space_ok(final(sp), succ@.len() as int),
        r.0@.len() == used@.len(),
        r.1@.len() == used@.len(),
        final(c).nodes@.len() >= old(c).nodes@.len(),
        forall|i: int| 0 <= i < old(c).nodes@.len() ==> #[trigger] final(c).nodes@[i] == old(c).nodes@[i],
        r.2 matches Some(kn) ==> kn.0 < final(c).nodes@.len() && final(c).nodes@[kn.0 as int]@ == gn@
            && forall|k: int| 0 <= k < gn@.len() ==> rank@[#[trigger] gn@[k] as int] >= kn.1,
        forall|j: int| 0 <= j < used@.len() ==> #[trigger] r.0@[j] == crate::dataflow::spec_in_lfp(
            crate::dataflow::spec_view(succ),
            crate::flows::spec_mask(succ@.len() as int, gn@),
            crate::flows::spec_mask(succ@.len() as int, kl@),
            used@[j] as int,
        ),
{
    let n = succ.len();
    let ghost sv = crate::dataflow::spec_view(succ);
    let ghost gen = crate::flows::spec_mask(n as int, gn@);
    let ghost kill = crate::flows::spec_mask(n as int, kl@);
    proof {
        assert forall|p: int, j: int| 0 <= p < sv.len() && 0 <= j < sv[p].len() implies (#[trigger] sv[p][j]) < sv.len() by {
            assert(sv[p] == succ@[p]@);
        }
    }
    let ghost c0 = *c;
    // The least rank of a gen node (known from an earlier reference with the
    // same gen nodes), and the greatest rank of a target.
    let mut low: usize = usize::MAX;
    let mut known_si: Option<usize> = None;
    match known {
        Some(kn) => {
            low = kn.1;
            known_si = Some(kn.0);
        },
        None => {
            t.gens = sat(t.gens, gn.len());
            let mut k: usize = 0;
            while k < gn.len()
                invariant
                    k <= gn@.len(),
                    rank@.len() == n,
                    spec_in(gn@, n as int),
                    forall|k2: int| 0 <= k2 < k ==> rank@[#[trigger] gn@[k2] as int] >= low,
                decreases gn@.len() - k,
            {
                if rank[gn[k]] < low {
                    low = rank[gn[k]];
                }
                k += 1;
            }
        },
    }
    proof {
        assert forall|k2: int| 0 <= k2 < gn@.len() implies rank@[#[trigger] gn@[k2] as int] >= low by {}
    }
    // The gen set of `gn`.
    let mut si: usize = 0;
    if gn.len() > 0 {
    si = match known_si {
        Some(i) => i,
        None => {
    let (found, slot) = find(c.table.as_slice(), &c.nodes, gn);
    match found {
        Some(i) => i,
        None => {
            let ghost old_c = *c;
            c.nodes.push(copy_row(gn));
            c.spent.push(0);
            c.whole.push(false);
            c.reach.push(Vec::new());
            c.first.push(Vec::new());
            let i = c.nodes.len() - 1;
            match slot {
                Some(h) => {
                    c.table.set(h, i);
                },
                None => {},
            }
            proof {
                assert forall|i2: int, j: int| 0 <= i2 < c.nodes@.len() && 0 <= j < c.nodes@[i2]@.len() implies #[trigger] c.nodes@[i2]@[j] < n by {
                    if i2 < old_c.nodes@.len() {
                        assert(c.nodes@[i2] == old_c.nodes@[i2]);
                    }
                }
                assert forall|i2: int| 0 <= i2 < c.nodes@.len() && #[trigger] c.whole@[i2] implies c.reach@[i2]@.len() == n && c.first@[i2]@.len() == n by {
                    assert(i2 < old_c.nodes@.len());
                    assert(c.whole@[i2] == old_c.whole@[i2]);
                    assert(c.reach@[i2] == old_c.reach@[i2]);
                    assert(c.first@[i2] == old_c.first@[i2]);
                }
                assert forall|i2: int, p: int| 0 <= i2 < c.nodes@.len() && c.whole@[i2] && 0 <= p < n implies #[trigger] c.reach@[i2]@[p] == crate::dataflow::spec_in_lfp(
                    sv,
                    crate::flows::spec_mask(n as int, c.nodes@[i2]@),
                    spec_none(n as nat),
                    p,
                ) by {
                    assert(i2 < old_c.nodes@.len());
                    assert(c.whole@[i2] == old_c.whole@[i2]);
                    assert(c.reach@[i2] == old_c.reach@[i2]);
                    assert(c.nodes@[i2] == old_c.nodes@[i2]);
                }
            }
            i
        },
    }
        },
    };
    proof {
        assert(c.nodes@[si as int]@ == gn@);
    }
    }
    proof {
        assert forall|i: int| 0 <= i < c0.nodes@.len() implies #[trigger] c.nodes@[i] == c0.nodes@[i] by {}
    }
    let mut top: usize = 0;
    let mut k: usize = 0;
    while k < used.len()
        invariant
            k <= used@.len(),
            rank@.len() == n,
            spec_in(used@, n as int),
            forall|k2: int| 0 <= k2 < k ==> rank@[#[trigger] used@[k2] as int] <= top,
        decreases used@.len() - k,
    {
        if rank[used[k]] > top {
            top = rank[used[k]];
        }
        k += 1;
    }
    proof {
        assert forall|p: int| 0 <= p < gen.len() && #[trigger] gen[p] implies rank@[p] >= low by {
            let j = choose|j: int| 0 <= j < gn@.len() && gn@[j] as int == p;
            assert(rank@[gn@[j] as int] >= low);
        }
    }
    if gn.len() == 0 || used.len() == 0 || low > top {
        proof {
            assert forall|j: int| 0 <= j < used@.len() implies !crate::dataflow::spec_in_lfp(sv, gen, kill, #[trigger] used@[j] as int) by {
                if gn@.len() == 0 {
                    assert forall|p: int| 0 <= p < gen.len() implies !#[trigger] gen[p] by {}
                    lemma_no_gen(sv, gen, kill, used@[j] as int);
                } else if crate::dataflow::spec_in_lfp(sv, gen, kill, used@[j] as int) {
                    lemma_rank_floor(sv, gen, kill, rank@, low as int, used@[j] as int);
                    assert(rank@[used@[j] as int] <= top);
                }
            }
        }
        let f = falses(used.len());
        let got = if gn.len() == 0 {
            None
        } else {
            Some((si, low))
        };
        return (f, maxes(used.len()), got);
    }
    // The search of the whole graph counts when no kill node is in it.
    let mut whole = c.whole[si];
    if whole {
        let mut k: usize = 0;
        while k < kl.len()
            invariant
                k <= kl@.len(),
                si < c.nodes@.len(),
                spec_sets_ok(c, sv, n as int),
                spec_in(kl@, n as int),
                whole ==> c.whole@[si as int],
                whole ==> forall|k2: int| 0 <= k2 < k ==> !c.reach@[si as int]@[#[trigger] kl@[k2] as int],
            decreases kl@.len() - k,
        {
            if whole && c.reach[si][kl[k]] {
                whole = false;
            }
            k += 1;
        }
    }
    if whole {
        let ghost none = spec_none(n as nat);
        proof {
            assert(crate::flows::spec_mask(n as int, c.nodes@[si as int]@) == gen);
            assert forall|p: int| 0 <= p < kill.len() && #[trigger] kill[p] implies !crate::dataflow::spec_in_lfp(sv, gen, none, p) by {
                let j = choose|j: int| 0 <= j < kl@.len() && kl@[j] as int == p;
                assert(!c.reach@[si as int]@[kl@[j] as int]);
            }
        }
        let mut hv: Vec<bool> = Vec::new();
        let mut lv: Vec<usize> = Vec::new();
        let mut j: usize = 0;
        while j < used.len()
            invariant
                j <= used@.len(),
                hv@.len() == j,
                lv@.len() == j,
                si < c.nodes@.len(),
                c.whole@[si as int],
                spec_sets_ok(c, sv, n as int),
                spec_in(used@, n as int),
                sv == crate::dataflow::spec_view(succ),
                n == succ@.len(),
                gen == crate::flows::spec_mask(n as int, gn@),
                kill == crate::flows::spec_mask(n as int, kl@),
                crate::flows::spec_mask(n as int, c.nodes@[si as int]@) == gen,
                crate::dataflow::spec_well_formed(sv, gen, kill),
                forall|p: int| 0 <= p < kill.len() && #[trigger] kill[p] ==> !crate::dataflow::spec_in_lfp(sv, gen, spec_none(sv.len()), p),
                forall|j2: int| 0 <= j2 < j ==> #[trigger] hv@[j2] == crate::dataflow::spec_in_lfp(sv, gen, kill, used@[j2] as int),
            decreases used@.len() - j,
        {
            let u = used[j];
            hv.push(c.reach[si][u]);
            lv.push(c.first[si][u]);
            proof {
                lemma_kill_free(sv, gen, kill, u as int);
            }
            j += 1;
        }
        return (hv, lv, Some((si, low)));
    }
    proof {
        assert forall|j: int| 0 <= j < gn@.len() implies rank@[#[trigger] gn@[j] as int] >= low by {
            assert(gen[gn@[j] as int]);
        }
    }
    let (hv, size, lv) = reach_targets(
        succ,
        pred,
        gn,
        kl,
        used,
        rank,
        low,
        &mut sp.killm,
        &mut sp.tgtm,
        &mut sp.back,
        &mut sp.fwd,
        true,
        &mut sp.lab,
    );
    t.searches = sat(t.searches, 2);
    t.region = sat(t.region, size);
    let spent = sat(c.spent[si], size);
    c.spent.set(si, spent);
    if !c.whole[si] && spent >= n {
        // The regions of this set have cost as much as the graph: one search
        // of the whole graph for the next references of the set.
        let mut gm = falses(n);
        mark(&mut gm, gn, true);
        let none = falses(n);
        proof {
            assert(gm@ =~= gen);
            assert(none@ =~= spec_none(n as nat));
        }
        let reached = propagate(succ, gm.as_slice(), none.as_slice());
        let first = whole_labels(succ, gn, reached.as_slice());
        let ghost old_c = *c;
        c.reach.set(si, reached);
        c.first.set(si, first);
        c.whole.set(si, true);
        t.searches = sat(t.searches, 2);
        t.shared = sat(t.shared, 1);
        t.region = sat(t.region, n);
        proof {
            assert forall|i2: int, j: int| 0 <= i2 < c.nodes@.len() && 0 <= j < c.nodes@[i2]@.len() implies #[trigger] c.nodes@[i2]@[j] < n by {
                assert(c.nodes@[i2] == old_c.nodes@[i2]);
            }
            assert forall|i2: int| 0 <= i2 < c.nodes@.len() && #[trigger] c.whole@[i2] implies c.reach@[i2]@.len() == n && c.first@[i2]@.len() == n by {
                if i2 != si {
                    assert(c.whole@[i2] == old_c.whole@[i2]);
                    assert(c.reach@[i2] == old_c.reach@[i2]);
                    assert(c.first@[i2] == old_c.first@[i2]);
                }
            }
            assert forall|i2: int, p: int| 0 <= i2 < c.nodes@.len() && c.whole@[i2] && 0 <= p < n implies #[trigger] c.reach@[i2]@[p] == crate::dataflow::spec_in_lfp(
                sv,
                crate::flows::spec_mask(n as int, c.nodes@[i2]@),
                spec_none(n as nat),
                p,
            ) by {
                if i2 != si {
                    assert(c.whole@[i2] == old_c.whole@[i2]);
                    assert(c.reach@[i2] == old_c.reach@[i2]);
                    assert(c.nodes@[i2] == old_c.nodes@[i2]);
                }
            }
        }
    }
    proof {
        assert(crate::flows::spec_mask(succ@.len() as int, gn@) == gen);
        assert(crate::flows::spec_mask(succ@.len() as int, kl@) == kill);
    }
    (hv, lv, Some((si, low)))
}

/// The witnesses of all nodes for the references with the same places.
#[derive(Debug)]
pub struct Cache {
    /// The places of each entry.
    pub keys: Vec<Vec<usize>>,
    /// The witnesses of all nodes for a reference into the places of each
    /// entry.
    pub ws: Vec<Vec<Witness>>,
    /// The hash table of the entries.
    pub table: Vec<usize>,
    /// The gen nodes of each entry for a reference with no `writes_via`,
    /// when `gok` is true.
    pub gl: Vec<Vec<usize>>,
    /// The witnesses of the nodes of `gl`.
    pub gw: Vec<Vec<Witness>>,
    /// The index of the gen set of `gl` in `Sets`.
    pub gsi: Vec<usize>,
    /// A rank that is not more than the rank of each node of `gl`.
    pub glow: Vec<usize>,
    /// The entry has its gen nodes.
    pub gok: Vec<bool>,
}

/// Each entry of the cache has the witnesses of all nodes for its places.
pub open spec fn spec_cache_ok(c: &Cache, w: crate::w0301::WFacts) -> bool {
    &&& c.keys@.len() == c.ws@.len()
    &&& c.gl@.len() == c.ws@.len()
    &&& c.gw@.len() == c.ws@.len()
    &&& c.gsi@.len() == c.ws@.len()
    &&& c.glow@.len() == c.ws@.len()
    &&& c.gok@.len() == c.ws@.len()
    &&& forall|i: int| 0 <= i < c.ws@.len() ==> spec_all_witnesses(w, c.keys@[i]@, #[trigger] c.ws@[i]@)
}

/// The gen nodes `gl` of the witnesses `ws` for a reference with no
/// `writes_via`: the set `si` of `nodes` has them, each is below `n`, and
/// each has a rank of `low` or more.
pub open spec fn spec_gen_entry(ws: Seq<Witness>, gl: Seq<usize>, si: usize, low: usize, nodes: Seq<Vec<usize>>, rank: Seq<usize>, n: int) -> bool {
    &&& si < nodes.len()
    &&& nodes[si as int]@ == gl
    &&& spec_in(gl, n)
    &&& forall|k: int| 0 <= k < gl.len() ==> rank[#[trigger] gl[k] as int] >= low
    &&& forall|m: int|
        #[trigger] crate::flows::spec_row_has(gl, m) <==> exists|j: int|
            0 <= j < ws.len() && (#[trigger] ws[j]).node as int == m && (ws[j].mutation is Some || ws[j].other is Some)
}

/// Each entry of the cache with `gok` has its gen nodes.
pub open spec fn spec_gens_ok(c: &Cache, nodes: Seq<Vec<usize>>, rank: Seq<usize>, n: int) -> bool {
    forall|i: int|
        0 <= i < c.gok@.len() && #[trigger] c.gok@[i] ==> spec_gen_entry(c.ws@[i]@, c.gl@[i]@, c.gsi@[i], c.glow@[i], nodes, rank, n)
}

/// The entries stay true when the sets only grow.
proof fn lemma_gens_grow(c: &Cache, a: Seq<Vec<usize>>, b: Seq<Vec<usize>>, rank: Seq<usize>, n: int)
    requires
        spec_gens_ok(c, a, rank, n),
        b.len() >= a.len(),
        forall|i: int| 0 <= i < a.len() ==> #[trigger] b[i] == a[i],
    ensures
        spec_gens_ok(c, b, rank, n),
{
    assert forall|i: int| 0 <= i < c.gok@.len() && #[trigger] c.gok@[i] implies spec_gen_entry(c.ws@[i]@, c.gl@[i]@, c.gsi@[i], c.glow@[i], b, rank, n) by {
        assert(b[c.gsi@[i] as int] == a[c.gsi@[i] as int]);
    }
}

/// No rule of `invalidated_at` applies to a reference with no
/// `points_into`.
proof fn lemma_no_points(w: crate::w0301::WFacts, u: int, n: int)
    requires
        forall|x: int| !#[trigger] crate::w0301::s_points_into(w, u, x),
    ensures
        !crate::w0301::s_invalidated_at(w, u, n),
{
}

/// Keeps the gen nodes `gl` of the entry `idx` of the cache, for a reference
/// `v` with no `writes_via`.
#[allow(clippy::too_many_arguments)]
fn keep_gens(
    cache: &mut Cache,
    idx: usize,
    gl: Vec<usize>,
    gw: Vec<Witness>,
    si: usize,
    low: usize,
    Ghost(nodes): Ghost<Seq<Vec<usize>>>,
    Ghost(rank): Ghost<Seq<usize>>,
    Ghost(n): Ghost<usize>,
    Ghost(w): Ghost<crate::w0301::WFacts>,
    Ghost(v): Ghost<int>,
)
    requires
        spec_cache_ok(old(cache), w),
        spec_gens_ok(old(cache), nodes, rank, n as int),
        idx < old(cache).ws@.len(),
        si < nodes.len(),
        nodes[si as int]@ == gl@,
        spec_in(gl@, n as int),
        forall|k: int| 0 <= k < gl@.len() ==> rank[#[trigger] gl@[k] as int] >= low,
        forall|j: int| 0 <= j < old(cache).ws@[idx as int]@.len() ==> (#[trigger] old(cache).ws@[idx as int]@[j]).node < n,
        forall|m: int| 0 <= m < n ==> !crate::w0301::s_writes_via(w, m, v),
        forall|m: int| 0 <= m < n ==> (#[trigger] crate::flows::spec_row_has(gl@, m) <==> exists|j: int|
            0 <= j < old(cache).ws@[idx as int]@.len() && (#[trigger] old(cache).ws@[idx as int]@[j]).node as int == m
                && ((old(cache).ws@[idx as int]@[j].mutation is Some && !crate::w0301::s_writes_via(w, m, v))
                || old(cache).ws@[idx as int]@[j].other is Some)),
    ensures
        spec_cache_ok(final(cache), w),
        spec_gens_ok(final(cache), nodes, rank, n as int),
{
    let ghost before = *cache;
    let ghost wsv = before.ws@[idx as int]@;
    let ghost gl0 = gl@;
    proof {
        assert forall|m: int| #[trigger] crate::flows::spec_row_has(gl0, m) <==> exists|j: int|
            0 <= j < wsv.len() && (#[trigger] wsv[j]).node as int == m && (wsv[j].mutation is Some || wsv[j].other is Some) by {
            if crate::flows::spec_row_has(gl0, m) {
                let k = choose|k: int| 0 <= k < gl0.len() && gl0[k] as int == m;
                assert(gl0[k] < n);
                let j = choose|j: int| 0 <= j < wsv.len() && (#[trigger] wsv[j]).node as int == m
                    && ((wsv[j].mutation is Some && !crate::w0301::s_writes_via(w, m, v)) || wsv[j].other is Some);
                assert(wsv[j].mutation is Some || wsv[j].other is Some);
            }
            if exists|j: int| 0 <= j < wsv.len() && (#[trigger] wsv[j]).node as int == m && (wsv[j].mutation is Some || wsv[j].other is Some) {
                let j = choose|j: int| 0 <= j < wsv.len() && (#[trigger] wsv[j]).node as int == m && (wsv[j].mutation is Some || wsv[j].other is Some);
                assert(wsv[j].node < n);
                assert(!crate::w0301::s_writes_via(w, m, v));
                assert(crate::flows::spec_row_has(gl0, m));
            }
        }
        assert(spec_gen_entry(wsv, gl0, si, low, nodes, rank, n as int));
    }
    cache.gl.set(idx, gl);
    cache.gw.set(idx, gw);
    cache.gsi.set(idx, si);
    cache.glow.set(idx, low);
    cache.gok.set(idx, true);
    proof {
        assert forall|i: int| 0 <= i < cache.ws@.len() implies spec_all_witnesses(w, cache.keys@[i]@, #[trigger] cache.ws@[i]@) by {
            assert(cache.ws@[i] == before.ws@[i]);
            assert(cache.keys@[i] == before.keys@[i]);
        }
        assert forall|i: int| 0 <= i < cache.gok@.len() && #[trigger] cache.gok@[i] implies spec_gen_entry(
            cache.ws@[i]@,
            cache.gl@[i]@,
            cache.gsi@[i],
            cache.glow@[i],
            nodes,
            rank,
            n as int,
        ) by {
            if i != idx {
                assert(cache.gok@[i] == before.gok@[i]);
            }
        }
    }
}

/// The hits of the reference `v`: each use `t` of `v` with
/// `crate::copies::spec_rows_error(r, w, v, t)`.
#[allow(clippy::too_many_arguments)]
fn var_hits<F: Fn(usize) -> Option<Vec<usize>>>(
    s: &W0301,
    r: &FactRows,
    succ: &[Vec<usize>],
    pred: &[Vec<usize>],
    rank: &[usize],
    used: &[usize],
    kl: &[usize],
    ps: &[usize],
    wrow: &[usize],
    v: usize,
    c: &mut Sets,
    sp: &mut Space,
    t: &mut Tally,
    cache: &mut Cache,
    calls: &mut u64,
    region: &F,
) -> (hits: Vec<WHit>)
    requires
        s.inv(),
        r.nodes == s.facts.nodes,
        spec_rows_graph(*r, succ@, pred@),
        spec_graph_ok(succ, pred, rank),
        spec_in(used@, r.nodes as int),
        spec_in(kl@, r.nodes as int),
        spec_in(wrow@, r.nodes as int),
        forall|q: int| #[trigger] crate::flows::spec_row_has(used@, q) == crate::flows::spec_has(r.uses@, v as int, q),
        forall|q: int| #[trigger] crate::flows::spec_row_has(kl@, q) == crate::flows::spec_has(r.rebound_at@, v as int, q),
        forall|q: int| #[trigger] crate::flows::spec_row_has(wrow@, q) == crate::w0301::s_writes_via(s.facts, q, v as int),
        forall|x: int| #[trigger] crate::w0301::in_ps(ps@, x) == crate::w0301::s_points_into(s.facts, v as int, x),
        crate::w0301::ps_ok(s.facts, ps@),
        spec_sets_ok(old(c), crate::dataflow::spec_view(succ), r.nodes as int),
        spec_space_ok(old(sp), r.nodes as int),
        spec_cache_ok(old(cache), s.facts),
        spec_gens_ok(old(cache), old(c).nodes@, rank@, r.nodes as int),
        region.requires((v,)),
    ensures
        spec_sets_ok(final(c), crate::dataflow::spec_view(succ), r.nodes as int),
        spec_space_ok(final(sp), r.nodes as int),
        spec_cache_ok(final(cache), s.facts),
        spec_gens_ok(final(cache), final(c).nodes@, rank@, r.nodes as int),
        forall|i: int| 0 <= i < hits@.len() ==> (#[trigger] hits@[i]).var == v,
        forall|q: int| #[trigger] spec_hit(hits@, v as int, q) == crate::copies::spec_rows_error(*r, s.facts, v, q),
{
    let ghost w = s.facts;
    // `n` is used only in the specs.
    #[allow(unused_variables)]
    let n = r.nodes;
    let ghost sv = crate::dataflow::spec_view(succ);
    let ghost pv = crate::dataflow::spec_view(pred);
    let ghost wgen = crate::glue::spec_wgen_of(w, n as nat, v);
    let ghost kill = crate::flows::spec_mask(n as int, kl@);
    let ghost tgt = crate::flows::spec_mask(n as int, used@);
    proof {
        assert(sv =~= Seq::new(succ@.len(), |i: int| succ@[i]@));
        assert(pv =~= Seq::new(pred@.len(), |i: int| pred@[i]@));
        assert forall|p: int| 0 <= p < n implies #[trigger] kill[p] == crate::flows::spec_has(r.rebound_at@, v as int, p) by {
            assert(crate::flows::spec_row_has(kl@, p) == crate::flows::spec_has(r.rebound_at@, v as int, p));
        }
        assert forall|q: int| #[trigger] crate::copies::spec_rows_error(*r, w, v, q) == (0 <= q < n && crate::flows::spec_has(r.uses@, v as int, q) && crate::dataflow::spec_in_lfp(sv, wgen, kill, q)) by {
            lemma_rows_lfp(*r, w, sv, kill, v, q);
        }
    }
    if used.len() == 0 || ps.len() == 0 {
        proof {
            assert forall|q: int| !#[trigger] crate::copies::spec_rows_error(*r, w, v, q) by {
                if used@.len() == 0 {
                    if crate::flows::spec_has(r.uses@, v as int, q) {
                        assert(crate::flows::spec_row_has(used@, q));
                    }
                } else {
                    assert forall|x: int| !#[trigger] crate::w0301::s_points_into(w, v as int, x) by {
                        assert(!crate::w0301::in_ps(ps@, x));
                    }
                    assert forall|p: int| 0 <= p < wgen.len() implies !#[trigger] wgen[p] by {
                        lemma_no_points(w, v as int, p);
                    }
                    lemma_no_gen(sv, wgen, kill, q);
                }
            }
        }
        return Vec::new();
    }
    // The witnesses.
    let (found, slot) = find(cache.table.as_slice(), &cache.keys, ps);
    let mut fresh: Vec<Witness> = Vec::new();
    let mut idx: usize = 0;
    let mut cached = false;
    let ghost mut ys: Seq<usize> = Seq::empty();
    match found {
        Some(i) => {
            idx = i;
            cached = true;
        },
        None => {
            let mut own = false;
            match region(v) {
                Some(xs) => {
                    if closed_back(pred, xs.as_slice(), used, kl, &mut sp.killm, &mut sp.tgtm, &mut sp.regm) {
                        let yv = changers_in(s, xs.as_slice(), ps);
                        fresh = s.witnesses_at(ps, yv.as_slice(), calls);
                        proof {
                            ys = yv@;
                            assert(crate::flows::spec_mask(pred@.len() as int, used@) == tgt);
                            assert(crate::flows::spec_mask(pred@.len() as int, kl@) == kill);
                            assert forall|m: int|
                                0 <= m < n && wgen[m] && #[trigger] crate::flows::spec_region(pv, tgt, kill, spec_zero(n as nat), 0, m) implies ys.contains(m as usize) by {
                                assert(crate::flows::spec_row_has(xs@, m));
                                let i = choose|i: int| 0 <= i < xs@.len() && xs@[i] as int == m;
                                crate::w0301::lemma_gen_exact(w, v as int, m, ps@);
                                assert(crate::w0301::s_any(w, ps@, m));
                                crate::w0301::lemma_any_changes(*s, ps@, m);
                                assert(xs@[i] as int == m);
                            }
                        }
                        own = true;
                    }
                },
                None => {},
            }
            if !own {
                let all = s.witnesses(ps, calls);
                let ghost before = *cache;
                cache.keys.push(copy_row(ps));
                cache.ws.push(all);
                cache.gl.push(Vec::new());
                cache.gw.push(Vec::new());
                cache.gsi.push(0);
                cache.glow.push(0);
                cache.gok.push(false);
                idx = cache.ws.len() - 1;
                cached = true;
                match slot {
                    Some(h) => {
                        cache.table.set(h, idx);
                    },
                    None => {},
                }
                proof {
                    assert forall|i: int| 0 <= i < cache.ws@.len() implies spec_all_witnesses(w, cache.keys@[i]@, #[trigger] cache.ws@[i]@) by {
                        if i < before.ws@.len() {
                            assert(cache.ws@[i] == before.ws@[i]);
                            assert(cache.keys@[i] == before.keys@[i]);
                        }
                    }
                    assert forall|i: int| 0 <= i < cache.gok@.len() && #[trigger] cache.gok@[i] implies spec_gen_entry(
                        cache.ws@[i]@,
                        cache.gl@[i]@,
                        cache.gsi@[i],
                        cache.glow@[i],
                        c.nodes@,
                        rank@,
                        n as int,
                    ) by {
                        assert(i < before.ws@.len());
                        assert(cache.gok@[i] == before.gok@[i]);
                        assert(cache.ws@[i] == before.ws@[i]);
                        assert(cache.gl@[i] == before.gl@[i]);
                        assert(cache.gsi@[i] == before.gsi@[i]);
                        assert(cache.glow@[i] == before.glow@[i]);
                    }
                }
            }
        },
    }
    let ghost xm: Seq<bool> = if cached {
        Seq::new(n as nat, |m: int| true)
    } else {
        Seq::new(n as nat, |m: int| ys.contains(m as usize))
    };
    let ws: &[Witness] = if cached {
        cache.ws[idx].as_slice()
    } else {
        fresh.as_slice()
    };
    proof {
        if cached {
            assert(cache.keys@[idx as int]@ == ps@);
            assert(spec_all_witnesses(w, ps@, ws@));
            assert forall|m: int| 0 <= m < n implies (exists|j: int| 0 <= j < ws@.len() && (#[trigger] ws@[j]).node == m && crate::glue::spec_counts(w, ws@[j], m, v as int))
                == (xm[m] && wgen[m]) by {
                lemma_gen_all(*s, v as int, ps@, ws@, m);
            }
            assert forall|j: int| 0 <= j < ws@.len() implies (#[trigger] ws@[j]).node < n by {
                assert(crate::w0301::witness_ok(w, ps@, ws@[j]));
            }
        } else {
            assert(crate::w0301::witnesses_exact(w, ps@, ys, ws@));
            assert forall|m: int| 0 <= m < n implies (exists|j: int| 0 <= j < ws@.len() && (#[trigger] ws@[j]).node == m && crate::glue::spec_counts(w, ws@[j], m, v as int))
                == (xm[m] && wgen[m]) by {
                lemma_gen_at(*s, v as int, ps@, ys, ws@, m);
            }
            assert forall|j: int| 0 <= j < ws@.len() implies (#[trigger] ws@[j]).node < n by {
                assert(crate::w0301::witness_ok(w, ps@, ws@[j]));
            }
        }
    }
    // The gen nodes: the witnesses that count with `writes_via`. The
    // references into the same places with no `writes_via` have the same
    // gen nodes, so the cache keeps them with their set.
    let ghost wsv = ws@;
    let ghost c1 = c.nodes@;
    let fast = cached && wrow.len() == 0 && cache.gok[idx];
    let (own_gn, own_gw) = if fast {
        (Vec::new(), Vec::new())
    } else {
        t.gens = sat(t.gens, ws.len());
        mark(&mut sp.viam, wrow, true);
        proof {
            assert forall|m: int| 0 <= m < n implies #[trigger] sp.viam@[m] == crate::w0301::s_writes_via(w, m, v as int) by {}
        }
        let (a, b) = gen_list(ws, sp.viam.as_slice());
        let ghost vm = sp.viam@;
        mark(&mut sp.viam, wrow, false);
        proof {
            assert forall|m: int| 0 <= m < n implies !(#[trigger] sp.viam@[m]) by {}
            assert forall|m: int| 0 <= m < n implies (#[trigger] crate::flows::spec_row_has(a@, m) <==> exists|j: int|
                0 <= j < wsv.len() && (#[trigger] wsv[j]).node as int == m && ((wsv[j].mutation is Some && !crate::w0301::s_writes_via(w, m, v as int))
                    || wsv[j].other is Some)) by {
                assert(vm[m] == crate::w0301::s_writes_via(w, m, v as int));
            }
        }
        (a, b)
    };
    let gn: &[usize] = if fast {
        cache.gl[idx].as_slice()
    } else {
        own_gn.as_slice()
    };
    let gw: &[Witness] = if fast {
        cache.gw[idx].as_slice()
    } else {
        own_gw.as_slice()
    };
    let known = if fast {
        Some((cache.gsi[idx], cache.glow[idx]))
    } else {
        None
    };
    proof {
        if fast {
            assert(spec_gen_entry(cache.ws@[idx as int]@, cache.gl@[idx as int]@, cache.gsi@[idx as int], cache.glow@[idx as int], c.nodes@, rank@, n as int));
            assert(gn@ == cache.gl@[idx as int]@);
            assert(wsv == cache.ws@[idx as int]@);
            assert forall|m: int| 0 <= m < n implies !crate::w0301::s_writes_via(w, m, v as int) by {
                if crate::w0301::s_writes_via(w, m, v as int) {
                    assert(crate::flows::spec_row_has(wrow@, m));
                }
            }
            assert forall|m: int| 0 <= m < n implies (#[trigger] crate::flows::spec_row_has(gn@, m) <==> exists|j: int|
                0 <= j < wsv.len() && (#[trigger] wsv[j]).node as int == m && ((wsv[j].mutation is Some && !crate::w0301::s_writes_via(w, m, v as int))
                    || wsv[j].other is Some)) by {
                assert(!crate::w0301::s_writes_via(w, m, v as int));
            }
        }
    }
    let ghost gx = crate::flows::spec_mask(n as int, gn@);
    proof {
        assert forall|m: int| 0 <= m < n implies #[trigger] gx[m] == (xm[m] && wgen[m]) by {
            if crate::flows::spec_row_has(gn@, m) {
                let j = choose|j: int|
                    0 <= j < wsv.len() && (#[trigger] wsv[j]).node as int == m && ((wsv[j].mutation is Some && !crate::w0301::s_writes_via(w, m, v as int))
                        || wsv[j].other is Some);
                assert(crate::glue::spec_counts(w, wsv[j], m, v as int));
            }
            if xm[m] && wgen[m] {
                let j = choose|j: int| 0 <= j < wsv.len() && (#[trigger] wsv[j]).node == m && crate::glue::spec_counts(w, wsv[j], m, v as int);
                assert(crate::flows::spec_row_has(gn@, m));
            }
        }
    }
    let (hv, lv, got) = var_reach(succ, pred, rank, gn, kl, used, known, c, sp, t);
    proof {
        lemma_gens_grow(cache, c1, c.nodes@, rank@, n as int);
    }
    proof {
        assert forall|j: int| 0 <= j < used@.len() implies #[trigger] hv@[j] == crate::copies::spec_rows_error(*r, w, v, used@[j] as int) by {
            let u = used@[j] as int;
            assert(crate::flows::spec_row_has(used@, u));
            assert(tgt[u]);
            assert(crate::dataflow::spec_well_formed(sv, wgen, kill));
            assert(crate::dataflow::spec_well_formed(sv, gx, kill));
            assert forall|p: int| 0 <= p < sv.len() && #[trigger] gx[p] implies wgen[p] by {}
            assert forall|p: int|
                0 <= p < sv.len() && wgen[p] && #[trigger] crate::flows::spec_region(pv, tgt, kill, spec_zero(sv.len()), 0, p) implies gx[p] by {
                if !cached {
                    assert(ys.contains(p as usize));
                }
            }
            assert forall|p: int, j2: int| 0 <= p < pv.len() && 0 <= j2 < pv[p].len() implies (#[trigger] pv[p][j2]) < pv.len() by {
                assert(pv[p] == pred@[p]@);
            }
            lemma_restrict(sv, pv, wgen, gx, kill, tgt, u);
        }
    }
    // The hits, with the witness of the first gen node that reaches each.
    let mut hits: Vec<WHit> = Vec::new();
    let mut j: usize = 0;
    while j < used.len()
        invariant
            j <= used@.len(),
            hv@.len() == used@.len(),
            lv@.len() == used@.len(),
            forall|j2: int| 0 <= j2 < used@.len() ==> #[trigger] hv@[j2] == crate::copies::spec_rows_error(*r, w, v, used@[j2] as int),
            forall|i: int| 0 <= i < hits@.len() ==> (#[trigger] hits@[i]).var == v,
            forall|q: int| #[trigger] spec_hit(hits@, v as int, q) == exists|j2: int|
                0 <= j2 < j && used@[j2] as int == q && #[trigger] hv@[j2],
        decreases used@.len() - j,
    {
        let ghost before = hits@;
        if hv[j] {
            let l = lv[j];
            let first = if l < gw.len() {
                Some(gw[l])
            } else {
                None
            };
            hits.push(WHit { var: v, node: used[j], first });
        }
        proof {
            assert forall|q: int| #[trigger] spec_hit(hits@, v as int, q) == exists|j2: int|
                0 <= j2 < j + 1 && used@[j2] as int == q && #[trigger] hv@[j2] by {
                if spec_hit(hits@, v as int, q) {
                    let i = choose|i: int| 0 <= i < hits@.len() && (#[trigger] hits@[i]).var as int == v as int && hits@[i].node as int == q;
                    if i < before.len() {
                        assert(hits@[i] == before[i]);
                        assert(spec_hit(before, v as int, q));
                        let j2 = choose|j2: int| 0 <= j2 < j && used@[j2] as int == q && #[trigger] hv@[j2];
                        assert(0 <= j2 < j + 1);
                    } else {
                        assert(used@[j as int] as int == q && hv@[j as int]);
                    }
                }
                if exists|j2: int| 0 <= j2 < j + 1 && used@[j2] as int == q && #[trigger] hv@[j2] {
                    let j2 = choose|j2: int| 0 <= j2 < j + 1 && used@[j2] as int == q && #[trigger] hv@[j2];
                    if j2 < j {
                        assert(spec_hit(before, v as int, q));
                        let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i]).var as int == v as int && before[i].node as int == q;
                        assert(hits@[i] == before[i]);
                    } else {
                        assert(hits@[before.len() as int].node as int == q);
                    }
                }
            }
        }
        j += 1;
    }
    proof {
        assert forall|q: int| #[trigger] spec_hit(hits@, v as int, q) == crate::copies::spec_rows_error(*r, w, v, q) by {
            if crate::copies::spec_rows_error(*r, w, v, q) {
                assert(crate::flows::spec_row_has(used@, q));
                let j2 = choose|j2: int| 0 <= j2 < used@.len() && used@[j2] as int == q;
                assert(hv@[j2]);
            }
        }
    }
    // Keep the gen nodes of a reference with no `writes_via` for the next
    // references into the same places.
    if !fast && cached && wrow.len() == 0 {
        match got {
            Some(kn) => {
                proof {
                    assert forall|m: int| 0 <= m < n implies !crate::w0301::s_writes_via(w, m, v as int) by {
                        if crate::w0301::s_writes_via(w, m, v as int) {
                            assert(crate::flows::spec_row_has(wrow@, m));
                        }
                    }
                }
                keep_gens(cache, idx, own_gn, own_gw, kn.0, kn.1, Ghost(c.nodes@), Ghost(rank@), Ghost(n), Ghost(w), Ghost(v as int));
            },
            None => {},
        }
    }
    hits
}

// ---------------------------------------------------------------------------
// The decision
// ---------------------------------------------------------------------------

/// **The W0301 decision of the checker.**
///
/// The hits of the result are exactly the W0301 errors of the spec on the rows `r`
/// (`spec_rows_error`), with `invalidated_at` of the spec on the input
/// relations of `s`. `None` only when an index of the rows is out of range,
/// or the rows and `s` have different counts of nodes or variables.
///
/// `rank` and `region` are hints of the caller. They change only the work.
/// `rank` counts only if the ranks do not go down along an edge
/// (`flows::check_monotone`). `region(v)` can give the nodes of the region
/// of the reference `v` (`closed_back` checks it).
pub fn errors<F: Fn(usize) -> Option<Vec<usize>>>(s: &W0301, r: &FactRows, rank: &[usize], region: &F) -> (res: Option<WSearch>)
    requires
        s.inv(),
        forall|v: usize| region.requires((v,)),
    ensures
        res matches Some(o) ==> forall|v: usize, n: int|
            #![trigger spec_hit(o.hits@, v as int, n)]
            #![trigger crate::copies::spec_rows_error(*r, s.facts, v, n)]
            spec_hit(o.hits@, v as int, n) == crate::copies::spec_rows_error(*r, s.facts, v, n),
        res is None ==> !spec_search_in(*r) || r.nodes != s.facts.nodes || r.vars != s.facts.vars,
{
    let ghost w = s.facts;
    let n = r.nodes;
    let nv = r.vars;
    if n != s.facts.nodes || nv != s.facts.vars || !rows_in(&r.cfg_edge, n, n) || !rows_in(&r.uses, nv, n)
        || !rows_in(&r.rebound_at, nv, n) {
        return None;
    }
    let np = s.places_len();
    let (succ, pred) = rows_graph(r);
    let ss = succ.as_slice();
    let pl = pred.as_slice();
    let ghost sv = crate::dataflow::spec_view(ss);
    let ghost pv = crate::dataflow::spec_view(pl);
    proof {
        assert(sv =~= Seq::new(succ@.len(), |i: int| succ@[i]@));
        assert(pv =~= Seq::new(pred@.len(), |i: int| pred@[i]@));
        assert forall|p: int, j: int| 0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() implies (#[trigger] succ@[p]@[j]) < succ@.len() by {
            assert(sv[p] == succ@[p]@);
        }
        assert forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) == crate::dataflow::spec_edge(pv, q, p) by {
            if crate::flows::spec_has(r.cfg_edge@, p, q) {
                let i = choose|i: int| 0 <= i < r.cfg_edge@.len() && (#[trigger] r.cfg_edge@[i]).0 as int == p && r.cfg_edge@[i].1 as int == q;
                assert(r.cfg_edge@[i].0 < n && r.cfg_edge@[i].1 < n);
            }
        }
    }
    // The ranks of the caller are a hint. They count only if each edge goes
    // to a node with the same rank or a higher rank. Else all ranks are 0.
    let zero = zeros(n);
    proof {
        assert forall|p: int, q: int| #[trigger] crate::dataflow::spec_edge(sv, p, q) implies zero@[p] <= zero@[q] by {
            let j = choose|j: int| 0 <= j < sv[p].len() && sv[p][j] as int == q;
            assert(sv[p] == succ@[p]@);
        }
    }
    let rk: &[usize] = if check_monotone(ss, rank) {
        rank
    } else {
        zero.as_slice()
    };
    proof {
        assert forall|p: int, j: int| 0 <= p < pred@.len() && 0 <= j < pred@[p]@.len() implies (#[trigger] pred@[p]@[j]) < pred@.len() by {
            assert(pv[p] == pred@[p]@);
        }
        assert(spec_graph_ok(ss, pl, rk));
        assert forall|i: int| 0 <= i < r.uses@.len() implies crate::flows::spec_key(#[trigger] r.uses@[i], false) < nv
            && crate::flows::spec_val(r.uses@[i], false) < n by {}
        assert forall|i: int| 0 <= i < r.rebound_at@.len() implies crate::flows::spec_key(#[trigger] r.rebound_at@[i], false) < nv
            && crate::flows::spec_val(r.rebound_at@[i], false) < n by {}
        assert forall|i: int| 0 <= i < w.points_into@.len() implies crate::flows::spec_key(#[trigger] w.points_into@[i], false) < nv
            && crate::flows::spec_val(w.points_into@[i], false) < np by {
            assert(w.points_into@[i].0 < w.vars && w.points_into@[i].1 < w.places@.len());
        }
        assert forall|i: int| 0 <= i < w.writes_via@.len() implies crate::flows::spec_key(#[trigger] w.writes_via@[i], true) < nv
            && crate::flows::spec_val(w.writes_via@[i], true) < n by {
            assert(w.writes_via@[i].0 < w.nodes && w.writes_via@[i].1 < w.vars);
        }
    }
    let ub = group(nv, n, r.uses.as_slice(), false);
    let rb = group(nv, n, r.rebound_at.as_slice(), false);
    let paths = group(nv, np, s.facts.points_into.as_slice(), false);
    let wvia = group(nv, n, s.facts.writes_via.as_slice(), true);
    let mut sp = Space {
        killm: falses(n),
        tgtm: falses(n),
        back: falses(n),
        fwd: falses(n),
        regm: falses(n),
        viam: falses(n),
        lab: maxes(n),
    };
    // The hash tables have more slots than the references.
    let slots = sat(sat(nv, nv), 1);
    let mut c = Sets {
        nodes: Vec::new(),
        spent: Vec::new(),
        whole: Vec::new(),
        reach: Vec::new(),
        first: Vec::new(),
        table: maxes(slots),
    };
    let mut cache = Cache {
        keys: Vec::new(),
        ws: Vec::new(),
        table: maxes(slots),
        gl: Vec::new(),
        gw: Vec::new(),
        gsi: Vec::new(),
        glow: Vec::new(),
        gok: Vec::new(),
    };
    let mut t = Tally { searches: 0, region: 0, shared: 0, gens: 0 };
    let mut calls: u64 = 0;
    let mut hits: Vec<WHit> = Vec::new();
    let mut v: usize = 0;
    while v < nv
        invariant
            s.inv(),
            w == s.facts,
            n == r.nodes,
            n == w.nodes,
            nv == w.vars,
            nv == r.vars,
            np == w.places@.len(),
            v <= nv,
            spec_rows_graph(*r, succ@, pred@),
            ss@ == succ@,
            pl@ == pred@,
            spec_graph_ok(ss, pl, rk),
            ub@.len() == nv,
            rb@.len() == nv,
            paths@.len() == nv,
            wvia@.len() == nv,
            forall|a: int, b: int| 0 <= a < nv ==> (#[trigger] crate::flows::spec_row_has(ub@[a]@, b) <==> crate::flows::spec_has_kv(r.uses@, false, a, b)),
            forall|a: int, j: int| 0 <= a < nv && 0 <= j < ub@[a]@.len() ==> #[trigger] ub@[a]@[j] < n,
            forall|a: int, b: int| 0 <= a < nv ==> (#[trigger] crate::flows::spec_row_has(rb@[a]@, b) <==> crate::flows::spec_has_kv(r.rebound_at@, false, a, b)),
            forall|a: int, j: int| 0 <= a < nv && 0 <= j < rb@[a]@.len() ==> #[trigger] rb@[a]@[j] < n,
            forall|a: int, b: int| 0 <= a < nv ==> (#[trigger] crate::flows::spec_row_has(paths@[a]@, b) <==> crate::flows::spec_has_kv(w.points_into@, false, a, b)),
            forall|a: int, j: int| 0 <= a < nv && 0 <= j < paths@[a]@.len() ==> #[trigger] paths@[a]@[j] < np,
            forall|a: int, b: int| 0 <= a < nv ==> (#[trigger] crate::flows::spec_row_has(wvia@[a]@, b) <==> crate::flows::spec_has_kv(w.writes_via@, true, a, b)),
            forall|a: int, j: int| 0 <= a < nv && 0 <= j < wvia@[a]@.len() ==> #[trigger] wvia@[a]@[j] < n,
            spec_sets_ok(&c, crate::dataflow::spec_view(ss), n as int),
            spec_space_ok(&sp, n as int),
            spec_cache_ok(&cache, w),
            spec_gens_ok(&cache, c.nodes@, rk@, n as int),
            forall|u: usize| region.requires((u,)),
            forall|v2: usize, q: int| #![trigger spec_hit(hits@, v2 as int, q)]
                spec_hit(hits@, v2 as int, q) == (v2 < v && crate::copies::spec_rows_error(*r, w, v2, q)),
        decreases nv - v,
    {
        let used = ub[v].as_slice();
        let kl = rb[v].as_slice();
        let ps = paths[v].as_slice();
        let wrow = wvia[v].as_slice();
        proof {
            let vi = v as int;
            assert forall|q: int| #[trigger] crate::flows::spec_row_has(used@, q) == crate::flows::spec_has(r.uses@, vi, q) by {
                assert(crate::flows::spec_row_has(ub@[vi]@, q) <==> crate::flows::spec_has_kv(r.uses@, false, vi, q));
            }
            assert forall|q: int| #[trigger] crate::flows::spec_row_has(kl@, q) == crate::flows::spec_has(r.rebound_at@, vi, q) by {
                assert(crate::flows::spec_row_has(rb@[vi]@, q) <==> crate::flows::spec_has_kv(r.rebound_at@, false, vi, q));
            }
            assert forall|q: int| #[trigger] crate::flows::spec_row_has(wrow@, q) == crate::w0301::s_writes_via(w, q, vi) by {
                assert(crate::flows::spec_row_has(wvia@[vi]@, q) <==> crate::flows::spec_has_kv(w.writes_via@, true, vi, q));
                if crate::flows::spec_has(w.writes_via@, q, vi) {
                    let k = choose|k: int| 0 <= k < w.writes_via@.len() && (#[trigger] w.writes_via@[k]).0 as int == q && w.writes_via@[k].1 as int == vi;
                    assert(crate::w0301::rel(w.writes_via@, q, vi));
                }
                if crate::w0301::s_writes_via(w, q, vi) {
                    let k = choose|k: int| 0 <= k < w.writes_via@.len() && (#[trigger] w.writes_via@[k]).0 as int == q && w.writes_via@[k].1 as int == vi;
                    assert(crate::flows::spec_has(w.writes_via@, q, vi));
                }
            }
            assert forall|x: int| #[trigger] crate::w0301::in_ps(ps@, x) == crate::w0301::s_points_into(w, vi, x) by {
                assert(crate::flows::spec_row_has(paths@[vi]@, x) <==> crate::flows::spec_has_kv(w.points_into@, false, vi, x));
                if crate::w0301::in_ps(ps@, x) {
                    let i = choose|i: int| 0 <= i < ps@.len() && #[trigger] ps@[i] as int == x;
                    assert(crate::flows::spec_row_has(ps@, x));
                    let k = choose|k: int| 0 <= k < w.points_into@.len() && (#[trigger] w.points_into@[k]).0 as int == vi && w.points_into@[k].1 as int == x;
                    assert(crate::w0301::rel(w.points_into@, vi, x));
                }
                if crate::w0301::s_points_into(w, vi, x) {
                    let k = choose|k: int| 0 <= k < w.points_into@.len() && (#[trigger] w.points_into@[k]).0 as int == vi && w.points_into@[k].1 as int == x;
                    assert(crate::flows::spec_has(w.points_into@, vi, x));
                    assert(crate::flows::spec_row_has(ps@, x));
                    let i = choose|i: int| 0 <= i < ps@.len() && ps@[i] as int == x;
                    assert(ps@[i] as int == x);
                }
            }
            assert forall|i: int| 0 <= i < ps@.len() implies #[trigger] ps@[i] < w.places@.len() by {
                assert(paths@[vi]@[i] < np);
            }
            assert(spec_in(used@, n as int));
            assert(spec_in(kl@, n as int));
            assert(spec_in(wrow@, n as int));
        }
        let mine = var_hits(
            s,
            r,
            ss,
            pl,
            rk,
            used,
            kl,
            ps,
            wrow,
            v,
            &mut c,
            &mut sp,
            &mut t,
            &mut cache,
            &mut calls,
            region,
        );
        let ghost before = hits@;
        let mut k: usize = 0;
        while k < mine.len()
            invariant
                k <= mine@.len(),
                hits@.len() == before.len() + k,
                forall|i: int| 0 <= i < before.len() ==> hits@[i] == before[i],
                forall|i: int| 0 <= i < k ==> hits@[before.len() + i] == mine@[i],
            decreases mine@.len() - k,
        {
            hits.push(mine[k]);
            k += 1;
        }
        proof {
            assert forall|v2: usize, q: int| #![trigger spec_hit(hits@, v2 as int, q)]
                spec_hit(hits@, v2 as int, q) == (v2 < v + 1 && crate::copies::spec_rows_error(*r, w, v2, q)) by {
                if spec_hit(hits@, v2 as int, q) {
                    let i = choose|i: int| 0 <= i < hits@.len() && (#[trigger] hits@[i]).var as int == v2 as int && hits@[i].node as int == q;
                    if i < before.len() {
                        assert(hits@[i] == before[i]);
                        assert(spec_hit(before, v2 as int, q));
                    } else {
                        let k2 = i - before.len();
                        assert(hits@[i] == mine@[k2]);
                        assert(mine@[k2].var == v);
                        assert(spec_hit(mine@, v as int, q));
                    }
                }
                if v2 < v && crate::copies::spec_rows_error(*r, w, v2, q) {
                    assert(spec_hit(before, v2 as int, q));
                    let i = choose|i: int| 0 <= i < before.len() && (#[trigger] before[i]).var as int == v2 as int && before[i].node as int == q;
                    assert(hits@[i] == before[i]);
                }
                if v2 == v && crate::copies::spec_rows_error(*r, w, v2, q) {
                    assert(spec_hit(mine@, v as int, q));
                    let i = choose|i: int| 0 <= i < mine@.len() && (#[trigger] mine@[i]).var as int == v as int && mine@[i].node as int == q;
                    assert(hits@[before.len() + i] == mine@[i]);
                }
            }
        }
        v += 1;
    }
    proof {
        assert forall|v2: usize, q: int|
            #![trigger spec_hit(hits@, v2 as int, q)]
            #![trigger crate::copies::spec_rows_error(*r, w, v2, q)]
            spec_hit(hits@, v2 as int, q) == crate::copies::spec_rows_error(*r, w, v2, q) by {
            if v2 >= nv && crate::copies::spec_rows_error(*r, w, v2, q) {
                let i = choose|i: int| 0 <= i < r.uses@.len() && (#[trigger] r.uses@[i]).0 as int == v2 as int && r.uses@[i].1 as int == q;
                assert(r.uses@[i].0 < nv);
            }
        }
    }
    Some(WSearch { hits, searches: t.searches, region: t.region, shared: t.shared, gens: t.gens, calls })
}

} // verus!
