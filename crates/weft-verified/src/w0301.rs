//! The gen sets of W0301: the relation `invalidated_at` of `spec/weft.dl`.
//!
//! The checker finds a use of an invalidated reference (W0301) with a
//! dataflow search for each reference `R`. The gen nodes of the search are
//! the nodes `P` with `invalidated_at(R, P)`. This module computes them.
//!
//! The input is a mirror of the facts of one function ([`WFacts`]): the places
//! (a root and steps, the parent, the flags `wildcard` and `one_place`) and
//! the input relations that `invalidated_at` reads. The spec functions of
//! this module copy the Datalog rules: one spec function for each derived
//! relation (`s_alias`, `s_prefix`, `s_overlaps`, `s_frees_at`, ...), and one
//! for each rule of `invalidated_at` (`s_rule1` to `s_rule9`). The recursive
//! relations are recursive spec functions on the parent of a place. On well
//! formed facts (`s_wf`) the parent has a lower index, so each recursion
//! ends, and the recursive function is the least fixpoint of the rules.
//!
//! [`W0301::new`] checks that the facts are well formed and builds the
//! indexes: the outermost wildcard base and the one-place wildcard place of
//! each place, and the mutations, lends and frees of each node. The methods
//! answer the questions of the checker, with exact postconditions:
//!
//! - [`W0301::overlaps`] is `overlaps(P, Q)`;
//! - [`W0301::witnesses`] gives each node that can invalidate a reference
//!   into a list of places, and for each node whether a mutation does it
//!   and whether a lend or a free does it;
//! - [`counts`] says if a witness is a gen node for a reference with
//!   or without `writes_via(P, R)`.
//!
//! The theorem `thm_gen_set` gives: the gen nodes are exactly the nodes
//! with `invalidated_at(R, P)` of the spec.
//!
//! `proofs/link` includes this file (`proofs/link/src/w0301_link.rs`). On the
//! facts of a B1 CFG, it proves that `invalidated_at` here is the
//! `invalidated_at` of the L2 link. `proofs/verify-all.sh` runs the link.

// The Verus code passes `&Vec` and `&mut Vec` rows (the specs use their
// views), compares lengths in the form that the specs use, and ends some
// functions or branches with a proof block.
#![allow(
    clippy::ptr_arg,
    clippy::len_zero,
    clippy::semicolon_if_nothing_returned,
    clippy::manual_map,
    clippy::branches_sharing_code,
    clippy::implicit_saturating_add
)]

#[allow(clippy::wildcard_imports)]
use crate::places::*;

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The mirror of the facts
// ---------------------------------------------------------------------------

/// One place: `place(P)`, with its root, its parent and its steps.
#[derive(Debug)]
pub struct WPlace {
    /// The root.
    pub root: usize,
    /// The place without its last step (`parent(P, Q)`). `None` for a root place.
    pub parent: Option<usize>,
    /// All steps from the root. The last step gives `unstable(P)` and `step_alias`.
    pub steps: Vec<Step>,
    /// `wildcard(P)`.
    pub wildcard: bool,
    /// `one_place(P)`.
    pub one_place: bool,
}

/// The facts of one function that `invalidated_at` reads. Places, nodes,
/// variables, roots and capabilities are indices.
#[derive(Debug)]
pub struct WFacts {
    /// The places.
    pub places: Vec<WPlace>,
    /// The count of nodes.
    pub nodes: usize,
    /// The count of variables.
    pub vars: usize,
    /// The count of roots.
    pub roots: usize,
    /// The count of capabilities.
    pub caps: usize,
    /// `points_into(R, Path)`.
    pub points_into: Vec<(usize, usize)>,
    /// `mutates_at(P, M)`, the input facts.
    pub mutates_at: Vec<(usize, usize)>,
    /// `performs_at(P, Cap)`.
    pub performs_at: Vec<(usize, usize)>,
    /// `footprint(Cap, M)`.
    pub footprint: Vec<(usize, usize)>,
    /// `lends_mut(P, M)`.
    pub lends_mut: Vec<(usize, usize)>,
    /// `writes_via(P, R)`.
    pub writes_via: Vec<(usize, usize)>,
    /// `owner(Rt, V)`.
    pub owner: Vec<(usize, usize)>,
    /// `moved_at(V, P)`.
    pub moved_at: Vec<(usize, usize)>,
    /// `scope_end(V, P)`.
    pub scope_end: Vec<(usize, usize)>,
    /// `unwound_at(V, P)`.
    pub unwound_at: Vec<(usize, usize)>,
    /// `releases_at(P, M)`.
    pub releases_at: Vec<(usize, usize)>,
    /// `moved_part(M, P)`.
    pub moved_part: Vec<(usize, usize)>,
}

// ---------------------------------------------------------------------------
// The input relations
// ---------------------------------------------------------------------------

/// The pair `(a, b)` is in the relation `r`.
pub open spec fn rel(r: Seq<(usize, usize)>, a: int, b: int) -> bool {
    exists|k: int| 0 <= k < r.len() && (#[trigger] r[k]).0 as int == a && r[k].1 as int == b
}

/// `place(P)`.
pub open spec fn is_place(w: WFacts, p: int) -> bool {
    0 <= p < w.places@.len()
}

/// The steps of place `p`.
pub open spec fn st(w: WFacts, p: int) -> Seq<Step> {
    w.places@[p].steps@
}

/// The root of place `p`.
pub open spec fn rt(w: WFacts, p: int) -> int {
    w.places@[p].root as int
}

/// Place `p` has a parent.
pub open spec fn has_par(w: WFacts, p: int) -> bool {
    is_place(w, p) && w.places@[p].parent is Some
}

/// The parent of place `p`, if `has_par(w, p)`.
pub open spec fn par(w: WFacts, p: int) -> int {
    w.places@[p].parent->0 as int
}

/// `parent(P, Q)`.
pub open spec fn s_parent(w: WFacts, p: int, q: int) -> bool {
    has_par(w, p) && par(w, p) == q
}

/// `unstable(P)`: the last step of `P` is unstable.
pub open spec fn s_unstable(w: WFacts, p: int) -> bool {
    is_place(w, p) && st(w, p).len() > 0 && st(w, p).last().unstable
}

/// `wildcard(P)`.
pub open spec fn s_wildcard(w: WFacts, p: int) -> bool {
    is_place(w, p) && w.places@[p].wildcard
}

/// `one_place(P)`.
pub open spec fn s_one_place(w: WFacts, p: int) -> bool {
    is_place(w, p) && w.places@[p].one_place
}

/// `step_alias(P, Q)`, as the bridge gives it: two places of one root and
/// one depth whose last steps alias.
pub open spec fn s_step_alias(w: WFacts, p: int, q: int) -> bool {
    &&& is_place(w, p)
    &&& is_place(w, q)
    &&& rt(w, p) == rt(w, q)
    &&& st(w, p).len() == st(w, q).len()
    &&& st(w, p).len() > 0
    &&& spec_step_alias(st(w, p).last(), st(w, q).last())
}

/// `points_into(R, Path)`.
pub open spec fn s_points_into(w: WFacts, r: int, path: int) -> bool {
    rel(w.points_into@, r, path)
}

/// `mutates_at(P, M)` with the rule of the effects:
/// `mutates_at(P, M) :- performs_at(P, Cap), footprint(Cap, M).`
pub open spec fn s_mutates_at(w: WFacts, p: int, m: int) -> bool {
    rel(w.mutates_at@, p, m) || exists|c: int|
        #[trigger] rel(w.performs_at@, p, c) && rel(w.footprint@, c, m)
}

/// `lends_mut(P, M)`.
pub open spec fn s_lends_mut(w: WFacts, p: int, m: int) -> bool {
    rel(w.lends_mut@, p, m)
}

/// `writes_via(P, R)`.
pub open spec fn s_writes_via(w: WFacts, p: int, r: int) -> bool {
    rel(w.writes_via@, p, r)
}

/// `moved_part(M, P)`.
pub open spec fn s_moved_part(w: WFacts, m: int, p: int) -> bool {
    rel(w.moved_part@, m, p)
}

/// `owner(Rt, V)`.
pub open spec fn s_owner(w: WFacts, root: int, v: int) -> bool {
    rel(w.owner@, root, v)
}

// ---------------------------------------------------------------------------
// The place relations of `spec/weft.dl`
// ---------------------------------------------------------------------------

/// `alias(P, P) :- place(P).`
/// `alias(P, Q) :- parent(P, P1), parent(Q, Q1), alias(P1, Q1), step_alias(P, Q).`
pub open spec fn s_alias(w: WFacts, p: int, q: int) -> bool
    decreases p,
{
    ||| is_place(w, p) && p == q
    ||| has_par(w, p) && has_par(w, q) && 0 <= par(w, p) < p && s_alias(w, par(w, p), par(w, q))
        && s_step_alias(w, p, q)
}

/// `prefix(M, P) :- alias(M, P).`
/// `prefix(M, P) :- parent(P, Q), prefix(M, Q).`
pub open spec fn s_prefix(w: WFacts, m: int, p: int) -> bool
    decreases p,
{
    ||| s_alias(w, m, p)
    ||| has_par(w, p) && 0 <= par(w, p) < p && s_prefix(w, m, par(w, p))
}

/// `strict_prefix(M, P) :- parent(P, Q), prefix(M, Q).`
pub open spec fn s_strict_prefix(w: WFacts, m: int, p: int) -> bool {
    has_par(w, p) && s_prefix(w, m, par(w, p))
}

/// `crosses_unstable(M, P) :- parent(P, Q), prefix(M, Q), unstable(P).`
/// `crosses_unstable(M, P) :- parent(P, Q), crosses_unstable(M, Q).`
pub open spec fn s_crosses_unstable(w: WFacts, m: int, p: int) -> bool
    decreases p,
{
    ||| has_par(w, p) && s_prefix(w, m, par(w, p)) && s_unstable(w, p)
    ||| has_par(w, p) && 0 <= par(w, p) < p && s_crosses_unstable(w, m, par(w, p))
}

/// `in_one(W, W) :- one_place(W), wildcard(W).`
/// `in_one(P, W) :- parent(P, Q), in_one(Q, W).`
pub open spec fn s_in_one(w: WFacts, p: int, x: int) -> bool
    decreases p,
{
    ||| p == x && s_one_place(w, x) && s_wildcard(w, x)
    ||| has_par(w, p) && 0 <= par(w, p) < p && s_in_one(w, par(w, p), x)
}

/// `same_one(M, P) :- in_one(M, W), in_one(P, W).`
pub open spec fn s_same_one(w: WFacts, m: int, p: int) -> bool {
    exists|x: int| #[trigger] s_in_one(w, m, x) && s_in_one(w, p, x)
}

/// `wild_at(P, B) :- wildcard(P), parent(P, B).`
/// `wild_at(P, B) :- parent(P, Q), wild_at(Q, B).`
pub open spec fn s_wild_at(w: WFacts, p: int, b: int) -> bool
    decreases p,
{
    ||| s_wildcard(w, p) && s_parent(w, p, b)
    ||| has_par(w, p) && 0 <= par(w, p) < p && s_wild_at(w, par(w, p), b)
}

/// `overlaps(P, Q) :- prefix(P, Q).`
/// `overlaps(P, Q) :- prefix(Q, P).`
/// `overlaps(P, Q) :- wild_at(P, B), overlaps(B, Q), !same_one(P, Q).`
/// `overlaps(P, Q) :- wild_at(Q, B), overlaps(P, B), !same_one(P, Q).`
///
/// The bound `B < P` (or `B < Q`) makes the recursion end. On well formed
/// facts each `B` of `wild_at(P, B)` is below `P` (`lemma_wild_range`).
pub open spec fn s_overlaps(w: WFacts, p: int, q: int) -> bool
    decreases p + q,
    when 0 <= p && 0 <= q
{
    ||| s_prefix(w, p, q)
    ||| s_prefix(w, q, p)
    ||| exists|b: int|
        0 <= b < p && #[trigger] s_wild_at(w, p, b) && s_overlaps(w, b, q) && !s_same_one(w, p, q)
    ||| exists|b: int|
        0 <= b < q && #[trigger] s_wild_at(w, q, b) && s_overlaps(w, p, b) && !s_same_one(w, p, q)
}

// ---------------------------------------------------------------------------
// The frees and `invalidated_at` of `spec/weft.dl`
// ---------------------------------------------------------------------------

/// `part_moved_at(V, P) :- moved_part(M, P), owner(Rt, V), prefix(Rt, M).`
pub open spec fn s_part_moved_at(w: WFacts, v: int, p: int) -> bool {
    exists|m: int, root: int|
        #[trigger] s_moved_part(w, m, p) && #[trigger] s_owner(w, root, v) && s_prefix(w, root, m)
}

/// `frees_at(P, M) :- moved_part(M, P).`
/// `frees_at(P, Rt) :- owner(Rt, V), moved_at(V, P), !part_moved_at(V, P).`
/// `frees_at(P, Rt) :- owner(Rt, V), scope_end(V, P).`
/// `frees_at(P, Rt) :- owner(Rt, V), unwound_at(V, P).`
/// `frees_at(P, M) :- releases_at(P, M).`
pub open spec fn s_frees_at(w: WFacts, p: int, m: int) -> bool {
    ||| s_moved_part(w, m, p)
    ||| exists|v: int|
        #[trigger] s_owner(w, m, v) && rel(w.moved_at@, v, p) && !s_part_moved_at(w, v, p)
    ||| exists|v: int| #[trigger] s_owner(w, m, v) && rel(w.scope_end@, v, p)
    ||| exists|v: int| #[trigger] s_owner(w, m, v) && rel(w.unwound_at@, v, p)
    ||| rel(w.releases_at@, p, m)
}

/// `invalidated_at(R, P) :- points_into(R, Path), mutates_at(P, M),
///     strict_prefix(M, Path), crosses_unstable(M, Path), !writes_via(P, R).`
pub open spec fn s_rule1(w: WFacts, r: int, p: int, path: int) -> bool {
    s_points_into(w, r, path) && exists|m: int|
        #[trigger] s_mutates_at(w, p, m) && s_strict_prefix(w, m, path) && s_crosses_unstable(
            w,
            m,
            path,
        ) && !s_writes_via(w, p, r)
}

/// `invalidated_at(R, P) :- points_into(R, Path), frees_at(P, M), prefix(M, Path).`
pub open spec fn s_rule2(w: WFacts, r: int, p: int, path: int) -> bool {
    s_points_into(w, r, path) && exists|m: int| #[trigger] s_frees_at(w, p, m) && s_prefix(w, m, path)
}

/// `invalidated_at(R, P) :- points_into(R, Path), frees_at(P, M), moved_part(M, P), overlaps(M, Path).`
pub open spec fn s_rule3(w: WFacts, r: int, p: int, path: int) -> bool {
    s_points_into(w, r, path) && exists|m: int|
        #[trigger] s_frees_at(w, p, m) && s_moved_part(w, m, p) && s_overlaps(w, m, path)
}

/// `invalidated_at(R, P) :- points_into(R, Path), wild_at(Path, B), mutates_at(P, M), overlaps(M, B),
///     !same_one(M, Path), !writes_via(P, R).`
pub open spec fn s_rule4(w: WFacts, r: int, p: int, path: int) -> bool {
    s_points_into(w, r, path) && exists|b: int, m: int|
        #[trigger] s_wild_at(w, path, b) && #[trigger] s_mutates_at(w, p, m) && s_overlaps(w, m, b)
            && !s_same_one(w, m, path) && !s_writes_via(w, p, r)
}

/// `invalidated_at(R, P) :- points_into(R, Path), wild_at(Path, B), frees_at(P, M), overlaps(M, B),
///     !same_one(M, Path).`
pub open spec fn s_rule5(w: WFacts, r: int, p: int, path: int) -> bool {
    s_points_into(w, r, path) && exists|b: int, m: int|
        #[trigger] s_wild_at(w, path, b) && #[trigger] s_frees_at(w, p, m) && s_overlaps(w, m, b)
            && !s_same_one(w, m, path)
}

/// `invalidated_at(R, P) :- points_into(R, Path), mutates_at(P, M), wild_at(M, B), strict_prefix(B, Path),
///     !same_one(M, Path), !writes_via(P, R).`
pub open spec fn s_rule6(w: WFacts, r: int, p: int, path: int) -> bool {
    s_points_into(w, r, path) && exists|m: int, b: int|
        #[trigger] s_mutates_at(w, p, m) && #[trigger] s_wild_at(w, m, b) && s_strict_prefix(w, b, path)
            && !s_same_one(w, m, path) && !s_writes_via(w, p, r)
}

/// `invalidated_at(R, P) :- points_into(R, Path), lends_mut(P, M),
///     strict_prefix(M, Path), crosses_unstable(M, Path).`
pub open spec fn s_rule7(w: WFacts, r: int, p: int, path: int) -> bool {
    s_points_into(w, r, path) && exists|m: int|
        #[trigger] s_lends_mut(w, p, m) && s_strict_prefix(w, m, path) && s_crosses_unstable(w, m, path)
}

/// `invalidated_at(R, P) :- points_into(R, Path), wild_at(Path, B), lends_mut(P, M), overlaps(M, B),
///     !same_one(M, Path).`
pub open spec fn s_rule8(w: WFacts, r: int, p: int, path: int) -> bool {
    s_points_into(w, r, path) && exists|b: int, m: int|
        #[trigger] s_wild_at(w, path, b) && #[trigger] s_lends_mut(w, p, m) && s_overlaps(w, m, b)
            && !s_same_one(w, m, path)
}

/// `invalidated_at(R, P) :- points_into(R, Path), lends_mut(P, M), wild_at(M, B), strict_prefix(B, Path),
///     !same_one(M, Path).`
pub open spec fn s_rule9(w: WFacts, r: int, p: int, path: int) -> bool {
    s_points_into(w, r, path) && exists|m: int, b: int|
        #[trigger] s_lends_mut(w, p, m) && #[trigger] s_wild_at(w, m, b) && s_strict_prefix(w, b, path)
            && !s_same_one(w, m, path)
}

/// `invalidated_at(R, P)`: the union of the nine rules of `spec/weft.dl`.
pub open spec fn s_invalidated_at(w: WFacts, r: int, p: int) -> bool {
    exists|path: int|
        #![trigger s_points_into(w, r, path)]
        s_rule1(w, r, p, path) || s_rule2(w, r, p, path) || s_rule3(w, r, p, path) || s_rule4(
            w,
            r,
            p,
            path,
        ) || s_rule5(w, r, p, path) || s_rule6(w, r, p, path) || s_rule7(w, r, p, path) || s_rule8(
            w,
            r,
            p,
            path,
        ) || s_rule9(w, r, p, path)
}

// ---------------------------------------------------------------------------
// Well formed facts
// ---------------------------------------------------------------------------

/// Place `p` is well formed: its parent has a lower index and the same root,
/// and the parent has the steps of `p` without the last one. A root place
/// has no steps. A wildcard place has a parent.
pub open spec fn s_place_wf(w: WFacts, p: int) -> bool {
    &&& 0 <= rt(w, p) < w.roots
    &&& w.places@[p].wildcard ==> has_par(w, p)
    &&& match w.places@[p].parent {
        None => st(w, p).len() == 0,
        Some(q) => {
            &&& (q as int) < p
            &&& rt(w, q as int) == rt(w, p)
            &&& st(w, p).len() == st(w, q as int).len() + 1
            &&& st(w, p).drop_last() == st(w, q as int)
        },
    }
}

/// Each pair of `r` has a first index below `a` and a second index below `b`.
pub open spec fn rel_in(r: Seq<(usize, usize)>, a: int, b: int) -> bool {
    forall|k: int| 0 <= k < r.len() ==> (#[trigger] r[k]).0 < a && r[k].1 < b
}

/// The facts are well formed.
pub open spec fn s_wf(w: WFacts) -> bool {
    let np = w.places@.len() as int;
    &&& np <= usize::MAX
    &&& forall|p: int| 0 <= p < np ==> #[trigger] s_place_wf(w, p)
    &&& forall|p: int, q: int|
        0 <= p < np && 0 <= q < np && !has_par(w, p) && !has_par(w, q) && rt(w, p) == rt(w, q) ==> p
            == q
    &&& rel_in(w.points_into@, w.vars as int, np)
    &&& rel_in(w.mutates_at@, w.nodes as int, np)
    &&& rel_in(w.performs_at@, w.nodes as int, w.caps as int)
    &&& rel_in(w.footprint@, w.caps as int, np)
    &&& rel_in(w.lends_mut@, w.nodes as int, np)
    &&& rel_in(w.writes_via@, w.nodes as int, w.vars as int)
    &&& rel_in(w.owner@, np, w.vars as int)
    &&& rel_in(w.moved_at@, w.vars as int, w.nodes as int)
    &&& rel_in(w.scope_end@, w.vars as int, w.nodes as int)
    &&& rel_in(w.unwound_at@, w.vars as int, w.nodes as int)
    &&& rel_in(w.releases_at@, w.nodes as int, np)
    &&& rel_in(w.moved_part@, np, w.nodes as int)
}

// ---------------------------------------------------------------------------
// The relations on steps
// ---------------------------------------------------------------------------

/// Each step aliases itself.
pub proof fn lemma_step_alias_refl(a: Step)
    ensures
        spec_step_alias(a, a),
{
}

/// A sequence of steps can be a prefix of itself.
pub proof fn lemma_may_prefix_refl(s: Seq<Step>)
    ensures
        spec_may_prefix(s, s),
{
    assert forall|i: int|
        #![trigger s[i]]
        0 <= i < s.len() implies spec_step_alias(s[i], s[i]) by {
        lemma_step_alias_refl(s[i]);
    }
}

/// The parent of a well formed place.
pub proof fn lemma_par(w: WFacts, p: int)
    requires
        s_wf(w),
        has_par(w, p),
    ensures
        0 <= par(w, p) < p,
        is_place(w, par(w, p)),
        rt(w, par(w, p)) == rt(w, p),
        st(w, p).len() == st(w, par(w, p)).len() + 1,
        st(w, p).drop_last() == st(w, par(w, p)),
        forall|i: int| 0 <= i < st(w, par(w, p)).len() ==> #[trigger] st(w, par(w, p))[i] == st(w, p)[i],
{
    assert(s_place_wf(w, p));
    let q = par(w, p);
    assert forall|i: int| 0 <= i < st(w, q).len() implies #[trigger] st(w, q)[i] == st(w, p)[i] by {
        assert(st(w, p).drop_last()[i] == st(w, p)[i]);
    }
}

/// A place with no steps has no parent, and a place with steps has one.
pub proof fn lemma_depth(w: WFacts, p: int)
    requires
        s_wf(w),
        is_place(w, p),
    ensures
        has_par(w, p) == (st(w, p).len() > 0),
{
    assert(s_place_wf(w, p));
}

/// `alias(P, Q)`: the same root, the same depth, and each pair of steps aliases.
pub proof fn lemma_alias(w: WFacts, p: int, q: int)
    requires
        s_wf(w),
        is_place(w, p),
        is_place(w, q),
    ensures
        s_alias(w, p, q) == (rt(w, p) == rt(w, q) && st(w, p).len() == st(w, q).len()
            && spec_may_prefix(st(w, p), st(w, q))),
    decreases p,
{
    let sp = st(w, p);
    let sq = st(w, q);
    lemma_depth(w, p);
    lemma_depth(w, q);
    if p == q {
        lemma_may_prefix_refl(sp);
    }
    if has_par(w, p) && has_par(w, q) {
        lemma_par(w, p);
        lemma_par(w, q);
        let p1 = par(w, p);
        let q1 = par(w, q);
        lemma_alias(w, p1, q1);
        let rhs = rt(w, p) == rt(w, q) && sp.len() == sq.len() && spec_may_prefix(sp, sq);
        if rhs {
            assert(spec_may_prefix(st(w, p1), st(w, q1))) by {
                assert forall|i: int|
                    #![trigger st(w, p1)[i]]
                    #![trigger st(w, q1)[i]]
                    0 <= i < st(w, p1).len() implies spec_step_alias(st(w, p1)[i], st(w, q1)[i]) by {
                    assert(spec_step_alias(sp[i], sq[i]));
                }
            }
            assert(spec_step_alias(sp[sp.len() - 1], sq[sq.len() - 1]));
        }
        if s_alias(w, p1, q1) && s_step_alias(w, p, q) {
            assert forall|i: int|
                #![trigger sp[i]]
                #![trigger sq[i]]
                0 <= i < sp.len() implies spec_step_alias(sp[i], sq[i]) by {
                if i < sp.len() - 1 {
                    assert(spec_step_alias(st(w, p1)[i], st(w, q1)[i]));
                }
            }
        }
    } else if p != q {
        // One of them is a root place.
        if rt(w, p) == rt(w, q) && sp.len() == sq.len() {
            assert(!has_par(w, p) && !has_par(w, q));
            assert(p == q);
        }
    }
}

/// `prefix(M, P)`: the same root, and `M` can be a prefix of `P` (rule 3).
pub proof fn lemma_prefix(w: WFacts, m: int, p: int)
    requires
        s_wf(w),
        is_place(w, m),
        is_place(w, p),
    ensures
        s_prefix(w, m, p) == (rt(w, m) == rt(w, p) && spec_may_prefix(st(w, m), st(w, p))),
    decreases p,
{
    let sm = st(w, m);
    let sp = st(w, p);
    lemma_alias(w, m, p);
    lemma_depth(w, p);
    if has_par(w, p) {
        lemma_par(w, p);
        let q = par(w, p);
        let sq = st(w, q);
        lemma_prefix(w, m, q);
        if s_prefix(w, m, q) {
            assert forall|i: int|
                #![trigger sm[i]]
                #![trigger sp[i]]
                0 <= i < sm.len() implies spec_step_alias(sm[i], sp[i]) by {
                assert(spec_step_alias(sm[i], sq[i]));
            }
        }
        if rt(w, m) == rt(w, p) && spec_may_prefix(sm, sp) && sm.len() < sp.len() {
            assert forall|i: int|
                #![trigger sm[i]]
                #![trigger sq[i]]
                0 <= i < sm.len() implies spec_step_alias(sm[i], sq[i]) by {
                assert(spec_step_alias(sm[i], sp[i]));
            }
        }
    }
}

/// `strict_prefix(M, P)`: `prefix` with fewer steps.
pub proof fn lemma_strict_prefix(w: WFacts, m: int, p: int)
    requires
        s_wf(w),
        is_place(w, m),
        is_place(w, p),
    ensures
        s_strict_prefix(w, m, p) == (rt(w, m) == rt(w, p) && st(w, m).len() < st(w, p).len()
            && spec_may_prefix(st(w, m), st(w, p))),
{
    let sm = st(w, m);
    let sp = st(w, p);
    lemma_depth(w, p);
    if has_par(w, p) {
        lemma_par(w, p);
        let q = par(w, p);
        let sq = st(w, q);
        lemma_prefix(w, m, q);
        if s_prefix(w, m, q) {
            assert forall|i: int|
                #![trigger sm[i]]
                #![trigger sp[i]]
                0 <= i < sm.len() implies spec_step_alias(sm[i], sp[i]) by {
                assert(spec_step_alias(sm[i], sq[i]));
            }
        }
        if rt(w, m) == rt(w, p) && spec_may_prefix(sm, sp) && sm.len() < sp.len() {
            assert forall|i: int|
                #![trigger sm[i]]
                #![trigger sq[i]]
                0 <= i < sm.len() implies spec_step_alias(sm[i], sq[i]) by {
                assert(spec_step_alias(sm[i], sp[i]));
            }
        }
    }
}

/// `crosses_unstable(M, P)`: `M` is a strict prefix of `P`, and `P` has an
/// unstable step after the length of `M`.
pub proof fn lemma_crosses(w: WFacts, m: int, p: int)
    requires
        s_wf(w),
        is_place(w, m),
        is_place(w, p),
    ensures
        s_crosses_unstable(w, m, p) == (rt(w, m) == rt(w, p) && st(w, m).len() < st(w, p).len()
            && spec_may_prefix(st(w, m), st(w, p)) && spec_crosses_unstable(
            st(w, m).len() as int,
            st(w, p),
        )),
    decreases p,
{
    let sm = st(w, m);
    let sp = st(w, p);
    lemma_depth(w, p);
    lemma_strict_prefix(w, m, p);
    if has_par(w, p) {
        lemma_par(w, p);
        let q = par(w, p);
        let sq = st(w, q);
        lemma_crosses(w, m, q);
        lemma_strict_prefix(w, m, q);
        lemma_prefix(w, m, q);
        let rhs = rt(w, m) == rt(w, p) && sm.len() < sp.len() && spec_may_prefix(sm, sp)
            && spec_crosses_unstable(sm.len() as int, sp);
        if s_crosses_unstable(w, m, q) {
            let i = choose|i: int| sm.len() <= i < sq.len() && #[trigger] sq[i].unstable;
            assert(sp[i].unstable);
        }
        if s_prefix(w, m, q) && s_unstable(w, p) {
            assert(sp[sp.len() - 1].unstable);
        }
        if rhs {
            let i = choose|i: int| sm.len() <= i < sp.len() && #[trigger] sp[i].unstable;
            if i == sp.len() - 1 {
                assert(s_unstable(w, p));
            } else {
                assert(sq[i].unstable);
                assert(spec_crosses_unstable(sm.len() as int, sq));
            }
        }
    }
}

/// Rule 3 on places: `strict_prefix(M, P)` and `crosses_unstable(M, P)` hold
/// exactly when the roots are equal and `spec_invalidates` holds.
pub proof fn lemma_rule3(w: WFacts, m: int, p: int)
    requires
        s_wf(w),
        is_place(w, m),
        is_place(w, p),
    ensures
        (s_strict_prefix(w, m, p) && s_crosses_unstable(w, m, p)) == (rt(w, m) == rt(w, p)
            && spec_invalidates(st(w, m), st(w, p))),
{
    lemma_strict_prefix(w, m, p);
    lemma_crosses(w, m, p);
}

// ---------------------------------------------------------------------------
// The outermost wildcard base and the one-place wildcard place
// ---------------------------------------------------------------------------

/// The outermost `B` of `wild_at(P, B)`: the parent of the first wildcard
/// place on the path from the root to `p`. `W0301::new` computes it.
pub open spec fn s_outer(w: WFacts, p: int) -> Option<usize>
    decreases p,
{
    if has_par(w, p) && 0 <= par(w, p) < p {
        match s_outer(w, par(w, p)) {
            Some(o) => Some(o),
            None => if s_wildcard(w, p) {
                Some(par(w, p) as usize)
            } else {
                None
            },
        }
    } else {
        None
    }
}

/// The outermost wildcard base of `p`, or `p` if it has none.
pub open spec fn s_base(w: WFacts, p: int) -> int {
    match s_outer(w, p) {
        Some(o) => o as int,
        None => p,
    }
}

/// The outermost one-place wildcard place `W` of `in_one(P, W)`. `W0301::new`
/// computes it.
pub open spec fn s_one(w: WFacts, p: int) -> Option<usize>
    decreases p,
{
    let own: Option<usize> = if s_one_place(w, p) && s_wildcard(w, p) {
        Some(p as usize)
    } else {
        None
    };
    if has_par(w, p) && 0 <= par(w, p) < p {
        match s_one(w, par(w, p)) {
            Some(o) => Some(o),
            None => own,
        }
    } else {
        own
    }
}

/// Two places overlap with no wildcard rule: one can be a prefix of the other.
pub open spec fn s_ovl0(w: WFacts, a: int, b: int) -> bool {
    s_prefix(w, a, b) || s_prefix(w, b, a)
}

/// `s_ovl0` on steps.
pub proof fn lemma_ovl0(w: WFacts, a: int, b: int)
    requires
        s_wf(w),
        is_place(w, a),
        is_place(w, b),
    ensures
        s_ovl0(w, a, b) == (rt(w, a) == rt(w, b) && spec_overlaps(st(w, a), st(w, b))),
{
    lemma_prefix(w, a, b);
    lemma_prefix(w, b, a);
}

/// The outermost base is an ancestor: a place with a lower index, the same
/// root, and a prefix of the steps. It has no wildcard base itself.
pub proof fn lemma_outer(w: WFacts, p: int)
    requires
        s_wf(w),
        is_place(w, p),
    ensures
        s_outer(w, p) is Some ==> {
            let o = s_outer(w, p)->0 as int;
            &&& 0 <= o < p
            &&& rt(w, o) == rt(w, p)
            &&& st(w, o).len() < st(w, p).len()
            &&& forall|i: int| 0 <= i < st(w, o).len() ==> #[trigger] st(w, o)[i] == st(w, p)[i]
            &&& s_outer(w, o) is None
            &&& s_wild_at(w, p, o)
        },
    decreases p,
{
    if has_par(w, p) {
        lemma_par(w, p);
        let q = par(w, p);
        lemma_outer(w, q);
    }
}

/// `wild_at(P, B)` gives the outermost base of `P`: it is the base of `B`.
/// `B` is an ancestor of `P`.
pub proof fn lemma_wild(w: WFacts, p: int, b: int)
    requires
        s_wf(w),
        is_place(w, p),
        s_wild_at(w, p, b),
    ensures
        s_outer(w, p) == Some(s_base(w, b) as usize),
        0 <= b < p,
        rt(w, b) == rt(w, p),
        st(w, b).len() < st(w, p).len(),
        forall|i: int| 0 <= i < st(w, b).len() ==> #[trigger] st(w, b)[i] == st(w, p)[i],
    decreases p,
{
    lemma_par(w, p);
    let q = par(w, p);
    if s_wildcard(w, p) && s_parent(w, p, b) {
        lemma_outer(w, b);
    } else {
        lemma_wild(w, q, b);
    }
}

/// `in_one(P, W)` gives the outermost one-place wildcard place of `P`: it is
/// the one of `W`.
pub proof fn lemma_in_one(w: WFacts, p: int, x: int)
    requires
        s_wf(w),
        is_place(w, p),
        s_in_one(w, p, x),
    ensures
        s_one(w, p) is Some,
        s_one(w, p) == s_one(w, x),
    decreases p,
{
    if p == x && s_one_place(w, x) && s_wildcard(w, x) {
    } else {
        lemma_par(w, p);
        lemma_in_one(w, par(w, p), x);
    }
}

/// The outermost one-place wildcard place `W` of `P` gives `in_one(P, W)`.
pub proof fn lemma_one_in(w: WFacts, p: int)
    requires
        s_wf(w),
        is_place(w, p),
        s_one(w, p) is Some,
    ensures
        s_in_one(w, p, s_one(w, p)->0 as int),
        s_outer(w, p) is Some,
    decreases p,
{
    if has_par(w, p) {
        lemma_par(w, p);
        let q = par(w, p);
        if s_one(w, q) is Some {
            lemma_one_in(w, q);
        }
    } else {
        assert(s_place_wf(w, p));
    }
}

/// `same_one(M, P)`: the two places have the same outermost one-place wildcard place.
pub proof fn lemma_same_one(w: WFacts, m: int, p: int)
    requires
        s_wf(w),
        is_place(w, m),
        is_place(w, p),
    ensures
        s_same_one(w, m, p) == (s_one(w, m) is Some && s_one(w, m) == s_one(w, p)),
{
    if s_same_one(w, m, p) {
        let x = choose|x: int| #[trigger] s_in_one(w, m, x) && s_in_one(w, p, x);
        lemma_in_one(w, m, x);
        lemma_in_one(w, p, x);
    }
    if s_one(w, m) is Some && s_one(w, m) == s_one(w, p) {
        lemma_one_in(w, m);
        lemma_one_in(w, p);
        let x = s_one(w, m)->0 as int;
        assert(s_in_one(w, m, x) && s_in_one(w, p, x));
    }
}

/// A place in a one-place wildcard place `W` stays in `W` below a wildcard base.
pub proof fn lemma_in_one_down(w: WFacts, p: int, b: int, x: int)
    requires
        s_wf(w),
        is_place(w, p),
        s_wild_at(w, p, b),
        s_in_one(w, b, x),
    ensures
        s_in_one(w, p, x),
    decreases p,
{
    lemma_par(w, p);
    let q = par(w, p);
    if s_wildcard(w, p) && s_parent(w, p, b) {
    } else {
        lemma_in_one_down(w, q, b, x);
    }
}

/// `same_one` is symmetric.
pub proof fn lemma_same_one_sym(w: WFacts, m: int, p: int)
    ensures
        s_same_one(w, m, p) == s_same_one(w, p, m),
{
    if s_same_one(w, m, p) {
        let x = choose|x: int| #[trigger] s_in_one(w, m, x) && s_in_one(w, p, x);
        assert(s_in_one(w, p, x) && s_in_one(w, m, x));
    }
    if s_same_one(w, p, m) {
        let x = choose|x: int| #[trigger] s_in_one(w, p, x) && s_in_one(w, m, x);
        assert(s_in_one(w, m, x) && s_in_one(w, p, x));
    }
}

/// A wildcard base `B` of `P` is in no one-place wildcard place that `Q`
/// shares, if `P` and `Q` share none.
pub proof fn lemma_not_same_one_up(w: WFacts, p: int, b: int, q: int)
    requires
        s_wf(w),
        is_place(w, p),
        s_wild_at(w, p, b),
        !s_same_one(w, p, q),
    ensures
        !s_same_one(w, b, q),
{
    if s_same_one(w, b, q) {
        let x = choose|x: int| #[trigger] s_in_one(w, b, x) && s_in_one(w, q, x);
        lemma_in_one_down(w, p, b, x);
        assert(s_in_one(w, p, x) && s_in_one(w, q, x));
    }
}

/// An outermost base is in no one-place wildcard place.
pub proof fn lemma_base_no_one(w: WFacts, o: int, q: int)
    requires
        s_wf(w),
        is_place(w, o),
        is_place(w, q),
        s_outer(w, o) is None,
    ensures
        !s_same_one(w, o, q),
{
    if s_one(w, o) is Some {
        lemma_one_in(w, o);
    }
    lemma_same_one(w, o, q);
}

/// Two places that overlap have prefixes that overlap.
pub proof fn lemma_ovl_prefixes(x: Seq<Step>, y: Seq<Step>, a: int, b: int)
    requires
        spec_overlaps(x, y),
        0 <= a <= x.len(),
        0 <= b <= y.len(),
    ensures
        spec_overlaps(x.subrange(0, a), y.subrange(0, b)),
{
    let xa = x.subrange(0, a);
    let yb = y.subrange(0, b);
    assert forall|i: int| 0 <= i < a && i < b implies spec_step_alias(xa[i], yb[i]) && spec_step_alias(
        yb[i],
        xa[i],
    ) by {
        if spec_may_prefix(x, y) {
            assert(spec_step_alias(x[i], y[i]));
        } else {
            assert(spec_step_alias(y[i], x[i]));
        }
        crate::places::lemma_step_alias_symmetric(x[i], y[i]);
    }
    if a <= b {
        assert(spec_may_prefix(xa, yb));
    } else {
        assert(spec_may_prefix(yb, xa));
    }
}

/// The steps of an ancestor are a prefix of the steps.
pub proof fn lemma_anc_steps(w: WFacts, o: int, p: int)
    requires
        is_place(w, o),
        is_place(w, p),
        st(w, o).len() <= st(w, p).len(),
        forall|i: int| 0 <= i < st(w, o).len() ==> #[trigger] st(w, o)[i] == st(w, p)[i],
    ensures
        st(w, o) == st(w, p).subrange(0, st(w, o).len() as int),
{
    assert(st(w, o) =~= st(w, p).subrange(0, st(w, o).len() as int));
}

/// `s_ovl0` holds for the bases of two places that `s_ovl0` holds for.
pub proof fn lemma_ovl0_bases(w: WFacts, p: int, q: int)
    requires
        s_wf(w),
        is_place(w, p),
        is_place(w, q),
        s_ovl0(w, p, q),
    ensures
        s_ovl0(w, s_base(w, p), s_base(w, q)),
{
    lemma_outer(w, p);
    lemma_outer(w, q);
    let bp = s_base(w, p);
    let bq = s_base(w, q);
    lemma_ovl0(w, p, q);
    lemma_ovl0(w, bp, bq);
    if s_outer(w, p) is Some {
        lemma_anc_steps(w, bp, p);
    } else {
        assert(st(w, p) =~= st(w, p).subrange(0, st(w, p).len() as int));
    }
    if s_outer(w, q) is Some {
        lemma_anc_steps(w, bq, q);
    } else {
        assert(st(w, q) =~= st(w, q).subrange(0, st(w, q).len() as int));
    }
    lemma_ovl_prefixes(st(w, p), st(w, q), st(w, bp).len() as int, st(w, bq).len() as int);
}

/// `overlaps(P, Q)` gives `s_ovl0` on the outermost bases, when `P` and `Q`
/// are not in one one-place wildcard place.
pub proof fn lemma_overlaps_fwd(w: WFacts, p: int, q: int)
    requires
        s_wf(w),
        is_place(w, p),
        is_place(w, q),
        s_overlaps(w, p, q),
        !s_same_one(w, p, q),
    ensures
        s_ovl0(w, s_base(w, p), s_base(w, q)),
    decreases p + q,
{
    if s_prefix(w, p, q) || s_prefix(w, q, p) {
        lemma_ovl0_bases(w, p, q);
    } else if exists|b: int|
        0 <= b < p && #[trigger] s_wild_at(w, p, b) && s_overlaps(w, b, q) && !s_same_one(w, p, q) {
        let b = choose|b: int|
            0 <= b < p && #[trigger] s_wild_at(w, p, b) && s_overlaps(w, b, q) && !s_same_one(w, p, q);
        lemma_wild(w, p, b);
        lemma_not_same_one_up(w, p, b, q);
        lemma_overlaps_fwd(w, b, q);
        lemma_outer(w, b);
    } else {
        let b = choose|b: int|
            0 <= b < q && #[trigger] s_wild_at(w, q, b) && s_overlaps(w, p, b) && !s_same_one(w, p, q);
        lemma_wild(w, q, b);
        lemma_same_one_sym(w, p, q);
        lemma_not_same_one_up(w, q, b, p);
        lemma_same_one_sym(w, b, p);
        lemma_overlaps_fwd(w, p, b);
        lemma_outer(w, b);
    }
}

/// `overlaps(P, Q)` on well formed facts: inside one one-place wildcard
/// place the steps decide, else the steps of the outermost bases decide.
pub proof fn lemma_overlaps(w: WFacts, p: int, q: int)
    requires
        s_wf(w),
        is_place(w, p),
        is_place(w, q),
    ensures
        s_overlaps(w, p, q) == if s_same_one(w, p, q) {
            s_ovl0(w, p, q)
        } else {
            s_ovl0(w, s_base(w, p), s_base(w, q))
        },
{
    if !s_same_one(w, p, q) {
        if s_overlaps(w, p, q) {
            lemma_overlaps_fwd(w, p, q);
        }
        if s_ovl0(w, s_base(w, p), s_base(w, q)) {
            lemma_outer(w, p);
            lemma_outer(w, q);
            match (s_outer(w, p), s_outer(w, q)) {
                (None, None) => {},
                (Some(o), None) => {
                    let o = o as int;
                    lemma_outer(w, o);
                    assert(s_overlaps(w, o, q));
                    assert(s_wild_at(w, p, o) && s_overlaps(w, o, q) && !s_same_one(w, p, q));
                },
                (None, Some(o2)) => {
                    let o2 = o2 as int;
                    assert(s_overlaps(w, p, o2));
                    assert(s_wild_at(w, q, o2) && s_overlaps(w, p, o2) && !s_same_one(w, p, q));
                },
                (Some(o), Some(o2)) => {
                    let o = o as int;
                    let o2 = o2 as int;
                    assert(s_overlaps(w, o, o2));
                    lemma_base_no_one(w, o, q);
                    assert(s_wild_at(w, q, o2) && s_overlaps(w, o, o2) && !s_same_one(w, o, q));
                    assert(s_overlaps(w, o, q));
                    assert(s_wild_at(w, p, o) && s_overlaps(w, o, q) && !s_same_one(w, p, q));
                },
            }
        }
    }
}

/// The rules with a wildcard reference (rules 4, 5, 8): some `B` of
/// `wild_at(Path, B)` overlaps `M`, exactly when `Path` has a wildcard base
/// and `M` overlaps `Path`.
pub proof fn lemma_wild_path(w: WFacts, m: int, path: int)
    requires
        s_wf(w),
        is_place(w, m),
        is_place(w, path),
    ensures
        ((exists|b: int| #[trigger] s_wild_at(w, path, b) && s_overlaps(w, m, b)) && !s_same_one(
            w,
            m,
            path,
        )) == (!s_same_one(w, m, path) && s_outer(w, path) is Some && s_overlaps(w, m, path)),
{
    lemma_overlaps(w, m, path);
    if !s_same_one(w, m, path) {
        if exists|b: int| #[trigger] s_wild_at(w, path, b) && s_overlaps(w, m, b) {
            let b = choose|b: int| #[trigger] s_wild_at(w, path, b) && s_overlaps(w, m, b);
            lemma_wild(w, path, b);
            lemma_same_one_sym(w, m, path);
            lemma_not_same_one_up(w, path, b, m);
            lemma_same_one_sym(w, b, m);
            lemma_overlaps(w, m, b);
            lemma_outer(w, b);
        }
        if s_outer(w, path) is Some && s_overlaps(w, m, path) {
            lemma_outer(w, path);
            let o = s_outer(w, path)->0 as int;
            lemma_base_no_one(w, o, m);
            lemma_same_one_sym(w, o, m);
            lemma_overlaps(w, m, o);
            assert(s_wild_at(w, path, o) && s_overlaps(w, m, o));
        }
    }
}

/// The rules with a wildcard change (rules 6, 9): some `B` of `wild_at(M, B)`
/// is a strict prefix of `Path`, exactly when the outermost base of `M` is.
pub proof fn lemma_wild_change(w: WFacts, m: int, path: int)
    requires
        s_wf(w),
        is_place(w, m),
        is_place(w, path),
    ensures
        (exists|b: int| #[trigger] s_wild_at(w, m, b) && s_strict_prefix(w, b, path)) == (s_outer(
            w,
            m,
        ) is Some && s_strict_prefix(w, s_outer(w, m)->0 as int, path)),
{
    lemma_outer(w, m);
    if exists|b: int| #[trigger] s_wild_at(w, m, b) && s_strict_prefix(w, b, path) {
        let b = choose|b: int| #[trigger] s_wild_at(w, m, b) && s_strict_prefix(w, b, path);
        lemma_wild(w, m, b);
        lemma_outer(w, b);
        let o = s_outer(w, m)->0 as int;
        lemma_strict_prefix(w, b, path);
        lemma_strict_prefix(w, o, path);
        let so = st(w, o);
        let sb = st(w, b);
        let sp = st(w, path);
        assert forall|i: int|
            #![trigger so[i]]
            #![trigger sp[i]]
            0 <= i < so.len() implies spec_step_alias(so[i], sp[i]) by {
            if s_outer(w, b) is Some {
                assert(so[i] == sb[i]);
            }
            assert(spec_step_alias(sb[i], sp[i]));
        }
    }
    if s_outer(w, m) is Some {
        let o = s_outer(w, m)->0 as int;
        if s_strict_prefix(w, o, path) {
            assert(s_wild_at(w, m, o) && s_strict_prefix(w, o, path));
        }
    }
}

// ---------------------------------------------------------------------------
// The gen nodes of one reference
// ---------------------------------------------------------------------------

/// `x` is in the list of places `ps`.
pub open spec fn in_ps(ps: Seq<usize>, x: int) -> bool {
    exists|i: int| 0 <= i < ps.len() && #[trigger] ps[i] as int == x
}

/// The bodies of rules 1, 4 and 6 (and 7, 8 and 9 for a lend) for a change
/// of `M` and a reference into `Path`, without `writes_via`.
pub open spec fn s_mut_kills(w: WFacts, m: int, path: int) -> bool {
    ||| s_strict_prefix(w, m, path) && s_crosses_unstable(w, m, path)
    ||| exists|b: int|
        #[trigger] s_wild_at(w, path, b) && s_overlaps(w, m, b) && !s_same_one(w, m, path)
    ||| exists|b: int|
        #[trigger] s_wild_at(w, m, b) && s_strict_prefix(w, b, path) && !s_same_one(w, m, path)
}

/// The bodies of rules 2, 3 and 5 for a free of `M` at node `P` and a
/// reference into `Path`.
pub open spec fn s_free_kills(w: WFacts, p: int, m: int, path: int) -> bool {
    ||| s_prefix(w, m, path)
    ||| s_moved_part(w, m, p) && s_overlaps(w, m, path)
    ||| exists|b: int|
        #[trigger] s_wild_at(w, path, b) && s_overlaps(w, m, b) && !s_same_one(w, m, path)
}

/// A mutation at node `n` invalidates a reference into `ps` (rules 1, 4 and
/// 6 without `writes_via`).
pub open spec fn s_mut_hit(w: WFacts, ps: Seq<usize>, n: int) -> bool {
    exists|m: int, x: int| #[trigger] s_mutates_at(w, n, m) && #[trigger] in_ps(ps, x) && s_mut_kills(w, m, x)
}

/// A lend at node `n` invalidates a reference into `ps` (rules 7, 8 and 9).
pub open spec fn s_lend_hit(w: WFacts, ps: Seq<usize>, n: int) -> bool {
    exists|m: int, x: int| #[trigger] s_lends_mut(w, n, m) && #[trigger] in_ps(ps, x) && s_mut_kills(w, m, x)
}

/// A free at node `n` invalidates a reference into `ps` (rules 2, 3 and 5).
pub open spec fn s_free_hit(w: WFacts, ps: Seq<usize>, n: int) -> bool {
    exists|m: int, x: int|
        #[trigger] s_frees_at(w, n, m) && #[trigger] in_ps(ps, x) && s_free_kills(w, n, m, x)
}

/// Node `n` is a gen node for a reference into `ps`. `via` is
/// `writes_via(n, R)`: then a mutation does not count.
pub open spec fn s_gen(w: WFacts, ps: Seq<usize>, via: bool, n: int) -> bool {
    (s_mut_hit(w, ps, n) && !via) || s_lend_hit(w, ps, n) || s_free_hit(w, ps, n)
}

/// Node `n` can be a gen node for a reference into `ps`: with no `writes_via`.
pub open spec fn s_any(w: WFacts, ps: Seq<usize>, n: int) -> bool {
    s_mut_hit(w, ps, n) || s_lend_hit(w, ps, n) || s_free_hit(w, ps, n)
}

/// **The gen nodes are `invalidated_at`.** Let `ps` hold exactly the places
/// of `points_into(R, _)`. Then `invalidated_at(R, P)` of the spec is
/// `s_gen` with `via = writes_via(P, R)`. The proof needs no property of the
/// facts: it only regroups the nine rules.
pub proof fn lemma_gen_exact(w: WFacts, r: int, n: int, ps: Seq<usize>)
    requires
        forall|x: int| #[trigger] in_ps(ps, x) == s_points_into(w, r, x),
    ensures
        s_invalidated_at(w, r, n) == s_gen(w, ps, s_writes_via(w, n, r), n),
{
    let via = s_writes_via(w, n, r);
    if s_invalidated_at(w, r, n) {
        let x = choose|x: int|
            #![trigger s_points_into(w, r, x)]
            s_rule1(w, r, n, x) || s_rule2(w, r, n, x) || s_rule3(w, r, n, x) || s_rule4(w, r, n, x)
                || s_rule5(w, r, n, x) || s_rule6(w, r, n, x) || s_rule7(w, r, n, x) || s_rule8(
                w,
                r,
                n,
                x,
            ) || s_rule9(w, r, n, x);
        assert(in_ps(ps, x));
        if s_rule1(w, r, n, x) {
            let m = choose|m: int|
                #[trigger] s_mutates_at(w, n, m) && s_strict_prefix(w, m, x) && s_crosses_unstable(
                    w,
                    m,
                    x,
                ) && !s_writes_via(w, n, r);
            assert(s_mut_kills(w, m, x));
        } else if s_rule2(w, r, n, x) {
            let m = choose|m: int| #[trigger] s_frees_at(w, n, m) && s_prefix(w, m, x);
            assert(s_free_kills(w, n, m, x));
        } else if s_rule3(w, r, n, x) {
            let m = choose|m: int|
                #[trigger] s_frees_at(w, n, m) && s_moved_part(w, m, n) && s_overlaps(w, m, x);
            assert(s_free_kills(w, n, m, x));
        } else if s_rule4(w, r, n, x) {
            let (b, m) = choose|b: int, m: int|
                #[trigger] s_wild_at(w, x, b) && #[trigger] s_mutates_at(w, n, m) && s_overlaps(w, m, b)
                    && !s_same_one(w, m, x) && !s_writes_via(w, n, r);
            assert(s_mut_kills(w, m, x));
        } else if s_rule5(w, r, n, x) {
            let (b, m) = choose|b: int, m: int|
                #[trigger] s_wild_at(w, x, b) && #[trigger] s_frees_at(w, n, m) && s_overlaps(w, m, b)
                    && !s_same_one(w, m, x);
            assert(s_free_kills(w, n, m, x));
        } else if s_rule6(w, r, n, x) {
            let (m, b) = choose|m: int, b: int|
                #[trigger] s_mutates_at(w, n, m) && #[trigger] s_wild_at(w, m, b) && s_strict_prefix(
                    w,
                    b,
                    x,
                ) && !s_same_one(w, m, x) && !s_writes_via(w, n, r);
            assert(s_mut_kills(w, m, x));
        } else if s_rule7(w, r, n, x) {
            let m = choose|m: int|
                #[trigger] s_lends_mut(w, n, m) && s_strict_prefix(w, m, x) && s_crosses_unstable(w, m, x);
            assert(s_mut_kills(w, m, x));
        } else if s_rule8(w, r, n, x) {
            let (b, m) = choose|b: int, m: int|
                #[trigger] s_wild_at(w, x, b) && #[trigger] s_lends_mut(w, n, m) && s_overlaps(w, m, b)
                    && !s_same_one(w, m, x);
            assert(s_mut_kills(w, m, x));
        } else {
            let (m, b) = choose|m: int, b: int|
                #[trigger] s_lends_mut(w, n, m) && #[trigger] s_wild_at(w, m, b) && s_strict_prefix(w, b, x)
                    && !s_same_one(w, m, x);
            assert(s_mut_kills(w, m, x));
        }
    }
    if s_mut_hit(w, ps, n) && !via {
        let (m, x) = choose|m: int, x: int|
            #[trigger] s_mutates_at(w, n, m) && #[trigger] in_ps(ps, x) && s_mut_kills(w, m, x);
        assert(s_points_into(w, r, x));
        if s_strict_prefix(w, m, x) && s_crosses_unstable(w, m, x) {
            assert(s_rule1(w, r, n, x));
        } else if exists|b: int| #[trigger] s_wild_at(w, x, b) && s_overlaps(w, m, b) && !s_same_one(w, m, x) {
            let b = choose|b: int| #[trigger] s_wild_at(w, x, b) && s_overlaps(w, m, b) && !s_same_one(w, m, x);
            assert(s_rule4(w, r, n, x));
        } else {
            let b = choose|b: int|
                #[trigger] s_wild_at(w, m, b) && s_strict_prefix(w, b, x) && !s_same_one(w, m, x);
            assert(s_rule6(w, r, n, x));
        }
    }
    if s_lend_hit(w, ps, n) {
        let (m, x) = choose|m: int, x: int|
            #[trigger] s_lends_mut(w, n, m) && #[trigger] in_ps(ps, x) && s_mut_kills(w, m, x);
        assert(s_points_into(w, r, x));
        if s_strict_prefix(w, m, x) && s_crosses_unstable(w, m, x) {
            assert(s_rule7(w, r, n, x));
        } else if exists|b: int| #[trigger] s_wild_at(w, x, b) && s_overlaps(w, m, b) && !s_same_one(w, m, x) {
            let b = choose|b: int| #[trigger] s_wild_at(w, x, b) && s_overlaps(w, m, b) && !s_same_one(w, m, x);
            assert(s_rule8(w, r, n, x));
        } else {
            let b = choose|b: int|
                #[trigger] s_wild_at(w, m, b) && s_strict_prefix(w, b, x) && !s_same_one(w, m, x);
            assert(s_rule9(w, r, n, x));
        }
    }
    if s_free_hit(w, ps, n) {
        let (m, x) = choose|m: int, x: int|
            #[trigger] s_frees_at(w, n, m) && #[trigger] in_ps(ps, x) && s_free_kills(w, n, m, x);
        assert(s_points_into(w, r, x));
        if s_prefix(w, m, x) {
            assert(s_rule2(w, r, n, x));
        } else if s_moved_part(w, m, n) && s_overlaps(w, m, x) {
            assert(s_rule3(w, r, n, x));
        } else {
            let b = choose|b: int| #[trigger] s_wild_at(w, x, b) && s_overlaps(w, m, b) && !s_same_one(w, m, x);
            assert(s_rule5(w, r, n, x));
        }
    }
}

// ---------------------------------------------------------------------------
// The exec forms of the place relations
// ---------------------------------------------------------------------------

/// The exec form of the body of rules 1, 4 and 6: rule 3 on steps, or a
/// wildcard reference whose outermost base overlaps, or a wildcard change
/// whose outermost base is a strict prefix.
pub open spec fn s_mut_kills_x(w: WFacts, m: int, x: int) -> bool {
    ||| s_strict_prefix(w, m, x) && s_crosses_unstable(w, m, x)
    ||| !s_same_one(w, m, x) && s_outer(w, x) is Some && s_overlaps(w, m, x)
    ||| !s_same_one(w, m, x) && s_outer(w, m) is Some && s_strict_prefix(w, s_outer(w, m)->0 as int, x)
}

/// The exec form of the body of rules 1, 4 and 6 is the spec form.
pub proof fn lemma_mut_kills(w: WFacts, m: int, x: int)
    requires
        s_wf(w),
        is_place(w, m),
        is_place(w, x),
    ensures
        s_mut_kills(w, m, x) == s_mut_kills_x(w, m, x),
{
    lemma_wild_path(w, m, x);
    lemma_wild_change(w, m, x);
}

/// One free of a node, with its cause. The causes have the order of the
/// causes of the checker (`Cause` in `crates/weft-check/src/rules.rs`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WCause {
    /// A move of this owner variable.
    Move(usize),
    /// The end of the scope of this owner variable.
    ScopeEnd(usize),
    /// An abort path leaves the scope of this owner variable.
    Unwound(usize),
    /// A move of the value at this place out of its owner.
    MovePart(usize),
    /// A lend of this place to a function value.
    Lend(usize),
    /// A release of the memory at this place.
    Release(usize),
}

/// A free of a node: the freed place and the cause.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WFree {
    /// The freed place (`frees_at(P, M)`).
    pub place: usize,
    /// The cause.
    pub cause: WCause,
}

/// The witness of a node for a reference into a list of places.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Witness {
    /// The node.
    pub node: usize,
    /// The first mutation of the node that invalidates: the place of the
    /// reference and the mutated place.
    pub mutation: Option<(usize, usize)>,
    /// The least other cause of the node that invalidates (a lend or a free),
    /// with the place of the reference.
    pub other: Option<(usize, WCause)>,
}

/// The rank of a cause in the order of the checker: the variant, then the index.
pub open spec fn s_cause_rank(c: WCause) -> (int, int) {
    match c {
        WCause::Move(v) => (1, v as int),
        WCause::ScopeEnd(v) => (2, v as int),
        WCause::Unwound(v) => (3, v as int),
        WCause::MovePart(m) => (4, m as int),
        WCause::Lend(m) => (5, m as int),
        WCause::Release(m) => (6, m as int),
    }
}

/// Returns true if cause `a` comes before cause `b` in the order of the checker.
pub const fn cause_lt(a: &WCause, b: &WCause) -> (r: bool)
    ensures
        r == (s_cause_rank(*a).0 < s_cause_rank(*b).0 || (s_cause_rank(*a).0 == s_cause_rank(*b).0
            && s_cause_rank(*a).1 < s_cause_rank(*b).1)),
{
    let ra: (u8, usize) = match *a {
        WCause::Move(v) => (1, v),
        WCause::ScopeEnd(v) => (2, v),
        WCause::Unwound(v) => (3, v),
        WCause::MovePart(m) => (4, m),
        WCause::Lend(m) => (5, m),
        WCause::Release(m) => (6, m),
    };
    let rb: (u8, usize) = match *b {
        WCause::Move(v) => (1, v),
        WCause::ScopeEnd(v) => (2, v),
        WCause::Unwound(v) => (3, v),
        WCause::MovePart(m) => (4, m),
        WCause::Lend(m) => (5, m),
        WCause::Release(m) => (6, m),
    };
    ra.0 < rb.0 || (ra.0 == rb.0 && ra.1 < rb.1)
}

/// The list is strictly increasing.
pub open spec fn sorted(s: Seq<usize>) -> bool {
    forall|i: int, j: int| 0 <= i < j < s.len() ==> s[i] < s[j]
}

/// A free entry of node `n` is a free of the spec, and a `MovePart` entry is
/// a `moved_part` of its place.
pub open spec fn free_ok(w: WFacts, n: int, e: WFree) -> bool {
    &&& is_place(w, e.place as int)
    &&& s_frees_at(w, n, e.place as int)
    &&& e.cause is MovePart ==> e.cause->MovePart_0 == e.place && s_moved_part(w, e.place as int, n)
}

/// Row `n` of `f` has a free of `m`.
pub open spec fn has_free(f: Seq<Vec<WFree>>, n: int, m: int) -> bool {
    exists|j: int| 0 <= j < f[n]@.len() && (#[trigger] f[n]@[j]).place as int == m
}

/// Row `n` of `f` has a `MovePart` free of `m`.
pub open spec fn has_part(f: Seq<Vec<WFree>>, n: int, m: int) -> bool {
    exists|j: int|
        0 <= j < f[n]@.len() && (#[trigger] f[n]@[j]).place as int == m && f[n]@[j].cause is MovePart
}

/// Each entry of the rows is a free of the spec.
pub open spec fn frees_ok(w: WFacts, f: Seq<Vec<WFree>>) -> bool {
    &&& f.len() == w.nodes
    &&& forall|n: int, j: int| 0 <= n < f.len() && 0 <= j < f[n]@.len() ==> free_ok(w, n, #[trigger] f[n]@[j])
}

/// The rows of `muts` are sorted and hold mutations of the spec.
pub open spec fn muts_ok(w: WFacts, mu: Seq<Vec<usize>>) -> bool {
    &&& mu.len() == w.nodes
    &&& forall|n: int| 0 <= n < mu.len() ==> sorted(#[trigger] mu[n]@)
    &&& forall|n: int, k: int|
        0 <= n < mu.len() && 0 <= k < mu[n]@.len() ==> is_place(w, #[trigger] mu[n]@[k] as int)
            && s_mutates_at(w, n, mu[n]@[k] as int)
}

/// Node `n` changes a place of root `r`: it mutates, lends or frees one.
pub open spec fn s_changes(w: WFacts, mu: Seq<Vec<usize>>, le: Seq<Vec<usize>>, fr: Seq<Vec<WFree>>, n: int, r: int) -> bool {
    ||| exists|k: int| 0 <= k < mu[n]@.len() && rt(w, #[trigger] mu[n]@[k] as int) == r
    ||| exists|k: int| 0 <= k < le[n]@.len() && rt(w, #[trigger] le[n]@[k] as int) == r
    ||| exists|k: int| 0 <= k < fr[n]@.len() && rt(w, (#[trigger] fr[n]@[k]).place as int) == r
}

/// The indexes of the checker. Only [`W0301::new`] builds it. The methods
/// require `inv`.
pub struct W0301 {
    /// The facts.
    pub facts: WFacts,
    /// `s_outer` of each place.
    pub outer: Vec<Option<usize>>,
    /// `s_one` of each place.
    pub one: Vec<Option<usize>>,
    /// The mutated places of each node (`mutates_at`), in increasing order.
    pub muts: Vec<Vec<usize>>,
    /// The places that each node lends (`lends_mut`), in the order of the facts.
    pub lends: Vec<Vec<usize>>,
    /// The frees of each node (`frees_at`), with their causes.
    pub frees: Vec<Vec<WFree>>,
    /// The nodes that change a place of each root, in increasing order.
    pub changers: Vec<Vec<usize>>,
}

impl W0301 {
    /// The invariant of the indexes.
    pub open spec fn inv(&self) -> bool {
        let w = self.facts;
        &&& s_wf(w)
        &&& self.outer@.len() == w.places@.len()
        &&& self.one@.len() == w.places@.len()
        &&& forall|p: int| 0 <= p < w.places@.len() ==> #[trigger] self.outer@[p] == s_outer(w, p)
        &&& forall|p: int| 0 <= p < w.places@.len() ==> #[trigger] self.one@[p] == s_one(w, p)
        &&& muts_ok(w, self.muts@)
        &&& forall|n: int, m: int|
            0 <= n < w.nodes && #[trigger] s_mutates_at(w, n, m) ==> self.muts@[n]@.contains(m as usize)
        &&& self.lends@.len() == w.nodes
        &&& forall|n: int, k: int|
            0 <= n < w.nodes && 0 <= k < self.lends@[n]@.len() ==> is_place(
                w,
                #[trigger] self.lends@[n]@[k] as int,
            ) && s_lends_mut(w, n, self.lends@[n]@[k] as int)
        &&& forall|n: int, m: int|
            0 <= n < w.nodes && #[trigger] s_lends_mut(w, n, m) ==> self.lends@[n]@.contains(m as usize)
        &&& frees_ok(w, self.frees@)
        &&& forall|n: int, m: int| 0 <= n < w.nodes && #[trigger] s_frees_at(w, n, m) ==> has_free(self.frees@, n, m)
        &&& forall|n: int, m: int|
            0 <= n < w.nodes && #[trigger] s_moved_part(w, m, n) ==> has_part(self.frees@, n, m)
        &&& self.changers@.len() == w.roots
        &&& forall|r: int| 0 <= r < w.roots ==> sorted(#[trigger] self.changers@[r]@)
        &&& forall|r: int, k: int|
            0 <= r < w.roots && 0 <= k < self.changers@[r]@.len() ==> #[trigger] self.changers@[r]@[k]
                < w.nodes && s_changes(w, self.muts@, self.lends@, self.frees@, self.changers@[r]@[k] as int, r)
        &&& forall|n: int, r: int|
            0 <= n < w.nodes && 0 <= r < w.roots && #[trigger] s_changes(w, self.muts@, self.lends@, self.frees@, n, r)
                ==> self.changers@[r]@.contains(n as usize)
    }
}

// ---------------------------------------------------------------------------
// The check of the facts
// ---------------------------------------------------------------------------

/// Returns true if the two steps are equal.
const fn step_eq(a: &Step, b: &Step) -> (r: bool)
    ensures
        r == (*a == *b),
{
    let k = match (a.kind, b.kind) {
        (StepKind::Field { id: x }, StepKind::Field { id: y })
        | (StepKind::Variant { id: x }, StepKind::Variant { id: y }) => x == y,
        (StepKind::Elem, StepKind::Elem) | (StepKind::Deref, StepKind::Deref) => true,
        (StepKind::Seg { split: s1, hi: h1 }, StepKind::Seg { split: s2, hi: h2 }) => s1 == s2 && h1 == h2,
        _ => false,
    };
    k && a.unstable == b.unstable
}

/// Returns `rel_in(r, a, b)`.
fn check_rel(r: &[(usize, usize)], a: usize, b: usize) -> (ok: bool)
    ensures
        ok == rel_in(r@, a as int, b as int),
{
    let mut k: usize = 0;
    while k < r.len()
        invariant
            k <= r@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] r@[j]).0 < a && r@[j].1 < b,
        decreases r@.len() - k,
    {
        if r[k].0 >= a || r[k].1 >= b {
            return false;
        }
        k += 1;
    }
    true
}

/// Returns `s_place_wf(w, p)`.
#[verifier::loop_isolation(false)]
fn check_place(w: &WFacts, p: usize) -> (ok: bool)
    requires
        p < w.places@.len(),
    ensures
        ok == s_place_wf(*w, p as int),
{
    let pl = &w.places[p];
    if pl.root >= w.roots {
        return false;
    }
    if pl.wildcard && pl.parent.is_none() {
        return false;
    }
    match pl.parent {
        None => pl.steps.len() < 1,
        Some(q) => {
            if q >= p {
                return false;
            }
            let ql = &w.places[q];
            if ql.root != pl.root || pl.steps.len() < 1 || pl.steps.len() - 1 != ql.steps.len() {
                return false;
            }
            let mut i: usize = 0;
            while i < ql.steps.len()
                invariant
                    p < w.places@.len(),
                    q < w.places@.len(),
                    *pl == w.places@[p as int],
                    *ql == w.places@[q as int],
                    i <= ql.steps@.len(),
                    pl.steps@.len() == ql.steps@.len() + 1,
                    forall|j: int| 0 <= j < i ==> #[trigger] pl.steps@[j] == ql.steps@[j],
                decreases ql.steps@.len() - i,
            {
                if !step_eq(&pl.steps[i], &ql.steps[i]) {
                    proof {
                        assert(pl.steps@.drop_last()[i as int] == pl.steps@[i as int]);
                        assert(pl.steps@.drop_last()[i as int] != ql.steps@[i as int]);
                        assert(pl.steps@.drop_last() != ql.steps@);
                    }
                    return false;
                }
                i += 1;
            }
            proof {
                assert(pl.steps@.drop_last() =~= ql.steps@);
            }
            true
        },
    }
}

/// Returns `s_wf(w)`.
pub fn check_wf(w: &WFacts) -> (ok: bool)
    ensures
        ok == s_wf(*w),
{
    let np = w.places.len();
    let mut seen: Vec<Option<usize>> = Vec::new();
    let mut r: usize = 0;
    while r < w.roots
        invariant
            r <= w.roots,
            seen@.len() == r,
            forall|j: int| 0 <= j < r ==> seen@[j] is None,
        decreases w.roots - r,
    {
        seen.push(None);
        r += 1;
    }
    let mut p: usize = 0;
    while p < np
        invariant
            np == w.places@.len(),
            p <= np,
            seen@.len() == w.roots,
            forall|j: int| 0 <= j < p ==> #[trigger] s_place_wf(*w, j),
            forall|j: int, k: int|
                0 <= j < p && 0 <= k < p && !has_par(*w, j) && !has_par(*w, k) && rt(*w, j) == rt(*w, k) ==> j
                    == k,
            forall|j: int| 0 <= j < p && !has_par(*w, j) ==> #[trigger] seen@[rt(*w, j)] == Some(j as usize),
            forall|r2: int| 0 <= r2 < w.roots && #[trigger] seen@[r2] is Some ==> {
                let j = seen@[r2]->0 as int;
                0 <= j < p && !has_par(*w, j) && rt(*w, j) == r2
            },
        decreases np - p,
    {
        if !check_place(w, p) {
            return false;
        }
        if w.places[p].parent.is_none() {
            let root = w.places[p].root;
            if seen[root].is_some() {
                proof {
                    let j = seen@[root as int]->0 as int;
                    assert(!has_par(*w, j) && rt(*w, j) == rt(*w, p as int) && j != p);
                }
                return false;
            }
            seen.set(root, Some(p));
        }
        p += 1;
    }
    check_rel(&w.points_into, w.vars, np) && check_rel(&w.mutates_at, w.nodes, np) && check_rel(
        &w.performs_at,
        w.nodes,
        w.caps,
    ) && check_rel(&w.footprint, w.caps, np) && check_rel(&w.lends_mut, w.nodes, np) && check_rel(
        &w.writes_via,
        w.nodes,
        w.vars,
    ) && check_rel(&w.owner, np, w.vars) && check_rel(&w.moved_at, w.vars, w.nodes) && check_rel(
        &w.scope_end,
        w.vars,
        w.nodes,
    ) && check_rel(&w.unwound_at, w.vars, w.nodes) && check_rel(&w.releases_at, w.nodes, np)
        && check_rel(&w.moved_part, np, w.nodes)
}

// ---------------------------------------------------------------------------
// Index helpers
// ---------------------------------------------------------------------------

/// `n` empty rows.
fn empty_rows<T>(n: usize) -> (out: Vec<Vec<T>>)
    ensures
        out@.len() == n,
        forall|a: int| 0 <= a < n ==> (#[trigger] out@[a])@.len() == 0,
{
    let mut out: Vec<Vec<T>> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            out@.len() == i,
            forall|a: int| 0 <= a < i ==> (#[trigger] out@[a])@.len() == 0,
        decreases n - i,
    {
        out.push(Vec::new());
        i += 1;
    }
    out
}

/// The pairs of `r` by their first index: row `a` holds each `b` of `(a, b)`,
/// in the order of `r`.
fn by_first(r: &[(usize, usize)], n: usize, Ghost(bound): Ghost<int>) -> (out: Vec<Vec<usize>>)
    requires
        rel_in(r@, n as int, bound),
    ensures
        out@.len() == n,
        forall|a: int, k: int|
            0 <= a < n && 0 <= k < out@[a]@.len() ==> #[trigger] out@[a]@[k] < bound && rel(
                r@,
                a,
                out@[a]@[k] as int,
            ),
        forall|a: int, b: int| #[trigger] rel(r@, a, b) ==> out@[a]@.contains(b as usize),
{
    let mut out: Vec<Vec<usize>> = empty_rows(n);
    let mut k: usize = 0;
    while k < r.len()
        invariant
            k <= r@.len(),
            rel_in(r@, n as int, bound),
            out@.len() == n,
            forall|a: int, j: int|
                0 <= a < n && 0 <= j < out@[a]@.len() ==> #[trigger] out@[a]@[j] < bound && rel(
                    r@,
                    a,
                    out@[a]@[j] as int,
                ),
            forall|j: int| 0 <= j < k ==> out@[(#[trigger] r@[j]).0 as int]@.contains(r@[j].1),
        decreases r@.len() - k,
    {
        let (a, b) = r[k];
        proof {
            assert(r@[k as int].0 < n);
        }
        let ghost old_out = out@;
        out[a].push(b);
        proof {
            assert forall|a2: int, j: int|
                0 <= a2 < n && 0 <= j < out@[a2]@.len() implies #[trigger] out@[a2]@[j] < bound && rel(
                    r@,
                    a2,
                    out@[a2]@[j] as int,
                ) by {
                if a2 == a && j == old_out[a2]@.len() {
                    assert(r@[k as int].0 as int == a2 && r@[k as int].1 as int == b);
                } else {
                    assert(out@[a2]@[j] == old_out[a2]@[j]);
                }
            }
            assert forall|j: int| 0 <= j < k + 1 implies out@[(#[trigger] r@[j]).0 as int]@.contains(
                r@[j].1,
            ) by {
                if j == k {
                    assert(out@[a as int]@[old_out[a as int]@.len() as int] == b);
                } else {
                    let a2 = r@[j].0 as int;
                    let i = choose|i: int| 0 <= i < old_out[a2]@.len() && old_out[a2]@[i] == r@[j].1;
                    assert(out@[a2]@[i] == old_out[a2]@[i]);
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|a: int, b: int| #[trigger] rel(r@, a, b) implies out@[a]@.contains(b as usize) by {
            let j = choose|j: int| 0 <= j < r@.len() && (#[trigger] r@[j]).0 as int == a && r@[j].1 as int == b;
            assert(out@[r@[j].0 as int]@.contains(r@[j].1));
        }
    }
    out
}

/// The pairs of `r` by their second index: row `b` holds each `a` of `(a, b)`,
/// in the order of `r`.
fn by_second(r: &[(usize, usize)], n: usize, Ghost(bound): Ghost<int>) -> (out: Vec<Vec<usize>>)
    requires
        rel_in(r@, bound, n as int),
    ensures
        out@.len() == n,
        forall|b: int, k: int|
            0 <= b < n && 0 <= k < out@[b]@.len() ==> #[trigger] out@[b]@[k] < bound && rel(
                r@,
                out@[b]@[k] as int,
                b,
            ),
        forall|a: int, b: int| #[trigger] rel(r@, a, b) ==> out@[b]@.contains(a as usize),
{
    let mut out: Vec<Vec<usize>> = empty_rows(n);
    let mut k: usize = 0;
    while k < r.len()
        invariant
            k <= r@.len(),
            rel_in(r@, bound, n as int),
            out@.len() == n,
            forall|b2: int, j: int|
                0 <= b2 < n && 0 <= j < out@[b2]@.len() ==> #[trigger] out@[b2]@[j] < bound && rel(
                    r@,
                    out@[b2]@[j] as int,
                    b2,
                ),
            forall|j: int| 0 <= j < k ==> out@[(#[trigger] r@[j]).1 as int]@.contains(r@[j].0),
        decreases r@.len() - k,
    {
        let (a, b) = r[k];
        proof {
            assert(r@[k as int].1 < n);
        }
        let ghost old_out = out@;
        out[b].push(a);
        proof {
            assert forall|b2: int, j: int|
                0 <= b2 < n && 0 <= j < out@[b2]@.len() implies #[trigger] out@[b2]@[j] < bound && rel(
                    r@,
                    out@[b2]@[j] as int,
                    b2,
                ) by {
                if b2 == b && j == old_out[b2]@.len() {
                    assert(r@[k as int].0 as int == a && r@[k as int].1 as int == b2);
                } else {
                    assert(out@[b2]@[j] == old_out[b2]@[j]);
                }
            }
            assert forall|j: int| 0 <= j < k + 1 implies out@[(#[trigger] r@[j]).1 as int]@.contains(
                r@[j].0,
            ) by {
                if j == k {
                    assert(out@[b as int]@[old_out[b as int]@.len() as int] == a);
                } else {
                    let b2 = r@[j].1 as int;
                    let i = choose|i: int| 0 <= i < old_out[b2]@.len() && old_out[b2]@[i] == r@[j].0;
                    assert(out@[b2]@[i] == old_out[b2]@[i]);
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|a: int, b: int| #[trigger] rel(r@, a, b) implies out@[b]@.contains(a as usize) by {
            let j = choose|j: int| 0 <= j < r@.len() && (#[trigger] r@[j]).0 as int == a && r@[j].1 as int == b;
            assert(out@[r@[j].1 as int]@.contains(r@[j].0));
        }
    }
    out
}

/// Puts `x` into a sorted row, if it is not there.
fn insert_sorted(v: &mut Vec<usize>, x: usize)
    requires
        sorted(old(v)@),
    ensures
        sorted(final(v)@),
        forall|y: usize| #[trigger] final(v)@.contains(y) <==> (old(v)@.contains(y) || y == x),
{
    let ghost o = v@;
    let mut i: usize = 0;
    while i < v.len() && v[i] < x
        invariant
            v@ == o,
            sorted(o),
            i <= o.len(),
            forall|j: int| 0 <= j < i ==> o[j] < x,
        decreases o.len() - i,
    {
        i += 1;
    }
    if i < v.len() && v[i] == x {
        return;
    }
    v.insert(i, x);
    proof {
        let nv = v@;
        assert(nv.len() == o.len() + 1);
        assert forall|j: int| 0 <= j < nv.len() implies #[trigger] nv[j] == if j < i {
            o[j]
        } else if j == i {
            x
        } else {
            o[j - 1]
        } by {}
        assert forall|j: int| i <= j < o.len() implies o[j] > x by {
            if j > i {
                assert(o[i as int] < o[j]);
            }
        }
        assert forall|y: usize| #[trigger] nv.contains(y) <==> (o.contains(y) || y == x) by {
            if nv.contains(y) {
                let j = choose|j: int| 0 <= j < nv.len() && nv[j] == y;
                if j < i {
                    assert(o[j] == y);
                } else if j > i {
                    assert(o[j - 1] == y);
                }
            }
            if o.contains(y) {
                let j = choose|j: int| 0 <= j < o.len() && o[j] == y;
                if j < i {
                    assert(nv[j] == y);
                } else {
                    assert(nv[j + 1] == y);
                }
            }
            if y == x {
                assert(nv[i as int] == y);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The indexes
// ---------------------------------------------------------------------------

/// `prefix(M, P)` on places of well formed facts.
fn prefix_x(w: &WFacts, m: usize, p: usize) -> (r: bool)
    requires
        s_wf(*w),
        m < w.places@.len(),
        p < w.places@.len(),
    ensures
        r == s_prefix(*w, m as int, p as int),
{
    proof {
        lemma_prefix(*w, m as int, p as int);
    }
    w.places[m].root == w.places[p].root && may_prefix(&w.places[m].steps, &w.places[p].steps)
}

/// The outermost wildcard base and the one-place wildcard place of each place.
fn build_outer_one(w: &WFacts) -> (r: (Vec<Option<usize>>, Vec<Option<usize>>))
    requires
        s_wf(*w),
    ensures
        r.0@.len() == w.places@.len(),
        r.1@.len() == w.places@.len(),
        forall|p: int| 0 <= p < w.places@.len() ==> #[trigger] r.0@[p] == s_outer(*w, p),
        forall|p: int| 0 <= p < w.places@.len() ==> #[trigger] r.1@[p] == s_one(*w, p),
{
    let mut outer: Vec<Option<usize>> = Vec::new();
    let mut one: Vec<Option<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < w.places.len()
        invariant
            s_wf(*w),
            i <= w.places@.len(),
            outer@.len() == i,
            one@.len() == i,
            forall|p: int| 0 <= p < i ==> #[trigger] outer@[p] == s_outer(*w, p),
            forall|p: int| 0 <= p < i ==> #[trigger] one@[p] == s_one(*w, p),
        decreases w.places@.len() - i,
    {
        let pl = &w.places[i];
        let own = if pl.one_place && pl.wildcard {
            Some(i)
        } else {
            None
        };
        let (o, n1) = match pl.parent {
            Some(q) => {
                proof {
                    lemma_par(*w, i as int);
                }
                let o = match outer[q] {
                    Some(x) => Some(x),
                    None => if pl.wildcard {
                        Some(q)
                    } else {
                        None
                    },
                };
                let n1 = match one[q] {
                    Some(x) => Some(x),
                    None => own,
                };
                (o, n1)
            },
            None => (None, own),
        };
        outer.push(o);
        one.push(n1);
        i += 1;
    }
    (outer, one)
}

/// Puts the mutation `x` into row `p`.
#[allow(unused_variables)]
fn add_mut(w: &WFacts, mu: &mut Vec<Vec<usize>>, p: usize, x: usize)
    requires
        muts_ok(*w, old(mu)@),
        p < w.nodes,
        is_place(*w, x as int),
        s_mutates_at(*w, p as int, x as int),
    ensures
        muts_ok(*w, final(mu)@),
        final(mu)@[p as int]@.contains(x),
        forall|a: int, y: usize|
            0 <= a < w.nodes && #[trigger] old(mu)@[a]@.contains(y) ==> final(mu)@[a]@.contains(y),
{
    let ghost o = mu@;
    proof {
        assert(sorted(o[p as int]@));
    }
    insert_sorted(&mut mu[p], x);
    proof {
        assert forall|n: int, k: int|
            0 <= n < mu@.len() && 0 <= k < mu@[n]@.len() implies is_place(*w, #[trigger] mu@[n]@[k] as int)
                && s_mutates_at(*w, n, mu@[n]@[k] as int) by {
            if n == p {
                assert(mu@[n]@.contains(mu@[n]@[k]));
                if mu@[n]@[k] != x {
                    let j = choose|j: int| 0 <= j < o[n]@.len() && o[n]@[j] == mu@[n]@[k];
                    assert(is_place(*w, o[n]@[j] as int));
                }
            } else {
                assert(mu@[n] == o[n]);
            }
        }
        assert forall|n: int| 0 <= n < mu@.len() implies sorted(#[trigger] mu@[n]@) by {
            if n != p {
                assert(mu@[n] == o[n]);
            }
        }
        assert forall|a: int, y: usize|
            0 <= a < w.nodes && #[trigger] o[a]@.contains(y) implies mu@[a]@.contains(y) by {
            if a != p {
                assert(mu@[a] == o[a]);
            }
        }
    }
}

/// The mutated places of each node: `mutates_at` with the rule of the effects.
fn build_muts(w: &WFacts) -> (mu: Vec<Vec<usize>>)
    requires
        s_wf(*w),
    ensures
        muts_ok(*w, mu@),
        forall|n: int, m: int| 0 <= n < w.nodes && #[trigger] s_mutates_at(*w, n, m) ==> mu@[n]@.contains(m as usize),
{
    let mut mu: Vec<Vec<usize>> = empty_rows(w.nodes);
    let mut k: usize = 0;
    while k < w.mutates_at.len()
        invariant
            s_wf(*w),
            k <= w.mutates_at@.len(),
            muts_ok(*w, mu@),
            forall|j: int|
                0 <= j < k ==> mu@[(#[trigger] w.mutates_at@[j]).0 as int]@.contains(w.mutates_at@[j].1),
        decreases w.mutates_at@.len() - k,
    {
        let (p, m) = w.mutates_at[k];
        proof {
            assert(w.mutates_at@[k as int].0 < w.nodes);
            assert(rel(w.mutates_at@, p as int, m as int));
        }
        let ghost o = mu@;
        add_mut(w, &mut mu, p, m);
        proof {
            assert forall|j: int|
                0 <= j < k + 1 implies mu@[(#[trigger] w.mutates_at@[j]).0 as int]@.contains(w.mutates_at@[j].1) by {
                if j < k {
                    assert(o[w.mutates_at@[j].0 as int]@.contains(w.mutates_at@[j].1));
                }
            }
        }
        k += 1;
    }
    let fp = by_first(&w.footprint, w.caps, Ghost(w.places@.len() as int));
    let mut k: usize = 0;
    while k < w.performs_at.len()
        invariant
            s_wf(*w),
            k <= w.performs_at@.len(),
            muts_ok(*w, mu@),
            fp@.len() == w.caps,
            forall|a: int, j: int|
                0 <= a < w.caps && 0 <= j < fp@[a]@.len() ==> #[trigger] fp@[a]@[j] < w.places@.len() && rel(
                    w.footprint@,
                    a,
                    fp@[a]@[j] as int,
                ),
            forall|a: int, b: int| #[trigger] rel(w.footprint@, a, b) ==> fp@[a]@.contains(b as usize),
            forall|j: int|
                0 <= j < w.mutates_at@.len() ==> mu@[(#[trigger] w.mutates_at@[j]).0 as int]@.contains(
                    w.mutates_at@[j].1,
                ),
            forall|j: int, m: int|
                0 <= j < k && #[trigger] rel(w.footprint@, w.performs_at@[j].1 as int, m) ==> mu@[w.performs_at@[j].0 as int]@.contains(
                    m as usize,
                ),
        decreases w.performs_at@.len() - k,
    {
        let (p, c) = w.performs_at[k];
        proof {
            assert(w.performs_at@[k as int].0 < w.nodes && w.performs_at@[k as int].1 < w.caps);
        }
        let mut i: usize = 0;
        while i < fp[c].len()
            invariant
                s_wf(*w),
                k < w.performs_at@.len(),
                (p, c) == w.performs_at@[k as int],
                p < w.nodes,
                c < w.caps,
                i <= fp@[c as int]@.len(),
                muts_ok(*w, mu@),
                fp@.len() == w.caps,
                forall|a: int, j: int|
                    0 <= a < w.caps && 0 <= j < fp@[a]@.len() ==> #[trigger] fp@[a]@[j] < w.places@.len()
                        && rel(w.footprint@, a, fp@[a]@[j] as int),
                forall|j: int|
                    0 <= j < w.mutates_at@.len() ==> mu@[(#[trigger] w.mutates_at@[j]).0 as int]@.contains(
                        w.mutates_at@[j].1,
                    ),
                forall|j: int, m: int|
                    0 <= j < k && #[trigger] rel(w.footprint@, w.performs_at@[j].1 as int, m) ==> mu@[w.performs_at@[j].0 as int]@.contains(
                        m as usize,
                    ),
                forall|j: int| 0 <= j < i ==> mu@[p as int]@.contains(#[trigger] fp@[c as int]@[j]),
            decreases fp@[c as int]@.len() - i,
        {
            let x = fp[c][i];
            proof {
                assert(rel(w.performs_at@, p as int, c as int));
                assert(rel(w.footprint@, c as int, x as int));
                assert(s_mutates_at(*w, p as int, x as int));
            }
            let ghost o = mu@;
            add_mut(w, &mut mu, p, x);
            proof {
                assert forall|j: int|
                    0 <= j < w.mutates_at@.len() implies mu@[(#[trigger] w.mutates_at@[j]).0 as int]@.contains(
                        w.mutates_at@[j].1,
                    ) by {
                    assert(o[w.mutates_at@[j].0 as int]@.contains(w.mutates_at@[j].1));
                }
                assert forall|j: int, m: int|
                    0 <= j < k && #[trigger] rel(w.footprint@, w.performs_at@[j].1 as int, m) implies mu@[w.performs_at@[j].0 as int]@.contains(
                        m as usize,
                    ) by {
                    assert(w.performs_at@[j].0 < w.nodes);
                    assert(o[w.performs_at@[j].0 as int]@.contains(m as usize));
                }
                assert forall|j: int| 0 <= j < i + 1 implies mu@[p as int]@.contains(#[trigger] fp@[c as int]@[j]) by {
                    if j < i {
                        assert(o[p as int]@.contains(fp@[c as int]@[j]));
                    }
                }
            }
            i += 1;
        }
        proof {
            assert forall|j: int, m: int|
                0 <= j < k + 1 && #[trigger] rel(w.footprint@, w.performs_at@[j].1 as int, m) implies mu@[w.performs_at@[j].0 as int]@.contains(
                    m as usize,
                ) by {
                if j == k {
                    assert(fp@[c as int]@.contains(m as usize));
                    let i2 = choose|i2: int| 0 <= i2 < fp@[c as int]@.len() && fp@[c as int]@[i2] == m as usize;
                    assert(mu@[p as int]@.contains(fp@[c as int]@[i2]));
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|n: int, m: int|
            0 <= n < w.nodes && #[trigger] s_mutates_at(*w, n, m) implies mu@[n]@.contains(m as usize) by {
            if rel(w.mutates_at@, n, m) {
                let j = choose|j: int|
                    0 <= j < w.mutates_at@.len() && (#[trigger] w.mutates_at@[j]).0 as int == n
                        && w.mutates_at@[j].1 as int == m;
                assert(mu@[w.mutates_at@[j].0 as int]@.contains(w.mutates_at@[j].1));
            } else {
                let c = choose|c: int| #[trigger] rel(w.performs_at@, n, c) && rel(w.footprint@, c, m);
                let j = choose|j: int|
                    0 <= j < w.performs_at@.len() && (#[trigger] w.performs_at@[j]).0 as int == n
                        && w.performs_at@[j].1 as int == c;
                assert(rel(w.footprint@, w.performs_at@[j].1 as int, m));
            }
        }
    }
    mu
}

/// Adds the free `e` to row `n`.
#[allow(unused_variables)]
fn push_free(w: &WFacts, fr: &mut Vec<Vec<WFree>>, n: usize, e: WFree)
    requires
        frees_ok(*w, old(fr)@),
        n < w.nodes,
        free_ok(*w, n as int, e),
    ensures
        frees_ok(*w, final(fr)@),
        has_free(final(fr)@, n as int, e.place as int),
        e.cause is MovePart ==> has_part(final(fr)@, n as int, e.place as int),
        forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_free(old(fr)@, a, m) ==> has_free(final(fr)@, a, m),
        forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_part(old(fr)@, a, m) ==> has_part(final(fr)@, a, m),
{
    let ghost o = fr@;
    fr[n].push(e);
    proof {
        let f = fr@;
        assert(f[n as int]@[o[n as int]@.len() as int] == e);
        assert forall|a: int, j: int|
            0 <= a < f.len() && 0 <= j < f[a]@.len() implies free_ok(*w, a, #[trigger] f[a]@[j]) by {
            if a != n || j < o[a]@.len() {
                assert(f[a]@[j] == o[a]@[j]);
            }
        }
        assert forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_free(o, a, m) implies has_free(f, a, m) by {
            let j = choose|j: int| 0 <= j < o[a]@.len() && (#[trigger] o[a]@[j]).place as int == m;
            assert(f[a]@[j] == o[a]@[j]);
        }
        assert forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_part(o, a, m) implies has_part(f, a, m) by {
            let j = choose|j: int|
                0 <= j < o[a]@.len() && (#[trigger] o[a]@[j]).place as int == m && o[a]@[j].cause is MovePart;
            assert(f[a]@[j] == o[a]@[j]);
        }
    }
}

/// `part_moved_at(V, P)`. `mp` lists the moved parts of each node, `owned`
/// the root places of each variable.
#[verifier::loop_isolation(false)]
fn part_moved(w: &WFacts, mp: &Vec<Vec<usize>>, owned: &Vec<Vec<usize>>, v: usize, p: usize) -> (r: bool)
    requires
        s_wf(*w),
        v < w.vars,
        p < w.nodes,
        mp@.len() == w.nodes,
        forall|b: int, k: int|
            0 <= b < w.nodes && 0 <= k < mp@[b]@.len() ==> #[trigger] mp@[b]@[k] < w.places@.len() && rel(
                w.moved_part@,
                mp@[b]@[k] as int,
                b,
            ),
        forall|a: int, b: int| #[trigger] rel(w.moved_part@, a, b) ==> mp@[b]@.contains(a as usize),
        owned@.len() == w.vars,
        forall|b: int, k: int|
            0 <= b < w.vars && 0 <= k < owned@[b]@.len() ==> #[trigger] owned@[b]@[k] < w.places@.len() && rel(
                w.owner@,
                owned@[b]@[k] as int,
                b,
            ),
        forall|a: int, b: int| #[trigger] rel(w.owner@, a, b) ==> owned@[b]@.contains(a as usize),
    ensures
        r == s_part_moved_at(*w, v as int, p as int),
{
    let ms = &mp[p];
    let rs = &owned[v];
    let mut i: usize = 0;
    while i < ms.len()
        invariant
            s_wf(*w),
            *ms == mp@[p as int],
            *rs == owned@[v as int],
            i <= ms@.len(),
            forall|i2: int, j2: int|
                0 <= i2 < i && 0 <= j2 < rs@.len() ==> !s_prefix(*w, #[trigger] rs@[j2] as int, #[trigger] ms@[i2] as int),
            forall|k: int| 0 <= k < ms@.len() ==> #[trigger] ms@[k] < w.places@.len(),
            forall|k: int| 0 <= k < rs@.len() ==> #[trigger] rs@[k] < w.places@.len(),
            forall|k: int| 0 <= k < ms@.len() ==> rel(w.moved_part@, #[trigger] ms@[k] as int, p as int),
            forall|k: int| 0 <= k < rs@.len() ==> rel(w.owner@, #[trigger] rs@[k] as int, v as int),
        decreases ms@.len() - i,
    {
        let mut j: usize = 0;
        while j < rs.len()
            invariant
                s_wf(*w),
                i < ms@.len(),
                j <= rs@.len(),
                forall|i2: int, j2: int|
                    0 <= i2 < i && 0 <= j2 < rs@.len() ==> !s_prefix(*w, #[trigger] rs@[j2] as int, #[trigger] ms@[i2] as int),
                forall|j2: int| 0 <= j2 < j ==> !s_prefix(*w, #[trigger] rs@[j2] as int, ms@[i as int] as int),
                forall|k: int| 0 <= k < ms@.len() ==> #[trigger] ms@[k] < w.places@.len(),
                forall|k: int| 0 <= k < rs@.len() ==> #[trigger] rs@[k] < w.places@.len(),
            decreases rs@.len() - j,
        {
            if prefix_x(w, rs[j], ms[i]) {
                proof {
                    assert(rel(w.moved_part@, ms@[i as int] as int, p as int));
                    assert(rel(w.owner@, rs@[j as int] as int, v as int));
                    assert(s_moved_part(*w, ms@[i as int] as int, p as int) && s_owner(*w, rs@[j as int] as int, v as int));
                }
                return true;
            }
            j += 1;
        }
        i += 1;
    }
    proof {
        if s_part_moved_at(*w, v as int, p as int) {
            let (m, root) = choose|m: int, root: int|
                #[trigger] s_moved_part(*w, m, p as int) && #[trigger] s_owner(*w, root, v as int) && s_prefix(*w, root, m);
            assert(mp@[p as int]@.contains(m as usize));
            assert(owned@[v as int]@.contains(root as usize));
            let i2 = choose|i2: int| 0 <= i2 < ms@.len() && ms@[i2] == m as usize;
            let j2 = choose|j2: int| 0 <= j2 < rs@.len() && rs@[j2] == root as usize;
            assert(!s_prefix(*w, rs@[j2] as int, ms@[i2] as int));
        }
    }
    false
}

/// The kind of a free of an owner: a move (0), the end of the scope (1) or
/// an abort path (2).
pub open spec fn owner_cause(kind: u8, v: usize) -> WCause {
    if kind == 0 {
        WCause::Move(v)
    } else if kind == 1 {
        WCause::ScopeEnd(v)
    } else {
        WCause::Unwound(v)
    }
}

/// Adds the frees of the owners for the pairs `(V, P)` of `r`: each root
/// place of `V` at `P`. For a move (`kind == 0`) only if no part of `V` moves at `P`.
#[verifier::loop_isolation(false)]
fn owner_frees(
    w: &WFacts,
    fr: &mut Vec<Vec<WFree>>,
    r: &Vec<(usize, usize)>,
    kind: u8,
    mp: &Vec<Vec<usize>>,
    owned: &Vec<Vec<usize>>,
)
    requires
        s_wf(*w),
        frees_ok(*w, old(fr)@),
        rel_in(r@, w.vars as int, w.nodes as int),
        kind <= 2,
        forall|v: int, p: int, root: int|
            #[trigger] rel(r@, v, p) && #[trigger] s_owner(*w, root, v) && (kind != 0 || !s_part_moved_at(*w, v, p))
                ==> s_frees_at(*w, p, root),
        mp@.len() == w.nodes,
        forall|b: int, k: int|
            0 <= b < w.nodes && 0 <= k < mp@[b]@.len() ==> #[trigger] mp@[b]@[k] < w.places@.len() && rel(
                w.moved_part@,
                mp@[b]@[k] as int,
                b,
            ),
        forall|a: int, b: int| #[trigger] rel(w.moved_part@, a, b) ==> mp@[b]@.contains(a as usize),
        owned@.len() == w.vars,
        forall|b: int, k: int|
            0 <= b < w.vars && 0 <= k < owned@[b]@.len() ==> #[trigger] owned@[b]@[k] < w.places@.len() && rel(
                w.owner@,
                owned@[b]@[k] as int,
                b,
            ),
        forall|a: int, b: int| #[trigger] rel(w.owner@, a, b) ==> owned@[b]@.contains(a as usize),
    ensures
        frees_ok(*w, final(fr)@),
        forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_free(old(fr)@, a, m) ==> has_free(final(fr)@, a, m),
        forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_part(old(fr)@, a, m) ==> has_part(final(fr)@, a, m),
        forall|v: int, p: int, root: int|
            #[trigger] rel(r@, v, p) && #[trigger] s_owner(*w, root, v) && (kind != 0 || !s_part_moved_at(*w, v, p))
                ==> has_free(final(fr)@, p, root),
{
    let ghost o = fr@;
    let mut k: usize = 0;
    while k < r.len()
        invariant
            s_wf(*w),
            k <= r@.len(),
            frees_ok(*w, fr@),
            rel_in(r@, w.vars as int, w.nodes as int),
            forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_free(o, a, m) ==> has_free(fr@, a, m),
            forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_part(o, a, m) ==> has_part(fr@, a, m),
            forall|j: int, root: int|
                0 <= j < k && #[trigger] s_owner(*w, root, r@[j].0 as int) && (kind != 0 || !s_part_moved_at(
                    *w,
                    r@[j].0 as int,
                    r@[j].1 as int,
                )) ==> has_free(fr@, r@[j].1 as int, root),
        decreases r@.len() - k,
    {
        let (v, p) = r[k];
        proof {
            assert(r@[k as int].0 < w.vars && r@[k as int].1 < w.nodes);
            assert(rel(r@, v as int, p as int));
        }
        let go = if kind == 0 {
            !part_moved(w, mp, owned, v, p)
        } else {
            true
        };
        if go {
            let rs = &owned[v];
            let mut i: usize = 0;
            while i < rs.len()
                invariant
                    s_wf(*w),
                    k < r@.len(),
                    (v, p) == r@[k as int],
                    v < w.vars,
                    p < w.nodes,
                    rel(r@, v as int, p as int),
                    kind != 0 || !s_part_moved_at(*w, v as int, p as int),
                    *rs == owned@[v as int],
                    i <= rs@.len(),
                    frees_ok(*w, fr@),
                    forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_free(o, a, m) ==> has_free(fr@, a, m),
                    forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_part(o, a, m) ==> has_part(fr@, a, m),
                    forall|j: int, root: int|
                        0 <= j < k && #[trigger] s_owner(*w, root, r@[j].0 as int) && (kind != 0
                            || !s_part_moved_at(*w, r@[j].0 as int, r@[j].1 as int)) ==> has_free(
                            fr@,
                            r@[j].1 as int,
                            root,
                        ),
                    forall|i2: int| 0 <= i2 < i ==> has_free(fr@, p as int, #[trigger] rs@[i2] as int),
                decreases rs@.len() - i,
            {
                let root = rs[i];
                let cause = if kind == 0 {
                    WCause::Move(v)
                } else if kind == 1 {
                    WCause::ScopeEnd(v)
                } else {
                    WCause::Unwound(v)
                };
                proof {
                    assert(rel(w.owner@, root as int, v as int));
                    assert(s_owner(*w, root as int, v as int));
                    assert(s_frees_at(*w, p as int, root as int));
                }
                let ghost before = fr@;
                push_free(w, fr, p, WFree { place: root, cause });
                proof {
                    assert forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_free(o, a, m) implies has_free(fr@, a, m) by {
                        assert(has_free(before, a, m));
                    }
                    assert forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_part(o, a, m) implies has_part(fr@, a, m) by {
                        assert(has_part(before, a, m));
                    }
                    assert forall|j: int, root2: int|
                        0 <= j < k && #[trigger] s_owner(*w, root2, r@[j].0 as int) && (kind != 0
                            || !s_part_moved_at(*w, r@[j].0 as int, r@[j].1 as int)) implies has_free(
                            fr@,
                            r@[j].1 as int,
                            root2,
                        ) by {
                        assert(r@[j].1 < w.nodes);
                        assert(has_free(before, r@[j].1 as int, root2));
                    }
                    assert forall|i2: int| 0 <= i2 < i + 1 implies has_free(fr@, p as int, #[trigger] rs@[i2] as int) by {
                        if i2 < i {
                            assert(has_free(before, p as int, rs@[i2] as int));
                        }
                    }
                }
                i += 1;
            }
            proof {
                assert forall|j: int, root: int|
                    0 <= j < k + 1 && #[trigger] s_owner(*w, root, r@[j].0 as int) && (kind != 0
                        || !s_part_moved_at(*w, r@[j].0 as int, r@[j].1 as int)) implies has_free(
                        fr@,
                        r@[j].1 as int,
                        root,
                    ) by {
                    if j == k {
                        assert(rel(w.owner@, root, v as int));
                        assert(owned@[v as int]@.contains(root as usize));
                        let i2 = choose|i2: int| 0 <= i2 < rs@.len() && rs@[i2] == root as usize;
                        assert(has_free(fr@, p as int, rs@[i2] as int));
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|v: int, p: int, root: int|
            #[trigger] rel(r@, v, p) && #[trigger] s_owner(*w, root, v) && (kind != 0 || !s_part_moved_at(*w, v, p))
                implies has_free(fr@, p, root) by {
            let j = choose|j: int| 0 <= j < r@.len() && (#[trigger] r@[j]).0 as int == v && r@[j].1 as int == p;
            assert(s_owner(*w, root, r@[j].0 as int));
        }
    }
}

/// The frees of each node (`frees_at`), with their causes, in the order of
/// the checker: the moved parts, the releases, the moves, the ends of scope
/// and the abort paths.
#[verifier::loop_isolation(false)]
fn build_frees(w: &WFacts) -> (fr: Vec<Vec<WFree>>)
    requires
        s_wf(*w),
    ensures
        frees_ok(*w, fr@),
        forall|n: int, m: int| 0 <= n < w.nodes && #[trigger] s_frees_at(*w, n, m) ==> has_free(fr@, n, m),
        forall|n: int, m: int| 0 <= n < w.nodes && #[trigger] s_moved_part(*w, m, n) ==> has_part(fr@, n, m),
{
    let owned = by_second(&w.owner, w.vars, Ghost(w.places@.len() as int));
    let mp = by_second(&w.moved_part, w.nodes, Ghost(w.places@.len() as int));
    let mut fr: Vec<Vec<WFree>> = empty_rows(w.nodes);
    let mut k: usize = 0;
    while k < w.moved_part.len()
        invariant
            k <= w.moved_part@.len(),
            frees_ok(*w, fr@),
            forall|j: int|
                0 <= j < k ==> has_part(fr@, (#[trigger] w.moved_part@[j]).1 as int, w.moved_part@[j].0 as int),
        decreases w.moved_part@.len() - k,
    {
        let (m, p) = w.moved_part[k];
        proof {
            assert(w.moved_part@[k as int].1 < w.nodes);
            assert(rel(w.moved_part@, m as int, p as int));
            assert(s_moved_part(*w, m as int, p as int));
        }
        let ghost before = fr@;
        push_free(w, &mut fr, p, WFree { place: m, cause: WCause::MovePart(m) });
        proof {
            assert forall|j: int|
                0 <= j < k + 1 implies has_part(fr@, (#[trigger] w.moved_part@[j]).1 as int, w.moved_part@[j].0 as int) by {
                if j < k {
                    assert(w.moved_part@[j].1 < w.nodes);
                    assert(has_part(before, w.moved_part@[j].1 as int, w.moved_part@[j].0 as int));
                }
            }
        }
        k += 1;
    }
    let ghost parts = fr@;
    let mut k: usize = 0;
    while k < w.releases_at.len()
        invariant
            k <= w.releases_at@.len(),
            frees_ok(*w, fr@),
            forall|a: int, m: int| 0 <= a < w.nodes && #[trigger] has_part(parts, a, m) ==> has_part(fr@, a, m),
            forall|j: int|
                0 <= j < k ==> has_free(fr@, (#[trigger] w.releases_at@[j]).0 as int, w.releases_at@[j].1 as int),
        decreases w.releases_at@.len() - k,
    {
        let (p, m) = w.releases_at[k];
        proof {
            assert(w.releases_at@[k as int].0 < w.nodes);
            assert(rel(w.releases_at@, p as int, m as int));
        }
        let ghost before = fr@;
        push_free(w, &mut fr, p, WFree { place: m, cause: WCause::Release(m) });
        proof {
            assert forall|a: int, m2: int| 0 <= a < w.nodes && #[trigger] has_part(parts, a, m2) implies has_part(fr@, a, m2) by {
                assert(has_part(before, a, m2));
            }
            assert forall|j: int|
                0 <= j < k + 1 implies has_free(fr@, (#[trigger] w.releases_at@[j]).0 as int, w.releases_at@[j].1 as int) by {
                if j < k {
                    assert(w.releases_at@[j].0 < w.nodes);
                    assert(has_free(before, w.releases_at@[j].0 as int, w.releases_at@[j].1 as int));
                }
            }
        }
        k += 1;
    }
    let ghost f2 = fr@;
    owner_frees(w, &mut fr, &w.moved_at, 0, &mp, &owned);
    let ghost f3 = fr@;
    owner_frees(w, &mut fr, &w.scope_end, 1, &mp, &owned);
    let ghost f4 = fr@;
    owner_frees(w, &mut fr, &w.unwound_at, 2, &mp, &owned);
    proof {
        assert forall|n: int, m: int| 0 <= n < w.nodes && #[trigger] s_moved_part(*w, m, n) implies has_part(fr@, n, m) by {
            let j = choose|j: int| 0 <= j < w.moved_part@.len() && (#[trigger] w.moved_part@[j]).0 as int == m
                && w.moved_part@[j].1 as int == n;
            assert(has_part(parts, n, m));
            assert(has_part(f2, n, m));
            assert(has_part(f3, n, m));
            assert(has_part(f4, n, m));
        }
        assert forall|n: int, m: int| 0 <= n < w.nodes && #[trigger] s_frees_at(*w, n, m) implies has_free(fr@, n, m) by {
            if s_moved_part(*w, m, n) {
                let j = choose|j: int|
                    0 <= j < fr@[n]@.len() && (#[trigger] fr@[n]@[j]).place as int == m && fr@[n]@[j].cause is MovePart;
                assert(fr@[n]@[j].place as int == m);
            } else if exists|v: int|
                #[trigger] s_owner(*w, m, v) && rel(w.moved_at@, v, n) && !s_part_moved_at(*w, v, n) {
                let v = choose|v: int|
                    #[trigger] s_owner(*w, m, v) && rel(w.moved_at@, v, n) && !s_part_moved_at(*w, v, n);
                assert(has_free(f3, n, m));
                assert(has_free(f4, n, m));
            } else if exists|v: int| #[trigger] s_owner(*w, m, v) && rel(w.scope_end@, v, n) {
                let v = choose|v: int| #[trigger] s_owner(*w, m, v) && rel(w.scope_end@, v, n);
                assert(has_free(f4, n, m));
            } else if exists|v: int| #[trigger] s_owner(*w, m, v) && rel(w.unwound_at@, v, n) {
                let v = choose|v: int| #[trigger] s_owner(*w, m, v) && rel(w.unwound_at@, v, n);
            } else {
                let j = choose|j: int| 0 <= j < w.releases_at@.len() && (#[trigger] w.releases_at@[j]).0 as int == n
                    && w.releases_at@[j].1 as int == m;
                assert(has_free(f2, n, m));
                assert(has_free(f3, n, m));
                assert(has_free(f4, n, m));
            }
        }
    }
    fr
}

/// The changer rows are sorted, below `lim`, and each node in row `r`
/// changes root `r`.
pub open spec fn changers_ok(
    w: WFacts,
    mu: Seq<Vec<usize>>,
    le: Seq<Vec<usize>>,
    fr: Seq<Vec<WFree>>,
    ch: Seq<Vec<usize>>,
    lim: int,
) -> bool {
    &&& ch.len() == w.roots
    &&& forall|r: int| 0 <= r < w.roots ==> sorted(#[trigger] ch[r]@)
    &&& forall|r: int, k: int|
        0 <= r < w.roots && 0 <= k < ch[r]@.len() ==> #[trigger] ch[r]@[k] < lim && s_changes(
            w,
            mu,
            le,
            fr,
            ch[r]@[k] as int,
            r,
        )
}

/// Adds node `n` to row `r`, if it is not the last node of the row.
#[allow(unused_variables)]
fn add_changer(
    w: &WFacts,
    ch: &mut Vec<Vec<usize>>,
    r: usize,
    n: usize,
    mu: Ghost<Seq<Vec<usize>>>,
    le: Ghost<Seq<Vec<usize>>>,
    fr: Ghost<Seq<Vec<WFree>>>,
)
    requires
        changers_ok(*w, mu@, le@, fr@, old(ch)@, n + 1),
        forall|r2: int, k: int|
            0 <= r2 < w.roots && 0 <= k < old(ch)@[r2]@.len() && #[trigger] old(ch)@[r2]@[k] == n ==> k
                == old(ch)@[r2]@.len() - 1,
        r < w.roots,
        s_changes(*w, mu@, le@, fr@, n as int, r as int),
    ensures
        changers_ok(*w, mu@, le@, fr@, final(ch)@, n + 1),
        forall|r2: int, k: int|
            0 <= r2 < w.roots && 0 <= k < final(ch)@[r2]@.len() && #[trigger] final(ch)@[r2]@[k] == n ==> k
                == final(ch)@[r2]@.len() - 1,
        final(ch)@[r as int]@.contains(n),
        forall|r2: int, y: usize| 0 <= r2 < w.roots && #[trigger] old(ch)@[r2]@.contains(y) ==> final(ch)@[r2]@.contains(y),
{
    let len = ch[r].len();
    if len > 0 && ch[r][len - 1] == n {
        return;
    }
    let ghost o = ch@;
    proof {
        assert forall|k: int| 0 <= k < len implies #[trigger] o[r as int]@[k] < n by {
            assert(o[r as int]@[k] < n + 1);
            if o[r as int]@[k] == n {
                assert(k == len - 1);
            }
        }
    }
    ch[r].push(n);
    proof {
        let c = ch@;
        assert(c[r as int]@[len as int] == n);
        assert forall|r2: int| 0 <= r2 < w.roots implies sorted(#[trigger] c[r2]@) by {
            if r2 != r {
                assert(c[r2] == o[r2]);
            } else {
                assert(sorted(o[r2]@));
            }
        }
        assert forall|r2: int, k: int|
            0 <= r2 < w.roots && 0 <= k < c[r2]@.len() implies #[trigger] c[r2]@[k] < n + 1 && s_changes(
                *w,
                mu@,
                le@,
                fr@,
                c[r2]@[k] as int,
                r2,
            ) by {
            if r2 != r || k < len {
                assert(c[r2]@[k] == o[r2]@[k]);
            }
        }
        assert forall|r2: int, k: int|
            0 <= r2 < w.roots && 0 <= k < c[r2]@.len() && #[trigger] c[r2]@[k] == n implies k == c[r2]@.len() - 1 by {
            if r2 != r {
                assert(c[r2] == o[r2]);
                assert(o[r2]@[k] == n);
            } else if k < len {
                assert(o[r2]@[k] == c[r2]@[k]);
            }
        }
        assert forall|r2: int, y: usize| 0 <= r2 < w.roots && #[trigger] o[r2]@.contains(y) implies c[r2]@.contains(y) by {
            let k = choose|k: int| 0 <= k < o[r2]@.len() && o[r2]@[k] == y;
            if r2 != r {
                assert(c[r2] == o[r2]);
            } else {
                assert(c[r2]@[k] == y);
            }
        }
    }
}

/// The nodes that change a place of each root, in increasing order.
#[verifier::loop_isolation(false)]
fn build_changers(w: &WFacts, mu: &Vec<Vec<usize>>, le: &Vec<Vec<usize>>, fr: &Vec<Vec<WFree>>) -> (ch: Vec<Vec<usize>>)
    requires
        s_wf(*w),
        mu@.len() == w.nodes,
        le@.len() == w.nodes,
        fr@.len() == w.nodes,
        forall|n: int, k: int| 0 <= n < w.nodes && 0 <= k < mu@[n]@.len() ==> is_place(*w, #[trigger] mu@[n]@[k] as int),
        forall|n: int, k: int| 0 <= n < w.nodes && 0 <= k < le@[n]@.len() ==> is_place(*w, #[trigger] le@[n]@[k] as int),
        forall|n: int, k: int|
            0 <= n < w.nodes && 0 <= k < fr@[n]@.len() ==> is_place(*w, (#[trigger] fr@[n]@[k]).place as int),
    ensures
        changers_ok(*w, mu@, le@, fr@, ch@, w.nodes as int),
        forall|n: int, r: int|
            0 <= n < w.nodes && 0 <= r < w.roots && #[trigger] s_changes(*w, mu@, le@, fr@, n, r) ==> ch@[r]@.contains(
                n as usize,
            ),
{
    let mut ch: Vec<Vec<usize>> = empty_rows(w.roots);
    let mut n: usize = 0;
    while n < w.nodes
        invariant
            n <= w.nodes,
            changers_ok(*w, mu@, le@, fr@, ch@, n as int),
            forall|n2: int, r: int|
                0 <= n2 < n && 0 <= r < w.roots && #[trigger] s_changes(*w, mu@, le@, fr@, n2, r) ==> ch@[r]@.contains(
                    n2 as usize,
                ),
        decreases w.nodes - n,
    {
        proof {
            assert forall|r2: int, k: int|
                0 <= r2 < w.roots && 0 <= k < ch@[r2]@.len() && #[trigger] ch@[r2]@[k] == n implies k
                    == ch@[r2]@.len() - 1 by {}
        }
        let ghost start = ch@;
        let mut k: usize = 0;
        while k < mu[n].len()
            invariant
                k <= mu@[n as int]@.len(),
                changers_ok(*w, mu@, le@, fr@, ch@, n + 1),
                forall|r2: int, j: int|
                    0 <= r2 < w.roots && 0 <= j < ch@[r2]@.len() && #[trigger] ch@[r2]@[j] == n ==> j
                        == ch@[r2]@.len() - 1,
                forall|r2: int, y: usize| 0 <= r2 < w.roots && #[trigger] start[r2]@.contains(y) ==> ch@[r2]@.contains(y),
                forall|j: int| 0 <= j < k ==> ch@[rt(*w, #[trigger] mu@[n as int]@[j] as int)]@.contains(n),
            decreases mu@[n as int]@.len() - k,
        {
            let r = w.places[mu[n][k]].root;
            proof {
                assert(is_place(*w, mu@[n as int]@[k as int] as int));
                assert(s_place_wf(*w, mu@[n as int]@[k as int] as int));
            }
            let ghost before = ch@;
            add_changer(w, &mut ch, r, n, Ghost(mu@), Ghost(le@), Ghost(fr@));
            proof {
                assert forall|j: int| 0 <= j < k + 1 implies ch@[rt(*w, #[trigger] mu@[n as int]@[j] as int)]@.contains(n) by {
                    if j < k {
                        assert(is_place(*w, mu@[n as int]@[j] as int));
                        assert(s_place_wf(*w, mu@[n as int]@[j] as int));
                        assert(before[rt(*w, mu@[n as int]@[j] as int)]@.contains(n));
                    }
                }
            }
            k += 1;
        }
        let ghost s2 = ch@;
        let mut k: usize = 0;
        while k < le[n].len()
            invariant
                k <= le@[n as int]@.len(),
                changers_ok(*w, mu@, le@, fr@, ch@, n + 1),
                forall|r2: int, j: int|
                    0 <= r2 < w.roots && 0 <= j < ch@[r2]@.len() && #[trigger] ch@[r2]@[j] == n ==> j
                        == ch@[r2]@.len() - 1,
                forall|r2: int, y: usize| 0 <= r2 < w.roots && #[trigger] s2[r2]@.contains(y) ==> ch@[r2]@.contains(y),
                forall|j: int| 0 <= j < k ==> ch@[rt(*w, #[trigger] le@[n as int]@[j] as int)]@.contains(n),
            decreases le@[n as int]@.len() - k,
        {
            let r = w.places[le[n][k]].root;
            proof {
                assert(is_place(*w, le@[n as int]@[k as int] as int));
                assert(s_place_wf(*w, le@[n as int]@[k as int] as int));
            }
            let ghost before = ch@;
            add_changer(w, &mut ch, r, n, Ghost(mu@), Ghost(le@), Ghost(fr@));
            proof {
                assert forall|j: int| 0 <= j < k + 1 implies ch@[rt(*w, #[trigger] le@[n as int]@[j] as int)]@.contains(n) by {
                    if j < k {
                        assert(is_place(*w, le@[n as int]@[j] as int));
                        assert(s_place_wf(*w, le@[n as int]@[j] as int));
                        assert(before[rt(*w, le@[n as int]@[j] as int)]@.contains(n));
                    }
                }
            }
            k += 1;
        }
        let ghost s3 = ch@;
        let mut k: usize = 0;
        while k < fr[n].len()
            invariant
                k <= fr@[n as int]@.len(),
                changers_ok(*w, mu@, le@, fr@, ch@, n + 1),
                forall|r2: int, j: int|
                    0 <= r2 < w.roots && 0 <= j < ch@[r2]@.len() && #[trigger] ch@[r2]@[j] == n ==> j
                        == ch@[r2]@.len() - 1,
                forall|r2: int, y: usize| 0 <= r2 < w.roots && #[trigger] s3[r2]@.contains(y) ==> ch@[r2]@.contains(y),
                forall|j: int| 0 <= j < k ==> ch@[rt(*w, (#[trigger] fr@[n as int]@[j]).place as int)]@.contains(n),
            decreases fr@[n as int]@.len() - k,
        {
            let r = w.places[fr[n][k].place].root;
            proof {
                assert(is_place(*w, fr@[n as int]@[k as int].place as int));
                assert(s_place_wf(*w, fr@[n as int]@[k as int].place as int));
            }
            let ghost before = ch@;
            add_changer(w, &mut ch, r, n, Ghost(mu@), Ghost(le@), Ghost(fr@));
            proof {
                assert forall|j: int| 0 <= j < k + 1 implies ch@[rt(*w, (#[trigger] fr@[n as int]@[j]).place as int)]@.contains(n) by {
                    if j < k {
                        assert(is_place(*w, fr@[n as int]@[j].place as int));
                        assert(s_place_wf(*w, fr@[n as int]@[j].place as int));
                        assert(before[rt(*w, fr@[n as int]@[j].place as int)]@.contains(n));
                    }
                }
            }
            k += 1;
        }
        proof {
            assert forall|n2: int, r: int|
                0 <= n2 < n + 1 && 0 <= r < w.roots && #[trigger] s_changes(*w, mu@, le@, fr@, n2, r) implies ch@[r]@.contains(
                    n2 as usize,
                ) by {
                if n2 < n {
                    assert(start[r]@.contains(n2 as usize));
                    assert(s2[r]@.contains(n2 as usize));
                    assert(s3[r]@.contains(n2 as usize));
                } else {
                    if exists|k: int| 0 <= k < mu@[n2]@.len() && rt(*w, #[trigger] mu@[n2]@[k] as int) == r {
                        let k = choose|k: int| 0 <= k < mu@[n2]@.len() && rt(*w, #[trigger] mu@[n2]@[k] as int) == r;
                        assert(s2[rt(*w, mu@[n as int]@[k] as int)]@.contains(n));
                        assert(s3[r]@.contains(n));
                    } else if exists|k: int| 0 <= k < le@[n2]@.len() && rt(*w, #[trigger] le@[n2]@[k] as int) == r {
                        let k = choose|k: int| 0 <= k < le@[n2]@.len() && rt(*w, #[trigger] le@[n2]@[k] as int) == r;
                        assert(s3[rt(*w, le@[n as int]@[k] as int)]@.contains(n));
                    } else {
                        let k = choose|k: int| 0 <= k < fr@[n2]@.len() && rt(*w, (#[trigger] fr@[n2]@[k]).place as int) == r;
                        assert(ch@[rt(*w, fr@[n as int]@[k].place as int)]@.contains(n));
                    }
                }
            }
        }
        n += 1;
    }
    ch
}

impl W0301 {
    /// Checks the facts and builds the indexes. Returns `None` if the facts
    /// are not well formed (`s_wf`).
    pub fn new(facts: WFacts) -> (r: Option<Self>)
        ensures
            r is Some <==> s_wf(facts),
            r is Some ==> r->0.inv() && r->0.facts == facts,
    {
        if !check_wf(&facts) {
            return None;
        }
        let (outer, one) = build_outer_one(&facts);
        let muts = build_muts(&facts);
        let lends = by_first(&facts.lends_mut, facts.nodes, Ghost(facts.places@.len() as int));
        let frees = build_frees(&facts);
        let changers = build_changers(&facts, &muts, &lends, &frees);
        proof {
            assert forall|n: int, k: int|
                0 <= n < facts.nodes && 0 <= k < frees@[n]@.len() implies is_place(facts, (#[trigger] frees@[n]@[k]).place as int) by {
                assert(free_ok(facts, n, frees@[n]@[k]));
            }
        }
        Some(Self { facts, outer, one, muts, lends, frees, changers })
    }
}

// ---------------------------------------------------------------------------
// The questions of the checker
// ---------------------------------------------------------------------------

/// The exec form of the free rules for one free entry and a reference into `x`.
pub open spec fn s_entry_kills(w: WFacts, e: WFree, x: int) -> bool {
    let m = e.place as int;
    ||| s_prefix(w, m, x)
    ||| !s_same_one(w, m, x) && s_outer(w, x) is Some && s_overlaps(w, m, x)
    ||| e.cause is MovePart && s_overlaps(w, m, x)
}

/// Overlapping places have the same root.
pub proof fn lemma_overlaps_root(w: WFacts, a: int, b: int)
    requires
        s_wf(w),
        is_place(w, a),
        is_place(w, b),
        s_overlaps(w, a, b),
    ensures
        rt(w, a) == rt(w, b),
{
    lemma_overlaps(w, a, b);
    lemma_outer(w, a);
    lemma_outer(w, b);
    lemma_ovl0(w, a, b);
    lemma_ovl0(w, s_base(w, a), s_base(w, b));
}

/// The places of a change and a reference that it invalidates have the same root.
pub proof fn lemma_kills_root(w: WFacts, m: int, x: int)
    requires
        s_wf(w),
        is_place(w, m),
        is_place(w, x),
    ensures
        s_mut_kills_x(w, m, x) ==> rt(w, m) == rt(w, x),
        s_prefix(w, m, x) ==> rt(w, m) == rt(w, x),
        s_overlaps(w, m, x) ==> rt(w, m) == rt(w, x),
{
    lemma_rule3(w, m, x);
    lemma_prefix(w, m, x);
    if s_overlaps(w, m, x) {
        lemma_overlaps_root(w, m, x);
    }
    lemma_outer(w, m);
    if s_outer(w, m) is Some {
        lemma_strict_prefix(w, s_outer(w, m)->0 as int, x);
    }
}

/// A witness of node `x.node` for a reference into `ps`: the flags are exact.
pub open spec fn witness_ok(w: WFacts, ps: Seq<usize>, x: Witness) -> bool {
    &&& 0 <= x.node < w.nodes
    &&& (x.mutation is Some <==> s_mut_hit(w, ps, x.node as int))
    &&& (x.other is Some <==> (s_lend_hit(w, ps, x.node as int) || s_free_hit(w, ps, x.node as int)))
    &&& x.mutation is Some ==> in_ps(ps, (x.mutation->0).0 as int) && s_mutates_at(
        w,
        x.node as int,
        (x.mutation->0).1 as int,
    ) && s_mut_kills(w, (x.mutation->0).1 as int, (x.mutation->0).0 as int)
    &&& x.other is Some ==> in_ps(ps, (x.other->0).0 as int)
}

/// Each place of `ps` is a place of the facts.
pub open spec fn ps_ok(w: WFacts, ps: Seq<usize>) -> bool {
    forall|i: int| 0 <= i < ps.len() ==> #[trigger] ps[i] < w.places@.len()
}

/// The nodes of the witnesses, in order.
pub open spec fn nodes_of(out: Seq<Witness>) -> Seq<usize> {
    Seq::new(out.len(), |k: int| out[k].node)
}

/// `out` holds a witness for exactly the nodes of `nodes` that can be gen
/// nodes for a reference into `ps`, in the order of `nodes`.
pub open spec fn witnesses_exact(w: WFacts, ps: Seq<usize>, nodes: Seq<usize>, out: Seq<Witness>) -> bool {
    &&& forall|k: int| 0 <= k < out.len() ==> witness_ok(w, ps, #[trigger] out[k])
    &&& forall|k: int| 0 <= k < out.len() ==> s_any(w, ps, (#[trigger] out[k]).node as int)
    &&& forall|k: int| 0 <= k < out.len() ==> nodes.contains(#[trigger] out[k].node)
    &&& forall|i: int| 0 <= i < nodes.len() && s_any(w, ps, #[trigger] nodes[i] as int) ==> nodes_of(out).contains(nodes[i])
    &&& sorted(nodes) ==> sorted(nodes_of(out))
}

/// Merges two sorted lists into one sorted list with the elements of both.
fn merge(a: &Vec<usize>, b: &Vec<usize>) -> (c: Vec<usize>)
    requires
        sorted(a@),
        sorted(b@),
    ensures
        sorted(c@),
        forall|y: usize| #[trigger] c@.contains(y) <==> (a@.contains(y) || b@.contains(y)),
{
    let mut c: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < a.len() || j < b.len()
        invariant
            sorted(a@),
            sorted(b@),
            i <= a@.len(),
            j <= b@.len(),
            sorted(c@),
            forall|y: usize| #[trigger] c@.contains(y) <==> (a@.subrange(0, i as int).contains(y) || b@.subrange(
                0,
                j as int,
            ).contains(y)),
            c@.len() > 0 ==> (i < a@.len() ==> c@.last() < a@[i as int]) && (j < b@.len() ==> c@.last()
                < b@[j as int]),
        decreases a@.len() + b@.len() - i - j,
    {
        let ghost oc = c@;
        let ghost oi = i;
        let ghost oj = j;
        let x: usize;
        if j >= b.len() || (i < a.len() && a[i] < b[j]) {
            x = a[i];
            i += 1;
        } else if i >= a.len() || b[j] < a[i] {
            x = b[j];
            j += 1;
        } else {
            x = a[i];
            i += 1;
            j += 1;
        }
        c.push(x);
        proof {
            assert forall|p: int, q: int| 0 <= p < q < c@.len() implies c@[p] < c@[q] by {
                if q == c@.len() - 1 && p < q {
                    assert(oc.contains(oc[p]));
                    assert(c@[p] <= oc.last());
                    if p < oc.len() - 1 {
                        assert(oc[p] < oc.last());
                    }
                }
            }
            assert forall|y: usize| #[trigger] c@.contains(y) <==> (a@.subrange(0, i as int).contains(y)
                || b@.subrange(0, j as int).contains(y)) by {
                if c@.contains(y) {
                    let k = choose|k: int| 0 <= k < c@.len() && c@[k] == y;
                    if k < oc.len() {
                        assert(oc.contains(y));
                        if a@.subrange(0, oi as int).contains(y) {
                            let t = choose|t: int| 0 <= t < oi && a@.subrange(0, oi as int)[t] == y;
                            assert(a@.subrange(0, i as int)[t] == y);
                        } else {
                            let t = choose|t: int| 0 <= t < oj && b@.subrange(0, oj as int)[t] == y;
                            assert(b@.subrange(0, j as int)[t] == y);
                        }
                    } else if i > oi {
                        assert(a@.subrange(0, i as int)[oi as int] == y);
                    } else {
                        assert(b@.subrange(0, j as int)[oj as int] == y);
                    }
                }
                if a@.subrange(0, i as int).contains(y) {
                    let t = choose|t: int| 0 <= t < i && a@.subrange(0, i as int)[t] == y;
                    if t < oi {
                        assert(a@.subrange(0, oi as int)[t] == y);
                        assert(oc.contains(y));
                        let k = choose|k: int| 0 <= k < oc.len() && oc[k] == y;
                        assert(c@[k] == y);
                    } else {
                        assert(c@[oc.len() as int] == y);
                    }
                }
                if b@.subrange(0, j as int).contains(y) {
                    let t = choose|t: int| 0 <= t < j && b@.subrange(0, j as int)[t] == y;
                    if t < oj {
                        assert(b@.subrange(0, oj as int)[t] == y);
                        assert(oc.contains(y));
                        let k = choose|k: int| 0 <= k < oc.len() && oc[k] == y;
                        assert(c@[k] == y);
                    } else {
                        assert(c@[oc.len() as int] == y);
                    }
                }
            }
            if i < a@.len() {
                assert(a@[oi as int] < a@[i as int] || (i == oi));
            }
            if j < b@.len() {
                assert(b@[oj as int] < b@[j as int] || (j == oj));
            }
        }
    }
    proof {
        assert(a@.subrange(0, i as int) =~= a@);
        assert(b@.subrange(0, j as int) =~= b@);
    }
    c
}

/// Adds one to a counter of the work, up to the limit.
const fn bump(calls: &mut u64) {
    if *calls < u64::MAX {
        *calls += 1;
    }
}

impl W0301 {
    /// The count of places.
    pub fn places_len(&self) -> (r: usize)
        ensures
            r == self.facts.places@.len(),
    {
        self.facts.places.len()
    }

    /// The count of nodes.
    pub const fn nodes_len(&self) -> (r: usize)
        ensures
            r == self.facts.nodes,
    {
        self.facts.nodes
    }

    /// The root of place `p`.
    pub fn root(&self, p: usize) -> (r: usize)
        requires
            p < self.facts.places@.len(),
        ensures
            r == rt(self.facts, p as int),
    {
        self.facts.places[p].root
    }

    /// The mutated places of node `n`, in increasing order.
    pub fn muts(&self, n: usize) -> (r: &Vec<usize>)
        requires
            self.inv(),
            n < self.facts.nodes,
        ensures
            r@ == self.muts@[n as int]@,
    {
        &self.muts[n]
    }

    /// The places that node `n` lends, in the order of the facts.
    pub fn lends(&self, n: usize) -> (r: &Vec<usize>)
        requires
            self.inv(),
            n < self.facts.nodes,
        ensures
            r@ == self.lends@[n as int]@,
    {
        &self.lends[n]
    }

    /// The frees of node `n`.
    pub fn frees(&self, n: usize) -> (r: &Vec<WFree>)
        requires
            self.inv(),
            n < self.facts.nodes,
        ensures
            r@ == self.frees@[n as int]@,
    {
        &self.frees[n]
    }

    /// The nodes that change a place of root `r`, in increasing order.
    pub fn changers(&self, r: usize) -> (c: &Vec<usize>)
        requires
            self.inv(),
            r < self.facts.roots,
        ensures
            c@ == self.changers@[r as int]@,
    {
        &self.changers[r]
    }

    /// `same_one(M, P)`.
    pub fn same_one(&self, m: usize, p: usize) -> (r: bool)
        requires
            self.inv(),
            m < self.facts.places@.len(),
            p < self.facts.places@.len(),
        ensures
            r == s_same_one(self.facts, m as int, p as int),
    {
        proof {
            lemma_same_one(self.facts, m as int, p as int);
        }
        match (self.one[m], self.one[p]) {
            (Some(a), Some(b)) => a == b,
            _ => false,
        }
    }

    /// The outermost wildcard base of `p`, or `p`.
    pub fn base(&self, p: usize) -> (r: usize)
        requires
            self.inv(),
            p < self.facts.places@.len(),
        ensures
            r as int == s_base(self.facts, p as int),
            r < self.facts.places@.len(),
    {
        proof {
            lemma_outer(self.facts, p as int);
        }
        match self.outer[p] {
            Some(o) => o,
            None => p,
        }
    }

    /// `prefix(M, P)`.
    pub fn prefix(&self, m: usize, p: usize) -> (r: bool)
        requires
            self.inv(),
            m < self.facts.places@.len(),
            p < self.facts.places@.len(),
        ensures
            r == s_prefix(self.facts, m as int, p as int),
    {
        prefix_x(&self.facts, m, p)
    }

    /// `strict_prefix(M, P)`.
    pub fn strict_prefix(&self, m: usize, p: usize) -> (r: bool)
        requires
            self.inv(),
            m < self.facts.places@.len(),
            p < self.facts.places@.len(),
        ensures
            r == s_strict_prefix(self.facts, m as int, p as int),
    {
        proof {
            lemma_strict_prefix(self.facts, m as int, p as int);
        }
        let (a, b) = (&self.facts.places[m], &self.facts.places[p]);
        a.steps.len() < b.steps.len() && a.root == b.root && may_prefix(&a.steps, &b.steps)
    }

    /// `overlaps(P, Q)`. Inside one one-place wildcard place the steps decide.
    /// Else the steps of the outermost wildcard bases decide.
    pub fn overlaps(&self, a: usize, b: usize) -> (r: bool)
        requires
            self.inv(),
            a < self.facts.places@.len(),
            b < self.facts.places@.len(),
        ensures
            r == s_overlaps(self.facts, a as int, b as int),
    {
        proof {
            lemma_overlaps(self.facts, a as int, b as int);
        }
        let (x, y) = if self.same_one(a, b) {
            (a, b)
        } else {
            (self.base(a), self.base(b))
        };
        proof {
            lemma_ovl0(self.facts, x as int, y as int);
        }
        let (px, py) = (&self.facts.places[x], &self.facts.places[y]);
        px.root == py.root && crate::places::overlaps(&px.steps, &py.steps)
    }

    /// The body of rules 1, 4 and 6 for a change of `m` and a reference into
    /// `x`. `calls` counts the calls of `overlaps`.
    pub fn mutation_kills(&self, m: usize, x: usize, calls: &mut u64) -> (r: bool)
        requires
            self.inv(),
            m < self.facts.places@.len(),
            x < self.facts.places@.len(),
        ensures
            r == s_mut_kills(self.facts, m as int, x as int),
    {
        proof {
            lemma_mut_kills(self.facts, m as int, x as int);
            lemma_rule3(self.facts, m as int, x as int);
        }
        let (pm, px) = (&self.facts.places[m], &self.facts.places[x]);
        if pm.root == px.root && invalidates(&pm.steps, &px.steps) {
            return true;
        }
        if self.same_one(m, x) {
            return false;
        }
        if self.outer[x].is_some() {
            bump(calls);
            if self.overlaps(m, x) {
                return true;
            }
        }
        match self.outer[m] {
            Some(b) => {
                proof {
                    lemma_outer(self.facts, m as int);
                }
                self.strict_prefix(b, x)
            },
            None => false,
        }
    }

    /// The free rules for the free entry `e` and a reference into `x`.
    /// `calls` counts the calls of `overlaps`.
    pub fn free_kills(&self, e: &WFree, x: usize, calls: &mut u64) -> (r: bool)
        requires
            self.inv(),
            e.place < self.facts.places@.len(),
            x < self.facts.places@.len(),
        ensures
            r == s_entry_kills(self.facts, *e, x as int),
    {
        let m = e.place;
        if self.prefix(m, x) {
            return true;
        }
        if !self.same_one(m, x) && self.outer[x].is_some() {
            bump(calls);
            if self.overlaps(m, x) {
                return true;
            }
        }
        if let WCause::MovePart(_) = e.cause {
            bump(calls);
            return self.overlaps(m, x);
        }
        false
    }

    /// The first change of `row` that invalidates a reference into `ps`, with
    /// the first place of `ps` of the same root: `(place, change)`.
    fn first_hit(&self, row: &Vec<usize>, ps: &[usize], calls: &mut u64) -> (r: Option<(usize, usize)>)
        requires
            self.inv(),
            ps_ok(self.facts, ps@),
            forall|k: int| 0 <= k < row@.len() ==> #[trigger] row@[k] < self.facts.places@.len(),
        ensures
            r is None <==> !(exists|k: int, i: int|
                0 <= k < row@.len() && 0 <= i < ps@.len() && s_mut_kills(self.facts, #[trigger] row@[k] as int, #[trigger] ps@[i] as int)),
            r is Some ==> row@.contains((r->0).1) && in_ps(ps@, (r->0).0 as int) && s_mut_kills(
                self.facts,
                (r->0).1 as int,
                (r->0).0 as int,
            ),
    {
        let mut k: usize = 0;
        while k < row.len()
            invariant
                self.inv(),
                ps_ok(self.facts, ps@),
                forall|k2: int| 0 <= k2 < row@.len() ==> #[trigger] row@[k2] < self.facts.places@.len(),
                k <= row@.len(),
                forall|k2: int, i: int|
                    0 <= k2 < k && 0 <= i < ps@.len() ==> !s_mut_kills(self.facts, #[trigger] row@[k2] as int, #[trigger] ps@[i] as int),
            decreases row@.len() - k,
        {
            let m = row[k];
            let mut i: usize = 0;
            while i < ps.len()
                invariant
                    self.inv(),
                    ps_ok(self.facts, ps@),
                    k < row@.len(),
                    m == row@[k as int],
                    m < self.facts.places@.len(),
                    i <= ps@.len(),
                    forall|i2: int| 0 <= i2 < i ==> !s_mut_kills(self.facts, m as int, #[trigger] ps@[i2] as int),
                decreases ps@.len() - i,
            {
                let x = ps[i];
                proof {
                    lemma_mut_kills(self.facts, m as int, x as int);
                    lemma_kills_root(self.facts, m as int, x as int);
                }
                if self.facts.places[x].root == self.facts.places[m].root && self.mutation_kills(m, x, calls) {
                    proof {
                        assert(row@[k as int] == m);
                        assert(ps@[i as int] as int == x as int);
                    }
                    return Some((x, m));
                }
                i += 1;
            }
            k += 1;
        }
        None
    }

    /// The witness of node `n` for a reference into `ps`.
    pub fn witness(&self, ps: &[usize], n: usize, calls: &mut u64) -> (r: Witness)
        requires
            self.inv(),
            ps_ok(self.facts, ps@),
            n < self.facts.nodes,
        ensures
            r.node == n,
            witness_ok(self.facts, ps@, r),
    {
        let ghost w = self.facts;
        let mrow = &self.muts[n];
        let lrow = &self.lends[n];
        proof {
            assert forall|k: int| 0 <= k < mrow@.len() implies #[trigger] mrow@[k] < self.facts.places@.len() by {
                assert(is_place(w, self.muts@[n as int]@[k] as int));
            }
            assert forall|k: int| 0 <= k < lrow@.len() implies #[trigger] lrow@[k] < self.facts.places@.len() by {
                assert(is_place(w, self.lends@[n as int]@[k] as int));
            }
        }
        let mutation = self.first_hit(mrow, ps, calls);
        let lend = self.first_hit(lrow, ps, calls);
        proof {
            // The mutations.
            if s_mut_hit(w, ps@, n as int) {
                let (m, x) = choose|m: int, x: int|
                    #[trigger] s_mutates_at(w, n as int, m) && #[trigger] in_ps(ps@, x) && s_mut_kills(w, m, x);
                assert(mrow@.contains(m as usize));
                let k = choose|k: int| 0 <= k < mrow@.len() && mrow@[k] == m as usize;
                let i = choose|i: int| 0 <= i < ps@.len() && #[trigger] ps@[i] as int == x;
                assert(s_mut_kills(w, mrow@[k] as int, ps@[i] as int));
            }
            if mutation is Some {
                let m = (mutation->0).1;
                let k = choose|k: int| 0 <= k < mrow@.len() && mrow@[k] == m;
                assert(s_mutates_at(w, n as int, mrow@[k] as int));
                assert(s_mutates_at(w, n as int, m as int) && in_ps(ps@, (mutation->0).0 as int));
            }
            // The lends.
            if s_lend_hit(w, ps@, n as int) {
                let (m, x) = choose|m: int, x: int|
                    #[trigger] s_lends_mut(w, n as int, m) && #[trigger] in_ps(ps@, x) && s_mut_kills(w, m, x);
                assert(lrow@.contains(m as usize));
                let k = choose|k: int| 0 <= k < lrow@.len() && lrow@[k] == m as usize;
                let i = choose|i: int| 0 <= i < ps@.len() && #[trigger] ps@[i] as int == x;
                assert(s_mut_kills(w, lrow@[k] as int, ps@[i] as int));
            }
            if lend is Some {
                let m = (lend->0).1;
                let k = choose|k: int| 0 <= k < lrow@.len() && lrow@[k] == m;
                assert(s_lends_mut(w, n as int, lrow@[k] as int));
                assert(s_lends_mut(w, n as int, m as int) && in_ps(ps@, (lend->0).0 as int));
            }
        }
        let mut other: Option<(usize, WCause)> = match lend {
            Some((x, m)) => Some((x, WCause::Lend(m))),
            None => None,
        };
        let frow = &self.frees[n];
        let mut j: usize = 0;
        while j < frow.len()
            invariant
                self.inv(),
                w == self.facts,
                ps_ok(self.facts, ps@),
                n < self.facts.nodes,
                *frow == self.frees@[n as int],
                j <= frow@.len(),
                other is Some ==> in_ps(ps@, (other->0).0 as int),
                (other is Some) == ((lend is Some) || exists|j2: int, i: int|
                    0 <= j2 < j && 0 <= i < ps@.len() && s_entry_kills(w, #[trigger] frow@[j2], #[trigger] ps@[i] as int)),
            decreases frow@.len() - j,
        {
            let e = frow[j];
            proof {
                assert(free_ok(w, n as int, frow@[j as int]));
            }
            let mut i: usize = 0;
            while i < ps.len()
                invariant
                    self.inv(),
                    w == self.facts,
                    ps_ok(self.facts, ps@),
                    j < frow@.len(),
                    e == frow@[j as int],
                    e.place < self.facts.places@.len(),
                    i <= ps@.len(),
                    other is Some ==> in_ps(ps@, (other->0).0 as int),
                    (other is Some) == ((lend is Some) || (exists|j2: int, i2: int|
                        0 <= j2 < j && 0 <= i2 < ps@.len() && s_entry_kills(w, #[trigger] frow@[j2], #[trigger] ps@[i2] as int))
                        || (exists|i2: int| 0 <= i2 < i && s_entry_kills(w, e, #[trigger] ps@[i2] as int))),
                decreases ps@.len() - i,
            {
                let x = ps[i];
                proof {
                    lemma_kills_root(w, e.place as int, x as int);
                }
                if self.facts.places[x].root == self.facts.places[e.place].root && self.free_kills(&e, x, calls) {
                    let better = match other {
                        Some((_, b)) => cause_lt(&e.cause, &b),
                        None => true,
                    };
                    if better {
                        other = Some((x, e.cause));
                    }
                    proof {
                        assert(ps@[i as int] as int == x as int);
                    }
                }
                i += 1;
            }
            proof {
                if exists|i2: int| 0 <= i2 < ps@.len() && s_entry_kills(w, e, #[trigger] ps@[i2] as int) {
                    let i2 = choose|i2: int| 0 <= i2 < ps@.len() && s_entry_kills(w, e, #[trigger] ps@[i2] as int);
                    assert(s_entry_kills(w, frow@[j as int], ps@[i2] as int));
                }
            }
            j += 1;
        }
        proof {
            // The frees.
            if s_free_hit(w, ps@, n as int) {
                let (m, x) = choose|m: int, x: int|
                    #[trigger] s_frees_at(w, n as int, m) && #[trigger] in_ps(ps@, x) && s_free_kills(w, n as int, m, x);
                let i = choose|i: int| 0 <= i < ps@.len() && #[trigger] ps@[i] as int == x;
                assert(is_place(w, m)) by {
                    let j2 = choose|j2: int| 0 <= j2 < frow@.len() && (#[trigger] frow@[j2]).place as int == m;
                    assert(free_ok(w, n as int, frow@[j2]));
                }
                lemma_wild_path(w, m, x);
                if s_moved_part(w, m, n as int) && s_overlaps(w, m, x) {
                    let j2 = choose|j2: int|
                        0 <= j2 < frow@.len() && (#[trigger] frow@[j2]).place as int == m && frow@[j2].cause is MovePart;
                    assert(s_entry_kills(w, frow@[j2], ps@[i] as int));
                } else {
                    let j2 = choose|j2: int| 0 <= j2 < frow@.len() && (#[trigger] frow@[j2]).place as int == m;
                    assert(s_entry_kills(w, frow@[j2], ps@[i] as int));
                }
            }
            if exists|j2: int, i: int|
                0 <= j2 < frow@.len() && 0 <= i < ps@.len() && s_entry_kills(w, #[trigger] frow@[j2], #[trigger] ps@[i] as int) {
                let (j2, i) = choose|j2: int, i: int|
                    0 <= j2 < frow@.len() && 0 <= i < ps@.len() && s_entry_kills(w, #[trigger] frow@[j2], #[trigger] ps@[i] as int);
                let e = frow@[j2];
                let m = e.place as int;
                let x = ps@[i] as int;
                assert(free_ok(w, n as int, e));
                lemma_wild_path(w, m, x);
                assert(s_free_kills(w, n as int, m, x));
                assert(in_ps(ps@, x));
            }
        }
        Witness { node: n, mutation, other }
    }

    /// The witnesses of the nodes `nodes` for a reference into `ps`: one for
    /// each node that can invalidate the reference, in the order of `nodes`.
    pub fn witnesses_at(&self, ps: &[usize], nodes: &[usize], calls: &mut u64) -> (out: Vec<Witness>)
        requires
            self.inv(),
            ps_ok(self.facts, ps@),
            forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] nodes@[i] < self.facts.nodes,
        ensures
            witnesses_exact(self.facts, ps@, nodes@, out@),
    {
        let ghost w = self.facts;
        let mut out: Vec<Witness> = Vec::new();
        let mut t: usize = 0;
        while t < nodes.len()
            invariant
                self.inv(),
                w == self.facts,
                ps_ok(self.facts, ps@),
                forall|i: int| 0 <= i < nodes@.len() ==> #[trigger] nodes@[i] < self.facts.nodes,
                t <= nodes@.len(),
                forall|k: int| 0 <= k < out@.len() ==> witness_ok(w, ps@, #[trigger] out@[k]),
                forall|k: int| 0 <= k < out@.len() ==> s_any(w, ps@, (#[trigger] out@[k]).node as int),
                forall|k: int| 0 <= k < out@.len() ==> exists|i: int| 0 <= i < t && nodes@[i] == (#[trigger] out@[k]).node,
                forall|i: int| 0 <= i < t && s_any(w, ps@, #[trigger] nodes@[i] as int) ==> nodes_of(out@).contains(nodes@[i]),
                sorted(nodes@) ==> sorted(nodes_of(out@)),
                sorted(nodes@) && out@.len() > 0 ==> forall|i: int| t <= i < nodes@.len() ==> out@.last().node < #[trigger] nodes@[i],
            decreases nodes@.len() - t,
        {
            let x = self.witness(ps, nodes[t], calls);
            let ghost o = out@;
            if x.mutation.is_some() || x.other.is_some() {
                out.push(x);
                proof {
                    assert(nodes_of(out@) =~= nodes_of(o).push(x.node));
                    assert(out@.last().node == nodes@[t as int]);
                    assert forall|k: int| 0 <= k < out@.len() implies exists|i: int| 0 <= i < t + 1 && nodes@[i] == (#[trigger] out@[k]).node by {
                        if k < o.len() {
                            assert(out@[k] == o[k]);
                        } else {
                            assert(nodes@[t as int] == out@[k].node);
                        }
                    }
                    assert forall|i: int| 0 <= i < t + 1 && s_any(w, ps@, #[trigger] nodes@[i] as int) implies nodes_of(out@).contains(nodes@[i]) by {
                        if i < t {
                            assert(nodes_of(o).contains(nodes@[i]));
                            let k = choose|k: int| 0 <= k < o.len() && nodes_of(o)[k] == nodes@[i];
                            assert(nodes_of(out@)[k] == nodes@[i]);
                        } else {
                            assert(nodes_of(out@)[o.len() as int] == nodes@[i]);
                        }
                    }
                    if sorted(nodes@) {
                        assert forall|i: int| t + 1 <= i < nodes@.len() implies out@.last().node < #[trigger] nodes@[i] by {
                            assert(nodes@[t as int] < nodes@[i]);
                        }
                        assert forall|p: int, q: int| 0 <= p < q < nodes_of(out@).len() implies nodes_of(out@)[p] < nodes_of(out@)[q] by {
                            if q == o.len() && p < q {
                                assert(nodes_of(o)[p] == o[p].node);
                                if p < o.len() - 1 {
                                    assert(nodes_of(o)[p] < nodes_of(o)[o.len() - 1]);
                                }
                            }
                        }
                    }
                }
            } else {
                proof {
                    assert forall|i: int| 0 <= i < t + 1 && s_any(w, ps@, #[trigger] nodes@[i] as int) implies nodes_of(out@).contains(nodes@[i]) by {
                        if i == t {
                            assert(!s_any(w, ps@, nodes@[i] as int));
                        }
                    }
                    if sorted(nodes@) && out@.len() > 0 {
                        assert forall|i: int| t + 1 <= i < nodes@.len() implies out@.last().node < #[trigger] nodes@[i] by {
                            assert(out@.last().node < nodes@[t as int]);
                            assert(nodes@[t as int] < nodes@[i]);
                        }
                    }
                }
            }
            t += 1;
        }
        proof {
            assert forall|k: int| 0 <= k < out@.len() implies nodes@.contains(#[trigger] out@[k].node) by {
                let i = choose|i: int| 0 <= i < t && nodes@[i] == out@[k].node;
            }
        }
        out
    }
}

/// Returns true if the witness is a gen node for a reference with
/// `writes_via(P, R) == via`: a mutation counts only without `via`.
pub const fn counts(x: &Witness, via: bool) -> (r: bool)
    ensures
        r == ((x.mutation is Some && !via) || x.other is Some),
{
    (x.mutation.is_some() && !via) || x.other.is_some()
}

/// A node that can invalidate a reference into `ps` changes a root of `ps`.
pub proof fn lemma_any_changes(s: W0301, ps: Seq<usize>, n: int)
    requires
        s.inv(),
        ps_ok(s.facts, ps),
        0 <= n < s.facts.nodes,
        s_any(s.facts, ps, n),
    ensures
        exists|i: int| 0 <= i < ps.len() && #[trigger] s_changes(s.facts, s.muts@, s.lends@, s.frees@, n, rt(s.facts, ps[i] as int)),
{
    let w = s.facts;
    if s_mut_hit(w, ps, n) {
        let (m, x) = choose|m: int, x: int| #[trigger] s_mutates_at(w, n, m) && #[trigger] in_ps(ps, x) && s_mut_kills(w, m, x);
        let i = choose|i: int| 0 <= i < ps.len() && #[trigger] ps[i] as int == x;
        assert(s.muts@[n]@.contains(m as usize));
        let k = choose|k: int| 0 <= k < s.muts@[n]@.len() && s.muts@[n]@[k] == m as usize;
        assert(is_place(w, s.muts@[n]@[k] as int));
        lemma_mut_kills(w, m, x);
        lemma_kills_root(w, m, x);
        assert(s_changes(w, s.muts@, s.lends@, s.frees@, n, rt(w, ps[i] as int)));
    } else if s_lend_hit(w, ps, n) {
        let (m, x) = choose|m: int, x: int| #[trigger] s_lends_mut(w, n, m) && #[trigger] in_ps(ps, x) && s_mut_kills(w, m, x);
        let i = choose|i: int| 0 <= i < ps.len() && #[trigger] ps[i] as int == x;
        assert(s.lends@[n]@.contains(m as usize));
        let k = choose|k: int| 0 <= k < s.lends@[n]@.len() && s.lends@[n]@[k] == m as usize;
        assert(is_place(w, s.lends@[n]@[k] as int));
        lemma_mut_kills(w, m, x);
        lemma_kills_root(w, m, x);
        assert(s_changes(w, s.muts@, s.lends@, s.frees@, n, rt(w, ps[i] as int)));
    } else {
        let (m, x) = choose|m: int, x: int|
            #[trigger] s_frees_at(w, n, m) && #[trigger] in_ps(ps, x) && s_free_kills(w, n, m, x);
        let i = choose|i: int| 0 <= i < ps.len() && #[trigger] ps[i] as int == x;
        let j = choose|j: int| 0 <= j < s.frees@[n]@.len() && (#[trigger] s.frees@[n]@[j]).place as int == m;
        assert(free_ok(w, n, s.frees@[n]@[j]));
        lemma_wild_path(w, m, x);
        lemma_kills_root(w, m, x);
        if !s_prefix(w, m, x) && !(s_moved_part(w, m, n) && s_overlaps(w, m, x)) {
            assert(s_overlaps(w, m, x));
        }
        assert(s_changes(w, s.muts@, s.lends@, s.frees@, n, rt(w, ps[i] as int)));
    }
}

impl W0301 {
    /// The nodes that change a place of a root of `ps`, in increasing order.
    pub fn candidates(&self, ps: &[usize]) -> (out: Vec<usize>)
        requires
            self.inv(),
            ps_ok(self.facts, ps@),
        ensures
            sorted(out@),
            forall|n: usize| #[trigger] out@.contains(n) ==> n < self.facts.nodes,
            forall|n: int, i: int|
                0 <= n < self.facts.nodes && 0 <= i < ps@.len() && #[trigger] s_changes(self.facts, self.muts@, self.lends@, self.frees@, n, rt(self.facts, #[trigger] ps@[i] as int))
                    ==> out@.contains(n as usize),
    {
        let ghost w = self.facts;
        let mut out: Vec<usize> = Vec::new();
        let mut i: usize = 0;
        while i < ps.len()
            invariant
                self.inv(),
                w == self.facts,
                ps_ok(self.facts, ps@),
                i <= ps@.len(),
                sorted(out@),
                forall|n: usize| #[trigger] out@.contains(n) ==> n < self.facts.nodes,
                forall|n: int, i2: int|
                    0 <= n < self.facts.nodes && 0 <= i2 < i && #[trigger] s_changes(w, self.muts@, self.lends@, self.frees@, n, rt(w, #[trigger] ps@[i2] as int))
                        ==> out@.contains(n as usize),
            decreases ps@.len() - i,
        {
            let r = self.facts.places[ps[i]].root;
            proof {
                assert(s_place_wf(w, ps@[i as int] as int));
            }
            let mut dup = false;
            let mut j: usize = 0;
            while j < i
                invariant
                    ps_ok(self.facts, ps@),
                    i < ps@.len(),
                    j <= i,
                    r as int == rt(w, ps@[i as int] as int),
                    w == self.facts,
                    dup ==> exists|j2: int| 0 <= j2 < i && rt(w, #[trigger] ps@[j2] as int) == r,
                decreases i - j,
            {
                if self.facts.places[ps[j]].root == r {
                    dup = true;
                    break;
                }
                j += 1;
            }
            if !dup {
                let ghost o = out@;
                out = merge(&out, &self.changers[r]);
                proof {
                    assert forall|n: usize| #[trigger] out@.contains(n) implies n < self.facts.nodes by {
                        if !o.contains(n) {
                            let k = choose|k: int| 0 <= k < self.changers@[r as int]@.len() && self.changers@[r as int]@[k] == n;
                            assert(self.changers@[r as int]@[k] < w.nodes);
                        }
                    }
                }
            }
            proof {
                assert forall|n: int, i2: int|
                    0 <= n < self.facts.nodes && 0 <= i2 < i + 1 && #[trigger] s_changes(w, self.muts@, self.lends@, self.frees@, n, rt(w, #[trigger] ps@[i2] as int))
                        implies out@.contains(n as usize) by {
                    if i2 == i {
                        if dup {
                            let j2 = choose|j2: int| 0 <= j2 < i && rt(w, #[trigger] ps@[j2] as int) == r;
                            assert(s_changes(w, self.muts@, self.lends@, self.frees@, n, rt(w, ps@[j2] as int)));
                        } else {
                            assert(self.changers@[r as int]@.contains(n as usize));
                        }
                    }
                }
            }
            i += 1;
        }
        out
    }

    /// The witnesses of all nodes for a reference into `ps`: exactly the
    /// nodes that can invalidate it, in increasing order.
    pub fn witnesses(&self, ps: &[usize], calls: &mut u64) -> (out: Vec<Witness>)
        requires
            self.inv(),
            ps_ok(self.facts, ps@),
        ensures
            forall|k: int| 0 <= k < out@.len() ==> witness_ok(self.facts, ps@, #[trigger] out@[k]),
            forall|k: int| 0 <= k < out@.len() ==> s_any(self.facts, ps@, (#[trigger] out@[k]).node as int),
            forall|n: int| 0 <= n < self.facts.nodes && #[trigger] s_any(self.facts, ps@, n) ==> nodes_of(out@).contains(n as usize),
            sorted(nodes_of(out@)),
    {
        let nodes = self.candidates(ps);
        proof {
            assert forall|i: int| 0 <= i < nodes@.len() implies #[trigger] nodes@[i] < self.facts.nodes by {
                assert(nodes@.contains(nodes@[i]));
            }
        }
        let out = self.witnesses_at(ps, &nodes, calls);
        proof {
            assert forall|n: int| 0 <= n < self.facts.nodes && #[trigger] s_any(self.facts, ps@, n) implies nodes_of(out@).contains(n as usize) by {
                lemma_any_changes(*self, ps@, n);
                let i = choose|i: int| 0 <= i < ps@.len() && #[trigger] s_changes(self.facts, self.muts@, self.lends@, self.frees@, n, rt(self.facts, ps@[i] as int));
                assert(nodes@.contains(n as usize));
                let t = choose|t: int| 0 <= t < nodes@.len() && nodes@[t] == n as usize;
                assert(s_any(self.facts, ps@, nodes@[t] as int));
            }
        }
        out
    }
}

/// **The gen set is exact.** Let `ps` hold exactly the places of
/// `points_into(R, _)`, and let `out` be the result of [`W0301::witnesses`]
/// for `ps`. Then a node `n` has `invalidated_at(R, n)` of the spec if and
/// only if `out` has a witness of `n` that `counts` with
/// `via = writes_via(n, R)`.
pub proof fn thm_gen_set(s: W0301, r: int, ps: Seq<usize>, out: Seq<Witness>, n: int)
    requires
        s.inv(),
        forall|x: int| #[trigger] in_ps(ps, x) == s_points_into(s.facts, r, x),
        0 <= n < s.facts.nodes,
        forall|k: int| 0 <= k < out.len() ==> witness_ok(s.facts, ps, #[trigger] out[k]),
        forall|k: int| 0 <= k < out.len() ==> s_any(s.facts, ps, (#[trigger] out[k]).node as int),
        forall|n2: int| 0 <= n2 < s.facts.nodes && #[trigger] s_any(s.facts, ps, n2) ==> nodes_of(out).contains(n2 as usize),
    ensures
        s_invalidated_at(s.facts, r, n) == exists|k: int|
            0 <= k < out.len() && (#[trigger] out[k]).node == n && ((out[k].mutation is Some && !s_writes_via(s.facts, n, r))
                || out[k].other is Some),
{
    let w = s.facts;
    let via = s_writes_via(w, n, r);
    lemma_gen_exact(w, r, n, ps);
    if s_gen(w, ps, via, n) {
        assert(s_any(w, ps, n));
        assert(nodes_of(out).contains(n as usize));
        let k = choose|k: int| 0 <= k < nodes_of(out).len() && nodes_of(out)[k] == n as usize;
        assert(out[k].node == n);
        assert(witness_ok(w, ps, out[k]));
    }
    if exists|k: int|
        0 <= k < out.len() && (#[trigger] out[k]).node == n && ((out[k].mutation is Some && !via) || out[k].other is Some) {
        let k = choose|k: int|
            0 <= k < out.len() && (#[trigger] out[k]).node == n && ((out[k].mutation is Some && !via) || out[k].other is Some);
        assert(witness_ok(w, ps, out[k]));
    }
}

} // verus!
