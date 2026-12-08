//! The rules of the signatures and of the calls, with exact postconditions
//! (track P, "The rules of signatures, calls and tasks as built" in
//! `docs/plan/core-ir.md` 6).
//!
//! Before this module, the checker decided these rules in Rust that only
//! the agreement tests checked (`weft_check::rules`). Each function here
//! decides one relation of `spec/weft.dl` on the verified indexes of the
//! W0301 facts ([`W0301`]) and on the typed facts of the rule. Its
//! postcondition is the relation of the spec, in the form of the Datalog
//! rules:
//!
//! - [`mutation_rules`]: W0402, `shared_mutation(P, M)`, and W0703,
//!   `unauthorized_mut(P, M)`;
//! - [`alias_conflict`]: W0312, `alias_conflict(P, M, A)`;
//! - [`arg_outside`]: W0203, `arg_outside(P, I, A)`;
//! - [`ref_outside`]: W0204 and W0605, `ref_outside(P, A)`;
//! - [`not_uniq`]: W0406, `not_uniq(P, I)`.
//!
//! The place relations `pointwise`, `within` and `inside_stated` of the spec
//! are here in the form of their Datalog rules (`s_pointwise`,
//! `s_within`, `s_inside_stated`). `lemma_within` and `lemma_inside`
//! show that on well formed facts they are the tests on the steps that the
//! checker runs (`places::within`, `places::inside_stated`).
//!
//! A function gives `None` only when an index of its facts is out of range.
//! Then the checker stops: the facts are not well formed.
//!
//! `proofs/link` includes this file (`proofs/link/src/vrules_link.rs`).

// The Verus code compares lengths, matches and returns early in the forms
// that Verus reads.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::ptr_arg,
    clippy::single_match_else,
    clippy::manual_let_else,
    clippy::if_not_else,
    clippy::nonminimal_bool,
    clippy::too_many_arguments,
    clippy::wildcard_imports,
    clippy::branches_sharing_code,
    clippy::semicolon_if_nothing_returned,
    clippy::implicit_saturating_add
)]

use crate::ids::{Id, NodeId, PlaceId};
use crate::pair_index::*;
use crate::places::*;
use crate::sorted::*;
use crate::w0301::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The place relations of `spec/weft.dl`
// ---------------------------------------------------------------------------

/// `step_within(P, D)`, as the bridge gives it: two places of one root and
/// one depth, and the last step of `P` names a subset of the last step of
/// `D`.
pub open spec fn s_step_within(w: WFacts, p: int, d: int) -> bool {
    &&& is_place(w, p)
    &&& is_place(w, d)
    &&& rt(w, p) == rt(w, d)
    &&& st(w, p).len() == st(w, d).len()
    &&& st(w, p).len() > 0
    &&& spec_step_within(st(w, p).last(), st(w, d).last())
}

/// `pointwise(P, P) :- place(P).`
/// `pointwise(P, D) :- parent(P, Q), parent(D, E), pointwise(Q, E), step_within(P, D).`
pub open spec fn s_pointwise(w: WFacts, p: int, d: int) -> bool
    decreases p,
{
    ||| is_place(w, p) && p == d
    ||| has_par(w, p) && has_par(w, d) && 0 <= par(w, p) < p && s_pointwise(w, par(w, p), par(w, d))
        && s_step_within(w, p, d)
}

/// `within(P, D) :- pointwise(P, D).`
/// `within(P, D) :- parent(P, Q), within(Q, D).`
pub open spec fn s_within(w: WFacts, p: int, d: int) -> bool
    decreases p,
{
    ||| s_pointwise(w, p, d)
    ||| has_par(w, p) && 0 <= par(w, p) < p && s_within(w, par(w, p), d)
}

/// `inside_stated(A, D) :- pointwise(A, D), !wildcard(D).`
/// `inside_stated(A, D) :- parent(A, Q), inside_stated(Q, D), !unstable(A).`
/// `inside_stated(A, D) :- wildcard(D), parent(D, B), within(A, B).`
pub open spec fn s_inside_stated(w: WFacts, a: int, d: int) -> bool
    decreases a,
{
    ||| s_pointwise(w, a, d) && !s_wildcard(w, d)
    ||| has_par(w, a) && 0 <= par(w, a) < a && s_inside_stated(w, par(w, a), d) && !s_unstable(w, a)
    ||| s_wildcard(w, d) && has_par(w, d) && s_within(w, a, par(w, d))
}

/// The test of the checker on the steps for `inside_stated(A, D)`: the
/// roots of `A` and of the base (the parent of a wildcard `D`, else `D`) are
/// equal, and `places::inside_stated` holds on the steps.
pub open spec fn s_inside_steps(w: WFacts, a: int, d: int) -> bool {
    let wild = w.places@[d].wildcard;
    let b = if wild { par(w, d) } else { d };
    &&& rt(w, a) == rt(w, b)
    &&& spec_inside_stated(st(w, a), st(w, d), wild, if wild { Some(st(w, b)) } else { None })
}

/// Each step names a subset of itself.
pub proof fn lemma_step_within_refl(a: Step)
    ensures
        spec_step_within(a, a),
{
    match a.kind {
        StepKind::Field { .. } => {},
        StepKind::Variant { .. } => {},
        StepKind::Elem => {},
        StepKind::Seg { .. } => {},
        StepKind::Deref => {},
    }
}

/// Each place is within itself, on the steps.
pub proof fn lemma_within_refl(s: Seq<Step>)
    ensures
        spec_within(s, s),
{
    assert forall|i: int| #![auto] 0 <= i < s.len() implies spec_step_within(s[i], s[i]) by {
        lemma_step_within_refl(s[i]);
    }
}

/// On well formed facts, `pointwise(P, D)` holds exactly when `P` and `D`
/// have one root and one depth, and each step of `P` is within the step of
/// `D` at the same position.
pub proof fn lemma_pointwise(w: WFacts, p: int, d: int)
    requires
        s_wf(w),
        0 <= p < w.places@.len(),
        0 <= d < w.places@.len(),
    ensures
        s_pointwise(w, p, d) <==> (rt(w, p) == rt(w, d) && st(w, p).len() == st(w, d).len() && spec_within(
            st(w, p),
            st(w, d),
        )),
    decreases p,
{
    assert(s_place_wf(w, p));
    assert(s_place_wf(w, d));
    if has_par(w, p) && has_par(w, d) {
        let q = par(w, p);
        let e = par(w, d);
        assert(s_place_wf(w, q));
        assert(s_place_wf(w, e));
        lemma_pointwise(w, q, e);
        let sp = st(w, p);
        let sd = st(w, d);
        let sq = st(w, q);
        let se = st(w, e);
        assert(sp.drop_last() == sq);
        assert(sd.drop_last() == se);
        if s_pointwise(w, p, d) {
            if p == d {
                lemma_within_refl(sp);
            } else {
                assert(s_pointwise(w, q, e) && s_step_within(w, p, d));
                assert forall|i: int| #![auto] 0 <= i < sd.len() implies spec_step_within(sp[i], sd[i]) by {
                    if i < sd.len() - 1 {
                        assert(sp[i] == sq[i]);
                        assert(sd[i] == se[i]);
                    } else {
                        assert(sp[i] == sp.last());
                        assert(sd[i] == sd.last());
                    }
                }
            }
        }
        if rt(w, p) == rt(w, d) && sp.len() == sd.len() && spec_within(sp, sd) {
            assert forall|i: int| #![auto] 0 <= i < se.len() implies spec_step_within(sq[i], se[i]) by {
                assert(sp[i] == sq[i]);
                assert(sd[i] == se[i]);
            }
            assert(s_pointwise(w, q, e));
            assert(sp[sp.len() - 1] == sp.last());
            assert(sd[sd.len() - 1] == sd.last());
            assert(s_step_within(w, p, d));
        }
    } else if !has_par(w, p) {
        if rt(w, p) == rt(w, d) && st(w, p).len() == st(w, d).len() && spec_within(st(w, p), st(w, d)) {
            assert(st(w, p).len() == 0);
            assert(!has_par(w, d));
            assert(p == d);
        }
        if s_pointwise(w, p, d) {
            assert(p == d);
            lemma_within_refl(st(w, p));
        }
    } else {
        assert(st(w, d).len() == 0);
        assert(st(w, p).len() > 0);
        if s_pointwise(w, p, d) {
            assert(p == d);
        }
    }
}

/// On well formed facts, `within(P, D)` holds exactly when `P` and `D` have
/// one root and `places::within` holds on their steps.
pub proof fn lemma_within(w: WFacts, p: int, d: int)
    requires
        s_wf(w),
        0 <= p < w.places@.len(),
        0 <= d < w.places@.len(),
    ensures
        s_within(w, p, d) <==> (rt(w, p) == rt(w, d) && spec_within(st(w, p), st(w, d))),
    decreases p,
{
    assert(s_place_wf(w, p));
    lemma_pointwise(w, p, d);
    let sp = st(w, p);
    let sd = st(w, d);
    if has_par(w, p) {
        let q = par(w, p);
        assert(s_place_wf(w, q));
        lemma_within(w, q, d);
        let sq = st(w, q);
        assert(sp.drop_last() == sq);
        if s_within(w, q, d) {
            assert forall|i: int| #![auto] 0 <= i < sd.len() implies spec_step_within(sp[i], sd[i]) by {
                assert(sp[i] == sq[i]);
            }
        }
        if rt(w, p) == rt(w, d) && spec_within(sp, sd) && sp.len() != sd.len() {
            assert forall|i: int| #![auto] 0 <= i < sd.len() implies spec_step_within(sq[i], sd[i]) by {
                assert(sp[i] == sq[i]);
            }
            assert(s_within(w, q, d));
        }
    }
}

/// On well formed facts, `inside_stated(A, D)` of the spec is the test of
/// the checker on the steps (`s_inside_steps`).
pub proof fn lemma_inside(w: WFacts, a: int, d: int)
    requires
        s_wf(w),
        0 <= a < w.places@.len(),
        0 <= d < w.places@.len(),
    ensures
        s_inside_stated(w, a, d) <==> s_inside_steps(w, a, d),
    decreases a,
{
    assert(s_place_wf(w, a));
    assert(s_place_wf(w, d));
    lemma_pointwise(w, a, d);
    let sa = st(w, a);
    let sd = st(w, d);
    if s_wildcard(w, d) {
        let b = par(w, d);
        assert(s_place_wf(w, b));
        lemma_within(w, a, b);
        if has_par(w, a) {
            let q = par(w, a);
            assert(s_place_wf(w, q));
            lemma_inside(w, q, d);
            lemma_within(w, q, b);
            if s_inside_stated(w, q, d) {
                assert(s_within(w, q, b));
                assert(s_within(w, a, b));
            }
        }
    } else {
        if has_par(w, a) {
            let q = par(w, a);
            assert(s_place_wf(w, q));
            lemma_inside(w, q, d);
            let sq = st(w, q);
            assert(sa.drop_last() == sq);
            if sa.len() == sd.len() {
                if s_inside_stated(w, q, d) {
                    assert(spec_within(sq, sd));
                    assert(false);
                }
                assert(!spec_crosses_unstable(sd.len() as int, sa));
            } else if sa.len() > sd.len() {
                assert(sa.last() == sa[sa.len() - 1]);
                // The steps of `a` below `d`: those of `q` and the last one.
                if spec_within(sq, sd) {
                    assert forall|i: int| #![auto] 0 <= i < sd.len() implies spec_step_within(sa[i], sd[i]) by {
                        assert(sa[i] == sq[i]);
                    }
                }
                if spec_within(sa, sd) && sq.len() >= sd.len() {
                    assert forall|i: int| #![auto] 0 <= i < sd.len() implies spec_step_within(sq[i], sd[i]) by {
                        assert(sa[i] == sq[i]);
                    }
                }
                if spec_crosses_unstable(sd.len() as int, sq) {
                    let i = choose|i: int| sd.len() <= i < sq.len() && #[trigger] sq[i].unstable;
                    assert(sa[i] == sq[i]);
                }
                if spec_crosses_unstable(sd.len() as int, sa) {
                    let i = choose|i: int| sd.len() <= i < sa.len() && #[trigger] sa[i].unstable;
                    if i < sq.len() {
                        assert(sa[i] == sq[i]);
                        assert(spec_crosses_unstable(sd.len() as int, sq));
                    }
                }
            } else {
                if s_inside_stated(w, q, d) {
                    assert(spec_within(sq, sd));
                    assert(false);
                }
            }
        } else {
            assert(sa.len() == 0);
        }
    }
}

// ---------------------------------------------------------------------------
// The exec place tests
// ---------------------------------------------------------------------------

/// `within(P, D)` of the spec (`lemma_within`).
pub fn within_ix(s: &W0301, p: usize, d: usize) -> (r: bool)
    requires
        s.inv(),
        p < s.facts.places@.len(),
        d < s.facts.places@.len(),
    ensures
        r == s_within(s.facts, p as int, d as int),
{
    proof {
        lemma_within(s.facts, p as int, d as int);
    }
    let pp = &s.facts.places[p];
    let pd = &s.facts.places[d];
    pp.root == pd.root && within(&pp.steps, &pd.steps)
}

/// `inside_stated(A, D)` of the spec (`lemma_inside`). It calls the
/// test on the steps that `footprint_link::thm_inside_stated_sound` reads.
pub fn inside_ix(s: &W0301, a: usize, d: usize) -> (r: bool)
    requires
        s.inv(),
        a < s.facts.places@.len(),
        d < s.facts.places@.len(),
    ensures
        r == s_inside_stated(s.facts, a as int, d as int),
{
    proof {
        lemma_inside(s.facts, a as int, d as int);
        assert(s_place_wf(s.facts, d as int));
    }
    let pa = &s.facts.places[a];
    let pd = &s.facts.places[d];
    if pd.wildcard {
        match pd.parent {
            Some(b) => {
                let pb = &s.facts.places[b];
                pa.root == pb.root && inside_stated(&pa.steps, &pd.steps, true, Some(pb.steps.as_slice()))
            },
            None => false,
        }
    } else {
        pa.root == pd.root && inside_stated(&pa.steps, &pd.steps, false, None)
    }
}

// ---------------------------------------------------------------------------
// Helpers
// ---------------------------------------------------------------------------

/// Each place of `ds` is a place of the facts.
pub open spec fn s_places_in(w: WFacts, ds: Seq<PlaceId>) -> bool {
    forall|k: int| 0 <= k < ds.len() ==> (#[trigger] ds[k]).spec_ix() < w.places@.len()
}

/// A place of `ds` holds `m` (`within(M, D)`).
pub open spec fn s_any_within(w: WFacts, m: int, ds: Seq<PlaceId>) -> bool {
    exists|k: int| 0 <= k < ds.len() && s_within(w, m, (#[trigger] ds[k]).spec_ix() as int)
}

/// Returns true if a place of `ds` holds `m` (`s_any_within`).
fn any_within(s: &W0301, m: usize, ds: &[PlaceId]) -> (r: bool)
    requires
        s.inv(),
        m < s.facts.places@.len(),
        s_places_in(s.facts, ds@),
    ensures
        r == s_any_within(s.facts, m as int, ds@),
{
    let mut k: usize = 0;
    while k < ds.len()
        invariant
            k <= ds@.len(),
            s.inv(),
            m < s.facts.places@.len(),
            s_places_in(s.facts, ds@),
            forall|j: int| 0 <= j < k ==> !s_within(s.facts, m as int, (#[trigger] ds@[j]).spec_ix() as int),
        decreases ds@.len() - k,
    {
        let d = ds[k].ix();
        if within_ix(s, m, d) {
            return true;
        }
        k += 1;
    }
    false
}

/// Returns true if each place of `ds` is a place of the facts.
fn places_in(s: &W0301, ds: &[PlaceId]) -> (r: bool)
    ensures
        r == s_places_in(s.facts, ds@),
{
    let n = s.facts.places.len();
    let mut k: usize = 0;
    while k < ds.len()
        invariant
            k <= ds@.len(),
            n == s.facts.places@.len(),
            forall|j: int| 0 <= j < k ==> (#[trigger] ds@[j]).spec_ix() < n,
        decreases ds@.len() - k,
    {
        if ds[k].ix() >= n {
            return false;
        }
        k += 1;
    }
    true
}

/// The list `row` has the value `b`.
pub open spec fn s_row_has(row: Seq<usize>, b: int) -> bool {
    exists|j: int| 0 <= j < row.len() && row[j] as int == b
}

/// The index of `keys`: row `a` has the positions `k` with `keys[k] == a`.
/// Each key is below `n`.
pub fn index_by(n: usize, keys: &Vec<usize>) -> (out: Vec<Vec<usize>>)
    requires
        forall|k: int| 0 <= k < keys@.len() ==> #[trigger] keys@[k] < n,
    ensures
        out@.len() == n,
        forall|a: int, k: int| 0 <= a < n ==> (#[trigger] s_row_has(out@[a]@, k) <==> (0 <= k < keys@.len() && keys@[k] as int == a)),
        forall|a: int, j: int| 0 <= a < n && 0 <= j < out@[a]@.len() ==> #[trigger] out@[a]@[j] < keys@.len(),
{
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            out@.len() == i,
            forall|a: int| 0 <= a < i ==> (#[trigger] out@[a]@).len() == 0,
        decreases n - i,
    {
        out.push(Vec::new());
        i += 1;
    }
    let mut k: usize = 0;
    while k < keys.len()
        invariant
            k <= keys@.len(),
            out@.len() == n,
            forall|k2: int| 0 <= k2 < keys@.len() ==> #[trigger] keys@[k2] < n,
            forall|a: int, k2: int| 0 <= a < n ==> (#[trigger] s_row_has(out@[a]@, k2) <==> (0 <= k2 < k && keys@[k2] as int == a)),
            forall|a: int, j: int| 0 <= a < n && 0 <= j < out@[a]@.len() ==> #[trigger] out@[a]@[j] < k,
        decreases keys@.len() - k,
    {
        let key = keys[k];
        let ghost old = out@;
        out[key].push(k);
        proof {
            assert forall|a: int, k2: int| 0 <= a < n implies (#[trigger] s_row_has(out@[a]@, k2) <==> (0 <= k2 < k + 1
                && keys@[k2] as int == a)) by {
                if a == key as int {
                    assert(out@[a]@ == old[a]@.push(k));
                    if s_row_has(out@[a]@, k2) {
                        let j = choose|j: int| 0 <= j < out@[a]@.len() && out@[a]@[j] as int == k2;
                        if j < old[a]@.len() {
                            assert(old[a]@[j] == out@[a]@[j]);
                            assert(s_row_has(old[a]@, k2));
                        }
                    }
                    if 0 <= k2 < k + 1 && keys@[k2] as int == a {
                        if k2 < k {
                            assert(s_row_has(old[a]@, k2));
                            let j = choose|j: int| 0 <= j < old[a]@.len() && old[a]@[j] as int == k2;
                            assert(out@[a]@[j] == old[a]@[j]);
                        } else {
                            assert(out@[a]@[old[a]@.len() as int] == k);
                        }
                    }
                } else {
                    assert(out@[a] == old[a]);
                }
            }
            assert forall|a: int, j: int| 0 <= a < n && 0 <= j < out@[a]@.len() implies #[trigger] out@[a]@[j] < k + 1 by {
                if a == key as int {
                    assert(out@[a]@ == old[a]@.push(k));
                    if j < old[a]@.len() {
                        assert(out@[a]@[j] == old[a]@[j]);
                    }
                } else {
                    assert(out@[a] == old[a]);
                }
            }
        }
        k += 1;
    }
    out
}

/// Adds one to a counter of the work, up to the limit.
const fn bump(calls: &mut u64) {
    if *calls < u64::MAX {
        *calls += 1;
    }
}

/// A push adds one value to the values of a list.
pub proof fn lemma_push_value<T>(s: Seq<T>, y: T, x: T)
    ensures
        s.push(y).contains(x) <==> (s.contains(x) || x == y),
{
    let t = s.push(y);
    if t.contains(x) {
        let j = choose|j: int| 0 <= j < t.len() && t[j] == x;
        if j < s.len() {
            assert(s[j] == t[j]);
        }
    }
    if s.contains(x) {
        let j = choose|j: int| 0 <= j < s.len() && s[j] == x;
        assert(t[j] == s[j]);
    }
    if x == y {
        assert(t[s.len() as int] == y);
    }
}

/// A push adds one pair to the pairs of a list.
pub proof fn lemma_push_has(s: Seq<(usize, usize)>, y: (usize, usize), a: int, b: int)
    ensures
        crate::flows::spec_has(s.push(y), a, b) <==> (crate::flows::spec_has(s, a, b) || (y.0 as int == a && y.1 as int == b)),
{
    let t = s.push(y);
    if crate::flows::spec_has(t, a, b) {
        let j = choose|j: int| 0 <= j < t.len() && (#[trigger] t[j]).0 as int == a && t[j].1 as int == b;
        if j < s.len() {
            assert(s[j] == t[j]);
        }
    }
    if crate::flows::spec_has(s, a, b) {
        let j = choose|j: int| 0 <= j < s.len() && (#[trigger] s[j]).0 as int == a && s[j].1 as int == b;
        assert(t[j] == s[j]);
    }
    if y.0 as int == a && y.1 as int == b {
        assert(t[s.len() as int] == y);
    }
}

/// A node with a mutation is a node of the facts.
pub proof fn lemma_mut_node(w: WFacts, n: int, m: int)
    requires
        s_wf(w),
        s_mutates_at(w, n, m),
    ensures
        0 <= n < w.nodes,
        0 <= m,
{
    if crate::w0301::rel(w.mutates_at@, n, m) {
        let k = choose|k: int| 0 <= k < w.mutates_at@.len() && (#[trigger] w.mutates_at@[k]).0 as int == n
            && w.mutates_at@[k].1 as int == m;
        assert(w.mutates_at@[k].0 < w.nodes);
    } else {
        let c = choose|c: int| #[trigger] crate::w0301::rel(w.performs_at@, n, c) && crate::w0301::rel(w.footprint@, c, m);
        let k = choose|k: int| 0 <= k < w.performs_at@.len() && (#[trigger] w.performs_at@[k]).0 as int == n
            && w.performs_at@[k].1 as int == c;
        assert(w.performs_at@[k].0 < w.nodes);
        let j = choose|j: int| 0 <= j < w.footprint@.len() && (#[trigger] w.footprint@[j]).0 as int == c
            && w.footprint@[j].1 as int == m;
    }
}

// ---------------------------------------------------------------------------
// W0402 and W0703: the mutations of a body
// ---------------------------------------------------------------------------

/// `shared_mutation(P, M) :- mutates_at(P, M), shared_root(S), within(M, S).`
pub open spec fn s_shared_mutation(w: WFacts, shared: Seq<PlaceId>, p: int, m: int) -> bool {
    s_mutates_at(w, p, m) && s_any_within(w, m, shared)
}

/// `needs_decl(P, M) :- mutates_at(P, M), param_rooted(M).`
/// `covered(M) :- needs_decl(_, M), declared_mut(D), within(M, D).`
/// `unauthorized_mut(P, M) :- has_signature(), needs_decl(P, M), !covered(M).`
///
/// `param_rooted(M)` is the flag of place `M` in `rooted`. A place `M` with
/// `needs_decl(P, M)` is `covered` exactly when a declared place holds it.
pub open spec fn s_unauthorized_mut(
    w: WFacts,
    sig: bool,
    rooted: Seq<bool>,
    declared: Seq<PlaceId>,
    p: int,
    m: int,
) -> bool {
    &&& sig
    &&& s_mutates_at(w, p, m)
    &&& crate::flows::spec_flag(rooted, m)
    &&& !s_any_within(w, m, declared)
}

/// The two lists of [`mutation_rules`]: W0402 and W0703.
pub struct MutHits {
    /// `shared_mutation(P, M)`, as rows `(P, M)`.
    pub shared: Vec<(usize, usize)>,
    /// `unauthorized_mut(P, M)`, as rows `(P, M)`.
    pub unauthorized: Vec<(usize, usize)>,
}

/// W0402 and W0703: `shared_mutation(P, M)` and `unauthorized_mut(P, M)`.
///
/// The mutations are those of the verified indexes (`mutates_at` with the
/// rule of the effects). `sig` is `has_signature()`, `rooted` has the flag
/// `param_rooted` of each place. It gives `None` only when a place of
/// `shared` or `declared` is out of range.
pub fn mutation_rules(
    s: &W0301,
    sig: bool,
    rooted: &[bool],
    declared: &[PlaceId],
    shared: &[PlaceId],
) -> (r: Option<MutHits>)
    requires
        s.inv(),
    ensures
        r is None <==> !(s_places_in(s.facts, declared@) && s_places_in(s.facts, shared@)),
        r matches Some(h) ==> forall|p: int, m: int|
            #[trigger] crate::flows::spec_has(h.shared@, p, m) == s_shared_mutation(s.facts, shared@, p, m),
        r matches Some(h) ==> forall|p: int, m: int|
            #[trigger] crate::flows::spec_has(h.unauthorized@, p, m) == s_unauthorized_mut(s.facts, sig, rooted@, declared@, p, m),
{
    if !places_in(s, declared) || !places_in(s, shared) {
        return None;
    }
    let ghost w = s.facts;
    let mut sh: Vec<(usize, usize)> = Vec::new();
    let mut un: Vec<(usize, usize)> = Vec::new();
    let nodes = s.nodes_len();
    let mut n: usize = 0;
    while n < nodes
        invariant
            s.inv(),
            w == s.facts,
            nodes == w.nodes,
            n <= nodes,
            s_places_in(w, declared@),
            s_places_in(w, shared@),
            forall|p: int, m: int|
                #[trigger] crate::flows::spec_has(sh@, p, m) == (p < n && s_shared_mutation(w, shared@, p, m)),
            forall|p: int, m: int|
                #[trigger] crate::flows::spec_has(un@, p, m) == (p < n && s_unauthorized_mut(w, sig, rooted@, declared@, p, m)),
        decreases nodes - n,
    {
        let ms = s.muts(n);
        let mut k: usize = 0;
        while k < ms.len()
            invariant
                s.inv(),
                w == s.facts,
                nodes == w.nodes,
                n < nodes,
                k <= ms@.len(),
                ms@ == s.muts@[n as int]@,
                s_places_in(w, declared@),
                s_places_in(w, shared@),
                forall|p: int, m: int| #[trigger] crate::flows::spec_has(sh@, p, m) == ((p < n && s_shared_mutation(w, shared@, p, m))
                    || (p == n && exists|j: int| 0 <= j < k && ms@[j] as int == m && s_any_within(w, m, shared@))),
                forall|p: int, m: int| #[trigger] crate::flows::spec_has(un@, p, m) == ((p < n && s_unauthorized_mut(w, sig, rooted@, declared@, p, m))
                    || (p == n && exists|j: int| 0 <= j < k && ms@[j] as int == m && sig && crate::flows::spec_flag(rooted@, m)
                        && !s_any_within(w, m, declared@))),
            decreases ms@.len() - k,
        {
            let m = ms[k];
            proof {
                assert(crate::w0301::muts_ok(w, s.muts@));
                assert(crate::w0301::is_place(w, s.muts@[n as int]@[k as int] as int));
            }
            if any_within(s, m, shared) {
                let ghost old = sh@;
                sh.push((n, m));
                proof {
                    assert forall|p: int, m2: int| #[trigger] crate::flows::spec_has(sh@, p, m2) == ((p < n && s_shared_mutation(w, shared@, p, m2))
                        || (p == n && exists|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && s_any_within(w, m2, shared@))) by {
                        lemma_push_has(old, (n, m), p, m2);
                        if p == n && m2 == m as int {
                            assert(ms@[k as int] as int == m2);
                        }
                        if p == n && (exists|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && s_any_within(w, m2, shared@)) {
                            let j = choose|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && s_any_within(w, m2, shared@);
                            if j < k {
                                assert(exists|j: int| 0 <= j < k && ms@[j] as int == m2 && s_any_within(w, m2, shared@));
                            }
                        }
                    }
                }
            } else {
                proof {
                    assert forall|p: int, m2: int| #[trigger] crate::flows::spec_has(sh@, p, m2) == ((p < n && s_shared_mutation(w, shared@, p, m2))
                        || (p == n && exists|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && s_any_within(w, m2, shared@))) by {
                        if p == n && (exists|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && s_any_within(w, m2, shared@)) {
                            let j = choose|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && s_any_within(w, m2, shared@);
                            if j < k {
                                assert(exists|j: int| 0 <= j < k && ms@[j] as int == m2 && s_any_within(w, m2, shared@));
                            }
                        }
                    }
                }
            }
            let flag = m < rooted.len() && rooted[m];
            if sig && flag && !any_within(s, m, declared) {
                let ghost old = un@;
                un.push((n, m));
                proof {
                    assert forall|p: int, m2: int| #[trigger] crate::flows::spec_has(un@, p, m2) == ((p < n && s_unauthorized_mut(w, sig, rooted@, declared@, p, m2))
                        || (p == n && exists|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && sig && crate::flows::spec_flag(rooted@, m2)
                            && !s_any_within(w, m2, declared@))) by {
                        lemma_push_has(old, (n, m), p, m2);
                        if p == n && m2 == m as int {
                            assert(ms@[k as int] as int == m2);
                        }
                        if p == n && (exists|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && sig && crate::flows::spec_flag(rooted@, m2)
                            && !s_any_within(w, m2, declared@)) {
                            let j = choose|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && sig && crate::flows::spec_flag(rooted@, m2)
                                && !s_any_within(w, m2, declared@);
                            if j < k {
                                assert(exists|j: int| 0 <= j < k && ms@[j] as int == m2 && sig && crate::flows::spec_flag(rooted@, m2)
                                    && !s_any_within(w, m2, declared@));
                            }
                        }
                    }
                }
            } else {
                proof {
                    assert forall|p: int, m2: int| #[trigger] crate::flows::spec_has(un@, p, m2) == ((p < n && s_unauthorized_mut(w, sig, rooted@, declared@, p, m2))
                        || (p == n && exists|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && sig && crate::flows::spec_flag(rooted@, m2)
                            && !s_any_within(w, m2, declared@))) by {
                        if p == n && (exists|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && sig && crate::flows::spec_flag(rooted@, m2)
                            && !s_any_within(w, m2, declared@)) {
                            let j = choose|j: int| 0 <= j < k + 1 && ms@[j] as int == m2 && sig && crate::flows::spec_flag(rooted@, m2)
                                && !s_any_within(w, m2, declared@);
                            if j < k {
                                assert(exists|j: int| 0 <= j < k && ms@[j] as int == m2 && sig && crate::flows::spec_flag(rooted@, m2)
                                    && !s_any_within(w, m2, declared@));
                            }
                        }
                    }
                }
            }
            k += 1;
        }
        proof {
            // The mutations of node `n` are exactly the values of its row.
            assert forall|m: int| (exists|j: int| 0 <= j < ms@.len() && ms@[j] as int == m) <==> #[trigger] s_mutates_at(w, n as int, m) by {
                if exists|j: int| 0 <= j < ms@.len() && ms@[j] as int == m {
                    let j = choose|j: int| 0 <= j < ms@.len() && ms@[j] as int == m;
                    assert(crate::w0301::muts_ok(w, s.muts@));
                    assert(s_mutates_at(w, n as int, s.muts@[n as int]@[j] as int));
                }
                if s_mutates_at(w, n as int, m) {
                    lemma_mut_node(w, n as int, m);
                    assert(s.muts@[n as int]@.contains(m as usize));
                    let j = choose|j: int| 0 <= j < ms@.len() && ms@[j] == m as usize;
                    assert(ms@[j] as int == m);
                }
            }
            assert forall|p: int, m: int| #[trigger] crate::flows::spec_has(sh@, p, m) == (p < n + 1 && s_shared_mutation(w, shared@, p, m)) by {
                if p == n && s_shared_mutation(w, shared@, p, m) {
                    assert(s_mutates_at(w, n as int, m));
                }
            }
            assert forall|p: int, m: int| #[trigger] crate::flows::spec_has(un@, p, m) == (p < n + 1 && s_unauthorized_mut(w, sig, rooted@, declared@, p, m)) by {
                if p == n && s_unauthorized_mut(w, sig, rooted@, declared@, p, m) {
                    assert(s_mutates_at(w, n as int, m));
                }
            }
        }
        n += 1;
    }
    proof {
        assert forall|p: int, m: int| #[trigger] crate::flows::spec_has(sh@, p, m) == s_shared_mutation(w, shared@, p, m) by {
            if s_shared_mutation(w, shared@, p, m) {
                lemma_mut_node(w, p, m);
            }
        }
        assert forall|p: int, m: int| #[trigger] crate::flows::spec_has(un@, p, m) == s_unauthorized_mut(w, sig, rooted@, declared@, p, m) by {
            if s_unauthorized_mut(w, sig, rooted@, declared@, p, m) {
                lemma_mut_node(w, p, m);
            }
        }
    }
    Some(MutHits { shared: sh, unauthorized: un })
}

// ---------------------------------------------------------------------------
// The ranges of the facts of the calls
// ---------------------------------------------------------------------------

/// The node `n` is a node of the facts.
pub open spec fn s_node_ok(w: WFacts, n: NodeId) -> bool {
    n.spec_ix() < w.nodes
}

/// The place `p` is a place of the facts.
pub open spec fn s_place_ok(w: WFacts, p: PlaceId) -> bool {
    p.spec_ix() < w.places@.len()
}

/// Each fact `(P, M, I)` of `c` has a node and a place of the facts.
pub open spec fn s_calls_in(w: WFacts, c: Seq<(NodeId, PlaceId, u32)>) -> bool {
    forall|k: int| 0 <= k < c.len() ==> s_node_ok(w, (#[trigger] c[k]).0) && s_place_ok(w, c[k].1)
}

/// Each fact `(P, I, A)` of `c` has a node and a place of the facts.
pub open spec fn s_args_in(w: WFacts, c: Seq<(NodeId, u32, PlaceId)>) -> bool {
    &&& c.len() < crate::verdict::NONE
    &&& forall|k: int| 0 <= k < c.len() ==> s_node_ok(w, (#[trigger] c[k]).0) && s_place_ok(w, c[k].2)
}

/// Each fact `(P, A)` of `c` has a node and a place of the facts.
pub open spec fn s_refs_in(w: WFacts, c: Seq<(NodeId, PlaceId)>) -> bool {
    forall|k: int| 0 <= k < c.len() ==> s_node_ok(w, (#[trigger] c[k]).0) && s_place_ok(w, c[k].1)
}

/// Each fact `(P, I)` of `c` has a node of the facts.
pub open spec fn s_keys_in(w: WFacts, c: Seq<(NodeId, u32)>) -> bool {
    &&& c.len() < crate::verdict::NONE
    &&& forall|k: int| 0 <= k < c.len() ==> s_node_ok(w, (#[trigger] c[k]).0)
}

/// Returns `s_calls_in`.
fn calls_in(s: &W0301, c: &[(NodeId, PlaceId, u32)]) -> (r: bool)
    ensures
        r == s_calls_in(s.facts, c@),
{
    let (nn, np) = (s.facts.nodes, s.facts.places.len());
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            nn == s.facts.nodes,
            np == s.facts.places@.len(),
            forall|j: int| 0 <= j < k ==> s_node_ok(s.facts, (#[trigger] c@[j]).0) && s_place_ok(s.facts, c@[j].1),
        decreases c@.len() - k,
    {
        if c[k].0.ix() >= nn || c[k].1.ix() >= np {
            return false;
        }
        k += 1;
    }
    true
}

/// Returns `s_args_in`.
fn args_in(s: &W0301, c: &[(NodeId, u32, PlaceId)]) -> (r: bool)
    ensures
        r == s_args_in(s.facts, c@),
{
    if c.len() == crate::verdict::NONE {
        return false;
    }
    let (nn, np) = (s.facts.nodes, s.facts.places.len());
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            nn == s.facts.nodes,
            np == s.facts.places@.len(),
            forall|j: int| 0 <= j < k ==> s_node_ok(s.facts, (#[trigger] c@[j]).0) && s_place_ok(s.facts, c@[j].2),
        decreases c@.len() - k,
    {
        if c[k].0.ix() >= nn || c[k].2.ix() >= np {
            return false;
        }
        k += 1;
    }
    true
}

/// Returns `s_refs_in`.
fn refs_in(s: &W0301, c: &[(NodeId, PlaceId)]) -> (r: bool)
    ensures
        r == s_refs_in(s.facts, c@),
{
    let (nn, np) = (s.facts.nodes, s.facts.places.len());
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            nn == s.facts.nodes,
            np == s.facts.places@.len(),
            forall|j: int| 0 <= j < k ==> s_node_ok(s.facts, (#[trigger] c@[j]).0) && s_place_ok(s.facts, c@[j].1),
        decreases c@.len() - k,
    {
        if c[k].0.ix() >= nn || c[k].1.ix() >= np {
            return false;
        }
        k += 1;
    }
    true
}

/// Returns `s_keys_in`.
fn keys_in(s: &W0301, c: &[(NodeId, u32)]) -> (r: bool)
    ensures
        r == s_keys_in(s.facts, c@),
{
    if c.len() == crate::verdict::NONE {
        return false;
    }
    let nn = s.facts.nodes;
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            nn == s.facts.nodes,
            forall|j: int| 0 <= j < k ==> s_node_ok(s.facts, (#[trigger] c@[j]).0),
        decreases c@.len() - k,
    {
        if c[k].0.ix() >= nn {
            return false;
        }
        k += 1;
    }
    true
}

/// The index of the facts `c` by node: row `a` has the positions of the
/// facts at node `a`.
fn by_node3<A: Copy, B: Copy>(n: usize, c: &[(NodeId, A, B)]) -> (out: Vec<Vec<usize>>)
    requires
        forall|k: int| 0 <= k < c@.len() ==> (#[trigger] c@[k]).0.spec_ix() < n,
    ensures
        out@.len() == n,
        forall|a: int, k: int| 0 <= a < n ==> (#[trigger] s_row_has(out@[a]@, k) <==> (0 <= k < c@.len() && c@[k].0.spec_ix() as int == a)),
        forall|a: int, j: int| 0 <= a < n && 0 <= j < out@[a]@.len() ==> #[trigger] out@[a]@[j] < c@.len(),
{
    let mut keys: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            keys@.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] keys@[j] == c@[j].0.spec_ix(),
        decreases c@.len() - k,
    {
        keys.push(c[k].0.ix());
        k += 1;
    }
    index_by(n, &keys)
}

/// The index of the facts `c` by their first id: row `a` has the positions
/// of the facts with the first id `a`.
pub fn by_key2<K: Id, A: Copy>(n: usize, c: &[(K, A)]) -> (out: Vec<Vec<usize>>)
    requires
        forall|k: int| 0 <= k < c@.len() ==> (#[trigger] c@[k]).0.spec_ix() < n,
    ensures
        out@.len() == n,
        forall|a: int, k: int| 0 <= a < n ==> (#[trigger] s_row_has(out@[a]@, k) <==> (0 <= k < c@.len() && c@[k].0.spec_ix() as int == a)),
        forall|a: int, j: int| 0 <= a < n && 0 <= j < out@[a]@.len() ==> #[trigger] out@[a]@[j] < c@.len(),
{
    let mut keys: Vec<usize> = Vec::new();
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            keys@.len() == k,
            forall|j: int| 0 <= j < k ==> #[trigger] keys@[j] == c@[j].0.spec_ix(),
        decreases c@.len() - k,
    {
        keys.push(c[k].0.ix());
        k += 1;
    }
    index_by(n, &keys)
}

// ---------------------------------------------------------------------------
// W0312: `alias_conflict(P, M, A)`
// ---------------------------------------------------------------------------

/// The fact `k` of `call_mut` and the fact `j` of `call_arg` make a
/// conflict: `call_mut(P, M, I), call_arg(P, A, J), I != J, overlaps(M, A)`.
pub open spec fn s_conflict_at(
    w: WFacts,
    cm: Seq<(NodeId, PlaceId, u32)>,
    ca: Seq<(NodeId, PlaceId, u32)>,
    k: int,
    j: int,
) -> bool {
    &&& 0 <= k < cm.len()
    &&& 0 <= j < ca.len()
    &&& cm[k].0 == ca[j].0
    &&& cm[k].2 != ca[j].2
    &&& s_overlaps(w, cm[k].1.spec_ix() as int, ca[j].1.spec_ix() as int)
}

/// The fact `(P, M, A)` of the facts `k` and `j`.
pub open spec fn s_conflict_fact(
    cm: Seq<(NodeId, PlaceId, u32)>,
    ca: Seq<(NodeId, PlaceId, u32)>,
    k: int,
    j: int,
) -> (NodeId, PlaceId, PlaceId) {
    (cm[k].0, cm[k].1, ca[j].1)
}

/// `alias_conflict(P, M, A) :- call_mut(P, M, I), call_arg(P, A, J), I != J, overlaps(M, A).`
pub open spec fn s_alias_conflict(
    w: WFacts,
    cm: Seq<(NodeId, PlaceId, u32)>,
    ca: Seq<(NodeId, PlaceId, u32)>,
    x: (NodeId, PlaceId, PlaceId),
) -> bool {
    exists|k: int, j: int| #[trigger] s_conflict_at(w, cm, ca, k, j) && s_conflict_fact(cm, ca, k, j) == x
}

/// W0312: `alias_conflict(P, M, A)`. `calls` counts the calls of
/// `overlaps`. It gives `None` only when a node or a place of the facts is
/// out of range.
pub fn alias_conflict(
    s: &W0301,
    cm: &[(NodeId, PlaceId, u32)],
    ca: &[(NodeId, PlaceId, u32)],
    calls: &mut u64,
) -> (r: Option<Vec<(NodeId, PlaceId, PlaceId)>>)
    requires
        s.inv(),
    ensures
        r is None <==> !(s_calls_in(s.facts, cm@) && s_calls_in(s.facts, ca@)),
        r matches Some(out) ==> forall|x: (NodeId, PlaceId, PlaceId)|
            #[trigger] out@.contains(x) == s_alias_conflict(s.facts, cm@, ca@, x),
{
    if !calls_in(s, cm) || !calls_in(s, ca) {
        return None;
    }
    let ghost w = s.facts;
    let by = by_node3(s.facts.nodes, ca);
    let mut out: Vec<(NodeId, PlaceId, PlaceId)> = Vec::new();
    let mut k: usize = 0;
    while k < cm.len()
        invariant
            s.inv(),
            w == s.facts,
            k <= cm@.len(),
            s_calls_in(w, cm@),
            s_calls_in(w, ca@),
            by@.len() == w.nodes,
            forall|a: int, j: int| 0 <= a < w.nodes ==> (#[trigger] s_row_has(by@[a]@, j) <==> (0 <= j < ca@.len() && ca@[j].0.spec_ix() as int == a)),
            forall|a: int, j: int| 0 <= a < w.nodes && 0 <= j < by@[a]@.len() ==> #[trigger] by@[a]@[j] < ca@.len(),
            forall|x: (NodeId, PlaceId, PlaceId)| #[trigger] out@.contains(x) == exists|k2: int, j: int|
                k2 < k && #[trigger] s_conflict_at(w, cm@, ca@, k2, j) && s_conflict_fact(cm@, ca@, k2, j) == x,
        decreases cm@.len() - k,
    {
        let (p, m, i) = cm[k];
        let pi = p.ix();
        proof {
            assert(s_node_ok(w, cm@[k as int].0));
        }
        let row = &by[pi];
        let mut t: usize = 0;
        while t < row.len()
            invariant
                s.inv(),
                w == s.facts,
                k < cm@.len(),
                (p, m, i) == cm@[k as int],
                pi == p.spec_ix(),
                pi < w.nodes,
                s_calls_in(w, cm@),
                s_calls_in(w, ca@),
                t <= row@.len(),
                row@ == by@[pi as int]@,
                forall|j: int| 0 <= j < row@.len() ==> #[trigger] row@[j] < ca@.len(),
                forall|j: int| 0 <= j < ca@.len() ==> (s_row_has(row@, j) <==> #[trigger] ca@[j].0.spec_ix() as int == pi as int),
                forall|x: (NodeId, PlaceId, PlaceId)| #[trigger] out@.contains(x) == ((exists|k2: int, j: int|
                    k2 < k && #[trigger] s_conflict_at(w, cm@, ca@, k2, j) && s_conflict_fact(cm@, ca@, k2, j) == x)
                    || (exists|t2: int| 0 <= t2 < t && #[trigger] s_conflict_at(w, cm@, ca@, k as int, row@[t2] as int)
                        && s_conflict_fact(cm@, ca@, k as int, row@[t2] as int) == x)),
            decreases row@.len() - t,
        {
            let j = row[t];
            let (_, a, jj) = ca[j];
            proof {
                assert(s_row_has(row@, j as int));
                NodeId::lemma_ix_inj(ca@[j as int].0, p);
                assert(s_place_ok(w, ca@[j as int].1));
                assert(s_place_ok(w, cm@[k as int].1));
            }
            let hit = if i != jj {
                bump(calls);
                s.overlaps(m.ix(), a.ix())
            } else {
                false
            };
            proof {
                assert(hit == s_conflict_at(w, cm@, ca@, k as int, j as int));
            }
            let ghost old = out@;
            if hit {
                out.push((p, m, a));
            }
            proof {
                assert forall|x: (NodeId, PlaceId, PlaceId)| #[trigger] out@.contains(x) == ((exists|k2: int, j2: int|
                    k2 < k && #[trigger] s_conflict_at(w, cm@, ca@, k2, j2) && s_conflict_fact(cm@, ca@, k2, j2) == x)
                    || (exists|t2: int| 0 <= t2 < t + 1 && #[trigger] s_conflict_at(w, cm@, ca@, k as int, row@[t2] as int)
                        && s_conflict_fact(cm@, ca@, k as int, row@[t2] as int) == x)) by {
                    if hit {
                        lemma_push_value(old, (p, m, a), x);
                    }
                    if exists|t2: int| 0 <= t2 < t + 1 && #[trigger] s_conflict_at(w, cm@, ca@, k as int, row@[t2] as int)
                        && s_conflict_fact(cm@, ca@, k as int, row@[t2] as int) == x {
                        let t2 = choose|t2: int| 0 <= t2 < t + 1 && #[trigger] s_conflict_at(w, cm@, ca@, k as int, row@[t2] as int)
                            && s_conflict_fact(cm@, ca@, k as int, row@[t2] as int) == x;
                        if t2 < t {
                            assert(exists|t3: int| 0 <= t3 < t && #[trigger] s_conflict_at(w, cm@, ca@, k as int, row@[t3] as int)
                                && s_conflict_fact(cm@, ca@, k as int, row@[t3] as int) == x);
                        }
                    }
                    if hit && x == (p, m, a) {
                        assert(s_conflict_fact(cm@, ca@, k as int, row@[t as int] as int) == x);
                    }
                }
            }
            t += 1;
        }
        proof {
            assert forall|x: (NodeId, PlaceId, PlaceId)| #[trigger] out@.contains(x) == exists|k2: int, j: int|
                k2 < k + 1 && #[trigger] s_conflict_at(w, cm@, ca@, k2, j) && s_conflict_fact(cm@, ca@, k2, j) == x by {
                if exists|k2: int, j: int| k2 < k + 1 && #[trigger] s_conflict_at(w, cm@, ca@, k2, j) && s_conflict_fact(cm@, ca@, k2, j) == x {
                    let (k2, j) = choose|k2: int, j: int| k2 < k + 1 && #[trigger] s_conflict_at(w, cm@, ca@, k2, j)
                        && s_conflict_fact(cm@, ca@, k2, j) == x;
                    if k2 == k {
                        NodeId::lemma_ix_inj(ca@[j].0, p);
                        assert(s_row_has(row@, j));
                        let t2 = choose|t2: int| 0 <= t2 < row@.len() && row@[t2] as int == j;
                        assert(s_conflict_at(w, cm@, ca@, k as int, row@[t2] as int));
                    } else {
                        assert(exists|k3: int, j3: int| k3 < k && #[trigger] s_conflict_at(w, cm@, ca@, k3, j3)
                            && s_conflict_fact(cm@, ca@, k3, j3) == x);
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|x: (NodeId, PlaceId, PlaceId)| #[trigger] out@.contains(x) == s_alias_conflict(w, cm@, ca@, x) by {
            if s_alias_conflict(w, cm@, ca@, x) {
                let (k2, j) = choose|k2: int, j: int| #[trigger] s_conflict_at(w, cm@, ca@, k2, j) && s_conflict_fact(cm@, ca@, k2, j) == x;
                assert(k2 < k);
            }
        }
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// W0203: `arg_outside(P, I, A)`
// ---------------------------------------------------------------------------

/// `arg_inside(P, I, A) :- arg_at(P, I, A), param_in(P, I, D), inside_stated(A, D).`
/// (without the fact `arg_at`).
pub open spec fn s_arg_inside(w: WFacts, pin: Seq<(NodeId, u32, PlaceId)>, x: (NodeId, u32, PlaceId)) -> bool {
    exists|j: int|
        0 <= j < pin.len() && (#[trigger] pin[j]).0 == x.0 && pin[j].1 == x.1 && s_inside_stated(
            w,
            x.2.spec_ix() as int,
            pin[j].2.spec_ix() as int,
        )
}

/// `arg_outside(P, I, A) :- arg_at(P, I, A), !arg_inside(P, I, A).`
pub open spec fn s_arg_outside(
    w: WFacts,
    arg_at: Seq<(NodeId, u32, PlaceId)>,
    pin: Seq<(NodeId, u32, PlaceId)>,
    x: (NodeId, u32, PlaceId),
) -> bool {
    arg_at.contains(x) && !s_arg_inside(w, pin, x)
}

/// W0203: `arg_outside(P, I, A)` on `arg_at` and `param_in`. It gives `None`
/// only when a node or a place of the facts is out of range.
pub fn arg_outside(
    s: &W0301,
    arg_at: &[(NodeId, u32, PlaceId)],
    pin: &[(NodeId, u32, PlaceId)],
) -> (r: Option<Vec<(NodeId, u32, PlaceId)>>)
    requires
        s.inv(),
    ensures
        r is None <==> !(s_args_in(s.facts, arg_at@) && s_args_in(s.facts, pin@)),
        r matches Some(out) ==> forall|x: (NodeId, u32, PlaceId)|
            #[trigger] out@.contains(x) == s_arg_outside(s.facts, arg_at@, pin@, x),
{
    if !args_in(s, arg_at) || !args_in(s, pin) {
        return None;
    }
    let ghost w = s.facts;
    let keys = arg_keys(pin);
    let idx = pair_index(&keys);
    let mut out: Vec<(NodeId, u32, PlaceId)> = Vec::new();
    let mut k: usize = 0;
    while k < arg_at.len()
        invariant
            s.inv(),
            w == s.facts,
            k <= arg_at@.len(),
            s_args_in(w, arg_at@),
            s_args_in(w, pin@),
            s_arg_keys(pin@, keys@),
            spec_pair_index(keys@, idx),
            forall|x: (NodeId, u32, PlaceId)| #[trigger] out@.contains(x) == exists|k2: int|
                0 <= k2 < k && #[trigger] arg_at@[k2] == x && !s_arg_inside(w, pin@, x),
        decreases arg_at@.len() - k,
    {
        let x = arg_at[k];
        let (p, i, a) = x;
        proof {
            assert(s_node_ok(w, arg_at@[k as int].0) && s_place_ok(w, arg_at@[k as int].2));
        }
        // The facts of `param_in` with the key `(P, I)`: the positions of
        // the index from the lower bound of the key, while the key is equal.
        let kk = (p.ix(), i);
        let lo = lower_bound(&keys, &idx.p, &kk);
        let mut y = lo;
        let mut inside = false;
        while y < idx.p.len() && !inside && <(usize, u32) as SortKey>::le(&keys[idx.p[y]], &kk)
            invariant
                s.inv(),
                w == s.facts,
                x == arg_at@[k as int],
                (p, i, a) == x,
                kk == (p.spec_ix(), i),
                a.spec_ix() < w.places@.len(),
                s_args_in(w, pin@),
                s_arg_keys(pin@, keys@),
                spec_pair_index(keys@, idx),
                lo <= y <= idx.p@.len(),
                forall|z: int| 0 <= z < lo ==> !<(usize, u32) as SortKey>::s_le(kk, keys@[#[trigger] idx.p@[z] as int]),
                forall|z: int| lo <= z < idx.p@.len() ==> <(usize, u32) as SortKey>::s_le(kk, keys@[#[trigger] idx.p@[z] as int]),
                inside ==> s_arg_inside(w, pin@, x),
                !inside ==> forall|z: int| lo <= z < y ==> !(pin@[#[trigger] idx.p@[z] as int].0 == p && pin@[idx.p@[z] as int].1 == i
                    && s_inside_stated(w, a.spec_ix() as int, pin@[idx.p@[z] as int].2.spec_ix() as int)),
            decreases idx.p@.len() - y,
        {
            let t = idx.p[y];
            let (q, ii, d) = pin[t];
            proof {
                NodeId::lemma_ix_inj(q, p);
                assert(s_place_ok(w, pin@[t as int].2));
            }
            if q.ix() == p.ix() && ii == i && inside_ix(s, a.ix(), d.ix()) {
                inside = true;
            }
            y += 1;
        }
        proof {
            if !inside && s_arg_inside(w, pin@, x) {
                let j = choose|j: int| 0 <= j < pin@.len() && (#[trigger] pin@[j]).0 == x.0 && pin@[j].1 == x.1
                    && s_inside_stated(w, x.2.spec_ix() as int, pin@[j].2.spec_ix() as int);
                assert(keys@[j] == (pin@[j].0.spec_ix(), pin@[j].1));
                assert(s_same(keys@[j], kk));
                let qj = lemma_after_lo(keys@, idx.p@, kk, lo as int, j);
                if qj >= y {
                    lemma_run(keys@, idx.p@, kk, lo as int, qj, y as int);
                }
            }
        }
        let ghost old = out@;
        if !inside {
            out.push(x);
        }
        proof {
            assert forall|y: (NodeId, u32, PlaceId)| #[trigger] out@.contains(y) == exists|k2: int|
                0 <= k2 < k + 1 && #[trigger] arg_at@[k2] == y && !s_arg_inside(w, pin@, y) by {
                if !inside {
                    lemma_push_value(old, x, y);
                }
                if exists|k2: int| 0 <= k2 < k + 1 && #[trigger] arg_at@[k2] == y && !s_arg_inside(w, pin@, y) {
                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && #[trigger] arg_at@[k2] == y && !s_arg_inside(w, pin@, y);
                    if k2 < k {
                        assert(exists|k3: int| 0 <= k3 < k && #[trigger] arg_at@[k3] == y && !s_arg_inside(w, pin@, y));
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|y: (NodeId, u32, PlaceId)| #[trigger] out@.contains(y) == s_arg_outside(w, arg_at@, pin@, y) by {
            if s_arg_outside(w, arg_at@, pin@, y) {
                let k2 = choose|k2: int| 0 <= k2 < arg_at@.len() && arg_at@[k2] == y;
                assert(arg_at@[k2] == y);
            }
        }
    }
    Some(out)
}

/// The keys `(P, I)` of the facts `c` for the index (`pair_index`).
pub open spec fn s_arg_keys(c: Seq<(NodeId, u32, PlaceId)>, keys: Seq<(usize, u32)>) -> bool {
    &&& keys.len() == c.len()
    &&& forall|t: int| 0 <= t < keys.len() ==> #[trigger] keys[t] == (c[t].0.spec_ix(), c[t].1)
}

/// The keys `(P, I)` of the facts `c` (`s_arg_keys`).
fn arg_keys(c: &[(NodeId, u32, PlaceId)]) -> (keys: Vec<(usize, u32)>)
    ensures
        s_arg_keys(c@, keys@),
{
    let mut keys: Vec<(usize, u32)> = Vec::new();
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            keys@.len() == k,
            forall|t: int| 0 <= t < k ==> #[trigger] keys@[t] == (c@[t].0.spec_ix(), c@[t].1),
        decreases c@.len() - k,
    {
        keys.push((c[k].0.ix(), c[k].1));
        k += 1;
    }
    keys
}

/// The keys `(P, I)` of the facts `c` for the index (`pair_index`).
pub open spec fn s_key_keys(c: Seq<(NodeId, u32)>, keys: Seq<(usize, u32)>) -> bool {
    &&& keys.len() == c.len()
    &&& forall|t: int| 0 <= t < keys.len() ==> #[trigger] keys[t] == (c[t].0.spec_ix(), c[t].1)
}

/// The keys `(P, I)` of the facts `c` (`s_key_keys`).
fn key_keys(c: &[(NodeId, u32)]) -> (keys: Vec<(usize, u32)>)
    ensures
        s_key_keys(c@, keys@),
{
    let mut keys: Vec<(usize, u32)> = Vec::new();
    let mut k: usize = 0;
    while k < c.len()
        invariant
            k <= c@.len(),
            keys@.len() == k,
            forall|t: int| 0 <= t < k ==> #[trigger] keys@[t] == (c@[t].0.spec_ix(), c@[t].1),
        decreases c@.len() - k,
    {
        keys.push((c[k].0.ix(), c[k].1));
        k += 1;
    }
    keys
}

// ---------------------------------------------------------------------------
// W0204, W0605: `ref_outside(P, A)`
// ---------------------------------------------------------------------------

/// `ref_inside(P, A) :- ref_at(P, A), ref_in(P, D), inside_stated(A, D).`
/// (without the fact `ref_at`).
pub open spec fn s_ref_inside(w: WFacts, rin: Seq<(NodeId, PlaceId)>, x: (NodeId, PlaceId)) -> bool {
    exists|j: int|
        0 <= j < rin.len() && (#[trigger] rin[j]).0 == x.0 && s_inside_stated(
            w,
            x.1.spec_ix() as int,
            rin[j].1.spec_ix() as int,
        )
}

/// `ref_outside(P, A) :- ref_at(P, A), !ref_inside(P, A).`
pub open spec fn s_ref_outside(
    w: WFacts,
    ref_at: Seq<(NodeId, PlaceId)>,
    rin: Seq<(NodeId, PlaceId)>,
    x: (NodeId, PlaceId),
) -> bool {
    ref_at.contains(x) && !s_ref_inside(w, rin, x)
}

/// W0204, W0605: `ref_outside(P, A)` on `ref_at` and `ref_in`. It gives
/// `None` only when a node or a place of the facts is out of range.
pub fn ref_outside(
    s: &W0301,
    ref_at: &[(NodeId, PlaceId)],
    rin: &[(NodeId, PlaceId)],
) -> (r: Option<Vec<(NodeId, PlaceId)>>)
    requires
        s.inv(),
    ensures
        r is None <==> !(s_refs_in(s.facts, ref_at@) && s_refs_in(s.facts, rin@)),
        r matches Some(out) ==> forall|x: (NodeId, PlaceId)|
            #[trigger] out@.contains(x) == s_ref_outside(s.facts, ref_at@, rin@, x),
{
    if !refs_in(s, ref_at) || !refs_in(s, rin) {
        return None;
    }
    let ghost w = s.facts;
    let by = by_key2(s.facts.nodes, rin);
    let mut out: Vec<(NodeId, PlaceId)> = Vec::new();
    let mut k: usize = 0;
    while k < ref_at.len()
        invariant
            s.inv(),
            w == s.facts,
            k <= ref_at@.len(),
            s_refs_in(w, ref_at@),
            s_refs_in(w, rin@),
            by@.len() == w.nodes,
            forall|a: int, j: int| 0 <= a < w.nodes ==> (#[trigger] s_row_has(by@[a]@, j) <==> (0 <= j < rin@.len() && rin@[j].0.spec_ix() as int == a)),
            forall|a: int, j: int| 0 <= a < w.nodes && 0 <= j < by@[a]@.len() ==> #[trigger] by@[a]@[j] < rin@.len(),
            forall|x: (NodeId, PlaceId)| #[trigger] out@.contains(x) == exists|k2: int|
                0 <= k2 < k && #[trigger] ref_at@[k2] == x && !s_ref_inside(w, rin@, x),
        decreases ref_at@.len() - k,
    {
        let x = ref_at[k];
        let (p, a) = x;
        let pi = p.ix();
        proof {
            assert(s_node_ok(w, ref_at@[k as int].0) && s_place_ok(w, ref_at@[k as int].1));
        }
        let row = &by[pi];
        let mut inside = false;
        let mut t: usize = 0;
        while t < row.len() && !inside
            invariant
                s.inv(),
                w == s.facts,
                x == ref_at@[k as int],
                (p, a) == x,
                pi == p.spec_ix(),
                pi < w.nodes,
                a.spec_ix() < w.places@.len(),
                s_refs_in(w, rin@),
                t <= row@.len(),
                row@ == by@[pi as int]@,
                forall|j: int| 0 <= j < row@.len() ==> #[trigger] row@[j] < rin@.len(),
                forall|j: int| 0 <= j < rin@.len() ==> (s_row_has(row@, j) <==> #[trigger] rin@[j].0.spec_ix() as int == pi as int),
                inside ==> s_ref_inside(w, rin@, x),
                !inside ==> forall|t2: int| 0 <= t2 < t ==> !s_inside_stated(
                    w,
                    a.spec_ix() as int,
                    (#[trigger] rin@[row@[t2] as int]).1.spec_ix() as int,
                ),
            decreases row@.len() - t,
        {
            let j = row[t];
            let (_, d) = rin[j];
            proof {
                assert(s_row_has(row@, j as int));
                NodeId::lemma_ix_inj(rin@[j as int].0, p);
                assert(s_place_ok(w, rin@[j as int].1));
            }
            if inside_ix(s, a.ix(), d.ix()) {
                inside = true;
            }
            t += 1;
        }
        proof {
            if !inside && s_ref_inside(w, rin@, x) {
                let j = choose|j: int| 0 <= j < rin@.len() && (#[trigger] rin@[j]).0 == x.0
                    && s_inside_stated(w, x.1.spec_ix() as int, rin@[j].1.spec_ix() as int);
                assert(s_row_has(row@, j));
                let t2 = choose|t2: int| 0 <= t2 < row@.len() && row@[t2] as int == j;
                assert(rin@[row@[t2] as int] == rin@[j]);
            }
        }
        let ghost old = out@;
        if !inside {
            out.push(x);
        }
        proof {
            assert forall|y: (NodeId, PlaceId)| #[trigger] out@.contains(y) == exists|k2: int|
                0 <= k2 < k + 1 && #[trigger] ref_at@[k2] == y && !s_ref_inside(w, rin@, y) by {
                if !inside {
                    lemma_push_value(old, x, y);
                }
                if exists|k2: int| 0 <= k2 < k + 1 && #[trigger] ref_at@[k2] == y && !s_ref_inside(w, rin@, y) {
                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && #[trigger] ref_at@[k2] == y && !s_ref_inside(w, rin@, y);
                    if k2 < k {
                        assert(exists|k3: int| 0 <= k3 < k && #[trigger] ref_at@[k3] == y && !s_ref_inside(w, rin@, y));
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|y: (NodeId, PlaceId)| #[trigger] out@.contains(y) == s_ref_outside(w, ref_at@, rin@, y) by {
            if s_ref_outside(w, ref_at@, rin@, y) {
                let k2 = choose|k2: int| 0 <= k2 < ref_at@.len() && ref_at@[k2] == y;
                assert(ref_at@[k2] == y);
            }
        }
    }
    Some(out)
}

// ---------------------------------------------------------------------------
// W0406: `not_uniq(P, I)`
// ---------------------------------------------------------------------------

/// `not_uniq(P, I) :- uniq_param(P, I), arg_aliased(P, I).`
pub open spec fn s_not_uniq(uniq_param: Seq<(NodeId, u32)>, aliased: Seq<(NodeId, u32)>, x: (NodeId, u32)) -> bool {
    uniq_param.contains(x) && aliased.contains(x)
}

/// W0406: `not_uniq(P, I)` on `uniq_param` and `arg_aliased`. It gives
/// `None` only when a node of the facts is out of range.
pub fn not_uniq(s: &W0301, uniq_param: &[(NodeId, u32)], aliased: &[(NodeId, u32)]) -> (r: Option<
    Vec<(NodeId, u32)>,
>)
    ensures
        r is None <==> !(s_keys_in(s.facts, uniq_param@) && s_keys_in(s.facts, aliased@)),
        r matches Some(out) ==> forall|x: (NodeId, u32)| #[trigger] out@.contains(x) == s_not_uniq(uniq_param@, aliased@, x),
{
    if !keys_in(s, uniq_param) || !keys_in(s, aliased) {
        return None;
    }
    let ghost w = s.facts;
    let keys = key_keys(aliased);
    let idx = pair_index(&keys);
    let mut out: Vec<(NodeId, u32)> = Vec::new();
    let mut k: usize = 0;
    while k < uniq_param.len()
        invariant
            w == s.facts,
            k <= uniq_param@.len(),
            s_key_keys(aliased@, keys@),
            spec_pair_index(keys@, idx),
            forall|x: (NodeId, u32)| #[trigger] out@.contains(x) == exists|k2: int|
                0 <= k2 < k && #[trigger] uniq_param@[k2] == x && aliased@.contains(x),
        decreases uniq_param@.len() - k,
    {
        let x = uniq_param[k];
        let found = has_pair(&keys, &idx, (x.0.ix(), x.1));
        proof {
            if found {
                let t = choose|t: int| 0 <= t < keys@.len() && #[trigger] keys@[t] == (x.0.spec_ix(), x.1);
                NodeId::lemma_ix_inj(aliased@[t].0, x.0);
                assert(aliased@[t] == x);
            }
            if aliased@.contains(x) {
                let t = choose|t: int| 0 <= t < aliased@.len() && aliased@[t] == x;
                assert(keys@[t] == (x.0.spec_ix(), x.1));
            }
        }
        let ghost old = out@;
        if found {
            out.push(x);
        }
        proof {
            assert forall|y: (NodeId, u32)| #[trigger] out@.contains(y) == exists|k2: int|
                0 <= k2 < k + 1 && #[trigger] uniq_param@[k2] == y && aliased@.contains(y) by {
                if found {
                    lemma_push_value(old, x, y);
                }
                if exists|k2: int| 0 <= k2 < k + 1 && #[trigger] uniq_param@[k2] == y && aliased@.contains(y) {
                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && #[trigger] uniq_param@[k2] == y && aliased@.contains(y);
                    if k2 < k {
                        assert(exists|k3: int| 0 <= k3 < k && #[trigger] uniq_param@[k3] == y && aliased@.contains(y));
                    }
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|y: (NodeId, u32)| #[trigger] out@.contains(y) == s_not_uniq(uniq_param@, aliased@, y) by {
            if s_not_uniq(uniq_param@, aliased@, y) {
                let k2 = choose|k2: int| 0 <= k2 < uniq_param@.len() && uniq_param@[k2] == y;
                assert(uniq_param@[k2] == y);
            }
        }
    }
    Some(out)
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_index_holds_the_positions_of_each_key() {
        let out = index_by(3, &vec![2, 0, 2]);
        assert_eq!(out, vec![vec![1], vec![], vec![0, 2]]);
    }
}
