//! The input facts of the spec that come from the places (track P, "The
//! input facts as built" in `docs/plan/core-ir.md` 6).
//!
//! The bridge (`weft_check::bridge::each_fact`) gives the spec
//! `spec/weft.dl` its input facts. It reads them from the tables
//! ([`Tables`], `FnFacts::tables`) and the tables of the effect names
//! (`eff_names::EffTables`): the same values that the verified checks read.
//! Most input relations are lists of the tables, which the bridge writes
//! one fact for each item. The other input relations come from the places.
//! This module computes them, with exact postconditions:
//!
//! - [`place_facts`] gives `unstable(P)`, `wildcard(P)`, `one_place(P)` and
//!   `param_rooted(P)` for each place (`s_place_facts`). The flags
//!   `wildcard` and `one_place` are the flags of the place rows of
//!   `tables::fact_rows` (`spec_place_of`).
//! - [`step_pairs`] gives `step_alias(P, Q)` and `step_within(P, Q)`: the
//!   pairs of places with the same root and the same number of steps, with
//!   last steps that alias or that are one within the other
//!   (`s_step_pairs`). It sorts the places by root, depth and the class of
//!   the last step (`places::spec_step_class`), and compares only the
//!   places of one class. Steps of different classes have no relation
//!   (`places::lemma_step_class`), so no pair is lost.
//!
//! `proofs/link` includes this file (`proofs/link/src/input_link.rs`).

// The Verus code compares lengths and returns early in the forms that
// Verus reads.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::missing_const_for_fn,
    clippy::semicolon_if_nothing_returned,
    clippy::branches_sharing_code,
    clippy::if_not_else
)]

#[allow(clippy::wildcard_imports)]
use crate::places::*;
#[allow(clippy::wildcard_imports)]
use crate::sorted::*;
#[allow(clippy::wildcard_imports)]
use crate::tables::*;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The facts of each place
// ---------------------------------------------------------------------------

/// The input facts of one place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PlaceFacts {
    /// `unstable(P)`: the last step is unstable.
    pub unstable: bool,
    /// `wildcard(P)`: the last step is a wildcard step.
    pub wildcard: bool,
    /// `one_place(P)`: the last step is a one-place wildcard step.
    pub one_place: bool,
    /// `param_rooted(P)` (`tables::s_param_rooted`).
    pub param_rooted: bool,
}

/// The facts `f` are the input facts of the place `k` of the tables `t`.
pub open spec fn s_place_facts(t: Tables, k: int, f: PlaceFacts) -> bool {
    let s = t.places@[k].steps@;
    &&& f.unstable == (s.len() > 0 && s.last().unstable)
    &&& f.wildcard == (s.len() > 0 && spec_wild_step(s.last()))
    &&& f.one_place == (s.len() > 0 && spec_one_step(s.last()))
    &&& f.param_rooted == s_param_rooted(t, k)
}

/// The input facts of each place (`s_place_facts`).
pub fn place_facts(t: &Tables) -> (r: Vec<PlaceFacts>)
    ensures
        r@.len() == t.places@.len(),
        forall|k: int| 0 <= k < t.places@.len() ==> s_place_facts(*t, k, #[trigger] r@[k]),
{
    let rooted = param_rooted(t);
    let mut r: Vec<PlaceFacts> = Vec::new();
    let mut i: usize = 0;
    while i < t.places.len()
        invariant
            i <= t.places@.len(),
            rooted@ == Seq::new(t.places@.len(), |k: int| s_param_rooted(*t, k)),
            r@.len() == i,
            forall|k: int| 0 <= k < i ==> s_place_facts(*t, k, #[trigger] r@[k]),
        decreases t.places@.len() - i,
    {
        let steps = &t.places[i].steps;
        let n = steps.len();
        let f = if n == 0 {
            PlaceFacts { unstable: false, wildcard: false, one_place: false, param_rooted: rooted[i] }
        } else {
            let last = &steps[n - 1];
            PlaceFacts {
                unstable: last.unstable,
                wildcard: is_wild_step(last),
                one_place: is_one_step(last),
                param_rooted: rooted[i],
            }
        };
        r.push(f);
        i += 1;
    }
    r
}

// ---------------------------------------------------------------------------
// The pairs of last steps
// ---------------------------------------------------------------------------

/// The key of a place: the number of steps, the root and the class of the
/// last step. The places that can have a step relation have equal keys.
pub type PlaceKey = (usize, u32, u8, u32);

impl SortKey for (usize, u32, u8, u32) {
    open spec fn s_le(a: Self, b: Self) -> bool {
        a.0 < b.0 || (a.0 == b.0 && (a.1 < b.1 || (a.1 == b.1 && (a.2 < b.2 || (a.2 == b.2 && a.3
            <= b.3)))))
    }

    proof fn lemma_total(a: Self, b: Self) {
    }

    proof fn lemma_trans(a: Self, b: Self, c: Self) {
    }

    fn le(a: &Self, b: &Self) -> (r: bool) {
        a.0 < b.0 || (a.0 == b.0 && (a.1 < b.1 || (a.1 == b.1 && (a.2 < b.2 || (a.2 == b.2 && a.3
            <= b.3)))))
    }
}

/// The key of the place `p` (`PlaceKey`). A place with no steps has the
/// class `(0, 0)`.
pub open spec fn s_key(p: TPlace) -> PlaceKey {
    let s = p.steps@;
    let c = if s.len() > 0 {
        spec_step_class(s.last())
    } else {
        (0u8, 0u32)
    };
    (s.len() as usize, p.root.0, c.0, c.1)
}

/// The key of the place `p` (`s_key`).
fn key_of(p: &TPlace) -> (k: PlaceKey)
    ensures
        k == s_key(*p),
{
    let n = p.steps.len();
    let c = if n == 0 {
        (0u8, 0u32)
    } else {
        step_class(&p.steps[n - 1])
    };
    (n, p.root.0, c.0, c.1)
}

/// The places `a` and `b` of the tables have last steps that the spec
/// compares: the same root and the same number of steps, at least one.
pub open spec fn s_comparable(t: Tables, a: int, b: int) -> bool {
    &&& 0 <= a < t.places@.len()
    &&& 0 <= b < t.places@.len()
    &&& t.places@[a].steps@.len() > 0
    &&& t.places@[a].steps@.len() == t.places@[b].steps@.len()
    &&& t.places@[a].root == t.places@[b].root
}

/// `step_alias(P, Q)` on the places `a` and `b`.
pub open spec fn s_step_alias(t: Tables, a: int, b: int) -> bool {
    s_comparable(t, a, b) && spec_step_alias(t.places@[a].steps@.last(), t.places@[b].steps@.last())
}

/// `step_within(P, Q)` on the places `a` and `b`.
pub open spec fn s_step_within(t: Tables, a: int, b: int) -> bool {
    s_comparable(t, a, b) && spec_step_within(t.places@[a].steps@.last(), t.places@[b].steps@.last())
}

/// A pair of places with a step relation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StepPair {
    /// The place `P`.
    pub a: usize,
    /// The place `Q`.
    pub b: usize,
    /// `step_alias(P, Q)`.
    pub alias: bool,
    /// `step_within(P, Q)`.
    pub within: bool,
}

/// The list `r` has an item for the places `a` and `b`.
pub open spec fn s_has_pair(r: Seq<StepPair>, a: int, b: int) -> bool {
    exists|k: int| 0 <= k < r.len() && (#[trigger] r[k]).a as int == a && r[k].b as int == b
}

/// Each item of `r` is a pair with a step relation, with the two flags of
/// the spec.
pub open spec fn s_pairs_sound(t: Tables, r: Seq<StepPair>) -> bool {
    forall|k: int|
        0 <= k < r.len() ==> {
            let e = #[trigger] r[k];
            &&& e.alias == s_step_alias(t, e.a as int, e.b as int)
            &&& e.within == s_step_within(t, e.a as int, e.b as int)
            &&& (e.alias || e.within)
        }
}

/// The pairs `r` are exactly the pairs of `step_alias(P, Q)` and
/// `step_within(P, Q)` of the tables `t`, each with its two flags.
pub open spec fn s_step_pairs(t: Tables, r: Seq<StepPair>) -> bool {
    &&& s_pairs_sound(t, r)
    &&& forall|a: int, b: int| #[trigger] s_step_alias(t, a, b) ==> s_has_pair(r, a, b)
    &&& forall|a: int, b: int| #[trigger] s_step_within(t, a, b) ==> s_has_pair(r, a, b)
}

/// A pair with a step relation has equal keys.
proof fn lemma_related_keys(t: Tables, a: int, b: int)
    requires
        s_step_alias(t, a, b) || s_step_within(t, a, b),
    ensures
        s_key(t.places@[a]) == s_key(t.places@[b]),
{
    lemma_step_class(t.places@[a].steps@.last(), t.places@[b].steps@.last());
}

/// A pair item stays in the list when the list grows.
proof fn lemma_has_pair_push(r: Seq<StepPair>, e: StepPair, a: int, b: int)
    requires
        s_has_pair(r, a, b),
    ensures
        s_has_pair(r.push(e), a, b),
{
    let k = choose|k: int| 0 <= k < r.len() && (#[trigger] r[k]).a as int == a && r[k].b as int == b;
    assert(r.push(e)[k] == r[k]);
}

/// The pairs of `step_alias(P, Q)` and `step_within(P, Q)`
/// (`s_step_pairs`). Each place `a` with a last step looks up the places
/// with its key in a sorted index and compares its last step with theirs.
pub fn step_pairs(t: &Tables) -> (r: Vec<StepPair>)
    ensures
        s_step_pairs(*t, r@),
{
    let n = t.places.len();
    let mut keys: Vec<PlaceKey> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            n == t.places@.len(),
            i <= n,
            keys@.len() == i,
            forall|k: int| 0 <= k < i ==> #[trigger] keys@[k] == s_key(t.places@[k]),
        decreases n - i,
    {
        keys.push(key_of(&t.places[i]));
        i += 1;
    }
    let p = sort_index(&keys);
    let mut out: Vec<StepPair> = Vec::new();
    let mut a: usize = 0;
    while a < n
        invariant
            n == t.places@.len(),
            a <= n,
            keys@.len() == n,
            forall|k: int| 0 <= k < n ==> #[trigger] keys@[k] == s_key(t.places@[k]),
            s_sort_index(keys@, p@),
            s_pairs_sound(*t, out@),
            forall|x: int, b: int|
                0 <= x < a && (s_step_alias(*t, x, b) || s_step_within(*t, x, b)) ==> s_has_pair(
                    out@,
                    x,
                    b,
                ),
        decreases n - a,
    {
        let sa = &t.places[a].steps;
        if sa.len() > 0 {
            let ka = keys[a];
            let lo = lower_bound(&keys, &p, &ka);
            let mut q: usize = lo;
            let mut more = true;
            while more && q < p.len()
                invariant
                    n == t.places@.len(),
                    a < n,
                    sa@ == t.places@[a as int].steps@,
                    sa@.len() > 0,
                    keys@.len() == n,
                    forall|k: int| 0 <= k < n ==> #[trigger] keys@[k] == s_key(t.places@[k]),
                    ka == keys@[a as int],
                    s_sort_index(keys@, p@),
                    lo <= q <= p@.len(),
                    forall|y: int| 0 <= y < lo ==> !<PlaceKey as SortKey>::s_le(ka, keys@[#[trigger] p@[y] as int]),
                    forall|y: int| lo <= y < p@.len() ==> <PlaceKey as SortKey>::s_le(ka, keys@[#[trigger] p@[y] as int]),
                    !more ==> q < p@.len() && !s_same(keys@[p@[q as int] as int], ka),
                    s_pairs_sound(*t, out@),
                    forall|x: int, b: int|
                        0 <= x < a && (s_step_alias(*t, x, b) || s_step_within(*t, x, b)) ==> s_has_pair(
                            out@,
                            x,
                            b,
                        ),
                    forall|y: int|
                        lo <= y < q && (s_step_alias(*t, a as int, #[trigger] p@[y] as int) || s_step_within(
                            *t,
                            a as int,
                            p@[y] as int,
                        )) ==> s_has_pair(out@, a as int, p@[y] as int),
                decreases p@.len() - q + (if more { 1int } else { 0int }),
            {
                let b = p[q];
                if !<PlaceKey as SortKey>::le(&keys[b], &ka) {
                    more = false;
                } else {
                    proof {
                        assert(keys@[b as int] == ka);
                    }
                    let sb = &t.places[b].steps;
                    let x = &sa[sa.len() - 1];
                    let y = &sb[sb.len() - 1];
                    let al = step_alias(x, y);
                    let wi = step_within(x, y);
                    let ghost before = out@;
                    if al || wi {
                        out.push(StepPair { a, b, alias: al, within: wi });
                        proof {
                            assert forall|k: int| 0 <= k < out@.len() implies {
                                let e = #[trigger] out@[k];
                                &&& e.alias == s_step_alias(*t, e.a as int, e.b as int)
                                &&& e.within == s_step_within(*t, e.a as int, e.b as int)
                                &&& (e.alias || e.within)
                            } by {
                                if k < before.len() {
                                    assert(out@[k] == before[k]);
                                }
                            }
                            assert forall|x2: int, b2: int|
                                0 <= x2 < a && (s_step_alias(*t, x2, b2) || s_step_within(*t, x2, b2)) implies s_has_pair(
                                out@,
                                x2,
                                b2,
                            ) by {
                                lemma_has_pair_push(before, out@.last(), x2, b2);
                                assert(before.push(out@.last()) == out@);
                            }
                            assert forall|y2: int|
                                lo <= y2 < q + 1 && (s_step_alias(*t, a as int, #[trigger] p@[y2] as int)
                                    || s_step_within(*t, a as int, p@[y2] as int)) implies s_has_pair(
                                out@,
                                a as int,
                                p@[y2] as int,
                            ) by {
                                if y2 < q {
                                    lemma_has_pair_push(before, out@.last(), a as int, p@[y2] as int);
                                    assert(before.push(out@.last()) == out@);
                                } else {
                                    assert(out@[before.len() as int].a == a);
                                }
                            }
                        }
                    }
                    q += 1;
                }
            }
            proof {
                assert forall|b2: int| s_step_alias(*t, a as int, b2) || s_step_within(*t, a as int, b2) implies s_has_pair(
                    out@,
                    a as int,
                    b2,
                ) by {
                    lemma_related_keys(*t, a as int, b2);
                    assert(p@.contains(b2 as usize));
                    let y = choose|y: int| 0 <= y < p@.len() && p@[y] == b2 as usize;
                    assert(keys@[p@[y] as int] == ka);
                    if y < lo {
                        assert(!<PlaceKey as SortKey>::s_le(ka, keys@[p@[y] as int]));
                    }
                    if y >= q {
                        lemma_run(keys@, p@, ka, lo as int, y, q as int);
                    }
                }
                assert forall|x2: int, b2: int|
                    0 <= x2 < a + 1 && (s_step_alias(*t, x2, b2) || s_step_within(*t, x2, b2)) implies s_has_pair(
                    out@,
                    x2,
                    b2,
                ) by {
                }
            }
        } else {
            proof {
                assert forall|x2: int, b2: int|
                    0 <= x2 < a + 1 && (s_step_alias(*t, x2, b2) || s_step_within(*t, x2, b2)) implies s_has_pair(
                    out@,
                    x2,
                    b2,
                ) by {
                }
            }
        }
        a += 1;
    }
    out
}

} // verus!
