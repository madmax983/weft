//! The steps from the verified decisions to the verdict of the checker
//! (track P, "The row form as built" in `docs/plan/core-ir.md` 6).
//!
//! - [`error_ids`] gives the W0301 errors of the verified search
//!   (`w0301_search::errors`) as typed facts `(VarId, NodeId)`, in the order
//!   of the hits (`spec_hit_rows`). The checker puts them into
//!   `Violations::error`. With the postcondition of `errors`, a typed fact
//!   is in the result exactly when the spec has `error(R, P)` on the rows
//!   (`tables_link::thm_error_ids_exact`).
//! - [`uncovered`] compares the keys of the violations of the checker with
//!   the keys that the error diagnostics hold. It gives exactly the
//!   violations that no error diagnostic holds (`spec_uncovered`). The
//!   driver gives each of them an error diagnostic of its own. So a body
//!   with a violation always has an error diagnostic, and the program is
//!   not accepted (`tables_link::thm_cover`).
//!
//! `proofs/link` includes this file (`proofs/link/src/tables_link.rs`).

// The Verus code compares lengths, casts, matches and returns early in
// the forms that Verus reads.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::ptr_arg,
    clippy::if_not_else,
    clippy::branches_sharing_code,
    clippy::semicolon_if_nothing_returned,
    clippy::wildcard_imports
)]

use crate::ids::{ids2, NodeId, VarId};
use crate::sorted::*;
use crate::w0301_search::WHit;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The W0301 errors
// ---------------------------------------------------------------------------

/// The pairs `(var, node)` of the hits, in order.
pub open spec fn spec_hit_rows(hits: Seq<WHit>) -> Seq<(usize, usize)> {
    Seq::new(hits.len(), |k: int| (hits[k].var, hits[k].node))
}

/// The pairs `(var, node)` of the hits.
fn hit_rows(hits: &Vec<WHit>) -> (r: Vec<(usize, usize)>)
    ensures
        r@ == spec_hit_rows(hits@),
{
    let mut r: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < hits.len()
        invariant
            i <= hits@.len(),
            r@ =~= spec_hit_rows(hits@).subrange(0, i as int),
        decreases hits@.len() - i,
    {
        let h = hits[i];
        r.push((h.var, h.node));
        proof {
            assert(spec_hit_rows(hits@).subrange(0, i as int + 1) =~= spec_hit_rows(hits@).subrange(0, i as int).push(
                (h.var, h.node),
            ));
        }
        i += 1;
    }
    proof {
        assert(spec_hit_rows(hits@).subrange(0, hits@.len() as int) =~= spec_hit_rows(hits@));
    }
    r
}

/// The W0301 errors of the hits as typed facts: fact `k` has the ids of
/// hit `k`. `None` only when an index does not fit in an id.
pub fn error_ids(hits: &Vec<WHit>) -> (res: Option<Vec<(VarId, NodeId)>>)
    ensures
        res matches Some(t) ==> crate::ids::spec_ix2(t@) == spec_hit_rows(hits@),
        res is None <==> !crate::ids::spec_fit2(spec_hit_rows(hits@)),
{
    let r = hit_rows(hits);
    ids2(r.as_slice())
}

// ---------------------------------------------------------------------------
// The cover of the violations
// ---------------------------------------------------------------------------

/// The list `have` has the key `k`.
pub open spec fn spec_has_key(have: Seq<Vec<u8>>, k: Seq<u8>) -> bool {
    exists|j: int| 0 <= j < have.len() && (#[trigger] have[j])@ == k
}

/// The list `out` has the index `i`.
pub open spec fn spec_listed(out: Seq<usize>, i: int) -> bool {
    exists|k: int| 0 <= k < out.len() && out[k] as int == i
}

/// The indices `out` are exactly the keys of `want` that `have` does not
/// have, in increasing order.
pub open spec fn spec_uncovered(want: Seq<Vec<u8>>, have: Seq<Vec<u8>>, out: Seq<usize>) -> bool {
    &&& forall|i: int| #[trigger] spec_listed(out, i) <==> (0 <= i < want.len() && !spec_has_key(have, want[i]@))
    &&& forall|a: int, b: int| 0 <= a < b < out.len() ==> out[a] < out[b]
}

// ---------------------------------------------------------------------------
// The index of the keys
// ---------------------------------------------------------------------------

/// The mark of "no key" in the indexes.
pub const NONE: usize = usize::MAX;

/// The list `have` has the key `k`. `p` is the sorted index of the keys
/// (`sorted::s_sort_index`), and a binary search finds `k`.
pub fn has_key_sorted(have: &Vec<Vec<u8>>, p: &Vec<usize>, k: &Vec<u8>) -> (r: bool)
    requires
        s_sort_index(have@, p@),
    ensures
        r == spec_has_key(have@, k@),
{
    let r = find(have, p, k);
    proof {
        if r {
            let t = choose|t: int| 0 <= t < have@.len() && #[trigger] s_same(have@[t], *k);
            lemma_same_bytes(have@[t], *k);
            assert(have@[t]@ == k@);
        }
        if spec_has_key(have@, k@) {
            let t = choose|t: int| 0 <= t < have@.len() && (#[trigger] have@[t])@ == k@;
            lemma_same_bytes(have@[t], *k);
            assert(s_same(have@[t], *k));
        }
    }
    r
}

/// The indices of the keys of `want` that `have` does not have, in
/// increasing order (`spec_uncovered`).
pub fn uncovered(want: &Vec<Vec<u8>>, have: &Vec<Vec<u8>>) -> (out: Vec<usize>)
    ensures
        spec_uncovered(want@, have@, out@),
{
    let mut out: Vec<usize> = Vec::new();
    // The sorted index of the keys of `have`: each look-up is a binary
    // search, with `O(log n)` comparisons of keys.
    let p = sort_index(have);
    let mut i: usize = 0;
    while i < want.len()
        invariant
            s_sort_index(have@, p@),
            i <= want@.len(),
            forall|x: int| #[trigger] spec_listed(out@, x) <==> (0 <= x < i && !spec_has_key(have@, want@[x]@)),
            forall|a: int, b: int| 0 <= a < b < out@.len() ==> out@[a] < out@[b],
            forall|a: int| 0 <= a < out@.len() ==> out@[a] < i,
        decreases want@.len() - i,
    {
        let ghost old = out@;
        let found = has_key_sorted(have, &p, &want[i]);
        if !found {
            out.push(i);
            proof {
                assert forall|x: int| #[trigger] spec_listed(out@, x) <==> (0 <= x < i + 1 && !spec_has_key(
                    have@,
                    want@[x]@,
                )) by {
                    if spec_listed(out@, x) {
                        let k = choose|k: int| 0 <= k < out@.len() && out@[k] as int == x;
                        if k < old.len() {
                            assert(spec_listed(old, x));
                        }
                    }
                    if 0 <= x < i + 1 && !spec_has_key(have@, want@[x]@) {
                        if x < i {
                            assert(spec_listed(old, x));
                            let k = choose|k: int| 0 <= k < old.len() && old[k] as int == x;
                            assert(out@[k] == old[k]);
                        } else {
                            assert(out@[old.len() as int] as int == x);
                        }
                    }
                }
            }
        } else {
            proof {
                assert forall|x: int| #[trigger] spec_listed(out@, x) <==> (0 <= x < i + 1 && !spec_has_key(
                    have@,
                    want@[x]@,
                )) by {
                    if spec_listed(out@, x) {
                        let k = choose|k: int| 0 <= k < out@.len() && out@[k] as int == x;
                        assert(out@[k] < i);
                    }
                }
            }
        }
        i += 1;
    }
    out
}

} // verus!
