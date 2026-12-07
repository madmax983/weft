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
    clippy::semicolon_if_nothing_returned
)]

use crate::ids::{ids2, NodeId, VarId};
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

/// The two byte strings are equal.
pub fn same_bytes(a: &Vec<u8>, b: &Vec<u8>) -> (r: bool)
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
            forall|k: int| 0 <= k < i ==> a@[k] == b@[k],
        decreases a@.len() - i,
    {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    proof {
        assert(a@ =~= b@);
    }
    true
}

/// The list `have` has the key `k`.
pub fn has_key(have: &Vec<Vec<u8>>, k: &Vec<u8>) -> (r: bool)
    ensures
        r == spec_has_key(have@, k@),
{
    let mut j: usize = 0;
    while j < have.len()
        invariant
            j <= have@.len(),
            forall|x: int| 0 <= x < j ==> (#[trigger] have@[x])@ != k@,
        decreases have@.len() - j,
    {
        if same_bytes(&have[j], k) {
            return true;
        }
        j += 1;
    }
    false
}

// ---------------------------------------------------------------------------
// The index of the keys
// ---------------------------------------------------------------------------

/// The mark of "no key" in the index.
pub const NONE: usize = usize::MAX;

/// The largest count of buckets of the index.
pub const MAX_BUCKETS: usize = 0x100_0000;

/// The hash of the bytes `s` into `m` buckets: each byte, in order,
/// `h = (h * 31 + b) % m`. Equal bytes have equal hashes.
pub open spec fn spec_hash(s: Seq<u8>, m: nat) -> nat
    decreases s.len(),
{
    if s.len() == 0 || m == 0 {
        0
    } else {
        ((spec_hash(s.drop_last(), m) * 31 + s.last() as nat) % m) as nat
    }
}

/// The hash of the bytes `k` into `m` buckets (`spec_hash`).
pub fn hash(k: &Vec<u8>, m: usize) -> (h: usize)
    requires
        0 < m <= MAX_BUCKETS,
    ensures
        h as nat == spec_hash(k@, m as nat),
        h < m,
{
    let mut h: usize = 0;
    let mut i: usize = 0;
    proof {
        assert(k@.subrange(0, 0).len() == 0);
    }
    while i < k.len()
        invariant
            0 < m <= MAX_BUCKETS,
            i <= k@.len(),
            h < m,
            h as nat == spec_hash(k@.subrange(0, i as int), m as nat),
        decreases k@.len() - i,
    {
        let ghost old = h;
        proof {
            assert(h * 31 + 255 < 32 * MAX_BUCKETS) by (nonlinear_arith)
                requires
                    h < m,
                    m <= MAX_BUCKETS,
            ;
        }
        h = (h * 31 + k[i] as usize) % m;
        proof {
            let s = k@.subrange(0, i as int + 1);
            assert(s.drop_last() =~= k@.subrange(0, i as int));
            assert(s.last() == k@[i as int]);
        }
        i += 1;
    }
    proof {
        assert(k@.subrange(0, k@.len() as int) =~= k@);
    }
    h
}

/// The hashes `hs` of the keys `have`.
pub open spec fn spec_hashes(have: Seq<Vec<u8>>, m: nat, hs: Seq<usize>) -> bool {
    &&& hs.len() == have.len()
    &&& forall|t: int| 0 <= t < hs.len() ==> (#[trigger] hs[t]) as nat == spec_hash(have[t]@, m) && hs[t] < m
}

/// `x` is the last key before `lim` (all keys if `lim` is the count) with
/// the hash `b`, or `NONE` if no such key is before `lim`.
pub open spec fn spec_last_before(hs: Seq<usize>, b: usize, lim: int, x: usize) -> bool {
    if x == NONE {
        forall|t: int| 0 <= t < lim ==> #[trigger] hs[t] != b
    } else {
        &&& x < lim
        &&& hs[x as int] == b
        &&& forall|t: int| x < t < lim ==> #[trigger] hs[t] != b
    }
}

/// The index of the keys: for each bucket `b`, `head[b]` is the last key
/// with the hash `b`; for each key `t`, `next[t]` is the last key before
/// `t` with the same hash.
pub open spec fn spec_index(hs: Seq<usize>, m: nat, head: Seq<usize>, next: Seq<usize>) -> bool {
    &&& head.len() == m
    &&& next.len() == hs.len()
    &&& hs.len() < NONE
    &&& forall|b: int| 0 <= b < m ==> spec_last_before(hs, b as usize, hs.len() as int, #[trigger] head[b])
    &&& forall|t: int| 0 <= t < hs.len() ==> spec_last_before(hs, hs[t], t, #[trigger] next[t])
}

/// The index of the keys `have` (`spec_index`): the hashes, the heads and
/// the links.
pub fn index_keys(have: &Vec<Vec<u8>>, m: usize) -> (res: (Vec<usize>, Vec<usize>, Vec<usize>))
    requires
        0 < m <= MAX_BUCKETS,
        have@.len() < NONE,
    ensures
        spec_hashes(have@, m as nat, res.0@),
        spec_index(res.0@, m as nat, res.1@, res.2@),
{
    let mut hs: Vec<usize> = Vec::new();
    let mut head: Vec<usize> = Vec::new();
    let mut b: usize = 0;
    while b < m
        invariant
            b <= m,
            head@.len() == b,
            forall|x: int| 0 <= x < b ==> #[trigger] head@[x] == NONE,
        decreases m - b,
    {
        head.push(NONE);
        b += 1;
    }
    let mut next: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < have.len()
        invariant
            0 < m <= MAX_BUCKETS,
            have@.len() < NONE,
            j <= have@.len(),
            hs@.len() == j,
            next@.len() == j,
            head@.len() == m,
            forall|t: int| 0 <= t < j ==> (#[trigger] hs@[t]) as nat == spec_hash(have@[t]@, m as nat) && hs@[t] < m,
            forall|x: int| 0 <= x < m ==> spec_last_before(hs@, x as usize, j as int, #[trigger] head@[x]),
            forall|t: int| 0 <= t < j ==> spec_last_before(hs@, hs@[t], t, #[trigger] next@[t]),
        decreases have@.len() - j,
    {
        let h = hash(&have[j], m);
        let ghost old_hs = hs@;
        let ghost old_head = head@;
        next.push(head[h]);
        hs.push(h);
        head.set(h, j);
        proof {
            assert forall|t: int| 0 <= t < j + 1 implies spec_last_before(hs@, hs@[t], t, #[trigger] next@[t]) by {
                if t < j {
                    assert(spec_last_before(old_hs, old_hs[t], t, next@[t]));
                } else {
                    assert(spec_last_before(old_hs, h, j as int, old_head[h as int]));
                }
            }
            assert forall|x: int| 0 <= x < m implies spec_last_before(hs@, x as usize, j + 1, #[trigger] head@[x]) by {
                assert(spec_last_before(old_hs, x as usize, j as int, old_head[x]));
                if x != h as int {
                    assert(head@[x] == old_head[x]);
                }
            }
        }
        j += 1;
    }
    (hs, head, next)
}

/// The list `have` has the key `k`. The index (`spec_index`) gives the
/// keys with the hash of `k`, last first.
pub fn has_key_indexed(
    have: &Vec<Vec<u8>>,
    m: usize,
    hs: &Vec<usize>,
    head: &Vec<usize>,
    next: &Vec<usize>,
    k: &Vec<u8>,
) -> (r: bool)
    requires
        0 < m <= MAX_BUCKETS,
        spec_hashes(have@, m as nat, hs@),
        spec_index(hs@, m as nat, head@, next@),
    ensures
        r == spec_has_key(have@, k@),
{
    let h = hash(k, m);
    let mut cur = head[h];
    while cur != NONE
        invariant
            hs@.len() == have@.len(),
            next@.len() == have@.len(),
            spec_hashes(have@, m as nat, hs@),
            spec_index(hs@, m as nat, head@, next@),
            h as nat == spec_hash(k@, m as nat),
            cur == NONE || (cur < have@.len() && hs@[cur as int] == h),
            forall|t: int| (if cur == NONE { 0 } else { cur as int + 1 }) <= t < have@.len() && #[trigger] hs@[t] == h ==> have@[t]@ != k@,
        decreases (if cur == NONE { 0 } else { cur as int + 1 }),
    {
        // Each key of the chain has the hash of `k` (`spec_index`).
        if hs[cur] == h && same_bytes(&have[cur], k) {
            return true;
        }
        let nx = next[cur];
        proof {
            assert(spec_last_before(hs@, hs@[cur as int], cur as int, next@[cur as int]));
        }
        cur = nx;
    }
    proof {
        if spec_has_key(have@, k@) {
            let j = choose|j: int| 0 <= j < have@.len() && (#[trigger] have@[j])@ == k@;
            assert(hs@[j] as nat == spec_hash(have@[j]@, m as nat));
        }
    }
    false
}

/// The indices of the keys of `want` that `have` does not have, in
/// increasing order (`spec_uncovered`).
pub fn uncovered(want: &Vec<Vec<u8>>, have: &Vec<Vec<u8>>) -> (out: Vec<usize>)
    ensures
        spec_uncovered(want@, have@, out@),
{
    let mut out: Vec<usize> = Vec::new();
    // The index of the keys of `have`, so that each look-up reads only the
    // keys with the same hash. A list of `NONE` keys or more has no index
    // (no `Vec` is so long); then each look-up reads all keys.
    let indexed = have.len() < NONE;
    let m = if have.len() < MAX_BUCKETS { have.len() + 1 } else { MAX_BUCKETS };
    let (hs, head, next) = if indexed {
        index_keys(have, m)
    } else {
        (Vec::new(), Vec::new(), Vec::new())
    };
    let mut i: usize = 0;
    while i < want.len()
        invariant
            0 < m <= MAX_BUCKETS,
            indexed ==> spec_hashes(have@, m as nat, hs@),
            indexed ==> spec_index(hs@, m as nat, head@, next@),
            i <= want@.len(),
            forall|x: int| #[trigger] spec_listed(out@, x) <==> (0 <= x < i && !spec_has_key(have@, want@[x]@)),
            forall|a: int, b: int| 0 <= a < b < out@.len() ==> out@[a] < out@[b],
            forall|a: int| 0 <= a < out@.len() ==> out@[a] < i,
        decreases want@.len() - i,
    {
        let ghost old = out@;
        let found = if indexed {
            has_key_indexed(have, m, &hs, &head, &next, &want[i])
        } else {
            has_key(have, &want[i])
        };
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
