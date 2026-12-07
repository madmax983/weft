//! An index of keys `(a, i)` by hash, for the look-ups of the rules of
//! `sig_rules` and `task_modes` (track P, "The rules of signatures, calls
//! and tasks as built" in `docs/plan/core-ir.md` 6).
//!
//! [`pair_index`] puts each key into a bucket (`spec_pair_hash`) and links
//! each key to the key before it in the same bucket, as the index of the
//! cover (`verdict::index_keys`, `verdict::spec_index`). A look-up reads
//! only the keys of one bucket. [`has_pair`] gives exactly the membership
//! of a key (`spec_has_pair`).
//!
//! `proofs/link` includes this file (`proofs/link/src/vrules_link.rs`).

// The Verus code compares lengths and returns early in the forms that
// Verus reads.
#![allow(
    clippy::len_zero,
    clippy::missing_const_for_fn,
    clippy::needless_range_loop,
    clippy::ptr_arg,
    clippy::wildcard_imports
)]

use crate::verdict::*;
use vstd::prelude::*;

verus! {

/// The bucket of the key `(a, i)` in `m` buckets.
pub open spec fn spec_pair_hash(a: usize, i: u32, m: nat) -> nat {
    if m == 0 {
        0
    } else {
        (((a as nat % m) * 31 + (i as nat % m)) % m) as nat
    }
}

/// The bucket of the key `(a, i)` in `m` buckets (`spec_pair_hash`).
pub fn pair_hash(a: usize, i: u32, m: usize) -> (h: usize)
    requires
        0 < m <= MAX_BUCKETS,
    ensures
        h as nat == spec_pair_hash(a, i, m as nat),
        h < m,
{
    let x = a % m;
    let y = (i as usize) % m;
    proof {
        assert(x * 31 + y < 32 * MAX_BUCKETS) by (nonlinear_arith)
            requires
                x < m,
                y < m,
                m <= MAX_BUCKETS,
        ;
    }
    (x * 31 + y) % m
}

/// An index of the keys `keys` (`spec_pair_index`).
pub struct PairIndex {
    /// The count of buckets.
    pub m: usize,
    /// The bucket of each key.
    pub hs: Vec<usize>,
    /// The last key of each bucket, or `NONE`.
    pub head: Vec<usize>,
    /// The key before each key in its bucket, or `NONE`.
    pub next: Vec<usize>,
}

/// `x` is an index of the keys `keys`.
pub open spec fn spec_pair_index(keys: Seq<(usize, u32)>, x: PairIndex) -> bool {
    &&& 0 < x.m <= MAX_BUCKETS
    &&& x.hs@.len() == keys.len()
    &&& forall|t: int| 0 <= t < keys.len() ==> (#[trigger] x.hs@[t]) as nat == spec_pair_hash(keys[t].0, keys[t].1, x.m as nat)
    &&& spec_index(x.hs@, x.m as nat, x.head@, x.next@)
}

/// The list `keys` has the key `k`.
pub open spec fn spec_has_pair(keys: Seq<(usize, u32)>, k: (usize, u32)) -> bool {
    exists|t: int| 0 <= t < keys.len() && #[trigger] keys[t] == k
}

/// The index of the keys `keys`. It needs fewer keys than `NONE`.
pub fn pair_index(keys: &Vec<(usize, u32)>) -> (x: PairIndex)
    requires
        keys@.len() < NONE,
    ensures
        spec_pair_index(keys@, x),
{
    let m = if keys.len() < MAX_BUCKETS {
        keys.len() + 1
    } else {
        MAX_BUCKETS
    };
    let mut head: Vec<usize> = Vec::new();
    let mut b: usize = 0;
    while b < m
        invariant
            b <= m,
            head@.len() == b,
            forall|y: int| 0 <= y < b ==> #[trigger] head@[y] == NONE,
        decreases m - b,
    {
        head.push(NONE);
        b += 1;
    }
    let mut hs: Vec<usize> = Vec::new();
    let mut next: Vec<usize> = Vec::new();
    let mut j: usize = 0;
    while j < keys.len()
        invariant
            0 < m <= MAX_BUCKETS,
            keys@.len() < NONE,
            j <= keys@.len(),
            hs@.len() == j,
            next@.len() == j,
            head@.len() == m,
            forall|t: int| 0 <= t < j ==> (#[trigger] hs@[t]) as nat == spec_pair_hash(keys@[t].0, keys@[t].1, m as nat)
                && hs@[t] < m,
            forall|y: int| 0 <= y < m ==> spec_last_before(hs@, y as usize, j as int, #[trigger] head@[y]),
            forall|t: int| 0 <= t < j ==> spec_last_before(hs@, hs@[t], t, #[trigger] next@[t]),
        decreases keys@.len() - j,
    {
        let h = pair_hash(keys[j].0, keys[j].1, m);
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
            assert forall|y: int| 0 <= y < m implies spec_last_before(hs@, y as usize, j + 1, #[trigger] head@[y]) by {
                assert(spec_last_before(old_hs, y as usize, j as int, old_head[y]));
                if y != h as int {
                    assert(head@[y] == old_head[y]);
                }
            }
        }
        j += 1;
    }
    PairIndex { m, hs, head, next }
}

/// The list `keys` has the key `k` (`spec_has_pair`). The index gives the
/// keys of the bucket of `k`, last first.
pub fn has_pair(keys: &Vec<(usize, u32)>, x: &PairIndex, k: (usize, u32)) -> (r: bool)
    requires
        spec_pair_index(keys@, *x),
    ensures
        r == spec_has_pair(keys@, k),
{
    let h = pair_hash(k.0, k.1, x.m);
    let mut cur = x.head[h];
    while cur != NONE
        invariant
            spec_pair_index(keys@, *x),
            h as nat == spec_pair_hash(k.0, k.1, x.m as nat),
            h < x.m,
            cur == NONE || (cur < keys@.len() && x.hs@[cur as int] == h),
            forall|t: int| (if cur == NONE { 0 } else { cur as int + 1 }) <= t < keys@.len() && #[trigger] x.hs@[t] == h
                ==> keys@[t] != k,
        decreases (if cur == NONE { 0 } else { cur as int + 1 }),
    {
        let c = keys[cur];
        if c.0 == k.0 && c.1 == k.1 {
            return true;
        }
        let nx = x.next[cur];
        proof {
            assert(spec_last_before(x.hs@, x.hs@[cur as int], cur as int, x.next@[cur as int]));
        }
        cur = nx;
    }
    proof {
        if spec_has_pair(keys@, k) {
            let t = choose|t: int| 0 <= t < keys@.len() && #[trigger] keys@[t] == k;
            assert(x.hs@[t] as nat == spec_pair_hash(keys@[t].0, keys@[t].1, x.m as nat));
        }
    }
    false
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_index_finds_each_key_and_no_other() {
        let keys = vec![(3, 1), (0, 7), (3, 1), (5, 2)];
        let x = pair_index(&keys);
        for k in &keys {
            assert!(has_pair(&keys, &x, *k));
        }
        assert!(!has_pair(&keys, &x, (3, 2)));
        assert!(!has_pair(&keys, &x, (7, 0)));
    }
}
