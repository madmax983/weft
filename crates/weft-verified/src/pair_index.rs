//! An index of keys `(a, i)`, for the look-ups of the rules of
//! `sig_rules` and `task_modes` (track P, "The rules of signatures, calls
//! and tasks as built" in `docs/plan/core-ir.md` 6).
//!
//! [`pair_index`] sorts the positions of the keys by their keys
//! (`sorted::sort_index`). A look-up is a binary search: `O(log n)`
//! comparisons for each key, also when many keys have equal hashes. The
//! keys equal to a key are at the positions from `sorted::lower_bound`, one
//! after the other. [`has_pair`] gives exactly the membership of a key
//! (`spec_has_pair`).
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

use crate::sorted::*;
use vstd::prelude::*;

verus! {

/// An index of the keys `keys` (`spec_pair_index`).
pub struct PairIndex {
    /// The positions of the keys, in the order of their keys.
    pub p: Vec<usize>,
}

/// `x` is an index of the keys `keys`.
pub open spec fn spec_pair_index(keys: Seq<(usize, u32)>, x: PairIndex) -> bool {
    s_sort_index(keys, x.p@)
}

/// The list `keys` has the key `k`.
pub open spec fn spec_has_pair(keys: Seq<(usize, u32)>, k: (usize, u32)) -> bool {
    exists|t: int| 0 <= t < keys.len() && #[trigger] keys[t] == k
}

/// The index of the keys.
pub fn pair_index(keys: &Vec<(usize, u32)>) -> (x: PairIndex)
    ensures
        spec_pair_index(keys@, x),
{
    PairIndex { p: sort_index(keys) }
}

/// The list `keys` has the key `k` (`spec_has_pair`). A binary search in
/// the index finds it.
pub fn has_pair(keys: &Vec<(usize, u32)>, x: &PairIndex, k: (usize, u32)) -> (r: bool)
    requires
        spec_pair_index(keys@, *x),
    ensures
        r == spec_has_pair(keys@, k),
{
    let r = find(keys, &x.p, &k);
    proof {
        if r {
            let t = choose|t: int| 0 <= t < keys@.len() && #[trigger] s_same(keys@[t], k);
            assert(keys@[t] == k);
        }
        if spec_has_pair(keys@, k) {
            let t = choose|t: int| 0 <= t < keys@.len() && #[trigger] keys@[t] == k;
            assert(s_same(keys@[t], k));
        }
    }
    r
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
