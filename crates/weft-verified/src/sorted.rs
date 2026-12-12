//! A sorted index of keys: a merge sort and a binary search, with a cost
//! that does not depend on the keys (track P, "The sorted indexes as built" in
//! `docs/plan/core-ir.md` 6).
//!
//! A key type has a total preorder (`SortKey`). [`sort_index`] gives the
//! positions of the keys, sorted by their keys (`s_sort_index`), in
//! `O(n log n)` comparisons. [`lower_bound`] gives the first position with
//! a key that is not less than a key `k`, in `O(log n)` comparisons. The
//! keys equal to `k` (`s_same`) are at the positions after it, one after
//! the other. [`find`] gives exactly the membership of a key
//! (`s_has_same`).
//!
//! A hash index has a bucket for each hash, and keys with equal hashes go
//! into one bucket. A program can have many keys with equal hashes, so a
//! look-up can read all keys. A sorted index does not have this worst
//! case.
//!
//! The key types are the pairs `(usize, u32)` and the triples
//! `(usize, u32, usize)` in the order of their fields, and the byte strings
//! `Vec<u8>` and the names `&String` in the order of their bytes
//! (`s_lex`), and the lists of numbers `Vec<usize>` in the order of their
//! words (`s_lexw`).
//!
//! [`Runs`] is an index that grows: sorted runs of positions, like a binary
//! counter. [`runs_add`] adds a position; each position goes into `O(log n)`
//! merges. [`runs_find`] makes a binary search in each run. The caches of
//! the W0301 search (`w0301_search`) use it, because their keys grow while
//! the search runs.
//!
//! `proofs/link` includes this file.

// The Verus code compares lengths and returns early in the forms that
// Verus reads.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::ptr_arg,
    clippy::missing_const_for_fn,
    clippy::if_same_then_else,
    clippy::needless_bool,
    clippy::bool_comparison,
    clippy::int_plus_one,
    clippy::semicolon_if_nothing_returned,
    clippy::branches_sharing_code,
    clippy::vec_init_then_push
)]

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The order of the keys
// ---------------------------------------------------------------------------

/// A key type with a total preorder `s_le`.
pub trait SortKey: Sized {
    /// The key `a` is not greater than the key `b`.
    spec fn s_le(a: Self, b: Self) -> bool;

    /// Two keys are in an order.
    proof fn lemma_total(a: Self, b: Self)
        ensures
            Self::s_le(a, b) || Self::s_le(b, a),
    ;

    /// The order is transitive.
    proof fn lemma_trans(a: Self, b: Self, c: Self)
        requires
            Self::s_le(a, b),
            Self::s_le(b, c),
        ensures
            Self::s_le(a, c),
    ;

    /// The key `a` is not greater than the key `b` (`s_le`).
    fn le(a: &Self, b: &Self) -> (r: bool)
        ensures
            r == Self::s_le(*a, *b),
    ;
}

/// The two keys are in the order both ways.
pub open spec fn s_same<K: SortKey>(a: K, b: K) -> bool {
    K::s_le(a, b) && K::s_le(b, a)
}

/// The byte strings `a` and `b` from index `i`, in the order of their
/// bytes. A string comes before the strings that it starts.
pub open spec fn s_lex(a: Seq<u8>, b: Seq<u8>, i: nat) -> bool
    decreases a.len() - i,
{
    if i >= a.len() {
        true
    } else if i >= b.len() {
        false
    } else if a[i as int] < b[i as int] {
        true
    } else if a[i as int] > b[i as int] {
        false
    } else {
        s_lex(a, b, i + 1)
    }
}

/// Two byte strings are in an order.
pub proof fn lemma_lex_total(a: Seq<u8>, b: Seq<u8>, i: nat)
    ensures
        s_lex(a, b, i) || s_lex(b, a, i),
    decreases a.len() - i,
{
    if i < a.len() && i < b.len() && a[i as int] == b[i as int] {
        lemma_lex_total(a, b, i + 1);
    }
}

/// The order of the byte strings is transitive.
pub proof fn lemma_lex_trans(a: Seq<u8>, b: Seq<u8>, c: Seq<u8>, i: nat)
    requires
        s_lex(a, b, i),
        s_lex(b, c, i),
    ensures
        s_lex(a, c, i),
    decreases a.len() - i,
{
    if i < a.len() && i < b.len() && i < c.len() && a[i as int] == b[i as int] && b[i as int] == c[i as int] {
        lemma_lex_trans(a, b, c, i + 1);
    }
}

/// Two byte strings in the order both ways are equal from index `i`.
pub proof fn lemma_lex_same(a: Seq<u8>, b: Seq<u8>, i: nat)
    requires
        s_lex(a, b, i),
        s_lex(b, a, i),
        i <= a.len(),
        i <= b.len(),
    ensures
        a.len() == b.len(),
        forall|k: int| i <= k < a.len() ==> a[k] == b[k],
    decreases a.len() - i,
{
    if i < a.len() {
        assert(i < b.len());
        assert(a[i as int] == b[i as int]);
        lemma_lex_same(a, b, i + 1);
    } else {
        assert(i >= b.len());
    }
}

/// Equal byte strings are in the order both ways.
pub proof fn lemma_lex_refl(a: Seq<u8>)
    ensures
        s_lex(a, a, 0),
{
    lemma_lex_total(a, a, 0);
}

/// Two byte strings in the order both ways are equal.
pub proof fn lemma_lex_eq(a: Seq<u8>, b: Seq<u8>)
    requires
        s_lex(a, b, 0),
        s_lex(b, a, 0),
    ensures
        a == b,
{
    lemma_lex_same(a, b, 0);
    assert(a =~= b);
}

/// The byte string `a` is not after the byte string `b` (`s_lex`).
pub fn bytes_le(a: &[u8], b: &[u8]) -> (r: bool)
    ensures
        r == s_lex(a@, b@, 0),
{
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            forall|k: int| 0 <= k < i ==> k < b@.len() && a@[k] == b@[k],
            s_lex(a@, b@, 0) == s_lex(a@, b@, i as nat),
        decreases a@.len() - i,
    {
        if i >= b.len() {
            return false;
        }
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
        i += 1;
    }
    true
}


impl SortKey for (usize, u32) {
    open spec fn s_le(a: Self, b: Self) -> bool {
        a.0 < b.0 || (a.0 == b.0 && a.1 <= b.1)
    }

    proof fn lemma_total(a: Self, b: Self) {
    }

    proof fn lemma_trans(a: Self, b: Self, c: Self) {
    }

    fn le(a: &Self, b: &Self) -> (r: bool) {
        a.0 < b.0 || (a.0 == b.0 && a.1 <= b.1)
    }
}

impl SortKey for (usize, u32, usize) {
    open spec fn s_le(a: Self, b: Self) -> bool {
        a.0 < b.0 || (a.0 == b.0 && (a.1 < b.1 || (a.1 == b.1 && a.2 <= b.2)))
    }

    proof fn lemma_total(a: Self, b: Self) {
    }

    proof fn lemma_trans(a: Self, b: Self, c: Self) {
    }

    fn le(a: &Self, b: &Self) -> (r: bool) {
        a.0 < b.0 || (a.0 == b.0 && (a.1 < b.1 || (a.1 == b.1 && a.2 <= b.2)))
    }
}

impl SortKey for Vec<u8> {
    open spec fn s_le(a: Self, b: Self) -> bool {
        s_lex(a@, b@, 0)
    }

    proof fn lemma_total(a: Self, b: Self) {
        lemma_lex_total(a@, b@, 0);
    }

    proof fn lemma_trans(a: Self, b: Self, c: Self) {
        lemma_lex_trans(a@, b@, c@, 0);
    }

    fn le(a: &Self, b: &Self) -> (r: bool) {
        bytes_le(a.as_slice(), b.as_slice())
    }
}

impl SortKey for &String {
    open spec fn s_le(a: Self, b: Self) -> bool {
        s_lex(vstd::utf8::encode_utf8(a@), vstd::utf8::encode_utf8(b@), 0)
    }

    proof fn lemma_total(a: Self, b: Self) {
        lemma_lex_total(vstd::utf8::encode_utf8(a@), vstd::utf8::encode_utf8(b@), 0);
    }

    proof fn lemma_trans(a: Self, b: Self, c: Self) {
        lemma_lex_trans(vstd::utf8::encode_utf8(a@), vstd::utf8::encode_utf8(b@), vstd::utf8::encode_utf8(c@), 0);
    }

    fn le(a: &Self, b: &Self) -> (r: bool) {
        bytes_le(a.as_str().as_bytes(), b.as_str().as_bytes())
    }
}

/// The lists of numbers `a` and `b` from index `i`, in the order of their
/// numbers (as `s_lex`).
pub open spec fn s_lexw(a: Seq<usize>, b: Seq<usize>, i: nat) -> bool
    decreases a.len() - i,
{
    if i >= a.len() {
        true
    } else if i >= b.len() {
        false
    } else if a[i as int] < b[i as int] {
        true
    } else if a[i as int] > b[i as int] {
        false
    } else {
        s_lexw(a, b, i + 1)
    }
}

/// Two lists of numbers are in an order.
pub proof fn lemma_lexw_total(a: Seq<usize>, b: Seq<usize>, i: nat)
    ensures
        s_lexw(a, b, i) || s_lexw(b, a, i),
    decreases a.len() - i,
{
    if i < a.len() && i < b.len() && a[i as int] == b[i as int] {
        lemma_lexw_total(a, b, i + 1);
    }
}

/// The order of the lists of numbers is transitive.
pub proof fn lemma_lexw_trans(a: Seq<usize>, b: Seq<usize>, c: Seq<usize>, i: nat)
    requires
        s_lexw(a, b, i),
        s_lexw(b, c, i),
    ensures
        s_lexw(a, c, i),
    decreases a.len() - i,
{
    if i < a.len() && i < b.len() && i < c.len() && a[i as int] == b[i as int] && b[i as int] == c[i as int] {
        lemma_lexw_trans(a, b, c, i + 1);
    }
}

/// Two lists of numbers in the order both ways are equal from index `i`.
pub proof fn lemma_lexw_same(a: Seq<usize>, b: Seq<usize>, i: nat)
    requires
        s_lexw(a, b, i),
        s_lexw(b, a, i),
        i <= a.len(),
        i <= b.len(),
    ensures
        a.len() == b.len(),
        forall|k: int| i <= k < a.len() ==> a[k] == b[k],
    decreases a.len() - i,
{
    if i < a.len() {
        assert(i < b.len());
        assert(a[i as int] == b[i as int]);
        lemma_lexw_same(a, b, i + 1);
    } else {
        assert(i >= b.len());
    }
}

/// The list of numbers `a` is not after the list `b` (`s_lexw`).
pub fn words_le(a: &[usize], b: &[usize]) -> (r: bool)
    ensures
        r == s_lexw(a@, b@, 0),
{
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            forall|k: int| 0 <= k < i ==> k < b@.len() && a@[k] == b@[k],
            s_lexw(a@, b@, 0) == s_lexw(a@, b@, i as nat),
        decreases a@.len() - i,
    {
        if i >= b.len() {
            return false;
        }
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
        i += 1;
    }
    true
}

impl SortKey for Vec<usize> {
    open spec fn s_le(a: Self, b: Self) -> bool {
        s_lexw(a@, b@, 0)
    }

    proof fn lemma_total(a: Self, b: Self) {
        lemma_lexw_total(a@, b@, 0);
    }

    proof fn lemma_trans(a: Self, b: Self, c: Self) {
        lemma_lexw_trans(a@, b@, c@, 0);
    }

    fn le(a: &Self, b: &Self) -> (r: bool) {
        words_le(a.as_slice(), b.as_slice())
    }
}

/// Two lists of numbers are the same keys exactly when they are equal.
pub proof fn lemma_same_words(a: Vec<usize>, b: Vec<usize>)
    ensures
        s_same(a, b) == (a@ == b@),
{
    if s_same(a, b) {
        lemma_lexw_same(a@, b@, 0);
        assert(a@ =~= b@);
    }
    if a@ == b@ {
        lemma_lexw_total(a@, a@, 0);
    }
}

/// Two byte strings are the same keys exactly when they are equal.
pub proof fn lemma_same_bytes(a: Vec<u8>, b: Vec<u8>)
    ensures
        s_same(a, b) == (a@ == b@),
{
    if s_same(a, b) {
        lemma_lex_eq(a@, b@);
    }
    if a@ == b@ {
        lemma_lex_refl(a@);
    }
}

/// Two names are the same keys exactly when they are equal.
pub proof fn lemma_same_name(a: &String, b: &String)
    ensures
        s_same(a, b) == (a@ == b@),
{
    let ea = vstd::utf8::encode_utf8(a@);
    let eb = vstd::utf8::encode_utf8(b@);
    if s_same(a, b) {
        lemma_lex_eq(ea, eb);
        vstd::utf8::encode_utf8_decode_utf8(a@);
        vstd::utf8::encode_utf8_decode_utf8(b@);
    }
    if a@ == b@ {
        lemma_lex_refl(ea);
    }
}

// ---------------------------------------------------------------------------
// The sort
// ---------------------------------------------------------------------------

/// The positions `p` are in the order of their keys.
pub open spec fn s_sorted<K: SortKey>(keys: Seq<K>, p: Seq<usize>) -> bool {
    &&& forall|q: int| 0 <= q < p.len() ==> (#[trigger] p[q]) < keys.len()
    &&& forall|a: int, b: int| 0 <= a < b < p.len() ==> K::s_le(keys[#[trigger] p[a] as int], keys[#[trigger] p[b] as int])
}

/// The positions `p` are the positions of all the keys, in the order of
/// their keys.
pub open spec fn s_sort_index<K: SortKey>(keys: Seq<K>, p: Seq<usize>) -> bool {
    &&& p.len() == keys.len()
    &&& s_sorted(keys, p)
    &&& forall|t: int| 0 <= t < keys.len() ==> #[trigger] p.contains(t as usize)
}

/// The sorted positions `a` and `b`, merged.
fn merge<K: SortKey>(keys: &Vec<K>, a: &Vec<usize>, b: &Vec<usize>) -> (r: Vec<usize>)
    requires
        s_sorted(keys@, a@),
        s_sorted(keys@, b@),
        a@.len() + b@.len() <= usize::MAX,
    ensures
        r@.len() == a@.len() + b@.len(),
        s_sorted(keys@, r@),
        forall|q: int| 0 <= q < r@.len() ==> a@.contains(#[trigger] r@[q]) || b@.contains(r@[q]),
        forall|x: usize| a@.contains(x) || b@.contains(x) ==> #[trigger] r@.contains(x),
{
    let mut r: Vec<usize> = Vec::with_capacity(a.len() + b.len());
    let mut i: usize = 0;
    let mut j: usize = 0;
    while i < a.len() || j < b.len()
        invariant
            s_sorted(keys@, a@),
            s_sorted(keys@, b@),
            i <= a@.len(),
            j <= b@.len(),
            r@.len() == i + j,
            s_sorted(keys@, r@),
            forall|q: int| 0 <= q < r@.len() ==> a@.contains(#[trigger] r@[q]) || b@.contains(r@[q]),
            forall|k: int| 0 <= k < i ==> r@.contains(#[trigger] a@[k]),
            forall|k: int| 0 <= k < j ==> r@.contains(#[trigger] b@[k]),
            r@.len() > 0 ==> forall|k: int| i <= k < a@.len() ==> K::s_le(keys@[r@.last() as int], keys@[#[trigger] a@[k] as int]),
            r@.len() > 0 ==> forall|k: int| j <= k < b@.len() ==> K::s_le(keys@[r@.last() as int], keys@[#[trigger] b@[k] as int]),
        decreases a@.len() + b@.len() - i - j,
    {
        let take_a = if j >= b.len() {
            true
        } else if i >= a.len() {
            false
        } else {
            K::le(&keys[a[i]], &keys[b[j]])
        };
        let ghost old_r = r@;
        let x = if take_a { a[i] } else { b[j] };
        proof {
            // The key of `x` is not greater than the keys after it.
            if take_a {
                assert forall|k: int| i < k < a@.len() implies K::s_le(keys@[x as int], keys@[#[trigger] a@[k] as int]) by {
                    assert(K::s_le(keys@[a@[i as int] as int], keys@[a@[k] as int]));
                }
                assert forall|k: int| j <= k < b@.len() implies K::s_le(keys@[x as int], keys@[#[trigger] b@[k] as int]) by {
                    if k > j {
                        assert(K::s_le(keys@[b@[j as int] as int], keys@[b@[k] as int]));
                        K::lemma_trans(keys@[x as int], keys@[b@[j as int] as int], keys@[b@[k] as int]);
                    }
                }
            } else {
                assert forall|k: int| j < k < b@.len() implies K::s_le(keys@[x as int], keys@[#[trigger] b@[k] as int]) by {
                    assert(K::s_le(keys@[b@[j as int] as int], keys@[b@[k] as int]));
                }
                assert forall|k: int| i <= k < a@.len() implies K::s_le(keys@[x as int], keys@[#[trigger] a@[k] as int]) by {
                    K::lemma_total(keys@[a@[i as int] as int], keys@[x as int]);
                    if k > i {
                        assert(K::s_le(keys@[a@[i as int] as int], keys@[a@[k] as int]));
                        K::lemma_trans(keys@[x as int], keys@[a@[i as int] as int], keys@[a@[k] as int]);
                    }
                }
            }
            // The keys before `x` are not greater than the key of `x`.
            if old_r.len() > 0 {
                let l = old_r.last();
                if take_a {
                    assert(K::s_le(keys@[l as int], keys@[a@[i as int] as int]));
                } else {
                    assert(K::s_le(keys@[l as int], keys@[b@[j as int] as int]));
                }
                assert(K::s_le(keys@[l as int], keys@[x as int]));
                assert forall|q: int| 0 <= q < old_r.len() implies K::s_le(keys@[#[trigger] old_r[q] as int], keys@[x as int]) by {
                    if q < old_r.len() - 1 {
                        assert(K::s_le(keys@[old_r[q] as int], keys@[old_r[old_r.len() - 1] as int]));
                        K::lemma_trans(keys@[old_r[q] as int], keys@[l as int], keys@[x as int]);
                    }
                }
            }
        }
        r.push(x);
        proof {
            assert(r@ == old_r.push(x));
            assert forall|p: int, q: int| 0 <= p < q < r@.len() implies K::s_le(
                keys@[#[trigger] r@[p] as int],
                keys@[#[trigger] r@[q] as int],
            ) by {
                if q < old_r.len() {
                    assert(r@[p] == old_r[p] && r@[q] == old_r[q]);
                } else {
                    assert(r@[p] == old_r[p]);
                }
            }
            assert forall|q: int| 0 <= q < r@.len() implies a@.contains(#[trigger] r@[q]) || b@.contains(r@[q]) by {
                if q < old_r.len() {
                    assert(r@[q] == old_r[q]);
                } else if take_a {
                    assert(a@[i as int] == x);
                } else {
                    assert(b@[j as int] == x);
                }
            }
            assert(r@[old_r.len() as int] == x);
        }
        if take_a {
            i += 1;
        } else {
            j += 1;
        }
        proof {
            assert forall|k: int| 0 <= k < i implies r@.contains(#[trigger] a@[k]) by {
                if take_a && k == i - 1 {
                    assert(r@[old_r.len() as int] == a@[k]);
                } else {
                    let q = choose|q: int| 0 <= q < old_r.len() && old_r[q] == a@[k];
                    assert(r@[q] == a@[k]);
                }
            }
            assert forall|k: int| 0 <= k < j implies r@.contains(#[trigger] b@[k]) by {
                if !take_a && k == j - 1 {
                    assert(r@[old_r.len() as int] == b@[k]);
                } else {
                    let q = choose|q: int| 0 <= q < old_r.len() && old_r[q] == b@[k];
                    assert(r@[q] == b@[k]);
                }
            }
        }
    }
    proof {
        assert forall|x: usize| a@.contains(x) || b@.contains(x) implies #[trigger] r@.contains(x) by {
            if a@.contains(x) {
                let k = choose|k: int| 0 <= k < a@.len() && a@[k] == x;
                assert(r@.contains(a@[k]));
            } else {
                let k = choose|k: int| 0 <= k < b@.len() && b@[k] == x;
                assert(r@.contains(b@[k]));
            }
        }
    }
    r
}

/// The positions `lo` to `hi` of the keys, in the order of their keys.
fn msort<K: SortKey>(keys: &Vec<K>, lo: usize, hi: usize) -> (r: Vec<usize>)
    requires
        lo <= hi <= keys@.len(),
    ensures
        r@.len() == hi - lo,
        s_sorted(keys@, r@),
        forall|q: int| 0 <= q < r@.len() ==> lo <= #[trigger] r@[q] < hi,
        forall|t: int| lo <= t < hi ==> #[trigger] r@.contains(t as usize),
    decreases hi - lo,
{
    if hi - lo <= 1 {
        let mut r: Vec<usize> = Vec::new();
        if hi - lo == 1 {
            r.push(lo);
            proof {
                assert(r@[0] == lo);
            }
        }
        return r;
    }
    let mid = lo + (hi - lo) / 2;
    let a = msort(keys, lo, mid);
    let b = msort(keys, mid, hi);
    let r = merge(keys, &a, &b);
    proof {
        assert forall|q: int| 0 <= q < r@.len() implies lo <= #[trigger] r@[q] < hi by {
            if a@.contains(r@[q]) {
                let k = choose|k: int| 0 <= k < a@.len() && a@[k] == r@[q];
                assert(lo <= a@[k] < mid);
            } else {
                let k = choose|k: int| 0 <= k < b@.len() && b@[k] == r@[q];
                assert(mid <= b@[k] < hi);
            }
        }
        assert forall|t: int| lo <= t < hi implies #[trigger] r@.contains(t as usize) by {
            if t < mid {
                assert(a@.contains(t as usize));
            } else {
                assert(b@.contains(t as usize));
            }
        }
    }
    r
}

/// The positions of all the keys, in the order of their keys
/// (`s_sort_index`).
pub fn sort_index<K: SortKey>(keys: &Vec<K>) -> (p: Vec<usize>)
    ensures
        s_sort_index(keys@, p@),
{
    msort(keys, 0, keys.len())
}

// ---------------------------------------------------------------------------
// The look-ups
// ---------------------------------------------------------------------------

/// The list `keys` has a key that is the same as `k`.
pub open spec fn s_has_same<K: SortKey>(keys: Seq<K>, k: K) -> bool {
    exists|t: int| 0 <= t < keys.len() && #[trigger] s_same(keys[t], k)
}

/// The first position `lo` of `p` with a key that is not less than `k`.
/// The keys before it are less than `k`; the keys from it are not.
pub fn lower_bound<K: SortKey>(keys: &Vec<K>, p: &Vec<usize>, k: &K) -> (lo: usize)
    requires
        s_sorted(keys@, p@),
    ensures
        lo <= p@.len(),
        forall|q: int| 0 <= q < lo ==> !K::s_le(*k, keys@[#[trigger] p@[q] as int]),
        forall|q: int| lo <= q < p@.len() ==> K::s_le(*k, keys@[#[trigger] p@[q] as int]),
{
    let mut lo: usize = 0;
    let mut hi: usize = p.len();
    while lo < hi
        invariant
            s_sorted(keys@, p@),
            lo <= hi <= p@.len(),
            forall|q: int| 0 <= q < lo ==> !K::s_le(*k, keys@[#[trigger] p@[q] as int]),
            forall|q: int| hi <= q < p@.len() ==> K::s_le(*k, keys@[#[trigger] p@[q] as int]),
        decreases hi - lo,
    {
        let mid = lo + (hi - lo) / 2;
        if K::le(k, &keys[p[mid]]) {
            proof {
                assert forall|q: int| mid <= q < p@.len() implies K::s_le(*k, keys@[#[trigger] p@[q] as int]) by {
                    if q > mid {
                        assert(K::s_le(keys@[p@[mid as int] as int], keys@[p@[q] as int]));
                        K::lemma_trans(*k, keys@[p@[mid as int] as int], keys@[p@[q] as int]);
                    }
                }
            }
            hi = mid;
        } else {
            proof {
                assert forall|q: int| 0 <= q < mid + 1 implies !K::s_le(*k, keys@[#[trigger] p@[q] as int]) by {
                    if q < mid {
                        assert(K::s_le(keys@[p@[q] as int], keys@[p@[mid as int] as int]));
                        if K::s_le(*k, keys@[p@[q] as int]) {
                            K::lemma_trans(*k, keys@[p@[q] as int], keys@[p@[mid as int] as int]);
                        }
                    }
                }
            }
            lo = mid + 1;
        }
    }
    lo
}

/// The keys equal to `k` are at the positions from `lower_bound`, one
/// after the other: a key at position `q` that is the same as `k` has
/// only keys the same as `k` between `lo` and `q`.
pub proof fn lemma_run<K: SortKey>(keys: Seq<K>, p: Seq<usize>, k: K, lo: int, q: int, x: int)
    requires
        s_sorted(keys, p),
        0 <= lo <= p.len(),
        forall|y: int| 0 <= y < lo ==> !K::s_le(k, keys[#[trigger] p[y] as int]),
        forall|y: int| lo <= y < p.len() ==> K::s_le(k, keys[#[trigger] p[y] as int]),
        0 <= q < p.len(),
        s_same(keys[p[q] as int], k),
        lo <= x <= q,
    ensures
        s_same(keys[p[x] as int], k),
{
    if x < q {
        assert(K::s_le(keys[p[x] as int], keys[p[q] as int]));
        K::lemma_trans(keys[p[x] as int], keys[p[q] as int], k);
    }
    assert(K::s_le(k, keys[p[x] as int]));
}

/// A key the same as `k` is at a position from `lower_bound`.
pub proof fn lemma_after_lo<K: SortKey>(keys: Seq<K>, p: Seq<usize>, k: K, lo: int, t: int) -> (q: int)
    requires
        s_sort_index(keys, p),
        0 <= lo <= p.len(),
        forall|y: int| 0 <= y < lo ==> !K::s_le(k, keys[#[trigger] p[y] as int]),
        0 <= t < keys.len(),
        keys.len() <= usize::MAX,
        s_same(keys[t], k),
    ensures
        lo <= q < p.len(),
        p[q] == t,
{
    assert(p.contains(t as usize));
    let q = choose|q: int| 0 <= q < p.len() && p[q] == t as usize;
    if q < lo {
        assert(!K::s_le(k, keys[p[q] as int]));
    }
    q
}

/// The list `keys` has a key the same as `k` (`s_has_same`).
pub fn find<K: SortKey>(keys: &Vec<K>, p: &Vec<usize>, k: &K) -> (r: bool)
    requires
        s_sort_index(keys@, p@),
    ensures
        r == s_has_same(keys@, *k),
{
    let lo = lower_bound(keys, p, k);
    if lo < p.len() && K::le(&keys[p[lo]], k) {
        proof {
            assert(K::s_le(*k, keys@[p@[lo as int] as int]));
            assert(s_same(keys@[p@[lo as int] as int], *k));
        }
        return true;
    }
    proof {
        if s_has_same(keys@, *k) {
            assert(keys@.len() <= usize::MAX);
            let t = choose|t: int| 0 <= t < keys@.len() && #[trigger] s_same(keys@[t], *k);
            let q = lemma_after_lo(keys@, p@, *k, lo as int, t);
            lemma_run(keys@, p@, *k, lo as int, q, lo as int);
        }
    }
    false
}

// ---------------------------------------------------------------------------
// An index that grows
// ---------------------------------------------------------------------------

/// A sorted index of keys that grows one key at a time.
///
/// It keeps sorted runs of positions (`s_runs`). The run `j` has `2^j` positions or none, as the
/// digits of a binary counter. A new key merges the full runs from the
/// first one up (`runs_add`): `O(log n)` merges of each position over all
/// the keys. A look-up is a binary search in each run (`runs_find`):
/// `O(log^2 n)` comparisons of keys. The cost does not depend on hashes of
/// the keys.
#[derive(Debug)]
pub struct Runs {
    /// The sorted runs of positions.
    pub levels: Vec<Vec<usize>>,
}

/// Each run of `x` is sorted by the keys `keys` (`s_sorted`).
pub open spec fn s_runs<K: SortKey>(keys: Seq<K>, x: Runs) -> bool {
    forall|j: int| 0 <= j < x.levels@.len() ==> s_sorted(keys, #[trigger] x.levels@[j]@)
}

/// An index with no keys.
pub fn runs_new() -> (x: Runs)
    ensures
        x.levels@.len() == 0,
{
    Runs { levels: Vec::new() }
}

/// An index of no runs is an index of each list of keys.
pub proof fn lemma_runs_empty<K: SortKey>(keys: Seq<K>, x: Runs)
    requires
        x.levels@.len() == 0,
    ensures
        s_runs(keys, x),
{
}

/// Adds the position `i` of a key to the index.
pub fn runs_add<K: SortKey>(x: &mut Runs, keys: &Vec<K>, i: usize)
    requires
        s_runs(keys@, *old(x)),
        i < keys@.len(),
    ensures
        s_runs(keys@, *final(x)),
{
    let mut carry: Vec<usize> = Vec::new();
    carry.push(i);
    proof {
        assert(carry@[0] == i);
    }
    let mut j: usize = 0;
    while j < x.levels.len()
        invariant
            s_runs(keys@, *x),
            s_sorted(keys@, carry@),
            j <= x.levels@.len(),
        decreases x.levels@.len() - j,
    {
        if x.levels[j].len() == 0 {
            let ghost old_x = *x;
            x.levels.set(j, carry);
            proof {
                assert forall|y: int| 0 <= y < x.levels@.len() implies s_sorted(keys@, #[trigger] x.levels@[y]@) by {
                    if y != j as int {
                        assert(x.levels@[y] == old_x.levels@[y]);
                    }
                }
            }
            return;
        }
        if x.levels[j].len() > usize::MAX - carry.len() {
            // No run is so long; the key stays out of the index.
            return;
        }
        let merged = merge(keys, &x.levels[j], &carry);
        let ghost old_x = *x;
        x.levels.set(j, Vec::new());
        proof {
            assert forall|y: int| 0 <= y < x.levels@.len() implies s_sorted(keys@, #[trigger] x.levels@[y]@) by {
                if y != j as int {
                    assert(x.levels@[y] == old_x.levels@[y]);
                }
            }
        }
        carry = merged;
        j += 1;
    }
    let ghost old_x = *x;
    x.levels.push(carry);
    proof {
        assert forall|y: int| 0 <= y < x.levels@.len() implies s_sorted(keys@, #[trigger] x.levels@[y]@) by {
            if y < old_x.levels@.len() {
                assert(x.levels@[y] == old_x.levels@[y]);
            }
        }
    }
}

/// A position of the index with a key that is the same as `k`, or `None`
/// if the index has no such key.
pub fn runs_find<K: SortKey>(x: &Runs, keys: &Vec<K>, k: &K) -> (r: Option<usize>)
    requires
        s_runs(keys@, *x),
    ensures
        r matches Some(i) ==> i < keys@.len() && s_same(keys@[i as int], *k),
        r is None ==> forall|j: int, q: int| 0 <= j < x.levels@.len() && 0 <= q < x.levels@[j]@.len() ==> !s_same(
            keys@[#[trigger] x.levels@[j]@[q] as int],
            *k,
        ),
{
    let mut j: usize = 0;
    while j < x.levels.len()
        invariant
            s_runs(keys@, *x),
            j <= x.levels@.len(),
            forall|y: int, q: int| 0 <= y < j && 0 <= q < x.levels@[y]@.len() ==> !s_same(
                keys@[#[trigger] x.levels@[y]@[q] as int],
                *k,
            ),
        decreases x.levels@.len() - j,
    {
        let run = &x.levels[j];
        proof {
            assert(s_sorted(keys@, x.levels@[j as int]@));
        }
        let lo = lower_bound(keys, run, k);
        if lo < run.len() && K::le(&keys[run[lo]], k) {
            proof {
                assert(K::s_le(*k, keys@[run@[lo as int] as int]));
            }
            return Some(run[lo]);
        }
        proof {
            assert forall|q: int| 0 <= q < run@.len() implies !s_same(keys@[#[trigger] run@[q] as int], *k) by {
                if s_same(keys@[run@[q] as int], *k) {
                    if q < lo {
                        assert(!K::s_le(*k, keys@[run@[q] as int]));
                    } else {
                        lemma_run(keys@, run@, *k, lo as int, q, lo as int);
                    }
                }
            }
            assert forall|y: int, q: int| 0 <= y < j + 1 && 0 <= q < x.levels@[y]@.len() implies !s_same(
                keys@[#[trigger] x.levels@[y]@[q] as int],
                *k,
            ) by {
                if y == j as int {
                    assert(x.levels@[y]@ == run@);
                }
            }
        }
        j += 1;
    }
    None
}

} // verus!

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_sort_orders_the_keys_and_the_search_finds_them() {
        let keys: Vec<(usize, u32)> = vec![(3, 1), (0, 7), (3, 1), (5, 2), (3, 0)];
        let p = sort_index(&keys);
        assert_eq!(p.len(), keys.len());
        for w in p.windows(2) {
            assert!(keys[w[0]] <= keys[w[1]]);
        }
        for k in &keys {
            assert!(find(&keys, &p, k));
        }
        assert!(!find(&keys, &p, &(3, 2)));
        assert!(!find(&keys, &p, &(7, 0)));
        let lo = lower_bound(&keys, &p, &(3, 1));
        assert_eq!(keys[p[lo]], (3, 1));
        assert_eq!(keys[p[lo + 1]], (3, 1));
        assert_eq!(keys[p[lo + 2]], (5, 2));
    }

    #[test]
    fn the_bytes_sort_in_the_order_of_their_bytes() {
        let keys: Vec<Vec<u8>> = vec![b"b".to_vec(), b"ab".to_vec(), b"a".to_vec(), b"".to_vec()];
        let p = sort_index(&keys);
        let got: Vec<&[u8]> = p.iter().map(|&i| keys[i].as_slice()).collect();
        assert_eq!(got, [&b""[..], b"a", b"ab", b"b"]);
        assert!(find(&keys, &p, &b"ab".to_vec()));
        assert!(!find(&keys, &p, &b"aa".to_vec()));
    }
}
