//! The ids of the facts, and the verified copies between the typed
//! relations and the rows of indices (track P, "The row form as built" in
//! `docs/plan/core-ir.md` 6).
//!
//! `weft_facts::FnFacts` holds each relation as a list of typed ids, such as
//! `(VarId, NodeId)`. The verified checks read rows of indices
//! (`copies::FactRows`). The functions of this module make one form from the
//! other, with exact postconditions:
//!
//! - [`rows2`], [`rows1`] and [`rows3`] give the rows of a typed relation:
//!   row `k` is the index of each id of fact `k` (`spec_ix2`, `spec_ix1`,
//!   `spec_ix3`);
//! - [`ids2`] and [`ids1`] give the typed facts of a list of rows. They give
//!   `None` only when an index does not fit in an id (`u32`).
//!
//! An id is its index (`Id::spec_ix`), and two ids with the same index are
//! equal (`Id::lemma_ix_inj`).
//!
//! `proofs/link` includes this file (`proofs/link/src/tables_link.rs`).

// The Verus code compares lengths, casts, matches and returns early in
// the forms that Verus reads.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::cast_possible_truncation,
    clippy::checked_conversions,
    clippy::single_match_else,
    clippy::manual_let_else,
    clippy::semicolon_if_nothing_returned
)]

use vstd::prelude::*;

verus! {

/// A node of the control-flow graph.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct NodeId(pub u32);

/// A variable.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct VarId(pub u32);

/// A place.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct PlaceId(pub u32);

/// A root of the places.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct RootId(pub u32);

/// A capability that a local handler creates.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct CapId(pub u32);

/// A task.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TaskId(pub u32);

/// A handler.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HandlerId(pub u32);

/// An id with an index.
pub trait Id: Copy + Sized {
    /// The index of the id.
    spec fn spec_ix(self) -> usize;

    /// Two ids with the same index are equal.
    proof fn lemma_ix_inj(a: Self, b: Self)
        ensures
            a.spec_ix() == b.spec_ix() ==> a == b;

    /// The index of the id fits in a `u32`.
    proof fn lemma_ix_max(a: Self)
        ensures
            a.spec_ix() <= u32::MAX;

    /// The index of the id.
    fn ix(self) -> (i: usize)
        ensures
            i == self.spec_ix();

    /// The id of index `i`. `None` if `i` does not fit in a `u32`.
    fn of_ix(i: usize) -> (r: Option<Self>)
        ensures
            r matches Some(x) ==> x.spec_ix() == i,
            r is None <==> i > u32::MAX;
}

} // verus!

/// The trait `Id` for an id type with one `u32` field.
macro_rules! impl_id {
    ($t:ident) => {
        verus! {
        impl Id for $t {
            open spec fn spec_ix(self) -> usize {
                self.0 as usize
            }

            proof fn lemma_ix_inj(a: Self, b: Self) {
            }

            proof fn lemma_ix_max(a: Self) {
            }

            fn ix(self) -> (i: usize) {
                self.0 as usize
            }

            fn of_ix(i: usize) -> (r: Option<Self>) {
                if i <= u32::MAX as usize {
                    Some($t(i as u32))
                } else {
                    None
                }
            }
        }
        }
    };
}

impl_id!(NodeId);
impl_id!(VarId);
impl_id!(PlaceId);
impl_id!(RootId);
impl_id!(CapId);
impl_id!(TaskId);
impl_id!(HandlerId);

verus! {

// ---------------------------------------------------------------------------
// From typed facts to rows
// ---------------------------------------------------------------------------

/// The rows of the facts `t` of two ids: the index of each id, in the same order.
pub open spec fn spec_ix2<A: Id, B: Id>(t: Seq<(A, B)>) -> Seq<(usize, usize)> {
    Seq::new(t.len(), |k: int| (t[k].0.spec_ix(), t[k].1.spec_ix()))
}

/// The rows of the facts `t` of one id.
pub open spec fn spec_ix1<A: Id>(t: Seq<A>) -> Seq<usize> {
    Seq::new(t.len(), |k: int| t[k].spec_ix())
}

/// The rows of the facts `t` of two ids and a number.
pub open spec fn spec_ix3<A: Id, B: Id>(t: Seq<(A, B, u32)>) -> Seq<(usize, usize, usize)> {
    Seq::new(t.len(), |k: int| (t[k].0.spec_ix(), t[k].1.spec_ix(), t[k].2 as usize))
}

/// The rows of the facts `t` of two ids.
pub fn rows2<A: Id, B: Id>(t: &[(A, B)]) -> (r: Vec<(usize, usize)>)
    ensures
        r@ == spec_ix2(t@),
{
    let mut r: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            r@ =~= spec_ix2(t@).subrange(0, i as int),
        decreases t@.len() - i,
    {
        let (a, b) = t[i];
        r.push((a.ix(), b.ix()));
        proof {
            assert(spec_ix2(t@).subrange(0, i as int + 1) =~= spec_ix2(t@).subrange(0, i as int).push(
                (a.spec_ix(), b.spec_ix()),
            ));
        }
        i += 1;
    }
    proof {
        assert(spec_ix2(t@).subrange(0, t@.len() as int) =~= spec_ix2(t@));
    }
    r
}

/// The rows of the facts `t` of one id.
pub fn rows1<A: Id>(t: &[A]) -> (r: Vec<usize>)
    ensures
        r@ == spec_ix1(t@),
{
    let mut r: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            r@ =~= spec_ix1(t@).subrange(0, i as int),
        decreases t@.len() - i,
    {
        let a = t[i];
        r.push(a.ix());
        proof {
            assert(spec_ix1(t@).subrange(0, i as int + 1) =~= spec_ix1(t@).subrange(0, i as int).push(a.spec_ix()));
        }
        i += 1;
    }
    proof {
        assert(spec_ix1(t@).subrange(0, t@.len() as int) =~= spec_ix1(t@));
    }
    r
}

/// The rows of the facts `t` of two ids and a number.
pub fn rows3<A: Id, B: Id>(t: &[(A, B, u32)]) -> (r: Vec<(usize, usize, usize)>)
    ensures
        r@ == spec_ix3(t@),
{
    let mut r: Vec<(usize, usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < t.len()
        invariant
            i <= t@.len(),
            r@ =~= spec_ix3(t@).subrange(0, i as int),
        decreases t@.len() - i,
    {
        let (a, b, c) = t[i];
        r.push((a.ix(), b.ix(), c as usize));
        proof {
            assert(spec_ix3(t@).subrange(0, i as int + 1) =~= spec_ix3(t@).subrange(0, i as int).push(
                (a.spec_ix(), b.spec_ix(), c as usize),
            ));
        }
        i += 1;
    }
    proof {
        assert(spec_ix3(t@).subrange(0, t@.len() as int) =~= spec_ix3(t@));
    }
    r
}

// ---------------------------------------------------------------------------
// From rows to typed facts
// ---------------------------------------------------------------------------

/// Each index of the rows `r` fits in an id.
pub open spec fn spec_fit2(r: Seq<(usize, usize)>) -> bool {
    forall|k: int| 0 <= k < r.len() ==> (#[trigger] r[k]).0 <= u32::MAX && r[k].1 <= u32::MAX
}

/// Each index of the list `r` fits in an id.
pub open spec fn spec_fit1(r: Seq<usize>) -> bool {
    forall|k: int| 0 <= k < r.len() ==> (#[trigger] r[k]) <= u32::MAX
}

/// The typed facts of the rows `r`: fact `k` has the ids of the indices of row `k`.
/// `None` only when an index does not fit in an id.
pub fn ids2<A: Id, B: Id>(r: &[(usize, usize)]) -> (res: Option<Vec<(A, B)>>)
    ensures
        res matches Some(t) ==> spec_ix2(t@) == r@,
        res is None <==> !spec_fit2(r@),
{
    let mut t: Vec<(A, B)> = Vec::new();
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            t@.len() == i,
            spec_ix2(t@) =~= r@.subrange(0, i as int),
            spec_fit2(r@.subrange(0, i as int)),
        decreases r@.len() - i,
    {
        let (x, y) = r[i];
        let a = match A::of_ix(x) {
            Some(a) => a,
            None => {
                proof {
                    assert(!(r@[i as int].0 <= u32::MAX));
                }
                return None;
            },
        };
        let b = match B::of_ix(y) {
            Some(b) => b,
            None => {
                proof {
                    assert(!(r@[i as int].1 <= u32::MAX));
                }
                return None;
            },
        };
        let ghost old = t@;
        t.push((a, b));
        proof {
            assert(r@.subrange(0, i as int + 1) =~= r@.subrange(0, i as int).push(r@[i as int]));
            assert(spec_ix2(t@) =~= spec_ix2(old).push((x, y)));
            assert forall|k: int| 0 <= k < i + 1 implies (#[trigger] r@.subrange(0, i as int + 1)[k]).0 <= u32::MAX
                && r@.subrange(0, i as int + 1)[k].1 <= u32::MAX by {
                if k < i {
                    assert(r@.subrange(0, i as int + 1)[k] == r@.subrange(0, i as int)[k]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(r@.subrange(0, r@.len() as int) =~= r@);
    }
    Some(t)
}

/// The typed facts of the list `r`. `None` only when an index does not fit in an id.
pub fn ids1<A: Id>(r: &[usize]) -> (res: Option<Vec<A>>)
    ensures
        res matches Some(t) ==> spec_ix1(t@) == r@,
        res is None <==> !spec_fit1(r@),
{
    let mut t: Vec<A> = Vec::new();
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            t@.len() == i,
            spec_ix1(t@) =~= r@.subrange(0, i as int),
            spec_fit1(r@.subrange(0, i as int)),
        decreases r@.len() - i,
    {
        let x = r[i];
        let a = match A::of_ix(x) {
            Some(a) => a,
            None => {
                proof {
                    assert(!(r@[i as int] <= u32::MAX));
                }
                return None;
            },
        };
        let ghost old = t@;
        t.push(a);
        proof {
            assert(r@.subrange(0, i as int + 1) =~= r@.subrange(0, i as int).push(r@[i as int]));
            assert(spec_ix1(t@) =~= spec_ix1(old).push(x));
            assert forall|k: int| 0 <= k < i + 1 implies (#[trigger] r@.subrange(0, i as int + 1)[k]) <= u32::MAX by {
                if k < i {
                    assert(r@.subrange(0, i as int + 1)[k] == r@.subrange(0, i as int)[k]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert(r@.subrange(0, r@.len() as int) =~= r@);
    }
    Some(t)
}

// ---------------------------------------------------------------------------
// The facts of the rows
// ---------------------------------------------------------------------------

/// The typed facts `t` have the fact `(a, b)`.
pub open spec fn spec_fact2<A: Id, B: Id>(t: Seq<(A, B)>, a: A, b: B) -> bool {
    exists|k: int| 0 <= k < t.len() && #[trigger] t[k] == (a, b)
}

/// The rows of the typed facts `t` have the row of the ids `(a, b)` exactly
/// when `t` has the fact `(a, b)`: the rows have each fact, and nothing else.
pub proof fn lemma_rows_are_facts<A: Id, B: Id>(t: Seq<(A, B)>, a: A, b: B)
    ensures
        crate::flows::spec_has(spec_ix2(t), a.spec_ix() as int, b.spec_ix() as int) == spec_fact2(t, a, b),
{
    let r = spec_ix2(t);
    if crate::flows::spec_has(r, a.spec_ix() as int, b.spec_ix() as int) {
        let k = choose|k: int| 0 <= k < r.len() && (#[trigger] r[k]).0 as int == a.spec_ix() as int && r[k].1 as int
            == b.spec_ix() as int;
        A::lemma_ix_inj(t[k].0, a);
        B::lemma_ix_inj(t[k].1, b);
        assert(t[k] == (a, b));
    }
    if spec_fact2(t, a, b) {
        let k = choose|k: int| 0 <= k < t.len() && #[trigger] t[k] == (a, b);
        assert(r[k] == (a.spec_ix(), b.spec_ix()));
    }
}

/// Each row of the typed facts `t` fits in an id.
pub proof fn lemma_rows_fit<A: Id, B: Id>(t: Seq<(A, B)>)
    ensures
        spec_fit2(spec_ix2(t)),
{
    assert forall|k: int| 0 <= k < spec_ix2(t).len() implies (#[trigger] spec_ix2(t)[k]).0 <= u32::MAX
        && spec_ix2(t)[k].1 <= u32::MAX by {
        A::lemma_ix_max(t[k].0);
        B::lemma_ix_max(t[k].1);
    }
}

} // verus!

macro_rules! display_id {
    ($t:ident, $prefix:literal) => {
        impl $t {
            /// Returns the index into the owning table.
            pub const fn index(self) -> usize {
                self.0 as usize
            }
        }

        impl std::fmt::Display for $t {
            fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                write!(f, concat!($prefix, "{}"), self.0)
            }
        }
    };
}

display_id!(NodeId, "n");
display_id!(VarId, "v");
display_id!(PlaceId, "p");
display_id!(RootId, "r");
display_id!(CapId, "c");
display_id!(TaskId, "t");
display_id!(HandlerId, "h");
