//! The reference-fragment rules of the templates (`docs/ir.md` 6.4).
//!
//! The rules are verified code in `weft_verified::factgen` (plan stage P2
//! of track P). This module gives them the fact ids of the checker. Each
//! function takes what a template knows about a place (an [`Access`]) and
//! gives the facts of one node as a [`Frag`]. The templates
//! (`super::templates`) put the fragment into the facts at the node.

use weft_facts::{PlaceId, VarId};
use weft_verified::factgen;

pub use weft_verified::factgen::{copy_ref, mention, read, read_through};

/// What a template knows about one access of a place.
pub type Access = factgen::Access<VarId, PlaceId>;

/// The facts of one node, as plain lists.
pub type Frag = factgen::Frag<VarId, PlaceId>;

/// A borrow `Ref(q)` ([`factgen::borrow`]). The second result (the places
/// that the reference points into) is sorted, with no duplicates.
pub fn borrow(a: &Access, handles: &[PlaceId]) -> (Frag, Vec<PlaceId>) {
    let (f, mut refs) = factgen::borrow(a, handles);
    refs.sort_unstable();
    refs.dedup();
    (f, refs)
}

/// A write through a reference to the place ([`factgen::write_through`]).
/// `below(m, d)` is true if place `m` is at or below place `d`.
pub fn write_through(
    a: &Access,
    via: Option<(VarId, &[PlaceId])>,
    below: &dyn Fn(PlaceId, PlaceId) -> bool,
) -> Frag {
    factgen::write_through(a, via, &|m, d| below(m, d))
}
