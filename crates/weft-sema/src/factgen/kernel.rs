//! The reference-fragment rules of the templates (`docs/ir.md` 6.4).
//!
//! The rules are verified code in `weft_verified::factgen` (plan stage P2
//! of track P). This module gives them the fact ids of the checker. Each
//! function takes what a template knows about a place (an [`Access`]) or a
//! node, and gives the facts of one node as a [`Frag`]. The templates
//! (`super::templates`) and the application of a summary at a call
//! (`crate::analysis::apply::main`) put the fragment into the facts at the
//! node with [`put`].

use weft_facts::{FnFacts, NodeId, PlaceId, VarId};
use weft_verified::factgen;

pub use weft_verified::factgen::{bind, call_main, copy_ref, end, mention, read, read_through};

/// What a template knows about one access of a place.
pub type Access = factgen::Access<VarId, PlaceId>;

/// The facts of one node, as plain lists.
pub type Frag = factgen::Frag<VarId, PlaceId>;

/// The parts of a summary at the `Main` node of a call, after σ.
pub type CallEff = factgen::CallEff<PlaceId>;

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

/// Puts the facts of fragment `f` at node `n`. Each list goes to its
/// relation in its order.
pub fn put(facts: &mut FnFacts, n: NodeId, f: Frag) {
    facts.uses.extend(f.uses.into_iter().map(|v| (v, n)));
    facts.reads_at.extend(f.reads.into_iter().map(|p| (n, p)));
    facts
        .mutates_at
        .extend(f.mutates.into_iter().map(|p| (n, p)));
    facts.points_into.extend(f.points_into);
    facts
        .writes_via
        .extend(f.writes_via.into_iter().map(|v| (n, v)));
    facts.lends_mut.extend(f.lends.into_iter().map(|p| (n, p)));
    facts
        .rebound_at
        .extend(f.rebound.into_iter().map(|v| (v, n)));
    facts
        .scope_end
        .extend(f.scope_end.into_iter().map(|v| (v, n)));
    facts
        .unwound_at
        .extend(f.unwound.into_iter().map(|v| (v, n)));
}
