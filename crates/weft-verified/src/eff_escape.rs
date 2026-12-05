//! L5 part 2 (track P gap 8): the decision of W0313 for a capability.
//!
//! At the end of the handled body of a handler, the escape analysis
//! (`analysis::clause`) looks at the places that keep values after the
//! `handle`: the value of the `handle`, the locals of the site, and the heap
//! slots that they reach. A carrier is one of these places. A carrier
//! escapes if it holds a closure that can perform through the capability of
//! the handler. [`first_escape`] gives the first carrier that escapes, in
//! the order of the analysis (the value, then the locals, then the heap
//! slots). Its postcondition is exact.
//!
//! This is rule (d) of the effects checker (`proofs/effects`): a handled
//! body cannot return its own capability. `proofs/link/src/escape_link.rs`
//! builds a mirror of the `handle` (its body returns the capability of the
//! handler if a carrier escapes) and proves that the mirror keeps the rules
//! exactly when no carrier escapes. Then E1 and E4 hold for the mirror.
//!
//! `crates/weft-sema/src/analysis/clause.rs` calls [`first_escape`].
//! `proofs/link` includes this file.

use vstd::prelude::*;

verus! {

/// True if no carrier escapes.
pub open spec fn spec_no_escape(own: Seq<bool>) -> bool {
    forall|j: int| 0 <= j < own.len() ==> !#[trigger] own[j]
}

/// The first carrier that escapes, or `None` if no carrier escapes.
pub fn first_escape(own: &[bool]) -> (r: Option<usize>)
    ensures
        r is None <==> spec_no_escape(own@),
        r matches Some(j) ==> j < own.len() && own@[j as int] && forall|i: int| 0 <= i < j ==> !#[trigger] own@[i],
{
    let mut j = 0;
    while j < own.len()
        invariant
            0 <= j <= own.len(),
            forall|i: int| 0 <= i < j ==> !#[trigger] own@[i],
        decreases own.len() - j,
    {
        if own[j] {
            assert(!spec_no_escape(own@));
            return Some(j);
        }
        j += 1;
    }
    None
}

} // verus!
