//! The summary check of one body (gap 3 of `docs/ir.md` 9.8, track P).
//!
//! A caller applies the summary of a callee: a change of the callee is a
//! change of a `muts` place of its summary. This is sound only if the
//! summary covers each change of the body. The check works on a small
//! mirror: the rows of the body ([`BodyRow`]: each `mutates_at`, `lends_mut`
//! and `performs_at` footprint place whose root is a root of the interface)
//! and the published summary ([`SumMirror`]: its `muts` places and the
//! identities of the effects of its row). [`summary_gaps`] gives the first
//! row that the summary does not cover. Its postcondition says that the
//! result is `None` exactly when `spec_summary_covers` holds: each row is
//! `within` a `muts` place with the same root, or it is a perform of an
//! effect of the row.
//!
//! `proofs/link` includes this file. `proofs/link/src/summary_link.rs`
//! connects `spec_summary_covers` to the frame of the model.

use crate::places::{within, Step};
use vstd::prelude::*;

verus! {

/// A place of the mirror: an interface root and the steps from it.
#[derive(Debug, PartialEq, Eq)]
pub struct SumPlace {
    /// The root: the kind of the interface root (high 32 bits) and its index.
    pub root: u64,
    /// The steps from the root.
    pub steps: Vec<Step>,
}

/// One row of the body: a place that the body changes or lends, or the
/// footprint place of a perform.
#[derive(Debug, PartialEq, Eq)]
pub struct BodyRow {
    /// The place.
    pub place: SumPlace,
    /// True for a `lends_mut` row: a `lends` place of the summary covers it
    /// too.
    pub lend: bool,
    /// For a perform: the identity of the effect, if it goes to a caller.
    pub effect: Option<u32>,
}

/// The mirror of a published summary.
#[derive(Debug, PartialEq, Eq)]
pub struct SumMirror {
    /// The `muts` places.
    pub muts: Vec<SumPlace>,
    /// The places that the body gives to code that a caller applies: the
    /// `lends` places and the places of the runs of the values of the
    /// interface.
    pub lends: Vec<SumPlace>,
    /// The identities of the effects of the row.
    pub effects: Vec<u32>,
}

/// Place `p` is inside `d`: the same root, and `spec_within` on the steps.
pub open spec fn spec_place_within(p: SumPlace, d: SumPlace) -> bool {
    p.root == d.root && crate::places::spec_within(p.steps@, d.steps@)
}

/// The summary covers row `r`: a `muts` place holds it, a `lends` place
/// holds a lend row, or it is a perform of an effect of the row of the
/// summary.
pub open spec fn spec_row_covered(r: BodyRow, s: SumMirror) -> bool {
    ||| exists|i: int| 0 <= i < s.muts@.len() && #[trigger] spec_place_within(r.place, s.muts@[i])
    ||| (r.lend && exists|i: int| 0 <= i < s.lends@.len() && #[trigger] spec_place_within(r.place, s.lends@[i]))
    ||| (r.effect is Some && exists|j: int| 0 <= j < s.effects@.len() && #[trigger] s.effects@[j] == r.effect->0)
}

/// The summary covers each row of the body.
pub open spec fn spec_summary_covers(rows: Seq<BodyRow>, s: SumMirror) -> bool {
    forall|k: int| 0 <= k < rows.len() ==> #[trigger] spec_row_covered(rows[k], s)
}

/// Returns true if the summary `s` covers row `r`.
pub fn row_covered(r: &BodyRow, s: &SumMirror) -> (b: bool)
    ensures
        b == spec_row_covered(*r, *s),
{
    let mut i: usize = 0;
    while i < s.muts.len()
        invariant
            i <= s.muts@.len(),
            forall|q: int| 0 <= q < i ==> !#[trigger] spec_place_within(r.place, s.muts@[q]),
        decreases s.muts.len() - i,
    {
        let d = &s.muts[i];
        if r.place.root == d.root && within(r.place.steps.as_slice(), d.steps.as_slice()) {
            assert(spec_place_within(r.place, s.muts@[i as int]));
            return true;
        }
        i += 1;
    }
    if r.lend {
        let mut i: usize = 0;
        while i < s.lends.len()
            invariant
                i <= s.lends@.len(),
                r.lend,
                forall|q: int| 0 <= q < i ==> !#[trigger] spec_place_within(r.place, s.lends@[q]),
            decreases s.lends.len() - i,
        {
            let d = &s.lends[i];
            if r.place.root == d.root && within(r.place.steps.as_slice(), d.steps.as_slice()) {
                assert(spec_place_within(r.place, s.lends@[i as int]));
                return true;
            }
            i += 1;
        }
    }
    let ghost no_lend = !(r.lend && exists|i: int| 0 <= i < s.lends@.len() && #[trigger] spec_place_within(r.place, s.lends@[i]));
    assert(no_lend);
    match r.effect {
        None => false,
        Some(e) => {
            let mut j: usize = 0;
            while j < s.effects.len()
                invariant
                    j <= s.effects@.len(),
                    r.effect == Some(e),
                    no_lend == !(r.lend && exists|i: int| 0 <= i < s.lends@.len() && #[trigger] spec_place_within(r.place, s.lends@[i])),
                    no_lend,
                    forall|q: int| 0 <= q < s.muts@.len() ==> !#[trigger] spec_place_within(r.place, s.muts@[q]),
                    forall|q: int| 0 <= q < j ==> #[trigger] s.effects@[q] != e,
                decreases s.effects.len() - j,
            {
                if s.effects[j] == e {
                    return true;
                }
                j += 1;
            }
            false
        },
    }
}

/// The first row of `rows` that the summary `s` does not cover, if any.
/// The result is `None` exactly when `spec_summary_covers` holds.
pub fn summary_gaps(rows: &[BodyRow], s: &SumMirror) -> (r: Option<usize>)
    ensures
        r is None <==> spec_summary_covers(rows@, *s),
        r is Some ==> r->0 < rows@.len() && !spec_row_covered(rows@[r->0 as int], *s),
{
    let mut k: usize = 0;
    while k < rows.len()
        invariant
            k <= rows@.len(),
            forall|q: int| 0 <= q < k ==> #[trigger] spec_row_covered(rows@[q], *s),
        decreases rows.len() - k,
    {
        if !row_covered(&rows[k], s) {
            return Some(k);
        }
        k += 1;
    }
    None
}

} // verus!
