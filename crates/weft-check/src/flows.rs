//! The flow analyses of W0302, W0304, W0501, W0502, W0503, W0601, W0602 and
//! W0604. The verified code of `weft_verified::flows_moves`,
//! `weft_verified::flows_linear` and `weft_verified::flows_multi` does the
//! work. Its postconditions are the relations of `spec/weft.dl` on the facts
//! mirror. This module makes the mirror from the facts of a function and
//! puts the results into the violations.
//!
//! The mirror has the same facts as [`FnFacts`], with the index of each id.
//! So the precondition of the verified functions holds: each index is in
//! range.

use weft_facts::{FnFacts, NodeId, VarId, Violations};
use weft_verified::flows::FlowFacts;
use weft_verified::flows_linear::linear_violations;
use weft_verified::flows_moves::moves_violations;
use weft_verified::flows_multi::multi_violations;

/// The work of the flow analyses, for the counters of the checker.
pub struct FlowWork {
    /// The number of searches.
    pub searches: u64,
    /// The sum of the sizes of the search regions.
    pub region: u64,
}

/// Makes the facts mirror of a function: the verified copy of the rows of
/// `f` (`copies::flow_facts`, `spec_flow_of`). `None` if a node of
/// `may_abort` or `multi_at` is out of range.
pub fn mirror(f: &FnFacts) -> Option<FlowFacts> {
    weft_verified::copies::flow_facts(&f.rows())
}

/// Runs the verified flow analyses on one function and puts their
/// violations into `out`. `rank` is the rank of the strongly connected
/// component of each node (`rules::ranks`). The verified code
/// checks that the ranks do not go down along an edge before it uses them.
/// `None` if the facts have no mirror ([`mirror`]).
pub fn check(f: &FnFacts, rank: &[usize], out: &mut Violations) -> Option<FlowWork> {
    let ff = mirror(f)?;
    let m = moves_violations(&ff, rank);
    let l = linear_violations(&ff);
    let multi = multi_violations(&ff);
    // The typed facts of each list of pairs: the verified `ids::ids2` gives
    // fact `k` for pair `k` (`spec_ix2`), or `None` if an index does not fit
    // in an id.
    out.use_after_move.extend(ids(&m.use_after_move)?);
    out.use_before_set.extend(ids(&m.use_before_set)?);
    out.moved_immovable.extend(ids(&m.moved_immovable)?);
    out.unconsumed.extend(ids(&l.unconsumed)?);
    out.overwritten.extend(ids(&l.overwritten)?);
    out.abort_unhandled.extend(ids(&l.abort_unhandled)?);
    out.live_across_multi.extend(ids(&multi)?);
    Some(FlowWork {
        searches: u64::try_from(m.searches).unwrap_or(u64::MAX),
        region: u64::try_from(m.region).unwrap_or(u64::MAX),
    })
}

/// The typed facts `(V, P)` of the pairs `rows` (`weft_verified::ids::ids2`).
fn ids(rows: &[(usize, usize)]) -> Option<Vec<(VarId, NodeId)>> {
    weft_verified::ids::ids2(rows)
}
