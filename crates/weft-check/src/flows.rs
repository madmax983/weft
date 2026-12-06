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

use weft_facts::{FnFacts, NodeId, Violations};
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

/// The id of an index.
fn id(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

/// Runs the verified flow analyses on one function and puts their
/// violations into `out`. `rank` is the rank of the strongly connected
/// component of each node (`rules::ranks`). The verified code
/// checks that the ranks do not go down along an edge before it uses them.
/// `None` if the facts have no mirror ([`mirror`]).
pub fn check(f: &FnFacts, rank: &[usize], out: &mut Violations) -> Option<FlowWork> {
    use weft_facts::VarId;
    let ff = mirror(f)?;
    let pair = |&(v, p): &(usize, usize)| (VarId(id(v)), NodeId(id(p)));
    let m = moves_violations(&ff, rank);
    out.use_after_move.extend(m.use_after_move.iter().map(pair));
    out.use_before_set.extend(m.use_before_set.iter().map(pair));
    out.moved_immovable
        .extend(m.moved_immovable.iter().map(pair));
    let l = linear_violations(&ff);
    out.unconsumed.extend(l.unconsumed.iter().map(pair));
    out.overwritten.extend(l.overwritten.iter().map(pair));
    out.abort_unhandled
        .extend(l.abort_unhandled.iter().map(pair));
    out.live_across_multi
        .extend(multi_violations(&ff).iter().map(pair));
    Some(FlowWork {
        searches: u64::try_from(m.searches).unwrap_or(u64::MAX),
        region: u64::try_from(m.region).unwrap_or(u64::MAX),
    })
}
