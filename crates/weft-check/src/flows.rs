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

use weft_facts::{CapId, FnFacts, NodeId, PlaceId, TaskId, Violations};
use weft_verified::flows::{FlowFacts, FlowPlace};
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

/// A `(var, node)` relation as index pairs.
fn var_node<V: Copy, N: Copy>(
    rel: &[(V, N)],
    a: impl Fn(V) -> usize,
    b: impl Fn(N) -> usize,
) -> Vec<(usize, usize)> {
    rel.iter().map(|&(x, y)| (a(x), b(y))).collect()
}

/// The flags of a list of ids, for `n` indices.
fn flags(n: usize, ids: impl IntoIterator<Item = usize>) -> Vec<bool> {
    let mut out = vec![false; n];
    for i in ids {
        if let Some(x) = out.get_mut(i) {
            *x = true;
        }
    }
    out
}

/// Makes the facts mirror of a function.
pub fn mirror(f: &FnFacts) -> FlowFacts {
    let n = f.nodes.len();
    let vars = f.vars.len();
    let node = |p: NodeId| p.index();
    let var = |v: weft_facts::VarId| v.index();
    // The capabilities: each id that a fact names is below this number.
    let caps = f
        .performs_at
        .iter()
        .chain(&f.resumes_at)
        .map(|&(_, c)| c.index() + 1)
        .chain(
            f.clause_multi
                .iter()
                .chain(&f.body_multi)
                .map(|c| c.index() + 1),
        )
        .chain(std::iter::once(f.caps as usize))
        .max()
        .unwrap_or(0);
    FlowFacts {
        nodes: n,
        vars,
        tasks: f.tasks.len(),
        cfg_edge: var_node(&f.cfg_edge, node, node),
        uses: var_node(&f.uses, var, node),
        rebound_at: var_node(&f.rebound_at, var, node),
        moved_at: var_node(&f.moved_at, var, node),
        unset_at: var_node(&f.unset_at, var, node),
        scope_end: var_node(&f.scope_end, var, node),
        overwrites: var_node(&f.overwrites, var, node),
        empty_at: var_node(&f.empty_at, var, node),
        unwound_at: var_node(&f.unwound_at, var, node),
        rest_linear: var_node(&f.rest_linear, var, node),
        spared_at: var_node(&f.spared_at, var, node),
        linear: f.vars.iter().map(|v| v.linear).collect(),
        has_on_abort: f.vars.iter().map(|v| v.has_on_abort).collect(),
        once: f.vars.iter().map(|v| v.once).collect(),
        immovable: f.vars.iter().map(|v| v.immovable).collect(),
        may_abort: flags(n, f.may_abort.iter().map(|p| p.index())),
        multi_at: flags(n, f.multi_at.iter().map(|p| p.index())),
        performs_at: var_node(&f.performs_at, node, CapId::index),
        resumes_at: var_node(&f.resumes_at, node, CapId::index),
        clause_multi: flags(caps, f.clause_multi.iter().copied().map(CapId::index)),
        body_multi: flags(caps, f.body_multi.iter().copied().map(CapId::index)),
        spawned_at: var_node(&f.spawned_at, TaskId::index, node),
        captures: var_node(&f.captures, TaskId::index, var),
        places: f
            .places
            .iter()
            .map(|p| FlowPlace {
                root: p.root.index(),
                steps: p.steps.clone(),
            })
            .collect(),
        owner: var_node(&f.owner, PlaceId::index, var),
        points_into: var_node(&f.points_into, var, PlaceId::index),
        call_arg: f
            .call_arg
            .iter()
            .map(|&(p, a, _)| (p.index(), a.index()))
            .collect(),
    }
}

/// The id of an index.
fn id(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

/// Runs the verified flow analyses on one function and puts their
/// violations into `out`. `rank` is the rank of the strongly connected
/// component of each node (`rules::ranks`). The verified code
/// checks that the ranks do not go down along an edge before it uses them.
pub fn check(f: &FnFacts, rank: &[usize], out: &mut Violations) -> FlowWork {
    use weft_facts::VarId;
    let ff = mirror(f);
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
    FlowWork {
        searches: u64::try_from(m.searches).unwrap_or(u64::MAX),
        region: u64::try_from(m.region).unwrap_or(u64::MAX),
    }
}
