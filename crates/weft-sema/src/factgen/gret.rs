//! The part `held_results` of a body (plan stage R0z GENERIC, gret).
//!
//! A generic body can run a value of a caller whose result type names a type
//! parameter (`let r = k()` with `k: fn() -> T`). The body does not know if
//! the result holds a reference: with `T = &u64` it can point into a place of
//! the caller, with `T = u64` it cannot. If the body holds such a result
//! across other code of a caller (`h()`), that code can change the place,
//! and a later use of the result reads a freed cell.
//!
//! The body facts do not give an error for it, because the body facts are not
//! instantiated (a `T = u64` caller must stay clean). So the analysis gives
//! such a result a root of its own (`Role::Gret`): the result points into it,
//! and the references flow as other references do (a move, a tuple, an
//! `Option`, a capture). [`finish`] then finds the nodes where code of a
//! caller runs while the body holds the result. These are the nodes that
//! change the places of a caller (`lends_mut` or `mutates_at` of a place
//! below `Caller`), where the concrete twin of the body (`k: fn() -> &u64`)
//! has its W0301:
//!
//! - a variable that points into the root is live after the node;
//! - or the node comes after a call that gets the result and changes a place
//!   behind a parameter (`s.push(k())` with `s: &Vec<T>`): the result can
//!   stay there after the body returns.
//!
//! A result that holds a reference by its type (`k: fn() -> &u64`) gets a
//! root too, but only for the second form: for the first form, the body has
//! its own W0301 (the result points into `Caller..`).
//!
//! The part `held_results` names the value of the result and the values that
//! run there. Last, [`finish`] removes each change of a place below a `Gret`
//! root: no node of the body changes the root, so the body has no error for
//! it.
//!
//! A call (`super::templates`, `held_results_at`) checks the part with its
//! type arguments: if the result type with the type arguments holds a
//! reference, what the value of `from` gives back must not overlap what the
//! values of `across` change (W0312).

use std::collections::{BTreeMap, BTreeSet, HashSet};

use weft_facts::{FnFacts, NodeId, PlaceId, RootId, VarId};

use super::alpha::Roots;
use crate::analysis::summary::HeldResult;

/// A `Gret` root: the key of its value, if it is `generic`, and the types of
/// the results.
type GretRoot = ((u32, bool), bool, Vec<weft_ir::TyId>);

/// The part `held_results` of the facts `facts` of a body with the roots
/// `roots` (see the module comment).
///
/// `run_at` are the nodes where the body runs a value of the interface
/// (`Em::run_at`), and `returns` the states at its `Return` nodes.
///
/// A result that the body stores behind a reference parameter (in a heap
/// slot of a state of `returns`) stays there after the body returns: the
/// body holds it across each node of code of a caller after a run of its
/// value.
///
/// `puts` are the call nodes whose callee stores a result behind a place
/// that is no local of the body, with a place of its `Gret` root
/// (`Handlers::gret_puts`). `up` are the held results of the callees in the
/// terms of the body (`Handlers::gret_up`): the part gets them too.
///
/// It removes the changes of the places below each `Gret` root from the
/// facts.
pub fn finish(
    facts: &mut FnFacts,
    roots: &Roots,
    (run_at, returns): (&[(u32, bool, NodeId)], &[crate::analysis::State]),
    (puts, up): (&[(NodeId, PlaceId)], &[HeldResult]),
) -> BTreeSet<HeldResult> {
    let mut out: BTreeSet<HeldResult> = up.iter().cloned().collect();
    let grets: BTreeMap<RootId, GretRoot> = roots
        .grets()
        .filter_map(|(k, p, g, ts)| {
            facts
                .places
                .get(p.index())
                .map(|i| (i.root, (k, g, ts.iter().copied().collect())))
        })
        .collect();
    if grets.is_empty() {
        return out;
    }
    let root_of = |facts: &FnFacts, p: PlaceId| facts.places.get(p.index()).map(|i| i.root);
    // The nodes where code of a caller can change a place of a caller.
    let caller = roots
        .caller_root()
        .and_then(|c| facts.places.get(c.index()).map(|i| i.root));
    let acting: BTreeSet<NodeId> = caller.map_or_else(BTreeSet::new, |c| {
        facts
            .lends_mut
            .iter()
            .chain(&facts.mutates_at)
            .filter(|&&(_, q)| root_of(facts, q) == Some(c))
            .map(|&(n, _)| n)
            .collect()
    });
    if !acting.is_empty() {
        let n = facts.nodes.len();
        let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(a, b) in &facts.cfg_edge {
            if let Some(s) = succ.get_mut(a.index()) {
                s.push(b.index());
            }
        }
        let keys_at = |a: NodeId| -> Vec<(u32, bool)> {
            run_at
                .iter()
                .filter(|x| x.2 == a)
                .map(|x| (x.0, x.1))
                .collect()
        };
        for (&root, (key, generic, tys)) in &grets {
            let (key, generic) = (*key, *generic);
            // The nodes where the body holds the result: a variable that
            // points into the root is live after the node. A result that
            // holds a reference by its type points into `Caller..` too, so
            // the body itself has a W0301 there.
            let mut holds: HashSet<usize> = HashSet::new();
            if generic {
                let vars: BTreeSet<VarId> = facts
                    .points_into
                    .iter()
                    .filter(|&&(_, q)| root_of(facts, q) == Some(root))
                    .map(|&(v, _)| v)
                    .collect();
                for &v in &vars {
                    holds.extend(live_out(facts, &succ, v));
                }
            }
            // A result in a heap slot at a `Return`: each node after a run
            // of the value.
            let stored = returns.iter().any(|st| {
                st.behind()
                    .values()
                    .flatten()
                    .any(|&q| root_of(facts, q) == Some(root))
            });
            if stored {
                let starts: Vec<usize> = run_at
                    .iter()
                    .filter(|x| (x.0, x.1) == key)
                    .map(|x| x.2.index())
                    .collect();
                holds.extend(reach(&succ, &starts));
            }
            // A result that a callee stores behind a place that is no local
            // of the body (`s.push(k())` with `s: &Vec<T>`): each node after
            // the call holds it.
            let puts: Vec<usize> = puts
                .iter()
                .filter(|r| root_of(facts, r.1) == Some(root))
                .map(|r| r.0.index())
                .collect();
            holds.extend(reach(&succ, &puts));
            let mut across = BTreeSet::new();
            let mut other = false;
            let mut held = false;
            for &a in &acting {
                if !holds.contains(&a.index()) {
                    continue;
                }
                held = true;
                let keys = keys_at(a);
                other |= keys.is_empty();
                across.extend(keys);
            }
            if held {
                for &ty in tys {
                    out.insert(HeldResult {
                        from: key,
                        ty,
                        across: across.clone(),
                        other,
                    });
                }
            }
        }
    }
    // No node of the body changes a `Gret` root.
    let gplaces: HashSet<PlaceId> = facts
        .places
        .iter()
        .enumerate()
        .filter(|(_, i)| grets.contains_key(&i.root))
        .map(|(k, _)| PlaceId(u32::try_from(k).unwrap_or(u32::MAX)))
        .collect();
    facts.lends_mut.retain(|(_, q)| !gplaces.contains(q));
    facts.mutates_at.retain(|(_, q)| !gplaces.contains(q));
    facts.call_mut.retain(|(_, q, _)| !gplaces.contains(q));
    out
}

/// The keys of the values of the interface whose results the body changes
/// or reads (issue #156).
///
/// A node changes or reads a place below the `Gret` root of the key. Call
/// it before [`finish`], which removes the changes. A caller then changes or
/// reads the places that its values for the key give back
/// (`Run::ret_changed`, `Run::ret_read`).
pub fn changed_keys(facts: &FnFacts, roots: &Roots) -> RetKeys {
    let by_root: BTreeMap<RootId, (u32, bool)> = roots
        .grets()
        .filter_map(|(k, p, _, _)| facts.places.get(p.index()).map(|i| (i.root, k)))
        .collect();
    if by_root.is_empty() {
        return (BTreeSet::new(), BTreeSet::new());
    }
    let key = |q: PlaceId| {
        facts
            .places
            .get(q.index())
            .and_then(|i| by_root.get(&i.root).copied())
    };
    let changed = facts
        .lends_mut
        .iter()
        .chain(&facts.mutates_at)
        .filter_map(|&(_, q)| key(q))
        .collect();
    let read = facts.reads_at.iter().filter_map(|&(_, q)| key(q)).collect();
    (changed, read)
}

/// The keys of [`changed_keys`]: the keys whose results the body changes,
/// and the keys whose results it reads.
pub type RetKeys = (BTreeSet<(u32, bool)>, BTreeSet<(u32, bool)>);

/// True if fact place `q` is no place of a local of the component and no
/// place of a caller: a place behind a parameter, of a capture or of an `rc`
/// group.
pub fn outer(roots: &Roots, facts: &FnFacts, q: PlaceId) -> bool {
    use super::alpha::Role;
    facts
        .places
        .get(q.index())
        .and_then(|i| roots.role(i.root))
        .is_some_and(|r| {
            matches!(
                r,
                Role::Param(..)
                    | Role::Held(..)
                    | Role::Capture(..)
                    | Role::CaptureHeld(..)
                    | Role::CaptureDeep(..)
                    | Role::Group
            )
        })
}

/// Gives each node `x` of a pair `(x, main)` of `like` the changes of its
/// call node `main` (`call_mut`), with their roots.
///
/// It is for the part `held_results` with `other`
/// (`super::templates::held_results_at`). The facts of `main` are complete
/// only after the clauses of the local handlers.
pub fn copy_other(facts: &mut FnFacts, like: &[(NodeId, NodeId)]) {
    for &(x, main) in like {
        let rows: Vec<(NodeId, PlaceId, u32)> = facts
            .call_mut
            .iter()
            .filter(|r| r.0 == main)
            .map(|r| (x, r.1, r.2))
            .collect();
        facts.call_mut.extend(rows);
    }
}

/// The nodes that a path of at least one edge reaches from a node of
/// `starts`.
fn reach(succ: &[Vec<usize>], starts: &[usize]) -> HashSet<usize> {
    let mut seen: HashSet<usize> = HashSet::new();
    let mut work: Vec<usize> = starts.to_vec();
    while let Some(p) = work.pop() {
        for &q in succ.get(p).into_iter().flatten() {
            if seen.insert(q) {
                work.push(q);
            }
        }
    }
    seen
}

/// The nodes where variable `v` is live after the node (`live_out` of the
/// spec): a path from a successor reaches a use of `v` with no new value of
/// `v` before it.
fn live_out(facts: &FnFacts, succ: &[Vec<usize>], v: VarId) -> HashSet<usize> {
    let n = succ.len();
    let uses: HashSet<usize> = facts
        .uses
        .iter()
        .filter(|(x, _)| *x == v)
        .map(|(_, p)| p.index())
        .collect();
    let rebound: HashSet<usize> = facts
        .rebound_at
        .iter()
        .filter(|(x, _)| *x == v)
        .map(|(_, p)| p.index())
        .collect();
    let mut live_in = vec![false; n];
    let mut out = vec![false; n];
    let mut changed = true;
    while changed {
        changed = false;
        for p in (0..n).rev() {
            let o = succ
                .get(p)
                .is_some_and(|s| s.iter().any(|&q| live_in.get(q).copied().unwrap_or(false)));
            let i = uses.contains(&p) || (o && !rebound.contains(&p));
            if o != out[p] || i != live_in[p] {
                out[p] = o;
                live_in[p] = i;
                changed = true;
            }
        }
    }
    (0..n).filter(|&p| out[p]).collect()
}
