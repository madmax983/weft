//! Runs that get separate places (ADR 0029, stage F4).
//!
//! A body can run a function value of its interface in two tasks at the same
//! time (`TaskHow::twice`). The caller then compares the footprint of the
//! value with itself. For `v.par_iter().for_each(f)` that is too much: each
//! run of `f` gets another item. The body checks this: at each run of the
//! value, code of a caller lends the places that the run gets, so two runs
//! that can be at the same time and get one place are W0405 in the body.
//!
//! The part `apart` of a [`super::summary::TaskHow`] says that the body made
//! this check for each two runs of the value that can be at the same time.
//! The caller then compares the footprint of one run with the places that the
//! value reaches with no argument (its captures) in the other run. So a value
//! that changes its item is correct, and a value that changes a captured
//! counter is W0405.
//!
//! The body knows its parameters as separate places. A caller can give one
//! object to two parameters (`f(v, v, step)`). So `apart` has each pair of
//! parameters whose places two runs get, and the caller checks that the
//! arguments are separate ([`Cross`]). The same holds for the places that the
//! body itself uses while the value runs (`TaskHow::writes`, `reads`): the
//! body compares them with the places of the run, and the caller compares
//! them with the captures of the value.

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::{FnFacts, NodeId, PlaceId, TaskId};
use weft_ir::{Program, TyTable};

use super::transfer::RunOf;
use crate::factgen::alpha::{Role, Roots};

/// The pairs of parameters (the smaller index first) that must be separate
/// at the caller.
pub type Cross = BTreeSet<(u32, u32)>;

/// Joins the parts `twice` and `apart` of two hows of one value.
///
/// A how with no `twice` has no two runs, so it says nothing. If both have
/// `twice`, both must have `apart`, and the pairs of both hold.
pub fn join(twice: &mut bool, apart: &mut Option<Cross>, (t2, a2): (bool, Option<&Cross>)) {
    if !t2 {
        return;
    }
    if *twice {
        *apart = match (apart.take(), a2) {
            (Some(mut a), Some(b)) => {
                a.extend(b.iter().copied());
                Some(a)
            }
            _ => None,
        };
    } else {
        *twice = true;
        *apart = a2.cloned();
    }
}

/// Where a place that a run gets is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Base {
    /// In a local of the body: no argument of a call reaches it.
    Local,
    /// Behind this parameter.
    Param(u32),
}

/// The bases of the places that a run gets.
type Bases = BTreeSet<Base>;

/// The base of place `q` of body facts, if two different places of the base
/// in the body are two different places at each caller.
///
/// It is so for a local, and for a parameter `&T` where `T` holds no
/// reference, no function value and no type parameter: the parameter is one
/// object. A place behind two references of one parameter is not such a
/// place, because the caller can point both of them at one object.
fn base_of(p: &Program, tys: &TyTable, facts: &FnFacts, roots: &Roots, q: PlaceId) -> Option<Base> {
    match roots.role(facts.places.get(q.index())?.root)? {
        Role::Local(_) => Some(Base::Local),
        Role::Param(b, i) => {
            let body = p.bodies.get(b.index())?;
            let ty = body.local(*body.params.get(i as usize)?)?.ty;
            super::apply::plain_data(tys, ty).then_some(Base::Param(i))
        }
        _ => None,
    }
}

/// The bases of the places that each task of a body gives to each value of its
/// interface.
#[derive(Clone, Debug, Default)]
pub struct Aparts {
    /// For each task and value (the parameter or capture, true for a
    /// capture): the bases of the places of its runs, or `None` if one place
    /// has no base.
    given: BTreeMap<(TaskId, u32, bool), Option<Bases>>,
    /// The lends of the nodes that only runs of values of the interface make.
    lends: BTreeSet<(NodeId, PlaceId)>,
    /// The changes of the tasks that only runs of values of the interface
    /// make (`templates::Em::run_writes`).
    writes: BTreeSet<(TaskId, PlaceId)>,
}

impl Aparts {
    /// The parts of a body from its runs `runs`. `second` has each task that
    /// stands for the second run of a call slot whose callee gives separate
    /// places to its two runs, and the task of the first run: the second run
    /// gets places of the same bases.
    pub fn new(
        (p, tys): (&Program, &TyTable),
        facts: &FnFacts,
        roots: &Roots,
        runs: &[(RunOf, bool)],
        second: &BTreeMap<TaskId, TaskId>,
    ) -> Self {
        let mut given: BTreeMap<(TaskId, u32, bool), Option<Bases>> = BTreeMap::new();
        for (r, _) in runs {
            let Some(t) = r.task_id else {
                continue;
            };
            let bases: Option<Bases> = if r.result {
                None
            } else {
                r.places
                    .iter()
                    .chain(&r.deep)
                    .map(|&q| base_of(p, tys, facts, roots, q))
                    .collect()
            };
            let have = given
                .entry((t, r.param, r.capture))
                .or_insert_with(|| Some(Bases::new()));
            *have = match (have.take(), bases) {
                (Some(mut a), Some(b)) => {
                    a.extend(b);
                    Some(a)
                }
                _ => None,
            };
        }
        for (&t2, &t) in second {
            let first: Vec<(u32, bool, Option<Bases>)> = given
                .iter()
                .filter(|((u, _, _), _)| *u == t)
                .map(|(&(_, i, c), b)| (i, c, b.clone()))
                .collect();
            for (i, c, b) in first {
                given.insert((t2, i, c), b);
            }
        }
        Self {
            given,
            ..Self::default()
        }
    }

    /// Sets the lends of nodes (`lends`) and the changes of tasks (`writes`)
    /// that only runs of values of the interface make. The caller applies
    /// these values and knows their places, so they are no places of the body
    /// itself (`tasks::RawHow::run_writes`).
    pub fn set_runs(
        &mut self,
        lends: BTreeSet<(NodeId, PlaceId)>,
        writes: BTreeSet<(TaskId, PlaceId)>,
    ) {
        self.lends = lends;
        self.writes = writes;
    }

    /// The changes `own` of tasks are changes of the body too.
    pub fn add_own(&mut self, own: &BTreeSet<(TaskId, PlaceId)>) {
        self.writes.retain(|x| !own.contains(x));
    }

    /// The nodes `nodes` have the code of clauses too, which is code of the body:
    /// no lend there counts as a lend of a run only.
    #[must_use]
    pub fn with_clauses(&self, nodes: &BTreeSet<NodeId>) -> Self {
        let mut out = self.clone();
        out.lends.retain(|(n, _)| !nodes.contains(n));
        out
    }

    /// True if only runs of values of the interface lend `q` at node `n`.
    pub fn run_lend(&self, n: NodeId, q: PlaceId) -> bool {
        self.lends.contains(&(n, q))
    }

    /// True if only runs of values of the interface make the change of `q` in
    /// task `t`.
    pub fn run_write(&self, t: TaskId, q: PlaceId) -> bool {
        self.writes.contains(&(t, q))
    }

    /// The part `apart` of the runs of value `key` in the tasks `t` and `u`
    /// that can run at the same time.
    ///
    /// The rule `task_conflict` compares the places that two tasks of the
    /// body lend. One task that starts again while it runs has no such check
    /// here.
    pub fn pair(&self, (t, u): (TaskId, TaskId), (param, capture): (u32, bool)) -> Option<Cross> {
        if t == u {
            return None;
        }
        let a = self.given.get(&(t, param, capture))?.as_ref()?;
        let b = self.given.get(&(u, param, capture))?.as_ref()?;
        let mut out = Cross::new();
        for x in a {
            for y in b {
                if let (Base::Param(i), Base::Param(j)) = (*x, *y) {
                    if i != j {
                        out.insert((i.min(j), i.max(j)));
                    }
                }
            }
        }
        Some(out)
    }
}

/// True if no place of `a` can share memory with a place of `b`, for the
/// places that a call gives to two parameters.
///
/// Two roots are separate if each one is a parameter or a local: the caller
/// of the body checks its parameters ([`Cross`]). In one root, the verified
/// rule on the steps decides.
pub fn separate(facts: &FnFacts, roots: &Roots, a: &[PlaceId], b: &[PlaceId]) -> bool {
    let named = |root| matches!(roots.role(root), Some(Role::Param(..) | Role::Local(_)));
    a.iter().all(|&p| {
        b.iter().all(|&q| {
            let norm = |x: PlaceId| facts.places.get(facts.wild_base(x).unwrap_or(x).index());
            let (Some(x), Some(y)) = (norm(p), norm(q)) else {
                return false;
            };
            if x.root == y.root {
                !weft_verified::places::overlaps(&x.steps, &y.steps)
            } else {
                named(x.root) && named(y.root)
            }
        })
    })
}

#[cfg(test)]
mod tests {
    use super::{join, Cross};

    #[test]
    fn a_join_keeps_apart_only_if_each_side_with_two_runs_has_it() {
        let pair = Cross::from([(0, 1)]);
        let (mut twice, mut apart) = (false, None);
        join(&mut twice, &mut apart, (true, Some(&pair)));
        assert_eq!((twice, apart.as_ref()), (true, Some(&pair)));
        join(&mut twice, &mut apart, (false, None));
        assert_eq!(apart.as_ref(), Some(&pair));
        join(&mut twice, &mut apart, (true, Some(&Cross::from([(1, 2)]))));
        assert_eq!(apart, Some(Cross::from([(0, 1), (1, 2)])));
        join(&mut twice, &mut apart, (true, None));
        assert_eq!((twice, apart.as_ref()), (true, None));
        join(&mut twice, &mut apart, (true, Some(&pair)));
        assert_eq!((twice, apart), (true, None));
    }
}
