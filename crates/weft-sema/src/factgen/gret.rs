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

use weft_facts::{FnFacts, NodeId, PlaceId, RootId, TaskId, VarId};

use super::alpha::Roots;
use crate::analysis::summary::{HeldResult, Threads};

/// A value of the interface that runs at a node: the parameter, or the
/// capture with `true`, and the node.
pub type RunAt = (u32, bool, NodeId);

/// A closure of the body that runs a value of the interface and uses the result
/// itself (`s.spawn(|| print(m()[0]))`, hole hunt round 31).
///
/// It has the task that runs the closure (`None` for the body,
/// `call(|| m().push(1))`), the value, and true if the closure changes the
/// result. The facts of the node that runs the
/// closure, and the part `task_reads` of the task, do not have the place of such
/// a result.
pub type InnerUse = (Option<TaskId>, (u32, bool), bool);

/// The uses of results in the closures of a body with the runs `runs`.
///
/// Call it before `mark_ret_changed`, which marks the runs of all threads.
pub fn inner_uses(runs: &[(crate::analysis::transfer::RunOf, bool)]) -> Vec<InnerUse> {
    runs.iter()
        .filter(|(r, _)| r.ret_changed || r.ret_read)
        .map(|(r, _)| (r.task_id, (r.param, r.capture), r.ret_changed))
        .collect()
}

/// More runs of values of the interface (hole hunt round 29).
///
/// These runs are not at a node of the body itself, or they are only a part
/// of the work of the node. They add values to the part `across`. They do not say that no other
/// code runs at the node.
pub struct More<'a> {
    /// The runs in closures and clauses of the body, and in the rest of a
    /// handled body at its `Resume`.
    pub runs: &'a [RunAt],
    /// The runs in tasks of the body, at the nodes where the tasks start and
    /// end.
    pub tasks: &'a [RunAt],
    /// The closures that use a result which they get themselves.
    pub inner_uses: &'a [InnerUse],
    /// The changes of the tasks that only values of the interface make: the
    /// caller applies these values.
    pub aparts: &'a crate::analysis::apart::Aparts,
    /// The nodes of one instruction: a run can be at `Ret`, and the changes
    /// of its code at `Main`.
    pub nodes: &'a super::nodes::Instructions,
    /// The call nodes that run only a value of the interface
    /// (`Handlers::value_calls`).
    pub value_calls: &'a BTreeMap<NodeId, BTreeSet<(u32, bool)>>,
}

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
/// It does not change the facts: [`finish`] also removes the changes of the
/// places below each `Gret` root.
pub fn held_results(
    facts: &FnFacts,
    roots: &Roots,
    (run_at, returns): (&[RunAt], &[crate::analysis::State]),
    more: &More<'_>,
    (puts, up): (&[(NodeId, PlaceId)], &[HeldResult]),
) -> BTreeSet<HeldResult> {
    let mut out: BTreeSet<HeldResult> = up.iter().cloned().collect();
    let grets = gret_roots(facts, roots);
    if grets.is_empty() {
        return out;
    }
    let root_of = |facts: &FnFacts, p: PlaceId| facts.places.get(p.index()).map(|i| i.root);
    // The nodes where code of a caller can change a place of a caller.
    let caller = roots
        .caller_root()
        .and_then(|c| facts.places.get(c.index()).map(|i| i.root));
    let mut acting: BTreeSet<NodeId> = caller.map_or_else(BTreeSet::new, |c| {
        facts
            .lends_mut
            .iter()
            .chain(&facts.mutates_at)
            .filter(|&&(_, q)| root_of(facts, q) == Some(c))
            .map(|&(n, _)| n)
            .collect()
    });
    let lends = acting.clone();
    // A task that runs a value can change its places from its start to its end.
    acting.extend(more.tasks.iter().map(|x| x.2));
    if !acting.is_empty() || !facts.spawned_at.is_empty() {
        let performs: HashSet<NodeId> = facts.escapes_at.iter().map(|x| x.0).collect();
        let n = facts.nodes.len();
        let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(a, b) in &facts.cfg_edge {
            if let Some(s) = succ.get_mut(a.index()) {
                s.push(b.index());
            }
        }
        let own: HashSet<NodeId> = run_at.iter().map(|x| x.2).collect();
        let of_task: HashSet<NodeId> = more.tasks.iter().map(|x| x.2).collect();
        let keys_at = |a: NodeId| -> Vec<(u32, bool)> {
            run_at
                .iter()
                .chain(more.runs)
                .chain(more.tasks)
                .filter(|x| x.2 == a || more.nodes.same(x.2, a))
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
                let vars_of = |r: RootId| -> BTreeSet<VarId> {
                    let rows = facts.points_into.iter();
                    let rows = rows.filter(|&&(_, q)| root_of(facts, q) == Some(r));
                    rows.map(|&(v, _)| v).collect()
                };
                // A closure points into `Caller..` too: the body has its own
                // W0301, as for a result that holds a reference.
                let own = caller.map(vars_of).unwrap_or_default();
                for &v in vars_of(root).difference(&own) {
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
                    .chain(more.runs)
                    .chain(more.tasks)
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
            // A callee that gets the result as an argument holds it while it
            // runs the other values (`with(f(), g, h)`, hole hunt round 86).
            // The caller applies a value that the body runs itself (`h(f())`)
            // with the result.
            // A callee that runs no code of a caller changes only what its
            // arguments reach (`r.push(1)` with `let r = f()`).
            let args = facts.call_arg.iter();
            let args = args.filter(|r| performs.contains(&r.0) || !keys_at(r.0).is_empty());
            let args = args.filter(|r| {
                // The result itself can run there too (`T` is a closure).
                let mut own = more.value_calls.iter();
                !own.any(|(&n, ks)| more.nodes.same(n, r.0) && ks.iter().all(|&k| k == key))
            });
            let args = args.filter(|r| root_of(facts, r.1) == Some(root));
            holds.extend(args.map(|r| r.0.index()));
            let mut across = BTreeSet::new();
            let mut other = false;
            let mut held = false;
            for &a in &acting {
                if !holds.contains(&a.index()) {
                    continue;
                }
                held = true;
                let no_task = lends.contains(&a) || !of_task.contains(&a);
                other |= performs.contains(&a) || (!own.contains(&a) && no_task);
                across.extend(keys_at(a));
            }
            let threads = across_tasks(facts, &succ, root, &grets, (run_at, more));
            held |= !threads.across.is_empty() || !threads.threads.is_empty();
            across.extend(threads.across);
            let threads = threads.threads;
            if held {
                for &ty in tys {
                    out.insert(HeldResult {
                        from: key,
                        ty,
                        across: across.clone(),
                        other,
                        threads: threads.clone(),
                    });
                }
            }
        }
    }
    out
}

/// What other threads do while a thread uses a result ([`across_tasks`]).
#[derive(Default)]
struct OtherThreads {
    /// `HeldResult::across`.
    across: BTreeSet<(u32, bool)>,
    /// `HeldResult::threads`.
    threads: Threads,
}

/// Where a body uses the result of one value: the nodes of the body, and the
/// tasks.
#[derive(Default)]
struct Uses {
    nodes: HashSet<usize>,
    tasks: BTreeSet<TaskId>,
}

impl Uses {
    /// The uses of the result of value `key` with root `root`: the changes only
    /// with `change`. A run of a value that gets the result (`runs`) is not a
    /// use of the body: the caller applies the value.
    fn new(
        facts: &FnFacts,
        (root, key): (RootId, (u32, bool)),
        change: bool,
        runs: &HashSet<NodeId>,
        (more, at): (&More<'_>, &[&[RunAt]]),
    ) -> Self {
        let inner = more.inner_uses;
        let mut inner = inner.iter().filter(|u| u.1 == key && (u.2 || !change));
        let in_body = inner.clone().any(|u| u.0.is_none());
        let in_tasks = inner.by_ref().filter_map(|u| u.0);
        let mine = |q: PlaceId| root_of(facts, q) == Some(root);
        let reads = facts.reads_at.iter().filter(|_| !change);
        let task_reads = facts.task_reads.iter().filter(|_| !change);
        Self {
            nodes: reads
                .chain(&facts.mutates_at)
                .chain(&facts.lends_mut)
                .filter(|r| !runs.contains(&r.0) && mine(r.1))
                .map(|r| r.0.index())
                // The nodes that can run the closure.
                .chain(
                    at.iter()
                        .flat_map(|rows| rows.iter())
                        .filter(|x| in_body && (x.0, x.1) == key)
                        .map(|x| x.2.index()),
                )
                .collect(),
            tasks: task_reads
                .chain(
                    facts
                        .task_writes
                        .iter()
                        .filter(|r| !change || !more.aparts.run_write(r.0, r.1)),
                )
                .filter(|r| mine(r.1))
                .map(|r| r.0)
                .chain(in_tasks)
                .collect(),
        }
    }
}

/// The nodes `active` of a task that starts at node `start`, with no node of the
/// instruction of `start`.
fn apart_from(
    active: &HashSet<usize>,
    start: NodeId,
    nodes: &super::nodes::Instructions,
) -> HashSet<usize> {
    active
        .iter()
        .copied()
        .filter(|&n| u32::try_from(n).is_ok_and(|n| !nodes.same(start, NodeId(n))))
        .collect()
}

/// What other threads do while a thread uses the result with root `root` (hole
/// hunt round 31):
///
/// - a task that runs a value is active where the body uses the result, or
///   where a task that uses the result starts;
/// - the body runs a value while a task that uses the result is active;
/// - one thread changes the result while another one uses a result.
///
/// The result does not need to exist when the task starts:
/// `s.spawn(|| h()); print(m()[0])`.
fn across_tasks(
    facts: &FnFacts,
    succ: &[Vec<usize>],
    root: RootId,
    grets: &BTreeMap<RootId, GretRoot>,
    (run_at, more): (&[RunAt], &More<'_>),
) -> OtherThreads {
    let mut out = OtherThreads::default();
    let Some(&(key, _, _)) = grets.get(&root) else {
        return out;
    };
    if facts.spawned_at.is_empty() {
        return out;
    }
    let runs: HashSet<NodeId> = run_at.iter().map(|x| x.2).collect();
    let of = |r: RootId, k: (u32, bool), change: bool| {
        Uses::new(facts, (r, k), change, &runs, (more, &[run_at, more.runs]))
    };
    let (uses, changes) = (of(root, key, false), of(root, key, true));
    if uses.nodes.is_empty() && uses.tasks.is_empty() {
        return out;
    }
    let all: Vec<((u32, bool), Uses)> = grets
        .iter()
        .filter(|_| !changes.nodes.is_empty() || !changes.tasks.is_empty())
        .map(|(&r, &(k, _, _))| (k, of(r, k, false)))
        .collect();
    let of_nodes = |rows: &[RunAt], at: &dyn Fn(NodeId) -> bool| -> Vec<(u32, bool)> {
        rows.iter()
            .filter(|x| at(x.2))
            .map(|x| (x.0, x.1))
            .collect()
    };
    let hits =
        |active: &HashSet<usize>, nodes: &HashSet<usize>| active.iter().any(|n| nodes.contains(n));
    for &(t, start) in &facts.spawned_at {
        let active = active(facts, succ, t);
        // The task and the body. A callee checks what it does itself while a
        // task of its own runs: the node of the call does not count.
        let keys = of_nodes(more.tasks, &|n| n == start);
        let elsewhere = apart_from(&active, start, more.nodes);
        if hits(&elsewhere, &uses.nodes) {
            out.across.extend(keys.iter().copied());
        }
        if hits(&elsewhere, &changes.nodes) {
            out.threads.reads.extend(keys.iter().copied());
        }
        if uses.tasks.contains(&t) {
            let at = |n: NodeId| elsewhere.contains(&n.index());
            let mut body = of_nodes(run_at, &at);
            body.extend(of_nodes(more.runs, &at));
            if changes.tasks.contains(&t) {
                out.threads.reads.extend(body.iter().copied());
            }
            out.across.extend(body);
        }
        for (k, other) in &all {
            let one = changes.tasks.contains(&t) && hits(&elsewhere, &other.nodes);
            if one || other.tasks.contains(&t) && hits(&elsewhere, &changes.nodes) {
                out.threads.with.insert(*k);
            }
        }
        // The task and a task that starts while it is active (a task that
        // starts in a loop too).
        for &(u, at) in &facts.spawned_at {
            // Two nodes of one call can start one task of the callee.
            let while_active = if t != u {
                active.contains(&at.index())
            } else if at == start {
                active_from(facts, succ, t, vec![at.index()]).contains(&at.index())
            } else {
                active.contains(&at.index()) && !more.nodes.same(start, at)
            };
            if !while_active {
                continue;
            }
            let theirs = of_nodes(more.tasks, &|n| n == at);
            for (user, keys) in [(t, &theirs), (u, &keys)] {
                if uses.tasks.contains(&user) {
                    out.across.extend(keys.iter().copied());
                }
                if changes.tasks.contains(&user) {
                    out.threads.reads.extend(keys.iter().copied());
                }
            }
            for (k, other) in &all {
                let pair =
                    |x: TaskId, y: TaskId| changes.tasks.contains(&x) && other.tasks.contains(&y);
                if pair(t, u) || pair(u, t) {
                    if *k == key {
                        out.threads.twice = true;
                    } else {
                        out.threads.with.insert(*k);
                    }
                }
            }
        }
    }
    out
}

/// The `Gret` roots of the facts.
fn gret_roots(facts: &FnFacts, roots: &Roots) -> BTreeMap<RootId, GretRoot> {
    roots
        .grets()
        .filter_map(|(k, p, g, ts)| {
            facts
                .places
                .get(p.index())
                .map(|i| (i.root, (k, g, ts.iter().copied().collect())))
        })
        .collect()
}

/// The part `held_results` ([`held_results`]) of a function. No node of the
/// body changes a `Gret` root: it removes each change of a place below one
/// from the facts, so the body has no error for it.
pub fn finish(
    facts: &mut FnFacts,
    roots: &Roots,
    runs: (&[RunAt], &[crate::analysis::State]),
    more: &More<'_>,
    ups: (&[(NodeId, PlaceId)], &[HeldResult]),
) -> BTreeSet<HeldResult> {
    let out = held_results(facts, roots, runs, more, ups);
    let grets = gret_roots(facts, roots);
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

/// The places behind the parameters that are in conflict with a result of a
/// value of the interface (`Run::over`), each with the key of the value.
///
/// The body does not know where the result points: `let r = g(); w.push(1);
/// r.len()` is wrong if `g` gives a reference into `w`. The caller that gives
/// the value checks that the result and the place do not overlap. These places
/// are in conflict:
///
/// - a place that the body changes while it holds the result (a variable that
///   can hold it is live), or while a task of the body can access the result;
/// - a place that a live variable points into, or that a task of the body can
///   access, where the body changes what the result points into;
/// - a place that a task accesses while a task that changes the result runs;
/// - a place that a task changes while the body reads the result;
/// - a place that a call changes while the callee has the result as another
///   argument, or the other way round (`two(g(), w)`, `with(g(), || w.push(1))`;
///   the rule `alias_conflict` of the spec).
///
/// A variable or a task that has a place of the root of the value
/// ([`Role::Gret`](super::alpha::Role::Gret)) can have the result. One that has
/// a place of a caller, but of no such root, can have the result of each value
/// (a callee gave the result back). The body holds the result also after a
/// store of it behind a parameter (`puts`, `returns`, see [`finish`]). Code of
/// a caller that runs at a node is not a change of the body: the part
/// `held_results` has it.
///
/// Call it before [`finish`].
pub fn held_over(
    facts: &FnFacts,
    roots: &Roots,
    (run_at, returns): (&[(u32, bool, NodeId)], &[crate::analysis::State]),
    (puts, inner_uses, nodes): (
        &[(NodeId, PlaceId)],
        &[InnerUse],
        &super::nodes::Instructions,
    ),
) -> Vec<(u32, bool, PlaceId)> {
    let keys: Keys = run_at
        .iter()
        .map(|r| (r.0, r.1))
        .chain(inner_uses.iter().map(|u| u.1))
        .collect();
    if keys.is_empty() {
        return Vec::new();
    }
    let runs: BTreeSet<NodeId> = run_at.iter().map(|r| r.2).collect();
    let own = Results::new(facts, roots, &keys);
    let is_outer = |q: PlaceId| outer(roots, facts, q);
    // Each change of the body, with no change that code of a caller makes.
    let changes: BTreeSet<(NodeId, PlaceId)> = facts
        .mutates_at
        .iter()
        .chain(facts.lends_mut.iter().filter(|r| !runs.contains(&r.0)))
        .copied()
        .collect();
    let succ = successors(facts);
    let mut out: BTreeSet<(u32, bool, PlaceId)> = BTreeSet::new();
    let mut add = |ks: &Keys, q: PlaceId| {
        if is_outer(q) {
            out.extend(ks.iter().map(|&(i, c)| (i, c, q)));
        }
    };
    // The nodes that can run a closure of the body that uses the result of a
    // value itself, with the value.
    let in_closures = |change: bool| {
        inner_uses
            .iter()
            .filter(move |u| u.0.is_none() && (u.2 || !change))
            .flat_map(|u| {
                run_at
                    .iter()
                    .filter(|x| (x.0, x.1) == u.1)
                    .map(|x| (x.2.index(), Keys::from([u.1])))
            })
    };
    // The nodes where a task starts that changes a result: the body can use a
    // reference after the end of the task (hole hunt round 35: `scope { s =>
    // s.spawn(|| m().clear()); () }; print(l[0])`).
    let in_tasks = facts.spawned_at.iter().map(|&(t, n)| {
        let writes = facts.task_writes.iter().filter(|r| r.0 == t);
        let mut ks: Keys = writes.flat_map(|r| own.of_place(r.1)).collect();
        let inner = inner_uses.iter().filter(|u| u.0 == Some(t) && u.2);
        ks.extend(inner.map(|u| u.1));
        (n, ks)
    });
    // The nodes where the body changes a result, with the values.
    let through: Vec<(usize, Keys)> = changes
        .iter()
        .map(|&(n, q)| (n, own.of_place(q)))
        .chain(in_tasks)
        .map(|(n, ks)| (n.index(), ks))
        .filter(|(_, ks)| !ks.is_empty())
        .chain(in_closures(true))
        .collect();
    let mut points: BTreeMap<VarId, Vec<PlaceId>> = BTreeMap::new();
    for &(v, q) in &facts.points_into {
        points.entry(v).or_default().push(q);
    }
    // A capture is no variable: the closure reads through it, or copies it into
    // a variable, also after the change (hole hunt round 32:
    // `|| { m().clear(); print(a) }` and `|| { m().clear(); a }` with a
    // captured `a: &u64`). The same is true for a reference behind a parameter
    // (round 35: `m().clear(); print(l[0])` with `l: &Vec<&u64>`).
    let captured: Vec<(NodeId, PlaceId)> = facts
        .reads_at
        .iter()
        .copied()
        .filter(|&(_, q)| behind_reference(roots, facts, q))
        .collect();
    let copies: Vec<(HashSet<usize>, Vec<PlaceId>)> = points
        .iter()
        .filter(|_| !through.is_empty())
        .filter_map(|(&v, ps)| {
            let held: Vec<PlaceId> = ps
                .iter()
                .copied()
                .filter(|&q| behind_reference(roots, facts, q))
                .collect();
            (!held.is_empty()).then(|| (live_out(facts, &succ, v).into_iter().collect(), held))
        })
        .collect();
    if !captured.is_empty() || !copies.is_empty() {
        for (n, ks) in &through {
            let after = reach(&succ, &[*n]);
            for &(_, q) in captured.iter().filter(|r| after.contains(&r.0.index())) {
                add(ks, q);
            }
            for (live, held) in &copies {
                if live.iter().any(|x| after.contains(x)) {
                    for &q in held {
                        add(ks, q);
                    }
                }
            }
        }
    }
    for (&v, ps) in &points {
        let ks = own.of_places(ps);
        let outer_ps: Vec<PlaceId> = ps.iter().copied().filter(|&q| is_outer(q)).collect();
        if ks.is_empty() && (outer_ps.is_empty() || through.is_empty()) {
            continue;
        }
        let live = live_out(facts, &succ, v);
        for &(_, q) in changes.iter().filter(|c| live.contains(&c.0.index())) {
            add(&ks, q);
        }
        for (_, ks) in through.iter().filter(|(n, _)| live.contains(n)) {
            for &q in &outer_ps {
                add(ks, q);
            }
        }
    }
    for (&root, &key) in &own.roots {
        let stored = returns.iter().any(|st| {
            st.behind()
                .values()
                .flatten()
                .any(|&q| root_of(facts, q) == Some(root))
        });
        let mut starts: Vec<usize> = puts
            .iter()
            .filter(|r| root_of(facts, r.1) == Some(root))
            .map(|r| r.0.index())
            .collect();
        if stored {
            starts.extend(
                run_at
                    .iter()
                    .filter(|x| (x.0, x.1) == key)
                    .map(|x| x.2.index()),
            );
        }
        if starts.is_empty() {
            continue;
        }
        let holds = reach(&succ, &starts);
        for &(_, q) in changes.iter().filter(|c| holds.contains(&c.0.index())) {
            add(&Keys::from([key]), q);
        }
    }
    // The arguments of a call: a changed place next to a result.
    let mut args: BTreeMap<NodeId, BTreeMap<u32, Vec<PlaceId>>> = BTreeMap::new();
    for &(n, q, i) in &facts.call_arg {
        args.entry(n).or_default().entry(i).or_default().push(q);
    }
    for &(n, m, i) in &facts.call_mut {
        let through = own.of_place(m);
        for (_, qs) in args.get(&n).into_iter().flatten().filter(|(j, _)| **j != i) {
            add(&own.of_places(qs), m);
            for &q in qs {
                add(&through, q);
            }
        }
    }
    // The tasks: the accesses of the body and of other tasks while one runs.
    let tasks: BTreeSet<TaskId> = facts.spawned_at.iter().map(|r| r.0).collect();
    let of = |rows: &[(TaskId, PlaceId)], t: TaskId| -> Vec<PlaceId> {
        rows.iter().filter(|r| r.0 == t).map(|r| r.1).collect()
    };
    // The values whose results task `t` accesses, or changes only.
    let used = |t: TaskId, change: bool| -> Keys {
        inner_uses
            .iter()
            .filter(|u| u.0 == Some(t) && (u.2 || !change))
            .map(|u| u.1)
            .collect()
    };
    for &t in &tasks {
        let (reads, writes) = (of(&facts.task_reads, t), of(&facts.task_writes, t));
        let mut write_keys = own.of_places(&writes);
        write_keys.extend(used(t, true));
        let mut all_keys = own.of_places(&reads);
        all_keys.extend(used(t, false));
        all_keys.extend(write_keys.iter().copied());
        let access: Vec<PlaceId> = reads.iter().chain(&writes).copied().collect();
        let active = active(facts, &succ, t);
        for &(_, q) in changes.iter().filter(|c| active.contains(&c.0.index())) {
            add(&all_keys, q);
        }
        for (_, ks) in through.iter().filter(|(n, _)| active.contains(n)) {
            for &q in &access {
                add(ks, q);
            }
        }
        // The body reads a result that it gets while the task runs: `m()[0]`
        // (hole hunt round 31).
        for &(_, r) in facts
            .reads_at
            .iter()
            .filter(|r| active.contains(&r.0.index()) && !runs.contains(&r.0))
        {
            let ks = own.of_place(r);
            for &q in &writes {
                add(&ks, q);
            }
        }
        // The node of a call that starts the task itself does not count: the
        // callee checks it.
        let elsewhere: HashSet<usize> = facts
            .spawned_at
            .iter()
            .filter(|r| r.0 == t)
            .flat_map(|r| apart_from(&active, r.1, nodes))
            .collect();
        for (_, ks) in in_closures(false).filter(|(n, _)| elsewhere.contains(n)) {
            for &q in &writes {
                add(&ks, q);
            }
        }
        if !write_keys.is_empty() {
            for &(_, q) in facts
                .reads_at
                .iter()
                .filter(|r| active.contains(&r.0.index()) && !runs.contains(&r.0))
            {
                add(&write_keys, q);
            }
        }
        for &(u, _) in facts
            .spawned_at
            .iter()
            .filter(|r| r.0 != t && active.contains(&r.1.index()))
        {
            let (u_reads, u_writes) = (of(&facts.task_reads, u), of(&facts.task_writes, u));
            let mut u_write_keys = own.of_places(&u_writes);
            u_write_keys.extend(used(u, true));
            let mut u_keys = own.of_places(&u_reads);
            u_keys.extend(used(u, false));
            u_keys.extend(u_write_keys.iter().copied());
            for &q in &u_writes {
                add(&all_keys, q);
            }
            for &q in &u_reads {
                add(&write_keys, q);
            }
            for &q in &writes {
                add(&u_keys, q);
            }
            for &q in &reads {
                add(&u_write_keys, q);
            }
        }
    }
    out.into_iter().collect()
}

/// Keys of values of the interface: the parameter, or the capture with `true`.
type Keys = BTreeSet<(u32, bool)>;

/// The reads that only the runs of the values of the interface make, and
/// their lends.
type RunLends<'a> = (
    &'a BTreeSet<(NodeId, PlaceId)>,
    &'a BTreeSet<(NodeId, PlaceId)>,
);

/// The root of fact place `p`.
fn root_of(facts: &FnFacts, p: PlaceId) -> Option<RootId> {
    facts.places.get(p.index()).map(|i| i.root)
}

/// The values whose results a place can be ([`held_over`]).
struct Results<'f> {
    facts: &'f FnFacts,
    /// The value of each `Gret` root.
    roots: BTreeMap<RootId, (u32, bool)>,
    /// The root of the places of a caller.
    caller: Option<RootId>,
    /// All values that the body runs.
    keys: &'f Keys,
}

impl<'f> Results<'f> {
    fn new(facts: &'f FnFacts, roots: &Roots, keys: &'f Keys) -> Self {
        Self {
            facts,
            roots: roots
                .grets()
                .filter_map(|(k, p, _, _)| root_of(facts, p).map(|r| (r, k)))
                .collect(),
            caller: roots.caller_root().and_then(|c| root_of(facts, c)),
            keys,
        }
    }

    /// The value whose result `q` is (no result of an unknown value).
    fn of_place(&self, q: PlaceId) -> Keys {
        root_of(self.facts, q)
            .and_then(|r| self.roots.get(&r))
            .copied()
            .into_iter()
            .collect()
    }

    /// The values whose results the holder of the places `qs` can have.
    fn of_places(&self, qs: &[PlaceId]) -> Keys {
        let own: Keys = qs.iter().flat_map(|&q| self.of_place(q)).collect();
        if own.is_empty()
            && self.caller.is_some()
            && qs.iter().any(|&q| root_of(self.facts, q) == self.caller)
        {
            return self.keys.clone();
        }
        own
    }
}

/// The successors of each node (`cfg_edge`).
pub fn successors(facts: &FnFacts) -> Vec<Vec<usize>> {
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); facts.nodes.len()];
    for &(a, b) in &facts.cfg_edge {
        if let Some(s) = succ.get_mut(a.index()) {
            s.push(b.index());
        }
    }
    succ
}

/// The nodes where task `t` can run (`active` of the spec): after a node that
/// starts it, up to a node that joins it.
pub fn active(facts: &FnFacts, succ: &[Vec<usize>], t: TaskId) -> HashSet<usize> {
    let starts = facts.spawned_at.iter().filter(|r| r.0 == t);
    active_from(facts, succ, t, starts.map(|r| r.1.index()).collect())
}

/// The nodes where task `t` can run ([`active`]) if it starts at the nodes
/// `work`.
fn active_from(
    facts: &FnFacts,
    succ: &[Vec<usize>],
    t: TaskId,
    mut work: Vec<usize>,
) -> HashSet<usize> {
    let ends: HashSet<usize> = facts
        .joined_at
        .iter()
        .filter(|r| r.0 == t)
        .map(|r| r.1.index())
        .collect();
    let mut seen: HashSet<usize> = HashSet::new();
    while let Some(p) = work.pop() {
        for &q in succ.get(p).into_iter().flatten() {
            if seen.insert(q) && !ends.contains(&q) {
                work.push(q);
            }
        }
    }
    seen
}

/// The keys of the values of the interface whose results the body changes
/// or reads (issue #156).
///
/// A node changes or reads a place below the `Gret` root of the key. Call
/// it before [`finish`], which removes the changes. A caller then changes or
/// reads the places that its values for the key give back
/// (`Run::ret_changed`, `Run::ret_read`).
///
/// A value of the interface changes and reads the result that it gets
/// (`f(h())`), not the body: the caller applies the value with the places that
/// `h` gives back (`Run::from`). So the lends of such values (`run_lends`), and
/// their reads (`run_reads`), are not in the result. A node that runs such a
/// value can read a result for the body too: a closure of the body that a
/// callee runs (`let r = m(); call(|| { n(); print(r) })`, hole hunt round 31),
/// or the callee itself (`last(m())` runs the last function of the list, and
/// reads the list, round 61). So a read is not in the result only if each copy
/// of its row is a read of such a value, also if the value gets the place.
pub fn changed_keys(
    facts: &FnFacts,
    roots: &Roots,
    (run_reads, run_lends): RunLends<'_>,
) -> RetKeys {
    let by_root: BTreeMap<RootId, (u32, bool)> = roots
        .grets()
        .filter_map(|(k, p, _, _)| facts.places.get(p.index()).map(|i| (i.root, k)))
        .collect();
    if by_root.is_empty() {
        return RetKeys::default();
    }
    let key = |q: PlaceId| {
        facts
            .places
            .get(q.index())
            .and_then(|i| by_root.get(&i.root).copied())
    };
    let changes = || {
        let lends = facts.lends_mut.iter().filter(|r| !run_lends.contains(r));
        lends.chain(&facts.mutates_at)
    };
    let changed = changes().filter_map(|&(_, q)| key(q)).collect();
    let deep = changes()
        .filter(|r| super::alpha::is_behind(facts, r.1))
        .filter_map(|&(_, q)| key(q))
        .collect();
    let read = facts
        .reads_at
        .iter()
        .filter(|r| !run_reads.contains(r))
        .filter_map(|&(_, q)| key(q))
        .collect();
    RetKeys {
        changed,
        deep,
        read,
    }
}

/// The keys of [`changed_keys`].
#[derive(Default)]
pub struct RetKeys {
    /// The keys whose results the body changes.
    pub changed: BTreeSet<(u32, bool)>,
    /// The keys with a change behind a reference in the result
    /// (`Run::ret_deep`).
    pub deep: BTreeSet<(u32, bool)>,
    /// The keys whose results the body reads.
    pub read: BTreeSet<(u32, bool)>,
}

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

/// True if fact place `q` is behind a reference that a capture holds, or behind
/// a reference in a place that a parameter points into.
fn behind_reference(roots: &Roots, facts: &FnFacts, q: PlaceId) -> bool {
    use super::alpha::Role;
    facts
        .places
        .get(q.index())
        .and_then(|i| roots.role(i.root))
        .is_some_and(|r| {
            matches!(
                r,
                Role::Held(..) | Role::CaptureHeld(..) | Role::CaptureDeep(..)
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
