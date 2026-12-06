//! The production checker: one specialized function per rule group of `spec/weft.dl`.
//!
//! Each forward or backward analysis calls the verified [`propagate`]. Each
//! place comparison calls the verified place algebra.

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::{
    uniqueness, FnFacts, HandlerId, Modes, NodeId, PlaceId, RootId, TaskId, TaskKind, VarId,
    Violations, CROSSES_THREADS,
};
use weft_verified::dataflow::propagate;
use weft_verified::eff_rows;
use weft_verified::modes;
use weft_verified::places;
use weft_verified::task_conflict::task_conflicts;
use weft_verified::w0301::{self, WCause, WFacts, WPlace, Witness, W0301};

/// What a node does that invalidates a reference.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Cause {
    /// The node mutates this place.
    Mutation(PlaceId),
    /// The node moves this owner of the place.
    Move(VarId),
    /// This owner of the place goes out of scope at the node.
    ScopeEnd(VarId),
    /// An abort path leaves the scope of this owner of the place at the node.
    Unwound(VarId),
    /// The node moves the value at this place out of its owner.
    MovePart(PlaceId),
    /// The node gives this place to a function value that can mutate through it.
    Lend(PlaceId),
    /// The node can free the memory at this place (`releases_at`): a `resume`
    /// after the handled body changed a place above what a clause parameter
    /// points into.
    Release(PlaceId),
}

/// Why a reference was invalidated: the evidence for one W0301 error.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Invalidation {
    /// The reference holder.
    pub var: VarId,
    /// The place the reference points into.
    pub path: PlaceId,
    /// The node that invalidates.
    pub at: NodeId,
    /// What the node does.
    pub cause: Cause,
    /// The use of the invalid reference.
    pub used_at: NodeId,
}

/// Evidence for one W0405 error: which footprints overlap.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conflict {
    /// The running task.
    pub task: TaskId,
    /// The node that runs at the same time as the task.
    pub at: NodeId,
    /// The place in the task footprint.
    pub task_place: PlaceId,
    /// The place that the node accesses.
    pub node_place: PlaceId,
    /// True if the task writes `task_place`.
    pub task_writes: bool,
    /// The node frees `node_place`: a move or the end of its owner.
    pub free: Option<Cause>,
    /// The node gives `node_place` to a function value that can mutate through it.
    pub lends: bool,
}

/// The work of one check. A test can put a limit on it, as a clock cannot be
/// stable on a loaded machine.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Work {
    /// The calls of `overlaps`, also the calls inside other place relations.
    pub overlaps: u64,
    /// The searches of the graph: each propagation and each evidence search.
    /// One search costs at most the size of the graph.
    pub searches: u64,
    /// The nodes that the searches of the uses saw: the nodes of each part of
    /// the graph (`part_of`), and all the nodes for each search of the whole
    /// graph that references share. The cost of these searches grows with
    /// this count.
    pub part_nodes: u64,
    /// The searches of the whole graph that references with the same witness
    /// nodes share (`Ctx::whole`).
    pub shared: u64,
    /// The nodes that the searches for the region of a reference saw
    /// (`Ctx::region`). Each search stops when it sees more nodes than the
    /// reference has candidate witnesses, so this count is at most the count
    /// of the candidate witnesses.
    pub region_nodes: u64,
}

/// The checker result: violations plus the evidence for diagnostics.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Report {
    /// The violation relations.
    pub violations: Violations,
    /// Evidence for each `error(R, P)`.
    pub invalidations: Vec<Invalidation>,
    /// Evidence for each `task_conflict(T, P)`.
    pub conflicts: Vec<Conflict>,
}

/// The graph and fact indexes of one function.
struct Ctx<'a> {
    f: &'a FnFacts,
    succ: Vec<Vec<usize>>,
    pred: Vec<Vec<usize>>,
    reads: Vec<Vec<PlaceId>>,
    /// The verified indexes of W0301 (`weft_verified::w0301`): the mutations
    /// with the footprint rule, the lends, the frees with their causes, the
    /// outermost wildcard base and the one-place wildcard place of each place,
    /// and the nodes that change each root.
    w: W0301,
    /// The rank of the strongly connected component of each node ([`ranks`]).
    rank: Vec<usize>,
    /// The calls of [`Ctx::overlaps`].
    overlaps_calls: std::cell::Cell<u64>,
    /// The searches of the graph (`Work::searches`).
    searches: std::cell::Cell<u64>,
    /// The nodes of the parts (`Work::part_nodes`).
    part_nodes: std::cell::Cell<u64>,
    /// The shared searches (`Work::shared`).
    shared: std::cell::Cell<u64>,
    /// The nodes of the region searches (`Work::region_nodes`).
    region_nodes: std::cell::Cell<u64>,
    /// The work space of [`part_of`].
    scratch: std::cell::RefCell<Scratch>,
}

/// The work space of [`part_of`]. Each search puts the arrays `local` and
/// `killed` back as they were, so a search costs as much as its part, not as
/// much as the graph. The next search uses the memory of the part again.
pub(crate) struct Scratch {
    /// The index of each node in the part, or [`NOT_IN_PART`].
    pub(crate) local: Vec<usize>,
    /// The kill nodes of the search.
    pub(crate) killed: Vec<bool>,
    /// The part of the last search.
    pub(crate) part: Part,
}

impl Scratch {
    /// The work space for a graph of `n` nodes.
    pub(crate) fn new(n: usize) -> Self {
        Self {
            local: vec![NOT_IN_PART; n],
            killed: vec![false; n],
            part: Part::default(),
        }
    }
}

/// The index of a node that is not in the part.
pub(crate) const NOT_IN_PART: usize = usize::MAX;

/// The part of the graph that can reach a target from a gen node: the targets,
/// and each node with a path to a target whose inner nodes are not kill nodes,
/// and with a rank that is not less than the least rank of a gen node
/// ([`ranks`]).
///
/// A path of [`propagate`] from a gen node to a target has only such nodes:
/// each node on the path has a rank that is not less than the rank of the gen
/// node. So a propagation in the part gives the result of a propagation in the
/// whole graph at each target. Its cost grows with the size of the part.
#[derive(Default)]
pub(crate) struct Part {
    /// The node of each index of the part.
    pub(crate) nodes: Vec<usize>,
    /// The successors in the part, by index. Only the first `nodes.len()`
    /// entries are of this part: the others keep their memory for a later one.
    succ: Vec<Vec<usize>>,
    /// The predecessors in the part, by index, as `succ`.
    pred: Vec<Vec<usize>>,
    /// The kill nodes, by index.
    pub(crate) kill: Vec<bool>,
    /// The index of each target, in the order of the targets.
    pub(crate) targets: Vec<usize>,
    /// The gen nodes in the part: the index of each in the list of the gen
    /// nodes and in the part, in the order of the list. A gen node outside the
    /// part reaches no target.
    pub(crate) gens: Vec<(usize, usize)>,
    /// The targets, by index.
    is_target: Vec<bool>,
}

impl Part {
    /// The successors in the part, by index.
    pub(crate) fn succ(&self) -> &[Vec<usize>] {
        &self.succ[..self.nodes.len()]
    }

    /// The predecessors in the part, by index.
    pub(crate) fn pred(&self) -> &[Vec<usize>] {
        &self.pred[..self.nodes.len()]
    }
}

/// The result of [`Ctx::whole`].
struct Whole {
    /// The nodes that a gen node reaches.
    reached: Vec<bool>,
    /// The first gen node that reaches each node alone.
    first: Vec<Option<usize>>,
}

/// The witness of a node ([`witnesses`]).
type NodeWitness = Witness;

impl<'a> Ctx<'a> {
    /// The indexes of `f`, or `None` if its place facts are not well formed
    /// (`w0301::s_wf`).
    fn new(f: &'a FnFacts) -> Option<Self> {
        let n = f.nodes.len();
        let mut succ = vec![Vec::new(); n];
        let mut pred = vec![Vec::new(); n];
        for &(p, q) in &f.cfg_edge {
            succ[p.index()].push(q.index());
            pred[q.index()].push(p.index());
        }
        let mut reads = vec![Vec::new(); n];
        for &(p, a) in &f.reads_at {
            reads[p.index()].push(a);
        }
        let w = W0301::new(mirror(f))?;
        let mut cx = Self {
            f,
            succ,
            pred,
            reads,
            w,
            rank: Vec::new(),
            overlaps_calls: std::cell::Cell::new(0),
            searches: std::cell::Cell::new(0),
            part_nodes: std::cell::Cell::new(0),
            shared: std::cell::Cell::new(0),
            region_nodes: std::cell::Cell::new(0),
            scratch: std::cell::RefCell::new(Scratch::new(n)),
        };
        cx.rank = ranks(&cx.succ, &cx.pred);
        Some(cx)
    }

    /// `mutates_at(P, _)` of node `i`, with the footprint rule, in increasing order.
    fn muts(&self, i: usize) -> impl Iterator<Item = PlaceId> + '_ {
        self.w.muts(i).iter().map(|&m| place_id(m))
    }

    /// `lends_mut(P, _)` of node `i`.
    fn lends(&self, i: usize) -> impl Iterator<Item = PlaceId> + '_ {
        self.w.lends(i).iter().map(|&m| place_id(m))
    }

    /// `frees_at(P, _)` of node `i`, with the cause of each free.
    fn frees(&self, i: usize) -> impl Iterator<Item = (PlaceId, Cause)> + '_ {
        self.w
            .frees(i)
            .iter()
            .map(|e| (place_id(e.place), cause(e.cause)))
    }

    fn n(&self) -> usize {
        self.f.nodes.len()
    }

    fn same_root(&self, a: PlaceId, b: PlaceId) -> bool {
        self.f.place(a).root == self.f.place(b).root
    }

    /// `overlaps(P, Q)` (`W0301::overlaps`, verified).
    fn overlaps(&self, a: PlaceId, b: PlaceId) -> bool {
        self.overlaps_calls.set(self.overlaps_calls.get() + 1);
        self.w.overlaps(a.index(), b.index())
    }

    fn within(&self, p: PlaceId, d: PlaceId) -> bool {
        self.same_root(p, d) && places::within(&self.f.place(p).steps, &self.f.place(d).steps)
    }

    /// `inside_stated(A, D)`: a reference into `a` is inside the stated place
    /// `d`. Below a plain place only stable steps follow. Below a wildcard
    /// place any step can follow. The verified `places::inside_stated`
    /// decides it on the steps (`proofs/link/src/footprint_link.rs`).
    fn inside_stated(&self, a: PlaceId, d: PlaceId) -> bool {
        let (pa, pd) = (self.f.place(a), self.f.place(d));
        let wild = pd.is_wildcard();
        let base = pd.parent.filter(|_| wild);
        self.same_root(a, base.unwrap_or(d))
            && places::inside_stated(
                &pa.steps,
                &pd.steps,
                wild,
                base.map(|b| self.f.place(b).steps.as_slice()),
            )
    }

    /// Finds the targets that a gen node reaches, where `kill` has the kill
    /// nodes. `gens` has the gen nodes in the order of the nodes. The result
    /// has, for each target in the order of `targets`, true if a gen node
    /// reaches it. With `evidence`, it also has the first gen node that
    /// reaches the target alone, as an index in `gens` ([`first_reaching`]).
    ///
    /// The search runs in the part of the graph that can reach the targets
    /// from a gen node ([`Part`]): one backward search, the verified
    /// [`propagate`] in the part, and the evidence search in the part.
    fn reach(
        &self,
        gens: &[usize],
        kill: &[NodeId],
        targets: &[NodeId],
        evidence: bool,
    ) -> Vec<(bool, Option<usize>)> {
        let low = self.low(gens);
        self.reach_from(gens, low, kill, targets, evidence)
    }

    /// [`Ctx::reach`], where `low` is the least rank of a gen node, or less.
    fn reach_from(
        &self,
        gens: &[usize],
        low: Option<usize>,
        kill: &[NodeId],
        targets: &[NodeId],
        evidence: bool,
    ) -> Vec<(bool, Option<usize>)> {
        let none = vec![(false, None); targets.len()];
        // A gen node reaches only the nodes with a rank that is not less than
        // its own rank.
        let top = targets.iter().map(|t| self.rank[t.index()]).max();
        let (Some(low), Some(top)) = (low, top) else {
            return none;
        };
        if low > top {
            return none;
        }
        self.searches.set(self.searches.get() + 1);
        let targets: Vec<usize> = targets.iter().map(|t| t.index()).collect();
        let kill: Vec<usize> = kill.iter().map(|k| k.index()).collect();
        let mut scratch = self.scratch.borrow_mut();
        part_of(
            &self.succ,
            &self.pred,
            &targets,
            &kill,
            gens,
            Some((&self.rank, low)),
            &mut scratch,
        );
        let part = &scratch.part;
        let size = u64::try_from(part.nodes.len()).unwrap_or(u64::MAX);
        self.part_nodes
            .set(self.part_nodes.get().saturating_add(size));
        // The gen nodes of the part, by index of the part, in the order of
        // `gens`, with their index in `gens`.
        let mut gen = vec![false; part.nodes.len()];
        let mut order: Vec<usize> = Vec::new();
        let mut from: Vec<usize> = Vec::new();
        for &(k, i) in &part.gens {
            gen[i] = true;
            order.push(i);
            from.push(k);
        }
        if order.is_empty() {
            return none;
        }
        self.searches.set(self.searches.get() + 1);
        let out = propagate(part.succ(), &gen, &part.kill);
        if !evidence {
            return part.targets.iter().map(|&t| (out[t], None)).collect();
        }
        let hit: Vec<usize> = part.targets.iter().copied().filter(|&t| out[t]).collect();
        if hit.is_empty() {
            return none;
        }
        self.searches.set(self.searches.get() + 1);
        let first = first_reaching(part.succ(), part.pred(), &order, &part.kill, &hit);
        part.targets
            .iter()
            .map(|&t| (out[t], first[t].map(|k| from[k])))
            .collect()
    }

    /// The region of a reference: the nodes that can reach one of its uses
    /// `targets` with no kill node of `kill` on the way. It is one backward
    /// search from the targets, which stops at a kill node that is not a
    /// target. These are the nodes of the part of [`part_of`] with no floor,
    /// so a gen node outside the region reaches no target. The result is in
    /// the order of the nodes. It is `None` if the search sees more than
    /// `budget` nodes.
    fn region(&self, kill: &[NodeId], targets: &[NodeId], budget: usize) -> Option<Vec<usize>> {
        /// The mark in `local` of a target. Other nodes of the region get 0.
        const TARGET: usize = 1;
        let mut scratch = self.scratch.borrow_mut();
        let Scratch { local, killed, .. } = &mut *scratch;
        for k in kill {
            killed[k.index()] = true;
        }
        let mut seen: Vec<usize> = Vec::new();
        for t in targets {
            let t = t.index();
            if local[t] == NOT_IN_PART {
                local[t] = TARGET;
                seen.push(t);
            }
        }
        let mut next = 0;
        let mut over = false;
        while let Some(&q) = seen.get(next) {
            next += 1;
            if killed[q] && local[q] != TARGET {
                continue;
            }
            for &p in &self.pred[q] {
                if local[p] == NOT_IN_PART {
                    local[p] = 0;
                    seen.push(p);
                }
            }
            if seen.len() > budget {
                over = true;
                break;
            }
        }
        for &q in &seen {
            local[q] = NOT_IN_PART;
        }
        for k in kill {
            killed[k.index()] = false;
        }
        let size = u64::try_from(seen.len()).unwrap_or(u64::MAX);
        self.region_nodes
            .set(self.region_nodes.get().saturating_add(size));
        if over {
            return None;
        }
        seen.sort_unstable();
        Some(seen)
    }

    /// True if node `q` mutates, gives to a function value or frees a place
    /// of a root of `ps`: `q` is in `changers` of such a root.
    fn changes_root_of(&self, q: usize, ps: &Paths) -> bool {
        let f = self.f;
        let changes = self.muts(q).chain(self.lends(q));
        let freed = self.frees(q).map(|(m, _)| m);
        changes
            .chain(freed)
            .any(|m| ps.contains_key(&f.place(m).root))
    }

    /// The least rank of a node of `gens`.
    fn low(&self, gens: &[usize]) -> Option<usize> {
        gens.iter().map(|&g| self.rank[g]).min()
    }

    /// The nodes that a gen node of `gens` reaches in the whole graph with no
    /// kill node, and the first gen node that reaches each node alone, as an
    /// index in `gens` ([`first_reaching`]). It costs as much as two searches
    /// of the graph.
    fn whole(&self, gens: &[usize]) -> Whole {
        self.searches.set(self.searches.get() + 2);
        self.shared.set(self.shared.get() + 1);
        let size = u64::try_from(self.n()).unwrap_or(u64::MAX);
        self.part_nodes
            .set(self.part_nodes.get().saturating_add(size));
        let none = vec![false; self.n()];
        let mut gen = none.clone();
        for &g in gens {
            gen[g] = true;
        }
        let all: Vec<usize> = (0..self.n()).collect();
        Whole {
            reached: propagate(&self.succ, &gen, &none),
            first: first_reaching(&self.succ, &self.pred, gens, &none, &all),
        }
    }

    fn mask(&self, nodes: impl IntoIterator<Item = NodeId>) -> Vec<bool> {
        let mut m = vec![false; self.n()];
        for x in nodes {
            m[x.index()] = true;
        }
        m
    }
}

/// Fills `s.part` with the part of the graph `succ`, `pred` that can reach
/// `targets` from a gen node, where `kill` has the kill nodes ([`Part`]). With
/// `floor` `Some((rank, low))`, the part has only the targets and the nodes
/// with a `rank` of `low` or more: `low` is the least rank of a gen node.
/// `gens` has the gen nodes in the order of the nodes, with no node two times,
/// and `s.part.gens` gets those in the part. It is one backward search. `s` must have `local` all [`NOT_IN_PART`] and `killed` all
/// false, and it has them again at the end.
pub(crate) fn part_of(
    succ: &[Vec<usize>],
    pred: &[Vec<usize>],
    targets: &[usize],
    kill: &[usize],
    gens: &[usize],
    floor: Option<(&[usize], usize)>,
    s: &mut Scratch,
) {
    let Scratch {
        local,
        killed,
        part,
    } = s;
    for &k in kill {
        killed[k] = true;
    }
    part.nodes.clear();
    part.is_target.clear();
    for &t in targets {
        if local[t] == NOT_IN_PART {
            local[t] = part.nodes.len();
            part.nodes.push(t);
            part.is_target.push(true);
        }
    }
    // A target propagates to its predecessors, also when it is a kill node.
    let mut work: Vec<usize> = (0..part.nodes.len()).collect();
    while let Some(i) = work.pop() {
        let q = part.nodes[i];
        if killed[q] && !part.is_target[i] {
            continue;
        }
        for &p in &pred[q] {
            let high = floor.is_none_or(|(rank, low)| rank[p] >= low);
            if local[p] == NOT_IN_PART && high {
                local[p] = part.nodes.len();
                work.push(part.nodes.len());
                part.nodes.push(p);
                part.is_target.push(false);
            }
        }
    }
    let m = part.nodes.len();
    if part.succ.len() < m {
        part.succ.resize_with(m, Vec::new);
        part.pred.resize_with(m, Vec::new);
    }
    for (a, b) in part.succ.iter_mut().zip(part.pred.iter_mut()).take(m) {
        a.clear();
        b.clear();
    }
    for (i, &q) in part.nodes.iter().enumerate() {
        for &r in &succ[q] {
            let j = local[r];
            if j != NOT_IN_PART {
                part.succ[i].push(j);
                part.pred[j].push(i);
            }
        }
    }
    part.kill.clear();
    part.kill.extend(part.nodes.iter().map(|&q| killed[q]));
    part.targets.clear();
    part.targets.extend(targets.iter().map(|&t| local[t]));
    // The gen nodes in the part: a look at each gen node, or a binary search
    // for each node of the part, whichever costs less.
    part.gens.clear();
    if gens.len() <= part.nodes.len() {
        for (k, &g) in gens.iter().enumerate() {
            if local[g] != NOT_IN_PART {
                part.gens.push((k, local[g]));
            }
        }
    } else {
        for (i, q) in part.nodes.iter().enumerate() {
            if let Ok(k) = gens.binary_search(q) {
                part.gens.push((k, i));
            }
        }
        part.gens.sort_unstable();
    }
    for &q in &part.nodes {
        local[q] = NOT_IN_PART;
    }
    for &k in kill {
        killed[k] = false;
    }
}

/// The rank of the strongly connected component of each node, in an order of
/// the components where each edge goes to a component of the same rank or a
/// higher one. So a node reaches only nodes with a rank that is not less than
/// its own rank. It is Kosaraju's algorithm: an order of the nodes by the end
/// of their depth-first search, then a search on the reversed graph in the
/// reverse of that order. The cost is linear in the size of the graph.
pub(crate) fn ranks(succ: &[Vec<usize>], pred: &[Vec<usize>]) -> Vec<usize> {
    let n = succ.len();
    // The nodes in the order of the end of their search.
    let mut done: Vec<usize> = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    let mut stack: Vec<(usize, usize)> = Vec::new();
    for root in 0..n {
        if seen[root] {
            continue;
        }
        seen[root] = true;
        stack.push((root, 0));
        while let Some((q, next)) = stack.pop() {
            if let Some(&r) = succ[q].get(next) {
                stack.push((q, next + 1));
                if !seen[r] {
                    seen[r] = true;
                    stack.push((r, 0));
                }
            } else {
                done.push(q);
            }
        }
    }
    // The component of a node that ends last has no edge from another
    // component that is not yet ranked: it gets the next rank.
    let mut rank = vec![usize::MAX; n];
    let mut next = 0;
    let mut work: Vec<usize> = Vec::new();
    for &root in done.iter().rev() {
        if rank[root] != usize::MAX {
            continue;
        }
        rank[root] = next;
        work.push(root);
        while let Some(q) = work.pop() {
            for &p in &pred[q] {
                if rank[p] == usize::MAX {
                    rank[p] = next;
                    work.push(p);
                }
            }
        }
        next += 1;
    }
    rank
}

/// Finds, for each node in `targets`, the first gen node that reaches it
/// alone. "Reaches" has the meaning of [`propagate`] with only that gen. The
/// result has the index in `gens` for each node. Only the entries of the
/// targets are exact.
///
/// First a backward search finds the nodes that can reach a target. A path
/// from a gen to a target goes only through these nodes. Then one search runs
/// from each gen, in order, in these nodes. A search marks each node that it
/// reaches and that no earlier search marked, and it stops at marked nodes.
/// When a search marks a node that is not a kill node, it marks the
/// successors too. Thus an earlier search reached all that a later search can
/// reach through a marked node. The cost is linear in the size of the graph.
pub(crate) fn first_reaching(
    succ: &[Vec<usize>],
    pred: &[Vec<usize>],
    gens: &[usize],
    kill: &[bool],
    targets: &[usize],
) -> Vec<Option<usize>> {
    // The nodes that reach a target: a predecessor of a target, or of a node
    // that reaches a target and is not a kill node.
    let mut is_target = vec![false; succ.len()];
    for &t in targets {
        is_target[t] = true;
    }
    let mut near = is_target.clone();
    let mut work: Vec<usize> = (0..succ.len()).filter(|&t| is_target[t]).collect();
    while let Some(q) = work.pop() {
        if kill[q] && !is_target[q] {
            continue;
        }
        for &p in &pred[q] {
            if !near[p] {
                near[p] = true;
                work.push(p);
            }
        }
    }
    let mut first = vec![None; succ.len()];
    for (k, &g) in gens.iter().enumerate() {
        if !near[g] {
            continue;
        }
        // A gen marks its successors, also when it is a kill node.
        let mut next = &succ[g];
        loop {
            for &q in next {
                if near[q] && first[q].is_none() {
                    first[q] = Some(k);
                    if !kill[q] {
                        work.push(q);
                    }
                }
            }
            let Some(p) = work.pop() else { break };
            next = &succ[p];
        }
    }
    first
}

/// The place of an index of the verified indexes.
fn place_id(i: usize) -> PlaceId {
    PlaceId(u32::try_from(i).unwrap_or(u32::MAX))
}

/// The variable of an index of the verified indexes.
fn var_id(i: usize) -> VarId {
    VarId(u32::try_from(i).unwrap_or(u32::MAX))
}

/// The cause of the checker for a cause of the verified indexes.
fn cause(c: WCause) -> Cause {
    match c {
        WCause::Move(v) => Cause::Move(var_id(v)),
        WCause::ScopeEnd(v) => Cause::ScopeEnd(var_id(v)),
        WCause::Unwound(v) => Cause::Unwound(var_id(v)),
        WCause::MovePart(m) => Cause::MovePart(place_id(m)),
        WCause::Lend(m) => Cause::Lend(place_id(m)),
        WCause::Release(m) => Cause::Release(place_id(m)),
    }
}

/// The mirror of the facts that `invalidated_at` reads (`weft_verified::w0301`).
fn mirror(f: &FnFacts) -> WFacts {
    fn pairs<A: Copy, B: Copy>(
        r: &[(A, B)],
        a: impl Fn(A) -> usize,
        b: impl Fn(B) -> usize,
    ) -> Vec<(usize, usize)> {
        r.iter().map(|&(x, y)| (a(x), b(y))).collect()
    }
    let places = f
        .places
        .iter()
        .map(|p| WPlace {
            root: p.root.index(),
            parent: p.parent.map(PlaceId::index),
            steps: p.steps.clone(),
            wildcard: p.is_wildcard(),
            one_place: p.is_one_place(),
        })
        .collect();
    let caps = f
        .performs_at
        .iter()
        .map(|&(_, c)| c.index() + 1)
        .chain(f.footprint.iter().map(|&(c, _)| c.index() + 1))
        .max()
        .unwrap_or(0);
    let node = |n: NodeId| n.index();
    let place = |p: PlaceId| p.index();
    let var = |v: VarId| v.index();
    WFacts {
        places,
        nodes: f.nodes.len(),
        vars: f.vars.len(),
        roots: f.roots.len(),
        caps,
        points_into: pairs(&f.points_into, var, place),
        mutates_at: pairs(&f.mutates_at, node, place),
        performs_at: pairs(&f.performs_at, node, |c: weft_facts::CapId| c.index()),
        footprint: pairs(&f.footprint, |c: weft_facts::CapId| c.index(), place),
        lends_mut: pairs(&f.lends_mut, node, place),
        writes_via: pairs(&f.writes_via, node, var),
        owner: pairs(&f.owner, place, var),
        moved_at: pairs(&f.moved_at, var, node),
        scope_end: pairs(&f.scope_end, var, node),
        unwound_at: pairs(&f.unwound_at, var, node),
        releases_at: pairs(&f.releases_at, node, place),
        moved_part: pairs(&f.moved_part, place, node),
    }
}

/// Groups a `(var, node)` relation by variable.
fn by_var(rel: &[(VarId, NodeId)]) -> BTreeMap<VarId, Vec<NodeId>> {
    let mut m: BTreeMap<VarId, Vec<NodeId>> = BTreeMap::new();
    for &(v, n) in rel {
        m.entry(v).or_default().push(n);
    }
    m
}

/// The place facts of a function are not well formed, so the checker cannot
/// run on them ([`try_check`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IllFormedFacts {
    /// The function name.
    pub function: String,
}

impl std::fmt::Display for IllFormedFacts {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            out,
            "the place facts of `{}` are not well formed",
            self.function
        )
    }
}

impl std::error::Error for IllFormedFacts {}

/// The message of the `expect` in [`check`] and [`check_counted`].
const WELL_FORMED: &str = "the facts of weft-sema are well formed; use try_check for other facts";

/// Runs every rule of the spec on one function.
///
/// # Panics
///
/// If the place facts of `f` are not well formed (see [`try_check`]). The
/// fact generator of `weft-sema` makes each parent place before its children,
/// with the same root and the steps of the parent plus one step. The driver
/// (`weft check`) calls [`try_check`] and reports the error.
pub fn check(f: &FnFacts) -> Report {
    check_counted(f).0
}

/// Runs every rule of the spec on one function, and counts the work.
///
/// # Panics
///
/// As [`check`].
pub fn check_counted(f: &FnFacts) -> (Report, Work) {
    try_check_counted(f).expect(WELL_FORMED)
}

/// Runs every rule of the spec on one function.
///
/// Returns an error if the
/// place facts of `f` are not well formed (`w0301::s_wf`: each parent place
/// comes before its children, with the same root and the steps of the parent
/// plus one step; one root place for each root; each index is in range).
pub fn try_check(f: &FnFacts) -> Result<Report, IllFormedFacts> {
    try_check_counted(f).map(|(r, _)| r)
}

/// As [`try_check`], and counts the work.
pub fn try_check_counted(f: &FnFacts) -> Result<(Report, Work), IllFormedFacts> {
    let Some(cx) = Ctx::new(f) else {
        return Err(IllFormedFacts {
            function: f.name.clone(),
        });
    };
    let mut r = Report::default();
    let rebound = by_var(&f.rebound_at);
    let uses = by_var(&f.uses);

    invalidation(&cx, &rebound, &uses, &mut r);
    // W0302, W0304, W0501, W0502, W0503, W0601, W0602, W0604: verified code.
    let flow = crate::flows::check(f, &cx.rank, &mut r.violations);
    cx.searches
        .set(cx.searches.get().saturating_add(flow.searches));
    cx.part_nodes
        .set(cx.part_nodes.get().saturating_add(flow.region));
    effects(&cx, &mut r.violations);
    args(&cx, &mut r.violations);
    root_bodies(&cx, &mut r.violations);
    tasks(&cx, &mut r);
    let work = Work {
        overlaps: cx.overlaps_calls.get(),
        searches: cx.searches.get(),
        part_nodes: cx.part_nodes.get(),
        shared: cx.shared.get(),
        region_nodes: cx.region_nodes.get(),
    };
    Ok((r, work))
}

/// `invalidated_at(R, P)` of the checker on `f`: the gen sets of W0301.
///
/// For each reference, the gen nodes are the witnesses of the verified
/// indexes (`W0301::witnesses`) that count by the verified gen decision
/// (`w0301::counts`, `pick`). This is the decision of `invalidation`.
/// `invalidation` gets the witnesses of a reference in its region only
/// when the reference has many candidates, and it skips a reference with
/// no use. Here each reference gets all its witnesses, so the result is the
/// full relation. Each witness that `invalidation` uses is in it.
///
/// The proof certificate ([`crate::proof`]) gives this relation to the
/// mirror builder, so the mirror has the gen sets of the checker, not those
/// of the spec.
///
/// # Errors
///
/// If the place facts of `f` are not well formed, as [`try_check`].
pub fn invalidated_at(f: &FnFacts) -> Result<BTreeSet<(VarId, NodeId)>, IllFormedFacts> {
    let Some(cx) = Ctx::new(f) else {
        return Err(IllFormedFacts {
            function: f.name.clone(),
        });
    };
    let mut paths: BTreeMap<VarId, Paths> = BTreeMap::new();
    for &(v, p) in &f.points_into {
        let root = f.place(p).root;
        paths.entry(v).or_default().entry(root).or_default().push(p);
    }
    let mut via: BTreeMap<VarId, BTreeSet<NodeId>> = BTreeMap::new();
    for &(p, v) in &f.writes_via {
        via.entry(v).or_default().insert(p);
    }
    let mut out = BTreeSet::new();
    for (&v, ps) in &paths {
        let via_v = via.get(&v);
        for w in witnesses(&cx, ps) {
            if pick(&w, via_v).is_some() {
                out.insert((v, NodeId(u32::try_from(w.node).unwrap_or(u32::MAX))));
            }
        }
    }
    Ok(out)
}

/// The verified W0301 indexes of `f` (`weft_verified::w0301::W0301`).
///
/// They are built on the mirror of the input relations that
/// `invalidated_at` of the spec reads. The proof certificate ([`crate::proof`]) gives them to
/// `weft_verified::glue::gens_exact`, which compares the gen sets of the
/// checker with the rule of the spec.
///
/// # Errors
///
/// If the place facts of `f` are not well formed, as [`try_check`].
pub fn gen_index(f: &FnFacts) -> Result<W0301, IllFormedFacts> {
    W0301::new(mirror(f)).ok_or_else(|| IllFormedFacts {
        function: f.name.clone(),
    })
}

/// The places of a reference, grouped by root, in the order of `points_into`.
type Paths = BTreeMap<RootId, Vec<PlaceId>>;

/// The witnesses of `invalidated_at(R, P)` for a reference `R` that points
/// into the places `ps`: each node that can invalidate the reference, in the
/// order of the nodes. A node invalidates the reference if it mutates a place,
/// gives a place to a function value (`lends_mut`) or frees a place
/// (`frees_at`). Each of these needs a place of `ps` with the same root, so
/// only the nodes that change a root of `ps` can be witnesses (`changers`).
/// Of the mutations and of the lends, the first change that invalidates
/// counts, with the first place of `ps` that it invalidates. Of the lend and
/// the frees, the least cause counts. A mutation is less than the other
/// causes, so it is the witness of the node, except at a node with
/// `writes_via(P, R)` ([`pick`]).
fn witnesses(cx: &Ctx<'_>, ps: &Paths) -> Vec<NodeWitness> {
    let mut calls = 0;
    let out = cx.w.witnesses(&flat(ps), &mut calls);
    cx.overlaps_calls.set(cx.overlaps_calls.get() + calls);
    out
}

/// The places of `ps` in one list, root by root.
fn flat(ps: &Paths) -> Vec<usize> {
    ps.values().flatten().map(|p| p.index()).collect()
}

/// The count of the candidate witnesses of a reference that points into the
/// places `ps`: the sum of the counts of the changers of each root of `ps`.
fn candidates(cx: &Ctx<'_>, ps: &Paths) -> usize {
    ps.keys().map(|rt| cx.w.changers(rt.index()).len()).sum()
}

/// The witnesses of [`witnesses`] at the nodes `nodes` only, in the order of
/// the nodes. `nodes` is in the order of the nodes, with no node two times.
fn witnesses_at(cx: &Ctx<'_>, ps: &Paths, nodes: &[usize]) -> Vec<NodeWitness> {
    let mut calls = 0;
    let out = cx.w.witnesses_at(&flat(ps), nodes, &mut calls);
    cx.overlaps_calls.set(cx.overlaps_calls.get() + calls);
    out
}

/// The witness of a node for a reference: its mutation, or its other cause at
/// a node in `via`, where a mutation does not count (`writes_via(P, R)`).
fn pick(w: &NodeWitness, via: Option<&BTreeSet<NodeId>>) -> Option<(PlaceId, Cause)> {
    let id = NodeId(u32::try_from(w.node).unwrap_or(u32::MAX));
    let via = via.is_some_and(|ns| ns.contains(&id));
    // The gen decision is the verified one (`w0301::thm_gen_set`).
    if !w0301::counts(w, via) {
        return None;
    }
    match (w.mutation, w.other) {
        (Some((p, m)), _) if !via => Some((place_id(p), Cause::Mutation(place_id(m)))),
        (_, Some((p, c))) => Some((place_id(p), cause(c))),
        _ => None,
    }
}

/// The gen nodes that some references share: the witness nodes of the
/// references into one list of places, or into more lists with the same
/// witness nodes.
struct GenSet {
    /// The gen nodes, in the order of the nodes.
    nodes: Vec<usize>,
    /// The least rank of a gen node.
    low: Option<usize>,
    /// The nodes of the parts of the searches of these gen nodes.
    spent: u64,
    /// The search of these gen nodes in the whole graph, with no kill node.
    whole: Option<Whole>,
}

/// The least count of candidate witnesses for which a reference gets the
/// witnesses in its region only ([`Ctx::region`]). With fewer candidates, the
/// witnesses of all candidates cost little, and references with the same
/// places share them.
const REGION_MIN: usize = 32;

/// The index in `sets` of the gen set with the witness nodes of `all`. A new
/// list of nodes gets a new gen set.
fn gen_set(
    cx: &Ctx<'_>,
    sets: &mut Vec<GenSet>,
    set_of: &mut BTreeMap<Vec<usize>, usize>,
    all: &[NodeWitness],
) -> usize {
    let nodes: Vec<usize> = all.iter().map(|w| w.node).collect();
    *set_of.entry(nodes).or_insert_with_key(|nodes| {
        sets.push(GenSet {
            low: cx.low(nodes),
            nodes: nodes.clone(),
            spent: 0,
            whole: None,
        });
        sets.len() - 1
    })
}

/// W0301: `error(R, P)`.
///
/// References that point into the same places share their witnesses
/// ([`witnesses`]). Each reference with a witness has a search in the part of
/// the graph that can reach its uses from a witness ([`Ctx::reach`]).
///
/// References with the same witness nodes also share a search in the whole
/// graph with no kill node ([`Ctx::whole`]), when their parts have cost as
/// much as the graph. A reference with no kill node in the result has the
/// result of that search: a path from a gen node in the result has only nodes
/// in the result, so no kill node stops it. Thus the shared search costs at
/// most as much as the parts before it, and many references that a node
/// invalidates, with uses after it, cost about as much as one.
fn invalidation(
    cx: &Ctx<'_>,
    rebound: &BTreeMap<VarId, Vec<NodeId>>,
    uses: &BTreeMap<VarId, Vec<NodeId>>,
    r: &mut Report,
) {
    let f = cx.f;
    let mut paths: BTreeMap<VarId, Paths> = BTreeMap::new();
    for &(v, p) in &f.points_into {
        let root = f.place(p).root;
        paths.entry(v).or_default().entry(root).or_default().push(p);
    }
    let mut via: BTreeMap<VarId, BTreeSet<NodeId>> = BTreeMap::new();
    for &(p, v) in &f.writes_via {
        via.entry(v).or_default().insert(p);
    }
    let size = u64::try_from(cx.n()).unwrap_or(u64::MAX);
    // The witnesses of each list of places, with the index of their gen set.
    let mut shared: BTreeMap<&Paths, (Vec<NodeWitness>, usize)> = BTreeMap::new();
    let mut sets: Vec<GenSet> = Vec::new();
    let mut set_of: BTreeMap<Vec<usize>, usize> = BTreeMap::new();
    for (&v, ps) in &paths {
        let Some(used) = uses.get(&v) else { continue };
        let kill = rebound.get(&v).map_or(&[][..], Vec::as_slice);
        // A reference with many candidate witnesses and a small region (a
        // temporary in a long function) gets the witnesses in its region
        // only. A gen node outside the region reaches no use, so the result
        // and the evidence are the same, but the work is the size of the
        // region, not the count of the candidates (a chain of calls of a
        // function value, where each call gives a place of one root).
        let own_region = if shared.contains_key(ps) {
            None
        } else {
            let budget = candidates(cx, ps);
            (budget > REGION_MIN)
                .then(|| cx.region(kill, used, budget))
                .flatten()
        };
        // The witnesses of the reference in its own region.
        let region_all: Vec<NodeWitness>;
        let (all, set): (&[NodeWitness], usize) = if let Some(region) = own_region {
            let nodes: Vec<usize> = region
                .into_iter()
                .filter(|&q| cx.changes_root_of(q, ps))
                .collect();
            region_all = witnesses_at(cx, ps, &nodes);
            let set = gen_set(cx, &mut sets, &mut set_of, &region_all);
            (&region_all, set)
        } else {
            let (all, set) = shared.entry(ps).or_insert_with(|| {
                let all = witnesses(cx, ps);
                let set = gen_set(cx, &mut sets, &mut set_of, &all);
                (all, set)
            });
            (all, *set)
        };
        if all.is_empty() {
            continue;
        }
        let via_v = via.get(&v);
        // A node in `via` with a mutation only is no gen node here.
        let skips = via_v.is_some_and(|ns| {
            ns.iter().any(|n| {
                let k = all.binary_search_by_key(&n.index(), |w| w.node);
                k.is_ok_and(|k| pick(&all[k], via_v).is_none())
            })
        });
        // The gen nodes of the reference: all the witnesses, or those that
        // count here.
        let own: Vec<NodeWitness> = if skips {
            all.iter()
                .copied()
                .filter(|w| pick(w, via_v).is_some())
                .collect()
        } else {
            Vec::new()
        };
        let gens: &[NodeWitness] = if skips { &own } else { all };
        let reached = if skips {
            let nodes: Vec<usize> = own.iter().map(|w| w.node).collect();
            cx.reach(&nodes, kill, used, true)
        } else {
            let gs = &mut sets[set];
            let whole = gs
                .whole
                .as_ref()
                .filter(|w| kill.iter().all(|k| !w.reached[k.index()]));
            if let Some(w) = whole {
                used.iter()
                    .map(|u| (w.reached[u.index()], w.first[u.index()]))
                    .collect()
            } else {
                let before = cx.part_nodes.get();
                let reached = cx.reach_from(&gs.nodes, gs.low, kill, used, true);
                gs.spent = gs
                    .spent
                    .saturating_add(cx.part_nodes.get().saturating_sub(before));
                if gs.whole.is_none() && gs.spent >= size {
                    gs.whole = Some(cx.whole(&gs.nodes));
                }
                reached
            }
        };
        for (&u, &(bad, first)) in used.iter().zip(&reached) {
            if !bad {
                continue;
            }
            r.violations.error.insert((v, u));
            // Evidence: the first invalidation that reaches the use on its own.
            let first = first.and_then(|k| gens.get(k));
            if let Some((w, (path, cause))) = first.and_then(|w| pick(w, via_v).map(|c| (w, c))) {
                r.invalidations.push(Invalidation {
                    var: v,
                    path,
                    at: NodeId(u32::try_from(w.node).unwrap_or(u32::MAX)),
                    cause,
                    used_at: u,
                });
            }
        }
    }
}

/// W0702, W0703, W0402, W0312, W0801.
fn effects(cx: &Ctx<'_>, out: &mut Violations) {
    let f = cx.f;
    let declared: BTreeSet<&str> = f.declared_effect.iter().map(String::as_str).collect();
    for i in 0..cx.n() {
        let node = NodeId(u32::try_from(i).unwrap_or(u32::MAX));
        for m in cx.muts(i) {
            if f.has_signature
                && f.param_rooted(m)
                && !f.declared_mut.iter().any(|&d| cx.within(m, d))
            {
                out.unauthorized_mut.insert((node, m));
            }
            if f.shared_root.iter().any(|&s| cx.within(m, s)) {
                out.shared_mutation.insert((node, m));
            }
        }
    }
    // W0702: the verified row check (`eff_rows::row_outside`, L5).
    if f.has_signature {
        let mut ids = EffectIds::default();
        let row = ids.row(declared.iter().copied());
        let performs = ids.row(f.escapes_at.iter().map(|(_, e)| e.as_str()));
        for j in eff_rows::row_outside(&row, &performs) {
            if let Some(x) = f.escapes_at.get(j) {
                out.unauthorized_effect.insert(x.clone());
            }
        }
    }
    let mut args: BTreeMap<NodeId, Vec<(PlaceId, u32)>> = BTreeMap::new();
    for &(q, a, j) in &f.call_arg {
        args.entry(q).or_default().push((a, j));
    }
    for &(p, m, i) in &f.call_mut {
        for &(a, j) in args.get(&p).map_or(&[][..], Vec::as_slice) {
            if i != j && cx.overlaps(m, a) {
                out.alias_conflict.insert((p, m, a));
            }
        }
    }
    if f.library {
        let std_names: BTreeSet<&str> = f.std_effects.iter().map(String::as_str).collect();
        for (i, h) in f.handlers.iter().enumerate() {
            let id = HandlerId(u32::try_from(i).unwrap_or(u32::MAX));
            // A root handler of `sim.run` forwards its effect, and so does a
            // handler whose clause performs the effect again.
            let forwards = h.sim_root
                || f.clause_performs
                    .iter()
                    .any(|(g, e)| *g == id && *e == h.effect);
            if std_names.contains(h.effect.as_str()) && !forwards {
                out.root_handler_in_lib.insert(id);
            }
        }
    }
}

/// W0203, W0406, W0705: the arguments of calls, and the receiving positions
/// of function values (ADR 0014). W0204, W0605: the references
/// that a returned value or a place field gets.
fn args(cx: &Ctx<'_>, out: &mut Violations) {
    let f = cx.f;
    // W0203: `arg_outside(P, I, A)`.
    let mut stated: BTreeMap<(NodeId, u32), Vec<PlaceId>> = BTreeMap::new();
    for &(p, i, d) in &f.param_in {
        stated.entry((p, i)).or_default().push(d);
    }
    for &(p, i, a) in &f.arg_at {
        let ds = stated.get(&(p, i)).map_or(&[][..], Vec::as_slice);
        if !ds.iter().any(|&d| cx.inside_stated(a, d)) {
            out.arg_outside.insert((p, i, a));
        }
    }
    // W0204, W0605: `ref_outside(P, A)`.
    let mut stated: BTreeMap<NodeId, Vec<PlaceId>> = BTreeMap::new();
    for &(p, d) in &f.ref_in {
        stated.entry(p).or_default().push(d);
    }
    for &(p, a) in &f.ref_at {
        let ds = stated.get(&p).map_or(&[][..], Vec::as_slice);
        if !ds.iter().any(|&d| cx.inside_stated(a, d)) {
            out.ref_outside.insert((p, a));
        }
    }
    // W0406: `not_uniq(P, I)`. The mode of the argument must be a submode of
    // the mode of the parameter.
    let aliased: BTreeSet<(NodeId, u32)> = f.arg_aliased.iter().copied().collect();
    for &(p, i) in &f.uniq_param {
        let arg = uniqueness(!aliased.contains(&(p, i)));
        if !modes::submode(&arg, &uniqueness(true)) {
            out.not_uniq.insert((p, i));
        }
    }
    // W0705: `arg_effect_outside(P, I, E)` and `flow_effect_outside(P, K, E)`
    // (ADR 0014). The verified row check of each function value (L5): the
    // row is the row of the parameter type or of the receiving position.
    out.arg_effect_outside
        .extend(keyed_outside(&f.param_effect, &f.fn_arg_effect));
    out.flow_effect_outside
        .extend(keyed_outside(&f.flow_effect, &f.fn_flow_effect));
}

/// W0802, W0805, W0803: `sim.run` in a library, and the effects that leave a
/// body that the runtime starts.
fn root_bodies(cx: &Ctx<'_>, out: &mut Violations) {
    let f = cx.f;
    if f.library {
        out.sim_in_lib.extend(f.sim_run_at.iter().copied());
    }
    // W0805, W0803: the verified check of a started body
    // (`eff_rows::started_check`, L5).
    if f.started {
        let mut ids = EffectIds::default();
        let std = ids.row(f.std_effects.iter().map(String::as_str));
        let performs = ids.row(f.escapes_at.iter().map(|(_, e)| e.as_str()));
        let (unhandled, embedded) = eff_rows::started_check(&std, f.no_runtime, &performs);
        for j in unhandled {
            if let Some(x) = f.escapes_at.get(j) {
                out.unhandled_effect.insert(x.clone());
            }
        }
        for j in embedded {
            if let Some(x) = f.escapes_at.get(j) {
                out.embedded_effect.insert(x.clone());
            }
        }
    }
}

/// The numbers of the effect identities for the verified row checks
/// (`weft_verified::eff_rows`). Each identity gets one number.
#[derive(Default)]
struct EffectIds<'a> {
    ids: BTreeMap<&'a str, usize>,
}

impl<'a> EffectIds<'a> {
    /// The numbers of `effects`, in their order.
    fn row(&mut self, effects: impl Iterator<Item = &'a str>) -> Vec<usize> {
        effects
            .map(|e| {
                let n = self.ids.len();
                *self.ids.entry(e).or_insert(n)
            })
            .collect()
    }
}

/// A fact `(P, I, E)` of W0705: a key `(P, I)` and an effect.
type KeyedEffect = (NodeId, u32, String);

/// The facts of `performs` whose effect is not in the row of their key
/// `(P, I)` in `allowed`: the verified `eff_rows::row_outside` for each key
/// (W0705).
fn keyed_outside(allowed: &[KeyedEffect], performs: &[KeyedEffect]) -> Vec<KeyedEffect> {
    let mut rows: BTreeMap<(NodeId, u32), Vec<&str>> = BTreeMap::new();
    for (p, i, e) in allowed {
        rows.entry((*p, *i)).or_default().push(e.as_str());
    }
    let mut units: BTreeMap<(NodeId, u32), Vec<&KeyedEffect>> = BTreeMap::new();
    for x in performs {
        units.entry((x.0, x.1)).or_default().push(x);
    }
    let mut out = Vec::new();
    for (key, xs) in units {
        let mut ids = EffectIds::default();
        let row = ids.row(rows.get(&key).into_iter().flatten().copied());
        let effs = ids.row(xs.iter().map(|x| x.2.as_str()));
        for j in eff_rows::row_outside(&row, &effs) {
            if let Some(x) = xs.get(j) {
                out.push((*x).clone());
            }
        }
    }
    out
}

/// W0405, W0401, W0403 and `stealable(T)`.
fn tasks(cx: &Ctx<'_>, r: &mut Report) {
    let f = cx.f;
    let mut writes: BTreeMap<TaskId, Vec<PlaceId>> = BTreeMap::new();
    let mut reads: BTreeMap<TaskId, Vec<PlaceId>> = BTreeMap::new();
    for &(t, m) in &f.task_writes {
        writes.entry(t).or_default().push(m);
    }
    for &(t, a) in &f.task_reads {
        reads.entry(t).or_default().push(a);
    }
    let mut spawned: BTreeMap<TaskId, Vec<NodeId>> = BTreeMap::new();
    let mut joined: BTreeMap<TaskId, Vec<NodeId>> = BTreeMap::new();
    for &(t, p) in &f.spawned_at {
        spawned.entry(t).or_default().push(p);
    }
    for &(t, p) in &f.joined_at {
        joined.entry(t).or_default().push(p);
    }
    let kept: BTreeSet<(TaskId, PlaceId)> = f.kept.iter().copied().collect();
    let empty: Vec<PlaceId> = Vec::new();
    let overlaps = |m: PlaceId, a: PlaceId| cx.overlaps(m, a);
    // The per-node facts of the verified W0301 core, in the form that the
    // verified W0405 core takes.
    let (muts, lends, frees) = if spawned.is_empty() {
        (Vec::new(), Vec::new(), Vec::new())
    } else {
        let n = cx.n();
        (
            (0..n)
                .map(|i| cx.muts(i).collect())
                .collect::<Vec<Vec<PlaceId>>>(),
            (0..n)
                .map(|i| cx.lends(i).collect())
                .collect::<Vec<Vec<PlaceId>>>(),
            (0..n)
                .map(|i| cx.frees(i).collect())
                .collect::<Vec<Vec<(PlaceId, Cause)>>>(),
        )
    };
    for (&t, sp) in &spawned {
        let gen = cx.mask(sp.iter().copied());
        let kill = cx.mask(joined.get(&t).cloned().unwrap_or_default());
        let tw = writes.get(&t).unwrap_or(&empty);
        let tr = reads.get(&t).unwrap_or(&empty);
        // The verified W0405 of one task: the active nodes (the least
        // fixpoint of `active`) and the first conflict at each of them.
        // A free of a cell that the task keeps is not a conflict (`kept`).
        let is_kept = |m: PlaceId| kept.contains(&(t, m));
        cx.searches.set(cx.searches.get() + 1);
        let hits = task_conflicts(
            &cx.succ, &gen, &kill, &cx.reads, &muts, &lends, &frees, tw, tr, &overlaps, &is_kept,
        );
        for (i, hit) in hits.into_iter().enumerate() {
            let Some(hit) = hit else {
                continue;
            };
            let node = NodeId(u32::try_from(i).unwrap_or(u32::MAX));
            r.violations.task_conflict.insert((t, node));
            r.conflicts.push(Conflict {
                task: t,
                at: node,
                task_place: hit.task_place,
                node_place: hit.node_place,
                task_writes: hit.task_writes,
                free: hit.free,
                lends: hit.lends,
            });
        }
    }

    // The mode of a task is the join of the modes of its captures. A task
    // whose mode does not cross threads is pinned.
    let mut task_modes: BTreeMap<TaskId, Modes> = BTreeMap::new();
    let mut_through: BTreeSet<(TaskId, VarId)> = f.mut_through.iter().copied().collect();
    for &(t, v) in &f.captures {
        let info = f.var(v);
        let writes = mut_through.contains(&(t, v));
        let mode = task_modes.entry(t).or_insert_with(modes::bottom);
        *mode = modes::join(mode, &info.capture_mode(writes));
        if f.tasks[t.index()].kind == TaskKind::Fork {
            // W0401: the captured value crosses to another thread.
            let value = Modes {
                nonportable: info.nonportable,
                ..modes::bottom()
            };
            if !modes::submode(&value, &CROSSES_THREADS) {
                r.violations.nonportable_capture.insert((t, v));
            }
            // W0403: a write through a captured reference needs `uniq`.
            if writes && !modes::submode(&uniqueness(info.uniq), &uniqueness(true)) {
                r.violations.shared_mut_capture.insert((t, v));
            }
        }
    }
    let mut pinned: BTreeSet<TaskId> = task_modes
        .iter()
        .filter(|(_, m)| !modes::submode(m, &CROSSES_THREADS))
        .map(|(&t, _)| t)
        .collect();
    // A task that runs code that the function cannot check is pinned, and so
    // is a task that starts a pinned task (`spawns_in`).
    pinned.extend(f.opaque.iter().copied());
    loop {
        let more: Vec<TaskId> = f
            .spawns_in
            .iter()
            .filter(|(t, u)| pinned.contains(u) && !pinned.contains(t))
            .map(|&(t, _)| t)
            .collect();
        if more.is_empty() {
            break;
        }
        pinned.extend(more);
    }
    for i in 0..f.tasks.len() {
        let t = TaskId(u32::try_from(i).unwrap_or(u32::MAX));
        if !pinned.contains(&t) {
            r.violations.stealable.insert(t);
        }
    }
}
