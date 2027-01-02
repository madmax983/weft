//! The values of the parts with variables of their own (`docs/ir.md` 6.3).
//!
//! `points_into` has no node: a variable points into each place that one of
//! its values points into. So one `H` variable for each part collects the
//! places of every value that the part gets, and a reference in an old value
//! makes a later use of the part invalid (a false positive). This module
//! gives each value of a part a variable of its own, as the part holders of
//! the old lowering did:
//!
//! - A *version* of the part is a variable for the values with one set of
//!   places (the places of the new value at a write). Two writes with the
//!   same places use one version.
//! - The templates use the variable of the part (the *placeholder*, the
//!   first version) in `uses`, `rebound_at`, `scope_end` and `unwound_at`,
//!   and give the places of the values to this module (a new value, or a
//!   weak definition through a pointer).
//! - [`Holders::finish`] gives each version the places of its values, and
//!   changes the facts of the placeholder: a `uses` goes to each version
//!   that is *current* at the node, the other facts go to each version.
//! - A version is current at a node if the state of the analysis before the
//!   node lets the part hold one of the places of the version. At each node
//!   where a version is not current, it gets `rebound_at`: an old value that
//!   a branch replaced does not carry its invalid state to the join.
//!
//! A version that is current where the part holds one of its places is used
//! there, and nothing but a new value of the part (or of a part above it)
//! rebinds it while the part holds the value. So each reference that the
//! part can hold at a use is in a version that the node uses and that is
//! invalid if the reference is.
//!
//! A heap slot (`docs/ir.md` 6.6: a place that no local of the component
//! owns, behind a reference parameter or in a place of a caller, that gets
//! references) gets variables in the same way (stage F10.1, hole H-A of the
//! review of stage F10). The state of the analysis gives the places that
//! each slot can hold before each node (`State::behind`). A version of a
//! slot is a variable for the places of the slot that overlap. It is current
//! at a node where the slot can hold one of its places, and it gets
//! `rebound_at` at each other node: before the store, a change of the
//! referent does not make the version invalid. A read of a place of the slot
//! (an access through it, a copy of a reference out of it, a read through a
//! chain of references) uses the slot ([`Holders::slot_vars`]), and the use
//! goes to the current versions. So a reference that a body stores behind
//! `out`, then reads back after its referent changes, is W0301.

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};

use weft_facts::{FnFacts, NodeId, PlaceId, Span, StepKind, VarId, VarInfo, VarKind};

use crate::analysis::{Key, PathStep, State};

/// A part with a variable of its own.
#[derive(Clone, Debug)]
struct Part {
    /// The key of the local.
    key: Key,
    /// The move path of the part.
    steps: Vec<PathStep>,
    /// The parts of the local below this part that have variables of their
    /// own, relative to this part: their places are not places of this
    /// part.
    deeper: Vec<Vec<PathStep>>,
    /// The placeholder: the variable that the templates use.
    var: VarId,
    /// The part is a whole local (track P stage P1). Its versions are
    /// current where a definition reaches on the edges of the facts, not
    /// where the state of the analysis lets the local hold their places.
    whole: bool,
    /// The part is a whole local that is a list ([`Holders::mark_lists`]):
    /// a store into it can start a version of its own
    /// ([`Holders::split_weak`]).
    list: bool,
}

/// A heap slot with a variable of its own (see the module comment).
#[derive(Clone, Debug)]
struct Slot {
    /// The place of the slot: its key in `State::behind`.
    key: PlaceId,
    /// The placeholder: the variable that the templates use.
    var: VarId,
    /// The places that the slot can hold at each node: the value of a place
    /// field that the caller gives ([`Holders::entry_slot`]).
    entry: BTreeSet<PlaceId>,
    /// The entry nodes of the bodies where a caller gives that value.
    entry_at: Vec<NodeId>,
    /// A slot behind a reference parameter from the entry on
    /// ([`Holders::param_slot`]): the nodes that give the whole slot a new
    /// value.
    param: Option<BTreeSet<NodeId>>,
}

/// The most versions of a whole local (track P stage P1). A local with more
/// values keeps one variable.
const WHOLE_VERSIONS: usize = 8;

/// True if fact place `a` is at or below `b`.
fn at_or_below(facts: &FnFacts, a: PlaceId, b: PlaceId) -> bool {
    let mut cur = Some(a);
    while let Some(c) = cur {
        if c == b {
            return true;
        }
        cur = facts.places.get(c.index()).and_then(|i| i.parent);
    }
    false
}

/// True if fact places `a` and `b` overlap: one is at or below the other. A
/// place below a wildcard place counts as the base of the wildcard place (the
/// rule of the heap slots of the analysis, `stored_at`).
fn overlap(facts: &FnFacts, a: PlaceId, b: PlaceId) -> bool {
    let norm = |p: PlaceId| facts.wild_base(p).unwrap_or(p);
    let (a, b) = (norm(a), norm(b));
    at_or_below(facts, a, b) || at_or_below(facts, b, a)
}

/// What reads a place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reader {
    /// An instruction of the body: it reads the place, and not a part of it. A
    /// `!Move` struct has no copy, so a read of the struct (the length of a
    /// list, a borrow) does not read its place fields.
    Body,
    /// A callee: its summary can name the struct for a read of a field.
    Callee,
}

/// True if a read of `q` by `by` can read place field `f`: `q` is at or below
/// the field, or `q` stands for more than one place and the field can be one
/// of them.
fn reads_field(facts: &FnFacts, f: PlaceId, q: PlaceId, by: Reader) -> bool {
    match (by, facts.wild_base(q)) {
        (Reader::Callee, _) | (_, Some(_)) => overlap(facts, f, q),
        (Reader::Body, None) => at_or_below(facts, q, facts.wild_base(f).unwrap_or(f)),
    }
}

/// A version of a part.
#[derive(Clone, Debug)]
struct Version {
    /// The places of the new values that use this version.
    key: BTreeSet<PlaceId>,
    /// Each place that a value of the version can point into.
    all: BTreeSet<PlaceId>,
    /// The variable.
    var: VarId,
    /// The nodes that give the part a value of this version (a whole
    /// local only).
    defs: BTreeSet<NodeId>,
    /// The version can be current at each node (a whole local only: a
    /// value that a template gave with no node).
    always: bool,
}

/// What a template gives to a part.
#[derive(Clone, Debug)]
enum Event {
    /// A new value with the places `refs` (at node `n`, for a whole local).
    Value {
        n: Option<NodeId>,
        part: usize,
        refs: BTreeSet<PlaceId>,
    },
    /// A weak definition at node `n` (or at no node): the part can hold
    /// `refs` too.
    Add {
        n: Option<NodeId>,
        part: usize,
        refs: BTreeSet<PlaceId>,
    },
}

/// The versions of the parts of one component.
#[derive(Clone, Debug, Default)]
pub struct Holders {
    /// The parts.
    parts: Vec<Part>,
    /// The part of each placeholder.
    by_var: HashMap<VarId, usize>,
    /// The events, in the order of the templates.
    events: Vec<Event>,
    /// For each node: the places that each part that is not a whole local
    /// can hold before the node, in the order of [`Holders::partial`]. The
    /// versions of a whole local do not use the state (track P stage P1),
    /// so a whole local has no entry: with one entry for each local, the
    /// work grows with the product of the locals and the nodes.
    before: BTreeMap<NodeId, Vec<BTreeSet<PlaceId>>>,
    /// The parts that are not whole locals, in the order of
    /// [`Holders::parts`].
    partial: Vec<usize>,
    /// For each part: its position in [`Holders::partial`], if it is not a
    /// whole local.
    pos: Vec<Option<usize>>,
    /// The heap slots, in the order that the states show them.
    slots: Vec<Slot>,
    /// The slot of each place of a slot.
    slot_of: HashMap<PlaceId, usize>,
    /// For each node: the places that each slot can hold before the node, in
    /// the order of [`Holders::slots`]. A slot after the end of the list
    /// holds nothing there.
    slot_before: BTreeMap<NodeId, Vec<BTreeSet<PlaceId>>>,
    /// The node of each value that a callee holds, with its call node
    /// (`super::generic::copy_held`, follow-up F20.2).
    held: Vec<(NodeId, NodeId)>,
    /// The `points_into` facts of the placeholders of whole locals that
    /// [`Holders::value_at`] also writes at once: the code that runs before
    /// [`Holders::finish`] sees all places of the local. `finish` takes them
    /// out again.
    echo: Vec<(VarId, PlaceId)>,
    /// The place fields in lists and in `Rc` objects, with their variables
    /// ([`Holders::unset_field`]).
    unset: Vec<(PlaceId, VarId)>,
}

/// The versions of one part, as [`Holders::finish`] makes them: what the
/// fact oracle of the interpreter needs to find the value of each version
/// at run time (`docs/ir.md` 8.5).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PartVersions {
    /// The key of the local.
    pub key: Key,
    /// The move path of the part.
    pub steps: Vec<PathStep>,
    /// The parts below this part that have variables of their own, relative
    /// to this part.
    pub deeper: Vec<Vec<PathStep>>,
    /// The variables of the versions. A part with no version keeps its
    /// placeholder.
    pub vars: Vec<VarId>,
    /// The first store into a list with a version of its own
    /// (`Holders::first_stores`): the store node, the variable of the
    /// version and the stored reference that the version copies there.
    pub first: Option<(NodeId, VarId, VarId)>,
}

/// The first store into a list with a version of its own
/// ([`Holders::first_stores`]).
#[derive(Clone, Copy, Debug)]
struct First {
    /// The store node.
    n: NodeId,
    /// The stored reference.
    src: VarId,
}

/// The version of a first store ([`Holders::split_weak`]).
#[derive(Clone, Copy, Debug)]
struct Split {
    /// The store node.
    n: NodeId,
    /// The index of the version in the versions of the part.
    version: usize,
    /// The stored reference.
    src: VarId,
}

/// A slot behind a reference parameter ([`Holders::param_slot`]).
struct ParamSlot {
    /// The place of the slot.
    key: PlaceId,
    /// The nodes that read the references in the slot.
    uses: BTreeSet<NodeId>,
    /// The nodes that give the whole slot a new value.
    replaced: BTreeSet<NodeId>,
}

/// What the heap slots of a body hold.
pub struct SlotHolds {
    /// For each node: the places that the body can have put into each slot
    /// before the node (not the value that a caller gives the slot).
    before: BTreeMap<NodeId, Vec<BTreeSet<PlaceId>>>,
    /// The slots behind the reference parameters.
    param: Vec<ParamSlot>,
    /// For each slot of `SlotHolds::before`: the nodes that give the whole
    /// slot a new value, if the body knows them.
    replaced: Vec<BTreeSet<NodeId>>,
    /// The parts of locals after the heap slots of `SlotHolds::before`: the
    /// key of the local of each ([`Holders::clause_holds`]).
    locals: Vec<Key>,
    /// The variable of each entry of `SlotHolds::before`, before
    /// [`Holders::finish`] makes its versions.
    vars: Vec<VarId>,
}

/// The nodes that a path from a node of `from` reaches with no node of `stop`
/// before it.
fn reach(facts: &FnFacts, from: &[NodeId], stop: &BTreeSet<NodeId>) -> BTreeSet<NodeId> {
    let mut succs: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succs.entry(a).or_default().push(b);
    }
    let mut seen = BTreeSet::new();
    let mut work: Vec<NodeId> = from.to_vec();
    while let Some(n) = work.pop() {
        if stop.contains(&n) {
            continue;
        }
        for &q in succs.get(&n).into_iter().flatten() {
            if seen.insert(q) {
                work.push(q);
            }
        }
    }
    seen
}

/// True if a change of the first place makes a reference to the second place
/// invalid.
type Hit<'a> = &'a dyn Fn(PlaceId, PlaceId) -> bool;

impl SlotHolds {
    /// Whether the body puts a reference into a heap slot.
    pub fn any(&self) -> bool {
        self.before.values().flatten().any(|held| !held.is_empty())
    }

    /// The key of the local of entry `i` of `SlotHolds::before`, if it is
    /// a part of a local.
    fn local(&self, i: usize) -> Option<Key> {
        self.locals
            .get(i.checked_sub(self.replaced.len())?)
            .copied()
    }

    /// The variable of entry `i` of `SlotHolds::before`.
    pub fn var(&self, i: usize) -> Option<VarId> {
        self.vars.get(i).copied()
    }

    /// The references in each slot before a node of `at`, but not in the parts
    /// of the locals that `skip` has.
    pub fn held(&self, at: &[NodeId], skip: &dyn Fn(Key) -> bool) -> BTreeSet<(usize, PlaceId)> {
        at.iter()
            .filter_map(|n| self.before.get(n))
            .flat_map(|c| c.iter().enumerate())
            .filter(|(i, _)| self.local(*i).is_none_or(|k| !skip(k)))
            .flat_map(|(i, held)| held.iter().map(move |&r| (i, r)))
            .collect()
    }

    /// Whether slot `i` can hold reference `r` before node `n`.
    pub fn holds(&self, n: NodeId, i: usize, r: PlaceId) -> bool {
        let c = self.before.get(&n).and_then(|c| c.get(i));
        c.is_some_and(|held| held.contains(&r))
    }

    /// The references that the body leaves in a heap slot at a node of
    /// `returns` and that a change of `changes` can make invalid after the
    /// body puts them there (the part `stale` of a summary, hole hunt round
    /// 19). The parts of the locals that `skip` has do not count.
    pub fn stale(
        &self,
        facts: &FnFacts,
        returns: &[NodeId],
        changes: &[(NodeId, PlaceId)],
        skip: &dyn Fn(Key) -> bool,
    ) -> BTreeSet<PlaceId> {
        let all = self.stale_slots(facts, returns, changes, skip);
        all.into_iter().map(|x| x.1).collect()
    }

    /// The references of [`SlotHolds::stale`], each with its slot.
    pub fn stale_slots(
        &self,
        facts: &FnFacts,
        returns: &[NodeId],
        changes: &[(NodeId, PlaceId)],
        skip: &dyn Fn(Key) -> bool,
    ) -> BTreeSet<(usize, PlaceId)> {
        let hit = |m, r| crate::analysis::apply::may_invalidate(facts, m, r);
        self.reached_slots(facts, returns, (changes, &hit), skip)
    }

    /// The roots of `ends` (a local that ends at a node) that a slot of
    /// [`SlotHolds::held`] still points into at a node of `returns`: the
    /// reference is there when the local ends (hole hunt round 42).
    pub fn ended(
        &self,
        facts: &FnFacts,
        returns: &[NodeId],
        ends: &[(NodeId, PlaceId)],
        skip: &dyn Fn(Key) -> bool,
    ) -> BTreeSet<PlaceId> {
        let root = |q: PlaceId| facts.place(q).root;
        let hit = |m, r| root(m) == root(r);
        let left: BTreeSet<_> = self
            .reached_slots(facts, returns, (ends, &hit), skip)
            .into_iter()
            .map(|x| root(x.1))
            .collect();
        let all = ends.iter().map(|x| x.1);
        all.filter(|&q| left.contains(&root(q))).collect()
    }

    /// The references that a slot holds at a node of `returns`, and at each
    /// node of a path from a change `(n, m)` of `changes` that hits the
    /// reference.
    fn reached_slots(
        &self,
        facts: &FnFacts,
        returns: &[NodeId],
        (changes, hit): (&[(NodeId, PlaceId)], Hit<'_>),
        skip: &dyn Fn(Key) -> bool,
    ) -> BTreeSet<(usize, PlaceId)> {
        let mut out = BTreeSet::new();
        let left = self.held(returns, skip);
        if left.is_empty() || changes.is_empty() {
            return out;
        }
        let mut succs: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
        for &(a, b) in &facts.cfg_edge {
            succs.entry(a).or_default().push(b);
        }
        let mut seen: BTreeSet<NodeId> = BTreeSet::new();
        for (i, r) in left {
            // The slot holds the reference before the node. A node with no
            // record can hold it.
            let holds = |n: NodeId| {
                self.before
                    .get(&n)
                    .is_none_or(|c| c.get(i).is_some_and(|held| held.contains(&r)))
            };
            seen.clear();
            let mut work: Vec<NodeId> = changes
                .iter()
                .filter(|&&(_, m)| hit(m, r))
                .map(|c| c.0)
                .collect();
            while let Some(n) = work.pop() {
                for &q in succs.get(&n).into_iter().flatten() {
                    if holds(q) && seen.insert(q) {
                        work.push(q);
                    }
                }
            }
            if returns.iter().any(|n| seen.contains(n)) {
                out.insert((i, r));
            }
        }
        out
    }

    /// The references that the body leaves in a heap slot at a node of
    /// `returns` and that a change of `changes` makes invalid if the body runs
    /// one more time (the part `stale_again` of a summary, hole hunt round
    /// 19): no node of the second run gives the slot a new value first, and
    /// the slot can still hold the reference at the end. `entry` has the
    /// entry nodes.
    pub fn stale_again(
        &self,
        facts: &FnFacts,
        entry: &[NodeId],
        returns: &[NodeId],
        changes: &[(NodeId, PlaceId)],
    ) -> BTreeSet<PlaceId> {
        let mut out = BTreeSet::new();
        if changes.is_empty() {
            return out;
        }
        let none = BTreeSet::new();
        for i in 0..self.replaced.len() {
            let refs: BTreeSet<PlaceId> = returns
                .iter()
                .filter_map(|n| self.before.get(n)?.get(i))
                .flatten()
                .copied()
                .collect();
            if refs.is_empty() {
                continue;
            }
            let replaced = self.replaced.get(i).unwrap_or(&none);
            let mut old = reach(facts, entry, replaced);
            old.extend(entry);
            let kept: Vec<PlaceId> = changes
                .iter()
                .filter(|&&(n, _)| old.contains(&n) && !replaced.contains(&n))
                .filter(|&&(n, _)| {
                    let after = reach(facts, &[n], replaced);
                    returns.iter().any(|r| *r == n || after.contains(r))
                })
                .map(|x| x.1)
                .collect();
            out.extend(refs.into_iter().filter(|&r| {
                kept.iter()
                    .any(|&m| crate::analysis::apply::may_invalidate(facts, m, r))
            }));
        }
        out
    }

    /// For each node of `at`: the references that the body has in a heap slot
    /// across the node and still leaves there at a node of `returns`. Code
    /// that runs at the node must not make them invalid (`Run::kept`).
    pub fn left(
        &self,
        facts: &FnFacts,
        returns: &[NodeId],
        at: &BTreeSet<NodeId>,
    ) -> BTreeMap<NodeId, BTreeSet<PlaceId>> {
        let mut out: BTreeMap<NodeId, BTreeSet<PlaceId>> = BTreeMap::new();
        let mut preds: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
        for &(a, b) in &facts.cfg_edge {
            preds.entry(b).or_default().push(a);
        }
        let held = |n: NodeId, i: usize| self.before.get(&n).and_then(|c| c.get(i));
        let slots = self.before.values().map(Vec::len).max().unwrap_or(0);
        for i in 0..slots {
            let refs: BTreeSet<PlaceId> = returns
                .iter()
                .filter_map(|&n| held(n, i))
                .flatten()
                .copied()
                .collect();
            for r in refs {
                let holds = |n: NodeId| {
                    !self.before.contains_key(&n) || held(n, i).is_some_and(|h| h.contains(&r))
                };
                let mut seen: BTreeSet<NodeId> = BTreeSet::new();
                let mut work: Vec<NodeId> = returns.iter().copied().filter(|&n| holds(n)).collect();
                while let Some(n) = work.pop() {
                    for &q in preds.get(&n).into_iter().flatten() {
                        if holds(q) && seen.insert(q) {
                            work.push(q);
                        }
                    }
                }
                for n in seen.intersection(at) {
                    out.entry(*n).or_default().insert(r);
                }
            }
        }
        out
    }

    /// The places behind a reference parameter that the body changes before
    /// it reads references that the caller has behind the same parameter
    /// (the part `self_read` of a summary, hole hunt round 19): such a
    /// reference can point into the place. `calls` has these places of the
    /// callees, at their call nodes. `entry` is the entry node.
    pub fn self_read(
        &self,
        facts: &FnFacts,
        entry: NodeId,
        changes: &[(NodeId, PlaceId)],
        calls: &[(NodeId, PlaceId)],
    ) -> BTreeSet<PlaceId> {
        let mut out = BTreeSet::new();
        // A clause has an entry node of its own: a node that no path from
        // the entry of the body reaches is a node of a clause.
        let mut all = reach(facts, &[entry], &BTreeSet::new());
        all.insert(entry);
        let root = |q: PlaceId| facts.places.get(q.index()).map(|i| i.root);
        for slot in &self.param {
            let of = |rows: &[(NodeId, PlaceId)]| -> Vec<(NodeId, PlaceId)> {
                rows.iter()
                    .filter(|x| root(x.1) == root(slot.key))
                    .copied()
                    .collect()
            };
            let (mine, inner) = (of(changes), of(calls));
            if inner.is_empty() && (mine.is_empty() || slot.uses.is_empty()) {
                continue;
            }
            let mut old = reach(facts, &[entry], &slot.replaced);
            old.insert(entry);
            let old = |n: &NodeId| old.contains(n) || !all.contains(n);
            out.extend(inner.iter().filter(|x| old(&x.0)).map(|x| x.1));
            for (n, m) in mine {
                if old(&n)
                    && !out.contains(&m)
                    && !reach(facts, &[n], &slot.replaced).is_disjoint(&slot.uses)
                {
                    out.insert(m);
                }
            }
        }
        out
    }
}

/// The variables of a heap slot ([`Holders::finish`]): the summary oracle
/// checks that the values that a callee puts there are in the facts of the
/// run node (`docs/ir.md` 8.5).
#[derive(Clone, Debug)]
pub struct SlotVersions {
    /// The fact place of the slot.
    pub key: PlaceId,
    /// The variables of the versions of the slot.
    pub vars: Vec<VarId>,
    /// The versions that a caller gives a value ([`Holders::entry_slot`]):
    /// the entry of the body binds them, as a parameter.
    pub entry: Vec<VarId>,
}

/// True if `a` is a prefix of `b` (or equal to it).
fn is_prefix(a: &[PathStep], b: &[PathStep]) -> bool {
    a.len() <= b.len() && a.iter().zip(b).all(|(x, y)| x == y)
}

impl Holders {
    /// The holders of the parts `parts`: for each part, the key of its
    /// local, its move path and its variable.
    pub fn new(parts: impl IntoIterator<Item = (Key, Vec<PathStep>, VarId)>) -> Self {
        let all: Vec<(Key, Vec<PathStep>, VarId)> = parts.into_iter().collect();
        let mut out = Self::default();
        for (key, steps, var) in &all {
            let deeper = all
                .iter()
                .filter(|(k, s, _)| k == key && s.len() > steps.len() && is_prefix(steps, s))
                .filter_map(|(_, s, _)| s.get(steps.len()..).map(<[PathStep]>::to_vec))
                .collect();
            out.by_var.insert(*var, out.parts.len());
            if steps.is_empty() {
                out.pos.push(None);
            } else {
                out.pos.push(Some(out.partial.len()));
                out.partial.push(out.parts.len());
            }
            out.parts.push(Part {
                key: *key,
                steps: steps.clone(),
                deeper,
                var: *var,
                whole: steps.is_empty(),
                list: false,
            });
        }
        out
    }

    /// Marks the whole locals with the variables `lists` as lists.
    pub fn mark_lists(&mut self, lists: &[VarId]) {
        for v in lists {
            if let Some(p) = self.by_var.get(v).and_then(|&i| self.parts.get_mut(i)) {
                p.list = p.whole;
            }
        }
    }

    /// True if the component has no part with a variable of its own.
    pub fn is_empty(&self) -> bool {
        self.parts.is_empty()
    }

    /// The places that part `i` can hold in state `st`.
    fn holds(&self, i: usize, st: &State) -> BTreeSet<PlaceId> {
        self.parts.get(i).map_or_else(BTreeSet::new, |p| {
            let deeper: Vec<&[PathStep]> = p.deeper.iter().map(Vec::as_slice).collect();
            st.value(p.key, &p.steps).flat_without(&deeper).refs
        })
    }

    /// Records the state `st` before node `n`. A heap slot that `st` shows for
    /// the first time gets its placeholder variable in `facts`.
    pub fn before(&mut self, n: NodeId, st: &State, facts: &mut FnFacts) {
        self.slots_before(n, st, facts);
        if self.partial.is_empty() || self.before.contains_key(&n) {
            return;
        }
        let cur = self.partial.iter().map(|&i| self.holds(i, st)).collect();
        self.before.insert(n, cur);
    }

    /// The places that part `i` can hold before node `n`, if the state
    /// before `n` has a record and `i` is not a whole local.
    fn before_of(&self, n: NodeId, i: usize) -> Option<&BTreeSet<PlaceId>> {
        let at = self.pos.get(i).copied().flatten()?;
        self.before.get(&n).and_then(|c| c.get(at))
    }

    /// Records the places of each heap slot in the state `st` before node `n`.
    fn slots_before(&mut self, n: NodeId, st: &State, facts: &mut FnFacts) {
        if self.slot_before.contains_key(&n) {
            return;
        }
        for (q, refs) in st.behind() {
            if refs.is_empty() || self.slot_of.contains_key(q) {
                continue;
            }
            let name = format!("value in `{}`", facts.place(*q).display);
            let span = facts.node(n).span;
            let var = facts.add_var(VarInfo::plain(name, VarKind::Temp, span, String::new()));
            self.slot_of.insert(*q, self.slots.len());
            self.slots.push(Slot {
                key: *q,
                var,
                entry: BTreeSet::new(),
                entry_at: Vec::new(),
                param: None,
            });
        }
        let cur = self
            .slots
            .iter()
            .map(|s| st.behind().get(&s.key).cloned().unwrap_or_default())
            .collect();
        self.slot_before.insert(n, cur);
    }

    /// Adds the heap slot of place field `q` of a struct behind a parameter
    /// (`docs/ir.md` 6.3): it can hold `refs` at each node, from the entry
    /// on. So a change of the struct that ends the referent makes the value
    /// that the caller put there invalid (W0301 at a later read). Node `at`
    /// is the entry of the body.
    pub fn entry_slot(
        &mut self,
        facts: &mut FnFacts,
        (q, refs): (PlaceId, &[PlaceId]),
        (at, span): (NodeId, Span),
    ) {
        if refs.is_empty() {
            return;
        }
        if let Some(slot) = self.slot_of.get(&q).and_then(|&i| self.slots.get_mut(i)) {
            if !slot.entry.is_empty() && !slot.entry_at.contains(&at) {
                slot.entry_at.push(at);
            }
            return;
        }
        let name = format!("value in `{}`", facts.place(q).display);
        let var = facts.add_var(VarInfo::plain(name, VarKind::Temp, span, String::new()));
        self.slot_of.insert(q, self.slots.len());
        self.slots.push(Slot {
            key: q,
            var,
            entry: refs.iter().copied().collect(),
            entry_at: vec![at],
            param: None,
        });
    }

    /// Adds the heap slot of place `q` behind a reference parameter, before
    /// the body puts a value there. The caller can have a reference there
    /// that points into the same parameter. The body does not know it, so
    /// the variable of the slot has no place for it: the reads of the slot
    /// go to the part `self_read` of the summary ([`SlotHolds::self_read`]).
    pub fn param_slot(&mut self, facts: &mut FnFacts, q: PlaceId, span: Span) {
        if self.slot_of.contains_key(&q) {
            return;
        }
        let name = format!("value in `{}`", facts.place(q).display);
        let var = facts.add_var(VarInfo::plain(name, VarKind::Temp, span, String::new()));
        self.slot_of.insert(q, self.slots.len());
        self.slots.push(Slot {
            key: q,
            var,
            entry: BTreeSet::new(),
            entry_at: Vec::new(),
            param: Some(BTreeSet::new()),
        });
    }

    /// Node `n` gives place `q` a new value: a slot of a parameter at `q`, or
    /// below it, loses the value of the caller. `q` is one place.
    pub fn replaces(&mut self, facts: &FnFacts, q: PlaceId, n: NodeId) {
        for slot in &mut self.slots {
            if let Some(at) = &mut slot.param {
                if at_or_below(facts, slot.key, q) {
                    at.insert(n);
                }
            }
        }
    }

    /// The variable of the slot of place field `q`, if the slot is one place
    /// with a value from the entry on ([`Holders::entry_slot`]): a store to
    /// `q` replaces its value.
    pub fn entry_var(&self, facts: &FnFacts, q: PlaceId) -> Option<VarId> {
        let slot = self.slots.get(*self.slot_of.get(&q)?)?;
        let one = facts.wild_base(q).is_none()
            && facts
                .place(q)
                .steps
                .iter()
                .all(|s| s.kind != StepKind::Elem);
        (one && !slot.entry.is_empty()).then_some(slot.var)
    }

    /// Gives `var` as the variable of place field `f` in a list or in an `Rc`
    /// object (`super::unset`).
    pub fn unset_field(&mut self, f: PlaceId, var: VarId) {
        self.unset.push((f, var));
    }

    /// The variables of the place fields in lists and in `Rc` objects that a
    /// read of `q` reads ([`Holders::unset_field`]).
    pub fn unset_vars(&self, facts: &FnFacts, q: PlaceId, by: Reader) -> Vec<VarId> {
        self.unset
            .iter()
            .filter(|(f, _)| reads_field(facts, *f, q, by))
            .map(|(_, v)| *v)
            .collect()
    }

    /// The places that the placeholder `var` of a part or of a heap slot can
    /// hold before node `n` (or in state `st`, if the state before `n` has no
    /// record). Returns `None` if `var` is not the placeholder of a part
    /// that is not a whole local, or of a slot. The code that runs before
    /// [`Holders::finish`] uses it: the placeholders get their
    /// `points_into` facts only in `finish`.
    pub fn refs_at(&self, var: VarId, n: NodeId, st: &State) -> Option<BTreeSet<PlaceId>> {
        if let Some(&i) = self.by_var.get(&var) {
            if self.parts.get(i).is_none_or(|p| p.whole) {
                return None;
            }
            return Some(
                self.before_of(n, i)
                    .cloned()
                    .unwrap_or_else(|| self.holds(i, st)),
            );
        }
        let at = self.slots.iter().position(|s| s.var == var)?;
        let key = self.slots.get(at)?.key;
        Some(
            self.slot_before
                .get(&n)
                .and_then(|c| c.get(at))
                .cloned()
                .unwrap_or_else(|| st.behind().get(&key).cloned().unwrap_or_default()),
        )
    }

    /// The placeholders of the heap slots whose places overlap fact place
    /// `q`: a read of `q` reads what the slot holds.
    pub fn slot_vars(&self, facts: &FnFacts, q: PlaceId, by: Reader) -> Vec<VarId> {
        self.slots
            .iter()
            .filter(|s| {
                if s.entry.is_empty() {
                    overlap(facts, s.key, q)
                } else {
                    reads_field(facts, s.key, q, by)
                }
            })
            .map(|s| s.var)
            .collect()
    }

    /// What each heap slot holds before each node ([`SlotHolds`]).
    pub fn slot_holds(&self, facts: &FnFacts) -> SlotHolds {
        let param = self.slots.iter().filter_map(|s| {
            let replaced = s.param.clone()?;
            // A call uses the slots of each argument. It reads a slot only
            // if a place that it reads, or gives to code that the body does
            // not know, overlaps the slot.
            let rows = facts.reads_at.iter().chain(&facts.lends_mut);
            let reads: BTreeSet<NodeId> = rows
                .filter(|x| overlap(facts, x.1, s.key))
                .map(|x| x.0)
                .collect();
            let uses = facts.uses.iter().filter(|u| u.0 == s.var).map(|u| u.1);
            Some(ParamSlot {
                key: s.key,
                uses: uses.filter(|n| reads.contains(n)).collect(),
                replaced,
            })
        });
        SlotHolds {
            before: self.slot_before.clone(),
            param: param.collect(),
            replaced: self
                .slots
                .iter()
                .map(|s| s.param.clone().unwrap_or_default())
                .collect(),
            locals: Vec::new(),
            vars: self.slots.iter().map(|s| s.var).collect(),
        }
    }

    /// As [`Holders::slot_holds`], with the parts of locals after the slots:
    /// `h.r` of a local struct `h` (hole hunt round 20). A clause can put a
    /// reference into a part of a local of the site.
    pub fn clause_holds(&self, facts: &FnFacts) -> SlotHolds {
        let mut out = self.slot_holds(facts);
        for (n, parts) in &self.before {
            let c = out.before.entry(*n).or_default();
            c.resize(self.slots.len(), BTreeSet::new());
            c.extend(parts.iter().cloned());
        }
        for p in self.partial.iter().filter_map(|&i| self.parts.get(i)) {
            out.locals.push(p.key);
            out.vars.push(p.var);
        }
        out
    }

    /// The part `var` gets a new value that points into `refs`. Returns
    /// false if `var` is not the variable of a part.
    pub fn value(&mut self, var: VarId, refs: &[PlaceId]) -> bool {
        let Some(&part) = self.by_var.get(&var) else {
            return false;
        };
        if !refs.is_empty() {
            self.events.push(Event::Value {
                n: None,
                part,
                refs: refs.iter().copied().collect(),
            });
        }
        true
    }

    /// The whole local `var` gets a new value that points into `refs` at
    /// node `n` (track P stage P1). Returns false if `var` is not the
    /// variable of a part.
    pub fn value_at(
        &mut self,
        n: NodeId,
        var: VarId,
        refs: &[PlaceId],
        facts: &mut FnFacts,
    ) -> bool {
        let Some(&part) = self.by_var.get(&var) else {
            return false;
        };
        for &q in refs {
            facts.points_into.push((var, q));
            self.echo.push((var, q));
        }
        self.events.push(Event::Value {
            n: Some(n),
            part,
            refs: refs.iter().copied().collect(),
        });
        true
    }

    /// The part `var` can hold `refs` too after node `n` (a weak
    /// definition). Returns false if `var` is not the variable of a part.
    pub fn add(&mut self, n: NodeId, var: VarId, refs: &[PlaceId]) -> bool {
        let Some(&part) = self.by_var.get(&var) else {
            return false;
        };
        if !refs.is_empty() {
            self.events.push(Event::Add {
                n: Some(n),
                part,
                refs: refs.iter().copied().collect(),
            });
        }
        true
    }

    /// Notes the node `a` of a value that a callee holds at the call node
    /// `main` (follow-up F20.2): `a` gets the abort and the `multi` of
    /// `main` when the facts of the component are complete.
    pub fn held_like(&mut self, a: NodeId, main: NodeId) {
        self.held.push((a, main));
    }

    /// The pairs of [`Holders::held_like`].
    pub fn held(&self) -> &[(NodeId, NodeId)] {
        &self.held
    }

    /// Makes the versions and writes their facts (see the module comment).
    /// Returns the versions of each part and of each heap slot.
    pub fn finish(self, facts: &mut FnFacts) -> (Vec<PartVersions>, Vec<SlotVersions>) {
        let slots = self.finish_slots(facts);
        (self.finish_parts(facts), slots)
    }

    /// The versions of the parts ([`Holders::finish`]).
    fn finish_parts(self, facts: &mut FnFacts) -> Vec<PartVersions> {
        if self.parts.is_empty() {
            return Vec::new();
        }
        let mut versions: Vec<Vec<Version>> = vec![Vec::new(); self.parts.len()];
        let new_var = |facts: &mut FnFacts, part: &Part, first: bool| {
            if first {
                part.var
            } else {
                let info = facts.var(part.var).clone();
                facts.add_var(info)
            }
        };
        // The echoes of the new values of whole locals go out first.
        for e in &self.echo {
            if let Some(i) = facts.points_into.iter().position(|x| x == e) {
                facts.points_into.swap_remove(i);
            }
        }
        // A place that a template gave to a placeholder itself goes to each
        // version, as a weak definition at no node.
        let mut events = self.events.clone();
        facts
            .points_into
            .retain(|&(v, q)| match self.by_var.get(&v) {
                Some(&part) => {
                    events.push(Event::Add {
                        n: None,
                        part,
                        refs: std::iter::once(q).collect(),
                    });
                    false
                }
                None => true,
            });
        // The new values first: a weak definition adds to the versions that
        // the part can hold.
        // The nodes of the new values of each whole local.
        let mut strong: Vec<BTreeSet<NodeId>> = vec![BTreeSet::new(); self.parts.len()];
        let first = self.first_stores(facts, &events);
        for e in &events {
            let Event::Value { n, part, refs } = e else {
                continue;
            };
            let (Some(p), Some(vs)) = (self.parts.get(*part), versions.get_mut(*part)) else {
                continue;
            };
            if let (Some(n), Some(st)) = (n, strong.get_mut(*part)) {
                st.insert(*n);
            }
            // A list with no first store of its own keeps one variable (the
            // form before the versions of lists).
            let one = p.list && first.get(*part).is_none_or(Option::is_none);
            if let Some(v) = vs.iter_mut().find(|v| one || v.key == *refs) {
                v.all.extend(refs.iter().copied());
                v.defs.extend(n.iter().copied());
            } else {
                let var = new_var(facts, p, vs.is_empty());
                vs.push(Version {
                    key: refs.clone(),
                    all: refs.clone(),
                    var,
                    defs: n.iter().copied().collect(),
                    always: false,
                });
            }
        }
        for (i, vs) in versions.iter_mut().enumerate() {
            let one = self.parts.get(i).is_some_and(|p| p.list)
                && first.get(i).is_none_or(Option::is_none);
            if let (true, Some(v)) = (one, vs.first_mut()) {
                v.always = true;
            }
        }
        // A whole local with many values keeps one variable for all of them
        // (as before track P stage P1): the versions of a long walk would
        // make the work of the checker grow with the square of the walk.
        for (i, vs) in versions.iter_mut().enumerate() {
            let more = usize::from(first.get(i).is_some_and(Option::is_some));
            if !self.parts.get(i).is_some_and(|p| p.whole) || vs.len() + more <= WHOLE_VERSIONS {
                continue;
            }
            let all: BTreeSet<PlaceId> = vs.iter().flat_map(|v| v.all.iter().copied()).collect();
            let Some(var) = vs.first().map(|v| v.var) else {
                continue;
            };
            *vs = vec![Version {
                key: BTreeSet::new(),
                all,
                var,
                defs: BTreeSet::new(),
                always: true,
            }];
        }
        let split = self.split_weak(facts, &first, &mut versions, &mut strong);
        // The nodes that the values of each version of a whole local reach
        // on the edges of the facts, with no new value of the local between.
        let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
        let mut pred: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
        for &(a, b) in &facts.cfg_edge {
            succ.entry(a).or_default().push(b);
            pred.entry(b).or_default().push(a);
        }
        // The code below asks if a version of a whole local reaches a node
        // only at the nodes of the queries of the part: a use, a write
        // through the local and a weak definition.
        let mut queries: Vec<BTreeSet<NodeId>> = vec![BTreeSet::new(); self.parts.len()];
        let mut ask = |v: VarId, n: NodeId| {
            if let Some(q) = self
                .by_var
                .get(&v)
                .filter(|&&i| self.parts.get(i).is_some_and(|p| p.whole))
                .and_then(|&i| queries.get_mut(i))
            {
                q.insert(n);
            }
        };
        for &(v, n) in &facts.uses {
            ask(v, n);
        }
        for &(n, v) in &facts.writes_via {
            ask(v, n);
        }
        for e in &events {
            if let Event::Add {
                n: Some(n), part, ..
            } = e
            {
                if let Some(q) = queries.get_mut(*part) {
                    q.insert(*n);
                }
            }
        }
        // The region of each whole local: the nodes that come before a
        // query on a path with no new value of the local between them. A
        // search from the values of a version reaches a query only through
        // the region, so it stops at each node outside the region. Then the
        // work is the sum of the sizes of the regions, not the number of
        // nodes for each version (the shape `blocks` of the scale test).
        // A region is made only for a part that asks for a reach: many
        // locals that live long have large regions, and a local with one
        // version needs no reach.
        let region_of = |i: usize| -> HashSet<NodeId> {
            let (Some(q), Some(stop)) = (queries.get(i), strong.get(i)) else {
                return HashSet::new();
            };
            let mut region: HashSet<NodeId> = q.iter().copied().collect();
            let mut work: Vec<NodeId> = q.iter().copied().collect();
            while let Some(m) = work.pop() {
                for &p in pred.get(&m).into_iter().flatten() {
                    if region.insert(p) && !stop.contains(&p) {
                        work.push(p);
                    }
                }
            }
            region
        };
        let mut regions: HashMap<usize, HashSet<NodeId>> = HashMap::new();
        // The nodes of the region of part `i` that the values at `defs`
        // reach on the edges of the facts, with no new value of the local
        // (a node of `stop`) between. At each query of the part, this is the
        // same as the search in the whole graph.
        let mut reach_of = |i: usize, defs: &BTreeSet<NodeId>, stop: &BTreeSet<NodeId>| {
            let mut seen: BTreeSet<NodeId> = BTreeSet::new();
            let region = regions.entry(i).or_insert_with(|| region_of(i));
            let mut work: Vec<NodeId> = defs
                .iter()
                .flat_map(|d| succ.get(d).into_iter().flatten().copied())
                .filter(|m| region.contains(m))
                .collect();
            while let Some(m) = work.pop() {
                if !seen.insert(m) || stop.contains(&m) {
                    continue;
                }
                work.extend(
                    succ.get(&m)
                        .into_iter()
                        .flatten()
                        .copied()
                        .filter(|x| region.contains(x)),
                );
            }
            seen
        };
        // The reach of each version of a whole local, made once.
        let mut cache: HashMap<VarId, BTreeSet<NodeId>> = HashMap::new();
        for e in &events {
            let Event::Add { n, part, refs } = e else {
                continue;
            };
            let (Some(p), Some(vs)) = (self.parts.get(*part), versions.get_mut(*part)) else {
                continue;
            };
            if p.whole {
                // The first store, with a version of its own.
                let own = split
                    .get(*part)
                    .copied()
                    .flatten()
                    .filter(|x| Some(x.n) == *n);
                if let Some(v) = own.and_then(|x| vs.get_mut(x.version)) {
                    v.all.extend(refs.iter().copied());
                    continue;
                }
                let st = strong.get(*part).cloned().unwrap_or_default();
                let mut found = false;
                for v in vs.iter_mut() {
                    let here = match n {
                        None => true,
                        Some(n) => {
                            v.always
                                || cache
                                    .entry(v.var)
                                    .or_insert_with(|| reach_of(*part, &v.defs, &st))
                                    .contains(n)
                        }
                    };
                    if here {
                        v.all.extend(refs.iter().copied());
                        found = true;
                    }
                }
                if !found {
                    let var = new_var(facts, p, vs.is_empty());
                    vs.push(Version {
                        key: refs.clone(),
                        all: refs.clone(),
                        var,
                        defs: n.iter().copied().collect(),
                        always: n.is_none(),
                    });
                }
                continue;
            }
            let mut found = false;
            let cur = n.map(|n| {
                let mut c = self.before_of(n, *part).cloned().unwrap_or_default();
                c.extend(refs.iter().copied());
                c
            });
            // With no node, each version can hold the places.
            let holds = |v: &Version| cur.as_ref().is_none_or(|c| !v.all.is_disjoint(c));
            for v in vs.iter_mut().filter(|v| holds(v)) {
                v.all.extend(refs.iter().copied());
                found = true;
            }
            if !found {
                let var = new_var(facts, p, vs.is_empty());
                vs.push(Version {
                    key: refs.clone(),
                    all: refs.clone(),
                    var,
                    defs: BTreeSet::new(),
                    always: false,
                });
            }
        }
        // The nodes where each version of a whole local is current. With one
        // version, the version is current at each node (see `current`), so
        // it needs no search.
        let mut reach: Vec<Vec<Option<BTreeSet<NodeId>>>> = Vec::with_capacity(versions.len());
        for (i, vs) in versions.iter().enumerate() {
            let whole = self.parts.get(i).is_some_and(|p| p.whole) && vs.len() > 1;
            let st = strong.get(i).cloned().unwrap_or_default();
            let mut rs = Vec::with_capacity(vs.len());
            for v in vs {
                rs.push((whole && !v.always).then(|| reach_of(i, &v.defs, &st)));
            }
            reach.push(rs);
        }
        // The places of each version.
        for vs in &versions {
            for v in vs {
                facts.points_into.extend(v.all.iter().map(|&q| (v.var, q)));
            }
        }
        // The facts of each placeholder go to its versions.
        let part_of = |var: VarId| {
            self.by_var
                .get(&var)
                .copied()
                .filter(|&i| versions.get(i).is_some_and(|vs| !vs.is_empty()))
        };
        let current = |i: usize, n: NodeId| -> Vec<VarId> {
            let vs = versions.get(i).map_or(&[][..], Vec::as_slice);
            if self.parts.get(i).is_some_and(|p| p.whole) {
                let rs = reach.get(i).map_or(&[][..], Vec::as_slice);
                let here: Vec<VarId> = vs
                    .iter()
                    .zip(rs)
                    .filter(|(_, r)| r.as_ref().is_none_or(|r| r.contains(&n)))
                    .map(|(v, _)| v.var)
                    .collect();
                // A node that no value reaches on the edges (a copy of a
                // frame, for example): each version can be current there.
                if here.is_empty() {
                    return vs.iter().map(|v| v.var).collect();
                }
                return here;
            }
            match self.before_of(n, i) {
                Some(cur) => vs
                    .iter()
                    .filter(|v| !v.all.is_disjoint(cur))
                    .map(|v| v.var)
                    .collect(),
                None => vs.iter().map(|v| v.var).collect(),
            }
        };
        let each = |i: usize| -> Vec<VarId> {
            versions
                .get(i)
                .map(|vs| vs.iter().map(|v| v.var).collect())
                .unwrap_or_default()
        };
        let spread = |rel: &mut Vec<(VarId, NodeId)>, only_current: bool| {
            let mut out = Vec::with_capacity(rel.len());
            for &(v, n) in rel.iter() {
                match part_of(v) {
                    Some(i) if only_current => {
                        out.extend(current(i, n).into_iter().map(|w| (w, n)));
                    }
                    Some(i) => out.extend(each(i).into_iter().map(|w| (w, n))),
                    None => out.push((v, n)),
                }
            }
            *rel = out;
        };
        spread(&mut facts.uses, true);
        spread(&mut facts.rebound_at, false);
        // The version of the first store of a list binds at the store, as a
        // copy of the stored reference: the node uses that reference, so an
        // invalid one is an error there. The version has no value before the
        // store, so it keeps no rebind at a new value of the list that the
        // store does not reach. The filter of each version is collected
        // first, and one pass over `rebound_at` applies them all, so that
        // the work for many lists stays linear.
        let mut keep = HashMap::new();
        let mut binds = Vec::new();
        for (i, x) in split.iter().enumerate() {
            let Some(x) = x else {
                continue;
            };
            let Some(v) = versions.get(i).and_then(|vs| vs.get(x.version)) else {
                continue;
            };
            let r = reach
                .get(i)
                .and_then(|rs| rs.get(x.version))
                .and_then(Option::as_ref);
            keep.insert(v.var, (strong.get(i), r));
            binds.push((v.var, x.n, x.src));
        }
        if !keep.is_empty() {
            facts.rebound_at.retain(|&(w, m)| {
                keep.get(&w).is_none_or(|(st, r)| {
                    !st.is_some_and(|st| st.contains(&m)) || r.is_none_or(|r| r.contains(&m))
                })
            });
        }
        for (var, n, src) in binds {
            facts.rebound_at.push((var, n));
            facts.uses.push((src, n));
        }
        spread(&mut facts.scope_end, false);
        spread(&mut facts.unwound_at, false);
        spread(&mut facts.spared_at, false);
        // The other facts of a whole local with versions (track P stage
        // P1): a write through the local at a node goes to the versions
        // that are current there; each other fact goes to each version.
        spread(&mut facts.moved_at, false);
        spread(&mut facts.overwrites, false);
        spread(&mut facts.unset_at, false);
        spread(&mut facts.empty_at, false);
        spread(&mut facts.rest_linear, false);
        spread(&mut facts.renews_at, false);
        let mut via = Vec::with_capacity(facts.writes_via.len());
        for &(n, v) in &facts.writes_via {
            match part_of(v) {
                Some(i) => via.extend(current(i, n).into_iter().map(|w| (n, w))),
                None => via.push((n, v)),
            }
        }
        facts.writes_via = via;
        let mut owner = Vec::with_capacity(facts.owner.len());
        for &(q, v) in &facts.owner {
            match part_of(v) {
                Some(i) => owner.extend(each(i).into_iter().map(|w| (q, w))),
                None => owner.push((q, v)),
            }
        }
        facts.owner = owner;
        // An old value that the part no longer holds: the version binds
        // again at each node where it is not current, so its invalid state
        // stops there.
        for (n, cur) in &self.before {
            for (&i, c) in self.partial.iter().zip(cur) {
                let Some(vs) = versions.get(i) else {
                    continue;
                };
                for v in vs.iter().filter(|v| v.all.is_disjoint(c)) {
                    facts.rebound_at.push((v.var, *n));
                }
            }
        }
        self.parts
            .iter()
            .zip(&versions)
            .zip(&split)
            .map(|((p, vs), x)| PartVersions {
                key: p.key,
                steps: p.steps.clone(),
                deeper: p.deeper.clone(),
                first: x.and_then(|x| vs.get(x.version).map(|v| (x.n, v.var, x.src))),
                vars: if vs.is_empty() {
                    vec![p.var]
                } else {
                    vs.iter().map(|v| v.var).collect()
                },
            })
            .collect()
    }

    /// The first store into each list that gets a version of its own
    /// ([`Holders::split_weak`]). Without it, the one variable of a list
    /// points into the stored places from its start, so a change of a
    /// stored place before the store makes a later use of the list invalid
    /// (a false W0301: `l.push(f())`, where the call of `f` can change a
    /// place of a caller).
    ///
    /// The version is a copy of the stored reference at the store, and the
    /// borrowing certificate states it so (`embed`, `Copy`). That is exact
    /// only if the list holds no reference before the store. So a list
    /// gets the version only if each of these holds:
    ///
    /// - The list is not linear or `once`, each new value of the list holds
    ///   no reference, and each event of the list has a node.
    /// - The store node `n` is the only store that a new value of the list
    ///   reaches with no store between them. The other stores come after
    ///   `n`, and they add to the new version.
    /// - No path from a new value comes back to `n` (no loop), and each
    ///   edge into the nodes that `n` reaches comes from `n` or from one of
    ///   these nodes that is not a new value. So the version is bound at
    ///   each node where the list can hold it.
    /// - Each use of the list is at a node that a value reaches.
    /// - The node before `n` is a call with one successor, and it uses a
    ///   reference (not a part with versions) whose places are the stored
    ///   places: the stored reference.
    /// - A node before `n` (back to the new values) can invalidate a stored
    ///   place. Else the version changes no verdict, and the list keeps the
    ///   facts of before.
    fn first_stores(&self, facts: &FnFacts, events: &[Event]) -> Vec<Option<First>> {
        let mut out: Vec<Option<First>> = vec![None; self.parts.len()];
        if !self.parts.iter().any(|p| p.list) {
            return out;
        }
        let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
        let mut pred: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
        for &(a, b) in &facts.cfg_edge {
            succ.entry(a).or_default().push(b);
            pred.entry(b).or_default().push(a);
        }
        // The nodes that the successors of `from` reach, with no node of
        // `stop` between (a node of `stop` is in the result, but the walk
        // does not go on from it).
        let forward = |from: &BTreeSet<NodeId>, stop: &BTreeSet<NodeId>| {
            let mut seen: BTreeSet<NodeId> = BTreeSet::new();
            let mut work: Vec<NodeId> = from
                .iter()
                .flat_map(|d| succ.get(d).into_iter().flatten().copied())
                .collect();
            while let Some(m) = work.pop() {
                if !seen.insert(m) || stop.contains(&m) {
                    continue;
                }
                work.extend(succ.get(&m).into_iter().flatten().copied());
            }
            seen
        };
        // The places that each node can invalidate (the input relations of
        // `invalidated_at` and `frees_at` in `spec/weft.dl`).
        let mut hits: HashMap<NodeId, Vec<PlaceId>> = HashMap::new();
        for &(n, q) in facts
            .mutates_at
            .iter()
            .chain(&facts.lends_mut)
            .chain(&facts.releases_at)
        {
            hits.entry(n).or_default().push(q);
        }
        for &(q, n) in &facts.moved_part {
            hits.entry(n).or_default().push(q);
        }
        let mut owned: HashMap<VarId, Vec<PlaceId>> = HashMap::new();
        for &(q, v) in &facts.owner {
            owned.entry(v).or_default().push(q);
        }
        for &(v, n) in facts
            .scope_end
            .iter()
            .chain(&facts.moved_at)
            .chain(&facts.unwound_at)
        {
            if let Some(qs) = owned.get(&v) {
                hits.entry(n).or_default().extend(qs.iter().copied());
            }
        }
        let mut places: HashMap<VarId, BTreeSet<PlaceId>> = HashMap::new();
        for &(v, q) in &facts.points_into {
            places.entry(v).or_default().insert(q);
        }
        // The events of each list part, and the uses of each variable: one
        // pass each, so that the work for many lists stays linear.
        let mut by_part: HashMap<usize, Vec<&Event>> = HashMap::new();
        for e in events {
            let (Event::Value { part, .. } | Event::Add { part, .. }) = e;
            if self.parts.get(*part).is_some_and(|p| p.list) {
                by_part.entry(*part).or_default().push(e);
            }
        }
        let mut used_at: HashMap<VarId, Vec<NodeId>> = HashMap::new();
        for &(v, m) in &facts.uses {
            used_at.entry(v).or_default().push(m);
        }
        for &(m, v) in &facts.writes_via {
            used_at.entry(v).or_default().push(m);
        }
        let mut ended: HashMap<VarId, Vec<NodeId>> = HashMap::new();
        for &(v, n) in &facts.scope_end {
            ended.entry(v).or_default().push(n);
        }
        let mut uses_of: HashMap<NodeId, Vec<VarId>> = HashMap::new();
        for &(v, m) in &facts.uses {
            uses_of.entry(m).or_default().push(v);
        }
        for (i, p) in self.parts.iter().enumerate() {
            if !p.list {
                continue;
            }
            let info = facts.var(p.var);
            if info.flags.linear || info.flags.once || !info.generic.linear.is_empty() {
                continue;
            }
            let mut strong: BTreeSet<NodeId> = BTreeSet::new();
            let mut stores: BTreeMap<NodeId, BTreeSet<PlaceId>> = BTreeMap::new();
            let mut plain = true;
            for e in by_part.get(&i).into_iter().flatten() {
                match e {
                    Event::Value {
                        n: Some(n),
                        part,
                        refs,
                    } if *part == i && refs.is_empty() => {
                        strong.insert(*n);
                    }
                    Event::Add {
                        n: Some(n),
                        part,
                        refs,
                    } if *part == i => {
                        stores.entry(*n).or_default().extend(refs.iter().copied());
                    }
                    Event::Value { part, .. } | Event::Add { part, .. } if *part == i => {
                        plain = false;
                    }
                    _ => {}
                }
            }
            if !plain || strong.is_empty() || strong.len() + 1 > WHOLE_VERSIONS {
                continue;
            }
            if stores.keys().any(|n| strong.contains(n)) {
                continue;
            }
            let store_nodes: BTreeSet<NodeId> = stores.keys().copied().collect();
            // The checks near a store node `n` (no walk of the whole body):
            // the stored reference, and a node before `n` that can
            // invalidate a stored place. It gives the stored reference.
            let near = |n: NodeId| -> Option<VarId> {
                let refs = stores.get(&n)?;
                // The stored reference: a reference that the call before `n`
                // uses, with the stored places.
                let Some([m]) = pred.get(&n).map(Vec::as_slice) else {
                    return None;
                };
                if succ.get(m).map(Vec::as_slice) != Some(&[n][..]) {
                    return None;
                }
                let src = uses_of
                    .get(m)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|v| !self.by_var.contains_key(v))
                    .find(|v| places.get(v) == Some(refs))?;
                // A node before `n` that can invalidate a stored place.
                let mut seen: BTreeSet<NodeId> = BTreeSet::new();
                let mut work: Vec<NodeId> = pred.get(&n).cloned().unwrap_or_default();
                let mut useful = false;
                while let Some(m) = work.pop() {
                    if !seen.insert(m) {
                        continue;
                    }
                    if hits.get(&m).is_some_and(|qs| {
                        qs.iter()
                            .any(|&q| refs.iter().any(|&r| overlap(facts, q, r)))
                    }) {
                        useful = true;
                        break;
                    }
                    if !strong.contains(&m) {
                        work.extend(pred.get(&m).into_iter().flatten().copied());
                    }
                }
                useful.then_some(src)
            };
            // A list with no store that passes them keeps one variable, and
            // the reaches below do not walk the graph of the body.
            if !store_nodes.iter().any(|&n| near(n).is_some()) {
                continue;
            }
            // The walks stop at the end of the scope of the list too: no
            // use of the list comes after it. So the work for many lists in
            // blocks stays linear.
            let mut wall = strong.clone();
            wall.extend(ended.get(&p.var).into_iter().flatten().copied());
            let first_reach = forward(&strong, &wall);
            let firsts: Vec<NodeId> = store_nodes
                .iter()
                .copied()
                .filter(|n| first_reach.contains(n))
                .collect();
            let [n] = firsts.as_slice() else {
                continue;
            };
            let n = *n;
            let Some(src) = near(n) else {
                continue;
            };
            // The reaches.
            let mut stop = wall.clone();
            stop.insert(n);
            let old = forward(&strong, &stop);
            if old.iter().any(|m| *m != n && store_nodes.contains(m)) {
                continue;
            }
            let new = forward(&std::iter::once(n).collect(), &wall);
            if new.contains(&n) {
                continue;
            }
            let entered = new.iter().any(|b| {
                pred.get(b)
                    .into_iter()
                    .flatten()
                    .any(|a| *a != n && (!new.contains(a) || strong.contains(a)))
            });
            if entered {
                continue;
            }
            let uses_ok = used_at
                .get(&p.var)
                .into_iter()
                .flatten()
                .all(|m| new.contains(m) || old.contains(m));
            if !uses_ok {
                continue;
            }
            if let Some(o) = out.get_mut(i) {
                *o = Some(First { n, src });
            }
        }
        out
    }

    /// Gives the first store of each list of `first` a version of its own
    /// ([`Holders::first_stores`]). The version holds the stored places and
    /// the places of the later stores. The store node is a new value for
    /// the search of the nodes that a version reaches: the old versions
    /// (with no reference) end there.
    ///
    /// Returns, for each part, the store and the index of its version.
    fn split_weak(
        &self,
        facts: &mut FnFacts,
        first: &[Option<First>],
        versions: &mut [Vec<Version>],
        strong: &mut [BTreeSet<NodeId>],
    ) -> Vec<Option<Split>> {
        let mut out: Vec<Option<Split>> = vec![None; self.parts.len()];
        for (i, p) in self.parts.iter().enumerate() {
            let (Some(vs), Some(Some(x)), Some(st)) =
                (versions.get_mut(i), first.get(i), strong.get_mut(i))
            else {
                continue;
            };
            if vs.is_empty() || vs.iter().any(|v| v.always) {
                continue;
            }
            let var = facts.add_var(facts.var(p.var).clone());
            if let Some(o) = out.get_mut(i) {
                *o = Some(Split {
                    n: x.n,
                    version: vs.len(),
                    src: x.src,
                });
            }
            vs.push(Version {
                key: BTreeSet::new(),
                all: BTreeSet::new(),
                var,
                defs: std::iter::once(x.n).collect(),
                always: false,
            });
            st.insert(x.n);
        }
        out
    }

    /// Makes the versions of each heap slot and writes their facts (see the
    /// module comment).
    fn finish_slots(&self, facts: &mut FnFacts) -> Vec<SlotVersions> {
        let mut out = Vec::new();
        for (i, slot) in self.slots.iter().enumerate() {
            if slot.param.is_some()
                && !self
                    .slot_before
                    .values()
                    .any(|c| c.get(i).is_some_and(|held| !held.is_empty()))
            {
                // Only the caller puts references there: no fact of the body.
                facts.uses.retain(|u| u.0 != slot.var);
                continue;
            }
            // Each place that the slot can hold at some node.
            let held: BTreeSet<PlaceId> = self
                .slot_before
                .values()
                .filter_map(|c| c.get(i))
                .flatten()
                .chain(&slot.entry)
                .copied()
                .collect();
            // The versions: a place goes to each version that it overlaps,
            // or makes a new one.
            let mut versions: Vec<(BTreeSet<PlaceId>, VarId)> = Vec::new();
            for r in held {
                let mut found = false;
                for (all, _) in &mut versions {
                    if all.iter().any(|&x| overlap(facts, x, r)) {
                        all.insert(r);
                        found = true;
                    }
                }
                if !found {
                    let var = if versions.is_empty() {
                        slot.var
                    } else {
                        let info = facts.var(slot.var).clone();
                        facts.add_var(info)
                    };
                    versions.push((std::iter::once(r).collect(), var));
                }
            }
            for (all, var) in &versions {
                facts.points_into.extend(all.iter().map(|&q| (*var, q)));
            }
            // A version is current at a node where the slot can hold one of
            // its places. With no record of the node, each version is.
            let current = |n: NodeId| -> Vec<VarId> {
                match self.slot_before.get(&n) {
                    Some(c) => versions
                        .iter()
                        .filter(|(all, _)| {
                            !all.is_disjoint(&slot.entry)
                                || c.get(i).is_some_and(|c| !all.is_disjoint(c))
                        })
                        .map(|(_, v)| *v)
                        .collect(),
                    None => versions.iter().map(|(_, v)| *v).collect(),
                }
            };
            let mut uses = Vec::with_capacity(facts.uses.len());
            for &(v, n) in &facts.uses {
                if v == slot.var {
                    uses.extend(current(n).into_iter().map(|w| (w, n)));
                } else {
                    uses.push((v, n));
                }
            }
            facts.uses = uses;
            for (n, c) in &self.slot_before {
                for (all, var) in &versions {
                    if all.is_disjoint(&slot.entry) && c.get(i).is_none_or(|c| all.is_disjoint(c)) {
                        facts.rebound_at.push((*var, *n));
                    }
                }
            }
            let entry: Vec<VarId> = versions
                .iter()
                .filter(|(all, _)| !all.is_disjoint(&slot.entry))
                .map(|(_, v)| *v)
                .collect();
            for &at in &slot.entry_at {
                facts.rebound_at.extend(entry.iter().map(|&v| (v, at)));
            }
            let mut vars: Vec<VarId> = versions.iter().map(|(_, v)| *v).collect();
            if vars.is_empty() {
                vars.push(slot.var);
            }
            out.push(SlotVersions {
                key: slot.key,
                vars,
                entry,
            });
        }
        out
    }
}
