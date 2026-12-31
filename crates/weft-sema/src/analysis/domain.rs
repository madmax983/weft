//! The domain of the analysis (`docs/ir.md` 6.6): abstract values, the
//! values of move paths, the state at a point, and the joins.
//!
//! - [`AbsVal`] is the abstract value of one value: the places that it can
//!   point into, the function values that it can be, the capabilities and the
//!   tasks that it can hold, and three flags.
//! - [`Tree`] keeps the structure of the move paths of a value: a tuple of
//!   two references has one value for each part. The `top` of a node is the
//!   part of the value that no child names (a value that came in as a whole).
//! - [`State`] maps each local of a component to its tree, and holds which
//!   move paths can hold a value (may) and must hold a value (must, with
//!   the holes that a move or an `Uninit` makes below a path that must hold
//!   a value).
//!
//! A join is a union of the may parts and an intersection of the must parts.
//! A local or a path with no entry has no value: [`AbsVal::none`] is the
//! identity of the join.

use std::collections::{BTreeMap, BTreeSet};
use std::rc::Rc;

use weft_facts::PlaceId;
use weft_ir::{BodyId, ClosureId, FnId, LocalId, SpawnId, TyId};

/// A function value that a value can be (`docs/ir.md` 6.6).
///
/// Stage F3 knows items, stage F11 the closures of the component, and stage F12 the
/// function values of the interface, the closures that a callee makes and gives back, and
/// the values that the analysis does not know.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum FnVal {
    /// A function item with its type arguments.
    Item(FnId, Vec<TyId>),
    /// The closure of a literal of the component. Its environment is in the
    /// value too: the cell roots of its `ByRef` captures and what its
    /// `ByMove` captures hold (`docs/ir.md` 6.6); a `Kept` capture shares
    /// the cell of the variable of the maker, so a call reads the variable.
    Closure(ClosureId),
    /// A closure that a callee made and gave back (its result, `Ret::fns`).
    /// Its maker frame is gone: the value itself holds its environment, so
    /// the references of the value are the references of the captures.
    ///
    /// The number is the run node that gave it back, if the closure captures
    /// something: copies of the closure share its variables, and a closure from
    /// another node is another value (`super::apply::made_site`).
    Made(ClosureId, Option<u32>),
    /// A function value that parameter `i` of the body holds, or that is
    /// inside the value of the parameter (a field, an element, behind a
    /// reference): a value of a caller. A call of it is code of a caller,
    /// and the summary of the body runs it (part `runs`).
    Param(u32),
    /// The result of a run of a value of parameter `i` (`let g = m()`): a
    /// value that a run of the value of the caller gives back. A run of it
    /// is a run of the result, not of the parameter, so a `once` maker that
    /// the body runs one time, and whose result it runs one time, runs
    /// once (the W0502 class of the third review of the ABC preview).
    ParamResult(u32),
    /// A function value that capture `k` of the closure body holds, in the
    /// summary of the closure (its interface): the run node of the closure
    /// runs the value of the capture (part `runs`).
    Capture(u32),
    /// The result of a run of a value of capture `k` (`let h = f()` in a
    /// closure body that captures `f`): a value that a run of the value of
    /// the capture gives back. A run of it is a run of the result, not of
    /// the capture (issue #147), as [`FnVal::ParamResult`] for a parameter.
    CaptureResult(u32),
    /// A value that the analysis does not know: code of a caller.
    Unknown,
}

/// The most function values that one value keeps: a limit of the resources.
///
/// With more, the items go and [`FnVal::Unknown`] takes their place: code of a caller
/// does each change that an item can do to the places that the node gives it. The other
/// values are finite (the closures and the parameters of a component), so a join ends
/// (the widening of `docs/ir.md` 6.6).
///
/// `Unknown` counts each effect, so a widened value gets W0705 at each position with a
/// row. Thus the limit is large (plan stage R0z WIDEN32): a local that holds one of 33
/// items keeps the items and their rows. It was 32 before WIDEN32.
pub const FNS_MAX: usize = 1024;

/// Widens the function set `fns` (see [`FNS_MAX`]).
fn widen_fns(fns: &mut BTreeSet<FnVal>) {
    if fns.len() > FNS_MAX {
        fns.retain(|f| !matches!(f, FnVal::Item(..)));
        fns.insert(FnVal::Unknown);
    }
}

/// Joins `o` into the function set `fns` and widens the union (see [`FNS_MAX`]). Returns
/// true if `fns` changed.
///
/// The widening can make the union smaller than `fns` was. Thus the size of the set does
/// not show a change: a join of a 33rd item into 32 items gives `{Unknown}`, with the
/// size 1 of a set of one item. The verified rule
/// [`weft_verified::widen::join_changed`] gives the change from the size of the union,
/// the size of `fns`, and three tests of `fns` and `o` (plan stage R0z WIDEN32).
fn join_fns(fns: &mut BTreeSet<FnVal>, o: &BTreeSet<FnVal>) -> bool {
    let before = fns.len();
    // `Item` is the first variant, so an item comes first in the set.
    let had_item = fns.first().is_some_and(|f| matches!(f, FnVal::Item(..)));
    let had_unknown = fns.contains(&FnVal::Unknown);
    let can_widen = before.saturating_add(o.len()) > FNS_MAX;
    let new_other = can_widen
        && o.iter()
            .any(|f| !matches!(f, FnVal::Item(..)) && !fns.contains(f));
    fns.extend(o.iter().cloned());
    let union = fns.len();
    widen_fns(fns);
    weft_verified::widen::join_changed(before, union, FNS_MAX, had_item, had_unknown, new_other)
}

/// Replaces the items of `fns` with [`FnVal::Unknown`]. Returns true if `fns` had an
/// item.
fn drop_items(fns: &mut BTreeSet<FnVal>) -> bool {
    if fns.first().is_some_and(|f| matches!(f, FnVal::Item(..))) {
        fns.retain(|f| !matches!(f, FnVal::Item(..)));
        fns.insert(FnVal::Unknown);
        true
    } else {
        false
    }
}

/// The abstract value of one value (`docs/ir.md` 6.6).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AbsVal {
    /// The places that the value can point into (may).
    pub refs: BTreeSet<PlaceId>,
    /// The places of `refs` that only a `ByRef` capture of a closure gives
    /// (must): no `ByMove` capture of the closure points there. A place that
    /// is not in the set is always right. Code that adds a place to `refs` of
    /// a value that can have such places takes it out of the set
    /// ([`Self::add_refs`]).
    pub cells: BTreeSet<PlaceId>,
    /// The function values that the value can be (may).
    pub fns: BTreeSet<FnVal>,
    /// The values of `fns` that the value is not, but that a closure of `fns`
    /// owns (a `ByMove` capture): `|| g()` holds `g`. A run of the value does
    /// not run `g` in place of the closure ([`Self::own_fns`]).
    pub inner: BTreeSet<FnVal>,
    /// The value can hold more than one function value at the same time
    /// (may): `(f, g)`, or a `Vec` with two pushes. `fns` does not count
    /// them: two results of one maker are one value there.
    pub many: bool,
    /// The capability and continuation roots that the value can hold (may).
    pub caps: BTreeSet<PlaceId>,
    /// The task sites that the value can be a handle of (may).
    pub tasks: BTreeSet<SpawnId>,
    /// The value can hold a linear value (may).
    pub linear: bool,
    /// The value holds nothing linear, such as `None` (must).
    pub empty: bool,
    /// The value is `@ uniq` (must).
    pub uniq: bool,
}

impl Default for AbsVal {
    fn default() -> Self {
        Self::none()
    }
}

impl AbsVal {
    /// No value: the identity of the join. It holds nothing, so it is
    /// empty, and each of its values (none) is `@ uniq`.
    pub const fn none() -> Self {
        Self {
            refs: BTreeSet::new(),
            cells: BTreeSet::new(),
            fns: BTreeSet::new(),
            inner: BTreeSet::new(),
            many: false,
            caps: BTreeSet::new(),
            tasks: BTreeSet::new(),
            linear: false,
            empty: true,
            uniq: true,
        }
    }

    /// A plain value: no reference, nothing linear, not `@ uniq`. A
    /// constant and the result of an operator have this value.
    pub const fn plain() -> Self {
        Self {
            refs: BTreeSet::new(),
            cells: BTreeSet::new(),
            fns: BTreeSet::new(),
            inner: BTreeSet::new(),
            many: false,
            caps: BTreeSet::new(),
            tasks: BTreeSet::new(),
            linear: false,
            empty: true,
            uniq: false,
        }
    }

    /// The flag [`Self::many`] with no value: a join says that a value can
    /// hold more than one function value at the same time.
    pub fn several() -> Self {
        Self {
            many: true,
            ..Self::none()
        }
    }

    /// A value that points into `refs`, and holds nothing linear.
    pub fn refs(refs: impl IntoIterator<Item = PlaceId>) -> Self {
        Self {
            refs: refs.into_iter().collect(),
            ..Self::plain()
        }
    }

    /// Adds `refs` to the places that the value can point into, from another
    /// source than a `ByRef` capture ([`Self::cells`]).
    pub fn add_refs(&mut self, refs: impl IntoIterator<Item = PlaceId>) {
        for q in refs {
            self.refs.insert(q);
            self.cells.remove(&q);
        }
    }

    /// A value whose linear part comes from its type: `linear` is true if
    /// the type can hold a linear value.
    pub const fn of_type(linear: bool) -> Self {
        Self {
            refs: BTreeSet::new(),
            cells: BTreeSet::new(),
            fns: BTreeSet::new(),
            inner: BTreeSet::new(),
            many: false,
            caps: BTreeSet::new(),
            tasks: BTreeSet::new(),
            linear,
            empty: !linear,
            uniq: false,
        }
    }

    /// Joins `o` into `self`: a union of the may parts and an intersection
    /// of the must parts. Returns true if `self` changed.
    pub fn join(&mut self, o: &Self) -> bool {
        // The function set has its own test of a change: the widening can make it
        // smaller (`join_fns`). The other sets only grow, so their sizes show a change.
        let cells: BTreeSet<PlaceId> = self
            .cells
            .iter()
            .filter(|q| o.cells.contains(q) || !o.refs.contains(q))
            .chain(o.cells.iter().filter(|q| !self.refs.contains(q)))
            .copied()
            .collect();
        let cells_changed = cells != self.cells;
        self.cells = cells;
        let before = (
            self.refs.len(),
            self.caps.len(),
            self.tasks.len(),
            self.linear,
            self.many,
            self.empty,
            self.uniq,
        );
        self.refs.extend(o.refs.iter().copied());
        // A function value that one side can be is not only in a closure.
        let inner: BTreeSet<FnVal> = self
            .inner
            .union(&o.inner)
            .filter(|f| !self.is_own(f) && !o.is_own(f))
            .cloned()
            .collect();
        let inner_changed = inner != self.inner;
        self.inner = inner;
        let fns_changed = join_fns(&mut self.fns, &o.fns);
        self.caps.extend(o.caps.iter().copied());
        self.tasks.extend(o.tasks.iter().copied());
        self.linear |= o.linear;
        self.many |= o.many;
        self.empty &= o.empty;
        self.uniq &= o.uniq;
        fns_changed
            || inner_changed
            || cells_changed
            || before
                != (
                    self.refs.len(),
                    self.caps.len(),
                    self.tasks.len(),
                    self.linear,
                    self.many,
                    self.empty,
                    self.uniq,
                )
    }

    /// True if a join of `o` into `self` does not change `self` (and so
    /// returns false). It reads `self` and `o` and copies nothing: a large
    /// set that already holds the small set of a join stays as it is.
    /// False when a widening can change `self` (see [`FNS_MAX`]).
    pub fn includes(&self, o: &Self) -> bool {
        // The widening takes out each item and adds `Unknown`. `Item` is
        // the first variant, so an item comes first in the set.
        let widens = self.fns.len() > FNS_MAX
            && (self
                .fns
                .first()
                .is_some_and(|f| matches!(f, FnVal::Item(..)))
                || !self.fns.contains(&FnVal::Unknown));
        !widens
            && (!o.linear || self.linear)
            && (!self.empty || o.empty)
            && (!self.uniq || o.uniq)
            && (self.many || !o.many)
            && o.refs.iter().all(|q| self.refs.contains(q))
            && o.fns.iter().all(|f| self.fns.contains(f))
            && o.own_fns().all(|f| !self.inner.contains(f))
            && o.caps.iter().all(|q| self.caps.contains(q))
            && o.tasks.iter().all(|t| self.tasks.contains(t))
    }

    /// The function values that the value itself can be: `fns` with no value
    /// that only a closure of the value owns.
    pub fn own_fns(&self) -> impl Iterator<Item = &FnVal> {
        self.fns.iter().filter(|f| !self.inner.contains(f))
    }

    /// True if the value itself can be the function value `f`.
    fn is_own(&self, f: &FnVal) -> bool {
        self.fns.contains(f) && !self.inner.contains(f)
    }

    /// The join of `self` and `o`.
    #[must_use]
    pub fn joined(mut self, o: &Self) -> Self {
        self.join(o);
        self
    }
}

/// One step of a move path: a field (or a tuple part, or a payload field),
/// or a variant.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum PathStep {
    /// A field, a tuple part or a field of a payload.
    Field(u32),
    /// A variant of an enum.
    Variant(u32),
}

/// The value of a move path and its parts.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Tree {
    /// The part of the value that no child names.
    pub top: AbsVal,
    /// The values of the parts.
    pub kids: BTreeMap<PathStep, Self>,
    /// Set by [`Self::mark_own_linear`] for a struct literal and for the
    /// value of a parameter with plain parts: the linear flag of `top` is
    /// only the flag of the type of the value (a linear struct), and each
    /// part that a child names holds its own value. The set keeps the
    /// function values, capabilities and tasks of `top` at that time
    /// ([`Self::own_linear`]).
    own: Option<Box<AbsVal>>,
}

/// True if `a` and `b` have the same parts that can make a value linear:
/// function values, capabilities and tasks ([`Tree::own_linear`]).
fn same_holders(a: &AbsVal, b: &AbsVal) -> bool {
    a.fns == b.fns && a.inner == b.inner && a.caps == b.caps && a.tasks == b.tasks
}

impl Tree {
    /// Keeps the references and the function values, but no linear part and
    /// no function value that `once` accepts ([`State::join_values`]).
    /// Returns true if a reference or a function value stays.
    fn keep_shared(&mut self, once: &dyn Fn(&FnVal) -> bool) -> bool {
        self.top.fns.retain(|f| !once(f));
        self.top.inner.retain(|f| !once(f));
        self.top.tasks.clear();
        self.top.linear = false;
        self.top.empty = true;
        let mut some = !self.top.refs.is_empty() || !self.top.fns.is_empty();
        for k in self.kids.values_mut() {
            some |= k.keep_shared(once);
        }
        some
    }

    /// A value with no parts.
    pub const fn leaf(v: AbsVal) -> Self {
        Self {
            top: v,
            kids: BTreeMap::new(),
            own: None,
        }
    }

    /// A value with the parts `kids`.
    pub const fn with_kids(top: AbsVal, kids: BTreeMap<PathStep, Self>) -> Self {
        Self {
            top,
            kids,
            own: None,
        }
    }

    /// Says that the linear flag of `top` is only the flag of the type of
    /// the value, and that the children hold all its parts: a struct
    /// literal, or the value of a parameter with plain parts.
    pub fn mark_own_linear(&mut self) {
        self.own = self.top.linear.then(|| Box::new(self.top.clone()));
    }

    /// True if the linear flag of `top` is still only the flag of the type
    /// of the value: no whole value joined into this node since
    /// [`Self::mark_own_linear`]. A join of a whole value with a linear
    /// flag ends it ([`Self::join_top`], [`Self::join`]), and so does each
    /// change of the function values, capabilities or tasks of `top` (also
    /// one that no code here makes on purpose).
    pub fn own_linear(&self) -> bool {
        self.top.linear
            && self
                .own
                .as_deref()
                .is_some_and(|o| same_holders(o, &self.top))
    }

    /// Joins the whole value `v` into `top`. A linear `v` can hold a linear
    /// value in a part: then the linear flag of `top` is not only the flag
    /// of the type ([`Self::own_linear`]). Returns true if `self` changed.
    pub fn join_top(&mut self, v: &AbsVal) -> bool {
        let lost = v.linear && self.own.take().is_some();
        self.top.join(v) | lost
    }

    /// Makes `top` linear (a linear value can be in it). Then the linear
    /// flag of `top` is not only the flag of the type.
    pub fn set_linear(&mut self) {
        self.top.linear = true;
        self.top.empty = false;
        self.own = None;
    }

    /// No value.
    pub const fn none() -> Self {
        Self::leaf(AbsVal::none())
    }

    /// The value as one abstract value: the join of the top and of each part.
    pub fn flat(&self) -> AbsVal {
        self.flat_without(&[])
    }

    /// The value with no part at or below each path of `skip` (paths
    /// relative to this tree): what the parts with variables of their own
    /// do not hold.
    pub fn flat_without(&self, skip: &[&[PathStep]]) -> AbsVal {
        if skip.iter().any(|s| s.is_empty()) {
            return AbsVal::none();
        }
        let mut v = self.top.clone();
        // The fields of a value are there at the same time.
        let mut fields = 0_usize;
        for (step, k) in &self.kids {
            let below: Vec<&[PathStep]> = skip
                .iter()
                .filter_map(|s| s.split_first().filter(|(h, _)| *h == step).map(|(_, r)| r))
                .collect();
            let part = k.flat_without(&below);
            if matches!(step, PathStep::Field(_)) && !part.fns.is_empty() {
                fields = fields.saturating_add(1);
            }
            v.join(&part);
        }
        v.many |= fields > 1;
        v
    }

    /// The value at `path`. The top of each node above the path joins into
    /// the top of the result: a value that came in as a whole holds the
    /// part too.
    #[must_use]
    pub fn get(&self, path: &[PathStep]) -> Self {
        let (node, above) = self.get_parts(path);
        match node {
            Some(n) => {
                let mut out = n.clone();
                out.join_top(&above);
                out
            }
            None => Self::leaf(above),
        }
    }

    /// The parts of the value at `path` ([`Self::get`]): the node at the
    /// path, if the tree has it, and the join of the tops of the nodes above
    /// it. The tops above hold the part only if a value came in as a whole:
    /// so they can hold more than the part (a linear value of another part).
    /// The linear flag of a top with [`Self::own_linear`] does not join: it
    /// is the flag of the type of that node, not of a part.
    pub fn get_parts(&self, path: &[PathStep]) -> (Option<&Self>, AbsVal) {
        let mut node = self;
        let mut above = AbsVal::none();
        for s in path {
            let Some(k) = node.kids.get(s) else {
                above.join(&node.top);
                return (None, above);
            };
            if node.own_linear() {
                let mut top = node.top.clone();
                top.linear = false;
                top.empty = true;
                above.join(&top);
            } else {
                above.join(&node.top);
            }
            node = k;
        }
        (Some(node), above)
    }

    /// Gives the part at `path` the value `v`. The parts below `path` go
    /// away. The tops above the path stay: they can hold the old value of
    /// the part.
    pub fn set(&mut self, path: &[PathStep], v: Self) {
        match path.split_first() {
            None => *self = v,
            Some((s, rest)) => self.kids.entry(*s).or_insert_with(Self::none).set(rest, v),
        }
    }

    /// Joins `v` into the part at `path` (a weak update).
    pub fn add(&mut self, path: &[PathStep], v: &Self) -> bool {
        match path.split_first() {
            None => self.join(v),
            Some((s, rest)) => self.kids.entry(*s).or_insert_with(Self::none).add(rest, v),
        }
    }

    /// Each place of the value: the places of the top and of each part.
    pub fn places(&self, out: &mut BTreeSet<PlaceId>) {
        out.extend(self.top.refs.iter().copied());
        for k in self.kids.values() {
            k.places(out);
        }
    }

    /// Adds each function item of the top and of each part to `out`.
    pub fn items(&self, out: &mut BTreeSet<FnVal>) {
        out.extend(
            self.top
                .fns
                .iter()
                .filter(|f| matches!(f, FnVal::Item(..)))
                .cloned(),
        );
        for k in self.kids.values() {
            k.items(out);
        }
    }

    /// Replaces the items of the top and of each part with [`FnVal::Unknown`]
    /// (the widening of a loop head, `super::widen`). Returns true if a part
    /// changed.
    pub fn drop_items(&mut self) -> bool {
        let mut changed = drop_items(&mut self.top.fns);
        for k in self.kids.values_mut() {
            changed |= k.drop_items();
        }
        changed
    }

    /// Changes the places of the top and of each part with `f`. `f` gives
    /// true if it changed a set. Returns true if a set changed.
    pub fn map_refs(&mut self, f: &mut dyn FnMut(&mut BTreeSet<PlaceId>) -> bool) -> bool {
        let mut changed = f(&mut self.top.refs);
        for k in self.kids.values_mut() {
            changed |= k.map_refs(f);
        }
        changed
    }

    /// Makes each part at depth `max` (`max` steps below this node) one
    /// summary part: a leaf whose top is the join of the part and of each
    /// part below it ([`Self::flat`]). A read below the summary part gets
    /// the summary ([`Self::get`]), so it gets each value that the parts
    /// below held (a sound result). Returns true if a part changed.
    pub fn limit_depth(&mut self, max: usize) -> bool {
        if max == 0 {
            if self.kids.is_empty() {
                return false;
            }
            let flat = self.flat();
            *self = Self::leaf(flat);
            return true;
        }
        let mut changed = false;
        for k in self.kids.values_mut() {
            changed |= k.limit_depth(max - 1);
        }
        changed
    }

    /// The number of steps of the longest path of parts below this node.
    pub fn depth(&self) -> usize {
        self.kids
            .values()
            .map(|k| k.depth().saturating_add(1))
            .max()
            .unwrap_or(0)
    }

    /// True if a join of `o` into `self` does not change `self` (and so
    /// returns false), part by part ([`AbsVal::includes`]).
    pub fn includes(&self, o: &Self) -> bool {
        self.top.includes(&o.top)
            && (o.own.is_some() || self.own.is_none())
            && o.kids
                .iter()
                .all(|(s, k)| self.kids.get(s).is_some_and(|m| m.includes(k)))
    }

    /// Joins `o` into `self`, part by part. Returns true if `self` changed.
    pub fn join(&mut self, o: &Self) -> bool {
        // A node keeps its mark only if both values have it: a whole value
        // (with no mark) holds its parts in its top.
        let lost = self.own.is_some() && o.own.is_none();
        if lost {
            self.own = None;
        }
        let mut changed = self.top.join(&o.top) | lost;
        for (s, k) in &o.kids {
            if let Some(mine) = self.kids.get_mut(s) {
                changed |= mine.join(k);
            } else {
                self.kids.insert(*s, k.clone());
                changed = true;
            }
        }
        changed
    }
}

/// The key of a local: the body and the local that own its value. An upvar
/// local has the key of its site local.
pub type Key = (BodyId, LocalId);

/// A move path: a local and the steps below it.
pub type Path = (Key, Vec<PathStep>);

/// The state at one point of a component (`docs/ir.md` 6.6).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct State {
    /// The value of each local that can have one.
    vals: Chunked<Rc<Tree>>,
    /// The move paths that can hold a value.
    may: PathSet,
    /// The move paths that must hold a value, but for the holes below them.
    must: PathSet,
    /// The move paths that can have no value: a part that moved or that an
    /// `Uninit` left with no value (may).
    holes: PathSet,
    /// The heap slots (`docs/ir.md` 6.6): for each fact place that is not
    /// a place of a local of the component (behind a reference parameter,
    /// in a place of a caller), the places that the references stored
    /// there can point into (may; a store there is a weak update).
    behind: Rc<BTreeMap<PlaceId, BTreeSet<PlaceId>>>,
    /// The function values of the heap slots (stage F13): for each fact
    /// place that no local of the component owns, the function values that a
    /// store put there (may; a weak update). The places that their
    /// environments point into are in `behind`.
    behind_fns: Rc<BTreeMap<PlaceId, BTreeSet<FnVal>>>,
    /// The heap slots that can hold more than one function value at the same
    /// time (may, [`AbsVal::many`]).
    behind_many: Rc<BTreeSet<PlaceId>>,
    /// The task sites whose handle a value can hold that no local of the
    /// component holds (may, plan stage F18): a handle that went to a
    /// callee, behind a reference, into a task, or that a `detach`
    /// consumed. A task of such a site can still run, so a `join` of a
    /// handle of the site does not end each task of the site.
    lost: Rc<BTreeSet<SpawnId>>,
}

/// The number of locals of one chunk of a [`Chunked`] map.
const CHUNK: u32 = 64;

/// The key of the chunk of local `k`.
const fn chunk_of(k: Key) -> (BodyId, u32) {
    (k.0, k.1 .0 / CHUNK)
}

/// A map from locals to values that the states of the blocks share: the
/// locals go in chunks of [`CHUNK`], and a clone shares each chunk. A
/// change copies the map of the chunks and the one chunk that it changes.
/// So a body with many blocks and many locals (a long chain of calls, a
/// cleanup chain) keeps one copy of each chunk that no block changes, and a
/// clone of a state costs no copy of the values.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Chunked<V: Clone> {
    /// The chunks, by body and chunk number.
    chunks: Rc<Chunks<V>>,
}

/// One chunk of a [`Chunked`] map.
type Chunk<V> = BTreeMap<Key, V>;

/// The key of a chunk: the body and the chunk number.
type ChunkKey = (BodyId, u32);

/// The chunks of a [`Chunked`] map.
type Chunks<V> = BTreeMap<ChunkKey, Rc<Chunk<V>>>;

/// The paths of one local in a [`PathSet`].
type Paths = Rc<BTreeSet<Vec<PathStep>>>;

impl<V: Clone> Default for Chunked<V> {
    fn default() -> Self {
        Self {
            chunks: Rc::new(BTreeMap::new()),
        }
    }
}

impl<V: Clone> Chunked<V> {
    /// The value of local `k`.
    fn get(&self, k: Key) -> Option<&V> {
        self.chunks.get(&chunk_of(k)).and_then(|c| c.get(&k))
    }

    /// Gives local `k` the value `v`.
    fn insert(&mut self, k: Key, v: V) {
        let chunk = Rc::make_mut(&mut self.chunks)
            .entry(chunk_of(k))
            .or_default();
        Rc::make_mut(chunk).insert(k, v);
    }

    /// The value of local `k` to change, with `f` for a new value.
    fn entry(&mut self, k: Key, f: impl FnOnce() -> V) -> &mut V {
        let chunk = Rc::make_mut(&mut self.chunks)
            .entry(chunk_of(k))
            .or_default();
        Rc::make_mut(chunk).entry(k).or_insert_with(f)
    }

    /// The value of local `k` to change, if it has one.
    fn get_mut(&mut self, k: Key) -> Option<&mut V> {
        self.get(k)?;
        let chunk = Rc::make_mut(&mut self.chunks).get_mut(&chunk_of(k))?;
        Rc::make_mut(chunk).get_mut(&k)
    }

    /// Removes the value of local `k`.
    fn remove(&mut self, k: Key) {
        if self.get(k).is_none() {
            return;
        }
        let chunks = Rc::make_mut(&mut self.chunks);
        let c = chunk_of(k);
        if let Some(chunk) = chunks.get_mut(&c) {
            Rc::make_mut(chunk).remove(&k);
            if chunk.is_empty() {
                chunks.remove(&c);
            }
        }
    }

    /// The locals and their values.
    fn iter(&self) -> impl Iterator<Item = (&Key, &V)> {
        self.chunks.values().flat_map(|chunk| chunk.iter())
    }

    /// Removes the values of the locals of each body for which `of` is
    /// true. A chunk holds the locals of one body, so whole chunks go.
    fn remove_bodies(&mut self, of: &dyn Fn(BodyId) -> bool) {
        if self.chunks.keys().any(|c| of(c.0)) {
            Rc::make_mut(&mut self.chunks).retain(|c, _| !of(c.0));
        }
    }

    /// Gives the locals of each body for which `of` is true the values in
    /// `o`. The chunks of these bodies are shared with `o`. Call it after
    /// [`Self::remove_bodies`] with the same `of`.
    fn copy_bodies(&mut self, o: &Self, of: &dyn Fn(BodyId) -> bool) {
        let mut from = o
            .chunks
            .iter()
            .filter(|(c, chunk)| of(c.0) && !chunk.is_empty())
            .peekable();
        if from.peek().is_none() {
            return;
        }
        let chunks = Rc::make_mut(&mut self.chunks);
        for (c, chunk) in from {
            chunks.insert(*c, Rc::clone(chunk));
        }
    }

    /// Shares each chunk of `o` that has the same values as the chunk of
    /// `self`: the values stay, and a later join or comparison of the two
    /// skips the chunk (stage C1.4: a join of the states of many nodes into
    /// one state copied each chunk again).
    fn share_equal(&mut self, o: &Self)
    where
        V: PartialEq,
    {
        if Rc::ptr_eq(&self.chunks, &o.chunks) {
            return;
        }
        let same: Vec<(ChunkKey, Rc<Chunk<V>>)> = o
            .chunks
            .iter()
            .filter(|(c, theirs)| {
                self.chunks
                    .get(c)
                    .is_some_and(|mine| !Rc::ptr_eq(mine, theirs) && **mine == ***theirs)
            })
            .map(|(c, theirs)| (*c, Rc::clone(theirs)))
            .collect();
        if same.is_empty() {
            if *self.chunks == *o.chunks {
                self.chunks = Rc::clone(&o.chunks);
            }
            return;
        }
        let chunks = Rc::make_mut(&mut self.chunks);
        for (c, chunk) in same {
            chunks.insert(c, chunk);
        }
    }

    /// Takes each chunk of `o` whose locals `self` has none of, as it is
    /// (for the joins: a join gives such a local the value of `o`). Returns
    /// true if `self` changed. So a join of a state with few locals and a
    /// state with many does not copy the values one by one (the values that
    /// the closures keep along a cleanup chain, stage C1.4b).
    fn adopt_missing(&mut self, o: &Self) -> bool {
        if Rc::ptr_eq(&self.chunks, &o.chunks) {
            return false;
        }
        let missing: Vec<(ChunkKey, Rc<Chunk<V>>)> = o
            .chunks
            .iter()
            .filter(|(c, chunk)| !chunk.is_empty() && !self.chunks.contains_key(c))
            .map(|(c, chunk)| (*c, Rc::clone(chunk)))
            .collect();
        if missing.is_empty() {
            return false;
        }
        let chunks = Rc::make_mut(&mut self.chunks);
        for (c, chunk) in missing {
            chunks.insert(c, chunk);
        }
        true
    }

    /// The locals and their values, by chunk: a chunk that `o` shares with
    /// `self` is left out (for the joins).
    fn not_shared<'a>(&'a self, o: &'a Self) -> impl Iterator<Item = (&'a Key, &'a V)> {
        self.chunks
            .iter()
            .filter(move |(c, chunk)| o.chunks.get(c).is_none_or(|x| !Rc::ptr_eq(x, chunk)))
            .flat_map(|(_, chunk)| chunk.iter())
    }
}

/// A set of move paths, by local. The set of each local is shared between
/// the states of the blocks, as the trees of [`State`] are: a change copies
/// the set of one local.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct PathSet(Chunked<Paths>);

impl PathSet {
    /// Adds the path `path` of local `key`.
    fn insert(&mut self, key: Key, path: &[PathStep]) {
        if self.0.get(key).is_some_and(|s| s.contains(path)) {
            return;
        }
        let set = self.0.entry(key, Rc::default);
        Rc::make_mut(set).insert(path.to_vec());
    }

    /// Removes the paths of local `key` at or below `path`.
    fn remove_below(&mut self, key: Key, path: &[PathStep]) {
        let Some(set) = self.0.get(key) else {
            return;
        };
        if !set.iter().any(|p| is_prefix(path, p)) {
            return;
        }
        let kept: BTreeSet<Vec<PathStep>> = set
            .iter()
            .filter(|p| !is_prefix(path, p))
            .cloned()
            .collect();
        if kept.is_empty() {
            self.0.remove(key);
        } else {
            self.0.insert(key, Rc::new(kept));
        }
    }

    /// Cuts each path to its first `max` steps. Returns true if a path
    /// changed.
    fn limit_depth(&mut self, max: usize) -> bool {
        let deep: Vec<Key> = self
            .0
            .iter()
            .filter(|(_, s)| s.iter().any(|p| p.len() > max))
            .map(|(k, _)| *k)
            .collect();
        for &k in &deep {
            if let Some(set) = self.0.get(k) {
                let cut = set
                    .iter()
                    .map(|p| p.iter().take(max).copied().collect())
                    .collect();
                self.0.insert(k, Rc::new(cut));
            }
        }
        !deep.is_empty()
    }

    /// The paths of local `key`.
    fn of(&self, key: Key) -> impl Iterator<Item = &Vec<PathStep>> {
        self.0.get(key).into_iter().flat_map(|s| s.iter())
    }

    /// Adds each path of `o`. Returns true if `self` changed.
    fn union(&mut self, o: &Self) -> bool {
        let adopted = self.0.adopt_missing(&o.0);
        let mut new: Vec<(Key, Paths)> = Vec::new();
        for (k, theirs) in o.0.not_shared(&self.0) {
            match self.0.get(*k) {
                Some(mine) if Rc::ptr_eq(mine, theirs) => {}
                Some(mine) => {
                    if !theirs.iter().all(|p| mine.contains(p)) {
                        let mut all = (**mine).clone();
                        all.extend(theirs.iter().cloned());
                        new.push((*k, Rc::new(all)));
                    }
                }
                None => new.push((*k, Rc::clone(theirs))),
            }
        }
        let changed = adopted || !new.is_empty();
        for (k, v) in new {
            self.0.insert(k, v);
        }
        changed
    }

    /// Keeps only the paths that `o` has too. Returns true if `self`
    /// changed.
    fn intersect(&mut self, o: &Self) -> bool {
        let mut new: Vec<(Key, Option<Paths>)> = Vec::new();
        for (k, mine) in self.0.not_shared(&o.0) {
            match o.0.get(*k) {
                Some(theirs) if Rc::ptr_eq(mine, theirs) => {}
                Some(theirs) => {
                    if mine.iter().any(|p| !theirs.contains(p)) {
                        let kept: BTreeSet<Vec<PathStep>> = mine
                            .iter()
                            .filter(|p| theirs.contains(*p))
                            .cloned()
                            .collect();
                        new.push((*k, (!kept.is_empty()).then(|| Rc::new(kept))));
                    }
                }
                None => new.push((*k, None)),
            }
        }
        let changed = !new.is_empty();
        for (k, v) in new {
            match v {
                Some(v) => self.0.insert(k, v),
                None => self.0.remove(k),
            }
        }
        changed
    }
}

/// True if `a` is a prefix of `b` (or equal to it).
fn is_prefix(a: &[PathStep], b: &[PathStep]) -> bool {
    a.len() <= b.len() && a.iter().zip(b).all(|(x, y)| x == y)
}

impl State {
    /// The empty state: no local has a value.
    pub fn new() -> Self {
        Self::default()
    }

    /// The value of the move path `path` of local `key`. A local with no
    /// value gives [`Tree::none`].
    pub fn value(&self, key: Key, path: &[PathStep]) -> Tree {
        self.vals.get(key).map_or_else(Tree::none, |t| t.get(path))
    }

    /// The parts of the value of the move path `path` of local `key`
    /// ([`Tree::get_parts`]): the node at the path, if the tree has it, and
    /// the join of the tops above it.
    pub fn value_parts(&self, key: Key, path: &[PathStep]) -> (Option<Tree>, AbsVal) {
        match self.vals.get(key) {
            Some(t) => {
                let (node, above) = t.get_parts(path);
                (node.cloned(), above)
            }
            None => (Some(Tree::none()), AbsVal::none()),
        }
    }

    /// The tree of local `key`, if it has one.
    pub fn tree(&self, key: Key) -> Option<&Tree> {
        self.vals.get(key).map(Rc::as_ref)
    }

    /// Gives local `key` the value `v` and no may part, must part or holes:
    /// the local ended, but a closure that captured it keeps the value that
    /// it had (a `Kept` or a `ByRef` capture of a local of a handled body
    /// that runs after the `handle`, plan stage F15).
    pub fn keep_value(&mut self, key: Key, v: Tree) {
        *self.vals.entry(key, || Rc::new(Tree::none())) = Rc::new(v);
    }

    /// Gives the move path `path` of local `key` the value `v` (a strong
    /// update): it can and must hold a value now, and its parts get the
    /// parts of `v`.
    pub fn write(&mut self, key: Key, path: &[PathStep], v: Tree) {
        // A task handle that the new value overwrites: its task runs on, and
        // no value holds it now (plan stage F18).
        let old: Vec<SpawnId> = self
            .vals
            .get(key)
            .map(|t| t.get(path).flat().tasks.into_iter().collect())
            .unwrap_or_default();
        self.lose_tasks(old);
        Rc::make_mut(self.vals.entry(key, || Rc::new(Tree::none()))).set(path, v);
        self.may.remove_below(key, path);
        self.must.remove_below(key, path);
        self.holes.remove_below(key, path);
        self.may.insert(key, path);
        self.must.insert(key, path);
    }

    /// Keeps only the function values of the value of local `key` (each part)
    /// for which `keep` is true (plan stage R0z Z6: the cut of a dispatch arm,
    /// `super::transfer::dispatch_cut`). Returns true if a function value
    /// stays.
    pub fn cut_fns(&mut self, key: Key, keep: &dyn Fn(&FnVal) -> bool) -> bool {
        fn cut(t: &mut Tree, keep: &dyn Fn(&FnVal) -> bool, any: &mut bool) {
            t.top.fns.retain(|f| keep(f));
            *any |= !t.top.fns.is_empty();
            for k in t.kids.values_mut() {
                cut(k, keep, any);
            }
        }
        let mut any = false;
        if let Some(t) = self.vals.get_mut(key) {
            cut(Rc::make_mut(t), keep, &mut any);
        }
        any
    }

    /// Joins `v` into the move path `path` of local `key` (a weak update:
    /// a store through a reference or into an element). The path can hold a
    /// value now.
    pub fn add(&mut self, key: Key, path: &[PathStep], v: &Tree) {
        Rc::make_mut(self.vals.entry(key, || Rc::new(Tree::none()))).add(path, v);
        self.may.insert(key, path);
    }

    /// The move path `path` of local `key` has no value now: a move, a
    /// `Consume`, an `Uninit`. With an empty path, the whole local.
    pub fn clear(&mut self, key: Key, path: &[PathStep]) {
        self.may.remove_below(key, path);
        self.must.remove_below(key, path);
        self.holes.remove_below(key, path);
        if path.is_empty() {
            self.vals.remove(key);
        } else {
            if let Some(t) = self.vals.get_mut(key) {
                Rc::make_mut(t).set(path, Tree::none());
            }
            // The paths above the cleared part keep their other parts.
            self.holes.insert(key, path);
        }
    }

    /// Adds a hole at the move path `path` of local `key`: the part can have
    /// no value (a part of a moved value that had no value).
    pub fn add_hole(&mut self, key: Key, path: &[PathStep]) {
        self.holes.insert(key, path);
    }

    /// The holes of local `key` at or below the move path `path`, relative
    /// to `path`.
    pub fn holes_below(&self, key: Key, path: &[PathStep]) -> Vec<Vec<PathStep>> {
        self.holes
            .of(key)
            .filter(|p| is_prefix(path, p))
            .filter_map(|p| p.get(path.len()..).map(<[PathStep]>::to_vec))
            .collect()
    }

    /// True if a new value of the move path `path` of local `key` goes into
    /// a value that is there: a path above `path` got a value on each path
    /// to this point, and no hole is above `path`. A hole at or below
    /// `path` can be there.
    pub fn holds_above(&self, key: Key, path: &[PathStep]) -> bool {
        self.must
            .of(key)
            .any(|p| p.len() < path.len() && is_prefix(p, path))
            && !self
                .holes
                .of(key)
                .any(|h| h.len() < path.len() && is_prefix(h, path))
    }

    /// True if the move path `root` of local `key`, or a path above it, got
    /// a value on each path to this point.
    pub fn must_reach(&self, key: Key, root: &[PathStep]) -> bool {
        self.must.of(key).any(|p| is_prefix(p, root))
    }

    /// True if local `key` can hold a value, or a value of a part.
    pub fn may_hold(&self, key: Key) -> bool {
        self.may.of(key).next().is_some()
    }

    /// True if the move path `path` of local `key` must hold a value: the
    /// path or a path above it got a value on each path to this point, and
    /// no hole overlaps the path.
    pub fn must_hold(&self, key: Key, path: &[PathStep]) -> bool {
        self.must.of(key).any(|p| is_prefix(p, path))
            && !self
                .holes
                .of(key)
                .any(|p| is_prefix(p, path) || is_prefix(path, p))
    }

    /// Each local that has a value, with its value.
    pub fn trees(&self) -> impl Iterator<Item = (&Key, &Tree)> {
        self.vals.iter().map(|(k, t)| (k, &**t))
    }

    /// The function values that the value of each local holds.
    #[must_use]
    pub fn fns(&self) -> BTreeMap<Key, BTreeSet<FnVal>> {
        let all = self.vals.iter().map(|(k, t)| (*k, t.flat().fns));
        all.filter(|x| !x.1.is_empty()).collect()
    }

    /// The places of the value of each local: the places of each part of
    /// its tree (for the widening at a loop head, `super::widen`).
    pub fn places(&self) -> BTreeMap<Key, BTreeSet<PlaceId>> {
        let mut out: BTreeMap<Key, BTreeSet<PlaceId>> = BTreeMap::new();
        for (k, t) in self.vals.iter() {
            let mut ps = BTreeSet::new();
            t.places(&mut ps);
            if !ps.is_empty() {
                out.insert(*k, ps);
            }
        }
        out
    }

    /// Changes the places of each part of the value of local `key` with
    /// `f` (`super::widen`). Only a tree that changes is copied.
    pub fn map_refs(&mut self, key: Key, f: &mut dyn FnMut(&mut BTreeSet<PlaceId>) -> bool) {
        let Some(t) = self.vals.get(key) else {
            return;
        };
        let mut copy = (**t).clone();
        if copy.map_refs(f) {
            self.vals.insert(key, Rc::new(copy));
        }
    }

    /// Makes each part of the value of each local at depth `max` one
    /// summary part ([`Tree::limit_depth`], `super::widen`). Only a tree
    /// that changes is copied. A hole below depth `max` becomes a hole at
    /// that depth: the whole part can have no value there (a sound result,
    /// the holes are a may set). Returns true if a value or a hole changed.
    pub fn limit_depth(&mut self, max: usize) -> bool {
        let deep: Vec<Key> = self
            .vals
            .iter()
            .filter(|(_, t)| t.depth() > max)
            .map(|(k, _)| *k)
            .collect();
        for &k in &deep {
            if let Some(t) = self.vals.get(k) {
                let mut copy = (**t).clone();
                copy.limit_depth(max);
                self.vals.insert(k, Rc::new(copy));
            }
        }
        let holes = self.holes.limit_depth(max);
        holes || !deep.is_empty()
    }

    /// Removes the value, the may part, the must part and the holes of each
    /// local of a body for which `of` is true: the locals of a frame that
    /// ended (a handled body, a clause, plan stage F14).
    pub fn remove_bodies(&mut self, of: &dyn Fn(BodyId) -> bool) {
        self.vals.remove_bodies(of);
        self.may.0.remove_bodies(of);
        self.must.0.remove_bodies(of);
        self.holes.0.remove_bodies(of);
    }

    /// True if a local of a body for which `of` is true has a value.
    #[must_use]
    pub fn has_bodies(&self, of: &dyn Fn(BodyId) -> bool) -> bool {
        self.vals.chunks.keys().any(|c| of(c.0))
    }

    /// A copy of `self` where each local of a body for which `of` is true has
    /// its value, its may part, its must part and its holes from `o`: the
    /// locals of a clause keep their values across a `resume`, and the
    /// other locals get the values at the end of the handled body (plan
    /// stage F14).
    #[must_use]
    pub fn with_bodies_of(&self, o: &Self, of: &dyn Fn(BodyId) -> bool) -> Self {
        let mut out = self.clone();
        out.remove_bodies(of);
        out.vals.copy_bodies(&o.vals, of);
        out.may.0.copy_bodies(&o.may.0, of);
        out.must.0.copy_bodies(&o.must.0, of);
        out.holes.0.copy_bodies(&o.holes.0, of);
        out.lose_tasks(o.lost.iter().copied());
        out
    }

    /// A copy of `self` where the value of each local also has its value in
    /// `o`. None if that changes nothing.
    #[must_use]
    pub fn with_values_of(&self, o: &Self) -> Option<Self> {
        let mut out: Option<Self> = None;
        for (k, t) in o.vals.iter() {
            let mut j = match self.vals.get(*k) {
                Some(mine) if Rc::ptr_eq(mine, t) || mine.includes(t) => continue,
                Some(mine) => (**mine).clone(),
                None => Tree::none(),
            };
            if j.join(t) {
                let out = out.get_or_insert_with(|| self.clone());
                out.vals.insert(*k, Rc::new(j));
            }
        }
        out
    }

    /// Joins the value in `o` of each local of a body for which `of` is
    /// false into its value in `self`, if `self` has one. The may parts, the
    /// must parts and the holes stay. After a `resume`, a local of the site
    /// has its value at the end of the handled body (in the terms of the
    /// site) and its value at the resume point (in the terms of the clause:
    /// a reference that the clause put there points below a parameter of
    /// the clause, plan stage F14).
    pub fn join_values_but(&mut self, o: &Self, of: &dyn Fn(BodyId) -> bool) {
        let mut new: Vec<(Key, Rc<Tree>)> = Vec::new();
        for (k, t) in o.vals.iter() {
            if of(k.0) {
                continue;
            }
            if let Some(mine) = self.vals.get(*k) {
                if Rc::ptr_eq(mine, t) || mine.includes(t) || **mine == **t {
                    continue;
                }
                let mut j = (**mine).clone();
                if j.join(t) {
                    new.push((*k, Rc::new(j)));
                }
            }
        }
        for (k, t) in new {
            self.vals.insert(k, t);
        }
    }

    /// [`State::join_values_but`] with no join for the locals `strong`: they
    /// keep their value in `self` (a strong update after a `resume`, stage
    /// R0k-d1, `clause::must_written`).
    pub fn join_values_but_keys(
        &mut self,
        o: &Self,
        of: &dyn Fn(BodyId) -> bool,
        strong: &std::collections::BTreeSet<Key>,
    ) {
        if strong.is_empty() {
            self.join_values_but(o, of);
            return;
        }
        self.join_values_but(o, &|b| of(b) || strong.iter().any(|k| k.0 == b));
        // The other locals of the bodies of `strong` still join.
        let mut new: Vec<(Key, Rc<Tree>)> = Vec::new();
        for (k, t) in o.vals.iter() {
            if of(k.0) || strong.contains(k) || !strong.iter().any(|x| x.0 == k.0) {
                continue;
            }
            if let Some(mine) = self.vals.get(*k) {
                if Rc::ptr_eq(mine, t) || mine.includes(t) || **mine == **t {
                    continue;
                }
                let mut j = (**mine).clone();
                if j.join(t) {
                    new.push((*k, Rc::new(j)));
                }
            }
        }
        for (k, t) in new {
            self.vals.insert(k, t);
        }
    }

    /// Joins `o` into `self`: a union of the values and of the may parts,
    /// and an intersection of the must parts. Returns true if `self`
    /// changed.
    pub fn join(&mut self, o: &Self) -> bool {
        let adopted = self.vals.adopt_missing(&o.vals);
        let mut new: Vec<(Key, Rc<Tree>)> = Vec::new();
        for (k, t) in o.vals.not_shared(&self.vals) {
            match self.vals.get(*k) {
                // A value that holds `t` already stays: no copy of a large
                // value for each join of a small one (a closure local that
                // holds many closures, `s5r/p/scale400.wf`, stage C1.4b).
                Some(mine) if Rc::ptr_eq(mine, t) || mine.includes(t) || **mine == **t => {}
                Some(mine) => {
                    let mut joined = (**mine).clone();
                    if joined.join(t) {
                        new.push((*k, Rc::new(joined)));
                    }
                }
                None => new.push((*k, Rc::clone(t))),
            }
        }
        let mut changed = adopted || !new.is_empty();
        for (k, t) in new {
            self.vals.insert(k, t);
        }
        changed |= self.may.union(&o.may);
        changed |= self.must.intersect(&o.must);
        changed |= self.holes.union(&o.holes);
        if !Rc::ptr_eq(&self.behind, &o.behind) {
            for (q, refs) in o.behind.iter() {
                changed |= self.store_behind(*q, refs.iter().copied());
            }
        }
        if !Rc::ptr_eq(&self.behind_fns, &o.behind_fns) {
            for (q, fns) in o.behind_fns.iter() {
                changed |= self.store_fns_behind(*q, fns.iter().cloned());
            }
        }
        for &q in o.behind_many.iter() {
            changed |= self.store_many_behind(q);
        }
        changed |= self.lose_tasks(o.lost.iter().copied());
        self.vals.share_equal(&o.vals);
        self.may.0.share_equal(&o.may.0);
        self.must.0.share_equal(&o.must.0);
        self.holes.0.share_equal(&o.holes.0);
        changed
    }

    /// Joins the references and the function values of `o` into `self`: of
    /// the locals and behind the places. A linear value and a function value
    /// that `once` accepts stay out: they are in one place only, and the
    /// facts must see where they come in. The may and must parts stay.
    /// Returns true if `self` changed. A local with no value in `self` gets
    /// one only with `new_locals`.
    pub fn join_values(
        &mut self,
        o: &Self,
        once: &dyn Fn(&FnVal) -> bool,
        new_locals: bool,
    ) -> bool {
        let mut new: Vec<(Key, Rc<Tree>)> = Vec::new();
        for (k, t) in o.vals.not_shared(&self.vals) {
            let have = self.vals.get(*k);
            if have.is_some_and(|mine| Rc::ptr_eq(mine, t) || mine.includes(t)) {
                continue;
            }
            let mut t = (**t).clone();
            if !t.keep_shared(once) {
                continue;
            }
            match have {
                Some(mine) => {
                    let mut joined = (**mine).clone();
                    if joined.join(&t) {
                        new.push((*k, Rc::new(joined)));
                    }
                }
                None if new_locals => new.push((*k, Rc::new(t))),
                None => {}
            }
        }
        let mut changed = !new.is_empty();
        for (k, t) in new {
            self.vals.insert(k, t);
        }
        for (q, refs) in o.behind.iter() {
            changed |= self.store_behind(*q, refs.iter().copied());
        }
        for (q, fns) in o.behind_fns.iter() {
            changed |= self.store_fns_behind(*q, fns.iter().filter(|f| !once(f)).cloned());
        }
        for &q in o.behind_many.iter() {
            changed |= self.store_many_behind(q);
        }
        changed
    }

    /// Adds the task sites `ts` to the sites whose handle no local holds
    /// (plan stage F18). Returns true if the set changed.
    pub fn lose_tasks(&mut self, ts: impl IntoIterator<Item = SpawnId>) -> bool {
        let new: Vec<SpawnId> = ts.into_iter().filter(|t| !self.lost.contains(t)).collect();
        if new.is_empty() {
            return false;
        }
        Rc::make_mut(&mut self.lost).extend(new);
        true
    }

    /// Removes the task sites `ts` from the lost sites: a value of a local
    /// holds their handle again (a generic identity gives it back, plan
    /// stage F20).
    pub fn find_tasks(&mut self, ts: &BTreeSet<SpawnId>) {
        if ts.iter().any(|t| self.lost.contains(t)) {
            Rc::make_mut(&mut self.lost).retain(|t| !ts.contains(t));
        }
    }

    /// The task sites whose handle a value can hold that no local of the
    /// component holds (plan stage F18).
    pub fn lost_tasks(&self) -> &BTreeSet<SpawnId> {
        &self.lost
    }

    /// Joins the heap slots of `o` (`behind`, `behind_fns`) into `self`; the
    /// values of the locals stay. Returns true if `self` changed.
    pub fn join_heap(&mut self, o: &Self) -> bool {
        let mut changed = false;
        if !Rc::ptr_eq(&self.behind, &o.behind) {
            for (q, refs) in o.behind.iter() {
                changed |= self.store_behind(*q, refs.iter().copied());
            }
        }
        if !Rc::ptr_eq(&self.behind_fns, &o.behind_fns) {
            for (q, fns) in o.behind_fns.iter() {
                changed |= self.store_fns_behind(*q, fns.iter().cloned());
            }
        }
        for &q in o.behind_many.iter() {
            changed |= self.store_many_behind(q);
        }
        changed |= self.lose_tasks(o.lost.iter().copied());
        changed
    }

    /// A store of the function values `fns` at the fact place `q` that no
    /// local of the component owns (a heap slot, stage F13). Returns true if
    /// the slot changed. A slot with more than [`FNS_MAX`] values widens.
    pub fn store_fns_behind(&mut self, q: PlaceId, fns: impl IntoIterator<Item = FnVal>) -> bool {
        let new: Vec<FnVal> = fns
            .into_iter()
            .filter(|f| self.behind_fns.get(&q).is_none_or(|have| !have.contains(f)))
            .collect();
        if new.is_empty() {
            return false;
        }
        let slot = Rc::make_mut(&mut self.behind_fns).entry(q).or_default();
        let before = slot.clone();
        slot.extend(new);
        widen_fns(slot);
        *slot != before
    }

    /// The heap slot at the fact place `q` can hold more than one function
    /// value at the same time. Returns true if the state changed.
    pub fn store_many_behind(&mut self, q: PlaceId) -> bool {
        !self.behind_many.contains(&q) && Rc::make_mut(&mut self.behind_many).insert(q)
    }

    /// The heap slots that can hold more than one function value at the same
    /// time ([`AbsVal::many`]).
    pub fn behind_many(&self) -> &BTreeSet<PlaceId> {
        &self.behind_many
    }

    /// The function values of the heap slots: each place that got a store of
    /// a function value, and the values (stage F13).
    pub fn behind_fns(&self) -> &BTreeMap<PlaceId, BTreeSet<FnVal>> {
        &self.behind_fns
    }

    /// A store of references that point into `refs` at the fact place `q`
    /// that no local of the component owns (a heap slot). Returns true if
    /// the slot changed.
    pub fn store_behind(&mut self, q: PlaceId, refs: impl IntoIterator<Item = PlaceId>) -> bool {
        let new: Vec<PlaceId> = refs
            .into_iter()
            .filter(|r| self.behind.get(&q).is_none_or(|have| !have.contains(r)))
            .collect();
        if new.is_empty() {
            return false;
        }
        Rc::make_mut(&mut self.behind)
            .entry(q)
            .or_default()
            .extend(new);
        true
    }

    /// The heap slots: each place that got a store, and the places that the
    /// stored references can point into.
    pub fn behind(&self) -> &BTreeMap<PlaceId, BTreeSet<PlaceId>> {
        &self.behind
    }

    /// True if a value of a local or a heap slot has a function item that `old` does
    /// not have (`super::widen`, plan stage R0z WIDEN32).
    pub fn has_new_items(&self, old: &Self) -> bool {
        let (keys, slots) = self.new_items(old);
        !keys.is_empty() || !slots.is_empty()
    }

    /// The locals and the heap slots whose value has a function item that `old` does not
    /// have.
    fn new_items(&self, old: &Self) -> (Vec<Key>, Vec<PlaceId>) {
        let mut keys = Vec::new();
        for (k, t) in self.vals.iter() {
            let was = old.vals.get(*k);
            if was.is_some_and(|o| Rc::ptr_eq(o, t)) {
                continue;
            }
            let mut have = BTreeSet::new();
            t.items(&mut have);
            if have.is_empty() {
                continue;
            }
            let mut had = BTreeSet::new();
            if let Some(o) = was {
                o.items(&mut had);
            }
            if have.iter().any(|f| !had.contains(f)) {
                keys.push(*k);
            }
        }
        let slots = if Rc::ptr_eq(&self.behind_fns, &old.behind_fns) {
            Vec::new()
        } else {
            self.behind_fns
                .iter()
                .filter(|(q, fns)| {
                    let had = old.behind_fns.get(q);
                    fns.iter()
                        .any(|f| matches!(f, FnVal::Item(..)) && had.is_none_or(|h| !h.contains(f)))
                })
                .map(|(q, _)| *q)
                .collect()
        };
        (keys, slots)
    }

    /// The widening of the function items at a loop head that needs many visits
    /// (`super::widen`, plan stage R0z WIDEN32): each value of a local and each heap
    /// slot that has an item that `old` (the state at the head before the join) does not
    /// have loses its items for [`FnVal::Unknown`]. The other function values are
    /// finite, so the head then ends in a bound of visits that does not depend on
    /// [`FNS_MAX`]. Returns true if a value changed.
    pub fn widen_new_items(&mut self, old: &Self) -> bool {
        let (keys, grown) = self.new_items(old);
        let mut new: Vec<(Key, Rc<Tree>)> = Vec::new();
        for k in keys {
            if let Some(t) = self.vals.get(k) {
                let mut c = (**t).clone();
                if c.drop_items() {
                    new.push((k, Rc::new(c)));
                }
            }
        }
        let mut changed = !new.is_empty();
        for (k, t) in new {
            self.vals.insert(k, t);
        }
        if !grown.is_empty() {
            let slots = Rc::make_mut(&mut self.behind_fns);
            for q in grown {
                if let Some(fns) = slots.get_mut(&q) {
                    changed |= drop_items(fns);
                }
            }
        }
        changed
    }

    /// Changes the places of each heap slot with `f` (`super::widen`). `f`
    /// gets the place of the slot and gives true if it changed the set.
    pub fn map_behind(&mut self, f: &mut dyn FnMut(PlaceId, &mut BTreeSet<PlaceId>) -> bool) {
        let mut copy = (*self.behind).clone();
        let mut changed = false;
        for (q, refs) in &mut copy {
            changed |= f(*q, refs);
        }
        if changed {
            self.behind = Rc::new(copy);
        }
    }
}
