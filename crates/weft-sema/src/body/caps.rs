//! Capabilities: where a function value that performs through a local handler goes.
//!
//! A handler capability lives only while its handled body runs. A function value
//! that performs through the capability must not leave that body (W0313): not as
//! the result, not through a local outside the body, and not to a place or code
//! that can keep it. A value in a local of the body goes out of scope with it.

use std::collections::BTreeSet;
use weft_syntax::diag::Code;

use super::{
    effects, CapId, EffectId, FnId, FnInfo, Lower, NodeId, PlaceId, RootKind, Span, Summary, Ty,
    Val, VarId,
};

/// One element of the capability set of a value (`Val::caps`, the `caps` of a
/// local): the capability of a local handler that a call of the value can
/// perform through, or a mark. A mark is not a handler: each set keeps the two
/// apart by type, so a user of the set does not need to filter the marks.
///
/// The order of the variants is the order of the old encoding in the high bits
/// of a `CapId`: the capabilities first, then the marks. A loop over a set
/// visits them in this order.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Held {
    /// The capability of a local handler.
    Cap(CapId),
    /// A function value that a callee makes and gives back inside its result,
    /// for example in a field of a struct. The body does not follow it. It can
    /// reach what the value points into, so a task that runs it can change and
    /// read those places (ADR 0006).
    Made,
    /// A function value that the body cannot follow. Such a value comes from a
    /// parameter of a closure or a clause, or from an operation of a handler of a
    /// caller. A task that runs it is W0314.
    UnknownFn,
    /// A function value of this parameter of the function.
    Param(usize),
    /// A closure that performs this effect (an index in `Program::effects`)
    /// through a handler outside the function.
    Escapes(EffectId),
    /// A closure that is not `many`. The local that holds it is not `many`
    /// either (W0503).
    NotMany,
    /// A closure that refers to a nonportable value. The mark goes where the
    /// capabilities of the value go, also into a field of type `fn()` or a
    /// `Vec<fn()>`. The local that holds it is nonportable.
    Nonportable,
    /// The values that a `resume` of the handler behind the capability gives to
    /// the handled computation (`resumed_cap`).
    Resumed(CapId),
    /// A function value that an operation of a handler of a caller gives. A
    /// call of it can perform through each local handler around the call: the
    /// body does not know its effects (issue #142). It also has `UnknownFn`.
    OuterOp,
}

impl Held {
    /// Returns the capability of a local handler, or `None` for a mark.
    pub const fn cap(self) -> Option<CapId> {
        match self {
            Self::Cap(c) => Some(c),
            _ => None,
        }
    }
}

/// The mark of a value that holds a closure that refers to a nonportable value.
pub(super) const NONPORTABLE: Held = Held::Nonportable;

/// The mark of a value that holds a closure that is not `many`.
pub(super) const NOT_MANY: Held = Held::NotMany;

/// The mark of a value that can hold a function value that the body cannot
/// follow.
pub(super) const UNKNOWN_FN: Held = Held::UnknownFn;

/// The mark of a value that can hold a function value that an operation of a
/// handler of a caller gives (issue #142).
pub(super) const OUTER_OP: Held = Held::OuterOp;

/// The mark of a value that can hold a function value that a callee makes.
pub(super) const MADE: Held = Held::Made;

/// Returns the mark of a closure that performs effect `e` (an index in
/// `Program::effects`) through a handler outside the function.
pub(super) const fn escaped_cap(e: EffectId) -> Held {
    Held::Escapes(e)
}

/// Returns the mark of a value that can hold a function value of parameter `i`.
pub(super) const fn param_cap(i: usize) -> Held {
    Held::Param(i)
}

/// What a mark of a task value means for W0314 (`Lower::task_marks`).
pub(super) enum TaskMark {
    /// A closure performs this effect through a handler outside the function.
    Escapes(EffectId),
    /// A function value of this parameter of the function.
    Param(usize),
    /// A function value that the body cannot follow.
    Unknown,
}

/// Returns the mark of the values that a `resume` of the handler behind `cap` gives
/// to the handled computation. An operation result carries the mark, and
/// `Lower::expand_caps` replaces it with the capabilities of those values when the
/// clauses are lowered.
pub(super) const fn resumed_cap(cap: CapId) -> Held {
    Held::Resumed(cap)
}

/// A function value that can live after the node that gives it away.
#[derive(Clone, Debug)]
pub(super) struct Kept {
    /// The capabilities that a call of the value can perform through.
    pub caps: BTreeSet<Held>,
    /// Where the value goes.
    pub to: KeptTo,
}

/// Where a kept function value goes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum KeptTo {
    /// A place that the body does not follow: a field, an element, a container or
    /// a callee that stores it.
    Stored,
    /// Code that the body does not know: it can keep the value.
    Given,
}

/// A function value that a node gives to an operation of a local handler. A
/// clause that runs its parameter as a task makes it a task (W0314).
#[derive(Clone, Debug)]
pub(super) struct OpFn {
    /// The capability of the handler.
    pub cap: CapId,
    /// The operation, or `None` for any operation: a callee performs it.
    pub op: Option<usize>,
    /// The argument position, or `None` for any.
    pub pos: Option<usize>,
    /// The value.
    pub info: FnInfo,
    /// The effect row of its type.
    pub row: Option<Vec<String>>,
    /// The capabilities of the function values that it holds.
    pub held: BTreeSet<Held>,
    /// The span of the argument.
    pub span: Span,
}

/// The state of a handled body at its start, to find what leaves it.
#[derive(Clone, Copy, Debug)]
pub(super) struct HandleStart {
    /// The number of locals: a local below it is declared outside the body.
    pub locals: usize,
    /// The number of kept values.
    pub kept: usize,
}

impl Lower<'_> {
    /// Returns the capabilities that a call of a function value in `v` can perform
    /// through: of its summary, of its parts, and of the closures in its type.
    pub(super) fn val_caps(&self, v: &Val) -> BTreeSet<Held> {
        let mut out = v.caps.clone();
        let info = self.fn_info(v);
        if let Some(f) = info.item {
            self.item_marks(f, &mut out);
        }
        if let Some(s) = info.summary {
            self.summary_marks(s, &mut out);
            out.extend(self.closure_caps(s));
            // A closure can call or return what it captures.
            for &c in &self.closures[s].captures {
                if let Some(l) = self.local_of(c) {
                    out.extend(self.locals[l].caps.iter().copied());
                }
            }
        }
        for p in v.parts.iter().flatten() {
            out.extend(self.val_caps(p));
        }
        self.ty_caps(&v.ty, &mut out);
        // A part of a local, for example a field, can hold what the local holds.
        let owner = v.local.or_else(|| v.place.as_ref().and_then(|p| p.owner));
        if let (Some(l), true) = (owner, self.has_fn(&v.ty)) {
            out.extend(self.locals[l].caps.iter().copied());
        }
        // A place behind a reference holds what the local that owns it holds, or
        // what the caller gives behind a reference parameter.
        if let (Some(lv), true) = (&v.place, self.has_fn(&v.ty)) {
            out.extend(self.behind_ref_marks(&lv.places));
            if lv.through_ref {
                out.extend(self.place_caps(&lv.places));
                out.extend(lv.held.iter().copied());
            }
        }
        // A reference to a value that holds function values: a copy can come out
        // of it through the reference.
        if self.points_to_fn(&v.ty) {
            out.extend(self.place_caps(&v.refs));
            out.extend(self.behind_ref_marks(&v.refs));
        }
        out
    }

    /// Returns the marks of the function values at places `ps` behind a reference
    /// parameter. A parameter of the function gives `param_cap`, also for a place
    /// behind the references that it points to. A parameter of a closure or a
    /// clause gives `UNKNOWN_FN`.
    pub(super) fn behind_ref_marks(&self, ps: &[PlaceId]) -> BTreeSet<Held> {
        let mut out = BTreeSet::new();
        for &p in ps {
            let root = self.facts.place(p).root;
            match self.facts.roots[root.index()].kind {
                RootKind::Param => {
                    if let Some(&(0, i)) = self.param_of_root.get(&root) {
                        out.insert(param_cap(i));
                    } else if let Some(&i) = self.held_of.get(&root) {
                        out.insert(param_cap(i));
                    }
                }
                RootKind::Arg => {
                    out.insert(UNKNOWN_FN);
                }
                RootKind::Local | RootKind::Group => {}
            }
        }
        out
    }

    /// Returns the capabilities that closure `s` performs through, except those of
    /// the handlers that it installs itself.
    fn closure_caps(&self, s: usize) -> BTreeSet<Held> {
        let sum = &self.closures[s];
        sum.performs
            .difference(&sum.own_caps)
            .map(|&c| Held::Cap(c))
            .collect()
    }

    /// Adds the marks of closure `s`: its modes, the effects that it performs
    /// through handlers outside the function, and the function parameters that
    /// it calls.
    fn summary_marks(&self, s: usize, out: &mut BTreeSet<Held>) {
        self.mode_marks(s, out);
        let sum = &self.closures[s];
        for e in sum.escapes.iter().chain(&sum.row) {
            if let Some(id) = effects::by_identity(self.prog, e) {
                out.insert(escaped_cap(id));
            }
        }
        for &p in sum.passthrough.iter().chain(&sum.params) {
            out.insert(param_cap(p));
        }
        for &f in &sum.items {
            self.item_marks(f, out);
        }
    }

    /// Adds the marks of function item `f` as a value: the effects of its
    /// signature and of its tasks. A task that runs the item performs them where
    /// it runs, through a handler of a caller of this function.
    fn item_marks(&self, f: FnId, out: &mut BTreeSet<Held>) {
        let e = &self.sigs[f].effects;
        for name in e.named.iter().chain(&e.task_effects) {
            if let Some(id) = effects::by_identity(self.prog, name) {
                out.insert(escaped_cap(id));
            }
        }
    }

    /// Returns what the marks in `caps` mean for a task that runs the value.
    pub(super) fn task_marks(caps: &BTreeSet<Held>) -> Vec<TaskMark> {
        let mut out = Vec::new();
        for &c in caps {
            match c {
                Held::Escapes(e) => out.push(TaskMark::Escapes(e)),
                Held::Param(i) => out.push(TaskMark::Param(i)),
                Held::UnknownFn => out.push(TaskMark::Unknown),
                Held::Cap(_)
                | Held::Made
                | Held::NotMany
                | Held::Nonportable
                | Held::Resumed(_)
                | Held::OuterOp => {}
            }
        }
        out
    }

    /// Adds the capabilities of the closures in type `t`. Only an inferred type
    /// names a closure. So the walk goes through the type arguments, not through
    /// the declared field types. It is finite for a recursive type too.
    fn ty_caps(&self, t: &Ty, out: &mut BTreeSet<Held>) {
        match self.inf.shallow(t) {
            Ty::Fn(f) => {
                if let Some(s) = f.summary {
                    self.summary_marks(s, out);
                    out.extend(self.closure_caps(s));
                }
                if let Some(g) = f.item {
                    self.item_marks(g, out);
                }
            }
            Ty::Ref(inner) | Ty::Slice(inner) | Ty::Array(inner, _) => self.ty_caps(&inner, out),
            Ty::Tuple(ts) | Ty::Adt(_, ts) => {
                for x in &ts {
                    self.ty_caps(x, out);
                }
            }
            _ => {}
        }
    }

    /// Adds the marks of the modes of closure `s`: `NONPORTABLE` and `NOT_MANY`.
    fn mode_marks(&self, s: usize, out: &mut BTreeSet<Held>) {
        if self.closure_has(s, super::Prop::Nonportable, &mut self.has()) {
            out.insert(NONPORTABLE);
        }
        if self.closure_not_many(s) {
            out.insert(NOT_MANY);
        }
    }

    /// Gives the variable of local `l` the modes of the marks in its capabilities.
    pub(super) fn mark_modes(&mut self, l: usize) {
        let (np, nm) = (
            self.locals[l].caps.contains(&NONPORTABLE),
            self.locals[l].caps.contains(&NOT_MANY),
        );
        let v = &mut self.facts.vars[self.locals[l].var.index()];
        v.nonportable |= np;
        v.once |= nm;
    }

    /// Returns true if `expand_caps(caps)` holds `target`, with no copy of the
    /// set. An empty set holds nothing, so a check of many values with no
    /// capability costs little.
    pub(super) fn caps_hold(&self, caps: &BTreeSet<Held>, target: Held) -> bool {
        if caps.contains(&target) {
            return true;
        }
        if !caps.iter().any(|c| matches!(c, Held::Resumed(_))) {
            return false;
        }
        let mut work: Vec<Held> = caps
            .iter()
            .copied()
            .filter(|c| matches!(c, Held::Resumed(_)))
            .collect();
        let mut seen: BTreeSet<Held> = work.iter().copied().collect();
        while let Some(c) = work.pop() {
            let Held::Resumed(k) = c else {
                continue;
            };
            for &d in self.resumed.get(&k).into_iter().flatten() {
                if d == target {
                    return true;
                }
                if !caps.contains(&d) && seen.insert(d) {
                    work.push(d);
                }
            }
        }
        false
    }

    /// Returns `caps` with the capabilities that each `resumed_cap` mark in it stands for.
    pub(super) fn expand_caps(&self, caps: &BTreeSet<Held>) -> BTreeSet<Held> {
        let mut out = caps.clone();
        let mut work: Vec<Held> = caps.iter().copied().collect();
        while let Some(c) = work.pop() {
            let Held::Resumed(k) = c else {
                continue;
            };
            for &d in self.resumed.get(&k).into_iter().flatten() {
                if out.insert(d) {
                    work.push(d);
                }
            }
        }
        out
    }

    /// Returns the marks of the `resume` values of the local handlers that node `n`
    /// performs through. `from` is the length of `performs_at` before the node.
    /// The result of the node can be such a value.
    pub(super) fn resumed_at(&self, n: NodeId, from: usize) -> BTreeSet<Held> {
        self.facts.performs_at[from.min(self.facts.performs_at.len())..]
            .iter()
            .filter(|(m, _)| *m == n)
            .map(|&(_, c)| resumed_cap(c))
            .collect()
    }

    /// Returns the capabilities of the function values in local `l`.
    fn local_caps(&self, l: usize) -> BTreeSet<Held> {
        let mut out = self.locals[l].caps.clone();
        if let Some(s) = self.local_fn_info(l).summary {
            self.summary_marks(s, &mut out);
            out.extend(self.closure_caps(s));
        }
        self.ty_caps(&self.locals[l].ty, &mut out);
        out
    }

    /// Records that the function values in `v` go to `to`.
    pub(super) fn keep(&mut self, v: &Val, to: KeptTo) {
        let caps = self.val_caps(v);
        if !caps.is_empty() {
            self.kept.push(Kept { caps, to });
        }
    }

    /// Records that the function values in `v` go into the places `into`. A place
    /// that a local owns keeps them in the local; another place keeps them where
    /// the body does not follow them.
    pub(super) fn store_into(&mut self, v: &Val, into: &[PlaceId]) {
        let caps = self.val_caps(v);
        self.store_caps_into(&caps, into);
    }

    /// Records that a function value goes into the places `into`. A place below a
    /// reference parameter of a body is part of the `fn_stores` of that body. A
    /// caller can lose a function value there. The body is the function, a closure
    /// or a clause. A place behind a reference that a reference parameter points
    /// to counts too.
    pub(super) fn note_fn_store(&mut self, into: &[PlaceId]) {
        for &p in into {
            let root = self.facts.place(p).root;
            let at = self
                .param_of_root
                .get(&root)
                .copied()
                .or_else(|| self.held_of.get(&root).map(|&i| (0, i)));
            if let Some((d, i)) = at {
                if let Some(s) = self.sums.get_mut(d) {
                    s.fn_stores.insert(i);
                }
            }
        }
    }

    /// Records that function values with the capabilities `caps` go to `to`.
    pub(super) fn keep_caps(&mut self, caps: BTreeSet<Held>, to: KeptTo) {
        if !caps.is_empty() {
            self.kept.push(Kept { caps, to });
        }
    }

    /// Returns the capabilities of the function values that the values at the
    /// places `ps` can hold: the values of the locals that own them.
    pub(super) fn place_caps(&self, ps: &[PlaceId]) -> BTreeSet<Held> {
        let mut out = BTreeSet::new();
        for &p in ps {
            if let Some(l) = self.place_local(p) {
                out.extend(self.local_caps(l));
            }
        }
        out
    }

    /// Returns the capabilities and the marks of the function values that an
    /// argument `v` with places `ps` holds. They can be in its value, and in what
    /// it points to.
    pub(super) fn arg_held(&self, v: &Val, ps: &[PlaceId]) -> BTreeSet<Held> {
        let mut out = BTreeSet::new();
        if self.has_fn(&v.ty) {
            out.extend(self.val_caps(v));
        }
        if self.points_to_fn(&v.ty) {
            out.extend(self.place_caps(ps));
            out.extend(self.behind_ref_marks(ps));
        }
        out
    }

    /// Returns true if a reference of type `t` points to a value that can hold a
    /// function value.
    pub(super) fn points_to_fn(&self, t: &Ty) -> bool {
        match self.inf.shallow(t) {
            Ty::Ref(inner) | Ty::Slice(inner) => self.has_fn(&inner),
            _ => false,
        }
    }

    /// Returns true if a reference of type `t` points to a value that can hold a
    /// reference.
    pub(super) fn points_to_refs(&self, t: &Ty) -> bool {
        match self.inf.shallow(t) {
            Ty::Ref(inner) => self.pointee_refs(&inner),
            Ty::Slice(inner) => self.holds_refs(&inner),
            _ => false,
        }
    }

    /// Records that function values with the capabilities `caps` go into the
    /// places `into`, as `store_into` does.
    pub(super) fn store_caps_into(&mut self, caps: &BTreeSet<Held>, into: &[PlaceId]) {
        let caps = caps.clone();
        if caps.is_empty() {
            return;
        }
        let mut stored = into.is_empty();
        for &p in into {
            match self.place_local(p) {
                Some(l) => {
                    self.locals.get_mut(l).caps.extend(caps.iter().copied());
                    self.locals.add_sticky(l, caps.iter().copied());
                    self.mark_modes(l);
                }
                None => stored = true,
            }
        }
        if stored {
            self.kept.push(Kept {
                caps,
                to: KeptTo::Stored,
            });
        }
    }

    /// Returns the local that owns place `p`, if `p` is not behind a reference.
    fn place_local(&self, p: PlaceId) -> Option<usize> {
        let root = self.root_place(p);
        let kind = self.facts.roots[self.facts.place(root).root.index()].kind;
        if kind != RootKind::Local {
            return None;
        }
        self.root_owner(self.facts.place(root).root)
            .filter(|&l| self.locals[l].root == Some(root))
    }

    /// Records that `v` goes to code that runs where only the first `live` handlers
    /// of `Lower::handlers` are installed: the clause of an operation (the handlers
    /// outside its `handle`), or the computation that a `resume` runs. That code can
    /// keep the value, so the value must not perform through another handler.
    pub(super) fn keep_for_op(&mut self, v: &Val, live: usize) {
        let dead: BTreeSet<Held> = self
            .handlers
            .iter()
            .skip(live)
            .map(|h| Held::Cap(h.cap))
            .collect();
        let caps: BTreeSet<Held> = self
            .expand_caps(&self.val_caps(v))
            .intersection(&dead)
            .copied()
            .collect();
        if !caps.is_empty() {
            self.kept.push(Kept {
                caps,
                to: KeptTo::Given,
            });
        }
    }

    /// Records that function value `v` goes to operation `op` (argument `pos`) of the
    /// local handler behind `cap`, for the check of the clauses (`check_clause_tasks`).
    pub(super) fn note_op_fn(
        &mut self,
        cap: CapId,
        (op, pos): (Option<usize>, Option<usize>),
        v: &Val,
        span: Span,
    ) {
        let row = match self.inf.shallow(&v.ty) {
            Ty::Fn(f) => f.effects.clone(),
            _ => None,
        };
        let rec = OpFn {
            cap,
            op,
            pos,
            info: self.fn_info(v),
            row,
            held: self.val_caps(v),
            span,
        };
        self.op_fn_args.push(rec);
    }

    /// Function parameter `dp` (summary index, parameter) of a clause of the
    /// handler behind `cap` for operation `op` gets the function values that the
    /// nodes give to the operation (`Lower::clause_fns`). A value of a callee, or
    /// a parameter of a closure that has ended, is a value that the clause does
    /// not know.
    pub(super) fn note_clause_fn(&mut self, cap: CapId, op: Option<usize>, dp: (usize, usize)) {
        let recs: Vec<OpFn> = self
            .op_fn_args
            .iter()
            .filter(|a| a.cap == cap && (a.op.is_none() || a.op == op))
            .filter(|a| a.pos.is_none_or(|p| p == dp.1))
            .cloned()
            .collect();
        if recs.is_empty() {
            return;
        }
        let mut m = Summary::default();
        for a in &recs {
            let mut info = a.info.clone();
            if info.param.is_some_and(|(d, _)| d > 0) {
                info.param = None;
            }
            self.add_fn(&mut m, &info, a.row.as_deref());
        }
        self.closures.push(m);
        self.clause_fns.insert(dp, self.closures.len() - 1);
    }

    /// Reports W0314 for each function value that a node gives to an operation of
    /// the handler behind `cap` if a clause of the operation runs it as a task. The
    /// clauses are lowered, and they run in the environment of the `handle`.
    pub(super) fn check_clause_tasks(
        &mut self,
        cap: CapId,
        clauses: &[(Option<usize>, Summary, Vec<NodeId>)],
    ) {
        let recs: Vec<OpFn> = self
            .op_fn_args
            .iter()
            .filter(|a| a.cap == cap)
            .cloned()
            .collect();
        for a in recs {
            let runs = clauses.iter().any(|(oi, cs, _)| {
                (a.op.is_none() || a.op == *oi)
                    && a.pos
                        .map_or(!cs.tasks.is_empty(), |p| cs.tasks.contains(&p))
            });
            if runs {
                // A parameter of a closure that has ended: its summary is gone.
                let mut info = a.info.clone();
                if info.param.is_some_and(|(d, _)| d > 0) {
                    info.param = None;
                }
                self.check_task_value(&info, a.row.as_deref(), &a.held, a.span);
            }
        }
    }

    /// Records that function value `v` goes to an operation of effect `e`. The
    /// clause can call or keep it, and it runs where only the handlers outside the
    /// handler of `e` live. A function parameter that goes there is part of
    /// `Summary::op_fns`, so that the code that gives the parameter checks its value.
    pub(super) fn give_to_op(&mut self, v: &Val, e: &str) {
        let at = self.handlers.iter().rposition(|h| h.effect == e);
        self.keep_for_op(v, at.unwrap_or(0));
        self.keep_conts_for_op(v, at);
        if at.is_none() {
            self.give_to_caller_op(v, e);
        }
        let Some((d, p)) = v.fn_param else {
            return;
        };
        let cap = at.map(|i| self.handlers[i].cap);
        // A clause of this function gets a parameter of the function: the caller
        // gives the value, and the caller's handlers live here.
        if d == 0 && cap.is_some() {
            return;
        }
        if let Some(s) = self.sums.get_mut(d) {
            s.op_fns.insert((p, cap, e.to_string()));
        }
    }

    /// Function value `v` goes to a callee that gives it to operations: `to` has
    /// the capability of the receiving handler (`None`: a handler of a caller) and
    /// the effect of each operation. The operations of a closure go to the handlers
    /// where it is made (`lexical`), the operations of a function item to the
    /// handlers at the call.
    pub(super) fn give_to_ops(
        &mut self,
        v: &Val,
        to: &[(Option<CapId>, String)],
        lexical: bool,
        span: Span,
    ) {
        for (cap, e) in to {
            let local = if lexical {
                *cap
            } else {
                self.handlers
                    .iter()
                    .rev()
                    .find(|h| h.effect == *e)
                    .map(|h| h.cap)
            };
            if let Some(c) = local {
                self.note_op_fn(c, (None, None), v, span);
            }
            if !lexical {
                self.give_to_op(v, e);
                continue;
            }
            // A handler that has ended is not on the stack: the call cannot reach it.
            let live = match cap {
                Some(c) => self.handlers.iter().position(|h| h.cap == *c),
                None => Some(0),
            };
            if let Some(i) = live {
                self.keep_for_op(v, i);
                self.keep_conts_for_op(v, cap.is_some().then_some(i));
            }
            if cap.is_none() {
                self.give_to_caller_op(v, e);
            }
            if let Some((d, p)) = v.fn_param.filter(|&(d, _)| d > 0 || cap.is_none()) {
                if let Some(s) = self.sums.get_mut(d) {
                    s.op_fns.insert((p, *cap, e.clone()));
                }
            }
        }
    }

    /// Function value `v` goes to an operation of effect `e` of a handler of a
    /// caller. A clause there can run it as a task. So the effects that it performs
    /// through a handler of a caller are part of `Summary::op_effects`. A parameter
    /// of the function that it holds is part of `Summary::op_fns`. The caller
    /// checks them (`callee_op_effects`).
    fn give_to_caller_op(&mut self, v: &Val, e: &str) {
        let held = self.expand_caps(&self.val_caps(v));
        for m in Self::task_marks(&held) {
            match m {
                TaskMark::Escapes(id) => {
                    let f = effects::identity(self.prog, id);
                    self.sums[0].op_effects.insert((e.to_string(), f));
                }
                TaskMark::Param(p) => {
                    self.sums[0].op_fns.insert((p, None, e.to_string()));
                }
                TaskMark::Unknown => {}
            }
        }
    }

    /// A callee gives function values to operations of handlers here: `effects`
    /// has the effect of each operation and an effect that the value performs. A
    /// local handler of the operation can run the value as a task: its clauses
    /// check it (`check_clause_tasks`). Else the operation goes to a handler of a
    /// caller, and the value goes on with it. A value that performs through a
    /// local handler that has ended when the clause runs escapes (W0313).
    pub(super) fn callee_op_effects(&mut self, effects: &BTreeSet<(String, String)>, span: Span) {
        for (e, f) in effects {
            let op_at = self.handlers.iter().rposition(|h| &h.effect == e);
            let f_at = self.handlers.iter().rposition(|h| &h.effect == f);
            let mut held = BTreeSet::new();
            match f_at {
                Some(i) => {
                    held.insert(Held::Cap(self.handlers[i].cap));
                }
                None => {
                    if let Some(id) = effects::by_identity(self.prog, f) {
                        held.insert(escaped_cap(id));
                    }
                }
            }
            // A local handler inside the handler of the operation, or any local
            // handler for an operation of a caller, has ended in the clause.
            if let Some(fi) = f_at {
                if op_at.is_none_or(|oi| fi > oi) {
                    self.keep_caps(
                        BTreeSet::from([Held::Cap(self.handlers[fi].cap)]),
                        KeptTo::Given,
                    );
                }
            }
            match op_at {
                Some(oi) => {
                    let rec = OpFn {
                        cap: self.handlers[oi].cap,
                        op: None,
                        pos: None,
                        info: FnInfo::default(),
                        row: None,
                        held,
                        span,
                    };
                    self.op_fn_args.push(rec);
                }
                None if f_at.is_none() => {
                    self.sums[0].op_effects.insert((e.clone(), f.clone()));
                }
                None => {}
            }
        }
    }

    /// A callee gives argument `v` (with places `ps`) to an operation of effect
    /// `e`. The argument holds function values in a field or an element. A local
    /// handler of the operation checks them in its clauses.
    pub(super) fn give_held_to_op(&mut self, v: &Val, ps: &[PlaceId], e: &str, span: Span) {
        let held = self.arg_held(v, ps);
        if let Some(oi) = self.handlers.iter().rposition(|h| h.effect == e) {
            let rec = OpFn {
                cap: self.handlers[oi].cap,
                op: None,
                pos: None,
                info: FnInfo::default(),
                row: None,
                held,
                span,
            };
            self.op_fn_args.push(rec);
        } else {
            let v = Val {
                caps: held,
                ..Val::default()
            };
            self.give_to_caller_op(&v, e);
        }
    }

    /// Returns true if a call of function value `callee` can keep its function
    /// argument `i`: a value that the body does not know, or one that stores it.
    pub(super) fn value_keeps(&self, callee: &FnInfo, i: usize) -> bool {
        if callee.param.is_some() {
            return true;
        }
        match callee.summary {
            Some(s) => {
                let sum = &self.closures[s];
                sum.unknown
                    || !sum.params.is_empty()
                    || sum.stores.contains(&i)
                    || sum.items.iter().any(|&f| self.item_keeps(f, i))
            }
            None => callee.item.is_none_or(|f| self.item_keeps(f, i)),
        }
    }

    /// Returns true if function item `f` can keep its function argument `i`.
    fn item_keeps(&self, f: FnId, i: usize) -> bool {
        let def = &self.prog.fns[f];
        (def.decl.body.is_none() && !def.is_std) || self.sigs[f].effects.stores.contains(&i)
    }

    /// Returns the effects that clause summary `cs` performs outside its handler:
    /// the effects that escape the function, and the effects of the handlers
    /// outside the `handle` that it uses.
    pub(super) fn clause_effects(&self, cs: &Summary) -> BTreeSet<String> {
        let mut out: BTreeSet<String> = cs.escapes.iter().cloned().collect();
        for c in cs.performs.difference(&cs.own_caps) {
            if let Some(h) = self.handlers.iter().find(|h| h.cap == *c) {
                out.insert(h.effect.clone());
            }
        }
        out
    }

    /// Notes the start of the body of a handler.
    pub(super) fn handle_start(&self) -> HandleStart {
        HandleStart {
            locals: self.locals.len(),
            kept: self.kept.len(),
        }
    }

    /// Reports W0313 if a function value that performs through `cap` leaves the
    /// handled body that started at `start`: as its value `v`, or to a place or code
    /// that can keep it. Returns true if it reports. `check_local_keeps` checks the
    /// locals outside the body after the clauses.
    pub(super) fn check_cap_escape(
        &mut self,
        cap: CapId,
        effect: &str,
        start: HandleStart,
        v: &Val,
        span: Span,
    ) -> bool {
        let head = format!("a closure that performs `{effect}` escapes its handler");
        if self.caps_hold(&self.val_caps(v), Held::Cap(cap)) {
            self.err(Code::W0313, head, span);
            return true;
        }
        let mut how = None;
        for k in &self.kept[start.kept..] {
            if !self.caps_hold(&k.caps, Held::Cap(cap)) {
                continue;
            }
            how = Some(match k.to {
                KeptTo::Stored => "the body stores it".to_string(),
                KeptTo::Given => "the body gives it to code that can keep it".to_string(),
            });
            break;
        }
        if let Some(how) = how {
            self.err(Code::W0313, format!("{head}: {how}"), span);
            return true;
        }
        false
    }

    /// Reports W0313 if a closure that resumes the continuation of a clause
    /// (capability `kcap`) leaves the clause that started at `start`: as the
    /// value `v` of the clause, to a place or code that can keep it, or through
    /// a local outside the `handle` (index below `outer`). A `resume` cannot
    /// give the closure to the handled body (`cont_to_body`). The continuation
    /// lives only while its clause runs. A later
    /// call would resume a continuation that the handler dropped. The
    /// diagnostic is at the clause `span`, or at the end of the clause body
    /// `body` for its value.
    pub(super) fn check_cont_escape(
        &mut self,
        kcap: CapId,
        op: &str,
        (start, outer): (HandleStart, usize),
        v: &Val,
        (span, body): (Span, Span),
    ) {
        let head = format!("a closure that resumes the continuation of `{op}` escapes its clause");
        if self.caps_hold(&self.val_caps(v), Held::Cap(kcap)) {
            let end = Span::new(body.hi.saturating_sub(1), body.hi);
            self.err(
                Code::W0313,
                format!("{head}: it is the value of the clause"),
                end,
            );
            return;
        }
        let how = if let Some(k) = self.kept[start.kept..]
            .iter()
            .find(|k| self.caps_hold(&k.caps, Held::Cap(kcap)))
        {
            Some(match k.to {
                KeptTo::Stored => "the clause stores it".to_string(),
                KeptTo::Given => "the clause gives it to code that can keep it".to_string(),
            })
        } else {
            // A local of the clause, or of the handled body, ends before the
            // continuation does. A local outside the `handle` gets the closure
            // from the clause, or from the handled body as the result of the
            // operation: in a part, or as a new value of the whole local.
            let binds: BTreeSet<VarId> = self
                .bind_caps
                .iter()
                .filter(|(_, _, cs)| self.caps_hold(cs, Held::Cap(kcap)))
                .map(|&(v, _, _)| v)
                .collect();
            let keeps = |l: usize| {
                l < outer
                    && (self.caps_hold(&self.locals[l].sticky, Held::Cap(kcap))
                        || binds.contains(&self.locals[l].var))
            };
            // With no new value that holds the capability, only a local with
            // a `sticky` capability can hold it.
            let found = if binds.is_empty() {
                let sticky = self.locals.sticky_set().range(..start.locals);
                sticky.copied().find(|&l| keeps(l))
            } else {
                (0..start.locals).find(|&l| keeps(l))
            };
            found.map(|l| format!("the local `{}` keeps it", self.locals[l].name))
        };
        if let Some(how) = how {
            self.err(Code::W0313, format!("{head}: {how}"), span);
        }
    }

    /// Records that `v` goes to an operation of the local handler at index `at`
    /// of `Lower::handlers` (`None`: a handler of a caller). The clause of the
    /// operation runs outside each clause whose `handle` is inside that handler,
    /// so it can keep a closure that resumes their continuations.
    pub(super) fn keep_conts_for_op(&mut self, v: &Val, at: Option<usize>) {
        let dead: BTreeSet<Held> = self
            .clause_conts
            .iter()
            .filter(|&&(_, depth)| at.is_none_or(|i| i < depth))
            .map(|&(k, _)| Held::Cap(k))
            .collect();
        if dead.is_empty() {
            return;
        }
        let caps: BTreeSet<Held> = self
            .expand_caps(&self.val_caps(v))
            .intersection(&dead)
            .copied()
            .collect();
        if !caps.is_empty() {
            self.kept.push(Kept {
                caps,
                to: KeptTo::Given,
            });
        }
    }

    /// Reports W0313 if a local outside the body of the handled computation `h`
    /// can hold a function value after the body. The value performs through the
    /// capability of `h`. The checked nodes are the end of the `handle` and the
    /// abort nodes of `exits` that leave the body. A pair of `exits` has the abort
    /// node and the number of locals when the body of its target starts. Only a
    /// local below that number lives on there. A new value of the whole local in
    /// the same part of the graph counts only if it reaches one of these nodes
    /// (`Lower::bind_caps`). Other values count always (`Local::sticky`).
    pub(super) fn check_local_keeps(
        &mut self,
        h: &super::Handled,
        effect: &str,
        exits: &[(NodeId, usize)],
        span: Span,
    ) {
        let cap = h.cap;
        // Only a local with a `sticky` capability can hold it.
        let mut keeps: Option<usize> = self
            .locals
            .sticky_set()
            .range(..h.locals)
            .copied()
            .find(|&l| self.caps_hold(&self.locals[l].sticky, Held::Cap(cap)));
        if keeps.is_none() {
            let binds: Vec<(usize, VarId, NodeId)> = self
                .bind_caps
                .iter()
                .filter_map(|(v, n, cs)| {
                    let l = self.local_of(*v).filter(|&l| l < h.locals)?;
                    self.caps_hold(cs, Held::Cap(cap)).then_some((l, *v, *n))
                })
                .collect();
            if !binds.is_empty() {
                let succ = self.successors();
                for (l, var, n) in binds {
                    let kills: BTreeSet<NodeId> = self
                        .facts
                        .rebound_at
                        .iter()
                        .filter(|(v, _)| *v == var)
                        .map(|&(_, m)| m)
                        .collect();
                    let mut targets = BTreeSet::from([h.end]);
                    targets.extend(
                        exits
                            .iter()
                            .filter(|&&(_, locals)| l < locals)
                            .map(|&(u, _)| u),
                    );
                    if Self::reaches_past(&succ, n, &targets, &kills) {
                        keeps = Some(l);
                        break;
                    }
                }
            }
        }
        if let Some(l) = keeps {
            let name = self.locals[l].name.clone();
            self.err(
                Code::W0313,
                format!("a closure that performs `{effect}` escapes its handler: the local `{name}` keeps it"),
                span,
            );
        }
    }

    /// Returns the successors of each node, by node index.
    pub(super) fn successors(&self) -> Vec<Vec<NodeId>> {
        let mut succ = vec![Vec::new(); self.facts.nodes.len()];
        for &(a, b) in &self.facts.cfg_edge {
            succ[a.index()].push(b);
        }
        succ
    }

    /// Returns true if a path of the successors `succ` leads from a successor of
    /// node `from` to a node of `to`. The path must not pass through a node of
    /// `kills` first.
    fn reaches_past(
        succ: &[Vec<NodeId>],
        from: NodeId,
        to: &BTreeSet<NodeId>,
        kills: &BTreeSet<NodeId>,
    ) -> bool {
        let mut seen = vec![false; succ.len()];
        let mut work: Vec<NodeId> = succ[from.index()].clone();
        while let Some(a) = work.pop() {
            if to.contains(&a) {
                return true;
            }
            if kills.contains(&a) || std::mem::replace(&mut seen[a.index()], true) {
                continue;
            }
            work.extend(succ[a.index()].iter().copied());
        }
        false
    }
}
