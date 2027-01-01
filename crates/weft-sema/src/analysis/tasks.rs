//! Tasks in the analysis (`docs/ir.md` 6.6, plan stage F18).
//!
//! A `scope` runs its scope body from the state before it: the scope body
//! splices into the component of its site (`docs/ir.md` 6.5), so the
//! states of the scope body are in the terms of the site. The value of the
//! `scope` is the value of `_0` of the scope body at its `Return`s.
//!
//! A spawn runs the task body as a run of a closure with no arguments, at
//! the spawn: the state after the spawn has the changes of the task (a may
//! analysis; the task can run at any time until the end of the scope). The
//! handle of the task holds the task site (`AbsVal::tasks`) and the value of
//! the result of the task: a `join` gives the result. A spawn statement
//! gives its result to its `TaskResult` local at `ScopeWait`.
//!
//! The task sets of the handles are may sets. A `join` ends each task of a
//! site of its handle only if no other value can hold a handle of the site
//! ([`must_join`]): each task of the site that still runs is in the handle. A handle that
//! leaves the values of the component (to a callee, behind a reference,
//! into a task, or by a `detach`) makes its site *lost* (`State::lost_tasks`):
//! a task of that site can still run, so a later `join` of a handle of the
//! site does not end it.

use std::collections::BTreeSet;

use weft_ir::{BodyId, LocalKind, Operand, Place, ScopeId, SpawnId, Ty, TyId};

use super::domain::{AbsVal, Key, PathStep, State, Tree};
use super::transfer::{self, Cx};
use crate::factgen::alpha::AlphaError;
use crate::props::ir_props;

/// The task site that stands for a task of a caller (plan stage F18).
///
/// It is the task of the handle in parameter `i` of a function body, or in
/// capture `i` of a closure body. A `join` of such a handle on each path to the
/// `Return` is the part `joins` of the summary (O3-9).
pub const fn iface(i: u32) -> SpawnId {
    SpawnId(u32::MAX - i)
}

/// The parameter or capture index of an interface site ([`iface`]).
pub const fn iface_index(s: SpawnId) -> Option<u32> {
    let d = u32::MAX - s.0;
    if d < 0x1_0000 {
        Some(d)
    } else {
        None
    }
}

/// True if type `t` is a task handle.
pub fn is_task(tys: &weft_ir::TyTable, t: TyId) -> bool {
    matches!(tys.lang(t), Some((weft_ir::ty::Lang::Task, _)))
}

/// Gives the move path `path` of local `k` of the entry state `st` the
/// interface site of index `i` ([`iface`]).
pub fn add_iface(st: &mut State, k: Key, path: &[PathStep], i: u32) {
    let mut v = AbsVal::none();
    v.tasks.insert(iface(i));
    st.add(k, path, &Tree::leaf(v));
}

/// The interface indexes of `joins` that each path from `entry` to a node
/// of `exits` joins: a must part of the summary.
///
/// Each entry of `joins` has a node where a `join` ends its handle. The
/// exits are the `Return` nodes (part `joins`), or the nodes where an abort
/// leaves the body (part `abort_joins`, follow-up F19.3).
///
/// With no exit, `vacuous` gives each index of `joins` (no path leaves the
/// body there), else no index.
pub fn must_joins(
    edges: &[(weft_facts::NodeId, weft_facts::NodeId)],
    entry: weft_facts::NodeId,
    exits: &[weft_facts::NodeId],
    joins: &[(SpawnId, weft_facts::NodeId)],
    vacuous: bool,
) -> Vec<u32> {
    let mut by: std::collections::BTreeMap<u32, BTreeSet<weft_facts::NodeId>> =
        std::collections::BTreeMap::new();
    for &(s, n) in joins {
        if let Some(i) = iface_index(s) {
            by.entry(i).or_default().insert(n);
        }
    }
    if by.is_empty() {
        return Vec::new();
    }
    if exits.is_empty() {
        return if vacuous {
            by.into_keys().collect()
        } else {
            Vec::new()
        };
    }
    let mut succ: std::collections::HashMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> =
        std::collections::HashMap::new();
    for &(a, b) in edges {
        succ.entry(a).or_default().push(b);
    }
    let mut out = Vec::new();
    for (i, stop) in by {
        let mut seen: BTreeSet<weft_facts::NodeId> = BTreeSet::new();
        let mut work = vec![entry];
        let mut reached = false;
        while let Some(n) = work.pop() {
            if stop.contains(&n) || !seen.insert(n) {
                continue;
            }
            if exits.contains(&n) {
                reached = true;
                break;
            }
            work.extend(succ.get(&n).into_iter().flatten().copied());
        }
        if !reached {
            out.push(i);
        }
    }
    out
}

/// The operands of call `t` of body `body` whose tasks the call ends.
///
/// In state `st` (part `joins` of the summaries, O3-9): an argument of a
/// parameter that the callee joins on each path to its `Return`, and a
/// closure callee whose summary joins each task handle that it captures by
/// move. With each operand, `early`: the callee also joins the handle on
/// each path where an abort leaves it (part `abort_joins`, follow-up
/// F19.3, E-1). Then the task ends at `Main` of the call; else only on the
/// normal path, at `Ret`: an abort of the call can leave the task running.
pub fn joined_ops<'t>(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    t: &'t weft_ir::TermKind,
) -> Vec<(&'t Operand, bool)> {
    match t {
        weft_ir::TermKind::Call {
            callee: weft_ir::Callee::Fn(f, _),
            args,
            ..
        } => match cx.sums.get(*f) {
            Ok(s) if !s.joins.is_empty() => args
                .iter()
                .enumerate()
                .filter_map(|(i, a)| {
                    let i = u32::try_from(i).ok()?;
                    s.joins
                        .contains(&i)
                        .then(|| (a, s.abort_joins.contains(&i)))
                })
                .collect(),
            _ => Vec::new(),
        },
        weft_ir::TermKind::Call {
            callee: weft_ir::Callee::Value(f),
            ..
        } => {
            let Ok(v) = transfer::operand(cx, body, st, f) else {
                return Vec::new();
            };
            let fns = v.flat().fns;
            if fns.is_empty() {
                return Vec::new();
            }
            let mut early = true;
            for fv in &fns {
                let joined = match fv {
                    super::FnVal::Closure(c) | super::FnVal::Made(c, _) => {
                        closure_joins_all(cx, *c)
                    }
                    _ => None,
                };
                match joined {
                    Some(e) => early &= e,
                    None => return Vec::new(),
                }
            }
            vec![(f, early)]
        }
        _ => Vec::new(),
    }
}

/// If the summary of closure `c` joins each task handle that the closure
/// captures by move, and it captures one: `Some(early)`, with `early` true
/// if the summary also joins each of them on each path of an abort (part
/// `abort_joins`, follow-up F19.3). Else `None`.
fn closure_joins_all(cx: &mut Cx<'_>, c: weft_ir::ClosureId) -> Option<bool> {
    let p = cx.p;
    let d = p.closures.get(c.index())?;
    let s = cx.sums.closure(c).ok()?;
    let mut any = false;
    let mut early = true;
    for (k, cap) in d.captures.iter().enumerate() {
        let task = crate::factgen::alpha::place_ty(p, cx.tys, d.maker, &cap.source)
            .is_some_and(|t| is_task(cx.tys, t));
        if !task {
            continue;
        }
        let k = u32::try_from(k).ok()?;
        if cap.mode != weft_ir::CaptureMode::ByMove || !s.joins.contains(&k) {
            return None;
        }
        early &= s.abort_joins.contains(&k);
        any = true;
    }
    any.then_some(early)
}

/// What the run of a scope body gives ([`scope_run`]).
#[derive(Clone, Debug)]
pub struct ScopeOut {
    /// The scope body.
    pub body: BodyId,
    /// The states of the scope body.
    pub states: super::States,
    /// The join of the states at the `Return`s of the scope body, after
    /// their statements: the state at the `Exit` node.
    pub exit: Option<State>,
    /// The state after the `scope`, before its destination gets the value.
    /// It has no local of the scope body.
    pub after: State,
    /// The value of the `scope`: `_0` of the scope body.
    pub value: Tree,
    /// The join of the states where an abort leaves the scope body, with no
    /// local of the scope body.
    pub unwind: Option<State>,
}

/// The scope body of scope `k`.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the scope does not exist.
pub fn scope_body(p: &weft_ir::Program, k: ScopeId) -> Result<BodyId, AlphaError> {
    p.scopes
        .get(k.index())
        .map(|d| d.body)
        .ok_or_else(|| AlphaError::BadPlace(format!("no scope s{}", k.0)))
}

/// The run of the scope body of scope `k` from the state `st` before the
/// `scope` (see the module).
///
/// # Errors
///
/// The errors of the transfer functions.
pub fn scope_run(cx: &mut Cx<'_>, st: &State, k: ScopeId) -> Result<ScopeOut, AlphaError> {
    let p = cx.p;
    let sb = scope_body(p, k)?;
    let sbody = p
        .body(sb)
        .ok_or_else(|| AlphaError::BadPlace(format!("no body b{}", sb.0)))?;
    let mut init = st.clone();
    // The scope capability `_1`: plain data (and, in a program with a spawn
    // on a scope that the spawn does not name, a reference into itself:
    // [`scope_cap_value`]).
    if let Some(cap) = sbody
        .locals
        .iter()
        .position(|d| d.kind == LocalKind::ScopeCap)
        .and_then(|i| u32::try_from(i).ok())
    {
        let v = scope_cap_value(
            cx.p,
            cx.tys,
            cx.facts,
            cx.roots,
            (sb, weft_ir::LocalId(cap)),
        )?;
        init.write((sb, weft_ir::LocalId(cap)), &[], v);
    }
    // The re-entry states of a `multi` handler outside the scope at the
    // nodes of the scope body (`Handlers::extra`, plan stage F19).
    let mut seeds = vec![(sbody.entry, init)];
    seeds.extend(cx.hx.extra.get(&sb).into_iter().flatten().cloned());
    // The code of a clause before its resume points (plan stage R0z Z5): a
    // scope body of the clause with a resume point stops at its `Resume`s,
    // and the clause gets their states (`clause::Handlers::pre_resumes`).
    let stop = cx
        .hx
        .pre_stop
        .last()
        .is_some_and(|&c| super::clause::scope_resumes(p, sb, c));
    let mode = super::Mode {
        all: false,
        stop_at_resume: stop,
    };
    let (states, ends) = super::run_from(cx, sb, seeds, mode)?;
    if stop {
        for (rb, s) in &ends.resumes {
            cx.hx.pre_resumes.push((sb, *rb, s.clone()));
        }
    }
    let mut exit: Option<State> = None;
    for s in ends.returns.values() {
        match &mut exit {
            Some(e) => {
                e.join(s);
            }
            None => exit = Some(s.clone()),
        }
    }
    // A scope body that stops at a resume point on each path does not end
    // here: the `scope` has no normal successor in this run.
    let no_normal = stop && exit.is_none() && !ends.resumes.is_empty();
    let (after, value) = match &exit {
        Some(e) => scope_after(cx, k, e)?,
        None => (scope_finish(p, sb, st), Tree::none()),
    };
    let mut unwind: Option<State> = None;
    for s in ends.unwinds.values() {
        let s = scope_finish(p, sb, s);
        match &mut unwind {
            Some(u) => {
                u.join(&s);
            }
            None => unwind = Some(s),
        }
    }
    cx.hx.no_normal = no_normal;
    Ok(ScopeOut {
        body: sb,
        states,
        exit,
        after,
        value,
        unwind,
    })
}

/// The end of scope `k` from the state `exit` at the `Return`s of its scope
/// body: the state after the `scope` (with no local of the scope body), and
/// the value of the `scope`.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the scope does not exist.
pub fn scope_after(cx: &Cx<'_>, k: ScopeId, exit: &State) -> Result<(State, Tree), AlphaError> {
    let p = cx.p;
    let sb = scope_body(p, k)?;
    let sbody = p
        .body(sb)
        .ok_or_else(|| AlphaError::BadPlace(format!("no body b{}", sb.0)))?;
    let mut value = exit.value((sb, sbody.ret), &[]);
    // A handle of a task of the scope in the value (a spawn as the tail of
    // the scope body): the task ended at `ScopeWait`, so the handle holds
    // only its result (as a spawn statement, the old lowering).
    let ended = !value.top.tasks.is_empty()
        && value
            .top
            .tasks
            .iter()
            .all(|s| p.spawns.get(s.index()).is_some_and(|d| d.scope == Some(k)));
    let ret_linear = sbody
        .local(sbody.ret)
        .is_none_or(|d| match cx.tys.lang(d.ty) {
            Some((weft_ir::ty::Lang::Task, args)) => {
                args.first().is_none_or(|&r| ir_props(cx.tys, r).linear)
            }
            _ => true,
        });
    if ended && !ret_linear {
        value.top.linear = false;
        value.top.empty = true;
    }
    Ok((scope_finish(p, sb, exit), value))
}

/// The state `s` of scope body `sb` with no local of the scope body. A
/// closure that the scope body makes keeps the values of the locals that it
/// captures: it can run after the `scope` (as after a `handle`).
fn scope_finish(p: &weft_ir::Program, sb: BodyId, s: &State) -> State {
    let mine = |b: BodyId| super::clause::inside(p, b, sb);
    let captured = super::clause::captured_locals(p, sb);
    let kept: Vec<(Key, Tree)> = captured
        .iter()
        .filter_map(|k| s.tree(*k).map(|t| (*k, t.clone())))
        .collect();
    let mut out = s.clone();
    out.remove_bodies(&mine);
    for (k, t) in kept {
        out.keep_value(k, t);
    }
    out
}

/// `Scope`: the run of the scope body; then the destination gets its
/// value. The abort edge of the `scope` gets the states where an abort
/// leaves the scope body.
///
/// # Errors
///
/// The errors of [`scope_run`].
pub fn scope(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    k: ScopeId,
    dest: &Place,
) -> Result<(), AlphaError> {
    let out = scope_run(cx, st, k)?;
    *st = out.after;
    cx.hx.abort_edge = out.unwind.map(super::clause::AbortEdge::Join);
    transfer::bind_result(cx, body, st, &[], dest, out.value)
}

/// `ScopeWait`: the tasks of the scope end. Each `TaskResult` local of
/// `orphans` gets the result of its task.
///
/// # Errors
///
/// The errors of α.
pub fn scope_wait(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    orphans: &[weft_ir::LocalId],
) -> Result<(), AlphaError> {
    let p = cx.p;
    for &l in orphans {
        let Some(LocalKind::TaskResult(site)) =
            p.body(body).and_then(|b| b.local(l)).map(|d| d.kind)
        else {
            continue;
        };
        let v = if let Some(v) = cx.hx.task_values.get(&site) {
            v.clone()
        } else {
            let t = transfer::place_ty(cx, body, &Place::local(l))?;
            Tree::leaf(AbsVal::of_type(ir_props(cx.tys, t).linear))
        };
        let k = transfer::key(p, body, l)?;
        st.write(k, &[], v);
    }
    Ok(())
}

/// The result type of the task of the task operand `task` of body `body`:
/// the result type of its function type.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] for an operand that is not a function.
pub fn task_ret(cx: &mut Cx<'_>, body: BodyId, task: &Operand) -> Result<TyId, AlphaError> {
    let t = match task {
        Operand::Copy(q) | Operand::Move(q) => Some(transfer::place_ty(cx, body, q)?),
        Operand::Const(weft_ir::Const::Fn(f, _)) => {
            return cx
                .p
                .fns
                .get(f.index())
                .map(|d| d.ret)
                .ok_or_else(|| AlphaError::BadPlace(format!("no function f{}", f.0)));
        }
        Operand::Const(_) => None,
    };
    match t.and_then(|t| cx.tys.try_get(t)) {
        Some(Ty::Fn(f)) => Ok(f.ret),
        _ => Err(AlphaError::BadPlace(
            "a task operand that is not a function".to_string(),
        )),
    }
}

/// The task sites that a value in state `st` can hold a handle of, but for
/// the move path `skip`: the values of the locals.
pub fn held_tasks(st: &State, skip: Option<(Key, &[PathStep])>) -> BTreeSet<SpawnId> {
    let mut out = BTreeSet::new();
    for (k, t) in st.trees() {
        match skip {
            Some((sk, path)) if sk == *k => {
                let mut copy = t.clone();
                copy.set(path, Tree::none());
                out.extend(copy.flat().tasks);
            }
            _ => out.extend(t.flat().tasks),
        }
    }
    out
}

/// The task sites of the values of the operands `ops`.
///
/// # Errors
///
/// The errors of α.
pub fn operand_tasks<'o>(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    ops: impl IntoIterator<Item = &'o Operand>,
) -> Result<BTreeSet<SpawnId>, AlphaError> {
    let mut out = BTreeSet::new();
    for op in ops {
        if matches!(op, Operand::Copy(_) | Operand::Move(_)) {
            out.extend(transfer::operand(cx, body, st, op)?.flat().tasks);
        }
    }
    Ok(out)
}

/// The handles in the operands `ops` leave the values of the component (a
/// callee, a store behind a reference): their sites are lost.
///
/// # Errors
///
/// The errors of α.
pub fn lose_operands<'o>(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    ops: impl IntoIterator<Item = &'o Operand>,
) -> Result<(), AlphaError> {
    let ts = operand_tasks(cx, body, st, ops)?;
    st.lose_tasks(ts);
    Ok(())
}

/// True if a spawn of program `p` does not name its scope (stage R0e).
///
/// `SpawnDecl::scope` is `None` and the site is not a `fork`: a copy of the
/// scope capability, a capability in a tuple or an `Option`, a capability
/// that a callee gives back.
pub fn unowned(p: &weft_ir::Program) -> bool {
    p.spawns.iter().any(|d| !d.fork && d.scope.is_none())
}

/// The value of the scope capability local `cap` (stage R0e).
///
/// In a program with a spawn on a scope that the spawn does not name
/// ([`unowned`]), or with a closure that captures a scope capability
/// (`captured_cap`), the value points into the root of the local: the analysis
/// finds the scope of such a spawn from the references of its scope operand
/// ([`SiteScope`]), and a copy of the capability is invalid after the end of
/// the scope body (as a closure that captures the capability, RR4). In
/// another program it is plain data.
///
/// # Errors
///
/// The errors of α.
pub fn scope_cap_value(
    p: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    facts: &mut weft_facts::FnFacts,
    roots: &mut crate::factgen::alpha::Roots,
    cap: Key,
) -> Result<Tree, AlphaError> {
    let mut v = AbsVal::plain();
    if unowned(p) || captured_cap(p) {
        v.refs.insert(roots.local(p, tys, facts, cap.0, cap.1)?);
    }
    Ok(Tree::leaf(v))
}

/// True if a closure of program `p` captures a scope capability local (the
/// hole `f03` of the R0z hole report, ESCAPE). The closure can outlive the
/// scope body: it is a value of the maker, and the maker can keep it or
/// give it back. So the capability is a loan of the scope, as for
/// [`unowned`]: a use of the closure after the end of the scope body is
/// W0301, and a closure that the function gives back with it is W0204.
fn captured_cap(p: &weft_ir::Program) -> bool {
    p.closures.iter().any(|d| {
        d.captures.iter().any(|c| {
            c.source.proj.is_empty()
                && p.body(d.maker)
                    .and_then(|b| b.local(c.source.local))
                    .is_some_and(|l| l.kind == weft_ir::LocalKind::ScopeCap)
        })
    })
}

/// The scopes that the scope operand of a spawn site can be (stage R0e).
///
/// `scopes`: the scope of each scope capability local whose root a
/// reference of the operand points into. `other`: the operand has no such
/// reference, or a reference to another place (a place of the interface of
/// a closure body, a place that the analysis does not follow).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SiteScope {
    /// The scopes of the scope capability locals.
    pub scopes: BTreeSet<ScopeId>,
    /// The operand can be another value.
    pub other: bool,
}

impl SiteScope {
    /// The one scope that the operand can be, if it can be no other value.
    pub fn one(&self) -> Option<ScopeId> {
        match (self.scopes.len(), self.other) {
            (1, false) => self.scopes.iter().next().copied(),
            _ => None,
        }
    }

    /// The scope whose end ends the task (plan stage R0j): the one scope of
    /// [`Self::one`], or else the outer scope of the scopes that the operand
    /// can be, if the operand can be no other value and the body of each
    /// other scope is inside the body of that scope in one unit (through
    /// scope, handled and clause bodies).
    ///
    /// Each scope that the operand can be is live at the spawn, so the
    /// scopes are nested and the outer scope ends last: the task ends at or
    /// before the end of the outer scope. The facts end the task there. A
    /// task that ends at an inner scope runs a longer time in the facts,
    /// which is sound for each check of a task that runs.
    pub fn end(&self, p: &weft_ir::Program) -> Option<ScopeId> {
        if let Some(k) = self.one() {
            return Some(k);
        }
        if self.other || self.scopes.is_empty() {
            return None;
        }
        let body = |k: &ScopeId| p.scopes.get(k.index()).map(|d| d.body);
        self.scopes.iter().copied().find(|outer| {
            body(outer).is_some_and(|ob| {
                self.scopes
                    .iter()
                    .all(|k| body(k).is_some_and(|b| unit_inside(p, b, ob)))
            })
        })
    }
}

/// True if body `b` is body `outer` or is inside it through the parents of
/// scope, handled and clause bodies (one unit, `factgen::alpha::unit_root`).
fn unit_inside(p: &weft_ir::Program, b: BodyId, outer: BodyId) -> bool {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        if at == outer {
            return true;
        }
        let Some(x) = p.body(at) else {
            return false;
        };
        match (x.kind, x.parent) {
            (
                weft_ir::BodyKind::Handled(_)
                | weft_ir::BodyKind::Clause(..)
                | weft_ir::BodyKind::Scope(_),
                Some(up),
            ) => at = up,
            _ => return false,
        }
    }
    false
}

/// The scope of the scope capability local whose root is fact place `q`.
fn scope_of_root(
    p: &weft_ir::Program,
    facts: &weft_facts::FnFacts,
    roots: &crate::factgen::alpha::Roots,
    q: weft_facts::PlaceId,
) -> Option<ScopeId> {
    let info = facts.places.get(q.index())?;
    if info.parent.is_some() {
        return None;
    }
    let Some(crate::factgen::alpha::Role::Local((b, l))) = roots.role(info.root) else {
        return None;
    };
    let body = p.body(b)?;
    match (body.kind, body.local(l).map(|d| d.kind)) {
        (weft_ir::BodyKind::Scope(k), Some(LocalKind::ScopeCap)) => Some(k),
        _ => None,
    }
}

/// Records the scopes that the scope operand `scope` of the spawn of site
/// `site` can be in state `st` (`Handlers::site_scopes`, stage R0e), if the
/// spawn does not name its scope.
///
/// # Errors
///
/// The errors of the transfer functions.
fn note_site_scope(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    site: SpawnId,
    scope: &Operand,
) -> Result<(), AlphaError> {
    let p = cx.p;
    if !p
        .spawns
        .get(site.index())
        .is_some_and(|d| !d.fork && d.scope.is_none())
    {
        return Ok(());
    }
    let v = transfer::operand(cx, body, st, scope)?.flat();
    let mut res = SiteScope {
        other: v.refs.is_empty(),
        ..SiteScope::default()
    };
    for &q in &v.refs {
        match scope_of_root(p, cx.facts, cx.roots, q) {
            Some(k) => {
                res.scopes.insert(k);
            }
            None => res.other = true,
        }
    }
    let have = cx.hx.site_scopes.entry(site).or_default();
    have.scopes.extend(res.scopes);
    have.other |= res.other;
    Ok(())
}

/// True if the value can hold a closure that owns a linear value: a task that
/// gives back such a closure gives it to the handle and to the join.
fn holds_linear_closure(cx: &mut Cx<'_>, v: &AbsVal) -> bool {
    v.fns.iter().any(|f| transfer::linear_closure(cx, f))
}

/// The value of a handle of type `handle_ty` of the task of site `site`
/// whose result has the value `result`: the site, and what the result
/// points into and holds.
pub fn handle_value(cx: &mut Cx<'_>, handle_ty: TyId, site: SpawnId, result: &Tree) -> Tree {
    let mut v = result.flat();
    let linear = ir_props(cx.tys, handle_ty).linear || holds_linear_closure(cx, &v);
    v.tasks = BTreeSet::from([site]);
    v.linear = linear;
    v.empty = !linear;
    v.uniq = false;
    Tree::leaf(v)
}

/// The value of the result of a task of result type `ret_ty` from the value
/// `ret` of the run of the task: a type that holds no reference and no
/// function value keeps only its linear part.
pub fn task_result(cx: &Cx<'_>, ret_ty: TyId, ret: &Tree) -> Tree {
    let rp = ir_props(cx.tys, ret_ty);
    if !rp.holds_refs && !rp.callable && !crate::props::ir_has_fns(cx.tys, ret_ty) && !rp.generic {
        return Tree::leaf(AbsVal::of_type(rp.linear));
    }
    let mut v = ret.flat();
    v.tasks = BTreeSet::new();
    v.linear |= rp.linear;
    v.empty = !v.linear;
    Tree::leaf(v)
}

/// The type and the value of the result of the task `task` in state `st`
/// ([`task_result`]).
///
/// # Errors
///
/// The errors of the transfer functions.
pub fn run_result(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &State,
    task: &Operand,
) -> Result<(TyId, AbsVal), AlphaError> {
    let ret_ty = task_ret(cx, body, task)?;
    let out = transfer::task_out(cx, (body, block), st, task, ret_ty)?;
    Ok((ret_ty, task_result(cx, ret_ty, &out.ret).flat()))
}

/// `Spawn`: the run of the task (see the module), then the handle (or the
/// `TaskResult` local of a spawn statement) gets its value.
///
/// # Errors
///
/// The errors of the transfer functions.
pub fn spawn(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &mut State,
    (site, scope): (SpawnId, &Operand),
    task: &Operand,
    dest: Option<&Place>,
) -> Result<(), AlphaError> {
    let p = cx.p;
    note_site_scope(cx, body, st, site, scope)?;
    let ret_ty = task_ret(cx, body, task)?;
    let out = transfer::task_out(cx, (body, block), st, task, ret_ty)?;
    // A task that runs a value more than once gets a second node of the run
    // (plan stage R0z Z9a): the fact generator makes it after the analysis.
    if out.apps.iter().any(|a| a.again && !a.order && a.seq) {
        cx.hx.again_spawns.insert((body, block));
    }
    transfer::apply_apps(cx, st, &out.apps, true);
    // A handle that the task holds: the task can join or detach it.
    lose_operands(cx, body, st, [task])?;
    let result = task_result(cx, ret_ty, &out.ret);
    match cx.hx.task_values.get_mut(&site) {
        Some(have) => {
            have.join(&result);
        }
        None => {
            cx.hx.task_values.insert(site, result.clone());
        }
    }
    transfer::moves(p, body, st, [task])?;
    if let Some(d) = dest {
        let t = transfer::place_ty(cx, body, d)?;
        let h = handle_value(cx, t, site, &result);
        transfer::bind_result(cx, body, st, &[], d, h)
    } else {
        {
            // The `TaskResult` local of a spawn statement: no value yet
            // (`ScopeWait` gives it the result).
            let orphan = p.body(body).and_then(|b| {
                b.locals
                    .iter()
                    .position(|d| d.kind == LocalKind::TaskResult(site))
                    .and_then(|i| u32::try_from(i).ok())
            });
            if let Some(l) = orphan {
                let k = transfer::key(p, body, weft_ir::LocalId(l))?;
                st.write(k, &[], Tree::leaf(AbsVal::plain()));
            }
            Ok(())
        }
    }
}

/// `Join`: the handle moves, and the destination gets the result of each
/// task that it can hold.
///
/// # Errors
///
/// The errors of α.
pub fn join(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    task: &Operand,
    dest: &Place,
) -> Result<(), AlphaError> {
    let v = transfer::operand(cx, body, st, task)?.flat();
    let t = transfer::place_ty(cx, body, dest)?;
    let linear = ir_props(cx.tys, t).linear || holds_linear_closure(cx, &v);
    let mut r = v;
    r.tasks = BTreeSet::new();
    r.linear = linear;
    r.empty = !linear;
    r.uniq = false;
    transfer::moves(cx.p, body, st, [task])?;
    transfer::bind_result(cx, body, st, &[], dest, Tree::leaf(r))
}

/// `Detach`: the handle moves; the task runs on, so its site is lost.
///
/// # Errors
///
/// The errors of α.
pub fn detach(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    task: &Operand,
) -> Result<(), AlphaError> {
    lose_operands(cx, body, st, [task])?;
    transfer::moves(cx.p, body, st, [task])
}

/// The task sites that a `join` of the handle operand `task` ends.
///
/// In state `st` before the `join` in body `body`: each site of the
/// handle that no other value can hold a handle of, and whose handles did
/// not leave the values of the component (V096, plan stage F18). Each task
/// of such a site that still runs has its handle in this value, and one
/// value holds one task: after the `join`, no task of the site runs.
///
/// # Errors
///
/// The errors of α.
pub fn must_join(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    task: &Operand,
) -> Result<BTreeSet<SpawnId>, AlphaError> {
    let (Operand::Copy(q) | Operand::Move(q)) = task else {
        return Ok(BTreeSet::new());
    };
    let ts = transfer::operand(cx, body, st, task)?.flat().tasks;
    let Some((k, path)) = transfer::move_path(cx.p, body, q)? else {
        return Ok(BTreeSet::new());
    };
    let others = held_tasks(st, Some((k, &path)));
    Ok(ts
        .into_iter()
        .filter(|t| !others.contains(t) && !st.lost_tasks().contains(t))
        .collect())
}

/// `Fork`: the run of each branch as a task (as a spawn, in written order),
/// then the destination gets the tuple of the results of the branches
/// (IP6: also a tuple of units).
///
/// # Errors
///
/// The errors of the transfer functions.
pub fn fork(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, weft_ir::BlockId),
    st: &mut State,
    branches: &[Operand],
    dest: &Place,
) -> Result<(), AlphaError> {
    let mut tuple = Tree::none();
    for (i, br) in branches.iter().enumerate() {
        let ret_ty = task_ret(cx, body, br)?;
        let out = transfer::task_out(cx, (body, block), st, br, ret_ty)?;
        transfer::apply_apps(cx, st, &out.apps, true);
        lose_operands(cx, body, st, [br])?;
        let i = u32::try_from(i).unwrap_or(u32::MAX);
        tuple
            .kids
            .insert(PathStep::Field(i), task_result(cx, ret_ty, &out.ret));
    }
    transfer::bind_result(cx, body, st, branches, dest, tuple)
}

/// How a body runs one function value of its interface as a task, in the
/// places of the facts of the body (`super::summary::TaskHow` before the
/// interface map, plan stage F19).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RawHow {
    /// The parameter, or the capture of a closure body.
    pub param: u32,
    /// True for a capture.
    pub capture: bool,
    /// The task is a branch of a `fork`.
    pub thread: bool,
    /// Two tasks of the value can run at the same time.
    pub twice: bool,
    /// `TaskHow::apart` ([`super::apart`]).
    pub apart: Option<super::apart::Cross>,
    /// The values of the interface that the body runs while the task runs
    /// (the parameter or capture, true for a capture).
    pub with: BTreeSet<(u32, bool)>,
    /// The places that the body changes or lends while the task runs.
    pub writes: BTreeSet<weft_facts::PlaceId>,
    /// The places that only runs of values of the interface can change while
    /// the task runs. With `apart` they are no part of `TaskHow::writes`: the
    /// caller compares the runs of the values (`twice`, `with`).
    pub run_writes: BTreeSet<weft_facts::PlaceId>,
    /// The places that the body reads while the task runs.
    pub reads: BTreeSet<weft_facts::PlaceId>,
    /// Each task of the value is a task of a call slot whose run of the
    /// value has `Run::self_via` (issue #165). The fact generator sets it
    /// (`templates::Em::unself`); false by default.
    pub self_via: bool,
    /// The facts of the body do not describe the task ([`clause_tasks`]):
    /// the run is the worst way (`TaskHow::foreign`).
    pub foreign: bool,
    /// The task is a task of a scope of the maker of the closure
    /// ([`maker_hows`]): the value is no task run of the body itself.
    pub maker: bool,
    /// The operations that the body can perform past itself while the task
    /// runs ([`add_waits`]).
    pub waits: BTreeSet<super::summary::Waited>,
}

impl RawHow {
    /// Two runs of the value can be at the same time, with the part `apart`
    /// of these two runs.
    fn again(&mut self, apart: Option<&super::apart::Cross>) {
        super::apart::join(&mut self.twice, &mut self.apart, (true, apart));
    }
}

/// The hows of the values of the interface that a clause of the body runs as
/// tasks, from the runs `runs` of the clause.
///
/// The nodes of a clause are not in the flow of the body, so the window rule
/// of [`task_hows`] does not see what runs at the same time as such a task:
/// the run is the worst way, also if the body runs the value in a task of its
/// own.
pub fn clause_tasks<'r>(runs: impl Iterator<Item = &'r transfer::RunOf>) -> Vec<RawHow> {
    let values: BTreeSet<(u32, bool)> = runs
        .filter(|r| (r.in_task || r.maker) && !r.result)
        .map(|r| (r.param, r.capture))
        .collect();
    values
        .into_iter()
        .map(|(param, capture)| RawHow {
            param,
            capture,
            foreign: true,
            ..RawHow::default()
        })
        .collect()
}

/// A run of a value of the interface in a task of a scope of the maker of
/// the closure (`TaskHow::tasks`): the spawn site, the parameter or capture,
/// true for a capture, and the node of the run.
pub type MakerRun = (u32, u32, bool, weft_facts::NodeId);

/// How a closure body runs the values of its interface in tasks of a scope
/// of its maker (`TaskHow::tasks`).
///
/// The facts of the closure body have no task for such a run, so the rule
/// `active` of the spec does not see it: the task runs from the nodes after
/// the run in `at` to the nodes of `joins` that join its site, and it can run
/// after the closure returns. The code of the body at these nodes runs at the
/// same time as the value: a run of the same value is `twice`, a run of
/// another value is `with`, and the changes and the reads are `writes` and
/// `reads`. `run_at` has all runs of values that are not in a task of the
/// body, with the runs of `at`.
pub fn maker_hows(
    facts: &weft_facts::FnFacts,
    at: &[MakerRun],
    run_at: &[(u32, bool, weft_facts::NodeId)],
    joins: &[(SpawnId, weft_facts::NodeId)],
) -> Vec<RawHow> {
    use std::collections::{BTreeMap, HashMap};
    use weft_facts::NodeId;
    if at.is_empty() {
        return Vec::new();
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let mut out: BTreeMap<(u32, bool), RawHow> = BTreeMap::new();
    let mut pairs: BTreeSet<((u32, bool), (u32, bool))> = BTreeSet::new();
    for &(site, param, capture, n) in at {
        let ends: BTreeSet<NodeId> = joins
            .iter()
            .filter(|(s, _)| s.0 == site)
            .map(|&(_, m)| m)
            .collect();
        let mut active: BTreeSet<NodeId> = BTreeSet::new();
        let mut work: Vec<NodeId> = succ.get(&n).cloned().unwrap_or_default();
        while let Some(q) = work.pop() {
            if ends.contains(&q) || !active.insert(q) {
                continue;
            }
            work.extend(succ.get(&q).into_iter().flatten().copied());
        }
        let how = out.entry((param, capture)).or_insert_with(|| RawHow {
            param,
            capture,
            maker: true,
            ..RawHow::default()
        });
        for &(p2, c2, m) in run_at {
            if !active.contains(&m) {
                continue;
            }
            if (p2, c2) == (param, capture) {
                how.again(None);
            } else {
                how.with.insert((p2, c2));
                pairs.insert(((p2, c2), (param, capture)));
            }
        }
        for &(m, q) in facts.mutates_at.iter().chain(&facts.lends_mut) {
            if active.contains(&m) {
                how.writes.insert(q);
            }
        }
        for &(m, q) in &facts.reads_at {
            if active.contains(&m) {
                how.reads.insert(q);
            }
        }
    }
    // Two values that run at the same time conflict both ways.
    for (i, j) in pairs {
        if let Some(h) = out.get_mut(&i) {
            h.with.insert(j);
        }
    }
    out.into_values().collect()
}

/// A place that a task of a scope of the maker of a closure changes or
/// reads, in the facts of the closure body (hole hunt round 26). The facts
/// have no task for it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MakerUse {
    /// The spawn site.
    pub site: u32,
    /// The node of the closure body where the task starts.
    pub node: weft_facts::NodeId,
    /// The place.
    pub place: weft_facts::PlaceId,
    /// True for a change, false for a read.
    pub write: bool,
}

/// The places `uses` of the tasks of a scope of the maker that run while the
/// closure body runs a value of its interface as plain code (hole hunt round
/// 26): `Run::during` of the value gets them.
///
/// `run_at` has the runs (the parameter or capture, true for a capture, the
/// node). A task runs from the nodes after its start to the nodes of `joins`
/// that join its site: it can run after the closure returns.
pub fn maker_during(
    facts: &weft_facts::FnFacts,
    uses: &[MakerUse],
    run_at: &[(u32, bool, weft_facts::NodeId)],
    joins: &[(SpawnId, weft_facts::NodeId)],
) -> Vec<Inherited> {
    use std::collections::{BTreeMap, HashMap};
    use weft_facts::NodeId;
    let mut out = Vec::new();
    if uses.is_empty() || run_at.is_empty() {
        return out;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let mut starts: BTreeMap<(u32, NodeId), Vec<&MakerUse>> = BTreeMap::new();
    for u in uses {
        starts.entry((u.site, u.node)).or_default().push(u);
    }
    for ((site, n), us) in starts {
        let ends: BTreeSet<NodeId> = joins
            .iter()
            .filter(|(s, _)| s.0 == site)
            .map(|&(_, m)| m)
            .collect();
        let mut active: BTreeSet<NodeId> = BTreeSet::new();
        let mut work: Vec<NodeId> = succ.get(&n).cloned().unwrap_or_default();
        while let Some(q) = work.pop() {
            if ends.contains(&q) || !active.insert(q) {
                continue;
            }
            work.extend(succ.get(&q).into_iter().flatten().copied());
        }
        for &(param, capture, _) in run_at.iter().filter(|(_, _, m)| active.contains(m)) {
            out.extend(us.iter().map(|u| Inherited {
                param,
                capture,
                place: Some(u.place),
                write: u.write,
                rest: false,
                caught: false,
                over: false,
                later: false,
            }));
        }
    }
    out
}

/// The values of the interface whose run can come before a run of each value
/// (`Run::follows`, hole hunt round 26): the pairs (value, earlier value).
pub fn follows(
    facts: &weft_facts::FnFacts,
    run_at: &[(u32, bool, weft_facts::NodeId)],
) -> BTreeSet<((u32, bool), (u32, bool))> {
    use std::collections::HashMap;
    use weft_facts::NodeId;
    let mut out = BTreeSet::new();
    if run_at.len() < 2 {
        return out;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    for &(p, c, n) in run_at {
        let mut seen: BTreeSet<NodeId> = BTreeSet::new();
        let mut work: Vec<NodeId> = succ.get(&n).cloned().unwrap_or_default();
        while let Some(q) = work.pop() {
            if seen.insert(q) {
                work.extend(succ.get(&q).into_iter().flatten().copied());
            }
        }
        out.extend(
            run_at
                .iter()
                .filter(|&&(p2, c2, m)| (p2, c2) != (p, c) && seen.contains(&m))
                .map(|&(p2, c2, _)| ((p2, c2), (p, c))),
        );
    }
    out
}

/// A run of a value of the interface at a node, for [`turns`].
#[derive(Clone, Debug)]
pub struct TurnAt {
    /// The node.
    pub node: weft_facts::NodeId,
    /// The value: the index, true for a capture.
    pub key: (u32, bool),
    /// What the callee at the node says of the order of its runs.
    pub turns: super::summary::Turns,
    /// The clause whose code has the run, at a node that runs the clause.
    pub clause: Option<weft_ir::BodyId>,
    /// The node can run the value more than once.
    pub again: bool,
}

/// The order of the runs `at` of the values of the interface (`Run::turns`,
/// hole hunt round 26).
///
/// Value `h` can run between two runs of value `f`: the runs are at three
/// nodes in this order, or one node has two of them (`TurnAt::turns` tells
/// their order), or one node has all of them. A node that runs a callee and
/// the code of a clause can run them in each order.
pub fn turns(
    facts: &weft_facts::FnFacts,
    at: &[TurnAt],
) -> std::collections::BTreeMap<(u32, bool), super::summary::Turns> {
    use std::collections::{BTreeMap, HashMap};
    use weft_facts::NodeId;
    let mut out: BTreeMap<(u32, bool), super::summary::Turns> = BTreeMap::new();
    let keys: BTreeSet<(u32, bool)> = at.iter().map(|x| x.key).collect();
    if keys.len() < 2 {
        return out;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    // The nodes of the runs that come after each node of a run.
    let nodes: BTreeSet<NodeId> = at.iter().map(|x| x.node).collect();
    let mut after: BTreeMap<NodeId, BTreeSet<NodeId>> = BTreeMap::new();
    for &n in &nodes {
        let mut seen: BTreeSet<NodeId> = BTreeSet::new();
        let mut work: Vec<NodeId> = succ.get(&n).cloned().unwrap_or_default();
        while let Some(q) = work.pop() {
            if seen.insert(q) {
                work.extend(succ.get(&q).into_iter().flatten().copied());
            }
        }
        after.insert(n, seen.intersection(&nodes).copied().collect());
    }
    let comes = |a: NodeId, b: NodeId| after.get(&a).is_some_and(|s| s.contains(&b));
    // True if a run of `f` at `x` can come before a run of `h` at `y`.
    let before = |x: &TurnAt, y: &TurnAt| {
        comes(x.node, y.node)
            || (x.node == y.node && (x.clause != y.clause || y.turns.earlier.contains(&x.key)))
    };
    // True if `f` can run at `a`, and then again at `b`, with a run of `h`
    // between them (`before(a, h)` and `before(h, b)`).
    let two = |a: &TurnAt, h: &TurnAt, b: &TurnAt| {
        if comes(a.node, b.node) {
            return true;
        }
        a.node == b.node
            && (a.clause != b.clause
                || (a.again && (h.clause != a.clause || (h.clause.is_some() && h.again))))
    };
    for x in at {
        let e = out.entry(x.key).or_default();
        e.earlier.extend(x.turns.earlier.iter().copied());
        e.between.extend(x.turns.between.iter().copied());
        // The runs of one call can be at more than one node (its `Main` and
        // the node of a task), in the other order. So the order that the
        // callee states counts, with the runs of the calls before and after.
        for &h in x.turns.earlier.iter().filter(|h| **h != x.key) {
            if at.iter().any(|a| a.key == x.key && comes(a.node, x.node)) {
                out.entry(x.key).or_default().between.insert(h);
            }
            if at.iter().any(|b| b.key == h && comes(x.node, b.node)) {
                out.entry(h).or_default().between.insert(x.key);
            }
        }
    }
    for h in at {
        let firsts: Vec<&TurnAt> = at
            .iter()
            .filter(|x| x.key != h.key && before(x, h))
            .collect();
        let lasts: Vec<&TurnAt> = at
            .iter()
            .filter(|x| x.key != h.key && before(h, x))
            .collect();
        for x in &lasts {
            out.entry(x.key).or_default().earlier.insert(h.key);
            if firsts.iter().any(|f| f.key == x.key && two(f, h, x)) {
                out.entry(x.key).or_default().between.insert(h.key);
            }
        }
    }
    out
}

/// Sets `Run::turns` of the runs `runs` of a summary.
pub fn set_turns(
    runs: &mut [super::summary::Run],
    turns: &std::collections::BTreeMap<(u32, bool), super::summary::Turns>,
) {
    for r in runs.iter_mut().filter(|r| !r.result) {
        if let Some(t) = turns.get(&(r.param, r.capture)) {
            r.turns.clone_from(t);
        }
    }
}

/// Sets `RawHow::self_via` of each entry of `hows`: true if no task of the
/// body runs its value with no `Run::self_via` (`unself`, issue #165).
pub fn mark_self(hows: &mut [RawHow], unself: &BTreeSet<(u32, bool)>) {
    for h in hows.iter_mut().filter(|h| !h.maker) {
        h.self_via = !unself.contains(&(h.param, h.capture));
    }
}

/// How the body of the facts `facts` runs the values of its interface as
/// tasks (part `runs`, plan stage F19; `task_runs` of the old inference).
///
/// `task_runs` has each task that runs a value of the interface (the task,
/// the parameter or capture, true for a capture, true for a `fork`
/// branch), and `run_at` each node that runs such a value as plain code.
/// A task runs from the nodes after its `spawned_at` node to its
/// `joined_at` nodes (the rule `active` of the spec). While it runs: a
/// second start of a task of the value is `twice`; a run of another value
/// of the interface, plain or as a task, is in `with`; the changes and
/// lends of the body are `writes`, and its reads are `reads`.
///
/// `with` has the values of the interface that run while a task of a call
/// slot runs, outside the window of the task (plan stage R0z Z9c-A, C1):
/// [`add_with`] adds them.
///
/// `aparts` says which runs of one value get separate places.
pub fn task_hows(
    facts: &weft_facts::FnFacts,
    task_runs: &[(weft_facts::TaskId, u32, bool, bool)],
    run_at: &[(u32, bool, weft_facts::NodeId)],
    with: &[(weft_facts::TaskId, u32, bool)],
    aparts: &super::apart::Aparts,
) -> Vec<RawHow> {
    use std::collections::{BTreeMap, HashMap};
    use weft_facts::NodeId;
    if task_runs.is_empty() {
        return Vec::new();
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let spawns_of = |t: weft_facts::TaskId| -> Vec<NodeId> {
        facts
            .spawned_at
            .iter()
            .filter(|(u, _)| *u == t)
            .map(|(_, n)| *n)
            .collect()
    };
    // The nodes after the start of task `t` where it still runs.
    let active_of = |t: weft_facts::TaskId| -> BTreeSet<NodeId> {
        let ends: BTreeSet<NodeId> = facts
            .joined_at
            .iter()
            .filter(|(u, _)| *u == t)
            .map(|(_, n)| *n)
            .collect();
        let mut active: BTreeSet<NodeId> = BTreeSet::new();
        let mut work: Vec<NodeId> = spawns_of(t)
            .iter()
            .flat_map(|n| succ.get(n).into_iter().flatten().copied())
            .collect();
        while let Some(q) = work.pop() {
            if !active.insert(q) || ends.contains(&q) {
                continue;
            }
            work.extend(succ.get(&q).into_iter().flatten().copied());
        }
        active
    };
    let others: BTreeSet<weft_facts::TaskId> = facts.spawned_at.iter().map(|(t, _)| *t).collect();
    let mut out: BTreeMap<(u32, bool), RawHow> = BTreeMap::new();
    for &(t, param, capture, thread) in task_runs {
        let starts = spawns_of(t);
        let active = active_of(t);
        let how = out.entry((param, capture)).or_insert_with(|| RawHow {
            param,
            capture,
            ..RawHow::default()
        });
        how.thread |= thread;
        for &(u, p2, c2, _) in task_runs {
            if spawns_of(u).iter().any(|n| active.contains(n)) {
                if (p2, c2) == (param, capture) {
                    let apart = aparts.pair((t, u), (param, capture));
                    how.again(apart.as_ref());
                } else {
                    how.with.insert((p2, c2));
                }
            }
        }
        for &(p2, c2, n) in run_at {
            if active.contains(&n) {
                // A run of the value itself while its task runs: two runs
                // at the same time.
                if (p2, c2) == (param, capture) {
                    how.again(None);
                } else {
                    how.with.insert((p2, c2));
                }
            }
        }
        for &(_, q) in facts.mutates_at.iter().filter(|x| active.contains(&x.0)) {
            how.writes.insert(q);
        }
        for &(n, q) in facts.lends_mut.iter().filter(|x| active.contains(&x.0)) {
            if aparts.run_lend(n, q) {
                how.run_writes.insert(q);
            } else {
                how.writes.insert(q);
            }
        }
        for &(n, q) in &facts.reads_at {
            if active.contains(&n) {
                how.reads.insert(q);
            }
        }
        // Another task of the body that runs at the same time as the task of
        // the value (stage R0e fix 4: `s.spawn(|| v.clear()); s.spawn(|| f())`):
        // its changes and reads are changes and reads while the value runs.
        for &u in others.iter().filter(|&&u| u != t) {
            let ss = spawns_of(u);
            let overlap = ss.iter().any(|n| active.contains(n))
                || (!starts.is_empty() && {
                    let au = active_of(u);
                    starts.iter().any(|n| au.contains(n))
                });
            if !overlap {
                continue;
            }
            for &(_, q) in facts.task_writes.iter().filter(|(x, _)| *x == u) {
                if aparts.run_write(u, q) {
                    how.run_writes.insert(q);
                } else {
                    how.writes.insert(q);
                }
            }
            how.reads.extend(
                facts
                    .task_reads
                    .iter()
                    .filter(|(x, _)| *x == u)
                    .map(|(_, q)| *q),
            );
        }
    }
    // Two tasks that run at the same time conflict both ways: the second
    // one runs while the first one runs, and the other way.
    let pairs: Vec<((u32, bool), (u32, bool))> = out
        .iter()
        .flat_map(|(k, h)| h.with.iter().map(move |&j| (*k, j)))
        .collect();
    for (i, j) in pairs {
        if let Some(h) = out.get_mut(&j) {
            h.with.insert(i);
        }
    }
    let mut hows: Vec<RawHow> = out.into_values().collect();
    add_with(&mut hows, task_runs, with);
    hows
}

thread_local! {
    /// The mutation [`NoSlotWith`] is on.
    static NO_SLOT_WITH: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// A mutation for the tests of the fact oracle (plan stage R0z Z9c-A, C7).
///
/// While the value lives, [`add_with`] adds nothing. The summaries then lose
/// the values of the interface that run with a task outside its window, as
/// on main before C1, and the `with` check of the fact oracle must fail on a
/// run where such values run at the same time.
#[derive(Debug)]
pub struct NoSlotWith {
    old: bool,
}

impl NoSlotWith {
    /// Turns the mutation on until the value drops.
    #[must_use]
    pub fn enter() -> Self {
        Self {
            old: NO_SLOT_WITH.with(|c| c.replace(true)),
        }
    }
}

impl Drop for NoSlotWith {
    fn drop(&mut self) {
        NO_SLOT_WITH.with(|c| c.set(self.old));
    }
}

/// Adds the rows `with` to the hows `hows` of the tasks `task_runs` (plan
/// stage R0z Z9c-A, C1).
///
/// A row has a task, and a value of the interface (the parameter or
/// capture, true for a capture) that the body runs while the task runs,
/// but not at a node in the window of the task: a value that the callee of
/// a call slot runs with the task (`TaskHow::with` of the callee), or a
/// value that a clause of a local handler runs while the task runs. The
/// how of the value of the task gets the value in `with`. A row of the value
/// itself is a second run at the same time (`twice`). A row adds no `with` to the how of the other value: its own task
/// (if it has one) gets the row of the other direction from the callee, or
/// it runs as plain code.
///
/// The verified union (`weft_verified::tasks::compose`) gives the new how:
/// it keeps each flag and each entry of the old how.
pub fn add_with(
    hows: &mut [RawHow],
    task_runs: &[(weft_facts::TaskId, u32, bool, bool)],
    with: &[(weft_facts::TaskId, u32, bool)],
) {
    use weft_verified::tasks::{compose, SlotHow};
    // The verified union has numbers: an even one for a parameter, an odd
    // one for a capture. The order of the pairs is the order of the numbers.
    let code = |i: u32, capture: bool| i.saturating_mul(2).saturating_add(u32::from(capture));
    if with.is_empty() || NO_SLOT_WITH.with(std::cell::Cell::get) {
        return;
    }
    for how in hows.iter_mut() {
        let mut more = SlotHow::default();
        for &(t, param, capture, _) in task_runs {
            if (param, capture) != (how.param, how.capture) {
                continue;
            }
            for &(u, p2, c2) in with {
                if u != t {
                    continue;
                }
                if (p2, c2) == (param, capture) {
                    more.twice = true;
                } else {
                    more.with.push(code(p2, c2));
                }
            }
        }
        if !more.twice && more.with.is_empty() {
            continue;
        }
        more.with.sort_unstable();
        more.with.dedup();
        let old = SlotHow {
            thread: how.thread,
            twice: how.twice,
            with: how.with.iter().map(|&(p, c)| code(p, c)).collect(),
            ..SlotHow::default()
        };
        let new = compose(&old, &more);
        how.thread = new.thread;
        if more.twice {
            how.again(None);
        }
        how.twice = new.twice;
        how.with = new.with.into_iter().map(|x| (x / 2, x % 2 == 1)).collect();
    }
}

/// The nodes after a start of task `t` where the task still runs (the rule
/// `active` of the spec), with the nodes that join it.
fn active_nodes(
    facts: &weft_facts::FnFacts,
    succ: &std::collections::HashMap<weft_facts::NodeId, Vec<weft_facts::NodeId>>,
    t: weft_facts::TaskId,
) -> BTreeSet<weft_facts::NodeId> {
    let ends: BTreeSet<_> = facts.joined_at.iter().filter(|(u, _)| *u == t).collect();
    let mut active = BTreeSet::new();
    let mut work: Vec<_> = facts
        .spawned_at
        .iter()
        .filter(|(u, _)| *u == t)
        .flat_map(|(_, n)| succ.get(n).into_iter().flatten().copied())
        .collect();
    while let Some(q) = work.pop() {
        if active.insert(q) && !ends.contains(&(t, q)) {
            work.extend(succ.get(&q).into_iter().flatten().copied());
        }
    }
    active
}

/// The code of clauses that runs while a task of a callee runs
/// (`factgen::handlers::clause_slot_code`).
#[derive(Clone, Debug, Default)]
pub struct SlotCode {
    /// The values of the interface that the code runs: rows for [`add_with`].
    pub with: Vec<(weft_facts::TaskId, u32, bool)>,
    /// The places that the code accesses, true for a change.
    pub places: Vec<(weft_facts::TaskId, weft_facts::PlaceId, bool)>,
    /// The effects that the code performs past the body, as
    /// [`WaitRaw::slots`].
    pub slots: Vec<SlotWait>,
}

/// Adds the places `places` of code that runs while the tasks `task_runs`
/// run ([`SlotCode::places`]) to the hows `hows` of their values.
pub fn add_places(
    hows: &mut [RawHow],
    task_runs: &[(weft_facts::TaskId, u32, bool, bool)],
    places: &[(weft_facts::TaskId, weft_facts::PlaceId, bool)],
) {
    for &(t, param, capture, _) in task_runs {
        for how in hows
            .iter_mut()
            .filter(|h| (h.param, h.capture) == (param, capture))
        {
            for &(_, q, write) in places.iter().filter(|(u, _, _)| *u == t) {
                if write {
                    how.writes.insert(q);
                } else {
                    how.reads.insert(q);
                }
            }
        }
    }
}

/// The operations of effect `e` that node `n` can perform: each one, if the
/// order of the operations is not known (`SiteCount::order`).
fn ops_at(
    sites: &super::summarize::PerformSites,
    n: weft_facts::NodeId,
    e: &str,
) -> Vec<super::summary::Waited> {
    let order = sites
        .get(&(n, e.to_string()))
        .and_then(|(_, _, c)| c.order.as_ref());
    let Some(o) = order else {
        return vec![(e.to_string(), None)];
    };
    let ops: BTreeSet<u32> = o
        .first
        .iter()
        .chain(&o.lead)
        .chain(&o.follow)
        .copied()
        .collect();
    ops.into_iter().map(|k| (e.to_string(), Some(k))).collect()
}

/// Gives the hows `hows` of the tasks `task_runs` their part `waits`.
///
/// A task that runs a value of the interface can run at a node that performs
/// an operation for a handler of a caller: a task of the body that is active
/// at the node and does not end there, or a task of a call slot (`slots`)
/// whose callee performs the operation. `caps` has the performs through a
/// captured capability, as in [`waits_of`]. `sites` has the operations of each
/// node.
pub fn add_waits(
    hows: &mut [RawHow],
    facts: &weft_facts::FnFacts,
    task_runs: &[(weft_facts::TaskId, u32, bool, bool)],
    raw: &WaitRaw,
    caps: &[(weft_facts::NodeId, u32, String)],
    sites: &super::summarize::PerformSites,
) {
    use std::collections::HashMap;
    use weft_facts::NodeId;
    if task_runs.is_empty() {
        return;
    }
    let escapes = facts.escapes_at.iter().map(|(n, e)| (*n, e));
    let sends: BTreeSet<(NodeId, &String)> = escapes
        .chain(caps.iter().map(|(n, _, e)| (*n, e)))
        .filter(|(_, e)| *e != "Async")
        .collect();
    if sends.is_empty() {
        return;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    for &(t, param, capture, _) in task_runs {
        let active = active_nodes(facts, &succ, t);
        let mut waits: BTreeSet<super::summary::Waited> = sends
            .iter()
            .filter(|(n, _)| active.contains(n) && !facts.joined_at.contains(&(t, *n)))
            .flat_map(|&(n, e)| ops_at(sites, n, e))
            .collect();
        waits.extend(
            raw.slots
                .iter()
                .filter(|(n, u, e)| *u == t && sends.contains(&(*n, &e.0)))
                .map(|(_, _, e)| e.clone()),
        );
        for how in hows
            .iter_mut()
            .filter(|h| (h.param, h.capture) == (param, capture))
        {
            how.waits.extend(waits.iter().cloned());
        }
    }
}

/// Adds the hows `more` of the same tasks, from facts that have more rows (the
/// code of the clauses at the nodes that run them, hole hunt round 25).
///
/// The places are places of the same body as in `hows`, so a run with separate
/// places keeps its part `apart`, not as in [`add_inner`].
pub fn add_same(hows: &mut [RawHow], more: &[RawHow]) {
    for x in more {
        let same = |h: &&mut RawHow| (h.param, h.capture, h.maker) == (x.param, x.capture, x.maker);
        if let Some(how) = hows.iter_mut().find(same) {
            let apart = how.apart.clone();
            let twice = how.twice;
            add_inner(std::slice::from_mut(how), std::slice::from_ref(x));
            (how.twice, how.apart) = (twice, apart);
            super::apart::join(&mut how.twice, &mut how.apart, (x.twice, x.apart.as_ref()));
        }
    }
}

/// Adds the hows `inner` of the values that run in a task inside a task of
/// the body to the hows `hows` of the body.
///
/// A spawn applies the code of its task at the node of the spawn, and the
/// task runs the value of the interface one time there. If the code of the
/// task runs the value in tasks of its own (`fork(|| print(1), || { fork(||
/// p(), || p()) })`), its summary has how it does that (`TaskHow` of the
/// capture). The window rule of [`task_hows`] does not see these tasks: they
/// start and end inside the task of the body. A value with no how in `hows`
/// runs in no task of the body, and it gets nothing here.
pub fn add_inner(hows: &mut [RawHow], inner: &[RawHow]) {
    for x in inner {
        // The clause can be in a callee that the task runs.
        let Some(how) = hows
            .iter_mut()
            .find(|h| (h.param, h.capture, h.maker) == (x.param, x.capture, x.maker))
        else {
            continue;
        };
        how.thread |= x.thread;
        how.foreign |= x.foreign;
        super::apart::join(&mut how.twice, &mut how.apart, (x.twice, x.apart.as_ref()));
        // The body of the closure of the task compares its captures as
        // separate places, and here they can be one place.
        how.apart = None;
        how.with.extend(x.with.iter().copied());
        how.writes.extend(x.writes.iter().copied());
        how.run_writes.extend(x.run_writes.iter().copied());
        how.reads.extend(x.reads.iter().copied());
    }
}

/// The values of the interface that clauses of local handlers run while the
/// tasks `task_runs` run (plan stage R0z Z9c-A, C1): rows for [`add_with`].
///
/// `runs` has each run of a value of the interface in a clause
/// (`factgen::handlers::clause_perform_run_at`: the parameter or capture,
/// true for a capture, and the node): before the first resume point, at a
/// perform of the operation of the clause; after it, at the `Post` node of
/// the `handle`, if the clause also runs at such a perform. A task runs while
/// the clause runs if the node is in the window of the task (the rule
/// `active` of the spec).
///
/// A clause that runs at a call while a task of the callee runs is not here:
/// `handlers::clause_slot_code` finds it from the operations that the callee
/// performs while the task runs ([`super::summary::TaskHow::waits`]).
pub fn clause_with(
    facts: &weft_facts::FnFacts,
    task_runs: &[(weft_facts::TaskId, u32, bool, bool)],
    runs: &[(u32, bool, weft_facts::NodeId)],
) -> Vec<(weft_facts::TaskId, u32, bool)> {
    use std::collections::HashMap;
    use weft_facts::NodeId;
    let mut out = Vec::new();
    if runs.is_empty() || task_runs.is_empty() {
        return out;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let tasks: BTreeSet<weft_facts::TaskId> = task_runs.iter().map(|&(t, _, _, _)| t).collect();
    for &t in &tasks {
        let ends: BTreeSet<NodeId> = facts
            .joined_at
            .iter()
            .filter(|(u, _)| *u == t)
            .map(|(_, n)| *n)
            .collect();
        let mut active: BTreeSet<NodeId> = BTreeSet::new();
        let mut work: Vec<NodeId> = facts
            .spawned_at
            .iter()
            .filter(|(u, _)| *u == t)
            .flat_map(|(_, n)| succ.get(n).into_iter().flatten().copied())
            .collect();
        while let Some(q) = work.pop() {
            if !active.insert(q) || ends.contains(&q) {
                continue;
            }
            work.extend(succ.get(&q).into_iter().flatten().copied());
        }
        for &(param, capture, n) in runs {
            if active.contains(&n) {
                out.push((t, param, capture));
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// The places of the tasks that run while a body runs one function value of
/// its interface as code that is not a task.
///
/// The places are places of the facts of the body: the part
/// `super::summary::Run::during` before the interface map (stage R0e fix,
/// OR7).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct RawDuring {
    /// The parameter, or the capture of a closure body.
    pub param: u32,
    /// True for a capture.
    pub capture: bool,
    /// The places that the tasks change.
    pub writes: BTreeSet<weft_facts::PlaceId>,
    /// The places that the tasks read.
    pub reads: BTreeSet<weft_facts::PlaceId>,
    /// The places that the body changes after a run of the value
    /// (`super::summary::Run::rest`).
    pub rest_writes: BTreeSet<weft_facts::PlaceId>,
    /// The places that the body reads after a run of the value.
    pub rest_reads: BTreeSet<weft_facts::PlaceId>,
    /// `super::summary::Run::rest_caught`.
    pub caught: bool,
    /// The places that the function values change that the body gives to a run
    /// (`super::summary::Run::given`).
    pub given_writes: BTreeSet<weft_facts::PlaceId>,
    /// The places that these function values read.
    pub given_reads: BTreeSet<weft_facts::PlaceId>,
    /// `super::summary::Run::given_race`.
    pub given_race: bool,
    /// `super::summary::Run::over`.
    pub over: BTreeSet<weft_facts::PlaceId>,
    /// `super::summary::Run::later`: a part of `rest_writes`.
    pub later: BTreeSet<weft_facts::PlaceId>,
}

impl RawDuring {
    /// True if the entry says more than an entry that is not there.
    fn acts(&self) -> bool {
        self.caught
            || self.given_race
            || !self.given_writes.is_empty()
            || !self.given_reads.is_empty()
            || !self.rest_writes.is_empty()
            || !self.rest_reads.is_empty()
            || !self.over.is_empty()
    }
}

/// The places of a callee for a value of the interface of the body that it
/// runs (`Run::during` and `Run::rest` of the callee).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Inherited {
    /// The parameter, or the capture of a closure body.
    pub param: u32,
    /// True for a capture.
    pub capture: bool,
    /// The place. `None` gives `caught` only.
    pub place: Option<weft_facts::PlaceId>,
    /// True for a change, false for a read.
    pub write: bool,
    /// True for a place after the run (`Run::rest`), false for a place of a
    /// task that runs with it (`Run::during`).
    pub rest: bool,
    /// `Run::rest_caught` of the callee.
    pub caught: bool,
    /// True for a place of `Run::over` of the callee.
    pub over: bool,
    /// True for a place of `Run::later` of the callee.
    pub later: bool,
}

/// The entry of the value `param` (a capture with `capture`) of `out`.
fn during_entry(
    out: &mut std::collections::BTreeMap<(u32, bool), RawDuring>,
    param: u32,
    capture: bool,
) -> &mut RawDuring {
    out.entry((param, capture)).or_insert_with(|| RawDuring {
        param,
        capture,
        ..RawDuring::default()
    })
}

/// The places `over` that the body changes while it holds a result of a value
/// of its interface (`Run::over`), added to `during`.
pub fn add_over(
    during: Vec<RawDuring>,
    over: Vec<(u32, bool, weft_facts::PlaceId)>,
) -> Vec<RawDuring> {
    let mut more: std::collections::BTreeMap<(u32, bool), RawDuring> =
        std::collections::BTreeMap::new();
    for (param, capture, q) in over {
        during_entry(&mut more, param, capture).over.insert(q);
    }
    add_during(during, more.into_values().collect())
}

/// A function value that the body gives to code of a caller
/// (`factgen::templates`, hole hunt round 83).
#[derive(Clone, Debug)]
pub struct GivenValue {
    /// The task that stands for the value, in the worst way. `None` for a
    /// value that the facts run as plain code.
    pub task: Option<weft_facts::TaskId>,
    /// The places that the value changes, with no task.
    pub writes: Vec<weft_facts::PlaceId>,
    /// The places that the value reads, with no task.
    pub reads: Vec<weft_facts::PlaceId>,
    /// The `Main` node of the call that runs the code.
    pub main: weft_facts::NodeId,
    /// The `Ret` node of the call: the value ends there in the facts.
    pub ret: weft_facts::NodeId,
}

/// The parts `Run::given` and `Run::given_race` of the values of the
/// interface, from the values `given`: each has the parameter (or capture,
/// true) whose run gets the value.
///
/// The code of a caller can run the value as a task in a scope of its maker.
/// The facts of the body end the value at the call, so this finds what the
/// body does after the call. `run_lends` has the lends of the runs of values of
/// the interface: for a place that is no local of the body, the caller knows
/// what the value changes (`Run::rest`).
#[must_use]
pub fn given_values(
    facts: &weft_facts::FnFacts,
    run_lends: &BTreeSet<(weft_facts::NodeId, weft_facts::PlaceId)>,
    given: &[(u32, bool, &GivenValue)],
) -> Vec<RawDuring> {
    use weft_facts::{NodeId, PlaceId, TaskId};
    let mut out = std::collections::BTreeMap::new();
    if given.is_empty() {
        return Vec::new();
    }
    let mut succ: std::collections::HashMap<NodeId, Vec<NodeId>> = std::collections::HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let of = |rows: &[(TaskId, PlaceId)], t: TaskId| -> BTreeSet<PlaceId> {
        rows.iter().filter(|r| r.0 == t).map(|r| r.1).collect()
    };
    let by_run = |r: &(NodeId, PlaceId)| {
        let root = facts.places.get(r.1.index()).map(|i| i.root);
        let root = root.and_then(|x| facts.roots.get(x.index()));
        root.is_some_and(|x| x.kind != weft_facts::RootKind::Local) && run_lends.contains(r)
    };
    for &(param, capture, g) in given {
        let (mut writes, mut reads): (BTreeSet<_>, BTreeSet<_>) = (
            g.writes.iter().copied().collect(),
            g.reads.iter().copied().collect(),
        );
        if let Some(t) = g.task {
            writes.extend(of(&facts.task_writes, t));
            reads.extend(of(&facts.task_reads, t));
        }
        let mut seen: BTreeSet<NodeId> = BTreeSet::new();
        let mut work = vec![g.ret];
        while let Some(n) = work.pop() {
            for &m in succ.get(&n).into_iter().flatten() {
                if seen.insert(m) {
                    work.push(m);
                }
            }
        }
        let at = |rows: &[(NodeId, PlaceId)]| -> Vec<PlaceId> {
            let rows = rows.iter().filter(|r| seen.contains(&r.0) && !by_run(r));
            rows.map(|r| r.1).collect()
        };
        let mut changed = at(&facts.mutates_at);
        changed.extend(at(&facts.lends_mut));
        let mut used = at(&facts.reads_at);
        for &(t, n) in &facts.spawned_at {
            if seen.contains(&n) {
                changed.extend(of(&facts.task_writes, t));
                used.extend(of(&facts.task_reads, t));
            }
        }
        let hit = |xs: &BTreeSet<PlaceId>, ys: &[PlaceId]| {
            xs.iter().any(|&x| ys.iter().any(|&y| overlap(facts, x, y)))
        };
        let race = hit(&reads, &changed) || hit(&writes, &changed) || hit(&writes, &used);
        let d = during_entry(&mut out, param, capture);
        d.given_race |= race;
        d.given_writes.extend(writes);
        d.given_reads.extend(reads);
    }
    out.into_values().collect()
}

/// True if one of the places `a` and `b` is the other one or is below it.
fn overlap(facts: &weft_facts::FnFacts, a: weft_facts::PlaceId, b: weft_facts::PlaceId) -> bool {
    let base = |q: weft_facts::PlaceId| {
        let i = facts.places.get(q.index());
        i.and_then(|i| i.wild_base).unwrap_or(q)
    };
    let below = |x: weft_facts::PlaceId, y: weft_facts::PlaceId| {
        let parent = |q: &weft_facts::PlaceId| facts.places.get(q.index()).and_then(|i| i.parent);
        std::iter::successors(Some(x), parent).any(|q| q == y)
    };
    let (a, b) = (base(a), base(b));
    below(a, b) || below(b, a)
}

/// The tasks `more` that run while the body runs a value of its interface,
/// added to `during`.
pub fn add_during(during: Vec<RawDuring>, more: Vec<RawDuring>) -> Vec<RawDuring> {
    let mut out: std::collections::BTreeMap<(u32, bool), RawDuring> =
        std::collections::BTreeMap::new();
    for x in during.into_iter().chain(more) {
        let d = during_entry(&mut out, x.param, x.capture);
        d.caught |= x.caught;
        d.writes.extend(x.writes);
        d.reads.extend(x.reads);
        d.rest_writes.extend(x.rest_writes);
        d.rest_reads.extend(x.rest_reads);
        d.over.extend(x.over);
        d.given_race |= x.given_race;
        d.given_writes.extend(x.given_writes);
        d.given_reads.extend(x.given_reads);
        d.later.extend(x.later);
    }
    out.into_values().collect()
}

/// The places of the tasks that run while the body of the facts `facts`
/// runs each function value of its interface as code that is not a task
/// (part `runs`, `Run::during`; stage R0e fix, OR7).
///
/// `run_at` has each node that runs such a value (the parameter or
/// capture, true for a capture, the node). A task is active at a node from
/// the nodes after its `spawned_at` node to its `joined_at` nodes (the rule
/// `active` of the spec). The changes and reads of each task that is active
/// at a run node of a value (`task_writes`, `task_reads`) are the places of
/// the value. The tasks of `skip` do not count (the tasks that stand for
/// the code of a clause, `factgen::templates::WaitTask`). `inherited` has
/// the places that a callee gives for a value that it runs while its own
/// tasks run, or that it accesses after the run.
///
/// The places of the tasks that run with the value are places after its run
/// (`Run::rest`) too. [`places_after`] adds the other ones.
pub fn run_during(
    facts: &weft_facts::FnFacts,
    run_at: &[(u32, bool, weft_facts::NodeId)],
    inherited: &[Inherited],
    skip: &BTreeSet<weft_facts::TaskId>,
) -> Vec<RawDuring> {
    use std::collections::{BTreeMap, HashMap};
    use weft_facts::{NodeId, TaskId};
    let mut out: BTreeMap<(u32, bool), RawDuring> = BTreeMap::new();
    for i in inherited {
        let d = during_entry(&mut out, i.param, i.capture);
        d.caught |= i.caught;
        let Some(q) = i.place else {
            continue;
        };
        if i.over {
            d.over.insert(q);
            continue;
        }
        if i.later {
            d.later.insert(q);
        }
        match (i.rest, i.write) {
            (false, true) => d.writes.insert(q),
            (false, false) => d.reads.insert(q),
            (true, true) => d.rest_writes.insert(q),
            (true, false) => d.rest_reads.insert(q),
        };
    }
    if !run_at.is_empty() && !facts.spawned_at.is_empty() {
        let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
        for &(a, b) in &facts.cfg_edge {
            succ.entry(a).or_default().push(b);
        }
        let mut ends: HashMap<TaskId, BTreeSet<NodeId>> = HashMap::new();
        for &(t, n) in &facts.joined_at {
            ends.entry(t).or_default().insert(n);
        }
        let mut starts: BTreeMap<TaskId, Vec<NodeId>> = BTreeMap::new();
        for &(t, n) in &facts.spawned_at {
            if !skip.contains(&t) {
                starts.entry(t).or_default().push(n);
            }
        }
        let runs: BTreeSet<NodeId> = run_at.iter().map(|&(_, _, n)| n).collect();
        // The tasks that are active at each run node.
        let mut on: HashMap<NodeId, Vec<TaskId>> = HashMap::new();
        for (&t, ss) in &starts {
            let none = BTreeSet::new();
            let end = ends.get(&t).unwrap_or(&none);
            let mut seen: BTreeSet<NodeId> = BTreeSet::new();
            let mut work: Vec<NodeId> = ss
                .iter()
                .flat_map(|n| succ.get(n).into_iter().flatten().copied())
                .collect();
            while let Some(q) = work.pop() {
                if !seen.insert(q) || end.contains(&q) {
                    continue;
                }
                if runs.contains(&q) {
                    on.entry(q).or_default().push(t);
                }
                work.extend(succ.get(&q).into_iter().flatten().copied());
            }
        }
        for &(param, capture, n) in run_at {
            let Some(ts) = on.get(&n) else {
                continue;
            };
            let d = during_entry(&mut out, param, capture);
            for &(t, q) in &facts.task_writes {
                if ts.contains(&t) {
                    d.writes.insert(q);
                }
            }
            for &(t, q) in &facts.task_reads {
                if ts.contains(&t) {
                    d.reads.insert(q);
                }
            }
        }
    }
    out.into_values()
        .map(|mut d| {
            d.rest_writes.extend(d.writes.iter().copied());
            d.rest_reads.extend(d.reads.iter().copied());
            d
        })
        .filter(RawDuring::acts)
        .collect()
}

/// Adds to `found` the places that the body of the facts `facts` accesses
/// after each run of a value of its interface (`Run::rest`).
///
/// They are what the nodes that a run node (`run_at`) or a task start of the
/// value (`task_runs`) reaches change, lend and read, and the places of each
/// task that one of these nodes starts. The facts must have the effects of
/// the clauses at the nodes that run them (`factgen::handlers::project`).
///
/// `landings` are the nodes after the handled bodies of the body: a handler
/// can catch an abort of a run that reaches one (`Run::rest_caught`). A task of the
/// value can stop with no abort of the body.
///
/// `run_lends` has the lends of the runs of values of the interface: the
/// other changes are changes of the body itself (`Run::later`). `copies` are
/// the nodes that copy the frames for a later `resume`: they have the changes
/// of their call again, which the callee compares itself.
#[must_use]
pub fn places_after(
    facts: &weft_facts::FnFacts,
    run_at: &[(u32, bool, weft_facts::NodeId)],
    task_runs: &[(weft_facts::TaskId, u32, bool, bool)],
    landings: &BTreeSet<weft_facts::NodeId>,
    (run_lends, copies): (
        &BTreeSet<(weft_facts::NodeId, weft_facts::PlaceId)>,
        &BTreeSet<weft_facts::NodeId>,
    ),
    found: Vec<RawDuring>,
) -> Vec<RawDuring> {
    use std::collections::{BTreeMap, HashMap};
    use weft_facts::{NodeId, PlaceId, TaskId};
    let mut out: BTreeMap<(u32, bool), RawDuring> = found
        .into_iter()
        .map(|d| ((d.param, d.capture), d))
        .collect();
    let mut from: BTreeMap<(u32, bool), BTreeSet<NodeId>> = BTreeMap::new();
    for &(param, capture, n) in run_at {
        from.entry((param, capture)).or_default().insert(n);
    }
    for &(t, param, capture, _) in task_runs {
        from.entry((param, capture)).or_default().extend(
            facts
                .spawned_at
                .iter()
                .filter(|(u, _)| *u == t)
                .map(|&(_, n)| n),
        );
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    for ((param, capture), nodes) in from {
        let next = |n: &NodeId| succ.get(n).into_iter().flatten().copied();
        let mut seen: BTreeSet<NodeId> = BTreeSet::new();
        let mut work: Vec<NodeId> = nodes.iter().flat_map(next).collect();
        while let Some(n) = work.pop() {
            if seen.insert(n) {
                work.extend(next(&n));
            }
        }
        let tasks: BTreeSet<TaskId> = facts
            .spawned_at
            .iter()
            .filter(|(_, n)| seen.contains(n))
            .map(|&(t, _)| t)
            .collect();
        let at = |ps: &[(NodeId, PlaceId)]| -> Vec<PlaceId> {
            ps.iter()
                .filter(|(n, _)| seen.contains(n))
                .map(|&(_, q)| q)
                .collect()
        };
        let of = |ps: &[(TaskId, PlaceId)]| -> Vec<PlaceId> {
            ps.iter()
                .filter(|(t, _)| tasks.contains(t))
                .map(|&(_, q)| q)
                .collect()
        };
        let d = during_entry(&mut out, param, capture);
        d.caught |= landings.iter().any(|n| seen.contains(n))
            || task_runs
                .iter()
                .any(|&(_, p, c, _)| (p, c) == (param, capture));
        let own = facts.lends_mut.iter().filter(|r| !run_lends.contains(r));
        let own = own.chain(&facts.mutates_at);
        d.later.extend(
            own.filter(|r| seen.contains(&r.0) && !copies.contains(&r.0))
                .map(|r| r.1),
        );
        d.later.extend(of(&facts.task_writes));
        d.rest_writes.extend(at(&facts.mutates_at));
        d.rest_writes.extend(at(&facts.lends_mut));
        d.rest_writes.extend(of(&facts.task_writes));
        d.rest_reads.extend(at(&facts.reads_at));
        d.rest_reads.extend(of(&facts.task_reads));
    }
    out.into_values().filter(RawDuring::acts).collect()
}

/// True if a path of `edges` goes from node `from` to a node of `to`.
#[must_use]
pub fn reaches(
    edges: &[(weft_facts::NodeId, weft_facts::NodeId)],
    from: weft_facts::NodeId,
    to: &BTreeSet<weft_facts::NodeId>,
) -> bool {
    if to.is_empty() {
        return false;
    }
    let mut seen = BTreeSet::from([from]);
    let mut work = vec![from];
    while let Some(n) = work.pop() {
        for &(_, m) in edges.iter().filter(|&&(a, _)| a == n) {
            if to.contains(&m) {
                return true;
            }
            if seen.insert(m) {
                work.push(m);
            }
        }
    }
    false
}

/// True if a task starts at a node of `starts`, and each path of `edges` from
/// there to a node of `exits` goes through a node of `ends`, which joins it.
#[must_use]
pub fn ended_before(
    edges: &[(weft_facts::NodeId, weft_facts::NodeId)],
    starts: &BTreeSet<weft_facts::NodeId>,
    ends: &BTreeSet<weft_facts::NodeId>,
    exits: &[weft_facts::NodeId],
) -> bool {
    let mut succ: std::collections::HashMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> =
        std::collections::HashMap::new();
    for &(a, b) in edges {
        succ.entry(a).or_default().push(b);
    }
    // A start at an exit is a task that still runs there.
    if starts.is_empty() || starts.iter().any(|n| exits.contains(n)) {
        return false;
    }
    let next = |n: &weft_facts::NodeId| succ.get(n).into_iter().flatten().copied();
    let mut seen = BTreeSet::new();
    let mut work: Vec<_> = starts.iter().flat_map(next).collect();
    while let Some(n) = work.pop() {
        if ends.contains(&n) || !seen.insert(n) {
            continue;
        }
        if exits.contains(&n) {
            return false;
        }
        work.extend(next(&n));
    }
    true
}

/// The facts of the part `waits` that the fact generator records at the
/// nodes of a body (follow-up F19.5, issue #50).
#[derive(Clone, Debug, Default)]
pub struct WaitRaw {
    /// A part `waits` of a summary that a node applies: the node, the
    /// effect, a place that σ gives there (`None` names the effect only: a
    /// task runs, but it accesses no place that σ gives), and true for a
    /// change (else a read).
    pub places: Vec<(
        weft_facts::NodeId,
        String,
        Option<weft_facts::PlaceId>,
        bool,
    )>,
    /// A task that a run at a node starts and that can run while the node
    /// waits at an operation: a task of a value that the callee or the
    /// value itself can perform or abort after, and a task of a value that
    /// the callee runs as a task. The flag is true if code of the callee
    /// can wait after the run (`Run::then`, a task of the callee): the
    /// facts of the value do not see that wait.
    pub starts: Vec<(weft_facts::NodeId, weft_facts::TaskId, bool)>,
    /// A task of a call slot that can run while the callee waits at an
    /// operation (`super::summary::TaskHow::waits`): the node of the call,
    /// the task and the operation.
    pub slots: Vec<SlotWait>,
}

impl WaitRaw {
    /// Adds the rows of `more`.
    pub fn add(&mut self, more: Self) {
        self.places.extend(more.places);
        self.starts.extend(more.starts);
        self.slots.extend(more.slots);
    }
}

/// An operation that the callee at a node performs while a task runs.
pub type SlotWait = (
    weft_facts::NodeId,
    weft_facts::TaskId,
    super::summary::Waited,
);

/// The places of the part `waits` of one effect: the changes and the
/// reads.
pub type WaitPlaces = (
    BTreeSet<super::summary::IPlace>,
    BTreeSet<super::summary::IPlace>,
);

/// The part `waits` of a body from its facts `facts` (follow-up F19.5,
/// issue #50).
///
/// A node of the body (one of the first `nodes` nodes) that sends an
/// effect other than `Async` past the function (`escapes_at`) waits there
/// for a handler of a caller. Each task that runs at the node can run while
/// the clause runs: a task that is active at the node and does not end
/// there (the rule `active` of the spec), and each task of `raw.starts` at
/// the node. Their changes and reads (`task_writes`, `task_reads`), and the
/// places of `raw.places` at the node, are the places of the effect.
/// `place` gives the interface place of a place of the facts; a place with
/// none is not in the part, but the effect gets its key.
///
/// A closure can also wait for a handler of its maker: `caps` has each node
/// that performs through a captured capability, with the effect
/// (`Handlers::cap_performs`).
pub fn waits_of(
    facts: &weft_facts::FnFacts,
    nodes: usize,
    raw: &WaitRaw,
    caps: &[(weft_facts::NodeId, u32, String)],
    place: &dyn Fn(weft_facts::PlaceId) -> Option<super::summary::IPlace>,
) -> std::collections::BTreeMap<String, WaitPlaces> {
    use std::collections::{BTreeMap, HashMap};
    use weft_facts::{NodeId, PlaceId, TaskId};
    let mut out: BTreeMap<String, WaitPlaces> = BTreeMap::new();
    let mut at: BTreeMap<NodeId, BTreeSet<&str>> = BTreeMap::new();
    for (n, e) in &facts.escapes_at {
        if n.index() < nodes && e != "Async" {
            at.entry(*n).or_default().insert(e.as_str());
        }
    }
    for (n, _, e) in caps {
        at.entry(*n).or_default().insert(e.as_str());
    }
    if at.is_empty() {
        return out;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let mut ends: HashMap<TaskId, BTreeSet<NodeId>> = HashMap::new();
    for &(t, n) in &facts.joined_at {
        ends.entry(t).or_default().insert(n);
    }
    let mut starts: HashMap<TaskId, Vec<NodeId>> = HashMap::new();
    for &(t, n) in &facts.spawned_at {
        starts.entry(t).or_default().push(n);
    }
    // The nodes where each task is active.
    let mut active: HashMap<TaskId, BTreeSet<NodeId>> = HashMap::new();
    for (&t, ss) in &starts {
        let none = BTreeSet::new();
        let end = ends.get(&t).unwrap_or(&none);
        let mut on: BTreeSet<NodeId> = BTreeSet::new();
        let mut work: Vec<NodeId> = ss
            .iter()
            .flat_map(|n| succ.get(n).into_iter().flatten().copied())
            .collect();
        while let Some(q) = work.pop() {
            if !on.insert(q) || end.contains(&q) {
                continue;
            }
            work.extend(succ.get(&q).into_iter().flatten().copied());
        }
        active.insert(t, on);
    }
    let base = |q: PlaceId| facts.wild_base(q).unwrap_or(q);
    let mut writes: HashMap<TaskId, Vec<PlaceId>> = HashMap::new();
    for &(t, q) in &facts.task_writes {
        writes.entry(t).or_default().push(base(q));
    }
    let mut reads: HashMap<TaskId, Vec<PlaceId>> = HashMap::new();
    for &(t, q) in &facts.task_reads {
        reads.entry(t).or_default().push(base(q));
    }
    for (n, effects) in at {
        let mut live: BTreeSet<TaskId> = active
            .iter()
            .filter(|(t, on)| on.contains(&n) && !ends.get(t).is_some_and(|e| e.contains(&n)))
            .map(|(&t, _)| t)
            .collect();
        live.extend(
            raw.starts
                .iter()
                .filter(|(m, _, _)| *m == n)
                .map(|&(_, t, _)| t),
        );
        let mut mine: WaitPlaces = (BTreeSet::new(), BTreeSet::new());
        for t in &live {
            for &q in writes.get(t).into_iter().flatten() {
                mine.0.extend(place(q));
            }
            for &q in reads.get(t).into_iter().flatten() {
                mine.1.extend(place(q));
            }
        }
        for e in effects {
            let given: Vec<(Option<PlaceId>, bool)> = raw
                .places
                .iter()
                .filter(|(m, f, _, _)| *m == n && f == e)
                .map(|&(_, _, q, w)| (q, w))
                .collect();
            if live.is_empty() && given.is_empty() {
                continue;
            }
            let ps = out.entry(e.to_string()).or_default();
            ps.0.extend(mine.0.iter().cloned());
            ps.1.extend(mine.1.iter().cloned());
            for (q, w) in given {
                let Some(q) = q else {
                    continue;
                };
                let ip = place(base(q));
                if w {
                    ps.0.extend(ip);
                } else {
                    ps.1.extend(ip);
                }
            }
        }
    }
    out
}
