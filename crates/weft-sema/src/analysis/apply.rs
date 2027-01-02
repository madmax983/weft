//! The application of a summary at a run node (`docs/ir.md` 6.7):
//! `apply(Σ, σ, n, kind)`.
//!
//! `σ` ([`Sigma`]) maps the places of the interface of the callee onto the
//! places of the caller at the run node: the places of each argument, the
//! places that the references behind a reference argument point into, the
//! `rc` groups, the frame root of the callee, and the places of a caller
//! (the root of the places of the callers of the run node). Stage F5 knows one kind of
//! run node: a `Call` of a function item ([`RunKind::Item`]). Stage F7 adds
//! the `UnwindValue` of a value whose type has an `on abort` function
//! ([`RunKind::OnAbort`]).
//!
//! - [`main`] gives the facts of the `Main` node: the parts `reads`, `muts`,
//!   `lends`, `performs`, `multi`, and the checks of one call
//!   against its callee (`call_arg` of each place that an argument reaches,
//!   also through the references behind it, R3RT3; `call_mut`, `arg_at`,
//!   `param_in`, `uniq_param`, `arg_aliased`, the argument sites).
//! - [`ret_value`] gives the value of the result (part `ret`): it binds at
//!   the `Ret` node.
//! - [`stores`] gives the values that go behind a reference argument that
//!   the callee changes (part `stores`, R3RT6).
//!
//! The analysis (`super::transfer`) and the templates of the fact generator
//! (`crate::factgen::templates`) both read these functions, so the state
//! after a call and the facts of the call agree.

use std::collections::BTreeSet;

use weft_facts::{ArgSite, NodeId, PlaceId, Span, Step, StepKind};
use weft_ir::ty::AdtKind;
use weft_ir::{BodyId, FnDecl, Operand, Ty, TyId, TyTable};

use super::domain::{AbsVal, PathStep, State, Tree};
use super::sig::{byval_refs, holds_refs, is_ref};
use super::summary::{CapIface, Clash, Flow, IPlace, IRoot, IStep, Summary};
use super::transfer::{self, Cx};
use crate::factgen::alpha::{AlphaError, Role};
use crate::factgen::kernel::{self, CallEff};
use crate::irbuild::subst;
use crate::props::ir_props;

/// The kind of a run node (`docs/ir.md` 6.7, "The kinds of run node").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RunKind {
    /// A `Call` of a function item: σ maps the parameters to the arguments.
    Item,
    /// An `UnwindValue` with an `on abort` function (`docs/ir.md` 5.28): σ
    /// maps the parameter to the value. The function gets the root
    /// handlers (`CapArgs::Root`), so its effects do not go to a handler of
    /// the code that aborts, and the unwinder drops its result. W0118 checks
    /// the rest of the function (`crate::factgen::checks`).
    OnAbort,
    /// A `Call` of a closure value that the body knows (stage F11): σ maps
    /// the parameters of the closure to the arguments, and each capture to
    /// the places of its variable at the run node (`Sigma::captures`).
    Closure,
    /// A `Call` of a function value that the body does not know (stage
    /// F12): code of a caller (`super::unknown::code_of_caller`, map N2).
    Unknown,
    /// A run of a function value that a callee does (part `runs`, stage
    /// F12): the callee gives the arguments, so the node has no check of
    /// the arguments against the parameters of the value (`call_arg`,
    /// `call_mut`, W0312), only the check of the places that the value
    /// changes against the places that its environment points into.
    Run,
    /// [`RunKind::Run`] at the `Main` node of the call: the check of the
    /// arguments of the call is at that node, so the run has no check of
    /// its own there (its check is at `Ret`).
    RunShared,
}

/// Function values that the callee puts into what the results of a value point
/// into.
///
/// The parts are the key of the value (the parameter, or the capture with `true`), the
/// function values, and what their environments point into.
pub type ResultFns = ((u32, bool), BTreeSet<super::FnVal>, Vec<PlaceId>);

/// σ of a run node: the places of the caller for the interface roots of the
/// callee.
#[derive(Clone, Debug, Default)]
pub struct Sigma {
    /// The type of each parameter with the type arguments of the call.
    pub tys: Vec<TyId>,
    /// The type of each parameter as the callee declares it, for a call of
    /// an item ([`generic_given`]).
    pub declared: Vec<TyId>,
    /// σ(`Param(i)`) for the parts `muts`, `reads`, `lends` and the stated
    /// places: the places of a reference argument, or the places that the
    /// references of a by-value argument point into if its parameter can hold
    /// references. Else empty.
    pub args: Vec<Vec<PlaceId>>,
    /// The places that the references of each argument point into, also for
    /// a parameter of a type parameter: what flows into the result.
    pub values: Vec<Vec<PlaceId>>,
    /// The handle places `h.*` of the `Rc` handles on the way to each
    /// argument: a reference through a handle depends on it (ADR 0003).
    pub deps: Vec<Vec<PlaceId>>,
    /// σ(`Held(i)`): the places that the references behind a reference
    /// argument point into, if its pointee can hold a reference. For a
    /// by-value argument, what the references behind its references point
    /// into ([`refs_behind`]).
    pub helds: Vec<Vec<PlaceId>>,
    /// The places that two references in one argument can point into
    /// (`shared_places`), for a call.
    pub twice: Vec<BTreeSet<PlaceId>>,
    /// Each argument is `@ uniq`.
    pub uniq: Vec<bool>,
    /// σ(`Frame`): the root of the callee frame of the run node.
    pub frame: Option<PlaceId>,
    /// The id of the run node: each run node gives its splits and its
    /// one-place instances ids of their own.
    pub inst: u32,
    /// The run node is in a cycle of the CFG (a loop): its result gets no
    /// one-place instance (`docs/ir.md` 6.6).
    pub cyclic: bool,
    /// σ(`Capture(k)`) of a closure: the places of the variable of a `Kept`
    /// or a `ByRef` capture at the run node (its value now, RR7), or the
    /// place of the closure value for a `ByMove` capture.
    pub captures: Vec<Vec<PlaceId>>,
    /// σ(`CaptureHeld(k)`) of a closure: what the references in the value of
    /// capture `k` point into at the run node.
    pub cap_helds: Vec<Vec<PlaceId>>,
    /// For a run that a callee does ([`RunKind::Run`]): the places of the
    /// other arguments of the call that gives the value to the callee. The
    /// callee can keep them across the run, so the value must not change
    /// them through its environment (W0312).
    pub others: Vec<PlaceId>,
    /// For a run of a result ([`RunKind::Run`]): the places that the callee
    /// gave to the runs that gave the result (`let q = m(s); q()`). The
    /// environment of the result can hold them, and the callee knows that:
    /// they count as places that the callee gives (hole hunt round 30).
    pub known: Vec<PlaceId>,
    /// For a run that a callee does ([`RunKind::Run`]): the places in `args`
    /// that only the result of another run gives (`Run::from`, `f(h())`). The
    /// callee does not have such a reference before that run, so a change by
    /// another value of the node is no W0312: the part `held_results` checks
    /// it. A change by the value itself is one.
    pub results: Vec<PlaceId>,
    /// For a run that a callee does ([`RunKind::Run`]): the places that a
    /// reference of the callee (or of a callee around it) keeps across the
    /// run (`Run::kept`, stage ALIASRUN). A change of the value that makes
    /// such a reference invalid is W0312 at the node.
    pub kept: Vec<PlaceId>,
    /// For a run that a callee does ([`RunKind::Run`]): the places that the
    /// callee gave to an earlier run and that can be gone at this run
    /// (`Run::lost`). The environment of the value must not point into them
    /// (W0312).
    pub lost: Vec<PlaceId>,
    /// For a run that a callee does ([`RunKind::Run`]): the places that the
    /// callee gives at each position of the run (`Run::by_arg`, stage
    /// ALIASRUN), if they are known. A change through parameter `i` of the
    /// value goes to the places of position `i` only.
    pub by_arg: Option<Vec<Vec<PlaceId>>>,
    /// For a run that a callee does: the places that overlap here and that
    /// the callee gives to two positions of the run as separate places of
    /// its interface ([`twins`]).
    pub twins: Vec<Twin>,
    /// The places that the results of the runs of the callee point into,
    /// for the runs whose results the callee changes (`Run::ret_changed`,
    /// issue #156): the places that the values of the run node give back.
    /// The node changes them.
    pub ret_changed: Vec<PlaceId>,
    /// The parameters of the callee whose runs give back what the callee
    /// changes, with values that the node does not know (issue #156): the
    /// places that the node gives at that position (`by_arg`, else `args`).
    pub ret_changed_pos: Vec<u32>,
    /// As `ret_changed` and `ret_changed_pos`, for the runs whose results
    /// the callee reads (`Run::ret_read`, issue #156): the node reads them.
    pub ret_read: Vec<PlaceId>,
    /// See `ret_read`.
    pub ret_read_pos: Vec<u32>,
    /// What the values that the callee runs give back, as far as the run
    /// node knows them. The callee sees such a result as a place of a caller
    /// (`IRoot::Caller`): a closure `|| f()` gives back what `f` gives back
    /// ([`with_gives`]).
    pub gives: Vec<Give>,
    /// The function values that the callee puts into what the results of its
    /// runs point into (part `put_fns` with the root `IRoot::Result`, hole
    /// hunt round 35): the key of the value, the function values, and the
    /// places that their environments point into.
    pub result_fns: Vec<ResultFns>,
    /// The type of the result of the run, if the node knows it.
    pub ret_ty: Option<TyId>,
    /// For code of a caller that a callee runs, with a result of a type
    /// parameter: the place of the result (`Role::Gret`). The result of the
    /// run node can be this value (`fn call0<T>(f: fn() -> T) -> T { f() }`).
    pub result: Option<PlaceId>,
    /// For code of a caller: the places that the values that it gets give
    /// back (issue #156). The code lends them, as it lends the places that
    /// it gets.
    pub ret_lent: Vec<PlaceId>,
    /// σ(`CaptureDeep(k)`) of a closure: what the references behind those
    /// point into at the run node.
    pub cap_deeps: Vec<Vec<PlaceId>>,
    /// For a value that a closure runs through a capture
    /// ([`RunKind::Run`]): what the environments of the closures on the way
    /// point into. A change there is a change through the environment of
    /// the value that the callee runs, not through a place that the callee
    /// gives (W0312, follow-up F13.2).
    pub env: Vec<PlaceId>,
    /// A value that a closure runs through a capture ([`RunKind::Run`]):
    /// the closure itself gives the places of the run (`args`, `others`),
    /// not the callee of the node. They are no argument of the node (no
    /// `call_arg`, except a place of an environment): a change of the
    /// closure there is code of the closure before or after the run, and
    /// the body of the closure checks the run (issue #58).
    pub nested: bool,
    /// A call of a function item whose effects of the row each go to a
    /// local handler (plan stage F15): the node runs the clauses itself
    /// (`clause::call_clauses`), so the operations lend no place; only the
    /// part `code_lends` of the lends holds.
    pub local_ops: bool,
}

/// A place that the result of a run of a callee points into, or leads to
/// ([`Sigma::gives`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Give {
    /// The place.
    pub place: PlaceId,
    /// The type of the result of the run, if the node knows it.
    pub ty: Option<TyId>,
    /// A reference behind the references of the result points into the
    /// place, not a reference of the result: the callee can read it there
    /// (`|| f().x`).
    pub held: bool,
    /// The result does not reach the result of the callee
    /// (`Run::ret_local`).
    pub local: bool,
    /// The value that gives it: the parameter of the callee, or its capture
    /// (`true`).
    pub from: (u32, bool),
}

/// True if fact place `p` is place `e` or a place below it. A wildcard
/// place `e` stands for its base place.
pub(super) fn at_or_below(facts: &weft_facts::FnFacts, p: PlaceId, e: PlaceId) -> bool {
    let e = facts.wild_base(e).unwrap_or(e);
    let mut at = Some(p);
    while let Some(q) = at {
        if q == e {
            return true;
        }
        at = facts.places.get(q.index()).and_then(|i| i.parent);
    }
    false
}

/// A position of a run (`None`: not known), a place that the run gets there
/// and a place that overlaps it and that the run gets at another position.
pub type Twin = (Option<usize>, PlaceId, PlaceId);

/// The part `Sigma::twins` of a run `run` of a callee, with the σ of the call.
///
/// `fn call(f: fn(&T, &T), x: &T, y: &T) { f(x, y) }`: the callee sees `x`
/// and `y` as separate places. The call `call(f, &v, &v)` gives them one
/// place, so a change of `f` through its first parameter changes the place
/// of the second one. Two equal places of the interface give no pair: the
/// check of the callee itself has them (`f(x, x)`).
///
/// # Errors
///
/// The errors of σ.
pub fn twins(
    cx: &mut Cx<'_>,
    s: &Sigma,
    run: &super::summary::Run,
) -> Result<Vec<Twin>, AlphaError> {
    // Each place of the interface with its position and its places here.
    let mut at: Vec<(Option<usize>, IRoot, Vec<PlaceId>)> = Vec::new();
    match &run.by_arg {
        Some(ps) => {
            let held = run.held_by_arg.iter().flat_map(|h| h.iter().enumerate());
            for (i, ips) in ps.iter().enumerate().chain(held) {
                for ip in ips {
                    at.push((Some(i), ip.root.clone(), own_places(cx, s, ip)?));
                }
            }
        }
        None => {
            for ip in &run.args {
                at.push((None, ip.root.clone(), own_places(cx, s, ip)?));
            }
        }
    }
    // A task of the callee has these places while the callee runs the value
    // (`Run::during`): a change of the value is a race. A task that changes a
    // place is a change of the callee, which the check of its arguments has.
    for ip in &run.during.reads {
        at.push((None, ip.root.clone(), own_places(cx, s, ip)?));
    }
    // A value of a type parameter has no place in the summary: the caller
    // knows its references. The callee can give it to the run, and it can
    // keep it across the run (`fn two<A, B>(f: fn(A), g: fn(B), a: A, b: B) {
    // f(a); g(b) }`).
    let mut generic = Vec::new();
    for (i, &d) in s.declared.iter().enumerate() {
        let k = u32::try_from(i).unwrap_or(u32::MAX);
        let mut names = BTreeSet::new();
        type_params(cx.tys, d, true, &mut names);
        let code = matches!(cx.tys.try_get(d), Some(Ty::Fn(_)));
        if names.is_empty() || code || (!run.capture && k == run.param) {
            continue;
        }
        let parts = [&s.values, &s.helds];
        let parts = parts
            .into_iter()
            .take(if is_ref(cx.tys, d) { 2 } else { 1 });
        let ps = parts.filter_map(|p| p.get(i)).flatten().copied().collect();
        at.push((None, IRoot::Param(k), ps));
        generic.push(k);
    }
    // A place of a caller can be each place that code of a caller gives: it
    // is separate from no place.
    at.retain(|x| x.1 != IRoot::Caller);
    // One value of two type parameters (`fn f<A, B>(g: fn(A, B), t: (A, B))`)
    // can have two references into one place.
    let many: BTreeSet<u32> = generic
        .into_iter()
        .filter(|&k| {
            let ty = |of: &[TyId]| of.get(k as usize).copied();
            ty(&s.declared).is_some_and(|t| many_refs(cx.tys, t, true))
                && ty(&s.tys).is_none_or(|t| many_refs(cx.tys, t, false))
        })
        .collect();
    let many = |r: &IRoot| matches!(r, IRoot::Param(k) if many.contains(k));
    let mut out = Vec::new();
    for (i, a, ps) in &at {
        for (j, b, qs) in &at {
            if (one_value(a, b) && !(i.is_none() && j.is_none() && many(a)))
                || (i.is_some() && i == j)
            {
                continue;
            }
            // Two references of one value: the place itself counts only if
            // two references can point into it.
            let twice = match (a, one_value(a, b)) {
                (IRoot::Param(k), true) => s.twice.get(*k as usize),
                _ => None,
            };
            for &p in ps {
                let over = |q: &&PlaceId| {
                    clashes(cx.facts, (p, **q, Clash::Call))
                        && (**q != p || twice.is_none_or(|t| t.contains(&p)))
                };
                out.extend(qs.iter().filter(over).map(|&q| (*i, p, q)));
            }
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// True if the roots `a` and `b` are parts of one parameter or of one capture:
/// the callee itself compares them.
fn one_value(a: &IRoot, b: &IRoot) -> bool {
    let of = |r: &IRoot| match r {
        IRoot::Param(i) | IRoot::Held(i) => Some((false, *i)),
        IRoot::CaptureCell(k)
        | IRoot::Capture(k)
        | IRoot::CaptureHeld(k)
        | IRoot::CaptureDeep(k) => Some((true, *k)),
        _ => None,
    };
    a == b || (of(a).is_some() && of(a) == of(b))
}

/// A pair of `Summary::self_kept` in the places of a body.
pub type Pair = (PlaceId, PlaceId, Clash);

/// True if the places `q` and `x` of a pair of `Summary::self_kept` conflict.
///
/// For a reference into `x`, the change of `q` can make it invalid
/// (`may_invalidate`); for a task and a call, the places overlap.
pub fn clashes(facts: &weft_facts::FnFacts, (q, x, how): Pair) -> bool {
    match how {
        Clash::Ref => may_invalidate(facts, q, x),
        Clash::Task | Clash::Call => at_or_below(facts, q, x) || at_or_below(facts, x, q),
    }
}

/// The check of `Summary::self_kept` of a closure at a node `n` that runs
/// it (stage ALIASRUN): a change of the closure through one root and a live
/// reference of it into another root, where σ gives both roots places that
/// overlap. If the change can make the reference invalid
/// ([`may_invalidate`]), the node gets `call_arg` of the place of the
/// reference (root `roots::KEPT`) and `call_mut` of the change (root
/// `roots::KEPT_CHANGE`): W0312.
///
/// With the positions of a run known (`Sigma::by_arg`), parameter `i` has
/// the places of position `i` only.
///
/// # Errors
///
/// The errors of σ.
///
/// A generic callee has no place for an argument of the type of a type
/// parameter (`fn call<A, B>(f: fn(A) -> B, a: A) -> B { f(a) }`): a
/// parameter with no place can have each place of the other arguments of the
/// call (`Sigma::others`).
fn self_kept(
    cx: &mut Cx<'_>,
    n: NodeId,
    sum: &Summary,
    s: &Sigma,
    item: bool,
) -> Result<(), AlphaError> {
    let given = |cx: &mut Cx<'_>, ip: &IPlace| -> Result<Vec<PlaceId>, AlphaError> {
        let own = own_places(cx, s, ip)?;
        if own.is_empty() && matches!(ip.root, IRoot::Param(_)) {
            return Ok(s.others.clone());
        }
        Ok(own)
    };
    for (m, k, how) in &sum.self_kept {
        // A change through the result of an operation (hole hunt round 40):
        // the places that a local clause can give, and those of a caller.
        // A read too: the place `k` of a pair of a task (round 82).
        let (back, read_back) = (m.root == IRoot::Caller, k.root == IRoot::Caller);
        let of = |cx: &mut Cx<'_>, ip: &IPlace| -> Result<Vec<PlaceId>, AlphaError> {
            if ip.root != IRoot::Caller {
                return given(cx, ip);
            }
            let mut v = vec![cx.roots.caller(cx.facts)];
            v.extend(cx.hx.back_sure.get(&s.inst).into_iter().flatten());
            Ok(v)
        };
        let (ms, ks) = (of(cx, m)?, of(cx, k)?);
        // The argument is the value of a parameter of the body: the pair can
        // go to the caller of the body (`Passed`).
        if item && !back && !read_back {
            if let Some(pass) = passed(cx, n, s, (m, k, *how), (&ms, &ks))? {
                cx.hx.passed_kept.insert(pass);
                continue;
            }
        }
        // The two places can be one for a caller only: the pair goes into the
        // summary of the body that has this node too.
        let all = ms
            .iter()
            .flat_map(|&q| ks.iter().map(move |&x| (q, x, *how)));
        if back && (item || sum.caller_muts) {
            let caller = cx.roots.caller(cx.facts);
            cx.hx
                .inner_caller
                .extend(ks.iter().map(|&x| (caller, x, *how)));
        }
        if read_back {
            let caller = cx.roots.caller(cx.facts);
            cx.hx
                .inner_caller
                .extend(ms.iter().map(|&q| (q, caller, *how)));
        }
        cx.hx.inner_kept.extend(all);
        for &x in &ks {
            let bad: Vec<PlaceId> = ms
                .iter()
                .copied()
                .filter(|&q| clashes(cx.facts, (q, x, *how)))
                .collect();
            if bad.is_empty() {
                continue;
            }
            // A function changes the place itself or gives it to code: the
            // pair has no place of the result of an operation.
            if !item && !back && *how == Clash::Ref && through_op_result(sum) {
                kept_refusal();
                continue;
            }
            cx.facts.call_arg.push((n, x, how.root()));
            cx.facts
                .call_mut
                .extend(bad.iter().map(|&q| (n, q, crate::roots::KEPT_CHANGE)));
        }
    }
    Ok(())
}

/// A pair of `Summary::self_kept` of a callee that a call gives to the caller
/// of its body, with no check at the call.
///
/// The callee changes a place through parameter `i` and keeps a reference
/// that parameter `i` gives. The argument is the value of parameter `j` of
/// the body: σ(`Param(i)`) is the pointee of parameter `j`, and
/// σ(`Held(i)`) is the wildcard place of what the references behind
/// parameter `j` point into. The body sees all these references as one
/// place, so the pair clashes in the body (a false W0312). But the body
/// does not know if the two references are one. The caller of the body
/// knows. Thus the pair goes into the summary of the body, with the root
/// place of `Held(j)` for `Held(i)`, as the callee has it.
///
/// This is correct only if the body does not change the references behind
/// parameter `j`: then the references of the argument are those that the
/// caller gave. [`passed_pairs`] examines the changes of the body. If the
/// body changes them, the call gets its check (the rows `coarse`) as if the
/// pair did not go to the caller.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Passed {
    /// The call node.
    pub node: NodeId,
    /// The pointee of parameter `j` of the body (the root place).
    pub param: PlaceId,
    /// The pairs for the summary of the body.
    pub pairs: Vec<Pair>,
    /// The pairs of the usual σ, if the body changes the references.
    pub coarse: Vec<Pair>,
}

/// The pair `(m, k, how)` of `Summary::self_kept` of a callee at the call
/// node `n` as a [`Passed`] pair, if it is one. `ms` and `ks` are the places
/// of the usual σ `s`.
///
/// # Errors
///
/// The errors of σ.
fn passed(
    cx: &mut Cx<'_>,
    n: NodeId,
    s: &Sigma,
    (m, k, how): (&IPlace, &IPlace, Clash),
    (ms, ks): (&[PlaceId], &[PlaceId]),
) -> Result<Option<Passed>, AlphaError> {
    let Some(entry) = cx.hx.pass_entry else {
        return Ok(None);
    };
    let param_of = |p: &IPlace| match p.root {
        IRoot::Param(i) | IRoot::Held(i) => Some(i),
        _ => None,
    };
    let Some(i) = param_of(m).filter(|&i| param_of(k) == Some(i)) else {
        return Ok(None);
    };
    let i = i as usize;
    let facts = &*cx.facts;
    let info = |q: PlaceId| facts.places.get(q.index());
    let role = |q: PlaceId| info(q).and_then(|x| cx.roots.role(x.root));
    // σ(`Param(i)`) is the root place of the pointee of parameter `j`.
    let (Some([a]), Some([w])) = (
        s.args.get(i).map(Vec::as_slice),
        s.helds.get(i).map(Vec::as_slice),
    ) else {
        return Ok(None);
    };
    let (a, w) = (*a, *w);
    let Some(Role::Param(b, j)) = role(a) else {
        return Ok(None);
    };
    if b != entry || info(a).is_none_or(|x| x.parent.is_some()) {
        return Ok(None);
    }
    // σ(`Held(i)`) is the wildcard place of the root of `Held(j)`.
    let Some(h) = info(w).and_then(|x| x.parent) else {
        return Ok(None);
    };
    let wild = info(w)
        .and_then(|x| x.steps.last())
        .is_some_and(weft_facts::is_wild_step);
    if !wild || info(h).is_none_or(|x| x.parent.is_some()) || role(h) != Some(Role::Held(b, j)) {
        return Ok(None);
    }
    let mut exact = s.clone();
    if let Some(x) = exact.helds.get_mut(i) {
        *x = vec![h];
    }
    let (qs, xs) = (
        places(cx, &exact, m, Base::Args)?,
        places(cx, &exact, k, Base::Args)?,
    );
    let pairs: Vec<Pair> = qs
        .iter()
        .flat_map(|&q| xs.iter().map(move |&x| (q, x, how)))
        .collect();
    // A pair that clashes in the places of the callee clashes here too.
    if pairs.is_empty() || pairs.iter().any(|&x| clashes(cx.facts, x)) {
        return Ok(None);
    }
    let coarse = ms
        .iter()
        .flat_map(|&q| ks.iter().map(move |&x| (q, x, how)))
        .collect();
    Ok(Some(Passed {
        node: n,
        param: a,
        pairs,
        coarse,
    }))
}

/// The pairs of `Summary::self_kept` of the [`Passed`] pairs `passed` of a
/// function body with the facts `facts`.
///
/// If the body changes a place of the pointee of the parameter (a row of
/// `mutates_at`, `lends_mut`, `releases_at` or `moved_part` in a place with
/// its root), the references of the argument can be others than those that
/// the caller gave. Then the call node gets the check of the usual σ
/// (W0312, as `self_kept` does), and the pairs of the usual σ.
pub fn passed_pairs(facts: &mut weft_facts::FnFacts, passed: &BTreeSet<Passed>) -> Vec<Pair> {
    let mut out = Vec::new();
    for x in passed {
        let root = |q: PlaceId| facts.places.get(q.index()).map(|i| i.root);
        let top = root(x.param);
        let changes = facts
            .mutates_at
            .iter()
            .chain(&facts.lends_mut)
            .chain(&facts.releases_at)
            .map(|r| r.1)
            .chain(facts.moved_part.iter().map(|r| r.0));
        let changed = changes.into_iter().any(|q| root(q) == top);
        if !changed {
            out.extend(x.pairs.iter().copied());
            continue;
        }
        out.extend(x.coarse.iter().copied());
        let bad: Vec<Pair> = x
            .coarse
            .iter()
            .copied()
            .filter(|&p| clashes(facts, p))
            .collect();
        for (q, k, how) in bad {
            facts.call_arg.push((x.node, k, how.root()));
            facts.call_mut.push((x.node, q, crate::roots::KEPT_CHANGE));
        }
    }
    out
}

/// Why a program with a conflict of stage ALIASRUN goes to the old pipeline.
///
/// The value changes a place through the result of an operation of a
/// caller (`through_op_result`). Its summary then has changes of its
/// parameters that the result can name, also where the clause gives back
/// another place (review probe r12 of ALIASRUN). The conflict can be a
/// false one, so the node gets no row, and the program is in scope only if
/// another error rejects it (`clause::note_pending`).
pub const KEPT_CALLER_MUTS: &str =
    "a function value that changes a place through the result of an operation, where a callee keeps a reference that the change can make invalid (stage ALIASRUN)";

/// True if the value of summary `sum` changes a place through the result of
/// an operation of a caller: the part `caller_muts`, or a change with the
/// root `Caller` (the summary of a closure, review probe r12 of ALIASRUN).
fn through_op_result(sum: &Summary) -> bool {
    sum.caller_muts
        || sum.muts.iter().any(|(p, _)| p.root == IRoot::Caller)
        || sum.lends.iter().any(|p| p.root == IRoot::Caller)
}

/// True if an operation of the program can give a reference or a function
/// value back: only such a result names a place of a caller.
pub fn ops_give_refs(tys: &weft_ir::TyTable) -> bool {
    tys.effects().iter().flat_map(|e| &e.ops).any(|o| {
        crate::props::ir_props(tys, o.ret).holds_refs || crate::props::ir_has_fns(tys, o.ret)
    })
}

/// Notes the refusal [`KEPT_CALLER_MUTS`].
fn kept_refusal() {
    super::clause::note_pending(crate::factgen::Unsupported {
        group: crate::irbuild::scope::Group::C,
        reason: KEPT_CALLER_MUTS.to_string(),
    });
}

/// σ of `place`, where a `Param(i)` root has only the places of position `i`
/// of the run if `Sigma::by_arg` is known (stage ALIASRUN).
///
/// # Errors
///
/// The errors of σ.
fn own_places(cx: &mut Cx<'_>, s: &Sigma, place: &IPlace) -> Result<Vec<PlaceId>, AlphaError> {
    let out = places(cx, s, place, Base::Args)?;
    let (IRoot::Param(i), Some(by)) = (&place.root, s.by_arg.as_ref()) else {
        return Ok(out);
    };
    let Some(own) = by.get(*i as usize) else {
        return Ok(out);
    };
    let facts = &*cx.facts;
    Ok(out
        .into_iter()
        .filter(|&p| {
            own.iter().any(|&q| at_or_below(facts, p, q))
                || !by.iter().flatten().any(|&q| at_or_below(facts, p, q))
        })
        .collect())
}

/// True if a free of place `m` can end a reference into place `x`: one of
/// them is at or below the other, or a change of `m` makes `x` invalid.
pub(crate) fn may_free(facts: &weft_facts::FnFacts, m: PlaceId, x: PlaceId) -> bool {
    at_or_below(facts, x, m) || at_or_below(facts, m, x) || may_invalidate(facts, m, x)
}

/// True if a change at fact place `m` can make a reference to fact place
/// `x` invalid. These are the rules of W0301 (`invalidated_at` in
/// `spec/weft.dl`) for a change and a reference that is not the reference
/// of the change:
///
/// - `m` is a strict prefix of `x`, with an unstable step after the length
///   of `m` (rule 3);
/// - `x` is below a wildcard step whose base overlaps `m`;
/// - `m` is below a wildcard step whose base is a strict prefix of `x`.
///
/// The test of `same_one` is not done: two places inside one one-place
/// wildcard place count as places that can make each other invalid (a
/// conservative result).
pub(crate) fn may_invalidate(facts: &weft_facts::FnFacts, m: PlaceId, x: PlaceId) -> bool {
    let (Some(pm), Some(px)) = (facts.places.get(m.index()), facts.places.get(x.index())) else {
        return true;
    };
    if pm.root != px.root {
        return false;
    }
    let (sm, sx) = (&pm.steps, &px.steps);
    // The first `k` steps of `a` and `b` can name the same place.
    let alias_to = |a: &[weft_facts::Step], b: &[weft_facts::Step], k: usize| {
        k <= a.len()
            && k <= b.len()
            && a.iter()
                .zip(b.iter())
                .take(k)
                .all(|(p, q)| weft_verified::places::step_alias(p, q))
    };
    // Rule 3: a strict prefix and an unstable step below it.
    if sm.len() < sx.len()
        && alias_to(sm, sx, sm.len())
        && sx.iter().skip(sm.len()).any(|st| st.unstable)
    {
        return true;
    }
    // A wildcard step of `x` at index `k`: its base (the first `k` steps)
    // overlaps `m`.
    for (k, st) in sx.iter().enumerate() {
        if weft_facts::is_wild_step(st) && alias_to(sm, sx, k.min(sm.len())) {
            return true;
        }
    }
    // A wildcard step of `m` at index `k`: its base is a strict prefix of
    // `x`.
    for (k, st) in sm.iter().enumerate() {
        if weft_facts::is_wild_step(st) && k < sx.len() && alias_to(sm, sx, k) {
            return true;
        }
    }
    false
}

/// The type behind a reference type `t`.
fn pointee(tys: &TyTable, t: TyId) -> Option<TyId> {
    match tys.try_get(t) {
        Some(Ty::Ref(x)) => Some(*x),
        _ => None,
    }
}

/// True if the value behind the reference type `t` can hold a reference.
/// The value behind a slice reference is its elements (`Lower::pointee_refs`).
pub fn pointee_refs(tys: &TyTable, t: TyId) -> bool {
    match pointee(tys, t).and_then(|x| tys.try_get(x).cloned()) {
        Some(Ty::Slice(x)) => holds_refs(tys, x),
        Some(_) => pointee(tys, t).is_some_and(|x| holds_refs(tys, x)),
        None => false,
    }
}

/// True if a value of type `t` can hold a reference to a value that holds
/// references.
///
/// This is `&Vec<&u64>` ([`pointee_refs`]), and also a value such as
/// `Vec<&Vec<&u64>>` or `(&Vec<&u64>, u64)` (hole hunt round 35). The
/// interface has these places with the root `IRoot::Held`.
pub fn refs_behind(tys: &TyTable, t: TyId) -> bool {
    fn walk(tys: &TyTable, t: TyId, filled: bool, seen: &mut BTreeSet<(TyId, bool)>) -> bool {
        if !(holds_refs(tys, t) || filled && tys.mentions_param(t)) || !seen.insert((t, filled)) {
            return false;
        }
        match tys.try_get(t) {
            Some(Ty::Ref(x)) => match tys.try_get(*x) {
                Some(Ty::Slice(y)) => holds_refs(tys, *y) || (filled && tys.mentions_param(*y)),
                _ => holds_refs(tys, *x) || (filled && tys.mentions_param(*x)),
            },
            Some(Ty::Tuple(ts)) => ts.iter().any(|&x| walk(tys, x, filled, seen)),
            Some(Ty::Array(x, _) | Ty::Slice(x) | Ty::Iter(x)) => walk(tys, *x, filled, seen),
            Some(Ty::Adt(a, args)) => {
                if args.iter().any(|&x| walk(tys, x, filled, seen)) {
                    return true;
                }
                // The fields have no type arguments here: `inner` is true if a
                // type parameter there can be a type that holds a reference.
                let holds = |&x: &TyId| holds_refs(tys, x) || (filled && tys.mentions_param(x));
                let inner = args.iter().any(holds);
                match tys.adts().get(a.index()).map(|d| &d.kind) {
                    Some(AdtKind::Struct(fs)) => fs.iter().any(|f| walk(tys, f.ty, inner, seen)),
                    Some(AdtKind::Enum(vs)) => vs
                        .iter()
                        .flat_map(|v| &v.fields)
                        .any(|&f| walk(tys, f, inner, seen)),
                    Some(AdtKind::Extern { .. }) | None => false,
                }
            }
            _ => false,
        }
    }
    walk(tys, t, false, &mut BTreeSet::new())
}

/// The types of the parts of a value of type `t` that it holds inline: the
/// type itself, its fields, its tuple parts, its elements and its payloads.
/// A reference ends the walk.
pub(super) fn parts(tys: &mut TyTable, t: TyId, out: &mut BTreeSet<TyId>) {
    if !out.insert(t) || out.len() > 256 {
        return;
    }
    for x in inner_types(tys, t) {
        parts(tys, x, out);
    }
}

/// The types of the parts of a value of type `t` one level down ([`parts`]).
fn inner_types(tys: &mut TyTable, t: TyId) -> Vec<TyId> {
    match tys.try_get(t).cloned() {
        Some(Ty::Tuple(ts)) => ts,
        Some(Ty::Array(x, _) | Ty::Slice(x)) => vec![x],
        Some(Ty::Adt(a, args)) => {
            let kind = tys.adts().get(a.index()).map(|d| d.kind.clone());
            match kind {
                Some(AdtKind::Struct(fs)) => fs.iter().map(|f| subst(tys, f.ty, &args)).collect(),
                Some(AdtKind::Enum(vs)) => vs
                    .iter()
                    .flat_map(|v| v.fields.clone())
                    .map(|x| subst(tys, x, &args))
                    .collect(),
                Some(AdtKind::Extern { .. }) | None => args,
            }
        }
        _ => Vec::new(),
    }
}

/// True if a value of type `t` can hold two references at one time, at any
/// level: `(&T, &U)`, `Vec<&T>`, `Option<&&T>`. A type parameter counts as one
/// reference with `open`, else as none.
///
/// A body has one place for all references of such a parameter, and a caller
/// can give it two references into one value (`f((&v, &v[0]))`).
pub fn many_refs(tys: &mut TyTable, t: TyId, open: bool) -> bool {
    refs_held(tys, t, open) > 1
}

/// The parts of a type for [`many_refs`].
struct RefParts {
    /// The references of the value itself.
    own: usize,
    /// The value can hold more than one value of each part (a list).
    list: bool,
    /// The parts, one entry for each variant of an enum.
    of: Vec<Vec<TyId>>,
}

/// The parts of type `t` ([`RefParts`]).
fn ref_parts(tys: &mut TyTable, t: TyId, open: bool) -> RefParts {
    let parts = |own, list, of| RefParts { own, list, of };
    match tys.try_get(t).cloned() {
        Some(Ty::Ref(x)) => parts(1, false, vec![vec![x]]),
        Some(Ty::Tuple(ts)) => parts(0, false, vec![ts]),
        Some(Ty::Array(x, _) | Ty::Slice(x) | Ty::Iter(x)) => parts(0, true, vec![vec![x]]),
        Some(Ty::Param(_)) => parts(usize::from(open), false, Vec::new()),
        // The runs of a function value that gives references can give more
        // than one.
        Some(Ty::Fn(f)) => parts(0, true, vec![vec![f.ret]]),
        Some(Ty::Adt(a, args)) => {
            let decl = tys.adts().get(a.index()).map(|d| (d.kind.clone(), d.lang));
            match decl {
                Some((AdtKind::Struct(fs), _)) => {
                    let fs = fs.iter().map(|f| subst(tys, f.ty, &args)).collect();
                    parts(0, false, vec![fs])
                }
                // One variant at a time.
                Some((AdtKind::Enum(vs), _)) => {
                    let of = vs
                        .iter()
                        .map(|v| v.fields.iter().map(|&x| subst(tys, x, &args)).collect())
                        .collect();
                    parts(0, false, of)
                }
                Some((_, Some(weft_ir::ty::Lang::Vec))) => parts(0, true, vec![args]),
                _ => parts(0, false, vec![args]),
            }
        }
        _ => parts(0, false, Vec::new()),
    }
}

/// How many references a value of type `t` can hold: 0, 1, or 2 for more
/// ([`many_refs`]).
///
/// Each type has one count, so types that share parts take no more time (review
/// of PR 432). It is the least fixpoint: a type that has itself as a part
/// next to a reference holds more than one (`enum L { End, More(&u64, Rc<L>) }`,
/// hole hunt round 31).
fn refs_held(tys: &mut TyTable, t: TyId, open: bool) -> usize {
    // A declaration can have larger types of itself as parts (`enum E<T> { End,
    // L(E<(T, bool)>), R(E<(bool, T)>) }`): the walk ends after this many
    // types. The answer is then 2: the walk did not see each part.
    const TYPES: usize = 1024;
    let mut at: std::collections::BTreeMap<TyId, usize> =
        std::collections::BTreeMap::from([(t, 0)]);
    let mut all = vec![(t, ref_parts(tys, t, open))];
    let mut next = 0;
    while next < all.len() {
        if all.len() > TYPES {
            return 2;
        }
        let end = all.len();
        let new: Vec<TyId> = all
            .get(next..end)
            .unwrap_or_default()
            .iter()
            .flat_map(|(_, p)| p.of.iter().flatten().copied())
            .collect();
        next = end;
        for x in new {
            if let std::collections::btree_map::Entry::Vacant(e) = at.entry(x) {
                e.insert(0);
                all.push((x, ref_parts(tys, x, open)));
            }
        }
    }
    let mut changed = true;
    while changed {
        changed = false;
        for (x, p) in all.iter().rev() {
            let sum = |ts: &Vec<TyId>| -> usize { ts.iter().filter_map(|y| at.get(y)).sum() };
            let most = p.of.iter().map(sum).max().unwrap_or(0);
            let n = p.own + if p.list && most > 0 { 2 } else { most };
            let n = n.min(2);
            if at.get(x).is_some_and(|&have| have < n) {
                at.insert(*x, n);
                changed = true;
            }
        }
    }
    at.get(&t).copied().unwrap_or(0)
}

/// True if a value of type `t` can own a function value: a part of it that
/// is not behind a reference is a function, or has a type parameter.
pub fn owns_fns(tys: &mut TyTable, t: TyId) -> bool {
    let mut inline = BTreeSet::new();
    parts(tys, t, &mut inline);
    inline
        .iter()
        .any(|&x| matches!(tys.try_get(x), Some(Ty::Fn(_) | Ty::Param(_))))
}

/// How many levels of results of a value of type `t` can be function values:
/// 0 for a type with no function, 1 for `fn()`, 2 for `fn() -> fn()`.
///
/// A type that does not tell counts as `unsure`: a type parameter, a
/// capability, a continuation, or a type that has itself as a part. With 0
/// the answer is the smallest depth, with [`usize::MAX`] the largest one.
pub fn fn_depth(tys: &mut TyTable, t: TyId, unsure: usize) -> usize {
    fn_depth_in(tys, t, unsure, &mut OnWay::default())
}

/// The state of a walk over the parts of a type.
///
/// A type that the walk did before is not done again: types can share parts
/// (`enum E1 { A(E0), B(E0) }`). The walk of a part can end at a type on the way,
/// and the answer there is the worst one, so the answer of the part holds for
/// each way to it.
#[derive(Default)]
struct OnWay {
    /// The types on the way down.
    types: Vec<TyId>,
    /// The answers of the types that the walk did.
    done: std::collections::BTreeMap<TyId, usize>,
}

/// [`fn_depth`]; `above` has the types on the way down.
fn fn_depth_in(tys: &mut TyTable, t: TyId, unsure: usize, above: &mut OnWay) -> usize {
    if let Some(&n) = above.done.get(&t) {
        return n;
    }
    if above.types.contains(&t) || above.types.len() > 64 {
        return unsure;
    }
    let (level, inner) = match tys.try_get(t).cloned() {
        Some(Ty::Unit | Ty::Bool | Ty::Never | Ty::Int(_)) => return 0,
        Some(Ty::Fn(f)) => (1, vec![f.ret]),
        Some(Ty::Ref(x) | Ty::Iter(x)) => (0, vec![x]),
        Some(Ty::Tuple(_) | Ty::Array(..) | Ty::Slice(_) | Ty::Adt(..)) => (0, inner_types(tys, t)),
        _ => return unsure,
    };
    above.types.push(t);
    let deepest = inner
        .into_iter()
        .map(|x| fn_depth_in(tys, x, unsure, above))
        .max()
        .unwrap_or(0);
    above.types.pop();
    let n = deepest.saturating_add(level);
    above.done.insert(t, n);
    n
}

/// True if a value of type `t` can hold more than one function value at the
/// same time (a tuple of two closures, a `Vec` of closures), also behind a
/// reference. A type parameter can stand for such a type.
pub fn several_fns(tys: &mut TyTable, t: TyId) -> bool {
    fn_slots(tys, t, &mut OnWay::default()) > 1
}

/// The most function values that a value of type `t` can hold at the same
/// time: 0, 1, or 2 for more than one. `above` has the types on the way
/// down: a recursive type can hold more than one.
fn fn_slots(tys: &mut TyTable, t: TyId, above: &mut OnWay) -> usize {
    if let Some(&n) = above.done.get(&t) {
        return n;
    }
    if above.types.contains(&t) || above.types.len() > 64 {
        return 2;
    }
    if !crate::props::ir_has_fns(tys, t) {
        // `ir_has_fns` does not look behind a reference.
        return match tys.try_get(t) {
            Some(&Ty::Ref(x)) => fn_slots(tys, x, above),
            _ => 0,
        };
    }
    above.types.push(t);
    let sum = |tys: &mut TyTable, ts: Vec<TyId>, above: &mut OnWay| {
        ts.into_iter()
            .map(|x| fn_slots(tys, x, above))
            .sum::<usize>()
    };
    let n = match tys.try_get(t).cloned() {
        Some(Ty::Fn(_)) => 1,
        Some(Ty::Ref(x)) => fn_slots(tys, x, above),
        Some(Ty::Tuple(ts)) => sum(tys, ts, above),
        Some(Ty::Adt(a, args)) => {
            let def = tys.adts().get(a.index()).map(|d| {
                (
                    d.kind.clone(),
                    matches!(d.name.as_str(), "Box" | "Rc" | "Weak"),
                )
            });
            match def {
                Some((AdtKind::Struct(fs), _)) => {
                    let ts = fs.iter().map(|f| subst(tys, f.ty, &args)).collect();
                    sum(tys, ts, above)
                }
                Some((AdtKind::Enum(vs), _)) => vs
                    .iter()
                    .map(|v| {
                        let ts = v.fields.iter().map(|&x| subst(tys, x, &args)).collect();
                        sum(tys, ts, above)
                    })
                    .max()
                    .unwrap_or(0),
                Some((AdtKind::Extern { .. }, true)) => sum(tys, args, above),
                Some((AdtKind::Extern { .. }, false)) | None => 2,
            }
        }
        _ => 2,
    };
    above.types.pop();
    above.done.insert(t, n.min(2));
    n.min(2)
}

/// True if each value of type `t` holds a function value that it owns: a
/// function type, or a tuple or struct with a field of such a type. An
/// `Option<fn()>` or a `Vec` can hold none.
pub fn has_fn(tys: &mut TyTable, t: TyId) -> bool {
    let mut work = vec![t];
    let mut seen = BTreeSet::new();
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        match tys.try_get(t).cloned() {
            Some(Ty::Fn(_)) => return true,
            Some(Ty::Tuple(ts)) => work.extend(ts),
            Some(Ty::Adt(a, args)) => {
                let fs = tys.adts().get(a.index()).and_then(|d| match &d.kind {
                    AdtKind::Struct(fs) => Some(fs.clone()),
                    _ => None,
                });
                for f in fs.into_iter().flatten() {
                    work.push(subst(tys, f.ty, &args));
                }
            }
            _ => {}
        }
    }
    false
}

/// The paths of the parts of a value of type `t` that are always there and
/// that have a function type: `t` itself, or a field of a tuple or struct on
/// each step.
pub fn fn_paths(tys: &mut TyTable, t: TyId) -> Vec<Vec<super::PathStep>> {
    fn_leaves(tys, t)
        .into_iter()
        .filter_map(|(p, one)| one.then_some(p))
        .collect()
}

/// The parts of a value of type `t` that can own function values, with their
/// paths ([`fn_paths`]), and true for a part that is one function value.
///
/// A part of another type (an `Option`, a `Vec`, a type parameter) can own
/// none or several. Past `FN_PATHS` parts, each tuple and struct is such a
/// part too.
pub fn fn_leaves(tys: &mut TyTable, t: TyId) -> Vec<(Vec<super::PathStep>, bool)> {
    let mut out = Vec::new();
    let mut work = vec![(Vec::new(), t)];
    let mut steps = 0;
    while let Some((path, t)) = work.pop() {
        steps += 1;
        let fields = match tys.try_get(t).cloned() {
            Some(Ty::Fn(_)) => {
                out.push((path, true));
                continue;
            }
            Some(Ty::Tuple(ts)) if steps <= FN_PATHS => Some(ts),
            Some(Ty::Adt(a, args)) if steps <= FN_PATHS => tys
                .adts()
                .get(a.index())
                .and_then(|d| match &d.kind {
                    AdtKind::Struct(fs) => Some(fs.clone()),
                    _ => None,
                })
                .map(|fs| fs.iter().map(|f| subst(tys, f.ty, &args)).collect()),
            _ => None,
        };
        let Some(fields) = fields else {
            if owns_fns(tys, t) {
                out.push((path, false));
            }
            continue;
        };
        for (k, x) in (0..).zip(fields) {
            let mut p = path.clone();
            p.push(super::PathStep::Field(k));
            work.push((p, x));
        }
    }
    out
}

/// The most parts that [`fn_leaves`] looks into.
const FN_PATHS: usize = 64;

/// True if a value of type `holder` can hold a reference that is behind the
/// references of a value of type `from`.
fn can_hold_behind(tys: &mut TyTable, holder: TyId, from: TyId) -> bool {
    let mut inline = BTreeSet::new();
    parts(tys, from, &mut inline);
    inline.into_iter().any(|t| {
        tys.mentions_param(t)
            || pointee(tys, t)
                .is_some_and(|b| can_hold_value(tys, holder, b) || can_hold_below(tys, holder, b))
    })
}

/// True if a value of type `holder` can hold a reference to a strict part
/// of a value that a value of type `from` points into.
fn can_hold_below(tys: &mut TyTable, holder: TyId, from: TyId) -> bool {
    let (Some(hs), Some(fs)) = (targets(tys, holder), targets(tys, from)) else {
        return true;
    };
    let mut below = BTreeSet::new();
    for f in fs {
        for x in inner_types(tys, f) {
            parts(tys, x, &mut below);
        }
    }
    below
        .iter()
        .any(|&b| hs.contains(&b) || tys.mentions_param(b))
}

/// The types that the references in a value of type `t` can point to. A
/// type parameter can be any type: it gives `None`.
fn targets(tys: &mut TyTable, t: TyId) -> Option<BTreeSet<TyId>> {
    let mut seen = BTreeSet::new();
    parts(tys, t, &mut seen);
    let mut out = BTreeSet::new();
    let mut work: Vec<TyId> = seen.into_iter().collect();
    let mut done = BTreeSet::new();
    while let Some(x) = work.pop() {
        if !done.insert(x) || done.len() > 256 {
            continue;
        }
        match tys.try_get(x).cloned() {
            Some(Ty::Param(_)) => return None,
            Some(Ty::Ref(y)) => {
                out.insert(y);
                let mut more = BTreeSet::new();
                parts(tys, y, &mut more);
                work.extend(more);
            }
            _ => {}
        }
    }
    Some(out)
}

/// True if a value of type `holder` can hold a reference into a value of
/// type `pointee`: to the value or to a part of it (R3RT6).
fn can_hold_into(tys: &mut TyTable, holder: TyId, pointee: TyId) -> bool {
    let Some(ts) = targets(tys, holder) else {
        return true;
    };
    let mut ps = BTreeSet::new();
    parts(tys, pointee, &mut ps);
    ts.iter().any(|t| ps.contains(t)) || ps.iter().any(|&p| tys.mentions_param(p))
}

/// True if a value of type `holder` can hold the references of a value of
/// type `value`: they can point to one type (R3RT6).
fn can_hold_value(tys: &mut TyTable, holder: TyId, value: TyId) -> bool {
    match (targets(tys, holder), targets(tys, value)) {
        (Some(h), Some(v)) => h.iter().any(|t| v.contains(t)),
        _ => true,
    }
}

/// σ of a `Call` of `decl` with the type arguments `targs` and the
/// arguments `args`, in state `st` of body `body`. `inst` is the id of the
/// run node.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::BadPlace`] for an argument with no
/// parameter.
#[allow(clippy::too_many_arguments)]
pub fn sigma(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    decl: &FnDecl,
    targs: &[TyId],
    args: &[Operand],
    inst: u32,
) -> Result<Sigma, AlphaError> {
    let mut params = Vec::with_capacity(args.len());
    for i in 0..args.len() {
        let declared = *decl
            .params
            .get(i)
            .ok_or_else(|| AlphaError::BadPlace(format!("an argument {i} with no parameter")))?;
        params.push((declared, subst(cx.tys, declared, targs)));
    }
    sigma_of(cx, body, st, &params, args, inst, false)
}

/// σ of a run node with the arguments `args`: `params` has the declared
/// type of each parameter and its type with the type arguments of the call.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::BadPlace`] for an argument with no
/// parameter.
pub fn sigma_with(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    params: &[(TyId, TyId)],
    args: &[Operand],
    inst: u32,
) -> Result<Sigma, AlphaError> {
    sigma_of(cx, body, st, params, args, inst, false)
}

/// The places that the references at the places `start` point into, and
/// the places that the references there point into, to the end of each
/// chain (stage HELD-NESTED).
///
/// In a callee, the references behind a parameter all point into its one
/// `Held` root, at each depth (`transfer::held_at` of a `Param` or `Held`
/// place). So σ of `Held(i)` must be each place that a chain of references
/// from the argument reaches: a callee that changes `s[0][0]` through
/// `s: &Vec<&Vec<&Vec<u64>>>` changes a place two steps behind the
/// argument.
///
/// The first step goes from each place of `start`, but not from a place behind
/// a parameter whose type says that no reference is there
/// ([`data_behind`], ADR 0029 stage F4). A later step goes from a
/// place only if [`walk_on`] is true for it and for the place before it.
/// Thus the walk does not go on from the places that a value with a
/// function value gives: these can be the references of the environment of
/// a closure, which the callee cannot reach as data (only the closure
/// itself when it runs, and its own summary applies then). They are in the
/// result, as the first step of [`sigma_of`] had them before.
///
/// The walk stops when no new place comes (the places are finite), or after
/// [`HELD_STEPS`] steps (then it adds the wildcard of each place that it
/// has: a reference at a deeper step can point anywhere below them).
pub(crate) fn held_closure(cx: &mut Cx<'_>, st: &State, start: &[PlaceId]) -> Vec<PlaceId> {
    let mut seen: std::collections::BTreeSet<PlaceId> = std::collections::BTreeSet::new();
    let mut work: Vec<(PlaceId, bool)> = Vec::new();
    for &q in start {
        work.push((q, !data_behind(cx, q)));
    }
    let mut steps = 0usize;
    while let Some((q, go)) = work.pop() {
        if !go {
            continue;
        }
        if steps >= HELD_STEPS {
            break;
        }
        steps += 1;
        let Ok(h) = transfer::held_at(cx.p, st, cx.facts, cx.roots, q, None) else {
            continue;
        };
        let on = walk_on(cx, st, q);
        for x in h {
            if seen.insert(x) {
                let next = on && walk_on(cx, st, x);
                work.push((x, next));
            }
        }
    }
    if steps >= HELD_STEPS {
        let all: Vec<PlaceId> = seen.iter().copied().collect();
        for q in all {
            seen.insert(cx.facts.wildcard(q));
        }
    }
    seen.into_iter().collect()
}

/// True if [`held_closure`] goes on from place `q` in state `st`:
///
/// - a place of a local whose value holds no function value (the
///   references of the environment of a closure are no data that a callee
///   can reach);
/// - a place behind a parameter (`Param`, `Held`) whose type is a reference
///   to a value that can hold references: else nothing behind it points
///   anywhere, and the `Held` root of the parameter would add each place
///   behind it (`*world..` for `world: &World` with no reference field);
/// - a place of another root.
fn walk_on(cx: &Cx<'_>, st: &State, q: PlaceId) -> bool {
    use crate::factgen::alpha::Role;
    let Some(root) = cx.facts.places.get(q.index()).map(|i| i.root) else {
        return false;
    };
    match cx.roots.role(root) {
        Some(Role::Local(_)) => match cx.roots.path_of(cx.facts, q) {
            Some((k, path)) => st.value(k, &path).flat().fns.is_empty(),
            None => false,
        },
        _ => !no_refs_behind(cx, q),
    }
}

/// True if place `q` is behind a parameter (`Param`, `Held`) whose type is
/// a reference to a value that holds no reference (not a by-value
/// parameter: its `Param` root is the pointees of its references): then no reference at
/// `q` points anywhere. `transfer::held_at` of such a place gives the
/// wildcard of the `Held` root of the parameter, which is too much: a
/// change there is no change that the signature of `world: &World` (no
/// reference field) can permit.
fn no_refs_behind(cx: &Cx<'_>, q: PlaceId) -> bool {
    param_ty(cx, q).is_some_and(|t| is_ref(cx.tys, t) && !pointee_refs(cx.tys, t))
}

/// True if place `q` is behind a parameter (`Param`, `Held`) of a type of
/// [`plain_data`].
fn data_behind(cx: &Cx<'_>, q: PlaceId) -> bool {
    param_ty(cx, q).is_some_and(|t| plain_data(cx.tys, t))
}

/// True if `t` is a reference to a value with no reference, no function
/// value and no type parameter in it: no caller can put a reference there.
pub(super) fn plain_data(tys: &TyTable, t: TyId) -> bool {
    is_ref(tys, t)
        && !pointee_refs(tys, t)
        && !tys.mentions_param(t)
        && !crate::props::ir_has_fns(tys, t)
}

/// The type of the parameter that place `q` is behind (`Param`, `Held`).
fn param_ty(cx: &Cx<'_>, q: PlaceId) -> Option<TyId> {
    use crate::factgen::alpha::Role;
    let root = cx.facts.places.get(q.index()).map(|i| i.root)?;
    match cx.roots.role(root) {
        Some(Role::Param(b, i) | Role::Held(b, i)) => {
            let body = cx.p.bodies.get(b.index())?;
            Some(body.local(*body.params.get(i as usize)?)?.ty)
        }
        _ => None,
    }
}

/// The most places that [`held_closure`] visits.
const HELD_STEPS: usize = 4096;

/// Adds to `out` the places that two references in the value `v` of type `ty`
/// can point into: a place of two parts, and each place of a part that can
/// hold two references and that has no parts of its own. An unknown type
/// (`None`) counts as such a part.
fn shared_places(tys: &mut TyTable, v: &Tree, ty: Option<TyId>, out: &mut BTreeSet<PlaceId>) {
    if v.kids.is_empty() {
        if ty.is_none_or(|t| many_refs(tys, t, true)) {
            out.extend(&v.top.refs);
        }
        return;
    }
    let mut seen: BTreeSet<PlaceId> = v.top.refs.iter().copied().collect();
    for (step, kid) in &v.kids {
        let part = match (ty.and_then(|t| tys.try_get(t)), step) {
            (Some(Ty::Tuple(ts)), PathStep::Field(i)) => ts.get(*i as usize).copied(),
            _ => None,
        };
        shared_places(tys, kid, part, out);
        for q in kid.flat().refs {
            if !seen.insert(q) {
                out.insert(q);
            }
        }
    }
}

/// σ of a run that a callee does with arguments that the run node does not know.
///
/// The run is a part `runs` of the callee: each parameter of the types `params` gets the places `places`, and the places that the
/// references there point into.
pub fn opaque_sigma(
    cx: &mut Cx<'_>,
    st: &State,
    params: &[(TyId, TyId)],
    places: &[PlaceId],
    inst: u32,
) -> Sigma {
    let helds = held_closure(cx, st, places);
    let mut s = Sigma {
        inst,
        ..Sigma::default()
    };
    for &(_, t) in params {
        s.tys.push(t);
        s.args.push(places.to_vec());
        s.values.push(places.to_vec());
        s.deps.push(Vec::new());
        s.helds.push(helds.clone());
        s.uniq.push(false);
    }
    s
}

/// σ of a run node with the arguments `args`: `params` has the declared
/// type of each parameter and its type with the type arguments of the call.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::BadPlace`] for an argument with no
/// parameter.
fn sigma_of(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    params: &[(TyId, TyId)],
    args: &[Operand],
    inst: u32,
    closure: bool,
) -> Result<Sigma, AlphaError> {
    let mut s = Sigma {
        inst,
        ..Sigma::default()
    };
    for (i, op) in args.iter().enumerate() {
        let &(declared, ty) = params
            .get(i)
            .ok_or_else(|| AlphaError::BadPlace(format!("an argument {i} with no parameter")))?;
        let tree = transfer::operand(cx, body, st, op)?;
        let mut twice = BTreeSet::new();
        shared_places(cx.tys, &tree, Some(ty), &mut twice);
        s.twice.push(twice);
        let v = tree.flat();
        let (named, deps): (Vec<PlaceId>, Vec<PlaceId>) = v
            .refs
            .iter()
            .copied()
            .partition(|&r| !cx.roots.is_handle(r));
        // The summary of a closure names the references of a parameter of a
        // generic type with its `Param` root (`decls::arg_params`). An
        // argument with no reference in its type, such as a function value,
        // gives no place, as for an item: the body does not change its
        // environment.
        let generic = closure
            && !matches!(cx.tys.try_get(declared), Some(Ty::Fn(_)))
            && cx.tys.mentions_param(declared)
            && may_hold_refs(cx, body, op);
        let placed = is_ref(cx.tys, ty) || byval_refs(cx.tys, declared) || generic;
        let mut helds = Vec::new();
        let behind = refs_behind(cx.tys, ty);
        // A place of a type parameter can hold a result of a function value of
        // the interface (`let w = [f()]; w.pop()` with `f: fn() -> T`, hole
        // hunt round 86): only that is of interest.
        let results = !behind && cx.tys.mentions_param(ty);
        if placed && (behind || results) {
            // A handle place on the way gives what the `rc` object holds,
            // as far as its handle knows it (`transfer::handles_held`).
            let all: Vec<PlaceId> = v.refs.iter().copied().collect();
            for &q in &all {
                helds.extend(transfer::held_at(cx.p, st, cx.facts, cx.roots, q, None)?);
            }
            helds.extend(held_closure(cx, st, &all));
            if results {
                helds.retain(|&q| transfer::can_be_result(cx, q));
            }
            helds.sort();
            helds.dedup();
        }
        s.tys.push(ty);
        if !closure {
            s.declared.push(declared);
        }
        s.args.push(if placed { named.clone() } else { Vec::new() });
        s.values.push(named);
        s.deps.push(deps);
        s.helds.push(helds);
        s.uniq.push(v.uniq);
    }
    Ok(s)
}

/// The places that an item with σ `s` can give to a run of its parameter
/// `run` through a type parameter.
///
/// `fn call<A, B>(f: fn(A) -> B, a: A) -> B { f(a) }` gives the value of `a`
/// to `f`. The summary of `call` names no place for it, because `A` has no
/// reference there. At the call, `A` can be a reference, and `f` can keep it.
/// So each other argument whose declared type names a type parameter that a
/// function in the type of `f` takes gives its references. An argument that
/// is a reference also gives the references behind it (`f(v.pop())`).
pub fn generic_given(tys: &TyTable, s: &Sigma, run: u32) -> Vec<PlaceId> {
    let mut out = Vec::new();
    let Some(&fn_ty) = s.declared.get(run as usize) else {
        return out;
    };
    let mut takes = BTreeSet::new();
    type_params(tys, fn_ty, false, &mut takes);
    if takes.is_empty() {
        return out;
    }
    for (i, &d) in s.declared.iter().enumerate() {
        let mut names = BTreeSet::new();
        type_params(tys, d, true, &mut names);
        if i == run as usize || names.is_disjoint(&takes) {
            continue;
        }
        let parts = [&s.values, &s.helds];
        let parts = parts.into_iter().take(if is_ref(tys, d) { 2 } else { 1 });
        out.extend(parts.filter_map(|p| p.get(i)).flatten().copied());
    }
    out
}

/// Adds the type parameters that type `t` names to `out`. If `all` is false,
/// only those in the parameters of the function types of `t`.
pub(super) fn type_params(tys: &TyTable, t: TyId, all: bool, out: &mut BTreeSet<u32>) {
    let Some(ty) = tys.try_get(t) else {
        return;
    };
    match ty {
        Ty::Param(i) => {
            if all {
                out.insert(*i);
            }
        }
        Ty::Tuple(ts) | Ty::Adt(_, ts) => {
            for &x in ts {
                // The type does not say how a type uses its arguments.
                type_params(tys, x, all || matches!(ty, Ty::Adt(..)), out);
            }
        }
        Ty::Array(x, _) | Ty::Slice(x) | Ty::Ref(x) | Ty::Iter(x) => {
            type_params(tys, *x, all, out);
        }
        Ty::Cont(a, b) => {
            type_params(tys, *a, all, out);
            type_params(tys, *b, all, out);
        }
        Ty::Fn(f) => {
            for &x in &f.params {
                type_params(tys, x, true, out);
            }
            type_params(tys, f.ret, all, out);
        }
        Ty::Unit | Ty::Bool | Ty::Never | Ty::Int(_) | Ty::Scope | Ty::Cap(_) => {}
    }
}

/// True if the type of operand `op` of body `body` holds a reference, or
/// names a type parameter that can be one.
fn may_hold_refs(cx: &mut Cx<'_>, body: BodyId, op: &Operand) -> bool {
    let (Operand::Copy(q) | Operand::Move(q)) = op else {
        return false;
    };
    crate::factgen::alpha::place_ty(cx.p, cx.tys, body, q).is_none_or(|t| {
        let props = crate::props::ir_props(cx.tys, t);
        !matches!(cx.tys.try_get(t), Some(Ty::Fn(_))) && (props.holds_refs || props.generic)
    })
}

/// σ of a `Call` of closure `c` in state `st` of body `body`: `callee` is
/// the operand of the closure value and `args` the arguments (`docs/ir.md`
/// 6.7, "The kinds of run node").
///
/// The parameters of the closure map to the arguments, as for an item.
/// `Capture(k)` of a `Kept` or a `ByRef` capture maps to the places of its
/// variable at the run node (the source of the capture, in its maker), and
/// `CaptureHeld(k)` to what the references in the value of the variable
/// point into now (RR7, V103). `Capture(k)` of a `ByMove` capture maps to
/// the place of the closure value, and `CaptureHeld(k)` to the references of
/// the closure value, without those that only a `ByRef` capture gives
/// ([`super::AbsVal::cells`]).
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a capture of a capability
/// or a continuation (stage F14).
pub fn closure_sigma(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    c: weft_ir::ClosureId,
    (callee, callee_body): (&Operand, BodyId),
    given: transfer::Given<'_>,
    inst: u32,
) -> Result<Sigma, AlphaError> {
    let p = cx.p;
    let decl = p
        .closures
        .get(c.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no closure c{}", c.0)))?;
    if !super::clause::runs_with_maker(p, decl.maker, body) {
        // A closure that a clause gives to the handled body, or to the site
        // (stage R0g): the states there have no values of the locals of the
        // clause, so the value of the closure holds its environment, as for
        // a closure that a callee made.
        return made_sigma(
            cx,
            body,
            st,
            c,
            (callee, callee_body),
            given,
            (inst, VarState::Clause, Holds::default()),
        );
    }
    let cb = p
        .bodies
        .get(decl.body.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no body b{}", decl.body.0)))?;
    let params: Vec<(TyId, TyId)> = cb
        .params
        .iter()
        .skip(1)
        .filter_map(|l| cb.locals.get(l.index()).map(|d| (d.ty, d.ty)))
        .collect();
    let mut s = match given {
        transfer::Given::Args(args) => {
            let n = args.len().min(params.len());
            sigma_of(
                cx,
                body,
                st,
                params.get(..n).unwrap_or(&[]),
                args,
                inst,
                true,
            )?
        }
        transfer::Given::Opaque(places, _) => opaque_sigma(cx, st, &params, places, inst),
    };
    let held = |cx: &mut Cx<'_>, ps: &[PlaceId]| -> Result<Vec<PlaceId>, AlphaError> {
        let mut out = Vec::new();
        for &q in ps {
            if no_refs_behind(cx, q) {
                continue;
            }
            out.extend(transfer::held_at(cx.p, st, cx.facts, cx.roots, q, None)?);
        }
        // Each step behind them (hole hunt round 30: `s[0][0].clear()` with
        // `s: &Vec<&Vec<&Vec<u64>>>`).
        out.extend(held_closure(cx, st, ps));
        out.sort();
        out.dedup();
        Ok(out)
    };
    for cap in &decl.captures {
        match cap.mode {
            weft_ir::CaptureMode::Kept | weft_ir::CaptureMode::ByRef => {
                let of = cx.hx.waiting.of_maker(cx.p, decl.maker, st);
                let a = transfer::alpha(cx, decl.maker, &of, &cap.source)?;
                let v = transfer::place_value(cx, decl.maker, &of, &cap.source)?.flat();
                let refs: Vec<PlaceId> = v.refs.into_iter().collect();
                s.cap_deeps.push(held(cx, &refs)?);
                s.captures.push(a.places);
                s.cap_helds.push(refs);
            }
            weft_ir::CaptureMode::ByMove => {
                let (places, refs) = match callee {
                    Operand::Copy(q) | Operand::Move(q) => {
                        let a = transfer::alpha(cx, callee_body, st, q)?;
                        let v = transfer::operand(cx, callee_body, st, callee)?.flat();
                        (a.places, v.refs.difference(&v.cells).copied().collect())
                    }
                    Operand::Const(_) => (Vec::new(), Vec::new()),
                };
                s.cap_deeps.push(held(cx, &refs)?);
                s.captures.push(places);
                s.cap_helds.push(refs);
            }
            // A captured capability (plan stage F16): its value is the root
            // of the capability, which names the handler; the node that runs
            // the closure runs the clause of the handler.
            weft_ir::CaptureMode::Cap => {
                let v = transfer::place_value(cx, decl.maker, st, &cap.source)?.flat();
                s.captures.push(v.caps.into_iter().collect());
                s.cap_helds.push(Vec::new());
                s.cap_deeps.push(Vec::new());
            }
            // A captured continuation (stage R0g): no place. The facts do
            // not model its `resume`, so the program is in scope only if
            // the `ir` pipeline rejects it.
            weft_ir::CaptureMode::Kont => {
                super::clause::note_kont(super::clause::KontSrc::Run(c));
                s.captures.push(Vec::new());
                s.cap_helds.push(Vec::new());
                s.cap_deeps.push(Vec::new());
            }
        }
    }
    Ok(s)
}

/// σ of the captures of closure `c` at a node of its maker `body` that makes
/// it: `Capture(k)` is the place of the variable, and `CaptureHeld(k)` the
/// places that its value points into.
///
/// # Errors
///
/// The errors of α.
pub fn capture_sigma(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    c: weft_ir::ClosureId,
) -> Result<Sigma, AlphaError> {
    let p = cx.p;
    let decl = p
        .closures
        .get(c.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no closure c{}", c.0)))?;
    let mut s = Sigma::default();
    for cap in &decl.captures {
        if matches!(
            cap.mode,
            weft_ir::CaptureMode::Kont | weft_ir::CaptureMode::Cap
        ) {
            s.captures.push(Vec::new());
            s.cap_helds.push(Vec::new());
            s.cap_deeps.push(Vec::new());
            continue;
        }
        let a = transfer::alpha(cx, body, st, &cap.source)?;
        let v = transfer::place_value(cx, body, st, &cap.source)?.flat();
        let refs: Vec<PlaceId> = v.refs.into_iter().collect();
        s.cap_deeps.push(held_closure(cx, st, &refs));
        s.captures.push(a.places);
        s.cap_helds.push(refs);
    }
    Ok(s)
}

/// σ of a `Call` of closure `c` that a callee made and gave back (`FnVal::Made`).
///
/// The parameters map to the arguments, and each capture to the place of the closure
/// value and to its references (stage F12). The maker frame is gone: the value holds the environment, as a `ByMove` capture of a
/// closure of the component.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a capture of a capability
/// or a continuation (stage F14).
pub fn made_sigma(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    c: weft_ir::ClosureId,
    (callee, callee_body): (&Operand, BodyId),
    given: transfer::Given<'_>,
    (inst, state, given_back): (u32, VarState, Holds<'_>),
) -> Result<Sigma, AlphaError> {
    let p = cx.p;
    let decl = p
        .closures
        .get(c.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no closure c{}", c.0)))?;
    let cb = p
        .bodies
        .get(decl.body.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no body b{}", decl.body.0)))?;
    let params: Vec<(TyId, TyId)> = cb
        .params
        .iter()
        .skip(1)
        .filter_map(|l| cb.locals.get(l.index()).map(|d| (d.ty, d.ty)))
        .collect();
    let mut s = match given {
        transfer::Given::Args(args) => {
            let n = args.len().min(params.len());
            sigma_of(
                cx,
                body,
                st,
                params.get(..n).unwrap_or(&[]),
                args,
                inst,
                true,
            )?
        }
        transfer::Given::Opaque(places, _) => opaque_sigma(cx, st, &params, places, inst),
    };
    let (places, refs): (Vec<PlaceId>, Vec<PlaceId>) = match callee {
        Operand::Copy(q) | Operand::Move(q) => {
            // A value that a run of the callee gives back (`with_results`:
            // the run of a maker `mk` makes the closure) is not in the
            // place of the callee: only its references are the environment.
            let holds = transfer::has_made(&transfer::reach_fns(cx, callee_body, st, callee)?, c);
            let a = if holds {
                transfer::alpha(cx, callee_body, st, q)?
            } else {
                crate::factgen::alpha::Alpha::default()
            };
            // The places of the environment: the references of the value,
            // or of a value behind a reference argument (a run of `fs[i]` in
            // a callee that gets `&fs`). The places that the reference
            // itself points into (`fs`) are no environment (the summary
            // oracle found `fs.entities` in the review of stage F13, `so04`).
            let mut refs: Vec<PlaceId> = transfer::reach_refs(cx, callee_body, st, callee)?
                .into_iter()
                .collect();
            // What an earlier run of the callee gave back (hole hunt round
            // 30: `fn g(m, s) { let q = m(s); q() }`).
            refs.extend(given_back.refs);
            refs.sort();
            refs.dedup();
            (a.places, refs)
        }
        // A closure that a clause gives back to the callee has no operand at
        // the call: its value points into the places of the record (stage
        // R0h, D3 form F).
        Operand::Const(_) => (
            Vec::new(),
            cx.hx.given_refs.get(&inst).cloned().unwrap_or_default(),
        ),
    };
    // The cell of a variable that the closure captures `ByRef` stands for
    // the current value of the variable (hole N1 of the second review of the
    // ABC preview: a closure that a maker in a closure or a callee made).
    let (cells, cell_refs) = transfer::cell_values(cx, st, &refs)?;
    let mut helds = refs.clone();
    helds.extend(cell_refs);
    helds.sort();
    helds.dedup();
    let mut deep = Vec::new();
    for &q in &helds {
        deep.extend(transfer::held_at(cx.p, st, cx.facts, cx.roots, q, None)?);
    }
    deep.extend(held_closure(cx, st, &helds));
    deep.extend(given_back.deep);
    deep.sort();
    deep.dedup();
    for (k, cap) in decl.captures.iter().enumerate() {
        if cap.mode == weft_ir::CaptureMode::Kont {
            super::clause::note_kont(super::clause::KontSrc::Run(c));
            s.captures.push(Vec::new());
            s.cap_helds.push(Vec::new());
            s.cap_deeps.push(Vec::new());
            continue;
        }
        // A captured capability (stage R0g): the capability of the local
        // handler that the capture names (through the makers), if its
        // handled body runs at the node; else none, and the run is a run
        // outside the handler (`transfer::check_cap_apps`, W0313).
        if cap.mode == weft_ir::CaptureMode::Cap {
            s.captures.push(live_cap(cx, st, c, k));
            s.cap_helds.push(Vec::new());
            s.cap_deeps.push(Vec::new());
            continue;
        }
        // A `Kept` or `ByRef` capture whose variable is a variable of this
        // body (through the `Kept` and `ByRef` captures of the makers) is
        // that variable, as for a closure of the component: the closure
        // changes it and reads it, and no other capture (hole H7 and false
        // positive FP4 of the third review of the ABC preview). A scope
        // body, a handled body and a clause run in the frame of their site:
        // a variable of the site is a variable there too (hole B1 of the
        // review of stage R0g: a run in a scope body, or as a task).
        if let Some((sb, src)) = shared_source(cx, c, k, body) {
            let of = cx.hx.waiting.of_maker(cx.p, sb, st);
            let a = transfer::alpha(cx, sb, &of, &src)?;
            let v = transfer::place_value(cx, sb, &of, &src)?.flat();
            let refs: Vec<PlaceId> = v.refs.into_iter().collect();
            let mut deeps = Vec::new();
            for &q in &refs {
                if no_refs_behind(cx, q) {
                    continue;
                }
                deeps.extend(transfer::held_at(cx.p, st, cx.facts, cx.roots, q, None)?);
            }
            deeps.extend(held_closure(cx, st, &refs));
            deeps.sort();
            deeps.dedup();
            s.cap_deeps.push(deeps);
            s.captures.push(a.places);
            s.cap_helds.push(refs);
            continue;
        }
        // A `ByRef` capture points into the place of its variable, and a
        // `Kept` capture names the variable: the closure value holds that
        // place as a reference (`transfer::closure_value`), so the capture
        // is also each place that the value points into (hole H2 of the
        // review of the ABC preview: a closure that a closure gives back).
        // A closure that another function made keeps the cell of the
        // variable with it (the frame of the maker is gone): a new value of
        // the variable is a change of the closure value, not of what the
        // variable points into (false positive FP-K4 of the review of stage
        // F13: `r = &b.entities[0]` in a returned closure is no change of
        // `b`).
        let mut at = places.clone();
        if matches!(
            cap.mode,
            weft_ir::CaptureMode::ByRef | weft_ir::CaptureMode::Kept
        ) && !other_maker(p, decl.maker, body)
        {
            at.extend(refs.iter().copied());
            at.extend(cells.iter().copied());
        }
        // The variable can have a reference that an earlier run of the closure
        // put there (`c(&v[0]); let y = c(&w[0])`, where `c` gives back the
        // value that it had): the value of the closure does not have it.
        let vars = var_state(cx, (body, st), (c, k), state)?;
        let mut now = helds.clone();
        let mut behind = deep.clone();
        for &q in &vars {
            for x in transfer::stored_at(cx.facts, st, q) {
                if !now.contains(&x) {
                    now.push(x);
                    behind.extend(transfer::held_at(cx.p, st, cx.facts, cx.roots, x, None)?);
                    behind.extend(held_closure(cx, st, &[x]));
                }
            }
        }
        now.sort();
        behind.sort();
        behind.dedup();
        at.extend(vars);
        at.sort();
        at.dedup();
        s.captures.push(at);
        s.cap_helds.push(now);
        s.cap_deeps.push(behind);
    }
    Ok(s)
}

/// What a closure holds from the run that gave it to a callee (`let q = m(s);
/// q()`, hole hunt round 30).
#[derive(Clone, Copy, Debug, Default)]
pub struct Holds<'s> {
    /// The places that its references point into.
    pub refs: &'s [PlaceId],
    /// The places behind them.
    pub deep: &'s [PlaceId],
}

impl Holds<'_> {
    /// The two parts, for a key.
    pub(super) fn key(self) -> transfer::HoldsKey {
        (self.refs.to_vec(), self.deep.to_vec())
    }
}

/// Where the variables of a made closure are, for [`made_sigma`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VarState {
    /// A clause of the component made the closure: the variables are locals
    /// of the clause.
    Clause,
    /// A callee made the closure at this run node (`FnVal::Made`), or the
    /// closure has no variable that a closure changes (`None`).
    Run(Option<u32>),
}

/// The place of the variable that capture `k` of the made closure `c`
/// shares with the copies of the closure, and with the other closures that
/// capture the variable.
///
/// Two copies of a closure share the cells of its `Kept` captures
/// (`let g = f`), so a run of `g` changes what a run of `f` reads. The place
/// of the closure value does not show this: `f` and `g` are two places.
fn var_state(
    cx: &mut Cx<'_>,
    (body, st): (BodyId, &State),
    (c, k): (weft_ir::ClosureId, usize),
    state: VarState,
) -> Result<Vec<PlaceId>, AlphaError> {
    let Some((b, src)) = capture_var(cx.p, c, k) else {
        return Ok(Vec::new());
    };
    match state {
        VarState::Clause => frame_var(cx, st, b, &src),
        VarState::Run(None) => Ok(Vec::new()),
        VarState::Run(Some(inst)) => {
            let var = var_key(b, &src);
            if !cx.sums.changed_vars(cx.p).contains(&var) {
                return Ok(Vec::new());
            }
            let name =
                crate::factgen::alpha::capture_name(cx.p, c, u32::try_from(k).unwrap_or(u32::MAX));
            let mut out = vec![cx.roots.state(cx.facts, inst, var, &name)];
            // A closure that a clause gives, and that gives back a closure
            // (`resume(|| || n += 1)`): the variable is a local of the
            // clause.
            let of_frame = cx.p.body(b).is_some_and(|d| d.kind.has_upvars());
            if of_frame && !other_maker(cx.p, b, body) {
                out.extend(frame_var(cx, st, b, &src)?);
            }
            Ok(out)
        }
    }
}

/// The places of the variable `src` of body `b` of the component: none for
/// a value in the environment of a closure body, or behind a reference.
fn frame_var(
    cx: &mut Cx<'_>,
    st: &State,
    b: BodyId,
    src: &weft_ir::Place,
) -> Result<Vec<PlaceId>, AlphaError> {
    if src.has_deref() || crate::factgen::alpha::env_capture(cx.p, b, src).is_some() {
        return Ok(Vec::new());
    }
    Ok(transfer::alpha(cx, b, st, src)?.places)
}

/// The key of the variable `src` of body `b`: its local, and for a capture
/// of the environment of a closure body its field.
pub(crate) fn var_key(b: BodyId, src: &weft_ir::Place) -> super::summary::VarKey {
    let field = match src.proj.first() {
        Some(weft_ir::Proj::Field(f)) => Some(f.0),
        _ => None,
    };
    (b, src.local, field)
}

/// The body and the place of the variable that capture `k` of closure `c`
/// shares, if the capture is `Kept` or `ByRef`: the walk goes through the
/// `Kept` and `ByRef` captures of the makers and through upvar locals. It
/// stops at a `ByMove` capture (the closure owns the value).
pub(crate) fn capture_var(
    p: &weft_ir::Program,
    c: weft_ir::ClosureId,
    k: usize,
) -> Option<(BodyId, weft_ir::Place)> {
    use weft_ir::CaptureMode;
    let shared = |m| matches!(m, CaptureMode::Kept | CaptureMode::ByRef);
    let decl = p.closures.get(c.index())?;
    let cap = decl.captures.get(k)?;
    if !shared(cap.mode) {
        return None;
    }
    let (mut b, mut q) = (decl.maker, cap.source.clone());
    // A maker has a lower id than its closures, so the walk ends.
    for _ in 0..=p.bodies.len() {
        let body = p.body(b)?;
        if let Some(weft_ir::LocalKind::Upvar(t)) = body.local_kind(q.local) {
            if body.kind.has_upvars() {
                b = body.parent?;
                q.local = t;
                continue;
            }
        }
        let (b2, q2) = crate::factgen::alpha::capture_source(p, b, &q);
        if (b2, &q2) == (b, &q) {
            return Some((b, q));
        }
        (b, q) = (b2, q2);
    }
    None
}

/// The run node that keeps the variables of closure `c`, for a closure that
/// run node `inst` gives back (`FnVal::Made`): `None` if no closure changes
/// a variable that `c` captures.
///
/// Two closures of one literal from two nodes can be one value: then the run
/// node joins what their operands hold (`Apps::also_holds`, hole hunt round
/// 61). A site for each made closure is more exact, but a program with many
/// callbacks then has too many values.
///
/// `from` is the site of the closure whose run gives `c` back, if a callee
/// made that closure too. Then `c` can share a variable of the first maker
/// (`|| || n += 1`), so its site stays: this can only add accesses.
pub(crate) fn made_site(
    cx: &Cx<'_>,
    c: weft_ir::ClosureId,
    from: Option<u32>,
    inst: u32,
) -> Option<u32> {
    let n = cx.p.closures.get(c.index())?.captures.len();
    (0..n)
        .filter_map(|k| capture_var(cx.p, c, k))
        .any(|(b, src)| cx.sums.changed_vars(cx.p).contains(&var_key(b, &src)))
        .then(|| from.unwrap_or(inst))
}

/// The capability roots of the local handler whose capability capture `k`
/// of closure `c` holds (`clause::capture_handler`), in state `st`: none if
/// the handled body of the handler does not run there (stage R0g).
pub(crate) fn live_cap(cx: &Cx<'_>, st: &State, c: weft_ir::ClosureId, k: usize) -> Vec<PlaceId> {
    let p = cx.p;
    let Some(h) = u32::try_from(k)
        .ok()
        .and_then(|k| super::clause::capture_handler(p, c, k))
    else {
        return Vec::new();
    };
    let Some(hb) = p.handlers.get(h.index()).map(|d| d.handled) else {
        return Vec::new();
    };
    let Some(b) = p.body(hb) else {
        return Vec::new();
    };
    let mut out: Vec<PlaceId> = b
        .caps
        .iter()
        .filter_map(|&(_, l)| st.tree((hb, l)))
        .flat_map(|t| t.flat().caps)
        .collect();
    out.sort();
    out.dedup();
    out
}

/// True if the function body that makes `maker` (the body itself, or the
/// function of a closure body, of a handled body, of a clause or of a scope
/// body) is not the function of body `body`: a closure
/// that `maker` makes leaves a frame that is gone when `body` runs it.
fn other_maker(p: &weft_ir::Program, maker: BodyId, body: BodyId) -> bool {
    // A handled body, a clause and a scope body run in the frame of their
    // site (plan stages F14 and R0d): the function of the site. A run in a
    // scope body is a run in the frame of the maker (hole B1 of the review
    // of stage R0g).
    let root = |mut b: BodyId| {
        for _ in 0..=p.bodies.len() {
            if let Some((_, d)) = p.closure_of(b) {
                b = d.maker;
                continue;
            }
            match p.bodies.get(b.index()) {
                Some(x)
                    if matches!(
                        x.kind,
                        weft_ir::BodyKind::Handled(_)
                            | weft_ir::BodyKind::Clause(..)
                            | weft_ir::BodyKind::Scope(_)
                    ) =>
                {
                    b = x.parent?;
                }
                _ => return Some(b),
            }
        }
        None
    };
    match (root(maker), root(body)) {
        (Some(a), Some(b)) => a != b,
        _ => false,
    }
}

/// The variable of a live frame that capture `k` of closure `c` names, for a
/// run of `c` (made by another closure) in body `body`: a variable of the
/// frame of `body`, of a maker of `body`, of a clause that waits at its
/// `resume`, or of a handled body beside `body`.
pub(crate) fn shared_source(
    cx: &Cx<'_>,
    c: weft_ir::ClosureId,
    k: usize,
    body: BodyId,
) -> Option<(BodyId, weft_ir::Place)> {
    frame_capture_source(cx.p, c, k, body)
        .or_else(|| maker_capture_source(cx.p, c, k, body))
        .or_else(|| cx.hx.waiting.source(cx.p, c, k))
        .or_else(|| beside_source(cx.p, c, k, body))
}

/// The variable that capture `k` of closure `c` names, for a run in body
/// `body`, if it is a local of a handled body, a clause or a scope body of the
/// same function that is not around `body`.
///
/// A handled body gives the closure to an operation, and the clause runs it
/// (`let zz = || || print(n); run(zz())`, hole hunt round 71). The states of
/// the clause have the locals of the handled body, as for a closure literal of
/// that body (`closure_sigma`).
fn beside_source(
    p: &weft_ir::Program,
    c: weft_ir::ClosureId,
    k: usize,
    body: BodyId,
) -> Option<(BodyId, weft_ir::Place)> {
    use crate::factgen::alpha::{env_capture, unit_root};
    let (b, src) = capture_var(p, c, k)?;
    let plain = !src.has_deref() && env_capture(p, b, &src).is_none();
    if !plain || !super::clause::runs_with_maker(p, b, body) {
        return None;
    }
    let root = unit_root(p, b);
    let mut at = body;
    // A maker has a lower id than its closures, so the walk ends.
    for _ in 0..=p.closures.len() {
        let r = unit_root(p, at);
        if r == root {
            return Some((b, src));
        }
        at = p.closure_of(r)?.1.maker;
    }
    None
}

/// The body and the place that capture `k` of closure `c` names
/// ([`made_capture_source`]) for a run in body `body`: the place in `body`,
/// or in a body whose frame `body` runs in through scope bodies, handled
/// bodies and clauses ([`crate::factgen::alpha::unit_root`]). The states of
/// `body` have the values of the locals of those bodies.
pub(crate) fn frame_capture_source(
    p: &weft_ir::Program,
    c: weft_ir::ClosureId,
    k: usize,
    body: BodyId,
) -> Option<(BodyId, weft_ir::Place)> {
    let mut at = body;
    for _ in 0..=p.bodies.len() {
        if let Some(src) = made_capture_source(p, c, k, at) {
            return Some((at, src));
        }
        let x = p.bodies.get(at.index())?;
        match (x.kind, x.parent) {
            (
                weft_ir::BodyKind::Handled(_)
                | weft_ir::BodyKind::Clause(..)
                | weft_ir::BodyKind::Scope(_),
                Some(up),
            ) => at = up,
            _ => return None,
        }
    }
    None
}

/// The body and the place that capture `k` of closure `c` names
/// ([`made_capture_source`]) for a run in body `body`, when the variable is
/// a variable of a body that makes the closure of `body`: the walk goes up
/// through the makers of closure bodies, and through scope bodies, handled
/// bodies and clauses. A closure that a maker of `body` makes runs at the
/// nodes of `body` with the places of the maker (`closure_sigma`), so a
/// variable of the maker has its places there too.
///
/// A closure that a closure gives back, and that a closure of the same
/// function runs, reads the cell of the variable (`let f = || || print(n)`,
/// `let a = f()`, a run of `a` in another closure): without this, the run
/// node in the other closure has no read of `n` (a hole of W0405, program
/// 363).
pub(crate) fn maker_capture_source(
    p: &weft_ir::Program,
    c: weft_ir::ClosureId,
    k: usize,
    body: BodyId,
) -> Option<(BodyId, weft_ir::Place)> {
    let mut at = body;
    for _ in 0..=p.bodies.len() {
        if let Some(src) = made_capture_source(p, c, k, at) {
            return super::clause::runs_with_maker(p, at, body).then_some((at, src));
        }
        let x = p.bodies.get(at.index())?;
        at = match (x.kind, x.parent) {
            (weft_ir::BodyKind::Closure(cl), _) => p.closures.get(cl.index())?.maker,
            (
                weft_ir::BodyKind::Handled(_)
                | weft_ir::BodyKind::Clause(..)
                | weft_ir::BodyKind::Scope(_),
                Some(up),
            ) => up,
            _ => return None,
        };
    }
    None
}

/// The place in body `body` that capture `k` of closure `c` names, if the
/// capture is `Kept` or `ByRef` and its variable is a variable of `body`
/// through the `Kept` and `ByRef` captures of the makers of `c` (`env.j`
/// of a `Kept` capture, `(*env.j)` of a `ByRef` capture). A `ByMove` capture
/// on the way is a value of a closure, not a variable: `None`.
pub(crate) fn made_capture_source(
    p: &weft_ir::Program,
    c: weft_ir::ClosureId,
    k: usize,
    body: BodyId,
) -> Option<weft_ir::Place> {
    use weft_ir::{CaptureMode, DerefKind, Proj};
    let decl = p.closures.get(c.index())?;
    let cap = decl.captures.get(k)?;
    if !matches!(cap.mode, CaptureMode::Kept | CaptureMode::ByRef) {
        return None;
    }
    let (mut maker, mut src) = (decl.maker, cap.source.clone());
    // A maker has a lower id than its closures, so the walk ends.
    for _ in 0..=p.closures.len() + p.bodies.len() {
        if maker == body {
            return Some(src);
        }
        // An upvar local of a clause, a handled body or a scope body is the
        // cell of a local of its site (stage R0k-a: a closure that a clause
        // makes and gives back with `resume` captures a variable of the
        // site).
        if let Some(mb) = p.body(maker) {
            if let Some(weft_ir::LocalKind::Upvar(t)) = mb.local_kind(src.local) {
                if mb.kind.has_upvars() {
                    maker = mb.parent?;
                    src.local = t;
                    continue;
                }
            }
        }
        let (c2, j, mode) = crate::factgen::alpha::env_capture(p, maker, &src)?;
        let rest = match mode {
            CaptureMode::Kept => src.proj.get(1..)?.to_vec(),
            CaptureMode::ByRef => match src.proj.get(1) {
                Some(Proj::Deref(DerefKind::Ref)) => src.proj.get(2..)?.to_vec(),
                _ => return None,
            },
            _ => return None,
        };
        let d2 = p.closures.get(c2.index())?;
        let cap2 = d2.captures.get(j as usize)?;
        let mut proj = cap2.source.proj.clone();
        proj.extend(rest);
        maker = d2.maker;
        src = weft_ir::Place {
            local: cap2.source.local,
            proj,
        };
    }
    None
}

/// The split id of the split at parameter `label` of run node `inst`: each
/// run node has splits of its own (QA17).
fn seg_split(inst: u32, label: u32) -> u32 {
    0x0010_0000_u32
        .saturating_add(inst.saturating_mul(64))
        .saturating_add(label.min(63))
}

/// What σ maps a `Param` root to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Base {
    /// The places of the argument ([`Sigma::args`]).
    Args,
    /// The places of the value of the argument ([`Sigma::values`]), and a
    /// one-place instance for each wildcard step if the bool is true.
    Values(bool),
}

/// σ of the interface place `place`.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for the cell of a capture and for a root of
/// a handler (stages F14 and later).
fn places(
    cx: &mut Cx<'_>,
    s: &Sigma,
    place: &IPlace,
    base: Base,
) -> Result<Vec<PlaceId>, AlphaError> {
    let get = |v: &[Vec<PlaceId>], i: u32| v.get(i as usize).cloned().unwrap_or_default();
    let start = match place.root {
        IRoot::Param(i) => match base {
            Base::Args => get(&s.args, i),
            Base::Values(_) => get(&s.values, i),
        },
        IRoot::Held(i) => get(&s.helds, i),
        IRoot::Group(a) => vec![cx.roots.group_of_adt(cx.tys, cx.facts, a)],
        IRoot::Frame => s.frame.into_iter().collect(),
        // A place of a caller of the callee is a place of a caller of the
        // run node, or a place of the run node that it cannot name: the
        // places of the caller of the run node.
        // A clause of a local handler of the run node can give the callee a
        // reference into a place of the node (stage R0h, D3 form R): such a
        // place is a place of a caller of the callee too.
        IRoot::Caller => {
            let mut v = vec![cx.roots.caller(cx.facts)];
            v.extend(cx.hx.back.get(&s.inst).into_iter().flatten().copied());
            v
        }
        // `result_puts` has the places of a result.
        IRoot::Given | IRoot::Result(..) => Vec::new(),
        IRoot::Capture(k) => get(&s.captures, k),
        IRoot::CaptureHeld(k) => get(&s.cap_helds, k),
        IRoot::CaptureDeep(k) => get(&s.cap_deeps, k),
        IRoot::CaptureCell(_) | IRoot::Cap(_) | IRoot::OpResult(_) | IRoot::ResumeResult => {
            return Err(AlphaError::Later(
                "a summary that names the cell of a capture or a handler (stages F14 and later)",
            ))
        }
    };
    let one = matches!(base, Base::Values(true));
    let mut out = Vec::new();
    // The set of one place is precise: its place has the path.
    let mixed = start.len() > 1;
    'bases: for b in start {
        let mut q = b;
        for step in &place.steps {
            if let (true, IStep::Step(st, _)) = (mixed, step) {
                if !cx.roots.fits(cx.p, cx.tys, cx.facts, q, *st) {
                    continue 'bases;
                }
            }
            q = match step {
                // The table knows each handle place, so a handle of a handle
                // is the same place (hole hunt round 41).
                IStep::Step(st, text) if st.kind == StepKind::Deref && text == ".*" => {
                    cx.roots.handle_place(cx.facts, q)
                }
                IStep::Step(st, text) => cx.facts.child(q, *st, text),
                IStep::Wild if one => cx.facts.wildcard_one(q, s.inst),
                IStep::Wild => cx.facts.wildcard(q),
                IStep::Seg {
                    label,
                    hi,
                    unstable,
                } => {
                    let step = Step {
                        kind: StepKind::Seg {
                            split: seg_split(s.inst, *label),
                            hi: *hi,
                        },
                        unstable: *unstable,
                    };
                    let text = if *hi { "[k..]" } else { "[..k]" };
                    cx.facts.child(q, step, text)
                }
            };
        }
        out.push(q);
    }
    if let (IRoot::Param(i), Base::Values(_)) = (&place.root, base) {
        out.extend(get(&s.deps, *i));
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// σ of the interface place `place`: the places of the run node for it
/// (the places of an argument for a `Param` root).
///
/// # Errors
///
/// The errors of σ.
pub fn iplaces(cx: &mut Cx<'_>, s: &Sigma, place: &IPlace) -> Result<Vec<PlaceId>, AlphaError> {
    places(cx, s, place, Base::Args)
}

/// σ of the interface place `place` as a value that flows.
///
/// The places of the value of an argument for a `Param` root, with the
/// handle places on the way to it (a reference through a handle depends on
/// it, ADR 0003).
///
/// # Errors
///
/// The errors of σ.
pub fn vplaces(cx: &mut Cx<'_>, s: &Sigma, place: &IPlace) -> Result<Vec<PlaceId>, AlphaError> {
    places(cx, s, place, Base::Values(false))
}

/// The handles that a place of an `rc` group in the result depends on: the
/// handle places on the way to each argument, and the handle of each
/// reference argument to an `Rc` (`&Rc<T>`), or to a value that holds one
/// (each handle below it: the wildcard place). A new value of such a handle
/// can free the object (`Lower::group_arg_deps`, ADR 0003).
fn group_deps(cx: &mut Cx<'_>, s: &Sigma) -> Vec<PlaceId> {
    let mut out: Vec<PlaceId> = s.deps.iter().flatten().copied().collect();
    for (i, &t) in s.tys.iter().enumerate() {
        let Some(x) = pointee(cx.tys, t) else {
            continue;
        };
        let top = matches!(cx.tys.lang(x), Some((weft_ir::ty::Lang::Rc, _)));
        if !top && !ir_props(cx.tys, x).nonportable {
            continue;
        }
        for &p in s.args.get(i).into_iter().flatten() {
            let h = if top { p } else { cx.facts.wildcard(p) };
            out.push(cx.roots.handle_place(cx.facts, h));
        }
    }
    out.sort();
    out.dedup();
    out
}

/// True if a result of type `t` is one reference to a value with no
/// reference in it, or an `Option` of one: a call gives it a one-place
/// instance of each wildcard place (ADR 0003).
fn one_result(tys: &TyTable, t: TyId) -> bool {
    let one = |x: TyId| pointee(tys, x).is_some_and(|y| !holds_refs(tys, y));
    match tys.try_get(t) {
        Some(Ty::Adt(a, args)) => {
            let option = tys
                .adts()
                .get(a.index())
                .is_some_and(|d| d.name == "Option" && matches!(d.kind, AdtKind::Enum(_)));
            option && args.first().is_some_and(|&x| one(x))
        }
        _ => one(t),
    }
}

/// σ of the stated place `p` of the result (or of a part of a tuple
/// result), with the handles that the place depends on: the handle places on
/// the way to the argument of a `Param` root, or the handles of the group of
/// a `Group` root ([`group_deps`]). A new value of such a handle can free
/// the object, so the reference depends on it (ADR 0003). A part of a tuple
/// result gets them too (stage C2: the sweep found a part with no handle).
///
/// # Errors
///
/// The errors of σ.
fn stated_places(cx: &mut Cx<'_>, s: &Sigma, p: &IPlace) -> Result<Vec<PlaceId>, AlphaError> {
    let mut out = places(cx, s, p, Base::Args)?;
    // `args` has no place for a parameter such as `a: (T, u64)`: the callee
    // does not see that `T` can hold a reference. A closure that the callee
    // gives back can hold it (hole hunt round 35).
    if let IRoot::Param(i) = p.root {
        let declared = s.declared.get(i as usize);
        if out.is_empty() && declared.is_some_and(|&t| cx.tys.mentions_param(t)) {
            out = places(cx, s, p, Base::Values(false))?;
        }
    }
    match p.root {
        IRoot::Param(i) => out.extend(s.deps.get(i as usize).into_iter().flatten().copied()),
        IRoot::Group(_) => out.extend(group_deps(cx, s)),
        _ => {}
    }
    Ok(out)
}

/// The value of the result of a run node of `sum` with σ `s`, for a result
/// of type `ret` (part `ret`).
///
/// The stated places of the result, each part of a tuple with its own
/// places; and, if the type of the result can hold a reference, the places
/// that flow from the arguments. A call in no cycle ([`Sigma::cyclic`])
/// gives a one-place result a one-place instance of each wildcard place.
///
/// # Errors
///
/// The errors of σ.
pub fn ret_value(cx: &mut Cx<'_>, sum: &Summary, s: &Sigma, ret: TyId) -> Result<Tree, AlphaError> {
    let props = ir_props(cx.tys, ret);
    let mut top = AbsVal::of_type(props.linear || sum.ret.linear);
    for p in &sum.ret.places {
        top.refs.extend(stated_places(cx, s, p)?);
    }
    if !sum.ret.places.is_empty() && sum.ret.uniq {
        top.uniq = true;
    }
    // The handle of a task that the run starts (follow-up F19.3, E-3).
    top.tasks
        .extend(sum.ret.tasks.iter().map(|&s| weft_ir::SpawnId(s)));
    let mut flows = std::collections::BTreeSet::new();
    // A function value can hold references in its environment (stage F12).
    // A value of a type parameter can be a result of a function value of the
    // interface (`id(f())` with `f: fn() -> T`): only that is of interest.
    let refs = props.holds_refs || crate::props::ir_has_fns(cx.tys, ret);
    if refs || props.generic {
        let one = !s.cyclic && one_result(cx.tys, ret);
        for p in &sum.ret.flows {
            flows.extend(places(cx, s, p, Base::Values(one))?);
        }
    }
    if !refs {
        flows.retain(|&q| super::transfer::can_be_result(cx, q));
    }
    if sum.ret.parts.is_empty() {
        top.refs.extend(flows);
        return Ok(Tree::leaf(top));
    }
    // A tuple with stated places of its parts: each stated part has its own
    // places; the flows go to the other parts (`Lower::result_places`). The
    // parts name the whole value, so the top holds nothing of its own (a
    // part keeps its `@ uniq` mode).
    top.uniq = true;
    let mut t = Tree::leaf(top);
    let arity = match cx.tys.try_get(ret) {
        Some(Ty::Tuple(ts)) => ts.len(),
        _ => 0,
    };
    for k in 0..arity {
        let k = u32::try_from(k).unwrap_or(u32::MAX);
        let mut v = AbsVal::refs([]);
        match sum.ret.parts.iter().find(|(i, _, _)| *i == k) {
            Some((_, ps, uniq)) => {
                for p in ps {
                    v.refs.extend(stated_places(cx, s, p)?);
                }
                v.uniq = *uniq;
            }
            None => v.refs.extend(flows.iter().copied()),
        }
        t.kids.insert(PathStep::Field(k), Tree::leaf(v));
    }
    Ok(t)
}

/// The places `at` and the places that the node gives at each position of
/// `pos` (`Sigma::ret_changed_pos`, issue #156): `by_arg` if it is known,
/// else `args`.
fn ret_at(s: &Sigma, at: &[PlaceId], pos: &[u32]) -> Vec<PlaceId> {
    let mut out = at.to_vec();
    for &j in pos {
        out.extend(given_at(s, j));
    }
    out.sort();
    out.dedup();
    out
}

/// The places that the run node gives at position `j`: `by_arg` if it is
/// known, else `args`.
pub fn given_at(s: &Sigma, j: u32) -> Vec<PlaceId> {
    let given = s
        .by_arg
        .as_ref()
        .and_then(|b| b.get(j as usize))
        .or_else(|| s.args.get(j as usize));
    given.into_iter().flatten().copied().collect()
}

/// The places that a result of the run node of `sum` with σ `s` can point
/// into (part `ret`, the stated places and the flows), for any result type.
///
/// # Errors
///
/// The errors of σ.
pub fn ret_places(cx: &mut Cx<'_>, sum: &Summary, s: &Sigma) -> Result<Vec<PlaceId>, AlphaError> {
    let mut out = Vec::new();
    for p in &sum.ret.places {
        out.extend(stated_places(cx, s, p)?);
    }
    for (_, ps, _) in &sum.ret.parts {
        for p in ps {
            out.extend(stated_places(cx, s, p)?);
        }
    }
    for p in &sum.ret.flows {
        out.extend(places(cx, s, p, Base::Values(false))?);
    }
    if gives_back(sum) {
        out.extend(with_gives(cx, s, s.ret_ty, true));
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// True if one of the places `ps` is a place of a caller of the callee.
///
/// The result of a value that the callee runs is such a place.
pub fn from_caller<'p>(ps: impl IntoIterator<Item = &'p IPlace>) -> bool {
    ps.into_iter()
        .any(|p| matches!(p.root, IRoot::Caller | IRoot::Given))
}

/// True if the result of `sum` can be the result of a value that the callee
/// runs: it points into a place of a caller, or it has a type parameter,
/// flows from the arguments, and the body gives back what a value gives
/// (`fn call0<T>(f: fn() -> T) -> T { f() }`, `Ret::given`).
fn gives_back(sum: &Summary) -> bool {
    let parts = sum.ret.parts.iter().flat_map(|(_, ps, _)| ps);
    (sum.ret.given && !sum.ret.flows.is_empty()) || from_caller(sum.ret.places.iter().chain(parts))
}

/// The places that stand for a place of a caller that a value of the run
/// node gave to the callee ([`Sigma::gives`]), in a value of type `holder`.
///
/// These are the places that the value gives back. If the holder can hold a
/// reference to a part of such a place (`|| &f().x`), or if its type is not
/// known, the result has the places below it too. The holder gets a place
/// behind the result ([`Give::held`]) only if its type can hold it.
///
/// With `ret`, the holder is the result of the callee: the results that do not
/// reach it stay out ([`Give::local`]).
pub fn with_gives(cx: &mut Cx<'_>, s: &Sigma, holder: Option<TyId>, ret: bool) -> Vec<PlaceId> {
    let mut out = Vec::new();
    for g in s.gives.iter().filter(|g| !(ret && g.local)) {
        let known = holder.zip(g.ty);
        if g.held && known.is_some_and(|(h, t)| !can_hold_behind(cx.tys, h, t)) {
            continue;
        }
        out.push(match known {
            Some((h, t)) if !can_hold_below(cx.tys, h, t) => g.place,
            _ => cx.facts.wildcard(g.place),
        });
    }
    out
}

/// The references that the callee puts into what the results of its runs point
/// into.
///
/// This is the part `puts` with the root [`IRoot::Result`] (hole hunt round 35):
/// `fn f(m: fn() -> &Vec<&u64>, a: &u64) { m().push(a) }`. The callee does not
/// know these places: they are the places of [`Sigma::gives`].
///
/// # Errors
///
/// The errors of σ.
pub fn result_puts(
    cx: &mut Cx<'_>,
    sum: &Summary,
    s: &Sigma,
) -> Result<Vec<(PlaceId, Vec<PlaceId>)>, AlphaError> {
    let mut out = Vec::new();
    for (into, refs) in &sum.puts {
        let IRoot::Result(i, capture) = into.root else {
            continue;
        };
        for (place, holder) in result_targets(cx, s, (i, capture)) {
            let mut rs: Vec<PlaceId> = Vec::new();
            for x in refs {
                match x.root {
                    IRoot::Result(j, c) => {
                        let one = Sigma {
                            gives: s
                                .gives
                                .iter()
                                .copied()
                                .filter(|g| g.from == (j, c))
                                .collect(),
                            ..Sigma::default()
                        };
                        rs.extend(with_gives(cx, &one, holder, false));
                    }
                    IRoot::Given => rs.extend(with_gives(cx, s, holder, false)),
                    _ => rs.extend(vplaces(cx, s, x)?),
                }
            }
            rs.sort();
            rs.dedup();
            if !rs.is_empty() {
                out.push((place, rs));
            }
        }
    }
    Ok(out)
}

/// The places that the results of the runs of the value with key `key` point
/// into, with the type of the result: only a place that can hold a reference
/// or a function value.
pub fn result_targets(cx: &Cx<'_>, s: &Sigma, key: (u32, bool)) -> Vec<(PlaceId, Option<TyId>)> {
    s.gives
        .iter()
        .filter(|g| g.from == key)
        .filter(|g| {
            root_ty(cx, g.place).is_none_or(|t| {
                holds_refs(cx.tys, t)
                    || cx.tys.mentions_param(t)
                    || crate::props::ir_has_fns(cx.tys, t)
            })
        })
        .map(|g| (g.place, g.ty))
        .collect()
}

/// Adds the places of [`with_gives`] to the result `ret` of the run node of
/// `sum` with σ `s`, where the result can be the result of a value that the
/// callee runs.
pub fn add_gives(cx: &mut Cx<'_>, sum: &Summary, s: &Sigma, ret: &mut Tree) {
    if s.gives.is_empty() {
        return;
    }
    let more = with_gives(cx, s, s.ret_ty, true);
    let flows = sum.ret.given && !sum.ret.flows.is_empty();
    if flows || from_caller(&sum.ret.places) {
        ret.top.add_refs(more.iter().copied());
    }
    for (k, ps, _) in &sum.ret.parts {
        if from_caller(ps) {
            if let Some(kid) = ret.kids.get_mut(&PathStep::Field(*k)) {
                kid.top.add_refs(more.iter().copied());
            }
        }
    }
}

/// The places that the run node of `sum` with σ `s` changes (part
/// `muts`), each with the callee root index of its parameter.
///
/// # Errors
///
/// The errors of σ.
pub fn muts(cx: &mut Cx<'_>, sum: &Summary, s: &Sigma) -> Result<Vec<(PlaceId, u32)>, AlphaError> {
    let mut out = Vec::new();
    for (m, idx) in &sum.muts {
        for p in places(cx, s, m, Base::Args)? {
            out.push((p, *idx));
        }
    }
    Ok(out)
}

/// The check of the part `self_read` of `sum` at node `n` (hole hunt round
/// 19): an argument that holds a reference which a change of the callee
/// through the same argument makes invalid, and that the callee can read after
/// the change. It gives the pair of places the roots of a W0312 of its own.
/// An argument that is a parameter of the body passes the check on to the
/// callers of the body ([`super::clause::Handlers::self_reads`]).
///
/// A by-value argument that holds a reference into itself moves: after the
/// move such a reference is invalid (as in `let c = a; c.one`). So the callee
/// must not read through the references of the argument. A type that cannot
/// move has its own error there (W0604).
fn self_reads(
    cx: &mut Cx<'_>,
    n: NodeId,
    sum: &Summary,
    s: &Sigma,
    site: &Site<'_>,
) -> Result<(), AlphaError> {
    for (i, bases) in site.bases.iter().enumerate() {
        let Some(&t) = s.tys.get(i) else { continue };
        let k = u32::try_from(i).unwrap_or(u32::MAX);
        if is_ref(cx.tys, t)
            || !cx.tys.not_copy(t)
            || crate::props::ir_props(cx.tys, t).immovable
            || !sum
                .reads
                .iter()
                .any(|r| r.root == IRoot::Held(k) || r.root == IRoot::Param(k))
        {
            continue;
        }
        let refs = s.values.get(i).into_iter().chain(s.helds.get(i)).flatten();
        let refs: BTreeSet<PlaceId> = refs.copied().collect();
        for r in refs {
            let own = |b: &&PlaceId| at_or_below(cx.facts, r, **b);
            if let Some(&b) = bases.iter().find(own) {
                let change = (n, b, crate::roots::KEPT_CHANGE);
                cx.facts.call_mut.push(change);
                cx.facts.call_arg.push((n, r, crate::roots::KEPT_SELF));
            }
        }
    }
    for m in &sum.self_read {
        let held = match m.root {
            IRoot::Param(i) | IRoot::Held(i) => s.helds.get(i as usize),
            _ => None,
        };
        for q in places(cx, s, m, Base::Args)? {
            cx.hx.self_reads.push((n, q));
            let hit = held.into_iter().flatten().copied();
            let hit: Vec<PlaceId> = hit.filter(|&r| may_invalidate(cx.facts, q, r)).collect();
            if !hit.is_empty() {
                let change = (n, q, crate::roots::KEPT_CHANGE);
                cx.facts.call_mut.push(change);
                let args = hit.into_iter().map(|r| (n, r, crate::roots::KEPT_SELF));
                cx.facts.call_arg.extend(args);
            }
        }
    }
    Ok(())
}

/// The values that go behind the reference arguments that the run node of
/// `sum` with σ `s` changes (part `stores`).
///
/// For each place of such an argument whose root the node changes, the
/// result has the places that its value can point into after the node.
///
/// A place gets the references behind the other arguments, and a reference
/// into another argument only if the type of the pointee can hold one
/// (R3RT6).
///
/// The callee can also store through a reference that the argument holds
/// (`out[0].push(&v[0])` with `out: &Vec<&Vec<&T>>`, hole H-C of the second
/// review of stage F10, `docs/ir.md` 6.7 "As built (F10.2)"). So each
/// referent of such a reference whose root the node changes gets the
/// stored values too (a weak update): the places of `σ(Held(j))` for a
/// reference argument, and the places of `σ(Param(j))` for a by-value
/// argument that holds references. This is the reach of the part `muts`
/// (`mut(out..)` changes `*out`). The type of the value of the root of the
/// referent must be able to hold the stored references (the R3RT6 rule).
///
/// # Errors
///
/// The errors of σ.
pub fn stores(
    cx: &mut Cx<'_>,
    sum: &Summary,
    s: &Sigma,
    changed: &[(PlaceId, u32)],
) -> Result<Vec<(PlaceId, Vec<PlaceId>)>, AlphaError> {
    let roots: BTreeSet<weft_facts::RootId> = changed
        .iter()
        .filter_map(|(m, _)| cx.facts.places.get(m.index()).map(|i| i.root))
        .collect();
    let in_changed = |cx: &Cx<'_>, ps: &[PlaceId]| -> Vec<PlaceId> {
        ps.iter()
            .copied()
            .filter(|p| {
                cx.facts
                    .places
                    .get(p.index())
                    .is_some_and(|i| roots.contains(&i.root))
            })
            .collect()
    };
    let mut out = Vec::new();
    for st in &sum.stores {
        let j = st.into as usize;
        let Some(&tj) = s.tys.get(j) else {
            continue;
        };
        // The pointee of a reference argument.
        // A type parameter in the pointee can be a reference: the summary of
        // a closure says what it stores (`|a| v.push(a)` with `a: A`).
        if let Some(holder) =
            pointee(cx.tys, tj).filter(|&t| pointee_refs(cx.tys, tj) || cx.tys.mentions_param(t))
        {
            let into = in_changed(cx, s.args.get(j).map_or(&[][..], Vec::as_slice));
            if !into.is_empty() {
                let refs = flow_refs(cx, s, &st.flows, &[holder])?;
                if !refs.is_empty() {
                    out.extend(into.into_iter().map(|p| (p, refs.clone())));
                }
            }
        }
        // The referents of the references that the argument holds.
        let mut held: Vec<PlaceId> = s.helds.get(j).cloned().unwrap_or_default();
        let holder = if is_ref(cx.tys, tj) {
            pointee(cx.tys, tj)
        } else if byval_refs(cx.tys, tj) {
            held.extend(s.args.get(j).into_iter().flatten());
            held.sort();
            held.dedup();
            Some(tj)
        } else {
            continue;
        };
        let Some(holder) = holder else {
            continue;
        };
        let into = in_changed(cx, &held);
        if into.is_empty() {
            continue;
        }
        // The types that a referent can have: the targets of the references
        // in the holder. A type parameter can be any type (the holder then
        // passes each check).
        let kinds: Vec<TyId> =
            targets(cx.tys, holder).map_or_else(|| vec![holder], |ts| ts.into_iter().collect());
        for q in into {
            let tys: Vec<TyId> = match root_ty(cx, q) {
                Some(t) => vec![t],
                None => kinds.clone(),
            };
            let tys: Vec<TyId> = tys
                .into_iter()
                .filter(|&t| holds_refs(cx.tys, t) || cx.tys.mentions_param(t))
                .collect();
            if tys.is_empty() {
                continue;
            }
            let refs = flow_refs(cx, s, &st.flows, &tys)?;
            if !refs.is_empty() {
                out.push((q, refs));
            }
        }
    }
    Ok(out)
}

/// The type of the value of the root of fact place `q`, if the node knows
/// it: the type of a local, or the pointee of a reference parameter.
fn root_ty(cx: &Cx<'_>, q: PlaceId) -> Option<TyId> {
    let root = cx.facts.places.get(q.index())?.root;
    match cx.roots.role(root)? {
        Role::Local((b, l)) => {
            cx.p.bodies
                .get(b.index())?
                .locals
                .get(l.index())
                .map(|d| d.ty)
        }
        Role::Param(b, i) => {
            let body = cx.p.bodies.get(b.index())?;
            let l = body.params.get(i as usize)?;
            pointee(cx.tys, body.locals.get(l.index())?.ty)
        }
        _ => None,
    }
}

/// The places that the flows `flows` of a store give to a value of one of
/// the types `holders` (part `stores`, R3RT6): the references behind the
/// other arguments, and a reference into another argument only if a
/// holder type can hold one. The callee can also store what a value that it
/// runs gives back ([`Sigma::gives`]).
///
/// # Errors
///
/// The errors of σ.
fn flow_refs(
    cx: &mut Cx<'_>,
    s: &Sigma,
    flows: &[Flow],
    holders: &[TyId],
) -> Result<Vec<PlaceId>, AlphaError> {
    let mut refs = Vec::new();
    for f in flows {
        match *f {
            Flow::Held(i) => refs.extend(s.helds.get(i as usize).into_iter().flatten()),
            Flow::Into(i) => {
                let Some(&ti) = s.tys.get(i as usize) else {
                    continue;
                };
                let pi = pointee(cx.tys, ti);
                let ok = holders.iter().any(|&h| match pi {
                    Some(pi) => can_hold_into(cx.tys, h, pi),
                    None => can_hold_value(cx.tys, h, ti),
                });
                if ok {
                    refs.extend(places(
                        cx,
                        s,
                        &IPlace::wild(IRoot::Param(i)),
                        Base::Values(false),
                    )?);
                }
            }
            Flow::Value(i) => {
                let Some(&ti) = s.tys.get(i as usize) else {
                    continue;
                };
                if holders.iter().any(|&h| can_hold_value(cx.tys, h, ti)) {
                    refs.extend(places(
                        cx,
                        s,
                        &IPlace::root(IRoot::Param(i)),
                        Base::Values(false),
                    )?);
                }
            }
        }
    }
    for &h in holders {
        let fits = s.gives.iter().any(|g| {
            g.ty.is_none_or(|t| can_hold_value(cx.tys, h, t) || can_hold_below(cx.tys, h, t))
        });
        if fits {
            refs.extend(with_gives(cx, s, Some(h), false));
        }
    }
    refs.sort();
    refs.dedup();
    Ok(refs)
}

/// The alias check of a call of an item whose callee body got a copy.
///
/// Issue #166, `weft_ir::CopiedCall`: the `call_arg` and `call_mut` facts
/// that [`main`] gives with [`RunKind::Item`] at node `n`, and no other fact.
/// The copy gives the other facts of the call. The callee is a unit of its own:
/// it does not see that two of its arguments overlap (W0312).
///
/// # Errors
///
/// The errors of σ.
pub fn copied_alias(
    cx: &mut Cx<'_>,
    n: NodeId,
    sum: &Summary,
    s: &Sigma,
) -> Result<(), AlphaError> {
    for (i, pi) in sum.params.iter().enumerate() {
        let args = s.args.get(i).cloned().unwrap_or_default();
        let given = if args.is_empty() {
            s.values.get(i).cloned().unwrap_or_default()
        } else {
            args
        };
        let held = s.helds.get(i).cloned().unwrap_or_default();
        // A reference through an `Rc` handle depends on the handle: a
        // change of the handle can free the object (W0312).
        let deps = s.deps.get(i).cloned().unwrap_or_default();
        cx.facts.call_arg.extend(
            given
                .into_iter()
                .chain(held)
                .chain(deps)
                .map(|p| (n, p, pi.root)),
        );
    }
    for (p, idx) in muts(cx, sum, s)? {
        cx.facts.call_mut.push((n, p, idx));
    }
    // The changes of a closure that the callee gives back (`Summary::row_muts`).
    for (m, idx) in &sum.row_muts {
        for p in places(cx, s, m, Base::Args)? {
            cx.facts.call_mut.push((n, p, *idx));
        }
    }
    for l in &sum.lends {
        if s.local_ops && !sum.code_lends.contains(l) {
            continue;
        }
        let root = match l.root {
            IRoot::Param(i) | IRoot::Held(i) => sum.params.get(i as usize).map_or(0, |p| p.root),
            // A place of a caller is no argument of the call.
            IRoot::Caller => continue,
            IRoot::Capture(_) | IRoot::CaptureHeld(_) | IRoot::CaptureDeep(_) => {
                crate::roots::STORED
            }
            _ => 0,
        };
        for p in places(cx, s, l, Base::Args)? {
            cx.facts.call_mut.push((n, p, root));
        }
    }
    Ok(())
}

/// What [`main`] needs to know about the call besides σ.
#[derive(Clone, Debug)]
pub struct Site<'a> {
    /// The body of the run node.
    pub body: BodyId,
    /// The name of the callee, for the argument sites.
    pub callee: &'a str,
    /// The span of each argument.
    pub spans: Vec<Span>,
    /// The places of each argument as a place of the caller (a by-value
    /// argument is the base of the places inside it), for the stated `in`
    /// places.
    pub bases: Vec<Vec<PlaceId>>,
}

/// The facts of the `Main` node `n` of a run node of `sum` with σ `s`.
///
/// They are `reads_at`, `mutates_at` and `call_mut` (part `muts`),
/// `lends_mut`, `escapes_at` (part `performs`), `multi_at`, and the checks
/// of the call against its callee: `call_arg`, `param_in` and `arg_at`
/// (W0203), `uniq_param` and `arg_aliased` (W0406). The template gives
/// `may_abort` if the node keeps an abort edge (`crate::factgen::frames`).
///
/// For [`RunKind::OnAbort`] only `reads_at`, `mutates_at` and `lends_mut`
/// (not of the places of a caller): the function gets the root handlers.
///
/// Returns the places that the node changes, with their callee root
/// indexes.
///
/// # Errors
///
/// The errors of σ.
pub fn main(
    cx: &mut Cx<'_>,
    n: NodeId,
    sum: &Summary,
    s: &Sigma,
    site: &Site<'_>,
    kind: RunKind,
) -> Result<Vec<(PlaceId, u32)>, AlphaError> {
    // The checks of the arguments compare the arguments of one call: a call
    // of an item or of a closure.
    let item = !matches!(kind, RunKind::OnAbort | RunKind::Run | RunKind::RunShared);
    // An `on abort` function gets the root handlers; a run that a callee
    // does performs and resumes as the value.
    let acts = kind != RunKind::OnAbort;
    let rows =
        |f: &weft_facts::FnFacts| [&f.mutates_at, &f.lends_mut, &f.releases_at].map(Vec::len);
    let old_rows = rows(cx.facts);
    // The `reads_at`, `mutates_at` and `lends_mut` facts of the node: the
    // verified rule `kernel::call_main` gives them from the parts of the
    // summary after σ.
    let mut eff = CallEff::default();
    // A callee can perform through the row, and the row of a closure body can
    // be a captured capability (`handlers::captured_calls`).
    if sum.gives_frame {
        cx.hx.cap_given.insert((n, None));
    }
    for r in &sum.gives {
        let ps = places(cx, s, r, Base::Args)?;
        cx.hx.cap_given.extend(ps.into_iter().map(|q| (n, Some(q))));
    }
    // A run that a callee does has no `call_arg` rows for the arguments.
    if !item && !sum.performs.is_empty() {
        let args = s.args.iter().chain(&s.helds).flatten();
        cx.hx.cap_given.extend(args.map(|&q| (n, Some(q))));
    }
    for r in &sum.reads {
        eff.reads.extend(places(cx, s, r, Base::Args)?);
    }
    // The checks of the arguments compare the arguments of one call: the
    // unwinder gives an `on abort` function one value.
    for (i, pi) in sum.params.iter().enumerate().filter(|_| item) {
        let args = s.args.get(i).cloned().unwrap_or_default();
        let given = if args.is_empty() {
            s.values.get(i).cloned().unwrap_or_default()
        } else {
            args
        };
        // An argument reaches the places that the references behind it
        // point into too (R3RT3).
        let held = s.helds.get(i).cloned().unwrap_or_default();
        // A reference through an `Rc` handle depends on the handle: a
        // change of the handle can free the object (W0312).
        let deps = s.deps.get(i).cloned().unwrap_or_default();
        cx.facts.call_arg.extend(
            given
                .into_iter()
                .chain(held)
                .chain(deps)
                .map(|p| (n, p, pi.root)),
        );
    }
    // A run that a callee does gives the value places that its arguments
    // reach; the value must not change a place that its environment points
    // into (W0312, as for a call of the value with two such arguments).
    let run = kind == RunKind::Run;
    // The places that the callee gives to the run are one argument: the
    // value must not change them through its environment (W0312: the
    // callee keeps them across the run). A change through a parameter of
    // the value is a change of what the callee gives.
    let given = sum.params.first().map(|p| p.root);
    let as_given = |idx: u32| -> u32 {
        match given {
            Some(g) if run && sum.params.iter().any(|p| p.root == idx) => g,
            _ => idx,
        }
    };
    // A place of the environment of a closure on the way to the value: the
    // root of the environment, as `cap_helds` (follow-up F13.2).
    let in_env = |facts: &weft_facts::FnFacts, p: PlaceId| {
        run && s.env.iter().any(|&e| at_or_below(facts, p, e))
    };
    let g = given.unwrap_or_else(|| crate::roots::param(0));
    // The root of a place of the environment of the value itself.
    let own_env = |facts: &weft_facts::FnFacts, p: PlaceId, root: u32| {
        let known =
            root == crate::roots::STORED && s.known.iter().any(|&e| at_or_below(facts, p, e));
        if known {
            g
        } else {
            root
        }
    };
    if run {
        for &p in s.cap_helds.iter().flatten() {
            let root = if in_env(cx.facts, p) {
                crate::roots::STORED
            } else {
                own_env(cx.facts, p, crate::roots::STORED)
            };
            cx.facts.call_arg.push((n, p, root));
        }
        let mut places: Vec<PlaceId> = s.args.iter().flatten().copied().collect();
        places.extend(s.others.iter().copied());
        places.sort();
        places.dedup();
        for p in places {
            if s.results.contains(&p) && !s.others.contains(&p) {
                continue;
            }
            let root = if in_env(cx.facts, p) {
                crate::roots::STORED
            } else if s.nested {
                // The closure gives the place to the run, not the callee of
                // the node: the body of the closure checks it (issue #58).
                continue;
            } else {
                g
            };
            cx.facts.call_arg.push((n, p, root));
        }
    }
    let muts_len = cx.facts.call_mut.len();
    let mut changed = muts(cx, sum, s)?;
    // The changes that are only in the row of the callee (`Summary::row_muts`):
    // a closure that the callee gives back changes them when it runs. The
    // node does not change them. Two exceptions keep the checks of the row,
    // as before the part `row_muts`: the node changes a place of a
    // `@ shared` parameter (the body must not give back a closure that
    // changes it, W0402), and a place that the stated row of the body does
    // not name (W0703). A node of a clause body changes them too: the copy
    // of the clause at the node that runs it takes only `mutates_at`, so the
    // row of the function keeps them (W0701), as before the part.
    let in_clause = crate::factgen::handlers::clause_chain(cx.p, site.body).is_some();
    let mut row_only = Vec::new();
    for (m, idx) in &sum.row_muts {
        for p in places(cx, s, m, Base::Args)? {
            cx.hx.row_muts_at.insert((n, p));
            let facts = &*cx.facts;
            let shared = facts
                .shared_root
                .iter()
                .any(|&r| at_or_below(facts, p, r) || at_or_below(facts, r, p));
            let unstated = facts.has_signature
                && !facts.declared_mut.iter().any(|&d| at_or_below(facts, p, d));
            if shared || unstated || in_clause {
                changed.push((p, *idx));
            } else {
                row_only.push((p, *idx));
            }
        }
    }
    self_reads(cx, n, sum, s, site)?;
    // A callee that runs a function value that it does not know: the body
    // runs it too (part `unknown_runs`, plan stage R0i fix). Code of a
    // caller gives the part itself (`templates`, `Em::code_unknown`).
    if sum.unknown_runs && kind != RunKind::Unknown {
        cx.hx.unknown_runs_at.insert(n);
    }
    // A callee that changes a place of a caller can change each place that a
    // local clause gives back to it (stage R0h, D3 form R).
    if sum.caller_muts {
        if let Some(back) = cx.hx.back.get(&s.inst) {
            eff.back.extend(back.iter().copied());
        }
    }
    // The body passes the change on to its own caller (stage R0h fix:
    // `outer() { clear_picked() }`), also through a function value that it or
    // a callee runs (hole hunt round 82: `let h = || clear_picked(); h()`).
    if !matches!(kind, RunKind::OnAbort | RunKind::Unknown)
        && sum.caller_muts
        && ops_give_refs(cx.tys)
        && !cx.hx.back.contains_key(&s.inst)
    {
        cx.hx.caller_muts_at.insert(n);
    }
    // The same for a read (hole hunt round 82): only a pair with a change of a
    // task uses it (`caller_pairs`).
    if !matches!(kind, RunKind::OnAbort | RunKind::Unknown)
        && sum.caller_reads
        && !cx.hx.back.contains_key(&s.inst)
        && ops_give_refs(cx.tys)
    {
        cx.hx.caller_reads_at.insert(n);
        let caller = cx.roots.caller(cx.facts);
        let any = cx.facts.wildcard(caller);
        cx.facts.reads_at.push((n, any));
    }
    // The places that the value changes at the node (stage ALIASRUN).
    let mut writes: Vec<(PlaceId, Option<usize>)> = Vec::new();
    for &(p, idx) in &changed {
        writes.push((p, sum.params.iter().position(|x| x.root == idx)));
        eff.changed.push(p);
        if item || run {
            let root = if in_env(cx.facts, p) {
                crate::roots::STORED
            } else {
                own_env(cx.facts, p, as_given(idx))
            };
            cx.facts.call_mut.push((n, p, root));
        }
    }
    // The changes that are only in the row of the callee are no
    // `mutates_at`. But the closure can see two arguments as two places: the
    // alias check of the call (`call_mut`, W0312) keeps them.
    for &(p, idx) in &row_only {
        if item || run {
            let root = if in_env(cx.facts, p) {
                crate::roots::STORED
            } else {
                as_given(idx)
            };
            cx.facts.call_mut.push((n, p, root));
        }
    }
    // The places that the values of the runs of the callee give back, where
    // the callee changes the result (issue #156). They are no arguments of
    // the call: no `call_mut`.
    let ret_changed = ret_at(s, &s.ret_changed, &s.ret_changed_pos);
    for &p in &ret_changed {
        writes.push((p, None));
        eff.ret_changed.push(p);
        cx.hx.op_places.ret_changes.push((n, p));
    }
    eff.ret_read = ret_at(s, &s.ret_read, &s.ret_read_pos);
    for &p in &s.ret_lent {
        writes.push((p, None));
        eff.ret_lent.push(p);
    }
    for l in &sum.lends {
        // The root handlers do not change a place of a caller.
        if !acts && l.root == IRoot::Caller {
            continue;
        }
        if s.local_ops && !sum.code_lends.contains(l) {
            continue;
        }
        let root = match l.root {
            IRoot::Param(i) | IRoot::Held(i) => {
                Some(sum.params.get(i as usize).map_or(0, |p| p.root))
            }
            IRoot::Caller => None,
            // A capture is no argument: the value that the call runs.
            IRoot::Capture(_) | IRoot::CaptureHeld(_) | IRoot::CaptureDeep(_) => {
                Some(crate::roots::STORED)
            }
            _ => Some(0),
        };
        let pos = match l.root {
            IRoot::Param(i) => usize::try_from(i).ok(),
            _ => None,
        };
        for p in places(cx, s, l, Base::Args)? {
            writes.push((p, pos));
            eff.lends.push(p);
            // A place of a caller is no argument of the call: no alias
            // check (W0312) compares it.
            if let (Some(root), true) = (root, item || run) {
                let root = if in_env(cx.facts, p) {
                    crate::roots::STORED
                } else {
                    own_env(cx.facts, p, as_given(root))
                };
                cx.facts.call_mut.push((n, p, root));
            }
        }
    }
    if run && !s.results.is_empty() && !s.nested {
        // The value gets a result of another run (`Sigma::results`), and
        // changes its place through its environment.
        let g = given.unwrap_or_else(|| crate::roots::param(0));
        let facts = &*cx.facts;
        let own: Vec<PlaceId> = facts
            .call_mut
            .iter()
            .skip(muts_len)
            .filter(|r| r.2 != g)
            .map(|r| r.1)
            .collect();
        let bad: Vec<_> = s
            .results
            .iter()
            .copied()
            .filter(|&p| {
                own.iter()
                    .any(|&m| at_or_below(facts, p, m) || at_or_below(facts, m, p))
            })
            .map(|p| (n, p, g))
            .collect();
        cx.facts.call_arg.extend(bad);
    }
    kernel::put(cx.facts, n, kernel::call_main(&eff));
    // Stage ALIASRUN: a callee keeps a reference into each place of
    // `kept` across the run. A change of the value that makes such a
    // reference invalid (`may_invalidate`, the rules of W0301) is a change
    // of a place that another argument points into: W0312, with the root
    // `roots::KEPT` for the place of the reference. Only such places get a
    // `call_arg`, so a change that leaves the reference valid (the place of
    // the reference itself, or a stable step) is no error.
    let shared = kind == RunKind::RunShared;
    // Two positions of the run have one place here (`Sigma::twins`).
    if run || shared {
        let mut bad: Vec<(PlaceId, PlaceId)> = Vec::new();
        for &(m, pos) in writes.iter().filter(|w| w.1.is_some()) {
            for &(i, p, q) in &s.twins {
                if (i.is_none() || i == pos)
                    && clashes(cx.facts, (m, p, Clash::Call))
                    && clashes(cx.facts, (m, q, Clash::Call))
                {
                    bad.push((m, q));
                }
            }
        }
        for (m, q) in bad {
            cx.facts.call_arg.push((n, q, crate::roots::KEPT_CALL));
            cx.facts.call_mut.push((n, m, crate::roots::KEPT_CHANGE));
        }
    }
    if (run || shared) && !s.kept.is_empty() {
        // A change through parameter `i` of the value changes a place of
        // position `i` of the run. With the positions known (`by_arg`), a
        // change that is only in the places of other positions is not a
        // change of the value (σ gives each parameter all the places).
        let facts = &*cx.facts;
        let through = |p: PlaceId, pos: Option<usize>| -> bool {
            let (Some(by), Some(i)) = (s.by_arg.as_ref(), pos) else {
                return true;
            };
            let Some(own) = by.get(i) else {
                return true;
            };
            own.iter().any(|&q| at_or_below(facts, p, q))
                || !by.iter().flatten().any(|&q| at_or_below(facts, p, q))
        };
        let writes: Vec<PlaceId> = writes
            .iter()
            .filter(|&&(p, pos)| through(p, pos))
            .map(|&(p, _)| p)
            .collect();
        for &x in &s.kept {
            let bad: Vec<PlaceId> = writes
                .iter()
                .copied()
                .filter(|&m| may_invalidate(cx.facts, m, x))
                .collect();
            if bad.is_empty() {
                continue;
            }
            // A change of what a run of the value gives back (issue #156)
            // is known: it is no change through an op result.
            let from_ret = bad.iter().any(|m| ret_changed.contains(m));
            if !from_ret && through_op_result(sum) {
                kept_refusal();
                continue;
            }
            cx.facts.call_arg.push((n, x, crate::roots::KEPT));
            // A run at the `Main` node of the call has no `call_mut` of the
            // value (the check of the call is there), and a change of what a
            // run gives back has none either: the change gets one with a
            // root of its own.
            cx.facts.call_mut.extend(
                bad.iter()
                    .filter(|m| shared || ret_changed.contains(m))
                    .map(|&m| (n, m, crate::roots::KEPT_CHANGE)),
            );
        }
    }
    if run || shared {
        for &x in &s.lost {
            let facts = &*cx.facts;
            let holds = s
                .cap_helds
                .iter()
                .chain(&s.cap_deeps)
                .flatten()
                .any(|&p| at_or_below(facts, p, x) || at_or_below(facts, x, p));
            if holds {
                cx.facts.call_arg.push((n, x, crate::roots::KEPT));
                cx.facts.call_mut.push((n, x, crate::roots::KEPT_CHANGE));
            }
        }
    }
    if acts {
        op_places(cx, n, sum, s, item)?;
        if !item {
            let facts = &*cx.facts;
            let all = [&facts.mutates_at, &facts.lends_mut, &facts.releases_at];
            for (rows, old) in all.into_iter().zip(old_rows) {
                let new = rows.get(old..).unwrap_or_default();
                cx.hx.op_places.run_changes.extend_from_slice(new);
            }
        }
    }
    self_kept(cx, n, sum, s, item)?;
    if !acts {
        // The root handlers serve the effects of an `on abort` function:
        // no effect leaves the code that aborts, and no clause resumes it.
        return Ok(changed);
    }
    // The effects whose performs are the only aborts of the callee. `None`:
    // the callee can abort in other ways too. Find them one time for the
    // call, not one time for each effect (a ring of n functions has n
    // effects and n aborts in each summary).
    let abort_by: Option<BTreeSet<&String>> = sum
        .aborts
        .iter()
        .map(|a| match a {
            super::summary::Abort::Perform(q) if q.cap == CapIface::Row => Some(&q.effect),
            _ => None,
        })
        .collect();
    // The effects of a summary that is at the node already: the order of its
    // performs and the performs of this summary is not known.
    let mut second = false;
    let from = (n, String::new());
    for (_, c) in (cx.hx.perform_counts.range_mut(from..)).take_while(|((x, _), _)| *x == n) {
        c.after = None;
        second = true;
    }
    for pf in &sum.performs {
        match pf.cap {
            CapIface::Row => {
                cx.facts.escapes_at.push((n, pf.effect.clone()));
                // How many times the callee performs the effect. A second
                // summary at the node that performs it too can perform it
                // again.
                let c = super::clause::SiteCount {
                    once: sum.perform_once.contains(&pf.effect),
                    sure: sum.perform_sure.contains(&pf.effect),
                    twice: sum.perform_twice.contains(&pf.effect),
                    early: sum.perform_early.contains(&pf.effect),
                    twice_early: sum.perform_twice_early.contains(&pf.effect),
                    order: sum.perform_order.get(&pf.effect).cloned(),
                    after: (!second && !sum.perform_loose.contains(&pf.effect)).then(|| {
                        let from = (pf.effect.clone(), String::new());
                        (sum.perform_after.range(from..))
                            .take_while(|(e, _)| *e == pf.effect)
                            .map(|(_, f)| f.clone())
                            .collect()
                    }),
                    abort_by: abort_by.as_ref().map(|by| keep_abort_by(by, &pf.effect)),
                };
                cx.hx
                    .perform_counts
                    .entry((n, pf.effect.clone()))
                    .and_modify(|x| x.add(&c))
                    .or_insert(c);
                if sum.row_only.contains(&pf.effect) {
                    cx.hx.row_only_at.insert((n, pf.effect.clone()));
                }
            }
            // A perform through a captured capability of a local handler:
            // the node runs the clause of the handler (plan stage F16,
            // `clause::call_clauses`); the effect does not leave the body.
            // A capture of a capture of the closure body of the node (stage
            // R0d): the closure body performs through its own capture, so
            // its summary does, and the node that runs it runs the clause.
            CapIface::Cap(k) => {
                let mut maker = false;
                let mut own: Vec<u32> = s
                    .captures
                    .get(k as usize)
                    .into_iter()
                    .flatten()
                    .filter_map(|&q| {
                        super::clause::env_cap_of(cx.p, cx.facts, cx.roots, q)
                            .map(|(_, j)| j)
                            .or_else(|| {
                                let j = super::clause::maker_cap_of(
                                    cx.p, cx.facts, cx.roots, site.body, q,
                                );
                                maker |= j.is_some();
                                j
                            })
                    })
                    .collect();
                // A capture of a capability of the maker (plan stage R0z Z8,
                // part c): its clause runs are `maker` runs (R-DEAD).
                if maker && !own.is_empty() {
                    cx.hx.maker_cap_nodes.insert(n);
                }
                own.sort_unstable();
                own.dedup();
                for j in own {
                    cx.hx.cap_performs.push((n, j, pf.effect.clone()));
                }
            }
        }
    }
    if sum.multi {
        cx.facts.multi_at.push(n);
    }
    if item {
        check_args(cx, n, sum, s, site)?;
    }
    Ok(changed)
}

/// σ of the places `ips` that a reference of the code keeps across a run
/// (`Run::kept`) or an operation (`OpPlaces::kept`), with the handles on the
/// way to the argument of a parameter: a new value of such a handle can free
/// the object that the reference points into (ADR 0003, W0312).
///
/// # Errors
///
/// The errors of σ.
pub(crate) fn kept_places<'p>(
    cx: &mut Cx<'_>,
    s: &Sigma,
    ips: impl IntoIterator<Item = &'p IPlace>,
) -> Result<Vec<PlaceId>, AlphaError> {
    let mut out = Vec::new();
    for x in ips {
        out.extend(places(cx, s, x, Base::Args)?);
        if let IRoot::Param(i) | IRoot::Held(i) = x.root {
            out.extend(s.deps.get(i as usize).into_iter().flatten().copied());
        }
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// The places that the callee at node `n` gives to operations of a handler
/// (`Summary::op_places`).
///
/// A clause that runs at the node can keep a reference into such a place. A
/// place of the callee frame that is gone at a later operation is free at
/// the node (`releases_at`): the clauses run after it, so a clause that
/// reads the reference gets W0301. The frame of a value that a callee runs
/// ends in the call, before the operations of the next run. The body itself
/// changes the places of the interface at the node.
///
/// The places that the callee changes before an operation go to
/// `OpNodes::first`: `crate::factgen::handlers::late_uses` gives a clause
/// that reads a reference into one of them its use after the node.
fn op_places(
    cx: &mut Cx<'_>,
    n: NodeId,
    sum: &Summary,
    s: &Sigma,
    item: bool,
) -> Result<(), AlphaError> {
    let mut given = Vec::new();
    let mut gone = Vec::new();
    for x in &sum.op_places.given {
        let ps = places(cx, s, x, Base::Args)?;
        if !item && matches!(x.root, IRoot::Frame) {
            gone.extend(ps.iter().copied());
        }
        given.extend(ps);
    }
    for x in &sum.op_places.lost {
        let ps = places(cx, s, x, Base::Args)?;
        if matches!(x.root, IRoot::Frame) {
            gone.extend(ps.iter().copied());
        }
        cx.hx.op_places.lost.extend(ps);
    }
    let acts = &sum.op_places.acts;
    cx.hx
        .op_places
        .acts
        .extend(acts.iter().map(|e| (n, e.clone())));
    if !acts.is_empty() {
        cx.hx.op_places.at.push((n, given));
    }
    // The callee keeps references across its operations. A value that a
    // callee runs performs while the callee keeps the places of the run.
    for e in acts {
        let own = sum.op_places.kept.iter().filter(|(x, _)| x == e);
        let mut kept = kept_places(cx, s, own.map(|(_, q)| q))?;
        kept.extend(s.kept.iter().copied());
        cx.hx
            .op_places
            .kept
            .extend(kept.into_iter().map(|q| (n, e.clone(), q)));
        // The run of a value says only which places the callee keeps: it can
        // read each of them.
        let mut read = s.kept.clone();
        for (_, x) in sum.op_places.read.iter().filter(|(x, _)| x == e) {
            read.extend(places(cx, s, x, Base::Args)?);
        }
        cx.hx
            .op_places
            .read
            .extend(read.into_iter().map(|q| (n, e.clone(), q)));
    }
    let mut before = Vec::new();
    for x in &sum.op_places.before {
        before.extend(places(cx, s, x, Base::Args)?);
    }
    let (run_first, op_first) = (sum.op_places.run_first, sum.op_places.op_first.clone());
    if !before.is_empty() || run_first || !op_first.is_empty() {
        cx.hx.op_places.first.push(super::clause::OpFirst {
            node: n,
            before,
            run_first,
            op_first,
        });
    }
    gone.sort();
    gone.dedup();
    cx.facts
        .releases_at
        .extend(gone.into_iter().map(|p| (n, p)));
    Ok(())
}

/// The checks of the arguments of the call at node `n` against the
/// parameters of its callee: a reference argument must point into the
/// stated `in` place of its parameter (`param_in`, `arg_at`, W0203), and the
/// argument of a `@ uniq` parameter must be `@ uniq` (`uniq_param`,
/// `arg_aliased`, W0406).
pub(crate) fn check_args(
    cx: &mut Cx<'_>,
    n: NodeId,
    sum: &Summary,
    s: &Sigma,
    site: &Site<'_>,
) -> R {
    // A by-value argument is the base of the places inside it.
    let mut bases = s.clone();
    for (i, a) in bases.args.iter_mut().enumerate() {
        if a.is_empty() {
            a.clone_from(site.bases.get(i).unwrap_or(&Vec::new()));
        }
    }
    for (i, pi) in sum.params.iter().enumerate() {
        let index = u32::try_from(i).unwrap_or(u32::MAX);
        let mut needs = None;
        if let Some(pl) = &pi.in_place {
            let allowed = places(cx, &bases, pl, Base::Args)?;
            let named = s.args.get(i).cloned().unwrap_or_default();
            if !named.is_empty() {
                cx.facts
                    .param_in
                    .extend(allowed.iter().map(|&d| (n, index, d)));
                cx.facts.arg_at.extend(named.iter().map(|&r| (n, index, r)));
                let texts: Vec<&str> = allowed
                    .iter()
                    .map(|&p| cx.facts.place(p).display.as_str())
                    .collect();
                needs = Some(texts.join(" | "));
            }
        }
        let uniq = sum.uniq_needs.contains(&index);
        if uniq {
            cx.facts.uniq_param.push((n, index));
            if !s.uniq.get(i).copied().unwrap_or(false) {
                cx.facts.arg_aliased.push((n, index));
            }
        }
        if needs.is_some() || uniq {
            let span = site
                .spans
                .get(i)
                .copied()
                .unwrap_or_else(|| cx.facts.node(n).span);
            cx.facts.arg_sites.push(ArgSite {
                node: n,
                index,
                span,
                callee: site.callee.to_string(),
                param: pi.name.clone(),
                needs: needs.unwrap_or_default(),
                via: None,
            });
        }
    }
    Ok(())
}

/// The result of a check.
type R = Result<(), AlphaError>;

/// The part of `by` (the effects whose performs are the only aborts of a
/// callee) that `SiteCount::abort_by` keeps for the count of `effect`: the
/// effect if `by` has it, and one other effect of `by` if there is one.
///
/// The checker uses only two things of the set: it has an effect, and it
/// has an effect other than the effect of the count
/// (`factgen::handlers::aborts_after_run`). This part keeps both, also
/// after `SiteCount::add`. A full copy for each effect of a callee is a
/// time and a size that is quadratic in the number of effects.
fn keep_abort_by(by: &BTreeSet<&String>, effect: &String) -> BTreeSet<String> {
    let own = by.get(effect).map(|&e| e.clone());
    let other = by.iter().find(|&&e| e != effect).map(|&e| e.clone());
    own.into_iter().chain(other).collect()
}

#[cfg(test)]
mod kept_tests {
    #![allow(clippy::unwrap_used)]
    use super::{keep_abort_by, may_invalidate};
    use std::collections::BTreeSet;
    use weft_facts::{FnFacts, RootKind, Step, StepKind};

    /// The part of the aborts of a callee for the count of an effect keeps
    /// the effect and one other effect: the two facts that
    /// `aborts_after_run` uses.
    #[test]
    fn the_abort_part_keeps_the_effect_and_one_other() {
        let names: Vec<String> = ["A", "B", "C"].iter().map(|x| (*x).to_owned()).collect();
        let all: BTreeSet<&String> = names.iter().collect();
        let a = "A".to_owned();
        let d = "D".to_owned();
        let got = keep_abort_by(&all, &a);
        assert_eq!(got.len(), 2);
        assert!(got.contains("A"));
        assert!(got.iter().any(|f| f != "A"));
        let got = keep_abort_by(&all, &d);
        assert_eq!(got.len(), 1);
        assert!(!got.contains("D"));
        let only = BTreeSet::from([&a]);
        assert_eq!(keep_abort_by(&only, &a), BTreeSet::from(["A".to_owned()]));
        assert!(keep_abort_by(&BTreeSet::new(), &a).is_empty());
    }

    const ELEM: Step = Step {
        kind: StepKind::Elem,
        unstable: true,
    };
    const FIELD: Step = Step {
        kind: StepKind::Field { id: 0 },
        unstable: false,
    };

    /// A change of a vector makes a reference into an element invalid
    /// (rule 3 of W0301), and a reference to the vector itself stays valid.
    #[test]
    fn a_change_above_an_unstable_step_makes_the_reference_invalid() {
        let mut f = FnFacts::default();
        let w = f.add_root("w", RootKind::Local);
        let e = f.child(w, ELEM, "[]");
        assert!(may_invalidate(&f, w, e));
        assert!(!may_invalidate(&f, w, w));
        assert!(!may_invalidate(&f, e, w));
    }

    /// A change above a stable step only (a field) leaves the reference
    /// valid, and a place of another root is never invalid.
    #[test]
    fn stable_steps_and_other_roots_keep_the_reference_valid() {
        let mut f = FnFacts::default();
        let w = f.add_root("w", RootKind::Local);
        let x = f.add_root("x", RootKind::Local);
        let fld = f.child(w, FIELD, ".a");
        let xe = f.child(x, ELEM, "[]");
        assert!(!may_invalidate(&f, w, fld));
        assert!(!may_invalidate(&f, w, xe));
    }

    /// A reference below a wildcard step is invalid after a change that
    /// overlaps the base of the wildcard.
    #[test]
    fn a_wildcard_reference_is_invalid_after_a_change_of_its_base() {
        let mut f = FnFacts::default();
        let w = f.add_root("w", RootKind::Local);
        let wild = f.wildcard(w);
        let e = f.child(w, ELEM, "[]");
        assert!(may_invalidate(&f, e, wild));
        assert!(may_invalidate(&f, w, wild));
    }
}
