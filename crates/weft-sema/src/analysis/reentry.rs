//! The re-entrant parameter of a recursive higher-order function (plan stage
//! R0z C10, R-SELF).
//!
//! The self form is a function item `Y` that gives the code of its function
//! parameter `i` a closure `g`, and `g` calls `Y` again with the same value:
//!
//! ```text
//! fn y(f: fn(fn())) { f(|| y(f)) }
//! ```
//!
//! On main the run node `f(g)` notes `transfer::NESTED_TASK_RUN`: the worst
//! way of the code of a caller makes the self call in `g` a task of an item
//! slot, and the node has no nested slot for it. This module lets that node
//! go without the note, but only for the strict form of `self_code`. Then
//! the parameter is re-entrant (part `reentry` of the summary of `Y`), and
//! each call of `Y` must give it an inert value (`reentry_args`). Each
//! other form keeps the note of main.
//!
//! The skip is a marker note ([`super::clause::SELF_FORM`]). It counts only
//! if the program has no other reason (R-SELF-ALONE,
//! [`super::clause::alone`]); else each reader gets the note of main.

use std::cell::{Cell, RefCell};
use std::collections::BTreeSet;

use weft_ir::{
    BodyId, BodyKind, Callee, CaptureMode, ClosureId, FieldIdx, FnId, LocalId, LocalKind, Operand,
    Place, Program, Proj, Rvalue, StmtKind, TermKind, Ty, TyId, TyTable, UnwindAction,
};

use super::domain::FnVal;
use super::summary::{IRoot, Summary};
use super::transfer::{Cx, Given, Run0};

/// The self form of a run node: the closure `closure` that the node gives
/// to the value of parameter `param` of the function item `item` calls
/// `item` again with the value of capture `capture`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct SelfCode {
    /// The function item of the root body of the node.
    pub item: FnId,
    /// The parameter whose value the node runs.
    pub param: u32,
    /// The closure that the node gives to that value.
    pub closure: ClosureId,
    /// The capture of the closure that holds the value of the parameter.
    pub capture: u32,
}

/// The counts of the decisions of this module since the last
/// [`reset_self_counts`]. The unit tests read them: the use side and the
/// definition side note the same reason text.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct SelfCounts {
    /// Run nodes of the self form that had no note (the definition side).
    pub skips: usize,
    /// Calls of a function with a re-entrant parameter that are the self
    /// call of a closure of the self form (rule A of the use side).
    pub self_calls: usize,
    /// Calls of such a function whose value is inert (rule B).
    pub inert: usize,
    /// Calls of such a function whose value is not inert: they note the
    /// reason of main (R-SELF-VALUE).
    pub values: usize,
    /// Uses of such a function as a value: they note the reason of main
    /// (R-SELF-ESCAPE).
    pub escapes: usize,
}

thread_local! {
    /// The re-entrant parameters that the run nodes of the emit of now found,
    /// by the function item ([`note_skip`], [`take_reentry`]).
    static NOTES: RefCell<BTreeSet<(FnId, u32)>> = const { RefCell::new(BTreeSet::new()) };
    /// The self forms that the run nodes of the fixpoint of now found
    /// ([`is_self_call`]).
    static FORMS: RefCell<BTreeSet<SelfCode>> = const { RefCell::new(BTreeSet::new()) };
    /// The counts of [`SelfCounts`].
    static COUNTS: Cell<SelfCounts> = const {
        Cell::new(SelfCounts {
            skips: 0,
            self_calls: 0,
            inert: 0,
            values: 0,
            escapes: 0,
        })
    };
}

/// Clears the re-entrant parameters of `note_skip`. The fixpoint of the
/// summaries calls it before each emit of a component.
pub fn clear_notes() {
    NOTES.with(|n| n.borrow_mut().clear());
}

/// Clears the notes and the self forms. The fixpoint of the summaries
/// calls it at its start: a self form of another run of the fixpoint (or of
/// another program) never counts.
pub fn clear_forms() {
    clear_notes();
    FORMS.with(|f| f.borrow_mut().clear());
}

/// The re-entrant parameters of function `f` that the emit of now found. It
/// removes them; the entries of other functions stay until the next clear.
pub fn take_reentry(f: FnId) -> BTreeSet<u32> {
    NOTES.with(|n| {
        let mut n = n.borrow_mut();
        let mine: BTreeSet<(FnId, u32)> = n.iter().filter(|(g, _)| *g == f).copied().collect();
        for x in &mine {
            n.remove(x);
        }
        mine.into_iter().map(|(_, i)| i).collect()
    })
}

/// The counts since the last [`reset_self_counts`].
pub fn self_counts() -> SelfCounts {
    COUNTS.with(Cell::get)
}

/// Sets each count of [`SelfCounts`] to zero.
pub fn reset_self_counts() {
    COUNTS.with(|c| c.set(SelfCounts::default()));
}

/// Adds one to a count.
fn count(f: impl FnOnce(&mut SelfCounts)) {
    COUNTS.with(|c| {
        let mut x = c.get();
        f(&mut x);
        c.set(x);
    });
}

/// Notes the reason of main ([`super::transfer::NESTED_TASK_RUN`]).
fn note_main() {
    super::clause::note_pending(crate::factgen::Unsupported {
        group: crate::irbuild::scope::Group::C,
        reason: super::transfer::NESTED_TASK_RUN.to_string(),
    });
}

/// The self form of the application of the closure `g` to the code `fv` at
/// run node `r`, or `None`. `callee` is the operand of the code in body
/// `cb`. Each condition is a test of the IR or of a value set; no one of
/// them reads how a task runs:
///
/// - R-SELF-NOHANDLER: no handler of the program can resume more than
///   once, and the bodies of `Y` have no `handle` (`sim.run` and
///   `with_timeout` make none). So no copy of a callee or of a continuation
///   applies. A program with a `handle` needs plain values at each call
///   (rule P of [`reentry_args`], issue #165): then no task runs in the
///   recursion, and a clause of a handler runs on the task of the call.
/// - R-SELF-ONCE: the program has no `once` closure. The facts do not
///   bound the runs of a `once` value in each form (the form of two levels
///   of issue #78 loses its W0502 in scope), so a program with a self form
///   and a `once` value elsewhere keeps the pending note and the verdict of
///   main. A later stage that counts the runs of each value (ONCE) can
///   remove this condition.
/// - R-SELF-ROOT: the node is in the root body of the function item `Y`,
///   not in a cycle of it. So no task of `Y` is active at the node.
/// - R-SELF-PLAIN: parameter `i` has a function type that gives the body no
///   reference ([`super::transfer::plain_param`]); each other parameter and
///   the result have no reference and no function value; `Y` has no type
///   parameter.
/// - R-SELF-ONE: the code is exactly `Param(i)`, at depth 0, with one
///   argument whose value is exactly `g`, and that argument reaches no other
///   value than `g` and `Param(i)`. `g` is made in the body of the node, it
///   is not `once`, and its literal goes into one local whose one read is
///   the node ([`super::transfer::one_flow`]): the argument of the node is
///   that local itself, with no projection ([`direct_arg`]). A closure that
///   goes to the node through a field, an element or another local keeps
///   the note of main.
/// - R-SELF-CAP: each capture of `g` is `Kept`. Exactly one capture, `k`,
///   holds the local of parameter `i` (no projection); each other capture
///   has no reference and no function value.
/// - R-SELF-CALL and R-SELF-RO: [`self_call_body`].
/// - R-SELF-RO (the summary): the summary of `g` rebinds, moves and
///   changes after a rebind no capture, and it changes, puts or stores into
///   no place but a place below the value of capture `k` (the environment of
///   the code, which `Y` gives to that code: the code is a value of a
///   caller, and the caller checks it).
/// - R-SELF-QUIET: the summary of `g` has one run (the run of capture `k`),
///   and the summaries of `g` and of `Y` (of now) are quiet ([`quiet`]).
pub(super) fn self_code(
    cx: &mut Cx<'_>,
    r: Run0<'_>,
    fv: &FnVal,
    g: &FnVal,
    (callee, cb): (&Operand, BodyId),
    given: Given<'_>,
    depth: usize,
) -> Option<SelfCode> {
    let (FnVal::Param(i), FnVal::Closure(c), Given::Args(args), 0, None) =
        (fv, g, given, depth, r.op)
    else {
        return None;
    };
    let (i, c) = (*i, *c);
    let p = cx.p;
    // R-SELF-NOHANDLER (issue #165: only the bodies of `Y`): no `handle` in
    // the bodies of `Y`, and no handler of the program can resume more than
    // once. The use side then needs plain values (rule P of
    // [`reentry_args`]) if the program has a `handle`.
    if p.handlers.iter().any(|h| h.multi) {
        return None;
    }
    // R-SELF-ONCE.
    if p.closures.iter().any(|d| d.once) {
        return None;
    }
    // R-SELF-ROOT.
    let BodyKind::Fn(item) = p.body(r.body)?.kind else {
        return None;
    };
    if cb != r.body || cx.cycles.has(r.body, r.block) {
        return None;
    }
    let decl = p.fns.get(item.index())?;
    if decl.body != Some(r.body) || decl.generics != 0 || decl.intrinsic.is_some() {
        return None;
    }
    if !p.handlers.is_empty() {
        let mut mine = crate::factgen::instantiate::inner_bodies(p, r.body);
        mine.push(r.body);
        if p.handlers.iter().any(|h| mine.contains(&h.site)) {
            return None;
        }
    }
    // R-SELF-PLAIN.
    let pt = *decl.params.get(i as usize)?;
    if !matches!(cx.tys.try_get(pt), Some(Ty::Fn(_))) || !super::transfer::plain_param(cx.tys, pt) {
        return None;
    }
    let data = |tys: &TyTable, t: TyId| {
        super::transfer::ref_free(tys, t) && !crate::props::ir_has_fns(tys, t)
    };
    let others = decl
        .params
        .iter()
        .enumerate()
        .filter(|(j, _)| *j != i as usize)
        .all(|(_, &t)| data(cx.tys, t));
    if !others || !data(cx.tys, decl.ret) {
        return None;
    }
    // R-SELF-ONE.
    let code = super::transfer::operand(cx, cb, r.st, callee)
        .ok()?
        .flat()
        .fns;
    if code != BTreeSet::from([FnVal::Param(i)]) {
        return None;
    }
    let [arg] = args else {
        return None;
    };
    let value = super::transfer::operand(cx, cb, r.st, arg).ok()?.flat().fns;
    if value != BTreeSet::from([FnVal::Closure(c)]) {
        return None;
    }
    let reach = super::transfer::reach_fns(cx, cb, r.st, arg).ok()?;
    if !reach
        .iter()
        .all(|v| *v == FnVal::Closure(c) || *v == FnVal::Param(i))
    {
        return None;
    }
    let cdecl = p.closures.get(c.index())?;
    if cdecl.maker != r.body || cdecl.once || !super::transfer::one_flow(p, r.body, c, None) {
        return None;
    }
    // R-SELF-ONE (review round 1 of the stage, d01, d02, d09, d10): the one
    // read of the local of the literal is the argument of the node itself,
    // not a field, an element or a copy that then goes to the node.
    if !direct_arg(p, r.body, c, arg) {
        return None;
    }
    // R-SELF-CAP.
    let body = p.body(r.body)?;
    let param_local = *body.params.get(i as usize)?;
    if body.local_kind(param_local) != Some(LocalKind::Param(i)) {
        return None;
    }
    let mut capture = None;
    for (k, cap) in cdecl.captures.iter().enumerate() {
        if cap.mode != CaptureMode::Kept {
            return None;
        }
        let k = u32::try_from(k).ok()?;
        if cap.source.proj.is_empty() && cap.source.local == param_local {
            if capture.is_some() {
                return None;
            }
            capture = Some(k);
            continue;
        }
        let t = crate::factgen::alpha::capture_ty(p, cx.tys, c, k)?;
        if !data(cx.tys, t) {
            return None;
        }
    }
    let capture = capture?;
    // R-SELF-CALL and R-SELF-RO of the body.
    if !self_call_body(p, cdecl.body, item, i, capture) {
        return None;
    }
    // R-SELF-RO of the summary, R-SELF-QUIET.
    let gs = cx.sums.closure(c).ok()?;
    let ys = cx.sums.get(item).ok()?;
    let one_run = matches!(gs.runs.as_slice(), [run] if run.capture && run.param == capture);
    if !one_run || !read_only(gs, capture) || !quiet(gs) || !quiet(ys) {
        return None;
    }
    Some(SelfCode {
        item,
        param: i,
        closure: c,
        capture,
    })
}

/// True if the summary `s` starts no task in a scope of a maker, performs
/// only operations of `Async`, waits at none, resumes at most once, runs no
/// code that it does not know, and gives a task no effect but `Async`
/// (R-SELF-QUIET). The worst way of the code of a caller gives a task
/// `Async` (part `task_effects`): in a program with no `handle` the runtime
/// handles it, and in a program with a `handle` each call has plain values
/// (rule P of [`reentry_args`]), so no such task runs.
fn quiet(s: &Summary) -> bool {
    s.tasks.is_empty()
        && s.performs.iter().all(|pf| pf.effect == "Async")
        && s.waits.is_empty()
        && !s.multi
        && !s.unknown_multi
        && !s.unknown_runs
        && s.task_effects.iter().all(|e| e == "Async")
}

/// True if the root `root` is below the value of capture `k`: the value
/// that it holds, and what the references there point into.
const fn below_capture(root: &IRoot, k: u32) -> bool {
    matches!(root, IRoot::CaptureHeld(j) | IRoot::CaptureDeep(j) if *j == k)
}

/// True if the summary `s` of the closure of a self form writes no capture
/// (R-SELF-RO): no rebind, no move, no late change, and each change, put
/// and store is below the value of capture `k` (the code of the caller,
/// [`below_capture`]).
fn read_only(s: &Summary, k: u32) -> bool {
    s.rebinds.is_empty()
        && s.moves.is_empty()
        && s.late_muts.is_empty()
        && s.stores.is_empty()
        && s.muts.iter().all(|(q, _)| below_capture(&q.root, k))
        && s.puts.iter().all(|(q, _)| below_capture(&q.root, k))
        && s.put_fns.iter().all(|(q, _)| below_capture(&q.root, k))
}

/// True if the body `b` of the closure of a self form calls `item` one time
/// and does nothing else that can matter (R-SELF-CALL), and writes no place
/// of its environment (R-SELF-RO):
///
/// - no body is inside it, and its blocks that are not cleanup blocks have
///   no cycle;
/// - each terminator of such a block is `Goto`, `Switch`, `Return`,
///   `Unreachable`, or the one `Call` of `item` with no type argument; a
///   cleanup block ends with `Goto` or `UnwindExit`;
/// - argument `i` of the call is a copy of field `k` of the environment,
///   and the body names that field nowhere else;
/// - no statement assigns, drops, consumes, uninitializes, finishes or
///   borrows a place of the environment, no operand moves one, and no
///   terminator writes one.
fn self_call_body(p: &Program, b: BodyId, item: FnId, i: u32, k: u32) -> bool {
    use crate::factgen::instantiate::{body_places, inner_bodies};
    let Some(bd) = p.body(b) else {
        return false;
    };
    if !matches!(bd.kind, BodyKind::Closure(_)) || !inner_bodies(p, b).is_empty() {
        return false;
    }
    let envs: Vec<LocalId> = (0..bd.locals.len())
        .filter_map(|x| u32::try_from(x).ok().map(LocalId))
        .filter(|&l| bd.local_kind(l) == Some(LocalKind::Env))
        .collect();
    let [env] = envs.as_slice() else {
        return false;
    };
    let env = *env;
    let env_k = Place {
        local: env,
        proj: vec![Proj::Field(FieldIdx(k))],
    };
    let moves_env = |o: &Operand| matches!(o, Operand::Move(q) if q.local == env);
    let mut calls = 0usize;
    for blk in &bd.blocks {
        for st in &blk.stmts {
            let ok = match &st.kind {
                StmtKind::Assign(q, rv) => {
                    q.local != env
                        && !matches!(rv, Rvalue::Ref(x) if x.local == env)
                        && !super::transfer::rvalue_operands(rv)
                            .into_iter()
                            .any(moves_env)
                }
                StmtKind::Drop(q)
                | StmtKind::Consume(q)
                | StmtKind::Uninit(q)
                | StmtKind::UnwindValue(q, _) => q.local != env,
                StmtKind::Bounds(_, o) => !moves_env(o),
                StmtKind::Print(os) => !os.iter().any(moves_env),
                StmtKind::Live(_)
                | StmtKind::Dead(_)
                | StmtKind::Mention(_)
                | StmtKind::UnwindKont(_) => true,
            };
            if !ok {
                return false;
            }
        }
        let t = &blk.term.kind;
        if t.dest().is_some_and(|q| q.local == env) {
            return false;
        }
        if blk.cleanup {
            if !matches!(t, TermKind::Goto(_) | TermKind::UnwindExit) {
                return false;
            }
            continue;
        }
        match t {
            TermKind::Goto(_) | TermKind::Return | TermKind::Unreachable => {}
            TermKind::Switch { on, .. } => {
                if moves_env(on) {
                    return false;
                }
            }
            TermKind::Call {
                callee: Callee::Fn(f, targs),
                args,
                ..
            } if *f == item && targs.is_empty() => {
                calls += 1;
                if args.get(i as usize) != Some(&Operand::Copy(env_k.clone()))
                    || args.iter().any(moves_env)
                {
                    return false;
                }
            }
            _ => return false,
        }
    }
    let names_k = body_places(bd)
        .iter()
        .filter(|q| q.local == env && q.proj.first() == Some(&Proj::Field(FieldIdx(k))))
        .count();
    calls == 1 && names_k == 1 && acyclic(bd)
}

/// True if the blocks of body `bd` that are not cleanup blocks have no
/// cycle.
fn acyclic(bd: &weft_ir::Body) -> bool {
    // 0: not seen, 1: on the path, 2: done.
    let mut mark = vec![0u8; bd.blocks.len()];
    let mut work: Vec<(usize, usize)> = vec![(bd.entry.index(), 0)];
    if let Some(m) = mark.get_mut(bd.entry.index()) {
        *m = 1;
    }
    while let Some(&mut (v, ref mut next)) = work.last_mut() {
        let succ: Vec<usize> = bd
            .blocks
            .get(v)
            .filter(|b| !b.cleanup)
            .map(|b| {
                b.term
                    .kind
                    .normal_successors()
                    .iter()
                    .map(|s| s.index())
                    .collect()
            })
            .unwrap_or_default();
        if let Some(&w) = succ.get(*next) {
            *next += 1;
            match mark.get(w).copied() {
                Some(1) => return false,
                Some(0) => {
                    if let Some(m) = mark.get_mut(w) {
                        *m = 1;
                    }
                    work.push((w, 0));
                }
                _ => {}
            }
            continue;
        }
        if let Some(m) = mark.get_mut(v) {
            *m = 2;
        }
        work.pop();
    }
    true
}

/// True if the run `run` of depth `depth` with the values `fns` is the run
/// of the self form `code`: the closure runs the value of the parameter
/// again, through its capture.
pub(super) fn self_run(
    code: Option<&SelfCode>,
    depth: usize,
    run: &super::summary::Run,
    fns: &BTreeSet<FnVal>,
) -> bool {
    code.is_some_and(|c| {
        depth == 1
            && run.capture
            && run.param == c.capture
            && *fns == BTreeSet::from([FnVal::Param(c.param)])
    })
}

/// Notes the run of the self form `code` in place of the note of main: the
/// marker of R-SELF-ALONE, the re-entrant parameter, and the self form.
pub(super) fn note_skip(code: &SelfCode) {
    super::clause::note_pending(crate::factgen::Unsupported {
        group: crate::irbuild::scope::Group::C,
        reason: super::clause::SELF_FORM.to_string(),
    });
    NOTES.with(|n| n.borrow_mut().insert((code.item, code.param)));
    FORMS.with(|f| f.borrow_mut().insert(*code));
    count(|c| c.skips += 1);
}

/// The use side: a call in body `body` of the function item `f` with the
/// summary `summary` and the arguments `args`, in state `st`.
///
/// For each re-entrant parameter `i` of `f` the call needs one of these,
/// else it notes the reason of main (R-SELF-VALUE):
///
/// - (A) the call is the self call of the closure of a self form of `f`
///   that a run node of this fixpoint found ([`is_self_call`]);
/// - (B) argument `i` reaches at least one function value, and each one is
///   inert ([`inert_value`]);
/// - (P) in a program with a `handle`, in place of (B): argument `i`
///   reaches at least one function value, and each one runs as plain code
///   at the node ([`plain_value`], issue #165).
///
/// An error of the value sets is a note too.
pub(super) fn reentry_args(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &super::domain::State,
    f: FnId,
    summary: &Summary,
    args: &[Operand],
) {
    for &i in &summary.reentry {
        if is_self_call(cx.p, body, f, i, args) {
            count(|c| c.self_calls += 1);
            continue;
        }
        // Rule P (issue #165): a program with a `handle` needs values that
        // run as plain code at the node ([`plain_value`]). Then no task runs
        // in the recursion, and a clause of a handler runs on the task of
        // the call. Else inert values (rule B).
        let handles = !cx.p.handlers.is_empty();
        let inert = args.get(i as usize).is_some_and(|a| {
            super::transfer::reach_fns(cx, body, st, a).is_ok_and(|vs| {
                !vs.is_empty()
                    && vs.iter().all(|v| {
                        if handles {
                            plain_value(cx, summary, i, v)
                        } else {
                            inert_value(cx, v)
                        }
                    })
            })
        });
        if inert {
            count(|c| c.inert += 1);
        } else {
            count(|c| c.values += 1);
            note_main();
        }
    }
}

/// True if a call of `f` in body `body` with the arguments `args` is the
/// self call of a self form of `f` for parameter `i` (rule A of
/// [`reentry_args`]): `body` is the body of the closure of a self form that
/// a run node of this fixpoint found, and argument `i` is a copy of the
/// capture of that form.
fn is_self_call(p: &Program, body: BodyId, f: FnId, i: u32, args: &[Operand]) -> bool {
    let Some((c, _)) = p.closure_of(body) else {
        return false;
    };
    let Some(bd) = p.body(body) else {
        return false;
    };
    FORMS.with(|forms| {
        forms.borrow().iter().any(|form| {
            form.item == f
                && form.param == i
                && form.closure == c
                && args.get(i as usize).is_some_and(|a| match a {
                    Operand::Copy(q) => {
                        bd.local_kind(q.local) == Some(LocalKind::Env)
                            && q.proj == [Proj::Field(FieldIdx(form.capture))]
                    }
                    _ => false,
                })
        })
    })
}

/// True if the function value `v` of the re-entrant parameter `i` of a
/// callee with the summary `summary` runs as plain code at the node (rule P
/// of [`reentry_args`], issue #165; fail-closed):
///
/// - the run of parameter `i` in `summary` is no task, or each task of it
///   comes from code of the value itself (`Run::self_via`), with no code of
///   a caller that resumes more than once before it (`Run::after`); so the
///   node runs `v` as plain code where `v` runs its arguments so
///   (`transfer::self_plain`);
/// - `v` is a closure that is not `once` and captures only the capability
///   of a handler (`Cap`), or a function item with a body in the IR and no
///   re-entrant parameter;
/// - its summary is inert ([`inert_summary`]: the facts of the caller do
///   not see the accesses of the value in the recursion), and it runs its
///   arguments as plain code (`transfer::plain_code`).
pub(super) fn plain_value(cx: &Cx<'_>, summary: &Summary, i: u32, v: &FnVal) -> bool {
    let p = cx.p;
    let run_ok = summary
        .runs
        .iter()
        .filter(|r| !r.capture && !r.result && r.param == i)
        .all(|r| !r.task || (r.self_via && r.after.is_empty()));
    if !run_ok {
        return false;
    }
    let sum = match v {
        FnVal::Closure(c) => {
            let Some(d) = p.closures.get(c.index()) else {
                return false;
            };
            // Only the capability of a handler: the facts of the caller do
            // not see the accesses of the value in the recursion (the
            // summary oracle finds a read of a capture there).
            if d.once || d.captures.iter().any(|cap| cap.mode != CaptureMode::Cap) {
                return false;
            }
            match cx.sums.closure(*c) {
                Ok(s) => s,
                Err(_) => return false,
            }
        }
        FnVal::Item(f, _) => {
            let Some(d) = p.fns.get(f.index()) else {
                return false;
            };
            if d.intrinsic.is_some() || d.body.and_then(|b| p.body(b)).is_none() {
                return false;
            }
            match cx.sums.get(*f) {
                Ok(s) if s.reentry.is_empty() => s,
                _ => return false,
            }
        }
        FnVal::Made(_, _)
        | FnVal::Param(_)
        | FnVal::ParamResult(_)
        | FnVal::Capture(_)
        | FnVal::CaptureResult(_)
        | FnVal::Unknown => return false,
    };
    inert_summary(sum) && super::transfer::plain_code(cx, v)
}

/// True if the function value `v` is inert (fail-closed: each case that is
/// not here is not inert):
///
/// - a closure with no capture (in each mode, also `Cap` and `Kont`) that
///   is not `once` and has a summary;
/// - a function item with a body in the IR (not extern, not an intrinsic),
///   with a summary and no re-entrant parameter;
///
/// and its summary changes, lends, puts and stores nothing, rebinds and
/// moves nothing, starts no task in a scope of a maker, performs only
/// operations of `Async`, waits at none, resumes at most once, runs no code
/// that it does not know, changes no place of a caller, pins no task, gives
/// no effect to a task, holds no `rc` object across an operation of a
/// caller, reads only places of its own
/// parameters or of a caller, and runs only its own parameters, each one as
/// code that it knows.
///
/// A value with no capture names only its own frame, its parameters and the
/// items that it calls; the summary removes each way to reach a place of a
/// caller through them, each way to keep its argument after it returns, and
/// each code that the analysis does not know.
pub(super) fn inert_value(cx: &Cx<'_>, v: &FnVal) -> bool {
    let p = cx.p;
    let sum = match v {
        FnVal::Closure(c) => {
            let Some(d) = p.closures.get(c.index()) else {
                return false;
            };
            if !d.captures.is_empty() || d.once {
                return false;
            }
            match cx.sums.closure(*c) {
                Ok(s) => s,
                Err(_) => return false,
            }
        }
        FnVal::Item(f, _) => {
            let Some(d) = p.fns.get(f.index()) else {
                return false;
            };
            if d.intrinsic.is_some() || d.body.and_then(|b| p.body(b)).is_none() {
                return false;
            }
            match cx.sums.get(*f) {
                Ok(s) if s.reentry.is_empty() => s,
                _ => return false,
            }
        }
        FnVal::Made(_, _)
        | FnVal::Param(_)
        | FnVal::ParamResult(_)
        | FnVal::Capture(_)
        | FnVal::CaptureResult(_)
        | FnVal::Unknown => return false,
    };
    inert_summary(sum)
}

/// The test of the summary of [`inert_value`].
///
/// The parts `gives_frame` and `row_refs` (a place of the frame that a
/// clause of a local handler can get, an `rc` object across a `multi`
/// operation) are for a program with a `handle`. Rule B applies only in a
/// program with no `handle` (a program with one uses rule P,
/// [`plain_value`]), so the test reads only the groups of
/// `row_refs` (none), and not `gives_frame` (a spawn gives the frame to the
/// runtime).
fn inert_summary(s: &Summary) -> bool {
    let own = |r: &IRoot| matches!(r, IRoot::Param(_) | IRoot::Held(_));
    s.muts.is_empty()
        && s.row_muts.is_empty()
        && s.lends.is_empty()
        && s.code_lends.is_empty()
        && s.puts.is_empty()
        && s.put_fns.is_empty()
        && s.stores.is_empty()
        && s.rebinds.is_empty()
        && s.late_muts.is_empty()
        && s.moves.is_empty()
        && s.uses.is_empty()
        && s.tasks.is_empty()
        && s.waits.is_empty()
        && s.task_effects.is_empty()
        && s.performs.iter().all(|pf| pf.effect == "Async")
        && !s.multi
        && !s.unknown_multi
        && !s.unknown_runs
        && !s.caller_muts
        && !s.caller_reads
        && !s.pins
        && match &s.row_refs {
            super::summary::RowRefs::Unset => true,
            super::summary::RowRefs::Groups { groups, .. } => groups.is_empty(),
            super::summary::RowRefs::Any => false,
        }
        && s.reads
            .iter()
            .all(|q| own(&q.root) || q.root == IRoot::Caller)
        && s.frees.iter().all(|q| own(&q.root))
        && s.runs
            .iter()
            .all(|r| !r.capture && !r.result && !r.how.foreign && !r.how.no_body && !r.via_only)
}

/// R-SELF-ESCAPE: notes the reason of main for each use of a function item
/// of `reentrant` as a value in a body of `p`.
///
/// A use is a `Const::Fn` operand of a statement or a terminator (also the
/// callee value of a call), or an `on abort` action. So each run of such an
/// item is a direct call, which `reentry_args` checks.
pub fn escape_scan(p: &Program, reentrant: &BTreeSet<FnId>) {
    if reentrant.is_empty() {
        return;
    }
    let hit = |o: &Operand| matches!(o, Operand::Const(weft_ir::Const::Fn(f, _)) if reentrant.contains(f));
    let mut found = false;
    for b in &p.bodies {
        for blk in &b.blocks {
            for st in &blk.stmts {
                found |= match &st.kind {
                    StmtKind::Assign(_, rv) => {
                        super::transfer::rvalue_operands(rv).into_iter().any(hit)
                    }
                    StmtKind::Bounds(_, o) => hit(o),
                    StmtKind::Print(os) => os.iter().any(hit),
                    StmtKind::UnwindValue(_, UnwindAction::OnAbort(f)) => reentrant.contains(f),
                    _ => false,
                };
            }
            found |= term_operands(&blk.term.kind).into_iter().any(hit);
        }
    }
    if found {
        count(|c| c.escapes += 1);
        note_main();
    }
}

/// Each operand of terminator `t`.
fn term_operands(t: &TermKind) -> Vec<&Operand> {
    match t {
        TermKind::Call { callee, args, .. } => {
            let mut out: Vec<&Operand> = args.iter().collect();
            if let Callee::Value(o) = callee {
                out.push(o);
            }
            out
        }
        TermKind::Switch { on, .. } => vec![on],
        TermKind::Perform { args, .. } => args.iter().collect(),
        TermKind::Resume { arg, .. } => vec![arg],
        TermKind::Spawn { scope, task, .. } => vec![scope, task],
        TermKind::Join { task, .. } | TermKind::Detach { task, .. } => vec![task],
        TermKind::Fork { branches, .. } => branches.iter().collect(),
        TermKind::Assert { cond, .. } => vec![cond],
        TermKind::Goto(_)
        | TermKind::Return
        | TermKind::UnwindExit
        | TermKind::Unreachable
        | TermKind::Handle { .. }
        | TermKind::Scope { .. }
        | TermKind::ScopeWait { .. }
        | TermKind::IterNext { .. } => Vec::new(),
    }
}

/// True if the operand `arg` reads the local that the literal of closure `c`
/// goes into in body `body`, with no projection (R-SELF-ONE). The literal
/// goes into exactly one local of `body` with no projection.
///
/// With [`super::transfer::one_flow`] this makes the node the one read of
/// the closure value: no field, no element and no copy holds it, so `Y` can
/// run `g` only at the node (invariant I1 of the design).
fn direct_arg(p: &Program, body: BodyId, c: ClosureId, arg: &Operand) -> bool {
    let Some(b) = p.body(body) else {
        return false;
    };
    let mut made = Vec::new();
    for blk in &b.blocks {
        for st in &blk.stmts {
            if let StmtKind::Assign(q, Rvalue::Aggregate(weft_ir::AggKind::Closure(x), _)) =
                &st.kind
            {
                if *x == c {
                    made.push(q);
                }
            }
        }
    }
    let ([dest], Some(read)) = (made.as_slice(), arg.place()) else {
        return false;
    };
    dest.proj.is_empty() && read.proj.is_empty() && read.local == dest.local
}
