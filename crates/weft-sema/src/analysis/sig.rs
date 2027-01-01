//! Summaries from signatures (`docs/ir.md` 6.7, plan stage F5).
//!
//! [`from_signature`] gives the summary of a function whose signature states
//! what it does: an extern function (of the prelude or of the program), or a
//! function with a stated row. The summary has:
//!
//! - `muts`: the `mut` places of the row, of a reference parameter, of a
//!   receiver `self`, or of a by-value parameter that holds references;
//! - `reads`: the places of each argument;
//! - `performs` and `aborts`: each effect of the row, through the
//!   capability that a caller gives; `raises` is an abort too;
//! - `lends`: the places of each argument, if an operation of an effect of
//!   the row takes a reference (a clause of a caller can change them);
//! - `ret`: the stated places of the result, and the places that flow from
//!   the arguments into a result with no stated place;
//! - `stores`: a reference parameter that the row changes gets the held
//!   references of the other arguments, and a reference into another
//!   argument only where its type can hold one (R3RT6, checked at the run
//!   node with the types of the call); the referents of the references that
//!   a parameter holds (also a by-value parameter) get them too, if the row
//!   changes them (hole H-C, `super::apply::stores`);
//! - `drops`, `holds`, `uniq_needs` and `only_self` as the signature states
//!   them.
//!
//! The signature of a function with a body also has the parts that the old
//! inference gives (`drops`, `holds`, `raises`). From stage F6 the fixpoint
//! of `super::callgraph` gives them from the body ([`Inferred`]). A function
//! with no summary of its body (no IR, or a body that the fact generator
//! does not support) gets [`from_declaration`] (stage R0b): the worst case
//! of its declaration. It never reads the parts of the old inference. A
//! signature of an extern function with a part that a summary cannot carry
//! yet (a task of the runtime) gives an error: the program stays with the
//! old pipeline.
//!
//! [`build`] gives the summary of a function with no stated row from its
//! signature and the parts that its body gives, and [`to_effect_sig`]
//! projects a summary onto the `EffectSig` of today (`docs/ir.md` 6.8).

use std::collections::{BTreeMap, BTreeSet};

use weft_ir::{FnDecl, Ty, TyId, TyTable};

use super::summary::{
    Abort, CapIface, Flow, IPlace, IRoot, IStep, ParamIface, Perform, Ret, RetFn, Run, Store,
    Summary,
};
use crate::program::{EffectSig, FnSig, SigPlace, SigRoot, SigStep};
use crate::props::ir_props;
use crate::roots;

/// True if a value of type `t` is a reference.
pub fn is_ref(tys: &TyTable, t: TyId) -> bool {
    matches!(tys.try_get(t), Some(Ty::Ref(_)))
}

/// True if a value of type `t` can hold a reference. A type parameter does
/// not count (`Program::ty_holds_refs`).
pub fn holds_refs(tys: &TyTable, t: TyId) -> bool {
    ir_props(tys, t).holds_refs
}

/// True if a by-value parameter of type `t` holds references that point
/// into places of a caller: not a reference, not a function value, and its
/// type can hold a reference (`Lower::byval_refs`).
pub fn byval_refs(tys: &TyTable, t: TyId) -> bool {
    !is_ref(tys, t) && !matches!(tys.try_get(t), Some(Ty::Fn(_))) && holds_refs(tys, t)
}

/// The number of reference types in type `t`. A definition with a reference
/// in a part of its own (`enum E { A(&u64) }`) counts as one more: the type
/// does not name that reference (hole hunt round 27).
fn count_refs(tys: &TyTable, t: TyId, depth: usize) -> usize {
    if depth > 32 {
        return 1;
    }
    let deep = |x: &TyId| count_refs(tys, *x, depth + 1);
    match tys.try_get(t) {
        Some(Ty::Ref(x)) => 1 + deep(x),
        Some(Ty::Tuple(ts)) => ts.iter().map(deep).sum(),
        Some(Ty::Adt(a, ts)) => {
            let own = tys
                .adts()
                .get(a.index())
                .is_some_and(|d| d.row(weft_ir::ty::TyProp::Refs).always);
            usize::from(own) + ts.iter().map(deep).sum::<usize>()
        }
        Some(Ty::Slice(x) | Ty::Array(x, _)) => deep(x),
        _ => 0,
    }
}

/// The interface place of the signature place `sp`. A `Held` step after the
/// parameter gives the `Held` root.
pub fn sig_place(sp: &SigPlace) -> IPlace {
    let mut root = match sp.root {
        SigRoot::Param(i) => IRoot::Param(u32::try_from(i).unwrap_or(u32::MAX)),
        SigRoot::Group(a) => {
            IRoot::Group(weft_ir::AdtId(u32::try_from(a.index()).unwrap_or(u32::MAX)))
        }
    };
    let mut steps = Vec::new();
    for (k, s) in sp.steps.iter().enumerate() {
        match s {
            SigStep::Held => match root {
                IRoot::Param(i) if k == 0 => root = IRoot::Held(i),
                // A held step deeper in the place: each place behind it.
                _ => {
                    steps.push(IStep::Wild);
                    break;
                }
            },
            SigStep::Step(st, text) => steps.push(IStep::Step(*st, text.clone())),
            SigStep::Wild => steps.push(IStep::Wild),
            SigStep::Seg {
                label,
                hi,
                unstable,
            } => steps.push(IStep::Seg {
                label: u32::try_from(*label).unwrap_or(u32::MAX),
                hi: *hi,
                unstable: *unstable,
            }),
        }
    }
    IPlace::cut(root, steps)
}

/// The callee root index of parameter `i` of `sig`: a parameter with an
/// `in` place has the root of the parameter of its place
/// (`Lower::sig_root`).
pub(crate) fn sig_root(sig: &FnSig, i: usize) -> u32 {
    let mut i = i;
    for _ in 0..sig.params.len() {
        match sig
            .params
            .get(i)
            .and_then(|p| p.place.as_ref())
            .map(|pl| &pl.root)
        {
            Some(SigRoot::Param(j)) if *j != i => i = *j,
            _ => break,
        }
    }
    roots::param(i)
}

/// The part of a signature that a summary cannot carry, if any. With
/// `body`, the body of the function gives the parts of its function values
/// (`runs`, `ret`): the parts of the old inference for them (`passthrough`,
/// `lent`, `reaches` and the others) do not count. A function with no body
/// and a function value in its signature gets the worst case
/// ([`foreign_fn_parts`]), if the old signature has no other part for it.
fn unsupported(sig: &FnSig, body: bool) -> Option<&'static str> {
    let e = &sig.effects;
    if !body
        && (!e.lent.is_empty()
            || e.ret.is_some()
            || !e.stores.is_empty()
            || e.reaches
            || !e.fn_stores.is_empty()
            || !e.fn_store_refs.is_empty()
            || !e.op_fns.is_empty()
            || !e.op_effects.is_empty())
    {
        return Some("a call of a function that runs or keeps function values (stage F12)");
    }
    // A body gives the parts `pins` and `task_effects` (plan stage F18),
    // and the part `runs` with its tasks (plan stage F19).
    if !body
        && (e.pins || !e.task_effects.is_empty() || !e.tasks.is_empty() || !e.task_runs.is_empty())
    {
        return Some("a call of a function that starts tasks (stage F19)");
    }
    None
}

/// The parts `puts` and `put_fns` of a foreign function that changes the
/// `rc` objects of type definition `a` (stage F13): each argument can go
/// into such an object, with what its references point into and its
/// function values.
fn foreign_group_puts(decl: &FnDecl, tys: &TyTable, a: weft_ir::AdtId, inf: &mut Inferred) {
    let into = IPlace::wild(IRoot::Group(a));
    for (i, &t) in decl.params.iter().enumerate() {
        let i = u32_of(i);
        if is_ref(tys, t) || byval_refs(tys, t) {
            let refs = inf.puts.entry(into.clone()).or_default();
            refs.insert(IPlace::wild(IRoot::Param(i)));
            refs.insert(IPlace::wild(IRoot::Held(i)));
        }
        if crate::props::ir_has_fns(tys, t) {
            inf.put_fns
                .entry(into.clone())
                .or_default()
                .insert(RetFn::Param(i));
        }
    }
}

/// True if the row of `sig` states a change through parameter `i`. For a function value, it
/// is a change of what the value gives back (`extern fn f(g: fn() -> &Vec<u64>) / mut(g)`).
fn changes_param(sig: &FnSig, i: usize) -> bool {
    let muts = &sig.effects.muts;
    muts.iter()
        .any(|m| matches!(m.root, SigRoot::Param(j) if j == i))
}

/// The parts of a function with no body that has a function value in its signature: code
/// of a caller (`docs/ir.md` 6.7).
///
/// It runs each function value of each parameter more than once, with the places of each
/// argument; its result can be each function value of a parameter, or a value that the
/// body does not know. It reads what each function value gives back, and gives it to each
/// other function value. It changes that only behind a parameter for which `changes` is
/// true (hole hunt round 56).
fn foreign_fn_parts(
    decl: &FnDecl,
    tys: &TyTable,
    changes: &dyn Fn(usize) -> bool,
    inf: &mut Inferred,
) {
    let u = u32_of;
    let mut args = vec![IPlace::wild(IRoot::Caller)];
    for (i, &t) in decl.params.iter().enumerate() {
        if is_ref(tys, t) || byval_refs(tys, t) {
            args.push(IPlace::wild(IRoot::Param(u(i))));
        }
        if super::apply::refs_behind(tys, t) {
            args.push(IPlace::wild(IRoot::Held(u(i))));
        }
    }
    args.sort();
    // Code of a caller runs each function value as a task, two times at
    // once, at the same time as the others, and while it changes and reads
    // each place that it gets (the worst way, plan stage F19). The runtime
    // pins such a task (`opaque`), as the old lowering.
    let fns: BTreeSet<u32> = decl
        .params
        .iter()
        .enumerate()
        .filter(|(_, &t)| crate::props::ir_has_fns(tys, t))
        .map(|(i, _)| u(i))
        .collect();
    let mut access: Vec<IPlace> = args
        .iter()
        .filter(|a| a.root != IRoot::Caller)
        .cloned()
        .collect();
    access.sort();
    // The function values whose results can hold a reference.
    let lends = |t: TyId| match tys.try_get(t) {
        Some(Ty::Fn(f)) => holds_refs(tys, f.ret) || tys.mentions_param(f.ret),
        _ => crate::props::ir_has_fns(tys, t),
    };
    let from: BTreeSet<(u32, bool)> = decl
        .params
        .iter()
        .enumerate()
        .filter(|(_, &t)| lends(t))
        .map(|(i, _)| (u(i), false))
        .collect();
    for (i, &t) in decl.params.iter().enumerate() {
        if crate::props::ir_has_fns(tys, t) {
            let how = super::summary::TaskHow {
                thread: false,
                twice: true,
                apart: None,
                with: fns
                    .iter()
                    .filter(|&&j| j != u(i))
                    .map(|&j| (j, false))
                    .collect(),
                writes: access.clone(),
                reads: access.clone(),
                foreign: true,
                tasks: Vec::new(),
                no_body: true,
                waits: BTreeSet::new(),
            };
            // The code can run what the value gives back too: a run of the
            // result of the parameter (issue #144). A run with `result`
            // false runs the value only.
            // A value whose result has no function part gives back no value
            // to run.
            let results = match tys.try_get(t) {
                Some(weft_ir::Ty::Fn(f)) => {
                    crate::props::ir_has_fns(tys, f.ret) || tys.mentions_param(f.ret)
                }
                _ => true,
            };
            for result in [false, true] {
                if result && !results {
                    continue;
                }
                join_run(
                    &mut inf.runs,
                    &Run {
                        param: u(i),
                        capture: false,
                        result,
                        how: how.clone(),
                        many: true,
                        seq: true,
                        seq_loop: true,
                        direct_seq: true,
                        task_seq: true,
                        task: true,
                        args: args.clone(),
                        multi: fn_multi(tys, t),
                        maybe: false,
                        late: true,
                        caught: false,
                        then: true,
                        before: true,
                        after: std::collections::BTreeSet::new(),
                        follows: std::collections::BTreeSet::new(),
                        turns: super::summary::Turns::default(),
                        during: super::summary::Wait::default(),
                        rest: super::summary::Wait::default(),
                        rest_caught: false,
                        given: super::summary::Wait::default(),
                        given_race: false,
                        over: Vec::new(),
                        later: Vec::new(),
                        via_only: false,
                        via: Vec::new(),
                        self_via: false,
                        handled: std::collections::BTreeSet::new(),
                        kept: Vec::new(),
                        ret_changed: lends(t) && changes(i),
                        ret_deep: lends(t) && changes(i),
                        ret_read: lends(t),
                        ret_dropped: false,
                        ret_local: false,
                        from: from.clone(),
                        held_by_arg: None,
                        lost: Vec::new(),
                        by_arg: None,
                    },
                );
            }
            inf.ret_fns.insert(RetFn::Param(u(i)));
            inf.ret_unsure.insert(u(i));
        }
    }
    if crate::props::ir_has_fns(tys, decl.ret) {
        inf.ret_fns.insert(RetFn::Unknown);
        inf.ret_places.extend(args);
    }
}

/// The summary of function `f` from its declaration only (plan stage R0b).
///
/// It is for an extern function, a function with a body that has no IR (a
/// type error or W0303, `docs/ir.md` 5.36), and a function whose body the
/// fact generator does not support (`docs/ir.md` 6.7, 6.8).
///
/// It reads the signature of the source (`FnDef::sig`: the types, the stated
/// places, the stated row) and `decl`, the declaration of the IR. It never
/// reads the parts of the old inference. An extern function (or a function
/// of the prelude) gets its signature and the worst case of its function
/// values
/// (`foreign_fn_parts`). A function with a body gets the worst case of
/// that body (`body_worst_case`).
///
/// # Errors
///
/// Returns the reason if the signature of an extern function has a part
/// that a summary cannot carry.
pub fn from_declaration(
    prog: &crate::Program,
    f: crate::FnId,
    decl: &FnDecl,
    tys: &TyTable,
) -> Result<Summary, &'static str> {
    let Some(def) = prog.fns.get(f.index()) else {
        return Err("a call of a function with no signature");
    };
    // A function of the prelude has no inferred parts: its signature is
    // its declaration.
    if def.decl.body.is_none() || def.is_std {
        return from_signature(prog, f, &def.sig, decl, tys, false);
    }
    let sig = &def.sig;
    let mut inf = Inferred::of_signature(sig, decl, tys);
    body_worst_case(prog, sig, decl, tys, &mut inf);
    let mut s = build(prog, sig, decl, tys, &inf);
    s.only_self = false;
    Ok(s)
}

/// The worst case of a body that the analysis does not see (plan stage
/// R0b). The parts that the stated row gives are in `inf` already.
///
/// - With no stated row, the body can change each place that a parameter
///   reaches, also each `rc` object that it reaches ([`reached_groups`]),
///   and it can perform each effect of the program.
/// - It can abort (a failure of the runtime, a failed `assert`), resume
///   more than once, give a place of its frame to an operation, and drop or
///   hold a value of each type parameter.
/// - It runs each function value of each parameter many times, also as a
///   task on another thread, at the same time as the others and while it
///   changes and reads each place that it gets; it can store each argument
///   in each place that it can change, and give back each function value
///   (as [`foreign_fn_parts`]). The task is not `foreign`: the facts of the
///   run node give its accesses, so a closure that changes places is an
///   error at the call (W0403, W0405), not a reason to use the old
///   pipeline.
///
/// A program in scope of the `ir` pipeline with such a body always reports
/// an error for it (`crate::irbuild::Entry::reported`), so this part only
/// keeps the facts of the callers sound; it does not need to be precise.
fn body_worst_case(
    prog: &crate::Program,
    sig: &FnSig,
    decl: &FnDecl,
    tys: &TyTable,
    inf: &mut Inferred,
) {
    let u = u32_of;
    if !sig.declared {
        for (i, &t) in decl.params.iter().enumerate() {
            let receiver = i == 0 && sig.params.first().is_some_and(|p| p.name == "self");
            let root = sig_root(sig, i);
            if is_ref(tys, t) || byval_refs(tys, t) || receiver {
                inf.muts.push((IPlace::wild(IRoot::Param(u(i))), root));
            }
            if super::apply::pointee_refs(tys, t) || byval_refs(tys, t) {
                inf.muts.push((IPlace::wild(IRoot::Held(u(i))), root));
            }
        }
        for a in reached_groups(tys, &decl.params) {
            let sema = crate::AdtId(a.index());
            inf.muts
                .push((IPlace::wild(IRoot::Group(a)), roots::group(sema)));
            foreign_group_puts(decl, tys, a, inf);
        }
        inf.muts.sort();
        inf.muts.dedup();
        inf.named = prog
            .effect_ids()
            .map(|e| crate::effects::identity(prog, e))
            .collect();
        inf.again.clone_from(&inf.named);
        inf.skips.clone_from(&inf.named);
        inf.under_two.clone_from(&inf.named);
        inf.unordered.clone_from(&inf.named);
        inf.loose.clone_from(&inf.named);
        inf.late.clone_from(&inf.named);
        inf.late_two.clone_from(&inf.named);
        inf.all_performed = true;
    }
    inf.raises = true;
    inf.assert = true;
    inf.multi = true;
    inf.gives_frame = true;
    inf.ret_given = true;
    inf.caller_muts = true;
    inf.caller_reads = true;
    inf.drops = (0..decl.generics).collect();
    inf.holds = (0..decl.generics).collect();
    inf.forks = (0..decl.generics).collect();
    inf.copied = (0..decl.generics).collect();
    let stated = |i: usize| !sig.declared || changes_param(sig, i);
    foreign_fn_parts(decl, tys, &stated, inf);
    for r in &mut inf.runs {
        r.how.foreign = false;
        r.how.thread = true;
    }
}

/// The types of the `rc` objects that a value of a type of `ts` can reach:
/// the target of each `rc` pointer in the types, also through the fields of
/// a struct or an enum and through the type arguments.
fn reached_groups(tys: &TyTable, ts: &[TyId]) -> BTreeSet<weft_ir::AdtId> {
    use weft_ir::ty::{AdtKind, ExternDeref};
    let mut out = BTreeSet::new();
    let mut seen: BTreeSet<TyId> = BTreeSet::new();
    let mut work: Vec<TyId> = ts.to_vec();
    while let Some(t) = work.pop() {
        if !seen.insert(t) {
            continue;
        }
        match tys.try_get(t) {
            Some(Ty::Ref(x) | Ty::Slice(x) | Ty::Array(x, _) | Ty::Iter(x)) => work.push(*x),
            Some(Ty::Tuple(xs)) => work.extend(xs.iter().copied()),
            Some(Ty::Adt(a, args)) => {
                work.extend(args.iter().copied());
                match tys.adts().get(a.index()).map(|d| &d.kind) {
                    Some(AdtKind::Extern {
                        deref: Some(ExternDeref::Group),
                        ..
                    }) => {
                        if let Some(Ty::Adt(b, _)) = args.first().and_then(|x| tys.try_get(*x)) {
                            out.insert(*b);
                        }
                    }
                    Some(AdtKind::Struct(fs)) => work.extend(fs.iter().map(|f| f.ty)),
                    Some(AdtKind::Enum(vs)) => {
                        work.extend(vs.iter().flat_map(|v| v.fields.iter().copied()));
                    }
                    _ => {}
                }
            }
            _ => {}
        }
    }
    out
}

/// The summary of the intrinsic `i` with the declaration `decl`
/// (`docs/ir.md` 5.30, 5.31; plan stage F19).
///
/// It runs its function parameter (the block) once, with no argument.
/// `with_timeout` can fail (the block fails, or the deadline passes): it
/// performs `Fail` through the row, and can abort there. `sim.run` runs the block with the root handlers
/// of the simulation: the call node gives the facts of these handlers
/// (`crate::factgen::templates`), and its abort edges are those of a call
/// of an intrinsic (`crate::factgen::frames`).
///
/// The result of `with_timeout` is the result of the block, as for `fn id<T>(f:
/// fn() -> T) -> T { f() }`: it points into the places that the block gives
/// back, and it can hold the function values that the block gives back (hole
/// hunt round 60).
pub fn intrinsic(
    decl: &FnDecl,
    sig: Option<&FnSig>,
    tys: &TyTable,
    i: weft_ir::Intrinsic,
) -> Summary {
    let mut s = Summary {
        params: decl
            .params
            .iter()
            .enumerate()
            .map(|(k, _)| ParamIface {
                name: format!("parameter {k}"),
                root: u32_of(k),
                in_place: None,
            })
            .collect(),
        ..Summary::default()
    };
    for (k, &t) in decl.params.iter().enumerate() {
        if crate::props::ir_has_fns(tys, t) {
            s.runs.push(Run {
                param: u32_of(k),
                capture: false,
                result: false,
                many: false,
                seq: false,
                seq_loop: false,
                direct_seq: false,
                task_seq: false,
                task: false,
                how: super::summary::TaskHow::default(),
                args: Vec::new(),
                multi: false,
                maybe: false,
                late: false,
                caught: false,
                // `with_timeout` can fail after the block started (5.31).
                then: i == weft_ir::Intrinsic::WithTimeout,
                before: false,
                after: std::collections::BTreeSet::new(),
                follows: std::collections::BTreeSet::new(),
                turns: super::summary::Turns::default(),
                during: super::summary::Wait::default(),
                rest: super::summary::Wait::default(),
                rest_caught: false,
                given: super::summary::Wait::default(),
                given_race: false,
                over: Vec::new(),
                later: Vec::new(),
                via_only: false,
                via: Vec::new(),
                self_via: true,
                handled: std::collections::BTreeSet::new(),
                kept: Vec::new(),
                ret_changed: false,
                ret_deep: false,
                ret_read: false,
                ret_dropped: false,
                ret_local: false,
                from: std::collections::BTreeSet::new(),
                held_by_arg: None,
                lost: Vec::new(),
                by_arg: None,
            });
        }
    }
    // A failure of the block and a timeout perform `Fail` through the
    // capabilities of the call (5.31): a local `Fail` handler there stops
    // it.
    if i == weft_ir::Intrinsic::WithTimeout {
        let fail = Perform {
            effect: "Fail".to_string(),
            cap: CapIface::Row,
        };
        s.performs.insert(fail.clone());
        s.aborts.insert(Abort::Perform(fail));
        // The block runs before this `Fail`: the clause sees what the block
        // changed.
        s.op_places.run_first = true;
        s.ret = sig.map_or_else(Ret::default, |sig| ret_of(sig, decl, tys));
        s.ret.given = true;
        s.ret.fns = s.runs.iter().map(|r| RetFn::Param(r.param)).collect();
    }
    s
}

/// True if an operation of the effect with identity `e` takes a reference
/// (`Lower::effect_lends`).
fn effect_lends(prog: &crate::Program, e: &str) -> bool {
    crate::effects::by_identity(prog, e).is_some_and(|id| {
        prog.effects[id]
            .ops
            .iter()
            .any(|o| o.params.iter().any(|t| prog.ty_holds_refs(t)))
    })
}

/// True if the effect with identity `e` has a `multi` operation.
fn effect_multi(prog: &crate::Program, e: &str) -> bool {
    crate::effects::by_identity(prog, e).is_some_and(|id| prog.effects[id].has_multi())
}

/// The counts of the performs of summary `s`, and `no_return`.
///
/// The parts `perform_once`, `perform_sure`, `perform_twice`,
/// `perform_order`, `perform_early` and `perform_twice_early` come from the
/// effects of the row of `inf` and its parts `again`, `skips`, `under_two`,
/// `unordered`, `late`, `late_two`,
/// `firsts`, `leads`, `follows`, `afters` and `loose`. `no_return` comes from `returns`.
pub fn count_parts(s: &mut Summary, inf: &Inferred) {
    s.no_return = !inf.returns;
    s.perform_early = inf
        .named
        .iter()
        .filter(|e| !inf.late.contains(*e))
        .cloned()
        .collect();
    s.perform_twice_early = inf
        .named
        .iter()
        .filter(|e| !inf.late_two.contains(*e))
        .cloned()
        .collect();
    s.perform_twice = inf
        .named
        .iter()
        .filter(|e| !inf.under_two.contains(*e))
        .cloned()
        .collect();
    // Group the operations by effect in one pass over each set: a filter
    // of each set for each effect is quadratic in the number of effects.
    let mut orders: BTreeMap<&String, super::summary::OpOrder> = inf
        .named
        .iter()
        .filter(|e| !inf.unordered.contains(*e))
        .map(|e| (e, super::summary::OpOrder::default()))
        .collect();
    for (f, op) in &inf.firsts {
        if let Some(o) = orders.get_mut(f) {
            o.first.insert(*op);
        }
    }
    for (f, op) in &inf.leads {
        if let Some(o) = orders.get_mut(f) {
            o.lead.insert(*op);
        }
    }
    for (f, op) in &inf.follows {
        if let Some(o) = orders.get_mut(f) {
            o.follow.insert(*op);
        }
    }
    s.perform_order = orders.into_iter().map(|(e, o)| (e.clone(), o)).collect();
    s.perform_after.clone_from(&inf.afters);
    s.perform_loose.clone_from(&inf.loose);
    s.perform_once = inf
        .named
        .iter()
        .filter(|e| !inf.again.contains(*e))
        .cloned()
        .collect();
    s.perform_sure = inf
        .named
        .iter()
        .filter(|e| !inf.skips.contains(*e))
        .cloned()
        .collect();
}

/// The parts of a summary that effect inference gives (`docs/ir.md` 6.8).
///
/// They are the row (the changed places and the effects), and the parts
/// that a body always infers (`raises`, `assert`, `drops`, `holds`). A signature
/// states the row, and the body of a function with no stated row gives it
/// (`super::summarize`). Each part only grows in the fixpoint
/// (`super::callgraph`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Inferred {
    /// The places that the body changes, each with the callee root index of
    /// its parameter.
    pub muts: Vec<(IPlace, u32)>,
    /// The places that a closure that the body gives back or stores changes
    /// when it runs (`summarize::made_effects`). They are only in the row:
    /// the call of the body does not change them. The run of the closure
    /// changes them.
    pub row_muts: Vec<(IPlace, u32)>,
    /// The effects that the body performs through a capability of a caller.
    pub named: BTreeSet<String>,
    /// The effects of `named` that the body or a callee performs (issue
    /// #187). An effect of `named` that is not here is only in the row: a
    /// closure that the body gives back or stores performs it when it runs
    /// (`summarize::made_effects`). [`Inferred::all_performed`] says that
    /// each effect of `named` counts.
    pub performed: BTreeSet<String>,
    /// Each effect of `named` is performed: a stated row, or a function with
    /// no body.
    pub all_performed: bool,
    /// The effects that the body can perform more than once on a path
    /// (`Summary::perform_once` has the others).
    pub again: BTreeSet<String>,
    /// The effects that the body can return without
    /// (`Summary::perform_sure` has the others).
    pub skips: BTreeSet<String>,
    /// The effects that the body can perform fewer than two times on a
    /// path that returns (`Summary::perform_twice` has the others).
    pub under_two: BTreeSet<String>,
    /// The effects with no known order of their operations
    /// (`Summary::perform_order` has the others).
    pub unordered: BTreeSet<String>,
    /// A path of the body can return (`Summary::no_return` is the
    /// opposite).
    pub returns: bool,
    /// The effects that a path of the body can perform after an abort
    /// point, or not at all (`Summary::perform_early` has the others).
    pub late: BTreeSet<String>,
    /// The effects that a path of the body can perform fewer than two times
    /// before an abort point (`Summary::perform_twice_early` has the
    /// others).
    pub late_two: BTreeSet<String>,
    /// The operations (an effect and an `OpIdx`) of `OpOrder::first`.
    pub firsts: BTreeSet<(String, u32)>,
    /// The operations (an effect and an `OpIdx`) of `OpOrder::lead`.
    pub leads: BTreeSet<(String, u32)>,
    /// The operations (an effect and an `OpIdx`) of `OpOrder::follow`.
    pub follows: BTreeSet<(String, u32)>,
    /// The part `Summary::perform_after`.
    pub afters: BTreeSet<(String, String)>,
    /// The part `Summary::perform_loose`.
    pub loose: BTreeSet<String>,
    /// The body can raise a failure that the runtime makes.
    pub raises: bool,
    /// The body can end with a failed `assert`, also in a callee (part
    /// `aborts`, `docs/ir.md` 6.5). The `EffectSig` of today has no part
    /// for it.
    pub assert: bool,
    /// The body can resume a continuation more than once with no effect of
    /// the row that says so (a call of an unknown function value).
    pub multi: bool,
    /// The type parameters of the values that the body drops.
    pub drops: BTreeSet<u32>,
    /// The type parameters of the values that the body holds across a node
    /// that can abort or resume more than once.
    pub holds: BTreeSet<u32>,
    /// The type parameters of the part `Summary::lost`.
    pub lost: BTreeSet<u32>,
    /// The type parameters of the values that a `fork` branch of the body
    /// captures (plan stage F20).
    pub forks: BTreeSet<u32>,
    /// The type parameters of the values that the body moves (part `relocates`).
    pub relocates: BTreeSet<u32>,
    /// The part `Summary::copied`.
    pub copied: BTreeSet<u32>,
    /// The part `Summary::held_over`.
    pub held_over: BTreeSet<(u32, (u32, bool))>,
    /// The function values of the interface that the body runs (part
    /// `runs`, stage F12), one entry for each parameter.
    pub runs: Vec<Run>,
    /// The function values that the result can be (part `ret`, stage F12).
    pub ret_fns: BTreeSet<RetFn>,
    /// The interface places that the environments of the closures in the
    /// result point into, and the places of a result with a function part
    /// (part `ret`, stage F12).
    pub ret_places: BTreeSet<IPlace>,
    /// The result can hold a linear closure (part `ret`, `Ret::linear`).
    pub ret_linear: bool,
    /// The result can hold more than one function value at the same time
    /// (part `ret`, `Ret::many`).
    pub ret_many: bool,
    /// The parameters whose function value some result does not hold: the
    /// others in `ret_fns` are in `Ret::sure`.
    pub ret_unsure: BTreeSet<u32>,
    /// The result can be the result of a value that the body runs
    /// (`Ret::given`).
    pub ret_given: bool,
    /// The references that the body puts into an interface place, at its
    /// `Return` (part `puts`, stage F13): into an `rc` object, and the
    /// environments of the function values that it puts there.
    pub puts: BTreeMap<IPlace, BTreeSet<IPlace>>,
    /// The part `Summary::stale`.
    pub stale: BTreeSet<IPlace>,
    /// The part `Summary::stale_again`.
    pub stale_again: BTreeSet<IPlace>,
    /// The part `Summary::self_read`.
    pub self_read: BTreeSet<IPlace>,
    /// The function values that the body puts into an interface place
    /// (part `put_fns`, stage F13).
    pub put_fns: BTreeMap<IPlace, BTreeSet<RetFn>>,
    /// The body can put more than one function value into a place of
    /// `put_fns` (part `put_many`).
    pub put_many: bool,
    /// The places of the interface that the body reads, other than the
    /// places of its parameters (part `reads`): a place of an `rc` object
    /// (found by the summary oracle, stage F13).
    pub reads: BTreeSet<IPlace>,
    /// The places of the interface that code which the body runs can change
    /// and that no entry of `runs` gives to a caller (part `lends`,
    /// follow-up F13.2): code of a caller of a value that the body does not
    /// know, the captures of a closure that a callee made.
    pub lends: BTreeSet<IPlace>,
    /// The body can give a place of its own frame to an operation of a
    /// caller (`Summary::gives_frame`, plan stage F15).
    pub gives_frame: bool,
    /// What the references in the frame of the body point into
    /// (`Summary::frame_held`, issue #171).
    pub frame_held: BTreeSet<IPlace>,
    /// The pairs of a place of a parameter and a place in an `rc` group
    /// (`Summary::self_kept`): a caller can give a reference into the object
    /// of a handle that it gives too.
    pub self_kept: BTreeSet<(IPlace, IPlace, super::summary::Clash)>,
    /// The `rc` groups that the frames of the body hold a reference into
    /// across a `multi` operation of a handler of a caller
    /// (`Summary::row_refs`, plan stage R0z Z2, fix 1).
    pub row_refs: super::summary::RowRefs,
    /// The body changes a place of a caller (`Summary::caller_muts`, stage
    /// R0h).
    pub caller_muts: bool,
    /// The body reads a place of a caller (`Summary::caller_reads`, hole hunt
    /// round 82).
    pub caller_reads: bool,
    /// The body runs a function value that it does not know
    /// (`Summary::unknown_runs`, plan stage R0i fix).
    pub unknown_runs: bool,
    /// The part `Summary::dups`.
    pub dups: BTreeSet<u32>,
    /// The part `Summary::op_places`.
    pub op_places: super::summary::OpPlaces,
    /// The body can start a pinned task (`Summary::pins`, plan stage F18).
    pub pins: bool,
    /// The task handle parameters that the body joins on each path
    /// (`Summary::joins`, plan stage F18).
    pub joins: BTreeSet<u32>,
    /// The task handle parameters that the body joins on each path of an
    /// abort (`Summary::abort_joins`, follow-up F19.3).
    pub abort_joins: BTreeSet<u32>,
    /// The effects that a task of the body performs through a handler of a
    /// caller (`Summary::task_effects`, plan stage F19).
    pub task_effects: BTreeSet<String>,
    /// The places that tasks change and read while the body waits at an
    /// operation of each effect that a handler of a caller handles
    /// (`Summary::waits`, follow-up F19.5).
    pub waits: BTreeMap<String, (BTreeSet<IPlace>, BTreeSet<IPlace>)>,
    /// The re-entrant parameters (`Summary::reentry`, plan stage R0z C10).
    pub reentry: BTreeSet<u32>,
    /// The row bounds of the parameters (`Summary::row_bounds`, ADR 0014).
    pub row_bounds: super::summary::RowBounds,
    /// The held results of the body (`Summary::held_results`, plan stage
    /// R0z GENERIC).
    pub held_results: BTreeSet<super::summary::HeldResult>,
}

/// True if interface place `a` is `b` or a place that holds `b`.
///
/// They have the same root, and the steps of `a` are a prefix of the steps
/// of `b` (the texts do not count), or `a` ends with a wildcard step at that
/// point.
pub fn covers(a: &IPlace, b: &IPlace) -> bool {
    if a.root != b.root {
        return false;
    }
    for (k, x) in a.steps.iter().enumerate() {
        let Some(y) = b.steps.get(k) else {
            return false;
        };
        let same = match (x, y) {
            (IStep::Wild, _) => return true,
            (IStep::Step(s, _), IStep::Step(t, _)) => s == t,
            _ => x == y,
        };
        if !same {
            return false;
        }
    }
    true
}

/// The steps `steps` with no texts: two steps that [`covers`] compares as
/// the same step are equal.
fn bare(steps: &[IStep]) -> Vec<IStep> {
    steps
        .iter()
        .map(|x| match x {
            IStep::Step(s, _) => IStep::Step(*s, String::new()),
            other => other.clone(),
        })
        .collect()
}

/// An index of the places of a row for [`covers`] (stage C1.4: a body that
/// changes many fields compared each new place with each place of the row).
#[derive(Default)]
struct CoverIndex {
    /// The count of the places of each root, with the bare steps before the
    /// first wildcard step and a flag for that wildcard step.
    keys: BTreeMap<(IRoot, Vec<IStep>, bool), usize>,
    /// The count of the places of each root with all their bare steps.
    full: BTreeMap<(IRoot, Vec<IStep>), usize>,
}

impl CoverIndex {
    /// The index of the places `ps`.
    fn of(ps: &[(IPlace, u32)]) -> Self {
        let mut idx = Self::default();
        for (p, _) in ps {
            idx.add(p);
        }
        idx
    }

    /// Adds place `p`.
    fn add(&mut self, p: &IPlace) {
        let b = bare(&p.steps);
        let w = b.iter().position(|x| *x == IStep::Wild);
        let pre = b.get(..w.unwrap_or(b.len())).unwrap_or_default().to_vec();
        *self
            .keys
            .entry((p.root.clone(), pre, w.is_some()))
            .or_default() += 1;
        *self.full.entry((p.root.clone(), b)).or_default() += 1;
    }

    /// True if a place of the index covers `m` (`covers(k, m)`): its steps
    /// before its first wildcard step are the first steps of `m`, and `m`
    /// has a step at the wildcard step.
    fn covered(&self, m: &IPlace) -> bool {
        let b = bare(&m.steps);
        (0..=b.len()).any(|l| {
            let pre = b.get(..l).unwrap_or_default().to_vec();
            let exact = (m.root.clone(), pre, false);
            if self.keys.contains_key(&exact) {
                return true;
            }
            let (r, pre, _) = exact;
            l < b.len() && self.keys.contains_key(&(r, pre, true))
        })
    }

    /// True if `m` covers a place of the index (`covers(m, k)`).
    fn covers_some(&self, m: &IPlace) -> bool {
        let b = bare(&m.steps);
        let w = b.iter().position(|x| *x == IStep::Wild);
        let pre = b.get(..w.unwrap_or(b.len())).unwrap_or_default().to_vec();
        self.full
            .range((m.root.clone(), pre.clone())..)
            .take_while(|((r, s), _)| *r == m.root && s.starts_with(&pre))
            .any(|((_, s), _)| w.is_none() || s.len() > pre.len())
    }
}

/// Adds the changed places `o` to the changed places `muts` (part `muts`
/// of [`Inferred::join`]): a place that a place of `muts` covers adds
/// nothing, and a new place removes the places that it covers. Returns true
/// if `muts` grows.
fn join_muts(muts: &mut Vec<(IPlace, u32)>, o: &[(IPlace, u32)]) -> bool {
    let mut grew = false;
    // A few places: compare them one by one.
    if o.len() <= 8 && muts.len() <= 64 {
        for (m, idx) in o {
            if muts.iter().any(|(k, _)| covers(k, m)) {
                continue;
            }
            muts.retain(|(k, _)| !covers(m, k));
            muts.push((m.clone(), *idx));
            grew = true;
        }
        return grew;
    }
    let mut index = CoverIndex::of(muts);
    for (m, idx) in o {
        if index.covered(m) {
            continue;
        }
        if index.covers_some(m) {
            muts.retain(|(k, _)| !covers(m, k));
            index = CoverIndex::of(muts);
        }
        muts.push((m.clone(), *idx));
        index.add(m);
        grew = true;
    }
    grew
}

impl Inferred {
    /// The part `Ret::sure` of the summary.
    pub fn ret_sure(&self) -> Vec<u32> {
        self.ret_fns
            .iter()
            .filter_map(|f| match f {
                RetFn::Param(i) if !self.ret_unsure.contains(i) => Some(*i),
                _ => None,
            })
            .collect()
    }

    /// Adds the parts of `o`. Returns true if a part grows. A changed place
    /// that a place of the row covers adds nothing; a new place removes the
    /// places that it covers.
    pub fn join(&mut self, o: &Self) -> bool {
        let mut grew = join_muts(&mut self.muts, &o.muts);
        grew |= join_muts(&mut self.row_muts, &o.row_muts);
        for n in &o.named {
            grew |= self.named.insert(n.clone());
        }
        for n in &o.performed {
            grew |= self.performed.insert(n.clone());
        }
        for n in &o.again {
            grew |= self.again.insert(n.clone());
        }
        for n in &o.skips {
            grew |= self.skips.insert(n.clone());
        }
        for n in &o.under_two {
            grew |= self.under_two.insert(n.clone());
        }
        for n in &o.unordered {
            grew |= self.unordered.insert(n.clone());
        }
        for n in &o.late {
            grew |= self.late.insert(n.clone());
        }
        for n in &o.late_two {
            grew |= self.late_two.insert(n.clone());
        }
        for n in &o.firsts {
            grew |= self.firsts.insert(n.clone());
        }
        for n in &o.leads {
            grew |= self.leads.insert(n.clone());
        }
        for n in &o.follows {
            grew |= self.follows.insert(n.clone());
        }
        for n in &o.afters {
            grew |= self.afters.insert(n.clone());
        }
        for n in &o.loose {
            grew |= self.loose.insert(n.clone());
        }
        if o.returns && !self.returns {
            self.returns = true;
            grew = true;
        }
        if o.all_performed && !self.all_performed {
            self.all_performed = true;
            grew = true;
        }
        for d in &o.drops {
            grew |= self.drops.insert(*d);
        }
        for h in &o.holds {
            grew |= self.holds.insert(*h);
        }
        for h in &o.lost {
            grew |= self.lost.insert(*h);
        }
        for h in &o.forks {
            grew |= self.forks.insert(*h);
        }
        for h in &o.relocates {
            grew |= self.relocates.insert(*h);
        }
        for h in &o.copied {
            grew |= self.copied.insert(*h);
        }
        for h in &o.held_over {
            grew |= self.held_over.insert(*h);
        }
        if o.raises && !self.raises {
            self.raises = true;
            grew = true;
        }
        if o.assert && !self.assert {
            self.assert = true;
            grew = true;
        }
        if o.multi && !self.multi {
            self.multi = true;
            grew = true;
        }
        if o.gives_frame && !self.gives_frame {
            self.gives_frame = true;
            grew = true;
        }
        for h in &o.frame_held {
            grew |= self.frame_held.insert(h.clone());
        }
        for x in &o.self_kept {
            grew |= self.self_kept.insert(x.clone());
        }
        grew |= self.row_refs.join(&o.row_refs);
        if o.caller_muts && !self.caller_muts {
            self.caller_muts = true;
            grew = true;
        }
        if o.caller_reads && !self.caller_reads {
            self.caller_reads = true;
            grew = true;
        }
        for &i in &o.dups {
            grew |= self.dups.insert(i);
        }
        grew |= self.op_places.join(&o.op_places);
        if o.unknown_runs && !self.unknown_runs {
            self.unknown_runs = true;
            grew = true;
        }
        if o.pins && !self.pins {
            self.pins = true;
            grew = true;
        }
        for &j in &o.joins {
            grew |= self.joins.insert(j);
        }
        for &j in &o.abort_joins {
            grew |= self.abort_joins.insert(j);
        }
        for e in &o.task_effects {
            grew |= self.task_effects.insert(e.clone());
        }
        grew |= super::summary::join_bounds(&mut self.row_bounds, &o.row_bounds);
        for h in &o.held_results {
            grew |= self.held_results.insert(h.clone());
        }
        for (e, ps) in &o.waits {
            if !self.waits.contains_key(e) {
                grew = true;
            }
            let mine = self.waits.entry(e.clone()).or_default();
            for x in &ps.0 {
                grew |= mine.0.insert(x.clone());
            }
            for x in &ps.1 {
                grew |= mine.1.insert(x.clone());
            }
        }
        for r in &o.runs {
            grew |= join_run(&mut self.runs, r);
        }
        for f in &o.ret_fns {
            grew |= self.ret_fns.insert(f.clone());
        }
        for &i in &o.ret_unsure {
            grew |= self.ret_unsure.insert(i);
        }
        for p in &o.ret_places {
            grew |= self.ret_places.insert(p.clone());
        }
        if o.ret_linear && !self.ret_linear {
            self.ret_linear = true;
            grew = true;
        }
        if (o.ret_many && !self.ret_many) || (o.put_many && !self.put_many) {
            self.ret_many |= o.ret_many;
            self.put_many |= o.put_many;
            grew = true;
        }
        if o.ret_given && !self.ret_given {
            self.ret_given = true;
            grew = true;
        }
        for (k, v) in &o.puts {
            let mine = self.puts.entry(k.clone()).or_default();
            for x in v {
                grew |= mine.insert(x.clone());
            }
        }
        for r in &o.stale_again {
            grew |= self.stale_again.insert(r.clone());
        }
        for r in &o.stale {
            grew |= self.stale.insert(r.clone());
        }
        for r in &o.self_read {
            grew |= self.self_read.insert(r.clone());
        }
        for r in &o.reads {
            grew |= self.reads.insert(r.clone());
        }
        for l in &o.lends {
            grew |= self.lends.insert(l.clone());
        }
        for (k, v) in &o.put_fns {
            let mine = self.put_fns.entry(k.clone()).or_default();
            for x in v {
                grew |= mine.insert(x.clone());
            }
        }
        // A new re-entrant parameter is a growth: the callers in the
        // component run again and check their values (plan stage R0z C10).
        for &i in &o.reentry {
            grew |= self.reentry.insert(i);
        }
        if grew {
            self.muts.sort();
            self.row_muts.sort();
        }
        grew
    }

    /// The parts that the signature `sig` states (`decl` is the declaration
    /// of the IR): its `mut` places, its effects, and the parts that the old
    /// inference gives for a function with a body.
    pub fn of_signature(sig: &FnSig, decl: &FnDecl, tys: &TyTable) -> Self {
        let e = &sig.effects;
        let declared = |i: usize| decl.params.get(i).copied();
        let mut out = Self::default();
        for m in &e.muts {
            let idx = match &m.root {
                SigRoot::Param(i) => {
                    let t = declared(*i);
                    let by_ref = t.is_some_and(|t| is_ref(tys, t));
                    let receiver = *i == 0 && sig.params.first().is_some_and(|p| p.name == "self");
                    let holds = t.is_some_and(|t| byval_refs(tys, t));
                    if !by_ref && !receiver && !holds {
                        continue;
                    }
                    sig_root(sig, *i)
                }
                SigRoot::Group(a) => roots::group(*a),
            };
            out.muts.push((sig_place(m), idx));
        }
        out.named.clone_from(&e.named);
        // A row has no counts: each effect can be performed zero times or
        // more than once.
        out.again.clone_from(&e.named);
        out.skips.clone_from(&e.named);
        out.under_two.clone_from(&e.named);
        out.unordered.clone_from(&e.named);
        out.loose.clone_from(&e.named);
        out.late.clone_from(&e.named);
        out.late_two.clone_from(&e.named);
        // A row says nothing of the paths: the function can return.
        out.returns = true;
        out.all_performed = sig.declared;
        out.raises = e.raises;
        out.multi = e.multi;
        out.drops = e.drops.iter().map(|&j| u32_of(j)).collect();
        out.holds = e.holds.iter().map(|&j| u32_of(j)).collect();
        out
    }
}

/// Joins run `r` into `runs`: one entry for each parameter (or capture),
/// `many` if one run is, with the places of both. Returns true if `runs`
/// grows.
pub fn join_run(runs: &mut Vec<Run>, r: &Run) -> bool {
    let Some(x) = runs
        .iter_mut()
        .find(|x| x.param == r.param && x.capture == r.capture && x.result == r.result)
    else {
        runs.push(r.clone());
        runs.sort();
        return true;
    };
    let before = (
        (x.many, x.seq, x.seq_loop, x.task_seq, x.direct_seq),
        x.task,
        x.multi,
        (x.maybe, x.late, x.caught),
        (x.then, x.before),
        x.args.len(),
        x.how.clone(),
        x.after.len() + x.follows.len() + x.turns.len(),
        (
            x.during.clone(),
            x.rest.clone(),
            (x.rest_caught, x.given.clone(), x.given_race),
            (x.over.clone(), x.later.clone()),
        ),
        (x.via_only, x.via.clone(), x.self_via),
        x.handled.clone(),
        (
            (x.kept.len(), x.lost.len()),
            x.by_arg.clone(),
            (
                (x.ret_changed, x.ret_deep),
                x.ret_read,
                x.ret_dropped,
                x.ret_local,
                x.from.len(),
            ),
            x.held_by_arg.clone(),
        ),
    );
    // A must part (plan stage R0z O97B, part 1): an effect that a handler
    // serves around each run of both.
    x.handled.retain(|e| r.handled.contains(e));
    x.many |= r.many;
    x.seq |= r.seq;
    x.seq_loop |= r.seq_loop;
    x.task_seq |= r.task_seq;
    x.direct_seq |= r.direct_seq;
    join_via(x, r);
    x.task |= r.task;
    x.then |= r.then;
    x.before |= r.before;
    x.rest_caught |= r.rest_caught;
    x.given_race |= r.given_race;
    x.how.thread |= r.how.thread;
    x.how.foreign |= r.how.foreign;
    x.how.no_body |= r.how.no_body;
    let more = (r.how.twice, r.how.apart.as_ref());
    super::apart::join(&mut x.how.twice, &mut x.how.apart, more);
    x.how.with.extend(r.how.with.iter().copied());
    x.how.waits.extend(r.how.waits.iter().cloned());
    for &t in &r.how.tasks {
        if !x.how.tasks.contains(&t) {
            x.how.tasks.push(t);
        }
    }
    x.how.tasks.sort_unstable();
    for w in &r.how.writes {
        if !x.how.writes.contains(w) {
            x.how.writes.push(w.clone());
        }
    }
    for w in &r.how.reads {
        if !x.how.reads.contains(w) {
            x.how.reads.push(w.clone());
        }
    }
    x.how.writes.sort();
    x.how.reads.sort();
    for (have, more) in [
        (&mut x.during.writes, &r.during.writes),
        (&mut x.during.reads, &r.during.reads),
        (&mut x.rest.writes, &r.rest.writes),
        (&mut x.rest.reads, &r.rest.reads),
        (&mut x.given.writes, &r.given.writes),
        (&mut x.given.reads, &r.given.reads),
        (&mut x.over, &r.over),
        (&mut x.later, &r.later),
    ] {
        for w in more {
            if !have.contains(w) {
                have.push(w.clone());
            }
        }
        have.sort();
    }
    x.multi |= r.multi;
    x.maybe |= r.maybe;
    x.late |= r.late;
    x.caught |= r.caught;
    x.after.extend(r.after.iter().copied());
    x.follows.extend(r.follows.iter().copied());
    x.turns.join(&r.turns);
    for a in &r.args {
        if !x.args.contains(a) {
            x.args.push(a.clone());
        }
    }
    x.args.sort();
    for a in &r.kept {
        if !x.kept.contains(a) {
            x.kept.push(a.clone());
        }
    }
    x.kept.sort();
    for a in &r.lost {
        if !x.lost.contains(a) {
            x.lost.push(a.clone());
        }
    }
    x.lost.sort();
    x.ret_changed |= r.ret_changed;
    x.ret_deep |= r.ret_deep;
    x.ret_read |= r.ret_read;
    x.ret_dropped &= r.ret_dropped;
    x.ret_local &= r.ret_local;
    x.from.extend(r.from.iter().copied());
    x.held_by_arg = join_positions(x.held_by_arg.take(), r.held_by_arg.as_ref());
    x.by_arg = match (x.by_arg.take(), &r.by_arg) {
        (Some(mut a), Some(b)) if a.len() == b.len() => {
            for (have, more) in a.iter_mut().zip(b) {
                for q in more {
                    if !have.contains(q) {
                        have.push(q.clone());
                    }
                }
                have.sort();
            }
            Some(a)
        }
        _ => None,
    };
    before
        != (
            (x.many, x.seq, x.seq_loop, x.task_seq, x.direct_seq),
            x.task,
            x.multi,
            (x.maybe, x.late, x.caught),
            (x.then, x.before),
            x.args.len(),
            x.how.clone(),
            x.after.len() + x.follows.len() + x.turns.len(),
            (
                x.during.clone(),
                x.rest.clone(),
                (x.rest_caught, x.given.clone(), x.given_race),
                (x.over.clone(), x.later.clone()),
            ),
            (x.via_only, x.via.clone(), x.self_via),
            x.handled.clone(),
            (
                (x.kept.len(), x.lost.len()),
                x.by_arg.clone(),
                (
                    (x.ret_changed, x.ret_deep),
                    x.ret_read,
                    x.ret_dropped,
                    x.ret_local,
                    x.from.len(),
                ),
                x.held_by_arg.clone(),
            ),
        )
}

/// Joins two lists of places by position (`Run::held_by_arg`).
///
/// A list with fewer positions is of another value at the same run node, or
/// of a run that the body does not know: the places of the other list stay
/// (hole hunt round 30). A caller only adds these places to the run.
fn join_positions(
    x: Option<Vec<Vec<IPlace>>>,
    r: Option<&Vec<Vec<IPlace>>>,
) -> Option<Vec<Vec<IPlace>>> {
    let Some(b) = r else {
        return x;
    };
    let mut a = x.unwrap_or_default();
    if a.len() < b.len() {
        a.resize(b.len(), Vec::new());
    }
    for (have, more) in a.iter_mut().zip(b) {
        for q in more {
            if !have.contains(q) {
                have.push(q.clone());
            }
        }
        have.sort();
    }
    Some(a)
}

/// Joins the parts `via_only` and `via` of run `r` into run `x` (stage R0e
/// fix 3): a run that is not only a value for code of a caller makes the
/// join a run of its own, and one argument that two runs give is `again`.
fn join_via(x: &mut Run, r: &Run) {
    x.via_only &= r.via_only;
    x.self_via &= r.self_via;
    for v in &r.via {
        match x
            .via
            .iter_mut()
            .find(|w| (w.key(), w.arg) == (v.key(), v.arg))
        {
            Some(w) => w.again |= v.again,
            None => x.via.push(v.clone()),
        }
    }
    x.via.sort();
}

/// True if code of a caller of the function values of type `t` can resume
/// more than once: an effect of the program has a `multi` operation. A
/// stated row is no bound here: a value of a type with no row can go into a
/// place of a type with a row, and its effects pass through (ADR 0005), so
/// it can perform a `multi` operation that the row does not name (gap G4
/// of stage C1.5, issue #68).
fn fn_multi(tys: &TyTable, _t: TyId) -> bool {
    tys.effects().iter().any(|e| e.ops.iter().any(|o| o.multi))
}

/// `i` as a `u32` (saturated).
fn u32_of(i: usize) -> u32 {
    u32::try_from(i).unwrap_or(u32::MAX)
}

/// The summary of the function `f` of the program of the analysis, with the
/// signature `sig` and the declaration `decl` of the IR.
///
/// With `with_body`, the IR body of the function gives the parts of its
/// function values (`runs`, `ret`); else the summary takes the worst case
/// for them (`foreign_fn_parts`).
///
/// # Errors
///
/// Returns the reason if the signature has a part that a summary cannot
/// carry.
pub fn from_signature(
    prog: &crate::Program,
    f: crate::FnId,
    sig: &FnSig,
    decl: &FnDecl,
    tys: &TyTable,
    with_body: bool,
) -> Result<Summary, &'static str> {
    let body = with_body;
    if let Some(why) = unsupported(sig, body) {
        return Err(why);
    }
    let def = prog.fns.get(f.index());
    let foreign = def.is_some_and(|d| d.decl.body.is_none() && !d.is_std);
    let mut inf = Inferred::of_signature(sig, decl, tys);
    // A summary from a signature performs each effect of its row.
    inf.all_performed = true;
    inf.ret_given = true;
    if !body {
        foreign_fn_parts(decl, tys, &|i| changes_param(sig, i), &mut inf);
        // A foreign function can run a function value on another thread
        // (the old lowering, `Lower::callee_task_runs`, stage R0f); a
        // function of the prelude (`http.serve`) pins its tasks.
        if foreign {
            for r in &mut inf.runs {
                r.how.thread = true;
            }
        }
        // A function with no body that performs can give a place of its
        // frame to an operation (plan stage F15).
        inf.gives_frame = !inf.named.is_empty();
        // It can change a place that the result of an operation of a caller
        // points into (stage R0h): only an operation whose result holds a
        // reference gives one.
        inf.caller_muts = tys.effects().iter().any(|e| {
            inf.named.contains(&e.identity)
                && e.ops
                    .iter()
                    .any(|o| crate::props::ir_props(tys, o.ret).holds_refs)
        });
        inf.caller_reads = inf.caller_muts;
    }
    // A foreign function that changes an `rc` object can put each argument
    // there (stage F13, as `Lower::group_stores_of`).
    if foreign {
        for m in &sig.effects.muts {
            if let SigRoot::Group(a) = m.root {
                foreign_group_puts(decl, tys, weft_ir::AdtId(u32_of(a.index())), &mut inf);
            }
        }
    }
    let mut s = build(prog, sig, decl, tys, &inf);
    let e = &sig.effects;
    s.only_self =
        e.named.is_empty() && !e.multi && e.muts.iter().all(|m| m.root == SigRoot::Param(0));
    Ok(s)
}

/// The summary of a function with the signature `sig` (its parameters, its
/// stated places and its types; `decl` is the declaration of the IR) and the
/// inferred parts `inf`.
///
/// The signature gives the parameters, the reads (the places of each
/// argument), the `@ uniq` parameters, the result and the stores. The parts
/// `inf` give the changed places, the effects (each one a perform and an
/// abort through the capability of a caller), `raises`, `multi`, `drops` and
/// `holds`. An effect of the row whose operation takes a reference lends
/// the places of each argument: a clause of a caller can change them. An
/// effect of the row also lends the places of the callers: a clause can
/// change a place that a result of an operation points into (`docs/ir.md`
/// 6.7, "An operation of a caller").
pub fn build(
    prog: &crate::Program,
    sig: &FnSig,
    decl: &FnDecl,
    tys: &TyTable,
    inf: &Inferred,
) -> Summary {
    let declared = |i: usize| decl.params.get(i).copied();
    let u = u32_of;
    let mut s = Summary::default();
    for (i, p) in sig.params.iter().enumerate() {
        s.params.push(ParamIface {
            name: p.name.clone(),
            root: sig_root(sig, i),
            in_place: p.place.as_ref().map(sig_place),
        });
        s.reads.push(IPlace::root(IRoot::Param(u(i))));
        let by_ref = declared(i).is_some_and(|t| is_ref(tys, t));
        if p.uniq && by_ref {
            s.uniq_needs.insert(u(i));
        }
    }
    s.muts.clone_from(&inf.muts);
    s.row_muts.clone_from(&inf.row_muts);
    s.row_bounds.clone_from(&inf.row_bounds);
    s.held_results.clone_from(&inf.held_results);
    // An effect that is only in the row (a closure that the body gives back
    // performs it, issue #187) is a perform of the row: no abort, no
    // `multi`, and no lend at the call. The run of the closure does these.
    let performed = |n: &String| inf.all_performed || inf.performed.contains(n);
    count_parts(&mut s, inf);
    for name in &inf.named {
        let perform = Perform {
            effect: name.clone(),
            cap: CapIface::Row,
        };
        s.performs.insert(perform.clone());
        if !performed(name) {
            s.row_only.insert(name.clone());
            continue;
        }
        s.aborts.insert(Abort::Perform(perform));
        if effect_multi(prog, name) {
            s.multi = true;
        }
    }
    if inf.raises {
        s.aborts.insert(Abort::Raises);
    }
    if inf.assert {
        s.aborts.insert(Abort::Assert);
    }
    if inf.multi {
        s.multi = true;
        s.unknown_multi = true;
    }
    if inf
        .named
        .iter()
        .any(|n| performed(n) && effect_lends(prog, n))
    {
        s.lends = (0..sig.params.len())
            .map(|i| IPlace::root(IRoot::Param(u(i))))
            .collect();
    }
    if inf.named.iter().any(performed) {
        s.lends.push(IPlace::wild(IRoot::Caller));
    }
    s.ret = ret_of(sig, decl, tys);
    // A reference parameter that the body changes can keep what the other
    // arguments give: the run node checks the types (R3RT6). The body can
    // also store through a reference that a parameter holds, also a
    // by-value parameter (`out[0].push(..)`, hole H-C, stage F10.2).
    for (j, &tj) in decl.params.iter().enumerate() {
        if !is_ref(tys, tj) && !byval_refs(tys, tj) {
            continue;
        }
        let mut flows = Vec::new();
        for (i, &ti) in decl.params.iter().enumerate() {
            if i == j {
                continue;
            }
            // `Held(i)` holds only for an argument whose type with the type
            // arguments of the call is a reference (`Sigma::helds`).
            flows.push(Flow::Held(u(i)));
            if holds_refs(tys, ti) {
                flows.push(Flow::Into(u(i)));
            } else if tys.mentions_param(ti) {
                flows.push(Flow::Value(u(i)));
            }
        }
        if !flows.is_empty() {
            s.stores.push(Store { into: u(j), flows });
        }
    }
    s.drops.clone_from(&inf.drops);
    s.holds.clone_from(&inf.holds);
    s.lost.clone_from(&inf.lost);
    s.forks.clone_from(&inf.forks);
    s.relocates.clone_from(&inf.relocates);
    s.copied.clone_from(&inf.copied);
    s.held_over.clone_from(&inf.held_over);
    s.runs.clone_from(&inf.runs);
    s.ret.fns = inf.ret_fns.iter().cloned().collect();
    s.ret.linear = inf.ret_linear;
    s.ret.many = inf.ret_many;
    s.ret.sure = inf.ret_sure();
    s.ret.given = inf.ret_given;
    for p in &inf.ret_places {
        if !s.ret.places.contains(p) {
            s.ret.places.push(p.clone());
        }
    }
    put_parts(&mut s, inf);
    s.gives_frame = inf.gives_frame;
    s.frame_held = inf.frame_held.iter().cloned().collect();
    s.self_kept = inf.self_kept.iter().cloned().collect();
    s.row_refs.clone_from(&inf.row_refs);
    s.caller_muts = inf.caller_muts;
    s.caller_reads = inf.caller_reads;
    s.unknown_runs = inf.unknown_runs;
    s.dups = inf.dups.iter().copied().collect();
    s.op_places.clone_from(&inf.op_places);
    s.pins = inf.pins;
    s.joins.clone_from(&inf.joins);
    s.abort_joins.clone_from(&inf.abort_joins);
    s.task_effects.clone_from(&inf.task_effects);
    s.waits = waits_part(inf);
    s.reentry.clone_from(&inf.reentry);
    s.only_self = inf.named.is_empty()
        && inf.runs.is_empty()
        && !inf.multi
        && inf
            .muts
            .iter()
            .all(|(m, _)| matches!(m.root, IRoot::Param(0) | IRoot::Held(0)))
        && inf
            .lends
            .iter()
            .all(|l| matches!(l.root, IRoot::Param(0) | IRoot::Held(0)));
    s
}

/// The part `waits` of a summary from the inferred parts `inf` (follow-up
/// F19.5).
pub fn waits_part(inf: &Inferred) -> BTreeMap<String, super::summary::Wait> {
    inf.waits
        .iter()
        .map(|(e, (ws, rs))| {
            (
                e.clone(),
                super::summary::Wait {
                    writes: ws.iter().cloned().collect(),
                    reads: rs.iter().cloned().collect(),
                },
            )
        })
        .collect()
}

/// Gives summary `s` the parts `puts`, `put_fns` and the inferred `reads`
/// of `inf` (stage F13), and the inferred `lends` (follow-up F13.2).
pub fn put_parts(s: &mut Summary, inf: &Inferred) {
    for r in &inf.reads {
        if !s.reads.contains(r) {
            s.reads.push(r.clone());
        }
    }
    for (into, refs) in &inf.puts {
        match s.puts.iter_mut().find(|(k, _)| k == into) {
            Some((_, have)) => {
                for r in refs {
                    if !have.contains(r) {
                        have.push(r.clone());
                    }
                }
            }
            None => s.puts.push((into.clone(), refs.iter().cloned().collect())),
        }
    }
    s.stale.extend(inf.stale.iter().cloned());
    s.stale_again.extend(inf.stale_again.iter().cloned());
    s.self_read.extend(inf.self_read.iter().cloned());
    s.put_many |= inf.put_many;
    for (into, fns) in &inf.put_fns {
        s.put_fns
            .push((into.clone(), fns.iter().cloned().collect()));
    }
    for l in &inf.lends {
        if !s.lends.contains(l) {
            s.lends.push(l.clone());
        }
    }
    s.code_lends = inf.lends.iter().cloned().collect();
}

/// The `EffectSig` of a summary (`docs/ir.md` 6.8).
///
/// It is for the users of the signatures outside fact generation: W0701,
/// `weft deps`, the `pins` part that the interpreter reads. The parts of a
/// summary of a body of group A
/// are the changed places, the effects through the capability of a caller,
/// `raises`, `drops` and `holds`; the other parts are empty.
///
/// A changed place becomes a signature place of its parameter (a `Held`
/// root is the parameter with a first `Held` step) or of its `rc` group,
/// with the text of the parameter and of its steps, at most
/// [`crate::infer::SIG_PLACE_STEPS`] steps (as the old inference).
pub fn to_effect_sig(prog: &crate::Program, sum: &Summary) -> EffectSig {
    let mut out = EffectSig {
        pins: sum.pins,
        ..EffectSig::default()
    };
    let most = crate::infer::SIG_PLACE_STEPS as usize;
    // A change of a closure that the body gives back is in the row too.
    for (m, _) in sum.muts.iter().chain(&sum.row_muts) {
        let name = |i: u32| {
            sum.params
                .get(i as usize)
                .map_or_else(|| format!("parameter {i}"), |p| p.name.clone())
        };
        let (root, mut steps, mut text) = match m.root {
            IRoot::Param(i) => (SigRoot::Param(i as usize), Vec::new(), name(i)),
            IRoot::Held(i) => (
                SigRoot::Param(i as usize),
                vec![SigStep::Held],
                format!("*{}", name(i)),
            ),
            IRoot::Group(a) => {
                let id = crate::AdtId(a.index());
                let text = prog
                    .adts
                    .get(id.index())
                    .map_or_else(|| format!("group {}", a.0), |d| d.name.clone());
                (SigRoot::Group(id), Vec::new(), text)
            }
            _ => continue,
        };
        for st in &m.steps {
            match st {
                IStep::Step(step, t) => {
                    text.push_str(t);
                    steps.push(SigStep::Step(*step, t.clone()));
                }
                IStep::Wild => {
                    text.push_str("..");
                    steps.push(SigStep::Wild);
                }
                IStep::Seg {
                    label,
                    hi,
                    unstable,
                } => steps.push(SigStep::Seg {
                    label: *label as usize,
                    hi: *hi,
                    unstable: *unstable,
                }),
            }
        }
        steps.truncate(most);
        let sp = SigPlace { root, steps, text };
        if !out.muts.contains(&sp) {
            out.muts.push(sp);
        }
    }
    for p in &sum.performs {
        if p.cap == CapIface::Row {
            out.named.insert(p.effect.clone());
        }
    }
    out.raises = sum.aborts.contains(&Abort::Raises);
    out.multi = sum.unknown_multi;
    out.task_effects.clone_from(&sum.task_effects);
    out.drops = sum.drops.iter().map(|&j| j as usize).collect();
    out.holds = sum.holds.iter().map(|&j| j as usize).collect();
    out
}

/// True if the part of the result at `path` (tuple indices), of type `t`, can
/// hold a reference with no stated place.
///
/// A reference `&X in p` has all its places in the signature: the body must
/// give a reference into `p` (W0204). The references in the value of type `X`
/// are behind it. A caller finds them in the state of the place, as for
/// `&v[0]`. If the result had them too, a new store of `&r.d[0]` through the
/// result `r` would make places below them, and the number of places would
/// grow with each call.
fn has_unstated_part(sig: &FnSig, tys: &TyTable, t: TyId, path: &mut Vec<usize>) -> bool {
    match tys.try_get(t) {
        Some(Ty::Ref(_)) => !sig.ret_places.iter().any(|r| r.path == *path),
        Some(Ty::Tuple(ts)) => ts.iter().enumerate().any(|(i, &x)| {
            path.push(i);
            let open = has_unstated_part(sig, tys, x, path);
            path.pop();
            open
        }),
        _ => count_refs(tys, t, 0) > 0 || tys.mentions_param(t),
    }
}

/// The part `ret` of a signature: the stated places of the result (a part of
/// a tuple result for a stated place inside it), and the places that flow
/// from the arguments if a reference of the result has no stated place or
/// the result names a type parameter (`Lower::call_flows`).
///
/// If each reference of the result has a stated place, nothing flows from the
/// arguments ([`has_unstated_part`]).
fn ret_of(sig: &FnSig, decl: &FnDecl, tys: &TyTable) -> Ret {
    let mut r = Ret::default();
    let tuple = matches!(tys.try_get(decl.ret), Some(Ty::Tuple(_)));
    for rp in &sig.ret_places {
        let p = sig_place(&rp.place);
        match rp.path.first() {
            Some(&k) if tuple => {
                let k = u32::try_from(k).unwrap_or(u32::MAX);
                match r.parts.iter_mut().find(|(i, _, _)| *i == k) {
                    Some((_, ps, uniq)) => {
                        ps.push(p);
                        *uniq &= rp.uniq;
                    }
                    None => r.parts.push((k, vec![p], rp.uniq)),
                }
            }
            _ => {
                r.places.push(p);
                r.uniq = rp.uniq;
            }
        }
    }
    let unstated = count_refs(tys, decl.ret, 0) > sig.ret_places.len();
    if has_unstated_part(sig, tys, decl.ret, &mut Vec::new())
        && (unstated || tys.mentions_param(decl.ret))
    {
        for (i, &t) in decl.params.iter().enumerate() {
            let i = u32::try_from(i).unwrap_or(u32::MAX);
            // With no stated place, the result can point anywhere inside an
            // argument that can hold a reference (`Lower::flow_refs`).
            if unstated && holds_refs(tys, t) {
                r.flows.push(IPlace::wild(IRoot::Param(i)));
            } else if !is_ref(tys, t) && tys.mentions_param(t) {
                r.flows.push(IPlace::root(IRoot::Param(i)));
            }
            // Only an argument whose type with the type arguments of the call
            // is a reference has places behind it (`Sigma::helds`).
            r.flows.push(IPlace::root(IRoot::Held(i)));
        }
    }
    r
}

#[cfg(test)]
mod tests {
    use super::{covers, join_muts, IPlace, IRoot, IStep};
    use weft_facts::{Step, StepKind};

    /// [`join_muts`] with a comparison of each pair (its first form).
    fn join_slow(muts: &mut Vec<(IPlace, u32)>, o: &[(IPlace, u32)]) -> bool {
        let mut grew = false;
        for (m, idx) in o {
            if muts.iter().any(|(k, _)| covers(k, m)) {
                continue;
            }
            muts.retain(|(k, _)| !covers(m, k));
            muts.push((m.clone(), *idx));
            grew = true;
        }
        grew
    }

    /// The index of [`join_muts`] gives the result of the comparisons of
    /// each pair, on random rows (also with wildcard steps, splits, texts
    /// that differ, and rows of more than eight places).
    #[test]
    fn join_muts_is_the_join_of_each_pair() {
        let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next = |m: u64| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            u32::try_from((seed >> 33) % m).unwrap_or(0)
        };
        let place = |next: &mut dyn FnMut(u64) -> u32| {
            let root = if next(2) == 0 {
                IRoot::Param(next(2))
            } else {
                IRoot::Held(0)
            };
            let len = next(4);
            let steps = (0..len)
                .map(|_| match next(6) {
                    0 => IStep::Wild,
                    1 => IStep::Seg {
                        label: next(2),
                        hi: next(2) == 0,
                        unstable: true,
                    },
                    k => IStep::Step(
                        Step {
                            kind: StepKind::Field { id: next(3) },
                            unstable: k == 5,
                        },
                        format!(".f{}", next(2)),
                    ),
                })
                .collect();
            IPlace { root, steps }
        };
        for _ in 0..2000 {
            let a: Vec<(IPlace, u32)> = (0..next(20)).map(|i| (place(&mut next), i)).collect();
            let b: Vec<(IPlace, u32)> = (0..next(20)).map(|i| (place(&mut next), i)).collect();
            let mut start: Vec<(IPlace, u32)> = Vec::new();
            join_slow(&mut start, &a);
            let (mut fast, mut slow) = (start.clone(), start);
            let g1 = join_muts(&mut fast, &b);
            let g2 = join_slow(&mut slow, &b);
            assert_eq!((g1, &fast), (g2, &slow), "{a:?} {b:?}");
        }
    }
}
