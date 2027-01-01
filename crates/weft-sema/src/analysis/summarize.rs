//! `summarize`: the summary of a body from its facts (`docs/ir.md` 6.7).
//!
//! The fact generator writes the facts of the component of a function body
//! with the summaries of its callees. [`summarize`] projects these facts onto
//! the interface of the function, by the part of each relation in `RELS`
//! (`crate::factgen::rels`):
//!
//! - `mutates_at` (part `muts`): each changed place whose root is a place
//!   of the interface (the pointee of a parameter, what the references
//!   behind a parameter point into, an `rc` group), and each changed place
//!   of a by-value parameter with no reference in its type. The old
//!   inference names such a change in the row, so W0701 asks for it. At a
//!   call, σ gives such a parameter no place, so the caller applies nothing
//!   (`super::apply::Sigma::args`). A change below a wildcard place is a
//!   change of its base, as the old inference says (`mut(p..)` is
//!   `mut(p)`). A place that another changed place covers adds nothing.
//! - `escapes_at` (part `performs`): each effect that a node performs
//!   through the capability of a caller.
//! - `may_abort` (part `aborts`): a failure of the runtime (`raises`) of a
//!   callee, and an `assert` of the body or of a callee (stage F7). An abort
//!   of an effect comes with its perform.
//! - `multi_at` (part `multi`): a callee that can resume more than once with
//!   no effect of its row that says so.
//!
//! The other parts of the summary of a function with no stated row come from
//! its signature: the parameters, the reads, the result, the stores, the
//! `@ uniq` parameters (`super::sig::build`). The parts `drops`, `holds`
//! and `forks` of a generic body come from its facts
//! (`crate::factgen::generic`, plan stage F20).

use std::collections::{BTreeMap, HashMap};

use weft_facts::{FnFacts, PlaceId, Step, StepKind};
use weft_ir::{BodyId, Callee, LocalId, TermKind, TyTable};

use super::sig::{holds_refs, is_ref, Inferred};
use super::summary::{Abort, IPlace, IRoot, IStep, Summaries};
use crate::factgen::alpha::{Role, Roots};
use crate::program::FnSig;

/// The by-value parameters of body `entry` whose type holds no reference,
/// by local: the old inference names a change of such a parameter in the
/// row (`mut(v)` for `v: Vec<u64>`).
pub fn owned_params(ir: &weft_ir::Program, tys: &TyTable, entry: BodyId) -> BTreeMap<LocalId, u32> {
    let mut out = BTreeMap::new();
    let Some(b) = ir.bodies.get(entry.index()) else {
        return out;
    };
    for (i, &l) in b.params.iter().enumerate() {
        let Some(d) = b.locals.get(l.index()) else {
            continue;
        };
        if matches!(d.kind, weft_ir::LocalKind::Param(_))
            && !is_ref(tys, d.ty)
            && !holds_refs(tys, d.ty)
        {
            out.insert(l, u32::try_from(i).unwrap_or(u32::MAX));
        }
    }
    out
}

/// The interface place of fact place `p`, with its callee root index.
///
/// `p` is a place of the component of function body `entry`. The result is
/// `None` if the root of `p` is not a root of the interface. `owned` are the
/// by-value parameters with no reference ([`owned_params`]): a place of such
/// a parameter is a place of its `Param` root, as the old inference says.
pub fn interface_place(
    facts: &FnFacts,
    roots: &Roots,
    entry: BodyId,
    sig: &FnSig,
    owned: &BTreeMap<LocalId, u32>,
    p: PlaceId,
) -> Option<(IPlace, u32)> {
    let info = facts.places.get(p.index())?;
    let (root, idx) = match roots.role(info.root)? {
        Role::Local((b, l)) if b == entry && owned.contains_key(&l) => {
            let i = owned.get(&l).copied()?;
            (IRoot::Param(i), super::sig::sig_root(sig, i as usize))
        }
        Role::Param(b, i) if b == entry => (IRoot::Param(i), super::sig::sig_root(sig, i as usize)),
        Role::Held(b, i) if b == entry => (IRoot::Held(i), super::sig::sig_root(sig, i as usize)),
        Role::Group => {
            let a = roots.group_adt(info.root)?;
            (
                IRoot::Group(a),
                crate::roots::group(crate::AdtId(a.index())),
            )
        }
        _ => return None,
    };
    Some((IPlace::cut(root, steps_of(facts, p)), idx))
}

/// The pairs of `Summary::self_kept` of a function: two places that one
/// parameter gives (`f((&v, &v[0]))`, `apply::many_refs`), or a place that a
/// parameter gives and a place in an `Rc` object. The body sees them as
/// separate places, but a caller can give a reference into the object and a
/// handle of it (`f(&w.v, w)`). The call checks two places of parameters
/// with the rule of its arguments.
fn group_pairs(
    pairs: &[super::apply::Pair],
    place: &dyn Fn(PlaceId) -> Option<IPlace>,
) -> std::collections::BTreeSet<(IPlace, IPlace, super::summary::Clash)> {
    let group = |p: &IPlace| matches!(p.root, IRoot::Group(_));
    let param = |p: &IPlace| match p.root {
        IRoot::Param(i) | IRoot::Held(i) => Some(i),
        _ => None,
    };
    pairs
        .iter()
        .filter_map(|&(m, k, how)| Some((place(m)?, place(k)?, how)))
        .filter(|(m, k, _)| match (param(m), param(k)) {
            (Some(i), Some(j)) => i == j,
            (None, None) => false,
            _ => group(m) || group(k),
        })
        .collect()
}

/// The steps of fact place `p` from its root, each with its text: a
/// wildcard step (also of a one-place instance) is the wildcard step, and a
/// side of a split is an element step (a caller makes its own splits).
fn steps_of(facts: &FnFacts, p: PlaceId) -> Vec<IStep> {
    let mut out = Vec::new();
    let mut at = p;
    while let Some(parent) = facts.places.get(at.index()).and_then(|i| i.parent) {
        let Some(info) = facts.places.get(at.index()) else {
            break;
        };
        if let Some(&s) = info.steps.last() {
            let step = if weft_facts::is_wild_step(&s) {
                IStep::Wild
            } else if let StepKind::Seg { .. } = s.kind {
                let elem = Step {
                    kind: StepKind::Elem,
                    unstable: s.unstable,
                };
                IStep::Step(elem, "[]".to_string())
            } else {
                let before = facts
                    .places
                    .get(parent.index())
                    .map_or(0, |i| i.display.len());
                let text = info.display.get(before..).unwrap_or("");
                IStep::Step(s, text.to_string())
            };
            out.push(step);
        }
        at = parent;
    }
    out.reverse();
    out
}

/// The parts of effect inference of the function body `entry`.
///
/// They come from the facts `facts` of its component `comp` and the roots
/// `roots` of its fact generation; `sig` is its signature. `ir` is the IR,
/// and `sums` the summaries that the fact generation applied at the calls.
///
/// Only the first `nodes` nodes of `facts` are nodes of the body: the nodes
/// of its closure bodies come after them (stage F11). A closure acts on the
/// interface where it runs, at a call of the body: `applied` are the aborts
/// (a failure, an `assert`) of the summaries that the body applies at its
/// calls of function values.
#[allow(clippy::too_many_arguments)]
pub fn summarize(
    ir: &weft_ir::Program,
    tys: &TyTable,
    sums: &Summaries,
    facts: &FnFacts,
    roots: &Roots,
    comp: &[BodyId],
    entry: BodyId,
    sig: &FnSig,
    nodes: usize,
    applied: &std::collections::BTreeSet<Abort>,
    fv: &FnParts<'_>,
) -> Inferred {
    let mut out = Inferred::default();
    let mut changed = Inferred::default();
    let owned = owned_params(ir, tys, entry);
    // The function values (stage F12): the runs, and the values of the
    // result with the places of their environments.
    let place = |p: PlaceId| -> Option<IPlace> {
        if let Some((ip, _)) = interface_place(facts, roots, entry, sig, &owned, p) {
            return Some(ip);
        }
        let info = facts.places.get(p.index())?;
        matches!(roots.role(info.root), Some(Role::Caller))
            .then(|| IPlace::cut(IRoot::Caller, steps_of(facts, p)))
    };
    // A run gets a reference into a local of the body (`f(&x)`): the frame
    // of the run node, which ends at its `FrameEnd` (F3-2).
    let run_place = |p: PlaceId| -> Option<IPlace> {
        place(p).or_else(|| {
            let info = facts.places.get(p.index())?;
            match roots.role(info.root) {
                Some(Role::Local(_) | Role::Frame(_) | Role::State(_) | Role::Cell(_)) => {
                    Some(IPlace::wild(IRoot::Frame))
                }
                _ => None,
            }
        })
    };
    let mut runs = runs_of(
        ir,
        &|r| from_runs(facts, roots, fv.runs, r),
        fv.runs,
        false,
        &run_place,
        ir.body(entry),
    );
    // A run that gets a place of the frame reaches what the references
    // there point into (issue #171): the part `frame_held`.
    for (r, _) in fv.runs {
        if r.capture
            || !r
                .places
                .iter()
                .any(|&q| place(q).is_none() && run_place(q).is_some())
        {
            continue;
        }
        changed
            .frame_held
            .extend(r.deep.iter().filter_map(|&q| place(q)));
    }
    changed.self_kept = group_pairs(fv.self_kept, &place);
    // A change through the result of an operation of a caller (hole hunt
    // round 82): a clause can give back the place of a parameter.
    let pairs = fv.caller_kept.iter();
    let pairs = pairs.filter_map(|&(m, k, how)| Some((place(m)?, place(k)?, how)));
    let param = |p: &IPlace| matches!(p.root, IRoot::Param(_) | IRoot::Held(_));
    let with_caller = |a: &IPlace, b: &IPlace| a.root == IRoot::Caller && param(b);
    changed
        .self_kept
        .extend(pairs.filter(|(m, k, _)| with_caller(m, k) || with_caller(k, m)));
    for r in &mut runs {
        r.then = fv.then_runs.contains(&(r.param, r.capture));
        r.before = fv.before_runs.contains(&(r.param, r.capture));
    }
    // How the body runs a value of its interface as a task (plan stage F19):
    // the places of a parameter and of an `rc` group (a caller gives the
    // others). A change through an `rc` handle while the task runs is a
    // change of the group (Phase R removal, RC-RACE).
    let iface = |q: &PlaceId| {
        place(*q).filter(|ip| matches!(ip.root, IRoot::Param(_) | IRoot::Held(_) | IRoot::Group(_)))
    };
    // A run that code of a caller can do on another thread (a value that
    // an unknown function value reaches, `task` with no task of the body):
    // the worst way, as a foreign function.
    apply_hows(&mut runs, fv.task_hows, &iface);
    // The tasks that run while the body runs a value of its interface as
    // plain code (stage R0e fix, OR7): the places of a parameter and of an
    // `rc` group (a caller gives the others).
    apply_during(
        &mut runs,
        fv.during,
        &|q: &PlaceId| {
            place(*q)
                .filter(|ip| matches!(ip.root, IRoot::Param(_) | IRoot::Held(_) | IRoot::Group(_)))
        },
        &|q| of_caller(facts, roots, *q),
    );
    changed.multi |= fv.code_multi;
    changed.unknown_runs |= fv.code_unknown;
    changed.dups = super::dups::dups_of(ir, tys, fv, entry);
    changed.op_places = op_places(fv.op_places, &run_place);
    changed.caller_muts |= fv.caller_muts;
    changed.caller_reads |= fv.caller_reads;
    for r in &runs {
        super::sig::join_run(&mut changed.runs, r);
    }
    let ret_ty = ir
        .bodies
        .get(entry.index())
        .and_then(|b| b.local(b.ret))
        .map(|d| d.ty);
    // A result of a type parameter can be a function value too (plan stage
    // F20): a caller gives the type.
    if ret_ty.is_some_and(|t| crate::props::ir_has_fns(tys, t) || tys.mentions_param(t)) {
        let (fns, places, caps) = ret_fns_of((ir, tys), fv.returns, fv.made, entry, &place);
        made_effects(sums, sig, (&fns, &caps), &mut changed);
        let all: Vec<_> = fns.iter().cloned().collect();
        let sure = ret_sure(ir, tys, fv.returns, entry, &all);
        changed.ret_unsure = all
            .iter()
            .filter_map(|f| match f {
                super::summary::RetFn::Param(i) if !sure.contains(i) => Some(*i),
                _ => None,
            })
            .collect();
        changed.ret_fns = fns;
        changed.ret_places = places;
        changed.ret_linear = ret_linear(ir, tys, fv.returns, entry);
        changed.ret_many = ret_many(ir, fv.returns, entry);
    }
    changed.ret_given = ret_given(ir, facts, roots, fv.returns, entry);
    changed
        .stale
        .extend(fv.stale.iter().filter_map(|&q| place(q)));
    changed
        .stale_again
        .extend(fv.stale_again.iter().filter_map(|&q| place(q)));
    changed
        .self_read
        .extend(fv.self_read.iter().filter_map(|&q| place(q)));
    // The values that the body puts into the heap slots of interface places
    // (stage F13): the closures there have their effects in the row too.
    for (into, (fns, places, caps)) in stored_parts_of(
        (ir, tys),
        facts,
        roots,
        fv.returns,
        fv.made,
        entry,
        &place,
        false,
    ) {
        made_effects(sums, sig, (&fns, &caps), &mut changed);
        if !places.is_empty() {
            changed.puts.entry(into.clone()).or_default().extend(places);
        }
        if !fns.is_empty() {
            changed.put_fns.entry(into).or_default().extend(fns);
            changed.put_many |= put_many(fv.returns);
        }
    }
    for (into, refs, fns) in generic_puts(ir, tys, roots, entry, fv.runs) {
        changed.puts.entry(into.clone()).or_default().extend(refs);
        if !fns.is_empty() {
            changed.put_fns.entry(into).or_default().extend(fns);
        }
    }
    let own = super::dups::own_dups(
        ir,
        tys,
        entry,
        changed
            .put_fns
            .iter()
            .map(|(k, v)| (k, super::dups::stores_own(k, v))),
    );
    changed.dups.extend(own);
    for &(n, m) in &facts.mutates_at {
        if n.index() >= nodes {
            continue;
        }
        let base = facts.wild_base(m).unwrap_or(m);
        if let Some(mp) = interface_place(facts, roots, entry, sig, &owned, base) {
            changed.muts.push(mp);
        } else if facts
            .places
            .get(base.index())
            .is_some_and(|i| matches!(roots.role(i.root), Some(Role::Caller)))
        {
            // A change through a reference of the result of an operation of
            // a caller (stage R0h, D3 form R).
            changed.caller_muts = true;
        }
    }
    // A closure that a callee gives back changes these places when it
    // runs. A body that gives the closure on has them in its row too, as
    // for an effect that is only in the row (issue #187).
    for &(n, m) in fv.row_muts_at {
        if n.index() >= nodes {
            continue;
        }
        let base = facts.wild_base(m).unwrap_or(m);
        if let Some(mp) = interface_place(facts, roots, entry, sig, &owned, base) {
            changed.row_muts.push(mp);
        }
    }
    // A place that the body lends at a node of its own (`lends_mut`) and
    // that only `row_muts` names: the call changes it, as before the part
    // `row_muts`. So the summary covers each change of the body (the
    // summary check, gap 3).
    let lent: Vec<IPlace> = facts
        .lends_mut
        .iter()
        .filter(|(n, _)| n.index() < nodes)
        .filter_map(|&(_, m)| {
            let base = facts.wild_base(m).unwrap_or(m);
            interface_place(facts, roots, entry, sig, &owned, base).map(|x| x.0)
        })
        .collect();
    // One place is at or below the other.
    let below = |a: &IPlace, b: &IPlace| a.root == b.root && a.steps.starts_with(&b.steps);
    let near = |a: &IPlace, b: &IPlace| below(a, b) || below(b, a);
    let kept: Vec<(IPlace, u32)> = changed
        .row_muts
        .iter()
        .filter(|(rp, _)| lent.iter().any(|l| near(l, rp)))
        .cloned()
        .collect();
    changed.muts.extend(kept);
    changed.muts.sort();
    changed.row_muts.sort();
    changed.row_muts.dedup();
    changed.muts.dedup();
    if comp.len() == 1 {
        ret_locals(ir, facts, roots, fv, entry, nodes, &mut changed);
    }
    // The code that the body runs and that a caller does not run again (code
    // of a caller of a value that the body does not know, the captures of a
    // closure that a callee made): a change through the places of the
    // interface that it gets is a lend of the body (follow-up F13.2).
    for &(n, l) in fv.lends {
        if n.index() >= nodes {
            continue;
        }
        let base = facts.wild_base(l).unwrap_or(l);
        if let Some(ip) = place(base) {
            changed.lends.insert(ip);
        }
    }
    // The reads of a place of an `rc` object: the signature gives the reads
    // of the parameters (stage F13, the summary oracle).
    for &(n, r) in &facts.reads_at {
        if n.index() >= nodes {
            continue;
        }
        let base = facts.wild_base(r).unwrap_or(r);
        if let Some((ip, _)) = interface_place(facts, roots, entry, sig, &owned, base) {
            if matches!(ip.root, IRoot::Group(_)) {
                changed.reads.insert(ip);
            }
        }
    }
    let made_named = changed.named.clone();
    out.join(&changed);
    out.named = facts
        .escapes_at
        .iter()
        .filter(|(n, _)| n.index() < nodes)
        .map(|(_, e)| e.clone())
        .collect();
    out.performed = out
        .named
        .iter()
        .filter(|e| {
            facts.escapes_at.iter().any(|(n, f)| {
                f == *e && n.index() < nodes && !fv.row_only_at.contains(&(*n, f.clone()))
            })
        })
        .cloned()
        .collect();
    let names: std::collections::BTreeSet<String> = out
        .named
        .iter()
        .chain(&sig.effects.named)
        .cloned()
        .collect();
    let counts = perform_counts((ir, sums), facts, (entry, nodes), fv, &names);
    out.again = counts.again;
    out.skips = counts.skips;
    out.under_two = counts.under_two;
    out.unordered = counts.unordered;
    out.late = counts.late;
    out.late_two = counts.late_two;
    out.returns = body_returns(ir, tys, sums, entry);
    out.firsts = counts.firsts;
    out.leads = counts.leads;
    out.follows = counts.follows;
    out.afters = counts.afters;
    out.loose = counts.loose;
    out.named.extend(made_named);
    // An effect that only a closure that the body gives performs: the body
    // does not perform it.
    let made: Vec<String> = out.named.difference(&names).cloned().collect();
    out.skips.extend(made.iter().cloned());
    out.under_two.extend(made.iter().cloned());
    out.late.extend(made.iter().cloned());
    out.late_two.extend(made.iter().cloned());
    out.loose.extend(made.iter().cloned());
    out.unordered.extend(made);
    out.raises |= applied.contains(&Abort::Raises);
    out.assert |= applied.contains(&Abort::Assert);
    out.gives_frame |= gives_frame(ir, tys, sums, (facts, roots, fv.cap_given), comp, nodes);
    // The bodies inside a closure body run when the closure runs: the
    // summary of the closure has their aborts (stage R0d).
    for &b in comp
        .iter()
        .filter(|&&b| crate::factgen::alpha::unit_closure(ir, b).is_none())
    {
        let Some(body) = ir.bodies.get(b.index()) else {
            continue;
        };
        for blk in &body.blocks {
            if let TermKind::Assert { .. } = blk.term.kind {
                out.assert = true;
            }
            // A child failure at a `join`, at `ScopeWait` or at a `fork`
            // that no local `Fail` handler stops raises past the function
            // (plan stages F18 and F19).
            if matches!(
                blk.term.kind,
                TermKind::Join { .. } | TermKind::ScopeWait { .. } | TermKind::Fork { .. }
            ) && !blk.cleanup
            {
                let ds = crate::factgen::frames::destinations(ir, tys, sums, b, &blk.term.kind);
                if !ds.is_empty()
                    && !ds
                        .iter()
                        .any(|d| matches!(d, crate::factgen::frames::Dest::Handler { .. }))
                {
                    out.raises = true;
                }
            }
            let TermKind::Call {
                callee: Callee::Fn(f, _),
                caps,
                ..
            } = &blk.term.kind
            else {
                continue;
            };
            let Ok(s) = sums.get(*f) else {
                continue;
            };
            // In a program with tasks, a local `Fail` handler stops the
            // failure of the callee (as the old lowering, `raise_here`;
            // plan stage F18). The other programs keep the rule of F7.
            let caught = !ir.spawns.is_empty()
                && matches!(caps, weft_ir::CapArgs::Lexical(e)
                if matches!(
                    crate::factgen::frames::resolve(ir, tys, *e, "Fail", true),
                    crate::factgen::frames::Dest::Handler { .. }
                ));
            if s.aborts.contains(&Abort::Raises) && !caught {
                out.raises = true;
            }
            if s.aborts.contains(&Abort::Assert) {
                out.assert = true;
            }
            if s.unknown_multi {
                out.multi = true;
            }
            // A program with no spawn keeps the part of the old inference
            // (a callee of the runtime that pins, `http.serve`).
            if s.pins && !ir.spawns.is_empty() {
                out.pins = true;
            }
        }
    }
    out.pins |= task_pins(facts, fv.code_opaque);
    out.joins.extend(fv.joins.iter().copied());
    out.abort_joins.extend(fv.abort_joins.iter().copied());
    out.task_effects.extend(fv.task_effects.iter().cloned());
    // The tasks that run while the body waits at an operation of a handler
    // of a caller (follow-up F19.5, issue #50). A clause of the body can start
    // a task and wait there too: its nodes are nodes of the component (hole
    // hunt round 23).
    out.waits = super::tasks::waits_of(facts, usize::MAX, fv.waits, &[], &place);
    out
}

/// The part `how` of each run of `runs` from the tasks of the body that run
/// a value of the interface (`hows`, plan stage F19); `iface` maps a place of
/// the facts to the interface. A run as a task with no such task is code of
/// a caller on another thread: the worst way (`foreign`).
fn apply_hows(
    runs: &mut [super::summary::Run],
    hows: &[crate::analysis::tasks::RawHow],
    iface: &dyn Fn(&PlaceId) -> Option<IPlace>,
) {
    let all: std::collections::BTreeSet<(u32, bool)> = runs
        .iter()
        .filter(|r| !r.result)
        .map(|r| (r.param, r.capture))
        .collect();
    for r in runs.iter_mut() {
        let mut mine = hows
            .iter()
            .filter(|h| h.param == r.param && h.capture == r.capture)
            .peekable();
        let unknown = r.task && mine.peek().is_none();
        // Code of a caller that gets the value can run its result too, also in
        // a task of the body (hole hunt round 38: `s.spawn(|| k(f, a))` with a
        // `k` that does `f()()`). Such a run has no name (`Run::via`).
        let code = r.result && r.task && r.via_only && r.via.is_empty();
        if unknown || code || (!r.result && mine.any(|h| h.foreign)) {
            r.how.foreign = true;
            // The worst way of code of a caller (as the old lowering, stage
            // R0f): on another thread (W0401, W0403), at the same time as
            // the other values of the interface. Two tasks of one value and
            // the changes of the code itself are not in the facts: a value
            // that changes a place is W0403 there, and two readers do not
            // race.
            r.how.thread = true;
            r.how
                .with
                .extend(all.iter().copied().filter(|&j| j != (r.param, r.capture)));
        }
    }
    // A task can run what a value gives back too (hole hunt round 31:
    // `s.spawn(|| { let q = m(); q() })`).
    let runs_of = |h: &crate::analysis::tasks::RawHow, r: &super::summary::Run| {
        r.param == h.param && r.capture == h.capture && (r.task || !r.result)
    };
    for h in hows {
        for r in runs.iter_mut().filter(|r| runs_of(h, r)) {
            // A task of a scope of the maker of a closure is a task of the maker
            // (`TaskHow::tasks`).
            r.task |= !h.maker;
            // A task of the body that is no run of the value by its own code
            // (issue #165).
            r.self_via &= h.self_via || h.maker;
            r.how.thread |= h.thread;
            let more = (h.twice, h.apart.as_ref());
            super::apart::join(&mut r.how.twice, &mut r.how.apart, more);
            r.how.with.extend(h.with.iter().copied());
            r.how.waits.extend(h.waits.iter().cloned());
            let runs = h.run_writes.iter().filter(|_| h.apart.is_none());
            let ws: Vec<IPlace> = h.writes.iter().chain(runs).filter_map(iface).collect();
            let rs: Vec<IPlace> = h.reads.iter().filter_map(iface).collect();
            // A value can have a how of the body and one of a maker.
            for (have, more) in [(&mut r.how.writes, ws), (&mut r.how.reads, rs)] {
                have.extend(more);
                have.sort();
                have.dedup();
            }
        }
    }
}

/// True if fact place `q` is a place of a caller that the body cannot name.
fn of_caller(facts: &FnFacts, roots: &Roots, q: PlaceId) -> bool {
    let info = facts.places.get(facts.wild_base(q).unwrap_or(q).index());
    info.is_some_and(|i| {
        matches!(
            roots.role(i.root),
            Some(crate::factgen::alpha::Role::Caller)
        )
    })
}

/// The part `during` of each plain run of `runs` from the tasks of the body
/// that run at its run nodes (`during`, stage R0e fix, OR7); `iface` maps a
/// place of the facts to the interface. A place with no interface place is
/// a place of the body only: a caller cannot give it to the value. A run of
/// a result of the value gets the places too. `caller` is true for a place of
/// a caller, which the part `over` can have (hole hunt round 82).
fn apply_during(
    runs: &mut [super::summary::Run],
    during: &[crate::analysis::tasks::RawDuring],
    iface: &dyn Fn(&PlaceId) -> Option<IPlace>,
    caller: &dyn Fn(&PlaceId) -> bool,
) {
    let over = |q: &PlaceId| {
        if caller(q) {
            return Some(IPlace {
                root: IRoot::Caller,
                steps: Vec::new(),
            });
        }
        iface(q)
    };
    for d in during {
        for r in runs
            .iter_mut()
            .filter(|r| r.param == d.param && r.capture == d.capture)
        {
            r.rest_caught |= d.caught;
            r.given_race |= d.given_race;
            for (have, more) in [
                (&mut r.during.writes, &d.writes),
                (&mut r.during.reads, &d.reads),
                (&mut r.rest.writes, &d.rest_writes),
                (&mut r.rest.reads, &d.rest_reads),
                (&mut r.given.writes, &d.given_writes),
                (&mut r.given.reads, &d.given_reads),
                (&mut r.later, &d.later),
            ] {
                have.extend(more.iter().filter_map(iface));
                have.sort();
                have.dedup();
            }
            r.over.extend(d.over.iter().filter_map(over));
            r.over.sort();
            r.over.dedup();
            // A value that the body also runs as a task (#78 item 2): a
            // caller applies such a run at the task nodes of the call only,
            // and does not check its part `during` there. The places of the
            // tasks that run with the plain run are places of the task run
            // too: the value runs while they change or read them.
            if r.task {
                for (have, more) in [
                    (&mut r.how.writes, &r.during.writes),
                    (&mut r.how.reads, &r.during.reads),
                ] {
                    have.extend(more.iter().cloned());
                    have.sort();
                    have.dedup();
                }
            }
        }
    }
}

/// True if a task of the facts `facts` is pinned for a reason in the body.
///
/// The rule `pinned` of `spec/weft.dl` (plan stage F18): a task captures a nonportable value, writes
/// through a captured reference that is not `@ uniq`, or runs code that the
/// analysis does not follow.
pub fn task_pins(facts: &FnFacts, skip: &[weft_facts::TaskId]) -> bool {
    facts.opaque.iter().any(|t| !skip.contains(t))
        || facts.captures.iter().any(|&(t, v)| {
            let info = facts.var(v);
            info.flags.nonportable || (facts.mut_through.contains(&(t, v)) && !info.flags.uniq)
        })
}

/// What a node gives to an operation, by node (`clause::Handlers::cap_given`).
type GivenAt = std::collections::BTreeSet<(weft_facts::NodeId, Option<PlaceId>)>;

/// True if a body can give a place of its own frame to an operation of a
/// caller (`Summary::gives_frame`, plan stage F15).
///
/// An effect leaves the body (`escapes_at` at a node of the function
/// component, the first `nodes` nodes), and a node that lets an effect
/// leave (also in a clause) gives the code there a place of a local (`call_arg`: an argument of a perform through the capability
/// of a caller, or of a call); or a call in the body runs a callee that
/// gives its frame and performs an effect that leaves the body (no local
/// handler of the body handles it), or runs a function value.
fn gives_frame(
    ir: &weft_ir::Program,
    tys: &TyTable,
    sums: &Summaries,
    (facts, roots, given): (&FnFacts, &Roots, &GivenAt),
    comp: &[BodyId],
    nodes: usize,
) -> bool {
    // The effects that leave the body: at the nodes of the function
    // component (the code of the clauses there too, `handlers::project`).
    if !facts.escapes_at.iter().any(|(n, _)| n.index() < nodes) {
        return false;
    }
    // The nodes where code gets places: also the nodes of the clauses of the
    // body, whose performs through the capability of a caller give the
    // places of their parameters (a local of a callee, `clause::given`).
    let escapes: std::collections::HashSet<weft_facts::NodeId> =
        facts.escapes_at.iter().map(|(n, _)| *n).collect();
    let local = |q: PlaceId| {
        let root = facts.place(q).root;
        matches!(
            roots.role(root),
            Some(Role::Local(_) | Role::Frame(_) | Role::State(_) | Role::Cell(_))
        )
    };
    if facts
        .call_arg
        .iter()
        .any(|&(n, q, _)| escapes.contains(&n) && local(q))
    {
        return true;
    }
    // A node can run a value that gives a place of its own frame, or of its
    // environment (`run(h)`, `run(|| h())`).
    if given
        .iter()
        .any(|&(n, q)| escapes.contains(&n) && q.is_none_or(local))
    {
        return true;
    }
    comp.iter()
        .filter(|&&b| crate::factgen::alpha::unit_closure(ir, b).is_none())
        .filter_map(|&b| ir.body(b))
        .flat_map(|b| &b.blocks)
        .any(|blk| match &blk.term.kind {
            TermKind::Call {
                callee: Callee::Fn(f, _),
                caps,
                ..
            } => sums.get(*f).is_ok_and(|s| {
                s.gives_frame
                    && s.performs.iter().any(|pf| match (&pf.cap, caps) {
                        (super::summary::CapIface::Row, weft_ir::CapArgs::Lexical(env)) => {
                            crate::factgen::frames::resolve(ir, tys, *env, &pf.effect, true)
                                == crate::factgen::frames::Dest::Past
                        }
                        _ => true,
                    })
            }),
            TermKind::Call {
                callee: Callee::Value(_),
                ..
            } => true,
            _ => false,
        })
}

/// The places below the parameters and the captures of a closure that `nodes`
/// (each one performs an operation of a caller) can give to the operation (`Summary::gives`): the places that a variable of the node points
/// into. A value that the node gives, or a closure that it gives, holds its
/// references in such a variable. `given` has what the values and callees that
/// the nodes run give to the operation: a closure that `f` runs
/// (`run(|| view(&y))`) gives a place of the captures of `f` too.
fn given_params(
    facts: &FnFacts,
    given: &GivenAt,
    nodes: &std::collections::HashSet<weft_facts::NodeId>,
    place: &dyn Fn(PlaceId) -> Option<IPlace>,
) -> Vec<IPlace> {
    if nodes.is_empty() {
        return Vec::new();
    }
    let vars: std::collections::HashSet<weft_facts::VarId> = facts
        .uses
        .iter()
        .filter(|(_, n)| nodes.contains(n))
        .map(|&(v, _)| v)
        .collect();
    let used = facts
        .points_into
        .iter()
        .filter(|(v, _)| vars.contains(v))
        .map(|&(_, q)| q);
    let lent = facts
        .call_arg
        .iter()
        .filter(|(n, _, _)| nodes.contains(n))
        .map(|&(_, q, _)| q);
    let run = given
        .iter()
        .filter(|(n, _)| nodes.contains(n))
        .filter_map(|&(_, q)| q);
    let mut out: Vec<IPlace> = used
        .chain(lent)
        .chain(run)
        .filter_map(place)
        .filter(|x| {
            matches!(
                x.root,
                super::summary::IRoot::Param(_)
                    | super::summary::IRoot::Held(_)
                    | super::summary::IRoot::Capture(_)
                    | super::summary::IRoot::CaptureHeld(_)
                    | super::summary::IRoot::CaptureDeep(_)
                    | super::summary::IRoot::CaptureCell(_)
            )
        })
        .collect();
    out.sort();
    out.dedup();
    out
}

/// What the fact generation of a body gives for its function values (stage
/// F12): the runs at its run nodes (each with `many`), and the states at its
/// `Return` nodes.
#[derive(Clone, Copy, Debug)]
pub struct FnParts<'a> {
    /// In a closure body: each change and each place that a live reference
    /// points into across it (`Summary::self_kept`, stage ALIASRUN).
    pub self_kept: &'a [super::apply::Pair],
    /// The pairs of the closures that the body makes (`Summary::cap_kept`),
    /// in the places of the body.
    pub made_kept: &'a [super::apply::Pair],
    /// The pairs of the changes through the result of an operation of a caller
    /// (`Summary::self_kept`, hole hunt round 82).
    pub caller_kept: &'a [super::apply::Pair],
    /// A call of the body passes on the part `caller_muts` of its callee
    /// (stage R0h fix).
    pub caller_muts: bool,
    /// The body, or a callee of it, reads a place through the result of an
    /// operation of a caller (`Summary::caller_reads`).
    pub caller_reads: bool,
    /// The runs of the function values of the interface.
    pub runs: &'a [(crate::analysis::transfer::RunOf, bool)],
    /// The state at each `Return`.
    pub returns: &'a [super::State],
    /// The references in heap slots that can be invalid at a `Return`
    /// (`Summary::stale`).
    pub stale: &'a std::collections::BTreeSet<PlaceId>,
    /// The places of the part `Summary::stale_again`.
    pub stale_again: &'a std::collections::BTreeSet<PlaceId>,
    /// The places of the part `Summary::self_read`.
    pub self_read: &'a std::collections::BTreeSet<PlaceId>,
    /// A run node runs code of a caller that can resume more than once.
    pub code_multi: bool,
    /// A run node runs a function value that the body does not know (part
    /// `unknown_runs`, plan stage R0i fix).
    pub code_unknown: bool,
    /// The parameters that a callee can use more than one time
    /// (`Handlers::dup_args`).
    pub dup_args: &'a std::collections::BTreeSet<u32>,
    /// The places that the body gives to operations of handlers of a caller.
    pub op_places: &'a super::clause::OpNodes,
    /// The join of the states where the body makes its closures (before
    /// each closure literal and each terminator): a `Kept` capture keeps
    /// the value that its variable has there, also after the variable ends.
    pub made: Option<&'a super::State>,
    /// The run nodes of code of a caller for a value of the interface
    /// (`Em::run_nodes`): the `lends` of these nodes are no `lends` of a
    /// closure summary, because a caller applies the value that it gives
    /// there.
    pub run_nodes: &'a [weft_facts::NodeId],
    /// In a closure body: one entry for each `multi_at` row that code of a
    /// caller adds at a node of `run_nodes` (`Em::run_multi`, issue #56).
    /// The caller applies the value that it gives there with the `multi`
    /// part of that value, so these rows are no part `multi` of the closure.
    pub run_multi: &'a [weft_facts::NodeId],
    /// In a closure body: each node where the body gives a capture a whole
    /// new value (`whole_capture`), with the index of the capture. The
    /// changes at the nodes after them are the part `late_muts`.
    pub rebind_nodes: &'a [(u32, weft_facts::NodeId)],
    /// The `lends_mut` of the summaries that the body applies and that no
    /// entry of `runs` gives again to a caller (`templates::Em::own_lends`).
    /// In a function body their interface places are the part `lends`; in a
    /// closure body they stay `lends` at a run node of `run_nodes`
    /// (follow-up F13.2).
    pub lends: &'a [(weft_facts::NodeId, PlaceId)],
    /// In a closure body: the `Main` node of each perform through a
    /// captured capability, with the index of the capture and the identity
    /// of the effect (plan stage F16). The summary performs through `Cap(k)`: the node that runs the
    /// closure runs the clause of the handler of the capability.
    pub cap_performs: &'a [(weft_facts::NodeId, u32, String)],
    /// The nodes of `cap_performs` where an operation can pass on to a
    /// caller (stage R0d, `clause::Handlers::cap_callers`).
    pub cap_callers: &'a [weft_facts::NodeId],
    /// What the values and callees that a node runs give to an operation (`clause::Handlers::cap_given`).
    pub cap_given: &'a GivenAt,
    /// The nodes that perform an effect only for the row (issue #187,
    /// `Handlers::row_only_at`): the body does not perform it there.
    pub row_only_at: &'a std::collections::BTreeSet<(weft_facts::NodeId, String)>,
    /// The places that a callee changes only in its row
    /// (`Handlers::row_muts_at`): the row of the body names them too.
    pub row_muts_at: &'a std::collections::BTreeSet<(weft_facts::NodeId, PlaceId)>,
    /// The site of each node that performs an effect through the row, with
    /// the counts of `Handlers::perform_counts` ([`PerformSites`]).
    pub perform_sites: &'a PerformSites,
    /// The task handles of the interface that the body joins on each path
    /// (part `joins`, plan stage F18).
    pub joins: &'a [u32],
    /// The task handles of the interface that the body joins on each path
    /// of an abort (part `abort_joins`, follow-up F19.3).
    pub abort_joins: &'a [u32],
    /// The values of the interface (index, capture) after whose run the
    /// body can perform or abort (`Run::then`, follow-up F19.4).
    pub then_runs: &'a [(u32, bool)],
    /// The values of the interface (index, capture) that the body can hold
    /// across an abort before it runs them (`Run::before`).
    pub before_runs: &'a [(u32, bool)],
    /// How the body runs values of its interface as tasks (plan stage F19).
    pub task_hows: &'a [crate::analysis::tasks::RawHow],
    /// The places of the tasks that run while the body runs values of its
    /// interface as code that is not a task (`Run::during`, stage R0e fix).
    pub during: &'a [crate::analysis::tasks::RawDuring],
    /// The places of the tasks of a scope of the maker of the closure (part
    /// `task_uses`, hole hunt round 26).
    pub maker_uses: &'a [crate::analysis::tasks::MakerUse],
    /// The tasks that are `opaque` only because they run code of a caller:
    /// they do not make the body pin.
    pub code_opaque: &'a [weft_facts::TaskId],
    /// The effects that a task of the body performs through a handler of a
    /// caller (part `task_effects`, plan stage F19).
    pub task_effects: &'a std::collections::BTreeSet<String>,
    /// The facts of the part `waits` that the fact generator records at the
    /// nodes of the body (follow-up F19.5).
    pub waits: &'a super::tasks::WaitRaw,
}

/// The parameters (or captures, with `true`) whose runs give back what run
/// `r` of a body with the runs `runs` gets (`Run::from`).
///
/// A result has the root [`Role::Gret`] of its value. A result with no such
/// root (`gret_key`: a result that holds a function value, or a result of a
/// result) points into a place of a caller. Then each run can give it.
fn from_runs(
    facts: &FnFacts,
    roots: &Roots,
    runs: &[(crate::analysis::transfer::RunOf, bool)],
    r: &crate::analysis::transfer::RunOf,
) -> std::collections::BTreeSet<(u32, bool)> {
    let mut out = std::collections::BTreeSet::new();
    let mut caller = false;
    for q in r.places.iter().chain(&r.deep) {
        match facts.places.get(q.index()).and_then(|i| roots.role(i.root)) {
            Some(Role::Gret(i, capture)) => {
                out.insert((i, capture));
            }
            Some(Role::Caller) => caller = true,
            _ => {}
        }
    }
    // Code of a caller that gets the value (`via_only`) has places of its own:
    // the run node applies that code.
    if caller && out.is_empty() && !r.via_only {
        out.extend(runs.iter().map(|(x, _)| (x.param, x.capture)));
    }
    out
}

/// The part `op_places` of a body, from the nodes `ops`.
fn op_places(
    ops: &super::clause::OpNodes,
    place: &dyn Fn(PlaceId) -> Option<IPlace>,
) -> super::summary::OpPlaces {
    let named = |rows: &[(weft_facts::NodeId, String, PlaceId)]| {
        rows.iter()
            .filter_map(|(_, e, q)| Some((e.clone(), place(*q)?)))
            .filter(|(_, x)| !matches!(x.root, IRoot::Frame))
            .collect()
    };
    super::summary::OpPlaces {
        given: ops
            .at
            .iter()
            .flat_map(|(_, ps)| ps)
            .filter_map(|&q| place(q))
            .collect(),
        lost: ops.lost.iter().filter_map(|&q| place(q)).collect(),
        acts: ops.acts.iter().map(|(_, e)| e.clone()).collect(),
        // What the clause of an operation changes is in `op_first`.
        before: ops
            .before
            .iter()
            .filter_map(|&q| place(q))
            .filter(|x| !matches!(x.root, IRoot::Caller | IRoot::Cap(_)))
            .collect(),
        kept: named(&ops.kept),
        read: named(&ops.read),
        run_first: ops.run_first,
        op_first: ops.op_first.clone(),
    }
}

/// The part `runs` of a body from the runs at its run nodes (`runs`): one
/// entry for each parameter (`capture` false) or capture (`capture` true),
/// `many` if a run node runs it more than once or two run nodes run it,
/// with the interface places (`place`) that the run nodes give. With
/// `closure`, the body is a closure body (its captures count).
fn runs_of(
    ir: &weft_ir::Program,
    from: &dyn Fn(&crate::analysis::transfer::RunOf) -> std::collections::BTreeSet<(u32, bool)>,
    runs: &[(crate::analysis::transfer::RunOf, bool)],
    closure: bool,
    place: &dyn Fn(PlaceId) -> Option<IPlace>,
    body: Option<&weft_ir::Body>,
) -> Vec<super::summary::Run> {
    let mut out: Vec<super::summary::Run> = Vec::new();
    for (r, many) in runs {
        // The blocks that run the value on each path through them: a run
        // that a callee does on some paths only does not count (H5b).
        let blocks: std::collections::BTreeSet<weft_ir::BlockId> = runs
            .iter()
            .filter(|(x, _)| {
                x.param == r.param && x.capture == r.capture && x.result == r.result && !x.maybe
            })
            .map(|(x, _)| x.block)
            .collect();
        // A function body has no capture.
        if r.capture && !closure {
            continue;
        }
        let mut args: Vec<IPlace> = r.places.iter().filter_map(|&q| place(q)).collect();
        args.sort();
        args.dedup();
        // A reference into a local of the body (`IRoot::Frame`) is the
        // check of the body only: the caller has no place that aliases it.
        let mut kept: Vec<IPlace> = r
            .kept
            .iter()
            .filter_map(|&q| place(q))
            .filter(|x| !matches!(x.root, IRoot::Frame))
            .collect();
        kept.sort();
        kept.dedup();
        let mut lost: Vec<IPlace> = r.lost.iter().filter_map(|&q| place(q)).collect();
        lost.sort();
        lost.dedup();
        let by_arg: Option<Vec<Vec<IPlace>>> = r.by_arg.as_ref().map(|ps| {
            ps.iter()
                .map(|q| {
                    let mut v: Vec<IPlace> = q.iter().filter_map(|&x| place(x)).collect();
                    v.sort();
                    v.dedup();
                    v
                })
                .collect()
        });
        let held_by_arg: Option<Vec<Vec<IPlace>>> = r.held_by_arg.as_ref().map(|ps| {
            ps.iter()
                .map(|q| {
                    let mut v: Vec<IPlace> = q.iter().filter_map(|&x| place(x)).collect();
                    v.sort();
                    v.dedup();
                    v
                })
                .collect()
        });
        // A value that the body gives to code of a caller (stage R0e fix 3):
        // one argument that two blocks give is a second run of the value.
        let via: Vec<super::summary::Via> = r
            .via
            .iter()
            .map(|v| {
                let blocks: std::collections::BTreeSet<weft_ir::BlockId> = runs
                    .iter()
                    .filter(|(x, _)| {
                        x.param == r.param
                            && x.capture == r.capture
                            && x.result == r.result
                            && x.via.iter().any(|w| (w.key(), w.arg) == (v.key(), v.arg))
                    })
                    .map(|(x, _)| x.block)
                    .collect();
                super::summary::Via {
                    again: v.again || blocks.len() > 1,
                    ..v.clone()
                }
            })
            .collect();
        let run = super::summary::Run {
            param: r.param,
            capture: r.capture,
            result: r.result,
            many: *many,
            seq: false,
            seq_loop: false,
            direct_seq: false,
            task_seq: false,
            task: r.task,
            how: super::summary::TaskHow::default(),
            args,
            multi: r.multi,
            maybe: body.is_none_or(|b| returns_without(b, &blocks)),
            late: r.late,
            caught: r.caught,
            then: false,
            before: false,
            after: r.after.clone(),
            follows: std::collections::BTreeSet::new(),
            turns: super::summary::Turns::default(),
            // The tasks of a callee that run while code of a caller runs the
            // value that the body gives to it (issue #180): the places of a
            // parameter and of an `rc` group, as `apply_during`.
            during: {
                let up = |qs: &[PlaceId]| {
                    let mut v: Vec<IPlace> = qs
                        .iter()
                        .filter_map(|&q| place(q))
                        .filter(|ip| {
                            matches!(ip.root, IRoot::Param(_) | IRoot::Held(_) | IRoot::Group(_))
                        })
                        .collect();
                    v.sort();
                    v.dedup();
                    v
                };
                super::summary::Wait {
                    writes: up(&r.during.0),
                    reads: up(&r.during.1),
                }
            },
            rest: super::summary::Wait::default(),
            rest_caught: false,
            given: super::summary::Wait::default(),
            given_race: false,
            over: Vec::new(),
            later: Vec::new(),
            via_only: r.via_only,
            via,
            self_via: r.self_via || !r.task,
            // A run in a task runs with the handlers of another stack (plan
            // stage R0z O97B, part 1).
            handled: if r.task || r.in_task {
                std::collections::BTreeSet::new()
            } else {
                r.handled.clone()
            },
            kept,
            by_arg,
            ret_changed: r.ret_changed,
            ret_deep: r.ret_deep,
            ret_read: r.ret_read,
            ret_dropped: r.ret_dropped,
            ret_local: false,
            from: from(r),
            lost,
            held_by_arg,
        };
        // A second run node of the value runs it again.
        if let Some(x) = out
            .iter_mut()
            .find(|x| x.param == run.param && x.capture == run.capture && x.result == run.result)
        {
            x.many = true;
        }
        super::sig::join_run(&mut out, &run);
    }
    // A run again on one path (`Run::seq`, plan stage R0z Z9a, review round
    // 2): a run node that runs the value again on one path, or two run nodes
    // of the value on one path. Two run nodes on exclusive paths only are
    // `many` with no `seq`.
    for x in &mut out {
        let mine: Vec<&crate::analysis::transfer::RunOf> = runs
            .iter()
            .map(|(r, _)| r)
            .filter(|r| r.param == x.param && r.capture == x.capture && r.result == x.result)
            .collect();
        let mut sites: Vec<(weft_ir::BodyId, weft_ir::BlockId)> =
            mine.iter().map(|r| (r.body, r.block)).collect();
        sites.sort();
        sites.dedup();
        let sites_seq = one_path(ir, &sites);
        x.seq = mine.iter().any(|r| r.seq) || sites_seq;
        // The same with the run nodes of the body only, not the runs that
        // code of a caller does (ONCE-a).
        let mut direct: Vec<(weft_ir::BodyId, weft_ir::BlockId)> = mine
            .iter()
            .filter(|r| !r.via_only)
            .map(|r| (r.body, r.block))
            .collect();
        direct.sort();
        direct.dedup();
        x.direct_seq = mine.iter().any(|r| r.seq && !r.via_only) || one_path(ir, &direct);
        x.seq_loop = mine.iter().any(|r| r.seq_loop) || sites_seq;
        let mut tasks: Vec<(weft_ir::BodyId, weft_ir::BlockId)> = mine
            .iter()
            .filter(|r| r.in_task)
            .map(|r| (r.body, r.block))
            .collect();
        tasks.sort();
        tasks.dedup();
        // A task run and another run of the value on one path (a task, then
        // a plain run: `scope { s => s.spawn(|| f()) }; f()`) count too.
        x.task_seq = mine.iter().any(|r| r.in_task && r.seq_loop)
            || one_path(ir, &tasks)
            || (!tasks.is_empty() && sites_seq);
    }
    out
}

/// The site and the counts of each node that performs an effect.
///
/// The site is the body and the block of a node that performs an effect
/// through the row. The counts are of `Handlers::perform_counts`.
pub type PerformSites = std::collections::BTreeMap<
    (weft_facts::NodeId, String),
    (weft_ir::BodyId, weft_ir::BlockId, super::clause::SiteCount),
>;

/// The counts of the effects of a body ([`perform_counts`]). Each part is a
/// part of `Inferred`.
#[derive(Default)]
pub struct Counts {
    /// The effects that the body can perform more than once on a path.
    pub again: std::collections::BTreeSet<String>,
    /// The effects that the body can return without.
    pub skips: std::collections::BTreeSet<String>,
    /// The effects that the body can perform fewer than two times on a path
    /// that returns.
    pub under_two: std::collections::BTreeSet<String>,
    /// The effects with no known order of their operations.
    pub unordered: std::collections::BTreeSet<String>,
    /// The effects that a path can perform after an abort point, or not
    /// at all.
    pub late: std::collections::BTreeSet<String>,
    /// The effects that a path can perform fewer than two times before an
    /// abort point.
    pub late_two: std::collections::BTreeSet<String>,
    /// The operations that can be first (`OpOrder::first`).
    pub firsts: std::collections::BTreeSet<(String, u32)>,
    /// The operations that can lead (`OpOrder::lead`).
    pub leads: std::collections::BTreeSet<(String, u32)>,
    /// The operations that can follow (`OpOrder::follow`).
    pub follows: std::collections::BTreeSet<(String, u32)>,
    /// The part `Summary::perform_after`.
    pub afters: std::collections::BTreeSet<(String, String)>,
    /// The part `Summary::perform_loose`.
    pub loose: std::collections::BTreeSet<String>,
}

/// The most effects of a body with known pairs in `Counts::afters`: the
/// number of the pairs grows with the square of the effects.
const MOST_AFTERS: usize = 16;

/// The sites of one effect in a body ([`effect_pairs`]): the place of each
/// site, its count and if it can run again (`cycle_nodes`), or `None` if a
/// site is not known.
type EffectSites<'a> = Option<Vec<EffectSite<'a>>>;

/// One site of [`EffectSites`].
struct EffectSite<'a> {
    node: weft_facts::NodeId,
    at: (BodyId, weft_ir::BlockId),
    count: &'a super::clause::SiteCount,
    again: bool,
}

/// The parts `Counts::afters` and `Counts::loose`, from the sites of each
/// effect. Effect `f` can come after `e` if a path goes from a site of `e`
/// to a site of `f`, or if one site can perform `f` after `e`.
fn effect_pairs(ir: &weft_ir::Program, all: &BTreeMap<String, EffectSites<'_>>, out: &mut Counts) {
    let many = all.len() > MOST_AFTERS;
    let known: Vec<(&String, &Vec<_>)> = all
        .iter()
        .filter_map(|(e, s)| Some((e, s.as_ref().filter(|_| !many)?)))
        .filter(|(_, s)| s.iter().all(|x| x.count.after.is_some() && !x.again))
        .collect();
    for e in all.keys() {
        if !known.iter().any(|(k, _)| *k == e) {
            out.loose.insert(e.clone());
        }
    }
    for (e, xs) in &known {
        for (f, ys) in known.iter().filter(|(f, _)| f != e) {
            // Two nodes of one block (a call that runs again at its `Ret`)
            // are two sites on one path.
            let after = xs.iter().any(|x| {
                ys.iter().any(|y| {
                    if x.at == y.at {
                        x.node != y.node || in_loop(ir, x.at) || x.count.can_precede(f, y.count)
                    } else {
                        before(ir, x.at, y.at)
                    }
                })
            });
            if after {
                out.afters.insert(((*e).clone(), (*f).clone()));
            }
        }
    }
}

/// The nodes of `escapes_at` that are on a cycle of `cfg_edge`.
fn cycle_nodes(facts: &FnFacts) -> std::collections::HashSet<weft_facts::NodeId> {
    let mut succ: HashMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> = HashMap::new();
    let mut pred: HashMap<weft_facts::NodeId, usize> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
        *pred.entry(b).or_default() += 1;
    }
    // A node that only edges from nodes on no cycle reach is on no cycle.
    let mut work: Vec<_> = succ
        .keys()
        .filter(|n| !pred.contains_key(n))
        .copied()
        .collect();
    let mut off: std::collections::HashSet<_> = work.iter().copied().collect();
    while let Some(n) = work.pop() {
        for m in succ.get(&n).into_iter().flatten() {
            if let Some(k) = pred.get_mut(m) {
                *k -= 1;
                if *k == 0 && off.insert(*m) {
                    work.push(*m);
                }
            }
        }
    }
    let from = |n: weft_facts::NodeId| {
        let mut seen = std::collections::HashSet::new();
        let mut work = vec![n];
        while let Some(q) = work.pop() {
            for &m in succ.get(&q).into_iter().flatten() {
                if m == n {
                    return true;
                }
                if !off.contains(&m) && seen.insert(m) {
                    work.push(m);
                }
            }
        }
        false
    };
    let ends: std::collections::HashSet<_> = facts.escapes_at.iter().map(|(n, _)| *n).collect();
    ends.into_iter()
        .filter(|&n| !off.contains(&n) && from(n))
        .collect()
}

/// The counts of the effects of `names` in body `entry`.
///
/// The sites are the nodes of `escapes_at` before node `nodes` that are not
/// only for the row. An effect with a site that `sites` does not have is in
/// each set of effects. An effect is in `again` if a site can perform it
/// more than once, if one path goes through two sites, or if a loop runs a
/// site again. A second `resume` of a `multi` operation runs the code after
/// the operation again: the facts have an edge back for it, so a site on a
/// cycle of `cfg_edge` runs again too (issue #76). An effect is in `skips` if a path of `entry` to a `Return`
/// goes through no site of `entry` that performs it each time. An effect
/// that a task of the body performs (`FnParts::task_effects`) is in each set
/// of effects.
///
/// An effect is in `late` unless each normal path of `entry` to a `Return`
/// or to a terminator that can abort goes through a block of `entry` with a
/// site that performs it each time before it can abort.
///
/// An effect is in `under_two` unless two blocks of `entry` that are on
/// each path to a `Return` perform it each time, or one such block has a
/// site that performs it two times each time. The order of the operations
/// (track P): an operation of a site is in `firsts` if it is first in the
/// site and a path from the entry gets to the site through no block that
/// performs the effect each time. It is in `leads` if it leads in the site,
/// or if a path goes from the site to a site (also the same site again).
/// It is in `follows` if it follows in the site, or if a path goes to the
/// site from a site. An effect with a site with no order is in `unordered`.
pub fn perform_counts(
    (ir, sums): (&weft_ir::Program, &Summaries),
    facts: &FnFacts,
    (entry, nodes): (BodyId, usize),
    fv: &FnParts<'_>,
    names: &std::collections::BTreeSet<String>,
) -> Counts {
    let mut out = Counts::default();
    if names.is_empty() {
        return out;
    }
    let cycles = cycle_nodes(facts);
    let mut all: BTreeMap<String, EffectSites<'_>> = BTreeMap::new();
    for e in names {
        let mut sites = Vec::new();
        let mut counts = Vec::new();
        let mut sure: BTreeMap<BodyId, std::collections::BTreeSet<weft_ir::BlockId>> =
            BTreeMap::new();
        let mut known = true;
        let mut many = false;
        let mut again = Vec::new();
        let mut site_nodes = Vec::new();
        // Two nodes of one block (a call that runs again at its `Ret`) are
        // two sites on one path.
        let at: std::collections::BTreeSet<weft_facts::NodeId> = facts
            .escapes_at
            .iter()
            .filter(|(n, f)| {
                f == e && n.index() < nodes && !fv.row_only_at.contains(&(*n, f.clone()))
            })
            .map(|(n, _)| *n)
            .collect();
        for n in at {
            let Some((b, blk, c)) = fv.perform_sites.get(&(n, e.clone())) else {
                known = false;
                continue;
            };
            many |= !c.once;
            sites.push((*b, *blk));
            again.push(cycles.contains(&n));
            site_nodes.push(n);
            counts.push(c);
            if c.sure {
                sure.entry(*b).or_default().insert(*blk);
            }
        }
        // A task of the body can perform the effect too, at no site.
        known &= !fv.task_effects.contains(e);
        let rows = sites
            .iter()
            .zip(&counts)
            .zip(again.iter().zip(&site_nodes))
            .map(|((&at, &count), (&again, &node))| EffectSite {
                node,
                at,
                count,
                again,
            })
            .collect();
        all.insert(e.clone(), known.then_some(rows));
        if !known
            || many
            || one_path(ir, &sites)
            || sites.iter().any(|&x| in_loop(ir, x))
            || again.contains(&true)
        {
            out.again.insert(e.clone());
        }
        // The blocks of `entry` with a site that performs the effect each
        // time before it can abort.
        let early_at: std::collections::BTreeSet<weft_ir::BlockId> = sites
            .iter()
            .zip(&counts)
            .filter(|((b, _), c)| *b == entry && c.sure && c.early)
            .map(|((_, blk), _)| *blk)
            .collect();
        if !known
            || ir
                .body(entry)
                .is_none_or(|b| aborts_or_returns_without(b, sums, &early_at))
        {
            out.late.insert(e.clone());
        }
        // The blocks of `entry` with a site that performs the effect each
        // time before it can abort, and how many times: before the site
        // itself can abort, and on each path that it returns on. A site
        // can perform the effect two times before each of its aborts
        // (`twice_early`) but only one time before it returns (no
        // `twice`): a later abort of the body then comes after one
        // perform.
        let mut early_n: BTreeMap<weft_ir::BlockId, (u8, u8)> = BTreeMap::new();
        for ((b, blk), c) in sites.iter().zip(&counts) {
            if *b == entry && c.sure && c.early {
                let at_abort = if c.twice_early { 2 } else { 1 };
                let at_return = if c.twice_early && c.twice { 2 } else { 1 };
                let x = early_n.entry(*blk).or_default();
                *x = (x.0.max(at_abort), x.1.max(at_return));
            }
        }
        if !known
            || ir
                .body(entry)
                .is_none_or(|b| aborts_before_two(b, sums, &early_n))
        {
            out.late_two.insert(e.clone());
        }
        // The blocks of each body with a site that performs the effect two
        // times each time.
        let mut twice: BTreeMap<BodyId, std::collections::BTreeSet<weft_ir::BlockId>> =
            BTreeMap::new();
        for ((b, blk), c) in sites.iter().zip(&counts) {
            if c.sure && c.twice {
                twice.entry(*b).or_default().insert(*blk);
            }
        }
        let lifted = sure_blocks(ir, entry, sure);
        let twice_at = twice_blocks(ir, entry, &lifted, twice);
        let sure = lifted.get(&entry).cloned().unwrap_or_default();
        if !known || ir.body(entry).is_none_or(|b| returns_without(b, &sure)) {
            out.skips.insert(e.clone());
        }
        if !known
            || ir
                .body(entry)
                .is_none_or(|b| !twice_each(b, &sure, &twice_at))
        {
            out.under_two.insert(e.clone());
        }
        if !known || counts.iter().any(|c| c.order.is_none()) {
            out.unordered.insert(e.clone());
            continue;
        }
        // A site after a block that performs the effect each time does not
        // perform it first.
        for (i, c) in counts.iter().enumerate() {
            let Some(o) = &c.order else {
                continue;
            };
            let x = sites.get(i).copied();
            let looped = again.get(i).is_none_or(|&a| a) || x.is_none_or(|x| in_loop(ir, x));
            let later = looped
                || sites
                    .iter()
                    .enumerate()
                    .any(|(j, &y)| j != i && x.is_none_or(|x| before(ir, x, y)));
            let earlier = looped
                || sites
                    .iter()
                    .enumerate()
                    .any(|(j, &y)| j != i && x.is_none_or(|x| before(ir, y, x)));
            let first = x.is_none_or(|x| can_be_first(ir, entry, &lifted, x));
            let op = |op: u32| (e.clone(), op);
            if first {
                out.firsts.extend(o.first.iter().map(|&k| op(k)));
            }
            out.leads.extend(o.lead.iter().map(|&k| op(k)));
            out.follows.extend(o.follow.iter().map(|&k| op(k)));
            if later {
                out.leads.extend(o.all().map(op));
            }
            if earlier {
                out.follows.extend(o.all().map(op));
            }
        }
    }
    effect_pairs(ir, &all, &mut out);
    out
}

/// True if a normal path of body `entry` from its entry reaches a `Return`.
///
/// A path stops at a perform of `Fail` through the row (a clause of
/// `Fail.fail` cannot resume, W0504), at a perform whose local clause has
/// no `resume` (`clause::perform_never_returns`), and at a call of a
/// function whose summary never returns (`Summary::no_return`).
pub fn body_returns(ir: &weft_ir::Program, tys: &TyTable, sums: &Summaries, entry: BodyId) -> bool {
    let Some(b) = ir.body(entry) else {
        return true;
    };
    let stops = |t: &TermKind| match t {
        TermKind::Perform {
            cap: weft_ir::CapOperand::Row(e),
            ..
        } => tys
            .effects()
            .get(e.index())
            .is_some_and(|d| d.identity == "Fail"),
        TermKind::Call {
            callee: Callee::Fn(g, _),
            ..
        } => sums.get(*g).is_ok_and(|s| s.no_return),
        _ => super::clause::perform_never_returns(ir, entry, t),
    };
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![b.entry];
    while let Some(id) = work.pop() {
        if !seen.insert(id) {
            continue;
        }
        let Some(blk) = b.blocks.get(id.index()) else {
            continue;
        };
        if blk.cleanup || stops(&blk.term.kind) {
            continue;
        }
        if matches!(blk.term.kind, TermKind::Return) {
            return true;
        }
        work.extend(blk.term.kind.normal_successors());
    }
    false
}

/// True if site `x` (a body and a block) can run before each block of
/// `sure` (the blocks of each body that perform the effect each time) on a
/// path: in each body of the chain of `x` up to `entry`, a path from the
/// entry of that body to the block of `x` (or of the `handle` or `scope`
/// that runs the body below) goes through no other block of `sure` of that
/// body. A site whose place the function does not find, or in no body that
/// `entry` runs, can be first.
fn can_be_first(
    ir: &weft_ir::Program,
    entry: BodyId,
    sure: &BTreeMap<BodyId, std::collections::BTreeSet<weft_ir::BlockId>>,
    x: (weft_ir::BodyId, weft_ir::BlockId),
) -> bool {
    let Some(chain) = site_chain(ir, x) else {
        return true;
    };
    let Some(top) = chain.iter().position(|(b, _)| *b == entry) else {
        return true;
    };
    let none = std::collections::BTreeSet::new();
    chain.iter().take(top.saturating_add(1)).all(|&(body, at)| {
        ir.body(body)
            .is_none_or(|b| reaches_without(b, at, sure.get(&body).unwrap_or(&none)))
    })
}

/// True if a normal path of body `b` from its entry reaches block `at`
/// through no block of `sure` before it.
fn reaches_without(
    b: &weft_ir::Body,
    at: weft_ir::BlockId,
    sure: &std::collections::BTreeSet<weft_ir::BlockId>,
) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![b.entry];
    while let Some(id) = work.pop() {
        if id == at {
            return true;
        }
        if !seen.insert(id) || sure.contains(&id) {
            continue;
        }
        let Some(blk) = b.blocks.get(id.index()) else {
            continue;
        };
        if blk.cleanup {
            continue;
        }
        work.extend(blk.term.kind.normal_successors());
    }
    false
}

/// True if a normal path of body `b` from its entry reaches a `Return` or a
/// terminator that can abort with no block of `blocks` on it. A call of a
/// function whose summary in `sums` has no abort cannot abort.
fn aborts_or_returns_without(
    b: &weft_ir::Body,
    sums: &Summaries,
    blocks: &std::collections::BTreeSet<weft_ir::BlockId>,
) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![b.entry];
    while let Some(id) = work.pop() {
        if !seen.insert(id) || blocks.contains(&id) {
            continue;
        }
        let Some(blk) = b.blocks.get(id.index()) else {
            continue;
        };
        if blk.cleanup {
            continue;
        }
        let t = &blk.term.kind;
        let aborts = match t {
            TermKind::Call {
                callee: Callee::Fn(g, _),
                ..
            } => sums.get(*g).map_or(true, |s| !s.aborts.is_empty()),
            _ => t.can_abort(),
        };
        if aborts || matches!(t, TermKind::Return) {
            return true;
        }
        work.extend(t.normal_successors());
    }
    false
}

/// True if a normal path of body `b` from its entry reaches a terminator
/// that can abort before it performs an effect two times. `blocks` gives
/// the blocks that perform it before their terminator can abort, and how
/// many times (one or two): before the terminator itself can abort, and
/// on each path that the terminator returns on. A call of a function whose
/// summary in `sums` has no abort cannot abort. A `perform` of the effect
/// itself (a block of `blocks`) aborts only if a clause of the handler
/// does not resume: a user of the part must know that each clause
/// resumes.
fn aborts_before_two(
    b: &weft_ir::Body,
    sums: &Summaries,
    blocks: &BTreeMap<weft_ir::BlockId, (u8, u8)>,
) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![(b.entry, 0u8)];
    while let Some((id, k)) = work.pop() {
        if !seen.insert((id, k)) {
            continue;
        }
        let Some(blk) = b.blocks.get(id.index()) else {
            continue;
        };
        if blk.cleanup {
            continue;
        }
        let (at_abort, at_return) = blocks.get(&id).copied().unwrap_or((0, 0));
        let t = &blk.term.kind;
        // The count on the paths that the terminator returns on.
        let next = k.saturating_add(at_return).min(2);
        if k.saturating_add(at_abort) >= 2 {
            if next < 2 {
                work.extend(t.normal_successors().into_iter().map(|s| (s, next)));
            }
            continue;
        }
        let aborts = match t {
            TermKind::Call {
                callee: Callee::Fn(g, _),
                ..
            } => sums.get(*g).map_or(true, |s| !s.aborts.is_empty()),
            TermKind::Perform { .. } if blocks.contains_key(&id) => false,
            _ => t.can_abort(),
        };
        if aborts {
            return true;
        }
        work.extend(t.normal_successors().into_iter().map(|s| (s, next)));
    }
    false
}

/// True if each normal path of body `b` from its entry to a `Return` goes
/// through two blocks of `sure`, or through a block of `twice`. A block of
/// `twice` must be a block of `sure`.
fn twice_each(
    b: &weft_ir::Body,
    sure: &std::collections::BTreeSet<weft_ir::BlockId>,
    twice: &std::collections::BTreeSet<weft_ir::BlockId>,
) -> bool {
    // The blocks of `sure` on each path to a `Return`.
    let each: Vec<weft_ir::BlockId> = sure
        .iter()
        .copied()
        .filter(|&x| !returns_without(b, &[x].into()))
        .collect();
    each.len() >= 2 || each.iter().any(|x| twice.contains(x))
}

/// True if a path runs site `a` and then site `b` (a body and the block of
/// its run node). Two sites at one block are on one path in each order. A
/// site whose place in the bodies the function does not find comes before
/// and after each other site.
fn before(
    ir: &weft_ir::Program,
    a: (weft_ir::BodyId, weft_ir::BlockId),
    b: (weft_ir::BodyId, weft_ir::BlockId),
) -> bool {
    let (Some(ca), Some(cb)) = (site_chain(ir, a), site_chain(ir, b)) else {
        return true;
    };
    let common = ca.iter().find_map(|&(body, x)| {
        cb.iter()
            .find(|(c, _)| *c == body)
            .map(|&(_, y)| (body, x, y))
    });
    let Some((body, x, y)) = common else {
        return true;
    };
    x == y || reaches(ir, body, x, y)
}

/// The blocks of each body that perform an effect on each path that
/// returns, from the sure sites `sure` (a body and its blocks): the blocks
/// of `sure`, and the blocks that each body gets from the bodies in it.
///
/// A site in a scope body or in a handled body counts in the body around
/// it, at the block of its `scope` or `handle` (review of #335), if each
/// normal path of the inner body to a `Return` goes through a sure site.
/// For a handled body, each clause of its handler must also resume on each
/// path to its `Return` ([`resumes_each_time`]): a clause that does not
/// resume stops the handled body before its sites. A site in a body of
/// another kind (a closure, a clause) does not count.
fn sure_blocks(
    ir: &weft_ir::Program,
    entry: BodyId,
    mut sure: BTreeMap<BodyId, std::collections::BTreeSet<weft_ir::BlockId>>,
) -> BTreeMap<BodyId, std::collections::BTreeSet<weft_ir::BlockId>> {
    for _ in 0..=ir.bodies.len() {
        let mut changed = false;
        let inner: Vec<BodyId> = sure.keys().copied().filter(|b| *b != entry).collect();
        for b in inner {
            let Some(body) = ir.body(b) else {
                continue;
            };
            let blocks = sure.get(&b).cloned().unwrap_or_default();
            if returns_without(body, &blocks) {
                continue;
            }
            let Some((up, at)) = runs_whole(ir, body) else {
                continue;
            };
            changed |= sure.entry(up).or_default().insert(at);
        }
        if !changed {
            break;
        }
    }
    sure
}

/// The body around `body` and the block of its `handle` or `scope`, if
/// `body` is a scope body, or a handled body whose clauses each resume on
/// each path ([`resumes_each_time`]): the body runs to its end each time
/// that the block runs it.
fn runs_whole(ir: &weft_ir::Program, body: &weft_ir::Body) -> Option<(BodyId, weft_ir::BlockId)> {
    let whole = match body.kind {
        weft_ir::BodyKind::Handled(h) => ir
            .handlers
            .get(h.index())
            .is_some_and(|d| d.clauses.iter().all(|&(_, c)| resumes_each_time(ir, c))),
        weft_ir::BodyKind::Scope(_) => true,
        _ => false,
    };
    let up = body.parent.filter(|_| whole)?;
    Some((up, nest_block(ir, up, body.kind)?))
}

/// The blocks of body `entry` that perform an effect two times each time,
/// from the blocks `twice` of each body with a site that does, and the
/// blocks `sure` of each body that perform it each time ([`sure_blocks`]).
/// A scope body or a handled body that performs it two times on each path
/// that returns ([`twice_each`]) counts at the block of its `scope` or
/// `handle` in the body around it, as in [`sure_blocks`].
fn twice_blocks(
    ir: &weft_ir::Program,
    entry: BodyId,
    sure: &BTreeMap<BodyId, std::collections::BTreeSet<weft_ir::BlockId>>,
    mut twice: BTreeMap<BodyId, std::collections::BTreeSet<weft_ir::BlockId>>,
) -> std::collections::BTreeSet<weft_ir::BlockId> {
    let none = std::collections::BTreeSet::new();
    for _ in 0..=ir.bodies.len() {
        let mut changed = false;
        for (&b, blocks) in sure.iter().filter(|(b, _)| **b != entry) {
            let Some(body) = ir.body(b) else {
                continue;
            };
            if !twice_each(body, blocks, twice.get(&b).unwrap_or(&none)) {
                continue;
            }
            let Some((up, at)) = runs_whole(ir, body) else {
                continue;
            };
            changed |= twice.entry(up).or_default().insert(at);
        }
        if !changed {
            break;
        }
    }
    twice.remove(&entry).unwrap_or_default()
}

/// True if clause body `cb` resumes on each normal path to its `Return`.
///
/// The clause must not land (`clause::lands`): a path with no resume point
/// of the clause itself, and no `scope` whose scope body resumes on each of
/// its paths (review of #336: a resume on one branch of a scope body is not
/// enough).
fn resumes_each_time(ir: &weft_ir::Program, cb: BodyId) -> bool {
    ir.body(cb).is_some() && !super::clause::lands(ir, cb)
}

/// True if one path runs two of the run sites `sites` (a body and the block
/// of its run node), one after the other (plan stage R0z Z9a, review round
/// 2). A site in a scope body or a handled body is at the block of its
/// `scope` or `handle` in the body around it. A site whose place in the
/// bodies the function does not find counts as a site on one path with each
/// other site.
fn one_path(ir: &weft_ir::Program, sites: &[(weft_ir::BodyId, weft_ir::BlockId)]) -> bool {
    let chains: Vec<Option<Vec<(weft_ir::BodyId, weft_ir::BlockId)>>> =
        sites.iter().map(|&x| site_chain(ir, x)).collect();
    for (i, a) in chains.iter().enumerate() {
        for b in chains.iter().skip(i + 1) {
            let (Some(a), Some(b)) = (a, b) else {
                return true;
            };
            // The innermost body that both chains reach.
            let common = a.iter().find_map(|&(body, x)| {
                b.iter()
                    .find(|(c, _)| *c == body)
                    .map(|&(_, y)| (body, x, y))
            });
            let Some((body, x, y)) = common else {
                return true;
            };
            if x == y || reaches(ir, body, x, y) || reaches(ir, body, y, x) {
                return true;
            }
        }
    }
    false
}

/// True if a loop of the bodies runs the site `x` again.
///
/// A loop is a path of the body of the site from its block back to it, or
/// of a body around it from the block of the `scope` or `handle` back to that
/// block (plan stage R0z Z9a, review round 3). A site whose place the
/// function does not find counts as in a loop. A re-entry of a `multi`
/// operation is no loop here (`Cycles::rows_at` marks the blocks before the
/// perform too): main applies one run there.
pub fn in_loop(ir: &weft_ir::Program, x: (weft_ir::BodyId, weft_ir::BlockId)) -> bool {
    site_chain(ir, x).is_none_or(|c| c.iter().any(|&(b, blk)| reaches(ir, b, blk, blk)))
}

/// The chain of a run site `x` up to its root body: the site, then the block
/// of the `scope` or `handle` that runs each scope body or handled body on
/// the way. The chain ends at a body of another kind (a function body, a
/// closure body, a clause). `None` for a block that the function does not
/// find.
fn site_chain(
    ir: &weft_ir::Program,
    x: (weft_ir::BodyId, weft_ir::BlockId),
) -> Option<Vec<(weft_ir::BodyId, weft_ir::BlockId)>> {
    use weft_ir::BodyKind;
    let mut out = vec![x];
    let mut at = x.0;
    for _ in 0..=ir.bodies.len() {
        let b = ir.body(at)?;
        let (Some(up), BodyKind::Handled(_) | BodyKind::Scope(_)) = (b.parent, b.kind) else {
            return Some(out);
        };
        out.push((up, nest_block(ir, up, b.kind)?));
        at = up;
    }
    None
}

/// The block of body `up` whose `handle` or `scope` terminator runs the
/// inner body of kind `kind` (a handled body or a scope body).
fn nest_block(
    ir: &weft_ir::Program,
    up: BodyId,
    kind: weft_ir::BodyKind,
) -> Option<weft_ir::BlockId> {
    use weft_ir::BodyKind;
    let pos = ir
        .body(up)?
        .blocks
        .iter()
        .position(|blk| match (kind, &blk.term.kind) {
            (BodyKind::Handled(h), TermKind::Handle { handler, .. }) => *handler == h,
            (BodyKind::Scope(k), TermKind::Scope { scope, .. }) => *scope == k,
            _ => false,
        })?;
    Some(weft_ir::BlockId(u32::try_from(pos).ok()?))
}

/// True if a path of body `body` goes from the terminator of block `from` to
/// block `to` (one edge or more).
fn reaches(
    ir: &weft_ir::Program,
    body: weft_ir::BodyId,
    from: weft_ir::BlockId,
    to: weft_ir::BlockId,
) -> bool {
    let Some(b) = ir.body(body) else {
        return true;
    };
    let next = |id: weft_ir::BlockId| -> Vec<weft_ir::BlockId> {
        b.blocks
            .get(id.index())
            .map(|blk| blk.term.kind.successors())
            .unwrap_or_default()
    };
    let mut seen = std::collections::BTreeSet::new();
    let mut work = next(from);
    while let Some(id) = work.pop() {
        if id == to {
            return true;
        }
        if seen.insert(id) {
            work.extend(next(id));
        }
    }
    false
}

/// True if a normal path of body `b` from its entry reaches a `Return`
/// with no block of `blocks` on it (a block of `blocks` runs a value at its
/// terminator).
fn returns_without(
    b: &weft_ir::Body,
    blocks: &std::collections::BTreeSet<weft_ir::BlockId>,
) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![b.entry];
    while let Some(id) = work.pop() {
        if !seen.insert(id) || blocks.contains(&id) {
            continue;
        }
        let Some(blk) = b.blocks.get(id.index()) else {
            continue;
        };
        if blk.cleanup {
            continue;
        }
        if matches!(blk.term.kind, TermKind::Return) {
            return true;
        }
        work.extend(blk.term.kind.normal_successors());
    }
    false
}

/// The function values of `_0` of body `body` at its `Return` states
/// `returns` (part `ret`, stage F12), and the interface places (`place`)
/// that the result and the environments of its closures point into. A
/// closure of the body goes out as a closure that a callee made: its `Kept`
/// captures hold the values of the variables of the maker at the
/// `Return` and where the body makes the closure (`made`).
fn ret_fns_of(
    (ir, tys): (&weft_ir::Program, &TyTable),
    returns: &[super::State],
    made: Option<&super::State>,
    body: BodyId,
    place: &dyn Fn(PlaceId) -> Option<IPlace>,
) -> RetParts {
    let Some(b) = ir.body(body) else {
        return RetParts::default();
    };
    let values: Vec<(&super::State, super::AbsVal)> = returns
        .iter()
        .map(|st| (st, st.value((body, b.ret), &[]).flat()))
        .collect();
    fn_parts_of((ir, tys), &values, made, body, place)
}

/// The move path of the leading field and variant projections of `proj`.
pub(super) fn field_path(proj: &[weft_ir::Proj]) -> Vec<super::PathStep> {
    proj.iter()
        .map_while(|p| match p {
            weft_ir::Proj::Field(f) => Some(super::PathStep::Field(f.0)),
            weft_ir::Proj::Variant(v) => Some(super::PathStep::Variant(v.0)),
            _ => None,
        })
        .collect()
}

/// The function values `v` of each pair (`st`, `v`) of `values` in the
/// terms of the interface (`place`), with the places that the values and
/// the environments of their closures point into, and the places of each
/// capture ([`ret_fns_of`]; stage F13 for the values that a body stores).
fn fn_parts_of(
    (ir, tys): (&weft_ir::Program, &TyTable),
    values: &[(&super::State, super::AbsVal)],
    made: Option<&super::State>,
    body: BodyId,
    place: &dyn Fn(PlaceId) -> Option<IPlace>,
) -> RetParts {
    use super::summary::RetFn;
    use super::FnVal;
    let mut fns = std::collections::BTreeSet::new();
    let mut places = std::collections::BTreeSet::new();
    let mut caps: CapPlaces = BTreeMap::new();
    let one = |f: &FnVal| match f {
        FnVal::Item(g, t) => RetFn::Item(*g, t.clone()),
        FnVal::Closure(c) | FnVal::Made(c, _) => RetFn::Made(*c),
        // For a result of a run of a parameter, the caller gives back the
        // values of the argument and what their runs give back
        // (`transfer::with_results`).
        FnVal::Param(i) | FnVal::ParamResult(i) => RetFn::Param(*i),
        // The values of the capture and what their runs give back.
        FnVal::Capture(k) | FnVal::CaptureResult(k) => RetFn::Capture(*k),
        FnVal::Unknown => RetFn::Unknown,
    };
    for (st, v) in values {
        places.extend(v.refs.iter().filter_map(|&q| place(q)));
        // The closures of the value, and the closures that their `Kept`
        // captures hold (a closure that runs a captured closure), each one
        // time.
        let mut work: Vec<FnVal> = v.fns.iter().cloned().collect();
        let mut seen = std::collections::BTreeSet::new();
        while let Some(f) = work.pop() {
            if !seen.insert(f.clone()) {
                continue;
            }
            fns.insert(one(&f));
            // A closure of the body, or a closure that a closure of the body
            // made (`let m = || || print(r.hp); m()`): a `Kept` capture
            // shares a variable of the body through the captures of the
            // makers, so it holds the value of the variable at the `Return`
            // (class K3-Made of the review of stage F13).
            let (FnVal::Closure(c) | FnVal::Made(c, _)) = f else {
                continue;
            };
            places.extend(generic_captures(ir, tys, body, c));
            let Some(decl) = ir.closures.get(c.index()) else {
                continue;
            };
            for (ki, cap) in decl.captures.iter().enumerate() {
                if !matches!(
                    cap.mode,
                    weft_ir::CaptureMode::Kept | weft_ir::CaptureMode::ByMove
                ) {
                    continue;
                }
                let shared = (cap.mode == weft_ir::CaptureMode::Kept)
                    .then(|| super::apply::made_capture_source(ir, c, ki, body))
                    .flatten();
                let (k, path) = match shared {
                    Some(src) => {
                        let Ok(k) = crate::factgen::alpha::owner_local(ir, body, src.local) else {
                            fns.insert(RetFn::Unknown);
                            continue;
                        };
                        (k, field_path(&src.proj))
                    }
                    // A made closure of another maker holds its environment
                    // in its value.
                    None if decl.maker != body && matches!(f, FnVal::Made(_, _)) => continue,
                    // A `ByMove` capture: the value where the closure is made.
                    None => {
                        let Ok(k) =
                            crate::factgen::alpha::owner_local(ir, decl.maker, cap.source.local)
                        else {
                            fns.insert(RetFn::Unknown);
                            continue;
                        };
                        (k, Vec::new())
                    }
                };
                let mut src = st.value(k, &path).flat();
                if let Some(m) = made {
                    src.join(&m.value(k, &path).flat());
                }
                let ps: Vec<IPlace> = src.refs.iter().filter_map(|&q| place(q)).collect();
                caps.entry((c, u32::try_from(ki).unwrap_or(u32::MAX)))
                    .or_default()
                    .extend(ps.iter().cloned());
                if cap.mode == weft_ir::CaptureMode::Kept {
                    places.extend(ps);
                    work.extend(src.fns.iter().cloned());
                }
            }
        }
    }
    (fns, places, caps)
}

/// The root [`IRoot::Result`] of fact place `q`, if it is a place that the
/// result of a run of a value of the interface points into ([`Role::Gret`],
/// hole hunt round 35: `m().push(a)`).
fn result_root(facts: &FnFacts, roots: &Roots, q: PlaceId) -> Option<IPlace> {
    match roots.role(facts.places.get(q.index())?.root)? {
        Role::Gret(i, capture) => Some(IPlace::root(IRoot::Result(i, capture))),
        _ => None,
    }
}

/// One entry of [`generic_puts`]: the place, the references and the function
/// values that it gets.
type GenericPut = (IPlace, Vec<IPlace>, Vec<super::summary::RetFn>);

/// The values that body `body` can put into what a result of a run points into,
/// for a result with a type parameter: `fn g<T>(m: fn() -> &Vec<T>, a: T) {
/// m().push(a) }` (hole hunt round 35).
///
/// The body does not see that a value of type `T` can hold a reference or a
/// function value, so the states have no store. If the body changes the result, each parameter and
/// capture whose type names a type parameter of the result can be the source.
fn generic_puts(
    ir: &weft_ir::Program,
    tys: &TyTable,
    roots: &Roots,
    body: BodyId,
    runs: &[(super::transfer::RunOf, bool)],
) -> Vec<GenericPut> {
    use super::summary::RetFn;
    let changed: std::collections::BTreeSet<(u32, bool)> = runs
        .iter()
        .filter(|(r, _)| r.ret_changed)
        .map(|(r, _)| (r.param, r.capture))
        .collect();
    let names = |t: weft_ir::TyId| {
        let mut out = std::collections::BTreeSet::new();
        super::apply::type_params(tys, t, true, &mut out);
        out
    };
    let targets: Vec<_> = roots
        .grets()
        .filter(|(k, ..)| changed.contains(k))
        .map(|(k, _, _, ts)| (k, ts.iter().flat_map(|&t| names(t)).collect::<Vec<u32>>()))
        .filter(|(_, ns)| !ns.is_empty())
        .collect();
    if targets.is_empty() {
        return Vec::new();
    }
    let values = generic_values(ir, tys, body);
    let mut out = Vec::new();
    for (key, ns) in targets {
        let (mut refs, mut fns) = (Vec::new(), Vec::new());
        for v in &values {
            if (v.index, v.capture) == key || !v.names.iter().any(|n| ns.contains(n)) {
                continue;
            }
            refs.push(v.place.clone());
            if !matches!(v.place.root, IRoot::Result(..)) {
                fns.push(if v.capture {
                    RetFn::Capture(v.index)
                } else {
                    RetFn::Param(v.index)
                });
            }
        }
        if !refs.is_empty() || !fns.is_empty() {
            out.push((IPlace::root(IRoot::Result(key.0, key.1)), refs, fns));
        }
    }
    out
}

/// A value of the interface of a body whose type names a type parameter.
struct GenericValue {
    /// The parameter or the capture.
    index: u32,
    /// True for a capture.
    capture: bool,
    /// The type parameters that the type names.
    names: std::collections::BTreeSet<u32>,
    /// What the references in its values of a type parameter point into: for
    /// a function value, what its result points into.
    place: IPlace,
}

/// The values of the interface of body `body` whose types name a type
/// parameter. The states of the body do not have what a value of a type
/// parameter points into.
fn generic_values(ir: &weft_ir::Program, tys: &TyTable, body: BodyId) -> Vec<GenericValue> {
    let mut table = tys.clone();
    let mut found: Vec<(u32, bool, weft_ir::TyId)> = Vec::new();
    if let Some(b) = ir.body(body) {
        // The first parameter of a closure body is its environment: the
        // interface counts the arguments after it (`closure_place`).
        let env = usize::from(ir.closure_of(body).is_some());
        for (i, l) in (0u32..).zip(b.params.iter().skip(env)) {
            found.extend(b.local(*l).map(|d| (i, false, d.ty)));
        }
    }
    if let Some((c, d)) = ir.closure_of(body) {
        for (k, cap) in (0u32..).zip(&d.captures) {
            let t = crate::factgen::alpha::capture_ty(ir, &mut table, c, k);
            // The value of a `ByRef` capture is the variable.
            let by_ref = cap.mode == weft_ir::CaptureMode::ByRef;
            found.extend(t.map(|t| match table.try_get(t) {
                Some(weft_ir::Ty::Ref(x)) if by_ref => (k, true, *x),
                _ => (k, true, t),
            }));
        }
    }
    found
        .into_iter()
        .filter_map(|(index, capture, t)| {
            let (inner, behind) = match table.try_get(t) {
                Some(weft_ir::Ty::Ref(x)) => (*x, true),
                _ => (t, false),
            };
            let mut names = std::collections::BTreeSet::new();
            super::apply::type_params(&table, inner, true, &mut names);
            let root = if matches!(table.try_get(inner), Some(weft_ir::Ty::Fn(_))) {
                IRoot::Result(index, capture)
            } else {
                match (capture, behind) {
                    (false, false) => IRoot::Param(index),
                    (false, true) => IRoot::Held(index),
                    (true, false) => IRoot::CaptureHeld(index),
                    (true, true) => IRoot::CaptureDeep(index),
                }
            };
            (!names.is_empty()).then(|| GenericValue {
                index,
                capture,
                names,
                place: IPlace::root(root),
            })
        })
        .collect()
}

/// What the captures of closure `c` with a type parameter in their types can
/// point into, in the interface of body `body` (hole hunt round 35: `fn g<T>(a:
/// T, m: fn(T)) -> fn() { || m(a) }`).
fn generic_captures(
    ir: &weft_ir::Program,
    tys: &TyTable,
    body: BodyId,
    c: weft_ir::ClosureId,
) -> Vec<IPlace> {
    let generic = ir.closures.get(c.index()).is_some_and(|d| {
        let names = |b: &weft_ir::Body| b.locals.iter().any(|l| tys.mentions_param(l.ty));
        ir.closure_of(d.maker).is_some() || ir.body(d.maker).is_some_and(names)
    });
    if !generic {
        return Vec::new();
    }
    let mut table = tys.clone();
    let mut ns = std::collections::BTreeSet::new();
    let n = ir.closures.get(c.index()).map_or(0, |d| d.captures.len());
    for (k, _) in (0u32..).zip(0..n) {
        if let Some(t) = crate::factgen::alpha::capture_ty(ir, &mut table, c, k) {
            // A function value does not hold what its result points into.
            if !matches!(table.try_get(t), Some(weft_ir::Ty::Fn(_))) {
                super::apply::type_params(&table, t, true, &mut ns);
            }
        }
    }
    if ns.is_empty() {
        return Vec::new();
    }
    generic_values(ir, tys, body)
        .into_iter()
        .filter(|v| v.names.iter().any(|n| ns.contains(n)))
        .map(|v| match v.place.root {
            IRoot::Result(..) => IPlace::root(IRoot::Given),
            _ => v.place,
        })
        .collect()
}

/// The values that body `body` puts into the heap slots of interface places
/// at its `Return` states `returns` (parts `puts` and `put_fns`, stage F13):
/// for each slot place that `place` names, the places that the stored
/// references point into, and the function values with the places of their
/// environments ([`fn_parts_of`]). With `all`, each slot with references
/// counts; else only a slot of an `rc` object, a slot with function values,
/// and a reference that comes from the parameter that gets it (`b.one =
/// Some(&b.e[0])`, hole hunt round 19): a function has the part `stores`
/// from its signature for the references of the other parameters.
///
/// What the result of a run of a value of the interface points into is such a
/// place too ([`IRoot::Result`]).
#[allow(clippy::too_many_arguments)]
fn stored_parts_of(
    (ir, tys): (&weft_ir::Program, &TyTable),
    facts: &FnFacts,
    roots: &Roots,
    returns: &[super::State],
    made: Option<&super::State>,
    body: BodyId,
    place: &dyn Fn(PlaceId) -> Option<IPlace>,
    all: bool,
) -> Vec<(IPlace, RetParts)> {
    let in_result = |q: PlaceId| result_root(facts, roots, q);
    let param = |q: PlaceId| match place(q)?.root {
        IRoot::Param(i) | IRoot::Held(i) => Some(i),
        _ => None,
    };
    let own = |q: PlaceId, r: PlaceId| param(q).is_some_and(|i| param(r) == Some(i));
    let mut keys: std::collections::BTreeSet<PlaceId> = std::collections::BTreeSet::new();
    for st in returns {
        keys.extend(st.behind_fns().keys().copied());
        for (q, refs) in st.behind() {
            let group = facts
                .places
                .get(q.index())
                .is_some_and(|i| matches!(roots.role(i.root), Some(Role::Group)));
            if !refs.is_empty()
                && (all || group || in_result(*q).is_some() || refs.iter().any(|&r| own(*q, r)))
            {
                keys.insert(*q);
            }
        }
    }
    let mut out: Vec<(IPlace, RetParts)> = Vec::new();
    for q in keys {
        let result = in_result(q);
        let Some(into) = result.clone().or_else(|| place(q)) else {
            continue;
        };
        // What a result points into can get a result too (`m().push(n())`).
        let named = |r: PlaceId| {
            place(r).or_else(|| result.as_ref().and_then(|_| result_root(facts, roots, r)))
        };
        let values: Vec<(&super::State, super::AbsVal)> = returns
            .iter()
            .map(|st| {
                let mut v = super::AbsVal::none();
                v.fns = st.behind_fns().get(&q).cloned().unwrap_or_default();
                v.refs = st.behind().get(&q).cloned().unwrap_or_default();
                (st, v)
            })
            .collect();
        let parts = fn_parts_of((ir, tys), &values, made, body, &named);
        match out.iter_mut().find(|(k, _)| *k == into) {
            Some((_, have)) => {
                have.0.extend(parts.0);
                have.1.extend(parts.1);
                for (k, v) in parts.2 {
                    have.2.entry(k).or_default().extend(v);
                }
            }
            None => out.push((into, parts)),
        }
    }
    out
}

/// The changes and the effects of the closures `fns` that a body gives to
/// its callers (a result, or a value that it stores, stage F12 and F13): the
/// effects of each closure, of the closures that they give back, and the
/// changes through the references of their captures (`caps`), in the terms
/// of the interface of the function with signature `sig`. The old inference
/// puts them in the row (W0701, W0702 at a caller).
fn made_effects(
    sums: &Summaries,
    sig: &FnSig,
    (fns, caps): (
        &std::collections::BTreeSet<super::summary::RetFn>,
        &CapPlaces,
    ),
    changed: &mut Inferred,
) {
    let mut work: Vec<weft_ir::ClosureId> = fns
        .iter()
        .filter_map(|f| match f {
            super::summary::RetFn::Made(c) => Some(*c),
            _ => None,
        })
        .collect();
    let mut seen = std::collections::BTreeSet::new();
    while let Some(c) = work.pop() {
        if !seen.insert(c) {
            continue;
        }
        if let Ok(cs) = sums.closure(c) {
            changed
                .named
                .extend(cs.performs.iter().map(|pf| pf.effect.clone()));
            work.extend(cs.ret.fns.iter().filter_map(|f| match f {
                super::summary::RetFn::Made(x) => Some(*x),
                _ => None,
            }));
        }
    }
    for f in fns {
        if let super::summary::RetFn::Made(c) = f {
            if let Ok(cs) = sums.closure(*c) {
                for (m, _) in cs.muts.iter().chain(&cs.row_muts) {
                    let (k, wild) = match m.root {
                        IRoot::CaptureHeld(k) => (k, false),
                        IRoot::CaptureDeep(k) => (k, true),
                        _ => continue,
                    };
                    for base in caps.get(&(*c, k)).into_iter().flatten() {
                        let mut steps = base.steps.clone();
                        if wild {
                            steps.push(IStep::Wild);
                        } else {
                            steps.extend(m.steps.iter().cloned());
                        }
                        // The places that the references behind the
                        // parameter point into have a root of their own
                        // (hole hunt round 32: `fn mk(a: &(&N, u64), b: &N) ->
                        // fn() { || { a.0.kids.clear(); print(b.n) } }`).
                        let deep = match base.root {
                            IRoot::Param(i) if wild => Some(IRoot::Held(i)),
                            _ => None,
                        };
                        let ip = IPlace::cut(base.root.clone(), steps);
                        let idx = match base.root {
                            IRoot::Param(i) | IRoot::Held(i) => {
                                super::sig::sig_root(sig, i as usize)
                            }
                            _ => continue,
                        };
                        changed.row_muts.push((ip, idx));
                        if let Some(root) = deep {
                            changed.row_muts.push((IPlace::wild(root), idx));
                        }
                    }
                }
            }
        }
    }
}

/// True if `_0` of body `body` can hold more than one function value at the
/// same time at a `Return` state of `returns` (`Ret::many`).
fn ret_many(ir: &weft_ir::Program, returns: &[super::State], body: BodyId) -> bool {
    ir.body(body).is_some_and(|b| {
        returns
            .iter()
            .any(|st| st.value((body, b.ret), &[]).flat().many)
    })
}

/// The parameters whose function value each result of body `body` holds
/// (`Ret::sure`). `fns` has the function values of the result: with one
/// value, the type of the result says it (`apply::has_fn`).
fn ret_sure(
    ir: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    returns: &[super::State],
    body: BodyId,
    fns: &[super::summary::RetFn],
) -> Vec<u32> {
    let param = |f: &super::summary::RetFn| matches!(f, super::summary::RetFn::Param(_));
    if fns.len() < 2 || !fns.iter().any(param) {
        return Vec::new();
    }
    let Some((ret, ty)) = ir
        .body(body)
        .and_then(|b| b.local(b.ret).map(|d| (b.ret, d.ty)))
    else {
        return Vec::new();
    };
    let paths = super::apply::fn_paths(&mut tys.clone(), ty);
    let mut each = returns.iter().map(|st| {
        paths
            .iter()
            .filter_map(|p| {
                let v = st.value((body, ret), p).flat();
                match v.fns.iter().collect::<Vec<_>>().as_slice() {
                    [super::FnVal::Param(i)] => Some(*i),
                    _ => None,
                }
            })
            .collect::<std::collections::BTreeSet<u32>>()
    });
    let first = each.next().unwrap_or_default();
    each.fold(first, |a, b| a.intersection(&b).copied().collect())
        .into_iter()
        .collect()
}

/// True if a heap slot can hold more than one function value at the same
/// time at a `Return` state of `returns` (`Summary::put_many`).
fn put_many(returns: &[super::State]) -> bool {
    returns.iter().any(|st| !st.behind_many().is_empty())
}

/// True if `_0` of body `body` can hold a linear closure (`Ret::linear`).
///
/// The value of `_0` at a `Return` state of `returns` is linear, and its
/// type has a function part. A type that can be linear (a linear type, a
/// type parameter) says so by itself.
pub fn ret_linear(
    ir: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    returns: &[super::State],
    body: BodyId,
) -> bool {
    let Some(b) = ir.body(body) else {
        return false;
    };
    let fn_part = b.local(b.ret).is_some_and(|d| {
        crate::props::ir_has_fns(tys, d.ty)
            && !crate::props::ir_maybe_linear(tys, d.ty)
            && !tys.mentions_param(d.ty)
    });
    fn_part
        && returns
            .iter()
            .any(|st| st.value((body, b.ret), &[]).flat().linear)
}

/// True if `_0` of body `body` can hold what a value that the body runs gives
/// back (`Ret::given`): a reference of `_0` at a `Return` state of `returns`
/// points to a place that does not come from a parameter.
fn ret_given(
    ir: &weft_ir::Program,
    facts: &FnFacts,
    roots: &Roots,
    returns: &[super::State],
    body: BodyId,
) -> bool {
    let Some(b) = ir.body(body) else {
        return true;
    };
    returns.iter().any(|st| {
        let v = st.value((body, b.ret), &[]).flat();
        v.refs.iter().any(|q| {
            let role = facts.places.get(q.index()).and_then(|i| roots.role(i.root));
            !matches!(role, Some(Role::Param(..) | Role::Held(..)))
        })
    })
}

/// Sets `Run::ret_local` of the runs of `changed`.
///
/// The body is simple if a result of a run can only be in its own locals: it
/// changes no place of the interface, no run gets an argument, it performs no
/// operation of a user effect, and it has no inner body (the values of a closure
/// do not show a result of a type parameter that goes to another local). Then `_0` at each `Return` state shows each
/// result that leaves the body: the root [`Role::Gret`] of the value. Each run
/// of the value must have this root (`RunOf::ret_rooted`).
fn ret_locals(
    ir: &weft_ir::Program,
    facts: &FnFacts,
    roots: &Roots,
    fv: &FnParts<'_>,
    body: BodyId,
    nodes: usize,
    changed: &mut Inferred,
) {
    let stores = !changed.muts.is_empty()
        || !changed.row_muts.is_empty()
        || !changed.puts.is_empty()
        || !changed.put_fns.is_empty()
        || !changed.lends.is_empty()
        || changed.caller_muts
        || changed.unknown_runs;
    let gives = fv
        .runs
        .iter()
        .any(|(r, _)| r.task || r.in_task || r.by_arg.as_ref().is_none_or(|a| !a.is_empty()));
    // The operations of these effects get no reference of the body.
    let performs = facts.escapes_at.iter().any(|(n, e)| {
        n.index() < nodes && !matches!(e.as_str(), "Async" | "Clock" | "Log" | "Rand")
    });
    let Some(b) = ir.body(body) else {
        return;
    };
    if stores || gives || performs {
        return;
    }
    let mut out = std::collections::BTreeSet::new();
    for st in fv.returns {
        for q in st.value((body, b.ret), &[]).flat().refs {
            match facts.places.get(q.index()).and_then(|i| roots.role(i.root)) {
                Some(Role::Param(..) | Role::Held(..)) => {}
                Some(Role::Gret(i, capture)) => {
                    out.insert((i, capture));
                }
                _ => return,
            }
        }
    }
    for x in &mut changed.runs {
        x.ret_local = !out.contains(&(x.param, x.capture))
            && fv
                .runs
                .iter()
                .filter(|(r, _)| (r.param, r.capture) == (x.param, x.capture))
                .all(|(r, _)| r.ret_rooted && !r.result);
    }
}

/// The interface places that the references of each capture of each closure
/// of a result point into ([`ret_fns_of`]).
type CapPlaces = BTreeMap<(weft_ir::ClosureId, u32), std::collections::BTreeSet<IPlace>>;

/// The function values of a result, the places of their environments, and
/// the places of each capture ([`ret_fns_of`]).
type RetParts = (
    std::collections::BTreeSet<super::summary::RetFn>,
    std::collections::BTreeSet<IPlace>,
    CapPlaces,
);

/// The interface place of fact place `p` of the facts of closure body
/// `body` in the terms of its interface (`docs/ir.md` 6.7), with its callee
/// root index: a place of a capture (`Capture`, `CaptureHeld`, and a place of
/// the value of a `ByMove` capture in the environment), of a parameter after
/// the environment (`Param`, `Held`, by the index of the argument), of an
/// `rc` group, or of a caller. With `frame`, a place of a local of the body
/// (or of a callee frame) is the wildcard place of the `Frame` root: a value
/// that leaves the body with a reference into its frame.
fn closure_place(
    ir: &weft_ir::Program,
    facts: &FnFacts,
    roots: &Roots,
    body: BodyId,
    p: PlaceId,
    frame: bool,
) -> Option<(IPlace, u32)> {
    let info = facts.places.get(p.index())?;
    let steps = steps_of(facts, p);
    let stored = crate::roots::STORED;
    let (root, idx, steps) = match roots.role(info.root)? {
        Role::Capture(b, k) if b == body => (IRoot::Capture(k), stored, steps),
        Role::CaptureHeld(b, k) if b == body => (IRoot::CaptureHeld(k), stored, steps),
        Role::CaptureDeep(b, k) if b == body => (IRoot::CaptureDeep(k), stored, steps),
        Role::Param(b, i) if b == body && i > 0 => (
            IRoot::Param(i - 1),
            crate::roots::param(i as usize - 1),
            steps,
        ),
        Role::Held(b, i) if b == body && i > 0 => (
            IRoot::Held(i - 1),
            crate::roots::param(i as usize - 1),
            steps,
        ),
        Role::Group => {
            let a = roots.group_adt(info.root)?;
            (
                IRoot::Group(a),
                crate::roots::group(crate::AdtId(a.index())),
                steps,
            )
        }
        Role::Caller => (IRoot::Caller, 0, steps),
        // The value of a `ByMove` capture is a part of the environment.
        Role::Local((b, l))
            if b == body && ir.body(b).and_then(|x| x.params.first()) == Some(&l) =>
        {
            let Some(IStep::Step(s, _)) = steps.first() else {
                return frame.then(|| (IPlace::wild(IRoot::Frame), 0));
            };
            let StepKind::Field { id } = s.kind else {
                return None;
            };
            // The reference of a `ByRef` capture is a part of the closure
            // value: its pointee is the `Capture` root.
            let by_move = ir
                .closure_of(body)
                .and_then(|(_, d)| d.captures.get(id as usize))
                .is_some_and(|c| c.mode == weft_ir::CaptureMode::ByMove);
            if !by_move {
                return None;
            }
            (
                IRoot::Capture(id),
                stored,
                steps.get(1..).unwrap_or(&[]).to_vec(),
            )
        }
        // A local of a handled body or a clause inside the closure body is
        // a local of its frame too (stage R0d). So is the cell of a local
        // that a closure of the body captures.
        Role::Local((b, _)) | Role::Cell((b, _))
            if frame && (b == body || crate::factgen::alpha::unit_root(ir, b) == body) =>
        {
            return Some((IPlace::wild(IRoot::Frame), 0))
        }
        Role::Frame(_) if frame => return Some((IPlace::wild(IRoot::Frame), 0)),
        _ => return None,
    };
    Some((IPlace::cut(root, steps), idx))
}

/// The operands of terminator `t`.
fn term_operands(t: &TermKind) -> Vec<&weft_ir::Operand> {
    match t {
        TermKind::Call { callee, args, .. } => {
            let mut v: Vec<&weft_ir::Operand> = args.iter().collect();
            if let Callee::Value(op) = callee {
                v.push(op);
            }
            v
        }
        TermKind::Perform { args, .. } => args.iter().collect(),
        TermKind::Switch { on, .. } => vec![on],
        TermKind::Assert { cond, .. } => vec![cond],
        TermKind::Resume { arg, .. } => vec![arg],
        TermKind::Spawn { scope, task, .. } => vec![scope, task],
        TermKind::Join { task, .. } | TermKind::Detach { task, .. } => vec![task],
        TermKind::Fork { branches, .. } => branches.iter().collect(),
        _ => Vec::new(),
    }
}

/// The captures of closure `decl` that a statement or a terminator of
/// `body` moves: a `move` operand or a `Consume` at or below a `ByMove`
/// capture `env.k`.
fn moved_captures(
    b: &weft_ir::Body,
    decl: &weft_ir::ClosureDecl,
) -> std::collections::BTreeSet<u32> {
    use weft_ir::{CaptureMode, Operand, Proj, StmtKind};
    let env = b.params.first().copied();
    let mut out = std::collections::BTreeSet::new();
    let mut note = |q: &weft_ir::Place| {
        if Some(q.local) != env {
            return;
        }
        if let Some(Proj::Field(f)) = q.proj.first() {
            if decl
                .captures
                .get(f.index())
                .is_some_and(|c| c.mode == CaptureMode::ByMove)
            {
                out.insert(f.0);
            }
        }
    };
    for blk in &b.blocks {
        for s in &blk.stmts {
            match &s.kind {
                StmtKind::Consume(q) => note(q),
                StmtKind::Assign(_, rv) => {
                    for op in super::transfer::rvalue_operands(rv) {
                        if let Operand::Move(q) = op {
                            note(q);
                        }
                    }
                }
                StmtKind::Print(ops) => {
                    for op in ops {
                        if let Operand::Move(q) = op {
                            note(q);
                        }
                    }
                }
                _ => {}
            }
        }
        for op in term_operands(&blk.term.kind) {
            if let Operand::Move(q) = op {
                note(q);
            }
        }
    }
    out
}

/// The capture of closure `decl` that an assignment to place `q` of body `b`
/// gives a whole new value: `env.k` of a `Kept` capture, or `(*env.k)` of a
/// `ByRef` capture.
pub fn whole_capture(
    b: &weft_ir::Body,
    decl: &weft_ir::ClosureDecl,
    q: &weft_ir::Place,
) -> Option<u32> {
    use weft_ir::{CaptureMode, DerefKind, Proj};
    if Some(q.local) != b.params.first().copied() {
        return None;
    }
    let Some(Proj::Field(f)) = q.proj.first() else {
        return None;
    };
    let mode = decl.captures.get(f.index())?.mode;
    let whole = match mode {
        CaptureMode::Kept => q.proj.len() == 1,
        CaptureMode::ByRef => {
            q.proj.len() == 2 && q.proj.get(1) == Some(&Proj::Deref(DerefKind::Ref))
        }
        _ => false,
    };
    whole.then_some(f.0)
}

/// The captures of closure `decl` that body `b` gives a whole new value on
/// each normal path from its entry to a `Return` (part `rebinds`, a must
/// part): an assignment to `env.k` of a `Kept` capture or to `(*env.k)` of a
/// `ByRef` capture. A path that aborts has no `Ret` node at the call.
fn rebound_captures(
    b: &weft_ir::Body,
    decl: &weft_ir::ClosureDecl,
) -> std::collections::BTreeSet<u32> {
    use std::collections::BTreeSet;
    use weft_ir::{StmtKind, TermKind};
    let all: BTreeSet<u32> = (0..decl.captures.len())
        .filter_map(|k| u32::try_from(k).ok())
        .collect();
    let gives = |q: &weft_ir::Place| whole_capture(b, decl, q);
    let order = weft_ir::order::reverse_post_order(b);
    // The set at the entry of each block: `None` until a path reaches it.
    let mut at: Vec<Option<BTreeSet<u32>>> = vec![None; b.blocks.len()];
    if let Some(e) = at.get_mut(b.entry.index()) {
        *e = Some(BTreeSet::new());
    }
    let mut out: Option<BTreeSet<u32>> = None;
    let mut changed = true;
    let mut rounds = 0;
    while changed && rounds <= b.blocks.len() + 1 {
        changed = false;
        rounds += 1;
        for &bid in &order {
            let (Some(blk), Some(Some(start))) = (b.blocks.get(bid.index()), at.get(bid.index()))
            else {
                continue;
            };
            if blk.cleanup {
                continue;
            }
            let mut set = start.clone();
            for s in &blk.stmts {
                if let StmtKind::Assign(q, _) = &s.kind {
                    set.extend(gives(q));
                }
            }
            if let TermKind::Call { dest, .. } = &blk.term.kind {
                set.extend(gives(dest));
            }
            if matches!(blk.term.kind, TermKind::Return) {
                out = Some(match out {
                    Some(o) => o.intersection(&set).copied().collect(),
                    None => set.clone(),
                });
            }
            for to in blk.term.kind.normal_successors() {
                let Some(slot) = at.get_mut(to.index()) else {
                    continue;
                };
                let next = match slot {
                    Some(old) => old.intersection(&set).copied().collect(),
                    None => set.clone(),
                };
                if slot.as_ref() != Some(&next) {
                    *slot = Some(next);
                    changed = true;
                }
            }
        }
    }
    out.unwrap_or_default()
        .intersection(&all)
        .copied()
        .collect()
}

/// The part `late_parts` of a closure summary: the captures of closure `decl`
/// that can get a store into a part after the last whole new value, on some
/// path from the entry of body `b` to a `Return` (hole hunt round 57).
///
/// A store through a reference, and each terminator that runs code, can be a
/// store into a part of each capture.
fn late_parts(b: &weft_ir::Body, decl: &weft_ir::ClosureDecl) -> std::collections::BTreeSet<u32> {
    use std::collections::BTreeSet;
    use weft_ir::{Proj, StmtKind, TermKind};
    let all = || (0..decl.captures.len()).filter_map(|k| u32::try_from(k).ok());
    let env = b.params.first().copied();
    let store = |set: &mut BTreeSet<u32>, q: &weft_ir::Place| {
        if let Some(k) = whole_capture(b, decl, q) {
            set.remove(&k);
        } else if let (true, Some(Proj::Field(f))) = (Some(q.local) == env, q.proj.first()) {
            set.insert(f.0);
        } else if q.has_deref() {
            set.extend(all());
        }
    };
    let order = weft_ir::order::reverse_post_order(b);
    let mut at: Vec<BTreeSet<u32>> = vec![BTreeSet::new(); b.blocks.len()];
    let mut out: BTreeSet<u32> = BTreeSet::new();
    let mut changed = true;
    // The sets only grow, so this ends.
    while changed {
        changed = false;
        for &bid in &order {
            let blk = b.blocks.get(bid.index()).filter(|x| !x.cleanup);
            let (Some(blk), Some(start)) = (blk, at.get(bid.index())) else {
                continue;
            };
            let mut set = start.clone();
            for s in &blk.stmts {
                if let StmtKind::Assign(q, _) = &s.kind {
                    store(&mut set, q);
                }
            }
            match &blk.term.kind {
                TermKind::Goto(_) | TermKind::Switch { .. } | TermKind::Unreachable => {}
                TermKind::Return => out.extend(set.iter().copied()),
                TermKind::Call { dest, .. } => {
                    set.extend(all());
                    store(&mut set, dest);
                }
                _ => set.extend(all()),
            }
            for to in blk.term.kind.normal_successors() {
                if let Some(slot) = at.get_mut(to.index()) {
                    let had = slot.len();
                    slot.extend(set.iter().copied());
                    changed |= slot.len() != had;
                }
            }
        }
    }
    out
}

/// The part `late_muts` of a closure summary: the interface places that the
/// facts `facts` change or lend at the nodes that come after a node of
/// `rebind_nodes` of a capture in `rebinds` (on some path). A call gives the
/// captures their new values at `Ret`, so these changes come at `Ret` too
/// (hole H1 of the review of the ABC preview: `|| { r = &v[0]; v.push(3) }`).
/// `place` gives the interface place of a fact place.
fn late_muts(
    facts: &FnFacts,
    rebinds: &std::collections::BTreeSet<u32>,
    rebind_nodes: &[(u32, weft_facts::NodeId)],
    place: &dyn Fn(PlaceId) -> Option<(IPlace, u32)>,
) -> Vec<(IPlace, u32)> {
    use std::collections::BTreeSet;
    let mut next: BTreeMap<weft_facts::NodeId, Vec<weft_facts::NodeId>> = BTreeMap::new();
    for &(a, b) in &facts.cfg_edge {
        next.entry(a).or_default().push(b);
    }
    let mut seen: BTreeSet<weft_facts::NodeId> = BTreeSet::new();
    let mut work: Vec<weft_facts::NodeId> = rebind_nodes
        .iter()
        .filter(|(k, _)| rebinds.contains(k))
        .flat_map(|(_, n)| next.get(n).cloned().unwrap_or_default())
        .collect();
    while let Some(n) = work.pop() {
        if seen.insert(n) {
            work.extend(next.get(&n).cloned().unwrap_or_default());
        }
    }
    let mut out: Vec<(IPlace, u32)> = facts
        .mutates_at
        .iter()
        .chain(facts.lends_mut.iter())
        .filter(|(n, _)| seen.contains(n))
        .filter_map(|&(_, m)| place(m))
        .collect();
    out.sort();
    out.dedup();
    out
}

/// The aborts of the handled bodies, the clauses and the scope bodies
/// inside closure body `body` (stage R0d), as for the closure body itself:
/// an `assert`, and an abort of a callee. A failure of a callee does not
/// leave the closure if the `Fail` handler of the call is a local handler
/// whose handled body is inside the closure: its clause cannot resume
/// (W0504), so it ends the `handle` with its value. A `Fail` handler of the
/// maker (a captured capability) is outside the closure: the failure leaves
/// the closure.
fn nested_aborts(
    ir: &weft_ir::Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    out: &mut super::summary::Summary,
) {
    for (i, x) in ir.bodies.iter().enumerate() {
        let id = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        if id == body || crate::factgen::alpha::unit_root(ir, id) != body {
            continue;
        }
        for blk in x.blocks.iter().filter(|b| !b.cleanup) {
            match &blk.term.kind {
                TermKind::Assert { .. } => {
                    out.aborts.insert(Abort::Assert);
                }
                TermKind::Call {
                    callee: Callee::Fn(f, _),
                    caps,
                    ..
                } => {
                    let Ok(s) = sums.get(*f) else {
                        continue;
                    };
                    let caught = match caps {
                        weft_ir::CapArgs::Lexical(e) => {
                            match crate::factgen::frames::resolve(ir, tys, *e, "Fail", true) {
                                crate::factgen::frames::Dest::Handler { handler, .. } => {
                                    ir.handlers.get(handler.index()).is_some_and(|d| {
                                        crate::factgen::alpha::unit_root(ir, d.handled) == body
                                    })
                                }
                                crate::factgen::frames::Dest::Past => false,
                            }
                        }
                        weft_ir::CapArgs::Root => false,
                    };
                    for a in &s.aborts {
                        match a {
                            Abort::Raises if !caught => {
                                out.aborts.insert(a.clone());
                            }
                            Abort::Assert => {
                                out.aborts.insert(a.clone());
                            }
                            _ => {}
                        }
                    }
                    out.unknown_multi |= s.unknown_multi;
                }
                _ => {}
            }
        }
    }
}

/// The summary of closure body `body` from the facts `facts` of its
/// component in the terms of its interface (`docs/ir.md` 6.7, stage F11).
///
/// `returns` are the states before each `Return` of the body, `aborts` the
/// aborts of the summaries that the body applies at its calls of function
/// values, and `sums` the summaries that the fact generation applied.
///
/// - `muts`, `reads`, `lends`: the places of `mutates_at`, `reads_at` and
///   `lends_mut` whose root is a root of the interface (`closure_place`).
/// - `performs` and `aborts`: each effect of `escapes_at` (an operation of
///   it can abort), a failure or an `assert` of a callee or of the body.
/// - `uses`: each `Kept` and `ByRef` capture (the body names each capture).
/// - `moves`: each `ByMove` capture that the body moves.
/// - `rebinds`: each `Kept` or `ByRef` capture that each path to a `Return`
///   gives a whole new value.
/// - `puts`: the references of each heap slot of an interface place at a
///   `Return` (a store into a capture, a part of it or a place behind a
///   reference), and the new references of each `ByMove` capture; a
///   reference into a local of the body is the `Frame` root.
/// - `ret`: the places of `_0` at each `Return` that are in the interface (a
///   reference into a local is W0204 in the body).
/// - `runs`: each capture that the body calls (a function value of the
///   maker), `Many` if two calls or a call in a cycle run it.
#[allow(clippy::too_many_arguments)]
pub fn closure(
    ir: &weft_ir::Program,
    tys: &TyTable,
    sums: &Summaries,
    facts: &FnFacts,
    roots: &Roots,
    body: BodyId,
    aborts: &std::collections::BTreeSet<Abort>,
    fv: &FnParts<'_>,
) -> super::summary::Summary {
    use super::summary::{CapIface, ParamIface, Perform, Summary};
    use std::collections::BTreeSet;
    let (returns, runs) = (fv.returns, fv.runs);
    let mut out = Summary::default();
    let Some((_, decl)) = ir.closure_of(body) else {
        return out;
    };
    let Some(b) = ir.body(body) else {
        return out;
    };
    for (j, &l) in b.params.iter().enumerate().skip(1) {
        let name = b
            .locals
            .get(l.index())
            .and_then(|d| d.name.clone())
            .unwrap_or_else(|| format!("parameter {j}"));
        out.params.push(ParamIface {
            name,
            root: crate::roots::param(j - 1),
            in_place: None,
        });
    }
    let place = |p: PlaceId| {
        let base = facts.wild_base(p).unwrap_or(p);
        closure_place(ir, facts, roots, body, base, false)
    };
    for &(_, m) in &facts.mutates_at {
        out.muts.extend(place(m));
    }
    out.muts.sort();
    out.muts.dedup();
    // The changes of a closure that a callee of the body gives back
    // (`Handlers::row_muts_at`): only in the row, as for a function.
    for &(_, m) in fv.row_muts_at {
        out.row_muts.extend(place(m));
    }
    out.row_muts.sort();
    out.row_muts.dedup();
    let mut reads: Vec<IPlace> = facts
        .reads_at
        .iter()
        .filter_map(|&(_, r)| place(r).map(|x| x.0))
        .collect();
    reads.sort();
    reads.dedup();
    out.reads = reads;
    // The lends of code of a caller at the runs of the values of the
    // interface are not lends of the closure: a caller applies the values
    // that it gives there (part `runs`; follow-up F13.2 for a closure that a
    // callee made, which runs the values that it holds). The lends of
    // another summary at such a node stay (`Em::own_lends`).
    let mut lends: Vec<IPlace> = facts
        .lends_mut
        .iter()
        .filter(|x| !fv.run_nodes.contains(&x.0) || fv.lends.contains(x))
        .filter_map(|&(_, r)| place(r).map(|x| x.0))
        .collect();
    lends.sort();
    lends.dedup();
    out.lends = lends;
    for (_, e) in &facts.escapes_at {
        let pf = Perform {
            effect: e.clone(),
            cap: CapIface::Row,
        };
        out.aborts.insert(Abort::Perform(pf.clone()));
        out.performs.insert(pf);
    }
    out.aborts.extend(aborts.iter().cloned());
    let names: BTreeSet<String> = facts.escapes_at.iter().map(|(_, e)| e.clone()).collect();
    let counts = perform_counts((ir, sums), facts, (body, usize::MAX), fv, &names);
    let inf = Inferred {
        named: names,
        again: counts.again,
        skips: counts.skips,
        under_two: counts.under_two,
        unordered: counts.unordered,
        late: counts.late,
        // A closure body can return: `no_return` is only for functions.
        returns: true,
        firsts: counts.firsts,
        leads: counts.leads,
        follows: counts.follows,
        afters: counts.afters,
        loose: counts.loose,
        ..Inferred::default()
    };
    super::sig::count_parts(&mut out, &inf);
    // A perform through a captured capability (plan stage F16): an
    // operation of the handler of the capability, whose clause runs at the
    // node that runs the closure.
    for (_, k, effect) in fv.cap_performs {
        let pf = Perform {
            effect: effect.clone(),
            cap: CapIface::Cap(*k),
        };
        out.aborts.insert(Abort::Perform(pf.clone()));
        out.performs.insert(pf);
    }
    // A closure that performs through the capability of a caller (or a
    // captured capability) can give a place of its frame to an operation
    // (plan stages F15, F16).
    // A perform through a captured capability gives a place of the frame
    // if a place that it gives is not a place of the interface (a local of
    // the closure).
    // The node can run another closure, whose environment is no argument
    // (`let f = || op(&y[0]); f()`): the run gives the places of the
    // environment that `Summary::gives` names (`cap_given`). A closure that
    // gives a place of its own frame gives it at the node that runs it too.
    let escapes = facts.escapes_at.iter().map(|x| x.0);
    // A node can also run a value of the interface, whose code is not known.
    let runs_code = escapes.clone().any(|n| fv.run_nodes.contains(&n));
    let performs = fv.cap_performs.iter().map(|x| x.0).chain(escapes);
    let performs: std::collections::HashSet<weft_facts::NodeId> = performs.collect();
    let gives = facts
        .call_arg
        .iter()
        .map(|&(n, q, _)| (n, Some(q)))
        .chain(fv.cap_given.iter().copied())
        .any(|(n, q)| performs.contains(&n) && q.and_then(place).is_none());
    out.gives_frame = runs_code || gives;
    out.gives = given_params(facts, fv.cap_given, &performs, &|q| place(q).map(|x| x.0));
    out.pins = task_pins(facts, fv.code_opaque);
    // The effects that a task of the closure performs through a handler of
    // a caller: the node that runs the closure checks them (hole hunt round
    // 23).
    out.task_effects.clone_from(fv.task_effects);
    // A run of a value that the closure does not know (plan stage R0i-b).
    out.unknown_runs = fv.code_unknown;
    // A run of the closure passes the change on to the callers of its maker
    // (hole hunt round 82).
    out.caller_muts = fv.caller_muts;
    out.caller_reads = fv.caller_reads;
    out.op_places = op_places(fv.op_places, &|q| {
        closure_place(ir, facts, roots, body, q, true).map(|x| x.0)
    });
    out.dups = super::dups::dups_of(ir, tys, fv, body)
        .into_iter()
        .collect();
    out.joins = fv.joins.iter().copied().collect();
    out.abort_joins = fv.abort_joins.iter().copied().collect();
    // The tasks that run while the closure waits at an operation of a
    // handler of a caller (follow-up F19.5, issue #50).
    out.waits = super::tasks::waits_of(facts, usize::MAX, fv.waits, fv.cap_performs, &|q| {
        closure_place(ir, facts, roots, body, q, false).map(|x| x.0)
    })
    .into_iter()
    .map(|(e, (ws, rs))| {
        (
            e,
            super::summary::Wait {
                writes: ws.into_iter().collect(),
                reads: rs.into_iter().collect(),
            },
        )
    })
    .collect();
    // A node of the body that can resume more than once (a `multi`
    // operation, a callee that can): a run of the closure can. A perform
    // through a captured capability is a `multi` point of the node that
    // runs the closure (the clause of the handler, `clause_multi`), not of
    // a caller. A row of code of a caller at a run of a value of the
    // interface is not either: the caller applies the value that it gives,
    // with its own `multi` part (part `runs`; `Run::multi` keeps the row of
    // a value that the caller does not know either, issue #56). A node with
    // more rows than code of a caller added has another reason.
    let mut code_rows: BTreeMap<weft_facts::NodeId, usize> = BTreeMap::new();
    for &n in fv.run_multi {
        *code_rows.entry(n).or_default() += 1;
    }
    let mut rows: BTreeMap<weft_facts::NodeId, usize> = BTreeMap::new();
    for &n in &facts.multi_at {
        *rows.entry(n).or_default() += 1;
    }
    out.multi = rows.iter().any(|(n, &k)| {
        (!fv.cap_performs.iter().any(|(x, _, _)| x == n) || fv.cap_callers.contains(n))
            && k > code_rows.get(n).copied().unwrap_or(0)
    });
    for blk in &b.blocks {
        match &blk.term.kind {
            TermKind::Assert { .. } => {
                out.aborts.insert(Abort::Assert);
            }
            TermKind::Call {
                callee: Callee::Fn(f, _),
                ..
            } => {
                if let Ok(s) = sums.get(*f) {
                    for a in &s.aborts {
                        if matches!(a, Abort::Raises | Abort::Assert) {
                            out.aborts.insert(a.clone());
                        }
                    }
                    out.unknown_multi |= s.unknown_multi;
                }
            }
            _ => {}
        }
    }
    nested_aborts(ir, tys, sums, body, &mut out);
    // A child failure at a `join`, at `ScopeWait` or at a `fork` in a body of
    // the closure that no `Fail` handler of the closure stops raises past
    // the closure (stage R0e, as in [`summarize`] for a function body).
    for (i, x) in ir.bodies.iter().enumerate() {
        let id = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        if crate::factgen::alpha::unit_root(ir, id) != body {
            continue;
        }
        for blk in x.blocks.iter().filter(|b| !b.cleanup) {
            if !matches!(
                blk.term.kind,
                TermKind::Join { .. } | TermKind::ScopeWait { .. } | TermKind::Fork { .. }
            ) {
                continue;
            }
            let ds = crate::factgen::frames::destinations(ir, tys, sums, id, &blk.term.kind);
            let stopped = ds.iter().any(|d| match d {
                crate::factgen::frames::Dest::Handler { handler, .. } => ir
                    .handlers
                    .get(handler.index())
                    .is_some_and(|h| crate::factgen::alpha::unit_root(ir, h.handled) == body),
                crate::factgen::frames::Dest::Past => false,
            });
            if !ds.is_empty() && !stopped {
                out.aborts.insert(Abort::Raises);
            }
        }
    }
    // A callee that can start a pinned task (stage R0e, as in [`summarize`]):
    // a task that runs the closure is pinned too.
    if !ir.spawns.is_empty() {
        out.pins |= ir.bodies.iter().enumerate().any(|(i, x)| {
            let id = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
            crate::factgen::alpha::unit_root(ir, id) == body
                && x.blocks.iter().any(|blk| match &blk.term.kind {
                    TermKind::Call {
                        callee: Callee::Fn(f, _),
                        ..
                    } => sums.get(*f).is_ok_and(|s| s.pins),
                    _ => false,
                })
        });
    }
    // The function values of the interface that the body runs: its captures
    // and its parameters (stage F12).
    out.runs = runs_of(
        ir,
        &|r| from_runs(facts, roots, runs, r),
        runs,
        true,
        &|q| closure_place(ir, facts, roots, body, q, true).map(|x| x.0),
        Some(b),
    );
    // A change through a parameter and a live reference into a capture, or
    // the reverse (stage ALIASRUN): the body sees them as separate places. The
    // same for one of them and a place in an `Rc` object.
    let capture = |r: &IRoot| {
        matches!(
            r,
            IRoot::Capture(_) | IRoot::CaptureHeld(_) | IRoot::CaptureDeep(_)
        )
    };
    let param = |r: &IRoot| matches!(r, IRoot::Param(_) | IRoot::Held(_));
    let capture_of = |p: &IPlace| match p.root {
        IRoot::Capture(k) | IRoot::CaptureHeld(k) | IRoot::CaptureDeep(k) => Some(k),
        _ => None,
    };
    let param_of = |p: &IPlace| match p.root {
        IRoot::Param(i) | IRoot::Held(i) => Some(i),
        _ => None,
    };
    // Two places that one parameter or one capture gives.
    let one_value = |a: &IPlace, b: &IPlace| {
        (param_of(a).is_some() && param_of(a) == param_of(b))
            || (capture_of(a).is_some() && capture_of(a) == capture_of(b))
    };
    let pairs = fv.self_kept.iter().map(|&x| (x, false));
    for ((m, k, how), made) in pairs.chain(fv.made_kept.iter().map(|&x| (x, true))) {
        let (Some((im, _)), Some((ik, _))) = (
            closure_place(ir, facts, roots, body, m, true),
            closure_place(ir, facts, roots, body, k, true),
        ) else {
            continue;
        };
        // A place in an `Rc` object: a caller can give a reference into it.
        let group = |r: &IRoot| matches!(r, IRoot::Group(_));
        let outer = |r: &IRoot| capture(r) || param(r);
        if (capture(&im.root) && param(&ik.root))
            || (param(&im.root) && capture(&ik.root))
            || (group(&im.root) && outer(&ik.root))
            || (outer(&im.root) && group(&ik.root))
            || one_value(&im, &ik)
            // A change through the result of an operation of a caller: the
            // clause can give the place that the reference points into (hole
            // hunt round 40).
            || (im.root == IRoot::Caller && outer(&ik.root))
        {
            out.self_kept.push((im, ik, how));
        } else if made && param(&im.root) && param(&ik.root) && im.root != ik.root {
            // The closure that the body makes changes one parameter and
            // reads the other one: the body itself changes nothing, so its
            // call has no check of the arguments for it.
            out.self_kept.push((im, ik, how));
        } else if capture(&im.root) && capture(&ik.root) && capture_of(&im) != capture_of(&ik) {
            out.cap_kept.push((im, ik, how));
        }
    }
    for &(m, k, how) in fv.caller_kept {
        let at = |q| closure_place(ir, facts, roots, body, q, true).map(|x| x.0);
        let (Some(im), Some(ik)) = (at(m), at(k)) else {
            continue;
        };
        let with_caller = |a: &IPlace, b: &IPlace| {
            a.root == IRoot::Caller && (capture(&b.root) || param(&b.root))
        };
        if with_caller(&im, &ik) || with_caller(&ik, &im) {
            out.self_kept.push((im, ik, how));
        }
    }
    for x in [&mut out.self_kept, &mut out.cap_kept] {
        x.sort();
        x.dedup();
    }
    for r in &mut out.runs {
        r.then = fv.then_runs.contains(&(r.param, r.capture));
        r.before = fv.before_runs.contains(&(r.param, r.capture));
    }
    // How the body runs a value of its interface in a task of a scope
    // inside it, or in a branch of a `fork` (stage R0e, as in
    // [`summarize`]): a caller gives the places of the interface. A run as
    // a task with no such task (a value that a value of a callee runs as a
    // task) is the worst way.
    {
        let iface = |q: &PlaceId| {
            closure_place(ir, facts, roots, body, *q, false)
                .map(|x| x.0)
                .filter(|ip| {
                    matches!(
                        ip.root,
                        IRoot::Param(_)
                            | IRoot::Held(_)
                            | IRoot::Capture(_)
                            | IRoot::CaptureCell(_)
                            | IRoot::CaptureHeld(_)
                            | IRoot::CaptureDeep(_)
                            | IRoot::Group(_)
                    )
                })
        };
        apply_hows(&mut out.runs, fv.task_hows, &iface);
        // The tasks that run while the body runs a value of its interface
        // as plain code (stage R0e fix, OR7), as in [`summarize`].
        apply_during(&mut out.runs, fv.during, &iface, &|q| {
            of_caller(facts, roots, *q)
        });
        for u in fv.maker_uses {
            let Some(ip) = iface(&u.place) else {
                continue;
            };
            let w = out.task_uses.entry(u.site).or_default();
            let have = if u.write { &mut w.writes } else { &mut w.reads };
            if !have.contains(&ip) {
                have.push(ip);
                have.sort();
            }
        }
    }
    out.uses = decl
        .captures
        .iter()
        .enumerate()
        .filter(|(_, c)| {
            matches!(
                c.mode,
                weft_ir::CaptureMode::Kept | weft_ir::CaptureMode::ByRef
            )
        })
        .filter_map(|(k, _)| u32::try_from(k).ok())
        .collect();
    out.moves = moved_captures(b, decl);
    out.rebinds = rebound_captures(b, decl);
    out.late_parts = late_parts(b, decl);
    out.late_parts.retain(|k| out.rebinds.contains(k));
    out.late_muts = late_muts(facts, &out.rebinds, fv.rebind_nodes, &place);
    // The values that the body puts into interface places, and the result. A
    // result of a value of the interface has no place of its own (`|| f()`
    // with `f: fn() -> T`).
    let value_place = |r: PlaceId, frame: bool| -> Option<IPlace> {
        let root = facts.places.get(r.index()).map(|i| i.root);
        if root.is_some_and(|x| matches!(roots.role(x), Some(Role::Gret(..)))) {
            return Some(IPlace::root(IRoot::Given));
        }
        closure_place(ir, facts, roots, body, r, frame).map(|x| x.0)
    };
    let refs_of = |ps: &mut dyn Iterator<Item = PlaceId>| -> Vec<IPlace> {
        let mut v: Vec<IPlace> = ps.filter_map(|r| value_place(r, true)).collect();
        v.sort();
        v.dedup();
        v
    };
    let mut puts: BTreeMap<IPlace, BTreeSet<IPlace>> = BTreeMap::new();
    let mut ret: BTreeSet<IPlace> = BTreeSet::new();
    let env = b.params.first().copied();
    for st in returns {
        for (q, refs) in st.behind() {
            if let Some(into) = result_root(facts, roots, *q) {
                let named =
                    |r: PlaceId| result_root(facts, roots, r).or_else(|| value_place(r, true));
                let rs: Vec<IPlace> = refs.iter().filter_map(|&r| named(r)).collect();
                if !rs.is_empty() {
                    puts.entry(into).or_default().extend(rs);
                }
                continue;
            }
            let Some((into, _)) = closure_place(ir, facts, roots, body, *q, false) else {
                continue;
            };
            let rs = refs_of(&mut refs.iter().copied());
            if !rs.is_empty() {
                puts.entry(into).or_default().extend(rs);
            }
        }
        if let Some(env) = env {
            for (k, cap) in decl.captures.iter().enumerate() {
                if cap.mode != weft_ir::CaptureMode::ByMove {
                    continue;
                }
                let k32 = u32::try_from(k).unwrap_or(u32::MAX);
                let v = st.value((body, env), &[super::PathStep::Field(k32)]).flat();
                let rs = refs_of(&mut v.refs.iter().copied());
                if !rs.is_empty() {
                    puts.entry(IPlace::root(IRoot::Capture(k32)))
                        .or_default()
                        .extend(rs);
                }
            }
        }
        let r = st.value((body, b.ret), &[]).flat();
        for x in r.refs {
            ret.extend(value_place(x, false));
        }
    }
    let iface = |q: PlaceId| closure_place(ir, facts, roots, body, q, false).map(|x| x.0);
    let (fns, places, _) = ret_fns_of((ir, tys), returns, fv.made, body, &iface);
    out.ret.fns = fns.into_iter().collect();
    out.ret.many = ret_many(ir, returns, body);
    out.ret.sure = ret_sure(ir, tys, returns, body, &out.ret.fns);
    out.stale = fv.stale.iter().filter_map(|&q| iface(q)).collect();
    out.stale_again = fv.stale_again.iter().filter_map(|&q| iface(q)).collect();
    out.self_read = fv.self_read.iter().filter_map(|&q| iface(q)).collect();
    // The function values that the body puts into the heap slots of
    // interface places, with the places of their environments (stage F13).
    for (into, (fs, ps, _)) in stored_parts_of(
        (ir, tys),
        facts,
        roots,
        returns,
        fv.made,
        body,
        &iface,
        true,
    ) {
        if !ps.is_empty() {
            puts.entry(into.clone()).or_default().extend(ps);
        }
        if !fs.is_empty() {
            out.put_fns.push((into, fs.into_iter().collect()));
            out.put_many |= put_many(returns);
        }
    }
    for (into, refs, fns) in generic_puts(ir, tys, roots, body, fv.runs) {
        puts.entry(into.clone()).or_default().extend(refs);
        if !fns.is_empty() {
            out.put_fns.push((into, fns));
        }
    }
    let own = super::dups::own_dups(
        ir,
        tys,
        body,
        out.put_fns
            .iter()
            .map(|(k, v)| (k, super::dups::stores_own(k, v))),
    );
    out.dups
        .extend(own.difference(&out.dups.iter().copied().collect()));
    ret.extend(places);
    out.puts = puts
        .into_iter()
        .map(|(k, v)| (k, v.into_iter().collect()))
        .collect();
    out.ret.places = ret.into_iter().collect();
    out
}
