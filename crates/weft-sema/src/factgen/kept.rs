//! Rule D, form 3: a closure that a clause keeps across its `resume` (plan
//! stage R0z Q01; `docs/ir.md` 6.9).
//!
//! A clause of a handler outside the handled body of handler `h` gets a
//! closure that performs through the capability of `h`, and runs it after
//! its `resume`. The `resume` runs the rest of the handled body of the
//! clause to its end, so `h` ended, and the perform finds no handler: the
//! closure left its handler (W0313, "the body gives it to code that can keep
//! it"). The analysis gives this W0313 for a run before the `resume`
//! (`crate::analysis::transfer::check_cap_apps`, the capability is live).
//! After the `resume` it only notes a run outside the handler
//! (`crate::analysis::clause::note_pending_escape`), because the value at
//! the run node can be an old value that the body no longer has.
//!
//! This module gives the W0313 for such a note where each condition holds:
//!
//! - R-KEPT-SOLE and R-KEPT-LIVE (`crate::analysis::clause::kept_nodes`):
//!   the run node runs only closures that perform through a capability that
//!   was live at a resume point of the clause and is not live at the node.
//! - R-KEPT-RESCUE ([`rescue_free`]): no other handler can serve the
//!   perform.
//!
//! Then each run of the node that reaches the perform has no handler. A
//! condition that fails keeps the note, so the program keeps its result of
//! before (the pending rule of stage R0g).

use std::collections::{BTreeMap, BTreeSet};

use weft_ir::{
    BodyId, BodyKind, Callee, CapOperand, EffectId, HandlerId, OpIdx, Program, TermKind,
};
use weft_syntax::diag::{Diagnostic, Severity};

use super::{checks, Input};
use crate::analysis::clause::{Escape, KeptNode};

/// True if the handler `g` of program `p` is inside the handled body `hb`
/// with no closure body on the way: the parent chain of the site of `g`
/// reaches `hb` through handled bodies, scope bodies and clauses only. Such
/// a handler runs only while `hb` runs. A handler in a closure body can run
/// where the closure runs.
fn handler_inside(p: &Program, g: HandlerId, hb: BodyId) -> bool {
    let Some(mut at) = p.handlers.get(g.index()).map(|d| d.site) else {
        return false;
    };
    for _ in 0..=p.bodies.len() {
        if at == hb {
            return true;
        }
        let Some(b) = p.body(at) else {
            return false;
        };
        match (b.kind, b.parent) {
            (BodyKind::Closure(_), _) | (_, None) => return false,
            (_, Some(up)) => at = up,
        }
    }
    false
}

/// R-KEPT-RESCUE: true if no handler but `h` can serve a perform through
/// the capability of handler `h` of the program of `input` after `h` ended.
///
/// The interpreter looks for the handler of a perform in the handler
/// environment of the closure, from the innermost one: a handler around the
/// site of `h`, a handler of a caller, an outer run of `h` itself, or the
/// root handler of the runtime can serve a perform through a capability
/// that ended. Each part refuses one of them:
///
/// - (a) the effect is not a standard effect (no root handler);
/// - (b) no other handler of the effect is in the program (with the copies
///   and the test blocks), but a handler inside the handled body of `h`
///   ([`handler_inside`]), which ended with it;
/// - (c) the function of the site of `h` cannot run again while a run of it
///   is live, and the site is in a function and in no closure body
///   (`super::instantiate::reentrant_site`, the test of R-REC);
/// - (d) the program is a binary: no code outside the program runs it.
///
/// A decision of the user makes such a perform a fault of the run (plan
/// stage DEADCAP). Then this test is not a part of the soundness of the rule:
/// it keeps out only the programs that the interpreter of now rescues, and
/// it goes in stage DEADCAP with the change of the interpreter.
fn rescue_free(input: &Input<'_>, h: HandlerId) -> bool {
    let p = &input.built.program;
    let tys = &input.built.tys;
    let Some(d) = p.handlers.get(h.index()) else {
        return false;
    };
    let user = tys
        .effects()
        .get(d.effect.index())
        .is_some_and(|e| !crate::effects::is_std(&e.identity));
    if !user || !super::binary_main(input.analysis) {
        return false;
    }
    let alone = p.handlers.iter().enumerate().all(|(i, g)| {
        let id = HandlerId(u32::try_from(i).unwrap_or(u32::MAX));
        id == h || g.effect != d.effect || handler_inside(p, id, d.handled)
    });
    alone && !super::instantiate::reentrant_site(p, tys, h)
}

/// R-KEPT-END (the review of Q01, round 1, class (iii)): true if no code of
/// program `p` can abort the run of clause `cb` or of the rest of the
/// handled body of its handler past that handler.
///
/// The code of the clause after its `resume` runs only when the rest of the
/// handled body ends. If the rest (or the clause before its `resume`) always
/// aborts to a handler outside, the run node never runs, and the program is
/// clean. The facts do not show such an abort: the analysis gives the end of
/// the handled body a state also when only an abort leaves it. So the test
/// is fail-closed and static, over each body of the program:
///
/// - an abort to a handler: a perform of an operation whose clause can end
///   with no `resume` (`clause::lands`), of a handler that is not inside the
///   handled body of the handler of `cb` ([`handler_inside`]; such a clause
///   ends at its `handle`, outside). The test compares the effect and the
///   operation, not the handler: a perform of an operation of the effect, of
///   any handler, is a refusal.
/// - a failure: a perform of the standard `Fail`, a call of a function with
///   no body whose stated row is not empty or not known (the runtime raises a
///   failure in a read of a file or a `join`), and each terminator of a task
///   or a scope.
///
/// A perform whose effect is not known is a refusal too.
fn rest_ends(p: &Program, tys: &weft_ir::TyTable, cb: BodyId) -> bool {
    let Some(BodyKind::Clause(hc, _)) = p.body(cb).map(|b| b.kind) else {
        return false;
    };
    let Some(hd) = p.handlers.get(hc.index()) else {
        return false;
    };
    let mut landing: BTreeSet<(EffectId, OpIdx)> = BTreeSet::new();
    for (i, g) in p.handlers.iter().enumerate() {
        let gid = HandlerId(u32::try_from(i).unwrap_or(u32::MAX));
        if handler_inside(p, gid, hd.handled) {
            continue;
        }
        for &(op, c) in &g.clauses {
            if crate::analysis::clause::lands(p, c) {
                landing.insert((g.effect, op));
            }
        }
    }
    p.bodies.iter().enumerate().all(|(i, b)| {
        let id = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        b.blocks
            .iter()
            .filter(|blk| !blk.cleanup)
            .all(|blk| ends_term(p, tys, id, &blk.term.kind, &landing))
    })
}

/// True if terminator `t` of body `b` cannot abort past a handler
/// ([`rest_ends`]): `landing` holds the operations whose clause can end with
/// no `resume`.
fn ends_term(
    p: &Program,
    tys: &weft_ir::TyTable,
    b: BodyId,
    t: &TermKind,
    landing: &BTreeSet<(EffectId, OpIdx)>,
) -> bool {
    let fail = |e: EffectId| {
        tys.effects()
            .get(e.index())
            .is_none_or(|x| x.identity == super::frames::FAIL)
    };
    match t {
        TermKind::Goto(_)
        | TermKind::Switch { .. }
        | TermKind::Return
        | TermKind::Unreachable
        | TermKind::UnwindExit
        | TermKind::Assert { .. }
        | TermKind::IterNext { .. }
        | TermKind::Resume { .. }
        | TermKind::Handle { .. }
        // A function value runs a body of the program, and the test reads
        // each body.
        | TermKind::Call {
            callee: Callee::Value(_),
            ..
        } => true,
        TermKind::Perform { cap, op, .. } => {
            let e = match cap {
                CapOperand::Row(e) => Some(*e),
                CapOperand::Local(c) => crate::analysis::clause::cap_handler(p, b, c)
                    .and_then(|h| p.handlers.get(h.index()))
                    .map(|d| d.effect)
                    .or_else(|| crate::analysis::clause::captured_cap(p, tys, b, c).map(|x| x.1)),
            };
            e.is_some_and(|e| !fail(e) && !landing.contains(&(e, *op)))
        }
        TermKind::Call {
            callee: Callee::Fn(f, _),
            ..
        } => p
            .fns
            .get(f.index())
            .is_some_and(|d| d.body.is_some() || d.stated_row.as_ref().is_some_and(Vec::is_empty)),
        _ => false,
    }
}

/// The handlers of the nodes `nodes` that get W0313: the handlers of each
/// node whose handlers all pass R-KEPT-RESCUE and whose clause passes
/// R-KEPT-END ([`rest_ends`]). One node is sufficient for a handler; a node
/// of the same handler that does not pass is no veto.
fn kept_handlers(input: &Input<'_>, nodes: &[KeptNode]) -> Vec<HandlerId> {
    let p = &input.built.program;
    let mut free: BTreeMap<HandlerId, bool> = BTreeMap::new();
    let mut ends: BTreeMap<BodyId, bool> = BTreeMap::new();
    let mut out = Vec::new();
    for n in nodes {
        let mut all = !n.handlers.is_empty();
        for &h in &n.handlers {
            all &= *free.entry(h).or_insert_with(|| rescue_free(input, h));
        }
        all &= crate::analysis::clause::enclosing_clause(p, n.body).is_some_and(|cb| {
            *ends
                .entry(cb)
                .or_insert_with(|| rest_ends(p, &input.built.tys, cb))
        });
        if all {
            out.extend(n.handlers.iter().copied());
        }
    }
    out.sort();
    out.dedup();
    out
}

/// Gives W0313 (`Escape::Given`, the text and the span of
/// `checks::cap_escapes`) for the runs outside a handler of `pending` (the
/// notes of `crate::analysis::clause::note_pending_escape`) that no
/// diagnostic reports, if each such note can get one.
///
/// Each note that no diagnostic reports must have no task flag, and its
/// handler must be a handler of the nodes `nodes` that pass each condition
/// (the module text). Else the rule gives nothing: the notes stay, and the
/// program keeps its result of before. With one W0313 and a note that stays,
/// the pending rule of stage R0g would check the program in scope with that
/// W0313 only, and the old pipeline gives a diagnostic for the other note
/// too (`fixes/r0zq01/q17_two_escapes_bad`).
///
/// The diagnostics go into the diagnostics of the emit. One `handle` span
/// gets one W0313, also for two handlers with one span (the copies of a
/// callee). The caller then looks for the W0313 of each note in the
/// diagnostics, as before.
pub(super) fn report(input: &Input<'_>, nodes: &[KeptNode], pending: &[(HandlerId, bool)]) {
    let p = &input.built.program;
    let open: Vec<(HandlerId, bool)> = {
        let ds = input.diags.borrow();
        let mut v: Vec<(HandlerId, bool)> = pending
            .iter()
            .copied()
            .filter(|&e| !super::escape_reported(p, &ds, e))
            .collect();
        v.sort();
        v.dedup();
        v
    };
    // No note that the rule can report: no search of the program.
    if open.is_empty()
        || open
            .iter()
            .any(|&(h, task)| task || !nodes.iter().any(|n| n.handlers.contains(&h)))
    {
        return;
    }
    let kept = kept_handlers(input, nodes);
    let add = reports(p, &open, &kept, |h| {
        checks::cap_escapes(p, &input.built.tys, &[(h, Escape::Given)])
    });
    input.diags.borrow_mut().extend(add);
}

/// The W0313 diagnostics for the notes `open` that no diagnostic reports:
/// none if a note has a task flag or a handler that is not in `kept`, or if
/// `diags_of` gives no W0313 at the `handle` of a handler of `open` (each
/// note gets its W0313, else none does). One `handle` span gets one W0313.
fn reports(
    p: &Program,
    open: &[(HandlerId, bool)],
    kept: &[HandlerId],
    diags_of: impl Fn(HandlerId) -> Vec<Diagnostic>,
) -> Vec<Diagnostic> {
    if open.iter().any(|(h, task)| *task || !kept.contains(h)) {
        return Vec::new();
    }
    let mut add: Vec<Diagnostic> = Vec::new();
    for &(h, _) in open {
        if super::escape_reported(p, &add, (h, false)) {
            continue;
        }
        add.extend(
            diags_of(h)
                .into_iter()
                .filter(|d| d.severity == Severity::Error),
        );
    }
    if open
        .iter()
        .all(|&(h, _)| super::escape_reported(p, &add, (h, false)))
    {
        add
    } else {
        Vec::new()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The form of `fixes/r0zq01/q01_direct_bad`.
    const FORM: &str = "effect Note { fn note(x: u64) }\neffect Run { fn run(f: fn()) }\nfn main() {\n    handle Run { fn run(f) { resume(()); f() } } in {\n        handle Note { fn note(x) { print(x); resume(()) } } in run(|| note(2))\n    }\n}\n";

    /// The IR of `src`.
    fn built(src: &str) -> crate::irbuild::Built {
        let a = crate::analyze_source(src, crate::Options::default())
            .unwrap_or_else(|d| panic!("the source does not parse: {}", d.message));
        crate::irbuild::build(&a)
    }

    /// The handler of the effect `name` in `b`.
    fn handler_of(b: &crate::irbuild::Built, name: &str) -> HandlerId {
        let i = b
            .program
            .handlers
            .iter()
            .position(|d| {
                b.tys
                    .effects()
                    .get(d.effect.index())
                    .is_some_and(|e| e.name == name)
            })
            .unwrap_or_else(|| panic!("no handler of `{name}`"));
        HandlerId(u32::try_from(i).unwrap_or(u32::MAX))
    }

    /// The W0313 of handler `h` of `b`.
    fn w0313(b: &crate::irbuild::Built, h: HandlerId) -> Vec<Diagnostic> {
        checks::cap_escapes(&b.program, &b.tys, &[(h, Escape::Given)])
    }

    #[test]
    fn a_kept_note_gets_one_w0313_at_its_handle() {
        let b = built(FORM);
        let note = handler_of(&b, "Note");
        let ds = reports(&b.program, &[(note, false)], &[note], |h| w0313(&b, h));
        assert_eq!(ds.len(), 1, "{ds:?}");
        assert!(super::super::escape_reported(
            &b.program,
            &ds,
            (note, false)
        ));
    }

    #[test]
    fn a_note_with_no_diagnostic_gets_nothing() {
        // No W0313 (`cap_escapes` gives none for a handler that the program
        // does not have): the note stays a construct with no full facts.
        let p = Program::default();
        let h = HandlerId(0);
        assert!(reports(&p, &[(h, false)], &[h], |_| Vec::new()).is_empty());
        let b = built(FORM);
        let note = handler_of(&b, "Note");
        let run = handler_of(&b, "Run");
        // A W0313 at another `handle` does not report the note.
        assert!(reports(&b.program, &[(note, false)], &[note], |_| w0313(&b, run)).is_empty());
    }

    #[test]
    fn a_note_that_the_rule_does_not_keep_stops_each_w0313() {
        let b = built(FORM);
        let note = handler_of(&b, "Note");
        let run = handler_of(&b, "Run");
        let both = [(note, false), (run, false)];
        assert!(reports(&b.program, &both, &[note], |h| w0313(&b, h)).is_empty());
        assert_eq!(
            reports(&b.program, &both, &[note, run], |h| w0313(&b, h)).len(),
            2
        );
        // A run in a task (W0314) is not a note of the rule.
        assert!(reports(&b.program, &[(note, true)], &[note], |h| w0313(&b, h)).is_empty());
    }

    /// The clause of `run` in `b`.
    fn run_clause(b: &crate::irbuild::Built) -> BodyId {
        let run = handler_of(b, "Run");
        b.program.handlers[run.index()].clauses[0].1
    }

    #[test]
    fn the_rest_must_end_with_no_abort_past_the_handler() {
        let b = built(FORM);
        assert!(rest_ends(&b.program, &b.tys, run_clause(&b)));
        // A clause of a handler outside with no `resume`, and a perform of
        // its operation in the rest (review round 1, class (iii)).
        let abort = FORM
            .replace("effect Run", "effect Stop { fn stop() }\neffect Run")
            .replace(
                "    handle Run",
                "    handle Stop { fn stop() { print(5) } } in {\n    handle Run",
            )
            .replace("in run(|| note(2))", "in { run(|| note(2)); stop() }")
            .replace("    }\n}\n", "    }\n    }\n}\n");
        let b = built(&abort);
        assert!(!rest_ends(&b.program, &b.tys, run_clause(&b)), "{abort}");
        // The handler with no perform of its operation: the rest ends.
        let quiet = abort.replace("; stop() }", " }");
        let b = built(&quiet);
        assert!(rest_ends(&b.program, &b.tys, run_clause(&b)), "{quiet}");
        // The standard `Fail`: a perform of it is a refusal.
        let fail = FORM
            .replace(
                "    handle Run",
                "    handle Fail { fn fail(m) { print(m) } } in {\n    handle Run",
            )
            .replace("in run(|| note(2))", "in { run(|| note(2)); fail(\"x\") }")
            .replace("    }\n}\n", "    }\n    }\n}\n");
        let b = built(&fail);
        assert!(!rest_ends(&b.program, &b.tys, run_clause(&b)), "{fail}");
        // A body that is not a clause.
        assert!(!rest_ends(&b.program, &b.tys, BodyId(0)));
    }

    #[test]
    fn a_handler_inside_the_handled_body_runs_only_while_it_runs() {
        let b = built(FORM);
        let p = &b.program;
        let note = handler_of(&b, "Note");
        let run = handler_of(&b, "Run");
        let hb = |h: HandlerId| p.handlers[h.index()].handled;
        assert!(handler_inside(p, note, hb(run)));
        assert!(!handler_inside(p, run, hb(note)));
        assert!(!handler_inside(p, HandlerId(99), hb(run)));
    }
}
