//! The check pipeline: parse, analyze, check, diagnose.

use weft_sema::{Analysis, Options};
use weft_syntax::diag::{Code, Diagnostic, Severity};
use weft_syntax::SourceFile;

use weft_facts::{FnFacts, Violations};

use crate::bridge::{self, SpecError};
use crate::diagnose::{diagnose_marked, resolve_lines};
use crate::evidence;
use crate::rules::{check, Report};

/// The result of checking a program.
#[derive(Clone, Debug)]
pub struct Checked {
    /// The analysis, with all facts.
    pub analysis: Analysis,
    /// One checker report per body, in the order of `analysis.bodies`. Empty
    /// for a program that the `ir` pipeline refuses ([`Checked::refused`]):
    /// the checker does not run on its facts.
    pub reports: Vec<Report>,
    /// All diagnostics, sorted by unit and location.
    pub diags: Vec<Diagnostic>,
    /// With `--facts=both` and a program in scope (plan §2.6): the check of
    /// the facts of the `ir` pipeline ([`Analysis::ir_facts`]). `None` when
    /// the `ir` pipeline gives the facts of the old lowering.
    pub ir: Option<Box<Self>>,
}

impl Checked {
    /// Returns true if no error was found.
    pub fn ok(&self) -> bool {
        !self.diags.iter().any(|d| d.severity == Severity::Error)
    }

    /// Returns true if the `ir` pipeline refuses the program (W0708, ADR
    /// 0016): the checker did not run on its facts, so [`Checked::reports`]
    /// is empty.
    pub fn refused(&self) -> bool {
        self.diags.iter().any(|d| d.code == Code::W0708)
    }

    /// Returns the codes of all diagnostics, in order.
    pub fn codes(&self) -> Vec<Code> {
        self.diags.iter().map(|d| d.code).collect()
    }
}

/// Runs the production checker on every body of an analysis.
///
/// `files[u]` is the source of unit `u`; it resolves line numbers in notes.
/// Each fact that a diagnostic reports gets the index of its body
/// ([`bridge::body_key`]), so two bodies with one name keep apart.
pub fn check_analysis(mut analysis: Analysis, files: &[SourceFile]) -> Checked {
    if let Some(p) = analysis.ir_scope.as_mut().and_then(|s| s.pending.take()) {
        return check_pending(analysis, files, p);
    }
    if let Some(why) = analysis.ir_scope.as_ref().and_then(|s| s.fallback.clone()) {
        // The `ir` pipeline does not check the program: it refuses it
        // (W0708). The old pipeline does not decide.
        let kept = weft_sema::kept_diags(&analysis.diags);
        let ir_view = analysis.ir_scope.as_ref().is_some_and(|s| s.ir_view);
        let r = refuse(&analysis, files, kept, &why);
        return with_old(r, analysis, files, ir_view);
    }
    let ir = analysis.ir_facts.take().map(|facts| {
        let mut view = analysis.clone();
        view.bodies = facts.bodies;
        view.diags = facts.diags;
        Box::new(check_bodies(view, files))
    });
    let mut c = check_bodies(analysis, files);
    c.ir = ir;
    c
}

/// The check of a program that the `ir` pipeline refuses: the facts of the
/// `ir` pipeline do not model a construct of the program, so they can miss
/// an error ([`weft_sema::factgen::Scope::fallback`] gives the reason `why`).
///
/// The result has the diagnostics `kept` (those of `typeck` and of the fact
/// generator) and the error W0708 with the reason. The checker does not run
/// on facts that are not full (no report), and the old pipeline does not
/// decide. The analysis keeps its bodies (the AST engine of `--unchecked`
/// runs them).
fn refuse(analysis: &Analysis, files: &[SourceFile], kept: Vec<Diagnostic>, why: &str) -> Checked {
    let mut view = analysis.clone();
    view.bodies = Vec::new();
    view.diags = kept;
    let mut d = Diagnostic::error(
        Code::W0708,
        format!("the checker does not support a construct of this program: {why}"),
        weft_syntax::ast::Span { lo: 0, hi: 0 },
    );
    d.unit = weft_sema::ROOT_UNIT;
    view.diags.push(d);
    let mut c = check_bodies(view, files);
    c.analysis = analysis.clone();
    c
}

/// Checks a program with a construct that the facts of the `ir` pipeline
/// do not model (stage R0g, `weft_sema::factgen::Scope::pending`).
///
/// `analysis` has the facts of the old lowering and, in
/// [`Analysis::ir_facts`], those of the `ir` pipeline. If the check of the
/// `ir` facts finds an error, the `ir` pipeline rejects the program and
/// gives the result (alone, or as [`Checked::ir`] next to the check of the
/// old facts). Else, if the program has the facts of the copies of stage
/// R0k-c1 (`weft_sema::factgen::Pending::copy`), they check it, and it is in
/// scope. Else the facts can miss an error, so the `ir` pipeline refuses the
/// program (W0708, ADR 0016): the scope gets the reason of the fallback, and
/// the old pipeline does not decide.
///
/// A program whose facts with the copies of the callees are not full can
/// have the facts of the view of the copies of the closure runs (plan stage
/// R0z C16, `weft_sema::factgen::Pending::weak`). The view is the last
/// choice: it applies only where the program is refused (W0708), so a
/// program that rule G rejects keeps that result. It checks the program only
/// if its result agrees with the result of the old pipeline (R-WERR,
/// [`weak_view`]).
///
/// A program that has full facts only by the marker forms of plan stages
/// R0z C10, NREF and RCODE-P3 (`weft_sema::factgen::Pending::markers_only`:
/// the self form, the nested slot of a known value, or a clear frame of code
/// of a caller) is a pending program with
/// the reason of main. If its `ir` facts find an error, it gets the result
/// of each pending program. If they find no error, they check it only if the
/// old pipeline accepts it too (R-SELF-AGREE, [`SELF_ACCEPTS`]).
/// The part view of plan stage R0z Z6 Part C
/// (`weft_sema::factgen::Pending::part`) comes first, with the same guard
/// ([`weak_view`]); a program with the part view has no view of the closure
/// runs.
///
/// The rules of plan stage R0z (Z1) keep two rules here:
///
/// 1. They change only a program that is refused (W0708) without them.
///    The checks of the `ir` facts and of the copies use the diagnostics of
///    the facts only ([`weft_sema::factgen::IrFacts::diags`]), so a program
///    that is in scope without Z1 gets the result that it gets without Z1.
///    A program of rule G (`Pending::rule_g`) is refused (W0708)
///    without Z1: each error of its `ir` view is an error of Z1.
/// 2. An error of Z1 is an error of its own list
///    ([`weft_sema::factgen::IrFacts::z1`]), never a diagnostic of the check
///    with the same code, span and text. For such a program, the errors of
///    Z1 (and, for rule G, the errors of its view) reject it only if the old
///    pipeline rejects it too ([`z1_rejects`]).
fn check_pending(
    mut analysis: Analysis,
    files: &[SourceFile],
    mut p: weft_sema::factgen::Pending,
) -> Checked {
    let z1_on = weft_sema::analysis::clause::z1_on();
    let weak = p.weak.take();
    let part = p.part.take();
    let mut kept = weft_sema::kept_diags(&analysis.diags);
    if let Some(facts) = analysis.ir_facts.take() {
        kept.clone_from(&facts.diags);
        let z1 = if z1_on { facts.z1 } else { Vec::new() };
        let mut view = analysis.clone();
        view.bodies = facts.bodies;
        view.diags = facts.diags;
        view.sigs = facts.sigs;
        if p.rule_g {
            // Without Z1 the program is refused (W0708).
            let mut ir = check_bodies(view, files);
            add_z1(&mut ir, z1);
            if !ir.ok() && z1_on && z1_rejects(&analysis, files) {
                for s in [&mut ir.analysis.ir_scope, &mut analysis.ir_scope]
                    .into_iter()
                    .flatten()
                {
                    s.fallback = None;
                }
                return with_old(ir, analysis, files, p.ir_view);
            }
        } else {
            let mut ir = check_bodies(view, files);
            if !ir.ok() {
                return with_old(ir, analysis, files, p.ir_view);
            }
            // The facts without the copies find no error: the facts of the
            // program with the copies of stage R0k-c1, if they cover each
            // construct, check the program (`Pending::copy`). The program is
            // in scope without Z1.
            if let Some(copy) = p.copy {
                let mut view = analysis.clone();
                view.bodies = copy.bodies;
                view.diags = copy.diags;
                view.sigs = copy.sigs;
                let ir = check_bodies(view, files);
                return with_old(ir, analysis, files, p.ir_view);
            }
            // Without Z1 the program is refused (W0708) here.
            if z1.iter().any(|d| d.severity == Severity::Error) && z1_rejects(&analysis, files) {
                add_z1(&mut ir, z1);
                return with_old(ir, analysis, files, p.ir_view);
            }
            // The marker forms of plan stages R0z C10, NREF and RCODE-P3: the facts
            // are full and find no error. They check the program only if the old pipeline
            // accepts it too (R-SELF-AGREE).
            if p.markers_only {
                if check_bodies(analysis.clone(), files).ok() {
                    if let Some(s) = analysis.ir_scope.as_mut() {
                        s.fallback = None;
                    }
                    return with_old(ir, analysis, files, p.ir_view);
                }
                p.reason = format!("{} ({SELF_ACCEPTS})", p.reason);
            }
        }
    }
    // The program is refused here (W0708). The part view (plan stage
    // R0z Z6 Part C) checks it in place of the refusal, with the guard
    // of the view of the closure runs (R-WERR, [`weak_view`]). A program with
    // the part view has no view of the closure runs.
    if let Some(w) = part {
        match weak_view(&analysis, files, *w) {
            Ok(ir) => {
                if let Some(s) = analysis.ir_scope.as_mut() {
                    s.fallback = None;
                }
                return with_old(ir, analysis, files, p.ir_view);
            }
            Err(why) => p.reason = format!("{} ({})", p.reason, part_refusal(why)),
        }
    }
    // The view of the copies of the closure runs (plan stage R0z C16) checks
    // it in place of the refusal W0708, but for the refusal R-WERR.
    if let Some(w) = weak {
        match weak_view(&analysis, files, *w) {
            Ok(ir) => {
                if let Some(s) = analysis.ir_scope.as_mut() {
                    s.fallback = None;
                }
                return with_old(ir, analysis, files, p.ir_view);
            }
            Err(why) => p.reason = format!("{} ({why})", p.reason),
        }
    }
    // The facts are not full, so the `ir` pipeline refuses the program
    // (W0708). The old pipeline does not decide.
    if let Some(s) = analysis.ir_scope.as_mut() {
        s.fallback = Some(p.reason.clone());
    }
    let r = refuse(&analysis, files, kept, &p.reason);
    with_old(r, analysis, files, p.ir_view)
}

/// The text of the refusal R-SELF-AGREE in the reason of a fallback (plan
/// stage R0z C10, `weft_sema::factgen::Pending::markers_only`).
///
/// The program has full facts only by the marker forms (the self form of
/// C10, the nested slot of a known value of NREF). The check of the `ir`
/// facts finds no error, but the old pipeline rejects the program. A miss of
/// the `ir` facts in another body would then be a lost diagnostic (review
/// round 1 of the stage: the self form next to an in-scope hole of main,
/// `h01` to `h04`, and the same class of NREF, `fixes/r0znref/h01` to `h04`).
/// So the program keeps the fallback of main, and the old
/// pipeline checks it.
pub const SELF_ACCEPTS: &str =
    "with the self form or a known value with a nested slot: the facts are full, and the check finds no error, but the old pipeline rejects the program";

/// The text of the refusal R-WERR in the reason of a fallback (plan stage R0z
/// C16, `weak_view`): the check of the view finds an error, and the old
/// pipeline accepts the program.
pub const WEAK_ERROR: &str =
    "with the copies of the closure runs: the facts are full, and the check finds an error that the old pipeline does not give";

/// The text of the refusal R-WERR in the reason of a fallback (plan stage R0z
/// C16, `weak_view`): the check of the view finds no error, and the old
/// pipeline rejects the program.
pub const WEAK_ACCEPTS: &str =
    "with the copies of the closure runs: the facts are full, and the check finds no error, but the old pipeline rejects the program";

/// The text of the refusal R-WERR in the reason of a fallback (plan stage R0z
/// C16, `weak_view`): both checks reject the program, with other errors (by
/// code and line).
pub const WEAK_OTHER: &str =
    "with the copies of the closure runs: the facts are full, and the check finds errors other than the errors of the old pipeline";

/// The text of the refusal R-WERR `why` of `weak_view` for the part view
/// of plan stage R0z Z6 Part C (`weft_sema::factgen::Pending::part`): the
/// name of the view is that of the part view.
pub fn part_refusal(why: &str) -> String {
    why.replacen(
        weft_sema::factgen::WEAK_RUNS,
        weft_sema::factgen::PART_VIEW,
        1,
    )
}

/// The check of the facts `w` of the view of the copies of the closure runs.
///
/// The facts come from plan stage R0z C16 (`weft_sema::factgen::Pending::weak`),
/// for a program that is refused (W0708) without the view.
///
/// The facts of the view are full. The view checks the program only if its
/// result agrees with the result of the old pipeline: no error and the old
/// pipeline accepts, or the same errors (by code and line) as the old
/// pipeline. Else (the refusal R-WERR) the result is the text of the
/// refusal, and the program is refused (W0708), as without the view:
///
/// - An error that the old pipeline does not give. The facts of the view
///   have the worst way of code of a caller, which can reject a program that
///   the old pipeline accepts and that runs with no fault.
/// - No error where the old pipeline rejects. The facts of the view are the
///   facts of the `ir` pipeline for each body of the program, so a miss of
///   the `ir` pipeline in another body (a body that main checks in scope)
///   would become a lost diagnostic: the program is in the fallback without
///   the view (review round 1 of the stage, `k01_combo_once_bad`).
/// - Errors other than the errors of the old pipeline. A true error of the
///   old pipeline can go, and a false positive of the view can be the only
///   error (review round 2 of the stage, `d01_lost_w0502_bad`,
///   `d02_fp_hides_real_bad`, `d05_same_code_moved_bad`).
fn weak_view(
    analysis: &Analysis,
    files: &[SourceFile],
    w: weft_sema::factgen::IrFacts,
) -> Result<Checked, &'static str> {
    let mut view = analysis.clone();
    view.bodies = w.bodies;
    view.diags = w.diags;
    view.sigs = w.sigs;
    if let Some(s) = view.ir_scope.as_mut() {
        s.fallback = None;
    }
    let ir = check_bodies(view, files);
    let old = check_bodies(analysis.clone(), files);
    match (ir.ok(), old.ok()) {
        (true, true) => Ok(ir),
        (false, true) => Err(WEAK_ERROR),
        (true, false) => Err(WEAK_ACCEPTS),
        (false, false) if error_lines(&ir, files) == error_lines(&old, files) => Ok(ir),
        (false, false) => Err(WEAK_OTHER),
    }
}

/// The errors of check `c`, by code and by unit and line, sorted: the
/// errors that the gate compares for its class `same`. With no source text
/// for the unit, the start of the span stands for the line.
fn error_lines(c: &Checked, files: &[SourceFile]) -> Vec<(Code, usize, usize)> {
    let mut out: Vec<(Code, usize, usize)> = c
        .diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(|d| {
            let line = files
                .get(d.unit)
                .map_or(d.span.lo as usize, |f| f.line(d.span));
            (d.code, d.unit, line)
        })
        .collect();
    out.sort();
    out
}

/// The result of the check `ir` of the `ir` pipeline: alone (`ir_view`),
/// or as [`Checked::ir`] next to the check of the old facts of `analysis`.
fn with_old(ir: Checked, analysis: Analysis, files: &[SourceFile], ir_view: bool) -> Checked {
    if ir_view {
        return ir;
    }
    let mut c = check_bodies(analysis, files);
    c.ir = Some(Box::new(ir));
    c
}

/// Adds the errors of the rules of Z1 `z1` to the check `ir`, in the order
/// of the diagnostics.
fn add_z1(ir: &mut Checked, z1: Vec<Diagnostic>) {
    if z1.is_empty() {
        return;
    }
    ir.diags.extend(z1);
    ir.diags
        .sort_by(|a, b| (a.unit, a.span.lo, &a.code).cmp(&(b.unit, b.span.lo, &b.code)));
    dedup_diags(&mut ir.diags);
}

/// The safety net of plan stage R0z (Z1): true if the check of the old facts
/// of `analysis` finds an error. An error of Z1 closes a fallback only then.
fn z1_rejects(analysis: &Analysis, files: &[SourceFile]) -> bool {
    !check_bodies(analysis.clone(), files).ok()
}

/// Runs the production checker on every body of `analysis`, with no `ir`
/// side.
fn check_bodies(analysis: Analysis, files: &[SourceFile]) -> Checked {
    let mut diags = analysis.diags.clone();
    let mut reports = Vec::new();
    for (i, b) in analysis.bodies.iter().enumerate() {
        let r = check(&b.facts);
        let mut ds = diagnose_marked(&b.facts, &r);
        for d in &mut ds {
            d.unit = b.unit;
            for key in &mut d.facts {
                *key = bridge::body_key(i, key);
            }
            if let Some(f) = files.get(b.unit) {
                resolve_lines(d, f);
            }
        }
        diags.extend(ds);
        reports.push(r);
    }
    diags.sort_by(|a, b| (a.unit, a.span.lo, &a.code).cmp(&(b.unit, b.span.lo, &b.code)));
    fold(&mut diags);
    dedup_diags(&mut diags);
    Checked {
        analysis,
        reports,
        diags,
        ir: None,
    }
}

/// Folds the facts of each diagnostic with a [`crate::diagnose::FOLD`]
/// message into the W0204 of the signature check of the same parameter
/// before it (the nearest one in the same unit), and removes it. With no
/// such diagnostic, it stays as a W0204 at its own span. `diags` must be
/// sorted.
fn fold(diags: &mut Vec<Diagnostic>) {
    use crate::diagnose::FOLD;
    let mut i = 0;
    while i < diags.len() {
        let Some(name) = diags
            .get(i)
            .and_then(|d| d.message.strip_prefix(FOLD))
            .map(str::to_string)
        else {
            i += 1;
            continue;
        };
        let unit = diags.get(i).map_or(0, |d| d.unit);
        let text = format!("by-value parameter `{name}`");
        let host = (0..i).rev().find(|&j| {
            diags.get(j).is_some_and(|d| {
                d.unit == unit
                    && d.code == weft_syntax::diag::Code::W0204
                    && d.message.contains(&text)
                    && d.facts.is_empty()
            })
        });
        if let Some(j) = host {
            let facts = diags
                .get_mut(i)
                .map(|d| std::mem::take(&mut d.facts))
                .unwrap_or_default();
            if let Some(h) = diags.get_mut(j) {
                h.facts.extend(facts);
            }
            diags.remove(i);
        } else {
            if let Some(d) = diags.get_mut(i) {
                d.message = format!(
                    "a returned reference cannot point into the by-value parameter `{name}`: it goes out of scope at the return"
                );
            }
            i += 1;
        }
    }
}

/// Removes a diagnostic that is equal to the diagnostic before it.
///
/// Two diagnostics can be equal also when they report other facts of the spec
/// (`Diagnostic::facts`). The one that stays reports the facts of both.
/// `diags` must be sorted.
pub fn dedup_diags(diags: &mut Vec<Diagnostic>) {
    diags.dedup_by(|b, a| {
        let same = (&a.code, a.severity, &a.message, a.span, &a.notes, a.unit)
            == (&b.code, b.severity, &b.message, b.span, &b.notes, b.unit);
        if same {
            a.facts.append(&mut b.facts);
        }
        same
    });
}

/// Parses, analyzes and checks one source text, on a large stack
/// ([`weft_sema::on_large_stack`]).
pub fn check_source(name: &str, src: &str, opts: Options) -> Checked {
    weft_sema::on_large_stack(|| check_source_here(name, src, opts))
}

/// Parses, analyzes and checks one source text on the current stack.
fn check_source_here(name: &str, src: &str, opts: Options) -> Checked {
    let files = vec![
        SourceFile::new("prelude.wf", weft_sema::PRELUDE_SRC),
        SourceFile::new(name, src),
    ];
    match weft_sema::analyze_source(src, opts) {
        Ok(a) => check_analysis(a, &files),
        Err(d) => Checked {
            analysis: Analysis {
                program: weft_sema::Program::default(),
                sigs: Vec::new(),
                bodies: Vec::new(),
                decls: Vec::new(),
                diags: Vec::new(),
                lowerings: 0,
                work: weft_sema::Work::default(),
                thir: Vec::new(),
                thir_tys: weft_sema::thir::TyTable::new(),
                thir_decl_error: None,
                ir_scope: None,
                ir_facts: None,
            },
            reports: Vec::new(),
            diags: vec![d],
            ir: None,
        },
    }
}

/// A body where the production checker and the spec disagree.
#[derive(Clone, Debug)]
pub struct Disagreement {
    /// The function name.
    pub function: String,
    /// The checker result.
    pub checker: Violations,
    /// The spec result, or the reason that the spec has no result.
    pub spec: Result<Violations, SpecError>,
    /// The differences between the evidence of the checker and the
    /// derivations of the spec ([`evidence::differences`]).
    pub evidence: Vec<String>,
}

/// Runs the Datalog spec on every body and compares it with the checker: the
/// violations, and the evidence of W0301 and W0405 ([`evidence`]).
///
/// Returns the number of bodies that agree, or the disagreements. A body
/// where the spec fails is a disagreement.
pub fn agreement(c: &Checked) -> Result<usize, Vec<Disagreement>> {
    agreement_with(c, |f, r| {
        let out = evidence::evaluate_probes(f)?;
        Ok((bridge::violations(&out)?, evidence::differences(f, r, &out)))
    })
}

/// The violations of the spec for one body, and the differences of the
/// evidence.
type SpecResult = Result<(Violations, Vec<String>), SpecError>;

/// Compares the checker with the violations that `spec` gives for each body,
/// and with the differences of the evidence that it finds.
fn agreement_with(
    c: &Checked,
    spec: impl Fn(&FnFacts, &Report) -> SpecResult,
) -> Result<usize, Vec<Disagreement>> {
    let mut bad = Vec::new();
    for (b, r) in c.analysis.bodies.iter().zip(&c.reports) {
        let (spec, evidence) = match spec(&b.facts, r) {
            Ok((v, e)) => (Ok(v), e),
            Err(e) => (Err(e), Vec::new()),
        };
        if spec.as_ref() != Ok(&r.violations) || !evidence.is_empty() {
            bad.push(Disagreement {
                function: b.facts.name.clone(),
                checker: r.violations.clone(),
                spec,
                evidence,
            });
        }
    }
    if bad.is_empty() {
        Ok(c.analysis.bodies.len())
    } else {
        Err(bad)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn equal_diagnostics_keep_the_facts_of_both() {
        let span = weft_syntax::ast::Span { lo: 1, hi: 2 };
        let a = Diagnostic::error(Code::W0301, "m", span)
            .with_facts(["body 0: error(v1, n2)".to_string()]);
        let b = Diagnostic::error(Code::W0301, "m", span)
            .with_facts(["body 1: error(v1, n2)".to_string()]);
        let c = Diagnostic::error(Code::W0301, "other", span);
        let mut diags = vec![a, b, c];
        dedup_diags(&mut diags);
        assert_eq!(diags.len(), 2);
        assert_eq!(
            diags[0].facts,
            ["body 0: error(v1, n2)", "body 1: error(v1, n2)"]
        );
        assert!(diags[1].facts.is_empty());
    }

    /// A checked program can come back from the thread of
    /// [`weft_sema::on_large_stack`].
    #[test]
    fn a_checked_program_is_send_and_sync() {
        fn send_sync<T: Send + Sync>() {}
        send_sync::<Checked>();
    }

    /// An `emit` that writes no fact (the test hook of plan stage F1). Its
    /// type is `weft_sema::factgen::Emit`, so it returns a `Result`.
    #[allow(clippy::unnecessary_wraps)]
    const fn empty(
        _: &weft_sema::factgen::Input<'_>,
        _: &mut [FnFacts],
    ) -> Result<(), weft_sema::factgen::Unsupported> {
        Ok(())
    }

    /// The analysis of `src` with the hook [`empty`], every group on, and the
    /// pipeline `facts`.
    fn hooked(src: &str, facts: weft_sema::FactGen) -> Analysis {
        let units = vec![
            weft_sema::prelude_unit().expect("the prelude"),
            weft_sema::Unit {
                name: String::new(),
                file: weft_syntax::parse_file(src).expect("the source"),
                is_std: false,
            },
        ];
        let opts = Options {
            facts,
            ir_groups: weft_sema::Groups::ALL,
            ..Options::default()
        };
        weft_sema::analyze_with_emit(&units, opts, empty)
    }

    const ESCAPE: &str = "effect Log { fn log(msg: String) }
fn as_result() {
    let f = handle Log { fn log(m) { resume(()) } } in || log(\"late\")
}
";

    #[test]
    fn the_both_mode_checks_both_fact_sets() {
        let files = [
            SourceFile::new("prelude.wf", weft_sema::PRELUDE_SRC),
            SourceFile::new("a.wf", ESCAPE),
        ];
        let c = check_analysis(hooked(ESCAPE, weft_sema::FactGen::Both), &files);
        assert!(c.codes().contains(&Code::W0313), "{:?}", c.codes());
        let ir = c.ir.as_ref().expect("the ir side");
        assert!(ir.diags.is_empty(), "{:?}", ir.codes());
        assert!(ir.ir.is_none());
        assert_eq!(ir.reports.len(), 1);
        // The ir side is the result of the ir mode.
        let alone = check_analysis(hooked(ESCAPE, weft_sema::FactGen::Ir), &files);
        assert_eq!(alone.codes(), ir.codes());
        assert!(alone.ir.is_none());
        // Out of scope, the both mode has no ir side.
        let old = check_source(
            "a.wf",
            ESCAPE,
            Options {
                facts: weft_sema::FactGen::Old,
                ..Options::default()
            },
        );
        assert!(old.ir.is_none());
    }

    #[test]
    fn agreement_counts_the_bodies() {
        let c = check_source("a.wf", "fn f() {}\nfn g() {}\n", Options::default());
        assert_eq!(agreement(&c).map_err(|d| d.len()), Ok(2));
    }

    #[test]
    fn a_spec_that_fails_is_a_disagreement() {
        let c = check_source("a.wf", "fn f() {}\n", Options::default());
        let Err(e) = weft_datalog::parse_program_named("bad.dl", "x(") else {
            panic!("`x(` parses");
        };
        let fail = |_: &FnFacts, _: &Report| Err(SpecError::Eval(e.clone()));
        let Err(bad) = agreement_with(&c, fail) else {
            panic!("a failed spec agrees");
        };
        assert_eq!(bad.len(), 1);
        assert_eq!(bad[0].function, "f");
        assert_eq!(bad[0].checker, Violations::default());
        let text = bad[0].spec.as_ref().map_err(ToString::to_string);
        assert_eq!(
            text,
            Err(format!("the spec does not evaluate: {e}")),
            "{:?}",
            bad[0].spec
        );
        // A different result is a disagreement too.
        let mut other = Violations::default();
        other.stealable.insert(weft_facts::TaskId(0));
        let Err(bad) = agreement_with(&c, |_, _| Ok((other.clone(), Vec::new()))) else {
            panic!("different violations agree");
        };
        assert_eq!(bad[0].spec, Ok(other));
        // A difference of the evidence is a disagreement too.
        let same = |_: &FnFacts, r: &Report| Ok((r.violations.clone(), vec!["x".to_string()]));
        let Err(bad) = agreement_with(&c, same) else {
            panic!("a difference of the evidence agrees");
        };
        assert_eq!(bad[0].evidence, ["x"]);
    }
}
