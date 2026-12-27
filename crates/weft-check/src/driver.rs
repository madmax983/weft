//! The check pipeline: parse, analyze, check, diagnose.

use weft_sema::{Analysis, Options};
use weft_syntax::diag::{Code, Diagnostic, Severity};
use weft_syntax::SourceFile;

use weft_facts::{FnFacts, Violations};

use crate::bridge::{self, SpecError};
use crate::diagnose::{diagnose_marked, resolve_lines};
use crate::evidence;
use crate::rules::{try_check, IllFormedFacts, Report};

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
}

impl Checked {
    /// Returns true if no error was found.
    pub fn ok(&self) -> bool {
        !self.diags.iter().any(|d| d.severity == Severity::Error)
    }

    /// Returns true if the `ir` pipeline refuses the program (W0708, ADR
    /// 0016): the checker did not run on its facts, so [`Checked::reports`]
    /// is empty. A W0708 of one function (`hidden_refusals`) is not a
    /// refusal of the program: the checker ran on the program, and rejects
    /// it.
    pub fn refused(&self) -> bool {
        self.diags
            .iter()
            .any(|d| d.code == Code::W0708 && !d.message.starts_with(FN_REFUSED))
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
pub fn check_analysis(analysis: Analysis, files: &[SourceFile]) -> Checked {
    check_analysis_with(analysis, files, &try_check)
}

/// The check of one body: the production checker ([`try_check`]), or another
/// checker with the same result type, such as a mutant of the spec
/// ([`crate::spec_mutants`]).
pub type BodyCheck<'a> = &'a (dyn Fn(&FnFacts) -> Result<Report, IllFormedFacts> + Sync);

/// [`check_analysis`] with the check `check` of each body in place of the
/// production checker. The rest of the pipeline (the views, the refusals and
/// the diagnostics) does not change.
pub fn check_analysis_with(
    analysis: Analysis,
    files: &[SourceFile],
    check: BodyCheck<'_>,
) -> Checked {
    let mut c = check_scope(analysis, files, check);
    weft_sema::chain::tidy(&mut c.diags, &c.analysis.chains);
    c
}

/// [`check_analysis_with`], with the diagnostics of the code that
/// `weft_sema::chain` makes for a parallel chain.
fn check_scope(
    mut analysis: Analysis,
    files: &[SourceFile],
    check: BodyCheck<'_>,
) -> Checked {
    if let Some(p) = analysis.ir_scope.as_mut().and_then(|s| s.pending.take()) {
        return check_pending(analysis, files, p, check);
    }
    if let Some(why) = analysis.ir_scope.as_ref().and_then(|s| s.fallback.clone()) {
        // The `ir` pipeline does not check the program: it refuses it
        // (W0708). The old pipeline does not decide.
        let kept = weft_sema::kept_diags(&analysis.diags);
        return refuse(&analysis, files, kept, &why, check);
    }
    check_bodies(analysis.ir_view(), files, check)
}

/// The check of a program that the `ir` pipeline refuses: the facts of the
/// `ir` pipeline do not model a construct of the program, so they can miss
/// an error ([`weft_sema::factgen::Scope::fallback`] gives the reason `why`).
///
/// The result has the diagnostics `kept` (those of `typeck` and of the fact
/// generator) and the error W0708 with the reason. The checker does not run
/// on facts that are not full (no report), and the old pipeline does not
/// decide.
fn refuse(
    analysis: &Analysis,
    files: &[SourceFile],
    kept: Vec<Diagnostic>,
    why: &str,
    check: BodyCheck<'_>,
) -> Checked {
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
    let mut c = check_bodies(view, files, check);
    c.analysis = analysis.clone();
    c
}

/// The start of the message of a W0708 of one function (`hidden_refusals`).
pub const FN_REFUSED: &str = "the checker does not support a construct of this function";

/// The span of the declaration of body `i` of `a`, with its unit: the item
/// of a function or the block of a test. `None` if the declaration is not
/// found.
pub(crate) fn decl_span(a: &Analysis, i: usize) -> Option<(usize, weft_syntax::ast::Span)> {
    let decl = a.decls.get(i)?;
    let prog = &a.program;
    let span = if let Some(f) = decl.func {
        prog.fns.get(f.0)?.span
    } else {
        // The tests come after the functions, in the order of
        // `Program::tests`.
        let fns = a.decls.iter().filter(|d| d.func.is_some()).count();
        prog.tests.get(i.checked_sub(fns)?)?.span
    };
    Some((decl.unit, span))
}

/// The facts that a check of a program with a construct that the facts do
/// not model reads ([`check_pending`]): the `ir` facts, or the facts of the
/// copies of stage R0k-c1 for some functions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Read {
    /// The `ir` facts of each function (`Splits::first`).
    First,
    /// The facts of the copies of stage R0k-c1 (`Splits::kont`), or the
    /// facts of [`merged`]: the copy facts of each function that has full
    /// facts there.
    Kont,
}

/// Adds a W0708 to each function of a rejected program whose facts are not
/// full, if the function has no error of its own.
///
/// A program with a construct that the facts do not model (stage R0g) is
/// refused (W0708) only if the check of its facts finds no error. If the
/// check finds an error in another function, the program is rejected, and
/// the refusal does not show. Then a function with no full facts would
/// look clean, but the checker does not accept it alone either. The
/// components with no full facts ([`weft_sema::factgen::components_splits`])
/// show which functions: a function whose body has a construct with no full
/// facts, and a function that reaches one through a call. Each gets an
/// error W0708 at its declaration, with the reason. The program stays
/// rejected, and no other diagnostic changes. A program with no split (a
/// note of the whole program) gets no such error.
///
/// `read` tells which facts the check `ir` read. The split must be the split
/// of these facts: a function can have full facts with the copies of stage
/// R0k-c1 and no full facts without them.
fn hidden_refusals(analysis: &Analysis, ir: &mut Checked, read: Read) {
    if ir.ok() {
        return;
    }
    let splits = weft_sema::factgen::components_splits(analysis);
    refusals_of(analysis, ir, splits.as_ref(), read);
}

/// [`hidden_refusals`] with the splits `splits` of the program.
fn refusals_of(
    analysis: &Analysis,
    ir: &mut Checked,
    splits: Option<&weft_sema::factgen::Splits>,
    read: Read,
) {
    if ir.ok() {
        return;
    }
    let Some(splits) = splits else {
        return;
    };
    let split = match (read, &splits.kont) {
        (Read::Kont, Some(kont)) => kont,
        _ => &splits.first,
    };
    let mut add = Vec::new();
    for (&i, why) in &split.outside {
        let Some((unit, span)) = decl_span(analysis, i) else {
            continue;
        };
        let own = ir.diags.iter().any(|d| {
            d.severity == Severity::Error
                && d.unit == unit
                && span.lo <= d.span.lo
                && d.span.lo < span.hi
        });
        if own {
            continue;
        }
        let mut d = Diagnostic::error(Code::W0708, format!("{FN_REFUSED}: {why}"), span);
        d.unit = unit;
        add.push(d);
    }
    if add.is_empty() {
        return;
    }
    ir.diags.extend(add);
    ir.diags
        .sort_by(|a, b| (a.unit, a.span.lo, &a.code).cmp(&(b.unit, b.span.lo, &b.code)));
}

/// Checks a program with a construct that the facts of the `ir` pipeline
/// do not model (stage R0g, `weft_sema::factgen::Scope::pending`).
///
/// `analysis` has no facts of its own: [`Analysis::ir_facts`] has those of
/// the `ir` pipeline. If the check of the
/// `ir` facts finds an error, the `ir` pipeline rejects the program and
/// gives the result (alone, or as [`Checked::ir`] next to the check of the
/// old facts). Else, if the program has the facts of the copies of stage
/// R0k-c1 (`weft_sema::factgen::Pending::copy`), they check it, and it is in
/// scope. A program that has full facts only by the marker forms of plan
/// stages R0z C10, NREF and RCODE-P3 (`weft_sema::factgen::Pending::markers_only`)
/// is in scope too: its `ir` facts check it.
///
/// Else, the part view of plan stage R0z Z6 Part C
/// (`weft_sema::factgen::Pending::part`) checks the program, if it has one.
/// Else the view of the copies of the closure runs of plan stage R0z C16
/// (`weft_sema::factgen::Pending::weak`) checks it, if it has one. Else the
/// facts can miss an error, so the `ir` pipeline refuses the program (W0708,
/// ADR 0016): the scope gets the reason of the fallback, and the old
/// pipeline does not decide.
///
/// The verdict of the `ir` facts and of each view is final. Plan stage
/// R0zrm (the removal of the old pipeline) removed the guards that asked the
/// old pipeline to agree first: R-SELF-AGREE for the marker forms, R-WERR
/// for the views, and the safety net of the rules of Z1.
///
/// The rules of plan stage R0z (Z1) keep two rules here:
///
/// 1. They change the verdict only of a program that is refused (W0708)
///    without them. The checks of the `ir` facts and of the copies use the
///    diagnostics of the facts only ([`weft_sema::factgen::IrFacts::diags`]),
///    so a program that is in scope without Z1 gets the verdict that it gets
///    without Z1. A program that these checks reject also gets the errors of
///    Z1: an error of one function does not hide an error of Z1 in another
///    function.
///    A program of rule G (`Pending::rule_g`) is refused (W0708)
///    without Z1: each error of its `ir` view is an error of Z1.
/// 2. An error of Z1 is an error of its own list
///    ([`weft_sema::factgen::IrFacts::z1`]), never a diagnostic of the check
///    with the same code, span and text.
fn check_pending(
    mut analysis: Analysis,
    files: &[SourceFile],
    mut p: weft_sema::factgen::Pending,
    check: BodyCheck<'_>,
) -> Checked {
    let z1_on = weft_sema::analysis::clause::z1_on();
    let weak = p.weak.take();
    let part = p.part.take();
    let mut kept = weft_sema::kept_diags(&analysis.diags);
    let in_scope = |mut ir: Checked| {
        if let Some(s) = ir.analysis.ir_scope.as_mut() {
            s.fallback = None;
        }
        ir
    };
    if let Some(facts) = analysis.ir_facts.take() {
        let z1 = if z1_on { facts.z1 } else { Vec::new() };
        kept.clone_from(&facts.diags);
        let mut view = analysis.clone();
        view.bodies = facts.bodies;
        view.diags = facts.diags;
        view.sigs = facts.sigs;
        if p.rule_g {
            // Without Z1 the program is refused (W0708).
            let mut ir = check_bodies(view, files, check);
            add_z1(&mut ir, z1);
            if !ir.ok() && z1_on {
                hidden_refusals(&analysis, &mut ir, Read::First);
                return in_scope(ir);
            }
        } else {
            let mut ir = check_bodies(view, files, check);
            // The facts of the copies of stage R0k-c1 (`Pending::copy_part`)
            // make more facts full. If the facts without the copies find an
            // error, the copy facts give the result when they find each of
            // these errors (a rejection is always sound). The check and the
            // proof certificates then read the same facts. Else the result is
            // as before: so no verdict changes, and no diagnostic goes away
            // or moves.
            if let Some(part) = (!ir.ok()).then(|| p.copy_part.take()).flatten() {
                let mut pv = analysis.clone();
                pv.bodies = part.bodies;
                pv.diags = part.diags;
                pv.sigs = part.sigs;
                let mut c = check_bodies(pv, files, check);
                if !c.ok() && covers_errors(&c, &ir) {
                    add_z1(&mut c, z1);
                    hidden_refusals(&analysis, &mut c, Read::Kont);
                    return c;
                }
                // The copy facts do not find each error. A function whose
                // `ir` facts are not full, but whose copy facts are full,
                // gets the check of its copy facts ([`merged`]).
                let splits = weft_sema::factgen::components_splits(&analysis);
                if let Some(mut m) = splits
                    .as_ref()
                    .and_then(|sp| merged(&analysis, &ir, &c, sp))
                {
                    add_z1(&mut m, z1);
                    refusals_of(&analysis, &mut m, splits.as_ref(), Read::Kont);
                    return m;
                }
                add_z1(&mut ir, z1);
                refusals_of(&analysis, &mut ir, splits.as_ref(), Read::First);
                return ir;
            }
            // The program is rejected. An error of Z1 in another function
            // stays an error of that function: an error of one function
            // must not hide it (`tests/programs/269_z1_beside_error.wf`).
            if !ir.ok() {
                add_z1(&mut ir, z1);
                hidden_refusals(&analysis, &mut ir, Read::First);
                return ir;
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
                let ir = check_bodies(view, files, check);
                return ir;
            }
            // Without Z1 the program is refused (W0708) here. With Z1 the
            // program is rejected. The facts of the copies of stage R0k-c1
            // (`Pending::copy_part`) give the result when they find each
            // error of the facts without the copies (a rejection is always
            // sound): so the check and the proof certificates read the same
            // facts of each function that has full facts with the copies.
            if z1.iter().any(|d| d.severity == Severity::Error) {
                let mut read = Read::First;
                if let Some(part) = p.copy_part.take() {
                    let mut pv = analysis.clone();
                    pv.bodies = part.bodies;
                    pv.diags = part.diags;
                    pv.sigs = part.sigs;
                    let c = check_bodies(pv, files, check);
                    if covers_errors(&c, &ir) {
                        ir = c;
                        read = Read::Kont;
                    }
                }
                add_z1(&mut ir, z1);
                hidden_refusals(&analysis, &mut ir, read);
                return in_scope(ir);
            }
            // The marker forms of plan stages R0z C10, NREF and RCODE-P3: the
            // facts are full and find no error.
            if p.markers_only {
                return in_scope(ir);
            }
        }
    }
    // The program is refused (W0708) here. The part view (plan stage
    // R0z Z6 Part C) checks it in place of the refusal. A program with
    // the part view has no view of the closure runs. Else the view of the
    // copies of the closure runs (plan stage R0z C16) checks it.
    if let Some(w) = part.or(weak) {
        let mut view = analysis.clone();
        view.bodies = w.bodies;
        view.diags = w.diags;
        view.sigs = w.sigs;
        let ir = check_bodies(view, files, check);
        return in_scope(ir);
    }
    // The facts are not full, so the `ir` pipeline refuses the program
    // (W0708). The old pipeline does not decide.
    if let Some(s) = analysis.ir_scope.as_mut() {
        s.fallback = Some(p.reason.clone());
    }
    refuse(&analysis, files, kept, &p.reason, check)
}

/// True if each error of `b` is an error of `a`, with the same code, unit
/// and span.
fn covers_errors(a: &Checked, b: &Checked) -> bool {
    let key = |d: &Diagnostic| (d.code, d.unit, d.span.lo, d.span.hi);
    let have: std::collections::BTreeSet<_> = a
        .diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .map(key)
        .collect();
    b.diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .all(|d| have.contains(&key(d)))
}

/// The check `base` of a rejected program on its `ir` facts, with the check
/// `copy` on the facts of the copies of stage R0k-c1 for each function whose
/// `ir` facts are not full but whose copy facts are full (`splits`).
///
/// The check of such a function on its `ir` facts can miss an error: the
/// facts do not model the `resume` of a captured continuation. Its copy
/// facts are full, so their check decides, as for a program that the copies
/// make full ([`weft_sema::factgen::Pending::copy`]). Each other function
/// keeps the check of its `ir` facts: its diagnostics, its facts and its
/// report.
///
/// `None` if no function changes its facts, if a function has no
/// declaration, if the checks do not have a body for each function, or if
/// the result finds no error. A rejected program stays rejected.
fn merged(
    analysis: &Analysis,
    base: &Checked,
    copy: &Checked,
    splits: &weft_sema::factgen::Splits,
) -> Option<Checked> {
    let kont = splits.kont.as_ref()?;
    let n = base.analysis.bodies.len();
    if base.reports.len() != n || copy.reports.len() != n || copy.analysis.bodies.len() != n {
        return None;
    }
    let swap: Vec<usize> = splits
        .first
        .outside
        .keys()
        .copied()
        .filter(|i| !kont.outside.contains_key(i))
        .collect();
    if swap.is_empty() {
        return None;
    }
    let spans: Vec<(usize, weft_syntax::ast::Span)> = swap
        .iter()
        .map(|&i| decl_span(analysis, i))
        .collect::<Option<_>>()?;
    let inside = |d: &Diagnostic| {
        spans
            .iter()
            .any(|&(u, sp)| d.unit == u && sp.lo <= d.span.lo && d.span.lo < sp.hi)
    };
    let mut out = base.clone();
    out.diags.retain(|d| !inside(d));
    out.diags
        .extend(copy.diags.iter().filter(|d| inside(d)).cloned());
    for &i in &swap {
        let (Some(b), Some(r)) = (copy.analysis.bodies.get(i), copy.reports.get(i)) else {
            return None;
        };
        if let Some(slot) = out.analysis.bodies.get_mut(i) {
            *slot = b.clone();
        }
        if let Some(slot) = out.reports.get_mut(i) {
            *slot = r.clone();
        }
    }
    // Each violation of the reports keeps an error diagnostic.
    let units: Vec<usize> = out.analysis.bodies.iter().map(|b| b.unit).collect();
    cover(&mut out.diags, &out.reports, &units);
    out.diags
        .sort_by(|a, b| (a.unit, a.span.lo, &a.code).cmp(&(b.unit, b.span.lo, &b.code)));
    dedup_diags(&mut out.diags);
    (!out.ok()).then_some(out)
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

/// Runs the check `check` (the production checker) on every body of
/// `analysis`, with no `ir` side.
fn check_bodies(analysis: Analysis, files: &[SourceFile], check: BodyCheck<'_>) -> Checked {
    let mut diags = analysis.diags.clone();
    let mut reports = Vec::new();
    for (i, b) in analysis.bodies.iter().enumerate() {
        let r = match check(&b.facts) {
            Ok(r) => r,
            Err(e) => {
                // The checker cannot run on these facts, so it cannot accept
                // the program: W0708 with the reason. The empty report keeps
                // the index of each body.
                let mut d = Diagnostic::error(
                    Code::W0708,
                    format!("the checker does not support a construct of this program: {e}"),
                    weft_syntax::ast::Span { lo: 0, hi: 0 },
                );
                d.unit = b.unit;
                diags.push(d);
                reports.push(Report::default());
                continue;
            }
        };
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
    let units: Vec<usize> = analysis.bodies.iter().map(|b| b.unit).collect();
    cover(&mut diags, &reports, &units);
    Checked {
        analysis,
        reports,
        diags,
    }
}

/// Makes sure that each violation of the checker has an error diagnostic.
///
/// The diagnostics come from the violations and from the evidence of the
/// reports (`diagnose`). An error diagnostic holds the key of each
/// violation that it reports (`Diagnostic::facts`). The verified
/// `weft_verified::verdict::uncovered` gives exactly the violations whose
/// key no error diagnostic holds (`spec_uncovered`). Each of them gets an
/// error of its own here, with the code of its relation. So a body with a
/// violation is never accepted. `units[i]` is the unit of body `i`.
pub(crate) fn cover(diags: &mut Vec<Diagnostic>, reports: &[Report], units: &[usize]) {
    let mut want: Vec<(usize, &'static str, String)> = Vec::new();
    for (i, r) in reports.iter().enumerate() {
        for (rel, key) in bridge::violation_keys(&r.violations) {
            want.push((i, rel, bridge::body_key(i, &key)));
        }
    }
    if want.is_empty() {
        return;
    }
    let have: Vec<Vec<u8>> = diags
        .iter()
        .filter(|d| d.severity == Severity::Error)
        .flat_map(|d| d.facts.iter().map(|k| k.as_bytes().to_vec()))
        .collect();
    let keys: Vec<Vec<u8>> = want.iter().map(|(_, _, k)| k.as_bytes().to_vec()).collect();
    let missed = weft_verified::verdict::uncovered(&keys, &have);
    if missed.is_empty() {
        return;
    }
    for j in missed {
        let Some((i, rel, key)) = want.get(j) else {
            continue;
        };
        let mut d = Diagnostic::error(
            relation_code(rel),
            format!("the checker found the violation `{key}`, but no diagnostic reports it"),
            weft_syntax::ast::Span { lo: 0, hi: 0 },
        )
        .with_facts([key.clone()]);
        d.unit = units.get(*i).copied().unwrap_or(weft_sema::ROOT_UNIT);
        diags.push(d);
    }
    diags.sort_by(|a, b| (a.unit, a.span.lo, &a.code).cmp(&(b.unit, b.span.lo, &b.code)));
}

/// The code of the violation relation `rel`: the first code whose rule
/// is the relation (`crate::codes::CODES`). W0708 if no code has it.
fn relation_code(rel: &str) -> Code {
    crate::codes::CODES
        .iter()
        .find(|c| c.rule.split(", ").any(|r| r.split('(').next() == Some(rel)))
        .map_or(Code::W0708, |c| c.code)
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
                chains: Vec::new(),
                bodies: Vec::new(),
                decls: Vec::new(),
                diags: Vec::new(),
                work: weft_sema::Work::default(),
                thir: Vec::new(),
                thir_tys: weft_sema::thir::TyTable::new(),
                thir_decl_error: None,
                ir_scope: None,
                ir_facts: None,
            },
            reports: Vec::new(),
            diags: vec![d],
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
    fn each_violation_relation_has_a_code() {
        for rel in bridge::VIOLATION_RELATIONS {
            assert_ne!(relation_code(rel), Code::W0708, "{rel}");
        }
        assert_eq!(relation_code("error"), Code::W0301);
        assert_eq!(relation_code("use_after_move"), Code::W0302);
    }

    #[test]
    fn a_violation_with_no_diagnostic_gets_an_error() {
        use weft_facts::{NodeId, VarId};
        let mut r = Report::default();
        r.violations.error.insert((VarId(1), NodeId(2)));
        r.violations.use_after_move.insert((VarId(3), NodeId(4)));
        let span = weft_syntax::ast::Span { lo: 1, hi: 2 };
        // The diagnostic of the W0301 error holds its key; nothing holds the
        // key of the use after move. A warning does not count.
        let mut diags = vec![
            Diagnostic::error(Code::W0301, "m", span)
                .with_facts(["body 0: error(v1, n2)".to_string()]),
            Diagnostic::warning(Code::W0302, "w", span)
                .with_facts(["body 0: use_after_move(v3, n4)".to_string()]),
        ];
        cover(&mut diags, std::slice::from_ref(&r), &[7]);
        let added: Vec<&Diagnostic> = diags
            .iter()
            .filter(|d| d.message.contains("no diagnostic reports it"))
            .collect();
        assert_eq!(added.len(), 1, "{diags:?}");
        assert_eq!(added[0].code, Code::W0302);
        assert_eq!(added[0].severity, Severity::Error);
        assert_eq!(added[0].unit, 7);
        assert_eq!(added[0].facts, ["body 0: use_after_move(v3, n4)"]);
        // With each key held, the cover adds nothing.
        let mut ok = vec![Diagnostic::error(Code::W0301, "m", span).with_facts([
            "body 0: error(v1, n2)".to_string(),
            "body 0: use_after_move(v3, n4)".to_string(),
        ])];
        cover(&mut ok, std::slice::from_ref(&r), &[7]);
        assert_eq!(ok.len(), 1);
    }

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

    /// The analysis of `src` with the hook [`empty`] and every group on.
    fn hooked(src: &str) -> Analysis {
        let units = vec![
            weft_sema::prelude_unit().expect("the prelude"),
            weft_sema::Unit {
                name: String::new(),
                file: weft_syntax::parse_file(src).expect("the source"),
                is_std: false,
            },
        ];
        let opts = Options {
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
    fn the_empty_hook_gives_no_error() {
        let files = [
            SourceFile::new("prelude.wf", weft_sema::PRELUDE_SRC),
            SourceFile::new("a.wf", ESCAPE),
        ];
        let c = check_analysis(hooked(ESCAPE), &files);
        assert!(c.diags.is_empty(), "{:?}", c.codes());
        assert_eq!(c.reports.len(), 1);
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
