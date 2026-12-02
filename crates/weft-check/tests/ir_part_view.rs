//! The part view of plan stage R0z Z6 Part C in `driver::check_pending`: the
//! check takes the facts of the copies of the callees and the dispatch of a
//! field value (`weft_sema::factgen::Pending::part`) with the guard of the
//! view of the closure runs of plan stage R0z C16 (R-WERR,
//! `driver::weak_view`). The view checks the program only if its verdict
//! agrees with the verdict of the old pipeline. Else the program keeps the
//! fallback, and the old pipeline checks it, as on main.

use std::fs;
use std::path::Path;

use weft_check::driver::{part_refusal, WEAK_ACCEPTS};
use weft_check::{check_source, Checked};
use weft_sema::{FactGen, Options};

/// The check of the probe `rel` of `tests/gate/probes/fixes` with the
/// pipeline `facts`.
fn checked(rel: &str, facts: FactGen) -> Checked {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes")
        .join(rel);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let opts = Options {
        facts,
        ..Options::from_markers(&src)
    };
    check_source(rel, &src, opts)
}

/// The reason of the fallback of `c`, if the old pipeline checks it.
fn fallback(c: &Checked) -> Option<String> {
    c.analysis
        .ir_scope
        .as_ref()
        .and_then(|s| s.fallback.clone())
}

/// The codes and the places (first byte) of the errors of `c`, in order.
fn errors(c: &Checked) -> Vec<(String, u32)> {
    c.diags
        .iter()
        .filter(|d| d.severity == weft_syntax::diag::Severity::Error)
        .map(|d| (format!("{:?}", d.code), d.span.lo))
        .collect()
}

/// The rows of the census and the probes that the part view brings into
/// scope: the check of the view gives the errors of the old pipeline.
#[test]
fn the_part_view_checks_a_program_with_the_verdict_of_the_old_pipeline() {
    for rel in [
        "r0kb2/a03_put_fns_bad.wf",
        "r0kb2/a03_put_fns_ok.wf",
        "r0z6c/c01_cond_put_bad.wf",
        "r0z6c/c01_cond_put_ok.wf",
        "r0z6c/c02_two_puts_bad.wf",
        "r0z6c/c07_inline_ref_bad.wf",
        "r0z6c/c07_inline_ref_ok.wf",
        "r0z6c/c10_plain_arm_runs_bad.wf",
        "r0z6c/c10_plain_arm_runs_ok.wf",
    ] {
        let c = checked(rel, FactGen::Ir);
        assert_eq!(fallback(&c), None, "{rel}");
        let old = checked(rel, FactGen::Old);
        assert_eq!(errors(&c), errors(&old), "{rel}");
    }
}

/// The part view finds no error, and the old pipeline rejects (W0312 at the
/// call of `put3`, a third argument that points into `b`): the program keeps
/// the fallback, so the checker refuses it (W0708, ADR 0016).
#[test]
fn the_part_view_keeps_an_error_of_the_old_pipeline() {
    let rel = "r0z6c/w2_alias_put_ok.wf";
    let c = checked(rel, FactGen::Ir);
    let why = fallback(&c).unwrap_or_else(|| panic!("{rel}: in scope"));
    assert!(why.contains(&part_refusal(WEAK_ACCEPTS)), "{rel}: {why}");
    let codes: Vec<String> = errors(&c).into_iter().map(|(x, _)| x).collect();
    assert_eq!(codes, vec!["W0708".to_string()], "{rel}");
}

/// The text of the refusal names the part view, not the view of the closure
/// runs.
#[test]
fn the_refusal_of_the_part_view_names_the_part_view() {
    let t = part_refusal(WEAK_ACCEPTS);
    assert!(t.starts_with(weft_sema::factgen::PART_VIEW), "{t}");
    assert!(!t.contains(weft_sema::factgen::WEAK_RUNS), "{t}");
}
