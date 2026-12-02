//! The decision of plan stage R0z C16 in `driver::check_pending` (the
//! refusal R-WERR): the check takes the facts of the view of the copies of
//! the closure runs only if the result of their check agrees with the
//! result of the old pipeline: no error in both, or the same errors (by code
//! and line). Else the program keeps the fallback, and the old pipeline
//! checks it, as on main.

use std::fs;
use std::path::Path;

use weft_check::driver::{WEAK_ACCEPTS, WEAK_ERROR, WEAK_OTHER};
use weft_check::{check_source, Checked};
use weft_sema::{FactGen, Options};

/// The check of the probe `rel` of `tests/gate/probes/fixes` with the `ir`
/// pipeline.
fn checked(rel: &str) -> Checked {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes")
        .join(rel);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let opts = Options {
        facts: FactGen::Ir,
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

/// The codes of the errors of `c`, in order.
fn errors(c: &Checked) -> Vec<String> {
    c.diags
        .iter()
        .filter(|d| d.severity == weft_syntax::diag::Severity::Error)
        .map(|d| format!("{:?}", d.code))
        .collect()
}

#[test]
fn the_view_checks_a_program_only_if_its_verdict_agrees_with_the_old_pipeline() {
    // The verdicts agree: the view checks the program, which is in scope.
    for (rel, want) in [
        ("r0kb1/c16_c2_nested_bad.wf", vec!["W0301"]),
        ("r0kb1/c16_c2_nested_ok.wf", vec![]),
        ("r0zc16/k01_combo_once_ok.wf", vec![]),
        ("r0zc16/k02_combo_slot_ok.wf", vec![]),
        ("r0zc16/d01_lost_w0502_ok.wf", vec![]),
        ("r0zc16/a01_maker_nested_bad.wf", vec!["W0301"]),
        // The Phase R removal closes the slot-order hole: in scope.
        ("r0zc16/k02_combo_slot_bad.wf", vec!["W0312"]),
    ] {
        let c = checked(rel);
        assert_eq!(fallback(&c), None, "{rel}");
        assert_eq!(errors(&c), want, "{rel}");
    }
    // The view finds no error, and the old pipeline rejects: a miss of the
    // `ir` facts in another body would be a lost diagnostic. The program
    // keeps the fallback and the old error.
    // (`l01`: the old error is a false W0301 there; the oracle runs it to
    // the end.)
    let rel = "r0zc16/l01_old_fp_after_resume_ok.wf";
    let c = checked(rel);
    let why = fallback(&c).unwrap_or_else(|| panic!("{rel}: in scope"));
    assert!(why.contains(WEAK_ACCEPTS), "{rel}: {why}");
    assert_eq!(errors(&c), vec!["W0301"], "{rel}");
    // The Phase R removal closes ONCE-a: the `ir` facts reject `k01` in
    // scope with the W0502 of the old pipeline.
    let rel = "r0zc16/k01_combo_once_bad.wf";
    let c = checked(rel);
    assert_eq!(fallback(&c), None, "{rel}");
    assert_eq!(errors(&c), vec!["W0502"], "{rel}");
    // The view finds an error, and the old pipeline accepts: the worst way of
    // code of a caller. The program keeps the fallback, with no error.
    for rel in [
        "r0zc16/w01_uncalled_borrow_ok.wf",
        "r0zc16/w02_uncalled_borrow_two_runs_ok.wf",
        "r0zc16/d02_fp_hides_real_ok.wf",
        "r0zc16/d05_same_code_moved_ok.wf",
    ] {
        let c = checked(rel);
        let why = fallback(&c).unwrap_or_else(|| panic!("{rel}: in scope"));
        assert!(why.contains(WEAK_ERROR), "{rel}: {why}");
        assert!(errors(&c).is_empty(), "{rel}: {:?}", errors(&c));
    }
    // Both reject, but the view has other errors (by code and line): a true
    // error of the old pipeline would go, or a false positive of the view
    // would be the only error. The program keeps the fallback and the old
    // errors (review round 2 of the stage).
    // The Phase R removal closes ONCE-a: `d01` is in scope with both errors.
    let c = checked("r0zc16/d01_lost_w0502_bad.wf");
    assert_eq!(fallback(&c), None, "d01");
    assert_eq!(errors(&c), vec!["W0301", "W0502"], "d01");
    for (rel, want) in [
        ("r0zc16/d02_fp_hides_real_bad.wf", vec!["W0502"]),
        ("r0zc16/d05_same_code_moved_bad.wf", vec!["W0405"]),
        ("r0zc16/a17_scope_task_bad.wf", vec!["W0405"]),
    ] {
        let c = checked(rel);
        let why = fallback(&c).unwrap_or_else(|| panic!("{rel}: in scope"));
        assert!(why.contains(WEAK_OTHER), "{rel}: {why}");
        let mut got = errors(&c);
        got.sort();
        assert_eq!(got, want, "{rel}");
    }
}
