//! The view of the copies of the closure runs of plan stage R0z C16 in
//! `driver::check_pending`: its verdict is final. Plan stage R0zrm removed
//! the refusal R-WERR, which kept the fallback of main where the view and
//! the old pipeline did not agree.

use std::fs;
use std::path::Path;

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

/// The codes of the errors of `c`, sorted.
fn errors(c: &Checked) -> Vec<String> {
    let mut out: Vec<String> = c
        .diags
        .iter()
        .filter(|d| d.severity == weft_syntax::diag::Severity::Error)
        .map(|d| format!("{:?}", d.code))
        .collect();
    out.sort();
    out
}

#[test]
fn the_view_checks_a_program_with_its_own_verdict() {
    for (rel, want) in [
        ("r0kb1/c16_c2_nested_bad.wf", vec!["W0301"]),
        ("r0kb1/c16_c2_nested_ok.wf", vec![]),
        ("r0zc16/k01_combo_once_ok.wf", vec![]),
        ("r0zc16/k02_combo_slot_ok.wf", vec![]),
        ("r0zc16/d01_lost_w0502_ok.wf", vec![]),
        ("r0zc16/a01_maker_nested_bad.wf", vec!["W0301"]),
        ("r0zc16/k02_combo_slot_bad.wf", vec!["W0312"]),
        ("r0zc16/k01_combo_once_bad.wf", vec!["W0502"]),
        ("r0zc16/d01_lost_w0502_bad.wf", vec!["W0301", "W0502"]),
        ("r0zc16/d02_fp_hides_real_bad.wf", vec!["W0405", "W0502"]),
        ("r0zc16/a17_scope_task_bad.wf", vec!["W0405"]),
        // The old error is a false W0301; the oracle runs `l01` to the end.
        ("r0zc16/l01_old_fp_after_resume_ok.wf", vec![]),
        // `give` gives a closure that reads its local `w` to `run`. A clause
        // of a caller can run the closure as a task after `give` frees `w`
        // (ADR 0006; `r0zc16/w03_spawn_handler_bad` is such a caller, and
        // the run faults), so the view gives W0405 at `give`. The old
        // pipeline accepts these programs (ledger `new-fp`, `stricter`).
        ("r0zc16/w01_uncalled_borrow_ok.wf", vec!["W0405"]),
        ("r0zc16/w02_uncalled_borrow_two_runs_ok.wf", vec!["W0405"]),
        ("r0zc16/d02_fp_hides_real_ok.wf", vec!["W0405"]),
        ("r0zc16/d05_same_code_moved_ok.wf", vec!["W0405"]),
        // The race through an `Rc` handle (RC-RACE) and the W0405 of `give`.
        ("r0zc16/d05_same_code_moved_bad.wf", vec!["W0405", "W0405"]),
    ] {
        let c = checked(rel);
        assert_eq!(fallback(&c), None, "{rel}");
        assert_eq!(errors(&c), want, "{rel}");
    }
}
