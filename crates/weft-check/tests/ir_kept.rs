//! Plan stage R0z Q01: rule D, form 3 (a closure that a clause keeps across
//! its `resume`, W0313).
//!
//! The rule gives W0313 only for a run outside a handler that main notes as
//! a construct with no full facts (a pending escape of stage R0g), so it
//! changes no program that main accepts in scope. A program that main
//! rejects in scope through the pending rule (an error of the check of the
//! facts) keeps its verdict and its codes, and can get the W0313 in
//! addition, as the old pipeline gives it. The programs of the stage that
//! leave the fallback are rejected in scope.

use std::fs;
use std::path::Path;

use weft_check::check_analysis;
use weft_sema::{analyze_source, FactGen, Options};

/// The text of file `rel` of the repository.
fn read(rel: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// The codes of the errors of `src` with the `ir` pipeline, in their order,
/// and the fallback.
fn result(src: &str) -> (Vec<String>, Option<String>) {
    let opts = Options {
        facts: FactGen::Ir,
        ..Options::from_markers(src)
    };
    let a = analyze_source(src, opts).unwrap_or_else(|d| panic!("parse: {}", d.message));
    let c = check_analysis(a, &[]);
    let fallback = c
        .analysis
        .ir_scope
        .as_ref()
        .and_then(|s| s.fallback.clone());
    let codes = c
        .diags
        .iter()
        .filter(|d| d.severity == weft_syntax::diag::Severity::Error)
        .map(|d| format!("{:?}", d.code))
        .collect();
    (codes, fallback)
}

/// The probes of the stage.
const PROBES: &str = "tests/gate/probes/fixes/r0zq01";

/// Each program, the codes of main and the codes of the stage. Each program
/// is in scope with the stage.
const IN_SCOPE: &[(&str, &[&str], &[&str])] = &[
    // Row 25 of tier 1 of the census, and the open-old row of plan stage
    // R0z Z8: main keeps them in the fallback.
    (
        "tests/gate/probes/fixes/r0kb2/q01_85_after_resume_bad.wf",
        &[],
        &["W0313"],
    ),
    (
        "tests/gate/probes/fixes/r0z8/a12_outer_keep_bad.wf",
        &[],
        &["W0313"],
    ),
    // The bad forms (main: the fallback).
    ("PROBES/q01_direct_bad.wf", &[], &["W0313"]),
    ("PROBES/q02_clause_local_bad.wf", &[], &["W0313"]),
    ("PROBES/q03_loop_bad.wf", &[], &["W0313"]),
    ("PROBES/q04_two_closures_bad.wf", &[], &["W0313"]),
    ("PROBES/q05_multi_bad.wf", &[], &["W0313"]),
    ("PROBES/q06_multi_between_bad.wf", &[], &["W0313"]),
    ("PROBES/q07_field_bad.wf", &[], &["W0313"]),
    ("PROBES/q08_own_clause_bad.wf", &[], &["W0313"]),
    ("PROBES/q10_outer_keep_bad.wf", &[], &["W0313"]),
    ("PROBES/q11_get_channel_bad.wf", &[], &["W0313"]),
    ("PROBES/q14_cond_direct_ok.wf", &[], &["W0313"]),
    ("PROBES/q19_module_effect_bad.wf", &[], &["W0313"]),
    ("PROBES/q25_generic_bad.wf", &[], &["W0313"]),
    // The bad twins of the refusal R-KEPT-END: the rest of the handled
    // body ends.
    ("PROBES/q60_abort_rest_bad.wf", &[], &["W0313"]),
    ("PROBES/q61_abort_callee_bad.wf", &[], &["W0313"]),
    ("PROBES/q62_abort_a12_bad.wf", &[], &["W0313"]),
    ("PROBES/q63_std_fail_rest_bad.wf", &[], &["W0313"]),
    ("PROBES/q29_copied_handler_bad.wf", &[], &["W0313"]),
    // Clean only by a run-time value (the old pipeline accepts them). Main
    // rejects the twins before the `resume` in scope.
    ("PROBES/q12_cond_closure_ok.wf", &[], &["W0313"]),
    ("PROBES/q13_cond_run_ok.wf", &[], &["W0313"]),
    (
        "PROBES/q12b_cond_closure_before_ok.wf",
        &["W0313"],
        &["W0313"],
    ),
    ("PROBES/q13b_cond_run_before_ok.wf", &["W0313"], &["W0313"]),
    // In scope on main through the pending rule: the codes of main stay,
    // and W0313 comes in addition.
    (
        "PROBES/q15_plus_move_bad.wf",
        &["W0302"],
        &["W0302", "W0313"],
    ),
    (
        "PROBES/q16_keep_plus_move_bad.wf",
        &["W0302"],
        &["W0302", "W0313"],
    ),
    (
        "PROBES/q18_plus_borrow_bad.wf",
        &["W0301"],
        &["W0301", "W0313"],
    ),
    // Clean, in scope on main: no change.
    ("PROBES/q01_direct_ok.wf", &[], &[]),
    ("PROBES/q33_note_outside_ok.wf", &[], &[]),
    ("PROBES/q30_never_runs_ok.wf", &[], &[]),
    ("PROBES/q31_two_params_ok.wf", &[], &[]),
    ("PROBES/q32_rewritten_ok.wf", &[], &[]),
    // The corpus program of the stage.
    (
        "tests/programs/216_kept_closures.wf",
        &[],
        &["W0313", "W0313", "W0313"],
    ),
];

#[test]
fn the_kept_closures_are_rejected_in_scope_and_the_codes_of_main_stay() {
    for (path, main, now) in IN_SCOPE {
        let path = path.replace("PROBES", PROBES);
        let (codes, fallback) = result(&read(&path));
        assert_eq!(fallback, None, "{path}: in scope");
        assert_eq!(codes, *now, "{path}");
        // The verdict of main stays where main rejects, and the codes of
        // main are a part of the codes of now.
        assert!(main.is_empty() || !now.is_empty(), "{path}");
        for c in *main {
            assert!(codes.iter().any(|x| x == c), "{path}: {c} of main");
        }
    }
}
