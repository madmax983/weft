//! The decision of plan stage R0z C10 in `driver::check_pending` (the
//! refusal R-SELF-AGREE): a program that has full facts only by the self
//! form is in scope only if the result of the check of the `ir` facts agrees
//! with the old pipeline when the `ir` facts find no error. Else the program
//! keeps the fallback of main, and the old pipeline checks it.

use std::fs;
use std::path::Path;

use weft_check::driver::SELF_ACCEPTS;
use weft_check::{check_source, Checked};
use weft_sema::{FactGen, Options};

/// The check of the probe `name` of `tests/gate/probes/fixes/r0zc10` with
/// the `ir` pipeline.
fn checked(name: &str) -> Checked {
    checked_in("r0zc10", name)
}

/// The check of the probe `name` of `tests/gate/probes/fixes/<dir>` with
/// the `ir` pipeline.
fn checked_in(dir: &str, name: &str) -> Checked {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes")
        .join(dir)
        .join(format!("{name}.wf"));
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let opts = Options {
        facts: FactGen::Ir,
        ..Options::from_markers(&src)
    };
    check_source(name, &src, opts)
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
fn the_self_form_checks_a_program_only_if_the_old_pipeline_agrees() {
    // No error in both: the program is in scope.
    for name in ["s01_counter_ok", "s10_runs_g_ok", "s19_local_kept_ok"] {
        let c = checked(name);
        assert_eq!(fallback(&c), None, "{name}");
        assert!(errors(&c).is_empty(), "{name}: {:?}", errors(&c));
    }
    // The self form next to an in-scope hole of main (review round 1 of the
    // stage): the `ir` facts find no error, and the old pipeline rejects. The
    // program keeps the fallback of main and the old errors.
    for (name, want) in [
        ("h02_self_plus_f04d_bad", vec!["W0312", "W0405"]),
        ("h03_self_plus_f14_bad", vec!["W0312"]),
        ("h04_self_plus_f03_bad", vec!["W0204", "W0301"]),
    ] {
        let c = checked(name);
        let why = fallback(&c).unwrap_or_else(|| panic!("{name}: in scope"));
        assert!(why.contains(SELF_ACCEPTS), "{name}: {why}");
        assert!(why.contains("with no nested slot"), "{name}: {why}");
        assert_eq!(errors(&c), want, "{name}");
    }
    // Stage ALIASRUN closes the hole f02c: `par` keeps `r` across the task
    // that runs the pusher of `main`. The `ir` facts find the error, so the
    // program is in scope and has the W0312 of the `ir` pipeline.
    let name = "h01_self_plus_f02c_bad";
    let c = checked(name);
    assert_eq!(fallback(&c), None, "{name}");
    assert_eq!(errors(&c), vec!["W0312"], "{name}");
}

/// The same guard for the marker of plan stage R0z NREF (R-NKAGREE, review
/// round 2 of the stage): the nested slot of a known value in a body with a
/// local that is not plain, next to an in-scope hole of main.
#[test]
fn the_nested_slot_of_a_known_value_checks_a_program_only_if_the_old_pipeline_agrees() {
    for name in ["a01_ref_across_ok", "a02_g_ref_scope_ok"] {
        let c = checked_in("r0znref", name);
        assert_eq!(fallback(&c), None, "{name}");
        assert!(errors(&c).is_empty(), "{name}: {:?}", errors(&c));
    }
    for (name, want) in [
        ("h02_nref_plus_f04d_bad", vec!["W0312", "W0405"]),
        ("h03_nref_plus_f14_bad", vec!["W0312"]),
        ("h04_nref_plus_f03_bad", vec!["W0204", "W0301"]),
    ] {
        let c = checked_in("r0znref", name);
        let why = fallback(&c).unwrap_or_else(|| panic!("{name}: in scope"));
        assert!(why.contains(SELF_ACCEPTS), "{name}: {why}");
        assert_eq!(errors(&c), want, "{name}");
    }
    // Stage ALIASRUN closes the hole f02c: `par` keeps `r` across the task
    // that runs the pusher of `main`. The `ir` facts find the error, so the
    // program is in scope and has the W0312 of the `ir` pipeline.
    let name = "h01_nref_plus_f02c_bad";
    let c = checked_in("r0znref", name);
    assert_eq!(fallback(&c), None, "{name}");
    assert_eq!(errors(&c), vec!["W0312"], "{name}");
    // The twin of row 28 of tier 2: the old pipeline gave a false W0405
    // there (the join through a tuple, O3-9), so the guard kept the
    // fallback. Plan stage R0z AGGT fixes the old pipeline (a task handle in
    // a tuple, a struct or a variant), so both pipelines accept the program,
    // and it is in scope with no error.
    let c = checked_in("r0znref", "a10_tuple_join_and_slot_ok");
    assert_eq!(fallback(&c), None, "a10");
    assert!(errors(&c).is_empty(), "a10: {:?}", errors(&c));
    // The twin of row 29 (plan stage R0z R29): the old pipeline gave a false
    // W0312 (a closure that a struct holds, run through a closure argument).
    let c = checked_in("r0znref", "n16_struct_fn_call_h_ok");
    assert_eq!(fallback(&c), None, "n16");
    assert!(errors(&c).is_empty(), "n16: {:?}", errors(&c));
}

/// The same guard for the marker of plan stage R0z RCODE-P3
/// (`weft_sema::analysis::clause::CODE_FRAME`, review of the stage): a task
/// that runs code of a caller again in a clear frame, next to an in-scope
/// hole of main in another body.
#[test]
fn the_code_frame_checks_a_program_only_if_the_old_pipeline_agrees() {
    // Rows 93 and 94 of the census and a clean probe: in scope.
    for (dir, name) in [
        ("r0f", "c09_cc_during_ok"),
        ("r0j", "j01_again_ok"),
        ("r0zrcode3", "k02_code_twice_ok"),
    ] {
        let c = checked_in(dir, name);
        assert_eq!(fallback(&c), None, "{name}");
        assert!(errors(&c).is_empty(), "{name}: {:?}", errors(&c));
    }
    // A clear frame next to the old ir holes `old1` (slot order) and `old2`
    // (issue #78, item 2): the `ir` facts find no error, the old pipeline
    // rejects, and each program faults. The program keeps the fallback of
    // main and the old errors.
    for (name, want) in [
        (
            "review_redteam_u01_piggy_old1",
            vec!["W0312", "W0403", "W0405"],
        ),
        (
            "review_redteam_u02_piggy_old2",
            vec!["W0312", "W0403", "W0405", "W0405"],
        ),
    ] {
        let c = checked_in("r0zrcode3", name);
        let why = fallback(&c).unwrap_or_else(|| panic!("{name}: in scope"));
        assert!(why.contains(SELF_ACCEPTS), "{name}: {why}");
        assert!(why.contains("more than once"), "{name}: {why}");
        assert_eq!(errors(&c), want, "{name}");
    }
}
