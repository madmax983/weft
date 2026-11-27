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
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0zc10")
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
        ("h01_self_plus_f02c_bad", vec!["W0312"]),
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
}
