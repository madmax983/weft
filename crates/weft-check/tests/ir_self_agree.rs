//! The marker forms of plan stages R0z C10, NREF and RCODE-P3 in
//! `driver::check_pending`: a program that has full facts only by a marker
//! form is in scope, and the check of its `ir` facts decides. Plan stage
//! R0zrm removed the refusal R-SELF-AGREE, which kept the fallback of main
//! where the `ir` facts found no error and the old pipeline rejected.

use std::fs;
use std::path::Path;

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
fn the_self_form_checks_a_program_in_scope() {
    // No error in both: the program is in scope.
    for name in ["s01_counter_ok", "s10_runs_g_ok", "s19_local_kept_ok"] {
        let c = checked(name);
        assert_eq!(fallback(&c), None, "{name}");
        assert!(errors(&c).is_empty(), "{name}: {:?}", errors(&c));
    }
    // The self form next to an in-scope hole of main (review round 1 of the
    // stage). The Phase R removal closes the holes f02c, f04d, f14 and f03
    // in the `ir` facts: the `ir` pipeline rejects each program in scope.
    for (name, want) in [
        ("h01_self_plus_f02c_bad", vec!["W0312"]),
        ("h02_self_plus_f04d_bad", vec!["W0405"]),
        ("h03_self_plus_f14_bad", vec!["W0312"]),
        ("h04_self_plus_f03_bad", vec!["W0301"]),
    ] {
        let c = checked(name);
        assert_eq!(fallback(&c), None, "{name}");
        assert_eq!(errors(&c), want, "{name}");
    }
}

/// The marker of plan stage R0z NREF: the nested slot of a known value in a
/// body with a local that is not plain, next to an in-scope hole of main.
#[test]
fn the_nested_slot_of_a_known_value_checks_a_program_in_scope() {
    for name in ["a01_ref_across_ok", "a02_g_ref_scope_ok"] {
        let c = checked_in("r0znref", name);
        assert_eq!(fallback(&c), None, "{name}");
        assert!(errors(&c).is_empty(), "{name}: {:?}", errors(&c));
    }
    // The Phase R removal closes the holes: in scope, rejected.
    for (name, want) in [
        ("h01_nref_plus_f02c_bad", vec!["W0312"]),
        ("h02_nref_plus_f04d_bad", vec!["W0405"]),
        ("h03_nref_plus_f14_bad", vec!["W0312"]),
        ("h04_nref_plus_f03_bad", vec!["W0301"]),
    ] {
        let c = checked_in("r0znref", name);
        assert_eq!(fallback(&c), None, "{name}");
        assert_eq!(errors(&c), want, "{name}");
    }
    // The twin of row 28 of tier 2: the old pipeline gave a false W0405
    // there (the join through a tuple, O3-9). Plan stage R0z AGGT fixes the old pipeline (a task handle in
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

/// The marker of plan stage R0z RCODE-P3
/// (`weft_sema::analysis::clause::CODE_FRAME`): a task that runs code of a
/// caller again in a clear frame, next to an in-scope hole of main in another
/// body.
#[test]
fn the_code_frame_checks_a_program_in_scope() {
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
    // (issue #78, item 2), which faults. The Phase R removal closes both
    // holes in the `ir` facts: in scope, rejected.
    for (name, want) in [
        ("review_redteam_u01_piggy_old1", vec!["W0312"]),
        ("review_redteam_u02_piggy_old2", vec!["W0405"]),
    ] {
        let c = checked_in("r0zrcode3", name);
        assert_eq!(fallback(&c), None, "{name}");
        assert_eq!(errors(&c), want, "{name}");
    }
}
