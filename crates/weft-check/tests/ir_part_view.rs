//! The part view of plan stage R0z Z6 Part C in `driver::check_pending`: the
//! check takes the facts of the copies of the callees and the dispatch of a
//! field value (`weft_sema::factgen::Pending::part`). Its verdict is final:
//! plan stage R0zrm removed the guard R-WERR, which kept the fallback of
//! main where the view and the old pipeline did not agree. Plan stage R3
//! removed the old pipeline.

use std::fs;
use std::path::Path;

use weft_check::{check_source, Checked};
use weft_sema::Options;

/// The check of the probe `rel` of `tests/gate/probes/fixes`.
fn checked(rel: &str) -> Checked {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes")
        .join(rel);
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    check_source(rel, &src, Options::from_markers(&src))
}

/// The reason of the fallback of `c`, if the checker refuses it.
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
/// scope: a bad program gets an error, and a clean program gets none.
#[test]
fn the_part_view_checks_a_program() {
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
        let c = checked(rel);
        assert_eq!(fallback(&c), None, "{rel}");
        let bad = rel.ends_with("_bad.wf");
        assert_eq!(!errors(&c).is_empty(), bad, "{rel}: {:?}", errors(&c));
    }
}

/// The part view keeps the alias check of the call of a copied callee
/// (issue #166): `put3` (`mut(b)`) gets `&b` and `&b.n`, so the call is
/// W0312. Before the fix the part view lost it.
#[test]
fn the_part_view_keeps_the_alias_check_of_a_copied_callee() {
    for rel in ["r0z6c/w2_alias_put_ok.wf", "r0z6c/w2_alias_put_bad.wf"] {
        let c = checked(rel);
        assert_eq!(fallback(&c), None, "{rel}");
        let codes: Vec<String> = errors(&c).into_iter().map(|(x, _)| x).collect();
        assert_eq!(codes.first().map(String::as_str), Some("W0312"), "{rel}");
    }
}
