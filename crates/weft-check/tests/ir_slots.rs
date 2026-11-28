//! Plan stage R0z Z3b: a heap slot whose values are all one closure
//! (`docs/ir.md` 6.1, "As built (plan stage R0z Z3b)").
//!
//! Each test checks probes of `tests/gate/probes/fixes/r0z3b/` (and the rows
//! 47 and 48 of the census, `fixes/r0kb2/a02_vec_same_id_*`) with the `ir`
//! pipeline. A run of an element of a `Vec` whose elements are all closures
//! of one origin gets a slot region, and the program is in scope. Each
//! refusal keeps the fallback. The mutation tests turn the slot filter and
//! R-SLOT-JOIN off, or make the filter drop the `Vec`.

use std::path::Path;

use weft_check::check_analysis;
use weft_sema::factgen::handlers::{set_slot_filter, SlotFilter};
use weft_sema::factgen::instantiate::set_slot_join;
use weft_sema::{analyze_source, Options};

/// The text of probe `name` of `tests/gate/probes/fixes/<dir>/`.
fn probe(dir: &str, name: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes")
        .join(dir)
        .join(name);
    std::fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// [`codes`] with the slot filter in `mode` and R-SLOT-JOIN on or off
/// (`join`). The hooks are local to a thread, so the analysis runs on the
/// current thread ([`weft_sema::on_current_stack`]).
fn codes_with(
    (mode, join): (SlotFilter, bool),
    dir: &str,
    name: &str,
) -> (Vec<String>, Option<String>) {
    weft_sema::on_current_stack(|| {
        let f = set_slot_filter(mode);
        let j = set_slot_join(join);
        let out = codes(dir, name);
        set_slot_filter(f);
        set_slot_join(j);
        out
    })
}

/// The codes of the diagnostics of probe `name` of `dir` with the `ir`
/// pipeline, and the fallback note (`None` if the program is in scope).
fn codes(dir: &str, name: &str) -> (Vec<String>, Option<String>) {
    let src = probe(dir, name);
    let opts = Options {
        facts: weft_sema::FactGen::Ir,
        ..Options::from_markers(&src)
    };
    let a = analyze_source(&src, opts).unwrap_or_else(|d| panic!("{name}: {}", d.message));
    let c = check_analysis(a, &[]);
    let fallback = c
        .analysis
        .ir_scope
        .as_ref()
        .and_then(|s| s.fallback.clone());
    let got = c.diags.iter().map(|d| format!("{:?}", d.code)).collect();
    (got, fallback)
}

/// The probes of the stage that are in scope: the clean twins (no error) and
/// the bad twins (W0301).
const IN_SCOPE: &[&str] = &[
    "s01_one_push",
    "s04_loop_run",
    "s05_copy_on",
    "s06_clause_lands",
    "s07_clause_runs_twice",
    "s08_three",
    "s09_stale_order",
    "w1_inplace",
    "w2_inplace_two_reads",
    "s10_branch",
    "q2_region_local",
    "q3_callee_in_closure",
    "g1_callee_slot",
];

/// The refusal probes: the program keeps the fallback.
const REFUSED: &[&str] = &[
    "s03_change_before_ok.wf",
    "r13_change_between_pushes_ok.wf",
    "r13_change_between_pushes_bad.wf",
    "x4_same_block_order_ok.wf",
    "x4_same_block_order_bad.wf",
    "r01_loop_push_ok.wf",
    "r01_loop_push_bad.wf",
    "r02_perform_between_ok.wf",
    "r02_perform_between_bad.wf",
    "r03_clause_keeps_ok.wf",
    "r03_clause_keeps_bad.wf",
    "r04_multi_ok.wf",
    "r04_multi_bad.wf",
    "r05_borrow_ok.wf",
    "r06_scope_names_ok.wf",
    "r07_push_after_run_ok.wf",
    "r07_push_after_run_bad.wf",
    "r08_branch_push_ok.wf",
    "r08_branch_push_bad.wf",
    "r09_two_vecs_ok.wf",
    "r09_two_vecs_bad.wf",
    "r11_result_kept_ok.wf",
    "r11_result_kept_bad.wf",
    "r12_len_loop_ok.wf",
    "m1_user_vec_ok.wf",
    "m2_lib_multi_ok.wf",
    "n3_nested_perform_ok.wf",
];

/// Rows 47 and 48: the runs of `a02` get slot regions. The bad twin is
/// W0301 in scope, the clean twin has no error. The same for each probe of
/// the stage that is in scope.
#[test]
fn a_run_of_an_element_of_a_vec_of_one_closure_is_in_scope() {
    let (got, fallback) = codes("r0kb2", "a02_vec_same_id_ok.wf");
    assert!(fallback.is_none(), "a02 ok: {fallback:?}");
    assert!(got.is_empty(), "a02 ok: {got:?}");
    let (got, fallback) = codes("r0kb2", "a02_vec_same_id_bad.wf");
    assert!(fallback.is_none(), "a02 bad: {fallback:?}");
    assert!(got.iter().any(|c| c == "W0301"), "a02 bad: {got:?}");
    for stem in IN_SCOPE {
        let (got, fallback) = codes("r0z3b", &format!("{stem}_ok.wf"));
        assert!(fallback.is_none(), "{stem} ok: {fallback:?}");
        assert!(got.is_empty(), "{stem} ok: {got:?}");
        let (got, fallback) = codes("r0z3b", &format!("{stem}_bad.wf"));
        assert!(fallback.is_none(), "{stem} bad: {fallback:?}");
        assert!(got.iter().any(|c| c == "W0301"), "{stem} bad: {got:?}");
    }
}

/// Each refusal (R-SLOT-FORM, R-SLOT-LOOP, R-SLOT-ORDER, R-SLOT-FRESH,
/// R-SLOT-MULTI, R-SLOT-JOIN, the identity of the prelude `Vec`) keeps the
/// fallback, as main.
#[test]
fn a_refused_slot_keeps_the_fallback() {
    for name in REFUSED {
        let (_, fallback) = codes("r0z3b", name);
        assert!(fallback.is_some(), "{name}: in scope");
    }
}

/// The cause of the false W0301 of row 48 (a mutation): with the slot filter
/// off, the facts of the clause of `Run` join its parameter over the two run
/// nodes, and the clean twins get a W0301 of a local of the other region.
/// With the filter on they have no error.
#[test]
fn with_no_slot_filter_the_clean_twins_get_the_false_w0301_of_the_join() {
    let off = (SlotFilter::Off, true);
    let a02 = codes_with(off, "r0kb2", "a02_vec_same_id_ok.wf");
    let q2 = codes_with(off, "r0z3b", "q2_region_local_ok.wf");
    let q3 = codes_with(off, "r0z3b", "q3_callee_in_closure_ok.wf");
    for (name, (got, fallback)) in [("a02", a02), ("q2", q2), ("q3", q3)] {
        assert!(fallback.is_none(), "{name}: {fallback:?}");
        assert!(got.iter().any(|c| c == "W0301"), "{name}: {got:?}");
    }
}

/// The slot filter removes no error of a bad twin: with the filter on and
/// with the filter off, each bad twin in scope is rejected.
#[test]
fn the_slot_filter_keeps_each_error_of_a_bad_twin() {
    let mut names: Vec<(String, String)> = IN_SCOPE
        .iter()
        .map(|s| ("r0z3b".to_string(), format!("{s}_bad.wf")))
        .collect();
    names.push(("r0kb2".to_string(), "a02_vec_same_id_bad.wf".to_string()));
    names.push((
        "r0z3b".to_string(),
        "d1_copy_before_clear_bad.wf".to_string(),
    ));
    names.push(("r0z3b".to_string(), "s03_change_before_bad.wf".to_string()));
    for mode in [SlotFilter::On, SlotFilter::Off] {
        let got: Vec<_> = names
            .iter()
            .map(|(d, n)| (n, codes_with((mode, true), d, n)))
            .collect();
        for (n, (codes, fallback)) in got {
            assert!(fallback.is_none(), "{n} ({mode:?}): {fallback:?}");
            assert!(
                codes.iter().any(|c| c == "W0301"),
                "{n} ({mode:?}): {codes:?}"
            );
        }
    }
}

/// The bad twin of `a02` is rejected by the `Vec` rule: the use of `fs` at
/// the read of the second element after the clear of `b` (line 24), not by a
/// use that the slot filter can remove. A wrong filter that also drops each
/// use of the `Vec` (a mutation) loses the error.
#[test]
fn the_bad_twin_of_a02_is_rejected_by_the_use_of_the_vec() {
    let src = probe("r0kb2", "a02_vec_same_id_bad.wf");
    let opts = Options {
        facts: weft_sema::FactGen::Ir,
        ..Options::from_markers(&src)
    };
    let a = analyze_source(&src, opts).unwrap_or_else(|d| panic!("{}", d.message));
    let c = check_analysis(a, &[]);
    let line = |lo: u32| {
        src.get(..lo as usize)
            .map_or(0, |s| s.matches('\n').count() + 1)
    };
    let got: Vec<(String, usize)> = c
        .diags
        .iter()
        .map(|d| (d.message.clone(), line(d.span.lo)))
        .collect();
    assert!(
        got.iter().any(|(m, l)| m.contains("`fs`") && *l == 24),
        "{got:?}"
    );
    let (got, fallback) = codes_with(
        (SlotFilter::DropsVec, true),
        "r0kb2",
        "a02_vec_same_id_bad.wf",
    );
    assert!(fallback.is_none(), "{fallback:?}");
    assert!(got.is_empty(), "{got:?}");
}

/// R-SLOT-JOIN is a rule of precision, not of soundness (a mutation): with
/// the rule off, each bad twin that it refuses is still rejected.
#[test]
fn with_no_slot_join_rule_each_bad_twin_is_still_rejected() {
    let got: Vec<_> = [
        "r02_perform_between_bad.wf",
        "r03_clause_keeps_bad.wf",
        "r11_result_kept_bad.wf",
        "r09_two_vecs_bad.wf",
    ]
    .iter()
    .map(|n| (n, codes_with((SlotFilter::On, false), "r0z3b", n)))
    .collect();
    for (n, (codes, _)) in got {
        assert!(!codes.is_empty(), "{n}: no error");
    }
}
