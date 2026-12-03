//! Plan stage R0z Z4C-b: a closure in a `Vec` of a clause in the kont mode
//! (census row 87, `docs/ir.md` 6.1, "As built (plan stage R0z Z4C-b)").
//!
//! Each test checks probes of `tests/gate/probes/fixes/r0z4c/` (`b*` and
//! `s*`) and row 87 with the `ir` pipeline. The run of an element of a `Vec`
//! of the clause body whose one closure resumes the continuation of the
//! clause gets a kont region with a slot, and the program is in scope. Each
//! refusal keeps the fallback. The slot filter of Z3b does not apply to a
//! kont region (R-KSLOT-QUIET), so its mode changes no result.

use std::path::Path;

use weft_check::check_analysis;
use weft_sema::factgen::handlers::{set_slot_filter, SlotFilter};
use weft_sema::{analyze_source, Options};

/// The path of row 87 of the census, relative to `tests/gate/probes`.
const ROW_87: &str =
    "verify/s5/R2c: effects, continuations, on abort and drops/p/fd2_v3_vec_of_closures.wf";

/// The text of the probe at `path` (relative to `tests/gate/probes`).
fn probe(path: &str) -> String {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes")
        .join(path);
    std::fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// The codes of the diagnostics of the probe at `path` with the `ir`
/// pipeline, and the fallback note (`None` if the program is in scope).
fn codes(path: &str) -> (Vec<String>, Option<String>) {
    let src = probe(path);
    let opts = Options {
        facts: weft_sema::FactGen::Ir,
        ..Options::from_markers(&src)
    };
    let a = analyze_source(&src, opts).unwrap_or_else(|d| panic!("{path}: {}", d.message));
    let c = check_analysis(a, &[]);
    let fallback = c
        .analysis
        .ir_scope
        .as_ref()
        .and_then(|s| s.fallback.clone());
    let got = c.diags.iter().map(|d| format!("{:?}", d.code)).collect();
    (got, fallback)
}

/// [`codes`] with the slot filter in `mode`. The hook is local to a thread,
/// so the analysis runs on the current thread.
fn codes_with(mode: SlotFilter, path: &str) -> (Vec<String>, Option<String>) {
    weft_sema::on_current_stack(|| {
        let f = set_slot_filter(mode);
        let out = codes(path);
        set_slot_filter(f);
        out
    })
}

/// The probes of the stage with a bad twin and a clean twin in scope.
const TWINS: &[&str] = &[
    "b01_vec_ref",
    "b02_vec_two_runs",
    "b03_vec_cross_clause_clear",
    "b04_vec_row_not_taken",
    "b06_result_ref_clear",
];

/// The refusal probes (clean): the program keeps the fallback.
const REFUSED: &[&str] = &[
    "s01_vec_byref_ok.wf",
    "s02_vec_loop_push_ok.wf",
    "s03_vec_two_origins_ok.wf",
    "s05_vec_callee_ok.wf",
    "s06_slot_write_ok.wf",
    "s07_callee_push_ok.wf",
    "s08_vec_moved_ok.wf",
    "s09_push_no_run_ok.wf",
    "s10_two_ids_ok.wf",
    "s11_push_after_read_ok.wf",
    "s12_slot_closure_risky_op_ok.wf",
    "s13_elem_in_upvar_ok.wf",
];

/// Row 87 and the clean probes `b*` are in scope with no error. Each bad
/// twin is in scope with W0301.
#[test]
fn a_run_of_a_vec_element_in_a_clause_is_in_scope() {
    let (got, fallback) = codes(ROW_87);
    assert!(fallback.is_none(), "row 87: {fallback:?}");
    assert!(got.is_empty(), "row 87: {got:?}");
    let (got, fallback) = codes("fixes/r0z4c/b05_vec_one_handler_ok.wf");
    assert!(fallback.is_none(), "b05: {fallback:?}");
    assert!(got.is_empty(), "b05: {got:?}");
    for name in TWINS {
        let (got, fallback) = codes(&format!("fixes/r0z4c/{name}_ok.wf"));
        assert!(fallback.is_none(), "{name} ok: {fallback:?}");
        assert!(got.is_empty(), "{name} ok: {got:?}");
        let (got, fallback) = codes(&format!("fixes/r0z4c/{name}_bad.wf"));
        assert!(fallback.is_none(), "{name} bad: {fallback:?}");
        assert!(got.iter().any(|c| c == "W0301"), "{name} bad: {got:?}");
    }
}

/// The refusals (R-KSLOT-ONE, R-KSLOT-CAPS, R-KSLOT-QUIET and the rules of
/// the slot walk of Z3b) keep the fallback, so the checker refuses the
/// program (W0708, ADR 0016).
#[test]
fn the_refusals_of_a_kont_slot_keep_the_fallback() {
    for name in REFUSED {
        let (got, fallback) = codes(&format!("fixes/r0z4c/{name}"));
        assert!(fallback.is_some(), "{name}: in scope, {got:?}");
        assert_eq!(got, ["W0708"], "{name}");
    }
}

/// Two kont regions of one slot (`b02`): the slot filter is only for the
/// regions of the C2 copies, so each mode of the filter gives the same
/// result.
#[test]
fn the_slot_filter_does_not_apply_to_a_kont_region() {
    for twin in ["ok", "bad"] {
        let path = format!("fixes/r0z4c/b02_vec_two_runs_{twin}.wf");
        let on = codes_with(SlotFilter::On, &path);
        assert!(on.1.is_none(), "{path}: {:?}", on.1);
        for mode in [SlotFilter::Off, SlotFilter::DropsVec] {
            assert_eq!(codes_with(mode, &path), on, "{path}: {mode:?}");
        }
    }
}
