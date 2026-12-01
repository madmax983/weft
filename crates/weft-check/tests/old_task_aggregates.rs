//! Plan stage R0z AGGT: two false positives of the old pipeline that kept
//! rows 28 and 29 of tier 2 in the fallback (the agreement guards
//! R-SELF-AGREE and R-NKAGREE take the `ir` facts only if the old pipeline
//! accepts the program too).
//!
//! - A task handle in a tuple, a struct or a variant: the aggregate holds
//!   the tasks of its parts, a pattern that takes it apart gives them to
//!   each part that can hold a handle, and a join of the part of a local
//!   whose type holds one handle ends the task (row 28, `p25005`).
//! - A stored closure that a closure argument runs: the callee sees only
//!   the function value, so the run of the stored closure has the root of
//!   that argument, not the root of a stored value (W0312, row 29, `p148`).
//!
//! Each clean probe is accepted by the old pipeline, and each bad twin keeps
//! its error.

use std::fs;
use std::path::Path;

use weft_check::{check_source, Checked};
use weft_sema::{FactGen, Options};

/// The check of the probe `name` of `tests/gate/probes/fixes/r0zaggt` with
/// the pipeline `facts`.
fn checked(name: &str, facts: FactGen) -> Checked {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0zaggt")
        .join(format!("{name}.wf"));
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let opts = Options {
        facts,
        ..Options::from_markers(&src)
    };
    check_source(name, &src, opts)
}

/// The codes of the errors of `c`, sorted and with no duplicates.
fn errors(c: &Checked) -> Vec<String> {
    let mut out: Vec<String> = c
        .diags
        .iter()
        .filter(|d| d.severity == weft_syntax::diag::Severity::Error)
        .map(|d| format!("{:?}", d.code))
        .collect();
    out.sort();
    out.dedup();
    out
}

const CLEAN: [&str; 6] = [
    "a01_tuple_let_join_ok",
    "a02_tuple_part_join_ok",
    "a03_struct_let_join_ok",
    "a04_struct_field_join_ok",
    "a05_tuple_moved_join_ok",
    "a06_stored_fn_in_arg_ok",
];

#[test]
fn the_old_pipeline_accepts_a_join_through_an_aggregate() {
    for name in CLEAN {
        let c = checked(name, FactGen::Old);
        assert!(errors(&c).is_empty(), "{name}: {:?}", errors(&c));
    }
}

#[test]
fn the_ir_pipeline_accepts_the_same_programs() {
    for name in CLEAN {
        let c = checked(name, FactGen::Ir);
        assert!(errors(&c).is_empty(), "{name}: {:?}", errors(&c));
    }
}

#[test]
fn the_bad_twins_keep_their_errors_in_the_old_pipeline() {
    for (name, want) in [
        ("a01_tuple_let_join_bad", "W0405"),
        ("a02_tuple_part_join_bad", "W0405"),
        ("a03_struct_let_join_bad", "W0405"),
        ("a04_struct_field_join_bad", "W0405"),
        ("a05_tuple_two_handles_let_bad", "W0405"),
        ("a06_stored_fn_in_arg_bad", "W0312"),
        // Review round 1: the forms where a wider rule lost a true error.
        ("a07_split_two_handles_fn_bad", "W0405"),
        ("a08_stored_fn_par_bad", "W0312"),
        ("a09_stored_fn_ret_ref_bad", "W0312"),
        ("a10_stored_fn_in_tasks_bad", "W0312"),
    ] {
        let c = checked(name, FactGen::Old);
        assert!(
            errors(&c).iter().any(|e| e == want),
            "{name}: {:?}",
            errors(&c)
        );
    }
}

/// A tuple temporary that holds a task handle is still a linear temporary:
/// a statement that drops it, and a `let _` of it, give W0601 as on main.
#[test]
fn a_dropped_tuple_with_a_task_handle_is_still_w0601() {
    for src in [
        "fn main() {\n    let v1 = [1]\n    scope { s3 =>\n        (s3.spawn(|| v1.push(2)), 1)\n        ()\n    }\n}\n",
        "fn main() {\n    let v1 = [1]\n    scope { s3 =>\n        let _ = (s3.spawn(|| v1.push(2)), 1)\n    }\n}\n",
    ] {
        let opts = Options {
            facts: FactGen::Old,
            ..Options::from_markers(src)
        };
        let c = check_source("drop", src, opts);
        assert!(
            errors(&c).iter().any(|e| e == "W0601"),
            "{src}: {:?}",
            errors(&c)
        );
    }
}
