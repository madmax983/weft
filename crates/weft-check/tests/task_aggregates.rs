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
//! Each clean probe is accepted, and each bad twin keeps its error. Plan
//! stage R3 removed the old pipeline: the `ir` pipeline checks them.

use std::fs;
use std::path::Path;

use weft_check::{check_source, Checked};
use weft_sema::Options;

/// The check of the probe `name` of `tests/gate/probes/fixes/r0zaggt`.
fn checked(name: &str) -> Checked {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0zaggt")
        .join(format!("{name}.wf"));
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    check_source(name, &src, Options::from_markers(&src))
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
fn a_join_through_an_aggregate_is_accepted() {
    for name in CLEAN {
        let c = checked(name);
        assert!(errors(&c).is_empty(), "{name}: {:?}", errors(&c));
    }
}

#[test]
fn the_bad_twins_keep_their_errors() {
    let mut bad = Vec::new();
    for (name, want) in [
        ("a01_tuple_let_join_bad", "W0405"),
        ("a02_tuple_part_join_bad", "W0405"),
        ("a03_struct_let_join_bad", "W0405"),
        ("a04_struct_field_join_bad", "W0405"),
        ("a05_tuple_two_handles_let_bad", "W0405"),
        ("a06_stored_fn_in_arg_bad", "W0312"),
        // Review round 1: the forms where a wider rule lost a true error.
        ("a07_split_two_handles_fn_bad", "W0405"),
        // The old pipeline gave W0312 for a08 to a10. The `ir` pipeline
        // rejects them with these codes.
        ("a08_stored_fn_par_bad", "W0405"),
        ("a09_stored_fn_ret_ref_bad", "W0301"),
        ("a10_stored_fn_in_tasks_bad", "W0405"),
    ] {
        let c = checked(name);
        if !errors(&c).iter().any(|e| e == want) {
            bad.push(format!("{name}: {:?}", errors(&c)));
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

/// A tuple temporary that holds a task handle is still a linear temporary:
/// a statement that drops it, and a `let _` of it, give W0601 as on main.
#[test]
fn a_dropped_tuple_with_a_task_handle_is_still_w0601() {
    for src in [
        "fn main() {\n    let v1 = [1]\n    scope { s3 =>\n        (s3.spawn(|| v1.push(2)), 1)\n        ()\n    }\n}\n",
        "fn main() {\n    let v1 = [1]\n    scope { s3 =>\n        let _ = (s3.spawn(|| v1.push(2)), 1)\n    }\n}\n",
    ] {
        let opts = Options::from_markers(src);
        let c = check_source("drop", src, opts);
        assert!(
            errors(&c).iter().any(|e| e == "W0601"),
            "{src}: {:?}",
            errors(&c)
        );
    }
}
