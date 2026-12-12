//! The rules of plan stage R0z (Z1) change no program that is in scope
//! without them.
//!
//! Each program here is in scope without Z1 (the `ir` pipeline rejects it, or
//! the copies give it full facts), and a rule of Z1 notes an error in it. The
//! verdict and the scope must be the same with Z1 on and with Z1 off
//! (`weft_sema::analysis::clause::set_z1`). Each diagnostic with Z1 off stays
//! with Z1 on. A program that the check rejects also gets the errors of Z1,
//! so that an error of one function does not hide an error of Z1 in another
//! function (`tests/programs/269_z1_beside_error.wf`): each other diagnostic
//! with Z1 on is a note of Z1. The switch is for the whole process, so this
//! file has one test. It also checks the view of plan stage R0z C16 with Z1
//! off.

use std::fs;
use std::path::Path;

use weft_check::check_analysis;
use weft_sema::{analyze_source, Options};

/// The text of file `rel` of the repository.
fn read(rel: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .join(rel);
    fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
}

/// A diagnostic as text: code, unit, span and text.
fn text(d: &weft_syntax::diag::Diagnostic) -> String {
    format!(
        "{:?} {} {}..{} {}",
        d.code, d.unit, d.span.lo, d.span.hi, d.message
    )
}

/// The result of the check of one program.
struct Run {
    /// The diagnostics ([`text`]).
    diags: Vec<String>,
    /// The fallback of the scope.
    fallback: Option<String>,
    /// The errors of Z1 that the analysis notes ([`text`]).
    notes: Vec<String>,
    /// True if the check accepts the program.
    ok: bool,
}

/// The check of `src`.
fn result(src: &str) -> Run {
    let opts = Options::from_markers(src);
    let a = analyze_source(src, opts).unwrap_or_else(|d| panic!("parse: {}", d.message));
    let notes = a
        .ir_facts
        .as_ref()
        .map_or_else(Vec::new, |f| f.z1.iter().map(text).collect());
    let c = check_analysis(a, &[]);
    let ok = c.ok();
    let fallback = c
        .analysis
        .ir_scope
        .as_ref()
        .and_then(|s| s.fallback.clone());
    let diags = c.diags.iter().map(text).collect();
    Run {
        diags,
        fallback,
        notes,
        ok,
    }
}

/// The unit and the span of a diagnostic as [`text`] gives it.
fn place(d: &str) -> Option<(&str, usize, usize)> {
    let mut w = d.split(' ');
    let _code = w.next()?;
    let unit = w.next()?;
    let (lo, hi) = w.next()?.split_once("..")?;
    Some((unit, lo.parse().ok()?, hi.parse().ok()?))
}

/// True if `d` is a W0708 of one function (`weft_check::driver::FN_REFUSED`)
/// and a note of Z1 in `notes` is inside the span of that function.
fn own_note(d: &str, notes: &[String]) -> bool {
    if !d.contains(weft_check::driver::FN_REFUSED) {
        return false;
    }
    let Some((unit, lo, hi)) = place(d) else {
        return false;
    };
    notes
        .iter()
        .any(|n| place(n).is_some_and(|(u, a, b)| u == unit && lo <= a && b <= hi))
}

#[test]
fn the_rules_of_z1_change_no_program_that_is_in_scope_without_them() {
    let files = [
        // Rule E notes W0502 at the call of `two`, with the code, span and
        // text of the true W0502 of the check (the review of Z1, round 2).
        "tests/gate/probes/fixes/r0z/rv2_n06_collide_e_bad.wf",
        // Rule A notes W0314 at the spawns of a task that resumes.
        "tests/programs/122_cont_escape.wf",
        "tests/gate/probes/verify/s5/R2c: effects, continuations, on abort and drops/p/or9_v2_multi_body_task.wf",
        "tests/gate/probes/r2/oracle/probes/i3c.wf",
        // Rule B notes W0314 at a task that runs the value of an operation.
        "tests/programs/84_task_stores.wf",
        "tests/gate/probes/fixes/r0j/j05_code_bad.wf",
    ];
    let mut noted = 0;
    for f in files {
        let src = read(f);
        let on = result(&src);
        weft_sema::analysis::clause::set_z1(false);
        let off = result(&src);
        weft_sema::analysis::clause::set_z1(true);
        assert!(
            on.fallback.is_none(),
            "{f}: in scope without Z1: {:?}",
            on.fallback
        );
        assert_eq!(on.ok, off.ok, "{f}: the verdict changes with Z1");
        assert_eq!(on.fallback, off.fallback, "{f}");
        assert!(off.notes.is_empty(), "{f}: Z1 is off");
        // No diagnostic goes away or moves, and each new one is a note of
        // Z1.
        // A W0708 of one function (`driver::hidden_refusals`) goes away when
        // Z1 gives that function an error of its own.
        for d in &off.diags {
            assert!(
                on.diags.contains(d) || own_note(d, &on.notes),
                "{f}: Z1 removes {d}"
            );
        }
        for d in &on.diags {
            assert!(
                off.diags.contains(d) || on.notes.contains(d),
                "{f}: {d} is not a note of Z1"
            );
        }
        noted += usize::from(!on.notes.is_empty());
    }
    // The rules of Z1 fire on these programs: the notes exist, and they
    // change nothing.
    assert!(noted >= 4, "only {noted} programs have notes of Z1");
    // Plan stage R0z C16: the view of the copies of the closure runs takes the
    // two rows of the census into scope with Z1 on and with Z1 off. With Z1
    // off rule G gives no facts, and the pending record of the scope has only
    // the view.
    for (f, bad) in [
        ("tests/gate/probes/fixes/r0kb1/c16_c2_nested_bad.wf", true),
        ("tests/gate/probes/fixes/r0kb1/c16_c2_nested_ok.wf", false),
    ] {
        let src = read(f);
        let on = result(&src);
        weft_sema::analysis::clause::set_z1(false);
        let off = result(&src);
        weft_sema::analysis::clause::set_z1(true);
        assert_eq!((&on.fallback, &off.fallback), (&None, &None), "{f}");
        assert_eq!(on.diags, off.diags, "{f}: the diagnostics change with Z1");
        assert_eq!(
            on.diags.iter().any(|d| d.contains("W0301")),
            bad,
            "{f}: {:?}",
            on.diags
        );
    }
}
