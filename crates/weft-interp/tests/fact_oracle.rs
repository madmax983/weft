//! The fact oracle and trace conformance (plan stage F9, `docs/ir.md` 8.5).
//!
//! With `RunOptions::fact_oracle`, the IR engine checks the hypotheses of the
//! proof link on the run: each step of a frame follows a `cfg_edge` of the
//! facts (trace conformance), and the facts of each node cover what the run
//! does there (C1, C2, C4, C5, D1, D4). A read of a freed cell needs an
//! error in the facts (C6, the fault cover). The tests here check:
//!
//! - a fact set that a test breaks by hand (a `scope_end`, a `points_into`,
//!   an edge, a `uses`, a `moved_at`, a `mutates_at` or a `may_abort`
//!   removed) makes
//!   the run fail with the check of the broken fact;
//! - each program of the corpus that the `ir` pipeline checks and accepts,
//!   and that has a `main`, runs with no failure of the fact oracle;
//! - `--ir-trace` records the IR location of each step of each frame;
//! - a task that `joined_at(T, n)` ends at node `n` is joined when the run
//!   leaves `n` on any edge (the task check, follow-up F19.3, E-1).

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, missing_docs)]

use std::fs;
use std::path::{Path, PathBuf};

use weft_check::{check_source, Checked};
use weft_facts::FnFacts;
use weft_interp::{run_main, run_main_with_facts, run_tests, RunOptions};
use weft_sema::Options;

/// Checks `src`.
fn check(src: &str) -> Checked {
    check_source("test.wf", src, Options::default())
}

/// Checks `src` with the groups A and B on (the loops
/// of stage F10a, a preview).
fn check_ab(src: &str) -> Checked {
    let opts = Options {
        ir_groups: weft_sema::Groups::parse("AB").unwrap(),
        ..Options::default()
    };
    check_source("test.wf", src, opts)
}

/// The options of a run with the fact oracle and the memory oracle.
fn check_abc(src: &str) -> Checked {
    let opts = Options {
        ir_groups: weft_sema::Groups::parse("ABC").unwrap(),
        ..Options::default()
    };
    check_source("test.wf", src, opts)
}

/// Checks `src` with the groups A, B, C and D on (the
/// handlers of stage F14, a preview).
fn check_abcd(src: &str) -> Checked {
    let opts = Options {
        ir_groups: weft_sema::Groups::parse("ABCD").unwrap(),
        ..Options::default()
    };
    check_source("test.wf", src, opts)
}

fn opts() -> RunOptions {
    RunOptions {
        fact_oracle: true,
        oracle: true,
        max_steps: Some(10_000_000),
        workers: 1,
        ..RunOptions::default()
    }
}

/// A program with a borrow of a field, a move, a write and an abort.
const SMALL: &str = "struct P { x: u64, v: Vec<u64> }\n\
    fn main() {\n\
    let p = P { x: 1, v: [] }\n\
    let r = &p.x\n\
    print(r)\n\
    print(r + 1)\n\
    let q = p\n\
    q.x = 2\n\
    print(q.x)\n\
    }\n";

/// The error message of a run of `src` whose facts `edit` changes.
fn broken(src: &str, edit: fn(&mut FnFacts)) -> String {
    let c = check(src);
    assert!(c.ok(), "{:?}", c.diags);
    // The facts as the generator gives them pass.
    let ok = run_main_with_facts(&c, &opts(), |_| {});
    assert!(ok.is_ok(), "{:?}", ok.err().map(|e| e.message));
    match run_main_with_facts(&c, &opts(), edit) {
        Ok(_) => panic!("the broken facts pass"),
        Err(e) => e.message,
    }
}

#[test]
fn a_missing_scope_end_fails_the_free_cover() {
    let m = broken(SMALL, |f| f.scope_end.clear());
    assert!(m.starts_with("fact oracle (C4)"), "{m}");
}

#[test]
fn a_missing_points_into_fails_the_points_into_cover() {
    let m = broken(SMALL, |f| f.points_into.clear());
    assert!(m.starts_with("fact oracle (C1)"), "{m}");
}

#[test]
fn a_missing_edge_fails_trace_conformance() {
    let m = broken(SMALL, |f| {
        let print = f
            .nodes
            .iter()
            .position(|n| n.label == "print")
            .expect("a print node");
        f.cfg_edge.retain(|&(_, b)| b.index() != print);
    });
    assert!(m.starts_with("trace conformance"), "{m}");
}

#[test]
fn a_missing_use_fails_the_holder_cover() {
    let m = broken(SMALL, |f| f.uses.clear());
    assert!(m.starts_with("fact oracle (C2)"), "{m}");
}

#[test]
fn a_missing_moved_at_fails_the_move_cover() {
    let m = broken(SMALL, |f| f.moved_at.clear());
    assert!(m.starts_with("fact oracle (D1)"), "{m}");
}

#[test]
fn a_missing_mutates_at_fails_the_change_cover() {
    let m = broken(SMALL, |f| f.mutates_at.clear());
    assert!(m.starts_with("fact oracle (C5)"), "{m}");
}

/// The error message of a run of `src` with the groups A, B and C whose
/// facts `edit` changes.
fn broken_abc(src: &str, edit: fn(&mut FnFacts)) -> String {
    let c = check_abc(src);
    assert!(c.ok(), "{:?}", c.diags);
    let ok = run_main_with_facts(&c, &opts(), |_| {});
    assert!(ok.is_ok(), "{:?}", ok.err().map(|e| e.message));
    match run_main_with_facts(&c, &opts(), edit) {
        Ok(_) => panic!("the broken facts pass"),
        Err(e) => e.message,
    }
}

/// Removes each fact of `rel` at a node of a closure body (the nodes from
/// the first node `closure entry` on).
fn in_closures(f: &FnFacts) -> usize {
    f.nodes
        .iter()
        .position(|n| n.label == "closure entry")
        .unwrap_or(usize::MAX)
}

/// A closure that changes and reads a variable that it borrows (`ByRef`),
/// and one that changes a variable that it keeps (`Kept`).
const CAPTURED: &str = "fn main() {\n\
    let v = Vec.new()\n\
    v.push(1)\n\
    let f = || { v.push(2) }\n\
    f()\n\
    let g = || print(v.len())\n\
    g()\n\
    let n = 1\n\
    let h = || { n = 2 }\n\
    h()\n\
    print(n)\n\
    }\n";

/// The oracle names a captured cell in a frame of a closure body through
/// the environment (`env.k`, `(*env.k)`), so it checks the changes and the
/// reads of it there (review of the ABC preview, recommendation 2).
#[test]
fn a_missing_mutates_at_of_a_captured_cell_fails_the_change_cover() {
    let m = broken_abc(CAPTURED, |f| {
        let e = in_closures(f);
        f.mutates_at.retain(|&(n, _)| n.index() < e);
        f.lends_mut.retain(|&(n, _)| n.index() < e);
    });
    assert!(m.starts_with("fact oracle (C5)"), "{m}");
}

#[test]
fn a_missing_reads_at_of_a_captured_cell_fails_the_change_cover() {
    let m = broken_abc(CAPTURED, |f| {
        let e = in_closures(f);
        f.reads_at.retain(|&(n, _)| n.index() < e);
    });
    assert!(m.starts_with("fact oracle (C5)"), "{m}");
}

/// Closures that change and read variables that they borrow (`ByRef`): a
/// whole local, a field of a local, and through a closure in a closure.
/// No `Kept` capture: the oracle must name the variable through the
/// reference in the environment (second review of the ABC preview, 5).
const BORROWED: &str = "struct W { items: Vec<u64> }\n\
    fn main() {\n\
    let v = Vec.new()\n\
    v.push(1)\n\
    let f = || { v.push(2) }\n\
    f()\n\
    let g = || print(v.len())\n\
    g()\n\
    let w = W { items: Vec.new() }\n\
    let h = || { w.items.push(3) }\n\
    h()\n\
    let k = || { let i = || w.items.push(4); i() }\n\
    k()\n\
    print(w.items.len())\n\
    }\n";

/// True if fact place `p` of `f` is the variable `root` or a place below it.
fn below_root(f: &FnFacts, p: weft_facts::PlaceId, root: &str) -> bool {
    let d = &f.places[p.index()].display;
    d == root || d.starts_with(&format!("{root}.")) || d.starts_with(&format!("{root}["))
}

#[test]
fn a_missing_mutates_at_of_a_borrowed_variable_in_a_closure_fails_the_change_cover() {
    let m = broken_abc(BORROWED, |f| {
        let e = in_closures(f);
        let keep: Vec<bool> = (0..f.places.len())
            .map(|p| !below_root(f, weft_facts::PlaceId(u32::try_from(p).unwrap()), "v"))
            .collect();
        f.mutates_at
            .retain(|&(n, p)| n.index() < e || keep[p.index()]);
        f.lends_mut
            .retain(|&(n, p)| n.index() < e || keep[p.index()]);
    });
    assert!(
        m.starts_with("fact oracle (C5)") && m.contains("write"),
        "{m}"
    );
}

#[test]
fn a_missing_mutates_at_of_a_borrowed_field_in_a_nested_closure_fails_the_change_cover() {
    let m = broken_abc(BORROWED, |f| {
        let e = in_closures(f);
        let keep: Vec<bool> = (0..f.places.len())
            .map(|p| !below_root(f, weft_facts::PlaceId(u32::try_from(p).unwrap()), "w"))
            .collect();
        f.mutates_at
            .retain(|&(n, p)| n.index() < e || keep[p.index()]);
        f.lends_mut
            .retain(|&(n, p)| n.index() < e || keep[p.index()]);
    });
    assert!(
        m.starts_with("fact oracle (C5)") && m.contains("write"),
        "{m}"
    );
}

#[test]
fn a_missing_reads_at_of_a_borrowed_variable_in_a_closure_fails_the_change_cover() {
    let m = broken_abc(BORROWED, |f| {
        let e = in_closures(f);
        let keep: Vec<bool> = (0..f.places.len())
            .map(|p| !below_root(f, weft_facts::PlaceId(u32::try_from(p).unwrap()), "v"))
            .collect();
        f.reads_at
            .retain(|&(n, p)| n.index() < e || keep[p.index()]);
    });
    assert!(
        m.starts_with("fact oracle (C5)") && m.contains("read"),
        "{m}"
    );
}

/// A closure that changes a place behind a reference that it captures by
/// value: a reference parameter of the maker (`fo23`), and a local that
/// holds a reference (`fo15`, `fo21`). The oracle names the place through
/// the source of the capture (gap FO-G1 of the third review of the ABC
/// preview: the change was not checked).
const PARAM_CAPTURED: &str = "struct W { items: Vec<u64> }\n\
    fn mk_v() -> Vec<u64> { let v = Vec.new(); v.push(1); v }\n\
    fn go(w: &W) / mut(w.items) {\n\
    let f = || w.items.push(10)\n\
    f()\n\
    }\n\
    fn main() {\n\
    let w = W { items: mk_v() }\n\
    go(&w)\n\
    print(w.items.len())\n\
    }\n";

const LOCAL_REF_CAPTURED: &str = "struct W { items: Vec<u64> }\n\
    fn mk_v() -> Vec<u64> { let v = Vec.new(); v.push(1); v }\n\
    fn main() {\n\
    let w = W { items: mk_v() }\n\
    let r = &w\n\
    let f = || r.items.push(8)\n\
    f()\n\
    let q = &w.items\n\
    let g = || { let h = || q.push(9); h() }\n\
    g()\n\
    print(w.items.len())\n\
    }\n";

/// Removes the `mutates_at` and `lends_mut` facts at the nodes of the
/// closure bodies for the places at or below variable `root`.
fn without_changes_of(f: &mut FnFacts, root: &str) {
    let e = in_closures(f);
    let keep: Vec<bool> = (0..f.places.len())
        .map(|p| !below_root(f, weft_facts::PlaceId(u32::try_from(p).unwrap()), root))
        .collect();
    f.mutates_at
        .retain(|&(n, p)| n.index() < e || keep[p.index()]);
    f.lends_mut
        .retain(|&(n, p)| n.index() < e || keep[p.index()]);
}

#[test]
fn a_missing_mutates_at_behind_a_captured_reference_parameter_fails_the_change_cover() {
    let m = broken_abc(PARAM_CAPTURED, |f| without_changes_of(f, "w"));
    assert!(
        m.starts_with("fact oracle (C5)") && m.contains("write"),
        "{m}"
    );
}

#[test]
fn a_missing_mutates_at_behind_a_captured_reference_local_fails_the_change_cover() {
    let m = broken_abc(LOCAL_REF_CAPTURED, |f| without_changes_of(f, "w"));
    assert!(
        m.starts_with("fact oracle (C5)") && m.contains("write"),
        "{m}"
    );
}

/// The clean twins of the holes of the review of the ABC preview
/// (`tests/captured_cells/`, closures that keep, borrow or move captures,
/// in vectors and through calls) that the `ir` pipeline accepts pass with
/// the captured cells named.
#[test]
fn the_clean_twins_of_the_abc_review_pass_with_named_captured_cells() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/captured_cells");
    let mut ran = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check_abc(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
        ran += 1;
    }
    assert!(ran >= 5, "only {ran} runs");
}

/// A linear value is live in `main` when the callee aborts.
const ABORT: &str = "linear struct Tx { n: u64 }\n\
    on abort = rollback\n\
    fn rollback(t: Tx) { let Tx(n) = t }\n\
    fn stop(n: u64) / fail { if n > 0 { fail(\"stop\") } }\n\
    fn main() / fail {\n\
    let t = Tx { n: 1 }\n\
    stop(0)\n\
    rollback(t)\n\
    }\n";

#[test]
fn a_missing_may_abort_fails_the_suspension_cover() {
    let src = ABORT.replace("stop(0)", "stop(1)");
    let c = check(&src);
    let first = run_main_with_facts(&c, &opts(), |_| {});
    let m = match run_main_with_facts(&c, &opts(), |f| f.may_abort.clear()) {
        Ok(_) => panic!("the broken facts pass"),
        Err(e) => e.message,
    };
    assert!(
        m.starts_with("fact oracle (D4)"),
        "{m} (with the facts: {:?})",
        first.err().map(|e| e.message)
    );
}

/// A clause fails past its handler (plan stage F14): the abort starts at
/// the `perform` of the handled body, and it unwinds the frame of `main`,
/// which waits at the `handle` with a live linear value. D4 checks the
/// node of the handled body.
const CLAUSE_FAILS: &str = "linear struct Tx { n: u64 }\n\
    on abort = rollback\n\
    fn rollback(t: Tx) { let Tx(n) = t }\n\
    effect Ask { fn ask() -> u64 }\n\
    fn main() / fail {\n\
    let t = Tx { n: 1 }\n\
    let r = handle Ask { fn ask() { fail(\"stop\"); 0 } } in ask()\n\
    print(r)\n\
    rollback(t)\n\
    }\n";

#[test]
fn a_missing_may_abort_at_a_perform_whose_clause_fails_fails_the_suspension_cover() {
    let c = check_abcd(CLAUSE_FAILS);
    assert!(c.ok(), "{:?}", c.diags);
    // The facts as the generator gives them pass: the run ends with the
    // failure of the clause.
    let first = run_main_with_facts(&c, &opts(), |_| {});
    let m = first.as_ref().err().map(|e| e.message.clone());
    assert!(m.as_deref().is_some_and(|m| m.contains("stop")), "{m:?}");
    let report = first.err().and_then(|e| e.outcome.fact_oracle).unwrap();
    assert_eq!(report.abort_skipped, 0, "{report:?}");
    let m = match run_main_with_facts(&c, &opts(), |f| f.may_abort.clear()) {
        Ok(_) => panic!("the broken facts pass"),
        Err(e) => e.message,
    };
    assert!(m.starts_with("fact oracle (D4)"), "{m}");
}

/// The oracle follows the frames of a handled body and of a clause (stage
/// F14): their nodes are in the facts of the site. A frame that waits at the
/// `handle` or at the `resume` checks the accesses of a callee with the
/// nodes of the frame above it (A3).
#[test]
fn the_frames_of_a_handled_body_and_of_a_clause_are_followed() {
    let src = "effect Log { fn log(n: u64) }
        fn step(v: &Vec<u64>) / Log { log(v[0]) }
        fn main() {
 let v = Vec.new()
 v.push(1)
 let seen = Vec.new()
        handle Log { fn log(n) { seen.push(n)
 resume(())
 print(v.len()) } } in { step(&v)
 step(&v) }
        print(seen.len())
}
";
    let c = check_abcd(src);
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(failure(&r).is_none(), "{:?}", failure(&r));
    let report = r.unwrap().fact_oracle.unwrap();
    assert!(report.skipped.is_none(), "{report:?}");
    // `main`, the handled body, two frames of `step` and two of the clause.
    assert!(report.frames >= 6, "{report:?}");
    assert!(report.summary > 0, "{report:?}");
    // A perform in the handled body: `main` waits at the `handle` while the
    // clause runs. Before its `resume`, A3 checks with the node of the
    // perform; after it, with `Post` of the `handle`. A reference that the
    // clause puts into a local of the site before `resume` is in the terms
    // of the clause after it too.
    let src = "effect Tick { fn tick(x: &u64) }
        fn main() {
 let v: Vec<u64> = Vec.new()
 v.push(1)
 let out: Vec<&u64> = Vec.new()
        handle Tick { fn tick(x) { out.push(x)
 resume(())
 print(v.len())
 print(out[0]) } } in { tick(&v[0])
 print(v.len()) }
        print(out.len())
}
";
    let c = check_abcd(src);
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(failure(&r).is_none(), "{:?}", failure(&r));
    let report = r.unwrap().fact_oracle.unwrap();
    assert_eq!(report.summary_skipped, 0, "{report:?}");
}

#[test]
fn each_accepted_corpus_program_in_scope_of_the_groups_a_to_d_passes_the_fact_oracle() {
    // The handlers of the corpus (stage F14, a preview of group D): the
    // oracle follows the frames of the handled bodies and the clauses.
    corpus_passes(check_abcd);
}

/// The programs of the defects of the fact generator that the fact oracle
/// found (`tests/gate/probes/fixes/f9`): each one passes now.
#[test]
fn the_defects_that_the_fact_oracle_found_are_fixed() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/f9");
    let files = programs(&dir);
    assert!(files.len() >= 2);
    for p in files {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        assert!(c.ok(), "{}", p.display());
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
    }
}

/// A slice from a split points into a side of the split: the facts name
/// the side (`v[..k]`), the concrete place names the elements.
#[test]
fn a_slice_of_a_split_is_inside_its_side() {
    let src = "fn main() {\n let v = Vec.new()\n v.push(1)\n v.push(2)\n\
        let (l, r) = v.split_mut(1)\n print(l[0])\n print(r[0])\n}\n";
    let c = check(src);
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(failure(&r).is_none(), "{:?}", failure(&r));
    assert!(r.unwrap().fact_oracle.unwrap().checks > 0);
}

fn programs(dir: &Path) -> Vec<PathBuf> {
    let mut v: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap()
        .map(|e| e.unwrap().path())
        .filter(|p| p.extension().is_some_and(|e| e == "wf"))
        .collect();
    v.sort();
    v
}

/// The failure of the fact oracle in a run, if any.
fn failure(r: &Result<weft_interp::RunOutcome, weft_interp::RuntimeError>) -> Option<String> {
    let m = &r.as_ref().err()?.message;
    (m.starts_with("fact oracle")
        || m.starts_with("trace conformance")
        || m.starts_with("summary oracle"))
    .then(|| m.clone())
}

#[test]
fn each_accepted_corpus_program_in_scope_passes_the_fact_oracle() {
    corpus_passes(check);
}

#[test]
fn each_accepted_corpus_program_in_scope_of_the_groups_a_and_b_passes_the_fact_oracle() {
    // The loops of the corpus (stage F10a): back edges, `IterNext`, and the
    // promoted temporaries of a loop body.
    corpus_passes(check_ab);
}

#[test]
fn each_accepted_corpus_program_in_scope_of_the_groups_a_b_and_c_passes_the_fact_oracle() {
    // The closures of the corpus (stage F11, a preview of group C): the
    // oracle follows the frames of the closure bodies too.
    corpus_passes(check_abc);
}

/// The receiver of a method call on a slice is the slice, and not a reference
/// to the local that holds it (ADR 0029, stage F0).
#[test]
fn the_methods_of_a_slice_pass_the_fact_oracle() {
    let p = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/programs/slice_methods.wf");
    let c = check(&fs::read_to_string(&p).unwrap());
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(r.is_ok(), "{:?}", r.err());
}

/// The oracle follows each frame of a closure body from its node `closure
/// entry` (stage F11): a reference into a local of the closure, a borrow
/// and a call inside it are checked.
#[test]
fn the_frames_of_a_closure_body_are_followed() {
    let src = "fn show(r: &u64) { print(r) }
        fn main() {
 let v = Vec.new()
 v.push(1)
        let f = || { let w = Vec.new()
 w.push(2)
 let r = &w[0]
 show(r)
 print(v.len()) }
        f()
 f()
}
";
    let c = check_abc(src);
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(failure(&r).is_none(), "{:?}", failure(&r));
    let report = r.unwrap().fact_oracle.unwrap();
    // `main`, two frames of the closure and two frames of `show`.
    assert!(report.frames >= 5, "{report:?}");
}

/// The programs of the defects of stage F11 (`tests/gate/probes/fixes/f11`)
/// that the `ir` pipeline accepts pass with the groups A, B and C on.
#[test]
fn the_defects_of_the_closures_are_fixed() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/f11");
    let mut ran = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check_abc(&src);
        assert!(!c.refused(), "{} is not in scope", p.display());
        let ir = &c;
        if !ir.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
        ran += 1;
    }
    assert!(ran >= 3, "only {ran} runs");
}

/// A reference that an earlier iteration of a loop took into a promoted
/// temporary points into the old cell of the temporary: the oracle names
/// the cell as the local, and checks it (stage F10a).
#[test]
fn a_reference_of_an_earlier_iteration_into_a_promoted_temporary_has_a_name() {
    let src = "fn main() {\n let v = Vec.new()\n let i = 0\n while i < 4 { v.push(i)\n i += 1 }\n\
        let rs = Vec.new()\n for x in v[] { rs.push(&(x + 1)) }\n print(rs.len())\n}\n";
    let c = check_ab(src);
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(failure(&r).is_none(), "{:?}", failure(&r));
    let report = r.unwrap().fact_oracle.unwrap();
    assert!(report.checks > 0);
    assert_eq!(report.unnamed, 0, "{report:?}");
}

/// A walk down a list widens the reference to `head.next[]..`, and a borrow
/// of a field through it is a place below the wildcard place,
/// `(head.next[]..).next`. In the spec (`wild_at`) such a place is anywhere
/// inside the base `head.next[]`, so it covers each deeper place of the walk
/// at run time (stage F10a, tier 1 `R1_walk_then_write.wf`).
#[test]
fn a_place_below_a_wildcard_place_covers_each_place_inside_its_base() {
    let src = "struct Node { val: u64, next: Vec<Node> }\n\
        fn set_last(head: &Node, x: u64) / mut(head..) {\n\
        let cur = head\n while cur.next.len() > 0 { cur = &cur.next[0] }\n\
        cur.val = x\n print(cur.val)\n}\n\
        fn main() {\n let n = Node { val: 1, next: Vec.new() }\n\
        let m = Node { val: 2, next: Vec.new() }\n\
        m.next.push(Node { val: 3, next: Vec.new() })\n\
        n.next.push(m)\n set_last(&n, 7)\n}\n";
    let c = check_ab(src);
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(failure(&r).is_none(), "{:?}", failure(&r));
}

/// The programs of the defects of stage F10a (`tests/gate/probes/fixes/f10`)
/// pass with the groups A and B on.
#[test]
fn the_defects_of_the_loops_are_fixed() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/f10");
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check_ab(&src);
        assert!(!c.refused(), "{} is not in scope", p.display());
        let ir = &c;
        if !ir.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
    }
}

/// The programs of hole H-C (stage F10.2, `tests/gate/probes/fixes/f10/hc`):
/// a callee stores a reference through a reference that its argument holds.
/// With the default groups, the `ir` pipeline accepts only the controls (no
/// change of the stored referent), and they pass the fact oracle: the
/// referent of the held reference holds the stored places (C1), and a read
/// through it reads them (C5). The control with a parameter referent is in
/// `tests/held_store`: the old pipeline rejects it (a `lost-clean` program
/// needs the signature of a reviewer before it can go into tier 1).
#[test]
fn a_store_through_a_held_reference_in_a_callee_passes_the_fact_oracle() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = programs(&root.join("../../tests/gate/probes/fixes/f10/hc"));
    files.extend(programs(&root.join("tests/held_store")));
    let mut accepted = Vec::new();
    for p in files {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if c.refused() {
            continue;
        }
        let ir = &c;
        if !ir.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        accepted.push(name);
    }
    assert_eq!(
        accepted,
        ["t90_ctlPutNoChange.wf", "t90_ctlParamInnerNoChange.wf"]
    );
}

/// Each program of the corpus (and of the interpreter tests) that `check`
/// puts in scope and that the `ir` pipeline accepts runs with no failure of
/// the fact oracle.
fn corpus_passes(check: fn(&str) -> Checked) {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = programs(&root.join("../../tests/programs"));
    files.extend(programs(&root.join("tests/programs")));
    let mut ran = 0;
    let mut bad = Vec::new();
    for p in files {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if c.refused() {
            continue;
        }
        let ir = &c;
        if !ir.ok() {
            continue;
        }
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        if src.contains("fn main") {
            let r = run_main(&c, &opts());
            bad.extend(failure(&r).map(|m| format!("{name}: {m}")));
            let report = match &r {
                Ok(o) => o.fact_oracle.clone(),
                Err(e) => e.outcome.fact_oracle.clone(),
            };
            let report = report.expect("a report of the fact oracle");
            assert!(report.skipped.is_none(), "{name}: {:?}", report.skipped);
            assert!(report.steps > 0, "{name}: no step");
            ran += 1;
        }
        for t in run_tests(&c, &opts()).unwrap() {
            if let Some(m) = &t.message {
                if m.contains("fact oracle") || m.contains("trace conformance") {
                    bad.push(format!("{name} test `{}`: {m}", t.name));
                }
            }
            ran += 1;
        }
    }
    assert!(ran >= 3, "only {ran} runs");
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

#[test]
fn the_ir_trace_records_each_location_of_each_frame() {
    let c = check(SMALL);
    let o = run_main(
        &c,
        &RunOptions {
            ir_trace: true,
            ..RunOptions::default()
        },
    )
    .unwrap();
    assert!(!o.ir_trace.is_empty());
    // One frame (`main`), and each step is a new location.
    let frames: std::collections::BTreeSet<u64> = o.ir_trace.iter().map(|s| s.frame).collect();
    assert_eq!(frames.len(), 1, "{:?}", o.ir_trace);
    for w in o.ir_trace.windows(2) {
        assert_ne!((w[0].block, w[0].stmt), (w[1].block, w[1].stmt));
    }
}

/// A callee that fails before it joins the handle; a handler of the caller
/// stops the abort, and the caller writes `v` after it (E-1 of the review
/// of group E). The `ir` pipeline rejects it (W0405).
const JOIN_LATE: &str =
    "fn wait(t: Task<()>, c: bool) / fail, async { if c { fail(\"stop\") }; t.join() }\n\
    fn main() / async, clock {\n\
    let v = Vec.new()\n\
    v.push(1)\n\
    scope { s =>\n\
    let t = s.spawn(|| v.push(2))\n\
    sleep(1.ms)\n\
    handle Fail { fn fail(m) { print(m) } } in { wait(t, true) }\n\
    v.push(3)\n\
    }\n\
    }\n";

/// Moves each `joined_at(T, n)` of the `Ret` node of a call to the `Main`
/// node of the call: the facts of the hole E-1 before its fix.
fn joins_at_main(f: &mut FnFacts) {
    let kind = |n: weft_facts::NodeId| f.nodes.get(n.index()).map(|x| x.kind.clone());
    let moved: Vec<(weft_facts::TaskId, weft_facts::NodeId)> = f
        .joined_at
        .iter()
        .map(|&(t, n)| {
            if kind(n).as_deref() != Some("call ret") {
                return (t, n);
            }
            // The task nodes of a call are between `Main` and `Ret`
            // (follow-up F19.5: the wait nodes).
            let mut at = n;
            for _ in 0..f.nodes.len() {
                let Some(&(a, _)) = f.cfg_edge.iter().find(|&&(a, b)| {
                    b == at && matches!(kind(a).as_deref(), Some("call" | "call task"))
                }) else {
                    break;
                };
                at = a;
                if kind(a).as_deref() == Some("call") {
                    return (t, a);
                }
            }
            (t, n)
        })
        .collect();
    f.joined_at = moved;
}

/// The task check (follow-up F19.3): the facts of the generator end the
/// task of a callee that can fail before its `join` at `Ret`, so the abort
/// path keeps it running, and the run fails only with the data race of the
/// memory oracle. With the `joined_at` at `Main` (the facts before the fix
/// of E-1), the fact oracle fails when the run leaves `Main` on the abort
/// edge.
#[test]
fn a_task_that_joined_at_ends_must_be_joined_when_the_run_leaves_the_node() {
    let c = check(JOIN_LATE);
    assert!(
        c.diags
            .iter()
            .any(|d| d.code == weft_syntax::diag::Code::W0405),
        "{:?}",
        c.codes()
    );
    let m = match run_main_with_facts(&c, &opts(), |_| {}) {
        Ok(_) => panic!("the run of the race passes"),
        Err(e) => e.message,
    };
    assert!(!m.contains("fact oracle"), "{m}");
    let m = match run_main_with_facts(&c, &opts(), joins_at_main) {
        Ok(_) => panic!("the run of the race passes"),
        Err(e) => e.message,
    };
    assert!(m.starts_with("fact oracle (task end)"), "{m}");
    assert!(m.contains("`wait`"), "{m}");
}

/// The probes of E-1: each bad program `e*_b.wf` of
/// `tests/gate/probes/fixes/e1` with the facts before the fix (the
/// `joined_at` of a call at `Main`) fails the task check; each clean twin
/// (there and in `crates/weft-check/tests/data/tasks/e1_twins`) and each
/// probe with the facts of the generator passes it.
#[test]
fn the_probes_of_e1_pass_the_task_check_and_fail_it_with_the_old_facts() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR"));
    let mut files = programs(&root.join("../../tests/gate/probes/fixes/e1"));
    files.extend(programs(
        &root.join("../weft-check/tests/data/tasks/e1_twins"),
    ));
    assert!(files.len() >= 30, "{}", files.len());
    let mut bad = 0;
    for p in files {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{name}: {:?}", failure(&r));
        // `e08`, `e13`: the handle of turn 0 is lost at the head of the
        // loop (the clause that ends the callee loses it, R2-2), so no call
        // ends the task, and the edit moves nothing.
        let looped = name.starts_with("e08") || name.starts_with("e13");
        if name.starts_with('e') && name.ends_with("_b.wf") && !looped {
            let m = match run_main_with_facts(&c, &opts(), joins_at_main) {
                Ok(_) => String::new(),
                Err(e) => e.message,
            };
            assert!(m.starts_with("fact oracle (task end)"), "{name}: {m}");
            bad += 1;
        }
    }
    assert!(bad >= 10, "{bad}");
}

/// Removes the starts of each task of a call before its `Ret` or task nodes
/// (a `spawned_at` at the `Main` node of a call, or at a node with an edge
/// into it): the facts of the hole R2-1 before the fix (the task of a late
/// run starts at `Ret` only, or the task of a callee at its task node only).
fn late_starts(f: &mut FnFacts) {
    let kind = |n: weft_facts::NodeId| f.nodes.get(n.index()).map_or("", |x| x.kind.as_str());
    let mains: Vec<weft_facts::NodeId> = (0..f.nodes.len())
        .map(|i| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .filter(|&n| kind(n) == "call")
        .collect();
    let late: Vec<weft_facts::TaskId> = f
        .spawned_at
        .iter()
        .filter(|&&(_, n)| kind(n) == "call ret" || kind(n) == "call task")
        .map(|&(t, _)| t)
        .collect();
    let before = |n: weft_facts::NodeId| {
        mains.contains(&n)
            || f.cfg_edge
                .iter()
                .any(|&(a, b)| a == n && mains.contains(&b))
    };
    let kept: Vec<(weft_facts::TaskId, weft_facts::NodeId)> = f
        .spawned_at
        .iter()
        .copied()
        .filter(|&(t, n)| !(late.contains(&t) && before(n)))
        .collect();
    f.spawned_at = kept;
}

/// The task start check (follow-up F19.4, R2-5): a clause of a local
/// handler runs while a task that the call started can run, so the task
/// must be active at the node that runs the clause, or a task of the wait
/// nodes of the call must stand for it (follow-up F19.5). With the facts of
/// the generator, the run of each probe of R2-1 fails only with the data
/// race of the memory oracle. With the starts of the task at `Ret` or at
/// its task node only, and no task of the wait nodes (the facts before the
/// fix), the fact oracle fails when the clause runs.
#[test]
fn a_task_that_runs_with_a_clause_must_be_active_at_its_node() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/e1");
    let mut n = 0;
    for p in programs(&dir) {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        if !name.starts_with("r1_") || !name.ends_with("_b.wf") {
            continue;
        }
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{name}: {:?}", failure(&r));
        let m = match run_main_with_facts(&c, &opts(), |f| {
            late_starts(f);
            no_wait_tasks(f);
        }) {
            Ok(_) => String::new(),
            Err(e) => e.message,
        };
        assert!(m.starts_with("fact oracle (task start)"), "{name}: {m}");
        n += 1;
    }
    assert!(n >= 7, "{n}");
}

/// Removes the starts of the tasks of the wait nodes of the calls (a task
/// that starts at a task node and ends at the next one, follow-up F19.5):
/// the facts of the holes R3-1 and R3-2 before the fix (no task of the call
/// stands for a task of a callee while a clause of the call runs).
fn no_wait_tasks(f: &mut FnFacts) {
    let kind = |n: weft_facts::NodeId| f.nodes.get(n.index()).map_or("", |x| x.kind.as_str());
    let wait = |t: weft_facts::TaskId, s: weft_facts::NodeId| {
        kind(s) == "call task"
            && f.joined_at
                .iter()
                .any(|&(u, c)| u == t && f.cfg_edge.contains(&(s, c)) && kind(c) == "call task")
    };
    let kept: Vec<(weft_facts::TaskId, weft_facts::NodeId)> = f
        .spawned_at
        .iter()
        .copied()
        .filter(|&(t, s)| !wait(t, s))
        .collect();
    f.spawned_at = kept;
}

/// The task start check for the tasks of a callee (follow-up F19.5, R3-6):
/// a clause of a local handler runs while a task of a callee (or a task
/// that a callee of the scope function starts) can run, so the call must
/// have a task that stands for it. Each probe of R3-1 and R3-2 runs with no
/// failure of the fact oracle (the bad probes fail with the data race of the
/// memory oracle). With no task at the task nodes of the calls (the facts
/// before the fix), the fact oracle fails on each bad probe when the clause
/// runs.
#[test]
fn a_task_of_a_callee_that_runs_with_a_clause_must_have_a_task_of_the_call() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/f195");
    let mut n = 0;
    for p in programs(&dir) {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        if !name.starts_with('w') {
            continue;
        }
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{name}: {:?}", failure(&r));
        if name.ends_with("_b.wf") {
            let m = match run_main_with_facts(&c, &opts(), no_wait_tasks) {
                Ok(_) => String::new(),
                Err(e) => e.message,
            };
            assert!(m.starts_with("fact oracle (task start)"), "{name}: {m}");
            n += 1;
        }
    }
    assert!(n >= 13, "{n}");
}

/// The source of probe `name` of `tests/gate/probes/fixes/r0kc2`.
fn r0kc2(name: &str) -> String {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0kc2")
        .join(name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// The `Copy` nodes of `f` (stage F16, R0k-c2).
fn copy_nodes(f: &FnFacts) -> Vec<weft_facts::NodeId> {
    f.nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| n.kind.ends_with(" copy"))
        .map(|(i, _)| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .collect()
}

/// A4 of re-entries (stage R0k-c2), the first mutation: facts whose
/// re-entry state takes the state at the end of the function for the places
/// that the copied frames own (no `rebound_at` at the `Copy` nodes). In
/// `m3_run_local_after_handle` the second copy of the clause reads a
/// reference into its own copy of the vector of `run`: the oracle fails at
/// the copy.
#[test]
fn a_copy_node_that_does_not_bind_an_owned_reference_again_fails_a4() {
    let m = broken(&r0kc2("m3_run_local_after_handle.wf"), |f| {
        let copies = copy_nodes(f);
        f.rebound_at.retain(|(_, n)| !copies.contains(n));
    });
    assert!(
        m.starts_with("summary oracle (A4)") && m.contains("does not bind it again"),
        "{m}"
    );
}

/// A4 of re-entries (stage R0k-c2), the second mutation: facts whose
/// re-entry state takes the state at the row for the shared places (a
/// `rebound_at` of each variable with a place at the `Copy` nodes). In
/// `fixes/r0kc2c/p27_op_arg_main_bad` the handled body of `Pick` clears the
/// vector of `main`, which the copies share, after the clause of `Pick`
/// takes a reference into it across `choose`: the oracle fails at the second
/// copy, before the read of the freed cell. With the facts as the generator
/// gives them (the `ir` pipeline rejects the program: W0301), the run
/// reaches the read and the memory oracle finds it. `m7_rc_shared` (the
/// first probe of this test; pending from stage R0k-c2 fix 1 to plan stage
/// R0z Z2) has the same result.
#[test]
fn a_copy_node_that_binds_a_shared_reference_again_fails_a4() {
    for src in [r0kc2c("p27_op_arg_main_bad.wf"), r0kc2("m7_rc_shared.wf")] {
        let c = check(&src);
        assert!((!c.ok() && !c.refused()), "{src}: {:?}", c.diags);
        let m = match run_main_with_facts(&c, &opts(), |_| {}) {
            Ok(_) => panic!("{src}: the fault does not show"),
            Err(e) => e.message,
        };
        assert!(m.contains("freed cell") && !m.contains("A4"), "{src}: {m}");
        let m = match run_main_with_facts(&c, &opts(), |f| {
            let copies = copy_nodes(f);
            let vars: Vec<weft_facts::VarId> = f.points_into.iter().map(|(v, _)| *v).collect();
            for &n in &copies {
                for &v in &vars {
                    f.rebound_at.push((v, n));
                }
            }
        }) {
            Ok(_) => panic!("{src}: the broken facts pass"),
            Err(e) => e.message,
        };
        assert!(
            m.starts_with("summary oracle (A4)") && m.contains("binds it again"),
            "{src}: {m}"
        );
    }
}

/// The source of probe `name` of `tests/gate/probes/fixes/r0kc2c`.
fn r0kc2c(name: &str) -> String {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0kc2c")
        .join(name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// Removes the places of the shadow variables of the variables `r`
/// (`handlers::arg_shadow_name`): the facts before the fix.
fn no_arg_shadows(f: &mut FnFacts) {
    let name = weft_sema::factgen::handlers::arg_shadow_name("r");
    let w: Vec<weft_facts::VarId> = f
        .vars
        .iter()
        .enumerate()
        .filter(|(_, v)| v.name == name)
        .map(|(i, _)| weft_facts::VarId(u32::try_from(i).unwrap()))
        .collect();
    f.points_into.retain(|(v, _)| !w.contains(v));
}

/// A4 of re-entries (stage R0k-c2 fix 1), the third mutation: facts in
/// which the shadow variable of a reference parameter of a clause does not
/// point into the places of its argument (the facts before the fix). In
/// `p30_c8_op_arg_between_bad` the clause of `Ask` holds its parameter `r`
/// (a reference into the vector `v`) across `pick`, and the clause of
/// `Pick` clears `v` between its two resumes. In `n05_two_runs_rebind_bad`
/// the handled body clears `v` after the first run of the clause and runs
/// it again with a reference into `w`. With these facts no variable of `r`
/// is invalid at the `Copy` node: the oracle fails at the later copy,
/// before the read of the freed cell. With the facts as the generator gives
/// them (the `ir` pipeline rejects the program: W0301), the run reaches the
/// read and the memory oracle finds it.
#[test]
fn a_clause_parameter_that_stays_valid_at_the_copy_after_a_free_fails_a4() {
    for name in ["p30_c8_op_arg_between_bad.wf", "n05_two_runs_rebind_bad.wf"] {
        let c = check(&r0kc2c(name));
        assert!((!c.ok() && !c.refused()), "{name}: {:?}", c.diags);
        let m = match run_main_with_facts(&c, &opts(), |_| {}) {
            Ok(_) => panic!("{name}: the fault does not show"),
            Err(e) => e.message,
        };
        assert!(m.contains("freed cell") && !m.contains("A4"), "{name}: {m}");
        let m = match run_main_with_facts(&c, &opts(), no_arg_shadows) {
            Ok(_) => panic!("{name}: the broken facts pass"),
            Err(e) => e.message,
        };
        assert!(
            m.starts_with("summary oracle (A4)") && m.contains("not invalid"),
            "{name}: {m}"
        );
    }
}

/// The source of probe `name` of `tests/gate/probes/fixes/r0z2` (plan
/// stage R0z Z2).
fn r0z2(name: &str) -> String {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0z2")
        .join(name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// The variables of `f` whose name starts with `start`.
fn vars_named(f: &FnFacts, start: &str) -> Vec<weft_facts::VarId> {
    f.vars
        .iter()
        .enumerate()
        .filter(|(_, v)| v.name.starts_with(start))
        .map(|(i, _)| weft_facts::VarId(u32::try_from(i).unwrap()))
        .collect()
}

/// Removes the places in the `rc` groups of the variables `name` (plan
/// stage R0z Z2, fix 1: they point into the places of a shadow root of
/// each group, a root of kind `Arg` with the name of the group).
fn no_group_places(f: &mut FnFacts, name: &str) {
    let vs = vars_named(f, name);
    let groups: Vec<String> = f
        .roots
        .iter()
        .filter(|r| r.kind == weft_facts::RootKind::Group)
        .map(|r| r.name.clone())
        .collect();
    let shadow: Vec<bool> = f
        .places
        .iter()
        .map(|p| {
            let r = &f.roots[p.root.index()];
            (r.kind == weft_facts::RootKind::Arg && groups.contains(&r.name))
                || r.kind == weft_facts::RootKind::Group
        })
        .collect();
    f.points_into
        .retain(|(v, q)| !(vs.contains(v) && shadow.get(q.index()).copied().unwrap_or(false)));
}

/// Removes the places in an `rc` group of the variables "the copy of the
/// frame" of the calls (plan stage R0z Z2): the facts before the stage.
fn no_copy_groups(f: &mut FnFacts) {
    no_group_places(f, "copy of the frame that");
}

/// Removes the places of the variables "the frame that `f` runs while it
/// waits" (plan stage R0z Z2, fix 1): the facts of the first build of the
/// stage.
fn no_wait_groups(f: &mut FnFacts) {
    no_group_places(f, "frame that `");
}

/// Removes the places of the shadow variables of the `rc` group parts
/// (`handlers::rc_shadow_name`, plan stage R0z Z2).
fn no_rc_shadows(f: &mut FnFacts) {
    let w = vars_named(f, weft_sema::factgen::handlers::RC_SHADOW);
    f.points_into.retain(|(v, _)| !w.contains(v));
}

/// A4 of the copies of frames (plan stage R0z Z2), the first mutation:
/// facts in which the variable "the copy of the frame" of a call does not
/// point into the `rc` groups that the call reaches (the facts before the
/// stage). In each probe a copied frame holds a reference into the `rc`
/// object of `main` across the row `choose`, and the clause of `main` clears
/// the object through another handle between its two resumes. With these
/// facts the `Copy` node of the call uses no variable that points into the
/// object: the oracle fails when the copy goes on, before the read of the
/// freed cell. With the facts as the generator gives them (the `ir`
/// pipeline rejects the program: W0301 in `main`), the run reaches the read
/// and the memory oracle finds it. A4 of copies names the target of a
/// reference of the frame of the callee in the facts of `main` through the
/// arguments of the call. It does not check a handle that comes from an
/// operation (`z05_op_handle_bad`) or a reference of a handled body of the
/// callee (`fixes/r0kc2c/n18_rc_handled_frame_bad`).
#[test]
fn a_copy_of_a_frame_with_no_place_in_the_rc_groups_of_the_call_fails_a4() {
    for src in [
        r0z2("z01_root_between_bad.wf"),
        r0z2("z02_root_moved_bad.wf"),
    ] {
        let c = check(&src);
        assert!((!c.ok() && !c.refused()), "{src}: {:?}", c.diags);
        let m = match run_main_with_facts(&c, &opts(), |_| {}) {
            Ok(_) => panic!("{src}: the fault does not show"),
            Err(e) => e.message,
        };
        assert!(m.contains("freed cell") && !m.contains("A4"), "{src}: {m}");
        let m = match run_main_with_facts(&c, &opts(), no_copy_groups) {
            Ok(_) => panic!("{src}: the broken facts pass"),
            Err(e) => e.message,
        };
        assert!(
            m.starts_with("summary oracle (A4)")
                && m.contains("uses no variable that points there"),
            "{src}: {m}"
        );
    }
}

/// A4 of copies (plan stage R0z Z2, fix 1), the third mutation: facts with
/// no places for the variable "the frame that `run` runs while it waits".
/// In `z06_own_clear_first_bad` `run` owns a handle and holds a reference
/// through it across the row `choose`; the clause of `main` clears the
/// object before its first resume. With these facts no variable of `main`
/// that points into the object is invalid at the `Copy` node of the call or
/// at the `Ret` node after it: the oracle fails when the frame goes on,
/// before the read of the freed cell. With the facts as the generator gives
/// them (W0301 at the call in `main`), the run reaches the read.
#[test]
fn a_frame_that_waits_over_a_change_of_its_group_needs_an_invalid_variable() {
    let c = check(&r0z2("z06_own_clear_first_bad.wf"));
    assert!((!c.ok() && !c.refused()), "{:?}", c.diags);
    let m = match run_main_with_facts(&c, &opts(), |_| {}) {
        Ok(_) => panic!("the fault does not show"),
        Err(e) => e.message,
    };
    assert!(m.contains("freed cell") && !m.contains("A4"), "{m}");
    let m = match run_main_with_facts(&c, &opts(), no_wait_groups) {
        Ok(_) => panic!("the broken facts pass"),
        Err(e) => e.message,
    };
    assert!(
        m.starts_with("summary oracle (A4)")
            && m.contains("no variable that points there is invalid"),
        "{m}"
    );
}

/// Removes the changes of the shadow roots of the `rc` groups at the
/// `Post` nodes of the handlers (the shadow roots of the variables "the
/// copy of the frame": a root of kind `Arg` with the name of a group).
fn no_post_group_changes(f: &mut FnFacts) {
    let groups: Vec<String> = f
        .roots
        .iter()
        .filter(|r| r.kind == weft_facts::RootKind::Group)
        .map(|r| r.name.clone())
        .collect();
    let shadow: Vec<bool> = f
        .places
        .iter()
        .map(|p| {
            let r = &f.roots[p.root.index()];
            r.kind == weft_facts::RootKind::Arg && groups.contains(&r.name)
        })
        .collect();
    let post: Vec<bool> = f.nodes.iter().map(|n| n.kind == "handle post").collect();
    let keep = |n: weft_facts::NodeId, q: weft_facts::PlaceId| {
        !(post.get(n.index()).copied().unwrap_or(false)
            && shadow.get(q.index()).copied().unwrap_or(false))
    };
    f.mutates_at.retain(|&(n, q)| keep(n, q));
    f.lends_mut.retain(|&(n, q)| keep(n, q));
    f.releases_at.retain(|&(n, q)| keep(n, q));
}

/// A4 of copies (plan stage R0z Z2, fix 2), the fourth mutation: facts in
/// which no change at a `Post` node reaches the variable "the copy of the
/// frame" (the filter of fix 1 at each `Post` node). In
/// `z20_outer_multi_plain_inner_bad` the clause of the inner handler
/// `Choice` (a plain operation) clears the object after its `resume`, and
/// then the outer `multi` handler `Pick` resumes a copy of the frame of
/// `run` again, which reads the reference. In `z21_nested_after_last_own_bad` `run` waits at
/// `choose` two times, so the clause of the inner run clears the object
/// before the second `resume` of the outer run. In `z31_body_perform_after_bad`
/// and `z32_body_two_calls_bad` (fix 3) the handled body performs `choose`
/// again after the call (or calls `run` again): that run of the clause clears
/// the object after its last `resume`, and then the first run of the clause
/// resumes a copy of the frame of `run` again. With these facts no variable
/// of `main` that points into the object is invalid at the `Copy` node: the
/// oracle fails when the copy goes on, before the read of the freed cell.
#[test]
fn a_change_of_a_clause_after_its_last_resume_before_another_copy_fails_a4() {
    for name in [
        "z20_outer_multi_plain_inner_bad.wf",
        "z21_nested_after_last_own_bad.wf",
        "z31_body_perform_after_bad.wf",
        "z32_body_two_calls_bad.wf",
    ] {
        let c = check(&r0z2(name));
        assert!((!c.ok() && !c.refused()), "{name}: {:?}", c.diags);
        let m = match run_main_with_facts(&c, &opts(), |_| {}) {
            Ok(_) => panic!("{name}: the fault does not show"),
            Err(e) => e.message,
        };
        assert!(m.contains("freed cell") && !m.contains("A4"), "{name}: {m}");
        let m = match run_main_with_facts(&c, &opts(), no_post_group_changes) {
            Ok(_) => panic!("{name}: the broken facts pass"),
            Err(e) => e.message,
        };
        assert!(m.starts_with("summary oracle (A4)"), "{name}: {m}");
    }
}

/// A4 of re-entries (plan stage R0z Z2), the second mutation: facts in
/// which the shadow variable of the group part of a reference through a
/// copied `Rc` handle points into no place. The `Copy` node binds the
/// reference again (the copy holds its own copy of the handle), so with
/// these facts no variable keeps the state of the shared object. In
/// `z03_root_handle_bad` (the frame of a function) and in
/// `fixes/r0kc2c/p04_struct_rc_field_bad` (a clause frame) the first run
/// clears the object after the row: the oracle fails at the later copy,
/// before the read of the freed cell.
#[test]
fn a_reference_through_a_copied_handle_with_no_shadow_of_its_group_fails_a4() {
    for src in [
        r0z2("z03_root_handle_bad.wf"),
        r0kc2c("p04_struct_rc_field_bad.wf"),
    ] {
        let c = check(&src);
        assert!((!c.ok() && !c.refused()), "{src}: {:?}", c.diags);
        let m = match run_main_with_facts(&c, &opts(), |_| {}) {
            Ok(_) => panic!("{src}: the fault does not show"),
            Err(e) => e.message,
        };
        assert!(m.contains("freed cell") && !m.contains("A4"), "{src}: {m}");
        let m = match run_main_with_facts(&c, &opts(), no_rc_shadows) {
            Ok(_) => panic!("{src}: the broken facts pass"),
            Err(e) => e.message,
        };
        assert!(
            m.starts_with("summary oracle (A4)") && m.contains("binds it again"),
            "{src}: {m}"
        );
    }
}

/// Each probe of plan stage R0z Z2 (`fixes/r0z2`) that the `ir` pipeline
/// accepts runs with no failure of the fact oracle (`z04_copy_writes_ok`:
/// an A4 failure before the stage).
#[test]
fn the_probes_of_the_rc_groups_of_a_copied_frame_pass_the_fact_oracle() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0z2");
    let mut n = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
        n += 1;
    }
    assert!(n >= 5, "{n}");
}

/// Each probe of stage R0k-c2 (`fixes/r0kc2`, `fixes/r0kc2b`, `fixes/r0kc2c`) and of plan
/// stage R0z Z7 (`fixes/r0z7`: the rows of a clause that only the analysis finds) that the
/// `ir` pipeline accepts runs with no failure of the fact oracle, and A4 of re-entries
/// checks the references of the copied frames.
#[test]
fn the_probes_of_the_reentry_of_a_clause_pass_the_fact_oracle() {
    let mut checked = 0;
    for d in ["r0kc2", "r0kc2b", "r0kc2c", "r0z7"] {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/gate/probes/fixes")
            .join(d);
        for p in programs(&dir) {
            let src = fs::read_to_string(&p).unwrap();
            let c = check(&src);
            if !c.ok() {
                continue;
            }
            let r = run_main(&c, &opts());
            assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
            checked += r.map_or(0, |o| o.fact_oracle.map_or(0, |f| f.reentry));
        }
    }
    assert!(checked > 0, "{checked}");
}

/// The text of the probe `name` of `fixes/r0kb1` (plan stage R0k-b1').
fn r0kb1(name: &str) -> String {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0kb1")
        .join(name);
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// A5 of a copy region (plan stage R0k-b1'), the mutation. In
/// `n01_nested_run_ok` the closure `c` is made in the handled body of H and
/// runs in the handled body of H2, an inner handler of the same effect. In
/// `n06_row_value_ok` the closure `r` is made where no local handler handles
/// `Reg` and runs in the handled body of a local `Reg` handler. The copy of
/// the closure body runs with the handlers of the closure value, as in the
/// program. With the mutation `site_henv_in_copies` the copy runs with the
/// handlers of the run node: the operation goes to the inner handler, whose
/// clause runs from a node whose facts name the capability of H (n01), or
/// send the effect past the function (n06). A5 fails there.
#[test]
fn a_copy_region_that_runs_with_the_handlers_of_the_run_node_fails_a5() {
    for name in ["n01_nested_run_ok.wf", "n06_row_value_ok.wf"] {
        let c = check(&r0kb1(name));
        assert!(c.ok(), "{name}: {:?}", c.diags);
        let r = run_main(&c, &opts());
        assert!(r.is_ok(), "{name}: {:?}", r.err().map(|e| e.message));
        let site = RunOptions {
            site_henv_in_copies: true,
            ..opts()
        };
        let m = match run_main(&c, &site) {
            Ok(_) => panic!("{name}: the copy with the handlers of the run node passes"),
            Err(e) => e.message,
        };
        assert!(m.starts_with("clause oracle (A5)"), "{name}: {m}");
    }
}

/// Each probe of `fixes/r0kb1` and `fixes/r0k3` (plan stage R0k-b1') and of
/// `fixes/r0kb2` (plan stage R0k-b2) that the `ir` pipeline accepts runs with
/// no failure of the fact oracle, on the program with the copy regions.
#[test]
fn the_probes_of_the_copy_regions_pass_the_fact_oracle() {
    let mut checked = 0;
    for d in ["r0kb1", "r0k3", "r0kb2", "r0z6", "r0kc", "r0z4"] {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/gate/probes/fixes")
            .join(d);
        for p in programs(&dir) {
            let src = fs::read_to_string(&p).unwrap();
            let c = check(&src);
            if !c.ok() {
                continue;
            }
            let r = run_main(&c, &opts());
            let m = r
                .as_ref()
                .err()
                .map(|e| e.message.clone())
                .unwrap_or_default();
            assert!(
                failure(&r).is_none() && !m.starts_with("clause oracle"),
                "{}: {m}",
                p.display()
            );
            checked += 1;
        }
    }
    assert!(checked >= 8, "{checked}");
}

/// Each probe of plan stage R0z Z8 (`fixes/r0z8`: a closure of a clause that
/// performs to the outer handler, the strong update after a `multi` resume, a
/// closure body that runs a closure of its maker) that the `ir` pipeline
/// accepts runs with no failure of the fact oracle.
#[test]
fn the_probes_of_the_handler_environment_leftovers_pass_the_fact_oracle() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0z8");
    let mut checked = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        let m = r
            .as_ref()
            .err()
            .map(|e| e.message.clone())
            .unwrap_or_default();
        assert!(
            failure(&r).is_none() && !m.starts_with("clause oracle"),
            "{}: {m}",
            p.display()
        );
        checked += 1;
    }
    assert!(checked >= 20, "{checked}");
}

/// Each probe of plan stage R0z Z9b (`fixes/r0z9b`: a spawn in a closure, a
/// task or a clause on the scope of the body around it) that the `ir`
/// pipeline accepts runs with no failure of the fact oracle. The run at the
/// spawn node applies each value that the task can run.
#[test]
fn the_probes_of_the_window_of_an_outer_scope_pass_the_fact_oracle() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0z9b");
    let mut checked = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        let m = r
            .as_ref()
            .err()
            .map(|e| e.message.clone())
            .unwrap_or_default();
        assert!(
            failure(&r).is_none() && !m.starts_with("clause oracle"),
            "{}: {m}",
            p.display()
        );
        checked += 1;
    }
    assert!(checked >= 10, "{checked}");
}

/// Each probe of plan stage R0z Z9a (`fixes/r0z9a`: a task that runs a value
/// more than once) that the `ir` pipeline accepts runs with no failure of
/// the fact oracle, with the task cover of a spawn with a second node
/// of the run.
#[test]
fn the_probes_of_a_task_that_runs_a_value_again_pass_the_fact_oracle() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0z9a");
    let mut checked = 0;
    let mut tasks = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        let m = r
            .as_ref()
            .err()
            .map(|e| e.message.clone())
            .unwrap_or_default();
        assert!(
            failure(&r).is_none() && !m.starts_with("clause oracle"),
            "{}: {m}",
            p.display()
        );
        if let Ok(o) = &r {
            tasks += o.fact_oracle.as_ref().map_or(0, |f| f.task);
        }
        checked += 1;
    }
    assert!(checked >= 10, "{checked}");
    assert!(tasks > 0, "the task cover checks nothing");
}

/// A program whose task runs a closure two times: the closure pushes into
/// `v`, a local of `main` (plan stage R0z Z9a).
const AGAIN: &str = "fn twice(f: fn()) { f(); f() }\n\
    fn main() {\n\
    let v = Vec.new()\n\
    let f = || v.push(1)\n\
    scope { s =>\n\
    s.spawn(|| twice(f))\n\
    }\n\
    print(v.len())\n\
    }\n";

/// The facts with no writes of the tasks and no changes at the nodes of the
/// spawns: the task cover has nothing that covers the push of the task.
fn no_task_writes(f: &mut FnFacts) {
    let spawn: Vec<weft_facts::NodeId> = (0..f.nodes.len())
        .filter(|&i| matches!(f.nodes[i].kind.as_str(), "spawn" | "spawn task"))
        .map(|i| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .collect();
    f.task_writes.clear();
    f.mutates_at.retain(|(n, _)| !spawn.contains(n));
    f.lends_mut.retain(|(n, _)| !spawn.contains(n));
}

/// The task cover (plan stage R0z Z9a): a task whose spawn has a second
/// node of the run writes a place of the frame of the spawn, so the writes
/// of the task or the changes of the nodes of the spawn must cover it.
#[test]
fn a_missing_task_write_of_a_second_run_fails_the_task_cover() {
    let m = broken(AGAIN, no_task_writes);
    assert!(m.starts_with("fact oracle (task cover)"), "{m}");
}

/// Each probe of plan stage R0z Z9c-B (`fixes/r0z9cb`: the capture slots of
/// a call) that the `ir` pipeline accepts runs with no failure of the fact
/// oracle, with the task cover of the late slots, and so do the rows of the
/// census that the stage brings into scope.
#[test]
fn the_probes_of_the_capture_slots_pass_the_fact_oracle() {
    let probes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    let mut paths = programs(&probes.join("r0z9cb"));
    for row in [
        "r0j/j04_value_ok.wf",
        "r0kd2/s3_nested_closure_ok.wf",
        "r0z9a/e09_closure_body_ok.wf",
    ] {
        paths.push(probes.join(row));
    }
    let mut checked = 0;
    let mut tasks = 0;
    for p in paths {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        let m = r
            .as_ref()
            .err()
            .map(|e| e.message.clone())
            .unwrap_or_default();
        assert!(failure(&r).is_none(), "{}: {m}", p.display());
        if let Ok(o) = &r {
            tasks += o.fact_oracle.as_ref().map_or(0, |f| f.task);
        }
        checked += 1;
    }
    assert!(checked >= 7, "{checked}");
    assert!(tasks > 0, "the task cover checks nothing");
}

/// A program whose closure `f` spawns its capture `g`, which changes `c.k`,
/// a place of `main` (plan stage R0z Z9c-B): the call of `f` has a late
/// slot.
const LATE: &str = "struct C { k: u64 }\n\
    fn main() / async {\n\
    let c = C { k: 0 }\n\
    let g = || c.k += 1\n\
    let f = || scope { s => s.spawn(g); () }\n\
    f()\n\
    f()\n\
    print(c.k)\n\
    }\n";

/// The facts with no writes of the tasks of the late slots and no changes
/// at the nodes of the calls: the task cover has nothing that covers the
/// change of the task.
fn no_late_writes(f: &mut FnFacts) {
    let call: Vec<weft_facts::NodeId> = (0..f.nodes.len())
        .filter(|&i| f.nodes[i].kind.starts_with("call"))
        .map(|i| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .collect();
    let late: Vec<weft_facts::TaskId> = f
        .spawned_at
        .iter()
        .filter(|(_, n)| f.nodes[n.index()].kind == weft_sema::factgen::nodes::LATE_KIND)
        .map(|(t, _)| *t)
        .collect();
    f.task_writes.retain(|(t, _)| !late.contains(t));
    f.mutates_at.retain(|(n, _)| !call.contains(n));
    f.lends_mut.retain(|(n, _)| !call.contains(n));
}

/// The task cover of a late slot (plan stage R0z Z9c-B): the task of the
/// capture writes a place of the frame of the call, so the writes of the
/// tasks of the late slots or the changes of the nodes of the call must
/// cover it.
#[test]
fn a_missing_task_write_of_a_late_slot_fails_the_task_cover() {
    let m = broken(LATE, no_late_writes);
    assert!(m.starts_with("fact oracle (task cover)"), "{m}");
}

/// The closure identity of a copy region (plan stage R0k-b2), the mutation.
/// A copy replaces the run by the body of one closure, so the facts of the
/// region hold only for a run of that closure: at the entry of the region
/// the fact oracle checks that the closure value runs the code of the
/// copied closure. In `e01_callee_capture_ok` and `e04_field_ok` the copy
/// reads a capture through the environment local of the region. With the
/// mutation `wrong_closure_in_copies` each region names another closure,
/// and the check fails.
#[test]
fn a_copy_region_that_names_another_closure_fails_the_fact_oracle() {
    for name in ["e01_callee_capture_ok.wf", "e04_field_ok.wf"] {
        let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/gate/probes/fixes/r0kb2")
            .join(name);
        let c = check(&fs::read_to_string(&p).unwrap());
        assert!(c.ok(), "{name}: {:?}", c.diags);
        let r = run_main(&c, &opts());
        assert!(r.is_ok(), "{name}: {:?}", r.err().map(|e| e.message));
        let wrong = RunOptions {
            wrong_closure_in_copies: true,
            ..opts()
        };
        let m = match run_main(&c, &wrong) {
            Ok(_) => panic!("{name}: a region that names another closure passes"),
            Err(e) => e.message,
        };
        assert!(m.starts_with("fact oracle (copy)"), "{name}: {m}");
    }
}

/// The probes of plan stage R0z Z3b (`fixes/r0z3b` and rows 47 and 48 of the
/// census): each clean program in scope passes the fact oracle, with one
/// worker and with four.
#[test]
fn the_slot_probes_pass_the_fact_oracle() {
    let fixes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    let mut paths = programs(&fixes.join("r0z3b"));
    paths.push(fixes.join("r0kb2/a02_vec_same_id_ok.wf"));
    let mut checked = 0;
    for p in paths {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() || !src.contains("fn main") {
            continue;
        }
        for workers in [1, 4] {
            let o = RunOptions { workers, ..opts() };
            let r = run_main(&c, &o);
            assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
        }
        checked += 1;
    }
    assert!(checked >= 12, "{checked}");
}

/// The closure identity of a slot region (plan stage R0z Z3b), the mutation.
/// With `wrong_closure_in_copies` each region names another closure, and the
/// check at the entry of the region fails.
#[test]
fn a_slot_region_that_names_another_closure_fails_the_fact_oracle() {
    for (dir, name) in [
        ("r0kb2", "a02_vec_same_id_ok.wf"),
        ("r0z3b", "s01_one_push_ok.wf"),
    ] {
        let p = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/gate/probes/fixes")
            .join(dir)
            .join(name);
        let c = check(&fs::read_to_string(&p).unwrap());
        assert!(c.ok(), "{name}: {:?}", c.diags);
        let r = run_main(&c, &opts());
        assert!(r.is_ok(), "{name}: {:?}", r.err().map(|e| e.message));
        let wrong = RunOptions {
            wrong_closure_in_copies: true,
            ..opts()
        };
        let m = match run_main(&c, &wrong) {
            Ok(_) => panic!("{name}: a region that names another closure passes"),
            Err(e) => e.message,
        };
        assert!(m.starts_with("fact oracle (copy)"), "{name}: {m}");
    }
}

/// The dispatches of plan stage R0z Z6, the mutation: with
/// `wrong_arm_in_dispatch` the first two arms of each dispatch test the
/// closures of each other, so the run takes the arm of the other closure. The
/// check at the entry of the region of that arm fails, or, for an arm that the
/// facts find dead (the first arm of `t02_scope_body_ok`: the scope body gives
/// `k` its second value on each path), trace conformance fails: the facts have
/// no edge into that arm.
#[test]
fn a_dispatch_whose_arms_test_other_closures_fails_the_fact_oracle() {
    for name in ["t02_scope_body_ok.wf", "t06_two_paths_ok.wf"] {
        let p = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/gate/probes/fixes/r0z6")
            .join(name);
        let c = check(&fs::read_to_string(&p).unwrap());
        assert!(c.ok(), "{name}: {:?}", c.diags);
        let r = run_main(&c, &opts());
        assert!(r.is_ok(), "{name}: {:?}", r.err().map(|e| e.message));
        let wrong = RunOptions {
            wrong_arm_in_dispatch: true,
            ..opts()
        };
        let m = match run_main(&c, &wrong) {
            Ok(_) => panic!("{name}: a dispatch with swapped arms passes"),
            Err(e) => e.message,
        };
        assert!(
            m.starts_with("fact oracle") || m.starts_with("trace conformance"),
            "{name}: {m}"
        );
    }
}

/// Removes the `lends_mut` and `releases_at` facts at the `resume` nodes:
/// the region of the rest of the handled body.
fn no_resume_region(f: &mut FnFacts) {
    let resume: Vec<bool> = f.nodes.iter().map(|n| n.kind == "resume").collect();
    let keep = |n: weft_facts::NodeId| !resume.get(n.index()).copied().unwrap_or(false);
    f.lends_mut.retain(|&(n, _)| keep(n));
    f.releases_at.retain(|&(n, _)| keep(n));
}

/// A4 at a kont region (plan stage R0z Z4), the mutation. The `Resume` of the
/// region is a terminator of the clause body, so the clause frame waits there
/// while the rest of the handled body runs, and A4 checks each reference of
/// the clause frame across the region. In `t06_clause_ref_ok` the parameter
/// `e` of the clause points into a local of the handled body, which the rest
/// frees. With no region at the `resume` nodes the oracle fails A4.
#[test]
fn a_kont_region_with_no_region_of_its_resume_fails_a4() {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0z4")
        .join("t06_clause_ref_ok.wf");
    let c = check(&fs::read_to_string(&p).unwrap());
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(r.is_ok(), "{:?}", r.err().map(|e| e.message));
    let m = match run_main_with_facts(&c, &opts(), no_resume_region) {
        Ok(_) => panic!("the facts with no region at the resume pass"),
        Err(e) => e.message,
    };
    assert!(m.contains("A4"), "{m}");
}

/// The probes of plan stage R0z Z9c-A (`fixes/r0z9c`: the values of the
/// interface that run with a task of a call slot). Each probe that the `ir`
/// pipeline accepts runs with no failure of the fact oracle, and the `with`
/// check checks runs of the probes.
#[test]
fn the_probes_of_the_with_of_slot_tasks_pass_the_fact_oracle() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0z9c");
    let mut checked = 0;
    let mut with = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), r.err());
        if let Ok(o) = &r {
            with += o.fact_oracle.as_ref().map_or(0, |f| f.with);
        }
        checked += 1;
    }
    assert!(checked >= 10, "{checked}");
    assert!(with > 0, "the `with` check checks nothing");
}

/// The `with` check (plan stage R0z Z9c-A, C7), the mutation: with
/// `no_slot_with` the summaries do not have the values of the interface
/// that the callee runs with a task of a call slot (as on main before C1).
/// In the bad probes these values run at the same time as the task, so the
/// check fails (`a10`, a clause run at the call, is not checked: the facts
/// do not have that form, review round 1 of Z9c-A). The memory oracle is off: the race of the probe would stop
/// the run first.
#[test]
fn a_summary_with_no_slot_with_fails_the_with_check() {
    for name in [
        "a01_item_with_param_bad.wf",
        "a04_item_two_tasks_bad.wf",
        "a12_same_param_twice_bad.wf",
    ] {
        let p = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/gate/probes/fixes/r0z9c")
            .join(name);
        let c = check(&fs::read_to_string(&p).unwrap());
        let plain = RunOptions {
            oracle: false,
            ..opts()
        };
        let r = run_main(&c, &plain);
        assert!(r.is_ok(), "{name}: {:?}", r.err().map(|e| e.message));
        let wrong = RunOptions {
            no_slot_with: true,
            ..plain
        };
        let m = match run_main(&c, &wrong) {
            Ok(_) => panic!("{name}: the summaries with no slot `with` pass"),
            Err(e) => e.message,
        };
        assert!(m.starts_with("fact oracle (with)"), "{name}: {m}");
    }
}

/// The probes of plan stage R0z Z4b (`fixes/r0z4b`: the runtime runs of
/// `sim.run` and `with_timeout`). Each probe that the `ir` pipeline checks
/// runs with no failure of the fact oracle (a bad probe can fault in the
/// memory oracle). A4 checks the clause frame at a runtime resume node: the
/// frame waits at its call while the block resumes (the hook in
/// `Machine::resume`), so the checks of A4 are not zero.
#[test]
fn the_probes_of_the_runtime_resumes_pass_the_fact_oracle() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0z4b");
    let mut checked = 0;
    let mut resume = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if c.refused() {
            continue;
        }
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
        if let Ok(o) = &r {
            resume += o.fact_oracle.as_ref().map_or(0, |f| f.resume);
        }
        checked += 1;
    }
    assert!(checked >= 20, "{checked}");
    assert!(
        resume > 0,
        "A4 checks no clause frame at a runtime resume node"
    );
}

/// Removes the `lends_mut` and `releases_at` facts at the runtime resume
/// nodes (plan stage R0z Z4b): the calls with a `resumes_at` row.
fn no_runtime_resume_region(f: &mut FnFacts) {
    let rt: Vec<bool> = f
        .nodes
        .iter()
        .enumerate()
        .map(|(i, n)| n.kind == "call" && f.resumes_at.iter().any(|(m, _)| m.index() == i))
        .collect();
    let keep = |n: weft_facts::NodeId| !rt.get(n.index()).copied().unwrap_or(false);
    f.lends_mut.retain(|&(n, _)| keep(n));
    f.releases_at.retain(|&(n, _)| keep(n));
}

/// A4 at a runtime resume node (plan stage R0z Z4b), the mutation. In
/// `t01_ref_rest_frees_ok` the parameter `r` of the clause points into a
/// local of the handled body, and the rest of the handled body frees it
/// while the clause frame waits at its call of `with_timeout`. With no
/// region at the call the oracle fails A4.
#[test]
fn a_runtime_resume_node_with_no_region_fails_a4() {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0z4b")
        .join("t01_ref_rest_frees_ok.wf");
    let c = check(&fs::read_to_string(&p).unwrap());
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(r.is_ok(), "{:?}", r.err().map(|e| e.message));
    let m = match run_main_with_facts(&c, &opts(), no_runtime_resume_region) {
        Ok(_) => panic!("the facts with no region at the runtime resume node pass"),
        Err(e) => e.message,
    };
    assert!(m.contains("A4"), "{m}");
}

/// The probes of plan stage R0z Z4 Part B (`fixes/r0z4pb`: a resume point in
/// a handled body inside the clause). Each probe that the `ir` pipeline checks
/// runs with no failure of the fact oracle (a bad probe can fault in the
/// memory oracle). A4 checks the frames from the handled body down to the
/// clause frame at such a `resume` (the hook in `Machine::resume`), so the
/// checks of A4 are not zero.
#[test]
fn the_probes_of_the_handled_resumes_pass_the_fact_oracle() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0z4pb");
    let mut checked = 0;
    let mut resume = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if c.refused() {
            continue;
        }
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
        if let Ok(o) = &r {
            resume += o.fact_oracle.as_ref().map_or(0, |f| f.resume);
        }
        checked += 1;
    }
    assert!(checked >= 30, "{checked}");
    assert!(
        resume > 0,
        "A4 checks no frame at a resume in a handled body"
    );
}

/// The programs of issue #94 (`fixes/r0zi94` and `tests/multi_captures`: a
/// closure value in a frame that a `multi` resume copies). After the fix a
/// copy reads and writes its own cells, so the heap events of a copy name
/// the cells of the copy, and a wait of a copied clause frame gets its hits
/// (A4). Each program that the `ir` pipeline checks runs with no failure of
/// the fact oracle (a bad program can fault in the memory oracle).
#[test]
fn the_programs_of_issue_94_pass_the_fact_oracle() {
    let mut checked = 0;
    for dir in [
        "../../tests/gate/probes/fixes/r0zi94",
        "tests/multi_captures",
    ] {
        for p in programs(&Path::new(env!("CARGO_MANIFEST_DIR")).join(dir)) {
            let src = fs::read_to_string(&p).unwrap();
            let c = check(&src);
            if c.refused() {
                continue;
            }
            for workers in [1, 4] {
                let o = RunOptions { workers, ..opts() };
                let r = run_main(&c, &o);
                assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
            }
            checked += 1;
        }
    }
    assert!(checked >= 30, "{checked}");
}

/// A4 at a resume point in a handled body inside the clause (plan stage R0z
/// Z4 Part B), the mutation. In `a02_param_after_ok` the parameter `r` of the
/// clause points into a local of the handled body, and the rest of the
/// handled body frees it while the clause frame waits below the nested
/// handled body. With no region at the `resume` nodes the oracle fails A4.
#[test]
fn a_resume_in_a_handled_body_with_no_region_fails_a4() {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0z4pb")
        .join("a02_param_after_ok.wf");
    let c = check(&fs::read_to_string(&p).unwrap());
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(r.is_ok(), "{:?}", r.err().map(|e| e.message));
    let m = match run_main_with_facts(&c, &opts(), no_resume_region) {
        Ok(_) => panic!("the facts with no region at the resume pass"),
        Err(e) => e.message,
    };
    assert!(m.contains("A4"), "{m}");
}

/// Removes the `resumes_at` facts at the nodes of kind `kind`.
fn no_resumes_at(f: &mut FnFacts, kind: &str) {
    let drop: Vec<bool> = f.nodes.iter().map(|n| n.kind == kind).collect();
    f.resumes_at
        .retain(|&(n, _)| !drop.get(n.index()).copied().unwrap_or(false));
}

/// Adds `resumes_at` at each `resume` node of the facts. The cap is the cap
/// of the first `resumes_at` fact that the facts already have. Facts with no
/// `resumes_at` fact do not change.
fn more_resumes_at(f: &mut FnFacts) {
    let Some(&(_, cap)) = f.resumes_at.first() else {
        return;
    };
    let extra: Vec<_> = f
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| n.kind == "resume")
        .map(|(i, _)| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .filter(|n| !f.resumes_at.iter().any(|&(m, _)| m == *n))
        .collect();
    assert!(!extra.is_empty(), "the facts have no `resume` node to mark");
    f.resumes_at.extend(extra.into_iter().map(|n| (n, cap)));
}

/// The hook of the fact oracle is strict in the other direction too (review
/// round 3 of plan stage R0z Z4 Part B). In `t01_ref_rest_frees_ok` the
/// `resume` is in the block of `with_timeout`. The frame of the block is not
/// a clause frame, and the IR has no record of a handled body there. With
/// `resumes_at` added at that `resume`, the oracle fails.
#[test]
fn resumes_at_with_no_record_fails_the_oracle() {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/r0z4b")
        .join("t01_ref_rest_frees_ok.wf");
    let c = check(&fs::read_to_string(&p).unwrap());
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(r.is_ok(), "{:?}", r.err().map(|e| e.message));
    let m = match run_main_with_facts(&c, &opts(), more_resumes_at) {
        Ok(_) => panic!("the facts with `resumes_at` at the resume and no record pass"),
        Err(e) => e.message,
    };
    assert!(
        m.contains("the IR has no record of a handled body there"),
        "{m}"
    );
}

/// The hook of the fact oracle is strict (review round 1 of plan stage R0z
/// Z4 Part B, N2): it keys on the records of the IR, not on the facts. A
/// `resume` in a handled body with a record (`Program::resume_handles`) and a
/// call with a record (`Program::resume_runs`, Z4b) need `resumes_at` in the
/// facts. With the `resumes_at` facts removed, the oracle fails at the
/// `resume` (before, it skipped the checks of the clause frame).
#[test]
fn a_record_with_no_resumes_at_fails_the_oracle() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    for (path, kind, text) in [
        (
            "r0z4pb/a02_param_after_ok.wf",
            "resume",
            "fact oracle (nested resume)",
        ),
        (
            "r0z4pb/a21_closure_inner_local_ok.wf",
            "resume",
            "fact oracle (nested resume)",
        ),
        (
            "r0z4b/t01_ref_rest_frees_ok.wf",
            "call",
            "fact oracle (runtime resume)",
        ),
    ] {
        let c = check(&fs::read_to_string(dir.join(path)).unwrap());
        assert!(c.ok(), "{path}: {:?}", c.diags);
        let r = run_main(&c, &opts());
        assert!(r.is_ok(), "{path}: {:?}", r.err().map(|e| e.message));
        let m = match run_main_with_facts(&c, &opts(), |f| no_resumes_at(f, kind)) {
            Ok(_) => panic!("{path}: the facts with no `resumes_at` pass"),
            Err(e) => e.message,
        };
        assert!(m.contains(text), "{path}: {m}");
    }
}

/// Each probe of plan stage R0z C16 (`fixes/r0zc16`: the copies of the
/// closure runs) that the `ir` pipeline accepts runs with no failure of the
/// fact oracle, and so does the clean row of the census that the stage
/// brings into scope (`c16_c2_nested_ok`). The fact oracle runs the program
/// of the view, with the closures that no code runs
/// (`weft_ir::Program::unrun`): the trap at the entry of their bodies does
/// not fire.
#[test]
fn the_probes_of_the_closure_runs_pass_the_fact_oracle() {
    let probes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    let mut paths = programs(&probes.join("r0zc16"));
    paths.push(probes.join("r0kb1/c16_c2_nested_ok.wf"));
    let (mut checked, mut unrun) = (0, 0);
    for p in paths {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        let m = r
            .as_ref()
            .err()
            .map(|e| e.message.clone())
            .unwrap_or_default();
        assert!(failure(&r).is_none(), "{}: {m}", p.display());
        let built = weft_sema::irbuild::build(&c.analysis);
        unrun += usize::from(
            weft_sema::factgen::instantiate::instantiate_weak_runs(&built)
                .is_some_and(|i| i.unrun > 0),
        );
        checked += 1;
    }
    assert!(
        checked >= 22,
        "only {checked} probes are in scope with no error"
    );
    assert!(
        unrun >= 20,
        "only {unrun} probes have a closure that no code runs"
    );
}

/// The trap of a body that never runs (plan stage R0z C16,
/// `weft_ir::Program::never_runs`), the mutation. With
/// `closures_never_run` each copy region is `sole` and each other closure
/// is in `unrun`, so a closure body that runs is a body that never runs for
/// the facts, and the fact oracle fails at its entry.
#[test]
fn a_closure_body_that_runs_and_never_runs_for_the_facts_fails_the_fact_oracle() {
    for name in ["b01_two_handlers_local_ok.wf", "a01_maker_nested_ok.wf"] {
        let p = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/gate/probes/fixes/r0zc16")
            .join(name);
        let c = check(&fs::read_to_string(&p).unwrap());
        assert!(c.ok(), "{name}: {:?}", c.diags);
        let r = run_main(&c, &opts());
        assert!(r.is_ok(), "{name}: {:?}", r.err().map(|e| e.message));
        let wrong = RunOptions {
            closures_never_run: true,
            ..opts()
        };
        let m = match run_main(&c, &wrong) {
            Ok(_) => panic!("{name}: a closure body that runs passes the trap"),
            Err(e) => e.message,
        };
        assert!(
            m.starts_with("fact oracle (copy): the body of a closure that never runs ran"),
            "{name}: {m}"
        );
    }
}

/// The probes of the scope resumes (plan stage R0z Z5, `fixes/r0z5`) and of
/// issue #96 (`fixes/o96`). Each probe that the `ir` pipeline checks runs
/// with no failure of the fact oracle (a bad probe can fault in the memory
/// oracle). The site of a clause frame changes at the resume event (stage
/// O96), and each event is at a `handle`, a `resume`, a runtime resume node
/// or a `scope`. In `n05_callee_perform_handle_before_ok` a callee of the
/// handled body performs, so the clause frame has no known site and A3 does
/// not check its code (an old limit).
#[test]
fn the_probes_of_the_scope_resumes_pass_the_fact_oracle() {
    let probes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    let mut checked = 0;
    let mut flips = 0;
    for set in ["r0z5", "o96"] {
        for p in programs(&probes.join(set)) {
            let src = fs::read_to_string(&p).unwrap();
            let c = check(&src);
            if c.refused() {
                continue;
            }
            let r = run_main(&c, &opts());
            assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
            if let Ok(o) = &r {
                let f = o.fact_oracle.as_ref().unwrap();
                assert_eq!(f.site_flips_other, 0, "{}: {f:?}", p.display());
                flips += f.site_flips;
            }
            checked += 1;
        }
    }
    assert!(checked >= 60, "{checked}");
    assert!(flips > 0, "no resume event of a clause frame");
}

/// The probes of issue #97 (stage O97, `fixes/o97`): each probe that the
/// `ir` pipeline checks runs with no failure of the fact oracle, of the
/// summary oracle or of the clause oracle (a bad probe can fault in the
/// memory oracle). A5 checks them.
#[test]
fn the_probes_of_the_runs_of_a_handler_pass_the_fact_oracle() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/o97");
    let mut checked = 0;
    let mut clause = 0;
    for p in programs(&dir) {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if c.refused() {
            continue;
        }
        let r = run_main(&c, &opts());
        let a5 = r
            .as_ref()
            .err()
            .filter(|e| e.message.starts_with("clause oracle"))
            .map(|e| e.message.clone());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
        assert!(a5.is_none(), "{}: {a5:?}", p.display());
        if let Ok(o) = &r {
            clause += o.fact_oracle.as_ref().map_or(0, |f| f.clause);
        }
        checked += 1;
    }
    assert!(checked >= 30, "{checked}");
    assert!(clause > 0, "A5 checks nothing");
}

/// The probes of issue #95 (stage O95, `fixes/o95`: a clause runs while
/// frames of a `multi` continuation run as copies). Each probe passes the
/// fact oracle with the clause oracle, and A5 checks them; A5 uses the
/// nodes of copies. The handler of the first frame and the code of the
/// clause agree, and the view of a copy at the place of a tracked frame is
/// the view of that frame (`clause_handler_mismatch`, `clause_loc_mismatch`).
#[test]
fn the_clean_programs_of_issue_95_pass_the_fact_oracle() {
    let probes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    let mut checked = 0;
    let mut copied = 0;
    for set in ["o95", "o96", "o97", "r0kb1", "r0kc", "r0z4", "r0z8"] {
        for p in programs(&probes.join(set)) {
            let src = fs::read_to_string(&p).unwrap();
            let c = check(&src);
            if c.refused() {
                continue;
            }
            let r = run_main(&c, &opts());
            let a5 = r
                .as_ref()
                .err()
                .filter(|e| e.message.starts_with("clause oracle"))
                .map(|e| e.message.clone());
            assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
            assert!(a5.is_none(), "{}: {a5:?}", p.display());
            if let Ok(o) = &r {
                let f = o.fact_oracle.as_ref().unwrap();
                assert_eq!(f.clause_handler_mismatch, 0, "{}: {f:?}", p.display());
                assert_eq!(f.clause_loc_mismatch, 0, "{}: {f:?}", p.display());
                if set == "o95" {
                    copied += f.clause_copied;
                }
            }
            checked += 1;
        }
    }
    assert!(checked >= 100, "{checked}");
    assert!(copied > 0, "A5 uses no node of a copy");
}

/// The text of probe `name` of `fixes/o95`.
fn o95(name: &str) -> String {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/fixes/o95")
        .join(format!("{name}.wf"));
    fs::read_to_string(&p).unwrap_or_else(|e| panic!("{}: {e}", p.display()))
}

/// The nodes of `f` whose kind starts with `kind` and whose label is `label`.
fn labelled(f: &FnFacts, kind: &str, label: &str) -> Vec<weft_facts::NodeId> {
    f.nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| n.kind.starts_with(kind) && n.label == label)
        .map(|(i, _)| weft_facts::NodeId(u32::try_from(i).unwrap()))
        .collect()
}

/// The capability of the handler of effect `effect` in `f`: the handlers and
/// the capabilities of a body get their ids in the same order.
fn cap_of(f: &FnFacts, effect: &str) -> weft_facts::CapId {
    let i = f
        .handlers
        .iter()
        .position(|h| h.rec.effect == effect)
        .unwrap_or_else(|| panic!("no handler of `{effect}`"));
    weft_facts::CapId(u32::try_from(i).unwrap())
}

/// The run of `name` of `fixes/o95` passes, and with the facts that `edit`
/// changes it fails A5. Returns the message.
fn o95_broken(name: &str, edit: fn(&mut FnFacts)) -> String {
    let c = check(&o95(name));
    assert!(c.ok(), "{:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(r.is_ok(), "{name}: {:?}", r.err().map(|e| e.message));
    match run_main_with_facts(&c, &opts(), edit) {
        Ok(_) => panic!("{name}: the broken facts pass"),
        Err(e) => e.message,
    }
}

/// Removes each `performs_at` of `main` at the perform nodes of `look`.
fn no_look(f: &mut FnFacts) {
    if f.name == "main" {
        let ns = labelled(f, "perform", "look");
        let before = f.performs_at.len();
        f.performs_at.retain(|(n, _)| !ns.contains(n));
        assert!(f.performs_at.len() < before, "no `performs_at` at `look`");
    }
}

/// The issue (`a01_issue_ok`): `look` runs in a copy of the handled body of
/// Tick. With no `performs_at` at `look`, A5 fails and names the `look`
/// node of the copy (main names the `resume` node of the clause of Tick).
#[test]
fn a_perform_of_a_copied_frame_is_checked_at_the_node_of_its_location() {
    let m = o95_broken("a01_issue_ok", no_look);
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("main.Look"), "{m}");
    assert!(m.contains("`look`"), "{m}");
    assert!(!m.contains("`resume`"), "{m}");
}

/// Class R (`a02_rev_nest_ok`): the handled body of Look is a copy, and a
/// copy installs `handle Mid` above it. The handler comes from the mark, so
/// the check is of Look, not of Mid.
#[test]
fn a_clause_run_above_a_copied_handled_body_checks_the_handler_of_the_mark() {
    let m = o95_broken("a02_rev_nest_ok", no_look);
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("main.Look"), "{m}");
    assert!(!m.contains("main.Mid"), "{m}");
}

/// Class E (`a20_all_copies_ok`): after the `multi` resume all frames above
/// the mark of Look are copies. With no `performs_at` of the capability of
/// Look at the call of `work`, A5 fails. Main checks nothing there.
#[test]
fn a_copied_handled_body_with_no_performs_at_at_its_call_fails_a5() {
    let m = o95_broken("a20_all_copies_ok", |f| {
        if f.name == "main" {
            let look = cap_of(f, "main.Look");
            let ns = labelled(f, "call", "work");
            let before = f.performs_at.len();
            f.performs_at
                .retain(|&(n, k)| !(ns.contains(&n) && k == look));
            assert!(f.performs_at.len() < before, "no `performs_at` of Look");
        }
    });
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("main.Look"), "{m}");
}

/// Class F (`a12_callee_nest_ok`): a copy of the handled body of Tick waits
/// at the call of `inner`, whose copy performs `look`. With `escapes_at` of
/// Look in place of its `performs_at` at that call, A5 fails with the
/// message of the escape check at the node of the copy.
#[test]
fn a_copied_frame_that_sends_the_effect_past_fails_a5() {
    let m = o95_broken("a12_callee_nest_ok", |f| {
        if f.name == "main" {
            let look = cap_of(f, "main.Look");
            let ns = labelled(f, "call", "inner");
            let before = f.performs_at.len();
            f.performs_at
                .retain(|&(n, k)| !(ns.contains(&n) && k == look));
            assert!(f.performs_at.len() < before, "no `performs_at` of Look");
            for n in ns {
                f.escapes_at.push((n, "main.Look".to_string()));
            }
        }
    });
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("escapes_at"), "{m}");
    assert!(m.contains("`inner`"), "{m}");
}

/// The phase of a copy (review of O95, `a23_post_escape_ok`): a copy of the
/// handled body of Log waits at `handle Tx` while the body of Tx runs (the
/// `Main` phase). The `Post` node of that `handle` has `performs_at` of Log
/// for the code of the clause of Tx after its `resume`. With no
/// `performs_at` at the perform `log` of the body of Tx, A5 fails: the copy
/// takes the nodes of its phase, not the `Post` node.
#[test]
fn a_copy_in_the_main_phase_does_not_take_post_nodes() {
    let m = o95_broken("a23_post_escape_ok", |f| {
        if f.name == "work" {
            let log = cap_of(f, "main.Log");
            let ns = labelled(f, "perform", "log");
            let before = f.performs_at.len();
            f.performs_at
                .retain(|&(n, k)| !(ns.contains(&n) && k == log));
            assert!(f.performs_at.len() < before, "no `performs_at` at `log`");
        }
    });
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
}

/// The mask of the review of O95 (`a28_post_mask_ok`): the `Post` node of
/// `handle Mid` has `performs_at` of Look (the clause of Mid performs `look`
/// after its `resume`). With no `performs_at` at the perform nodes of `look`,
/// A5 fails at the first `look` (in the body of Mid): the `Post` node does
/// not run that clause.
#[test]
fn a_post_node_does_not_mask_a_missing_performs_at_of_a_copy() {
    let m = o95_broken("a28_post_mask_ok", no_look);
    assert!(m.starts_with("clause oracle (A5)"), "{m}");
    assert!(m.contains("main.Look"), "{m}");
}

/// A capability that left its handler (W0313, `tests/a5_copies`): the closure
/// keeps the capability of an inner handler of `N` and runs after that
/// handler ended (also in a copy after a `multi` resume). Before plan stage
/// DEADCAP the outer handler served the perform, and A5 failed (the facts
/// name the inner capability). Now the machine stops at the perform (ADR
/// 0017), before a clause runs: no clause of the outer handler runs.
#[test]
fn a_dead_capability_that_runs_in_a_copied_frame_stops_the_run() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/a5_copies");
    for name in ["c1_deadcap.wf", "c2_deadcap_multi.wf"] {
        let c = check(&fs::read_to_string(dir.join(name)).unwrap());
        let Err(e) = run_main(&c, &opts()) else {
            panic!("{name}: the run passes");
        };
        assert!(
            e.message.contains("a capability left its handler"),
            "{name}: {}",
            e.message
        );
        assert!(
            !e.outcome.stdout.contains("outer"),
            "{name}: {}",
            e.outcome.stdout
        );
    }
}

/// Each probe of plan stage R0z Z6 Part C (`fixes/r0z6c`) that the `ir`
/// pipeline accepts runs with no failure of the fact oracle, and so does the
/// clean row of the census that the stage brings into scope
/// (`a03_put_fns_ok`). For a program of the part view the fact oracle runs
/// the program of the part view (`weft_sema::factgen::components_built`),
/// with its dispatch: the plain arm of a closure of a callee runs in
/// `c10_plain_arm_runs_ok`.
#[test]
fn the_probes_of_the_part_view_pass_the_fact_oracle() {
    let probes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    let mut paths = programs(&probes.join("r0z6c"));
    paths.push(probes.join("r0kb2/a03_put_fns_ok.wf"));
    let (mut checked, mut part) = (0, 0);
    for p in paths {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        let m = r
            .as_ref()
            .err()
            .map(|e| e.message.clone())
            .unwrap_or_default();
        assert!(failure(&r).is_none(), "{}: {m}", p.display());
        let built = weft_sema::irbuild::build(&c.analysis);
        let (prog, _) = weft_sema::factgen::components_built(&c.analysis, built);
        part += usize::from(!prog.program.dispatches.is_empty());
        checked += 1;
    }
    assert!(
        checked >= 12,
        "only {checked} probes are in scope with no error"
    );
    assert!(
        part >= 8,
        "only {part} probes run a dispatch of the part view"
    );
}

/// The dispatch of the part view (plan stage R0z Z6 Part C), the mutation:
/// with `wrong_arm_in_dispatch` the two arms of the dispatch of `b.f` test
/// the closures of each other. The fact oracle or trace conformance fails.
#[test]
fn a_dispatch_of_the_part_view_with_swapped_arms_fails_the_fact_oracle() {
    for path in ["r0kb2/a03_put_fns_ok.wf", "r0z6c/c10_plain_arm_runs_ok.wf"] {
        let p = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/gate/probes/fixes")
            .join(path);
        let c = check(&fs::read_to_string(&p).unwrap());
        assert!(c.ok(), "{path}: {:?}", c.diags);
        let r = run_main(&c, &opts());
        assert!(r.is_ok(), "{path}: {:?}", r.err().map(|e| e.message));
        let wrong = RunOptions {
            wrong_arm_in_dispatch: true,
            ..opts()
        };
        let m = match run_main(&c, &wrong) {
            Ok(_) => panic!("{path}: a dispatch with swapped arms passes"),
            Err(e) => e.message,
        };
        assert!(
            m.starts_with("fact oracle") || m.starts_with("trace conformance"),
            "{path}: {m}"
        );
    }
}

/// The probes of stage O95b (`fixes/r0zo95b`: a copy of a clause frame in a
/// `multi` continuation waits at its `resume`). Each clean probe passes the
/// fact oracle, and A4 makes waits of copies. The view of a copy at the
/// place of a tracked clause frame at its `resume` is the view of that frame
/// (`wait_loc_mismatch`), on these probes and on the probe sets of O95.
#[test]
fn the_waits_of_copied_clause_frames_pass_the_fact_oracle() {
    let probes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    let mut checked = 0;
    let mut waits = 0;
    for set in ["r0zo95b", "o95", "o96", "r0kc", "r0kc2", "r0z4", "r0z4pb"] {
        for p in programs(&probes.join(set)) {
            let src = fs::read_to_string(&p).unwrap();
            let c = check(&src);
            if !c.ok() {
                continue;
            }
            let r = run_main(&c, &opts());
            assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
            if let Some(f) = r.as_ref().ok().and_then(|o| o.fact_oracle.as_ref()) {
                assert_eq!(f.wait_loc_mismatch, 0, "{}: {f:?}", p.display());
                if set == "r0zo95b" {
                    waits += f.copy_waits;
                }
            }
            checked += 1;
        }
    }
    assert!(checked >= 100, "{checked}");
    assert!(waits >= 6, "A4 makes {waits} waits of copies");
}

/// A4 of a copied clause frame (stage O95b), the mutation. In each probe of
/// `fixes/r0zo95b` the copy of the clause frame waits at its `resume`, and
/// the rest of the handled body clears the copy of the vector that the
/// reference of the copy points into. With no region at the `resume` nodes
/// A4 fails at the copy. Main does not follow the copy and passes.
#[test]
fn a_copied_clause_frame_with_no_region_of_its_resume_fails_a4() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0zo95b");
    let mut n = 0;
    for p in programs(&dir) {
        if !p.to_string_lossy().ends_with("_ok.wf") {
            continue;
        }
        let c = check(&fs::read_to_string(&p).unwrap());
        assert!(c.ok(), "{}: {:?}", p.display(), c.diags);
        let r = run_main(&c, &opts());
        assert!(
            r.is_ok(),
            "{}: {:?}",
            p.display(),
            r.err().map(|e| e.message)
        );
        let m = match run_main_with_facts(&c, &opts(), no_resume_region) {
            Ok(_) => panic!(
                "{}: the facts with no region at the resume pass",
                p.display()
            ),
            Err(e) => e.message,
        };
        assert!(m.starts_with("summary oracle (A4)"), "{}: {m}", p.display());
        assert!(
            m.contains("the clause waits at its `resume`"),
            "{}: {m}",
            p.display()
        );
        n += 1;
    }
    assert!(n >= 3, "{n}");
}

/// The probes of plan stage R0z Z4C-a and Z4C-b (`fixes/r0z4c`) and rows 86
/// and 87 of the census: each clean probe in scope passes the fact oracle with the clause
/// oracle. A5 checks the clauses (also by copies), and A4 makes waits of
/// copied clause frames at the `Resume` of a kont region (stage O95b).
#[test]
fn the_probes_of_the_kont_regions_of_the_new_class_pass_the_fact_oracle() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes");
    let mut paths = programs(&root.join("fixes/r0z4c"));
    paths.push(
        root.join("verify/s5/R2c: effects, continuations, on abort and drops/p")
            .join("fd2_v2_closure_resume.wf"),
    );
    // Row 87 (plan stage R0z Z4C-b): a closure in a `Vec` of the clause.
    paths.push(
        root.join("verify/s5/R2c: effects, continuations, on abort and drops/p")
            .join("fd2_v3_vec_of_closures.wf"),
    );
    let mut checked = 0;
    let (mut clause, mut waits) = (0, 0);
    for p in paths {
        let src = fs::read_to_string(&p).unwrap();
        let c = check(&src);
        if !c.ok() {
            continue;
        }
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{}: {:?}", p.display(), failure(&r));
        if let Some(f) = r.as_ref().ok().and_then(|o| o.fact_oracle.as_ref()) {
            assert_eq!(f.clause_handler_mismatch, 0, "{}: {f:?}", p.display());
            assert_eq!(f.clause_loc_mismatch, 0, "{}: {f:?}", p.display());
            assert_eq!(f.wait_loc_mismatch, 0, "{}: {f:?}", p.display());
            clause += f.clause;
            waits += f.copy_waits;
        }
        checked += 1;
    }
    assert!(checked >= 20, "{checked}");
    assert!(clause > 0, "A5 checks nothing");
    assert!(waits > 0, "A4 makes no wait of a copy");
}

/// The cell of the `Kont` capture in a copied frame (plan stage R0z Z4C-a),
/// the mutation. With the fix of issue #94 off, a frame copy of the `multi`
/// resume of `choose` keeps the old capture cells of `k`, so the region of
/// row 86 resumes the continuation of another activation of the clause: the
/// frame-list check of the kont region fails.
#[test]
fn a_kont_region_in_a_copy_with_no_capture_copies_fails_the_kont_check() {
    // Row 86, and row 87 (plan stage R0z Z4C-b: the closure is in the
    // buffer of a `Vec` of the copied frame).
    for name in ["fd2_v2_closure_resume.wf", "fd2_v3_vec_of_closures.wf"] {
        no_capture_copies_fails(name);
    }
}

/// The mutation of [`a_kont_region_in_a_copy_with_no_capture_copies_fails_the_kont_check`]
/// on the program `name` of the directory of rows 86 and 87.
fn no_capture_copies_fails(name: &str) {
    let p = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/gate/probes/verify/s5/R2c: effects, continuations, on abort and drops/p")
        .join(name);
    let c = check(&fs::read_to_string(&p).unwrap());
    assert!(c.ok(), "{name}: {:?}", c.diags);
    let r = run_main(&c, &opts());
    assert!(r.is_ok(), "{name}: {:?}", r.err().map(|e| e.message));
    let o = RunOptions {
        no_capture_copies: true,
        ..opts()
    };
    let m = match run_main(&c, &o) {
        Ok(_) => panic!("{name}: the run with no capture copies passes"),
        Err(e) => e.message,
    };
    assert!(m.contains("kont region"), "{name}: {m}");
}

/// A4 at a kont region of the new class (plan stage R0z Z4C-a), the
/// mutation. The region runs after a `multi` row, so its `Resume` runs in a
/// copy of the clause frame, and the copy waits there (stage O95b). In these
/// probes a reference of the clause points into a place that the rest of
/// the handled body changes or frees. With no region at the `resume` nodes
/// A4 fails at the copy.
#[test]
fn a_kont_region_of_the_new_class_with_no_region_of_its_resume_fails_a4() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0z4c");
    let mut failed = Vec::new();
    for p in programs(&dir) {
        let name = p.file_name().unwrap().to_string_lossy().into_owned();
        if !name.ends_with("_ok.wf") {
            continue;
        }
        let c = check(&fs::read_to_string(&p).unwrap());
        if !c.ok() {
            continue;
        }
        if let Err(e) = run_main_with_facts(&c, &opts(), no_resume_region) {
            if e.message.contains("A4") {
                failed.push(name);
            }
        }
    }
    for name in [
        "a01_row_ref_ok.wf",
        "a02_two_runs_shared_ok.wf",
        "a03_rest_row_ok.wf",
        "b01_vec_ref_ok.wf",
        "b02_vec_two_runs_ok.wf",
    ] {
        assert!(failed.iter().any(|f| f == name), "{name}: {failed:?}");
    }
}

/// The parameter seeds (stage RCODE-P1, issue #101). A closure `g` runs its
/// parameter `x` at one place, and the code `f` reads or writes a local of
/// the maker. With the seeds, the run node of `x()` has the accesses of `f`,
/// and A3 passes. The mutation `no_param_seed` takes the seeds away, as on
/// main before P1: A3 must fail at the run node of `x()`.
#[test]
fn a_parameter_seed_gives_the_run_node_the_accesses_of_the_code() {
    for name in ["e1e.wf", "pf_b6ok.wf"] {
        let p = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/gate/probes/fixes/r0zrcode")
            .join(name);
        let c = check(&fs::read_to_string(&p).unwrap());
        assert!(c.ok(), "{name}: not in scope and clean");
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{name}: {:?}", failure(&r));
        let wrong = RunOptions {
            no_param_seed: true,
            ..opts()
        };
        let m = match run_main(&c, &wrong) {
            Ok(_) => panic!("{name}: the facts with no parameter seed pass"),
            Err(e) => e.message,
        };
        assert!(m.starts_with("summary oracle (A3)"), "{name}: {m}");
    }
}

/// A callee puts a reference behind two references of a parameter. The value
/// there also has an old reference, which was behind the parameter at the
/// entry: A3 asks for no version of the heap slot that has it (hole hunt
/// round 35).
#[test]
fn an_old_reference_behind_a_parameter_needs_no_version() {
    for t in ["&Vec<&Vec<&u64>>", "Vec<&Vec<&u64>>"] {
        let arg = if t.starts_with('&') { "&[&l]" } else { "[&l]" };
        let c = check(&format!(
            "fn put(c: {t}, b: &u64) {{ c[0].push(b); () }}
fn up(c: {t}, b: &u64) {{ put(c, b) }}
fn main() {{ let w = [1]; let x = [3]; let l: Vec<&u64> = [&x[0]]; up({arg}, &w[0]) }}",
        ));
        assert!(c.ok(), "{t}: not in scope and clean");
        let r = run_main(&c, &opts());
        assert!(failure(&r).is_none(), "{t}: {:?}", failure(&r));
    }
}

/// The programs of `tests/fault_cover` that C6 (the fault cover) fails on
/// now, with the reason. Each one is a defect of the fact generator. When a
/// fix closes one, its run passes C6 and this test fails: remove the program
/// from the list then. The list must only get shorter.
/// The six `bad_` programs of the clause field-store hole (hole-hunt round
/// 20) were here until the fix of the facts landed on main: the checker
/// rejects each of them now, and the error is on the path of the run.
const KNOWN_C6: &[(&str, &str)] = &[];

/// C6 (the fault cover): a run that reads a freed cell has an error in
/// the facts of a frame that was alive at the free. Each program of
/// `tests/fault_cover` that the checker accepts and that is not in
/// [`KNOWN_C6`] passes the fact oracle (a clean program, or a fixed one).
/// Each program in [`KNOWN_C6`] fails with C6, and the message names a fact.
#[test]
fn a_read_of_a_freed_cell_needs_an_error_in_the_facts() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/fault_cover");
    let files = programs(&dir);
    assert!(files.len() >= 12);
    for (name, _) in KNOWN_C6 {
        assert!(
            dir.join(name).exists(),
            "{name} is in KNOWN_C6 but not in {}",
            dir.display()
        );
    }
    let mut faults = 0;
    for p in files {
        let name = p.file_name().unwrap().to_string_lossy().to_string();
        let src = fs::read_to_string(&p).unwrap();
        let c = check_abcd(&src);
        let r = run_main(&c, &opts());
        let report = match &r {
            Ok(o) => o.fact_oracle.clone(),
            Err(e) => e.outcome.fact_oracle.clone(),
        };
        faults += report.as_ref().map_or(0, |x| x.faults);
        let known = KNOWN_C6.iter().any(|(n, _)| *n == name);
        match failure(&r) {
            Some(m) if known => {
                assert!(m.starts_with("fact oracle (C6)"), "{name}: {m}");
                assert!(
                    m.contains("`invalidated_at(") || m.contains("`rebound_at("),
                    "{name}: {m}"
                );
            }
            None if known => panic!(
                "{name} passes C6 now (its checker result: {} error(s)): remove it from KNOWN_C6",
                c.diags.len()
            ),
            Some(m) => panic!("{name}: {m}"),
            None => {
                // A bad program reads a freed cell. C6 must check the read
                // and find the error in the facts, not pass it only because
                // another check rejects the program.
                if name.starts_with("bad_") {
                    let x = report.unwrap_or_default();
                    assert!(x.faults > 0, "{name}: {x:?}");
                    assert_eq!(x.fault_rejected, 0, "{name}: {x:?}");
                }
            }
        }
    }
    assert!(faults >= KNOWN_C6.len() as u64, "{faults}");
}

/// C6 on a fact set that a test breaks by hand: the facts of a program that
/// reads a freed cell, with the W0301 error that the checker gives. The test
/// removes the diagnostics, so C6 cannot pass the read because the checker
/// rejects the program: only the facts count. With the facts as the
/// generator gives them, C6 passes (the error is on the path of the run).
/// With no `uses` of the reference, the error goes, and C6 fails.
#[test]
fn a_lost_use_of_an_invalid_reference_fails_the_fault_cover() {
    let src = "fn main() {\n let v = [1]\n let r = &v[0]\n v.clear()\n print(r)\n}\n";
    let mut c = check(src);
    assert!(!c.ok(), "the checker rejects the program");
    c.diags.clear();
    let ok = run_main_with_facts(&c, &opts(), |_| {});
    assert!(failure(&ok).is_none(), "{:?}", failure(&ok));
    let report = ok.err().and_then(|e| e.outcome.fact_oracle).unwrap();
    assert!(report.faults > 0, "{report:?}");
    assert_eq!(report.fault_rejected, 0, "{report:?}");
    let bad = run_main_with_facts(&c, &opts(), |f| f.uses.clear());
    let m = failure(&bad).unwrap_or_default();
    assert!(m.starts_with("fact oracle (C6)"), "{m}");
    assert!(m.contains("`invalidated_at("), "{m}");
}

/// The slice form of [`a_lost_use_of_an_invalid_reference_fails_the_fault_cover`]:
/// a display of a slice reads the elements of the buffer, not a place, so
/// the heap records the access of the freed buffer as `Freed`. With the
/// facts as the generator gives them, C6 passes. With no `uses`, it fails.
#[test]
fn a_lost_use_of_an_invalid_slice_fails_the_fault_cover() {
    let src =
        "fn main() {\n let v = Vec.new()\n v.push(1)\n let s = &v[]\n v.push(2)\n print(s)\n}\n";
    let mut c = check(src);
    assert!(!c.ok(), "the checker rejects the program");
    c.diags.clear();
    let ok = run_main_with_facts(&c, &opts(), |_| {});
    assert!(failure(&ok).is_none(), "{:?}", failure(&ok));
    let report = ok.err().and_then(|e| e.outcome.fact_oracle).unwrap();
    assert!(report.faults > 0, "{report:?}");
    assert_eq!(report.fault_rejected, 0, "{report:?}");
    let bad = run_main_with_facts(&c, &opts(), |f| f.uses.clear());
    let m = failure(&bad).unwrap_or_default();
    assert!(m.starts_with("fact oracle (C6)"), "{m}");
    assert!(m.contains("`invalidated_at("), "{m}");
}

/// C6 on the facts of `src` (a program that the checker rejects with an
/// error of memory safety) as the generator gives them, and with no `uses`.
/// The test removes the diagnostics, so only the facts count. With the facts
/// as they are, C6 checks the read of the dead cell and passes. With no
/// `uses`, the error goes, and C6 fails.
fn assert_lost_use_fails_the_fault_cover(src: &str) {
    let mut c = check(src);
    assert!(!c.ok(), "the checker rejects the program");
    c.diags.clear();
    let ok = run_main_with_facts(&c, &opts(), |_| {});
    assert!(failure(&ok).is_none(), "{:?}", failure(&ok));
    let report = ok.err().and_then(|e| e.outcome.fact_oracle).unwrap();
    assert!(report.faults > 0, "{report:?}");
    assert_eq!(report.fault_rejected, 0, "{report:?}");
    let bad = run_main_with_facts(&c, &opts(), |f| f.uses.clear());
    let m = failure(&bad).unwrap_or_default();
    assert!(m.starts_with("fact oracle (C6)"), "{m}");
    assert!(m.contains("`invalidated_at("), "{m}");
}

/// The scalar local form of
/// [`a_lost_use_of_an_invalid_reference_fails_the_fault_cover`]: a
/// reference outlives the scope of a local with a copy value. The end of the
/// scope does not free the slot of the cell (a closure can still read a
/// captured copy value), but the life of the local ends there. C6 must check
/// the read through the reference.
#[test]
fn a_lost_use_of_a_reference_to_an_ended_local_fails_the_fault_cover() {
    assert_lost_use_fails_the_fault_cover(
        "fn main() {\n let r = &0\n {\n let x = 5\n r = &x\n }\n print(r)\n}\n",
    );
}

/// The `Rc` form of
/// [`a_lost_use_of_an_invalid_reference_fails_the_fault_cover`]: the last
/// strong handle goes, but a weak handle keeps the slot of the object. The
/// life of the object ends there. C6 must check the read through a reference
/// into the object.
#[test]
fn a_lost_use_of_a_reference_into_a_dropped_rc_with_a_weak_handle_fails_the_fault_cover() {
    assert_lost_use_fails_the_fault_cover(
        "struct G { x: u64 }\nfn main() {\n let a = Rc.new(G { x: 5 })\n let w = a.downgrade()\n let r = &a.x\n a = Rc.new(G { x: 6 })\n print(r)\n match w.upgrade() { Some(b) => print(b.x), None => print(0) }\n}\n",
    );
}

/// The JSON form of
/// [`a_lost_use_of_a_reference_to_an_ended_local_fails_the_fault_cover`]:
/// `Response.json` follows the reference in its argument for the JSON text.
/// C6 must check that access too.
#[test]
fn a_lost_use_of_a_reference_to_an_ended_local_in_json_fails_the_fault_cover() {
    assert_lost_use_fails_the_fault_cover(
        "fn main() {\n let r = &0\n {\n let x = 5\n r = &x\n }\n let s = Response.json(r)\n}\n",
    );
}

/// The equality form of
/// [`a_lost_use_of_a_reference_to_an_ended_local_fails_the_fault_cover`]:
/// structural equality follows the references in the parts of a tuple.
/// C6 must check that access too.
#[test]
fn a_lost_use_of_a_reference_to_an_ended_local_in_an_equality_fails_the_fault_cover() {
    assert_lost_use_fails_the_fault_cover(
        "fn main() {\n let r = &0\n {\n let x = 5\n r = &x\n }\n print((r, 1) == (r, 1))\n}\n",
    );
}
