//! The copies of the callees at their calls (plan stage R0k-a,
//! `weft_sema::factgen::instantiate`) do not change what a program does.
//!
//! The fact oracle runs the program with the copies (the program that the
//! `ir` pipeline checks), so a copy that changes the program would make the
//! oracle check the wrong program. This test runs each probe of the stages
//! R0h, R0k and R0k-a2 with `fn main` on the IR engine two times, the program as the
//! builder gives it and the program with the copies, and compares the
//! output and the fault of the two runs (the probes of stage R0k-b2 too: a
//! copy that reads a capture through the environment local of its region).
//! The files in `tests/copies` add
//! the forms that a wrong copy of the parameters shows: two parameters of
//! the same type, named arguments in the other order, `self`, a struct that
//! holds a reference, and an abort path. The copies of a closure that
//! resumes the continuation of its clause (stage R0k-c1, `instantiate_kont`)
//! have a test of their own, with the probes of `fixes/r0kc` and `fixes/r0g`.
//! The copies of the closure runs (plan stage R0z C16,
//! `instantiate_weak_runs`) have a test of their own, with the probes of
//! `fixes/r0zc16`, and so do the site copies of issue #175
//! (`instantiate_sites`), with the probes of `fixes/r0zrm-175`.

#![allow(clippy::unwrap_used, clippy::expect_used, clippy::panic, missing_docs)]

use std::fs;
use std::path::{Path, PathBuf};

use weft_check::check_source;
use weft_interp::{
    run_main, run_main_copied, run_main_site_copied, run_main_weak_copied, RunOptions, RuntimeError,
};
use weft_sema::Options;

/// The probes of the stages that the copies are for, and the files in
/// `tests/copies`.
fn probes() -> Vec<PathBuf> {
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixes = here.join("../../tests/gate/probes/fixes");
    let mut out = Vec::new();
    for dir in [
        fixes.join("r0h"),
        fixes.join("r0k"),
        fixes.join("r0k2"),
        fixes.join("r0k3"),
        fixes.join("r0kb1"),
        fixes.join("r0kb2"),
        fixes.join("r0z6"),
        fixes.join("r0z3b"),
        here.join("tests/copies"),
    ] {
        let Ok(rd) = fs::read_dir(&dir) else {
            continue;
        };
        for e in rd.flatten() {
            let p = e.path();
            if p.extension().is_some_and(|x| x == "wf") {
                out.push(p);
            }
        }
    }
    out.sort();
    out
}

/// What a run gives: the output, and the kind and the text of its fault.
fn seen(r: Result<weft_interp::RunOutcome, RuntimeError>) -> (String, String, String) {
    match r {
        Ok(o) => (o.stdout, o.stderr, String::new()),
        Err(e) => (
            e.outcome.stdout.clone(),
            e.outcome.stderr.clone(),
            format!("{:?}: {}", e.kind, e.message),
        ),
    }
}

#[test]
fn the_copies_of_the_callees_do_not_change_the_runs() {
    let opts = RunOptions {
        oracle: true,
        workers: 1,
        max_steps: Some(5_000_000),
        ..RunOptions::default()
    };
    let mut copied = 0;
    let mut local = 0;
    // The probes with a copy of a closure body at a run node (stage R0k-a2).
    let mut closures = 0;
    // The probes with a copy region (stage R0k-b1').
    let mut regions = 0;
    // The probes with a copy region that reads a capture through its
    // environment local (stage R0k-b2).
    let mut env_locals = 0;
    // The probes with a dispatch (plan stage R0z Z6).
    let mut dispatches = 0;
    for p in probes() {
        let src = fs::read_to_string(&p).unwrap();
        if !src.contains("fn main") {
            continue;
        }
        let name = p.display().to_string();
        let c = check_source(&name, &src, Options::default());
        let built = weft_sema::irbuild::build(&c.analysis);
        let Some(inst) = weft_sema::factgen::instantiate::instantiate(&built) else {
            continue;
        };
        copied += 1;
        if inst.closure_calls > 0 {
            closures += 1;
        }
        if inst.regions > 0 {
            regions += 1;
        }
        if inst
            .built
            .program
            .regions
            .iter()
            .any(|r| r.env_local.is_some())
        {
            env_locals += 1;
        }
        if inst.dispatches > 0 {
            dispatches += 1;
        }
        if p.parent().is_some_and(|d| d.ends_with("copies")) {
            local += 1;
        }
        let a = seen(run_main(&c, &opts));
        let b = seen(run_main_copied(&c, &opts));
        assert_eq!(a, b, "{name}: the run of the copy differs");
    }
    assert!(copied >= 40, "only {copied} probes have copies");
    assert_eq!(local, 7, "each file in tests/copies must get a copy");
    assert!(closures >= 8, "only {closures} probes have closure copies");
    assert!(regions >= 6, "only {regions} probes have copy regions");
    assert!(
        env_locals >= 10,
        "only {env_locals} probes have a copy region with an environment local"
    );
    assert!(dispatches >= 20, "only {dispatches} probes have a dispatch");
}

/// The copy regions of `fixes/r0k3/h02_made_closure_row` and
/// `fixes/r0kb1/n06_row_value_ok` (plan stage R0k-b1'). In h02 the closure
/// that `mk` makes performs `run` through the row of `mk`, so its operation
/// goes to the handler of the call of `mk` (the handler of `main`), not to
/// the local handler of `outer` where it runs: the program prints 1 with the
/// copy and without it. In n06 the `reg` of the closure goes past `outer` to
/// the handler of `main`: the program prints 2. A copy that ran with the
/// handlers of the run node would print 9 (h02) and 1 (n06): the program with
/// the copies and no copy regions shows it.
#[test]
fn a_copy_region_runs_with_the_handlers_of_the_closure_value() {
    for (dir, file, out, site_out) in [
        ("r0k3", "h02_made_closure_row.wf", "1\n", "9\n"),
        ("r0kb1", "n06_row_value_ok.wf", "2\n", "1\n"),
    ] {
        the_region_runs_with_the_handlers_of_the_value(dir, file, out, site_out);
    }
}

/// [`a_copy_region_runs_with_the_handlers_of_the_closure_value`] for the
/// probe `file` of `fixes/dir`: the output `out` with and without the copy,
/// and `site_out` for the copy with no copy regions.
fn the_region_runs_with_the_handlers_of_the_value(
    dir: &str,
    file: &str,
    out: &str,
    site_out: &str,
) {
    let opts = RunOptions {
        oracle: true,
        workers: 1,
        max_steps: Some(5_000_000),
        ..RunOptions::default()
    };
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let p = here
        .join("../../tests/gate/probes/fixes")
        .join(dir)
        .join(file);
    let src = fs::read_to_string(&p).unwrap();
    let name = p.display().to_string();
    let c = check_source(&name, &src, Options::default());
    let built = weft_sema::irbuild::build(&c.analysis);
    let inst = weft_sema::factgen::instantiate::instantiate(&built).expect("a copy");
    assert!(inst.regions > 0, "{name}: no copy region");
    let a = seen(run_main(&c, &opts));
    let b = seen(run_main_copied(&c, &opts));
    assert_eq!(a.0, out, "{name}");
    assert_eq!(a, b, "{name}: the run of the copy differs");
    // The machine checks that a perform through a capability finds the
    // handler of the capability; the copy with no regions breaks that.
    let opts = RunOptions {
        site_henv_in_copies: true,
        ..opts
    };
    let mut site = inst.built;
    site.program.regions.clear();
    let out = weft_sema::on_large_stack(|| {
        let code = weft_interp::compile_ir::compile_ir(&c.analysis.program, &site)
            .unwrap_or_else(|f| panic!("no code for the copy: {f}"));
        let rt = weft_interp::runtime::Runtime::with_code(
            &c.analysis.program,
            c.analysis.sigs.as_slice(),
            weft_interp::stealable_spans(&c),
            code,
        );
        seen(weft_interp::run_runtime_main(&rt, &opts))
    });
    assert_eq!(
        out.0, site_out,
        "{name}: the copy with the handlers of the run node"
    );
}

/// The copies of stage R0k-c1 (`instantiate_kont`) do not change what a
/// program does: each probe of `fixes/r0kc` and `fixes/r0g` with such a
/// copy runs with and without it with the same output and fault, also when
/// the make of a closure with a `once` continuation goes.
#[test]
fn the_copies_of_continuation_closures_do_not_change_the_runs() {
    let opts = RunOptions {
        oracle: true,
        workers: 1,
        max_steps: Some(5_000_000),
        ..RunOptions::default()
    };
    let here = Path::new(env!("CARGO_MANIFEST_DIR"));
    let fixes = here.join("../../tests/gate/probes/fixes");
    let mut files = Vec::new();
    for dir in [fixes.join("r0kc"), fixes.join("r0g")] {
        for e in fs::read_dir(&dir).unwrap().flatten() {
            let p = e.path();
            if p.extension().is_some_and(|x| x == "wf") {
                files.push(p);
            }
        }
    }
    files.sort();
    let (mut copied, mut removed) = (0, 0);
    for p in files {
        let src = fs::read_to_string(&p).unwrap();
        if !src.contains("fn main") {
            continue;
        }
        let name = p.display().to_string();
        let c = check_source(&name, &src, Options::default());
        let built = weft_sema::irbuild::build(&c.analysis);
        let Some(inst) = weft_sema::factgen::instantiate::instantiate_kont(&built) else {
            continue;
        };
        if inst.covered.is_empty() {
            continue;
        }
        copied += 1;
        // A `once` continuation: the make of the closure goes.
        let made = inst.built.program.bodies.iter().any(|b| {
            b.blocks.iter().flat_map(|k| &k.stmts).any(|s| {
                matches!(&s.kind, weft_ir::StmtKind::Assign(_, weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(x), _)) if inst.covered.contains(x))
            })
        });
        if !made {
            removed += 1;
        }
        let a = seen(run_main(&c, &opts));
        let b = seen(run_kont_copied(&c, &inst.built, &opts));
        assert_eq!(a, b, "{name}: the run of the copy differs");
    }
    assert!(
        copied >= 8,
        "only {copied} probes have copies of continuation closures"
    );
    assert!(
        removed >= 4,
        "only {removed} probes lose the make of the closure"
    );
}

/// Runs `fn main` of the program `built` (the program of `checked` with
/// copies) on the IR engine.
fn run_kont_copied(
    checked: &weft_check::Checked,
    built: &weft_sema::irbuild::Built,
    opts: &RunOptions,
) -> Result<weft_interp::RunOutcome, RuntimeError> {
    weft_sema::on_large_stack(|| {
        let analysis = &checked.analysis;
        let code = weft_interp::compile_ir::compile_ir(&analysis.program, built)
            .unwrap_or_else(|f| panic!("no code for the copy: {f}"));
        let rt = weft_interp::runtime::Runtime::with_code(
            &analysis.program,
            analysis.sigs.as_slice(),
            weft_interp::stealable_spans(checked),
            code,
        );
        weft_interp::run_runtime_main(&rt, opts)
    })
}

/// The copies of the closure runs (plan stage R0z C16,
/// `weft_sema::factgen::instantiate::instantiate_weak_runs`) do not change
/// what a program does. Each probe of `fixes/r0zc16` and each row of the
/// census of the stage with such copies runs with the same output and the
/// same fault as the program of the builder. The program has closures that
/// no code runs (`weft_ir::Program::unrun`): with no fact oracle the trap at
/// the entry of their bodies does nothing.
#[test]
fn the_copies_of_the_closure_runs_do_not_change_the_runs() {
    let opts = RunOptions {
        oracle: true,
        workers: 1,
        max_steps: Some(5_000_000),
        ..RunOptions::default()
    };
    let fixes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    let mut paths: Vec<PathBuf> = fs::read_dir(fixes.join("r0zc16"))
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    paths.push(fixes.join("r0kb1/c16_c2_nested_bad.wf"));
    paths.push(fixes.join("r0kb1/c16_c2_nested_ok.wf"));
    let (mut copied, mut weak, mut unrun) = (0, 0, 0);
    for p in paths {
        let src = fs::read_to_string(&p).unwrap();
        if !src.contains("fn main") {
            continue;
        }
        let name = p.display().to_string();
        let c = check_source(&name, &src, Options::default());
        let built = weft_sema::irbuild::build(&c.analysis);
        let Some(inst) = weft_sema::factgen::instantiate::instantiate_weak_runs(&built) else {
            continue;
        };
        copied += 1;
        weak += usize::from(inst.weak_runs > 0);
        unrun += usize::from(inst.unrun > 0);
        let a = seen(run_main(&c, &opts));
        let b = seen(run_main_weak_copied(&c, &opts));
        assert_eq!(a, b, "{name}: the run of the copy differs");
    }
    assert!(
        copied >= 54,
        "only {copied} probes have copies of the closure runs"
    );
    assert!(weak >= 51, "only {weak} probes have a weak run copy");
    assert!(
        unrun >= 20,
        "only {unrun} probes have a closure that no code runs"
    );
}

/// The part view of plan stage R0z Z6 Part C
/// (`weft_sema::factgen::instantiate::instantiate_part`: the copies of the
/// callees and the dispatch of a field value) does not change what a
/// program does. Each probe of `fixes/r0z6c` and each row of the census of
/// the stage with such a program runs with the same output and the same
/// fault as the program of the builder.
#[test]
fn the_part_view_does_not_change_the_runs() {
    let opts = RunOptions {
        oracle: true,
        workers: 1,
        max_steps: Some(5_000_000),
        ..RunOptions::default()
    };
    let fixes = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes");
    let mut paths: Vec<PathBuf> = fs::read_dir(fixes.join("r0z6c"))
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    paths.push(fixes.join("r0kb2/a03_put_fns_bad.wf"));
    paths.push(fixes.join("r0kb2/a03_put_fns_ok.wf"));
    let mut copied = 0;
    for p in paths {
        let src = fs::read_to_string(&p).unwrap();
        if !src.contains("fn main") {
            continue;
        }
        let name = p.display().to_string();
        let c = check_source(&name, &src, Options::default());
        let built = weft_sema::irbuild::build(&c.analysis);
        let Some(inst) = weft_sema::factgen::instantiate::instantiate_part(&built) else {
            continue;
        };
        assert!(inst.part_cells > 0, "{name}");
        copied += 1;
        let a = seen(run_main(&c, &opts));
        let b = seen(run_kont_copied(&c, &inst.built, &opts));
        assert_eq!(a, b, "{name}: the run of the part view differs");
    }
    assert!(copied >= 24, "only {copied} probes have the part view");
}

/// The site copies of issue #175 (`instantiate_sites`, the program of
/// `weft_sema::factgen::site_view`) do not change what a program does. Each
/// probe of `fixes/r0zrm-175` runs with the same output and the same fault
/// as the program of the builder.
#[test]
fn the_site_copies_do_not_change_the_runs() {
    let opts = RunOptions {
        oracle: true,
        workers: 1,
        max_steps: Some(5_000_000),
        ..RunOptions::default()
    };
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/gate/probes/fixes/r0zrm-175");
    let mut paths: Vec<PathBuf> = fs::read_dir(dir)
        .unwrap()
        .flatten()
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    let mut copied = 0;
    for p in paths {
        let src = fs::read_to_string(&p).unwrap();
        let name = p.display().to_string();
        let c = check_source(&name, &src, Options::default());
        let built = weft_sema::irbuild::build(&c.analysis);
        let site = weft_sema::factgen::site_view(&c.analysis, built.clone());
        let print =
            |b: &weft_sema::irbuild::Built| weft_ir::print::print_program(&b.program, &b.tys);
        if print(&site) == print(&built) {
            continue;
        }
        copied += 1;
        let a = seen(run_main(&c, &opts));
        let b = seen(run_main_site_copied(&c, &opts));
        assert_eq!(a, b, "{name}: the run of the copy differs");
    }
    assert!(copied >= 12, "only {copied} probes have site copies");
}
