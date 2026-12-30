//! The shared parts of the differential tests of the checker against the
//! oracle of the interpreter (`clause_values.rs`, `ref_values.rs`,
//! `carrier_values.rs`, `closure_values.rs`).
//!
//! A test checks each program one time, with the library calls of `weft
//! check` and `weft run`. It runs `main` of the checked program as `weft
//! run --unchecked --oracle --seed 1` does, and it gets the proof coverage
//! of track P as `weft check --proof-coverage` does. The threads of the
//! test take the cases one at a time, one thread for each available core.

#![allow(clippy::unwrap_used, clippy::expect_used, dead_code)]

pub mod seeded;

use std::fmt::Write as _;
use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use weft_check::Checked;
use weft_cli::package::{Package, Profile};

/// A directory for the programs of the test `name`.
pub fn dir(name: &str) -> PathBuf {
    let d = Path::new(env!("CARGO_TARGET_TMPDIR")).join(name);
    std::fs::create_dir_all(&d).unwrap();
    d
}

/// Checks a program as `weft check` and `weft run` do.
pub fn check(p: &Path) -> (Package, Checked) {
    weft_cli::check_path(p, Profile::default()).expect("the program loads")
}

/// The text of `weft check` that the test reads: each diagnostic, and the
/// note of a refusal of the program (W0708).
pub fn check_text(pkg: &Package, c: &Checked) -> String {
    let mut text = String::new();
    for d in &c.diags {
        match pkg.files.get(d.unit) {
            Some(f) => text.push_str(&d.render(f)),
            None => {
                let _ = writeln!(text, "error[{}]: {}", d.code, d.message);
            }
        }
    }
    if let Some(why) = c
        .analysis
        .ir_scope
        .as_ref()
        .and_then(|s| s.fallback.as_ref())
        .filter(|_| c.refused())
    {
        let _ = writeln!(text, "note: the checker refuses the program (W0708): {why}");
    }
    text
}

/// Runs `main` of a checked program as `weft run --unchecked --oracle
/// --seed 1` does. Returns the error if the run stops with one (the oracle
/// finds a fault).
pub fn run_error(pkg: &Package, c: &Checked) -> Option<weft_interp::RuntimeError> {
    run_with(pkg, c, false)
}

/// Runs `main` of a checked program as [`run_error`] does, also with the
/// fact oracle (`--fact-oracle`) if `facts` is true.
pub fn run_with(pkg: &Package, c: &Checked, facts: bool) -> Option<weft_interp::RuntimeError> {
    run_seed(pkg, c, facts, 1)
}

/// The most steps of a run ([`run_seed`]).
const MOST_STEPS: u64 = 1_000_000;

/// Runs `main` of a checked program as [`run_with`] does, with the seed `seed`
/// of the scheduler.
///
/// A program of a generator can resume a copy of the rest of the run in each
/// run of a clause, so its run doubles again and again. The run stops after
/// [`MOST_STEPS`]: that is no error of the program.
pub fn run_seed(
    pkg: &Package,
    c: &Checked,
    facts: bool,
    seed: u64,
) -> Option<weft_interp::RuntimeError> {
    let opts = weft_interp::RunOptions {
        seed,
        capture_output: true,
        no_runtime: pkg.options(Profile::default()).no_runtime,
        oracle: true,
        fact_oracle: facts,
        max_steps: Some(MOST_STEPS),
        ..weft_interp::RunOptions::default()
    };
    weft_interp::run_main(c, &opts)
        .err()
        .filter(|e| e.kind != weft_interp::ErrorKind::StepLimit)
}

/// Runs `main` of a checked program as [`run_error`] does. Returns true if
/// the run stops with an error.
pub fn faults(pkg: &Package, c: &Checked) -> bool {
    run_error(pkg, c).is_some()
}

/// A short name of a gap class.
const fn class_tag(class: weft_check::proof::GapClass) -> &'static str {
    match class {
        weft_check::proof::GapClass::ProgramClean => "clean",
        _ => "fn clean",
    }
}

/// The bodies of a checked program that are in the soundness gap, as
/// `function body [class] reasons` (`weft_check::proof::coverage`, as
/// `weft check --proof-coverage` does).
pub fn gap_of(checked: &Checked) -> Vec<String> {
    let cov = weft_check::proof::coverage(checked);
    let mut gap = Vec::new();
    for (j, k, class) in cov.classes(checked) {
        if !class.is_gap() {
            continue;
        }
        let f = &cov.functions[j];
        let why = f.bodies[k]
            .unproved()
            .map(|(cert, u)| format!("{} {}: {}", cert.name(), u.kind(), u.reason()))
            .collect::<Vec<_>>()
            .join("; ");
        gap.push(format!("{} {k} [{}] {why}", f.name, class_tag(class)));
    }
    gap
}

/// Computes `f` of each case, with one thread for each available core. Each
/// thread takes the next case that no thread took. The outcomes are in the
/// order of the cases.
pub fn in_parallel<C: Sync, O: Send>(all: &[C], f: impl Fn(&C) -> O + Sync) -> Vec<O> {
    let next = AtomicUsize::new(0);
    let threads = std::thread::available_parallelism().map_or(4, std::num::NonZero::get);
    let mut done: Vec<(usize, O)> = std::thread::scope(|s| {
        let work = || {
            // One large stack for each thread, for all of its cases.
            weft_sema::on_large_stack(|| {
                let mut out = Vec::new();
                loop {
                    let i = next.fetch_add(1, Ordering::Relaxed);
                    let Some(c) = all.get(i) else {
                        break out;
                    };
                    out.push((i, f(c)));
                }
            })
        };
        // Start each thread before the first join.
        let mut hs = Vec::with_capacity(threads);
        for _ in 0..threads {
            hs.push(s.spawn(work));
        }
        hs.into_iter().flat_map(|h| h.join().unwrap()).collect()
    });
    done.sort_by_key(|(i, _)| *i);
    assert_eq!(done.len(), all.len(), "each case has an outcome");
    done.into_iter().map(|(_, o)| o).collect()
}
