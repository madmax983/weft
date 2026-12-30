//! The run and the report of a differential test whose programs come from a
//! random generator with a fixed seed (`carrier_values.rs`,
//! `closure_values.rs`).
//!
//! `NAME` is the name of the test in the environment variables:
//! `NAME_FROM` and `NAME_COUNT` select other seeds, `NAME_FP=1` prints each
//! false positive, and `NAME_GAP=1` prints each body of the proof gap.

use super::{check, check_text, dir, gap_of, in_parallel, run_error, run_seed, run_with};
use std::collections::BTreeMap;
use std::path::Path;

/// The generator `splitmix64`: the same programs on each machine.
pub struct Rng(pub u64);

impl Rng {
    const fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9E37_79B9_7F4A_7C15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
        z ^ (z >> 31)
    }

    /// A number below `n`.
    pub fn below(&mut self, n: usize) -> usize {
        usize::try_from(self.next() % u64::try_from(n).unwrap()).unwrap()
    }

    /// True in `percent` of 100 calls.
    pub fn chance(&mut self, percent: usize) -> bool {
        self.below(100) < percent
    }

    /// One of the values of `all`.
    pub fn pick<T: Clone>(&mut self, all: &[T]) -> T {
        all[self.below(all.len())].clone()
    }
}

/// One program of a test.
pub struct Case {
    /// The seed of the program.
    pub seed: u64,
    /// The kind of the program, for the histogram.
    pub kind: String,
    /// The text of the program.
    pub src: String,
}

/// The result of one case.
pub struct Outcome {
    /// The checker rejects the program.
    pub rejected: bool,
    /// The error of the run, if the oracle finds a fault.
    pub fault: Option<String>,
    /// The text of the diagnostics.
    pub text: String,
    /// The bodies in the soundness gap.
    pub gap: Vec<String>,
    /// The error of the fact oracle on an accepted program with no fault.
    pub facts: Option<String>,
}

/// True if the error `e` stops the run and is no memory fault: a read of an
/// element of an empty vector, or of a payload (`n.One`) when the value has
/// another variant.
fn stops(e: &str) -> bool {
    e.contains("out of bounds") || e.contains("this value is another variant")
}

/// Checks a case, runs it and gets its proof coverage, with one check. An
/// accepted program runs with the scheduler seeds 1 to `seeds`.
fn outcome(c: &Case, d: &Path, seeds: u64) -> Outcome {
    let p = d.join(format!("g{}.wf", c.seed));
    std::fs::write(&p, &c.src).unwrap();
    let (pkg, checked) = check(&p);
    let last = if checked.ok() { seeds } else { 1 };
    let fault = run_error(&pkg, &checked)
        .into_iter()
        .chain((2..=last).filter_map(|s| run_seed(&pkg, &checked, false, s)))
        .map(|e| e.to_string())
        .find(|e| !stops(e));
    let facts = (fault.is_none() && checked.ok())
        .then(|| run_with(&pkg, &checked, true))
        .flatten()
        .map(|e| e.to_string())
        .filter(|e| !stops(e));
    Outcome {
        rejected: !checked.ok(),
        fault,
        text: check_text(&pkg, &checked),
        gap: gap_of(&checked),
        facts,
    }
}

/// The value of the environment variable `name`, or `default`.
fn env_or(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |v| v.parse().expect("a number"))
}

/// The cases of the test `name` and their outcomes: `program` gives the text
/// and the kind of the program of a seed.
pub fn outcomes(
    name: &str,
    count: u64,
    program: impl Fn(u64) -> (String, String),
) -> Vec<(Case, Outcome)> {
    outcomes_with(name, count, 1, program)
}

/// The outcomes of [`outcomes`], where each accepted program runs with the
/// scheduler seeds 1 to `seeds` (`NAME_SEEDS` selects another number): a race
/// does not show in each order of the tasks.
pub fn outcomes_with(
    name: &str,
    count: u64,
    seeds: u64,
    program: impl Fn(u64) -> (String, String),
) -> Vec<(Case, Outcome)> {
    let seeds = env_or(&format!("{name}_SEEDS"), seeds);
    let from = env_or(&format!("{name}_FROM"), 0);
    let all: Vec<Case> = (from..from + env_or(&format!("{name}_COUNT"), count))
        .map(|seed| {
            let (src, kind) = program(seed);
            Case { seed, kind, src }
        })
        .collect();
    let d = dir(&name.to_lowercase());
    let done = in_parallel(&all, |c| outcome(c, &d, seeds));
    all.into_iter().zip(done).collect()
}

/// The codes of the errors of a check, in order and with no repeats.
fn codes(text: &str) -> String {
    let codes: std::collections::BTreeSet<&str> = text
        .lines()
        .filter_map(|l| l.strip_prefix("error[")?.split(']').next())
        .collect();
    codes.into_iter().collect::<Vec<_>>().join(",")
}

/// Prints the counts of a histogram, the largest first.
fn print_hist(title: &str, hist: BTreeMap<String, usize>) {
    let mut top: Vec<_> = hist.into_iter().collect();
    top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    eprintln!("{title}:");
    for (k, n) in top.iter().take(25) {
        eprintln!("  {n:5} {k}");
    }
}

/// The messages of the cases for which `f` gives one.
fn failures(all: &[(Case, Outcome)], f: impl Fn(&Outcome) -> Option<&String>) -> Vec<String> {
    all.iter()
        .filter_map(|(c, o)| f(o).map(|e| format!("g{} ({}): {e}", c.seed, c.kind)))
        .collect()
}

/// The checks of [`assert_faults`], and the fact oracle accepts each program
/// that the checker accepts.
#[allow(dead_code)]
pub fn assert_sound(name: &str, results: &[(Case, Outcome)]) {
    assert_faults(name, results);
    let facts = failures(results, |o| o.facts.as_ref());
    assert!(
        facts.is_empty(),
        "the fact oracle fails on accepted programs ({}):\n{}",
        facts.len(),
        facts.join("\n")
    );
}

/// Each program where the oracle finds a fault has a checker error, and each
/// program has the types that it must have. Prints the false positives.
pub fn assert_faults(name: &str, results: &[(Case, Outcome)]) {
    // A program that the checker refuses for its places can also have a false
    // W08 error: the worst case of a value counts each effect.
    let bad = failures(results, |o| {
        let errors = || o.text.lines().filter(|l| l.starts_with("error[W0"));
        let types = |l: &str| l.starts_with("error[W00") || l.starts_with("error[W01");
        let only = errors().all(|l| types(l) || l.starts_with("error[W08"));
        (errors().any(types) || (only && errors().next().is_some())).then_some(&o.text)
    });
    let holes = failures(results, |o| o.fault.as_ref().filter(|_| !o.rejected));
    let mut fps: BTreeMap<String, usize> = BTreeMap::new();
    for (c, o) in results
        .iter()
        .filter(|(_, o)| o.rejected && o.fault.is_none())
    {
        let k = codes(&o.text);
        if std::env::var_os(format!("{name}_FP")).is_some() {
            eprintln!("fp: g{}: {k}", c.seed);
        }
        *fps.entry(format!("{} {k}", c.kind)).or_default() += 1;
    }
    eprintln!(
        "{name}: {} programs, {} with a fault, {} accepted, {} rejected with no fault",
        results.len(),
        results.iter().filter(|(_, o)| o.fault.is_some()).count(),
        results.iter().filter(|(_, o)| !o.rejected).count(),
        fps.values().sum::<usize>()
    );
    print_hist("rejected with no fault, by kind and error", fps);
    assert!(
        bad.is_empty(),
        "{} programs do not type-check:\n{}",
        bad.len(),
        bad.iter().take(5).cloned().collect::<Vec<_>>().join("\n")
    );
    assert!(
        holes.is_empty(),
        "the oracle faults, the checker accepts ({}):\n{}",
        holes.len(),
        holes.join("\n")
    );
}

/// The number of the bodies of the cases in the soundness gap of track P.
/// Prints the reasons.
pub fn gap(name: &str, results: &[(Case, Outcome)]) -> usize {
    let mut reasons: BTreeMap<String, usize> = BTreeMap::new();
    let mut gap = 0;
    for (c, o) in results {
        for b in &o.gap {
            gap += 1;
            let why = b.split_once("] ").map_or(b.as_str(), |(_, w)| w);
            *reasons.entry(why.to_string()).or_default() += 1;
            if std::env::var_os(format!("{name}_GAP")).is_some() {
                eprintln!("gap: g{}: {b}", c.seed);
            }
        }
    }
    eprintln!(
        "{name}: {} programs, soundness gap: {gap} bodies",
        results.len()
    );
    print_hist("the gap by reason", reasons);
    gap
}
