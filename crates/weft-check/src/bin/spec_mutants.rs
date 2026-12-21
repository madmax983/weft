//! `spec_mutants`: the mutation test of the Datalog spec (ADR 0020).
//!
//! Usage (from the root of the repository):
//!
//! ```text
//! cargo run --release -p weft-check --bin spec_mutants -- [OPTIONS] [ID ...]
//! ```
//!
//! Options:
//!
//! - `--corpus DIR`: a directory of the corpus whose markers must hold with
//!   the default options (default `tests/programs`; can repeat);
//! - `--extra DIR`: a directory of more programs with markers; a program
//!   whose markers do not hold with the default options is left out
//!   (default `crates/weft-check/tests/data`; can repeat; `--extra none`
//!   for none);
//! - `--ledger FILE`: the ledger of surviving mutants (default
//!   `spec/mutants.txt`);
//! - `--jobs N`: the number of threads (default: the number of cores);
//! - `--list`: print the name of each mutant, and run nothing;
//! - `--random N`: for each survivor, look for random input facts on which
//!   it gives other violations (N tries, default 2000;
//!   [`weft_check::spec_mutants::random_witness`]);
//! - `--write-ledger`: write the ledger: keep the reason of each survivor
//!   that it has, add each new survivor with a first reason from `--random`,
//!   and remove the entries of killed mutants. Review the new lines.
//!
//! With names, only these mutants run, and the ledger is not compared. The
//! run fails if a mutant survives that is not in the ledger, or if an entry
//! of the ledger is not a surviving mutant (it is killed now, or its rule
//! changed). See [`weft_check::spec_mutants`].

use std::collections::BTreeMap;
use std::path::PathBuf;
use std::process::ExitCode;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

use weft_check::spec_mutants::{mutants, random_witness, read_ledger, Corpus, Mutant, Skip};

/// The first reason of a new survivor: whether random facts tell it apart.
fn first_reason(spec: &weft_datalog::Program, m: &Mutant, tries: usize) -> String {
    match random_witness(spec, &m.program, tries, 1) {
        Some(_) => "UNTRIAGED: random facts tell it apart; no corpus program does (add a program, or name the fact invariant)".to_owned(),
        None => format!("UNTRIAGED: no random facts tell it apart in {tries} tries (the premise may be redundant, or the facts that tell it apart are rare)"),
    }
}

/// The command line.
struct Args {
    corpus: Vec<PathBuf>,
    extra: Vec<PathBuf>,
    ledger: PathBuf,
    jobs: usize,
    list: bool,
    random: usize,
    write: bool,
    only: Vec<String>,
}

fn args() -> Result<Args, String> {
    let mut a = Args {
        corpus: Vec::new(),
        extra: Vec::new(),
        ledger: PathBuf::from("spec/mutants.txt"),
        jobs: std::thread::available_parallelism().map_or(1, std::num::NonZero::get),
        list: false,
        random: 2000,
        write: false,
        only: Vec::new(),
    };
    let mut it = std::env::args().skip(1);
    while let Some(arg) = it.next() {
        let mut value = |name: &str| it.next().ok_or_else(|| format!("{name} needs a value"));
        match arg.as_str() {
            "--corpus" => a.corpus.push(value("--corpus")?.into()),
            "--extra" => a.extra.push(value("--extra")?.into()),
            "--ledger" => a.ledger = value("--ledger")?.into(),
            "--jobs" => {
                a.jobs = value("--jobs")?
                    .parse()
                    .map_err(|e| format!("--jobs: {e}"))?;
            }
            "--list" => a.list = true,
            "--write-ledger" => a.write = true,
            "--random" => {
                a.random = value("--random")?
                    .parse()
                    .map_err(|e| format!("--random: {e}"))?;
            }
            s if s.starts_with("--") => return Err(format!("unknown option {s}")),
            _ => a.only.push(arg),
        }
    }
    a.jobs = a.jobs.max(1);
    if a.corpus.is_empty() {
        a.corpus.push(PathBuf::from("tests/programs"));
    }
    if a.extra.is_empty() {
        a.extra.push(PathBuf::from("crates/weft-check/tests/data"));
    }
    a.extra.retain(|p| p.as_os_str() != "none");
    Ok(a)
}

/// Runs each mutant on the corpus. Gives the name of the killing case of
/// each mutant (`None`: it survives), in the order of `ms`.
fn run(corpus: &Corpus, ms: &[Mutant], jobs: usize) -> Vec<Option<String>> {
    let order: Vec<usize> = (0..corpus.cases.len()).collect();
    let next = AtomicUsize::new(0);
    let out: Mutex<Vec<Option<String>>> = Mutex::new(vec![None; ms.len()]);
    let done = AtomicUsize::new(0);
    std::thread::scope(|s| {
        for _ in 0..jobs {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(m) = ms.get(i) else {
                    break;
                };
                let k = corpus
                    .killer(&m.program, &order)
                    .and_then(|c| corpus.cases.get(c))
                    .map(|c| c.name.clone());
                if let Ok(mut o) = out.lock() {
                    if let Some(slot) = o.get_mut(i) {
                        *slot = k;
                    }
                }
                let n = done.fetch_add(1, Ordering::Relaxed) + 1;
                if n % 100 == 0 {
                    eprintln!("spec mutants: {n}/{} done", ms.len());
                }
            });
        }
    });
    out.into_inner().unwrap_or_default()
}

fn main() -> ExitCode {
    let a = match args() {
        Ok(a) => a,
        Err(e) => {
            eprintln!("spec_mutants: {e}");
            return ExitCode::FAILURE;
        }
    };
    let spec = weft_check::bridge::spec();
    let (all, invalid) = mutants(spec);
    if a.list {
        for m in &all {
            println!("{}  line {}: {}", m.id, m.line, m.text);
        }
        return ExitCode::SUCCESS;
    }
    let ms: Vec<Mutant> = if a.only.is_empty() {
        all
    } else {
        all.into_iter().filter(|m| a.only.contains(&m.id)).collect()
    };
    let strict: Vec<&std::path::Path> = a.corpus.iter().map(PathBuf::as_path).collect();
    let lenient: Vec<&std::path::Path> = a.extra.iter().map(PathBuf::as_path).collect();
    let corpus = match Corpus::load(&strict, &lenient, spec) {
        Ok(c) => c,
        Err(e) => {
            eprintln!("spec_mutants: cannot read the corpus: {e}");
            return ExitCode::FAILURE;
        }
    };
    let mut ok = true;
    for (name, why) in &corpus.skipped {
        match why {
            Skip::NoAnalysis => {}
            Skip::Baseline(want, got) => {
                ok = false;
                println!(
                    "{name}: the spec does not give the markers: want {want:?}, found {got:?}"
                );
            }
            Skip::Spec(e) => {
                ok = false;
                println!("{name}: the spec does not evaluate: {e}");
            }
        }
    }
    eprintln!(
        "spec mutants: {} mutants on {} programs ({} left out: other options)",
        ms.len(),
        corpus.cases.len(),
        corpus.lenient
    );
    let result = run(&corpus, &ms, a.jobs);
    let mut survivors = Vec::new();
    let mut killed = 0usize;
    for (m, k) in ms.iter().zip(&result) {
        match k {
            Some(_) => killed += 1,
            None => survivors.push(m),
        }
    }
    println!(
        "spec mutants: {} valid ({invalid} not valid), {killed} killed, {} survive",
        ms.len(),
        survivors.len()
    );
    if !a.only.is_empty() {
        for (m, k) in ms.iter().zip(&result) {
            if let Some(c) = k {
                println!("{}: killed by {c}", m.id);
                continue;
            }
            println!("{}: SURVIVES  line {}: {}", m.id, m.line, m.text);
            if let Some(w) = random_witness(spec, &m.program, a.random, 1) {
                println!("  random facts that tell it apart:\n{w}");
            } else {
                println!("  no random facts tell it apart in {} tries", a.random);
            }
        }
        return if ok {
            ExitCode::SUCCESS
        } else {
            ExitCode::FAILURE
        };
    }
    let ledger = match std::fs::read_to_string(&a.ledger)
        .map_err(|e| e.to_string())
        .and_then(|t| read_ledger(&t))
    {
        Ok(l) => l,
        Err(e) => {
            eprintln!("spec_mutants: {}: {e}", a.ledger.display());
            return ExitCode::FAILURE;
        }
    };
    let known: BTreeMap<&str, &str> = ledger
        .iter()
        .map(|e| (e.id.as_str(), e.reason.as_str()))
        .collect();
    let mut new = 0usize;
    let mut lines = Vec::new();
    for m in &survivors {
        if let Some(r) = known.get(m.id.as_str()) {
            lines.push(format!("{}  {r}", m.id));
        } else {
            new += 1;
            let reason = first_reason(spec, m, a.random);
            println!(
                "NEW SURVIVOR {}  line {}: {}\n  {reason}",
                m.id, m.line, m.text
            );
            lines.push(format!("{}  {reason}", m.id));
        }
    }
    if a.write {
        let old = std::fs::read_to_string(&a.ledger).unwrap_or_default();
        let head: String = old
            .lines()
            .take_while(|l| l.starts_with('#') || l.trim().is_empty())
            .flat_map(|l| [l, "\n"])
            .collect();
        let text = format!("{head}{}\n", lines.join("\n"));
        if let Err(e) = std::fs::write(&a.ledger, text) {
            eprintln!("spec_mutants: cannot write {}: {e}", a.ledger.display());
            return ExitCode::FAILURE;
        }
        println!(
            "spec mutants: wrote {} entries to {}",
            lines.len(),
            a.ledger.display()
        );
        return ExitCode::SUCCESS;
    }
    let live: std::collections::BTreeSet<&str> = survivors.iter().map(|m| m.id.as_str()).collect();
    let mut stale = 0usize;
    for e in &ledger {
        if !live.contains(e.id.as_str()) {
            stale += 1;
            println!(
                "STALE LEDGER ENTRY {} (killed now, or its rule changed): {}",
                e.id, e.reason
            );
        }
    }
    println!(
        "spec mutants: {} survivors in the ledger, {new} new, {stale} stale entries",
        survivors.len() - new
    );
    if new > 0 || stale > 0 || !ok {
        return ExitCode::FAILURE;
    }
    ExitCode::SUCCESS
}
