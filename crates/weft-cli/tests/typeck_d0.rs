//! Test D0, part 2 (plan stages R1 and R2): the standalone type pass
//! (`weft_sema::thir::typeck`) gives the same THIR tables and the same
//! W01xx and W0504 diagnostics as the old lowering.
//!
//! `corpus` runs on the programs of `tests/programs`. `tier1` runs on each
//! program of the tier-1 manifest (`tests/gate/manifest-tier1.tsv`); it is
//! slow, so it is ignored by default:
//!
//! ```text
//! cargo test --release -p weft-cli --test typeck_d0 -- --ignored --nocapture
//! ```

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;

/// The root of the repository.
fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

/// Runs D0 part 2 on the program at `path`. Returns the differences as
/// lines of text, or an error text.
fn check(path: &Path) -> Result<Vec<String>, String> {
    let pkg = weft_cli::package::load(path).map_err(|e| format!("{e:#}"))?;
    // The tables of the old lowering: name the old pipeline.
    let opts = weft_sema::Options {
        facts: weft_sema::FactGen::Old,
        ..pkg.options(weft_cli::package::Profile::default())
    };
    let units = pkg.units.clone();
    let out = std::panic::catch_unwind(move || {
        let a = weft_sema::analyze(&units, opts);
        weft_sema::thir::typeck::d0_part2(&a)
    })
    .map_err(|_| "panic".to_string())?;
    Ok(out
        .iter()
        .map(|d| {
            let at = pkg.files.get(d.unit).map_or(0, |f| f.line_col(d.span.lo).0);
            format!("{}:{at} {}: {}", path.display(), d.body, d.text)
        })
        .collect())
}

/// Runs D0 part 2 on each path, on a few threads. Returns the differences
/// and the error texts.
fn run(paths: &[PathBuf]) -> Vec<String> {
    let next = AtomicUsize::new(0);
    let out = Mutex::new(Vec::new());
    let workers = std::thread::available_parallelism().map_or(2, |n| n.get().min(8));
    std::thread::scope(|s| {
        for _ in 0..workers {
            s.spawn(|| loop {
                let i = next.fetch_add(1, Ordering::Relaxed);
                let Some(p) = paths.get(i) else { break };
                let lines = match check(p) {
                    Ok(lines) => lines,
                    Err(e) if e == "panic" => vec![format!("{}: panic", p.display())],
                    // A program that does not load has no bodies.
                    Err(e) => {
                        if std::env::var("WEFT_D0P2_LOADS").is_ok() {
                            eprintln!("{}: {e}", p.display());
                        }
                        Vec::new()
                    }
                };
                if let Ok(mut o) = out.lock() {
                    o.extend(lines);
                }
            });
        }
    });
    let mut out = out.into_inner().unwrap_or_default();
    out.sort();
    out
}

fn report(diffs: &[String]) {
    let limit: usize = std::env::var("WEFT_D0P2_SHOW")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(40);
    for d in diffs.iter().take(limit) {
        eprintln!("{d}");
    }
    eprintln!("{} differences", diffs.len());
}

#[test]
fn corpus() {
    let dir = repo().join("tests/programs");
    let mut paths: Vec<PathBuf> = std::fs::read_dir(&dir)
        .expect("tests/programs")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    let diffs = run(&paths);
    report(&diffs);
    assert!(
        diffs.is_empty(),
        "D0 part 2 found {} differences",
        diffs.len()
    );
}

#[test]
#[ignore = "slow: each program of tier 1"]
fn tier1() {
    let root = repo();
    let manifest = std::env::var("WEFT_D0P2_MANIFEST").map_or_else(
        |_| root.join("tests/gate/manifest-tier1.tsv"),
        PathBuf::from,
    );
    let text = std::fs::read_to_string(&manifest).expect("the tier-1 manifest");
    let probes = std::env::var("WEFT_PROBES").ok().map(PathBuf::from);
    let paths: Vec<PathBuf> = text
        .lines()
        .skip(1)
        .filter_map(|l| l.split('\t').nth(1))
        .map(|p| {
            let at = root.join(p);
            match (&probes, at.exists()) {
                (Some(dir), false) => dir.join(p),
                _ => at,
            }
        })
        .collect();
    let diffs = run(&paths);
    if let Ok(out) = std::env::var("WEFT_D0P2_OUT") {
        let _ = std::fs::write(out, diffs.join("\n"));
    }
    report(&diffs);
    assert!(
        diffs.is_empty(),
        "D0 part 2 found {} differences",
        diffs.len()
    );
}
