//! Tests of the oracle cache (plan `docs/plan/core-ir.md`, stage G4).
//!
//! The programs are in `tests/data`. That directory is not a root of tier 1.

use std::path::{Path, PathBuf};
use std::time::Duration;

use weft_gate::manifest::{Entry, Manifest, Mode};
use weft_gate::oracle::{self, Cache, Outcome, Row, Settings, Verdict};

fn data() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/data")
}

fn repo() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn entry(path: &str) -> Entry {
    Entry {
        hash: format!("hash-of-{path}"),
        path: path.to_string(),
        set: "data".to_string(),
        mode: Mode::File,
        has_main: true,
        has_tests: false,
        others: Vec::new(),
    }
}

/// Settings with one worker, on the worker thread.
fn settings(limit: Duration, max_steps: Option<u64>) -> Settings {
    Settings {
        workers: 1,
        limit,
        max_steps,
        ..Settings::default()
    }
}

/// Settings with child processes of the `weft-gate` program of this build.
fn isolated(limit: Duration, max_steps: Option<u64>, max_memory_mb: u64) -> Settings {
    Settings {
        workers: 2,
        limit,
        max_steps,
        max_memory_mb,
        exe: Some(PathBuf::from(env!("CARGO_BIN_EXE_weft-gate"))),
        fact_oracle: false,
        groups: None,
        runs: oracle::CONFIGS.len(),
    }
}

/// Runs the entries on the pool and gives the outcomes in the order of the
/// entries.
fn run_all(base: &Path, entries: Vec<Entry>, s: &Settings) -> Vec<Outcome> {
    let n = entries.len();
    let mut out: Vec<Option<Outcome>> = vec![None; n];
    oracle::run_all(base, entries, s, |i, o| {
        assert!(out[i].is_none(), "two outcomes for entry {i}");
        out[i] = Some(o);
    })
    .expect("run the pool");
    out.into_iter()
        .enumerate()
        .map(|(i, o)| o.unwrap_or_else(|| panic!("no outcome for entry {i}")))
        .collect()
}

fn verdict_of(path: &str) -> Outcome {
    oracle::run_entry(
        &data(),
        &entry(path),
        &settings(oracle::LIMIT, Some(1_000_000)),
    )
}

#[test]
fn a_dangling_read_gives_fault() {
    let o = verdict_of("oracle_dangling.wf");
    assert_eq!(o.verdict, Verdict::Fault, "{}", o.detail);
    assert!(o.detail.contains("dangling"), "{}", o.detail);
    assert!(o.detail.contains("seed 1, workers 1"), "{}", o.detail);
}

#[test]
fn an_index_out_of_bounds_gives_benign() {
    let o = verdict_of("oracle_bounds.wf");
    assert_eq!(o.verdict, Verdict::Benign, "{}", o.detail);
    assert!(o.detail.contains("out of bounds"), "{}", o.detail);
}

#[test]
fn a_fail_gives_fail() {
    let o = verdict_of("oracle_fail.wf");
    assert_eq!(o.verdict, Verdict::Fail, "{}", o.detail);
    assert!(o.detail.contains("stop here"), "{}", o.detail);
}

#[test]
fn a_clean_program_gives_clean() {
    let o = verdict_of("clean.wf");
    assert_eq!(o.verdict, Verdict::Clean, "{}", o.detail);
}

#[test]
fn no_main_and_no_test_gives_not_runnable() {
    let o = verdict_of("oracle_no_main.wf");
    assert_eq!(o.verdict, Verdict::NotRunnable, "{}", o.detail);
}

#[test]
fn a_program_with_test_blocks_runs_the_tests() {
    let o = verdict_of("oracle_tests.wf");
    assert_eq!(o.verdict, Verdict::Fail, "{}", o.detail);
    assert!(o.detail.contains("test `stops`"), "{}", o.detail);
    assert!(o.detail.contains("the test stops here"), "{}", o.detail);
}

#[test]
fn a_package_runs() {
    let o = oracle::run_entry(
        &data(),
        &Entry {
            mode: Mode::Package,
            ..entry("w0601_pkg")
        },
        &settings(oracle::LIMIT, Some(1_000_000)),
    );
    assert_ne!(o.verdict, Verdict::NotRunnable, "{}", o.detail);
}

#[test]
fn a_file_that_cannot_be_read_gives_not_runnable() {
    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(dir.path().join("latin1.wf"), b"fn main() {} // \xe9\n").expect("write");
    let o = oracle::run_entry(
        dir.path(),
        &entry("latin1.wf"),
        &settings(oracle::LIMIT, None),
    );
    assert_eq!(o.verdict, Verdict::NotRunnable, "{}", o.detail);
    assert!(!o.detail.contains(&dir.path().display().to_string()));
}

#[test]
fn an_endless_loop_gives_timeout_at_the_step_limit() {
    let o = verdict_of("oracle_loop.wf");
    assert_eq!(o.verdict, Verdict::Timeout, "{}", o.detail);
    assert!(o.detail.contains("step limit"), "{}", o.detail);
}

#[test]
fn an_endless_loop_gives_timeout_at_the_time_limit() {
    // No step limit: the parent stops the child after the time limit of each
    // run.
    let s = isolated(Duration::from_millis(300), None, 2048);
    let out = run_all(&data(), vec![entry("oracle_loop.wf")], &s);
    assert_eq!(out[0].verdict, Verdict::Timeout, "{}", out[0].detail);
    assert!(
        out[0]
            .detail
            .contains("seed 1, workers 1: the run takes more than 300 ms"),
        "{}",
        out[0].detail
    );
}

#[test]
fn an_endless_recursion_gives_timeout_at_the_memory_limit() {
    let s = isolated(Duration::from_secs(30), None, 200);
    let out = run_all(&data(), vec![entry("oracle_recursion.wf")], &s);
    assert_eq!(out[0].verdict, Verdict::Timeout, "{}", out[0].detail);
    assert!(
        out[0].detail.contains("more than 200 MB of memory"),
        "{}",
        out[0].detail
    );
}

#[test]
fn a_child_process_gives_the_verdict_of_a_worker_thread() {
    let names = [
        "oracle_dangling.wf",
        "oracle_bounds.wf",
        "oracle_fail.wf",
        "clean.wf",
        "oracle_no_main.wf",
        "oracle_tests.wf",
        "oracle_loop.wf",
        "gone.wf",
    ];
    let entries: Vec<Entry> = names.iter().map(|n| entry(n)).collect();
    let steps = Some(1_000_000);
    let child = run_all(
        &data(),
        entries.clone(),
        &isolated(oracle::LIMIT, steps, 2048),
    );
    let thread = run_all(&data(), entries, &settings(oracle::LIMIT, steps));
    assert_eq!(child, thread);
}

#[test]
fn the_verdict_is_the_first_in_the_order() {
    use Verdict::{Benign, Clean, Fail, Fault, NotRunnable, Timeout};
    assert_eq!(
        Verdict::ALL,
        [Fault, Timeout, Fail, Benign, Clean, NotRunnable]
    );
    assert!(Fault < Timeout && Timeout < Fail && Fail < Benign && Benign < Clean);
    for v in Verdict::ALL {
        assert_eq!(Verdict::parse(v.name()), Some(v));
    }
    assert_eq!(Verdict::NotRunnable.name(), "not-runnable");
}

#[test]
fn the_six_configurations_are_those_of_the_harness() {
    assert_eq!(
        oracle::CONFIGS,
        [(1, 1), (2, 4), (3, 2), (7, 4), (11, 1), (42, 3)]
    );
}

/// The texts of the Python list `NAME = [...]` in `text`.
fn python_list(text: &str, name: &str) -> Vec<String> {
    let start = text
        .find(&format!("\n{name} = ["))
        .unwrap_or_else(|| panic!("no list `{name}`"));
    let rest = &text[start..];
    let end = rest.find(']').expect("the end of the list");
    rest[..end]
        .split('"')
        .skip(1)
        .step_by(2)
        .map(ToString::to_string)
        .collect()
}

#[test]
fn the_benign_texts_are_those_of_the_harness() {
    let file = repo().join("tools/gate/gen/harness.py");
    let text = std::fs::read_to_string(&file).expect("read harness.py");
    let texts = python_list(&text, "BENIGN");
    assert_eq!(texts.len(), 11);
    assert_eq!(oracle::BENIGN.to_vec(), texts);
    assert!(oracle::is_benign(
        "runtime error: index 3 is out of bounds (length 1)"
    ));
    assert!(oracle::is_benign("runtime error: integer overflow"));
    assert!(!oracle::is_benign(
        "runtime error: oracle: a read of a freed cell (a dangling reference)"
    ));
}

#[test]
fn the_cache_name_is_the_ir_cache() {
    assert_eq!(oracle::CACHE_NAME, "oracle-ir.tsv");
}

/// Plan stage R4: the interpreter has only the IR engine. A program with a
/// body that has no IR (here a type error) does not run, on the worker
/// thread and in a child process. Before R4 the AST engine ran it.
#[test]
fn a_program_with_no_ir_is_not_runnable() {
    let dir = tempfile::tempdir().expect("temp dir");
    std::fs::write(
        dir.path().join("no_ir.wf"),
        "fn main() {\n let x: u64 = true\n print(x)\n}\n",
    )
    .expect("write");
    for s in [
        settings(oracle::LIMIT, Some(1_000_000)),
        isolated(oracle::LIMIT, Some(1_000_000), oracle::MAX_MEMORY_MB),
    ] {
        let out = run_all(dir.path(), vec![entry("no_ir.wf")], &s);
        assert_eq!(out[0].verdict, Verdict::NotRunnable, "{:?}", out[0]);
        assert!(
            out[0].detail.contains("the program has no IR"),
            "{:?}",
            out[0]
        );
    }
}

fn row(hash: &str, interp: &str, verdict: Verdict, path: &str) -> Row {
    Row {
        hash: hash.to_string(),
        interp: interp.to_string(),
        verdict,
        detail: "seed 1, workers 1: a\ttab and a\nline feed".to_string(),
        path: path.to_string(),
    }
}

#[test]
fn the_cache_reads_back_its_text() {
    let mut cache = Cache::default();
    cache.insert(row("h2", "i1", Verdict::Clean, "b c:d.wf"));
    cache.insert(row("h1", "i1", Verdict::Fault, "a.wf"));
    let text = cache.to_tsv();
    assert!(text.starts_with(oracle::HEADER));
    // The rows are in the order of the paths. A tab or a line feed in a
    // detail becomes a space.
    let lines: Vec<&str> = text.lines().collect();
    assert_eq!(lines.len(), 4);
    assert_eq!(lines[1], "interp\ti1");
    assert!(lines[2].starts_with("h1\tfault\t"));
    assert!(lines[2].ends_with("\ta.wf"));
    assert_eq!(lines[2].split('\t').count(), 4);
    let back = Cache::from_tsv(&text).expect("read the cache");
    assert_eq!(back.to_tsv(), text);
    assert_eq!(back.len(), 2);
    let r = back.get("h2", "i1").expect("a row");
    assert_eq!(r.path, "b c:d.wf");
    assert_eq!(r.detail, "seed 1, workers 1: a tab and a line feed");
}

/// A change of the interpreter changes one line of the file when the verdicts
/// stay the same, so two branches do not conflict in each row.
#[test]
fn a_new_interpreter_changes_one_line() {
    let text = |interp: &str| {
        let mut cache = Cache::default();
        cache.insert(row("h1", interp, Verdict::Clean, "a.wf"));
        cache.insert(row("h2", interp, Verdict::Clean, "b.wf"));
        cache.to_tsv()
    };
    let (old, new) = (text("i1"), text("i2"));
    let changed = old.lines().zip(new.lines()).filter(|(a, b)| a != b).count();
    assert_eq!(changed, 1);
    assert_eq!(old.lines().count(), new.lines().count());
}

/// The journal adds rows of a new interpreter at the end of an old file. Each
/// row has the hash of the last interpreter line above it.
#[test]
fn a_cache_can_hold_rows_of_two_interpreters() {
    let mut cache = Cache::default();
    cache.insert(row("h1", "i1", Verdict::Clean, "a.wf"));
    let mut text = cache.to_tsv();
    text.push_str("interp\ti2\nh1\tfault\tx\ta.wf\n");
    let back = Cache::from_tsv(&text).expect("read the cache");
    assert_eq!(back.len(), 2);
    assert_eq!(
        back.get("h1", "i1").map(|r| r.verdict),
        Some(Verdict::Clean)
    );
    assert_eq!(
        back.get("h1", "i2").map(|r| r.verdict),
        Some(Verdict::Fault)
    );
    assert_eq!(Cache::from_tsv(&back.to_tsv()).expect("read again"), back);
}

/// A tier-2 cache takes hours to compute, so a file of the old format (with the
/// interpreter hash in each row) stays useful.
#[test]
fn a_cache_file_of_the_old_format_reads() {
    let text = "hash\tinterp\tverdict\tdetail\tpath\nh1\ti1\tfault\tx\ta.wf\n";
    let cache = Cache::from_tsv(text).expect("read the old format");
    let r = cache.get("h1", "i1").expect("a row");
    assert_eq!((r.verdict, r.path.as_str()), (Verdict::Fault, "a.wf"));
}

#[test]
fn a_row_of_another_interpreter_is_a_miss() {
    let mut cache = Cache::default();
    cache.insert(row("h1", "old-interp", Verdict::Fault, "a.wf"));
    assert!(cache.get("h1", "old-interp").is_some());
    assert!(cache.get("h1", "new-interp").is_none());
    assert!(cache.get("h2", "old-interp").is_none());
}

#[test]
fn a_bad_cache_line_is_an_error() {
    let text = format!("{}\ninterp\ti1\nh1\tmaybe\tx\ta.wf\n", oracle::HEADER);
    assert!(Cache::from_tsv(&text).is_err());
    let text = format!("{}\ninterp\ti1\nh1\tfault\n", oracle::HEADER);
    assert!(Cache::from_tsv(&text).is_err());
    // A row with no interpreter line above it.
    let text = format!("{}\nh1\tfault\tx\ta.wf\n", oracle::HEADER);
    assert!(Cache::from_tsv(&text).is_err());
    // A line of the cache format before plan stage R4 (with an engine column).
    let text = format!("{}\nh1\tast\ti1\tfault\tx\ta.wf\n", oracle::HEADER);
    assert!(Cache::from_tsv(&text).is_err());
}

#[test]
fn a_cache_hit_skips_the_run() {
    // The file does not exist, so a run gives `not-runnable`. The cached row
    // gives `fault`.
    let mut cache = Cache::default();
    cache.insert(row("hash-of-gone.wf", "i1", Verdict::Fault, "gone.wf"));
    let entries = vec![entry("gone.wf"), entry("clean.wf")];
    let s = settings(oracle::LIMIT, Some(1_000_000));
    let mut rows = Vec::new();
    let summary = oracle::oracle(&data(), entries, &cache, "i1", &s, |r, hit| {
        rows.push((r, hit));
    })
    .expect("run the oracle");
    assert_eq!((summary.hits, summary.runs), (1, 1));
    rows.sort_by(|a, b| a.0.path.cmp(&b.0.path));
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].0.path, "clean.wf");
    assert_eq!((rows[0].0.verdict, rows[0].1), (Verdict::Clean, false));
    assert_eq!(rows[0].0.interp, "i1");
    assert_eq!(rows[0].0.hash, "hash-of-clean.wf");
    assert_eq!((rows[1].0.verdict, rows[1].1), (Verdict::Fault, true));
    assert_eq!(summary.counts.get(&Verdict::Fault), Some(&1));
    assert_eq!(summary.counts.get(&Verdict::Clean), Some(&1));
}

#[test]
fn the_interpreter_hash_follows_its_sources() {
    let dir = tempfile::tempdir().expect("temp dir");
    let src = dir.path().join(oracle::INTERP_SRC);
    std::fs::create_dir_all(src.join("machine")).expect("make dirs");
    std::fs::write(src.join("lib.rs"), "fn a() {}\n").expect("write");
    std::fs::write(src.join("machine/mod.rs"), "fn b() {}\n").expect("write");
    let h1 = oracle::interp_hash(dir.path()).expect("hash");
    assert_eq!(h1.len(), 64);
    assert_eq!(oracle::interp_hash(dir.path()).expect("hash"), h1);
    std::fs::write(src.join("machine/mod.rs"), "fn c() {}\n").expect("write");
    let h2 = oracle::interp_hash(dir.path()).expect("hash");
    assert_ne!(h1, h2);
    std::fs::write(src.join("machine/new.rs"), "").expect("write");
    assert_ne!(oracle::interp_hash(dir.path()).expect("hash"), h2);
}

/// The committed cache has a row for each program of tier 1, with the hash
/// of the interpreter sources of today.
#[test]
fn the_committed_cache_covers_tier_1() {
    let repo = repo();
    let manifest = std::fs::read_to_string(repo.join("tests/gate/manifest-tier1.tsv"))
        .expect("read the tier-1 manifest");
    let manifest = Manifest::from_tsv(&manifest).expect("parse the tier-1 manifest");
    let interp = oracle::interp_hash(&repo).expect("hash the interpreter sources");
    let name = oracle::CACHE_NAME;
    let file = repo.join("tests/gate").join(name);
    let text = std::fs::read_to_string(&file).unwrap_or_else(|e| panic!("read {name}: {e}"));
    let cache = Cache::from_tsv(&text).unwrap_or_else(|e| panic!("parse {name}: {e}"));
    let missing: Vec<&str> = manifest
        .entries
        .iter()
        .filter(|e| cache.get(&e.hash, &interp).is_none())
        .map(|e| e.path.as_str())
        .collect();
    assert!(
        missing.is_empty(),
        "tests/gate/{name} has no row for {} programs of tier 1 with the \
         interpreter hash {interp} (first: {:?}). The interpreter sources or the \
         manifest changed. Run `cargo run -p weft-gate --release -- oracle --tier 1` \
         and commit the file.",
        missing.len(),
        missing.first(),
    );
    assert_eq!(
        cache.len(),
        manifest.entries.len(),
        "only tier-1 rows in {name}"
    );
    assert!(
        !repo.join("tests/gate/oracle-ast.tsv").exists(),
        "plan stage R4 removed the cache of the AST engine"
    );
}

/// The verdicts of the committed cache are the verdicts of the interpreter of
/// today, for the programs that people write (all of tier 1 but the probes).
///
/// The rows do not name the interpreter, so a merge can put rows of an old
/// interpreter below a new interpreter line with no conflict. This test finds
/// such a row. It does not compare a `timeout`, because that verdict depends on
/// the speed of the build, and a run that does not end takes a long time.
#[test]
fn the_committed_cache_agrees_with_a_new_run() {
    let repo = repo();
    let read = |name: &str| {
        std::fs::read_to_string(repo.join("tests/gate").join(name))
            .unwrap_or_else(|e| panic!("read {name}: {e}"))
    };
    let manifest = Manifest::from_tsv(&read("manifest-tier1.tsv")).expect("parse the manifest");
    let cache = Cache::from_tsv(&read(oracle::CACHE_NAME)).expect("parse the cache");
    let interp = oracle::interp_hash(&repo).expect("hash the interpreter sources");
    let entries: Vec<Entry> = manifest
        .entries
        .into_iter()
        .filter(|e| e.set != "probes")
        .filter(|e| {
            let old = cache.get(&e.hash, &interp);
            old.is_none_or(|r| r.verdict != Verdict::Timeout)
        })
        .collect();
    assert!(entries.len() > 300, "{} programs", entries.len());
    let s = Settings {
        workers: std::thread::available_parallelism().map_or(1, std::num::NonZeroUsize::get),
        ..isolated(
            oracle::LIMIT,
            Some(oracle::MAX_STEPS),
            oracle::MAX_MEMORY_MB,
        )
    };
    let mut stale = Vec::new();
    oracle::oracle(&repo, entries, &Cache::default(), &interp, &s, |new, _| {
        let old = cache.get(&new.hash, &interp).map(|r| r.verdict);
        if new.verdict != Verdict::Timeout && old != Some(new.verdict) {
            stale.push(format!("{}: {old:?}, now {:?}", new.path, new.verdict));
        }
    })
    .expect("run the oracle");
    assert!(
        stale.is_empty(),
        "tests/gate/{} is stale. Delete the file, run `cargo run -p weft-gate \
         --release -- oracle --tier 1` and commit it:\n{}",
        oracle::CACHE_NAME,
        stale.join("\n")
    );
}

/// The fact oracle (stage F9, `docs/ir.md` 8.5): a program in scope that the
/// `ir` pipeline accepts runs with it and passes; a program that the `ir`
/// pipeline rejects, and a program out of scope (a task that runs a callback
/// more than once, a fallback of stage R0j), do not run.
/// The child processes get `--fact-oracle`.
#[test]
fn the_fact_oracle_runs_the_accepted_programs_of_the_scope() {
    let on_thread = Settings {
        fact_oracle: true,
        ..settings(oracle::LIMIT, Some(1_000_000))
    };
    let child = Settings {
        fact_oracle: true,
        ..isolated(oracle::LIMIT, Some(1_000_000), oracle::MAX_MEMORY_MB)
    };
    for s in [&on_thread, &child] {
        let out = run_all(
            &data(),
            vec![
                entry("clean.wf"),
                entry("w0301.wf"),
                entry("fact_out_of_scope.wf"),
            ],
            s,
        );
        let classes: Vec<oracle::FactClass> = out.iter().map(oracle::fact_class).collect();
        assert_eq!(
            classes,
            vec![
                oracle::FactClass::Pass,
                oracle::FactClass::Rejected,
                oracle::FactClass::OutOfScope
            ],
            "{out:?}"
        );
    }
    // With the groups A and B on (the default groups from stage F10; A to
    // C from stage F13; and `--groups AB`), the loops are in scope: a
    // program whose loops end passes the fact oracle. (`--groups` adds to
    // the default groups, so no flag turns group B off.)
    let ab = weft_sema::Groups::parse("AB").ok();
    for groups in [None, ab] {
        let child = Settings {
            fact_oracle: true,
            groups,
            ..isolated(oracle::LIMIT, Some(1_000_000), oracle::MAX_MEMORY_MB)
        };
        let out = run_all(&data(), vec![entry("fact_loop.wf")], &child);
        let classes: Vec<oracle::FactClass> = out.iter().map(oracle::fact_class).collect();
        assert_eq!(
            classes,
            vec![oracle::FactClass::Pass],
            "{groups:?}: {out:?}"
        );
    }
    // A failure of the fact oracle is a failure class.
    let failed = Outcome {
        verdict: Verdict::Fault,
        detail: "seed 1, workers 1: runtime error: fact oracle (C4): in `main`".to_string(),
    };
    assert!(oracle::fact_class(&failed).is_failure());
    // A failure of the summary oracle (stage F13) is a failure class of its
    // own.
    let summary = Outcome {
        verdict: Verdict::Fault,
        detail: "seed 1, workers 1: runtime error: summary oracle (A3): in `main`".to_string(),
    };
    assert_eq!(oracle::fact_class(&summary), oracle::FactClass::Summary);
    assert!(oracle::fact_class(&summary).is_failure());
    // A failure of the clause cover (A5, stage F17.2) counts with the
    // summary oracle.
    let clause = Outcome {
        verdict: Verdict::Fault,
        detail: "seed 1, workers 1: runtime error: clause oracle (A5): in `k`".to_string(),
    };
    assert_eq!(oracle::fact_class(&clause), oracle::FactClass::Summary);
}
