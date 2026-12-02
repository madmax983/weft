//! The program corpus: every design doc example and one negative program per rule.

#![allow(clippy::unwrap_used, clippy::expect_used)]
//!
//! A line that ends with `//~ CODE ...` expects those error codes on that line.
//! A code that occurs two times expects two errors with that code: the test
//! counts the errors. The test checks with the default options: the `ir`
//! pipeline from plan stage C3. The codes after the word `old:` are the result
//! of the old pipeline on that line (`--facts=old`), and the test `corpus_old`
//! checks them (see `common::expected_for`).
//! The words `stealable` and `pinned` after `//~` expect each task closure on
//! that line to be stealable, or not. A file that uses one of these words must
//! mark every line with a task closure.
//! The file markers `// weft: library` and `// weft: no-runtime` set the options,
//! as in `weft check`. For every body, the production checker must agree with
//! the Datalog spec. Each rule of the spec must fire, and each violation
//! relation of the spec and `stealable` must hold, for some body of the corpus.

mod common;

use std::collections::BTreeSet;
use std::fmt::Write as _;
use std::fs;
use std::path::Path;

use common::{actual, expected_for, write_disagreements, Marks, Pipeline, TASK_WORDS};
use weft_check::{bridge, check_source, Checked};
use weft_datalog::{evaluate, parse_program_named, EvalOptions, Value};
use weft_sema::Options;
use weft_syntax::SourceFile;

/// Returns `(line, stealable or pinned)` for each task closure of the root unit.
fn task_lines(checked: &Checked, file: &SourceFile) -> Marks {
    let mut out = BTreeSet::new();
    for (b, r) in checked.analysis.bodies.iter().zip(&checked.reports) {
        if b.unit != 1 {
            continue;
        }
        for (i, t) in b.facts.tasks.iter().enumerate() {
            let stealable = r.violations.stealable.iter().any(|s| s.index() == i);
            let word = TASK_WORDS[usize::from(!stealable)];
            out.insert((file.line(t.span), word.to_string()));
        }
    }
    out
}

fn run(path: &Path) -> Result<(), String> {
    run_with(path, Pipeline::Ir)
}

/// [`run`] with the pipeline `pipe`: the default options for
/// [`Pipeline::Ir`], and `--facts=old` for [`Pipeline::Old`].
fn run_with(path: &Path, pipe: Pipeline) -> Result<(), String> {
    let src = fs::read_to_string(path).map_err(|e| e.to_string())?;
    let name = path
        .file_name()
        .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
    let unknown: Vec<&str> = weft_sema::marker_words(&src)
        .into_iter()
        .map(|(_, w)| w)
        .filter(|w| !weft_sema::MARKERS.contains(w))
        .collect();
    if !unknown.is_empty() {
        return Err(format!("unknown file markers {unknown:?}"));
    }
    let mut opts = Options::from_markers(&src);
    if pipe == Pipeline::Old {
        opts.facts = weft_sema::FactGen::Old;
    }
    let checked = check_source(&name, &src, opts);
    let file = SourceFile::new(&name, src.as_str());
    let found = actual(&checked, &file);
    let (want, want_tasks) = expected_for(&src, pipe);
    let mut msg = String::new();
    if found != want {
        let _ = writeln!(msg, "{name}: expected {want:?}\n  found {found:?}");
        for d in &checked.diags {
            msg.push_str(&d.render(&file));
        }
    }
    if !want_tasks.is_empty() {
        let tasks = task_lines(&checked, &file);
        if tasks != want_tasks {
            let _ = writeln!(
                msg,
                "{name}: expected tasks {want_tasks:?}\n  found {tasks:?}"
            );
        }
    }
    write_disagreements(&name, &checked, &mut msg);
    if msg.is_empty() {
        Ok(())
    } else {
        Err(msg)
    }
}

fn corpus_paths() -> Vec<std::path::PathBuf> {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs");
    let mut paths: Vec<_> = fs::read_dir(&dir)
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    paths
}

/// Each rule of the spec derives a fact for at least one body of the corpus, and
/// each violation relation and `stealable` hold for one. One probe rule
/// `rule_fired(I)` with the body of rule `I` for each rule `I` shows the rules.
/// So a new rule, also one that derives no sink relation, needs a corpus
/// program.
#[test]
fn corpus_exercises_every_rule() {
    let spec = bridge::spec();
    let mut probes = String::new();
    for (i, rule) in spec.rules().iter().enumerate() {
        let body: Vec<String> = rule.body.iter().map(ToString::to_string).collect();
        let _ = writeln!(probes, "rule_fired({i}) :- {}.", body.join(", "));
    }
    let mut program = spec.clone();
    program.extend(parse_program_named("rule probes", &probes).expect("the probes parse"));
    let mut want: BTreeSet<&str> = bridge::VIOLATION_RELATIONS.into_iter().collect();
    want.insert("stealable");
    let (mut seen, mut fired, mut fired_old) = (BTreeSet::new(), BTreeSet::new(), BTreeSet::new());
    // The facts of the default pipeline must fire each rule and derive each
    // sink. The one exception: the `ir` facts have no `footprint` (a clause
    // runs at the node of its perform), so a rule with `footprint` in its
    // body fires only on the old facts. Up to plan stage R0k-b1' a program
    // out of scope of the `ir` pipeline (`83_kept_values`) gave those facts
    // with the default options. Such a rule must fire on the old facts.
    let runs = corpus_paths().into_iter().flat_map(|path| {
        let src = fs::read_to_string(&path).expect("the program is readable");
        let mut old = Options::from_markers(&src);
        old.facts = weft_sema::FactGen::Old;
        [(false, Options::from_markers(&src)), (true, old)]
            .map(|(is_old, o)| (is_old, src.clone(), o))
    });
    for (is_old, src, opts) in runs {
        let checked = check_source("corpus.wf", &src, opts);
        for b in &checked.analysis.bodies {
            let opts = EvalOptions { provenance: false };
            let out = evaluate(&program, bridge::database(&b.facts), opts).expect("the spec runs");
            if !is_old {
                for rel in &want {
                    if !out.tuples(rel).is_empty() {
                        seen.insert(*rel);
                    }
                }
            }
            for t in out.tuples("rule_fired") {
                if let [Value::Int(i)] = t.as_slice() {
                    if is_old {
                        fired_old.insert(*i);
                    } else {
                        fired.insert(*i);
                    }
                }
            }
        }
    }
    let missing: Vec<&&str> = want.iter().filter(|r| !seen.contains(*r)).collect();
    assert!(missing.is_empty(), "no corpus program derives {missing:?}");
    let old_only = |r: &weft_datalog::Rule| {
        r.body
            .iter()
            .any(|a| a.to_string().starts_with("footprint("))
    };
    let missing: Vec<String> = spec
        .rules()
        .iter()
        .enumerate()
        .filter(|(i, r)| {
            let Ok(i) = i64::try_from(*i) else {
                return true;
            };
            !(fired.contains(&i) || (old_only(r) && fired_old.contains(&i)))
        })
        .map(|(_, r)| format!("{}: {r}", r.loc))
        .collect();
    assert!(
        missing.is_empty(),
        "no corpus program fires these rules:\n{}",
        missing.join("\n")
    );
}

/// Each violation of the spec has one diagnostic that reports it
/// (`Diagnostic::facts`), and each fact that a diagnostic reports is a
/// violation of the spec. So `weft check --explain` links each derivation to
/// one diagnostic.
#[test]
fn each_violation_has_one_diagnostic() {
    violations_have_one_diagnostic(Options::from_markers);
}

/// `each_violation_has_one_diagnostic` with the `ir` pipeline and the
/// groups A to D (plan stage F17): the W0313 check of the `ir` pipeline
/// stays in Rust, and its diagnostic reports no fact of the spec.
#[test]
fn each_violation_has_one_diagnostic_in_ir_mode() {
    violations_have_one_diagnostic(|src| Options {
        facts: weft_sema::FactGen::Ir,
        ir_groups: weft_sema::Groups::parse("ABCD").unwrap_or(weft_sema::Groups::NONE),
        ..Options::from_markers(src)
    });
}

/// Each violation of the spec in the facts of each corpus program, checked
/// with the options `opts`, has one diagnostic that reports it, and each
/// fact that a diagnostic reports is a violation.
fn violations_have_one_diagnostic(opts: impl Fn(&str) -> Options) {
    let mut bad = Vec::new();
    for path in corpus_paths() {
        let src = fs::read_to_string(&path).expect("the program is readable");
        let name = path
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let checked = check_source(&name, &src, opts(&src));
        if checked.refused() {
            // W0708: the checker does not run on the facts (ADR 0016).
            continue;
        }
        let mut spec_keys = BTreeSet::new();
        for (i, b) in checked.analysis.bodies.iter().enumerate() {
            let out = bridge::evaluate_spec(&b.facts, false).expect("the spec runs");
            for rel in bridge::VIOLATION_RELATIONS {
                for t in out.tuples(rel) {
                    let key = bridge::body_key(i, &out.display_tuple(rel, &t));
                    let n = checked
                        .diags
                        .iter()
                        .filter(|d| d.facts.contains(&key))
                        .count();
                    if n != 1 {
                        bad.push(format!("{name}: `{key}` has {n} diagnostics"));
                    }
                    spec_keys.insert(key);
                }
            }
        }
        for d in &checked.diags {
            for key in d.facts.iter().filter(|k| !spec_keys.contains(*k)) {
                bad.push(format!(
                    "{name}: {} reports `{key}`, which the spec does not derive",
                    d.code
                ));
            }
        }
    }
    assert!(bad.is_empty(), "{}", bad.join("\n"));
}

#[test]
fn corpus() {
    let paths = corpus_paths();
    assert!(paths.len() >= 10, "the corpus is missing");
    let failures: Vec<String> = paths.iter().filter_map(|p| run(p).err()).collect();
    assert!(
        failures.is_empty(),
        "{} of {} programs failed:\n{}",
        failures.len(),
        paths.len(),
        failures.join("\n")
    );
}

/// The old pipeline stays behind `--facts=old` until plan stage R3: each
/// program gives the codes of its `old:` markers, and the codes of the
/// markers with no `old:` word, with the old pipeline.
#[test]
fn corpus_old() {
    let paths = corpus_paths();
    let failures: Vec<String> = paths
        .iter()
        .filter_map(|p| run_with(p, Pipeline::Old).err())
        .collect();
    assert!(
        failures.is_empty(),
        "{} of {} programs failed with --facts=old:\n{}",
        failures.len(),
        paths.len(),
        failures.join("\n")
    );
}

/// Returns each corpus number that more than one file name has, with the
/// names. The number is the part of the name before the first `_`, so
/// `19_no_runtime` and `19b_no_runtime_bad` have different numbers.
fn shared_numbers<'a>(names: impl IntoIterator<Item = &'a str>) -> Vec<(String, Vec<&'a str>)> {
    let mut by_number: std::collections::BTreeMap<String, Vec<&str>> =
        std::collections::BTreeMap::new();
    for name in names {
        let number = name.split('_').next().unwrap_or(name);
        by_number.entry(number.to_string()).or_default().push(name);
    }
    by_number.into_iter().filter(|(_, v)| v.len() > 1).collect()
}

/// Each corpus program has a number of its own, so that a reference such as
/// "corpus 33" names one file.
#[test]
fn corpus_numbers_are_unique() {
    let shared = shared_numbers(["31_a.wf", "31_b.wf", "19_c.wf", "19b_c_bad.wf"]);
    assert_eq!(shared, vec![("31".to_string(), vec!["31_a.wf", "31_b.wf"])]);
    let names: Vec<String> = corpus_paths()
        .iter()
        .filter_map(|p| p.file_name().map(|n| n.to_string_lossy().into_owned()))
        .collect();
    let shared = shared_numbers(names.iter().map(String::as_str));
    assert!(
        shared.is_empty(),
        "corpus numbers with two files: {shared:?}"
    );
}
