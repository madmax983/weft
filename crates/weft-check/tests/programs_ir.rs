//! The program corpus with the facts of the core IR (plan stage F8).
//!
//! The test checks each program of `tests/programs` with `--facts=ir` and the
//! default construct groups (`weft_sema::DEFAULT_GROUPS`). For each program
//! in scope (plan §2.6), the errors must be the `//~` markers of the `ir`
//! pipeline (`common::expected_for`), and the checker must agree with the
//! spec on each body. A marker with the codes of the old pipeline after
//! `old:` (`//~ W0302 old: W0301`, plan stage C3) changes the class of the
//! program in the gate, so the gate ledger (`tests/gate/ledger.toml`) must
//! name the program, unless the old pipeline accepts it (then the program
//! is `fixed`).

#![allow(clippy::unwrap_used, clippy::expect_used)]

mod common;

use std::fmt::Write as _;
use std::fs;
use std::path::{Path, PathBuf};

use common::{actual, expected_for, has_pipeline_markers, write_disagreements, Pipeline};
use weft_check::check_source;
use weft_sema::Options;
use weft_syntax::SourceFile;

fn root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn corpus_paths() -> Vec<PathBuf> {
    let mut paths: Vec<_> = fs::read_dir(root().join("tests/programs"))
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    paths
}

/// The result of one program with the default groups: `None` if it is out
/// of scope, else the problems (empty if the program passes).
fn run(path: &Path) -> Option<String> {
    run_with(path, None)
}

/// [`run`] with the construct groups `groups` (the default groups if
/// `None`).
fn run_with(path: &Path, groups: Option<weft_sema::Groups>) -> Option<String> {
    let src = fs::read_to_string(path).expect("the program is readable");
    let name = path
        .file_name()
        .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
    let mut opts = Options::from_markers(&src);
    if let Some(g) = groups {
        opts.ir_groups = g;
    }
    let checked = check_source(&name, &src, opts);
    if !checked
        .analysis
        .ir_scope
        .as_ref()
        .is_some_and(weft_sema::Scope::in_scope)
    {
        return None;
    }
    let file = SourceFile::new(&name, src.as_str());
    let found = actual(&checked, &file);
    let (want, _) = expected_for(&src, Pipeline::Ir);
    let mut msg = String::new();
    if found != want {
        let _ = writeln!(msg, "{name}: expected {want:?}\n  found {found:?}");
        for d in &checked.diags {
            msg.push_str(&d.render(&file));
        }
    }
    write_disagreements(&name, &checked, &mut msg);
    Some(msg)
}

#[test]
fn the_corpus_in_scope_gives_the_markers_of_the_ir_pipeline() {
    let (mut in_scope, mut failures) = (0, Vec::new());
    for path in corpus_paths() {
        if let Some(msg) = run(&path) {
            in_scope += 1;
            if !msg.is_empty() {
                failures.push(msg);
            }
        }
    }
    eprintln!("{in_scope} programs of the corpus are in scope");
    // Stage F10 turns group B (loops) on: 28 programs at F10b. Stage F13
    // turns group C (closures and function values) on: 58 programs. Stage
    // F20 turns group F (type parameters) on: 125 programs.
    assert!(in_scope >= 125, "only {in_scope} programs are in scope");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
fn the_corpus_in_scope_of_the_groups_a_and_b_gives_the_markers_of_the_ir_pipeline() {
    // The groups of stage F10 (the preview of F10a, the default from F10b),
    // named here so that the test does not change when a later stage adds a
    // group. The loop programs of the corpus keep their markers.
    let ab = weft_sema::Groups::parse("AB").expect("the groups parse");
    let (mut in_scope, mut failures) = (0, Vec::new());
    for path in corpus_paths() {
        if let Some(msg) = run_with(&path, Some(ab)) {
            in_scope += 1;
            if !msg.is_empty() {
                failures.push(msg);
            }
        }
    }
    eprintln!("{in_scope} programs of the corpus are in scope of the groups A and B");
    assert!(in_scope >= 26, "only {in_scope} programs are in scope");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The groups A to E (plan stage F19 turns group E on): the corpus in
/// scope gives the markers of the `ir` pipeline.
#[test]
fn the_corpus_in_scope_of_the_groups_a_to_e_gives_the_markers_of_the_ir_pipeline() {
    let all = weft_sema::Groups::parse("ABCDE").expect("the groups parse");
    let (mut in_scope, mut failures) = (0, Vec::new());
    for path in corpus_paths() {
        if let Some(msg) = run_with(&path, Some(all)) {
            in_scope += 1;
            if !msg.is_empty() {
                failures.push(msg);
            }
        }
    }
    eprintln!("{in_scope} programs of the corpus are in scope of the groups A to E");
    assert!(in_scope >= 100, "only {in_scope} programs are in scope");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// All groups (plan stage F20 turns group F on): each program of the corpus
/// is in scope and gives the markers of the `ir` pipeline.
#[test]
fn the_corpus_in_scope_of_all_groups_gives_the_markers_of_the_ir_pipeline() {
    let (mut in_scope, mut failures) = (0, Vec::new());
    for path in corpus_paths() {
        if let Some(msg) = run_with(&path, Some(weft_sema::Groups::ALL)) {
            in_scope += 1;
            if !msg.is_empty() {
                failures.push(msg);
            }
        }
    }
    eprintln!("{in_scope} programs of the corpus are in scope of all groups");
    // 125 at stage F20: the others keep a fallback of an earlier stage.
    assert!(in_scope >= 125, "only {in_scope} programs are in scope");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

/// The precision programs of the corpus (plan stage C1): each one gives its
/// markers with `--facts=ir` and all groups. Four of them are in scope; the
/// other two keep the old pipeline, because an operation gives a function
/// value to a handler (stage F14), and the old pipeline gives the markers.
#[test]
fn the_precision_programs_of_the_corpus_keep_their_markers_with_the_ir_pipeline() {
    let in_scope = [
        "35_wild_places.wf",
        "102_wild_instances.wf",
        "103_wild_lend.wf",
        "125_multi_values.wf",
    ];
    let fallback = ["143_arg_roots.wf", "83_kept_values.wf"];
    for name in in_scope {
        let path = root().join("tests/programs").join(name);
        let msg = run_with(&path, Some(weft_sema::Groups::ALL));
        assert_eq!(msg.as_deref(), Some(""), "{name}");
    }
    for name in fallback {
        let path = root().join("tests/programs").join(name);
        let src = fs::read_to_string(&path).expect("the program is readable");
        let opts = Options {
            ir_groups: weft_sema::Groups::ALL,
            ..Options::from_markers(&src)
        };
        let checked = check_source(name, &src, opts);
        let file = SourceFile::new(name, src.as_str());
        let (want, _) = expected_for(&src, Pipeline::Ir);
        assert_eq!(actual(&checked, &file), want, "{name}");
    }
}

#[test]
fn the_old_word_selects_the_codes_of_the_old_pipeline() {
    // Plan stage C3: the codes before `old:` are the result of the `ir`
    // pipeline (the default), the codes after it the result of the old
    // pipeline.
    let src = "fn f() {\n    g()   //~ W0301 W0303 old: W0301 W0302\n    h()   //~ W0304 old:\n    k()   //~ W0305\n}\n";
    let (old, _) = expected_for(src, Pipeline::Old);
    let (ir, _) = expected_for(src, Pipeline::Ir);
    let codes = |c: &[(usize, &str)]| -> Vec<(usize, String)> {
        let mut v: Vec<_> = c.iter().map(|(l, c)| (*l, (*c).to_string())).collect();
        v.sort();
        v
    };
    assert_eq!(old, codes(&[(2, "W0301"), (2, "W0302"), (4, "W0305")]));
    assert_eq!(
        ir,
        codes(&[(2, "W0301"), (2, "W0303"), (3, "W0304"), (4, "W0305")])
    );
    assert_eq!(common::expected(src).0, ir);
    assert!(has_pipeline_markers(src));
    assert!(!has_pipeline_markers("fn f() {} //~ W0301\n"));
}

/// The word `ir:` of the markers before plan stage C3 is gone: the default
/// codes are the result of the `ir` pipeline.
#[test]
fn no_corpus_marker_has_the_word_ir() {
    for path in corpus_paths() {
        let src = fs::read_to_string(&path).expect("the program is readable");
        for (i, line) in src.lines().enumerate() {
            let words = line.find("//~").map_or("", |p| &line[p + 3..]);
            assert!(
                !words.split_whitespace().any(|w| w == "ir:"),
                "{}:{}: `ir:` (use `CODES old: CODES`)",
                path.display(),
                i + 1
            );
        }
    }
}

/// The diagnostics of `src` with the groups A, B and C: `None` if the ir
/// pipeline does not check the program.
fn diags_of(name: &str, src: &str) -> Option<Vec<(usize, String, String, String)>> {
    let opts = Options {
        ir_groups: weft_sema::Groups::parse("ABC").expect("the groups parse"),
        ..Options::from_markers(src)
    };
    let checked = check_source(name, src, opts);
    if !checked
        .analysis
        .ir_scope
        .as_ref()
        .is_some_and(weft_sema::Scope::in_scope)
    {
        return None;
    }
    let file = SourceFile::new(name, src);
    let mut out: Vec<_> = checked
        .diags
        .iter()
        .map(|d| {
            (
                file.line(d.span),
                d.code.to_string(),
                d.message.clone(),
                d.render(&file),
            )
        })
        .collect();
    out.sort();
    Some(out)
}

#[test]
fn a_diagnostic_at_a_call_names_the_callee_not_the_ir() {
    // The ir pipeline labels the nodes of a call with the name of the
    // callee (a function item, the local of a function value, an
    // operation), as the old pipeline did. Before, the text named the kind
    // of the IR node (`call performs Note`), and a note showed the IR
    // location (`call : b1 bb0`). Plan stage R3 removed the old pipeline:
    // the test checks that no text names the IR.
    let mut checked = 0;
    let mut problems = Vec::new();
    for path in corpus_paths() {
        let src = fs::read_to_string(&path).expect("the program is readable");
        let name = path
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let Some(ir) = diags_of(&name, &src) else {
            continue;
        };
        for (line, code, _, text) in &ir {
            // No text shows an IR location or the kind of a call node (a
            // callee can have the name `call` or `perform`).
            let ir_words = ["`call`", "`perform`", "call ret", "call frame end"];
            let location = text
                .split_whitespace()
                .zip(text.split_whitespace().skip(1))
                .any(|(a, b)| {
                    a.strip_prefix('b')
                        .is_some_and(|n| n.parse::<u32>().is_ok())
                        && b.strip_prefix("bb")
                            .is_some_and(|n| n.parse::<u32>().is_ok())
                });
            let named = src.contains("fn call(") || src.contains("fn perform(");
            let kind = !named && ir_words.iter().any(|w| text.contains(w));
            if location || kind {
                problems.push(format!(
                    "{name}:{line}: {code}: the text names the IR:\n{text}"
                ));
            }
            checked += 1;
        }
    }
    eprintln!("{checked} messages checked");
    assert!(checked >= 10, "only {checked} messages checked");
    assert!(problems.is_empty(), "{}", problems.join("\n"));
}
