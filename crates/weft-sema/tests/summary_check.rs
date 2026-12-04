//! Tests of the summary check (track P gap 3): the verified check
//! `weft_verified::summary_check` on the rows of real facts, after the
//! fixpoint of the summaries (`analysis::callgraph::infer`).

use weft_sema::analysis::callgraph::{infer, SUMMARY_GAP};
use weft_sema::irbuild;
use weft_sema::{analyze_source, Options};

/// The corpus program with a stated summary that does not cover a change of
/// its body (`grow_undeclared`, W0703).
const STORED_REFS: &str = include_str!("../../../tests/programs/87_stored_refs.wf");

/// The reasons of the summary check for source `src`.
fn gaps(src: &str) -> Vec<String> {
    let a = analyze_source(src, Options::default())
        .unwrap_or_else(|d| panic!("the source does not parse: {}", d.message));
    let built = irbuild::build(&a);
    infer(&a, &built, None)
        .summary_gaps
        .into_iter()
        .map(|(_, why)| why)
        .collect()
}

/// The check finds the change that the stated summary of `grow_undeclared`
/// does not cover, and only that function.
#[test]
fn a_stated_summary_that_misses_a_change_fails_the_check() {
    let g = gaps(STORED_REFS);
    assert_eq!(g.len(), 1, "the reasons: {g:?}");
    let why = g.first().map_or("", String::as_str);
    assert!(why.starts_with(SUMMARY_GAP), "the reason: {why}");
    assert!(why.contains("`grow_undeclared`"), "the reason: {why}");
}

/// Summaries that come from the bodies, and stated summaries that cover the
/// bodies, pass the check.
#[test]
fn summaries_that_cover_their_bodies_pass_the_check() {
    let src = "struct Counter { n: u64, items: Vec<u64> }\n\
        fn bump(c: &Counter) { c.n = c.n + 1 }\n\
        fn bump_stated(c: &Counter) / mut(c) { c.n = c.n + 1 }\n\
        fn clear_all(c: &Counter) / mut(c..) { c.items.clear() }\n\
        fn both(c: &Counter) { bump(c)\n clear_all(c) }\n\
        fn main() { let c = Counter { n: 0, items: Vec.new() }\n both(&c)\n bump_stated(&c)\n print(c.n) }\n";
    assert_eq!(gaps(src), Vec::<String>::new());
}

/// Source `src` has a `//~` marker with W0703.
fn expects_w0703(src: &str) -> bool {
    src.lines().any(|l| {
        l.split_once("//~")
            .is_some_and(|(_, m)| m.split_whitespace().any(|c| c == "W0703"))
    })
}

/// On the corpus, the check fails only in a program that expects W0703 (a
/// stated summary that does not cover a change of its body): an inferred
/// summary covers its body, so the check never refuses a clean program.
#[test]
fn on_the_corpus_only_programs_with_w0703_fail_the_check() {
    let dir = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs");
    let mut files: Vec<std::path::PathBuf> = std::fs::read_dir(&dir)
        .unwrap_or_else(|e| panic!("the corpus: {e}"))
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    files.sort();
    let mut checked = 0;
    let mut failed = Vec::new();
    for f in &files {
        let src = std::fs::read_to_string(f).unwrap_or_default();
        let Ok(a) = analyze_source(&src, Options::default()) else {
            continue;
        };
        let built = irbuild::build(&a);
        checked += 1;
        let g = infer(&a, &built, None).summary_gaps;
        if !g.is_empty() {
            assert!(
                expects_w0703(&src),
                "{}: the check fails with no W0703: {g:?}",
                f.display()
            );
            failed.push(f.display().to_string());
        }
    }
    assert!(checked > 100, "only {checked} programs checked");
    assert!(!failed.is_empty(), "no program fails the check");
    eprintln!(
        "{checked} programs, {} fail the check: {failed:?}",
        failed.len()
    );
}
