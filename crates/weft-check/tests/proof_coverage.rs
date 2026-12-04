//! The proof certificate of `weft check` on the corpus (track P, gap 1):
//! `weft_check::proof::coverage`, as `--proof-coverage` and
//! `--require-proof` run it.
//!
//! Two rules:
//!
//! 1. No disagreement: no body passes W0301 in the checker but fails the
//!    embedding check on its mirror.
//! 2. A ratchet: the count of proved bodies and of proved functions must
//!    not go below the counts that this file records. When a change proves
//!    more bodies, increase the counts.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::fs;
use std::path::Path;

use weft_check::check_source;
use weft_check::proof::coverage;
use weft_sema::Options;

/// The proved bodies of the corpus, at the last count.
const PROVED_BODIES: usize = 3539;

/// The functions of the corpus with a proof of each body, at the last count.
const PROVED_FUNCTIONS: usize = 1787;

#[test]
fn the_corpus_proof_coverage_does_not_drop_and_has_no_disagreement() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    let (mut pb, mut ab, mut pf, mut af) = (0usize, 0usize, 0usize, 0usize);
    let mut reasons: std::collections::BTreeMap<String, usize> = std::collections::BTreeMap::new();
    let mut disagreements = Vec::new();
    for path in paths {
        let src = fs::read_to_string(&path).expect("the program is readable");
        let name = path
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let c = check_source(&name, &src, Options::from_markers(&src));
        let cov = coverage(&c);
        let (p, a) = cov.bodies();
        pb += p;
        ab += a;
        let (p, a) = cov.functions();
        pf += p;
        af += a;
        for (r, n) in cov.reasons() {
            *reasons.entry(r).or_default() += n;
        }
        for (f, k, why) in cov.disagreements() {
            disagreements.push(format!("{name}: `{f}` body {k}: {why}"));
        }
    }
    eprintln!("proof coverage: {pb} of {ab} bodies proved ({pf} of {af} functions)");
    let mut top: Vec<_> = reasons.into_iter().collect();
    top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for (r, n) in &top {
        eprintln!("  {n:5} {r}");
    }
    assert!(
        disagreements.is_empty(),
        "the checker accepts W0301 but the proof rejects it:\n{}",
        disagreements.join("\n")
    );
    assert!(
        pb >= PROVED_BODIES,
        "the proved bodies drop: {pb}, at least {PROVED_BODIES}"
    );
    assert!(
        pf >= PROVED_FUNCTIONS,
        "the proved functions drop: {pf}, at least {PROVED_FUNCTIONS}"
    );
}
