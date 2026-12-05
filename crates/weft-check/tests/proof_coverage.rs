//! The proof certificates of `weft check` on the corpus (track P, gap 1
//! and stage L4): `weft_check::proof::coverage`, as `--proof-coverage` and
//! `--require-proof` run it.
//!
//! Two rules:
//!
//! 1. No disagreement: no body passes W0301 in the checker but fails the
//!    embedding check on its mirror, and no body passes the effects rules
//!    in the checker but fails the effects check on its mirror.
//! 2. A ratchet: the count of proved bodies (for each certificate and for
//!    both) and of proved functions must not go below the counts that this
//!    file records. When a change proves more bodies, increase the counts.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::fs;
use std::path::Path;

use weft_check::check_source;
use weft_check::proof::{coverage, Cert};
use weft_sema::Options;

/// The bodies of the corpus with a borrowing proof, at the last count.
const BORROWING_BODIES: usize = 3541;

/// The bodies of the corpus with an effects proof, at the last count.
const EFFECTS_BODIES: usize = 4792;

/// The bodies of the corpus with the two proofs, at the last count.
const PROVED_BODIES: usize = 3371;

/// The functions of the corpus with the two proofs of each body, at the
/// last count.
const PROVED_FUNCTIONS: usize = 1629;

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
    let (mut borrowing, mut effects) = (0usize, 0usize);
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
        borrowing += cov.bodies_by(Cert::Borrowing).0;
        effects += cov.bodies_by(Cert::Effects).0;
        let (p, a) = cov.functions();
        pf += p;
        af += a;
        for (r, n) in cov.reasons() {
            *reasons.entry(r).or_default() += n;
        }
        for (f, k, cert, why) in cov.disagreements() {
            disagreements.push(format!("{name}: `{f}` body {k} ({}): {why}", cert.name()));
        }
    }
    eprintln!("proof coverage: {pb} of {ab} bodies proved ({pf} of {af} functions)");
    eprintln!("  borrowing: {borrowing} of {ab} bodies, effects: {effects} of {ab} bodies");
    let mut top: Vec<_> = reasons.into_iter().collect();
    top.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
    for (r, n) in &top {
        eprintln!("  {n:5} {r}");
    }
    assert!(
        disagreements.is_empty(),
        "the checker accepts a body but a proof rejects it:\n{}",
        disagreements.join("\n")
    );
    assert!(
        borrowing >= BORROWING_BODIES,
        "the bodies with a borrowing proof drop: {borrowing}, at least {BORROWING_BODIES}"
    );
    assert!(
        effects >= EFFECTS_BODIES,
        "the bodies with an effects proof drop: {effects}, at least {EFFECTS_BODIES}"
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
