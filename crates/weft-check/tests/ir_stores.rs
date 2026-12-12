//! The stores of the IR of each mirror on the corpus (track P,
//! `docs/plan/core-ir.md` 6, "The IR stores of the homes as built").
//!
//! `weft_sema::factgen::stores` gives the IR location of each node of a
//! mirror (`node_keys`) and the stores of the IR at these nodes
//! (`ir_stores`). The tests check the maps on each component of each corpus
//! program in scope:
//!
//! - the node table gives each fact node at most one IR location
//!   (`fact_keys`: the map from the IR to the facts is injective);
//! - each fact node of a mirror in the fragment has an IR location, but the
//!   entry node of the island, which binds the parameters (the map is
//!   total);
//! - each IR location of a mirror is at one node of the mirror;
//! - each store is at a node with an IR location, and a store into the
//!   storage of a root names a root of the facts;
//! - the root of each store (not through a reference) is the root that α
//!   (`weft_sema::factgen::alpha::alpha`) gives the written place, also for
//!   the cell of a `Kept` capture; a store into a local with no root gets a
//!   new root from α.
//!
//! The test also prints how many stores the premise of
//! `thm_glue_w0301_homes` already covers (a binding of a variable with
//! that home, or a node that changes the root). The check of the premise is
//! the next part of the plan.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use weft_check::check_source;
use weft_sema::factgen::alpha::alpha;
use weft_sema::factgen::nodes::{NodeKey, Phase};
use weft_sema::factgen::stores::{fact_keys, ir_stores, node_keys, IrStore, StoreKind, StoreTo};
use weft_sema::Options;
use weft_verified::ir_embed::{EmbedBody, EmbedInstr};

/// The variable that instruction `i` binds (`spec_binds` of `ir_embed`).
const fn bound(i: &EmbedInstr) -> Option<usize> {
    match i {
        EmbedInstr::Borrow { dst, .. }
        | EmbedInstr::BorrowPath { dst, .. }
        | EmbedInstr::Child { dst, .. }
        | EmbedInstr::Copy { dst, .. }
        | EmbedInstr::Ret { dst, .. }
        | EmbedInstr::CopyClo { dst, .. }
        | EmbedInstr::JoinClo { dst, .. }
        | EmbedInstr::Load { dst, .. } => Some(*dst),
        EmbedInstr::MkClosure { clo, .. } => Some(*clo),
        _ => None,
    }
}

/// Node `n` of `b` can change the storage of root `x` (`spec_touches` of
/// `ir_held`).
fn touches(b: &EmbedBody, n: usize, x: usize) -> bool {
    let root_at = |v: usize| {
        b.groups
            .get(v)
            .is_some_and(|g| g.iter().any(|y| y.root == x))
    };
    let caps = |c: usize| b.clos.get(c).cloned().flatten().unwrap_or_default();
    let Some(d) = b.nodes.get(n) else {
        return false;
    };
    let args: Vec<(usize, bool)> = match &d.instr {
        EmbedInstr::Write { src } => return root_at(*src),
        EmbedInstr::Alloc { x: y } | EmbedInstr::Free { x: y } => return *y == x,
        EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => args.clone(),
        EmbedInstr::Invoke { clo, args } => args.iter().copied().chain(caps(*clo)).collect(),
        EmbedInstr::CallClo { args, clos } => args
            .iter()
            .copied()
            .chain(clos.iter().flat_map(|&c| caps(c)))
            .collect(),
        _ => Vec::new(),
    };
    args.iter().any(|&(v, m)| m && root_at(v))
}

/// The store `s` of mirror `b` with the homes `homes` is a binding of a
/// variable with its home, or a node that changes its root.
fn covered(b: &EmbedBody, homes: &[Option<usize>], s: &IrStore) -> bool {
    let StoreTo::Root(x) = s.to else {
        return true;
    };
    let binds = b
        .nodes
        .get(s.node)
        .and_then(|d| bound(&d.instr))
        .is_some_and(|v| homes.get(v).copied().flatten() == Some(x));
    binds || touches(b, s.node, x)
}

/// The corpus programs.
fn corpus() -> Vec<std::path::PathBuf> {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    paths
}

#[test]
fn the_ir_locations_and_the_stores_of_each_mirror_are_total() {
    let mut failures: Vec<String> = Vec::new();
    let (mut comps, mut mirrors, mut nodes) = (0usize, 0usize, 0usize);
    let mut kinds: BTreeMap<String, usize> = BTreeMap::new();
    // The stores into a root with a value that can hold a reference: all,
    // and those that the premise covers now.
    let (mut root_refs, mut root_covered) = (0usize, 0usize);
    // The same, in the mirrors with a load (the check `held_ok` reads the
    // homes only there).
    let (mut load_refs, mut load_covered) = (0usize, 0usize);
    // The stores whose root the test compares with α.
    let mut alpha_checked = 0usize;
    for path in corpus() {
        let src = fs::read_to_string(&path).expect("the program is readable");
        let name = path
            .file_name()
            .map_or_else(String::new, |n| n.to_string_lossy().into_owned());
        let c = check_source(&name, &src, Options::from_markers(&src));
        if !c
            .analysis
            .ir_scope
            .as_ref()
            .is_some_and(weft_sema::Scope::in_scope)
        {
            continue;
        }
        let built = weft_sema::irbuild::build(&c.analysis);
        let (prog, all) = weft_sema::factgen::full_components(&c.analysis, built);
        let Ok(all) = all else {
            continue;
        };
        for comp in &all {
            comps += 1;
            let fname = &comp.facts.name;
            let keys = match fact_keys(comp) {
                Ok(k) => k,
                Err((a, b)) => {
                    failures.push(format!("{name} `{fname}`: one node for {a:?} and {b:?}"));
                    continue;
                }
            };
            let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
            let Ok(ms) = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen) else {
                continue;
            };
            // The oracle of the roots: α of the written place, on copies of
            // the tables (α adds the places that it needs).
            let mut tys = comp.emitted.tys.clone();
            let mut facts = comp.facts.clone();
            let mut roots = comp.emitted.roots.clone();
            let old_roots = comp.facts.roots.len();
            for (k, m) in ms.iter().enumerate() {
                let Ok(b) = &m.mirror else {
                    continue;
                };
                mirrors += 1;
                let at = node_keys(&keys, m);
                assert_eq!(at.len(), b.nodes.len());
                assert_eq!(at, m.keys, "{name} `{fname}` body {k}: the kept map");
                // Total: each fact node of the mirror has an IR location, but
                // the entry node of the island (it binds the parameters).
                for (i, n) in m.nodes.iter().enumerate() {
                    nodes += 1;
                    if at.get(i).copied().flatten().is_none() && i > 0 {
                        failures.push(format!("{name} `{fname}` body {k}: node {n:?} has no key"));
                    }
                }
                // Injective on the mirror: one node for each IR location.
                let mut seen: BTreeSet<NodeKey> = BTreeSet::new();
                for key in at.iter().flatten() {
                    if !seen.insert(*key) {
                        failures.push(format!("{name} `{fname}` body {k}: {key:?} twice"));
                    }
                }
                let loads = b
                    .nodes
                    .iter()
                    .any(|d| matches!(d.instr, EmbedInstr::Load { .. }));
                for s in ir_stores(&prog.program, comp, &at) {
                    // The root of a store is the root that α gives the place.
                    // A local with no root gets a new root from α.
                    if let Some((sb, sp)) = &s.place {
                        let a = alpha(&prog.program, &mut tys, &mut facts, &mut roots, *sb, sp);
                        if let (Ok(a), false) = (a, matches!(s.to, StoreTo::Through(..))) {
                            let got: BTreeSet<usize> = a
                                .places
                                .iter()
                                .map(|&q| facts.place(q).root.0 as usize)
                                .collect();
                            let fits = match s.to {
                                StoreTo::Root(x) => got.len() == 1 && got.contains(&x),
                                _ => got.iter().all(|&r| r >= old_roots),
                            };
                            alpha_checked += 1;
                            if !fits {
                                failures.push(format!(
                                    "{name} `{fname}` body {k}: {s:?}, but α gives the roots {got:?}"
                                ));
                            }
                        }
                    }
                    if at.get(s.node).copied().flatten() != Some(s.key) {
                        failures.push(format!(
                            "{name} `{fname}` body {k}: store {s:?} off its node"
                        ));
                    }
                    let to = match s.to {
                        StoreTo::Root(x) => {
                            if comp.facts.places.iter().all(|p| p.root.0 as usize != x) {
                                failures.push(format!("{name} `{fname}`: root {x} of {s:?}"));
                            }
                            "root"
                        }
                        StoreTo::Through(..) => "through",
                        StoreTo::Untracked(..) => "untracked",
                        StoreTo::Frames => "frames",
                    };
                    let what = match s.kind {
                        StoreKind::Value => "value",
                        StoreKind::Alloc => "alloc",
                        StoreKind::Free => "free",
                    };
                    let phase = if s.key.phase == Phase::Main {
                        "main"
                    } else {
                        "other"
                    };
                    *kinds.entry(format!("{what} {to} {phase}")).or_default() += 1;
                    if matches!(s.to, StoreTo::Root(_)) && s.kind == StoreKind::Value && s.refs {
                        let ok = covered(b, &m.homes, &s);
                        if !ok && std::env::var("STORES_OPEN").is_ok() {
                            let i = b.nodes.get(s.node).map(|d| &d.instr);
                            eprintln!("open: {name} `{fname}` body {k}: {s:?} {i:?}");
                        }
                        root_refs += 1;
                        root_covered += usize::from(ok);
                        if loads {
                            load_refs += 1;
                            load_covered += usize::from(ok);
                        }
                    }
                }
            }
        }
    }
    eprintln!("ir stores: {comps} components, {mirrors} mirrors, {nodes} fact nodes");
    for (k, n) in &kinds {
        eprintln!("  {n:6} {k}");
    }
    eprintln!(
        "  stores of a reference value into a root: {root_covered} of {root_refs} covered; \
         in mirrors with a load: {load_covered} of {load_refs}"
    );
    eprintln!("  stores with the root of α: {alpha_checked}");
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(
        mirrors > 1000 && root_refs > 0,
        "{mirrors} mirrors, {root_refs} stores"
    );
}
