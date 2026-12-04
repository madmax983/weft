//! The embedding check of track P stage P4 on the corpus
//! (`docs/plan/p4-l2ir.md`, part 2).
//!
//! For each component of each corpus program in scope, the glue of sema
//! (`weft_sema::factgen::embed::mirrors`) builds the mirror of the reference
//! fragment of each body (the entry body, each closure body and each clause
//! body: part 3, second step) from the IR and the facts. `gen` is `invalidated_at` of the
//! Datalog spec on the facts. The verified check
//! (`weft_verified::ir_embed::embed_errors`) must find no error on each
//! mirror. Then `thm_ir_w0301_no_ub` of `proofs/link` applies to the body.
//! The test prints the coverage: the components with each body in the
//! fragment, of all, and the bodies in the fragment, of all.

#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use weft_check::{bridge, check_source};
use weft_datalog::{evaluate, EvalOptions};
use weft_facts::{FnFacts, NodeId, VarId};
use weft_sema::Options;
use weft_verified::ir_embed::{embed_errors, EmbedBody, EmbedGroup, EmbedInstr};

/// `invalidated_at` of the spec on facts `f`.
fn invalidated_at(f: &FnFacts) -> BTreeSet<(VarId, NodeId)> {
    let out = evaluate(
        bridge::spec(),
        bridge::database(f),
        EvalOptions { provenance: false },
    )
    .expect("the spec runs");
    let id = |s: &str, p: char| -> u32 {
        s.strip_prefix(p)
            .and_then(|i| i.parse().ok())
            .unwrap_or_else(|| panic!("an id `{s}`"))
    };
    out.tuples("invalidated_at")
        .iter()
        .map(|t| {
            let v = out.display_value(t[0]);
            let n = out.display_value(t[1]);
            (VarId(id(&v, 'v')), NodeId(id(&n, 'n')))
        })
        .collect()
}

/// The variable that the instruction binds.
const fn bound(i: &EmbedInstr) -> Option<usize> {
    match i {
        EmbedInstr::Borrow { dst, .. }
        | EmbedInstr::Child { dst, .. }
        | EmbedInstr::Copy { dst, .. } => Some(*dst),
        _ => None,
    }
}

/// The variables that the instruction uses.
fn used(i: &EmbedInstr) -> Vec<usize> {
    match i {
        EmbedInstr::Call { args } => args.iter().map(|a| a.0).collect(),
        EmbedInstr::Child { src, .. }
        | EmbedInstr::Copy { src, .. }
        | EmbedInstr::Read { src }
        | EmbedInstr::Write { src } => vec![*src],
        _ => Vec::new(),
    }
}

/// Adds a false end: a kill of variable `v` at a node (not the entry, where
/// the kill of a parameter is allowed) before a node that uses `v`, where
/// the node does not bind `v`. Then `v` is unbound at the
/// use.
fn add_a_false_end(m: &mut EmbedBody) -> bool {
    for q in 0..m.nodes.len() {
        for v in used(&m.nodes[q].instr) {
            let pred = (0..m.nodes.len()).find(|&p| {
                p != 0 && m.nodes[p].succs.contains(&q) && bound(&m.nodes[p].instr) != Some(v)
            });
            if let Some(p) = pred {
                m.nodes[p].kill.push(v);
                return true;
            }
        }
    }
    false
}

/// Removes the use of a variable at the first node whose instruction uses
/// a variable: a `Call` argument, or the source of a `Child` or a `Copy`.
fn drop_a_use(m: &mut EmbedBody) -> bool {
    for node in &mut m.nodes {
        let v = match &node.instr {
            EmbedInstr::Call { args } => args.first().map(|a| a.0),
            EmbedInstr::Child { src, .. } | EmbedInstr::Copy { src, .. } => Some(*src),
            _ => None,
        };
        if let Some(v) = v {
            node.uses.retain(|&u| u != v);
            return true;
        }
    }
    false
}

/// Removes the invalidation of a variable at the first `Call` that
/// invalidates it by rule 3 (a mutable argument above its group).
fn drop_a_needed_gen(m: &mut EmbedBody) -> bool {
    let groups = &m.groups;
    let above = |a: &EmbedGroup, b: &EmbedGroup| {
        a.root == b.root && a.path.len() < b.path.len() && b.path.starts_with(&a.path)
    };
    for node in &mut m.nodes {
        let EmbedInstr::Call { args } = &node.instr else {
            continue;
        };
        // One group of a mutable argument above one group of `v`.
        let hit = node.gen.iter().position(|&v| {
            groups.get(v).is_some_and(|gv| {
                args.iter().any(|&(a, is_mut)| {
                    is_mut
                        && groups
                            .get(a)
                            .is_some_and(|ga| ga.iter().any(|x| gv.iter().any(|y| above(x, y))))
                })
            })
        });
        if let Some(i) = hit {
            node.gen.remove(i);
            return true;
        }
    }
    false
}

/// Removes from a variable with more than one group a group that a
/// binding gives it (a variable with more than one place, B1m): the group
/// of the local of a `Borrow`, or a group of the source of a `Child` (with
/// the label) or a `Copy`.
fn drop_a_bound_group(m: &mut EmbedBody) -> bool {
    for node in &m.nodes {
        let (dst, needed): (usize, Vec<(usize, Vec<u32>)>) = match &node.instr {
            EmbedInstr::Borrow { dst, x } => (*dst, vec![(*x, Vec::new())]),
            EmbedInstr::Child { dst, src, label } => (
                *dst,
                m.groups.get(*src).map_or_else(Vec::new, |gs| {
                    gs.iter()
                        .map(|g| {
                            let mut p = g.path.clone();
                            p.push(*label);
                            (g.root, p)
                        })
                        .collect()
                }),
            ),
            EmbedInstr::Copy { dst, src } => (
                *dst,
                m.groups.get(*src).map_or_else(Vec::new, |gs| {
                    gs.iter().map(|g| (g.root, g.path.clone())).collect()
                }),
            ),
            _ => continue,
        };
        if let Some(gs) = m.groups.get_mut(dst) {
            if gs.len() > 1 {
                let hit = gs
                    .iter()
                    .position(|g| needed.iter().any(|(r, p)| g.root == *r && g.path == *p));
                if let Some(i) = hit {
                    gs.remove(i);
                    return true;
                }
            }
        }
    }
    false
}

#[test]
fn each_corpus_component_in_the_fragment_passes_the_embedding_check() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    let (mut all, mut inside, mut with_refs, mut with_ends) = (0usize, 0usize, 0usize, 0usize);
    // (bodies, bodies in the fragment), and the closure and clause bodies in it.
    let (mut bodies, mut islands) = ((0usize, 0usize), 0usize);
    // The bodies in the fragment with a variable with more than one group.
    let mut multi = 0usize;
    let mut reasons: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut failures = Vec::new();
    // (mutations made, mutations caught).
    let (mut killed, mut used, mut gens) = ((0usize, 0usize), (0usize, 0usize), (0usize, 0usize));
    let mut dropped = (0usize, 0usize);
    for path in paths {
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
        let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
        let Ok(comps) = comps else {
            continue;
        };
        for comp in &comps {
            all += 1;
            let gen = invalidated_at(&comp.facts);
            let ms = match weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen) {
                Err(why) => {
                    *reasons.entry(why).or_default() += 1;
                    continue;
                }
                Ok(ms) => ms,
            };
            let mut whole = true;
            for (k, one) in ms.iter().enumerate() {
                bodies.0 += 1;
                let m = match &one.mirror {
                    Err(why) => {
                        whole = false;
                        *reasons.entry(why).or_default() += 1;
                        continue;
                    }
                    Ok(m) => m,
                };
                bodies.1 += 1;
                islands += usize::from(k > 0);
                with_refs += usize::from(!m.groups.is_empty());
                multi += usize::from(m.groups.iter().any(|g| g.len() > 1));
                with_ends += usize::from(
                    m.nodes
                        .iter()
                        .skip(1)
                        .any(|d| d.kill.iter().any(|&v| bound(&d.instr) != Some(v))),
                );
                let errs = embed_errors(m);
                if !errs.is_empty() {
                    failures.push(format!("{name}: `{}` body {k}: {errs:?}", comp.facts.name));
                }
                // The mutations: the check must see a fact that is gone.
                let again = || {
                    weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen)
                        .expect("the mirrors are the same")
                        .swap_remove(k)
                        .mirror
                        .expect("the mirror is the same")
                };
                let mut m = again();
                if add_a_false_end(&mut m) {
                    killed.0 += 1;
                    killed.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if drop_a_use(&mut m) {
                    used.0 += 1;
                    used.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if drop_a_needed_gen(&mut m) {
                    gens.0 += 1;
                    gens.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if drop_a_bound_group(&mut m) {
                    dropped.0 += 1;
                    dropped.1 += usize::from(!embed_errors(&m).is_empty());
                }
            }
            inside += usize::from(whole);
        }
    }
    eprintln!(
        "{inside} of {all} components in the fragment; {} of {} bodies ({islands} closure or \
         clause bodies, {with_refs} with references, {with_ends} with the end of a version, \
         {multi} with a reference with more than one place)",
        bodies.1, bodies.0
    );
    for (why, n) in &reasons {
        eprintln!("  out: {n:4} {why}");
    }
    eprintln!(
        "mutations caught: {} of {} false ends, {} of {} dropped uses, {} of {} dropped invalidations, \
         {} of {} dropped groups of a binding",
        killed.1, killed.0, used.1, used.0, gens.1, gens.0, dropped.1, dropped.0
    );
    assert_eq!(
        dropped.0, dropped.1,
        "a dropped group of a binding that the check does not see"
    );
    assert_eq!(
        killed.0, killed.1,
        "a false end that the check does not see"
    );
    assert_eq!(used.0, used.1, "a dropped use that the check does not see");
    assert_eq!(
        gens.0, gens.1,
        "a dropped invalidation that the check does not see"
    );
    assert!(killed.0 > 20 && used.0 > 20, "too few mutations");
    assert!(
        failures.is_empty(),
        "the embedding check fails:\n{}",
        failures.join("\n")
    );
    assert!(gens.0 > 20, "too few calls that invalidate by rule 3");
    assert!(inside > 1500, "only {inside} components in the fragment");
    assert!(
        islands > 1300,
        "only {islands} closure or clause bodies in the fragment"
    );
    assert!(
        with_refs > 200,
        "only {with_refs} components with references"
    );
}
