//! The embedding check of track P stage P4 on the corpus
//! (`docs/plan/p4-l2ir.md`, part 2).
//!
//! For each component of each corpus program in scope, the glue of sema
//! (`weft_sema::factgen::embed::mirrors`) builds the mirror of the reference
//! fragment of each body (the entry body, each closure body and each clause
//! body: part 3, second step) from the IR and the facts. `gen` is `invalidated_at` of the
//! checker on the facts (`weft_check::invalidated_at`, track P gap 1). It
//! must be equal to `invalidated_at` of the Datalog spec. The verified check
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
use weft_verified::ir_embed::{
    accepts, embed_errors, EmbedBody, EmbedError, EmbedGroup, EmbedInstr,
};
use weft_verified::ir_held::{held_ok, mirror_homes};
use weft_verified::ir_rc::{rc_ok, EmbedRc};
use weft_verified::ir_refine::{ir_rest, refines, FactGraph, Refinement};

/// `invalidated_at` of the spec on facts `f`.
fn spec_invalidated_at(f: &FnFacts) -> BTreeSet<(VarId, NodeId)> {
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
        | EmbedInstr::BorrowPath { dst, .. }
        | EmbedInstr::Child { dst, .. }
        | EmbedInstr::Copy { dst, .. }
        | EmbedInstr::Load { dst, .. }
        | EmbedInstr::Ret { dst, .. } => Some(*dst),
        _ => None,
    }
}

/// The variables that the instruction uses.
fn used(i: &EmbedInstr) -> Vec<usize> {
    match i {
        EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => {
            args.iter().map(|a| a.0).collect()
        }
        EmbedInstr::Child { src, .. }
        | EmbedInstr::Copy { src, .. }
        | EmbedInstr::Read { src }
        | EmbedInstr::Write { src } => vec![*src],
        EmbedInstr::Load { src, held, .. } => vec![*src, *held],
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
            EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => {
                args.first().map(|a| a.0)
            }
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

/// Removes the use of the held reference at the first `Load` whose held
/// reference is not its source (`held` must be valid where the load copies
/// it).
fn drop_a_held_use(m: &mut EmbedBody) -> bool {
    for node in &mut m.nodes {
        if let EmbedInstr::Load { src, held, .. } = node.instr {
            if src != held {
                node.uses.retain(|&u| u != held);
                return true;
            }
        }
    }
    false
}

/// Changes the held reference of the first `Load` to its source, when the
/// groups of the source are not covered by the groups of the destination:
/// the check must see a group that does not fit the binding.
fn bend_a_load(m: &mut EmbedBody) -> bool {
    let groups = &m.groups;
    for node in &mut m.nodes {
        if let EmbedInstr::Load { dst, src, held } = node.instr {
            let covered = groups.get(src).is_some_and(|gs| {
                gs.iter().all(|g| {
                    groups.get(dst).is_some_and(|ds| {
                        ds.iter().any(|d| {
                            d.root == g.root
                                && if d.wild {
                                    g.path.starts_with(&d.path)
                                } else {
                                    !g.wild && d.path == g.path
                                }
                        })
                    })
                })
            });
            if src != held && !covered {
                node.instr = EmbedInstr::Load {
                    dst,
                    src,
                    held: src,
                };
                return true;
            }
        }
    }
    false
}

/// Puts a store into the slot of the first `Load` that passes
/// `ir_held::held_ok` right before it: a predecessor of the load becomes a
/// `Write` through the source of the load. The cell of the root of the
/// source then can hold a different value at the load.
fn store_before_a_load(m: &mut EmbedBody) -> bool {
    let Some((n, src)) = m.nodes.iter().enumerate().find_map(|(n, d)| match d.instr {
        EmbedInstr::Load { src, .. } => Some((n, src)),
        _ => None,
    }) else {
        return false;
    };
    let Some(p) = m.nodes.iter().position(|d| d.succs.contains(&n)) else {
        return false;
    };
    m.nodes[p].instr = EmbedInstr::Write { src };
    true
}

/// Gives the first `Load` another held reference: a reference variable
/// that is not its held reference, its source or its destination.
fn swap_a_held(m: &mut EmbedBody) -> bool {
    let nv = m.groups.len();
    let clos = &m.clos;
    for node in &mut m.nodes {
        if let EmbedInstr::Load { dst, src, held } = node.instr {
            let other = (0..nv).find(|&v| {
                v != dst && v != src && v != held && clos.get(v).is_some_and(Option::is_none)
            });
            if let Some(o) = other {
                node.instr = EmbedInstr::Load { dst, src, held: o };
                return true;
            }
            return false;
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
        // B1+: a `Free` invalidates each reference into its root.
        if let EmbedInstr::Free { x } = node.instr {
            let hit = node
                .gen
                .iter()
                .position(|&v| groups.get(v).is_some_and(|g| g.iter().any(|g| g.root == x)));
            if let Some(i) = hit {
                node.gen.remove(i);
                return true;
            }
            continue;
        }
        let (EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. }) = &node.instr else {
            continue;
        };
        // One group of a mutable argument above one group of `v`. The
        // argument `v` itself stays valid (`spec_is_own`).
        let hit = node.gen.iter().position(|&v| {
            groups.get(v).is_some_and(|gv| {
                args.iter().any(|&(a, is_mut)| {
                    is_mut
                        && a != v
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
/// of the place of a `Borrow` or a `BorrowPath`, or a group of the source
/// of a `Child` (with the label) or a `Copy`.
fn drop_a_bound_group(m: &mut EmbedBody) -> bool {
    for node in &m.nodes {
        let (dst, needed): (usize, Vec<(usize, Vec<u32>)>) = match &node.instr {
            EmbedInstr::Borrow { dst, x } => (*dst, vec![(*x, Vec::new())]),
            EmbedInstr::BorrowPath { dst, x, path } => (*dst, vec![(*x, path.clone())]),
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
            // A wildcard group can cover the dropped group: then the set
            // still holds it.
            if gs.len() > 1 && !gs.iter().any(|g| g.wild) {
                let hit = gs
                    .iter()
                    .position(|g| needed.iter().any(|(r, p)| g.root == *r && g.path == *p));
                // Two places of the variable can have one group (a variant
                // payload is an inline step): then the set still holds it.
                let twice = |i: usize| {
                    gs.iter()
                        .filter(|g| {
                            gs.get(i)
                                .is_some_and(|h| g.root == h.root && g.path == h.path)
                        })
                        .count()
                        > 1
                };
                if let Some(i) = hit.filter(|&i| !twice(i)) {
                    gs.remove(i);
                    return true;
                }
            }
        }
    }
    false
}

/// B2+: the arguments that a node passes to a callee, with the captured
/// references of the closure values that it runs.
fn eff_args(m: &EmbedBody, i: &EmbedInstr) -> Vec<(usize, bool)> {
    let caps = |c: usize| m.clos.get(c).cloned().flatten().unwrap_or_default();
    match i {
        EmbedInstr::Call { args } | EmbedInstr::CallRet { args, .. } => args.clone(),
        EmbedInstr::Invoke { clo, args } => [args.clone(), caps(*clo)].concat(),
        EmbedInstr::CallClo { args, clos } => {
            let mut r = args.clone();
            for &c in clos {
                r.extend(caps(c));
            }
            r
        }
        _ => Vec::new(),
    }
}

/// The number of explicit arguments of a node: the first items of
/// `eff_args`.
fn explicit(i: &EmbedInstr) -> usize {
    match i {
        EmbedInstr::Call { args }
        | EmbedInstr::CallRet { args, .. }
        | EmbedInstr::Invoke { args, .. }
        | EmbedInstr::CallClo { args, .. } => args.len(),
        _ => 0,
    }
}

/// Wildcard places: removes the invalidation of a reference with a
/// wildcard group at the first call that invalidates it only by overlap. A
/// mutable argument (not the reference itself) has a group at or below
/// the base of a wildcard group of the reference, but no group strictly
/// above a group of the reference.
fn drop_an_overlap_gen(m: &mut EmbedBody) -> bool {
    let strict = |a: &EmbedGroup, b: &EmbedGroup| {
        a.root == b.root && a.path.len() < b.path.len() && b.path.starts_with(&a.path)
    };
    let overlap = |a: &EmbedGroup, b: &EmbedGroup| {
        a.root == b.root
            && if b.wild {
                b.path.starts_with(&a.path) || a.path.starts_with(&b.path)
            } else {
                strict(a, b)
            }
    };
    for n in 0..m.nodes.len() {
        let instr = &m.nodes[n].instr;
        if matches!(instr, EmbedInstr::Free { .. }) {
            continue;
        }
        let args = eff_args(m, instr);
        let nexp = explicit(instr);
        let hit = m.nodes[n].gen.iter().position(|&v| {
            let Some(gv) = m.groups.get(v) else {
                return false;
            };
            if m.clos.get(v).is_some_and(Option::is_some) || !gv.iter().any(|g| g.wild) {
                return false;
            }
            let by = |rule: &dyn Fn(&EmbedGroup, &EmbedGroup) -> bool| {
                args.iter().enumerate().any(|(k, &(a, is_mut))| {
                    is_mut
                        && !(k < nexp && a == v)
                        && m.groups
                            .get(a)
                            .is_some_and(|ga| ga.iter().any(|x| gv.iter().any(|y| rule(x, y))))
                })
            };
            by(&overlap) && !by(&strict)
        });
        if let Some(i) = hit {
            m.nodes[n].gen.remove(i);
            return true;
        }
    }
    false
}

/// B2+: removes the invalidation of a closure value at the first node
/// that invalidates a captured group of it by rule 3 (a mutable argument
/// above the group).
fn drop_a_closure_gen(m: &mut EmbedBody) -> bool {
    let above = |a: &EmbedGroup, b: &EmbedGroup| {
        a.root == b.root && a.path.len() < b.path.len() && b.path.starts_with(&a.path)
    };
    for n in 0..m.nodes.len() {
        let args = eff_args(m, &m.nodes[n].instr);
        let hit = m.nodes[n].gen.iter().position(|&v| {
            m.clos.get(v).cloned().flatten().is_some_and(|caps| {
                caps.iter().any(|&(c, _)| {
                    args.iter().any(|&(a, is_mut)| {
                        is_mut
                            && m.groups
                                .get(a)
                                .zip(m.groups.get(c))
                                .is_some_and(|(ga, gc)| {
                                    ga.iter().any(|x| gc.iter().any(|y| above(x, y)))
                                })
                    })
                })
            })
        });
        if let Some(i) = hit {
            m.nodes[n].gen.remove(i);
            return true;
        }
    }
    false
}

/// B2+: removes the use of the closure value at the first node that runs
/// one (an `Invoke`, or a `CallClo`).
fn drop_a_closure_use(m: &mut EmbedBody) -> bool {
    for node in &mut m.nodes {
        let c = match &node.instr {
            EmbedInstr::Invoke { clo, .. } => Some(*clo),
            EmbedInstr::CallClo { clos, .. } => clos.first().copied(),
            _ => None,
        };
        if let Some(c) = c {
            node.uses.retain(|&u| u != c);
            return true;
        }
    }
    false
}

/// Changes the path of a borrow of a path of a local: one more label. The
/// group of the bound reference no longer fits. A wildcard group above the path
/// still fits the longer path, so such a borrow stays.
fn bend_a_path(m: &mut EmbedBody) -> bool {
    let groups = &m.groups;
    for node in &mut m.nodes {
        if let EmbedInstr::BorrowPath { dst, x, path } = &mut node.instr {
            let wild = groups.get(*dst).is_some_and(|gs| {
                gs.iter()
                    .any(|g| g.wild && g.root == *x && path.starts_with(&g.path))
            });
            if !wild {
                path.push(0);
                return true;
            }
        }
    }
    false
}

/// B1+: a local that still exists after its `Free` (the locals of a
/// successor are wrong).
fn keep_a_freed_local(m: &mut EmbedBody) -> bool {
    for n in 0..m.nodes.len() {
        if let EmbedInstr::Free { x } = m.nodes[n].instr {
            if let Some(&s) = m.nodes[n].succs.first() {
                if let Some(cell) = m.live.get_mut(s).and_then(|row| row.get_mut(x)) {
                    *cell = true;
                    return true;
                }
            }
        }
    }
    false
}

/// Translation validation (`ir_refine::refines`): a mutation of the mirror
/// or of the map that loses a fact of the checker. Returns false when the
/// body has no place for the mutation.
fn lose_a_fact(kind: usize, g: &FactGraph, r: &mut Refinement, m: &mut EmbedBody) -> bool {
    let at = |n: usize| r.node_of.get(n).copied().flatten();
    let var = |v: usize| r.var_of.get(v).copied().flatten();
    for (p, d) in g.nodes.iter().enumerate() {
        let Some(x) = at(p) else { continue };
        match kind {
            // A use of the facts that the mirror node does not have.
            0 => {
                if let Some(i) = d.uses.iter().find_map(|&v| var(v)) {
                    m.nodes[x].uses.retain(|&u| u != i);
                    return true;
                }
            }
            // An invalidation of the facts that the mirror node does not have.
            1 => {
                if let Some(i) = d.gen.iter().find_map(|&v| var(v)) {
                    m.nodes[x].gen.retain(|&u| u != i);
                    return true;
                }
            }
            // A kill in the mirror that the facts do not have.
            2 => {
                if let Some(i) = (0..r.var_of.len())
                    .filter(|v| !d.kill.contains(v))
                    .find_map(var)
                    .filter(|i| !m.nodes[x].kill.contains(i))
                {
                    m.nodes[x].kill.push(i);
                    return true;
                }
            }
            // An edge of the facts with no path in the mirror.
            3 => {
                if d.succs.iter().any(|&q| at(q).is_some()) {
                    m.nodes[x].succs.clear();
                    return true;
                }
            }
            // A variable that the body uses and invalidates, with no mirror
            // variable.
            4 => {
                let used = |v: usize| {
                    g.nodes
                        .iter()
                        .enumerate()
                        .any(|(n, e)| at(n).is_some() && e.uses.contains(&v))
                };
                if let Some(&v) = d.gen.iter().find(|&&v| var(v).is_some() && used(v)) {
                    r.var_of[v] = None;
                    return true;
                }
            }
            // A node of the body that the map leaves out, with an edge into
            // the body.
            _ => {
                if p != 0 && d.succs.iter().any(|&q| at(q).is_some()) {
                    r.node_of[p] = None;
                    return true;
                }
            }
        }
    }
    false
}

/// The kinds of [`lose_a_fact`], as text.
const LOST: [&str; 6] = [
    "dropped uses",
    "dropped invalidations",
    "added kills",
    "cut edges",
    "unmapped variables",
    "unmapped nodes",
];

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
    let mut reasons: BTreeMap<&'static str, usize> = BTreeMap::new();
    let mut failures = Vec::new();
    // The components where the gen sets of the checker and of the spec differ.
    let mut gen_differs = Vec::new();
    // (mutations made, mutations caught).
    let (mut killed, mut used, mut gens) = ((0usize, 0usize), (0usize, 0usize), (0usize, 0usize));
    let mut bent = (0usize, 0usize);
    // Translation validation: (mirrors checked, mirrors that refine the
    // facts), the mirrors that do not, and (made, caught) for each kind of
    // lost fact.
    let mut refined = (0usize, 0usize);
    // The components whose nodes in no body have no W0301 error (`ir_rest`).
    let mut rest = (0usize, 0usize);
    let mut not_refined = Vec::new();
    let mut lost = [(0usize, 0usize); 6];
    // B2+: (bodies with a closure value, dropped closure invalidations made
    // and caught, dropped closure uses made and caught).
    let (mut with_clos, mut clo_gens, mut clo_uses) = (0usize, (0usize, 0usize), (0usize, 0usize));
    // (bodies with a `Free`, with a `Free` of a borrowed root), and the
    // freed locals that the mutation keeps (made, caught).
    let (mut frees, mut kept) = ((0usize, 0usize), (0usize, 0usize));
    // B1m: the bodies in the fragment with a reference with more than one
    // group, and the dropped groups of a binding (made, caught).
    let (mut multi, mut dropped) = (0usize, (0usize, 0usize));
    // Wildcard places: the bodies in the fragment with a wildcard group,
    // and the dropped invalidations by overlap (made, caught).
    let (mut wild, mut overlaps) = (0usize, (0usize, 0usize));
    // B1rc: (mirrors with a borrow through an `Rc` handle, mirrors that pass
    // `rc_ok`), and the tables with no handle named (made, caught).
    let (mut rcs, mut rc_cut) = ((0usize, 0usize), (0usize, 0usize));
    // Loads (`EmbedInstr::Load`): the bodies with one, and the mutations of
    // the held reference (a dropped use, a held reference that does not fit).
    let (mut with_loads, mut held_uses, mut bent_loads) =
        (0usize, (0usize, 0usize), (0usize, 0usize));
    // The held reference of each load (`ir_held::held_ok`): (bodies with a
    // load that pass `embed_errors` and `accepts`, bodies that pass), and the mutations (a store before the load,
    // another held reference: made, caught).
    let (mut held_checked, mut stored, mut swapped) =
        ((0usize, 0usize), (0usize, 0usize), (0usize, 0usize));
    for path in paths {
        if std::env::var("EMBED_FILE").is_ok_and(|f| !path.ends_with(&f)) {
            continue;
        }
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
        let (prog, comps) = weft_sema::factgen::full_components(&c.analysis, built);
        let Ok(comps) = comps else {
            continue;
        };
        for comp in &comps {
            all += 1;
            let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
            if gen != spec_invalidated_at(&comp.facts) {
                gen_differs.push(format!("{name}: `{}`", comp.facts.name));
            }
            let ms = match weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen) {
                Err(why) => {
                    *reasons.entry(why).or_default() += 1;
                    continue;
                }
                Ok(ms) => ms,
            };
            let mut whole = true;
            let graph =
                weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
            let mut cover = vec![false; comp.facts.nodes.len()];
            for p in ms.iter().flat_map(|m| &m.nodes) {
                cover[p.index()] = true;
            }
            rest.0 += 1;
            rest.1 += usize::from(ir_rest(&graph, &cover));
            for (k, one) in ms.iter().enumerate() {
                bodies.0 += 1;
                let m = match &one.mirror {
                    Err(why) => {
                        whole = false;
                        if std::env::var("EMBED_WHY").is_ok_and(|w| w == *why) {
                            eprintln!("why: {name} `{}` body {k}", comp.facts.name);
                        }
                        *reasons.entry(why).or_default() += 1;
                        continue;
                    }
                    Ok(m) => m,
                };
                bodies.1 += 1;
                with_clos += usize::from(m.clos.iter().any(Option::is_some));
                islands += usize::from(k > 0);
                with_refs += usize::from(!m.groups.is_empty());
                multi += usize::from(m.groups.iter().any(|g| g.len() > 1));
                wild += usize::from(m.groups.iter().flatten().any(|g| g.wild));
                // B1rc: each mirror with a borrow through an `Rc` handle passes
                // `rc_ok`. With no handle named for its nodes, the borrow names
                // a group root, and `rc_ok` must reject it.
                if one.rc.through.iter().any(Option::is_some) {
                    rcs.0 += 1;
                    rcs.1 += usize::from(rc_ok(m, &one.rc));
                    let cut = EmbedRc {
                        root: one.rc.root.clone(),
                        handle: one.rc.handle.clone(),
                        through: vec![None; one.rc.through.len()],
                    };
                    rc_cut.0 += 1;
                    rc_cut.1 += usize::from(!rc_ok(m, &cut));
                }
                with_ends += usize::from(
                    m.nodes
                        .iter()
                        .skip(1)
                        .any(|d| d.kill.iter().any(|&v| bound(&d.instr) != Some(v))),
                );
                let freed: Vec<usize> = m
                    .nodes
                    .iter()
                    .filter_map(|d| match d.instr {
                        EmbedInstr::Free { x } => Some(x),
                        _ => None,
                    })
                    .collect();
                frees.0 += usize::from(!freed.is_empty());
                frees.1 += usize::from(m.groups.iter().flatten().any(|g| freed.contains(&g.root)));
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
                refined.0 += 1;
                if refines(
                    &graph,
                    m,
                    &weft_sema::factgen::embed::refinement(&graph, one)
                        .expect("the map is in range"),
                ) {
                    refined.1 += 1;
                } else {
                    not_refined.push(format!("{name}: `{}` body {k}", comp.facts.name));
                }
                for (kind, n) in lost.iter_mut().enumerate() {
                    let mut m = again();
                    let mut r = weft_sema::factgen::embed::refinement(&graph, one)
                        .expect("the map is in range");
                    if lose_a_fact(kind, &graph, &mut r, &mut m) {
                        n.0 += 1;
                        n.1 += usize::from(!refines(&graph, &m, &r));
                    }
                }
                let mut m = again();
                if add_a_false_end(&mut m) {
                    killed.0 += 1;
                    killed.1 += usize::from(!embed_errors(&m).is_empty());
                }
                with_loads += usize::from(
                    again()
                        .nodes
                        .iter()
                        .any(|d| matches!(d.instr, EmbedInstr::Load { .. })),
                );
                let m = again();
                if m.nodes
                    .iter()
                    .any(|d| matches!(d.instr, EmbedInstr::Load { .. }))
                    && embed_errors(&m).is_empty()
                    && accepts(&m)
                {
                    held_checked.0 += 1;
                    if held_ok(&m, &one.homes) {
                        held_checked.1 += 1;
                        let mut m = again();
                        if store_before_a_load(&mut m) {
                            stored.0 += 1;
                            stored.1 += usize::from(!held_ok(&m, &one.homes));
                        }
                        let mut m = again();
                        if swap_a_held(&mut m) {
                            swapped.0 += 1;
                            swapped.1 += usize::from(!held_ok(&m, &one.homes));
                        }
                    }
                }
                let mut m = again();
                if drop_a_held_use(&mut m) {
                    held_uses.0 += 1;
                    held_uses.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if bend_a_load(&mut m) {
                    bent_loads.0 += 1;
                    bent_loads.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if drop_a_use(&mut m) {
                    used.0 += 1;
                    used.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if bend_a_path(&mut m) {
                    bent.0 += 1;
                    bent.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if keep_a_freed_local(&mut m) {
                    kept.0 += 1;
                    kept.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if drop_a_closure_gen(&mut m) {
                    clo_gens.0 += 1;
                    clo_gens.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if drop_a_closure_use(&mut m) {
                    clo_uses.0 += 1;
                    clo_uses.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if drop_a_needed_gen(&mut m) {
                    gens.0 += 1;
                    gens.1 += usize::from(!embed_errors(&m).is_empty());
                }
                let mut m = again();
                if drop_an_overlap_gen(&mut m) {
                    overlaps.0 += 1;
                    overlaps.1 += usize::from(!embed_errors(&m).is_empty());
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
         clause bodies, {with_refs} with references, {with_ends} with the end of a version)",
        bodies.1, bodies.0
    );
    eprintln!(
        "B1rc: {} bodies with a borrow through a handle, {} pass `rc_ok`; mutations caught: {} \
         of {} tables with no handle named",
        rcs.0, rcs.1, rc_cut.1, rc_cut.0
    );
    eprintln!(
        "B1+: {} bodies with a free, {} with a free of a borrowed root",
        frees.0, frees.1
    );
    eprintln!(
        "B1m: {multi} bodies with a reference with more than one place; mutations caught: {} of \
         {} dropped groups of a binding",
        dropped.1, dropped.0
    );
    eprintln!(
        "wildcard places: {wild} bodies with a wildcard group; mutations caught: {} of {} \
         dropped invalidations by overlap",
        overlaps.1, overlaps.0
    );
    eprintln!(
        "loads: {with_loads} bodies with a load; mutations caught: {} of {} dropped uses of the \
         held reference, {} of {} held references that do not fit",
        held_uses.1, held_uses.0, bent_loads.1, bent_loads.0
    );
    eprintln!(
        "held references: {} of {} accepted bodies with a load pass `held_ok`; mutations caught: {} of {} \
         stores before a load, {} of {} other held references",
        held_checked.1, held_checked.0, stored.1, stored.0, swapped.1, swapped.0
    );
    for (why, n) in &reasons {
        eprintln!("  out: {n:4} {why}");
    }
    eprintln!(
        "mutations caught: {} of {} false ends, {} of {} dropped uses, {} of {} dropped \
         invalidations, {} of {} bent paths, {} of {} kept freed locals",
        killed.1, killed.0, used.1, used.0, gens.1, gens.0, bent.1, bent.0, kept.1, kept.0
    );
    eprintln!(
        "B2+: {with_clos} bodies with a closure value; mutations caught: {} of {} dropped \
         closure invalidations, {} of {} dropped closure uses",
        clo_gens.1, clo_gens.0, clo_uses.1, clo_uses.0
    );
    eprintln!(
        "translation validation: {} of {} mirrors refine the facts; mutations caught: {}",
        refined.1,
        refined.0,
        LOST.iter()
            .zip(&lost)
            .map(|(what, n)| format!("{} of {} {what}", n.1, n.0))
            .collect::<Vec<_>>()
            .join(", ")
    );
    assert!(
        not_refined.is_empty(),
        "a mirror does not refine the facts of the checker:\n{}",
        not_refined.join("\n")
    );
    assert!(refined.0 >= 5301, "only {} mirrors checked", refined.0);
    // No component of the corpus has a W0301 error at a node in no body.
    eprintln!(
        "nodes in no body: {} of {} components have no W0301 error there",
        rest.1, rest.0
    );
    assert_eq!(rest.0, rest.1, "a W0301 error at a node in no body");
    for (what, n) in LOST.iter().zip(&lost) {
        assert_eq!(
            n.0, n.1,
            "a lost fact that the validation does not see: {what}"
        );
        assert!(n.0 >= 10, "too few mutations: {what}");
    }
    assert_eq!(bent.0, bent.1, "a bent path that the check does not see");
    assert_eq!(
        overlaps.0, overlaps.1,
        "a dropped invalidation by overlap that the check does not see"
    );
    assert!(wild >= 102, "only {wild} bodies with a wildcard group");
    assert_eq!(
        rcs.0, rcs.1,
        "a mirror with a borrow through a handle fails `rc_ok`"
    );
    assert_eq!(
        rc_cut.0, rc_cut.1,
        "a borrow of a group root that `rc_ok` does not see"
    );
    assert!(
        rcs.0 >= 37,
        "only {} bodies with a borrow through a handle",
        rcs.0
    );
    assert!(overlaps.0 >= 11, "too few invalidations by overlap");
    assert_eq!(
        dropped.0, dropped.1,
        "a dropped group of a binding that the check does not see"
    );
    assert_eq!(
        clo_gens.0, clo_gens.1,
        "a dropped closure invalidation that the check does not see"
    );
    assert_eq!(
        clo_uses.0, clo_uses.1,
        "a dropped closure use that the check does not see"
    );
    assert!(
        with_clos >= 512,
        "only {with_clos} bodies with a closure value"
    );
    assert!(clo_uses.0 > 100, "too few runs of a closure value");
    assert!(bent.0 > 20, "too few borrows of a path of a local");
    assert_eq!(
        kept.0, kept.1,
        "a kept freed local that the check does not see"
    );
    assert!(kept.0 > 100, "too few frees");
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
    assert_eq!(
        held_uses.0, held_uses.1,
        "a dropped use of a held reference that the check does not see"
    );
    assert_eq!(
        bent_loads.0, bent_loads.1,
        "a held reference that does not fit that the check does not see"
    );
    assert!(with_loads >= 32, "only {with_loads} bodies with a load");
    assert_eq!(
        stored.0, stored.1,
        "a store before a load that `held_ok` does not see"
    );
    assert_eq!(
        swapped.0, swapped.1,
        "another held reference that `held_ok` does not see"
    );
    assert!(
        held_checked.1 + 1 >= held_checked.0 && stored.0 >= 15 && swapped.0 >= 10,
        "too few loads that pass `held_ok`: {held_checked:?}, {stored:?}, {swapped:?}"
    );
    assert!(
        clo_gens.0 > 10,
        "too few runs that invalidate a closure value"
    );
    assert!(
        gen_differs.is_empty(),
        "the gen sets of the checker and of the spec differ:\n{}",
        gen_differs.join("\n")
    );
    assert!(
        failures.is_empty(),
        "the embedding check fails:\n{}",
        failures.join("\n")
    );
    assert!(gens.0 > 20, "too few calls that invalidate by rule 3");
    assert!(inside >= 2891, "only {inside} components in the fragment");
    assert!(
        islands >= 2398,
        "only {islands} closure or clause bodies in the fragment"
    );
    assert!(
        with_refs >= 2685,
        "only {with_refs} components with references"
    );
}

/// Wildcard places (`docs/plan/core-ir.md`, "Borrowing model: wildcard
/// places as built"): `cur` walks down the list, so its place is the
/// wildcard place `head..` (some place at or below `head`). The mirror of
/// `set_last` has a wildcard group, passes the check, and the checker
/// accepts its facts. So `thm_ir_w0301_no_ub` covers the body.
#[test]
fn a_wildcard_place_is_in_the_fragment() {
    let src = "struct Node { val: u64, next: Vec<Node> }

fn set_last(head: &Node, x: u64) / mut(head..) {
    let cur = head
    while cur.next.len() > 0 {
        cur = &cur.next[0]
    }
    cur.val = x
    print(cur.val)
}

fn main() {}
";
    let c = check_source("wild.wf", src, Options::from_markers(src));
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|k| k.facts.name == "set_last")
        .expect("a component of `set_last`");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    assert_eq!(gen, spec_invalidated_at(&comp.facts));
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let m = ms[0]
        .mirror
        .as_ref()
        .expect("`set_last` is in the fragment");
    assert!(m.groups.iter().flatten().any(|g| g.wild), "{m:?}");
    assert!(embed_errors(m).is_empty(), "{:?}", embed_errors(m));
    assert!(accepts(m));
}

/// The `in` form of ADR 0005 (`proofs/link/README.md`, the old gap of
/// `ret_ok`): `pick` changes `w.entities` and returns a reference in
/// `w.entities[]`. The call invalidates its argument `x`, but the result is
/// valid. The mirror of `main` is in the fragment, its call has a result
/// whose argument the call invalidates, and it passes the check. So
/// `thm_ir_w0301_no_ub` covers the program.
#[test]
fn the_in_form_result_is_in_the_fragment() {
    let src = "struct Entity { hp: u64 }
struct World { entities: Vec<Entity> }

fn pick(w: &World, e: &Entity in w.entities[]) -> &Entity in w.entities[] / mut(w.entities) {
    e
}

fn add(w: &World) / mut(w.entities) {
    w.entities.push(Entity { hp: 5 })
}

fn main() {
    let w = World { entities: Vec.new() }
    let wr = &w
    add(wr)
    let x = &wr.entities[0]
    let r = pick(wr, x)
    print(r.hp)
}
";
    let c = check_source("in_form.wf", src, Options::from_markers(src));
    assert!(c.diags.is_empty(), "{:?}", c.diags);
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|k| k.facts.name == "main")
        .expect("a component of `main`");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    assert_eq!(gen, spec_invalidated_at(&comp.facts));
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let m = ms[0].mirror.as_ref().expect("`main` is in the fragment");
    assert!(embed_errors(m).is_empty(), "{:?}", embed_errors(m));
    let call = m
        .nodes
        .iter()
        .find_map(|d| match &d.instr {
            EmbedInstr::CallRet { args, arg, up, .. } => Some((d, args, *arg, *up)),
            _ => None,
        })
        .expect("a call with a result");
    let (d, args, arg, up) = call;
    // The call invalidates the argument of the result (`x`), and the
    // anchor of the result is above it.
    assert!(d.gen.contains(&args[arg].0), "{m:?}");
    assert!(up > 0);
    assert!(m
        .nodes
        .iter()
        .any(|d| matches!(d.instr, EmbedInstr::Ret { .. })));
}

/// B2+ (track P stage P8, part 2): the glue gives the closure values of a
/// body. `grow` makes a closure value that changes `w.entities` through the
/// captured reference `es`, runs it, gives it to `run`, copies it and runs
/// the copy. The mirror has a `MkClosure`, an `Invoke`, a `CallClo` and a
/// `CopyClo`, the captured reference is mutable, and the mirror passes the
/// check. In `bad` the run of the closure value invalidates `first`: the
/// mirror passes the embedding check, and its facts have a use of an
/// invalid reference, as the checker says (W0301).
#[test]
fn closure_values_are_in_the_fragment() {
    let src = "struct Entity { hp: i32 }
struct World { entities: Vec<Entity> }
fn run(f: fn()) { f() }
fn grow(w: &World) / mut(w.entities) {
    let es = &w.entities
    let f = || es.push(Entity { hp: 1 })
    f()
    run(f)
    let g = f
    g()
}
fn bad(w: &World) / mut(w.entities) {
    let es = &w.entities
    let first = &w.entities[0]
    let f = || es.clear()
    f()
    print(first.hp)
}
fn main() {}
";
    let c = check_source("clos.wf", src, Options::from_markers(src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let mirror = |name: &str| {
        let comp = comps
            .iter()
            .find(|k| k.facts.name == name)
            .expect("a component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen)
            .expect("the mirrors")
            .swap_remove(0)
            .mirror
            .expect("the entry body is in the fragment")
    };
    let m = mirror("grow");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m), "{m:?}");
    let has = |p: fn(&EmbedInstr) -> bool| m.nodes.iter().any(|d| p(&d.instr));
    assert!(has(
        |i| matches!(i, EmbedInstr::MkClosure { caps, .. } if caps.iter().all(|c| c.1))
    ));
    assert!(has(|i| matches!(i, EmbedInstr::Invoke { .. })));
    assert!(has(
        |i| matches!(i, EmbedInstr::CallClo { clos, .. } if clos.len() == 1)
    ));
    assert!(has(|i| matches!(i, EmbedInstr::CopyClo { .. })));
    let m = mirror("bad");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(!accepts(&m), "{m:?}");
    assert!(c.diags.iter().any(|d| d.code == "W0301"), "{:?}", c.diags);
}

/// A copy of a function value with no maker in the body into a closure
/// value (`fn_value_copy`). In `ok`, `x2 = id(x1)` is the result of a
/// call, so the mirror reads `x2` as a reference. `x3` is a closure value
/// (the other branch makes a closure). The copy `x3 = copy x2` is a maker
/// of `x3` that captures `x2`, and the run of `x3` uses it. The mirror
/// passes the check. Mutation: with no captures at that maker, the run of
/// `x3` does not use `x2`, and the check fails. In `bad`, a push between
/// the copy and the run invalidates the reference that `x2` holds: the
/// checker rejects the body (W0301) and the body has no proof.
#[test]
fn a_copy_of_a_function_value_result_is_a_maker() {
    let src = "fn id<T>(x: T) -> T { x }
fn ok(c: bool) {
    let v = [1, 2]
    let r0 = &v[0]
    let x1 = || print(r0)
    let x2 = id(x1)
    let x3 = if c { x2 } else { || print(0) }
    x3()
}
fn bad(c: bool) {
    let v = [1, 2]
    let r0 = &v[0]
    let x1 = || print(r0)
    let x2 = id(x1)
    let x3 = if c { x2 } else { || print(0) }
    v.push(9)
    x3()
}
fn main() {}
";
    let body = |name: &str| {
        mirrors_of(src)
            .0
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let codes = mirrors_of(src).1;
    let m = body("ok").unwrap_or_else(|e| panic!("`ok` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m), "{m:?}");
    let makers: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| {
            matches!(&m.nodes[n].instr, EmbedInstr::MkClosure { caps, .. } if !caps.is_empty())
        })
        .collect();
    assert!(!makers.is_empty(), "{m:?}");
    let mut cut = body("ok").expect("in");
    for &n in &makers {
        if let EmbedInstr::MkClosure { caps, .. } = &mut cut.nodes[n].instr {
            caps.clear();
        }
    }
    assert!(
        !embed_errors(&cut).is_empty() || !accepts(&cut),
        "a maker with no captures"
    );
    assert!(codes.iter().any(|c| c == "W0301"), "{codes:?}");
    if let Ok(b) = body("bad") {
        assert!(!embed_errors(&b).is_empty() || !accepts(&b), "{b:?}");
    }
}

/// A local that holds a closure and later the result of a call. In `ok`,
/// `x5` holds `|| print(0)`, and on one path `id(x1)`. The two closures are
/// one family with merged captures (`bind_merged_caps`): the maker of
/// `|| print(0)` captures a new borrow of `v[0]`, the place that `x1`
/// captures. The new borrow is a new node before the maker. The mirror
/// passes the check. Mutation: with no new borrow, the maker reads an
/// unbound reference, and the check fails. In `bad`, a push before the run
/// invalidates the reference that `x5` holds: the checker rejects the body
/// (W0301) and the body has no proof. (Before the late merged captures, the
/// glue made `x5` a reference, in the retry `Retry::fn_refs`.)
#[test]
fn a_local_with_a_closure_and_a_result_is_a_reference() {
    let src = "fn id<T>(x: T) -> T { x }
fn ok(c: bool) {
    let v = [1, 2]
    let r0 = &v[0]
    let x1 = || print(r0)
    let x5: fn() = || print(0)
    if c { x5 = id(x1) }
    x5()
}
fn bad(c: bool) {
    let v = [1, 2]
    let r0 = &v[0]
    let x1 = || print(r0)
    let x5: fn() = || print(0)
    if c { x5 = id(x1) }
    v.push(9)
    x5()
}
fn main() {}
";
    let body = |name: &str| {
        mirrors_of(src)
            .0
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let (n, m) = mirrors_of(src)
        .0
        .into_iter()
        .find(|c| c.0 == "ok")
        .expect("a component `ok`")
        .1
        .into_iter()
        .next()
        .expect("a body");
    let m = m.unwrap_or_else(|e| panic!("`ok` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m), "{m:?}");
    // Two closure values: `x1` and the family of `x5`.
    assert_eq!(m.clos.iter().filter(|k| k.is_some()).count(), 2, "{m:?}");
    let borrows: Vec<usize> = (n..m.nodes.len())
        .filter(|&k| matches!(m.nodes[k].instr, EmbedInstr::BorrowPath { .. }))
        .collect();
    assert!(!borrows.is_empty(), "{m:?}");
    let mut cut = m;
    for &k in &borrows {
        cut.nodes[k].instr = EmbedInstr::Nop;
    }
    assert!(
        !embed_errors(&cut).is_empty() || !accepts(&cut),
        "no new borrow"
    );
    assert!(mirrors_of(src).1.iter().any(|c| c == "W0301"));
    if let Ok(b) = body("bad") {
        assert!(!embed_errors(&b).is_empty() || !accepts(&b), "{b:?}");
    }
}

/// The value of a `scope` body that is a closure value
/// (`closure_values`, `exit_dest`). In `ok`, `x3 = scope { s => x1 }`
/// gives `x3` the closure value `x1`: `x3` is a closure value, and the
/// `Exit` node of the scope copies the closure value of `_0` of the scope
/// body into it (`CopyClo`). The mirror passes the check. Mutation: with
/// no copy at that node, the run of `x3` reads an unbound closure value,
/// and the check fails. In `bad`, a push before the run invalidates the
/// reference that `x1` captures: the mirror passes the embedding check,
/// and its facts have a use of an invalid reference, as the checker says
/// (W0301).
#[test]
fn the_value_of_a_scope_can_be_a_closure_value() {
    let src = "fn ok(c: bool) {
    let v = [1, 2]
    let r0 = &v[0]
    let x1 = || print(r0)
    let x3 = scope { s => x1 }
    x3()
}
fn bad(c: bool) {
    let v = [1, 2]
    let r0 = &v[0]
    let x1 = || print(r0)
    let x3 = scope { s => x1 }
    v.push(9)
    x3()
}
fn main() {}
";
    let body = |name: &str| {
        mirrors_of(src)
            .0
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let m = body("ok").unwrap_or_else(|e| panic!("`ok` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m), "{m:?}");
    let copies: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| matches!(m.nodes[n].instr, EmbedInstr::CopyClo { .. }))
        .collect();
    assert!(!copies.is_empty(), "{m:?}");
    let mut cut = body("ok").expect("in");
    for &n in &copies {
        cut.nodes[n].instr = EmbedInstr::Nop;
    }
    assert!(
        !embed_errors(&cut).is_empty() || !accepts(&cut),
        "no copy of the closure value"
    );
    let b = body("bad").unwrap_or_else(|e| panic!("`bad` is out: {e}"));
    assert!(embed_errors(&b).is_empty(), "{:?}", embed_errors(&b));
    assert!(!accepts(&b), "{b:?}");
    assert!(mirrors_of(src).1.iter().any(|c| c == "W0301"));
}

/// A callee that runs a function value of its arguments and returns a
/// reference (`call_rets`). In `ok`, `ap1(|q: &u64| q, r)` runs the closure
/// in the callee: the nodes of that run are between the `Main` node and the
/// `Ret` node of the call. The `Ret` node gets a new `CallRet` node right
/// before it (`reentered_rets`), and the mirror passes the check. The new
/// node uses the arguments again, so it is stricter than the facts.
/// Mutation: with no use of the argument at the new node, the mirror does
/// not refine the facts of the `Ret` node, and the check fails. In `bad`,
/// a push after the call invalidates the result: the checker rejects the
/// body (W0301) and the body has no proof.
#[test]
fn a_result_after_a_run_of_a_function_value_is_in_the_fragment() {
    let src = "fn ap1<T>(f: fn(T) -> T, x: T) -> T { f(x) }
fn ok(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x3 = ap1(|q: &u64| q, r)
    print(x3)
}
fn bad(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x3 = ap1(|q: &u64| q, r)
    v.push(9)
    print(x3)
}
fn main() {}
";
    let body = |name: &str| {
        mirrors_of(src)
            .0
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let m = body("ok").unwrap_or_else(|e| panic!("`ok` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m), "{m:?}");
    // The `Ret` node follows a new `CallRet` node, and the `Main` node of
    // the call is not the node before it.
    let ret = (0..m.nodes.len())
        .find(|&n| matches!(m.nodes[n].instr, EmbedInstr::Ret { .. }))
        .expect("a `Ret` node");
    let EmbedInstr::Ret { call, .. } = m.nodes[ret].instr else {
        unreachable!()
    };
    assert!(
        matches!(m.nodes[call].instr, EmbedInstr::CallRet { .. }),
        "{m:?}"
    );
    let mut cut = body("ok").expect("in");
    cut.nodes[call].uses.clear();
    if let EmbedInstr::CallRet { args, .. } = &mut cut.nodes[call].instr {
        args.clear();
    }
    assert!(
        !embed_errors(&cut).is_empty() || !accepts(&cut),
        "a new call node with no arguments"
    );
    assert!(mirrors_of(src).1.iter().any(|c| c == "W0301"));
    if let Ok(b) = body("bad") {
        assert!(!embed_errors(&b).is_empty() || !accepts(&b), "{b:?}");
    }
}

/// The mirrors of the bodies of one component: for each body the number
/// of its fact nodes and its mirror.
type BodyMirrors = Vec<(usize, Result<EmbedBody, &'static str>)>;

/// The mirrors of the components of `src`, by the name of each component,
/// and the codes of the diagnostics.
fn mirrors_of(src: &str) -> (Vec<(String, BodyMirrors)>, Vec<String>) {
    let c = check_source("t.wf", src, Options::from_markers(src));
    let codes = c.diags.iter().map(|d| d.code.to_string()).collect();
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let out = comps
        .iter()
        .map(|comp| {
            let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
            let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen)
                .expect("the mirrors")
                .into_iter()
                .map(|m| (m.nodes.len(), m.mirror))
                .collect();
            (comp.facts.name.clone(), ms)
        })
        .collect();
    (out, codes)
}

/// Track P, the borrowing fragment as built (`docs/plan/core-ir.md` 6):
/// the glue encodings with the existing instructions.
///
/// - `temp_ok`, `temp_bad`: a call changes the local `v` in place (the
///   clause of the local handler runs at the call). The mirror puts a new
///   node before the call: a `Borrow` of `v` into a new reference, which the
///   call gets as a mutable argument. In `temp_bad` the call invalidates
///   `r`: the mirror passes the embedding check and `accepts` rejects it,
///   as the checker does (W0301).
/// - `tested`: the test of a variant binds the `W` variable as a borrow of
///   the variant place (a `Borrow`, with no `&` in the source).
/// - `held`: a tuple with one reference and a copy of its part are `Copy`s,
///   and a borrow through the reference of the part is a `Child`.
/// - `scoped`: the `scope` node binds the capability as a `Borrow` of the
///   capability local; new nodes start the local before the scope and end
///   it on the abort edge.
/// - `kept`: a closure body borrows through a `Kept` capture of a reference.
#[test]
fn the_glue_encodings_with_the_existing_instructions_are_in_the_fragment() {
    let src = "effect Tick { fn tick() }
struct World { entities: Vec<u64> }
fn work(n: u64) { tick() }
fn apply(f: fn(u64), n: u64) { f(n) }
fn temp_ok() {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() { v.clear()
            resume(()) } } in {
        apply(work, 1)
        let r = &v[0]
        print(r + 0)
    }
}
fn temp_bad() {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() { v.clear()
            resume(()) } } in {
        let r = &v[0]
        apply(work, 1)
        print(r + 0)   //~ W0301
    }
}
fn tested(o: Option<u64>) {
    match o {
        Some(x) => print(x),
        None => print(0),
    }
}
fn held(v: &Vec<u64>) {
    let t = (v, 1)
    let r = t.0
    print(r[0])
    let e = &t.0[0]
    print(e)
}
fn scoped(v: &Vec<u64>) / async, par {
    scope { s =>
        let go = || s.spawn(|| v.len())
        go()
    }
}
fn kept(w: &World) {
    let f = || { let es = &w.entities
        print(es.len()) }
    f()
}
fn main() {}
";
    let (comps, codes) = mirrors_of(src);
    assert_eq!(codes, vec!["W0301".to_string()]);
    let body = |name: &str, k: usize| -> (usize, &EmbedBody) {
        let ms = &comps
            .iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1;
        let (n, m) = &ms[k];
        let m = m
            .as_ref()
            .unwrap_or_else(|e| panic!("`{name}` body {k} is out: {e}"));
        assert!(embed_errors(m).is_empty(), "{name}: {:?}", embed_errors(m));
        (*n, m)
    };
    // A new borrow before a call that changes a local in place.
    for (name, ok) in [("temp_ok", true), ("temp_bad", false)] {
        let (facts, m) = body(name, 0);
        assert_eq!(accepts(m), ok, "{name}: {m:?}");
        let fresh = m
            .nodes
            .iter()
            .enumerate()
            .skip(facts)
            .find_map(|(k, d)| match d.instr {
                EmbedInstr::Borrow { dst, .. } => Some((k, dst)),
                _ => None,
            });
        let (k, t) = fresh.expect("a new borrow");
        let call = m.nodes[k].succs[0];
        assert!(
            matches!(&m.nodes[call].instr, EmbedInstr::Call { args } if args.contains(&(t, true))),
            "{name}: {m:?}"
        );
    }
    let has = |m: &EmbedBody, p: &dyn Fn(&EmbedInstr) -> bool| m.nodes.iter().any(|d| p(&d.instr));
    let (_, m) = body("tested", 0);
    assert!(accepts(m));
    assert!(has(m, &|i| matches!(i, EmbedInstr::Borrow { .. })), "{m:?}");
    let (_, m) = body("held", 0);
    assert!(accepts(m));
    let copies = m
        .nodes
        .iter()
        .filter(|d| matches!(d.instr, EmbedInstr::Copy { .. }))
        .count();
    assert!(copies >= 2, "{m:?}");
    assert!(has(m, &|i| matches!(i, EmbedInstr::Child { .. })), "{m:?}");
    let (facts, m) = body("scoped", 0);
    assert!(accepts(m));
    let added: Vec<&EmbedInstr> = m.nodes.iter().skip(facts).map(|d| &d.instr).collect();
    assert!(
        added.iter().any(|i| matches!(i, EmbedInstr::Alloc { .. })),
        "{m:?}"
    );
    assert!(
        added.iter().any(|i| matches!(i, EmbedInstr::Free { .. })),
        "{m:?}"
    );
    let (_, m) = body("kept", 1);
    assert!(accepts(m));
    assert!(has(m, &|i| matches!(i, EmbedInstr::Copy { .. })), "{m:?}");
}

/// Track P, closure values in a struct or a tuple (`docs/plan/core-ir.md`
/// 6): a value that holds one closure value and no other reference is a
/// copy of that closure value (`CopyClo`).
///
/// - `field_ok`, `field_bad`: a struct with a closure, a copy of its field
///   and a run of the copy. In `field_bad` the run invalidates `first`: the
///   mirror passes the embedding check and `accepts` rejects it, as the
///   checker does (W0301).
/// - `tuple_ok`: a tuple with a closure and a number. The read of the
///   number runs nothing (`Nop`).
/// - `part_ok`: a write of a closure into the field of a struct.
/// - `kept_ok`: a closure keeps the struct (a `Kept` capture). It holds no
///   reference: each run gets the closure value of the struct too
///   (`CallClo`). The closure body runs a copy of the field.
#[test]
fn a_closure_value_in_a_struct_or_a_tuple_is_in_the_fragment() {
    let src = "struct Entity { hp: u64 }
struct World { entities: Vec<Entity> }
struct H { f: fn() }
struct HH { h: H, n: u64 }
fn field_ok(w: &World) / mut(w.entities) {
    let h = H { f: || w.entities.push(Entity { hp: 1 }) }
    let g = h.f
    g()
}
fn field_bad(w: &World) / mut(w.entities) {
    let first = &w.entities[0]
    let h = H { f: || w.entities.push(Entity { hp: 1 }) }
    let g = h.f
    g()
    print(first.hp)   //~ W0301
}
fn tuple_ok(w: &World) / mut(w.entities) {
    let first = &w.entities[0]
    print(first.hp)
    let t = (|| w.entities.push(Entity { hp: 1 }), 1)
    let (h, n) = t
    h()
    print(n)
}
fn part_ok(w: &World) / mut(w.entities) {
    let h = H { f: || print(0) }
    h.f = || w.entities.push(Entity { hp: 1 })
    let g = h.f
    g()
}
fn kept_ok(w: &World) / mut(w.entities) {
    let hh = HH { h: H { f: || w.entities.push(Entity { hp: 1 }) }, n: 1 }
    let k = || { let g = hh.h.f
        g() }
    k()
}
fn main() {}
";
    let (comps, codes) = mirrors_of(src);
    assert_eq!(codes, vec!["W0301".to_string()]);
    let body = |name: &str, k: usize| -> &EmbedBody {
        let ms = &comps
            .iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1;
        let m = ms[k]
            .1
            .as_ref()
            .unwrap_or_else(|e| panic!("`{name}` body {k} is out: {e}"));
        assert!(embed_errors(m).is_empty(), "{name}: {:?}", embed_errors(m));
        m
    };
    let has = |m: &EmbedBody, p: &dyn Fn(&EmbedInstr) -> bool| m.nodes.iter().any(|d| p(&d.instr));
    let copies = |m: &EmbedBody| {
        m.nodes
            .iter()
            .filter(|d| matches!(d.instr, EmbedInstr::CopyClo { .. }))
            .count()
    };
    for (name, ok) in [
        ("field_ok", true),
        ("field_bad", false),
        ("tuple_ok", true),
        ("part_ok", true),
    ] {
        let m = body(name, 0);
        assert_eq!(accepts(m), ok, "{name}: {m:?}");
        assert!(copies(m) >= 2, "{name}: {m:?}");
        assert!(
            has(m, &|i| matches!(i, EmbedInstr::Invoke { .. })),
            "{name}: {m:?}"
        );
    }
    let m = body("tuple_ok", 0);
    assert!(has(m, &|i| matches!(i, EmbedInstr::Nop)), "{m:?}");
    let m = body("kept_ok", 0);
    assert!(accepts(m), "{m:?}");
    assert!(
        has(
            m,
            &|i| matches!(i, EmbedInstr::MkClosure { caps, .. } if caps.is_empty())
        ),
        "{m:?}"
    );
    assert!(
        has(
            m,
            &|i| matches!(i, EmbedInstr::CallClo { clos, .. } if clos.len() == 2)
        ),
        "{m:?}"
    );
    for k in 1..comps
        .iter()
        .find(|c| c.0 == "kept_ok")
        .map_or(0, |c| c.1.len())
    {
        assert!(accepts(body("kept_ok", k)), "kept_ok body {k}");
    }
}

/// Track P, function-value results (`docs/plan/core-ir.md` 6): a call
/// whose result no argument is above. The callee gives a reference that is
/// valid when it returns, into a group of the result, so the `Ret` node
/// gets a new reference there.
///
/// - `fresh_vec`: `Vec.new()` for a vector of closures that capture `st`.
///   The result has one group, so the `Ret` node is a `Borrow`.
/// - `pick`: a function value of a parameter returns a function value. The
///   result has a wildcard group (a place of the caller), so a new
///   parameter gets the groups and the `Ret` node copies it.
/// - `run_ok`, `run_bad`: a run of a closure value with a result (an
///   `Invoke` and a `Ret` node). In `run_bad` the push invalidates the
///   result: the mirror passes the embedding check and `accepts` rejects
///   it, as the checker does (W0301).
#[test]
fn a_result_with_no_argument_above_it_is_in_the_fragment() {
    let src = "struct Entity { hp: u64 }
struct World { entities: Vec<Entity> }
struct Stats { count: u64 }
fn twice(g: fn()) {
    g()
    g()
}
fn fresh_vec(st: &Stats) / mut(st) {
    let v = Vec.new()
    v.push(|| { st.count += 1 })
    twice(v[0])
}
fn pick(f: fn() -> fn()) -> Option<fn()> { Some(f()) }
fn run_ok(world: &World) {
    let f = || &world.entities[0]
    print(f().hp)
}
fn run_bad(world: &World) / mut(world.entities) {
    let f = || &world.entities[0]
    let r = f()
    world.entities.push(Entity { hp: 1 })
    print(r.hp)   //~ W0301
}
fn main() {}
";
    let (comps, codes) = mirrors_of(src);
    assert_eq!(codes, vec!["W0301".to_string()]);
    let body = |name: &str| -> (usize, &EmbedBody) {
        let ms = &comps
            .iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1;
        let (n, m) = &ms[0];
        let m = m
            .as_ref()
            .unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(embed_errors(m).is_empty(), "{name}: {:?}", embed_errors(m));
        (*n, m)
    };
    // No node of these mirrors is a `CallRet` or a `Ret`.
    let no_ret = |m: &EmbedBody| {
        m.nodes
            .iter()
            .all(|d| !matches!(d.instr, EmbedInstr::CallRet { .. } | EmbedInstr::Ret { .. }))
    };
    let (_, m) = body("fresh_vec");
    assert!(accepts(m), "{m:?}");
    assert!(no_ret(m), "{m:?}");
    assert!(
        m.nodes
            .iter()
            .any(|d| matches!(d.instr, EmbedInstr::Borrow { .. })),
        "{m:?}"
    );
    let (_, m) = body("pick");
    assert!(accepts(m), "{m:?}");
    assert!(no_ret(m), "{m:?}");
    let t = *m.params.last().expect("a new parameter");
    assert!(m.groups[t].iter().any(|g| g.wild), "{m:?}");
    assert!(
        m.nodes
            .iter()
            .any(|d| matches!(d.instr, EmbedInstr::Copy { src, .. } if src == t)),
        "{m:?}"
    );
    for (name, ok) in [("run_ok", true), ("run_bad", false)] {
        let (_, m) = body(name);
        assert_eq!(accepts(m), ok, "{name}: {m:?}");
        assert!(no_ret(m), "{name}: {m:?}");
        assert!(
            m.nodes
                .iter()
                .any(|d| matches!(d.instr, EmbedInstr::Invoke { .. })),
            "{name}: {m:?}"
        );
    }
}

/// Track P, "no version fits the binding" as built (`docs/plan/core-ir.md`
/// 6, "Chains, elements and copies that the mirror does not follow as
/// built"): more glue encodings with the existing instructions.
///
/// - `deep_ok`, `deep_bad`: `&v[0].kids[0].hp` through a reference goes
///   into two child groups. The mirror puts a new node before the borrow: a
///   `Child` into a new reference, and the borrow is a `Child` of it. In
///   `deep_bad` the clear invalidates `r`: the mirror passes the embedding
///   check and `accepts` rejects it, as the checker does (W0301).
/// - `payload`: the facts give no step to the field of the payload of a
///   variant with one field, so `&m.state.Running.0` is a `Copy` of `m`.
/// - `element`: `copy rs[0]` of a vector of references is a `Copy` of the
///   variable of the vector.
/// - `clause_copy`: a clause copies its parameter `g`, a function value
///   that captures `r`. The facts give `g` no place, so a new parameter
///   with the places of the copy stands for its value.
/// - `two_roots`: `Vec.new()` for a vector of references into two locals
///   that the body starts: a choice of two borrows (no new parameter can
///   point into a local that does not exist at the entry).
#[test]
fn chains_elements_and_untracked_copies_are_in_the_fragment() {
    let src = "enum State { Idle, Running(Vec<u64>) }
struct Machine { state: State, score: u64 }
struct Entity { hp: i32, kids: Vec<Entity> }
struct H { f: fn() }
effect Run { fn run(g: fn()) }
fn noop() {}
fn deep_ok(v: &Vec<Entity>) {
    let r = &v[0].kids[0].hp
    print(r)
}
fn deep_bad(v: &Vec<Entity>) / mut(v..) {
    let r = &v[0].kids[0].hp
    v[0].kids.clear()
    print(r)   //~ W0301
}
fn payload(m: &Machine) / mut(m.score) {
    match m.state {
        Running(v) => {
            m.score += 1
            print(v.len())
        }
        _ => {}
    }
}
fn element(v: &Vec<Entity>) {
    let rs = Vec.new()
    rs.push(&v[0])
    let r = rs[0]
    print(r.hp)
}
fn mk(h: fn()) -> fn() / Run { || run(h) }
fn clause_copy() / async {
    let v = Vec.new()
    v.push(1)
    let h = H { f: noop }
    handle Run { fn run(g) { h.f = g
        resume(()) } } in {
        let r = &v[0]
        let c = mk(|| print(0))
        scope { s => c = mk(|| print(r)) }
        c()
    }
    let x = h.f
    x()
    v.clear()
}
fn ent(n: i32) -> Entity { Entity { hp: n, kids: Vec.new() } }
fn top_only(out: &Vec<&Vec<&Entity>>) / mut(out) { out.clear() }
fn two_roots() {
    let w = Vec.new()
    w.push(ent(2))
    let inner = Vec.new()
    inner.push(&w[0])
    let out = Vec.new()
    out.push(&inner)
    top_only(&out)
    print(inner[0].hp)
}
fn main() / async {}
";
    let (comps, codes) = mirrors_of(src);
    assert_eq!(codes, vec!["W0301".to_string()]);
    let all = |name: &str| -> Vec<&EmbedBody> {
        comps
            .iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .iter()
            .map(|(_, m)| {
                let m = m
                    .as_ref()
                    .unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
                assert!(embed_errors(m).is_empty(), "{name}: {:?}", embed_errors(m));
                m
            })
            .collect()
    };
    let children = |m: &EmbedBody| {
        m.nodes
            .iter()
            .filter(|d| matches!(d.instr, EmbedInstr::Child { .. }))
            .count()
    };
    for (name, ok) in [("deep_ok", true), ("deep_bad", false)] {
        let m = all(name)[0];
        assert_eq!(accepts(m), ok, "{name}: {m:?}");
        assert!(children(m) >= 2, "{name}: {m:?}");
    }
    for name in ["payload", "element"] {
        let m = all(name)[0];
        assert!(accepts(m), "{name}: {m:?}");
        assert!(
            m.nodes
                .iter()
                .any(|d| matches!(d.instr, EmbedInstr::Copy { .. })),
            "{name}: {m:?}"
        );
    }
    // The clause body: the copy of `g` is a `Copy` of a new parameter.
    let ms = &comps
        .iter()
        .find(|c| c.0 == "clause_copy")
        .expect("the component")
        .1;
    assert!(
        ms.iter().filter_map(|(_, m)| m.as_ref().ok()).any(|m| {
            embed_errors(m).is_empty()
                && accepts(m)
                && m.params.iter().any(|&t| {
                    m.nodes
                        .iter()
                        .skip(1)
                        .any(|d| matches!(d.instr, EmbedInstr::Copy { src, .. } if src == t))
                })
        }),
        "{ms:?}"
    );
    let m = all("two_roots")[0];
    assert!(accepts(m), "{m:?}");
    // Two borrows bind one variable, each to one of its groups.
    let dsts: Vec<usize> = m
        .nodes
        .iter()
        .filter_map(|d| match d.instr {
            EmbedInstr::Borrow { dst, .. } | EmbedInstr::BorrowPath { dst, .. } => Some(dst),
            _ => None,
        })
        .collect();
    assert!(
        dsts.iter()
            .any(|&d| m.groups[d].len() > 1 && dsts.iter().filter(|&&e| e == d).count() > 1),
        "{m:?}"
    );
}

/// B2+: a vector of two closures is one closure value (`JoinClo`) with the
/// captured references of each. A run of an element can run either closure.
#[test]
fn a_vector_of_closures_joins_their_captures() {
    let src = "struct Entity { hp: i32 }
struct World { entities: Vec<Entity>, names: Vec<u64> }
fn two_ok(world: &World) / mut(world.names) {
    let first = &world.entities[0]
    let a = [|| print(first.hp), || world.names.clear()]
    let g = a[1]
    g()
    print(first.hp)
}
fn two_bad(world: &World) / mut(world.entities) {
    let first = &world.entities[0]
    let a = [|| print(first.hp), || world.entities.clear()]
    let g = a[1]
    g()
    print(first.hp)   //~ W0301
}
fn main() {}
";
    let (comps, codes) = mirrors_of(src);
    assert_eq!(codes, vec!["W0301".to_string()]);
    for (name, mut ms) in comps {
        let ok = match name.as_str() {
            "two_ok" => true,
            "two_bad" => false,
            _ => continue,
        };
        let mut m = ms
            .swap_remove(0)
            .1
            .unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert_eq!(accepts(&m), ok, "{name}: {m:?}");
        let at = m
            .nodes
            .iter()
            .position(|d| matches!(&d.instr, EmbedInstr::JoinClo { srcs, .. } if srcs.len() == 2))
            .unwrap_or_else(|| panic!("{name}: no join: {m:?}"));
        // A join with one part less does not give the captures of the value.
        if let EmbedInstr::JoinClo { srcs, .. } = &mut m.nodes[at].instr {
            srcs.pop();
        }
        assert!(!embed_errors(&m).is_empty(), "{name}: {m:?}");
    }
}

/// Glue validation (`docs/plan/core-ir.md` 6, "Glue validation as built"):
/// in `clause_site_local_task_ok`, a `handle landing` that no entry reaches
/// goes into the entry body and invalidates variables that the body uses.
/// The least fixpoint of the facts does not look at reachability, so the
/// mirror gets a `Nop` node for it (`Mirrored::landings`), and the mirror
/// refines the facts of the checker.
#[test]
fn a_landing_that_no_entry_reaches_is_in_the_mirror() {
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let path = root.join("tests/programs/196_made_closure_tasks.wf");
    let src = fs::read_to_string(&path).expect("the program is readable");
    let c = check_source(
        "196_made_closure_tasks.wf",
        &src,
        Options::from_markers(&src),
    );
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::full_components(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|k| k.facts.name == "clause_site_local_task_ok")
        .expect("a component of `clause_site_local_task_ok`");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let one = &ms[0];
    let m = one
        .mirror
        .as_ref()
        .expect("the entry body is in the fragment");
    assert!(!one.landings.is_empty(), "no landing in the mirror");
    let graph = weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
    let r = weft_sema::factgen::embed::refinement(&graph, one).expect("the map is in range");
    assert!(refines(&graph, m, &r));
    // Without the landing node, the mirror says less than the facts.
    let mut r = r;
    for &(n, _) in &one.landings {
        r.node_of[n.index()] = None;
    }
    assert!(!refines(&graph, m, &r));
}

/// The glue inputs of the certificates (`weft_verified::glue`) on the
/// corpus: the gen sets of the checker are the rule `invalidated_at` of the
/// spec (`gens_exact`), the cover of the maps holds each node of each
/// island (`ir_cover`), and the facts before and after the prune step have
/// the same W0301 and effects verdicts (`ir_same_verdict`,
/// `eff_same_verdict`). Four mutations lose or add a fact, and the checks
/// find each one.
#[test]
fn the_glue_inputs_pass_their_checks_on_the_corpus() {
    use weft_verified::glue::{eff_same_verdict, gens_exact, ir_cover, ir_same_verdict};
    let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    let mut paths: Vec<_> = fs::read_dir(root.join("tests/programs"))
        .expect("tests/programs exists")
        .filter_map(Result::ok)
        .map(|e| e.path())
        .filter(|p| p.extension().is_some_and(|x| x == "wf"))
        .collect();
    paths.sort();
    // (components, components with a gen fact).
    let (mut comps_seen, mut with_gens) = (0usize, 0usize);
    // (made, caught) for each mutation: a dropped gen fact, an added gen
    // fact, the W0301 errors after the prune step removed, the effects
    // errors after the prune step removed.
    let (mut dropped, mut added) = ((0usize, 0usize), (0usize, 0usize));
    let (mut pruned_ir, mut pruned_eff) = ((0usize, 0usize), (0usize, 0usize));
    // The nodes that the cover of the maps adds to the islands (landings).
    let mut landings = 0usize;
    let mut failures = Vec::new();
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
        let (prog, comps) = weft_sema::factgen::full_components(&c.analysis, built);
        let Ok(comps) = comps else {
            continue;
        };
        for comp in &comps {
            comps_seen += 1;
            let at = format!("{name}: `{}`", comp.facts.name);
            let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
            let w = weft_check::rules::gen_index(&comp.facts).expect("the facts are well formed");
            let graph =
                weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
            if !gens_exact(&w, &graph) {
                failures.push(format!("{at}: gens_exact"));
            }
            if !gen.is_empty() {
                with_gens += 1;
                let mut lost = weft_check::proof::fact_graph(&comp.facts, &gen)
                    .expect("the rows are in range");
                if let Some(d) = lost.nodes.iter_mut().find(|d| !d.gen.is_empty()) {
                    d.gen.pop();
                    dropped.0 += 1;
                    dropped.1 += usize::from(!gens_exact(&w, &lost));
                }
            }
            // A reference that no node invalidates: add a gen fact at node 0.
            let refs: BTreeSet<VarId> = comp.facts.points_into.iter().map(|&(v, _)| v).collect();
            if let Some(v) = refs.iter().find(|v| !gen.iter().any(|(g, _)| g == *v)) {
                let mut more = weft_check::proof::fact_graph(&comp.facts, &gen)
                    .expect("the rows are in range");
                if let Some(d) = more.nodes.first_mut() {
                    d.gen.push(v.index());
                    added.0 += 1;
                    added.1 += usize::from(!gens_exact(&w, &more));
                }
            }
            // The cover of the maps holds each node of each island.
            if let Ok(ms) = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen) {
                let maps: Vec<Refinement> = ms
                    .iter()
                    .map(|one| {
                        weft_sema::factgen::embed::refinement(&graph, one)
                            .expect("the map is in range")
                    })
                    .collect();
                let cover = ir_cover(graph.nodes.len(), &maps);
                let mut islands = vec![false; graph.nodes.len()];
                for p in ms.iter().flat_map(|m| &m.nodes) {
                    islands[p.index()] = true;
                }
                if islands.iter().zip(&cover).any(|(&i, &c)| i && !c) {
                    failures.push(format!("{at}: a node of an island is not in the cover"));
                }
                landings += islands
                    .iter()
                    .zip(&cover)
                    .filter(|&(&i, &c)| !i && c)
                    .count();
            }
            // The prune step keeps the verdicts.
            let mut pruned = comp.facts.clone();
            weft_sema::factgen::prune::prune(&mut pruned);
            let pgen = weft_check::invalidated_at(&pruned).expect("the facts are well formed");
            let after =
                weft_check::proof::fact_graph(&pruned, &pgen).expect("the rows are in range");
            if !ir_same_verdict(&graph, &after) {
                failures.push(format!("{at}: ir_same_verdict"));
            }
            let full =
                weft_check::rules::try_check(&comp.facts).expect("the facts are well formed");
            if !full.violations.error.is_empty() {
                let mut quiet =
                    weft_check::proof::fact_graph(&pruned, &pgen).expect("the rows are in range");
                for d in &mut quiet.nodes {
                    d.uses.clear();
                }
                pruned_ir.0 += 1;
                pruned_ir.1 += usize::from(!ir_same_verdict(&graph, &quiet));
            }
            let fb = weft_check::proof::flow_facts(&comp.facts).expect("the rows are in range");
            let fa = weft_check::proof::flow_facts(&pruned).expect("the rows are in range");
            if !weft_verified::eff_refine::flow_wf(&fb) || !weft_verified::eff_refine::flow_wf(&fa)
            {
                failures.push(format!("{at}: flow_wf"));
                continue;
            }
            if !eff_same_verdict(&fb, &fa) {
                failures.push(format!("{at}: eff_same_verdict"));
            }
            let v = &full.violations;
            if !(v.unconsumed.is_empty()
                && v.overwritten.is_empty()
                && v.abort_unhandled.is_empty()
                && v.use_after_move.is_empty())
            {
                let mut quiet =
                    weft_check::proof::flow_facts(&pruned).expect("the rows are in range");
                // No linear value and no move: no error of the four relations.
                quiet.linear.iter_mut().for_each(|l| *l = false);
                quiet.moved_at.clear();
                pruned_eff.0 += 1;
                pruned_eff.1 += usize::from(!eff_same_verdict(&fb, &quiet));
            }
        }
    }
    eprintln!(
        "glue inputs: {comps_seen} components, {with_gens} with a gen fact, {landings} landings in the cover"
    );
    eprintln!(
        "  mutations (made, caught): dropped gen {dropped:?}, added gen {added:?}, W0301 after the prune {pruned_ir:?}, effects after the prune {pruned_eff:?}"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    for (what, n) in [
        ("dropped gen", dropped),
        ("added gen", added),
        ("W0301 after the prune", pruned_ir),
        ("effects after the prune", pruned_eff),
    ] {
        assert_eq!(n.0, n.1, "a mutation that the check does not see: {what}");
    }
    // The counts at the last measure.
    assert!(
        with_gens >= 1326,
        "only {with_gens} components with a gen fact"
    );
    assert!(dropped.0 >= 1326 && added.0 >= 874, "too few gen mutations");
    assert!(
        pruned_ir.0 >= 464 && pruned_eff.0 >= 191,
        "too few prune mutations"
    );
}

/// The mirror of function `f` of program `src`.
fn mirror_of(src: &str, f: &str) -> EmbedBody {
    mirror_homes_of(src, f).0
}

/// The mirror of function `f` of program `src`, with the home of each
/// variable (`ir_held`).
fn mirror_homes_of(src: &str, f: &str) -> (EmbedBody, Vec<Option<usize>>) {
    let c = check_source("load.wf", src, Options::from_markers(src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|k| k.facts.name == f)
        .expect("a component of the function");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let mut ms =
        weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let one = ms.swap_remove(0);
    (one.mirror.expect("the body is in the fragment"), one.homes)
}

/// Loads (track P): a copy through a reference (`copy (*r)[i]`,
/// `copy (*p).Some.0`) is a `Load` from the reference. In `first` the slot
/// holds a value of the caller: a new parameter is the held reference. In
/// `through` the referent is the local `o`: its variable is the held
/// reference. Each mirror passes the check. In `bad` the change of
/// `w.entities` makes the loaded reference invalid, and the facts of the
/// mirror have a use of an invalid reference.
#[test]
fn a_load_through_a_reference_is_in_the_fragment() {
    let src = "struct Entity { hp: i32 }
struct World { entities: Vec<Entity> }

fn first(rs: &Vec<&Entity>) -> i32 {
    let c = rs[0]
    c.hp
}

fn through(w: &World) {
    let o = Some(&w.entities[0])
    let p = &o
    match p { Some(e) => print(e.hp), None => {} }
}

fn bad(w: &World) / mut(w.entities) {
    let o = Some(&w.entities[0])
    let p = &o
    w.entities.clear()
    match p { Some(e) => print(e.hp), None => {} }   //~ W0301
}
";
    let load = |m: &EmbedBody| {
        m.nodes.iter().find_map(|d| match d.instr {
            EmbedInstr::Load { dst, src, held } => Some((dst, src, held)),
            _ => None,
        })
    };
    let m = mirror_of(src, "first");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    let (_, s, h) = load(&m).expect("a load");
    assert!(m.params.contains(&s) && m.params.contains(&h), "{m:?}");
    assert_ne!(s, h);
    let m = mirror_of(src, "through");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    let (_, s, h) = load(&m).expect("a load");
    assert!(!m.params.contains(&h) && s != h, "{m:?}");
    let m = mirror_of(src, "bad");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(load(&m).is_some());
    assert!(!accepts(&m));
}

/// The homes of the mirror variables come from the verified
/// `ir_held::mirror_homes`: a mirror variable has the home of its
/// variables of the facts (a new parameter that is the held reference of a
/// load gets the root of the source of the load). Pairs that do not
/// agree (two homes, or a home and no home, for one mirror variable) or
/// that name no mirror variable give no homes.
#[test]
fn the_homes_of_the_mirror_variables_come_from_the_facts() {
    let src = "struct E { hp: u64 }
struct World { entities: Vec<E> }
fn first(w: &World) {
    let o = Some(&w.entities[0])
    let p = &o
    match p { Some(e) => print(e.hp), None => {} }
}
";
    let (m, homes) = mirror_homes_of(src, "first");
    // The held references of the loads that are new parameters.
    let fresh: BTreeSet<usize> = m
        .nodes
        .iter()
        .filter_map(|d| match d.instr {
            EmbedInstr::Load { held, .. } if m.params.contains(&held) => Some(held),
            _ => None,
        })
        .collect();
    let pairs: Vec<(usize, Option<usize>)> = homes
        .iter()
        .enumerate()
        .filter(|(v, h)| h.is_some() && !fresh.contains(v))
        .map(|(v, &h)| (v, h))
        .collect();
    assert!(!pairs.is_empty(), "{homes:?}");
    assert_eq!(mirror_homes(&m, &pairs).as_deref(), Some(homes.as_slice()));
    let (v, h) = pairs[0];
    let other = h.map(|x| x + 1);
    let mut two = pairs.clone();
    two.push((v, other));
    assert_eq!(mirror_homes(&m, &two), None, "two homes");
    let mut none = pairs.clone();
    none.push((v, None));
    assert_eq!(mirror_homes(&m, &none), None, "a home and no home");
    let mut out = pairs;
    out.push((m.groups.len(), h));
    assert_eq!(mirror_homes(&m, &out), None, "no such mirror variable");
}

/// Held references (track P, "Held references as built" in
/// `docs/plan/core-ir.md` 6): the verified check `ir_held::held_ok` finds
/// the held reference of each load as the value of the last store into the
/// slot on each path to the load.
///
/// - `first`: the slot holds a value of the caller. The held reference is a
///   new parameter whose home is the root of `rs`, and no node stores into
///   that root before the load.
/// - `through`: the held reference is the version of `o`, and `p = &o`.
/// - `pushed`: `v.push(..)` stores the reference into the slot. The node
///   right after the call binds the version of `v` again (a choice of a
///   copy of its old value and of the argument, `call_stores`), and the
///   check accepts it. With no binding after the call, the check refuses
///   it: the call can store any value there.
/// - `again`: a second store into `o` (`o = Some(..)`) before the load.
///   Each store binds the variable of `o`, the held reference, and the
///   check accepts it.
///
/// With a `Write` through the source right before the load, no mirror
/// passes.
#[test]
fn the_held_reference_of_a_load_is_the_last_store() {
    let src = "struct Entity { hp: i32 }
struct World { entities: Vec<Entity> }

fn first(rs: &Vec<&Entity>) -> i32 {
    let c = rs[0]
    c.hp
}

fn through(w: &World) {
    let o = Some(&w.entities[0])
    let p = &o
    match p { Some(e) => print(e.hp), None => {} }
}

fn pushed(w: &World) {
    let v = Vec.new()
    v.push(Some(&w.entities[0]))
    let p = &v[0]
    match p { Some(e) => print(e.hp), None => {} }
}

fn again(w: &World) {
    let o = Some(&w.entities[0])
    o = Some(&w.entities[1])
    let p = &o
    match p { Some(e) => print(e.hp), None => {} }
}
";
    for f in ["first", "through", "again"] {
        let (m, homes) = mirror_homes_of(src, f);
        assert!(embed_errors(&m).is_empty(), "{f}: {:?}", embed_errors(&m));
        assert!(accepts(&m), "{f}");
        assert!(held_ok(&m, &homes), "{f}: {m:?} {homes:?}");
        let mut bad = mirror_of(src, f);
        assert!(store_before_a_load(&mut bad));
        assert!(!held_ok(&bad, &homes), "{f}: a store before the load");
    }
    let (m, homes) = mirror_homes_of(src, "pushed");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(held_ok(&m, &homes), "{m:?} {homes:?}");
    let mut bad = mirror_of(src, "pushed");
    let after: Vec<usize> = (0..bad.nodes.len())
        .filter(|&n| {
            matches!(bad.nodes[n].instr, EmbedInstr::Copy { .. })
                && bad
                    .nodes
                    .iter()
                    .any(|d| d.succs.contains(&n) && matches!(d.instr, EmbedInstr::Call { .. }))
        })
        .collect();
    assert!(!after.is_empty(), "{bad:?}");
    for n in after {
        bad.nodes[n].instr = EmbedInstr::Nop;
        bad.nodes[n].uses.clear();
    }
    assert!(!held_ok(&bad, &homes), "no binding after the call");
    // In `again`, each store into `o` binds the held reference.
    let (m, _) = mirror_homes_of(src, "again");
    let held = m
        .nodes
        .iter()
        .find_map(|d| match d.instr {
            EmbedInstr::Load { held, .. } => Some(held),
            _ => None,
        })
        .expect("a load");
    let stores = m
        .nodes
        .iter()
        .filter(|d| matches!(d.instr, EmbedInstr::Copy { dst, .. } if dst == held))
        .count();
    assert_eq!(stores, 2, "{m:?}");
}

/// Loops over the elements of a buffer (`docs/plan/core-ir.md` 6, "Loops
/// over the elements of a buffer as built"): `it = Iter(elems q)` is the
/// borrow `&q[]`, and `e = next it` of an element that is not a scalar is
/// a `Copy` of the iterator. In `sum_vec` the borrow through the
/// parameter is a `Child` into the elements of the `Vec`. In `sum` the
/// elements of the slice have no step in the facts, so the borrow is a
/// `Copy` too. `grow` changes the buffer in the loop: the mirror passes the
/// embedding check and `accepts` rejects it, as the checker does (W0301).
///
/// The embedding check validates the new encodings: a `next` node that
/// binds no element, or an iterator that is a copy of the parameter in
/// place of a child of it, fails the check.
#[test]
fn a_loop_over_the_elements_of_a_buffer_is_in_the_fragment() {
    let src = "struct E { hp: u64 }
fn sum(es: &[E]) -> u64 {
    let t = 0
    for e in es[] { t += e.hp }
    t
}
fn sum_vec(v: &Vec<E>) -> u64 {
    let t = 0
    for e in v[] { t += e.hp }
    t
}
fn grow(v: &Vec<E>) / mut(v) {
    for e in v[] {   //~ W0301
        v.push(E { hp: 2 })
        print(e.hp)   //~ W0301
    }
}
fn main() {}
";
    let (comps, codes) = mirrors_of(src);
    // W0301 at the use of `e` and at the next step of the iterator.
    assert_eq!(codes, vec!["W0301".to_string(); 2]);
    let body = |name: &str| -> &EmbedBody {
        let ms = &comps
            .iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1;
        let m = ms[0]
            .1
            .as_ref()
            .unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(embed_errors(m).is_empty(), "{name}: {:?}", embed_errors(m));
        m
    };
    let count = |m: &EmbedBody, p: &dyn Fn(&EmbedInstr) -> bool| {
        m.nodes.iter().filter(|d| p(&d.instr)).count()
    };
    let m = body("sum");
    assert!(accepts(m), "{m:?}");
    assert_eq!(
        count(m, &|i| matches!(i, EmbedInstr::Copy { .. })),
        3,
        "{m:?}"
    );
    let m = body("sum_vec");
    assert!(accepts(m), "{m:?}");
    assert_eq!(
        count(m, &|i| matches!(i, EmbedInstr::Child { .. })),
        1,
        "{m:?}"
    );
    assert_eq!(
        count(m, &|i| matches!(i, EmbedInstr::Copy { .. })),
        2,
        "{m:?}"
    );
    let m = body("grow");
    assert!(!accepts(m), "{m:?}");
    // Mutations of the new encodings in `sum_vec`.
    let ms = &comps
        .iter()
        .find(|c| c.0 == "sum_vec")
        .expect("`sum_vec`")
        .1;
    let again = || -> EmbedBody {
        let (comps, _) = mirrors_of(src);
        let ms = comps
            .into_iter()
            .find(|c| c.0 == "sum_vec")
            .expect("`sum_vec`")
            .1;
        ms.into_iter()
            .next()
            .expect("a body")
            .1
            .expect("in the fragment")
    };
    assert_eq!(ms.len(), 1);
    let m = again();
    let child = m
        .nodes
        .iter()
        .position(|d| matches!(d.instr, EmbedInstr::Child { .. }))
        .expect("the borrow of the elements");
    let next = m
        .nodes
        .iter()
        .position(|d| matches!(d.instr, EmbedInstr::Copy { .. }))
        .expect("the element");
    // The `next` node binds no element.
    let mut m = again();
    m.nodes[next].instr = EmbedInstr::Nop;
    assert!(!embed_errors(&m).is_empty(), "a `next` with no binding");
    // The iterator is a copy of the parameter, not a child of it.
    let mut m = again();
    if let EmbedInstr::Child { dst, src, .. } = m.nodes[child].instr {
        m.nodes[child].instr = EmbedInstr::Copy { dst, src };
    }
    assert!(
        !embed_errors(&m).is_empty(),
        "an iterator with the group of the buffer"
    );
}

/// Track P, the bindings of a kill and the joins of locals (`docs/plan/core-ir.md`
/// 6, "Kills and joins of locals as built"):
///
/// - `inner_local`: a `multi` resume runs the rest of the handled body again
///   on a copy of its frames. The mirror starts the copied local `v` again on
///   the re-entry edge (`Alloc`, a new mutable reference, a call), and the
///   `Copy` node borrows `r` again into the copy.
/// - `pick_some`: the `Ret` node of a `perform` binds its result.
/// - `reassign_whole`: a write of the whole local `w` binds the version of
///   its part `w.x`.
///
/// Each mutation of a new encoding makes the embedding check fail.
#[test]
fn the_re_entry_of_a_multi_resume_and_the_bindings_of_a_kill_are_in_the_fragment() {
    let src = "effect Pick { multi fn pick() -> bool }
effect PickOpt { fn pick_opt() -> Option<&u64> }
struct Entity { hp: i32 }
struct World { entities: Vec<Entity> }
struct Wrap<T> { x: T }
fn take(v: Vec<u64>) -> usize { v.len() }
fn inner_local() {
    handle Pick { fn pick() { resume(true); resume(false) } } in {
        let v = Vec.new()
        v.push(1)
        let r = &v[0]
        if pick() { print(take(v)) } else { print(r + 1) }
    }
}
fn pick_some() -> Option<&u64> / PickOpt { pick_opt() }
fn reassign_whole(a: &World, b: &World) / mut(a.entities) {
    let w = Wrap { x: &b.entities[0] }
    w.x = &a.entities[0]
    w = Wrap { x: &b.entities[0] }
    a.entities.clear()
    print(w.x.hp)
}
fn main() {}
";
    let get = |name: &str| -> (usize, EmbedBody) {
        let (comps, _) = mirrors_of(src);
        let (n, m) = comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body");
        let m = m.unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}: {m:?}");
        (n, m)
    };
    // The re-entry: new nodes (after the nodes of the facts) start the
    // copied local again.
    let (n, m) = get("inner_local");
    let restart = (n..m.nodes.len())
        .find(|&i| matches!(m.nodes[i].instr, EmbedInstr::Alloc { .. }))
        .expect("a start of a copied local");
    let fill = (n..m.nodes.len())
        .find(|&i| matches!(m.nodes[i].instr, EmbedInstr::Call { .. }))
        .expect("the call that gives the copy its value");
    let copy = (0..n)
        .find(|&i| {
            (n..m.nodes.len()).any(|j| m.nodes[j].succs.contains(&i))
                && matches!(
                    m.nodes[i].instr,
                    EmbedInstr::Borrow { .. } | EmbedInstr::BorrowPath { .. }
                )
        })
        .expect("the borrow of the `Copy` node");
    let (_, mut bad) = get("inner_local");
    bad.nodes[restart].instr = EmbedInstr::Nop;
    assert!(
        !embed_errors(&bad).is_empty(),
        "a re-entry with no start of the copied local"
    );
    let (_, mut bad) = get("inner_local");
    bad.nodes[fill].gen.clear();
    assert!(
        !embed_errors(&bad).is_empty(),
        "a start of a copied local that invalidates nothing"
    );
    let (_, mut bad) = get("inner_local");
    bad.nodes[copy].instr = EmbedInstr::Nop;
    assert!(
        !embed_errors(&bad).is_empty(),
        "a `Copy` node that does not bind the moved reference"
    );
    // The result of a `perform`.
    let (n, m) = get("pick_some");
    let ret = (0..n)
        .find(|&i| {
            matches!(
                m.nodes[i].instr,
                EmbedInstr::Borrow { .. } | EmbedInstr::BorrowPath { .. } | EmbedInstr::Copy { .. }
            )
        })
        .expect("the binding of the result");
    let (_, mut bad) = get("pick_some");
    bad.nodes[ret].instr = EmbedInstr::Nop;
    assert!(
        !embed_errors(&bad).is_empty(),
        "a `perform` with no binding of its result"
    );
    // A write of a whole local binds the version of its part: the last
    // binding of the version that `print(w.x.hp)` reads.
    let (_, m) = get("reassign_whole");
    let clear = (0..m.nodes.len())
        .find(|&i| !m.nodes[i].gen.is_empty())
        .expect("the call of `clear`");
    let read = (clear..m.nodes.len())
        .find_map(|i| match &m.nodes[i].instr {
            EmbedInstr::Call { args } if args.len() == 1 && !args[0].1 => Some(args[0].0),
            _ => None,
        })
        .expect("the read of `w.x`");
    let last = (0..clear)
        .rev()
        .find(|&i| matches!(m.nodes[i].instr, EmbedInstr::Copy { dst, .. } if dst == read))
        .expect("the binding of the whole `w`");
    let (_, mut bad) = get("reassign_whole");
    bad.nodes[last].instr = EmbedInstr::Nop;
    assert!(
        !embed_errors(&bad).is_empty(),
        "a write of a whole local with no binding of its part"
    );
}

/// Track P, kills and joins of parts and values: a use of two versions of a
/// part at a join reads a copy of the bound version (`part_joins`), the
/// `Exit` node of a `handle` gives `dest` the value of `_0`, the
/// `PostValue` node binds the value again, and the result of a `resume` is
/// a new result of the clause. Each new instruction is needed: the check
/// finds each change.
#[test]
fn the_joins_of_part_versions_and_the_values_of_a_handle_are_in_the_fragment() {
    let src = "effect Note { fn note(x: u64) }
effect Pick { fn pick() -> &u64 }
struct Entity { hp: i32 }
struct World { entities: Vec<Entity> }
struct Wrap<T> { x: T }
fn mk_v() -> Vec<u64> { let v = Vec.new(); v.push(1); v.push(2); v }
fn first(v: &Vec<u64>) -> &u64 in v[] { &v[0] }
fn branch_stale(a: &World, b: &World, c: bool) / mut(a.entities) {
    let w = Wrap { x: &b.entities[0] }
    if c {
        w.x = &a.entities[0]
        w.x = &b.entities[0]
        a.entities.clear()
    } else {
        w.x = &a.entities[0]
    }
    print(w.x.hp)
}
fn handled_outer() {
    let u = mk_v()
    let r = handle Note { fn note(x) { resume(()) } } in { first(&u) }
    print(r + 1)
}
fn returns_local_result(u: &Vec<u64>) -> &u64 in u.. {
    handle Pick { fn pick() { resume(&u[0]) } } in pick()
}
fn main() {}
";
    let get = |name: &str, k: usize| -> (usize, EmbedBody) {
        let (comps, _) = mirrors_of(src);
        let (n, m) = comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .nth(k)
            .expect("a body");
        let m = m.unwrap_or_else(|e| panic!("`{name}` body {k} is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}: {m:?}");
        (n, m)
    };
    // The join: the new nodes copy the bound version into a new variable,
    // and the read uses it.
    let (n, m) = get("branch_stale", 0);
    let copies: Vec<usize> = (n..m.nodes.len())
        .filter(|&i| matches!(m.nodes[i].instr, EmbedInstr::Copy { .. }))
        .collect();
    assert!(copies.len() >= 2, "a copy on each edge into the join");
    let EmbedInstr::Copy { dst: joined, .. } = m.nodes[copies[0]].instr else {
        unreachable!()
    };
    let srcs: Vec<usize> = copies
        .iter()
        .filter_map(|&i| match m.nodes[i].instr {
            EmbedInstr::Copy { src, .. } => Some(src),
            _ => None,
        })
        .collect();
    assert!(srcs.iter().any(|&x| x != srcs[0]), "two versions");
    let read = (0..n)
        .find(|&i| matches!(&m.nodes[i].instr, EmbedInstr::Call { args } if args.iter().any(|a| a.0 == joined)))
        .expect("the read of the joined value");
    let (_, mut bad) = get("branch_stale", 0);
    bad.nodes[copies[0]].instr = EmbedInstr::Nop;
    assert!(
        !embed_errors(&bad).is_empty(),
        "an edge into the join with no copy"
    );
    let (_, mut bad) = get("branch_stale", 0);
    let other = srcs
        .iter()
        .copied()
        .find(|&x| x != srcs[0])
        .expect("another version");
    bad.nodes[copies[0]].instr = EmbedInstr::Copy {
        dst: joined,
        src: other,
    };
    assert!(
        !embed_errors(&bad).is_empty(),
        "a copy of the version that is not bound"
    );
    let (_, mut bad) = get("branch_stale", 0);
    bad.nodes[read].instr = EmbedInstr::Call {
        args: srcs.iter().map(|&x| (x, false)).collect(),
    };
    assert!(
        !embed_errors(&bad).is_empty(),
        "a read of each version at the join"
    );
    // The value of a `handle`: `Exit` copies `_0` into `dest`, and
    // `PostValue` binds `dest` again.
    let (n, m) = get("handled_outer", 0);
    let post_value = (0..n)
        .rev()
        .find(|&i| {
            matches!(
                m.nodes[i].instr,
                EmbedInstr::Borrow { .. } | EmbedInstr::BorrowPath { .. }
            ) && m.nodes[i].kill.len() == 1
        })
        .expect("the binding of `PostValue`");
    assert!(
        (0..n).any(|i| matches!(m.nodes[i].instr, EmbedInstr::Copy { .. })),
        "the binding of `Exit`"
    );
    let (_, mut bad) = get("handled_outer", 0);
    bad.nodes[post_value].instr = EmbedInstr::Nop;
    assert!(
        !embed_errors(&bad).is_empty(),
        "a `PostValue` node with no binding"
    );
    // The result of a `resume` in a clause.
    let (n, m) = get("returns_local_result", 1);
    let ret = (0..n)
        .find(|&i| {
            matches!(
                m.nodes[i].instr,
                EmbedInstr::Borrow { .. }
                    | EmbedInstr::BorrowPath { .. }
                    | EmbedInstr::Ret { .. }
                    | EmbedInstr::Copy { .. }
            ) && m.nodes[i].uses.is_empty()
        })
        .expect("the binding of the result of `resume`");
    let (_, mut bad) = get("returns_local_result", 1);
    bad.nodes[ret].instr = EmbedInstr::Nop;
    assert!(
        !embed_errors(&bad).is_empty(),
        "a `resume` with no binding of its result"
    );
}

/// A closure value that captures a reference with more places (B1m): the
/// mirror changes each place of the capture. The body is in when the
/// mirror holds with that change (`mk_late`). It is out with the reason of
/// the change when the larger change makes the mirror fail, also with a new
/// make of the closure value before the run (`late_ref`: the closure runs
/// after a change of the place to which the capture points).
#[test]
fn a_capture_with_more_places_is_in_when_the_mirror_holds() {
    let src = "struct Entity { hp: i32 }
struct World { entities: Vec<Entity> }
fn mk_late(a: &World, b: &World) -> fn() {
    let r = &a.entities[0]
    let f = || print(r.hp)
    r = &b.entities[0]
    f
}
fn late_ref(world: &World, d: &Entity) / mut(world.entities) {
    let r = d
    let f = || print(r.hp)
    r = &world.entities[0]
    world.entities.clear()
    f()
}
fn main() {}
";
    let body = |name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    // The guard: the larger change of the capture makes the mirror fail.
    assert_eq!(
        body("late_ref").err(),
        Some("a closure value that captures a reference with more places")
    );
    let get = || body("mk_late").unwrap_or_else(|e| panic!("`mk_late` is out: {e}"));
    let m = get();
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m), "{m:?}");
    let (mk, cap) = (0..m.nodes.len())
        .find_map(|i| match &m.nodes[i].instr {
            EmbedInstr::MkClosure { caps, .. } => caps
                .iter()
                .find(|c| m.groups[c.0].len() > 1)
                .map(|c| (i, c.0)),
            _ => None,
        })
        .expect("a capture with more places");
    // Mutations: no maker, and the capture with one place only.
    let mut bad = get();
    bad.nodes[mk].instr = EmbedInstr::Nop;
    assert!(!embed_errors(&bad).is_empty(), "a run of no closure value");
    let mut bad = get();
    bad.groups[cap].truncate(1);
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "a capture with one of its places only"
    );
}

/// A call through the receiver temporary of the result of a callback: the
/// result has more places, and the call changes only one of them. The
/// result has `writes_via` at the call, so the call changes through it too:
/// the result is an argument (rule 4 keeps it), and the second call can use
/// it.
#[test]
fn a_change_through_the_source_of_a_receiver_keeps_the_source() {
    let src = "fn twice(m: fn() -> &Vec<&u64>, a: &u64) { let q = m(); q.push(a); q.push(a) }
fn once(m: fn() -> &Vec<u64>) { let q = m(); q.push(1); q.push(2) }
fn main() {}
";
    let body = |name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    for name in ["twice", "once"] {
        let get = || body(name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        let m = get();
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}: {m:?}");
        // Each call has a mutable argument that a later call uses again.
        let calls: Vec<usize> = (0..m.nodes.len())
            .filter(|&i| match &m.nodes[i].instr {
                EmbedInstr::Call { args } => args.iter().filter(|a| a.1).count() == 1,
                _ => false,
            })
            .collect();
        assert!(
            calls.len() >= 2,
            "{name}: two calls with one mutable argument"
        );
        // Mutation: the first call changes through its temporary only. Then
        // the change kills the result, and the second call cannot read it.
        let mut bad = get();
        if let EmbedInstr::Call { args } = &mut bad.nodes[calls[0]].instr {
            for a in args.iter_mut() {
                a.1 = !a.1;
            }
        }
        assert!(
            !embed_errors(&bad).is_empty() || !accepts(&bad),
            "{name}: a change through the temporary only"
        );
    }
}

/// Two joins of part versions can have the same edge into their regions.
/// The copies of the two joins then make a chain on that edge, and each
/// copy is on a path to its read.
#[test]
fn two_joins_of_part_versions_on_one_edge_chain_their_copies() {
    let src = "struct Entity { hp: i32 }
struct World { entities: Vec<Entity> }
struct Wrap<T> { x: T }
fn two_joins(a: &World, b: &World, c: bool) / mut(a.entities) {
    let w = Wrap { x: &b.entities[0] }
    let z = Wrap { x: &b.entities[0] }
    if c {
        w.x = &a.entities[0]
        z.x = &a.entities[0]
        w.x = &b.entities[0]
        z.x = &b.entities[0]
        a.entities.clear()
    } else {
        w.x = &a.entities[0]
        z.x = &a.entities[0]
    }
    print(w.x.hp)
    print(z.x.hp)
}
fn main() {}
";
    let get = || -> (usize, EmbedBody) {
        let (comps, _) = mirrors_of(src);
        let (n, m) = comps
            .into_iter()
            .find(|c| c.0 == "two_joins")
            .expect("the component")
            .1
            .into_iter()
            .next()
            .expect("a body");
        let m = m.unwrap_or_else(|e| panic!("the body is out: {e}"));
        assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
        assert!(accepts(&m), "{m:?}");
        (n, m)
    };
    let (n, m) = get();
    let copies: Vec<usize> = (n..m.nodes.len())
        .filter(|&i| matches!(m.nodes[i].instr, EmbedInstr::Copy { .. }))
        .collect();
    let dsts: std::collections::BTreeSet<usize> = copies
        .iter()
        .filter_map(|&i| match m.nodes[i].instr {
            EmbedInstr::Copy { dst, .. } => Some(dst),
            _ => None,
        })
        .collect();
    assert_eq!(dsts.len(), 2, "two joins");
    // A copy of one join goes to a copy of the other join: the chain on
    // the shared edge.
    let chained = copies.iter().any(|&i| {
        m.nodes[i].succs.iter().any(|&s| {
            copies.contains(&s) && {
                let (EmbedInstr::Copy { dst: a, .. }, EmbedInstr::Copy { dst: b, .. }) =
                    (&m.nodes[i].instr, &m.nodes[s].instr)
                else {
                    unreachable!()
                };
                a != b
            }
        })
    });
    assert!(chained, "the copies of the two joins on one edge");
    // Each copy is reachable from the entry.
    let mut seen = vec![false; m.nodes.len()];
    let mut work = vec![0];
    while let Some(i) = work.pop() {
        if std::mem::replace(&mut seen[i], true) {
            continue;
        }
        work.extend(m.nodes[i].succs.iter().copied());
    }
    assert!(
        copies.iter().all(|&i| seen[i]),
        "a copy that no path reaches"
    );
    // A copy of the chain set to `Nop` leaves a read with no value.
    for &i in &copies {
        let (_, mut bad) = get();
        bad.nodes[i].instr = EmbedInstr::Nop;
        assert!(!embed_errors(&bad).is_empty(), "copy {i} set to Nop");
    }
}

/// A change of a part above a reference into another part: a split side
/// and an inline field. The groups of the facts give a side of a split the
/// wildcard group above its collection, and an inline field the group of
/// its parent. Then a change through one side kills the other side
/// (`03_modes` `heal_all`), and `world.events.push` kills `e` in
/// `world.entities[]` (`01_places` `tick`). With fine labels, a side is the
/// group of the elements, and an inline field is a group below its parent:
/// the mirrors hold. Two places at or below one unknown place (`WILD`,
/// `197_fn_values_across_ops` `clear_picked`) are one wildcard group: the
/// change through one kills the other in the mirror, which then holds
/// with that larger change (`coarse_gens`).
#[test]
fn split_sides_and_inline_fields_have_groups_of_their_own() {
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let body = |src: &str, name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let places = read("01_places.wf");
    let modes = read("03_modes.wf");
    let picked = read("197_fn_values_across_ops.wf");
    let get = |src: &str, name: &str| {
        let m = body(src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}: {m:?}");
        m
    };
    let fails = |m: &EmbedBody| !embed_errors(m).is_empty() || !accepts(m);
    // Two places below one unknown place: the mirror states the change
    // through `r.items` with the larger change, which kills `r`. No node
    // reads `r` after it, so the mirror holds (`coarse_gens`).
    get(&picked, "clear_picked");
    // `tick`: the mutable argument of `world.events.push` has a group of
    // its own below the root. With the group of the root, it kills `e`.
    let m = get(&places, "tick");
    let field = (0..m.nodes.len())
        .find_map(|i| match &m.nodes[i].instr {
            EmbedInstr::Call { args } => args
                .iter()
                .find(|a| a.1 && m.groups[a.0].iter().all(|g| !g.wild && g.path.len() == 1))
                .map(|a| a.0),
            _ => None,
        })
        .expect("a change through a reference to an inline field");
    let mut bad = get(&places, "tick");
    for g in &mut bad.groups[field] {
        g.path.clear();
    }
    assert!(fails(&bad), "an inline field in the group of its parent");
    // `heal_all`: the two sides of the split have the group of the
    // elements. As wildcard groups at the root, a change through one side
    // kills the other.
    let m = get(&modes, "heal_all");
    let sides: Vec<usize> = (0..m.groups.len())
        .filter(|&v| {
            m.clos[v].is_none()
                && m.groups[v].len() == 1
                && !m.groups[v][0].wild
                && !m.groups[v][0].path.is_empty()
        })
        .collect();
    assert!(sides.len() >= 2, "the two sides: {:?}", m.groups);
    let mut bad = get(&modes, "heal_all");
    for &v in &sides {
        for g in &mut bad.groups[v] {
            g.path.clear();
            g.wild = true;
        }
    }
    assert!(
        fails(&bad),
        "sides of a split as wildcard groups at the root"
    );
}

/// A clause that a `multi` resume runs again (stage R0k-c2): the facts have
/// an edge from `Post` of the `handle` (in the entry body) to a `Copy` node,
/// then to the `Ret` of the clause node. The `Copy` node is in no body. It is
/// an inert node of the refinement of the clause body, and `refines` holds.
/// Mutation: with the `Copy` node not inert, `refines` fails.
#[test]
fn a_reentry_into_a_clause_comes_from_an_inert_node() {
    let src = "effect Pick { multi fn pick() -> u64 }
effect Run { multi fn run(g: fn()) }
fn value_multi_ok(v: &Vec<u64>) / Pick, mut(v) {
    let r = &v[0]
    handle Run { fn run(g) { g()
        print(r)
        resume(()) } } in { run(|| print(pick())) }
    print(v.len())
}
fn main() {}
";
    let c = check_source("t.wf", src, Options::from_markers(src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|k| k.facts.name == "value_multi_ok")
        .expect("the component");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let graph = weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let mut cover = vec![false; graph.nodes.len()];
    for p in ms.iter().flat_map(|m| &m.nodes) {
        cover[p.index()] = true;
    }
    let mut entered = 0;
    for (k, one) in ms.iter().enumerate() {
        let m = one
            .mirror
            .as_ref()
            .unwrap_or_else(|e| panic!("body {k} is out: {e}"));
        assert!(embed_errors(m).is_empty(), "{:?}", embed_errors(m));
        assert!(accepts(m), "body {k}");
        let r = weft_sema::factgen::embed::refinement(&graph, one).expect("the map");
        assert!(refines(&graph, m, &r), "body {k}");
        // The nodes in no body with an edge into this body.
        let into: Vec<usize> = (0..graph.nodes.len())
            .filter(|&a| !cover[a] && r.node_of[a].is_none())
            .filter(|&a| {
                graph.nodes[a]
                    .succs
                    .iter()
                    .any(|&b| r.node_of.get(b).is_some_and(Option::is_some))
            })
            .collect();
        for a in into {
            entered += 1;
            assert!(r.inert[a], "body {k}: node {a}");
            let mut bad = weft_sema::factgen::embed::refinement(&graph, one).expect("the map");
            bad.inert[a] = false;
            assert!(!refines(&graph, m, &bad), "body {k}: node {a} not inert");
        }
    }
    assert!(entered > 0, "no re-entry from a node in no body");
    assert!(
        ir_rest(&graph, &cover),
        "the nodes in no body have no error"
    );
}

/// One-place wildcard places (`docs/plan/core-ir.md` 6, "One-place
/// wildcard places as wildcard groups"): the result of one call is a
/// one-place wildcard place. Its group path does not exist, so the mirror
/// takes the step as a wildcard step: a wildcard group at its base. That
/// mirror has more invalidations than the checker, so the glue uses it only
/// if the check of the embedding and `accepts` hold for it.
#[test]
fn one_place_wildcards_are_wildcard_groups_when_the_mirror_holds() {
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let body = |src: &str, name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let wild = read("102_wild_instances.wf");
    let lend = read("103_wild_lend.wf");
    let places = read("35_wild_places.wf");
    let flow = read("76_ref_flow.wf");
    let fails = |m: &EmbedBody| !embed_errors(m).is_empty() || !accepts(m);
    for (src, name) in [
        (&wild, "hit"),
        (&wild, "split_fields"),
        (&lend, "lend_wild_base"),
        (&places, "other_field"),
        (&flow, "use_find_ok"),
    ] {
        let m = body(src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(!fails(&m), "{name}: {:?}", embed_errors(&m));
        let wilds: Vec<usize> = (0..m.groups.len())
            .filter(|&v| m.clos[v].is_none() && m.groups[v].iter().any(|g| g.wild))
            .collect();
        assert!(
            !wilds.is_empty(),
            "{name}: no wildcard group: {:?}",
            m.groups
        );
        // Mutation: the one-place wildcard place as a child group of its
        // base (a new label, no wildcard). The call gives a reference
        // anywhere below its argument, so the binding does not cover it.
        let mut bad = body(src, name).expect("in");
        for &v in &wilds {
            for g in &mut bad.groups[v] {
                g.path.push(u32::MAX - 1);
                g.wild = false;
            }
        }
        assert!(fails(&bad), "{name}: a child group, not a wildcard group");
    }
    // The guard: the checker rejects `kids` (W0301), so its mirror with
    // wildcard groups fails `accepts` and the body stays out.
    assert_eq!(
        body(&wild, "kids").err(),
        Some("a place that is not a group path")
    );
}

/// A change through a place below one unknown place (`docs/plan/core-ir.md`
/// 6, "Changes below one wildcard group"). In `count`, `b` and `b.items`
/// are places in one one-place wildcard place: the checker compares them by
/// their steps (`same_one`), and the change through `b.items` leaves `b`
/// valid. In the mirror the two references have one wildcard group, so the
/// change kills `b` (a kill by overlap): B1 states the change with more
/// invalidations than the checker. The mirror then gets these
/// invalidations in its `gen` facts (`coarse_gens`), and `ir_refine`
/// lets the mirror have more. No node reads `b` after the change, so the
/// mirror holds. `read_after` reads `b` after the change. The change has
/// `writes_via` of `b`, so `b` is a mutable argument of the call too, and
/// rule 4 of B1m keeps it (track P, "The places of a callback result"):
/// the body is in. The guard: with the change through the temporary only,
/// the mirror kills `b`, and the read of `b` fails.
#[test]
fn a_change_below_one_wildcard_group_is_in_when_the_mirror_holds() {
    let src = "struct Inbox { items: Vec<u32>, n: u64 }
fn count(choose: fn(&Vec<Inbox>) -> &Inbox, boxes: &Vec<Inbox>) / mut(boxes..) {
    let b = choose(boxes)
    b.items.push(1)
    print(boxes.len())
}
fn read_after(choose: fn(&Vec<Inbox>) -> &Inbox, boxes: &Vec<Inbox>) / mut(boxes..) {
    let b = choose(boxes)
    b.items.push(1)
    print(b.n)
}
";
    let (comps, codes) = mirrors_of(src);
    assert!(codes.is_empty(), "the checker accepts both: {codes:?}");
    let body = |name: &str| {
        comps
            .iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .first()
            .expect("a body")
            .1
            .as_ref()
    };
    let m = body("count").unwrap_or_else(|e| panic!("`count` is out: {e}"));
    assert!(embed_errors(m).is_empty(), "{:?}", embed_errors(m));
    assert!(accepts(m));
    // The change through `b.items`: a call with a mutable argument that
    // has a wildcard group, and a `gen` fact of another reference with a
    // wildcard group at the same base (`b`).
    let (at, arg) = (0..m.nodes.len())
        .find_map(|n| match &m.nodes[n].instr {
            EmbedInstr::Call { args } => args
                .iter()
                .find(|a| a.1 && m.groups[a.0].iter().any(|g| g.wild))
                .map(|a| (n, a.0)),
            _ => None,
        })
        .expect("a change through a reference with a wildcard group");
    let extra: Vec<usize> = m.nodes[at]
        .gen
        .iter()
        .copied()
        .filter(|&v| v != arg && m.clos[v].is_none() && m.groups[v].iter().any(|g| g.wild))
        .collect();
    assert!(!extra.is_empty(), "the kill of `b`: {:?}", m.nodes[at]);
    // Mutation: without the larger change, the mirror does not state what
    // B1 invalidates (`EmbedError::Gen`).
    let (comps2, _) = mirrors_of(src);
    let mut bad = comps2
        .into_iter()
        .find(|c| c.0 == "count")
        .and_then(|c| c.1.into_iter().next())
        .and_then(|b| b.1.ok())
        .expect("in");
    bad.nodes[at].gen.retain(|v| !extra.contains(v));
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Gen { node, .. } if *node == at)),
        "{:?}",
        embed_errors(&bad)
    );
    // A read of `b` after the change: `b` is an argument of the change.
    let r = body("read_after").unwrap_or_else(|e| panic!("`read_after` is out: {e}"));
    assert!(embed_errors(r).is_empty(), "{:?}", embed_errors(r));
    assert!(accepts(r));
    let at = (0..r.nodes.len())
        .find(|&n| match &r.nodes[n].instr {
            EmbedInstr::Call { args } => {
                args.iter().filter(|a| a.1).count() == 1 && args.iter().any(|a| !a.1)
            }
            _ => false,
        })
        .expect("a change through the source of the temporary");
    // The guard: the change through the temporary only.
    let (comps3, _) = mirrors_of(src);
    let mut bad = comps3
        .into_iter()
        .find(|c| c.0 == "read_after")
        .and_then(|c| c.1.into_iter().next())
        .and_then(|b| b.1.ok())
        .expect("in");
    if let EmbedInstr::Call { args } = &mut bad.nodes[at].instr {
        for a in args.iter_mut() {
            a.1 = !a.1;
        }
    }
    assert!(!embed_errors(&bad).is_empty() || !accepts(&bad));
}

/// A call that a `multi` resume runs again (`docs/plan/core-ir.md` 6, "The
/// `Ret` node of a call that a `multi` resume runs again"): the call of a
/// function value can be a `multi` operation, so a re-entry edge from a
/// `Copy` node goes into the `Ret` node of the call too. B1 needs the call
/// as the only node before its `Ret` node. The mirror runs the call again
/// in a new `CallRet` node before the `Ret` node, and the `Main` node is a
/// `Call` with the same arguments.
///
/// Mutations: the `Ret` node of the first call with the re-entry edge, and
/// the new node with no use of its arguments, each make the check fail.
#[test]
fn a_call_that_a_multi_resume_runs_again_returns_again() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/102_wild_instances.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let body = || {
        let (comps, _) = mirrors_of(&src);
        comps
            .into_iter()
            .find(|c| c.0 == "bump")
            .expect("`bump`")
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
            .unwrap_or_else(|e| panic!("`bump` is out: {e}"))
    };
    let fails = |m: &EmbedBody| !embed_errors(m).is_empty() || !accepts(m);
    let m = body();
    assert!(!fails(&m), "{:?}", embed_errors(&m));
    // The `Ret` node, the new `CallRet` node and the `Main` node.
    let (ret, again) = (0..m.nodes.len())
        .find_map(|n| match m.nodes[n].instr {
            EmbedInstr::Ret { call, .. } => Some((n, call)),
            _ => None,
        })
        .expect("a `Ret` node");
    assert!(matches!(m.nodes[again].instr, EmbedInstr::CallRet { .. }));
    let into = |m: &EmbedBody, n: usize| {
        (0..m.nodes.len())
            .filter(|&k| m.nodes[k].succs.contains(&n))
            .collect::<Vec<_>>()
    };
    let callers = into(&m, again);
    assert!(callers.len() >= 2, "the call and a re-entry: {callers:?}");
    let main = callers
        .iter()
        .copied()
        .find(|&k| matches!(m.nodes[k].instr, EmbedInstr::Call { .. }))
        .expect("the `Main` node is a `Call`");
    // Mutation: the `Ret` node of the first call, with the re-entry edge.
    let mut bad = body();
    let args = match &bad.nodes[main].instr {
        EmbedInstr::Call { args } => args.clone(),
        _ => unreachable!(),
    };
    let EmbedInstr::CallRet { arg, up, path, .. } = &bad.nodes[again].instr else {
        unreachable!()
    };
    bad.nodes[main].instr = EmbedInstr::CallRet {
        args,
        arg: *arg,
        up: *up,
        path: path.clone(),
    };
    bad.nodes[again].instr = EmbedInstr::Nop;
    bad.nodes[again].uses.clear();
    bad.nodes[again].gen.clear();
    bad.nodes[again].succs.clear();
    for &k in &callers {
        for s in &mut bad.nodes[k].succs {
            if *s == again {
                *s = ret;
            }
        }
    }
    if let EmbedInstr::Ret { call, .. } = &mut bad.nodes[ret].instr {
        *call = main;
    }
    assert!(
        embed_errors(&bad).contains(&EmbedError::Ret { node: ret }),
        "{:?}",
        embed_errors(&bad)
    );
    // Mutation: the new node does not use its arguments.
    let mut bad = body();
    bad.nodes[again].uses.clear();
    assert!(fails(&bad), "a new call with no use");
}

/// The mirrors of the function `name` of `199_rc_across_row`, with the
/// graph of the facts, the map of each body and the rows of the facts.
fn rc_row_body(
    name: &str,
) -> (
    EmbedBody,
    EmbedRc,
    Refinement,
    weft_verified::copies::FactRows,
) {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/199_rc_across_row.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|k| k.facts.name == name)
        .expect("the component");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let graph = weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let one = ms.into_iter().next().expect("a body");
    let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
    let m = one
        .mirror
        .unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
    assert!(
        refines(&graph, &m, &r),
        "`{name}`: the mirror refines the facts"
    );
    (m, one.rc, r, comp.facts.rows())
}

/// Track P, B1rc: `own_handle` of `199_rc_across_row` borrows through the
/// handle `b` (`b.v.push(4)`) and then moves `b` into the call `own(b)`.
/// The glue gives that call a new mutable reference to `b` itself (a
/// `Borrow` of `b` with the root group of `b`), so B1rc can take the
/// object away there (`fp_handle`), and `ir_rc::rc_moves_ok` accepts the
/// move. Mutation: with the group of a handle place in place of the root
/// group, `rc_moves_ok` rejects the move.
#[test]
fn a_move_of_a_borrowed_handle_is_a_call_with_the_handle_itself() {
    use weft_verified::ir_rc::rc_moves_ok;
    let (m, rc, r, rows) = rc_row_body("own_handle");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(rc_ok(&m, &rc));
    assert!(rc_moves_ok(&m, &rows, &r, &rc));
    // The call with the reference to the handle, and the borrow before it.
    let (call, t, h) = (0..m.nodes.len())
        .find_map(|n| match &m.nodes[n].instr {
            EmbedInstr::Call { args } => args.iter().find_map(|&(t, is_mut)| {
                let g = m.groups.get(t)?;
                let cell = g.len() == 1
                    && g[0].path.is_empty()
                    && !g[0].wild
                    && rc.handle.get(g[0].root).is_some_and(Option::is_some);
                (is_mut && cell).then_some((n, t, g[0].root))
            }),
            _ => None,
        })
        .expect("a call with a reference to a handle");
    assert!(
        (0..m.nodes.len()).any(|k| m.nodes[k].succs.contains(&call)
            && matches!(m.nodes[k].instr, EmbedInstr::Borrow { dst, x } if dst == t && x == h)),
        "a `Borrow` of the handle before the call"
    );
    let (mut bad, _, _, _) = rc_row_body("own_handle");
    bad.groups[t][0].path = vec![0];
    assert!(!rc_moves_ok(&bad, &rows, &r, &rc));
}

/// Track P: `read_between` of `199_rc_across_row` calls `hold`, whose frame
/// holds a reference into the object across the `multi` row. The glue binds
/// that reference at the return of the call (`frame_binds`): the node after
/// the call, which the re-entry of the row enters too, borrows into the
/// groups of the reference, and the later reads use it. Mutation: with no borrow there, the mirror reads a
/// variable that no node binds, and the embedding check fails.
#[test]
fn a_reference_that_a_callee_frame_holds_is_bound_at_the_ret_node() {
    let (m, rc, _, _) = rc_row_body("read_between");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(rc_ok(&m, &rc));
    let bound = (0..m.nodes.len())
        .find(|&n| {
            matches!(
                m.nodes[n].instr,
                EmbedInstr::Borrow { .. } | EmbedInstr::BorrowPath { .. }
            ) && (0..m.nodes.len()).any(|k| {
                m.nodes[k].succs.contains(&n) && matches!(m.nodes[k].instr, EmbedInstr::Call { .. })
            }) && (0..m.nodes.len())
                .filter(|&k| m.nodes[k].succs.contains(&n))
                .count()
                >= 2
        })
        .expect("a borrow after the call, which the re-entry enters too");
    let (mut bad, _, _, _) = rc_row_body("read_between");
    bad.nodes[bound].instr = EmbedInstr::Nop;
    assert!(!embed_errors(&bad).is_empty() || !accepts(&bad));
}

/// Values that hold no reference of the body (`docs/plan/core-ir.md` 6,
/// "Aggregates and constants with no reference of the body"). An
/// aggregate whose operands are constants or locals whose variables have
/// no place (`None`, `Job { f: .. }` of an untracked value) and a constant
/// (a function item) bind a new parameter with the groups of the
/// destination (`fresh_binding`). An operand that is a part of a local
/// (`v[0]`) is a copy of the variable of the part. In `find` the `None`
/// result is a copy of a new parameter. Mutation: without that copy, the
/// result can be unbound at its use, and the check fails. The guard: an
/// aggregate with two operands that hold references (`tuple_scalar` of
/// program 107) stays out.
#[test]
fn values_with_no_reference_of_the_body_bind_a_new_parameter() {
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let body = |src: &str, name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let wild = read("102_wild_instances.wf");
    for (src, name) in [
        (&wild, "find"),
        (&read("230_fn_values_in_results.wf"), "ap2"),
        (&read("143_arg_roots.wf"), "hof_runs_stored"),
        (&read("177_o3_5_field_closure_tasks.wf"), "ok_vec_field"),
    ] {
        let m = body(src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
    }
    // `find`: the `None` result is a copy of a new parameter that only
    // that node uses.
    let m = body(&wild, "find").expect("in");
    let at = (0..m.nodes.len())
        .find(|&n| match m.nodes[n].instr {
            EmbedInstr::Copy { dst, src } => {
                m.params.contains(&src)
                    && !m.params.contains(&dst)
                    && (0..m.nodes.len()).all(|k| k == n || !m.nodes[k].uses.contains(&src))
            }
            _ => false,
        })
        .expect("a copy of a new parameter");
    let mut bad = body(&wild, "find").expect("in");
    bad.nodes[at].instr = EmbedInstr::Nop;
    assert!(
        !embed_errors(&bad).is_empty(),
        "the `None` result with no binding"
    );
    // Two operands that hold references: a choice of copies, only in the
    // retry of `Retry::joins` (`an_aggregate_of_more_references_is_a_choice_of_copies`).
    assert!(body(&read("107_held_refs.wf"), "tuple_scalar").is_ok());
}

/// A call result with a wildcard group, or more groups, whose root a node
/// of the body starts (`docs/plan/core-ir.md` 6, "Results into a local
/// that the body starts"). No new parameter can point into such a local,
/// so the result is a choice of a borrow of each group at the `Ret` node,
/// and below a wildcard group a loop that goes down one child group at a
/// time (`descend`). The callee gives a reference that is valid when it
/// returns. `173_maker_results` `reads_only` and
/// `reference_after_the_run`, and `165_store_through_held_ref` `main`, are
/// in. Mutation: the exit of the loop set to `Nop` leaves the result
/// unbound, and the check fails.
#[test]
fn a_result_into_a_started_local_is_a_borrow_at_each_depth() {
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let body = |src: &str, name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let makers = read("173_maker_results.wf");
    let held = read("165_store_through_held_ref.wf");
    for (src, name) in [
        (&makers, "reads_only"),
        (&makers, "reference_after_the_run"),
        (&held, "main"),
    ] {
        let m = body(src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        // The loop head: a `Nop` whose first successor is the exit (a copy)
        // and whose other successors go one child group down.
        let head = (0..m.nodes.len())
            .find(|&n| {
                matches!(m.nodes[n].instr, EmbedInstr::Nop)
                    && m.nodes[n].succs.len() > 1
                    && m.nodes[n].succs[1..]
                        .iter()
                        .all(|&s| matches!(m.nodes[s].instr, EmbedInstr::Child { .. }))
            })
            .unwrap_or_else(|| panic!("{name}: no loop below a wildcard group"));
        let exit = m.nodes[head].succs[0];
        assert!(matches!(m.nodes[exit].instr, EmbedInstr::Copy { .. }));
        let mut bad = body(src, name).expect("in");
        bad.nodes[exit].instr = EmbedInstr::Nop;
        bad.nodes[exit].kill.clear();
        assert!(
            !embed_errors(&bad).is_empty() || !accepts(&bad),
            "{name}: the loop with no exit binding"
        );
    }
}

/// Loads of a slot that no used variable holds, at a node that uses other
/// references (`docs/plan/core-ir.md` 6, "Loads of a caller slot at a node
/// with other references"). A `match` through a reference parameter loads
/// the payload (`e = (*o).Some.0`). The node also uses the reference to
/// the tested variant or other parameters, but none of them holds the
/// slot as a copy. A new parameter with the groups of the destination is
/// the held reference (`More::Load`), as at a node with no other
/// reference. The guard: the body is in only if `embed_errors` and
/// `accepts` hold. Mutation: the load set to `Nop` leaves the payload
/// unbound at its use, and the check fails.
#[test]
fn a_load_of_a_caller_slot_at_a_node_with_other_references_is_in() {
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let body = |src: &str, name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    for (file, name) in [
        ("179_r3rt2_match_through_ref.wf", "clear_then"),
        ("180_r3rt3_held_refs_at_call.wf", "read_field"),
        ("186_recursive_list_loop.wf", "first"),
        ("87_stored_refs.wf", "grow_opt"),
    ] {
        let src = read(file);
        let m = body(&src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        // The load whose held reference is a new parameter.
        let at = (0..m.nodes.len())
            .find(|&n| {
                matches!(m.nodes[n].instr, EmbedInstr::Load { held, .. } if m.params.contains(&held))
            })
            .unwrap_or_else(|| panic!("{name}: no load of a new parameter"));
        let mut bad = body(&src, name).expect("in");
        bad.nodes[at].instr = EmbedInstr::Nop;
        assert!(
            !embed_errors(&bad).is_empty() || !accepts(&bad),
            "{name}: the payload with no binding"
        );
    }
}

/// A store through a dereference that a later node reads
/// (`docs/plan/core-ir.md` 6, "Stores through a dereference that a later
/// node reads"). In `new_box_set` of program 154, `w.x.cur = &w.x.buf[3]`
/// stores into the `Box` of `w.x`, and `print(w.x.cur + 0)` reads the
/// stored reference. The store binds no variable of a part, so its node
/// was a `Call` of the stored reference, and the variable of `w.x.cur`
/// was unbound at the read. Now the store is a copy of the stored
/// reference into that variable, and the result of `Box.new` that the
/// store replaces before a read is an end. Mutation: the copy set back to
/// a `Call` leaves the variable unbound at its read, and the check fails.
#[test]
fn a_store_through_a_dereference_binds_the_variable_that_a_later_node_reads() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/154_unset_nested.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let body = || {
        let (comps, _) = mirrors_of(&src);
        comps
            .into_iter()
            .find(|c| c.0 == "new_box_set")
            .expect("a component `new_box_set`")
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let m = body().unwrap_or_else(|e| panic!("`new_box_set` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    // The last copy before the read: the store of `w.x.cur`.
    let at = (0..m.nodes.len())
        .rev()
        .find(|&n| matches!(m.nodes[n].instr, EmbedInstr::Copy { .. }))
        .expect("the copy of the store");
    let EmbedInstr::Copy { src: stored, .. } = m.nodes[at].instr else {
        unreachable!()
    };
    let mut bad = body().expect("in");
    bad.nodes[at].instr = EmbedInstr::Call {
        args: vec![(stored, false)],
    };
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "the store with no binding"
    );
}

/// A copy of a whole local into a closure value, when no used version of
/// the local is a closure value (`docs/plan/core-ir.md` 6, "Copies of a
/// whole local into a closure value"). In `113_returned_closures`
/// `wrap_of` only the part `h.x` has a closure variable, so the copy
/// `_0 = copy h` copies that variable (`CopyClo`). The body is in only if
/// the mirror holds (`whole_clo_copy`). Mutation: the copy as a closure
/// value with no captures loses the captured reference, and the check
/// fails.
#[test]
fn a_copy_of_a_whole_local_copies_its_closure_part() {
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let body = |src: &str, name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let src = read("113_returned_closures.wf");
    let m = body(&src, "wrap_of").unwrap_or_else(|e| panic!("`wrap_of` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    // The last copy of a closure value: the copy of `h` into the result.
    let at = (0..m.nodes.len())
        .rev()
        .find(|&n| matches!(m.nodes[n].instr, EmbedInstr::CopyClo { .. }))
        .expect("a copy of a closure value");
    let EmbedInstr::CopyClo { dst, .. } = m.nodes[at].instr else {
        unreachable!()
    };
    let mut bad = body(&src, "wrap_of").expect("in");
    bad.nodes[at].instr = EmbedInstr::MkClosure {
        clo: dst,
        caps: Vec::new(),
    };
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "the copy as a closure value with no captures"
    );
    // The other bodies of the bucket are in with other changes: `replaced`
    // with a version of a closure variable for each list of captures
    // (`a_make_with_fewer_captures_binds_a_version_of_its_own`).
    assert!(body(&read("132_scope_escape.wf"), "replaced").is_ok());
    // With the runs of `kept_runs_add`, `second_write_ok` is in.
    let m = body(&read("200_copy_steps.wf"), "second_write_ok")
        .unwrap_or_else(|e| panic!("`second_write_ok` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
}

/// A run of a closure value that gets the closure values that its `Kept`
/// captures read (`docs/plan/core-ir.md` 6, "Runs of a closure value that
/// keeps other closure values"). In program 220 the closure that `apply`
/// runs keeps `h` (or `r6`): it reads the cell of `h` when it runs. The
/// run is a `CallClo` that also gets the one closure variable of `h`, so
/// the run passes the captured references of `h`. Mutation: the captured
/// reference of `h` made mutable invalidates the reference that the body
/// holds across the run (or the check of the facts fails).
#[test]
fn a_run_gets_the_closure_values_that_its_kept_captures_read() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/220_nested_known_refs.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let body = |name: &str| {
        let (comps, _) = mirrors_of(&src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("a component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    for name in ["ref_across_ok", "push_in_scope_ok", "timeout_item_slot_ok"] {
        let m = body(name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        // The run of the closure that keeps another closure value.
        let at = (0..m.nodes.len())
            .find(|&n| matches!(&m.nodes[n].instr, EmbedInstr::CallClo { clos, .. } if clos.len() == 2))
            .unwrap_or_else(|| panic!("{name}: no run with the kept closure value"));
        assert!(m.nodes[at].uses.len() >= 2, "{name}");
    }
    // `ref_across_ok` holds `r = &v[0]` across the run. With a mutable
    // capture of `v` in `h`, the run invalidates `r`.
    let mut bad = body("ref_across_ok").expect("in");
    let at = (0..bad.nodes.len())
        .find(
            |&n| matches!(&bad.nodes[n].instr, EmbedInstr::CallClo { clos, .. } if clos.len() == 2),
        )
        .expect("the run");
    let EmbedInstr::CallClo { clos, .. } = &bad.nodes[at].instr else {
        unreachable!()
    };
    let kept = clos[1];
    for cap in bad.clos[kept].iter_mut().flatten() {
        cap.1 = true;
    }
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "the run with a mutable kept capture"
    );
}

/// The binding of a reference that a call stores into the referent of a
/// parameter is at the last kill of the call (`docs/plan/core-ir.md` 6,
/// "Bindings at the frame end of a call"). In `param_no_change` of program
/// 165, `put(v, &out)` stores `&v[0]` into `*inner`, and
/// `print(inner[0].hp)` reads it. The facts kill the variable of that slot
/// at each node up to the `FrameEnd` node of the call. The `Ret` node bound
/// it, so the kill at `FrameEnd` ended it before the read. Now the
/// `FrameEnd` node binds it. Mutation: the binding back at the `Ret` node
/// leaves the variable unbound at its read, and the check fails.
#[test]
fn a_call_that_stores_into_a_parameter_binds_at_its_frame_end() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/165_store_through_held_ref.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let body = || {
        let (comps, _) = mirrors_of(&src);
        comps
            .into_iter()
            .find(|c| c.0 == "param_no_change")
            .expect("a component `param_no_change`")
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let m = body().unwrap_or_else(|e| panic!("`param_no_change` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    // The last borrow before the read: the `FrameEnd` node of `put`. Its
    // one predecessor is the `Ret` node of the call, with no instruction.
    let at = (1..m.nodes.len())
        .rev()
        .find(|&n| matches!(m.nodes[n].instr, EmbedInstr::Borrow { .. }))
        .expect("the binding of the slot");
    let ret = (0..m.nodes.len())
        .find(|&n| m.nodes[n].succs == [at])
        .expect("the `Ret` node");
    assert!(matches!(m.nodes[ret].instr, EmbedInstr::Nop));
    let mut bad = body().expect("in");
    bad.nodes[ret].instr = std::mem::replace(&mut bad.nodes[at].instr, EmbedInstr::Nop);
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "the binding at the `Ret` node"
    );
}

/// A `Copy` node of a `multi` resume makes a closure value of the frame
/// again (`docs/plan/core-ir.md` 6, "Closure values that a copy of the
/// frames makes again"). In `caller_multi_pass_on_ok` of program 189,
/// `t = || show(&v)` lives across a `multi` row, and `t()` runs after a
/// re-entry. The copy of the frames starts `v` again, so the facts kill `t`
/// and its captured reference at the `Copy` node. A new node right before
/// the `Copy` node borrows the new `v` into the captured reference (it
/// kills a mapped variable: `ir_refine::spec_quiet` permits that, as the
/// facts kill it at the `Copy` node and do not use it there), and the
/// `Copy` node makes `t` again. Mutation: with no new borrow, the captured
/// reference is invalid at the `Copy` node, and the check fails.
#[test]
fn a_copy_of_the_frames_makes_a_closure_value_again() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/189_indirect_pass_on.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let body = || {
        let (comps, _) = mirrors_of(&src);
        comps
            .into_iter()
            .find(|c| c.0 == "caller_multi_pass_on_ok")
            .expect("a component `caller_multi_pass_on_ok`")
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let m = body().unwrap_or_else(|e| panic!("`caller_multi_pass_on_ok` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    // The second maker of the closure value: the `Copy` node.
    let makers: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| matches!(m.nodes[n].instr, EmbedInstr::MkClosure { .. }))
        .collect();
    let [_, copy] = makers.as_slice() else {
        panic!("two makers: {makers:?}")
    };
    // The new borrow right before it.
    let at = (0..m.nodes.len())
        .find(|&n| {
            m.nodes[n].succs == [*copy]
                && matches!(
                    m.nodes[n].instr,
                    EmbedInstr::Borrow { .. } | EmbedInstr::BorrowPath { .. }
                )
        })
        .expect("the new borrow before the `Copy` node");
    let mut bad = body().expect("in");
    bad.nodes[at].instr = EmbedInstr::Nop;
    bad.nodes[at].kill.clear();
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "the closure value with an old captured reference"
    );
}

/// Closure values of one family whose makers capture other references
/// (`docs/plan/core-ir.md` 6, "Makers of one closure family with other
/// captures"). In `100_loop_chains` `fn_chain_clean` the copies `f0 = f1`
/// join the closure values `|| print(0)` and `|| print(world.entities.len())`
/// into one family. Each maker of the family then captures the references
/// of all the makers (`world`), and each maker uses them. The body is in
/// only if the mirror holds. Mutation: a mutable capture of `world` makes
/// a run invalidate `first`, and the check fails.
#[test]
fn makers_of_one_closure_family_capture_the_same_references() {
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let body = |src: &str, name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let chains = read("100_loop_chains.wf");
    for (src, name) in [
        (&chains, "fn_chain_clean"),
        (&chains, "task_chain_clean"),
        (&read("111_late_capture.wf"), "late_fn_before"),
    ] {
        let m = body(src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
    }
    // Each maker of the family captures the reference of the last maker.
    let m = body(&chains, "fn_chain_clean").expect("in");
    let caps: Vec<&Vec<(usize, bool)>> = m
        .nodes
        .iter()
        .filter_map(|d| match &d.instr {
            EmbedInstr::MkClosure { caps, .. } => Some(caps),
            _ => None,
        })
        .collect();
    assert_eq!(caps.len(), 11);
    assert!(caps.iter().all(|c| c.len() == 1 && *c == caps[0]));
    // A mutable capture of `world`: a run invalidates `first`.
    let mut bad = body(&chains, "fn_chain_clean").expect("in");
    for k in bad.clos.iter_mut().flatten() {
        for cap in k.iter_mut() {
            cap.1 = true;
        }
    }
    for d in &mut bad.nodes {
        if let EmbedInstr::MkClosure { caps, .. } = &mut d.instr {
            for cap in caps.iter_mut() {
                cap.1 = true;
            }
        }
    }
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "the family with a mutable capture"
    );
    // In `132_scope_escape` `replaced` the first maker comes before the
    // scope handle `s` that a later maker captures. The mirror with merged
    // captures does not hold. The mirror with a version for each list of
    // captures holds (`Retry::versions`,
    // `a_make_with_fewer_captures_binds_a_version_of_its_own`).
    assert!(body(&read("132_scope_escape.wf"), "replaced").is_ok());
    // The bad case of the program stays out: its last maker changes
    // `world.entities` while `first` lives.
    assert!(
        body(&chains, "fn_chain").map_or(true, |m| !embed_errors(&m).is_empty() || !accepts(&m)),
        "the bad chain"
    );
}

/// A reference through an owned `Rc` handle across a `multi` row
/// (`docs/plan/core-ir.md` 6, "References through a copied `Rc` handle").
/// In `199_rc_across_row` `own`, `r = &b.v[0]` has two variables in the
/// facts: one with the handle place and the object, and one with the
/// object only, which no node invalidates. The mirror has no variable for
/// the second one (`free_aliases`), and the `Copy` node of the resume
/// borrows through the new copy of the handle (`copy_rc_binds`).
/// Mutation: with no borrow at the `Copy` node, the reference is unbound
/// at its read after the re-entry, and the check fails.
#[test]
fn a_copy_of_the_frames_borrows_through_the_copied_handle() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/199_rc_across_row.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let body = |name: &str| {
        let (comps, _) = mirrors_of(&src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let m = body("own").unwrap_or_else(|e| panic!("`own` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    // Two borrows of the same reference: the first one, and the one of
    // the `Copy` node.
    let borrows: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| matches!(m.nodes[n].instr, EmbedInstr::BorrowPath { .. }))
        .collect();
    assert_eq!(borrows.len(), 2);
    let dst = |n: usize| match m.nodes[n].instr {
        EmbedInstr::BorrowPath { dst, .. } => dst,
        _ => unreachable!(),
    };
    assert_eq!(dst(borrows[0]), dst(borrows[1]));
    // The first borrow kills only the variable that it binds.
    assert_eq!(m.nodes[borrows[0]].kill, vec![dst(borrows[0])]);
    let mut bad = body("own").expect("in");
    bad.nodes[borrows[1]].instr = EmbedInstr::Nop;
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "no borrow at the `Copy` node"
    );
    // The guard: in `own_cleared` the run clears the object, so the facts
    // invalidate the second variable. It keeps its variable, and the body
    // stays out.
    assert_eq!(
        body("own_cleared").err(),
        Some("a kill that is not a binding or the end of a version")
    );
}

/// A function item constant into a local that later holds a closure value
/// (`docs/plan/core-ir.md` 6, "Function items as closure values"). In
/// `113_returned_closures` `field_of`, `h = H { f: noop }` and then
/// `h.f = || print(r.hp)`: the function item `noop` is a closure value with
/// no captures, so `h` is a closure value, and the copy `_0 = copy h`
/// copies the closure value of `h.f`. The body is in only if the mirror holds and
/// refines the facts. Mutation: with no copy into the result, the result
/// is unbound where the return reads it, and the check fails.
#[test]
fn a_function_item_is_a_closure_value_with_no_captures() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/113_returned_closures.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let body = |name: &str| {
        let (comps, _) = mirrors_of(&src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let m = body("field_of").unwrap_or_else(|e| panic!("`field_of` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    // The copy `_0 = copy h` copies the closure value of `h.f`.
    assert!(
        m.nodes
            .iter()
            .any(|d| matches!(d.instr, EmbedInstr::CopyClo { dst: 0, .. })),
        "no copy of the closure value into the result"
    );
    // With no copy of the closure value at `_0 = copy h`, the result is
    // unbound where the return reads it.
    let mut bad = body("field_of").expect("in");
    for d in &mut bad.nodes {
        if matches!(d.instr, EmbedInstr::CopyClo { dst: 0, .. }) {
            d.instr = EmbedInstr::Nop;
        }
    }
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "a result with no copy that the check does not see"
    );
}

/// A move of a whole local whose references point behind its `Box`
/// (`docs/plan/core-ir.md` 6, "Moves that take references along"). In
/// `154_unset_nested` `move_set`, `b.cur = &b.buf[1]`, then `let c = b` and
/// `w.x = c`: the analysis takes the reference along to the destination
/// (`transfer::relocate_moved`), so the fact variable of the destination has
/// the group of the source with another root. The binding is a new borrow
/// (`BorrowPath`) of that group, and the node uses the reference of the
/// source. The body is in only if the mirror holds and refines the facts.
/// Mutations: with no borrow at the move, the reference is unbound where a
/// later node reads it; in `move_changed`, the reference is invalid at the
/// move, and the mirror does not hold.
#[test]
fn a_move_takes_references_behind_a_box_along() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/154_unset_nested.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let body = |src: &str, name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let m = body(&src, "move_set").unwrap_or_else(|e| panic!("`move_set` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    // Each of the three moves (`c = move b`, `_13 = move c`,
    // `w.x = move _13`) is a borrow of the destination.
    let moves = |m: &EmbedBody| {
        m.nodes
            .iter()
            .enumerate()
            .filter(|(_, d)| matches!(d.instr, EmbedInstr::BorrowPath { .. }) && !d.uses.is_empty())
            .map(|(n, _)| n)
            .collect::<Vec<_>>()
    };
    let at = moves(&m);
    assert!(at.len() >= 3, "{at:?}");
    // With no borrow at the first move, a later move reads an unbound
    // reference.
    let mut bad = body(&src, "move_set").expect("in");
    if let Some(d) = bad.nodes.get_mut(at[0]) {
        d.instr = EmbedInstr::Nop;
    }
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "a move with no borrow that the check does not see"
    );
    // A reference that a change invalidates before the move: the checker
    // rejects the move (W0301), and the mirror is out or does not hold. The
    // same move with no change is in.
    let changed = "struct VF: !Move { v: Vec<u8>, cur: &u8 in self.v[] }
fn mkv() -> Vec<u8> {
    let v = Vec.new()
    v.push(1)
    v
}
fn move_changed() {
    let b = Box.new(VF { v: mkv() })
    b.cur = &b.v[0]
    b.v.clear()
    let c = b
    print(c.cur + 0)
}
fn move_ok() {
    let b = Box.new(VF { v: mkv() })
    b.cur = &b.v[0]
    let c = b
    print(c.cur + 0)
}
";
    let (_, codes) = mirrors_of(changed);
    assert_eq!(codes, ["W0301"]);
    if let Ok(m) = body(changed, "move_changed") {
        assert!(!embed_errors(&m).is_empty() || !accepts(&m));
    }
    let m = body(changed, "move_ok").unwrap_or_else(|e| panic!("`move_ok` is out: {e}"));
    assert!(embed_errors(&m).is_empty() && accepts(&m));
}

/// A variable that a closure body uses, with no use at a run of the closure
/// and no `gen` fact in the closure body (`docs/plan/core-ir.md` 6,
/// "Variables of a closure body with no use at a run"). In
/// `117_late_nested` `part_after` and `116_rc_stores` `closure_param_group`,
/// the facts give the closure body a variable that no run uses and that no
/// node of the body invalidates. The mirror of the closure body has no
/// variable for it (`Retry::unrun`): `ir_refine::refines` permits that. The
/// body is in only if the mirror holds and refines the facts. Mutation:
/// with the captured reference unbound at the entry, the check fails. A
/// change before the run (`part_late`) stays a W0301 error.
#[test]
fn a_variable_with_no_use_at_a_run_has_no_mirror_variable() {
    let body = |src: &str, name: &str, k: usize| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .nth(k)
            .expect("a body")
            .1
    };
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    let late = read("117_late_nested.wf");
    let rc = read("116_rc_stores.wf");
    for (src, name) in [(&late, "part_after"), (&rc, "closure_param_group")] {
        let m = body(src, name, 1).unwrap_or_else(|e| panic!("`{name}` body 1 is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
    }
    // With no parameter at the entry, the captured reference is unbound
    // where the closure body reads it.
    let mut bad = body(&late, "part_after", 1).expect("in");
    bad.params.clear();
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "an unbound capture that the check does not see"
    );
    // The part gets a new value and a change before the run: the checker
    // gives W0301, and the outer body does not hold.
    let changed = "struct Entity { hp: i32 }
struct World { entities: Vec<Entity> }
fn part_late(world: &World, d: &Entity) / mut(world.entities) {
    let t = (d, 1)
    let f = || print(t.0.hp)
    t.0 = &world.entities[0]
    world.entities.clear()
    f()
}
";
    let (_, codes) = mirrors_of(changed);
    assert_eq!(codes, ["W0301"]);
    if let Ok(m) = body(changed, "part_late", 0) {
        assert!(!embed_errors(&m).is_empty() || !accepts(&m));
    }
}

/// An aggregate with more operands that hold references
/// (`docs/plan/core-ir.md` 6, "Aggregates of more references"). In
/// `107_held_refs` `tuple_scalar` (`let t = (&v[0], &v[0].kids[0])`) and
/// `186_recursive_list_loop` `refs_before` (`l = More(&v[0], l)`), the
/// variable of the facts has the places of each operand. The node copies
/// the first operand, and a new node next to it copies the other one: a run
/// takes one of them (`Retry::joins`). In `tuple_scalar`, `&t.1.hp` has
/// fewer places than `t`: a new parameter stands for it. `End` holds no
/// reference: a borrow of the group of the destination. The body is in
/// only if the mirror holds and refines the facts. Mutation: with no copy
/// on one side of the choice, the destination is unbound where a later node
/// reads it. A change of `v` before a read of `t.0` stays W0301.
#[test]
fn an_aggregate_of_more_references_is_a_choice_of_copies() {
    let body = |src: &str, name: &str| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    // The two `Copy` nodes of one destination: the node and its choice.
    let choice = |m: &EmbedBody| {
        let copies: Vec<(usize, usize)> = m
            .nodes
            .iter()
            .enumerate()
            .filter_map(|(n, d)| match d.instr {
                EmbedInstr::Copy { dst, .. } => Some((n, dst)),
                _ => None,
            })
            .collect();
        copies.iter().find_map(|&(n, d)| {
            copies
                .iter()
                .find(|&&(k, e)| k != n && e == d && m.nodes[k].succs == m.nodes[n].succs)
                .map(|_| n)
        })
    };
    for (file, name) in [
        ("107_held_refs.wf", "tuple_scalar"),
        ("186_recursive_list_loop.wf", "refs_before"),
    ] {
        let src = read(file);
        let m = body(&src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        let n = choice(&m).unwrap_or_else(|| panic!("{name}: no choice of copies"));
        let mut bad = body(&src, name).expect("in");
        if let Some(d) = bad.nodes.get_mut(n) {
            d.instr = EmbedInstr::Nop;
        }
        assert!(
            !embed_errors(&bad).is_empty() || !accepts(&bad),
            "{name}: a side of the choice with no copy that the check does not see"
        );
    }
    let changed = "struct Entity { hp: i32, id: u64, kids: Vec<Entity> }
fn tuple_changed(v: &Vec<Entity>) / mut(v..) {
    let t = (&v[0], &v[0].kids[0])
    v.clear()
    print(t.0.hp)
}
";
    let (_, codes) = mirrors_of(changed);
    assert_eq!(codes, ["W0301"]);
    if let Ok(m) = body(changed, "tuple_changed") {
        assert!(!embed_errors(&m).is_empty() || !accepts(&m));
    }
}

/// Track P, gap23 (`Retry::owners`): a load through a `Box` or an `Rc`
/// handle. `copy (*h).f` reads a part of the value behind the owner `h`.
/// The facts have no part below a `Box` or an `Rc` dereference, so the
/// variable of `h` holds the references of that value. The load is a
/// `Copy` from the variable of `h` (`above_box`). The body is in only if
/// the mirror holds and refines the facts. Mutation: with no copy at the
/// load, the destination is unbound where the run reads it. A change of
/// `v` before the run of the loaded closure value stays W0301.
#[test]
fn a_load_through_a_box_or_an_rc_handle_copies_the_owner() {
    let body = |src: &str, name: &str, k: usize| {
        let (comps, _) = mirrors_of(src);
        comps
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .nth(k)
            .expect("a body")
            .1
    };
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    for (file, name, k) in [
        ("177_o3_5_field_closure_tasks.wf", "ok_boxed_struct", 2),
        ("176_unknown_runs.wf", "made_in_rc", 0),
    ] {
        let src = read(file);
        let m = body(&src, name, k).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        // The load is the last `Copy` of the body.
        let n = m
            .nodes
            .iter()
            .rposition(|d| matches!(d.instr, EmbedInstr::Copy { .. }))
            .unwrap_or_else(|| panic!("{name}: no copy"));
        let mut bad = body(&src, name, k).expect("in");
        if let Some(d) = bad.nodes.get_mut(n) {
            d.instr = EmbedInstr::Nop;
        }
        assert!(
            !embed_errors(&bad).is_empty() || !accepts(&bad),
            "{name}: a load with no copy that the check does not see"
        );
    }
    let changed = "struct H { f: fn() }
fn mk_v() -> Vec<u64> { let v: Vec<u64> = Vec.new(); v.push(1); v }
fn bad_rc() {
    let v = mk_v()
    let b = Rc.new(H { f: || v.push(2) })
    let r = &v[0]
    let g = b.f
    g()
    print(r)
}
fn bad_box() {
    let v = mk_v()
    let b = Box.new(H { f: || v.push(2) })
    let r = &v[0]
    let g = b.f
    g()
    print(r)
}
";
    let (_, codes) = mirrors_of(changed);
    assert_eq!(codes, ["W0301", "W0301"]);
    for name in ["bad_rc", "bad_box"] {
        if let Ok(m) = body(changed, name, 0) {
            assert!(!embed_errors(&m).is_empty() || !accepts(&m), "{name}");
        }
    }
}

/// Track P, gap24 (`Retry::kept`): the test of a variant of a `Kept`
/// capture. `match h.f { Some(g) => .. }` in a closure body tests
/// `env.k.f`, a place of the cell of the captured variable `src` of the
/// maker, with no dereference. The facts borrow the place `src.f.Some` of
/// the root of `src`. The retry reads `env.k.rest` as `src.rest`
/// (`value_through_captures`), so the test is a `Borrow` of that root. The
/// body is in only if the mirror holds and refines the facts. Mutation:
/// with a borrow of another root at the test, the mirror does not refine
/// the facts (or the check of the embedding fails). A change of `v` before
/// a run of the tested closure value stays W0301.
#[test]
fn the_test_of_a_kept_capture_borrows_the_place_of_the_maker() {
    for (file, name, k) in [
        ("177_o3_5_field_closure_tasks.wf", "ok_opt_field", 2),
        ("130_task_locals.wf", "task_reads_kept", 1),
    ] {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(file);
        let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let mk = || -> (EmbedBody, FactGraph, Refinement) {
            let c = check_source("t.wf", &src, Options::from_markers(&src));
            let built = weft_sema::irbuild::build(&c.analysis);
            let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
            let comps = comps.expect("the components build");
            let comp = comps
                .iter()
                .find(|x| x.facts.name == name)
                .expect("the component");
            let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
            let graph =
                weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
            let ms =
                weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
            let one = ms.into_iter().nth(k).expect("a body");
            let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
            let m = one
                .mirror
                .unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
            (m, graph, r)
        };
        let (m, graph, r) = mk();
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        assert!(
            refines(&graph, &m, &r),
            "{name}: the mirror refines the facts"
        );
        // The test is the first `Borrow` of the body.
        let (n, x) = m
            .nodes
            .iter()
            .enumerate()
            .find_map(|(n, d)| match d.instr {
                EmbedInstr::Borrow { x, .. } => Some((n, x)),
                _ => None,
            })
            .unwrap_or_else(|| panic!("{name}: no borrow"));
        let mut bad = mk().0;
        if let EmbedInstr::Borrow { x: ref mut y, .. } = bad.nodes[n].instr {
            *y = x + 1;
        }
        assert!(
            !refines(&graph, &bad, &r) || !embed_errors(&bad).is_empty(),
            "{name}: a test of another root that the check does not see"
        );
    }
    let changed = "fn mk_v() -> Vec<u64> { let v: Vec<u64> = Vec.new(); v.push(1); v }
fn kept_changed() {
    let v = mk_v()
    let o = Some(|| v.push(2))
    let r = &v[0]
    let f = || match o { Some(g) => g(), None => {} }
    f()
    print(r)
}
";
    let (_, codes) = mirrors_of(changed);
    assert_eq!(codes, ["W0301"]);
}

/// Track P, gap25 (`Retry::parts`): the entry of a body binds a version of
/// a part of a by-value parameter. In `param_frame_set` the facts have a
/// variable for the part `f.cur` of the parameter `f`, and the entry kills
/// it (the caller gives its value). The retry takes it as a parameter. The
/// body writes `f.cur` before it reads it, so the value of the caller is
/// not read. The body is in only if the mirror holds and refines the
/// facts. Mutation: with no binding of `f` at the entry, the check of the
/// embedding fails. A read of the part that no write sets stays W0304
/// (`param_frame`).
#[test]
fn a_part_of_a_parameter_at_the_entry_is_a_parameter() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/73_immovable.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mk = || -> (EmbedBody, FactGraph, Refinement) {
        let c = check_source("t.wf", &src, Options::from_markers(&src));
        let built = weft_sema::irbuild::build(&c.analysis);
        let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
        let comps = comps.expect("the components build");
        let comp = comps
            .iter()
            .find(|x| x.facts.name == "param_frame_set")
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let graph =
            weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let one = ms.into_iter().next().expect("a body");
        let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
        let m = one
            .mirror
            .unwrap_or_else(|e| panic!("`param_frame_set` is out: {e}"));
        (m, graph, r)
    };
    let (m, graph, r) = mk();
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(refines(&graph, &m, &r), "the mirror refines the facts");
    assert!(
        m.params.len() > 1,
        "the parameter and its part: {:?}",
        m.params
    );
    // Mutation: with no binding of the parameter `f` at the entry, the
    // calls that read `f` use an unbound variable.
    let mut bad = mk().0;
    let v = bad.params.remove(0);
    bad.nodes[0].kill.retain(|&w| w != v);
    assert!(
        !embed_errors(&bad).is_empty(),
        "an entry with no binding of `f` that the check does not see"
    );
    let (_, codes) = mirrors_of(
        "struct Frame: !Move { buf: [u8; 4], cur: &u8 in self.buf[] }
fn param_frame(f: Frame) {
    print(f.cur)
}
",
    );
    assert_eq!(codes, ["W0304"]);
}

/// Track P, b1rcg (`Retry::handles`): `rc` groups with no handle local of
/// B1rc. In `33_rc_deps` the handle is a field of the referent of a
/// reference parameter (`&(*(*s).h).items`): the root of the referent is
/// the handle (`field_handles`). In `184_rc_handle_copy` `main` a call
/// changes an `rc` group root that no place of the facts reaches through a
/// handle: each handle local gets a group `h.*` (`HANDLE_LABEL`), and the
/// version of a slot in an object that a call stores is a borrow through a
/// handle at the end of the call. The `Cache` objects are behind
/// `Rc<Rc<Cache>>`: the outer handle `c` holds the inner object
/// (`nest_handles`). Each body is in only if the mirror holds, refines the
/// facts, and meets B1rc (`rc_ok`). Mutations: with no group of the handle
/// in a reference that a node borrows through the handle, or with the
/// outer group root as the group root of the outer handle, `rc_ok` fails.
/// A use after a new value of the handle in the field stays W0301.
#[test]
fn a_handle_in_a_field_or_with_no_handle_place_is_a_handle_of_b1rc() {
    let read = |name: &str| {
        let path = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../tests/programs")
            .join(name);
        fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()))
    };
    for (file, name) in [
        ("33_rc_deps.wf", "group_ret_s"),
        ("33_rc_deps.wf", "receiver_field"),
        ("184_rc_handle_copy.wf", "main"),
    ] {
        let src = read(file);
        let mk = || -> (EmbedBody, EmbedRc, FactGraph, Refinement) {
            let c = check_source("t.wf", &src, Options::from_markers(&src));
            let built = weft_sema::irbuild::build(&c.analysis);
            let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
            let comps = comps.expect("the components build");
            let comp = comps
                .iter()
                .find(|x| x.facts.name == name)
                .expect("the component");
            let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
            let graph =
                weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
            let ms =
                weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
            let one = ms.into_iter().next().expect("a body");
            let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
            let rc = one.rc;
            let m = one
                .mirror
                .unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
            (m, rc, graph, r)
        };
        let (m, rc, graph, r) = mk();
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        assert!(
            refines(&graph, &m, &r),
            "{name}: the mirror refines the facts"
        );
        assert!(rc_ok(&m, &rc), "{name}: B1rc holds");
        assert!(
            rc.through.iter().any(Option::is_some),
            "{name}: a borrow through a handle"
        );
        // Mutation: the references that a node borrows through a handle
        // lose the group of the handle.
        let (mut bad, bad_rc, _, _) = mk();
        for (n, h) in bad_rc.through.iter().enumerate() {
            let (Some(h), Some(dst)) = (
                h,
                match bad.nodes[n].instr {
                    EmbedInstr::BorrowPath { dst, .. } => Some(dst),
                    _ => None,
                },
            ) else {
                continue;
            };
            bad.groups[dst].retain(|g| g.root != *h);
        }
        assert!(
            !rc_ok(&bad, &bad_rc),
            "{name}: a borrow through a handle with no group of the handle"
        );
    }
    // Mutation: the outer handle `c` of `Rc<Rc<Cache>>` is the handle of
    // the outer objects again, not of the `Cache` objects.
    let src = read("184_rc_handle_copy.wf");
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|x| x.facts.name == "main")
        .expect("the component");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let one = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen)
        .expect("the mirrors")
        .into_iter()
        .next()
        .expect("a body");
    let m = one.mirror.expect("`main` is in");
    let mut rc = one.rc;
    let outer = (0..rc.root.len())
        .find(|&x| {
            rc.root[x]
                && rc.handle.iter().flatten().all(|&r| r != x)
                && comp.emitted.roots.handle_groups().any(|(hp, _)| {
                    comp.facts
                        .place(hp)
                        .parent
                        .is_some_and(|q| usize::try_from(comp.facts.place(q).root.0) == Ok(x))
                })
        })
        .expect("the group root of the outer objects");
    let mut changed = false;
    for (h, e) in rc.handle.iter_mut().enumerate() {
        let inner = e.is_some_and(|r| {
            comp.emitted.roots.handle_groups().any(|(hp, g)| {
                usize::try_from(comp.facts.place(hp).root.0) == Ok(outer)
                    && usize::try_from(comp.facts.place(g).root.0) == Ok(r)
            })
        });
        if inner && rc.through.iter().flatten().any(|&x| x == h) {
            *e = Some(outer);
            changed = true;
        }
    }
    assert!(changed, "an outer handle of `Rc<Rc<Cache>>`");
    assert!(
        !rc_ok(&m, &rc),
        "a borrow through the outer handle of the wrong group"
    );
    // A new value of a handle in a field, then a use of a reference
    // through the old one, stays W0301.
    let (comps, codes) = mirrors_of(
        "struct Cell2 { items: Vec<u64>, n: u64 }
struct S { h: Rc<Cell2>, k: u64 }
fn mk() -> Rc<Cell2> { Rc.new(Cell2 { items: Vec.new(), n: 4 }) }
fn store_then(s: &S) / mut(s.h, Cell2) {
    let r = &s.h.items
    s.h = mk()
    print(r.len())
}
fn store_ok(s: &S) / mut(s.h, Cell2) {
    s.h = mk()
    let r = &s.h.items
    print(r.len())
}
",
    );
    assert_eq!(codes, ["W0301"]);
    for (name, ms) in comps {
        for (_, m) in ms {
            let Ok(m) = m else { continue };
            if name == "store_then" {
                assert!(!embed_errors(&m).is_empty() || !accepts(&m), "{name}");
            } else {
                assert!(embed_errors(&m).is_empty() && accepts(&m), "{name}");
            }
        }
    }
}

/// Track P, gap26 (`Retry::kept_parts`): a maker with a `Kept` capture of a
/// local whose part holds a closure value. In `ok_field_assigned` the task
/// closure captures `h` (`Kept`), and the part `h.f` holds a closure value
/// that captures `&mut v`. The facts use the closure variable of `h.f` at
/// the maker and at the spawn. The retry takes the local of the part as the
/// local of the closure variable: the maker does not capture it, and the run
/// (the spawn) gets it as a closure value too (`kept_runs_add`). The body is
/// in only if the mirror holds and refines the facts. Mutation: with no
/// closure value of `h.f` at the run, the run does not pass `&mut v`, and
/// the mirror does not refine the facts. A read of a reference into `v`
/// after the run stays W0301 (`bad_ref`).
#[test]
fn a_kept_capture_of_a_local_reads_the_closure_value_of_its_part() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/177_o3_5_field_closure_tasks.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mk = || -> (EmbedBody, FactGraph, Refinement) {
        let c = check_source("t.wf", &src, Options::from_markers(&src));
        let built = weft_sema::irbuild::build(&c.analysis);
        let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
        let comps = comps.expect("the components build");
        let comp = comps
            .iter()
            .find(|x| x.facts.name == "ok_field_assigned")
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let graph =
            weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let one = ms.into_iter().next().expect("a body");
        let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
        let m = one
            .mirror
            .unwrap_or_else(|e| panic!("`ok_field_assigned` is out: {e}"));
        (m, graph, r)
    };
    let (m, graph, r) = mk();
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(refines(&graph, &m, &r), "the mirror refines the facts");
    // The run of the task closure gets the closure value of `h.f` too.
    let (n, extra) = m
        .nodes
        .iter()
        .enumerate()
        .find_map(|(n, d)| match &d.instr {
            EmbedInstr::CallClo { clos, .. } if clos.len() == 2 => Some((n, clos[1])),
            _ => None,
        })
        .expect("a run with the closure value of the part");
    let mut bad = mk().0;
    if let EmbedInstr::CallClo { clos, .. } = &mut bad.nodes[n].instr {
        clos.retain(|&c| c != extra);
    }
    bad.nodes[n].uses.retain(|&u| u != extra);
    assert!(
        !refines(&graph, &bad, &r) || !embed_errors(&bad).is_empty() || !accepts(&bad),
        "a run that does not pass what the part captures"
    );
    let (_, codes) = mirrors_of(
        "struct H { f: fn() }
fn mk_v() -> Vec<u64> { let v: Vec<u64> = Vec.new(); v.push(1); v }
fn bad_ref() {
    let v = mk_v()
    let h = H { f: || print(0) }
    h.f = || v.push(2)
    let r = &v[0]
    scope { s =>
        let t = s.spawn(|| { let g = h.f; g() })
        t.join()
    }
    print(r)
}
",
    );
    assert_eq!(codes, ["W0301"]);
}

/// Track P, gap26 (`Retry::narrow`): a call changes only some places of a
/// mutable argument with more places. In `no_change`, `put(&v, &out)` with
/// `mut(out..)` changes `inner` through the reference that `out` holds.
/// That reference has the places of `inner` and of `v` (after the call
/// `inner` holds `&v[0]`). B1m changes each place of a mutable argument, so
/// it invalidated the references into `v`; the checker does not. The retry
/// passes that argument as not mutable, and a new mutable borrow of each
/// changed place (`inner`) is an argument of the call. The body is in only
/// if the mirror holds and refines the facts. Mutation: with no borrow
/// node for the new reference, the check of the embedding fails. A
/// reference into `inner` across the call stays W0301 (`bad_q`).
#[test]
fn a_call_that_changes_some_places_of_an_argument_borrows_them() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/165_store_through_held_ref.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mk = || -> (EmbedBody, FactGraph, Refinement) {
        let c = check_source("t.wf", &src, Options::from_markers(&src));
        let built = weft_sema::irbuild::build(&c.analysis);
        let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
        let comps = comps.expect("the components build");
        let comp = comps
            .iter()
            .find(|x| x.facts.name == "no_change")
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let graph =
            weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let one = ms.into_iter().next().expect("a body");
        let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
        let m = one
            .mirror
            .unwrap_or_else(|e| panic!("`no_change` is out: {e}"));
        (m, graph, r)
    };
    let (m, graph, r) = mk();
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(refines(&graph, &m, &r), "the mirror refines the facts");
    // The call with a new mutable reference that a new node borrows.
    let nv = m.groups.len();
    let (t, b) =
        m.nodes
            .iter()
            .find_map(|d| match &d.instr {
                EmbedInstr::Call { args } if args.len() == 4 => {
                    let t = args.iter().find(|a| a.1 && !d.kill.contains(&a.0))?.0;
                    let b = m.nodes.iter().position(
                        |e| matches!(e.instr, EmbedInstr::Borrow { dst, .. } if dst == t),
                    )?;
                    Some((t, b))
                }
                _ => None,
            })
            .expect("a call with a new mutable reference");
    assert!(t < nv);
    let mut bad = mk().0;
    bad.nodes[b].instr = EmbedInstr::Nop;
    bad.nodes[b].kill.retain(|&k| k != t);
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad) || !refines(&graph, &bad, &r),
        "a call with an unbound new reference"
    );
    let (_, codes) = mirrors_of(
        "struct Entity { hp: i32, id: u64 }
fn ent(id: u64) -> Entity { Entity { hp: 1, id: id } }
fn put(v: &Vec<Entity>, out: &Vec<&Vec<&Entity>>) / mut(out..) { out[0].push(&v[0]) }
fn bad_q() {
    let v = Vec.new()
    v.push(ent(1))
    let e = ent(2)
    let inner = Vec.new()
    inner.push(&e)
    let q = &inner[0]
    let out = Vec.new()
    out.push(&inner)
    put(&v, &out)
    print(q.hp)
}
",
    );
    assert_eq!(codes, ["W0301"]);
}

/// Track P, gap26 (`Retry::rows`): the edges into the `Copy` node of a
/// re-entry with other locals. In `rest_ok` a `multi` resume runs the rest
/// of the body again from two ends: the end of the body (after `w` ends)
/// and the end of the handle (`w` still exists). The starts of the copied
/// locals before the `Copy` node fit only one of them. The retry gives each
/// set of edges its own starts: `w` and the local of the clause start again
/// after the end of the body, and only the local of the clause after the
/// end of the handle. The body is in only if the mirror holds and refines
/// the facts. Mutation: with no starts on the edge from the end of the
/// handle, the locals at the `Copy` node differ, and the check of the
/// embedding fails. `rest_bad` (a read of `p` after the run) stays W0301.
#[test]
fn each_edge_into_a_reentry_gets_its_own_starts() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/221_kont_rows.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mk = |name: &str| -> (EmbedBody, FactGraph, Refinement) {
        let c = check_source("t.wf", &src, Options::from_markers(&src));
        let codes: Vec<String> = c.diags.iter().map(|d| d.code.to_string()).collect();
        assert_eq!(codes, ["W0301"]);
        let built = weft_sema::irbuild::build(&c.analysis);
        let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
        let comps = comps.expect("the components build");
        let comp = comps
            .iter()
            .find(|x| x.facts.name == name)
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let graph =
            weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let one = ms.into_iter().next().expect("a body");
        let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
        let m = one
            .mirror
            .unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        (m, graph, r)
    };
    for name in ["rest_ok", "rest_bad"] {
        let (m, graph, r) = mk(name);
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(
            refines(&graph, &m, &r),
            "{name}: the mirror refines the facts"
        );
        // `rest_bad` reads `p` after the run in the clause body: the mirror
        // of that body rejects it (the hand-off of the corpus).
        if name == "rest_ok" {
            assert!(accepts(&m), "{name}");
        }
        // Two chains of starts end at one node: the `Copy` node.
        let ends: Vec<usize> = m
            .nodes
            .iter()
            .filter(|d| matches!(d.instr, EmbedInstr::Call { ref args } if args.len() == 1))
            .filter_map(|d| d.succs.first().copied())
            .filter(|&s| matches!(m.nodes[s].instr, EmbedInstr::Nop))
            .collect();
        let copy = ends
            .iter()
            .copied()
            .find(|&s| ends.iter().filter(|&&x| x == s).count() == 2)
            .unwrap_or_else(|| panic!("{name}: two chains of starts"));
        // The first node of the shorter chain: an `Alloc` whose chain is 3
        // nodes long, with an edge from a node out of the chains.
        let short = (0..m.nodes.len())
            .find(|&a| {
                matches!(m.nodes[a].instr, EmbedInstr::Alloc { .. })
                    && m.nodes[a]
                        .succs
                        .first()
                        .and_then(|&b| m.nodes[b].succs.first())
                        .and_then(|&k| m.nodes[k].succs.first())
                        == Some(&copy)
                    && m.nodes.iter().any(|d| {
                        d.succs.contains(&a) && !matches!(d.instr, EmbedInstr::Call { .. })
                    })
            })
            .unwrap_or_else(|| panic!("{name}: the short chain"));
        let mut bad = mk(name).0;
        for d in &mut bad.nodes {
            for s in &mut d.succs {
                if *s == short {
                    *s = copy;
                }
            }
        }
        assert!(
            !embed_errors(&bad).is_empty(),
            "{name}: a re-entry with no starts on one edge"
        );
    }
}

/// Track P, `Retry::late`: `117_late_nested` `main` copies a closure value
/// whose groups have roots that start after the copy. The mirror binds the
/// copy late: a choice of borrows of the groups right before the first node
/// that can read or change the value. The new node kills the variable where
/// the facts do not kill it, but the variable is valid there in the facts
/// (`ir_refine::spec_f_valid`), so the mirror refines the facts. Without the
/// late borrow, the mirror is not good.
#[test]
fn a_late_copy_borrows_the_groups_where_they_start() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/117_late_nested.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mk = || -> (EmbedBody, FactGraph, Refinement, usize) {
        let c = check_source("t.wf", &src, Options::from_markers(&src));
        let built = weft_sema::irbuild::build(&c.analysis);
        let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
        let comps = comps.expect("the components build");
        let comp = comps
            .iter()
            .find(|x| x.facts.name == "main")
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let graph =
            weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let one = ms.into_iter().next().expect("a body");
        let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
        let n = one.nodes.len();
        let m = one.mirror.unwrap_or_else(|e| panic!("`main` is out: {e}"));
        (m, graph, r, n)
    };
    let (m, graph, r, n) = mk();
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(refines(&graph, &m, &r), "the mirror refines the facts");
    // The late borrow: a new node after the nodes of the facts.
    let late: Vec<usize> = (n..m.nodes.len())
        .filter(|&k| {
            matches!(
                m.nodes[k].instr,
                EmbedInstr::Borrow { .. } | EmbedInstr::BorrowPath { .. }
            )
        })
        .collect();
    assert!(!late.is_empty(), "a late borrow");
    for &k in &late {
        let mut bad = mk().0;
        bad.nodes[k].instr = EmbedInstr::Nop;
        bad.nodes[k].kill.clear();
        assert!(
            !embed_errors(&bad).is_empty() || !accepts(&bad) || !refines(&graph, &bad, &r),
            "a copy with no late binding"
        );
    }
}

/// `179_r3rt2_match_through_ref` `element_ref_ok`: `v.push(Some(&e))` with
/// `&mut v` can put a new value into the slot of `v`, and `&v[0]` then
/// loads it. The IR has no store of that value, so the held reference of
/// the load (the version of `v`) was not the last store into the slot
/// (`ir_held::held_ok`). The node right after the call binds it again: a
/// choice of a copy of its old value and of a copy of the argument
/// (`call_stores`). `ir_stores::stores_ok` accepts that binding with no
/// store of the IR (`spec_after_call`). With no binding after the call,
/// `held_ok` fails; with the binding but no call before it, `stores_ok`
/// fails.
#[test]
fn a_binding_right_after_a_call_names_the_new_value_of_the_slot() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/179_r3rt2_match_through_ref.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let cov = weft_check::proof::coverage(&c);
    let f = cov
        .functions
        .iter()
        .find(|f| f.name == "element_ref_ok")
        .expect("the function");
    assert!(f.proved(), "{:?}", f.first_unproved());
    let bad = cov
        .functions
        .iter()
        .find(|f| f.name == "element_ref")
        .expect("the bad case");
    assert!(!bad.proved(), "`element_ref` has a W0301 error");
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|x| x.facts.name == "element_ref_ok")
        .expect("the component");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let mk = || {
        weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen)
            .expect("the mirrors")
            .swap_remove(0)
    };
    let keys = weft_sema::factgen::stores::fact_keys(comp).expect("the keys");
    // `stores_ok` on the mirror of `one`, with the stores of the IR at its
    // nodes.
    let stores = |one: &mut weft_sema::factgen::embed::Mirrored| {
        one.keys = weft_sema::factgen::stores::node_keys(&keys, one);
        let st = weft_sema::factgen::stores::ir_stores(&prog.program, comp, &one.keys);
        let st = weft_sema::factgen::stores::to_verified(&prog.program, comp, one, &st);
        let m = one.mirror.as_ref().expect("the mirror");
        weft_verified::ir_stores::stores_ok(m, &one.homes, &st)
    };
    let mut one = mk();
    let homes = one.homes.clone();
    let m = one.mirror.as_ref().expect("the mirror");
    assert!(held_ok(m, &homes));
    assert!(stores(&mut one));
    let m = one.mirror.as_ref().expect("the mirror");
    // The copies right after the call: they bind the held reference of the
    // load.
    let held: Vec<usize> = m
        .nodes
        .iter()
        .filter_map(|d| match d.instr {
            EmbedInstr::Load { held, .. } => Some(held),
            _ => None,
        })
        .collect();
    let copies: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| {
            matches!(m.nodes[n].instr, EmbedInstr::Copy { dst, .. } if held.contains(&dst))
                && m.nodes
                    .iter()
                    .any(|d| d.succs.contains(&n) && matches!(d.instr, EmbedInstr::Call { .. }))
        })
        .collect();
    assert_eq!(
        copies.len(),
        2,
        "a copy of the old value and of the argument"
    );
    // Mutation: no binding after the call.
    let mut none = mk();
    if let Ok(b) = none.mirror.as_mut() {
        for &n in &copies {
            b.nodes[n].instr = EmbedInstr::Nop;
            b.nodes[n].uses.clear();
        }
    }
    assert!(
        !held_ok(none.mirror.as_ref().expect("the mirror"), &homes),
        "a load after a call that `held_ok` does not see"
    );
    // Mutation: the binding stays, but no call is before it.
    let calls: Vec<usize> = (0..m.nodes.len())
        .filter(|&t| copies.iter().any(|n| m.nodes[t].succs.contains(n)))
        .collect();
    let mut no_call = mk();
    if let Ok(b) = no_call.mirror.as_mut() {
        for &t in &calls {
            b.nodes[t].instr = EmbedInstr::Nop;
        }
    }
    assert!(
        !stores(&mut no_call),
        "a binding with no store that `stores_ok` does not see"
    );
}

/// Track P, `Retry::remake`: `111_late_capture` `late_ref_valid` runs a
/// closure value that captures `r`, a reference with more places, after a
/// change that invalidates `r` and a new value of `r`. B1m makes the
/// closure value invalid at the change, and the closure value of the
/// mirror holds the references of its make. A closure captures its
/// references by place, so the run reads the new value of `r`. The mirror
/// makes the closure value again right before the run. The new node kills
/// the closure value where the facts do not kill it, but the facts have it
/// valid there (`ir_refine::spec_f_valid`). Without the new make, the
/// mirror is not good. In `late_ref` the change comes after the new value
/// of `r`: the body stays out and the checker gives W0301.
#[test]
fn a_run_of_a_closure_value_makes_it_again() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/111_late_capture.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let body_of = |name: &str| {
        let comp = comps
            .iter()
            .find(|x| x.facts.name == name)
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let graph =
            weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let one = ms.into_iter().next().expect("a body");
        let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
        (one, graph, r)
    };
    let (one, graph, r) = body_of("late_ref_valid");
    let n = one.nodes.len();
    let m = one
        .mirror
        .unwrap_or_else(|e| panic!("`late_ref_valid` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(refines(&graph, &m, &r), "the mirror refines the facts");
    // The new make: a new node after the nodes of the facts.
    let remakes: Vec<usize> = (n..m.nodes.len())
        .filter(|&k| matches!(m.nodes[k].instr, EmbedInstr::MkClosure { .. }))
        .collect();
    assert!(!remakes.is_empty(), "a new make");
    for &k in &remakes {
        let mut bad = body_of("late_ref_valid").0.mirror.expect("the mirror");
        bad.nodes[k].instr = EmbedInstr::Nop;
        bad.nodes[k].kill.clear();
        bad.nodes[k].uses.clear();
        assert!(
            !embed_errors(&bad).is_empty() || !accepts(&bad) || !refines(&graph, &bad, &r),
            "a run with no new make"
        );
    }
    let (bad, bad_graph, bad_r) = body_of("late_ref");
    assert!(
        bad.mirror
            .as_ref()
            .is_err_and(|e| *e == "a closure value that captures a reference with more places")
            || bad
                .mirror
                .as_ref()
                .is_ok_and(|b| !embed_errors(b).is_empty()
                    || !accepts(b)
                    || !refines(&bad_graph, b, &bad_r)),
        "`late_ref` is not proved"
    );
    assert!(c.diags.iter().any(|d| d.code == "W0301"));
}

/// Track P, `Retry::versions`: `132_scope_escape` `replaced` makes the
/// closure value `keep` three times. The make in the scope captures the
/// scope capability `s`, the makes before and after the scope capture
/// nothing. With `merge`, each make captures `s`: the first make comes
/// before `s` and the last make after its end, so that mirror is out. With
/// `versions`, each make with fewer captured references binds a version of
/// its own: a new mirror variable with the facts of `keep`. Each run of
/// `keep` runs the binding that reaches it. Without the version, the run
/// after the scope is not good. A run that two bindings can reach is out.
/// In `reread` the last make goes to a temporary and a copy puts it into
/// `keep`: the copy of a version binds a version of `keep`.
#[test]
fn a_make_with_fewer_captures_binds_a_version_of_its_own() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/132_scope_escape.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let joined = format!(
        "{src}
fn joined(st: &Stats, b: bool) / mut(st), async {{
    let keep = || print(0)
    scope {{ s =>
        if b {{
            keep = || {{ s.spawn(|| st.count += 1); () }}
        }}
        keep()
    }}
}}
fn reread(st: &Stats) / mut(st), async {{
    let keep = || print(0)
    scope {{ s =>
        keep = || {{ s.spawn(|| st.count += 1); () }}
        keep()
    }}
    keep = || print(st.count)
    st.count += 1
    keep()
}}
"
    );
    let c = check_source("t.wf", &joined, Options::from_markers(&joined));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let body_of = |name: &str| {
        let comp = comps
            .iter()
            .find(|x| x.facts.name == name)
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let graph =
            weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let one = ms.into_iter().next().expect("a body");
        let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
        (one, graph, r)
    };
    let (one, graph, r) = body_of("replaced");
    let m = one
        .mirror
        .unwrap_or_else(|e| panic!("`replaced` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(refines(&graph, &m, &r), "the mirror refines the facts");
    // The version: a closure value of the mirror with no variable of the
    // facts, with fewer captured references than another closure value.
    let mapped: BTreeSet<usize> = r.var_of.iter().flatten().copied().collect();
    let versions: Vec<usize> = (0..m.clos.len())
        .filter(|&v| m.clos[v].is_some() && !mapped.contains(&v))
        .collect();
    assert_eq!(versions.len(), 1, "one version: {:?}", m.clos);
    let v = versions[0];
    assert_eq!(
        m.clos[v].as_deref(),
        Some(&[][..]),
        "the version captures nothing"
    );
    // The version has the facts of the closure variable that it splits.
    let runs: Vec<usize> = (0..m.nodes.len())
        .filter(|&k| matches!(m.nodes[k].instr, EmbedInstr::Invoke { clo, .. } if clo == v))
        .collect();
    assert_eq!(runs.len(), 1, "the run after the scope runs the version");
    let k = runs[0];
    let whole = m
        .nodes
        .iter()
        .find_map(|d| match d.instr {
            EmbedInstr::CopyClo { dst, .. } => Some(dst),
            _ => None,
        })
        .expect("the copy into `keep`");
    assert!(m
        .nodes
        .iter()
        .all(|d| d.kill.contains(&v) == d.kill.contains(&whole)
            && d.uses.contains(&v) == d.uses.contains(&whole)
            && d.gen.contains(&v) == d.gen.contains(&whole)));
    // Without the version, the run after the scope is not good: the closure
    // variable of `keep` is unbound there.
    let mut bad = body_of("replaced").0.mirror.expect("the mirror");
    bad.nodes[k].instr = EmbedInstr::Invoke {
        clo: whole,
        args: Vec::new(),
    };
    assert!(!embed_errors(&bad).is_empty() || !accepts(&bad));
    // The copy of a version of the temporary binds a version of `keep`.
    let (one, graph, r) = body_of("reread");
    let m = one
        .mirror
        .unwrap_or_else(|e| panic!("`reread` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(refines(&graph, &m, &r), "the mirror refines the facts");
    let mapped: BTreeSet<usize> = r.var_of.iter().flatten().copied().collect();
    assert!(
        m.nodes.iter().any(|d| matches!(d.instr,
            EmbedInstr::CopyClo { dst, src } if !mapped.contains(&dst) && !mapped.contains(&src))),
        "a copy of a version into a version"
    );
    // A run that the make before the scope and the make in the scope can
    // both reach: the family is wide (its kind covers the captured
    // references of each make), and the mirror passes.
    let (one, graph, r) = body_of("joined");
    let m = one
        .mirror
        .unwrap_or_else(|e| panic!("`joined` is out: {e}"));
    assert!(m.wide.contains(&true), "a wide closure value");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(refines(&graph, &m, &r), "the mirror refines the facts");
    // Each make keeps its own captured references.
    assert!(m.nodes.iter().any(|d| matches!(&d.instr,
        EmbedInstr::MkClosure { caps, .. } if caps.is_empty())));
}

/// The mirror, the `rc` table, the fact graph and the map of the body of
/// component `name` of `src`, or the reason when the body is out.
fn one_mirror(
    src: &str,
    name: &str,
) -> Result<(EmbedBody, EmbedRc, FactGraph, Refinement), &'static str> {
    let c = check_source("t.wf", src, Options::from_markers(src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|x| x.facts.name == name)
        .expect("the component");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let graph = weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let one = ms.into_iter().next().expect("a body");
    let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
    let rc = one.rc;
    one.mirror.map(|m| (m, rc, graph, r))
}

/// A write into the payload of an enum value and borrows into the object
/// of an `Rc` handle (`docs/plan/core-ir.md` 6, "Writes into a variant
/// payload and results through an `Rc` handle as built").
///
/// - `payload`: `o.Some[0] = 7` while `r = &o.Some[0]` lives. The start
///   `Live(t)` of the temporary of the value binds the `N` variable of the
///   variant step as a borrow of the variant place `o.Some`, and a new node
///   right before it starts `t`. Mutation: with no borrow there, the write
///   uses an unbound reference, and the check fails.
/// - `result`: `r = first(&a.items)` for an `Rc` handle `a`. The result has
///   the handle place `a.*` and a group of the object: the `Ret` node is a
///   borrow through the handle. Mutation: with no entry in the `rc` table,
///   the node borrows from a group root, and `rc_ok` fails.
/// - `whole`: `pr = &a.items`, then `r = &pr[0]`. The child groups of the
///   handle place and of the object have different labels, so no `Child`
///   of `pr` fits: the node is a borrow through the handle too. The same
///   mutation.
/// - Each bad case (a new value of the owner before the read of `r`) is
///   W0301, and its mirror does not accept.
#[test]
fn a_write_into_a_payload_and_a_borrow_into_an_rc_object_are_in_the_fragment() {
    let src = "struct Cell2 { items: Vec<u64>, n: u64 }
fn first(v: &Vec<u64>) -> &u64 in v[] { &v[0] }
fn mkrc() -> Rc<Cell2> { Rc.new(Cell2 { items: [1, 2], n: 4 }) }
fn payload(c: bool) {
    let o = Some([1, 2])
    let r = &o.Some[0]
    if c { o.Some[0] = 7 }
    print(r)
}
fn result() {
    let a = mkrc()
    let r = first(&a.items)
    a.n = 5
    print(r)
}
fn whole() {
    let a = mkrc()
    let pr = &a.items
    let r = &pr[0]
    print(r)
}
fn main() { payload(true); result(); whole() }
";
    for name in ["payload", "result", "whole"] {
        let (m, rc, graph, r) =
            one_mirror(src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        assert!(
            refines(&graph, &m, &r),
            "{name}: the mirror refines the facts"
        );
        assert!(rc_ok(&m, &rc), "{name}: B1rc holds");
    }
    // Mutation of `payload`: each borrow of the variant place in turn is a
    // `Nop`. One of them is the binding at `Live(t)`, which the write uses.
    let (m, _, _, _) = one_mirror(src, "payload").expect("in");
    let borrows: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| {
            matches!(
                m.nodes[n].instr,
                EmbedInstr::Borrow { .. } | EmbedInstr::BorrowPath { .. }
            )
        })
        .collect();
    assert!(
        borrows.iter().all(|&n| {
            let mut bad = one_mirror(src, "payload").expect("in").0;
            bad.nodes[n].instr = EmbedInstr::Nop;
            !embed_errors(&bad).is_empty() || !accepts(&bad)
        }),
        "a borrow of the variant place that the mirror does not need"
    );
    // Mutation of `result` and `whole`: no borrow through a handle.
    for name in ["result", "whole"] {
        let (m, mut rc, _, _) = one_mirror(src, name).expect("in");
        assert!(rc.through.iter().any(Option::is_some), "{name}");
        for t in &mut rc.through {
            *t = None;
        }
        assert!(!rc_ok(&m, &rc), "{name}: a borrow from a group root");
    }
    // The bad cases: a new value of the owner while `r` lives.
    let bad = "struct Cell2 { items: Vec<u64>, n: u64 }
fn first(v: &Vec<u64>) -> &u64 in v[] { &v[0] }
fn mkrc() -> Rc<Cell2> { Rc.new(Cell2 { items: [1, 2], n: 4 }) }
fn payload(c: bool) {
    let o = Some([1, 2])
    let r = &o.Some[0]
    if c { o.Some = [5, 6] }
    print(r)
}
fn result() {
    let a = mkrc()
    let r = first(&a.items)
    a = mkrc()
    print(r)
}
fn whole() {
    let a = mkrc()
    let pr = &a.items
    let r = &pr[0]
    a.items = [3]
    print(r)
}
fn main() { payload(true); result(); whole() }
";
    let (_, codes) = mirrors_of(bad);
    assert_eq!(
        codes.iter().filter(|c| *c == "W0301").count(),
        3,
        "{codes:?}"
    );
    for name in ["payload", "result", "whole"] {
        if let Ok((m, rc, _, _)) = one_mirror(bad, name) {
            assert!(
                !embed_errors(&m).is_empty() || !accepts(&m) || !rc_ok(&m, &rc),
                "{name}: the bad mirror holds"
            );
        }
    }
}

/// A call result with a wildcard group of the object of an `Rc` handle
/// (`docs/plan/core-ir.md` 6, "Results through an `Rc` handle at each
/// depth"). The result has the handle place `h.*` and a wildcard group of
/// the object, so `descend` gives it a borrow at each depth below the
/// group. The borrow of the base is a `BorrowPath` through the handle
/// (B1rc), and the handle place is a wildcard group in each variable, so
/// each child group of the loop keeps it. `370_rc_wildcard` `result_below`,
/// `other_part` and `joined` are in.
///
/// - Mutation: with no entry in the `rc` table, the base borrows from a
///   group root, and `rc_ok` fails.
/// - Mutation: the handle place is not a wildcard group. The child group
///   of the loop then does not cover the handle place, and the check of
///   the embedding fails.
/// - The bad cases `new_handle` and `same_part` are W0301, and no mirror
///   of them holds.
#[test]
fn a_result_with_a_wildcard_group_of_an_rc_object_is_a_borrow_through_the_handle() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/370_rc_wildcard.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    for name in ["result_below", "other_part", "joined"] {
        let (m, rc, graph, r) =
            one_mirror(&src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        assert!(
            refines(&graph, &m, &r),
            "{name}: the mirror refines the facts"
        );
        assert!(rc_ok(&m, &rc), "{name}: B1rc holds");
        // A borrow through the handle whose successor is the head of a
        // loop that goes one child group down.
        let base = (0..m.nodes.len())
            .find(|&n| {
                rc.through[n].is_some()
                    && matches!(m.nodes[n].instr, EmbedInstr::BorrowPath { .. })
                    && m.nodes[n].succs.first().is_some_and(|&h| {
                        m.nodes[h].succs[1..]
                            .iter()
                            .any(|&s| matches!(m.nodes[s].instr, EmbedInstr::Child { .. }))
                    })
            })
            .unwrap_or_else(|| panic!("{name}: no descent through the handle"));
        let EmbedInstr::BorrowPath { dst, .. } = m.nodes[base].instr else {
            unreachable!()
        };
        let h = rc.through[base].expect("a handle");
        assert!(
            m.groups[dst].iter().any(|g| g.root == h && g.wild),
            "{name}: the descent keeps the handle place"
        );
        // Mutation: no borrow through a handle.
        let mut cut = one_mirror(&src, name).expect("in").1;
        for t in &mut cut.through {
            *t = None;
        }
        assert!(!rc_ok(&m, &cut), "{name}: a borrow from a group root");
        // Mutation: the handle place is not a wildcard group.
        let mut narrow = one_mirror(&src, name).expect("in").0;
        for g in narrow.groups.iter_mut().flatten() {
            if g.root == h && !g.path.is_empty() {
                g.wild = false;
            }
        }
        assert!(
            !embed_errors(&narrow).is_empty() || !accepts(&narrow),
            "{name}: the loop with a handle place that is not a wildcard group"
        );
    }
    let (_, codes) = mirrors_of(&src);
    assert_eq!(
        codes.iter().filter(|c| *c == "W0301").count(),
        2,
        "{codes:?}"
    );
    for name in ["new_handle", "same_part"] {
        if let Ok((m, rc, _, _)) = one_mirror(&src, name) {
            assert!(
                !embed_errors(&m).is_empty() || !accepts(&m) || !rc_ok(&m, &rc),
                "{name}: the bad mirror holds"
            );
        }
    }
}

/// A captured reference that a closure body or a clause body gives a new
/// value (`docs/plan/core-ir.md` 6, "New values of a captured reference in
/// another body as built").
///
/// - `closure`: `r2 = r`, then `apply(|| { let y = ..; r = &y[0] })`. The
///   facts give `r` the places of the closure body too, so the copy into
///   `r2` has fewer places than `r`. The body reads a version of `r` with
///   the groups of its bindings in the body.
/// - `clause`: the same with a clause of a local handler.
/// - `captured`: the closure value captures `r` with one group, not with
///   the places of the closure body.
/// - `again`: a new value of `r` in the body after the call, then a read.
/// - Mutation of `closure`: a read of the version after the call. The
///   other body can give `r` a value there, so the version is unbound and
///   the check of the embedding fails.
/// - Mutation of `closure`: the version with one more group (a group of
///   another local). The copy into `r2` then does not cover the groups of
///   its source.
/// - Each bad case (a read of `r` after the other body gives it a new
///   value) is W0301.
#[test]
fn a_new_value_of_a_captured_reference_in_another_body_is_in_the_fragment() {
    let head = "fn apply(f: fn()) { f() }
effect Tick { fn tick() }
";
    let src = format!(
        "{head}fn closure() {{
    let v = [1, 2]
    let r = &v[0]
    let r2 = r
    apply(|| {{ {{ let y = [7, 8]
    r = &y[0] }} }})
    print(r2)
}}
fn clause() {{
    let v = [1, 2]
    let r = &v[0]
    let r2 = r
    handle Tick {{ fn tick() {{ {{ let y = [7, 8]
    r = &y[0] }}
    resume(()) }} }} in {{ tick() }}
    print(r2)
}}
fn captured() {{
    let v = [1, 2]
    let r = &v[0]
    apply(|| {{ {{ let y = [7, 8]
    r = &y[0] }} }})
}}
fn again() {{
    let k = 4
    let v = [1, 2]
    let r = &v[0]
    apply(|| {{ {{ let y = [7, 8]
    r = &y[0] }} }})
    r = &k
    print(r)
}}
fn main() {{ closure(); clause(); captured(); again() }}
"
    );
    let (_, codes) = mirrors_of(&src);
    assert!(codes.is_empty(), "{codes:?}");
    for name in ["closure", "clause", "captured", "again"] {
        let (m, rc, graph, r) =
            one_mirror(&src, name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        assert!(
            refines(&graph, &m, &r),
            "{name}: the mirror refines the facts"
        );
        assert!(rc_ok(&m, &rc), "{name}");
    }
    // The version: the reference variable that the copy into `r2` reads.
    let (m, _, _, r) = one_mirror(&src, "closure").expect("in");
    let mapped: BTreeSet<usize> = r.var_of.iter().flatten().copied().collect();
    let (copy, w) = (0..m.nodes.len())
        .find_map(|n| match m.nodes[n].instr {
            EmbedInstr::Copy { src, .. } if !mapped.contains(&src) => Some((n, src)),
            _ => None,
        })
        .expect("a copy of the version");
    // The read of `r2`: a call with one argument, after the call of `apply`.
    let read = (0..m.nodes.len())
        .rev()
        .find(|&n| matches!(&m.nodes[n].instr, EmbedInstr::Call { args } if args.len() == 1 && args[0].0 != w))
        .expect("the read of r2");
    let mut bad = one_mirror(&src, "closure").expect("in").0;
    bad.nodes[read].instr = EmbedInstr::Call {
        args: vec![(w, false)],
    };
    bad.nodes[read].uses.push(w);
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { var, .. } if *var == w)),
        "a read of the version after the call: {:?}",
        embed_errors(&bad)
    );
    // The version with one more group: a group of another local, as the
    // facts give `r` the places of the closure body.
    let mut bad = one_mirror(&src, "closure").expect("in").0;
    let g = bad.groups[w].first().expect("a group of the version");
    let other = EmbedGroup {
        root: (g.root + 1) % bad.nl,
        path: Vec::new(),
        wild: false,
    };
    bad.groups[w].push(other);
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Group { node } if *node == copy)),
        "a copy of the version with more groups: {:?}",
        embed_errors(&bad)
    );
    // The bad cases: a read of `r` after the other body gives it a value.
    let bad = format!(
        "{head}fn closure() {{
    let v = [1, 2]
    let r = &v[0]
    apply(|| {{ {{ let y = [7, 8]
    r = &y[0] }} }})
    print(r)
}}
fn clause() {{
    let v = [1, 2]
    let r = &v[0]
    handle Tick {{ fn tick() {{ {{ let y = [7, 8]
    r = &y[0] }}
    resume(()) }} }} in {{ tick() }}
    print(r)
}}
fn main() {{ closure(); clause() }}
"
    );
    let (_, codes) = mirrors_of(&bad);
    assert_eq!(
        codes.iter().filter(|c| *c == "W0301").count(),
        2,
        "{codes:?}"
    );
    for name in ["closure", "clause"] {
        if let Ok((m, rc, _, _)) = one_mirror(&bad, name) {
            assert!(
                !embed_errors(&m).is_empty() || !accepts(&m) || !rc_ok(&m, &rc),
                "{name}: the bad mirror holds"
            );
        }
    }
}

/// Two captured references that one clause body gives new values
/// (`split_rebinds` for each of them). The facts do not kill them at the
/// `perform`, so only the new node after the `perform` ends each version. Mutation: a read of either version after the
/// call is `Unbound`.
#[test]
fn each_version_of_two_rebound_references_ends_after_the_run() {
    let src = "effect Tick { fn tick() }
fn two() {
    let v = [1, 2]
    let w = [3, 4]
    let r = &v[0]
    let q = &w[0]
    let r2 = r
    let q2 = q
    handle Tick { fn tick() { { let y = [7, 8]
    r = &y[0]
    q = &y[1] }
    resume(()) } } in { tick() }
    print(r2)
    print(q2)
}
fn main() { two() }
";
    let (_, codes) = mirrors_of(src);
    assert!(codes.is_empty(), "{codes:?}");
    let (m, rc, graph, r) = one_mirror(src, "two").unwrap_or_else(|e| panic!("`two` is out: {e}"));
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(refines(&graph, &m, &r));
    assert!(rc_ok(&m, &rc));
    let mapped: BTreeSet<usize> = r.var_of.iter().flatten().copied().collect();
    let versions: Vec<usize> = m
        .nodes
        .iter()
        .filter_map(|d| match d.instr {
            EmbedInstr::Copy { src, .. } if !mapped.contains(&src) => Some(src),
            _ => None,
        })
        .collect();
    assert_eq!(versions.len(), 2, "two versions: {versions:?}");
    // The last read: the call with one argument at the end of the body.
    let read = (0..m.nodes.len())
        .rev()
        .find(|&n| {
            matches!(&m.nodes[n].instr, EmbedInstr::Call { args }
                if args.len() == 1 && !versions.contains(&args[0].0))
        })
        .expect("a read after the call");
    for &w in &versions {
        let mut bad = one_mirror(src, "two").expect("in").0;
        bad.nodes[read].instr = EmbedInstr::Call {
            args: vec![(w, false)],
        };
        bad.nodes[read].uses.push(w);
        assert!(
            embed_errors(&bad)
                .iter()
                .any(|e| matches!(e, EmbedError::Unbound { var, .. } if *var == w)),
            "a read of version {w} after the call: {:?}",
            embed_errors(&bad)
        );
    }
}

/// A closure body that gives a captured closure value a new value
/// (`x3 = x1` in the closure of `twice`): the facts rebind `x3` at the
/// `Ret` node of the call, and they use the old value there. Nothing runs at
/// the `Ret` node, so its instruction does not read the old value: the
/// mirror ends `x3` there, and the check of the embedding holds. Mutation:
/// with a read of `x3` at that node, the mirror reads a variable that the
/// node ends (`Unbound`).
#[test]
fn a_closure_value_that_a_closure_body_rebinds_ends_at_the_ret_node() {
    let src = "fn twice(f: fn()) { f(); f() }
fn main() {
    let v = [1, 2]
    let x1 = || print(v[0])
    let x3: fn() = || print(0)
    twice(|| { x3 = x1 })
    x1()
}
";
    let (comps, codes) = mirrors_of(src);
    assert!(codes.is_empty(), "{codes:?}");
    let (_, bodies) = comps
        .into_iter()
        .find(|c| c.0 == "main")
        .expect("the component `main`");
    let m = bodies
        .into_iter()
        .next()
        .and_then(|b| b.1.ok())
        .expect("a mirror of `main`");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    let (n, c) = (0..m.nodes.len())
        .find_map(|n| {
            let d = &m.nodes[n];
            d.kill
                .iter()
                .find(|&&c| m.clos[c].is_some() && d.uses.contains(&c))
                .map(|&c| (n, c))
        })
        .expect("a node that uses and ends a closure value");
    let mut bad = m;
    bad.nodes[n].instr = EmbedInstr::CallClo {
        args: Vec::new(),
        clos: vec![c],
    };
    assert!(!embed_errors(&bad).is_empty());
}

/// A closure body or a clause body that reads a captured reference and then
/// gives it a new value (`let q = s; s = &z[0]` in the body): the facts
/// rebind `s` in the body, but the first read of `s` reads the value of the
/// maker. The mirror binds `s` at the entry of the body, as a parameter, and
/// the check of the embedding holds. Each case runs the body in another
/// way: through a `fn` parameter, directly, through a `fn` value in a local,
/// and as the clause of a handler. Mutation: with no parameter for `s`, the
/// read is an `Unbound` error.
#[test]
fn a_captured_reference_that_a_body_reads_and_then_rebinds_is_a_parameter() {
    let cases = [
        "fn once<T>(f: fn() -> T) -> T { f() }
fn main() {
    let u = [1, 2]
    let z = [3, 4]
    let s = &u[0]
    let r = once(|| { let q = s; s = &z[0]; q })
    print(r)
}
",
        "fn main() {
    let u = [1, 2]
    let z = [3, 4]
    let s = &u[0]
    let c = || { let q = s; s = &z[0]; q }
    let r = c()
    print(r)
}
",
        "fn once<T>(f: fn() -> T) -> T { f() }
fn main() {
    let u = [1, 2]
    let z = [3, 4]
    let s = &u[0]
    let f = || { let q = s; s = &z[0]; q }
    let r = once(f)
    print(r)
}
",
        "effect Log { fn log(msg: i32) }
fn work() / Log { log(1) }
fn main() {
    let u = [1, 2]
    let z = [3, 4]
    let s = &u[0]
    handle Log { fn log(msg) { print(s); s = &z[0]; resume(()) } }
    in work()
    print(s)
}
",
    ];
    for src in cases {
        let (comps, codes) = mirrors_of(src);
        assert!(codes.is_empty(), "{codes:?}");
        let (_, bodies) = comps
            .into_iter()
            .find(|c| c.0 == "main")
            .expect("the component `main`");
        let m = bodies
            .into_iter()
            .nth(1)
            .and_then(|b| b.1.ok())
            .unwrap_or_else(|| panic!("a mirror of the body in {src}"));
        assert!(embed_errors(&m).is_empty(), "{src}: {:?}", embed_errors(&m));
        assert!(accepts(&m), "{src}");
        // The parameter that a node reads and a later node binds.
        let v = m
            .params
            .iter()
            .copied()
            .find(|&v| {
                m.nodes.iter().any(|d| used(&d.instr).contains(&v))
                    && m.nodes.iter().skip(1).any(|d| d.kill.contains(&v))
            })
            .unwrap_or_else(|| panic!("a parameter that the body rebinds in {src}"));
        let mut bad = m;
        bad.params.retain(|&w| w != v);
        assert!(
            embed_errors(&bad)
                .iter()
                .any(|e| matches!(e, EmbedError::Unbound { var, .. } if *var == v)),
            "{src}: {:?}",
            embed_errors(&bad)
        );
    }
}

/// A closure body that gives a captured reference a new value, and a maker
/// that reads the reference after the call (`twice(|| { s = &z[0] });
/// print(s)`). The facts use the old value of `s` at the `Ret` node of the
/// call and rebind `s` there. No code runs at the `Ret` node, so the mirror
/// does not read `s` there: the node binds `s` (`frame_binds`), and the
/// check of the embedding of the maker holds. Each case runs the body in
/// another way: through a `fn` parameter (`twice`, `once`), through a `fn`
/// value in a local, and directly. Mutation: with no binding at the `Ret`
/// node, the read of `s` after the call is an `Unbound` error.
#[test]
fn a_captured_reference_that_a_run_rebinds_is_bound_at_the_ret_node() {
    let head = "fn once<T>(f: fn() -> T) -> T { f() }
fn twice(f: fn()) { f(); f() }
fn main() {
    let u = [1, 2]
    let z = [3, 4]
    let s = &u[0]
";
    let runs = [
        "    twice(|| { s = &z[0] })\n",
        "    once(|| { s = &z[0] })\n",
        "    let f = || { s = &z[0] }\n    once(f)\n",
        "    twice(|| { print(s); s = &z[0] })\n",
        "    let c = || { s = &z[0] }\n    c()\n",
    ];
    for run in runs {
        let src = format!("{head}{run}    print(s)\n}}\n");
        let (comps, codes) = mirrors_of(&src);
        assert!(codes.is_empty(), "{codes:?}");
        let (_, bodies) = comps
            .into_iter()
            .find(|c| c.0 == "main")
            .expect("the component `main`");
        let m = bodies
            .into_iter()
            .next()
            .and_then(|b| b.1.ok())
            .unwrap_or_else(|| panic!("a mirror of the maker in {src}"));
        assert!(embed_errors(&m).is_empty(), "{src}: {:?}", embed_errors(&m));
        assert!(accepts(&m), "{src}");
        // The node right after a run of the closure value that binds a
        // reference: the `Ret` node of the call.
        let runs_clo =
            |i: &EmbedInstr| matches!(i, EmbedInstr::Invoke { .. } | EmbedInstr::CallClo { .. });
        let (r, v) = m
            .nodes
            .iter()
            .filter(|d| runs_clo(&d.instr))
            .flat_map(|d| d.succs.iter().copied())
            .find_map(|s| m.nodes.get(s).and_then(|d| bound(&d.instr)).map(|v| (s, v)))
            .unwrap_or_else(|| panic!("a binding at the `Ret` node in {src}"));
        let mut bad = m;
        bad.nodes[r].instr = EmbedInstr::Nop;
        assert!(
            embed_errors(&bad)
                .iter()
                .any(|e| matches!(e, EmbedError::Unbound { var, .. } if *var == v)),
            "{src}: {:?}",
            embed_errors(&bad)
        );
    }
}

/// A task that gives back a reference or a closure value (`task_binds`,
/// `task_ret_instr`). In `refret`, `h.join()` gives back the reference `r`
/// that the task captures. The mirror copies the task closure into the
/// handle at the spawn (`CopyClo`), and the join is an `InvokeRet` of the
/// handle: its result is below the captured reference, so a change of `v`
/// makes it invalid. In `cloret`, the join gives back the closure value `f`:
/// the mirror copies the handle into the result. Mutation: with an `Invoke`
/// with no result in place of the `InvokeRet`, or with no copy of a closure
/// value, the check fails. In `refbad` and `clobad`, a push after the join
/// invalidates the result: the checker rejects the bodies (W0301) and the
/// bodies have no proof.
#[test]
fn a_task_gives_back_a_reference_or_a_closure_value() {
    let src = "fn refret(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x = scope { s => let h = s.spawn(|| r); h.join() }
    print(x)
}
fn cloret(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let f = || print(r)
    let g = scope { s => let h = s.spawn(|| f); h.join() }
    g()
}
fn refbad(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x = scope { s => let h = s.spawn(|| r); h.join() }
    v.push(9)
    print(x)
}
fn clobad(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let f = || print(r)
    let g = scope { s => let h = s.spawn(|| f); h.join() }
    v.push(9)
    g()
}
fn main() {}
";
    let body = |name: &str| {
        mirrors_of(src)
            .0
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    let r = body("refret").unwrap_or_else(|e| panic!("`refret` is out: {e}"));
    assert!(embed_errors(&r).is_empty(), "{:?}", embed_errors(&r));
    assert!(accepts(&r), "{r:?}");
    let runs: Vec<usize> = (0..r.nodes.len())
        .filter(|&n| matches!(r.nodes[n].instr, EmbedInstr::InvokeRet { .. }))
        .collect();
    assert_eq!(runs.len(), 1, "{r:?}");
    let mut cut = body("refret").expect("in");
    for &n in &runs {
        if let EmbedInstr::InvokeRet { clo, .. } = cut.nodes[n].instr {
            cut.nodes[n].instr = EmbedInstr::Invoke { clo, args: vec![] };
        }
    }
    assert!(
        !embed_errors(&cut).is_empty() || !accepts(&cut),
        "a run with no result"
    );
    let g = body("cloret").unwrap_or_else(|e| panic!("`cloret` is out: {e}"));
    assert!(embed_errors(&g).is_empty(), "{:?}", embed_errors(&g));
    assert!(accepts(&g), "{g:?}");
    let copies: Vec<usize> = (0..g.nodes.len())
        .filter(|&n| matches!(g.nodes[n].instr, EmbedInstr::CopyClo { .. }))
        .collect();
    assert!(!copies.is_empty(), "{g:?}");
    let mut cut = body("cloret").expect("in");
    for &n in &copies {
        cut.nodes[n].instr = EmbedInstr::Nop;
    }
    assert!(
        !embed_errors(&cut).is_empty() || !accepts(&cut),
        "no copy of the closure value"
    );
    for name in ["refbad", "clobad"] {
        if let Ok(b) = body(name) {
            assert!(
                !embed_errors(&b).is_empty() || !accepts(&b),
                "`{name}` has a proof: {b:?}"
            );
        }
    }
    let codes = mirrors_of(src).1;
    assert!(
        codes.iter().filter(|c| *c == "W0301").count() >= 2,
        "{codes:?}"
    );
}

/// A struct with two closure values, and a copy of each field
/// (`nested_fn_values` g267, g3687, g3738, g4522). The facts are field
/// sensitive: `a` points only into `first` and `b` only into `m`. The
/// mirror makes the struct one closure value with the captures of both
/// fields (`JoinClo`), and a copy of a field copies all of them. So a free
/// or a change of `first` invalidates `b` in the mirror, but not in the
/// facts. The mirror states the larger change for the copies of the join
/// (`joined_copy_gens`) and holds when no node reads such a copy after it.
///
/// - `ends`: the frees at the end invalidate the copies. The body is in
///   (before, the check of the embedding failed with `Gen` errors).
/// - `after`: a run of `b` after a change of `first`. The checker accepts
///   it, but the mirror with the larger change does not: the body is out
///   with a reason, and it is not a disagreement.
/// - `bad`: a run of `a` after a change of `first` (W0301).
///
/// Mutation: with no larger change, `ends` has `Gen` errors.
#[test]
fn a_copy_of_a_field_of_a_struct_of_closure_values_is_in_the_fragment() {
    let src = "struct P { a: fn(), b: fn() -> fn() }
fn ends() {
    let m = [1]
    let first = [3]
    let old = &first[0]
    let x1 = || print(old)
    let P(x3, x4) = P { a: x1, b: || || { m.push(7)
        print(m.len()) } }
    x3()
}
fn after() {
    let m = [1]
    let first = [3]
    let old = &first[0]
    let P(x3, x4) = P { a: || print(old), b: || || m.push(7) }
    first.push(4)
    let y = x4()
    y()
}
fn bad() {
    let m = [1]
    let first = [3]
    let old = &first[0]
    let P(x3, x4) = P { a: || print(old), b: || || m.push(7) }
    first.push(4)
    x3()   //~ W0301
}
fn main() {}
";
    let (comps, codes) = mirrors_of(src);
    assert_eq!(codes, vec!["W0301".to_string()]);
    let first = |name: &str| -> &Result<EmbedBody, &'static str> {
        &comps
            .iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1[0]
            .1
    };
    let m = first("ends").as_ref().expect("`ends` is in the fragment");
    assert!(embed_errors(m).is_empty(), "{:?}", embed_errors(m));
    assert!(accepts(m));
    assert!(
        m.nodes
            .iter()
            .any(|d| matches!(d.instr, EmbedInstr::JoinClo { .. })),
        "{m:?}"
    );
    assert_eq!(
        first("after").as_ref().err(),
        Some(&"a copy of a part of a value with more closure values")
    );
    if let Ok(m) = first("bad") {
        assert!(embed_errors(m).is_empty(), "{:?}", embed_errors(m));
        assert!(!accepts(m));
    }
}

/// A closure body or a task gives a captured closure variable a new value
/// (`carrier_values`: 101 bodies of "a kill that is not a binding or the
/// end of a version"). The facts kill `x` at the run (the `Main` node of
/// the `spawn`, or the `Ret` node of `apply`), and a later node runs `x`.
/// A new node right after the run makes `x` again, with a new borrow of
/// each group of the places of `x` (`foreign_clo_binds`). The first maker
/// of `x` captures the new borrows too, so all makers have one list.
///
/// `spawnset` and `applyset` are in. With no new make (a `Nop`), the run
/// of `x` reads an unbound variable, and the check fails. In `spawnbad`
/// and `applybad`, the new value captures `r`, and a change of `v` after
/// the run invalidates it: the checker rejects them (W0301), and they have
/// no proof.
///
/// `nested`: an aggregate of an aggregate of a closure with no captures
/// (`Some(G { x: || print(0) })`) into a closure value is a closure value
/// with no captures (`closure_temp`, `Retry::clo_aggs`).
#[test]
fn a_closure_value_that_another_body_gives_a_new_value_is_made_again() {
    let src = "struct G<T> { x: T }
fn apply(f: fn()) { f() }
fn spawnset(c: bool) {
    let v = [1, 2]
    let x: fn() = || print(0)
    scope { s => s.spawn(|| { x = || print(v[0]) }); () }
    x()
}
fn applyset(c: bool) {
    let v = [1, 2]
    let x: fn() = || print(0)
    apply(|| { x = || print(v[0]) })
    v.push(3)
    x()
}
fn spawnbad(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x: fn() = || print(0)
    scope { s => s.spawn(|| { x = || print(r) }); () }
    v.push(9)
    x()
}
fn applybad(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x: fn() = || print(0)
    apply(|| { x = || print(r) })
    v.clear()
    x()
}
fn nested(c: bool) {
    let v = [1, 2]
    let f = || print(v[0])
    let o: Option<G<fn()>> = Some(G { x: || print(0) })
    if c { o = Some(G { x: f }) }
    let g = match o { Some(q) => q, None => G { x: || print(0) } }
    let h = g.x
    h()
}
fn main() {}
";
    let body = |name: &str| {
        mirrors_of(src)
            .0
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .expect("a body")
            .1
    };
    for name in ["spawnset", "applyset"] {
        let m = body(name).unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}: {m:?}");
        // The new makes: a `MkClosure` of a closure value that a run at
        // most two nodes before it gets (the new borrows of its captured
        // references do not count).
        let pred = |k: usize| -> Vec<usize> {
            let mut out = Vec::new();
            let mut work = vec![k];
            while let Some(x) = work.pop() {
                for q in (0..m.nodes.len()).filter(|&q| m.nodes[q].succs.contains(&x)) {
                    if matches!(m.nodes[q].instr, EmbedInstr::Borrow { .. }) {
                        work.push(q);
                    } else if !out.contains(&q) {
                        out.push(q);
                    }
                }
            }
            out
        };
        let made: Vec<usize> = (0..m.nodes.len())
            .filter(|&k| {
                let EmbedInstr::MkClosure { clo, .. } = m.nodes[k].instr else {
                    return false;
                };
                let runs = |q: usize| {
                    matches!(&m.nodes[q].instr, EmbedInstr::CallClo { clos, .. } if clos.contains(&clo))
                };
                pred(k)
                    .into_iter()
                    .any(|q| runs(q) || pred(q).into_iter().any(runs))
            })
            .collect();
        assert!(!made.is_empty(), "{name}: no new make: {m:?}");
        let mut cut = body(name).expect("in");
        for &k in &made {
            cut.nodes[k].instr = EmbedInstr::Nop;
        }
        assert!(
            !embed_errors(&cut).is_empty() || !accepts(&cut),
            "{name}: no new make"
        );
    }
    let n = body("nested").unwrap_or_else(|e| panic!("`nested` is out: {e}"));
    assert!(embed_errors(&n).is_empty(), "{:?}", embed_errors(&n));
    assert!(accepts(&n), "{n:?}");
    for name in ["spawnbad", "applybad"] {
        if let Ok(b) = body(name) {
            assert!(
                !embed_errors(&b).is_empty() || !accepts(&b),
                "`{name}` has a proof: {b:?}"
            );
        }
    }
    let codes = mirrors_of(src).1;
    assert!(
        codes.iter().filter(|c| *c == "W0301").count() >= 2,
        "{codes:?}"
    );
}

/// More glue for closure values and references that other bodies give a
/// value (`carrier_values`). Each good body is in, and the check of its
/// mirror holds:
///
/// - `retcall`: the `Ret` node of `apply` is a plain `Call` (the closure
///   captures a reference `y`, the result of a call). The closure body
///   gives `w` a new value, and a new node after the `Ret` node makes `w`
///   again (`foreign_clo_binds`).
/// - `merged`: the makers of the family of `x` capture other references,
///   so each maker captures all of them (`Retry::merge`). The first maker
///   runs before the borrow of `v`: a new node right before it does that
///   borrow again (`bind_merged_caps`).
/// - `moved`: `f = || w` captures the closure value `w` and no other
///   variable: it holds `w` (`JoinClo`). The closure body copies its
///   `ByMove` capture: the source is the variable `E(c, k)`
///   (`part_srcs`).
/// - `refset`: the closure body gives the `Rc` handle `h` a new value (a
///   reference of the mirror: the handle of a value of a call): a new node
///   after the `Ret` node borrows each group of the places of `h`
///   (`foreign_ref_binds`).
/// - `kept2`: a run of `f` gets the kept value `y`, and `y` keeps `x`: the
///   run gets `x` too (`kept_runs_add`).
/// - `taskkept`: the `join` of a task that keeps `y` gets `y` too: a new
///   closure value holds the handle and `y`, and the run of it gives the
///   result (`kept_task_rets`).
/// - `partcopy`: the closure body copies a kept closure value `x` that it
///   does not make: a maker that captures its references
///   (`fn_value_copy`).
///
/// A mutation of each new node (a `Nop`), or of the new instruction, must
/// fail the check. The bad bodies change `v` after the reference `r` goes
/// into the value: the checker rejects them (W0301), and they have no
/// proof.
#[test]
fn values_that_other_bodies_give_are_in_the_fragment() {
    let src = "struct G<T> { x: T }
fn apply(f: fn()) { f() }
fn mk_o<T>(x: T) -> Option<T> { Some(x) }
fn call0<T>(f: fn() -> T) -> T { f() }
fn mk_g<T>(x: T) -> G<T> { G { x: x } }
fn mk_t<T>(x: T) -> (T, u64) { (x, 1) }
fn un_t<T>(p: (T, u64)) -> T { p.0 }
fn retcall(c: bool) {
    let v = [1, 2]
    let x = || print(v[0])
    let t = || x
    let y = t()
    let w: Vec<fn()> = [|| print(0)]
    apply(|| { w = [y] })
    let z = w[0]
    z()
}
fn retcallbad(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x = || print(r)
    let t = || x
    let y = t()
    let w: Vec<fn()> = [|| print(0)]
    apply(|| { w = [y] })
    v.push(9)
    let z = w[0]
    z()
}
fn merged(c: bool) {
    let v = [1, 2]
    let x: fn() = || print(0)
    if c { x = || print(v[0]) }
    let o = mk_o(x)
    let y = match o { Some(q) => q, None => || print(0) }
    apply(y)
}
fn mergedbad(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x: fn() = || print(0)
    if c { x = || print(r) }
    let o = mk_o(x)
    v.push(9)
    let y = match o { Some(q) => q, None => || print(0) }
    apply(y)
}
fn moved(c: bool) {
    let v = [1, 2]
    let x = || print(v[0])
    let w = [x]
    let f = || w
    let u = f()
    let z = u[0]
    z()
}
fn refset(v: &Vec<u64>) {
    let x = || print(v[0])
    let t = mk_t(Rc.new(mk_g(x)))
    let h: Rc<G<fn()>> = Rc.new(G { x: || print(0) })
    apply(|| { h = un_t(t) })
    let y = h.clone().x
    y()
}
fn refsetbad(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x = || print(r)
    let t = mk_t(Rc.new(mk_g(x)))
    let h: Rc<G<fn()>> = Rc.new(G { x: || print(0) })
    apply(|| { h = un_t(t) })
    v.push(9)
    let y = h.clone().x
    y()
}
fn kept2(c: bool) {
    let v = [1, 2]
    let x = || print(v[0])
    let y = scope { s => let h = s.spawn(|| x); h.join() }
    let f = || y
    let g = call0(f)
    g()
}
fn taskkept(c: bool) {
    let v = [1, 2]
    let x = || print(v[0])
    let o = G { x: x }
    let y: G<fn()> = G { x: || print(0) }
    scope { s => let h = s.spawn(|| { y = o }); h.join() }
    let f = || y
    let p = scope { s => let h = s.spawn(f); h.join() }
    let z = p.x
    z()
}
fn taskkeptbad(c: bool) {
    let v = [1, 2]
    let r = &v[0]
    let x = || print(r)
    let o = G { x: x }
    let y: G<fn()> = G { x: || print(0) }
    scope { s => let h = s.spawn(|| { y = o }); h.join() }
    let f = || y
    let p = scope { s => let h = s.spawn(f); h.join() }
    v.push(9)
    let z = p.x
    z()
}
fn partcopy(c: bool) {
    let v = [1, 2]
    let x = || print(v[0])
    let y: fn() = || print(0)
    apply(|| { y = match c { true => x, false => || print(0) } })
    y()
}
fn main() {}
";
    let (all, codes) = mirrors_of(src);
    // A fresh copy of the mirrors of a component (a mutation changes one).
    let fresh = |name: &str| -> Vec<(usize, EmbedBody)> {
        mirrors_of(src)
            .0
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .map(|(n, m)| (n, m.unwrap_or_else(|e| panic!("`{name}` is out: {e}"))))
            .collect()
    };
    let holds = |m: &EmbedBody| embed_errors(m).is_empty() && accepts(m);
    for name in [
        "retcall", "merged", "moved", "refset", "kept2", "taskkept", "partcopy",
    ] {
        for (k, (_, m)) in fresh(name).iter().enumerate() {
            assert!(
                embed_errors(m).is_empty(),
                "{name} {k}: {:?}",
                embed_errors(m)
            );
            assert!(accepts(m), "{name} {k}: {m:?}");
        }
    }
    // The new nodes of the entry body (the nodes after the fact nodes) of
    // `retcall`, `merged`, `refset` and `taskkept`: each one with an
    // instruction of `kind` is a `Nop` in the mutation.
    let new_nodes = |name: &str, kind: &dyn Fn(&EmbedInstr) -> bool| {
        let (n, m) = fresh(name).into_iter().next().expect("a body");
        let at: Vec<usize> = (n..m.nodes.len())
            .filter(|&k| kind(&m.nodes[k].instr))
            .collect();
        assert!(!at.is_empty(), "{name}: no new node: {m:?}");
        let mut cut = m;
        for &k in &at {
            cut.nodes[k].instr = EmbedInstr::Nop;
        }
        assert!(!holds(&cut), "{name}: the mutation holds");
    };
    new_nodes("retcall", &|i| matches!(i, EmbedInstr::MkClosure { .. }));
    new_nodes("merged", &|i| matches!(i, EmbedInstr::Borrow { .. }));
    new_nodes("refset", &|i| {
        matches!(i, EmbedInstr::Borrow { .. } | EmbedInstr::BorrowPath { .. })
    });
    new_nodes("taskkept", &|i| matches!(i, EmbedInstr::JoinClo { .. }));
    // `moved`: the `JoinClo` of `f` in the entry body, and the copy of the
    // capture in the closure body of `f`.
    let mut found = (false, false);
    for (k, (_, m)) in fresh("moved").into_iter().enumerate() {
        for at in 0..m.nodes.len() {
            let join = matches!(m.nodes[at].instr, EmbedInstr::JoinClo { .. });
            let copy = k > 0 && matches!(m.nodes[at].instr, EmbedInstr::Copy { .. });
            if !(join || copy) {
                continue;
            }
            found.0 |= join;
            found.1 |= copy;
            let mut cut = fresh("moved").into_iter().nth(k).expect("a body").1;
            cut.nodes[at].instr = EmbedInstr::Nop;
            assert!(!holds(&cut), "moved {k}: a `Nop` at {at} holds");
        }
    }
    assert_eq!(found, (true, true), "moved: no join or no copy");
    // `partcopy`: the maker of the copy of `x` in the closure body of
    // `apply` captures the references of `x`; with none, the kinds differ.
    let mut cut_any = false;
    for (k, (_, m)) in fresh("partcopy").into_iter().enumerate().skip(1) {
        for at in 0..m.nodes.len() {
            let EmbedInstr::MkClosure { caps, .. } = &m.nodes[at].instr else {
                continue;
            };
            if caps.is_empty() || !m.params.iter().any(|p| caps.iter().any(|c| c.0 == *p)) {
                continue;
            }
            let mut cut = fresh("partcopy").into_iter().nth(k).expect("a body").1;
            if let EmbedInstr::MkClosure { caps, .. } = &mut cut.nodes[at].instr {
                caps.clear();
            }
            assert!(!holds(&cut), "partcopy {k}: a maker with no captures holds");
            cut_any = true;
        }
    }
    assert!(cut_any, "partcopy: no maker of a copy");
    // The entry body of each bad body has no proof.
    for name in ["retcallbad", "mergedbad", "refsetbad", "taskkeptbad"] {
        let comp = &all.iter().find(|c| c.0 == name).expect("a component").1;
        if let Some((_, Ok(b))) = comp.first() {
            assert!(!holds(b), "`{name}` has a proof: {b:?}");
        }
    }
    assert!(
        codes.iter().filter(|c| *c == "W0301").count() >= 4,
        "{codes:?}"
    );
}

/// Track P, the last bodies of the carried value gap (`carrier_values`):
/// each body below is a seed of that gap. Each retry of the glue
/// (`retry_stages`) that it needs is named here.
///
/// - `refs`: a closure value captures a closure value and a reference
///   (`Retry::clo_refs`): the mirror makes the closure value of the
///   reference again and joins it with the held value.
/// - `rets`: a task gives back an `Option<fn()>` (`Retry::clo_rets`).
/// - `tasks`: a task runs a function value that a closure gives back
///   (`Retry::fn_tasks`).
/// - `moved`: a binding copies a value that moved into a tuple
///   (`Retry::moved_parts`).
/// - `unmade`: a closure value with no maker in the body
///   (`Retry::unmade`).
/// - `values`: a value of a group with more than one family
///   (`Retry::values`).
///
/// The mirror of each body must pass the embedding check and `accepts`.
#[test]
fn the_last_carried_values_are_in_the_fragment() {
    let src = r#"effect E4 { fn op5() }
struct G<T> { x: T }
struct Cell2 { items: Vec<u64>, n: u64 }
struct Own { a: Vec<u64>, b: Vec<u64> }
linear struct Tx { id: u64 }
    on abort = rollback
fn rollback(t: Tx) { let Tx(i) = t }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn show(x: &u64) { print(x) }
fn give(v: Vec<u64>) { }
fn apply(f: fn()) { f() }
fn twice(f: fn()) { f(); f() }
fn id<T>(x: T) -> T { x }
fn mk_g<T>(x: T) -> G<T> { G { x: x } }
fn un_g<T>(g: G<T>) -> T { g.x }
fn mk_o<T>(x: T) -> Option<T> { Some(x) }
fn or<T>(o: Option<T>, d: T) -> T { match o { Some(q) => q, None => d } }
fn mk_t<T>(x: T) -> (T, u64) { (x, 1) }
fn un_t<T>(p: (T, u64)) -> T { p.0 }
fn mk_v<T>(x: T) -> Vec<T> { [x] }
fn put<T>(v: &Vec<T>, x: T) / mut(v) { v.push(x) }
fn set<T>(g: &G<T>, x: T) / mut(g) { g.x = x }
fn call0<T>(f: fn() -> T) -> T { f() }
fn ap1<T>(f: fn(T) -> T, x: T) -> T { f(x) }
fn first<T, U>(a: T, b: U) -> T { a }
fn swap2<T>(p: (T, T)) -> (T, T) { let (a, b) = p; (b, a) }
fn rec<T>(x: T, n: u64) -> T { if n > 0 { rec(x, n - 1) } else { x } }
effect N { fn n() }
fn n2() / N { n() }
fn refs(c: bool, d: bool) {
    let k = 4
    let v = Rc.new(Cell2 { items: [1, 2], n: 1 })
    let x1: fn() = || print(0)
    if d { x1 = || print(v.items[0]) } else { print(1) }
    apply(|| { v.items.push(9) })
    let x2: Vec<fn()> = [|| print(0)]
    if d { x2 = [x1] } else { print(1) }
    let x3: Vec<fn()> = [|| print(0)]
    scope { s => s.spawn(|| { x3 = scope { s => let h = s.spawn(|| x2); h.join() } }); () }
    let x4: fn() = || print(0)
    handle N { fn n() { print(2) } } in { x4 = or(x3.pop(), || print(0)); n() }
    twice(x4)
}
fn rets(c: bool, d: bool) {
    let k = 4
    let v = Own { a: [1, 2], b: [3] }
    let x1: fn() = || print(0)
    for i in 0..2 { x1 = || print(v.a[0]) }
    let x2 = Some(x1)
    let f3 = || x2
    let x4 = scope { s => let h = s.spawn(f3); h.join() }
    handle Fail { fn fail(m) { print(m) } } in { v.a.push(9); fail("x") }
    let x5: Option<fn()> = Some(|| print(0))
    if c { x5 = handle N { fn n() { resume(()) } } in { n(); x4 } }
    let x6: fn() = || print(0)
    scope { s => s.spawn(|| { x6 = or(x5, || print(0)) }); () }
    { x6() }
}
fn tasks(v: &Vec<u64>, c: bool, d: bool) {
    let k = 4
    print(0)
    let x1: fn() = || print(0)
    handle Fail { fn fail(m) { print(m) } } in { x1 = || print(v[0]); fail("x") }
    let f2 = || x1
    let x3: fn() = || print(0)
    handle N { fn n() { resume(()); x3 = scope { s => let h = s.spawn(f2); h.join() } } } in { n2() }
    let f4 = || x3
    let x5 = scope { s => let h = s.spawn(f4); h.join() }
    let x6 = match c { true => x5, false => || print(0) }
    let x7 = x6
    handle Fail { fn fail(m) { print(m) } } in { v.push(9); fail("x") }
    let x8: fn() = || print(0)
    if c { x8 = x7 }
    let x9: fn() = || print(0)
    x9 = x8
    fork(|| { apply(x9) }, || print(0))
}
fn moved(c: bool, d: bool) {
    let k = 4
    let v = [1, 2]
    let x1 = || print(v[0])
    let x2: fn() = || print(0)
    if d { x2 = handle N { fn n() { resume(()) } } in { print(1); x1 } } else { print(1) }
    let x3 = rec(x2, 1)
    handle N { fn n() { resume(()) } } in { n(); v = [5, 6] }
    let x4 = mk_v(x3)
    let x5: (Vec<fn()>, u64) = ([|| print(0)], 2)
    handle N { fn n() { resume(()) } } in { n(); x5 = mk_t(x4) }
    let (a6, x7) = swap2((x5, ([|| print(0)], 2)))
    let x8 = handle N { fn n() { resume(()) } } in { n2(); x7 }
    let x9: Vec<fn()> = [|| print(0)]
    { x9 = un_t(x8) }
    let x10 = or(x9.pop(), || print(0))
    x10()
}
fn unmade(v: &Vec<u64>, c: bool, d: bool) {
    let k = 4
    print(0)
    let x1 = || print(v[0])
    let (a2, x3) = swap2((x1, || print(0)))
    with_timeout(5.s) { v.push(9) }
    let x6 = handle E4 { fn op5() { x3 } } in { op5(); || print(0) }
    let x7 = scope { s => let h = s.spawn(|| x6); h.join() }
    apply(x6)
}
fn values(c: bool, d: bool) {
    let k = 4
    let v = [1, 2]
    let x1: fn() = || print(0)
    apply(|| { x1 = || print(v[0]) })
    for i in 0..2 { v.push(9) }
    let x2 = scope { s => let h = s.spawn(|| x1); h.join() }
    let x3 = handle N { fn n() { resume(()) } } in { print(1); x2 }
    let x4 = match c { true => x3, false => || print(0) }
    let x5 = handle N { fn n() { resume(()) } } in { print(1); x4 }
    scope { s => let h = s.spawn(|| { x5() }); h.join() }
}
fn main() {}
"#;
    let (all, codes) = mirrors_of(src);
    assert!(codes.is_empty(), "{codes:?}");
    for name in ["refs", "rets", "tasks", "moved", "unmade", "values"] {
        let comp = &all
            .iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1;
        assert!(!comp.is_empty(), "{name}: no body");
        for (k, (_, m)) in comp.iter().enumerate() {
            let m = m
                .as_ref()
                .unwrap_or_else(|e| panic!("{name} {k} is out: {e}"));
            assert!(
                embed_errors(m).is_empty(),
                "{name} {k}: {:?}",
                embed_errors(m)
            );
            assert!(accepts(m), "{name} {k}: {m:?}");
        }
    }
}

/// A closure body that reads a captured reference, gives it the value of a
/// parameter and gives back the old value (`let o = r; r = x; o`). The
/// facts have one variable for `r`, so its places are also the `Arg` root
/// of `x`. The read at the entry reads the value from before the run: a
/// parameter with no group of that root (`entry_version`). The function
/// reads `r` after the run: a new borrow after the `Ret` node of the call
/// binds it (`foreign_ref_binds` at a `Ret` node with a result).
/// Mutations: with the group of the `Arg` root, the copy breaks the group
/// check; with no parameter for the version, the read is `Unbound`; with no
/// borrow after the `Ret` node, the mirror fails.
#[test]
fn a_captured_reference_that_a_closure_reads_and_rebinds_to_its_parameter_is_in_the_fragment() {
    let src = "fn main() {
    let a = 1
    let b = 2
    let r = &a
    let c = |x: &u64| { let o = r; r = x; o }
    let p = c(&b)
    print(p + r)
}
";
    // The mirrors of the function and of the closure body.
    let both = || -> (EmbedBody, EmbedBody) {
        let (comps, codes) = mirrors_of(src);
        assert!(codes.is_empty(), "{codes:?}");
        let (_, bodies) = comps
            .into_iter()
            .find(|c| c.0 == "main")
            .expect("the component `main`");
        let mut ms = bodies.into_iter().map(|b| b.1.expect("a mirror"));
        let top = ms.next().expect("the mirror of `main`");
        let clo = ms.next().expect("the mirror of the closure body");
        (top, clo)
    };
    let (top, clo) = both();
    for m in [&top, &clo] {
        assert!(embed_errors(m).is_empty(), "{:?}", embed_errors(m));
        assert!(accepts(m));
    }
    // The closure body: the copy `o = r` reads a parameter with no group
    // that `o` does not have.
    let (dst, src_v) = clo
        .nodes
        .iter()
        .find_map(|d| match d.instr {
            EmbedInstr::Copy { dst, src } if clo.params.contains(&src) => Some((dst, src)),
            _ => None,
        })
        .expect("a copy of a parameter");
    let extra = clo
        .groups
        .iter()
        .flatten()
        .find(|g| !clo.groups[dst].iter().any(|h| h.root == g.root))
        .map(|g| EmbedGroup {
            root: g.root,
            path: g.path.clone(),
            wild: g.wild,
        })
        .expect("a group that `o` does not have");
    let mut bad = clo;
    bad.groups[src_v].push(extra);
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Group { .. })),
        "{:?}",
        embed_errors(&bad)
    );
    let (_, mut bad) = both();
    bad.params.retain(|&w| w != src_v);
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { var, .. } if *var == src_v)),
        "{:?}",
        embed_errors(&bad)
    );
    // The function: new borrows right after the run of the closure bind
    // `r` again, one for each group of `r`.
    let r = top
        .nodes
        .iter()
        .find_map(|d| match &d.instr {
            EmbedInstr::MkClosure { caps, .. } => caps.first().map(|c| c.0),
            _ => None,
        })
        .expect("the make of the closure");
    let again: Vec<usize> = (0..top.nodes.len())
        .filter(|&n| matches!(top.nodes[n].instr, EmbedInstr::Borrow { dst, .. } if dst == r))
        .skip(1)
        .collect();
    assert!(!again.is_empty(), "no new borrow of `r`");
    let mut bad = top;
    for n in again {
        bad.nodes[n].instr = EmbedInstr::Nop;
    }
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "no borrow after the run"
    );
}

/// A closure body that gives a captured reference the value of its
/// parameter and then reads it (`|x| { s = x; print(s) }`). The write of
/// the `Kept` capture (`env.0 = t`) binds the variable of `s`: a copy of
/// `t` (`kept_store`). Before, the mirror ended `s` there, and the read
/// after it was "a kill that is not a binding or the end of a version". A
/// borrow of the referent after the run (`s.len()`) has the places of `s`
/// (`widen` of `&(*s)`). Mutations: with no binding at the write, the read
/// is `Unbound`; with no group of the parameter in `s`, the copy breaks the
/// group check.
#[test]
fn a_captured_reference_that_a_closure_rebinds_and_then_reads_is_in_the_fragment() {
    let src = "fn main() {
    let a = 1
    let b = 2
    let s = &a
    let c = |x: &u64| { s = x; print(s) }
    c(&b)
    print(s)
}
";
    let clo = || -> EmbedBody {
        let (comps, codes) = mirrors_of(src);
        assert!(codes.is_empty(), "{codes:?}");
        let (_, bodies) = comps
            .into_iter()
            .find(|c| c.0 == "main")
            .expect("the component `main`");
        let mut ms = bodies.into_iter().map(|b| b.1.expect("a mirror"));
        let top = ms.next().expect("the mirror of `main`");
        assert!(embed_errors(&top).is_empty(), "{:?}", embed_errors(&top));
        assert!(accepts(&top));
        ms.next().expect("the mirror of the closure body")
    };
    let m = clo();
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    // The write of the capture: a copy into the captured variable, which
    // the later call `print(s)` reads.
    let read = |v: usize| {
        m.nodes
            .iter()
            .any(|d| matches!(&d.instr, EmbedInstr::Call { args } if args.iter().any(|a| a.0 == v)))
    };
    let (n, s, t) = m
        .nodes
        .iter()
        .enumerate()
        .find_map(|(n, d)| match d.instr {
            EmbedInstr::Copy { dst, src } if read(dst) => Some((n, dst, src)),
            _ => None,
        })
        .expect("a copy into the captured reference");
    assert!(
        !m.params.contains(&s),
        "the captured reference is a parameter"
    );
    let mut bad = clo();
    bad.nodes[n].instr = EmbedInstr::Call {
        args: vec![(t, false)],
    };
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { var, .. } if *var == s)),
        "{:?}",
        embed_errors(&bad)
    );
    let mut bad = clo();
    let theirs: Vec<usize> = bad.groups[t].iter().map(|g| g.root).collect();
    bad.groups[s].retain(|g| !theirs.contains(&g.root));
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Group { .. })),
        "{:?}",
        embed_errors(&bad)
    );
    // The other shapes of the gap: a scalar from the new value, a method
    // call through it, and the closure given to a function that runs it.
    let more = "fn run_once(f: fn(&u64)) {
    let b = 7
    f(&b)
}
fn add_after() -> u64 {
    let a = 1
    let b = 2
    let s = &a
    let c = |x: &u64| { s = x; s + 0 }
    let v = c(&b)
    v + s
}
fn len_after() -> usize {
    let a = [1]
    let b = [2, 3]
    let s = &a
    let c = |x: &Vec<i64>| { s = x; s.len() }
    let v = c(&b)
    v + s.len()
}
fn given_once() {
    let a = 1
    let s = &a
    run_once(|x: &u64| { s = x; print(s) })
}
fn main() {}
";
    for name in ["add_after", "len_after", "given_once"] {
        assert_proved(more, name);
    }
}

/// The proof of each body of function `name` of `src`: the checker accepts
/// the program, and each certificate holds for each body of `name`.
fn assert_proved(src: &str, name: &str) {
    let c = check_source("t.wf", src, Options::from_markers(src));
    assert!(c.ok(), "{name}: {:?}", c.diags);
    let cov = weft_check::proof::coverage(&c);
    let f = cov
        .functions
        .iter()
        .find(|f| f.name == name)
        .unwrap_or_else(|| panic!("no function `{name}`"));
    assert!(f.proved(), "{name}: {:?}", f.first_unproved());
}

/// A clause body runs a closure that gives a captured reference a new
/// value (`s.spawn(|| { r = &w[0] })` in the clause of `b`), and no later
/// node of the clause body reads the reference. The facts rebind `r` at the
/// run, and the run also reads the old value of `r` (a captured reference
/// of the closure value). The mirror must not end `r` at the run: a new
/// node right after the run borrows the group of `r` (`foreign_ref_binds`,
/// `read_after_or_at`). Before, the run ended `r` and read it (an
/// `Unbound` error, a disagreement). Mutation: with the kill back at the
/// run, the check of the embedding finds the `Unbound` error.
#[test]
fn a_run_that_rebinds_a_captured_reference_does_not_end_it() {
    let src = "fn show(x: &u64) { print(x) }
effect B { fn b() }
fn rebind() {
    let w: Vec<u64> = [3]
    let r = &w[0]
    handle B { fn b() { scope { s => s.spawn(|| { r = &w[0] }) }
      resume(()) } } in { b() }
    show(r)
}
fn main() { rebind() }
";
    assert_proved(src, "rebind");
    let (comps, _) = mirrors_of(src);
    let (_, bodies) = comps
        .into_iter()
        .find(|c| c.0 == "rebind")
        .expect("the component");
    let mut found = false;
    for (_, m) in bodies {
        let Ok(mut m) = m else { continue };
        let Some((n, v)) = (0..m.nodes.len()).find_map(|n| match &m.nodes[n].instr {
            EmbedInstr::CallClo { args, .. } => args.first().map(|a| (n, a.0)),
            _ => None,
        }) else {
            continue;
        };
        if m.nodes[n].kill.contains(&v) {
            continue;
        }
        found = true;
        m.nodes[n].kill.push(v);
        assert!(
            embed_errors(&m)
                .iter()
                .any(|e| matches!(e, EmbedError::Unbound { node, var } if *node == n && *var == v)),
            "{:?}",
            embed_errors(&m)
        );
    }
    assert!(found, "a run of a closure value with a captured reference");
}

/// A `handle` whose clauses are in other islands (a clause of an inner
/// handler performs an operation of the outer handler): the facts give the
/// destination `z` two versions, and the `Exit` and `PostValue` nodes of
/// the `handle` end both. The node gives a value to the version that a
/// later node reads (`ended_at`): a copy of `_0` of the handled body at
/// `Exit`, a new result at `PostValue`. Before, no node bound `z` (an
/// `Unbound` error, a disagreement). The second case: the version that the
/// node binds has two groups (`&v[0]` or `&w[0]`), and only the retries of
/// a kill that is not a binding (`Retry::values`) give the mirror; a mirror
/// that fails the check of the embedding with no reason of the glue runs
/// these retries now.
#[test]
fn the_exit_of_a_handle_binds_the_version_of_its_destination() {
    let one = "fn show(x: &u64) { print(x) }
effect T { fn ta(), fn tb(), fn tc() }
effect B { fn b() }
fn either(c: bool) / T { if c { } else { } }
fn versions(d: bool) {
    let v: Vec<u64> = [1, 2]
    let w: Vec<u64> = [3]
    let z = handle T { fn ta() { &v[0] }
fn tc() { w.clear()
    &w[0] } } in {
    handle B { fn b() { either(d)
    resume(()) } } in {
    () }
    &v[0] }
    show(z)
}
fn main() { versions(true); versions(false) }
";
    assert_proved(one, "versions");
    let two = "linear struct Tx { id: u64 }
fn rollback(t: Tx) { let Tx(i) = t }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn eat(o: Option<Tx>) { match o { Some(x) => rollback(x), None => () } }
fn show(x: &u64) { print(x) }
effect T { fn ta(), fn tb(), fn tc() }
effect B { fn b() }
fn one() / T { ta() }
fn chosen() {
    let v: Vec<u64> = [1, 2]
    let w: Vec<u64> = [3]
    let o: Option<Tx> = None
    let z = handle T { fn ta() { &v[0] }
fn tb() { let x = resume(())
    x }
fn tc() { let x = resume(())
    x } } in { o = Some(begin(4))
    handle B { fn b() { one()
    resume(()) } } in { b()
    () }
    &w[0] }
    show(z)
    eat(o)
}
fn main() { chosen() }
";
    assert_proved(two, "chosen");
}

/// A call of a closure value in a handled body has the abort path of a
/// clause that gives the `handle` a value (`AbortValue`), but the closure
/// performs no operation: the facts bind no value of the `handle` there
/// (`handlers::call_clauses`), and no run takes the path. The destination
/// `z` is unbound on the path to `show(z)`, in the facts too. A new node
/// right after the `AbortValue` node borrows the groups of `z`
/// (`abort_binds`). Before, `show(z)` read an unbound `z` (a
/// disagreement). Mutation: with the new borrow a `Nop` with no kill, the
/// check of the embedding finds the `Unbound` error.
#[test]
fn an_abort_path_that_no_clause_takes_binds_the_destination() {
    let src = "struct J { f: fn() }
fn show(x: &u64) { print(x) }
fn noop() { }
effect T { fn ta(), fn tb(), fn tc() }
fn unbound_abort() {
    let w: Vec<u64> = [3]
    let g = noop
    let j = J { f: noop }
    let z = handle T { fn ta() { let x = resume(())
    x }
fn tb() { let x = resume(())
    x }
fn tc() { &w[0] } } in { let f1 = || { g = j.f
    () }
    f1()
    &w[0] }
    show(z)
}
fn main() { unbound_abort() }
";
    assert_proved(src, "unbound_abort");
    let (mut m, ..) = one_mirror(src, "unbound_abort").expect("in");
    // The new borrows: nodes with no node of the facts that bind the
    // destination right after a node with no successor but them.
    let k = (0..m.nodes.len())
        .rev()
        .find(|&k| {
            matches!(
                m.nodes[k].instr,
                EmbedInstr::Borrow { .. } | EmbedInstr::BorrowPath { .. }
            ) && m.nodes[k].kill.len() == 1
                && m.nodes.iter().any(|d| d.succs == vec![k])
        })
        .expect("the new borrow");
    m.nodes[k].instr = EmbedInstr::Nop;
    m.nodes[k].kill.clear();
    assert!(
        embed_errors(&m)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { .. })),
        "{:?}",
        embed_errors(&m)
    );
}

/// The nodes that no entry reaches (`unreached_into`) come into the mirror
/// after a retry. Here the `Post` node of a `handle` whose handled body
/// always aborts (`ta()` has no `resume`) invalidates the reference that a
/// maker of a merged closure family captures (`g = noop`, with
/// `Retry::merge`). The retry must hold with these nodes too, else the
/// next retry runs. Before, the retry held without them, and the mirror
/// then failed `accepts` (a disagreement).
#[test]
fn a_retry_holds_with_the_nodes_that_no_entry_reaches() {
    let src = "struct J { f: fn() }
fn give(v: Vec<u64>) { }
fn noop() { }
effect T { fn ta(), fn tb(), fn tc() }
fn landed() {
    let v: Vec<u64> = [1, 2]
    let w: Vec<u64> = [3]
    let g = || v.clear()
    let j = J { f: noop }
    let z = handle T { fn ta() { &v[0] }
fn tc() { j.f = || v.clear()
    let x = resume(())
    give(v)
    x } } in { ta()
    &w[0] }
    g = noop
}
fn main() { landed() }
";
    assert_proved(src, "landed");
}

/// A destination of a `handle` with two versions, where the abort path of
/// a clause (`AbortValue` of a call that runs the clause of `b`) has a kill
/// of another variable at each node (the part `j.f`): the new borrow of the
/// destination needs no empty kill list at the node (`abort_binds`).
#[test]
fn an_abort_value_with_other_kills_binds_the_destination() {
    let src = "struct J { f: fn() }
fn show(x: &u64) { print(x) }
fn noop() { }
effect T { fn ta(), fn tb(), fn tc() }
effect B { fn b() }
fn either(c: bool) / T { if c { tb() } else { tc() } }
fn other_kills(d: bool) {
    let v: Vec<u64> = [1, 2]
    let w: Vec<u64> = [3]
    let j = J { f: noop }
    let z = handle T { fn ta() { let x = resume(())
    x }
fn tb() { &v[0] }
fn tc() { w.clear()
    &v[0] } } in {
    handle B { fn b() { either(d)
    resume(()) } } in { b()
    () }
    &v[0] }
    j.f = || v.clear()
    show(z)
}
fn main() { other_kills(true); other_kills(false) }
";
    assert_proved(src, "other_kills");
}

/// Effects glue: a clause that moves a value and gives it a new value
/// (`x = x`, `renews_at`, ADR 0026). The value is not moved after the node
/// of the run (`moved` of the spec), so the token of the value stays live
/// around the loop (`tokens`, `Index::lin_moved`). Before, the token
/// flow had the value moved after the node: an edge dropped the token,
/// and the next run consumed an empty slot (a disagreement).
#[test]
fn a_renewed_value_keeps_its_token() {
    let src = "struct P { n: u64 }
effect E { fn op() }
fn p(n: u64) -> P { P { n: n } }
fn renewed<T>(g: fn() -> T) -> T {
    let x = g()
    for i in 0..2 { handle E { fn op() { x = x; resume(()) } } in { op() } }
    g()
}
fn main() { let r = renewed(|| p(1)); print(r.n) }
";
    assert_proved(src, "renewed");
}

/// Effects glue: a task that captures a linear value with no `on abort`
/// that does not move at the start of the task (`x7` is a copy of a
/// function value in the `Rc` value `x6`, so the task captures `x6` in the
/// facts). The task does not hold `x6`: a cancel of the task loses no
/// value, and the stub of the node consumes the values that move there
/// (`task_moves`). Before, the body was out.
#[test]
fn a_task_that_captures_a_value_that_does_not_move_is_in() {
    let src = "struct G<T> { x: T }
fn twice(f: fn()) { f(); f() }
fn first<T, U>(a: T, b: U) -> T { a }
effect E2 { fn op3() }
fn captured() {
    let x1: fn() = || print(0)
    let x4 = handle E2 { fn op3() { x1 } } in { op3(); || print(0) }
    let x5 = first(x4, 1)
    let x6: Rc<G<fn()>> = Rc.new(G { x: || print(0) })
    twice(|| { x6 = Rc.new(G { x: x5 }) })
    let x7 = x6.x
    scope { s => let h = s.spawn(|| { x7() }); h.join() }
}
fn main() / async { captured() }
";
    assert_proved(src, "captured");
}

/// Effects glue: a value that a local handler spares at a node where no
/// binding of the value comes before the node (`x6` is bound after the
/// `handle Fail`). The value has no value there, in the facts and in the
/// mirror, so the spare does not matter (`Bound::reaches`). Before, the
/// body was out.
#[test]
fn a_spared_value_with_no_binding_before_the_node_is_in() {
    let src = "linear struct Tx { id: u64 }
fn rollback(t: Tx) { let Tx(i) = t }
fn begin(n: u64) -> Tx { Tx { id: n } }
fn id<T>(x: T) -> T { x }
fn rec<T>(x: T, n: u64) -> T { if n > 0 { rec(x, n - 1) } else { x } }
effect N { fn n() }
effect E2 { fn op3() -> fn() }
fn spared() {
    let t0 = begin(1)
    let x1 = || rollback(t0)
    let x4 = handle E2 { fn op3() { resume(x1) } } in { id(op3()) }
    let x5: fn() = || print(0)
    handle Fail { fn fail(m) { print(m) } } in { x5 = handle N { fn n() { resume(()) } } in { x4 }; fail(\"x\") }
    let x6 = (x5, 1)
    let x7 = x6.0
    let x8: fn() = || print(0)
    handle N { fn n() { print(2) } } in { x8 = rec(x7, 1) }
    x8()
}
fn main() { spared() }
";
    assert_proved(src, "spared");
}

/// Borrowing glue: a new value of `r` whose version no node reads (the
/// version has a wildcard group, so the mirror leaves it out). No version
/// of the mirror fits the value, so the node binds nothing and its kill is
/// the end of the old version (`Retry::unread`). Before, the body was out
/// ("no version fits the binding").
#[test]
fn a_binding_into_a_version_with_no_use_is_in() {
    let src = "fn id(d: &u64) -> &u64 in d.. { d }
fn unread() {
    let w: Vec<u64> = [3]
    let r = &w[0]
    r = id(r)
}
fn main() { unread() }
";
    assert_proved(src, "unread");
}

/// Borrowing glue: a variant with a closure value and a value with no
/// place (`Next(|| v.clear(), Stop)`). The operand with no place holds no
/// reference, so the variant is a copy of the closure value
/// (`Retry::bare`). A list whose bindings read one another
/// (`fs = Next(.., fs)`) stays out: `JoinClo` gives a family the captured
/// references of its sources one list after the other, so a family that
/// holds itself has no kind. Before, both bodies were out.
#[test]
fn a_variant_with_a_closure_value_and_no_other_reference_is_in() {
    let src = "enum Fns { Next(fn(), Fns), Stop }
fn run_all(l: Fns) { match l { Next(f, r) => { f(); run_all(r) }, Stop => () } }
fn bare() {
    let v: Vec<u64> = [1, 2]
    let fs = Next(|| v.clear(), Stop)
    run_all(fs)
}
fn main() { bare() }
";
    assert_proved(src, "bare");
}

/// Borrowing glue: a variant with a reference and a closure value
/// (`Both(&w[0], || v.clear())`). The value is a closure value: it holds
/// the closure value and a new closure value that captures the reference
/// (`Retry::mixed`, `JoinClo` with `More::CloRefs`). A change of `w`
/// before a use of the value is an error. Before, the body was out ("a
/// binding that is not in the fragment").
#[test]
fn a_variant_with_a_reference_and_a_closure_value_is_in() {
    let head = "enum E { Ref(&u64), Run(fn()), Both(&u64, fn()), Non }
fn show(x: &u64) { print(x) }
fn look(e: E) {
    match e {
        Ref(x) => show(x)
        Run(f) => f()
        Both(x, f) => { show(x); f() }
        Non => ()
    }
}
";
    let good = format!(
        "{head}fn mixed(c: bool) {{
    let v: Vec<u64> = [1, 2]
    let w: Vec<u64> = [3]
    let e = Non
    if c {{ e = Both(&w[0], || v.clear()) }}
    look(e)
}}
fn main() {{ mixed(true) }}
"
    );
    assert_proved(&good, "mixed");
    let bad = format!(
        "{head}fn mixed() {{
    let v: Vec<u64> = [1, 2]
    let w: Vec<u64> = [3]
    let e = Both(&w[0], || v.clear())
    w.clear()
    look(e)
}}
fn main() {{ mixed() }}
"
    );
    let c = check_source("t.wf", &bad, Options::from_markers(&bad));
    assert!(!c.ok(), "the change of `w` is an error");
}

/// Borrowing glue: a copy of a join of versions (`r` has the place of
/// `&v[0]` and the places of the result of `or`, B1m) into a value whose
/// variable has only the place of `&v[0]` (`More(r, End)` before the new
/// value of `r`). The destination gets the places of the source
/// (`Retry::widen`): it is only stricter. Before, the body was out ("no
/// version fits the binding").
#[test]
fn a_copy_of_a_join_of_versions_with_more_places_is_in() {
    let src = "enum N { One(u64), Many(Vec<u64>), Nop }
enum Refs { More(&u64, Refs), End }
fn show(x: &u64) { print(x) }
fn pick(n: &N) -> Option<&u64 in n..> { match n { Many(x) => Some(&x[0]), _ => None } }
fn or<T>(o: Option<T>, d: T) -> T { match o { Some(q) => q, None => d } }
fn widen() {
    let v: Vec<u64> = [1, 2]
    let n = Many([4, 5])
    let r = &v[0]
    let g = || show(r)
    let rs = More(r, End)
    r = or(pick(&n), r)
}
fn main() { widen() }
";
    assert_proved(src, "widen");
}

/// Borrowing glue: values with no reference in a local whose other value
/// is a reference into a local that the body starts. `Run(noop)` holds a
/// function item in a temporary that only a constant binds, and `End`
/// holds no operand. With `Retry::late`, both are values with no
/// reference (`More::Empty`): a borrow of the groups of the destination
/// (`fresh_results`, `descend` for a wildcard group). Before, both bodies
/// were out ("a result with no argument above it, with groups that the
/// entry does not give").
#[test]
fn a_value_with_no_reference_in_a_local_of_a_started_root_is_in() {
    let src = "enum N { One(u64), Many(Vec<u64>), Nop }
enum E { Ref(&u64), Run(fn()), Node(&N), Non }
enum Refs { More(&u64, Refs), End }
fn noop() { }
fn pick(n: &N) -> Option<&u64 in n..> { match n { Many(x) => Some(&x[0]), _ => None } }
fn or<T>(o: Option<T>, d: T) -> T { match o { Some(q) => q, None => d } }
fn item() {
    let n = Nop
    let e = Run(noop)
    e = Node(&n)
}
fn empty() {
    let w: Vec<u64> = [3]
    let n = Many([4, 5])
    let r = or(pick(&n), &w[0])
    let rs = End
    rs = More(r, rs)
}
fn main() { item(); empty() }
";
    assert_proved(src, "item");
    assert_proved(src, "empty");
}

/// Borrowing glue: a local that holds a function item and then a closure
/// value (`g = noop`, then `g = || w.push(1)`). The reason of the first
/// mirror is the one of an aggregate into a closure value, so the retry of
/// that reason adds the retry of `fn_items` (`Retry::with_reason`). And a
/// copy of a temporary that only an aggregate of constants binds
/// (`rs = End`) is a value with no reference (`Retry::empties`,
/// `empty_temp`). Before, both bodies were out.
#[test]
fn a_function_item_before_a_closure_and_a_copy_of_an_empty_value_are_in() {
    let src = "enum Refs { More(&u64, Refs), End }
fn noop() { }
fn item(c: bool) {
    let w: Vec<u64> = [3]
    let g = noop
    if c { g = || w.push(1) }
    g()
}
fn ended() {
    let v: Vec<u64> = [1, 2]
    let rs = More(&v[0], End)
    rs = End
}
fn main() { item(true); ended() }
";
    assert_proved(src, "item");
    assert_proved(src, "ended");
}

/// Borrowing glue: versions of enum values with other places (program
/// 371). A copy of a payload (`copy (e as Ref).0`) has fewer places than
/// `e`, so it gets the places of `e` (`Retry::widen`). A list of closures
/// that holds itself, with a maker of another family, is wide
/// (`Retry::covers`). The tail `q` of a list holds no reference
/// (`Retry::empties`). A borrow of an element through a reference into the
/// object of an `Rc` handle is a copy of the reference. Before, each body
/// was out ("no version fits the binding").
#[test]
fn versions_of_enum_values_with_other_places_are_in() {
    let src = "struct C { n: N, k: u64 }
enum N { One(u64), Many(Vec<u64>), Nop }
enum E { Ref(&u64), All(&Vec<u64>), Non }
enum Refs { More(&u64, Refs), End }
enum Fns { Next(fn(), Fns), Stop }
fn show(x: &u64) { print(x) }
fn run_all(l: Fns) { match l { Next(f, r) => { f(); run_all(r) }, Stop => () } }
fn payload(c: bool) {
    let v: Vec<u64> = [1, 2]
    let w: Vec<u64> = [3]
    let e = Ref(&v[0])
    if c { e = All(&w) }
    match e { Ref(x) => show(x), _ => () }
}
fn wide_list() {
    let v: Vec<u64> = [1, 2]
    let m = Many([4, 5])
    let g = || v.clear()
    let fs = Next(|| v.clear(), Stop)
    fs = Next(|| { m = One(1) }, fs)
    match fs { Next(f, q) => { g = f; run_all(q) }, Stop => () }
    g()
}
fn tail() {
    let v: Vec<u64> = [1, 2]
    let rs = More(&v[0], End)
    match rs { More(x, q) => { show(x); rs = q }, End => () }
    v.clear()
}
fn through_handle() {
    let h = Rc.new(C { n: Many([6, 7]), k: 0 })
    let z = &h.n
    match z { Many(x) => show(&x[0]), _ => () }
}
fn main() { payload(true); wide_list(); tail(); through_handle() }
";
    for f in ["payload", "wide_list", "tail", "through_handle"] {
        assert_proved(src, f);
    }
}

/// A closure that a callee made (`FnVal::Made`) gives back the old value of
/// a capture (`swapper` of program 366). The facts end the variable of the
/// made closure at each node up to the node after the first run, and the
/// second run reads it. The mirror binds it at the last end, a new borrow
/// of its group after the run (`foreign_ref_binds`, `after_run`). Before,
/// the binding came right after the run, the next end killed it, and the
/// body was out ("a kill that is not a binding or the end of a version").
/// The bad case `hole` stays out of a proof: the checker rejects it.
#[test]
fn the_variable_of_a_made_closure_is_bound_at_its_last_end() {
    let src = "fn swapper(a: &u64) -> fn(&u64) -> &u64 {
    let s = a
    |x: &u64| { let o = s; s = x; o }
}
fn swapped_twice() {
    let a = 1
    let b = 2
    let f = swapper(&a)
    let p = f(&b)
    let q = f(&a)
    print(p + q)
}
fn swapped_element() {
    let a = 1
    let v: Vec<u64> = [2]
    let f = swapper(&a)
    let p = f(&v[0])
    let q = f(&a)
    print(p + q)
    v.clear()
    print(a)
}
fn main() { swapped_twice(); swapped_element() }
";
    for f in ["swapped_twice", "swapped_element"] {
        assert_proved(src, f);
    }
}

/// Borrowing glue: values that a clause or a closure stores in a captured
/// local (program 372). A function item (`g = noop`) holds no reference, so
/// a borrow of the groups of `g` stands for it (`Retry::empties`). The
/// facts kill the variable of `j.f` at each node, because a clause can
/// write it: a kill at a node that runs no code is not the end of the
/// variable (`Retry::idle`). Before, each body was out ("a result with no
/// argument above it" or "a kill that is not a binding or the end of a
/// version").
#[test]
fn values_that_a_clause_or_a_closure_stores_are_in() {
    let src = "struct J { f: fn() }
effect T { fn ta(), fn tb() }
fn show(x: &u64) { print(x) }
fn noop() { }
fn apply(f: fn()) { f() }
fn closure_stores() {
    let v: Vec<u64> = [1, 2]
    let r = &v[0]
    let g = noop
    let f = || { g = || show(r); () }
    f()
    g()
}
fn clause_stores() {
    let v: Vec<u64> = [1, 2]
    let r = &v[0]
    let g = noop
    handle T { fn ta() { g = || show(r); () } fn tb() { resume(()) } } in { ta() }
    g()
}
fn part_stores() {
    let v: Vec<u64> = [1, 2]
    let j = J { f: noop }
    handle T { fn ta() { resume(()); apply(j.f); () } fn tb() { resume(()); j.f = || v.clear(); () } } in {
        let f = || { ta(); () }
        f()
        ()
    }
}
fn main() { closure_stores(); clause_stores(); part_stores() }
";
    for f in ["closure_stores", "clause_stores", "part_stores"] {
        assert_proved(src, f);
    }
}

/// The copy of a frame that holds a reference (program 377). A later
/// `resume` runs a copy of the frames of the time of a `multi` operation,
/// and the copy has the old value of `h`. The facts state it with a second
/// variable, "the copy of the frame that holds `h`" (`replaced_refs`): the
/// nodes that bind `h` before the operation kill it, and the `Copy` node
/// uses it. A new node right after each such binding binds it to the same
/// value (`frame_copy_binds`), and for a version of a part, a new node
/// before the `Copy` node gives the version that value. A `Copy` node of a
/// join of versions with more groups is a choice of borrows: the copied
/// locals start again before each of them (`reentry_starts`). Before, each
/// body was out ("a kill that is not a binding or the end of a version",
/// "a join of versions of a local that the checker facts of the joined
/// variable do not accept"). Mutation: with no binding of the copy of the
/// frame, the `Copy` node reads it unbound.
#[test]
fn the_copy_of_a_frame_is_bound_with_its_reference() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/377_bindings_of_a_copied_frame.wf");
    let all = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    // The program with no bad case: `shared_list` has an error.
    let (head, rest) = all
        .split_once("// The list is shared")
        .expect("the bad case");
    let (_, tail) = rest
        .split_once("// Clean: the change is after")
        .expect("the next case");
    let src = format!("{head}// Clean: the change is after{tail}");
    for f in [
        "changed_before",
        "field_before",
        "own_list",
        "after_the_handle",
        "closure_list",
    ] {
        assert_proved(&src, f);
    }
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|x| x.facts.name == "changed_before")
        .expect("the component");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let one = ms.into_iter().next().expect("a body");
    let w = comp
        .facts
        .vars
        .iter()
        .enumerate()
        .find(|(_, x)| x.name.starts_with(weft_sema::factgen::handlers::FRAME_COPY))
        .and_then(|(i, _)| one.vars.get(&VarId(u32::try_from(i).unwrap())))
        .copied()
        .expect("the copy of the frame has a mirror variable");
    let m = one.mirror.expect("in");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    let binds: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| match m.nodes[n].instr {
            EmbedInstr::Child { dst, .. } | EmbedInstr::Copy { dst, .. } => dst == w,
            _ => false,
        })
        .collect();
    // `let h = &v[0]` and `h = &v[0]` before the operation.
    assert_eq!(binds.len(), 2);
    let mut bad = m;
    for &n in &binds {
        bad.nodes[n].instr = EmbedInstr::Nop;
        bad.nodes[n].uses.clear();
    }
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { var, .. } if *var == w)),
        "no binding of the copy of the frame: {:?}",
        embed_errors(&bad)
    );
}

/// The copy of the frame of a callee (program 383). A later `resume` runs a
/// copy of the frames of the time of a `multi` operation, also the frame of
/// a callee that waits at the operation. The facts state its references with
/// the variable "the copy of the frame that `f` runs" (`frame_vars`): it
/// gets a new value at the `Ret` node of the call, at the last node before
/// the call, and at the `Return` nodes for a re-entry through a handler of
/// a caller, and the `Copy` node uses it. The mirror gives it a new value
/// at each such kill that a later node reads, also at a node that runs no
/// code, and for a root that a node starts it is a choice of borrows at
/// each depth (`foreign_ref_binds`, `descend`). Before, each body was out
/// ("a kill that is not a binding or the end of a version"). Mutation: with
/// no binding of the copy of the frame, the `Copy` node reads it unbound.
#[test]
fn the_copy_of_the_frame_of_a_callee_is_bound() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/383_frames_that_a_callee_runs.wf");
    let all = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    // The program with no bad case: `shared_list` has an error.
    let (head, rest) = all
        .split_once("// The list is shared")
        .expect("the bad case");
    let (_, tail) = rest.split_once("fn main()").expect("the next case");
    let src = format!("{head}fn main(){tail}");
    for f in ["local_list", "held_in_a_loop"] {
        assert_proved(&src, f);
    }
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|x| x.facts.name == "held_in_a_loop")
        .expect("the component");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let one = ms.into_iter().next().expect("a body");
    let ws: Vec<usize> = comp
        .facts
        .vars
        .iter()
        .enumerate()
        .filter(|(_, x)| x.name.starts_with(weft_sema::factgen::handlers::FRAME_RUNS))
        .filter_map(|(i, _)| one.vars.get(&VarId(u32::try_from(i).unwrap())))
        .copied()
        .collect();
    assert!(
        !ws.is_empty(),
        "the copy of the frame has a mirror variable"
    );
    let m = one.mirror.expect("in");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    let binds: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| match m.nodes[n].instr {
            EmbedInstr::Copy { dst, .. }
            | EmbedInstr::Ret { dst, .. }
            | EmbedInstr::Borrow { dst, .. }
            | EmbedInstr::BorrowPath { dst, .. } => ws.contains(&dst),
            _ => false,
        })
        .collect();
    assert!(!binds.is_empty(), "a node binds the copy of the frame");
    let mut bad = m;
    for &n in &binds {
        bad.nodes[n].instr = EmbedInstr::Nop;
        bad.nodes[n].uses.clear();
    }
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { var, .. } if ws.contains(var))),
        "{:?}",
        embed_errors(&bad)
    );
}

/// The arguments of a call that a `multi` resume runs again (program 384).
/// A re-entry edge from a `Copy` node goes into the `Ret` node of the call,
/// and the mirror runs the call again in a new `CallRet` node
/// (`reentered_rets`). On the re-entry the callee does not read the
/// arguments again: the copy of its frame holds a copy of them. So an
/// argument that is invalid on the re-entry (a temporary that ended) gets a
/// new variable: the path from the `Main` node copies the argument into
/// it, and the re-entry path gives it the value of the copy of the frame
/// (`reentry_value`, `frame_arg_binds`). Before, the new node read the
/// invalid argument, and each body was out ("a kill that is not a binding
/// or the end of a version"). Mutation: with the old argument at the new
/// node, `accepts` fails.
#[test]
fn a_reentered_call_reads_the_copy_of_its_frame() {
    let path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../../tests/programs/384_reentered_calls.wf");
    let all = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    // The program with no bad case: `changed_after` has an error.
    let (head, rest) = all
        .split_once("// The list changes after the call")
        .expect("the bad case");
    let (_, tail) = rest.split_once("fn main()").expect("the next case");
    let src = format!("{head}fn main(){tail}");
    for f in ["through_a_handle", "with_a_list", "generic_callee"] {
        assert_proved(&src, f);
    }
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|x| x.facts.name == "through_a_handle")
        .expect("the component");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let one = ms.into_iter().next().expect("a body");
    let m = one.mirror.expect("in");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    // The new `CallRet` node: its argument is a new variable that two
    // copies bind, one from the old argument.
    let mapped: Vec<usize> = one.vars.values().copied().collect();
    let (k, t) = (0..m.nodes.len())
        .find_map(|n| match &m.nodes[n].instr {
            EmbedInstr::CallRet { args, .. } => args
                .first()
                .filter(|a| !mapped.contains(&a.0))
                .map(|a| (n, a.0)),
            _ => None,
        })
        .expect("a `CallRet` node with a new variable");
    let srcs: Vec<usize> = m
        .nodes
        .iter()
        .filter_map(|d| match d.instr {
            EmbedInstr::Copy { dst, src } if dst == t => Some(src),
            _ => None,
        })
        .collect();
    let old = srcs
        .iter()
        .copied()
        .find(|s| mapped.contains(s))
        .expect("a copy of the old argument");
    assert!(
        srcs.len() >= 2
            || m.nodes.iter().any(|d| matches!(
                d.instr,
                EmbedInstr::Borrow { dst, .. } | EmbedInstr::BorrowPath { dst, .. } if dst == t
            )),
        "the re-entry gives the new variable a value"
    );
    let mut bad = m;
    if let EmbedInstr::CallRet { args, .. } = &mut bad.nodes[k].instr {
        args[0].0 = old;
    }
    bad.nodes[k].uses = vec![old];
    assert!(
        !embed_errors(&bad).is_empty() || !accepts(&bad),
        "the old argument is invalid on the re-entry"
    );
}

/// A store of a reference into a place field of a list element or of an
/// `Rc` object (program 385). The value of the element comes from a call,
/// and the builder writes `Uninit` of its place field after the call: the
/// aggregate `[mk()]` holds no reference, so the mirror borrows the groups
/// of the list at the aggregate (`unset_temp`, `More::Empty`). The facts
/// give the slot of `q.r` two versions (the handle place and the object),
/// and one node reads both: they are one variable of the mirror
/// (`joined_versions`), so the store is a copy of the stored reference.
/// Before, each body was out ("a result with no argument above it" and "a
/// kill that is not a binding or the end of a version"). Mutation: with no
/// binding at the store, the read of `q.r` reads the variable unbound.
#[test]
fn a_store_into_a_place_field_of_an_element_or_an_object_is_in() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/385_place_fields_of_elements.wf");
    let all = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    // The program with no bad case.
    let (head, rest) = all
        .split_once("// The change of the list in the element")
        .expect("the bad cases");
    let (_, tail) = rest.split_once("fn main()").expect("main");
    let tail = tail
        .replace("    list_changed()\n", "")
        .replace("    let d = rc_changed()\n    print(d.b[0])\n", "");
    let src = format!("{head}fn main(){tail}");
    for f in ["list_store", "rc_store", "rc_store_then_read"] {
        assert_proved(&src, f);
    }
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let mirror_of = |name: &str| {
        let comp = comps
            .iter()
            .find(|x| x.facts.name == name)
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let one = ms.into_iter().next().expect("a body");
        (comp, one)
    };
    // `[mk()]` is a borrow of the groups of `l`, not a new parameter.
    let (_, one) = mirror_of("list_store");
    let m = one.mirror.expect("in");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    assert!(m.params.is_empty(), "no new parameter: {:?}", m.params);
    // The two versions of the slot of `q.r` share one mirror variable, and
    // the store binds it.
    let (comp, one) = mirror_of("rc_store");
    let slot: Vec<usize> = comp
        .emitted
        .slots
        .iter()
        .flat_map(|s| s.vars.iter())
        .filter_map(|v| one.vars.get(v))
        .copied()
        .collect();
    assert!(slot.len() >= 2, "two versions: {slot:?}");
    assert!(slot.iter().all(|&w| w == slot[0]), "one variable: {slot:?}");
    let w = slot[0];
    let m = one.mirror.expect("in");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    let binds: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| matches!(m.nodes[n].instr, EmbedInstr::Copy { dst, .. } if dst == w))
        .collect();
    assert_eq!(binds.len(), 1, "the store copies the stored reference");
    let mut bad = m;
    for &n in &binds {
        bad.nodes[n].instr = EmbedInstr::Nop;
        bad.nodes[n].uses.clear();
    }
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { var, .. } if *var == w)),
        "no binding at the store: {:?}",
        embed_errors(&bad)
    );
}

/// The copy of the frames binds the value of the time of the operation
/// (program 387). The facts give a reference through an `Rc` handle of the
/// frame a shadow variable ("`rc` object behind `h`") with the object only.
/// A `Copy` node that binds `h` ends it too, and no node invalidates it,
/// so the mirror has no variable for it (`free_aliases`). A part with two
/// versions (`h.r = q`, then `h.r = &w[0]`) gets a copy of the copy of the
/// frame into the version that holds its groups, and a reference that
/// gets its value in a loop gets a borrow of the group of the copy of the
/// frame at its first binding (`frame_copy_binds`, `Retry::part_versions`).
/// Before, each body was out ("a kill that is not a binding or the end of a
/// version"). Mutation: with no binding of the copy, a read is unbound.
#[test]
fn a_copy_of_the_frames_binds_the_value_of_the_operation() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/387_copied_part_versions.wf");
    let all = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    // The program with no bad case.
    let (head, rest) = all
        .split_once("// The first run changes `w`")
        .expect("the bad case");
    let (_, tail) = rest.split_once("fn main()").expect("main");
    let (tail, _) = tail
        .rsplit_once("    handle Choice")
        .expect("the handle of the bad case");
    let src = format!("{head}fn main(){tail}}}\n");
    let names = [
        "rebound_through_a_handle",
        "part_through_a_handle",
        "part_rebound_through_a_handle",
        "two_versions_of_a_part",
        "bound_in_a_loop",
    ];
    for f in names {
        assert_proved(&src, f);
    }
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let mirror_of = |name: &str| {
        let comp = comps
            .iter()
            .find(|x| x.facts.name == name)
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        let one = ms.into_iter().next().expect("a body");
        (comp, one)
    };
    // The shadow variable of `h` has no mirror variable.
    let (comp, one) = mirror_of("rebound_through_a_handle");
    let shadows = comp
        .facts
        .vars
        .iter()
        .filter(|v| v.name.starts_with("`rc` object behind"))
        .count();
    assert!(shadows > 0, "a shadow variable");
    assert!(
        one.vars
            .keys()
            .all(|v| !comp.facts.var(*v).name.starts_with("`rc` object behind")),
        "no mirror variable for the shadow"
    );
    // The mirror variables of the copies of the frame.
    let copies = |comp: &weft_sema::factgen::Component,
                  one: &weft_sema::factgen::embed::Mirrored| {
        one.vars
            .iter()
            .filter(|(v, _)| {
                comp.facts
                    .var(**v)
                    .name
                    .starts_with("copy of the frame that holds")
            })
            .map(|(_, &i)| i)
            .collect::<BTreeSet<usize>>()
    };
    // Two versions: a copy of the copy of the frame into the version.
    let (comp, one) = mirror_of("two_versions_of_a_part");
    let ws = copies(comp, &one);
    let m = one.mirror.expect("in");
    let binds: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| matches!(m.nodes[n].instr, EmbedInstr::Copy { src, .. } if ws.contains(&src)))
        .collect();
    assert!(!binds.is_empty(), "a copy of the copy of the frame");
    let mut bad = m;
    for &n in &binds {
        bad.nodes[n].instr = EmbedInstr::Nop;
        bad.nodes[n].uses.clear();
    }
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { .. })),
        "no copy of the old version: {:?}",
        embed_errors(&bad)
    );
    // A loop: a borrow of the group of the copy of the frame.
    let (comp, one) = mirror_of("bound_in_a_loop");
    let ws = copies(comp, &one);
    let m = one.mirror.expect("in");
    let binds: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| {
            matches!(
                m.nodes[n].instr,
                EmbedInstr::Borrow { dst, .. } | EmbedInstr::BorrowPath { dst, .. } if ws.contains(&dst)
            )
        })
        .collect();
    assert_eq!(binds.len(), 1, "a borrow into the copy of the frame");
    let mut bad = m;
    bad.nodes[binds[0]].instr = EmbedInstr::Nop;
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { .. })),
        "no borrow at the first binding: {:?}",
        embed_errors(&bad)
    );
}

/// The copy of the frame of a callee at a `multi` operation, with a
/// reference through an `Rc` handle (program 388).
///
/// - The descent into the object for the new value of "the copy of the
///   frame that `askg` runs" borrows through the handle: the handle place is
///   a wildcard group of the variable (`rc_place`). Mutation: with no
///   borrow through a handle, `rc_ok` fails.
/// - The re-entry of `askg` gives its argument a new borrow through the
///   handle (`reentry_value`). Mutation: with no such borrow, the argument
///   is unbound at the new `CallRet` node.
/// - A closure captures a part with two versions: the maker captures the
///   join of the versions (`part_joins`). Mutation: with no copy into the
///   join, the maker reads it unbound.
#[test]
fn the_copy_of_a_callee_frame_through_a_handle_is_in() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/388_copied_callee_frames.wf");
    let all = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    // The program with no bad case.
    let (head, rest) = all
        .split_once("// The first run clears")
        .expect("the bad case");
    let (_, tail) = rest.split_once("fn main()").expect("main");
    let src = format!(
        "{head}fn main(){}",
        tail.replace("    cleared_through_a_handle()\n", "")
    );
    let names = [
        "generic_through_a_handle",
        "second_callee_waits",
        "closure_of_two_versions",
    ];
    for f in names {
        assert_proved(&src, f);
    }
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let mirror_of = |name: &str| {
        let comp = comps
            .iter()
            .find(|x| x.facts.name == name)
            .expect("the component");
        let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
        let ms =
            weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
        ms.into_iter().next().expect("a body")
    };
    // The descent borrows through the handle.
    let one = mirror_of("generic_through_a_handle");
    let m = one.mirror.as_ref().expect("in");
    assert!(rc_ok(m, &one.rc), "rc_ok");
    assert!(
        one.rc.through.iter().any(Option::is_some),
        "a borrow through a handle"
    );
    let none = EmbedRc {
        root: one.rc.root.clone(),
        handle: one.rc.handle.clone(),
        through: vec![None; one.rc.through.len()],
    };
    assert!(!rc_ok(m, &none), "no borrow through the handle");
    // The re-entry borrows the argument through the handle again.
    let one = mirror_of("second_callee_waits");
    let mapped: BTreeSet<usize> = one.vars.values().copied().collect();
    let m = one.mirror.expect("in");
    let again: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| {
            one.rc.through.get(n).copied().flatten().is_some()
                && matches!(m.nodes[n].instr, EmbedInstr::BorrowPath { dst, .. } if !mapped.contains(&dst))
                && m.nodes.iter().any(|d| {
                    matches!(&d.instr, EmbedInstr::CallRet { args, .. }
                        if args.iter().any(|a| matches!(m.nodes[n].instr, EmbedInstr::BorrowPath { dst, .. } if dst == a.0)))
                })
        })
        .collect();
    assert!(
        !again.is_empty(),
        "a borrow of the argument on the re-entry"
    );
    let mut bad = m;
    for &n in &again {
        bad.nodes[n].instr = EmbedInstr::Nop;
    }
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { .. })),
        "no value of the argument on the re-entry: {:?}",
        embed_errors(&bad)
    );
    // The maker captures the join of the two versions.
    let one = mirror_of("closure_of_two_versions");
    let mapped: BTreeSet<usize> = one.vars.values().copied().collect();
    let m = one.mirror.expect("in");
    let joined: BTreeSet<usize> = m
        .nodes
        .iter()
        .filter_map(|d| match &d.instr {
            EmbedInstr::MkClosure { caps, .. } => Some(caps.clone()),
            _ => None,
        })
        .flatten()
        .map(|a| a.0)
        .filter(|v| !mapped.contains(v))
        .collect();
    assert!(!joined.is_empty(), "the maker captures the join");
    let mut bad = m;
    for d in &mut bad.nodes {
        if matches!(d.instr, EmbedInstr::Copy { dst, .. } if joined.contains(&dst)) {
            d.instr = EmbedInstr::Nop;
            d.uses.clear();
        }
    }
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { .. })),
        "no copy into the join: {:?}",
        embed_errors(&bad)
    );
}

/// The mirror of the function `name` of program 411, with the map and the
/// rows of the facts.
fn opaque_body(
    name: &str,
) -> (
    weft_sema::factgen::embed::Mirrored,
    EmbedBody,
    weft_sema::factgen::Component,
    Refinement,
) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/411_opaque_tasks_and_moved_handles.wf");
    let src = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let c = check_source("t.wf", &src, Options::from_markers(&src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comp = comps
        .expect("the components build")
        .into_iter()
        .find(|k| k.facts.name == name)
        .expect("the component");
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let graph = weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, &comp, &gen).expect("the mirrors");
    let mut one = ms.into_iter().next().expect("a body");
    let r = weft_sema::factgen::embed::refinement(&graph, &one).expect("the map");
    let m = std::mem::replace(&mut one.mirror, Err("taken"))
        .unwrap_or_else(|e| panic!("`{name}` is out: {e}"));
    assert!(
        refines(&graph, &m, &r),
        "`{name}`: the mirror refines the facts"
    );
    (one, m, comp, r)
}

/// Track P (program 411): a generic body spawns a function value of a
/// caller (`s.spawn(f)` with `f: fn() -> T`). The facts give the handle `t`
/// the places of a result of the `spawn`, and the `spawn` node runs nothing
/// of the mirror. A new node right after the `spawn` binds `t` as the
/// result of a call (`opaque_task_binds`), and a handle that is a closure
/// value as a closure value with no captures. Before, each body was out ("a
/// kill that is not a binding or the end of a version"); the effects proof
/// was out too ("a linear value whose flags depend on a type parameter").
/// Each clean body of program 411 now has the two proofs. Mutation: with no
/// binding of `t`, the read of `t` at `detach` is unbound.
#[test]
fn the_handle_of_a_task_of_a_function_value_is_a_result_of_the_spawn() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../tests/programs/411_opaque_tasks_and_moved_handles.wf");
    let all = fs::read_to_string(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    // The program with no bad case.
    let (head, rest) = all
        .split_once("    // The call changes the object through the moved handle")
        .expect("the bad case");
    let (_, tail) = rest.split_once("//~ W0301\n").expect("the marker");
    let src = format!("{head}{tail}");
    for f in [
        "detached",
        "joined",
        "joined_value",
        "chained",
        "two_tasks",
        "in_a_closure",
        "on_a_branch",
        "new",
        "test \"moved_after_read\"",
        "test \"moved_after_data\"",
        "test \"moved_after_a_copy\"",
        "main",
    ] {
        assert_proved(&src, f);
    }
    let (one, m, comp, _) = opaque_body("detached");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(accepts(&m));
    let t = one
        .vars
        .iter()
        .find(|(v, _)| comp.facts.var(**v).name == "t")
        .map(|(_, &i)| i)
        .expect("a mirror variable for `t`");
    let binds: Vec<usize> = (0..m.nodes.len())
        .filter(|&n| m.nodes[n].kill.contains(&t) && !matches!(m.nodes[n].instr, EmbedInstr::Nop))
        .collect();
    assert_eq!(binds.len(), 1, "one binding of `t`");
    let mut bad = m;
    bad.nodes[binds[0]].instr = EmbedInstr::Nop;
    bad.nodes[binds[0]].kill.clear();
    assert!(
        embed_errors(&bad)
            .iter()
            .any(|e| matches!(e, EmbedError::Unbound { .. })),
        "no binding of `t`: {:?}",
        embed_errors(&bad)
    );
}

/// Track P (program 411): a body moves an `Rc` handle into a call that
/// changes the object (`push_and_read_data(c)` with `mut(Cache)`), and the
/// object holds a reference into its own group (`c.refs.push(&c.data[0])`
/// of `new`). The call gets a new mutable reference to the handle itself
/// (`moved_cells`), so B1rc can take the object away there (`fp_handle`),
/// and `ir_rc::rc_moves_ok` accepts the move. With a second handle of the
/// object (`d = c.clone()`), the borrow through that handle is enough.
/// Before, each body was out ("a change of a place with no reference to
/// it"). Mutation: with the group of a handle place in place of the root
/// group, `rc_moves_ok` rejects the move.
#[test]
fn a_call_that_changes_an_object_and_moves_its_handle_gets_the_handle() {
    use weft_verified::ir_rc::rc_moves_ok;
    for name in ["test \"moved_after_data\"", "test \"moved_after_a_copy\""] {
        let (one, m, comp, r) = opaque_body(name);
        let rows = comp.facts.rows();
        let rc = &one.rc;
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        assert!(rc_ok(&m, rc), "{name}");
        assert!(rc_moves_ok(&m, &rows, &r, rc), "{name}");
        // The mirror with a second handle holds with no reference to the
        // moved handle.
        if name == "test \"moved_after_a_copy\"" {
            continue;
        }
        let (call, t, h) = (0..m.nodes.len())
            .find_map(|n| match &m.nodes[n].instr {
                EmbedInstr::Call { args } => args.iter().find_map(|&(t, is_mut)| {
                    let g = m.groups.get(t)?;
                    let cell = g.len() == 1
                        && g[0].path.is_empty()
                        && !g[0].wild
                        && rc.handle.get(g[0].root).is_some_and(Option::is_some);
                    (is_mut && cell).then_some((n, t, g[0].root))
                }),
                _ => None,
            })
            .expect("a call with a reference to a handle");
        assert!(
            (0..m.nodes.len()).any(|k| m.nodes[k].succs.contains(&call)
                && matches!(m.nodes[k].instr, EmbedInstr::Borrow { dst, x } if dst == t && x == h)),
            "{name}: a `Borrow` of the handle before the call"
        );
        let mut bad = m;
        bad.groups[t][0].path = vec![0];
        assert!(!rc_moves_ok(&bad, &rows, &r, rc), "{name}");
    }
}

/// The first store into a list that holds no reference gives the list a
/// version of its own (`Holders::first_stores`, corpus program 534). The
/// mirror binds the version at the store node as a `Copy` of the stored
/// reference (`first_binds`). In `fill` the call of `f` can change a place
/// of the caller before the store: the checker accepts the body, and the
/// mirror holds. In `late_change` a second change of `v` comes after the
/// store: the mirror passes the embedding check, and its facts have a use of an
/// invalid reference, as the checker says (W0301). Mutations: with no
/// binding at the store, the later use of the version is a use of an
/// unbound variable; with no use of the stored reference at the store, the
/// facts do not have the use of the `Copy`.
#[test]
fn the_first_store_into_a_list_binds_a_copy_of_the_stored_reference() {
    let src = "fn fill(f: fn() -> &u64) {
    let l = Vec.new()
    l.push(f())
    print(l[0])
}

fn early_change() {
    let v = [1, 2]
    let l = Vec.new()
    v.push(3)
    l.push(&v[0])
    print(l[0])
}

fn late_change() {
    let v = [1, 2]
    let l = Vec.new()
    v.push(3)
    l.push(&v[0])
    v.push(4)
    print(l[0])
}

fn main() {}
";
    let (_, codes) = mirrors_of(src);
    assert_eq!(
        codes,
        vec!["W0301".to_string()],
        "only `late_change` is W0301"
    );
    let body = |name: &str| -> EmbedBody {
        mirrors_of(src)
            .0
            .into_iter()
            .find(|c| c.0 == name)
            .unwrap_or_else(|| panic!("no component `{name}`"))
            .1
            .into_iter()
            .next()
            .and_then(|b| b.1.ok())
            .unwrap_or_else(|| panic!("`{name}` is out"))
    };
    // The store node: a `Copy` whose source the node before it (the call
    // of `push`) uses.
    let store = |m: &EmbedBody| {
        (0..m.nodes.len())
            .find(|&n| {
                let EmbedInstr::Copy { src, .. } = m.nodes[n].instr else {
                    return false;
                };
                m.nodes.iter().any(|d| {
                    d.succs == vec![n]
                        && matches!(&d.instr, EmbedInstr::Call { args }
                            if args.iter().any(|a| a.0 == src))
                })
            })
            .expect("a copy at the store")
    };
    for name in ["fill", "early_change"] {
        let m = body(name);
        assert!(
            embed_errors(&m).is_empty(),
            "{name}: {:?}",
            embed_errors(&m)
        );
        assert!(accepts(&m), "{name}");
        let at = store(&m);
        let mut bad = body(name);
        bad.nodes[at].instr = EmbedInstr::Nop;
        assert!(
            !embed_errors(&bad).is_empty() || !accepts(&bad),
            "{name}: the store with no binding"
        );
        let EmbedInstr::Copy { src, .. } = m.nodes[at].instr else {
            unreachable!()
        };
        let mut bad = body(name);
        bad.nodes[at].uses.retain(|&u| u != src);
        assert!(
            !embed_errors(&bad).is_empty(),
            "{name}: the store with no use of the stored reference"
        );
    }
    let m = body("late_change");
    assert!(embed_errors(&m).is_empty(), "{:?}", embed_errors(&m));
    assert!(!accepts(&m), "the change after the store is W0301");
    store(&m);
}
