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
//! - each binding of the facts of a version of a local, at a node of the
//!   mirror with an IR location, is a store at that node into the storage
//!   of the local (complete), but a binding of a captured local (`Kept`,
//!   `ByRef`) at a terminator that runs other code (the mirror states that
//!   change: `spec_touches`);
//! - the root of each store (not through a reference) is the root that α
//!   (`weft_sema::factgen::alpha::alpha`) gives the written place, also for
//!   the cell of a `Kept` capture; a store into a local with no root gets a
//!   new root from α.
//!
//! The test also prints how many stores the premise of
//! `thm_glue_w0301_homes` covers (a binding of a variable with that home,
//! or a node that changes the root). Each store that it does not cover (an
//! open store) writes a root that no load of the mirror reads.
//!
//! The second test runs the verified check of the stores
//! (`weft_verified::ir_stores::stores_ok`) on each mirror in the fragment.
//! The check must accept each mirror, and it must refuse each mirror after
//! a change that the mirror does not explain (a lost store, or an added
//! store that can write each root).

#![allow(clippy::unwrap_used, clippy::expect_used)]

use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::Path;

use weft_check::check_source;
use weft_facts::VarId;
use weft_ir::{BodyId, BodyKind, CaptureMode, LocalId, LocalKind, Rvalue, StmtKind, TermKind};
use weft_sema::factgen::alpha::{alpha, owner_local};
use weft_sema::factgen::nodes::{NodeKey, Phase, TERM};
use weft_sema::factgen::stores::{fact_keys, ir_stores, node_keys, IrStore, StoreKind, StoreTo};
use weft_sema::factgen::vars::VarKey;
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

/// Node `n` of mirror `b` comes right after calls that can change the
/// storage of root `x` (`ir_stores::spec_after_call`): it is not the entry,
/// and each node with an edge into it is a call that `touches` the root.
fn after_call(b: &EmbedBody, n: usize, x: usize) -> bool {
    n != 0
        && b.nodes.iter().enumerate().all(|(p, d)| {
            !d.succs.contains(&n)
                || (matches!(
                    d.instr,
                    EmbedInstr::Call { .. }
                        | EmbedInstr::CallRet { .. }
                        | EmbedInstr::Invoke { .. }
                        | EmbedInstr::CallClo { .. }
                ) && touches(b, p, x))
        })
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
    // The bindings of the facts that the test compares with the stores.
    let mut bindings = 0usize;
    // The bindings of a captured local by a run of other code.
    let mut by_code = 0usize;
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
            // The local of each version of a local (`VarKey::S`, and a part
            // with no steps), and the root of each local.
            let mut locals: BTreeMap<VarId, (BodyId, LocalId)> = BTreeMap::new();
            for key in comp.emitted.vars.keys() {
                if let VarKey::S(b, l) = key {
                    if let Some(v) = comp.emitted.vars.get(key) {
                        locals.insert(v, (*b, *l));
                    }
                }
            }
            for part in &comp.emitted.parts {
                if part.steps.is_empty() {
                    for &v in &part.vars {
                        locals.insert(v, part.key);
                    }
                }
            }
            let local_root: BTreeMap<(BodyId, LocalId), usize> = comp
                .emitted
                .roots
                .local_roots()
                .map(|(k, r)| (k, comp.facts.place(r).root.0 as usize))
                .collect();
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
                let stores = ir_stores(&prog.program, comp, &at);
                // Complete: each binding of the facts of a version of a local
                // at a node of the mirror with an IR location is a store at
                // that node into the storage of the local.
                let pos: BTreeMap<weft_facts::NodeId, usize> =
                    m.nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
                for &(v, n) in &comp.facts.rebound_at {
                    let (Some(&i), Some(&key)) = (pos.get(&n), locals.get(&v)) else {
                        continue;
                    };
                    if at.get(i).copied().flatten().is_none() {
                        continue;
                    }
                    bindings += 1;
                    let x = local_root.get(&key).copied();
                    let found = stores.iter().any(|s| {
                        s.node == i
                            && match s.to {
                                StoreTo::Root(y) => Some(y) == x,
                                StoreTo::Untracked(b, l) => (b, l) == key,
                                StoreTo::Through(..) | StoreTo::Frames | StoreTo::Unknown => true,
                            }
                    });
                    // A run of other code (a closure, a clause, a task) that
                    // writes a captured local (`Kept`, `ByRef`) is no store of
                    // the list: the mirror states it (`spec_touches`).
                    let code = matches!(
                        at.get(i).copied().flatten().and_then(|k| {
                            prog.program
                                .body(k.body)?
                                .blocks
                                .get(k.block.index())
                                .map(|b| &b.term.kind)
                        }),
                        Some(
                            TermKind::Call { .. }
                                | TermKind::Perform { .. }
                                | TermKind::Resume { .. }
                                | TermKind::Spawn { .. }
                                | TermKind::Fork { .. }
                                | TermKind::Join { .. }
                        )
                    ) && at.get(i).copied().flatten().is_some_and(|k| k.at == TERM);
                    let captured = prog.program.closures.iter().any(|c| {
                        c.captures.iter().any(|x| {
                            matches!(x.mode, CaptureMode::Kept | CaptureMode::ByRef)
                                && owner_local(&prog.program, c.maker, x.source.local).ok()
                                    == Some(key)
                        })
                    });
                    // A clause of a handler that gives a local of the site a
                    // new value (an upvar of the clause body) binds it at the
                    // node that runs the clause.
                    let by_clause = prog.program.bodies.iter().enumerate().any(|(bi, cb)| {
                        matches!(cb.kind, BodyKind::Clause(..))
                            && cb.locals.iter().enumerate().any(|(li, d)| {
                                matches!(d.kind, LocalKind::Upvar(_))
                                    && match (u32::try_from(bi), u32::try_from(li)) {
                                        (Ok(bi), Ok(li)) => {
                                            owner_local(&prog.program, BodyId(bi), LocalId(li)).ok()
                                                == Some(key)
                                        }
                                        _ => false,
                                    }
                            })
                    });
                    // A callee that gets a reference to the local puts its first
                    // references into it (`first_stores`, corpus program 407).
                    // The store is in the callee.
                    let lent = prog.program.body(key.0).is_some_and(|b| {
                        b.blocks.iter().flat_map(|x| &x.stmts).any(|x| {
                            matches!(&x.kind, StmtKind::Assign(_, Rvalue::Ref(q))
                                if q.local == key.1 && q.proj.is_empty())
                        })
                    });
                    if !found && code && (captured || by_clause || lent) {
                        by_code += 1;
                        continue;
                    }
                    if !found {
                        failures.push(format!(
                            "{name} `{fname}` body {k}: the facts bind {v:?} of {key:?} at {:?}, with no store",
                            at.get(i)
                        ));
                    }
                }
                for s in stores {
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
                        StoreTo::Unknown => {
                            failures.push(format!(
                                "{name} `{fname}`: a store that the list does not know: {s:?}"
                            ));
                            "unknown"
                        }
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
                        // An open store writes a root that no load reads:
                        // the check of the stores reads only load roots.
                        if let (false, StoreTo::Root(x)) = (ok, s.to) {
                            if load_roots(b).contains(&x) {
                                failures.push(format!(
                                    "{name} `{fname}` body {k}: open store {s:?} into a load root"
                                ));
                            }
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
    eprintln!("  stores with the root of α: {alpha_checked}; bindings with a store: {}, by other code: {by_code}", bindings - by_code);
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(
        mirrors > 1000 && root_refs > 0,
        "{mirrors} mirrors, {root_refs} stores"
    );
}

/// The roots of the places that the facts change (`mutates_at`) at a node
/// of the facts that `map` gives the mirror node `n` (`spec_facts_change`
/// of `ir_stores`).
fn changed_roots(
    rows: &weft_verified::copies::FactRows,
    map: &weft_verified::ir_refine::Refinement,
    n: usize,
) -> BTreeSet<usize> {
    rows.mutates_at
        .iter()
        .filter(|&&(f, _)| map.node_of.get(f).copied().flatten() == Some(n))
        .filter_map(|&(_, p)| rows.places.get(p).map(|q| q.root))
        .collect()
}

/// The roots that a load of mirror `b` reads (`spec_load_root` of
/// `ir_stores`).
fn load_roots(b: &EmbedBody) -> BTreeSet<usize> {
    b.nodes
        .iter()
        .filter_map(|d| match d.instr {
            EmbedInstr::Load { src, .. } => b.groups.get(src)?.first().map(|g| g.root),
            _ => None,
        })
        .collect()
}

/// The verified check of the stores (`ir_stores::stores_ok`) accepts each
/// mirror in the fragment, and it refuses each mirror after a change that
/// the mirror does not explain:
///
/// - the list loses the stores at a node that binds a variable with the
///   home of a load root (but not at a node right after calls that can
///   change that root, `spec_after_call`: the check needs no store there);
/// - the list gets a store at a node that can write each root, at a node
///   that does not change a load root and binds no variable with that home.
///
/// The verified check of the stores through a reference
/// (`ir_stores::via_ok`) accepts each mirror too, and it refuses each list
/// in which a store through a reference gets another variable whose groups
/// do not have a root that the facts change at the node.
#[test]
fn the_check_of_the_stores_accepts_each_mirror_and_refuses_each_change() {
    use weft_verified::ir_stores::{stores_ok, via_ok, IrStore as VStore, StoreRoot};
    let mut failures: Vec<String> = Vec::new();
    let (mut mirrors, mut with_loads, mut vias) = (0usize, 0usize, 0usize);
    let (mut dropped, mut added, mut wrong_vars) = (0usize, 0usize, 0usize);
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
            let fname = &comp.facts.name;
            let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
            let Ok(ms) = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen) else {
                continue;
            };
            let graph =
                weft_check::proof::fact_graph(&comp.facts, &gen).expect("the rows are in range");
            let rows = comp.facts.rows();
            for (k, m) in ms.iter().enumerate() {
                let Ok(b) = &m.mirror else {
                    continue;
                };
                mirrors += 1;
                let raw = ir_stores(&prog.program, comp, &m.keys);
                let st = weft_sema::factgen::stores::to_verified(&prog.program, comp, m, &raw);
                vias += st
                    .iter()
                    .filter(|s| matches!(s.to, StoreRoot::Via(_)))
                    .count();
                if !stores_ok(b, &m.homes, &st) {
                    failures.push(format!(
                        "{name} `{fname}` body {k}: the check refuses the stores"
                    ));
                    continue;
                }
                let map = weft_sema::factgen::embed::refinement(&graph, m)
                    .expect("the map of the body is in range");
                if !via_ok(b, &rows, &map, &st) {
                    failures.push(format!(
                        "{name} `{fname}` body {k}: the check of the stores through a reference \
                         refuses the stores"
                    ));
                    continue;
                }
                // Give each store through a reference another variable whose
                // groups do not have a root that the facts change at the
                // node: the check must refuse it.
                for (i, s) in st.iter().enumerate() {
                    if !matches!(s.to, StoreRoot::Via(_)) {
                        continue;
                    }
                    let changed = changed_roots(&rows, &map, s.node);
                    for w in 0..b.groups.len() {
                        let has = |x: usize| b.groups[w].iter().any(|g| g.root == x);
                        if changed.iter().all(|&x| has(x)) {
                            continue;
                        }
                        let mut other = st.clone();
                        other[i].to = StoreRoot::Via(w);
                        wrong_vars += 1;
                        if via_ok(b, &rows, &map, &other) {
                            failures.push(format!(
                                "{name} `{fname}` body {k}: a store through variable {w} at node {}, \
                                 but the check accepts",
                                s.node
                            ));
                        }
                    }
                }
                let roots = load_roots(b);
                if roots.is_empty() {
                    continue;
                }
                with_loads += 1;
                let binds_home = |n: usize, x: usize| {
                    b.nodes
                        .get(n)
                        .and_then(|d| bound(&d.instr))
                        .is_some_and(|v| m.homes.get(v).copied().flatten() == Some(x))
                };
                for n in 0..b.nodes.len() {
                    // Drop the stores at a node that binds a variable with
                    // the home of a load root.
                    if roots
                        .iter()
                        .any(|&x| binds_home(n, x) && !after_call(b, n, x))
                    {
                        let less: Vec<VStore> =
                            st.iter().filter(|s| s.node != n).copied().collect();
                        dropped += 1;
                        if stores_ok(b, &m.homes, &less) {
                            failures.push(format!(
                                "{name} `{fname}` body {k}: no store at node {n}, but the check accepts"
                            ));
                        }
                    }
                    // Add a store that can write each root at a node that
                    // does not explain a load root.
                    if roots
                        .iter()
                        .any(|&x| !binds_home(n, x) && !touches(b, n, x))
                    {
                        let mut more = st.clone();
                        more.push(VStore {
                            node: n,
                            to: StoreRoot::Any,
                        });
                        added += 1;
                        if stores_ok(b, &m.homes, &more) {
                            failures.push(format!(
                                "{name} `{fname}` body {k}: a store at node {n}, but the check accepts"
                            ));
                        }
                    }
                }
            }
        }
    }
    eprintln!(
        "stores check: {mirrors} mirrors accepted ({with_loads} with a load, {vias} stores through \
         a reference variable); refused: {dropped} lists with a lost store, {added} with an added store, \
         {wrong_vars} with another variable of a store through a reference"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(
        mirrors > 1000 && with_loads > 0 && dropped > 0 && added > 0 && vias > 0 && wrong_vars > 0,
        "{mirrors} mirrors, {with_loads} with a load, {dropped} dropped, {added} added, {vias} via, \
         {wrong_vars} other variables"
    );
}

/// The roots at which the facts own fact variable `v` (`spec_owned` of
/// `ir_held`): the roots of the places `q` of the rows `owner(q, v)`.
fn owned_roots(rows: &weft_verified::copies::FactRows, v: usize) -> BTreeSet<usize> {
    rows.owner
        .iter()
        .filter(|&&(_, w)| w == v)
        .filter_map(|&(q, _)| rows.places.get(q).map(|p| p.root))
        .collect()
}

/// The home of each variable of the facts is the root of its owner in the
/// facts (trusted-base item T5). The verified check
/// `ir_held::homes_owned` accepts the pairs of each mirror in the fragment,
/// and the verified `ir_held::mirror_homes` gives the homes of the mirror
/// from all the pairs. So the variables of the facts of one mirror variable
/// all have an owner row of one root, or all have no owner row (each
/// version of a local has the owner row of the local). The check refuses
/// each pair with a wrong root: another root, no root for an owned
/// variable, or a root for a variable that the facts do not own.
///
/// The homes and the stores of the IR do not read one table now: the homes
/// come from the owner rows of the facts, the roots of the stores from the
/// roots of the locals. So a wrong root of a local on one side is seen. The
/// test gives the owner rows of each load root of a mirror another root (as
/// a wrong root of the local would), makes the mirrors again, and the
/// verified checks (`held_ok`, `stores_ok`) must refuse the mirror.
#[test]
fn the_homes_are_the_owner_roots_of_the_facts_and_a_wrong_root_is_refused() {
    use weft_verified::ir_held::{held_ok, homes_owned, mirror_homes};
    use weft_verified::ir_stores::stores_ok;
    let mut failures: Vec<String> = Vec::new();
    let (mut mirrors, mut homes, mut wrong, mut moved) = (0usize, 0usize, 0usize, 0usize);
    let mut unowned = 0usize;
    let (mut by_held, mut by_stores, mut by_out) = (0usize, 0usize, 0usize);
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
            let fname = &comp.facts.name;
            let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
            let Ok(ms) = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen) else {
                continue;
            };
            let rows = comp.facts.rows();
            for (k, m) in ms.iter().enumerate() {
                let Ok(b) = &m.mirror else {
                    continue;
                };
                mirrors += 1;
                if !homes_owned(&rows, &m.home_vars, &m.pairs) {
                    failures.push(format!(
                        "{name} `{fname}` body {k}: the homes are not the owner roots"
                    ));
                    continue;
                }
                if mirror_homes(b, &m.pairs).as_ref() != Some(&m.homes) {
                    failures.push(format!(
                        "{name} `{fname}` body {k}: the homes are not those of `mirror_homes`"
                    ));
                    continue;
                }
                homes += m.pairs.iter().filter(|p| p.1.is_some()).count();
                unowned += m.pairs.iter().filter(|p| p.1.is_none()).count();
                // A wrong root in each pair.
                for (i, &(w, h)) in m.pairs.iter().enumerate() {
                    let v = m.home_vars[i];
                    let others: Vec<Option<usize>> = match h {
                        Some(x) => vec![None, Some((x + 1) % rows.roots.max(2))],
                        None => vec![Some(0)],
                    };
                    for o in others {
                        if o.is_some_and(|x| owned_roots(&rows, v).contains(&x)) {
                            continue;
                        }
                        let mut bad = m.pairs.clone();
                        bad[i] = (w, o);
                        wrong += 1;
                        if homes_owned(&rows, &m.home_vars, &bad) {
                            failures.push(format!(
                                "{name} `{fname}` body {k}: home {o:?} for variable {v}, but the \
                                 check accepts"
                            ));
                        }
                    }
                }
                // A wrong root of a local of each load root on the side of
                // the homes only: the owner rows of all the variables of that
                // root, or of one of them, get the root place of another
                // root.
                for x in load_roots(b) {
                    let Some(y) = rows
                        .places
                        .iter()
                        .position(|p| p.parent.is_none() && p.root != x)
                    else {
                        continue;
                    };
                    let y = weft_facts::PlaceId(u32::try_from(y).expect("a place id"));
                    let at_x = |q: weft_facts::PlaceId| {
                        rows.places.get(q.index()).is_some_and(|p| p.root == x)
                    };
                    let owned: BTreeSet<VarId> = comp
                        .facts
                        .owner
                        .iter()
                        .filter(|o| at_x(o.0))
                        .map(|o| o.1)
                        .collect();
                    if owned.is_empty() {
                        continue;
                    }
                    let one: Vec<Option<VarId>> = std::iter::once(None)
                        .chain(owned.iter().map(|&v| Some(v)))
                        .collect();
                    for which in one {
                        let mut c2 = comp.clone();
                        for o in &mut c2.facts.owner {
                            if at_x(o.0) && which.is_none_or(|v| v == o.1) {
                                o.0 = y;
                            }
                        }
                        moved += 1;
                        let Ok(ms2) = weft_sema::factgen::embed::mirrors(&prog.program, &c2, &gen)
                        else {
                            by_out += 1;
                            continue;
                        };
                        let Some(Ok(b2)) = ms2.get(k).map(|m2| &m2.mirror) else {
                            by_out += 1;
                            continue;
                        };
                        let m2 = &ms2[k];
                        if !held_ok(b2, &m2.homes) {
                            by_held += 1;
                            continue;
                        }
                        let raw = ir_stores(&prog.program, &c2, &m2.keys);
                        let st =
                            weft_sema::factgen::stores::to_verified(&prog.program, &c2, m2, &raw);
                        if !stores_ok(b2, &m2.homes, &st) {
                            by_stores += 1;
                            continue;
                        }
                        failures.push(format!(
                            "{name} `{fname}` body {k}: the owner rows of root {x} ({which:?}) \
                             have another root, but the checks accept the mirror"
                        ));
                    }
                }
            }
        }
    }
    eprintln!(
        "homes check: {mirrors} mirrors accepted ({homes} homes, {unowned} pairs with no owner); refused: {wrong} wrong homes; \
         {moved} wrong owner roots of a load root (refused: {by_held} by held_ok, {by_stores} by \
         stores_ok, {by_out} out of the fragment)"
    );
    assert!(failures.is_empty(), "{}", failures.join("\n"));
    assert!(
        mirrors > 1000 && homes > 0 && wrong > 0 && moved > 0,
        "{mirrors} mirrors, {homes} homes, {wrong} wrong homes, {moved} moved owners"
    );
}

/// Track P, item T8 of `docs/plan/trusted-base.md`: the list of the stores
/// knows the writes of each IR location that the fact generator gives a
/// node. A key that names no block, no statement, or a terminator with a
/// phase that the list does not know gives a store that the list does not
/// know (`StoreTo::Unknown`). The verified check reads it as a store that
/// can write each root (`StoreRoot::Any`), so a mirror with a load can not
/// be proved with it. Before, such a key gave no store, with no error.
#[test]
fn a_location_that_the_list_does_not_know_is_a_store_to_each_root() {
    use weft_sema::factgen::nodes::NORMAL;
    use weft_verified::ir_stores::StoreRoot;
    let src = "fn f(v: &Vec<i32>) -> i32 {
    let a = v[0]
    a
}
";
    let c = check_source("unknown.wf", src, Options::from_markers(src));
    let built = weft_sema::irbuild::build(&c.analysis);
    let (prog, comps) = weft_sema::factgen::components_built(&c.analysis, built);
    let comps = comps.expect("the components build");
    let comp = comps
        .iter()
        .find(|k| k.facts.name == "f")
        .expect("a component of the function");
    let body = comp.entry;
    let blocks = prog.program.body(body).expect("the body").blocks.len();
    let goto = (0..blocks)
        .find(|&b| {
            matches!(
                prog.program.body(body).expect("the body").blocks[b]
                    .term
                    .kind,
                TermKind::Goto(_) | TermKind::Return
            )
        })
        .expect("a block that ends with a goto or a return");
    let key = |block: usize, at: u32, phase: Phase| NodeKey {
        body,
        block: weft_ir::BlockId(u32::try_from(block).expect("a small block")),
        at,
        phase,
        dest: NORMAL,
    };
    let keys = [
        // No block.
        Some(key(blocks + 5, TERM, Phase::Main)),
        // No statement.
        Some(key(goto, 10_000, Phase::Main)),
        // A phase that a goto or a return does not have.
        Some(key(goto, TERM, Phase::Exit)),
    ];
    let stores = ir_stores(&prog.program, comp, &keys);
    assert_eq!(stores.len(), 3, "{stores:?}");
    assert!(
        stores.iter().all(|s| s.to == StoreTo::Unknown),
        "{stores:?}"
    );
    let gen = weft_check::invalidated_at(&comp.facts).expect("the facts are well formed");
    let ms = weft_sema::factgen::embed::mirrors(&prog.program, comp, &gen).expect("the mirrors");
    let one = ms.first().expect("a mirror");
    let v = weft_sema::factgen::stores::to_verified(&prog.program, comp, one, &stores);
    assert_eq!(v.len(), 3, "{v:?}");
    assert!(v.iter().all(|s| s.to == StoreRoot::Any), "{v:?}");
}
