//! The mirror of the reference fragment of a component for the embedding
//! check (`weft_verified::ir_embed`; track P stage P4, part 2; the design:
//! `docs/plan/p4-l2ir.md`).
//!
//! [`mirror`] builds the mirror from the IR statements of the fact nodes and
//! from the facts. The instruction of a node that binds a reference comes
//! from its IR statement: a `Ref` of a whole local is a `Borrow`, a `Ref` of
//! `(*s)[i]` is a `Child` with label 0, a `Ref` of
//! `(*s).f[i]` is a `Child` of the variable of `s`, and a copy of a
//! reference local is a `Copy`. The check then compares the groups and the
//! facts of the checker with these instructions. Each other node is the
//! `Main` node of a call in B1: it uses the references that the facts use
//! there, and it changes the place of each reference that the facts mutate
//! there.
//!
//! The reference parameters (the kills at the entry node of parameter
//! locals) are bound at the start. For a local with versions, a binding
//! statement binds the version whose group fits its instruction; each other
//! kill of a version is its end (part 3).
//!
//! A component that the fragment does not cover gives an error with the
//! reason. The verified check proves nothing about it.

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::{FnFacts, NodeId, PlaceId, StepKind, VarId};
use weft_ir::{Proj, Rvalue, StmtKind};
use weft_verified::ir_embed::{EmbedBody, EmbedGroup, EmbedInstr, EmbedNode};

use super::nodes::{NodeKey, Phase, TERM};
use super::vars::VarKey;
use super::Component;

/// Why a component is not in the fragment.
pub type Out = &'static str;

/// The group of each reference variable: its one place as a root and a
/// path of labels. A label `l` is the pair of steps `.l[]`.
fn groups(f: &FnFacts) -> Result<BTreeMap<VarId, (PlaceId, EmbedGroup)>, Out> {
    let mut places: BTreeMap<VarId, Vec<PlaceId>> = BTreeMap::new();
    for &(v, p) in &f.points_into {
        let e = places.entry(v).or_default();
        if !e.contains(&p) {
            e.push(p);
        }
    }
    let mut out = BTreeMap::new();
    for (v, ps) in places {
        let [p] = ps.as_slice() else {
            return Err("a reference with more than one place");
        };
        let info = f.place(*p);
        let mut path = Vec::new();
        // The elements of a collection root: label 0.
        let rest = match info.steps.split_first() {
            Some((s, rest)) if s.kind == StepKind::Elem => {
                path.push(0);
                rest
            }
            _ => info.steps.as_slice(),
        };
        for pair in rest.chunks(2) {
            match pair {
                [a, b] => match (a.kind, b.kind) {
                    (StepKind::Field { id }, StepKind::Elem) => path.push(id),
                    _ => return Err("a place that is not a group path"),
                },
                _ => return Err("a place that is not a group path"),
            }
        }
        let root = usize::try_from(info.root.0).map_err(|_| "a root id out of range")?;
        out.insert(v, (*p, EmbedGroup { root, path }));
    }
    Ok(out)
}

/// True if place `a` is a strict prefix of place `b`.
fn strictly_above(f: &FnFacts, a: PlaceId, b: PlaceId) -> bool {
    let mut cur = f.place(b).parent;
    while let Some(q) = cur {
        if q == a {
            return true;
        }
        cur = f.place(q).parent;
    }
    false
}

/// The local of each variable of the owner of a local of the entry body:
/// its `S` variable and the variables of its versions.
fn locals_of(c: &Component) -> BTreeMap<VarId, weft_ir::LocalId> {
    let mut out = BTreeMap::new();
    for key in c.emitted.vars.keys() {
        if let VarKey::S(b, l) = key {
            if *b == c.entry {
                if let Some(v) = c.emitted.vars.get(key) {
                    out.insert(v, *l);
                }
            }
        }
    }
    for part in &c.emitted.parts {
        if part.key.0 == c.entry && part.steps.is_empty() {
            for &v in &part.vars {
                out.insert(v, part.key.1);
            }
        }
    }
    out
}

/// The binding of statement `st`: the variable that it binds (one of
/// `cands`, the killed variables with a local) and its instruction. For a
/// local with versions, the bound version is the one whose group is the
/// group of the instruction. `None` if the statement binds no reference.
fn statement_binding(
    c: &Component,
    f: &FnFacts,
    st: &StmtKind,
    cands: &[usize],
    used_of: &dyn Fn(weft_ir::LocalId) -> Vec<usize>,
    group_of: &dyn Fn(usize) -> Option<(usize, Vec<u32>)>,
    local_of: &dyn Fn(usize) -> Option<weft_ir::LocalId>,
) -> Result<Option<(usize, EmbedInstr)>, Out> {
    let StmtKind::Assign(lhs, rv) = st else {
        return Ok(None);
    };
    if !lhs.proj.is_empty() {
        return Ok(None);
    }
    let dsts: Vec<usize> = cands
        .iter()
        .copied()
        .filter(|&d| local_of(d) == Some(lhs.local))
        .collect();
    if dsts.is_empty() {
        return Ok(None);
    }
    let fits = |d: usize, root: usize, path: &[u32]| {
        group_of(d).is_some_and(|(r, p)| r == root && p == path)
    };
    // A child or a copy of a used version of local `l`: the pair whose
    // groups fit.
    let from = |l: weft_ir::LocalId, label: Option<u32>| -> Option<(usize, usize)> {
        for &d in &dsts {
            for s in used_of(l) {
                let Some((root, mut path)) = group_of(s) else {
                    continue;
                };
                path.extend(label);
                if fits(d, root, &path) {
                    return Some((d, s));
                }
            }
        }
        None
    };
    let out = match rv {
        Rvalue::Ref(q) => match q.proj.as_slice() {
            [] => {
                let root = c
                    .emitted
                    .roots
                    .local_roots()
                    .find(|(key, _)| *key == (c.entry, q.local))
                    .map(|(_, r)| r)
                    .ok_or("a borrow of a local with no root")?;
                let x =
                    usize::try_from(f.place(root).root.0).map_err(|_| "a root id out of range")?;
                dsts.iter()
                    .copied()
                    .find(|&d| fits(d, x, &[]))
                    .map(|dst| (dst, EmbedInstr::Borrow { dst, x }))
            }
            [Proj::Deref(weft_ir::DerefKind::Ref), Proj::Index(_)] => from(q.local, Some(0))
                .map(|(dst, src)| (dst, EmbedInstr::Child { dst, src, label: 0 })),
            [Proj::Deref(weft_ir::DerefKind::Ref), Proj::Field(fi), Proj::Index(_)] => {
                from(q.local, Some(fi.0)).map(|(dst, src)| {
                    (
                        dst,
                        EmbedInstr::Child {
                            dst,
                            src,
                            label: fi.0,
                        },
                    )
                })
            }
            _ => return Err("a borrow that is not in the fragment"),
        },
        Rvalue::Use(weft_ir::Operand::Copy(s) | weft_ir::Operand::Move(s)) if s.proj.is_empty() => {
            from(s.local, None).map(|(dst, src)| (dst, EmbedInstr::Copy { dst, src }))
        }
        _ => return Err("a binding that is not in the fragment"),
    };
    out.map(Some).ok_or("no version fits the binding")
}

/// Builds the mirror of component `c` of program `p`. `gen` is
/// `invalidated_at` of the checker on the facts of the component.
///
/// # Errors
///
/// The reason when the component is not in the fragment.
#[allow(clippy::too_many_lines)]
pub fn mirror(
    p: &weft_ir::Program,
    c: &Component,
    gen: &BTreeSet<(VarId, NodeId)>,
) -> Result<EmbedBody, Out> {
    let f = &c.facts;
    let e = &c.emitted;
    if !e.closure_entries.is_empty()
        || !e.clause_entries.is_empty()
        || !e.handled_entries.is_empty()
    {
        return Err("closures, clauses or handled bodies");
    }
    let body = p.bodies.get(c.entry.index()).ok_or("no body")?;
    let nn = f.nodes.len();
    let mut keys: Vec<Option<NodeKey>> = vec![None; nn];
    for (k, n) in e.table.iter() {
        if k.body != c.entry {
            return Err("a node of another body");
        }
        if let Some(slot) = keys.get_mut(n.index()) {
            *slot = Some(*k);
        }
    }
    let gs = groups(f)?;
    let index: BTreeMap<VarId, usize> = gs.keys().enumerate().map(|(i, v)| (*v, i)).collect();
    let locals = locals_of(c);
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(a, b) in &f.cfg_edge {
        if let Some(s) = succs.get_mut(a.index()) {
            s.push(b.index());
        }
    }
    let mut kill: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in &f.rebound_at {
        if let (Some(&i), Some(k)) = (index.get(&v), kill.get_mut(n.index())) {
            k.push(i);
        }
    }
    let mut uses: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in &f.uses {
        if let (Some(&i), Some(u)) = (index.get(&v), uses.get_mut(n.index())) {
            u.push(i);
        }
    }
    let mut gens: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in gen {
        if let (Some(&i), Some(g)) = (index.get(&v), gens.get_mut(n.index())) {
            g.push(i);
        }
    }
    let mut muts: Vec<Vec<PlaceId>> = vec![Vec::new(); nn];
    for &(n, m) in &f.mutates_at {
        if let Some(x) = muts.get_mut(n.index()) {
            x.push(m);
        }
    }
    let vars: Vec<VarId> = gs.keys().copied().collect();
    let group_of = |i: usize| vars.get(i).and_then(|v| gs.get(v)).map(|g| &g.1);
    let local_of = |i: usize| vars.get(i).and_then(|v| locals.get(v)).copied();
    let mut per_local: BTreeMap<weft_ir::LocalId, usize> = BTreeMap::new();
    for i in 0..vars.len() {
        if let Some(l) = local_of(i) {
            *per_local.entry(l).or_default() += 1;
        }
    }
    // A version of a local with more than one (track P stage P1).
    let is_version =
        |i: usize| local_of(i).is_some_and(|l| per_local.get(&l).is_some_and(|&k| k > 1));
    // The used variables of local `l` at node `n`.
    let used_of = |n: usize, l: weft_ir::LocalId| -> Vec<usize> {
        uses.get(n)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .copied()
            .filter(|&i| local_of(i) == Some(l))
            .collect()
    };
    if e.entry_node != NodeId(0) {
        return Err("an entry that is not node 0");
    }
    let mut params = Vec::new();
    let mut nodes = Vec::with_capacity(nn);
    for n in 0..nn {
        // A use of two versions of one local: a join of the paths that give
        // the local its values. B1 has one variable for each use.
        let mut seen_locals = BTreeSet::new();
        for &i in uses.get(n).map_or(&[][..], Vec::as_slice) {
            if let Some(l) = local_of(i) {
                if !seen_locals.insert(l) {
                    return Err("a use of two versions of a local (a join)");
                }
            }
        }
        let k = kill.get(n).cloned().unwrap_or_default();
        let bound = if n == 0 {
            // The reference parameters are bound at the start (to the places
            // of the caller); the checker kills them at the entry node.
            for &v in &k {
                if !local_of(v).is_some_and(|l| body.params.contains(&l)) {
                    return Err("a kill at the entry that is not a parameter");
                }
                params.push(v);
            }
            None
        } else {
            let st = keys
                .get(n)
                .copied()
                .flatten()
                .filter(|key| key.phase == Phase::Main && key.at != TERM)
                .and_then(|key| {
                    body.blocks
                        .get(key.block.index())?
                        .stmts
                        .get(key.at as usize)
                });
            match st {
                Some(st) if !k.is_empty() => {
                    let cands: Vec<usize> = k
                        .iter()
                        .copied()
                        .filter(|&d| local_of(d).is_some())
                        .collect();
                    statement_binding(
                        c,
                        f,
                        &st.kind,
                        &cands,
                        &|l| used_of(n, l),
                        &|i| group_of(i).map(|g| (g.root, g.path.clone())),
                        &local_of,
                    )?
                }
                _ => None,
            }
        };
        // Each other kill is the end of an old version.
        let dst = bound.as_ref().map(|b| b.0);
        if n != 0 && k.iter().any(|&v| Some(v) != dst && !is_version(v)) {
            return Err("a kill that is not a binding or the end of a version");
        }
        let instr = if let Some((_, instr)) = bound {
            instr
        } else {
            // A call in B1: the used references, and the changed ones.
            let used: Vec<usize> = uses.get(n).cloned().unwrap_or_default();
            let ms = muts.get(n).map_or(&[][..], Vec::as_slice);
            let mut args = Vec::new();
            for &i in &used {
                let v = vars.get(i).ok_or("a variable out of range")?;
                let place = gs.get(v).map(|g| g.0).ok_or("no group")?;
                args.push((i, ms.contains(&place)));
            }
            // A change of a place that no used reference names, above the
            // place of a reference: B1 cannot state it.
            for &m in ms {
                let named = args.iter().any(|&(i, _)| {
                    vars.get(i)
                        .and_then(|v| gs.get(v))
                        .is_some_and(|g| g.0 == m)
                });
                if !named && gs.values().any(|g| strictly_above(f, m, g.0)) {
                    return Err("a change of a place with no reference to it");
                }
            }
            if args.is_empty() {
                EmbedInstr::Nop
            } else {
                EmbedInstr::Call { args }
            }
        };
        nodes.push(EmbedNode {
            instr,
            succs: succs.get(n).cloned().unwrap_or_default(),
            kill: k,
            uses: uses.get(n).cloned().unwrap_or_default(),
            gen: gens.get(n).cloned().unwrap_or_default(),
        });
    }
    Ok(EmbedBody {
        nodes,
        groups: gs.into_values().map(|(_, g)| g).collect(),
        params,
    })
}
