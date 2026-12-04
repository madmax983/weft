//! The mirror of the reference fragment of a component for the embedding
//! check (`weft_verified::ir_embed`; track P stage P4, part 2; the design:
//! `docs/plan/p4-l2ir.md`).
//!
//! [`mirrors`] builds the mirror of each body from the IR statements of the fact nodes and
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
//! Each closure body and each clause body of the component is an island of
//! the facts, with an entry node of its own (part 3, second step). Each one
//! is a mirror of its own ([`mirrors`]).
//!
//! The reference parameters (the kills at the entry node of parameter
//! locals) are bound at the start. The entry of a closure body or a clause
//! body binds all its kills at the start, and the captured references of the
//! maker that the body uses are parameters too. For a local with versions, a binding
//! statement binds the version whose group fits its instruction; each other
//! kill of a version is its end (part 3).
//!
//! A body that the fragment does not cover gives an error with the
//! reason. The verified check proves nothing about it.

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::{FnFacts, NodeId, PlaceId, StepKind, VarId};
use weft_ir::{BodyId, LocalId, Proj, Rvalue, StmtKind};
use weft_verified::ir_embed::{EmbedBody, EmbedGroup, EmbedInstr, EmbedNode};

use super::nodes::{NodeKey, Phase, TERM};
use super::vars::VarKey;
use super::Component;

/// Why a component is not in the fragment.
pub type Out = &'static str;

/// The group of each reference variable: its one place as a root and a
/// path of labels. A label `l` is the pair of steps `.l[]`. A variable with
/// no group gives the reason; a body that touches it is out of the
/// fragment.
fn groups(f: &FnFacts) -> BTreeMap<VarId, Result<(PlaceId, EmbedGroup), Out>> {
    let mut places: BTreeMap<VarId, Vec<PlaceId>> = BTreeMap::new();
    for &(v, p) in &f.points_into {
        let e = places.entry(v).or_default();
        if !e.contains(&p) {
            e.push(p);
        }
    }
    places
        .into_iter()
        .map(|(v, ps)| (v, group(f, &ps)))
        .collect()
}

/// The group of a variable with the places `ps`.
fn group(f: &FnFacts, ps: &[PlaceId]) -> Result<(PlaceId, EmbedGroup), Out> {
    let [p] = ps else {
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
    Ok((*p, EmbedGroup { root, path }))
}

/// The local that owns local `l` of body `b`: the site local of an upvar.
fn own(p: &weft_ir::Program, b: BodyId, l: LocalId) -> (BodyId, LocalId) {
    super::alpha::owner_local(p, b, l).unwrap_or((b, l))
}

/// The number of steps of place `p`.
fn place_depth(f: &FnFacts, p: PlaceId) -> usize {
    let mut n = 0;
    let mut cur = f.place(p).parent;
    while let Some(q) = cur {
        n += 1;
        cur = f.place(q).parent;
    }
    n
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

/// The local of each variable of the owner of a local: its `S` variable
/// and the variables of its versions.
fn locals_of(c: &Component) -> BTreeMap<VarId, (BodyId, LocalId)> {
    let mut out = BTreeMap::new();
    for key in c.emitted.vars.keys() {
        if let VarKey::S(b, l) = key {
            if let Some(v) = c.emitted.vars.get(key) {
                out.insert(v, (*b, *l));
            }
        }
    }
    for part in &c.emitted.parts {
        if part.steps.is_empty() {
            for &v in &part.vars {
                out.insert(v, part.key);
            }
        }
    }
    out
}

/// The binding of statement `st`: the variable that it binds (one of
/// `cands`, the killed variables with a local) and its instruction. For a
/// local with versions, the bound version is the one whose group is the
/// group of the instruction. `None` if the statement binds no reference.
/// `body` is the body of the statement.
fn statement_binding(
    p: &weft_ir::Program,
    c: &Component,
    (body, st): (BodyId, &StmtKind),
    cands: &[usize],
    used_of: &dyn Fn(LocalId) -> Vec<usize>,
    group_of: &dyn Fn(usize) -> Option<(usize, Vec<u32>)>,
    local_of: &dyn Fn(usize) -> Option<(BodyId, LocalId)>,
) -> Result<Option<(usize, EmbedInstr)>, Out> {
    let f = &c.facts;
    let StmtKind::Assign(lhs, rv) = st else {
        return Ok(None);
    };
    if !lhs.proj.is_empty() {
        return Ok(None);
    }
    let dsts: Vec<usize> = cands
        .iter()
        .copied()
        .filter(|&d| local_of(d) == Some(own(p, body, lhs.local)))
        .collect();
    if dsts.is_empty() {
        return Ok(None);
    }
    let fits = |d: usize, root: usize, path: &[u32]| {
        group_of(d).is_some_and(|(r, p)| r == root && p == path)
    };
    // A child or a copy of a used version of local `l`: the pair whose
    // groups fit.
    let from = |l: LocalId, label: Option<u32>| -> Option<(usize, usize)> {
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
                    .find(|(key, _)| *key == own(p, body, q.local))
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

/// The mirror of one body of a component: the entry body (with the handled
/// bodies that splice into it), a closure body or a clause body.
#[derive(Debug)]
pub struct Mirrored {
    /// The body.
    pub body: BodyId,
    /// The fact nodes of the body, in the order of the mirror: the entry
    /// node first.
    pub nodes: Vec<NodeId>,
    /// The mirror, or the reason when the body is not in the fragment.
    pub mirror: Result<EmbedBody, Out>,
}

/// Builds the mirror of each body of component `c` of program `p`. `gen` is
/// `invalidated_at` of the checker on the facts of the component.
///
/// The nodes of a closure body or a clause body are an island of the facts:
/// its entry node (`closure entry`, `clause entry`) binds the parameters
/// and the captures (or the continuation), and no edge goes into it. A run
/// of the body in the maker is a node that uses the captured references (B2:
/// an invoke is a call). So each island is a B1 body of its own, with the
/// references that its entry binds as parameters.
///
/// # Errors
///
/// The reason when the islands of the component are not closed: two
/// entries reach one node, or an edge goes from one island into another.
pub fn mirrors(
    p: &weft_ir::Program,
    c: &Component,
    gen: &BTreeSet<(VarId, NodeId)>,
) -> Result<Vec<Mirrored>, Out> {
    let f = &c.facts;
    let e = &c.emitted;
    if e.entry_node != NodeId(0) {
        return Err("an entry that is not node 0");
    }
    let nn = f.nodes.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); nn];
    let mut has_pred = vec![false; nn];
    for &(a, b) in &f.cfg_edge {
        if let Some(s) = succs.get_mut(a.index()) {
            s.push(b.index());
        }
        if let Some(h) = has_pred.get_mut(b.index()) {
            *h = true;
        }
    }
    let mut entries = vec![(c.entry, 0usize)];
    entries.extend(
        e.closure_entries
            .iter()
            .chain(&e.clause_entries)
            .map(|&(b, n)| (b, n.index())),
    );
    // The island of each node.
    let mut owner: Vec<Option<usize>> = vec![None; nn];
    let mut members: Vec<Vec<usize>> = Vec::with_capacity(entries.len());
    for (i, &(_, en)) in entries.iter().enumerate() {
        let mut seen = vec![en];
        match owner.get_mut(en) {
            Some(o @ None) => *o = Some(i),
            _ => return Err("bodies that share nodes"),
        }
        let mut at = 0;
        while let Some(&n) = seen.get(at) {
            at += 1;
            for &m in succs.get(n).map_or(&[][..], Vec::as_slice) {
                match owner.get_mut(m) {
                    Some(o @ None) => {
                        *o = Some(i);
                        seen.push(m);
                    }
                    Some(Some(j)) if *j == i => {}
                    _ => return Err("bodies that share nodes"),
                }
            }
        }
        members.push(seen);
    }
    // An edge from one island into another. A node that no entry reaches
    // (a `handle landing` with no predecessor) never runs on a path from an
    // entry, so the mirrors leave it out, with its edges.
    for &(a, b) in &f.cfg_edge {
        let oa = owner.get(a.index()).copied().flatten();
        let ob = owner.get(b.index()).copied().flatten();
        if oa.is_some() && ob.is_some() && oa != ob {
            return Err("an edge between bodies");
        }
    }
    let gs = groups(f);
    let locals = locals_of(c);
    let mut out = Vec::with_capacity(entries.len());
    for (i, &(b, en)) in entries.iter().enumerate() {
        let nodes = members.get(i).cloned().unwrap_or_default();
        let mirror = if has_pred.get(en).copied().unwrap_or(true) {
            Err("an edge into the entry")
        } else {
            one_body(p, c, gen, (&gs, &locals), (b, i == 0), &nodes, &succs)
        };
        out.push(Mirrored {
            body: b,
            nodes: nodes
                .into_iter()
                .filter_map(|n| u32::try_from(n).ok().map(NodeId))
                .collect(),
            mirror,
        });
    }
    Ok(out)
}

/// The groups of the variables, and the local of each variable.
type VarInfo<'a> = (
    &'a BTreeMap<VarId, Result<(PlaceId, EmbedGroup), Out>>,
    &'a BTreeMap<VarId, (BodyId, LocalId)>,
);

/// B1+: the number of locals and the locals at each node of a mirror. A
/// local that some node starts (`Alloc`) does not exist at the entry; each
/// other local exists there. The locals follow the edges.
///
/// # Errors
///
/// The two sides of a join do not agree, or a node starts a local that
/// exists, or ends or borrows one that does not exist.
fn live_locals(out: &[EmbedNode], groups: &[EmbedGroup]) -> Result<(usize, Vec<Vec<bool>>), Out> {
    let root = |i: &EmbedInstr| match *i {
        EmbedInstr::Borrow { x, .. } | EmbedInstr::Alloc { x } | EmbedInstr::Free { x } => Some(x),
        _ => None,
    };
    let nl = 1 + out
        .iter()
        .filter_map(|n| root(&n.instr))
        .chain(groups.iter().map(|g| g.root))
        .max()
        .unwrap_or(0);
    let mut start = vec![true; nl];
    for n in out {
        if let EmbedInstr::Alloc { x } = n.instr {
            if let Some(s) = start.get_mut(x) {
                *s = false;
            }
        }
    }
    let mut live: Vec<Option<Vec<bool>>> = vec![None; out.len()];
    let mut work = Vec::new();
    if !out.is_empty() {
        live[0] = Some(start);
        work.push(0);
    }
    while let Some(n) = work.pop() {
        let row = live
            .get(n)
            .cloned()
            .flatten()
            .ok_or("a node out of range")?;
        let node = out.get(n).ok_or("a node out of range")?;
        let mut next = row.clone();
        match node.instr {
            EmbedInstr::Alloc { x } => {
                if row.get(x) != Some(&false) {
                    return Err("a start of a local that exists");
                }
                next[x] = true;
            }
            EmbedInstr::Free { x } => {
                if row.get(x) != Some(&true) {
                    return Err("an end of a local that does not exist");
                }
                next[x] = false;
            }
            EmbedInstr::Borrow { x, .. } if row.get(x) != Some(&true) => {
                return Err("a borrow of a local that does not exist");
            }
            _ => {}
        }
        for &m in &node.succs {
            match live.get_mut(m).ok_or("a node out of range")? {
                Some(old) if *old != next => return Err("locals that differ at a join"),
                Some(_) => {}
                slot @ None => {
                    *slot = Some(next.clone());
                    work.push(m);
                }
            }
        }
    }
    let live = live
        .into_iter()
        .map(|r| r.unwrap_or_else(|| vec![false; nl]))
        .collect();
    Ok((nl, live))
}

/// The mirror of one island: `nodes` (global indices, the entry first) of
/// body `body`. `top` is true for the entry body of the component: its
/// entry binds only parameters.
#[allow(clippy::too_many_lines)]
fn one_body(
    p: &weft_ir::Program,
    c: &Component,
    gen: &BTreeSet<(VarId, NodeId)>,
    (all_groups, locals): VarInfo<'_>,
    (body_id, top): (BodyId, bool),
    nodes: &[usize],
    succs: &[Vec<usize>],
) -> Result<EmbedBody, Out> {
    let f = &c.facts;
    let e = &c.emitted;
    let body = p.bodies.get(body_id.index()).ok_or("no body")?;
    let local: BTreeMap<usize, usize> = nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    let mut keys: BTreeMap<usize, NodeKey> = BTreeMap::new();
    for (k, n) in e.table.iter() {
        if local.contains_key(&n.index()) {
            keys.insert(n.index(), *k);
        }
    }
    // The variables that the facts touch in the island, with a group.
    let mut touched: BTreeSet<VarId> = BTreeSet::new();
    for &(v, n) in f.rebound_at.iter().chain(&f.uses).chain(gen) {
        if local.contains_key(&n.index()) {
            touched.insert(v);
        }
    }
    let mut gs: BTreeMap<VarId, (PlaceId, EmbedGroup)> = BTreeMap::new();
    for v in touched {
        match all_groups.get(&v) {
            Some(Ok((pl, g))) => {
                gs.insert(
                    v,
                    (
                        *pl,
                        EmbedGroup {
                            root: g.root,
                            path: g.path.clone(),
                        },
                    ),
                );
            }
            Some(Err(why)) => return Err(why),
            None => {}
        }
    }
    let index: BTreeMap<VarId, usize> = gs.keys().enumerate().map(|(i, v)| (*v, i)).collect();
    let nn = nodes.len();
    let at = |n: NodeId| local.get(&n.index()).copied();
    let mut kill: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in &f.rebound_at {
        if let (Some(&i), Some(k)) = (index.get(&v), at(n).and_then(|x| kill.get_mut(x))) {
            k.push(i);
        }
    }
    let mut uses: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in &f.uses {
        if let (Some(&i), Some(u)) = (index.get(&v), at(n).and_then(|x| uses.get_mut(x))) {
            u.push(i);
        }
    }
    let mut gens: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in gen {
        if let (Some(&i), Some(g)) = (index.get(&v), at(n).and_then(|x| gens.get_mut(x))) {
            g.push(i);
        }
    }
    let mut muts: Vec<Vec<PlaceId>> = vec![Vec::new(); nn];
    for &(n, m) in &f.mutates_at {
        if let Some(x) = at(n).and_then(|x| muts.get_mut(x)) {
            x.push(m);
        }
    }
    let vars: Vec<VarId> = gs.keys().copied().collect();
    let group_of = |i: usize| vars.get(i).and_then(|v| gs.get(v)).map(|g| &g.1);
    let local_of = |i: usize| vars.get(i).and_then(|v| locals.get(v)).copied();
    let mut per_local: BTreeMap<(BodyId, LocalId), usize> = BTreeMap::new();
    for i in 0..vars.len() {
        if let Some(l) = local_of(i) {
            *per_local.entry(l).or_default() += 1;
        }
    }
    // A version of a local with more than one (track P stage P1).
    let is_version =
        |i: usize| local_of(i).is_some_and(|l| per_local.get(&l).is_some_and(|&k| k > 1));
    // The root of each local of the component (B1+).
    let root_of = |key: (BodyId, LocalId)| -> Option<usize> {
        e.roots
            .local_roots()
            .find(|(k, _)| *k == key)
            .and_then(|(_, r)| usize::try_from(f.place(r).root.0).ok())
    };
    let lifetime = |n: usize, key: Option<NodeKey>| -> Option<EmbedInstr> {
        let key = key.filter(|key| n != 0 && key.phase == Phase::Main && key.at != TERM)?;
        let st = p
            .bodies
            .get(key.body.index())?
            .blocks
            .get(key.block.index())?
            .stmts
            .get(key.at as usize)?;
        match st.kind {
            StmtKind::Live(l) => root_of(own(p, key.body, l)).map(|x| EmbedInstr::Alloc { x }),
            StmtKind::Dead(l) => root_of(own(p, key.body, l)).map(|x| EmbedInstr::Free { x }),
            _ => None,
        }
    };
    let mut params = Vec::new();
    let mut out: Vec<EmbedNode> = Vec::with_capacity(nn);
    let rets = call_rets(
        p,
        &keys,
        nodes,
        succs,
        &kill,
        &|i| group_of(i).map(|g| (g.root, g.path.clone())),
        &local_of,
    )?;
    for (n, &global) in nodes.iter().enumerate() {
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
        let key = keys.get(&global).copied();
        let k = kill.get(n).cloned().unwrap_or_default();
        let bound = if let Some(&(main, dst)) = rets.get(&n) {
            Some((dst, EmbedInstr::Ret { dst, call: main }))
        } else if n == 0 {
            // The entry binds the reference parameters at the start (to the
            // places of the caller). The entry of a closure body or a clause
            // body has no statement: it binds the parameters and the
            // captures (or the continuation).
            if top {
                for &v in &k {
                    if !local_of(v).is_some_and(|(b, l)| b == body_id && body.params.contains(&l)) {
                        return Err("a kill at the entry that is not a parameter");
                    }
                }
            } else if key.is_some() {
                return Err("an entry with a statement");
            }
            params.extend(k.iter().copied());
            None
        } else {
            let st = key
                .filter(|key| key.phase == Phase::Main && key.at != TERM)
                .and_then(|key| {
                    let b = p.bodies.get(key.body.index())?;
                    let st = b
                        .blocks
                        .get(key.block.index())?
                        .stmts
                        .get(key.at as usize)?;
                    Some((key.body, st))
                });
            match st {
                Some((sb, st)) if !k.is_empty() => {
                    let cands: Vec<usize> = k
                        .iter()
                        .copied()
                        .filter(|&d| local_of(d).is_some())
                        .collect();
                    let used_of = |l: LocalId| -> Vec<usize> {
                        uses.get(n)
                            .map_or(&[][..], Vec::as_slice)
                            .iter()
                            .copied()
                            .filter(|&i| local_of(i) == Some(own(p, sb, l)))
                            .collect()
                    };
                    statement_binding(
                        p,
                        c,
                        (sb, &st.kind),
                        &cands,
                        &used_of,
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
        } else if let Some(i) = lifetime(n, key) {
            // B1+: `Live(l)` is an `Alloc` of the root of `l`, and `Dead(l)`
            // on a normal path is a `Free` (`frees_at`).
            if !uses.get(n).is_none_or(Vec::is_empty) || !k.is_empty() {
                return Err("a start or an end of a local with a use");
            }
            i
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
            // place of a reference: B1 cannot state it, or it changes the
            // nearest used reference above the place (`widen_mut`).
            for &m in ms {
                let named = args.iter().any(|&(i, _)| {
                    vars.get(i)
                        .and_then(|v| gs.get(v))
                        .is_some_and(|g| g.0 == m)
                });
                if !named && gs.values().any(|g| strictly_above(f, m, g.0)) {
                    let place_of = |i: usize| vars.get(i).and_then(|v| gs.get(v)).map(|g| g.0);
                    let gen_here = gens.get(n).map_or(&[][..], Vec::as_slice);
                    widen_mut(
                        f,
                        m,
                        &mut args,
                        &place_of,
                        &|i| group_of(i),
                        gen_here,
                        vars.len(),
                    )?;
                }
            }
            let result = rets
                .values()
                .find(|&&(main, _)| main == n)
                .map(|&(_, dst)| dst);
            if let Some(dst) = result {
                call_ret_instr(args, dst, &|i| group_of(i))?
            } else if args.is_empty() {
                EmbedInstr::Nop
            } else {
                EmbedInstr::Call { args }
            }
        };
        let succ = succs
            .get(global)
            .map_or(&[][..], Vec::as_slice)
            .iter()
            .filter_map(|m| local.get(m).copied())
            .collect();
        out.push(EmbedNode {
            instr,
            succs: succ,
            kill: k,
            uses: uses.get(n).cloned().unwrap_or_default(),
            gen: gens.get(n).cloned().unwrap_or_default(),
        });
    }
    if !top {
        // The captured references of the maker that the body uses: the
        // run of the body in the maker uses them (B2), so they are bound at
        // the start, as parameters. The body never binds them.
        let bound_here: BTreeSet<usize> = kill.iter().flatten().copied().collect();
        for &i in uses.iter().flatten() {
            if !bound_here.contains(&i) && !params.contains(&i) {
                // A run in another body of the component uses it.
                let v = vars.get(i).copied();
                if !f
                    .uses
                    .iter()
                    .any(|&(w, n)| Some(w) == v && !local.contains_key(&n.index()))
                {
                    return Err("a captured reference with no use at a run");
                }
                params.push(i);
            }
        }
    }
    let groups: Vec<EmbedGroup> = gs.into_values().map(|(_, g)| g).collect();
    // A local of a spliced body (a scope body, a handled body) with no
    // `Live`: the body gets it at its start, as a parameter, and the mirror
    // has no node for that start. If no reference points into it, its end is
    // a `Nop`: the local then exists from the entry to the end of the mirror.
    let allocs: BTreeSet<usize> = out
        .iter()
        .filter_map(|n| match n.instr {
            EmbedInstr::Alloc { x } => Some(x),
            _ => None,
        })
        .collect();
    let own_roots: BTreeSet<usize> = (0..body.locals.len())
        .filter_map(|i| u32::try_from(i).ok())
        .filter_map(|i| root_of(own(p, body_id, LocalId(i))))
        .collect();
    for n in &mut out {
        if let EmbedInstr::Free { x } = n.instr {
            if !allocs.contains(&x) && !own_roots.contains(&x) && groups.iter().all(|g| g.root != x)
            {
                n.instr = EmbedInstr::Nop;
            }
        }
    }
    let (nl, live) = live_locals(&out, &groups)?;
    // Each variable is a reference: no closure values yet.
    let clos = vec![None; groups.len()];
    Ok(EmbedBody {
        nodes: out,
        groups,
        params,
        nl,
        live,
        clos,
    })
}

/// The `Ret` nodes of the calls of an island (`nodes`, global indices, the
/// entry first): for each `Ret` node (a local index) whose call binds a
/// reference, the `Main` node of the call and the bound variable. The
/// `Main` node must be the only node with an edge into the `Ret` node. The
/// bound variable is the one kill of the local of the destination that has
/// a group. Each other kill there must be the end of a version.
fn call_rets(
    p: &weft_ir::Program,
    keys: &BTreeMap<usize, NodeKey>,
    nodes: &[usize],
    succs: &[Vec<usize>],
    kill: &[Vec<usize>],
    group_of: &dyn Fn(usize) -> Option<(usize, Vec<u32>)>,
    local_of: &dyn Fn(usize) -> Option<(BodyId, LocalId)>,
) -> Result<BTreeMap<usize, (usize, usize)>, Out> {
    let local: BTreeMap<usize, usize> = nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); nodes.len()];
    for (i, &g) in nodes.iter().enumerate() {
        for m in succs.get(g).map_or(&[][..], Vec::as_slice) {
            if let Some(&j) = local.get(m) {
                if let Some(ps) = preds.get_mut(j) {
                    ps.push(i);
                }
            }
        }
    }
    let mut out = BTreeMap::new();
    for (n, &g) in nodes.iter().enumerate() {
        let Some(key) = keys
            .get(&g)
            .filter(|k| k.phase == Phase::Ret && k.at == TERM)
        else {
            continue;
        };
        let k = kill.get(n).map_or(&[][..], Vec::as_slice);
        if k.is_empty() {
            continue;
        }
        let Some(dest) = p
            .bodies
            .get(key.body.index())
            .and_then(|b| b.blocks.get(key.block.index()))
            .and_then(|blk| match &blk.term.kind {
                weft_ir::TermKind::Call { dest, .. } => Some(dest),
                _ => None,
            })
        else {
            continue;
        };
        if !dest.proj.is_empty() {
            return Err("a result that goes to a part of a local");
        }
        let target = own(p, key.body, dest.local);
        let dsts: Vec<usize> = k
            .iter()
            .copied()
            .filter(|&d| local_of(d) == Some(target) && group_of(d).is_some())
            .collect();
        let [dst] = dsts.as_slice() else {
            if dsts.is_empty() {
                continue;
            }
            return Err("a result with more than one version");
        };
        let [main] = preds.get(n).map_or(&[][..], Vec::as_slice) else {
            return Err("a result node with more than one edge into it");
        };
        let main_key = nodes.get(*main).and_then(|m| keys.get(m));
        if !main_key.is_some_and(|m| {
            m.phase == Phase::Main && m.at == TERM && m.body == key.body && m.block == key.block
        }) {
            return Err("a result node that does not follow its call");
        }
        out.insert(n, (*main, *dst));
    }
    Ok(out)
}

/// The `Main` node of a call whose result `dst` is a reference: a
/// `CallRet`. The result is below the group of an argument (the one with
/// the longest group path). Its anchor is the root of that group (`up` is
/// the length of the group path): the callee returns a reference in the
/// group of `dst` (`points_into`), and a group root never dies at a call.
/// So the result can stay valid when the call invalidates the argument
/// (the `in` form of ADR 0005).
fn call_ret_instr<'g>(
    args: Vec<(usize, bool)>,
    dst: usize,
    group_of: &dyn Fn(usize) -> Option<&'g EmbedGroup>,
) -> Result<EmbedInstr, Out> {
    let gd = group_of(dst).ok_or("no group")?;
    let mut best: Option<(usize, usize)> = None;
    for (k, &(i, _)) in args.iter().enumerate() {
        let Some(ga) = group_of(i) else { continue };
        if ga.root == gd.root
            && gd.path.starts_with(&ga.path)
            && best.is_none_or(|(_, len)| ga.path.len() > len)
        {
            best = Some((k, ga.path.len()));
        }
    }
    let (arg, up) = best.ok_or("a result with no argument above it")?;
    let path = gd.path.get(up..).map(<[u32]>::to_vec).unwrap_or_default();
    Ok(EmbedInstr::CallRet {
        args,
        arg,
        up,
        path,
    })
}

/// A change of place `m` that no used reference names (for example
/// `mut(w.entities)` with a reference to `w`): the call changes the used
/// reference with the nearest place above `m`. In B1 the callee can then
/// change each group below that reference. This is more than the change
/// of `m`, so each variable below the group of that reference must be in
/// `gen` (the checker invalidates it). Otherwise B1 cannot state the change.
fn widen_mut<'g>(
    f: &FnFacts,
    m: PlaceId,
    args: &mut [(usize, bool)],
    place_of: &dyn Fn(usize) -> Option<PlaceId>,
    group_of: &dyn Fn(usize) -> Option<&'g EmbedGroup>,
    gen_here: &[usize],
    nv: usize,
) -> Result<(), Out> {
    const WHY: Out = "a change of a place with no reference to it";
    let mut best: Option<(usize, usize)> = None;
    for (k, &(i, _)) in args.iter().enumerate() {
        let Some(pl) = place_of(i) else { continue };
        if !strictly_above(f, pl, m) {
            continue;
        }
        let depth = place_depth(f, pl);
        if best.is_none_or(|(_, d)| depth > d) {
            best = Some((k, depth));
        }
    }
    let (k, _) = best.ok_or(WHY)?;
    let a = args.get(k).map(|x| x.0).ok_or(WHY)?;
    let ga = group_of(a).ok_or(WHY)?;
    for v in 0..nv {
        let Some(gv) = group_of(v) else { continue };
        let below =
            gv.root == ga.root && gv.path.len() > ga.path.len() && gv.path.starts_with(&ga.path);
        if below && !gen_here.contains(&v) {
            return Err(WHY);
        }
    }
    if let Some(x) = args.get_mut(k) {
        x.1 = true;
    }
    Ok(())
}
