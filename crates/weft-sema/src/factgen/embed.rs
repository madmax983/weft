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

use weft_facts::{is_wild_step, FnFacts, NodeId, PlaceId, Step, StepKind, VarId};
use weft_ir::{BodyId, CaptureMode, DerefKind, LocalId, Place, Proj, Rvalue, StmtKind};
use weft_verified::ir_embed::{EmbedBody, EmbedGroup, EmbedInstr, EmbedNode};

use super::nodes::{NodeKey, Phase, TERM};
use super::vars::VarKey;
use super::Component;

/// Why a component is not in the fragment.
pub type Out = &'static str;

/// The labels of the child groups of a component. A child group is the
/// memory behind an unstable step into the heap: the elements of a
/// collection (`Elem`) or the target of a `Box` (`Deref`). Its label names
/// the segment of the place from the start of the parent group to that step:
/// the inline steps (fields, stable elements, variant payloads) and the step
/// itself. Each kind of segment gets one label in the component.
#[derive(Default)]
struct Labels(BTreeMap<Vec<Step>, u32>);

impl Labels {
    /// The label of segment `seg`.
    fn of(&mut self, seg: &[Step]) -> Result<u32, Out> {
        if let Some(&l) = self.0.get(seg) {
            return Ok(l);
        }
        let l = u32::try_from(self.0.len()).map_err(|_| "too many labels")?;
        self.0.insert(seg.to_vec(), l);
        Ok(l)
    }
}

/// The step goes into a child group: an unstable step into the heap.
const fn into_kid(s: &Step) -> bool {
    s.unstable && matches!(s.kind, StepKind::Elem | StepKind::Deref)
}

/// The group path of the steps of a place (B1, with the layout of B3): one
/// label for each step into a child group. An inline step (a field, an
/// element of an array, a variant payload) stays in the allocation of its
/// parent, so it adds no label. A wildcard step or a side of a split is not
/// in the fragment.
fn group_path(labels: &mut Labels, steps: &[Step]) -> Result<Vec<u32>, Out> {
    let mut path = Vec::new();
    let mut seg = Vec::new();
    for s in steps {
        let inline = match s.kind {
            StepKind::Field { .. } | StepKind::Elem | StepKind::Deref => !s.unstable,
            StepKind::Variant { .. } => true,
            StepKind::Seg { .. } => false,
        };
        seg.push(*s);
        if into_kid(s) {
            path.push(labels.of(&seg)?);
            seg.clear();
        } else if !inline || is_wild_step(s) {
            return Err("a place that is not a group path");
        }
    }
    Ok(path)
}

/// The group of each reference variable: its one place as a root and a
/// path of labels ([`group_path`]). A variable with no group gives the
/// reason; a body that touches it is out of the fragment.
fn groups(f: &FnFacts) -> BTreeMap<VarId, Result<(PlaceId, EmbedGroup), Out>> {
    let mut places: BTreeMap<VarId, Vec<PlaceId>> = BTreeMap::new();
    for &(v, p) in &f.points_into {
        let e = places.entry(v).or_default();
        if !e.contains(&p) {
            e.push(p);
        }
    }
    let mut labels = Labels::default();
    places
        .into_iter()
        .map(|(v, ps)| (v, group(f, &mut labels, &ps)))
        .collect()
}

/// The group of a variable with the places `ps`.
fn group(f: &FnFacts, labels: &mut Labels, ps: &[PlaceId]) -> Result<(PlaceId, EmbedGroup), Out> {
    let [p] = ps else {
        return Err("a reference with more than one place");
    };
    let info = f.place(*p);
    let path = group_path(labels, &info.steps)?;
    let root = usize::try_from(info.root.0).map_err(|_| "a root id out of range")?;
    Ok((*p, EmbedGroup { root, path }))
}

/// The step kinds of the projections of a borrow below its base. `None` if
/// a projection is not a step of a place of the fragment (a dereference of a
/// reference, all elements, a side of a split).
fn proj_kinds(proj: &[Proj]) -> Option<Vec<StepKind>> {
    proj.iter()
        .map(|x| match x {
            Proj::Field(fi) => Some(StepKind::Field { id: fi.0 }),
            Proj::Variant(vi) => Some(StepKind::Variant { id: vi.0 }),
            Proj::Index(_) => Some(StepKind::Elem),
            Proj::Deref(DerefKind::Box) => Some(StepKind::Deref),
            Proj::Deref(_) | Proj::Elems | Proj::Split(..) => None,
        })
        .collect()
}

/// The place that a borrow in a closure body names in the maker, through
/// the captures. A reference that the environment holds (`ByMove`) is
/// `(*env.k)`: it is the captured reference of the maker. A `ByRef` capture
/// is `(*env.k)` too: it is the captured variable of the maker. Other
/// places stay.
fn through_captures(p: &weft_ir::Program, body: BodyId, q: &Place) -> (BodyId, Place) {
    let (mut b, mut q) = (body, q.clone());
    // A maker has a lower id than its closures, so the walk ends.
    for _ in 0..p.bodies.len() {
        let Some((c, k, mode)) = super::alpha::env_capture(p, b, &q) else {
            break;
        };
        if q.proj.get(1) != Some(&Proj::Deref(DerefKind::Ref)) {
            break;
        }
        let Some((maker, src)) = p.closures.get(c.index()).and_then(|d| {
            d.captures
                .get(k as usize)
                .map(|x| (d.maker, x.source.clone()))
        }) else {
            break;
        };
        let mut next = src;
        match mode {
            // `(*env.k).rest` is `(*src).rest`.
            CaptureMode::ByMove => next.proj.extend(q.proj.iter().skip(1).cloned()),
            // `(*env.k).rest` is `src.rest`.
            CaptureMode::ByRef => next.proj.extend(q.proj.iter().skip(2).cloned()),
            _ => break,
        }
        b = maker;
        q = next;
    }
    (b, q)
}

/// The local that owns local `l` of body `b`: the site local of an upvar.
fn own(p: &weft_ir::Program, b: BodyId, l: LocalId) -> (BodyId, LocalId) {
    super::alpha::owner_local(p, b, l).unwrap_or((b, l))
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

/// The variables of a mirror and what the glue knows of each one.
struct VarView<'a> {
    /// The used versions of the local of the owner (body, local) at the
    /// node.
    used: &'a dyn Fn((BodyId, LocalId)) -> Vec<usize>,
    /// The place and the group of a variable.
    group: &'a dyn Fn(usize) -> Option<(PlaceId, usize, Vec<u32>)>,
    /// The local of the owner of a variable.
    local: &'a dyn Fn(usize) -> Option<(BodyId, LocalId)>,
}

/// True if the place `d` is the place `s` (or the root place `s`) plus
/// steps of the kinds `kinds`.
fn extends(f: &FnFacts, s: PlaceId, d: PlaceId, kinds: &[StepKind]) -> bool {
    let (ss, ds) = (&f.place(s).steps, &f.place(d).steps);
    f.place(s).root == f.place(d).root
        && ds.len() == ss.len() + kinds.len()
        && ds.iter().zip(ss).all(|(a, b)| a == b)
        && ds
            .iter()
            .skip(ss.len())
            .map(|x| x.kind)
            .eq(kinds.iter().copied())
}

/// The binding of statement `st`: the variable that it binds (one of
/// `cands`, the killed variables with a local) and its instruction. For a
/// local with versions, the bound version is the one whose group is the
/// group of the instruction. `None` if the statement binds no reference.
/// `body` is the body of the statement.
///
/// A borrow `&x.p` of a local `x` and a borrow `&(*s).p` through a
/// reference `s` get their instruction from the inline steps and the
/// steps into child groups of `p` (B1 with the layout of B3). For a local,
/// no child group gives a `Borrow`, and more give a `BorrowPath`. Through a
/// reference, no child group gives a `Copy`, and one gives a `Child`.
fn statement_binding(
    p: &weft_ir::Program,
    c: &Component,
    (body, st): (BodyId, &StmtKind),
    cands: &[usize],
    view: &VarView<'_>,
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
        .filter(|&d| (view.local)(d) == Some(own(p, body, lhs.local)))
        .collect();
    if dsts.is_empty() {
        return Ok(None);
    }
    // A child, a copy or a part of a used version of the owner local `l`:
    // the pair whose places fit `kinds` and whose groups fit one
    // instruction.
    let from = |l: (BodyId, LocalId), kinds: &[StepKind]| -> Option<(usize, EmbedInstr)> {
        for &dst in &dsts {
            let Some((pd, rd, gd)) = (view.group)(dst) else {
                continue;
            };
            for src in (view.used)(l) {
                let Some((ps, rs, gs)) = (view.group)(src) else {
                    continue;
                };
                if rd != rs || !gd.starts_with(&gs) || !extends(f, ps, pd, kinds) {
                    continue;
                }
                match &gd[gs.len()..] {
                    [] => return Some((dst, EmbedInstr::Copy { dst, src })),
                    [label] => {
                        return Some((
                            dst,
                            EmbedInstr::Child {
                                dst,
                                src,
                                label: *label,
                            },
                        ))
                    }
                    _ => {}
                }
            }
        }
        None
    };
    let out = match rv {
        Rvalue::Ref(q) => {
            let (qb, q) = through_captures(p, body, q);
            let owner = own(p, qb, q.local);
            if let Some((Proj::Deref(DerefKind::Ref), rest)) = q.proj.split_first() {
                let kinds = proj_kinds(rest).ok_or("a borrow that is not in the fragment")?;
                from(owner, &kinds)
            } else {
                let kinds = proj_kinds(&q.proj).ok_or("a borrow that is not in the fragment")?;
                let root = c
                    .emitted
                    .roots
                    .local_roots()
                    .find(|(key, _)| *key == owner)
                    .map(|(_, r)| r)
                    .ok_or("a borrow of a local with no root")?;
                let x =
                    usize::try_from(f.place(root).root.0).map_err(|_| "a root id out of range")?;
                let mut found = None;
                for &dst in &dsts {
                    let Some((pd, rd, gd)) = (view.group)(dst) else {
                        continue;
                    };
                    if rd != x || !extends(f, root, pd, &kinds) {
                        continue;
                    }
                    found = Some((
                        dst,
                        if gd.is_empty() {
                            EmbedInstr::Borrow { dst, x }
                        } else {
                            EmbedInstr::BorrowPath { dst, x, path: gd }
                        },
                    ));
                    break;
                }
                found
            }
        }
        Rvalue::Use(weft_ir::Operand::Copy(s) | weft_ir::Operand::Move(s)) if s.proj.is_empty() => {
            from(own(p, body, s.local), &[])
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
    let mut params = Vec::new();
    let mut out = Vec::with_capacity(nn);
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
        let bound = if n == 0 {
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
                    let used_of = |l: (BodyId, LocalId)| -> Vec<usize> {
                        uses.get(n)
                            .map_or(&[][..], Vec::as_slice)
                            .iter()
                            .copied()
                            .filter(|&i| local_of(i) == Some(l))
                            .collect()
                    };
                    let group_of = |i: usize| {
                        vars.get(i)
                            .and_then(|v| gs.get(v))
                            .map(|(pl, g)| (*pl, g.root, g.path.clone()))
                    };
                    statement_binding(
                        p,
                        c,
                        (sb, &st.kind),
                        &cands,
                        &VarView {
                            used: &used_of,
                            group: &group_of,
                            local: &local_of,
                        },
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
            // A change through a reference at an inline part (a field)
            // whose group is above the group of a reference into another
            // part: B1 changes the whole allocation, so it kills more than
            // the checker, which compares the places.
            for &(a, is_mut) in &args {
                let Some((pa, ga)) = vars.get(a).and_then(|v| gs.get(v)) else {
                    continue;
                };
                if is_mut
                    && gs.values().any(|(pw, gw)| {
                        gw.root == ga.root
                            && gw.path.len() > ga.path.len()
                            && gw.path.starts_with(&ga.path)
                            && !strictly_above(f, *pa, *pw)
                    })
                {
                    return Err("a change of a part above a reference into another part");
                }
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
    // No `Alloc` or `Free` yet: each local exists at each node.
    let nl = 1 + out
        .iter()
        .filter_map(|n| match n.instr {
            EmbedInstr::Borrow { x, .. } | EmbedInstr::BorrowPath { x, .. } => Some(x),
            _ => None,
        })
        .chain(groups.iter().map(|g| g.root))
        .max()
        .unwrap_or(0);
    let live = vec![vec![true; nl]; out.len()];
    Ok(EmbedBody {
        nodes: out,
        groups,
        params,
        nl,
        live,
    })
}
