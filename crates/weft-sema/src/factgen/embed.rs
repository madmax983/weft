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
//! B2+ (track P stage P8, part 2): a variable that a node of the body
//! binds to a new closure, or to a copy of such a closure value, is a
//! closure value (`closure_values`). The maker is a `MkClosure` whose
//! captured references are the references that the checker uses at the
//! node, and a copy is a `CopyClo`. A node that runs a closure value (a call
//! of its local) is an `Invoke`, and a node that gives closure values to a
//! call is a `CallClo`. The references that the checker uses there are the
//! explicit arguments, with the `is_mut` flags of a call. A captured
//! reference is mutable when a node that runs its closure value changes it
//! (`closure_kinds`). A function value with no maker in the body (a
//! parameter) stays a reference, as before.
//!
//! A body that the fragment does not cover gives an error with the
//! reason. The verified check proves nothing about it.

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::{is_wild_step, FnFacts, NodeId, PlaceId, Step, StepKind, VarId};
use weft_ir::{
    AggKind, BodyId, Callee, CaptureMode, DerefKind, LocalId, Operand, Place, Proj, Rvalue,
    StmtKind, TermKind,
};
use weft_verified::ir_embed::{
    accepts, embed_errors, EmbedBody, EmbedGroup, EmbedInstr, EmbedNode, VarKind,
};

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

/// The places of a reference variable, and their groups in the same order.
type Groups = (Vec<PlaceId>, Vec<EmbedGroup>);

/// A place of a reference variable, with the root and the path of its group.
type PlaceGroup = (PlaceId, usize, Vec<u32>);

/// The groups of each reference variable: one group for each of its places
/// (a may-point-to set, B1m), each as a root and a path of labels
/// ([`group_path`]). A variable with a place that is not a group gives the
/// reason; a body that touches it is out of the fragment.
fn groups(f: &FnFacts) -> BTreeMap<VarId, Result<Groups, Out>> {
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

/// The groups of a variable with the places `ps`: one group for each place.
fn group(f: &FnFacts, labels: &mut Labels, ps: &[PlaceId]) -> Result<Groups, Out> {
    let mut gs = Vec::with_capacity(ps.len());
    for &p in ps {
        let info = f.place(p);
        let path = group_path(labels, &info.steps)?;
        let root = usize::try_from(info.root.0).map_err(|_| "a root id out of range")?;
        gs.push(EmbedGroup { root, path });
    }
    Ok((ps.to_vec(), gs))
}

/// A copy of a set of groups.
fn copy_groups(gs: &[EmbedGroup]) -> Vec<EmbedGroup> {
    gs.iter()
        .map(|g| EmbedGroup {
            root: g.root,
            path: g.path.clone(),
        })
        .collect()
}

/// Group `p` is a strict child group of group `m`.
fn group_below(m: &EmbedGroup, p: &EmbedGroup) -> bool {
    p.root == m.root && p.path.len() > m.path.len() && p.path.starts_with(&m.path)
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

/// The variables of a mirror and what the glue knows of each one.
struct VarView<'a> {
    /// The used versions of the local of the owner (body, local) at the
    /// node.
    used: &'a dyn Fn((BodyId, LocalId)) -> Vec<usize>,
    /// The places of a variable, each with its group.
    group: &'a dyn Fn(usize) -> Option<Vec<PlaceGroup>>,
    /// The local of the owner of a variable.
    local: &'a dyn Fn(usize) -> Option<(BodyId, LocalId)>,
    /// B2+: the variable is a closure value.
    clo: &'a dyn Fn(usize) -> bool,
    /// The variables that the checker uses at the node.
    all_used: &'a [usize],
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
    // B2+: a closure value. The maker captures the references that the
    // checker uses at the node, and a copy copies a closure value.
    if let Some(&dst) = dsts.iter().find(|&&d| (view.clo)(d)) {
        return match rv {
            Rvalue::Aggregate(AggKind::Closure(_), _) => {
                if view.all_used.iter().any(|&i| (view.clo)(i)) {
                    return Err("a closure value that captures a closure value");
                }
                let caps = view.all_used.iter().map(|&i| (i, false)).collect();
                Ok(Some((dst, EmbedInstr::MkClosure { clo: dst, caps })))
            }
            Rvalue::Use(Operand::Copy(s) | Operand::Move(s)) if s.proj.is_empty() => {
                let src = (view.used)(own(p, body, s.local))
                    .into_iter()
                    .find(|&i| (view.clo)(i))
                    .ok_or("a copy of a closure value with no use")?;
                Ok(Some((dst, EmbedInstr::CopyClo { dst, src })))
            }
            _ => Err("a closure value that is not in the fragment"),
        };
    }
    // A child, a copy or a part of a used version of the owner local `l`:
    // the pair whose places fit `kinds` and whose groups fit one
    // instruction.
    // With more places (B1m), each place of the source must have a place
    // of the destination that fits, with the same label.
    let from = |l: (BodyId, LocalId), kinds: &[StepKind]| -> Option<(usize, EmbedInstr)> {
        for &dst in &dsts {
            let Some(dg) = (view.group)(dst) else {
                continue;
            };
            for src in (view.used)(l) {
                if (view.clo)(src) {
                    continue;
                }
                let Some(sg) = (view.group)(src) else {
                    continue;
                };
                if sg.is_empty() {
                    continue;
                }
                // The label of each place of the source: `None` for a copy.
                let mut label: Option<Option<u32>> = None;
                let all = sg.iter().all(|(ps, rs, gs)| {
                    dg.iter().any(|(pd, rd, gd)| {
                        if rd != rs || !gd.starts_with(gs) || !extends(f, *ps, *pd, kinds) {
                            return false;
                        }
                        let this = match &gd[gs.len()..] {
                            [] => None,
                            [x] => Some(*x),
                            _ => return false,
                        };
                        match label {
                            None => {
                                label = Some(this);
                                true
                            }
                            Some(l) => l == this,
                        }
                    })
                });
                if !all {
                    continue;
                }
                return match label {
                    Some(Some(label)) => Some((dst, EmbedInstr::Child { dst, src, label })),
                    _ => Some((dst, EmbedInstr::Copy { dst, src })),
                };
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
                'dsts: for &dst in &dsts {
                    let Some(dg) = (view.group)(dst) else {
                        continue;
                    };
                    // One place of the destination is the borrowed place.
                    for (pd, rd, gd) in dg {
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
                        break 'dsts;
                    }
                }
                found
            }
        }
        Rvalue::Use(Operand::Copy(s) | Operand::Move(s)) if s.proj.is_empty() => {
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

/// The bodies of a component as islands of its facts: the entry of each
/// body (the entry body, then the closure bodies and the clause bodies,
/// each with its body id and its entry node), the nodes of each one (the
/// entry first, in the order of a search from it), the successors of each
/// node and whether a node has a predecessor.
pub(crate) struct Islands {
    /// The body and the entry node of each island.
    pub entries: Vec<(BodyId, usize)>,
    /// The nodes of each island, the entry first.
    pub members: Vec<Vec<usize>>,
    /// The successors of each node of the facts.
    pub succs: Vec<Vec<usize>>,
    /// A node has a predecessor.
    pub has_pred: Vec<bool>,
}

/// The islands of component `c` ([`Islands`]).
///
/// # Errors
///
/// The reason when the islands are not closed: two entries reach one node,
/// or an edge goes from one island into another.
pub(crate) fn islands(c: &Component) -> Result<Islands, Out> {
    islands_with(c, &|_, _| true)
}

/// As [`islands`], with only the edges `(a, b)` of the facts where
/// `keep(a, b)` holds.
///
/// # Errors
///
/// As [`islands`].
pub(crate) fn islands_with(
    c: &Component,
    keep: &dyn Fn(usize, usize) -> bool,
) -> Result<Islands, Out> {
    islands_extra(c, keep, &[])
}

/// The islands of component `c` with the edges for which `keep(a, b)`
/// holds, and the edges `extra` too ([`islands_with`]).
///
/// # Errors
///
/// As [`islands`].
pub(crate) fn islands_extra(
    c: &Component,
    keep: &dyn Fn(usize, usize) -> bool,
    extra: &[(usize, usize)],
) -> Result<Islands, Out> {
    let f = &c.facts;
    let edges: Vec<(usize, usize)> = f
        .cfg_edge
        .iter()
        .map(|&(a, b)| (a.index(), b.index()))
        .chain(extra.iter().copied())
        .collect();
    let e = &c.emitted;
    if e.entry_node != NodeId(0) {
        return Err("an entry that is not node 0");
    }
    let nn = f.nodes.len();
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); nn];
    let mut has_pred = vec![false; nn];
    for &(a, b) in &edges {
        if !keep(a, b) {
            continue;
        }
        if let Some(s) = succs.get_mut(a) {
            s.push(b);
        }
        if let Some(h) = has_pred.get_mut(b) {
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
    for &(a, b) in &edges {
        if !keep(a, b) {
            continue;
        }
        let oa = owner.get(a).copied().flatten();
        let ob = owner.get(b).copied().flatten();
        if oa.is_some() && ob.is_some() && oa != ob {
            return Err("an edge between bodies");
        }
    }
    Ok(Islands {
        entries,
        members,
        succs,
        has_pred,
    })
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
    let Islands {
        entries,
        members,
        succs,
        has_pred,
    } = islands(c)?;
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
    &'a BTreeMap<VarId, Result<Groups, Out>>,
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
fn live_locals(
    out: &[EmbedNode],
    groups: &[Vec<EmbedGroup>],
) -> Result<(usize, Vec<Vec<bool>>), Out> {
    let root = |i: &EmbedInstr| match *i {
        EmbedInstr::Borrow { x, .. }
        | EmbedInstr::BorrowPath { x, .. }
        | EmbedInstr::Alloc { x }
        | EmbedInstr::Free { x } => Some(x),
        _ => None,
    };
    let nl = 1 + out
        .iter()
        .filter_map(|n| root(&n.instr))
        .chain(groups.iter().flatten().map(|g| g.root))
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
            EmbedInstr::Borrow { x, .. } | EmbedInstr::BorrowPath { x, .. }
                if row.get(x) != Some(&true) =>
            {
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

/// The statement of the `Main` node with key `key`, with its body.
fn stmt_at(p: &weft_ir::Program, key: NodeKey) -> Option<(BodyId, &StmtKind)> {
    if key.phase != Phase::Main || key.at == TERM {
        return None;
    }
    let st = p
        .bodies
        .get(key.body.index())?
        .blocks
        .get(key.block.index())?
        .stmts
        .get(key.at as usize)?;
    Some((key.body, &st.kind))
}

/// B2+: the local that the call of the `Main` node with key `key` runs,
/// when the callee is a function value in a local (an invoke).
fn callee_local(p: &weft_ir::Program, key: NodeKey) -> Option<(BodyId, LocalId)> {
    if key.phase != Phase::Main || key.at != TERM {
        return None;
    }
    let blk = p
        .bodies
        .get(key.body.index())?
        .blocks
        .get(key.block.index())?;
    match &blk.term.kind {
        TermKind::Call {
            callee: Callee::Value(Operand::Copy(q) | Operand::Move(q)),
            ..
        } if q.proj.is_empty() => Some(own(p, key.body, q.local)),
        _ => None,
    }
}

/// B2+: the closure values of an island. A variable is a closure value if a
/// node of the island binds it to a new closure (`Aggregate` of a closure),
/// or to a copy of a closure value. Each other variable is a reference (a
/// function value with no maker in the island too).
fn closure_values(
    p: &weft_ir::Program,
    f: &FnFacts,
    keys: &BTreeMap<usize, NodeKey>,
    locals: &BTreeMap<VarId, (BodyId, LocalId)>,
    nodes: &[usize],
) -> BTreeSet<VarId> {
    let mut kills: BTreeMap<usize, Vec<VarId>> = BTreeMap::new();
    for &(v, n) in &f.rebound_at {
        kills.entry(n.index()).or_default().push(v);
    }
    let mut used: BTreeMap<usize, Vec<VarId>> = BTreeMap::new();
    for &(v, n) in &f.uses {
        used.entry(n.index()).or_default().push(v);
    }
    let mut out = BTreeSet::new();
    loop {
        let before = out.len();
        for &g in nodes {
            let Some((sb, StmtKind::Assign(lhs, rv))) = keys.get(&g).and_then(|&k| stmt_at(p, k))
            else {
                continue;
            };
            if !lhs.proj.is_empty() {
                continue;
            }
            let made = match rv {
                Rvalue::Aggregate(AggKind::Closure(_), _) => true,
                Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) if q.proj.is_empty() => {
                    let src = own(p, sb, q.local);
                    used.get(&g).is_some_and(|vs| {
                        vs.iter()
                            .any(|v| out.contains(v) && locals.get(v) == Some(&src))
                    })
                }
                _ => false,
            };
            if made {
                let target = own(p, sb, lhs.local);
                for &v in kills.get(&g).map_or(&[][..], Vec::as_slice) {
                    if locals.get(&v) == Some(&target) {
                        out.insert(v);
                    }
                }
            }
        }
        if out.len() == before {
            return out;
        }
    }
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
    let clo_vars = closure_values(p, f, &keys, locals, nodes);
    let mut gs: BTreeMap<VarId, Groups> = BTreeMap::new();
    for v in touched {
        if clo_vars.contains(&v) {
            // B2+: the group of a closure value is not used. Its captured
            // references have the groups.
            if let Some(&(_, pl)) = f.points_into.iter().find(|&&(w, _)| w == v) {
                let root =
                    usize::try_from(f.place(pl).root.0).map_err(|_| "a root id out of range")?;
                gs.insert(
                    v,
                    (
                        vec![pl],
                        vec![EmbedGroup {
                            root,
                            path: Vec::new(),
                        }],
                    ),
                );
            }
            continue;
        }
        match all_groups.get(&v) {
            Some(Ok((pl, g))) => {
                gs.insert(v, (pl.clone(), copy_groups(g)));
            }
            Some(Err(why)) => return Err(why),
            None => {}
        }
    }
    // B1m: the versions of a local that one node uses together (a join of
    // the paths that give the local its values) are one variable of the
    // mirror, with the places of each version.
    let joined = joined_versions(f, &local, locals, &clo_vars, &gs);
    for (v, r) in &joined {
        if let Some((pl, g)) = gs.remove(v) {
            if let Some(into) = gs.get_mut(r) {
                for (p, g) in pl.into_iter().zip(g) {
                    if !into.0.contains(&p) {
                        into.0.push(p);
                        into.1.push(g);
                    }
                }
            }
        }
    }
    let mut index: BTreeMap<VarId, usize> = gs.keys().enumerate().map(|(i, v)| (*v, i)).collect();
    for (v, r) in &joined {
        if let Some(&i) = index.get(r) {
            index.insert(*v, i);
        }
    }
    let nn = nodes.len();
    let at = |n: NodeId| local.get(&n.index()).copied();
    // The facts of a version are facts of its variable (once).
    let add = |to: &mut Vec<Vec<usize>>, v: VarId, n: NodeId| {
        if let (Some(&i), Some(k)) = (index.get(&v), at(n).and_then(|x| to.get_mut(x))) {
            if !k.contains(&i) {
                k.push(i);
            }
        }
    };
    let mut kill: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in &f.rebound_at {
        add(&mut kill, v, n);
    }
    let mut uses: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in &f.uses {
        add(&mut uses, v, n);
    }
    let mut gens: Vec<Vec<usize>> = vec![Vec::new(); nn];
    for &(v, n) in gen {
        add(&mut gens, v, n);
    }
    let mut muts: Vec<Vec<PlaceId>> = vec![Vec::new(); nn];
    for &(n, m) in &f.mutates_at {
        if let Some(x) = at(n).and_then(|x| muts.get_mut(x)) {
            x.push(m);
        }
    }
    let vars: Vec<VarId> = gs.keys().copied().collect();
    let group_of = |i: usize| vars.get(i).and_then(|v| gs.get(v)).map(|g| g.1.as_slice());
    let local_of = |i: usize| vars.get(i).and_then(|v| locals.get(v)).copied();
    let is_clo = |i: usize| vars.get(i).is_some_and(|v| clo_vars.contains(v));
    let mut per_local: BTreeMap<(BodyId, LocalId), usize> = BTreeMap::new();
    for i in 0..vars.len() {
        if let Some(l) = local_of(i) {
            *per_local.entry(l).or_default() += 1;
        }
    }
    // A version of a local with more than one (track P stage P1), or a
    // variable of joined versions (B1m).
    let join_tops: BTreeSet<VarId> = joined.values().copied().collect();
    let is_version = |i: usize| {
        local_of(i).is_some_and(|l| per_local.get(&l).is_some_and(|&k| k > 1))
            || vars.get(i).is_some_and(|v| join_tops.contains(v))
    };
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
        &|i| group_of(i).is_some(),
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
                    let used_of = |l: (BodyId, LocalId)| -> Vec<usize> {
                        uses.get(n)
                            .map_or(&[][..], Vec::as_slice)
                            .iter()
                            .copied()
                            .filter(|&i| local_of(i) == Some(l))
                            .collect()
                    };
                    let placed_group = |i: usize| {
                        vars.get(i).and_then(|v| gs.get(v)).map(|(pl, g)| {
                            pl.iter()
                                .zip(g)
                                .map(|(p, g)| (*p, g.root, g.path.clone()))
                                .collect()
                        })
                    };
                    statement_binding(
                        p,
                        c,
                        (sb, &st.kind),
                        &cands,
                        &VarView {
                            used: &used_of,
                            group: &placed_group,
                            local: &local_of,
                            clo: &is_clo,
                            all_used: uses.get(n).map_or(&[][..], Vec::as_slice),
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
        } else if let Some(i) = lifetime(n, key) {
            // B1+: `Live(l)` is an `Alloc` of the root of `l`, and `Dead(l)`
            // on a normal path is a `Free` (`frees_at`).
            if !uses.get(n).is_none_or(Vec::is_empty) || !k.is_empty() {
                return Err("a start or an end of a local with a use");
            }
            i
        } else {
            // A call in B1: the used references, and the changed ones. B2+:
            // the used closure values are the closure of an invoke or the
            // closure arguments of a call.
            let (clos_used, used): (Vec<usize>, Vec<usize>) = uses
                .get(n)
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .partition(|&i| is_clo(i));
            let ms = muts.get(n).map_or(&[][..], Vec::as_slice);
            let gen_here = gens.get(n).map_or(&[][..], Vec::as_slice);
            let mut args = Vec::new();
            for &i in &used {
                let v = vars.get(i).ok_or("a variable out of range")?;
                let places = gs.get(v).map(|g| &g.0).ok_or("no group")?;
                let changed = places.iter().filter(|p| ms.contains(p)).count();
                // B1m: a mutable argument changes each of its places. With
                // a change of only some of them, the checker must invalidate
                // each variable below the others too.
                if changed > 0 && changed < places.len() {
                    let ga = group_of(i).unwrap_or(&[]);
                    let missed = (0..vars.len()).any(|w| {
                        !gen_here.contains(&w)
                            && group_of(w).is_some_and(|gw| {
                                ga.iter().any(|m| gw.iter().any(|p| group_below(m, p)))
                            })
                    });
                    if missed {
                        return Err("a change of one place of a reference with more places");
                    }
                }
                args.push((i, changed > 0));
            }
            // A change through a reference at an inline part (a field)
            // whose group is above the group of a reference into another
            // part: B1 changes the whole allocation, so it kills more than
            // the checker, which compares the places.
            for &(a, is_mut) in &args {
                let Some((pas, gas)) = vars.get(a).and_then(|v| gs.get(v)) else {
                    continue;
                };
                if is_mut
                    && pas.iter().zip(gas).any(|(pa, ga)| {
                        gs.values().any(|(pws, gws)| {
                            pws.iter()
                                .zip(gws)
                                .any(|(pw, gw)| group_below(ga, gw) && !strictly_above(f, *pa, *pw))
                        })
                    })
                {
                    return Err("a change of a part above a reference into another part");
                }
            }
            // A change of a place that no used reference names, above the
            // place of a reference: B1 cannot state it, or it changes the
            // nearest used reference above the place (`widen_mut`).
            for &m in ms {
                let named = args.iter().any(|&(i, _)| {
                    vars.get(i)
                        .and_then(|v| gs.get(v))
                        .is_some_and(|g| g.0.contains(&m))
                });
                if !named
                    && gs
                        .values()
                        .any(|g| g.0.iter().any(|&q| strictly_above(f, m, q)))
                {
                    // Only a reference with one place can stand for `m`.
                    let place_of = |i: usize| match vars.get(i).and_then(|v| gs.get(v)) {
                        Some((pl, _)) if pl.len() == 1 => pl.first().copied(),
                        _ => None,
                    };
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
            if !clos_used.is_empty() {
                if result.is_some() {
                    return Err("a call with a closure value and a result");
                }
                let callee = key.and_then(|k| callee_local(p, k));
                let invoked: Vec<usize> = clos_used
                    .iter()
                    .copied()
                    .filter(|&i| callee.is_some() && local_of(i) == callee)
                    .collect();
                match invoked.as_slice() {
                    [] => EmbedInstr::CallClo {
                        args,
                        clos: clos_used,
                    },
                    [clo] if clos_used.len() == 1 => EmbedInstr::Invoke { clo: *clo, args },
                    _ => return Err("an invoke with a closure value as an argument"),
                }
            } else if let Some(dst) = result {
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
    let clos = closure_kinds(&mut out, vars.len(), &|i| is_clo(i), &|i, n| {
        vars.get(i).and_then(|v| gs.get(v)).is_some_and(|g| {
            muts.get(n)
                .is_some_and(|ms| g.0.iter().any(|q| ms.contains(q)))
        })
    })?;
    // B1m: a closure value has one group for each captured reference, and
    // the flag `is_mut` changes each place of the reference.
    for k in clos.iter().flatten() {
        if k.iter()
            .any(|&(i, _)| group_of(i).is_some_and(|g| g.len() > 1))
        {
            return Err("a closure value that captures a reference with more places");
        }
    }
    let groups: Vec<Vec<EmbedGroup>> = gs.into_values().map(|(_, g)| g).collect();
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
            if !allocs.contains(&x)
                && !own_roots.contains(&x)
                && groups.iter().flatten().all(|g| g.root != x)
            {
                n.instr = EmbedInstr::Nop;
            }
        }
    }
    let (nl, live) = live_locals(&out, &groups)?;
    let m = EmbedBody {
        nodes: out,
        groups,
        params,
        nl,
        live,
        clos,
    };
    // A variable of joined versions has the facts of each version. The
    // checker found no error for each version, but the facts of the joined
    // variable can have more invalidations than one version. Then the body
    // is out of the fragment (not a disagreement): B1m cannot state the
    // join with these facts.
    if !joined.is_empty() && (!embed_errors(&m).is_empty() || !accepts(&m)) {
        return Err("a join of versions of a local that the checker facts of the joined variable do not accept");
    }
    Ok(m)
}

/// B1m: the versions of a local that one node of the island (`local`) uses
/// together, as a map from each version to the version that stands for the
/// group of versions (the first one). Closure values are not joined.
fn joined_versions(
    f: &FnFacts,
    local: &BTreeMap<usize, usize>,
    locals: &BTreeMap<VarId, (BodyId, LocalId)>,
    clo_vars: &BTreeSet<VarId>,
    gs: &BTreeMap<VarId, Groups>,
) -> BTreeMap<VarId, VarId> {
    let mut at: BTreeMap<(usize, (BodyId, LocalId)), Vec<VarId>> = BTreeMap::new();
    for &(v, n) in &f.uses {
        if !local.contains_key(&n.index()) || clo_vars.contains(&v) || !gs.contains_key(&v) {
            continue;
        }
        if let Some(&l) = locals.get(&v) {
            let e = at.entry((n.index(), l)).or_default();
            if !e.contains(&v) {
                e.push(v);
            }
        }
    }
    // A union-find: each link goes to a smaller version, so the walk ends.
    let mut up: BTreeMap<VarId, VarId> = BTreeMap::new();
    let top = |up: &BTreeMap<VarId, VarId>, mut v: VarId| {
        while let Some(&u) = up.get(&v) {
            v = u;
        }
        v
    };
    for vs in at.values() {
        if let Some((&first, rest)) = vs.split_first() {
            for &w in rest {
                let (a, b) = (top(&up, first), top(&up, w));
                if a != b {
                    up.insert(a.max(b), a.min(b));
                }
            }
        }
    }
    up.keys().map(|&v| (v, top(&up, v))).collect()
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
    has_group: &dyn Fn(usize) -> bool,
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
            .filter(|&d| local_of(d) == Some(target) && has_group(d))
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
/// `CallRet`. The result is below the groups of an argument (the one with
/// the longest group paths). Its anchor is the root of each group of that
/// argument (`up` is the length of the group paths, so they must have one
/// length): the callee returns a reference in a group of `dst`
/// (`points_into`), and a group root never dies at a call. So the result
/// can stay valid when the call invalidates the argument (the `in` form of
/// ADR 0005). With more places (B1m), each group of the argument with the
/// path of the result must be a group of `dst`.
fn call_ret_instr<'g>(
    args: Vec<(usize, bool)>,
    dst: usize,
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
) -> Result<EmbedInstr, Out> {
    let gd = group_of(dst).ok_or("no group")?;
    let mut best: Option<(usize, usize, Vec<u32>)> = None;
    for (k, &(i, _)) in args.iter().enumerate() {
        let Some(ga) = group_of(i) else { continue };
        let Some(first) = ga.first() else { continue };
        let up = first.path.len();
        if ga.iter().any(|g| g.path.len() != up) {
            continue;
        }
        // The paths of the result below the first group of the argument.
        for d in gd {
            if d.root != first.root || !d.path.starts_with(&first.path) {
                continue;
            }
            let path = d.path.get(up..).map(<[u32]>::to_vec).unwrap_or_default();
            let fits = ga.iter().all(|g| {
                gd.iter().any(|d| {
                    d.root == g.root
                        && d.path.len() == up + path.len()
                        && d.path.starts_with(&g.path)
                        && d.path.get(up..) == Some(path.as_slice())
                })
            });
            if fits && best.as_ref().is_none_or(|b| up > b.1) {
                best = Some((k, up, path));
            }
        }
    }
    let (arg, up, path) = best.ok_or("a result with no argument above it")?;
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
    group_of: &dyn Fn(usize) -> Option<&'g [EmbedGroup]>,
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
        let below = ga.iter().any(|m| gv.iter().any(|p| group_below(m, p)));
        if below && !gen_here.contains(&v) {
            return Err(WHY);
        }
    }
    if let Some(x) = args.get_mut(k) {
        x.1 = true;
    }
    Ok(())
}

/// The family of variable `c`: the root of its tree in `up`.
fn find(up: &[usize], mut c: usize) -> usize {
    for _ in 0..up.len() {
        match up.get(c) {
            Some(&u) if u != c => c = u,
            _ => break,
        }
    }
    c
}

/// B2+: the kind of each variable of a mirror (`EmbedBody::clos`): the
/// captured references of each closure value, `None` for a reference.
///
/// A copy joins its two closure values into one family. All the makers of a
/// family must capture the same references, so that each closure value of
/// the family has one list of captured references. The `is_mut` flag of a
/// captured reference is true when a node that runs a closure value of the
/// family (an `Invoke` of it, or a `CallClo` with it) changes the place of
/// the reference (`mutated(i, n)`: `mutates_at`), or passes the reference
/// as a mutable explicit argument.
///
/// # Errors
///
/// A family with no maker in the mirror, or with makers that capture other
/// references.
fn closure_kinds(
    out: &mut [EmbedNode],
    nv: usize,
    is_clo: &dyn Fn(usize) -> bool,
    mutated: &dyn Fn(usize, usize) -> bool,
) -> Result<Vec<VarKind>, Out> {
    // The family of each variable (union-find over the copies).
    let mut up: Vec<usize> = (0..nv).collect();
    for d in out.iter() {
        if let EmbedInstr::CopyClo { dst, src } = d.instr {
            let (a, b) = (find(&up, dst), find(&up, src));
            if let Some(x) = up.get_mut(a) {
                *x = b;
            }
        }
    }
    // The captured references of each family, and the nodes that run it.
    let mut caps_of: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    let mut runs: BTreeMap<usize, Vec<usize>> = BTreeMap::new();
    for (n, d) in out.iter().enumerate() {
        match &d.instr {
            EmbedInstr::MkClosure { clo, caps } => {
                let vs: Vec<usize> = caps.iter().map(|c| c.0).collect();
                let fam = find(&up, *clo);
                if caps_of.insert(fam, vs.clone()).is_some_and(|old| old != vs) {
                    return Err("closure values of one family with other captures");
                }
            }
            EmbedInstr::Invoke { clo, .. } => {
                let fam = find(&up, *clo);
                runs.entry(fam).or_default().push(n);
            }
            EmbedInstr::CallClo { clos, .. } => {
                for &c in clos {
                    let fam = find(&up, c);
                    runs.entry(fam).or_default().push(n);
                }
            }
            _ => {}
        }
    }
    let mut full: BTreeMap<usize, Vec<(usize, bool)>> = BTreeMap::new();
    for (fam, vs) in &caps_of {
        let rs = runs.get(fam).map_or(&[][..], Vec::as_slice);
        // The reference is a mutable explicit argument of a run, or the run
        // changes its place.
        let changed = |i: usize, n: usize| {
            mutated(i, n)
                || out.get(n).is_some_and(|d| match &d.instr {
                    EmbedInstr::Invoke { args, .. } | EmbedInstr::CallClo { args, .. } => {
                        args.contains(&(i, true))
                    }
                    _ => false,
                })
        };
        full.insert(
            *fam,
            vs.iter()
                .map(|&i| (i, rs.iter().any(|&n| changed(i, n))))
                .collect(),
        );
    }
    for d in out.iter_mut() {
        if let EmbedInstr::MkClosure { clo, caps } = &mut d.instr {
            if let Some(c) = full.get(&find(&up, *clo)) {
                caps.clone_from(c);
            }
        }
    }
    let mut kinds = vec![None; nv];
    for (i, k) in kinds.iter_mut().enumerate() {
        if is_clo(i) {
            let caps = full
                .get(&find(&up, i))
                .ok_or("a closure value with no maker in the body")?;
            *k = Some(caps.clone());
        }
    }
    Ok(kinds)
}
