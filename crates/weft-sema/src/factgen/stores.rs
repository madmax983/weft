//! The stores of the IR of a mirror (track P, `docs/plan/core-ir.md` 6,
//! "The IR stores of the homes as built", parts 1 and 2 of the plan).
//!
//! The premise of `thm_glue_w0301_homes` (`proofs/link/src/held_link.rs`)
//! is about the stores of the IR: each store into the storage of a root is
//! a binding of a variable with that home, or a node that changes that
//! root. This module gives the two inputs of a check of that premise:
//!
//! - the IR location of each node of a mirror ([`node_keys`]): the node
//!   table of the fact generator (`super::nodes::NodeTable`) maps each IR
//!   location to its fact node, and [`node_keys`] keeps the inverse map
//!   (before, `embed::one_body` made it and dropped it);
//! - the stores of the IR at the nodes of a mirror ([`ir_stores`]): each
//!   node whose IR location writes a place, with the root of its storage.
//!
//! A store comes from the IR only. It does not read the variables or the
//! bindings of the facts, so a check that compares the stores with the
//! bindings does not compare the facts with themselves.
//!
//! The IR writes a place at these nodes (the order of the machine,
//! `super::nodes`):
//!
//! - `Main` of an assignment `lhs = rv`: `lhs`;
//! - `Main` of `Live(l)` and `Dead(l)`: the storage of `l` starts or ends;
//! - `Ret` of a call, a `perform`, a `resume`, a `join` and a `fork`: the
//!   destination of the terminator;
//! - `Exit` of a `handle` and of a `scope`, and `PostValue` of a `handle`:
//!   the destination of the terminator;
//! - `Main` of `IterNext` and of a `spawn` with a destination: the
//!   destination of the terminator;
//! - `AbortValue` of an abort to a local handler: the destination of the
//!   `handle` of that handler (a clause ended with no `resume`).
//!
//! The other statements write no place with a new value: `Drop`,
//! `Consume`, `Uninit` and `UnwindValue` end a value, and `Bounds`,
//! `Mention`, `Print` and `UnwindKont` only read. The phases `Overwrite`
//! (the old value of a destination goes away before `Main`) and `Copy` (a
//! `multi` resume copies frames) are not stores of one place: a node of
//! these phases gets [`StoreTo::Frames`] for `Copy`, and no store for
//! `Overwrite`.

use std::collections::BTreeMap;

use weft_facts::NodeId;
use weft_ir::{BodyId, CaptureMode, LocalId, Place, Program, Proj, StmtKind, TermKind};

use super::embed::Mirrored;
use super::frames::FIRST_HANDLER;
use super::nodes::{NodeKey, Phase, TERM};
use super::Component;

/// What a store of the IR writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum StoreKind {
    /// A new value of the place.
    Value,
    /// The storage of the local starts (`Live`).
    Alloc,
    /// The storage of the local ends (`Dead`).
    Free,
}

/// Where a store of the IR writes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum StoreTo {
    /// The storage of a root of the facts (the index of the root, as in
    /// the groups of the mirror): a place of a local with no step through a
    /// reference, a `Box` or an `Rc`, or the cell of a `Kept` capture
    /// ([`ir_stores`] follows it as α does).
    Root(usize),
    /// A place through the value of a local (the body and the local that
    /// owns it): the root is the target of the reference, of the `Box` or
    /// of the `Rc` in the local, or one of the cells that a capture of the
    /// environment of a copy region shares. The place does not name one
    /// root.
    Through(BodyId, LocalId),
    /// A place of a local that has no root in the facts (the fact generator
    /// made none, so no place of the facts is in its storage).
    Untracked(BodyId, LocalId),
    /// A `Copy` node: a `multi` resume copies the frames of a run.
    Frames,
}

/// A store of the IR at a node of a mirror.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct IrStore {
    /// The node of the mirror.
    pub node: usize,
    /// The IR location and the phase of the node.
    pub key: NodeKey,
    /// The body and the place that the IR writes (`None` for
    /// [`StoreTo::Frames`]).
    pub place: Option<(BodyId, Place)>,
    /// What the store writes.
    pub kind: StoreKind,
    /// Where the store writes.
    pub to: StoreTo,
    /// The written value can hold a reference: the type of the place has a
    /// reference in it, or the type is not known. False for `Alloc`, `Free`
    /// and `Frames`.
    pub refs: bool,
}

/// The IR location of each fact node of component `c`.
///
/// # Errors
///
/// The two keys of one node, if the node table gives one fact node to two
/// IR locations.
pub fn fact_keys(c: &Component) -> Result<BTreeMap<NodeId, NodeKey>, (NodeKey, NodeKey)> {
    let mut out: BTreeMap<NodeId, NodeKey> = BTreeMap::new();
    for (k, &n) in c.emitted.table.iter() {
        if let Some(&old) = out.get(&n) {
            return Err((old, *k));
        }
        out.insert(n, *k);
    }
    Ok(out)
}

/// The IR location of each node of mirror `m`, from the map `keys` of
/// [`fact_keys`].
///
/// The result has one entry for each node of the mirror. A fact node of the mirror (`Mirrored::nodes`
/// and `Mirrored::landings`) has the key of the node table. A node that the
/// mirror adds (a new borrow before a call) has none.
pub fn node_keys(keys: &BTreeMap<NodeId, NodeKey>, m: &Mirrored) -> Vec<Option<NodeKey>> {
    let len = m.mirror.as_ref().map_or(0, |b| b.nodes.len());
    let mut out = vec![None; len];
    for (i, n) in m.nodes.iter().enumerate() {
        if let Some(x) = out.get_mut(i) {
            *x = keys.get(n).copied();
        }
    }
    for &(n, i) in &m.landings {
        if let Some(x) = out.get_mut(i) {
            *x = keys.get(&n).copied();
        }
    }
    out
}

/// The stores of the IR at the nodes of mirror `m` of component `c` of
/// program `p`, in the order of the nodes. `keys` is [`node_keys`] of `m`.
pub fn ir_stores(p: &Program, c: &Component, keys: &[Option<NodeKey>]) -> Vec<IrStore> {
    let mut tys = c.emitted.tys.clone();
    let roots: BTreeMap<(BodyId, LocalId), usize> = c
        .emitted
        .roots
        .local_roots()
        .filter_map(|(k, r)| {
            usize::try_from(c.facts.place(r).root.0)
                .ok()
                .map(|x| (k, x))
        })
        .collect();
    let mut out = Vec::new();
    for (node, key) in keys.iter().enumerate() {
        let Some(key) = *key else {
            continue;
        };
        if key.phase == Phase::Copy {
            out.push(IrStore {
                node,
                key,
                kind: StoreKind::Value,
                to: StoreTo::Frames,
                refs: false,
                place: None,
            });
            continue;
        }
        let Some((body, kind, place)) = written(p, key) else {
            continue;
        };
        let to = target(p, c, &roots, body, &place);
        let refs = kind == StoreKind::Value
            && super::alpha::place_ty(p, &mut tys, body, &place)
                .is_none_or(|t| crate::props::ir_has_refs(&tys, t));
        out.push(IrStore {
            node,
            key,
            kind,
            to,
            refs,
            place: Some((body, place)),
        });
    }
    out
}

/// The place that the node with key `key` writes, with its body and what
/// it writes (the list of the module).
fn written(p: &Program, key: NodeKey) -> Option<(BodyId, StoreKind, Place)> {
    let blk = p.body(key.body)?.blocks.get(key.block.index())?;
    if key.at != TERM {
        if key.phase != Phase::Main {
            return None;
        }
        let local = |l: LocalId| Place {
            local: l,
            proj: Vec::new(),
        };
        return match &blk.stmts.get(key.at as usize)?.kind {
            StmtKind::Assign(lhs, _) => Some((key.body, StoreKind::Value, lhs.clone())),
            StmtKind::Live(l) => Some((key.body, StoreKind::Alloc, local(*l))),
            StmtKind::Dead(l) => Some((key.body, StoreKind::Free, local(*l))),
            _ => None,
        };
    }
    if key.phase == Phase::AbortValue {
        let h = key.dest.checked_sub(FIRST_HANDLER)?;
        let site = p.handlers.get(h as usize)?.site;
        let dest = p
            .body(site)?
            .blocks
            .iter()
            .find_map(|b| match &b.term.kind {
                TermKind::Handle { handler, dest, .. } if handler.0 == h => Some(dest.clone()),
                _ => None,
            })?;
        return Some((site, StoreKind::Value, dest));
    }
    let dest = match (&blk.term.kind, key.phase) {
        (
            TermKind::Call { dest, .. }
            | TermKind::Perform { dest, .. }
            | TermKind::Resume { dest, .. }
            | TermKind::Join { dest, .. }
            | TermKind::Fork { dest, .. },
            Phase::Ret,
        )
        | (TermKind::Handle { dest, .. }, Phase::Exit | Phase::PostValue)
        | (TermKind::Scope { dest, .. }, Phase::Exit)
        | (
            TermKind::IterNext { dest, .. }
            | TermKind::Spawn {
                dest: Some(dest), ..
            },
            Phase::Main,
        ) => dest.clone(),
        _ => return None,
    };
    Some((key.body, StoreKind::Value, dest))
}

/// Where a write of `place` of body `body` goes ([`StoreTo`]), as α of
/// the place (`super::alpha::alpha_with`) names its root.
///
/// - A place of the environment of a closure body (`env.k`, also through
///   an upvar local of a nested body): a `Kept` capture is the cell of the
///   variable of the maker. In instantiated facts that is the place of the
///   maker (the walk goes on there), else the `Capture` root of the
///   capture. A `ByRef` capture is a reference, so a place below it is
///   through a reference. Each other capture is a field of the root of the
///   environment local.
/// - A capture of the environment of a copy region can be the cell of more
///   than one variable, so it is [`StoreTo::Through`].
/// - A place with a step through a reference, a `Box` or an `Rc` is
///   [`StoreTo::Through`].
/// - Else it is the root of the local, or [`StoreTo::Untracked`] if the
///   local has no root.
fn target(
    p: &Program,
    c: &Component,
    roots: &BTreeMap<(BodyId, LocalId), usize>,
    body: BodyId,
    place: &Place,
) -> StoreTo {
    let own = super::alpha::owner_local(p, body, place.local).unwrap_or((body, place.local));
    let through = |q: &[Proj]| q.iter().any(|x| matches!(x, Proj::Deref(_)));
    let root_of = |r: weft_facts::PlaceId| usize::try_from(c.facts.place(r).root.0).ok();
    let (mut b, mut q) = (body, place.clone());
    // A maker has a lower id than its closures, so the walk ends.
    for _ in 0..=p.bodies.len() {
        if super::alpha::copy_env_capture(p, b, &q).is_some() {
            return StoreTo::Through(own.0, own.1);
        }
        let Some((ci, k, mode)) = super::alpha::env_capture(p, b, &q) else {
            break;
        };
        let rest = q.proj.get(1..).unwrap_or(&[]).to_vec();
        match mode {
            CaptureMode::Kept => {
                let Some(d) = p.closures.get(ci.index()) else {
                    return StoreTo::Through(own.0, own.1);
                };
                if !c.emitted.roots.is_instantiated(d.body) {
                    if through(&rest) {
                        return StoreTo::Through(own.0, own.1);
                    }
                    return c
                        .emitted
                        .roots
                        .capture_of(d.body, k)
                        .and_then(root_of)
                        .map_or(StoreTo::Untracked(own.0, own.1), StoreTo::Root);
                }
                let Some(cap) = d.captures.get(k as usize) else {
                    return StoreTo::Through(own.0, own.1);
                };
                let mut src = cap.source.clone();
                src.proj.extend(rest);
                b = d.maker;
                q = src;
            }
            CaptureMode::ByRef => return StoreTo::Through(own.0, own.1),
            CaptureMode::ByMove | CaptureMode::Cap | CaptureMode::Kont => break,
        }
    }
    let own = super::alpha::owner_local(p, b, q.local).unwrap_or((b, q.local));
    if through(&q.proj) {
        return StoreTo::Through(own.0, own.1);
    }
    roots
        .get(&own)
        .map_or(StoreTo::Untracked(own.0, own.1), |&x| StoreTo::Root(x))
}
