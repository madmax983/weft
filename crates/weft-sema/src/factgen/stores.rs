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
//! - `Main` of the wait of a scope (`ScopeWait`): the result local of each
//!   task with no handle (one store for each);
//! - `Main` of a `handle`: the capability local of the handled body; `Main`
//!   of a `scope`: the scope capability, the parameter of the scope body;
//!   `Main` of a `spawn` with no destination: the result local of the task
//!   (`TaskResult`), which the scope keeps;
//! - `AbortValue` of an abort to a local handler: the destination of the
//!   `handle` of that handler (a clause ended with no `resume`).
//!
//! A node that runs other code (a call, a run of a closure, the code of a
//! clause) can also change the storage of a root through a reference that
//! it gets. That change is not a store of this list: the mirror states it
//! (`spec_touches` of `weft_verified::ir_held`: a mutable argument, a
//! `Write`, an `Alloc` or a `Free`), as the B1 step of a call does.
//!
//! The other statements write no place with a new value: `Drop`,
//! `Consume`, `Uninit` and `UnwindValue` end a value, and `Bounds`,
//! `Mention`, `Print` and `UnwindKont` only read. The phases `Overwrite`
//! (the old value of a destination goes away before `Main`) and `Copy` (a
//! `multi` resume copies frames) are not stores of one place: a node of
//! these phases gets [`StoreTo::Frames`] for `Copy`, and no store for
//! `Overwrite`.

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::NodeId;
use weft_ir::{
    BodyId, CaptureMode, DerefKind, LocalId, LocalKind, Place, Program, Proj, StmtKind, TermKind,
};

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
    /// The list does not know the writes of the node: its key names no
    /// block or no statement, or it names a terminator with a phase that
    /// `written` does not list (track P, item T8). The store can write
    /// each root.
    Unknown,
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
    /// reference or a function value in it (a closure can capture a
    /// reference), or the type is not known. False for `Alloc`, `Free` and
    /// `Frames`.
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
/// A node can have more than one store (the wait of a scope).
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
        let Some(writes) = written(p, key) else {
            out.push(IrStore {
                node,
                key,
                kind: StoreKind::Value,
                to: StoreTo::Unknown,
                refs: true,
                place: None,
            });
            continue;
        };
        for (body, kind, place) in writes {
            let to = target(p, c, &roots, body, &place);
            let refs = kind == StoreKind::Value
                && super::alpha::place_ty(p, &mut tys, body, &place).is_none_or(|t| {
                    crate::props::ir_has_refs(&tys, t) || crate::props::ir_has_fns(&tys, t)
                });
            out.push(IrStore {
                node,
                key,
                kind,
                to,
                refs,
                place: Some((body, place)),
            });
        }
    }
    out
}

/// The places that the node with key `key` writes, each with its body and
/// what it writes (the list of the module).
///
/// `None` if the list does not know the writes of the node (track P, item
/// T8): the key names no block or no statement, or a phase that the
/// statement or the terminator does not have in the node table. The
/// matches name each kind of statement and each kind of terminator, with
/// no default arm, so a new kind does not compile until it has its stores.
fn written(p: &Program, key: NodeKey) -> Option<Vec<(BodyId, StoreKind, Place)>> {
    let blk = p
        .body(key.body)
        .and_then(|b| b.blocks.get(key.block.index()))?;
    let local = |l: LocalId| Place {
        local: l,
        proj: Vec::new(),
    };
    if key.at != TERM {
        let kind = &blk.stmts.get(key.at as usize)?.kind;
        return match (kind, key.phase) {
            (StmtKind::Assign(lhs, _), Phase::Main) => {
                Some(vec![(key.body, StoreKind::Value, lhs.clone())])
            }
            (StmtKind::Live(l), Phase::Main) => Some(vec![(key.body, StoreKind::Alloc, local(*l))]),
            (StmtKind::Dead(l), Phase::Main) => Some(vec![(key.body, StoreKind::Free, local(*l))]),
            (
                StmtKind::Drop(_)
                | StmtKind::Consume(_)
                | StmtKind::Uninit(_)
                | StmtKind::Bounds(..)
                | StmtKind::Mention(_)
                | StmtKind::Print(_)
                | StmtKind::UnwindValue(..)
                | StmtKind::UnwindKont(_),
                Phase::Main,
            )
            // The old value of the destination goes away before `Main`
            // (follow-up F8.1). The store is at `Main`.
            | (StmtKind::Assign(..), Phase::Overwrite) => Some(Vec::new()),
            (
                StmtKind::Assign(..)
                | StmtKind::Live(_)
                | StmtKind::Dead(_)
                | StmtKind::Drop(_)
                | StmtKind::Consume(_)
                | StmtKind::Uninit(_)
                | StmtKind::Bounds(..)
                | StmtKind::Mention(_)
                | StmtKind::Print(_)
                | StmtKind::UnwindValue(..)
                | StmtKind::UnwindKont(_),
                _,
            ) => None,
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
        return Some(vec![(site, StoreKind::Value, dest)]);
    }
    let none = Some(Vec::new());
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
        // The start of a handled body: its capability local.
        (TermKind::Handle { handler, .. }, Phase::Main) => {
            let d = p.handlers.get(handler.index())?;
            return Some(
                locals_of_kind(p, d.handled, |k| k == LocalKind::Cap(d.effect))
                    .into_iter()
                    .map(|l| (d.handled, StoreKind::Value, local(l)))
                    .collect(),
            );
        }
        // The start of a scope body: its parameter, the scope capability.
        (TermKind::Scope { scope, .. }, Phase::Main) => {
            let sb = p.scopes.get(scope.index())?.body;
            return Some(
                locals_of_kind(p, sb, |k| k == LocalKind::ScopeCap)
                    .into_iter()
                    .map(|l| (sb, StoreKind::Value, local(l)))
                    .collect(),
            );
        }
        // A spawn with no handle: the result local of the task in the scope
        // body.
        (
            TermKind::Spawn {
                site, dest: None, ..
            },
            Phase::Main,
        ) => {
            return Some(
                locals_of_kind(p, key.body, |k| k == LocalKind::TaskResult(*site))
                    .into_iter()
                    .map(|l| (key.body, StoreKind::Value, local(l)))
                    .collect(),
            );
        }
        // The wait of a scope gives each task with no handle its result
        // (`analysis::tasks::scope_wait`).
        (TermKind::ScopeWait { orphans, .. }, Phase::Main) => {
            return Some(
                orphans
                    .iter()
                    .map(|&l| (key.body, StoreKind::Value, local(l)))
                    .collect(),
            );
        }
        // The nodes with no write: the instruction itself before its
        // result, the end of a frame, the tasks between `Main` and `Ret`,
        // and the end of a handled body.
        (
            TermKind::Goto(_)
            | TermKind::Switch { .. }
            | TermKind::Return
            | TermKind::UnwindExit
            | TermKind::Unreachable
            | TermKind::Detach { .. }
            | TermKind::Assert { .. }
            | TermKind::Call { .. }
            | TermKind::Perform { .. }
            | TermKind::Resume { .. }
            | TermKind::Join { .. }
            | TermKind::Fork { .. },
            Phase::Main,
        )
        | (
            TermKind::Call { .. }
            | TermKind::Resume { .. }
            | TermKind::Scope { .. }
            | TermKind::Fork { .. },
            Phase::FrameEnd,
        )
        | (
            TermKind::Call { .. }
            | TermKind::Perform { .. }
            | TermKind::Fork { .. }
            | TermKind::Spawn { .. },
            Phase::Task(_),
        )
        | (TermKind::Handle { .. }, Phase::Post | Phase::Landing) => return none,
        // Each other pair is not in the node table.
        (
            TermKind::Goto(_)
            | TermKind::Switch { .. }
            | TermKind::Return
            | TermKind::UnwindExit
            | TermKind::Unreachable
            | TermKind::Call { .. }
            | TermKind::Perform { .. }
            | TermKind::Resume { .. }
            | TermKind::Handle { .. }
            | TermKind::Scope { .. }
            | TermKind::ScopeWait { .. }
            | TermKind::Spawn { .. }
            | TermKind::Join { .. }
            | TermKind::Detach { .. }
            | TermKind::Fork { .. }
            | TermKind::Assert { .. }
            | TermKind::IterNext { .. },
            _,
        ) => return None,
    };
    Some(vec![(key.body, StoreKind::Value, dest)])
}

/// The locals of body `b` whose kind passes `pick`.
fn locals_of_kind(p: &Program, b: BodyId, pick: impl Fn(LocalKind) -> bool) -> Vec<LocalId> {
    let Some(body) = p.body(b) else {
        return Vec::new();
    };
    (0..body.locals.len())
        .filter_map(|i| u32::try_from(i).ok().map(LocalId))
        .filter(|&l| body.local_kind(l).is_some_and(&pick))
        .collect()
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

/// The stores of `stores` as the verified check
/// `weft_verified::ir_stores::stores_ok` reads them for the mirror `m` of
/// component `c`: the node and the roots that the store can hit.
///
/// - A store of a value that can hold a reference (`refs`), an `Alloc` and
///   a `Free` into a root of the facts give that root.
/// - A store through a reference in a local of the body (the first step of
///   the place follows the reference, and no other step follows a
///   reference, a `Box` or an `Rc`) gives the mirror variable of that local
///   that the node uses: the store hits a root of the groups of that
///   variable, as a `Write` of the mirror does. If the node uses no such
///   variable, or more than one, the store can write each root. A place
///   with a second such step (`(*(*out)[0]).o`) writes the target of a
///   reference that the first target holds, not a root of the groups of the
///   variable, so it can write each root. The verified
///   `ir_stores::via_ok` checks each such variable against the places that
///   the facts change at the node.
/// - Other stores through a value of a local, and a copy of frames, can
///   write each root.
/// - A store of a value with no reference does not change the reference
///   that the storage holds, and a local with no root holds no place of the
///   facts, so a load does not read it. These give nothing.
pub fn to_verified(
    p: &Program,
    c: &Component,
    m: &Mirrored,
    stores: &[IrStore],
) -> Vec<weft_verified::ir_stores::IrStore> {
    use weft_verified::ir_stores::StoreRoot;
    let locals = super::embed::locals_of(c);
    let via = |s: &IrStore, own: (BodyId, LocalId)| -> StoreRoot {
        let Some((b, place)) = &s.place else {
            return StoreRoot::Any;
        };
        if !matches!(place.proj.first(), Some(Proj::Deref(DerefKind::Ref)))
            || place
                .proj
                .iter()
                .skip(1)
                .any(|x| matches!(x, Proj::Deref(_)))
            || super::alpha::copy_env_capture(p, *b, place).is_some()
            || super::alpha::env_capture(p, *b, place).is_some()
            || super::alpha::owner_local(p, *b, place.local).ok() != Some(own)
        {
            return StoreRoot::Any;
        }
        let Some(&n) = m.nodes.get(s.node) else {
            return StoreRoot::Any;
        };
        let vs: BTreeSet<usize> = c
            .facts
            .uses
            .iter()
            .filter(|(v, at)| *at == n && locals.get(v) == Some(&own))
            .filter_map(|(v, _)| m.vars.get(v).copied())
            .collect();
        match (vs.len(), vs.first()) {
            (1, Some(&v)) => StoreRoot::Via(v),
            _ => StoreRoot::Any,
        }
    };
    stores
        .iter()
        .filter_map(|s| {
            let to = match s.to {
                StoreTo::Root(x) if s.refs || s.kind != StoreKind::Value => StoreRoot::Root(x),
                StoreTo::Through(b, l) if s.refs => via(s, (b, l)),
                StoreTo::Frames | StoreTo::Unknown => StoreRoot::Any,
                _ => return None,
            };
            Some(weft_verified::ir_stores::IrStore { node: s.node, to })
        })
        .collect()
}
