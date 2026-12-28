//! The mirror of the effects fragment of a component for the verified
//! check `weft_verified::eff_embed::eff_check` (track P stage L4, part 3;
//! `docs/plan/core-ir.md`, "L4 part 3 as built").
//!
//! Each body of a component (the entry body, each closure body and each
//! clause body: an island of the facts, as for [`super::embed::mirrors`])
//! gets a mirror program of its own:
//!
//! - four effects: `A` with one `once` operation, `M` with one `multi`
//!   operation, `F` with one `fail` operation (no continuation, W0504), and
//!   an effect with a `once` and a `multi` operation for the handler of a
//!   local `handle` with a `multi` operation (a copy of the frames of its
//!   handled body only; `proofs/effects/src/mixed.rs`);
//! - the block of the body. Its capabilities are `A` if a node of the body
//!   can abort (`may_abort`), and `M` if a node can copy it (`multi_at`:
//!   a `perform` of a `once` operation has `performs_once_at`). A
//!   clause body has the mode of its continuation: `fail` for a clause of
//!   `Fail.fail`, else the `once` flag of the continuation variable. The
//!   check rejects a clause of `fail` that resumes, as the type pass does
//!   (W0504, `weft_verified::eff_embed::rejected_uses`; [`w0504_rejects`]);
//! - for each fact node, a chain of mirror nodes: the `resume` of a clause
//!   (a use of the continuation at a node of `resumes_at`), a call of a stub
//!   that passes up `A` and `M` as the node needs and that takes the linear
//!   values that the node ends (`ends_linear`), and one `Acquire` for each
//!   linear value that the node makes live. A node with no successor ends
//!   with a `Return`;
//! - a stub block for each call (it consumes what it takes, then returns),
//!   and a `main` that makes the capabilities with `handle` and runs the
//!   body (a call, or a `perform` that runs the clause).
//!
//! The annotation of the first mirror node of a fact node is the state of
//! the checker there: `lin` is `live_linear`, with the `on abort` flag of
//! the type, and `k` is "the continuation is live (`live_in`) and not moved
//! (`moved`)". The other nodes of a chain get the state after the node
//! before them. The check then compares the facts at each edge.
//!
//! A node that starts a task (`spawned_at`, a `fork` branch too) is a node
//! like the others: the stub call takes the values that move into the task,
//! and the closure body of the task is an island with a mirror of its own.
//! A scope can cancel the task before it runs: the stub stands for that
//! too when each value that moves there has `on abort`, or when no task of
//! the node captures a linear value with no `on abort` (the value goes into
//! a block that starts the task). Else it aborts while it holds them
//! (`task_moves`; `docs/plan/core-ir.md`, "Effects fragment: tasks as
//! built"). The result of a frame that the body runs in
//! place (a scope body, a handled body) is a linear value of the body
//! (`own_result`). A live value whose scope ends at a node stays live
//! there (`unconsumed`). A move of a part that leaves a linear rest
//! (`rest_linear`) does not end the value.
//!
//! An affine value or a `once` value of the root frame of the body (not
//! linear, not a continuation) gets a slot too: a token, a linear value of
//! the model with `on abort` (`proofs/effects/src/affine.rs`;
//! `docs/plan/core-ir.md`, "W0302, W0502 and W0503 on the effects model as
//! built"). The root block acquires each token that is live at the entry. A
//! use of the value consumes the token, and acquires it again if the value
//! stays live. A suspension point that can copy the frame drops each
//! `many` token before it and acquires it again after it; a `once` token
//! stays, so the copies share it. A `once` token that the frame holds
//! across a `multi` node is live at the copy point: the value is live
//! after the node, or a live reference or an argument of the node points
//! into it (`weft_verified::eff_refine::spec_held`). A drop node on an edge
//! and a drop before a `Return` end each token that is no longer live. A
//! variable whose token an edge cannot carry, or with a fact in another
//! frame, has no token ([`EffMirror::tokens`]).
//!
//! A use of a linear value with a slot that the node does not end
//! consumes the slot and acquires it again (only consumes it if the slot is
//! empty and the value is moved): the model then needs a live value for
//! each use (`weft_verified::eff_refine::spec_lin_use_ok`, "W0302, W0502
//! and W0503 of the other values on the effects model as built"). A linear
//! `once` value that the frame holds across a `multi` node is live at a
//! call that can copy the frame (`spec_lin_copy_ok`).
//!
//! A body that the fragment does not cover gives the reason. The verified
//! check proves nothing about it.
//!
//! The checker validates each mirror against its facts with the verified
//! `weft_verified::eff_refine::eff_refines` ([`eff_refinement`] makes the
//! map: [`EffMirror::chains`] and [`EffMirror::frames`]; `docs/plan/core-ir.md`,
//! "Effects glue validation as built").

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::{FnFacts, NodeId, VarId, VarKind};
use weft_verified::eff_embed::{EffAnn, EffBlock, EffInstr, EffNode, EffProg, EffSig, OpMode};

use super::embed::{islands_extra, Islands, Out};
use super::frames::Dest;
use super::nodes::{NodeKey, Phase, NORMAL, ROW};
use super::Component;

/// The effect with one `once` operation.
const EFF_ONCE: usize = 0;
/// The effect with one `multi` operation.
const EFF_MULTI: usize = 1;
/// The effect with one `fail` operation (no continuation).
const EFF_FAIL: usize = 2;
/// The effect with a `once` operation and a `multi` operation: the handler
/// of a [`Site`] whose effect has a `multi` operation ([`Site::multi`]).
const EFF_MIXED: usize = 3;

/// The mirror of one body of a component.
#[derive(Debug)]
pub struct EffMirrored {
    /// The body.
    pub body: weft_ir::BodyId,
    /// The fact nodes of the body, the entry first.
    pub nodes: Vec<NodeId>,
    /// The mirror program, or the reason when the body is not in the
    /// fragment.
    pub mirror: Result<EffMirror, Out>,
}

/// A mirror program of one body, and where the body is in it.
#[derive(Debug)]
pub struct EffMirror {
    /// The program.
    pub prog: EffProg,
    /// The block of the body.
    pub block: usize,
    /// The first mirror node of each fact node of the body (in the order
    /// of [`EffMirrored::nodes`]), in the block of its frame.
    pub first: Vec<usize>,
    /// The block of each handled body whose clause can stop an abort
    /// (a site): the body of a `handle` of the mirror.
    pub handled: Vec<usize>,
    /// The chain of each fact node of the body (in the order of
    /// [`EffMirrored::nodes`]): its frame, its number of mirror nodes from
    /// its first node, and the variables that an abort path makes live
    /// into it.
    pub chains: Vec<Chain>,
    /// The frames of the mirror, the root first: the block and the slot of
    /// each linear variable of the frame (and of each token of the root).
    pub frames: Vec<(usize, BTreeMap<usize, usize>)>,
    /// The slots of the tokens of the block of the body: the affine values
    /// and the `once` values.
    pub tokens: Vec<usize>,
}

/// The chain of mirror nodes of one fact node.
#[derive(Debug, Clone, Default)]
pub struct Chain {
    /// The frame (an index into [`EffMirror::frames`]).
    pub frame: usize,
    /// The number of mirror nodes from the first node.
    pub len: usize,
    /// The variables that an abort path makes live into the node (the
    /// value of a clause that stops an abort, at a `Landing`).
    pub pre: Vec<usize>,
}

/// The map of the translation validation of the effects mirror.
///
/// The map goes from the facts `f` of a component to the mirror `m` of the
/// body with the fact nodes `nodes` ([`EffMirrored::nodes`]). The verified
/// check `weft_verified::eff_refine::eff_refines` uses it. `None` when a
/// node is out of range.
#[must_use]
pub fn eff_refinement(
    f: &FnFacts,
    nodes: &[NodeId],
    m: &EffMirror,
) -> Option<weft_verified::eff_refine::EffRefinement> {
    use weft_verified::eff_refine::{EffAt, EffFrame, EffRefinement};
    let mut node_of: Vec<Option<EffAt>> = (0..f.nodes.len()).map(|_| None).collect();
    for (i, n) in nodes.iter().enumerate() {
        let c = m.chains.get(i)?;
        *node_of.get_mut(n.index())? = Some(EffAt {
            frame: c.frame,
            first: *m.first.get(i)?,
            len: c.len,
            pre: c.pre.clone(),
        });
    }
    let frames = m
        .frames
        .iter()
        .map(|(block, slots)| {
            let mut slot_of = vec![None; f.vars.len()];
            for (&v, &s) in slots {
                if let Some(x) = slot_of.get_mut(v) {
                    *x = Some(s);
                }
            }
            EffFrame {
                block: *block,
                slot_of,
            }
        })
        .collect();
    let cont = f
        .vars
        .iter()
        .map(|i| i.kind == VarKind::Continuation)
        .collect();
    Some(EffRefinement {
        node_of,
        frames,
        cont,
    })
}

/// Builds the effects mirror of each body of component `c`.
///
/// # Errors
///
/// The reason when the islands of the component are not closed.
pub fn eff_mirrors(
    p: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    c: &Component,
) -> Result<Vec<EffMirrored>, Out> {
    let f = &c.facts;
    let (abort, copy) = cut_nodes(c);
    let sites = sites(p, tys, c);
    // The code after a `handle` whose clause stops an abort can run only
    // after the abort: an edge from the `handle` to its `Landing` puts it
    // in the island of the `handle`.
    let extra: Vec<(usize, usize)> = sites
        .iter()
        .filter(|s| s.near.is_none())
        .map(|s| (s.main, s.landing))
        .collect();
    let Islands {
        entries,
        members,
        succs,
        has_pred,
    } = islands_extra(c, &|_, b| !flag(&abort, b) && !flag(&copy, b), &extra)?;
    let mut all: Vec<Vec<usize>> = vec![Vec::new(); f.nodes.len()];
    for &(a, b) in &f.cfg_edge {
        if let Some(s) = all.get_mut(a.index()) {
            s.push(b.index());
        }
    }
    let mut keys: Vec<Option<NodeKey>> = vec![None; f.nodes.len()];
    for (key, node) in c.emitted.table.iter() {
        if let Some(x) = keys.get_mut(node.index()) {
            *x = Some(*key);
        }
    }
    let kont_makes = kont_makes(p, &keys);
    let mut dead = vec![true; f.nodes.len()];
    let mut work: Vec<usize> = entries.iter().map(|&(_, n)| n).collect();
    while let Some(a) = work.pop() {
        match dead.get_mut(a) {
            Some(d) if *d => *d = false,
            _ => continue,
        }
        work.extend(all.get(a).map_or(&[][..], Vec::as_slice));
    }
    let cfg = Cfg {
        succs,
        all,
        stops: stops(p, c),
        abort,
        copy,
        keys,
        sites,
        kont_makes,
        dead,
    };
    let ix = Index::new(f);
    let mut out = Vec::with_capacity(entries.len());
    for (i, &(b, en)) in entries.iter().enumerate() {
        let nodes = members.get(i).cloned().unwrap_or_default();
        let mirror = if has_pred.get(en).copied().unwrap_or(true) {
            Err("an edge into the entry")
        } else {
            let clause = i > 0 && i > c.emitted.closure_entries.len();
            let body = Body {
                id: b,
                clause,
                fail: clause && fail_clause(p, tys, b),
                own: own_result(p, c, b),
            };
            // A value that a local handler spares: the handled bodies of
            // the handlers whose clauses only resume get frames of their
            // own, so a suspension to such a handler does not reach the
            // frames outside it.
            // Last, a value of the frame of a node that a local handler
            // spares there gets no frame of its own: the mirror counts it
            // at the suspension.
            let run = |unw: bool, mixed: bool, used: &mut bool| {
                let one = |near: bool, loose: bool, used: &mut bool| {
                    one_body(
                        p,
                        f,
                        &ix,
                        (&body, &nodes, &cfg),
                        (near, unw, loose, mixed),
                        used,
                    )
                };
                match one(false, false, used) {
                    Err(SPARED) => match one(true, false, used) {
                        Err(why) => one(false, true, used).map_err(|_| why),
                        r => r,
                    },
                    r => r,
                }
            };
            // A value that a node of a handled body ends with no move moves
            // into that body. If the body is then out, the glue tries again
            // with no such move.
            // A handler with a `multi` operation ([`Site::multi`]): the
            // glue first gives its capability only the `once` operation, as
            // before. Only if the body is then out, or its mirror fails the
            // check, does it try the effect `EFF_MIXED` (a local copy): with
            // it, each node that passes up the capability also gets the
            // multi rule, also at a `once` operation.
            let tries = |mixed: bool| {
                let mut used = false;
                match run(true, mixed, &mut used) {
                    Err(_) if used => run(false, mixed, &mut used),
                    r => r,
                }
            };
            let checks = |m: &EffMirror| weft_verified::eff_embed::eff_check(&m.prog).is_ok();
            match tries(false) {
                Ok(m) if cfg.sites.iter().any(|x| x.multi) && !checks(&m) => {
                    Ok(tries(true).ok().filter(checks).unwrap_or(m))
                }
                Err(why) if cfg.sites.iter().any(|x| x.multi) => tries(true).map_err(|_| why),
                r => r,
            }
        };
        out.push(EffMirrored {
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

/// An island of the component: one body.
struct Body {
    /// The IR body.
    id: weft_ir::BodyId,
    /// The body is a clause body.
    clause: bool,
    /// The body is a clause of `Fail.fail`: it has no continuation.
    fail: bool,
    /// The variables of the result of the body ([`own_result`]).
    own: Vec<usize>,
}

/// A `handle` whose clause can stop an abort: an abort path to its handler
/// comes back to the normal path at the `Landing` of the `handle`
/// (`docs/plan/core-ir.md`, "Effects model: handlers that stop an abort as
/// built"). The mirror gives its handled body a block of its own, which a
/// `handle` of the mirror runs: the abort then unwinds only the frame of
/// that block, and the code after the `handle` runs on.
struct Site {
    /// The handled body.
    handled: weft_ir::BodyId,
    /// The `Main` node of the `handle`.
    main: usize,
    /// The `Exit` node of the `handle`, if it exists.
    exit: Option<usize>,
    /// The `Landing` node of the `handle`.
    landing: usize,
    /// The first node of the handled body.
    entry: Option<usize>,
    /// The abort destination of the handler.
    dest: u32,
    /// The variables that the value of a clause binds on an abort path to
    /// the handler (the `AbortValue` nodes).
    abort_makes: Vec<usize>,
    /// The variables of the result of the handled body ([`own_result`]).
    result: Vec<usize>,
    /// The `Post` node of the `handle`, if it exists.
    post: Option<usize>,
    /// The handler.
    handler: weft_ir::HandlerId,
    /// `None` for a handler whose clause stops an abort (the `Landing` node
    /// has a predecessor), and for a handler with a `multi` operation and a
    /// `once` operation whose handled body performs through it
    /// ([`Site::quiet`]). `Some(multi)` for a handler whose clauses only
    /// resume (no predecessor of the `Landing` node): `multi` when each
    /// operation of its effect is `multi`, else each one is `once`. The
    /// mirror gives the handled body of such a handler a frame only for a
    /// body that a local handler spares a value of ([`one_body`]).
    near: Option<bool>,
    /// The effect of the handler has a `multi` operation. Then the
    /// capability of the handler in the mirror ([`Tok::Local`]) has the
    /// effect [`EFF_MIXED`]: a `multi` operation through it copies only
    /// the frames inside the handled body.
    multi: bool,
    /// The capabilities of the handler in the facts (`performs_at`).
    caps: Vec<usize>,
    /// The `Landing` node has no predecessor: a handler with a `multi`
    /// operation and a `once` operation whose clauses only resume. The
    /// mirror uses the site only with the effect [`EFF_MIXED`] ([`one_body`]
    /// with `mixed`).
    quiet: bool,
}

/// The `handle` sites of component `c` whose `Landing` node has a
/// predecessor ([`Site`]).
fn sites(p: &weft_ir::Program, tys: &weft_ir::TyTable, c: &Component) -> Vec<Site> {
    let f = &c.facts;
    let mut has_pred = vec![false; f.nodes.len()];
    for &(_, b) in &f.cfg_edge {
        if let Some(x) = has_pred.get_mut(b.index()) {
            *x = true;
        }
    }
    let table = &c.emitted.table;
    let mut out = Vec::new();
    for (key, node) in table.iter() {
        if key.phase != Phase::Landing || key.dest != NORMAL {
            continue;
        }
        let term = p
            .bodies
            .get(key.body.index())
            .and_then(|b| b.blocks.get(key.block.index()))
            .map(|blk| &blk.term.kind);
        let Some(weft_ir::TermKind::Handle { handler, .. }) = term else {
            continue;
        };
        let Some(handled) = p.handlers.get(handler.index()).map(|d| d.handled) else {
            continue;
        };
        let ops = p
            .handlers
            .get(handler.index())
            .and_then(|d| tys.effects().get(d.effect.index()))
            .filter(|e| e.identity != super::frames::FAIL)
            .map(|e| e.ops.iter().map(|o| o.multi).collect::<Vec<bool>>());
        // A handler whose clauses only resume: the mode of its operations.
        // A handler with a `multi` operation and a `once` operation whose
        // clauses only resume is a site as a handler whose clause stops an
        // abort: its capability gets the effect [`EFF_MIXED`], whose clause
        // of the `multi` operation can end the `handle` in the mirror. No
        // abort comes to the `Landing`, so the mirror has one path more than
        // the facts.
        let near = if flag(&has_pred, node.index()) {
            None
        } else {
            match ops.as_deref() {
                Some([m, rest @ ..]) if rest.iter().all(|x| x == m) => Some(*m),
                Some(o) if o.contains(&true) => None,
                _ => continue,
            }
        };
        let at = |phase| table.get(NodeKey { phase, ..*key }).map(NodeId::index);
        let Some(main) = at(Phase::Main) else {
            continue;
        };
        let caps: Vec<usize> = c
            .emitted
            .handler_caps
            .iter()
            .filter(|&&(h, _)| h == *handler)
            .map(|&(_, x)| x.index())
            .collect();
        // A handler with a `multi` operation whose clauses only resume is a
        // site only if its handled body itself performs through it (a
        // `perform` of the handled body, not of a closure or a callee).
        let quiet = !flag(&has_pred, node.index()) && near.is_none();
        let direct = quiet
            && table.iter().any(|(k, n)| {
                k.body == handled
                    && k.at == super::nodes::TERM
                    && k.phase == Phase::Main
                    && k.dest == NORMAL
                    && p.bodies
                        .get(k.body.index())
                        .and_then(|b| b.blocks.get(k.block.index()))
                        .is_some_and(|blk| {
                            matches!(blk.term.kind, weft_ir::TermKind::Perform { .. })
                        })
                    && f.performs_at
                        .iter()
                        .any(|&(m, cap)| m == *n && caps.contains(&cap.index()))
            });
        if quiet && !direct {
            continue;
        }
        let dest = Dest::Handler {
            handler: *handler,
            value: true,
        }
        .id();
        let value_nodes: BTreeSet<usize> = table
            .iter()
            .filter(|(k, _)| k.phase == Phase::AbortValue && k.dest == dest)
            .map(|(_, n)| n.index())
            .collect();
        let empty: BTreeSet<(usize, usize)> = f
            .empty_at
            .iter()
            .map(|&(v, n)| (v.index(), n.index()))
            .collect();
        let mut abort_makes: Vec<usize> = f
            .rebound_at
            .iter()
            .filter(|&&(v, n)| {
                value_nodes.contains(&n.index()) && !empty.contains(&(v.index(), n.index()))
            })
            .chain(
                f.overwrites
                    .iter()
                    .filter(|&&(_, n)| value_nodes.contains(&n.index())),
            )
            .map(|&(v, _)| v.index())
            .collect();
        abort_makes.sort_unstable();
        abort_makes.dedup();
        let entry = p
            .bodies
            .get(handled.index())
            .and_then(|h| table.first(handled, h.entry, NORMAL))
            .map(NodeId::index);
        out.push(Site {
            handled,
            main,
            exit: at(Phase::Exit),
            landing: node.index(),
            entry,
            dest,
            abort_makes,
            result: own_result(p, c, handled),
            post: at(Phase::Post),
            handler: *handler,
            near,
            multi: near.is_none() && ops.is_some_and(|o| o.contains(&true)),
            caps,
            quiet,
        });
    }
    out
}

/// The variables of the result of body `b` (`_0`, [`VarKind::Result`]):
/// the body gives the value back to its caller. The result of a frame that
/// the body runs in place (a handled body, a scope body) is not in it: the
/// body moves that value at the site of the frame.
fn own_result(p: &weft_ir::Program, c: &Component, b: weft_ir::BodyId) -> Vec<usize> {
    let ret = |l: weft_ir::LocalId| {
        p.bodies
            .get(b.index())
            .and_then(|d| d.locals.get(l.index()))
            .is_some_and(|d| d.kind == weft_ir::LocalKind::Return)
    };
    c.emitted
        .vars
        .keys()
        .enumerate()
        .filter(|(_, k)| matches!(k, super::vars::VarKey::S(x, l) if *x == b && ret(*l)))
        .map(|(i, _)| i)
        .collect()
}

/// The edges of a component.
struct Cfg {
    /// The successors of each node on the normal path: no edge into an
    /// abort path. An edge from each [`Site`] to its `Landing` is in it.
    succs: Vec<Vec<usize>>,
    /// All successors of each node.
    all: Vec<Vec<usize>>,
    /// The exit nodes that do not return ([`stops`]).
    stops: Vec<bool>,
    /// The nodes of the abort paths ([`cut_nodes`]).
    abort: Vec<bool>,
    /// The nodes of the copies of a `multi` resume ([`cut_nodes`]).
    copy: Vec<bool>,
    /// The key of each node.
    keys: Vec<Option<NodeKey>>,
    /// The `handle` sites whose clause can stop an abort.
    sites: Vec<Site>,
    /// The nodes that make a closure with a `Kont` capture ([`kont_makes`]).
    kont_makes: Vec<bool>,
    /// The nodes that no search from an entry reaches along each edge (the
    /// code after a call of a function that never returns, track P). No run
    /// gets there: the facts at these nodes do not count.
    dead: Vec<bool>,
}

/// The nodes of the keys `keys` that make a closure with a `Kont` capture:
/// the `Main` node of a statement `t = closure c(...)` of program `p`,
/// where `c` captures a continuation. Such a node gives the continuation to
/// the closure value (plan stage F16): the mirror has a `Capture` there.
fn kont_makes(p: &weft_ir::Program, keys: &[Option<NodeKey>]) -> Vec<bool> {
    keys.iter()
        .map(|k| {
            let Some(k) = k else { return false };
            if k.phase != Phase::Main || k.dest != NORMAL {
                return false;
            }
            let stmt = p
                .bodies
                .get(k.body.index())
                .and_then(|b| b.blocks.get(k.block.index()))
                .and_then(|blk| blk.stmts.get(usize::try_from(k.at).ok()?));
            let Some(weft_ir::StmtKind::Assign(
                _,
                weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(c), _),
            )) = stmt.map(|x| &x.kind)
            else {
                return false;
            };
            p.closures.get(c.index()).is_some_and(|d| {
                d.captures
                    .iter()
                    .any(|x| x.mode == weft_ir::CaptureMode::Kont)
            })
        })
        .collect()
}

/// The nodes of component `c` that the mirror leaves out, with the edges
/// into them:
///
/// - the nodes of the abort paths: the nodes of an abort destination (not
///   [`super::nodes::NORMAL`]). The `A` capability of the stub call at a
///   node that can abort is the abort: the check of a `once` operation
///   (each live linear value has an `on abort` handler) covers it. An
///   abort path to a local handler whose clause stops the abort comes back
///   to the normal path at the `Landing` of its `handle` ([`Site`]): the
///   mirror runs the handled body in a block of its own, under a `handle`.
///   A body where an abort path comes back to another node is out;
/// - the nodes of the copies of a `multi` resume ([`super::nodes::Phase::Copy`]):
///   the code after a suspension point runs again. The `M` capability of
///   the stub call at the suspension point is the copy: the check of a
///   `multi` operation (no live linear value, no live `once`
///   continuation) covers it. A copy of the code after a `handle` for a
///   later `resume` (`nodes::ROW`, `post_row_edges`) is such a copy too,
///   not an abort path.
fn cut_nodes(c: &Component) -> (Vec<bool>, Vec<bool>) {
    let n = c.facts.nodes.len();
    let (mut abort, mut copy) = (vec![false; n], vec![false; n]);
    for (key, node) in c.emitted.table.iter() {
        let row =
            if key.phase == super::nodes::Phase::Copy && (key.dest == NORMAL || key.dest == ROW) {
                &mut copy
            } else if key.dest != super::nodes::NORMAL {
                &mut abort
            } else if key.phase == super::nodes::Phase::Copy {
                &mut copy
            } else {
                continue;
            };
        if let Some(x) = row.get_mut(node.index()) {
            *x = true;
        }
    }
    (abort, copy)
}

/// The exit nodes of component `c` (no successor) that do not return:
/// the terminator is `Unreachable` (control cannot come there) or
/// `UnwindExit` (the end of an abort path). A `return` of the mirror needs
/// no live linear value; at these nodes the mirror stops in a loop. The
/// mirror of an abort is the `A` capability of the stub call at the node
/// that can abort, so the check of the `once` operation (all linear values
/// have an `on abort` handler) covers the abort path.
fn stops(p: &weft_ir::Program, c: &Component) -> Vec<bool> {
    let n = c.facts.nodes.len();
    let mut out = vec![false; n];
    for (key, node) in c.emitted.table.iter() {
        if key.at != super::nodes::TERM {
            continue;
        }
        let stop = p
            .bodies
            .get(key.body.index())
            .and_then(|b| b.blocks.get(key.block.index()))
            .is_some_and(|blk| {
                matches!(
                    blk.term.kind,
                    weft_ir::TermKind::Unreachable | weft_ir::TermKind::UnwindExit
                )
            });
        if let (true, Some(x)) = (stop, out.get_mut(node.index())) {
            *x = true;
        }
    }
    out
}

/// The facts of a component by node and by variable.
struct Index {
    /// For each node: the variables that it rebinds.
    rebound: Vec<Vec<usize>>,
    /// For each node: the variables that it gives a value with no linear part.
    empty: Vec<Vec<usize>>,
    /// For each node: the variables that it overwrites.
    overwrites: Vec<Vec<usize>>,
    /// For each node: the variables that it moves.
    moved: Vec<Vec<usize>>,
    /// For each node: the variables that it moves only in part.
    rest: Vec<Vec<usize>>,
    /// For each node: the variables that it renews (`renews_at`, ADR 0026).
    renews: Vec<Vec<usize>>,
    /// For each node: the variables that an abort path finishes there.
    unwound: Vec<Vec<usize>>,
    /// For each node: the variables that it uses.
    uses: Vec<Vec<usize>>,
    /// For each node: the variables that a local handler spares there.
    spared: Vec<Vec<usize>>,
    /// For each node: the variables whose scope ends there.
    scope_end: Vec<Vec<usize>>,
    /// The nodes that can abort.
    may_abort: Vec<bool>,
    /// The nodes that can copy the frame.
    multi: Vec<bool>,
    /// The nodes that resume.
    resumes: Vec<bool>,
    /// The nodes that start a task.
    spawns: Vec<bool>,
    /// The nodes that start a task that captures a linear value with no
    /// `on abort` (the premise of the task rule of W0602).
    drops: Vec<bool>,
    /// For each node: the variables of `live_across_multi` there (W0503).
    /// At a `multi` node, a `once` value with a pair here and no live value
    /// after the node has a reference or an argument into it
    /// (`weft_verified::eff_refine::spec_held`).
    lam: Vec<Vec<usize>>,
    /// `moved(v, _)` of each linear variable `v` that a node uses.
    lin_moved: BTreeMap<usize, Vec<bool>>,
}

impl Index {
    fn new(f: &FnFacts) -> Self {
        let n = f.nodes.len();
        let rows = |r: &[(VarId, NodeId)]| {
            let mut out = vec![Vec::new(); n];
            for &(v, p) in r {
                if let Some(row) = out.get_mut(p.index()) {
                    row.push(v.index());
                }
            }
            out
        };
        let flags = |ps: &mut dyn Iterator<Item = NodeId>| {
            let mut out = vec![false; n];
            for p in ps {
                if let Some(x) = out.get_mut(p.index()) {
                    *x = true;
                }
            }
            out
        };
        // `multi_at` of the spec: the input facts and its three rules. A
        // `perform` of a `once` operation (`performs_once_at`) copies no
        // frame, also when another clause of the handler can resume more
        // than once (`clause_multi`).
        let clause_multi = |c| f.clause_multi.contains(&c);
        let body_multi = |c| f.body_multi.contains(&c);
        let multi = flags(
            &mut f
                .multi_at
                .iter()
                .copied()
                .chain(
                    f.performs_at
                        .iter()
                        .filter(|&&(p, c)| clause_multi(c) && !f.performs_once_at.contains(&(p, c)))
                        .map(|&(p, _)| p),
                )
                .chain(
                    f.resumes_at
                        .iter()
                        .filter(|&&(_, c)| body_multi(c) || clause_multi(c))
                        .map(|&(p, _)| p),
                ),
        );
        // The pairs of `live_across_multi`, with the verified analysis of
        // the checker. With no facts mirror, there are no pairs: then the
        // translation validation fails on a body that needs them.
        let mut lam = vec![Vec::new(); n];
        if let Some(ff) = weft_verified::copies::flow_facts(&f.rows()) {
            if weft_verified::eff_refine::flow_wf(&ff) {
                for (v, p) in weft_verified::flows_multi::multi_violations(&ff) {
                    if let Some(row) = lam.get_mut(p) {
                        row.push(v);
                    }
                }
            }
        }
        // `moved(v, _)` of the linear variables that a node uses.
        let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
        for &(a, b) in &f.cfg_edge {
            if let (Some(x), true) = (succ.get_mut(a.index()), b.index() < n) {
                x.push(b.index());
            }
        }
        let mask = |r: &[(VarId, NodeId)], v: usize| -> Vec<bool> {
            let mut out = vec![false; n];
            for &(x, p) in r {
                if x.index() == v {
                    if let Some(m) = out.get_mut(p.index()) {
                        *m = true;
                    }
                }
            }
            out
        };
        let used: BTreeSet<usize> = f.uses.iter().map(|&(v, _)| v.index()).collect();
        let lin_moved = used
            .into_iter()
            .filter(|&v| f.vars.get(v).is_some_and(|i| i.flags.linear))
            .map(|v| {
                // A node of `renews_at` gives `v` a new value after the move
                // (ADR 0026): `v` is not moved after it.
                let renews = mask(&f.renews_at, v);
                let gen: Vec<bool> = mask(&f.moved_at, v)
                    .into_iter()
                    .zip(&renews)
                    .map(|(m, &r)| m && !r)
                    .collect();
                let moved =
                    weft_verified::dataflow::propagate(&succ, &gen, &mask(&f.rebound_at, v));
                (v, moved)
            })
            .collect();
        Self {
            lam,
            lin_moved,
            rebound: rows(&f.rebound_at),
            empty: rows(&f.empty_at),
            overwrites: rows(&f.overwrites),
            moved: rows(&f.moved_at),
            rest: rows(&f.rest_linear),
            renews: rows(&f.renews_at),
            unwound: rows(&f.unwound_at),
            uses: rows(&f.uses),
            spared: rows(&f.spared_at),
            scope_end: rows(&f.scope_end),
            may_abort: flags(&mut f.may_abort.iter().copied()),
            multi,
            resumes: flags(&mut f.resumes_at.iter().map(|&(p, _)| p)),
            spawns: flags(&mut f.spawned_at.iter().map(|&(_, p)| p)),
            drops: flags(&mut f.spawned_at.iter().filter_map(|&(t, p)| {
                f.captures
                    .iter()
                    .any(|&(u, x)| {
                        u == t
                            && f.vars
                                .get(x.index())
                                .is_some_and(|i| i.flags.linear && !i.flags.has_on_abort)
                    })
                    .then_some(p)
            })),
        }
    }
}

/// A row of an index at node `p`.
fn at(rows: &[Vec<usize>], p: usize) -> &[usize] {
    rows.get(p).map_or(&[][..], Vec::as_slice)
}

/// A flag of an index at node `p`.
fn flag(flags: &[bool], p: usize) -> bool {
    flags.get(p).copied().unwrap_or(false)
}

/// What a fact node does in the effects fragment.
struct Events {
    /// The node resumes the continuation of the clause.
    resume: bool,
    /// The node gives the continuation of the clause to a closure value
    /// that it makes (`Capture`, plan stage F16).
    capture: bool,
    /// The slots of the linear values that the node ends.
    ends: Vec<usize>,
    /// The slots of the linear values that the node makes live.
    makes: Vec<usize>,
}

/// A capability of a frame of the mirror.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Tok {
    /// `A`: an abort that no handler of the body stops (the `once`
    /// operation).
    Once,
    /// `M`: a copy of the frame (the `multi` operation).
    Multi,
    /// The handler of [`Site`] `s` of the component (an index into
    /// [`Cfg::sites`]): an abort that its clause stops, with the flag
    /// [`Site::multi`] (a `multi` operation of the handler: a copy of the
    /// frames inside its handled body only).
    Local(usize, bool),
    /// The handler of [`Site`] `s` whose clauses only resume
    /// ([`Site::near`]), with the flag `multi` of its operations: a
    /// suspension that does not reach the frames outside its handled body.
    Near(usize, bool),
}

impl Tok {
    /// A suspension through the capability can copy the frame: `M`, or a
    /// local handler with a `multi` operation.
    const fn copies(self) -> bool {
        matches!(self, Self::Multi | Self::Local(_, true))
    }

    /// The effect of the mirror for the capability.
    const fn eff(self) -> usize {
        match self {
            Self::Multi | Self::Near(_, true) => EFF_MULTI,
            Self::Local(_, true) => EFF_MIXED,
            Self::Once | Self::Local(_, false) | Self::Near(_, false) => EFF_ONCE,
        }
    }
}

/// A frame of the mirror of a body: the body itself (the root), or the
/// handled body of a [`Site`].
struct Frame {
    /// The site of a handled body, `None` for the root.
    site: Option<usize>,
    /// The frame of the `handle` of the site (the root: itself).
    parent: usize,
    /// The fact nodes of the frame, the entry first.
    nodes: Vec<usize>,
    /// The successors of each node in the frame (indices into `nodes`).
    succ: Vec<Vec<usize>>,
    /// The node returns to the `handle` (the end of the handled body).
    returns: Vec<bool>,
    /// The linear variables that the `handle` moves into the handled body,
    /// in the order of their slots.
    params: Vec<usize>,
    /// The slot of each linear variable of the frame: `params` first.
    slot_of: BTreeMap<usize, usize>,
    /// The capabilities of the frame.
    env: Vec<Tok>,
    /// For a node of the frame with a `handle` of a handled body: the
    /// linear values of the frame that a node inside the handled body
    /// binds (a clause that a callee runs there binds a value of the site,
    /// or the handled body gives the value a new value). The chain
    /// acquires them after the call of the handled body. A value that the
    /// `handle` moves into the handled body stays here only if the site
    /// gets it back: it is live at a stop of an abort inside the handled
    /// body, or at the end of the handled body ([`prune_lifts`]).
    lifts: BTreeMap<usize, Vec<usize>>,
}

impl Frame {
    /// The `on abort` flag of each slot.
    fn on_abort(&self, f: &FnFacts) -> Vec<bool> {
        let mut v = vec![false; self.slot_of.len()];
        for (&var, &s) in &self.slot_of {
            if let (Some(x), Some(i)) = (v.get_mut(s), f.vars.get(var)) {
                *x = i.flags.has_on_abort;
            }
        }
        v
    }

    /// The effects of the capabilities.
    fn effs(&self) -> Vec<usize> {
        self.env.iter().map(|t| t.eff()).collect()
    }
}

/// The frames of an island and the frame of each node of it.
struct Frames {
    /// The frames: the root first, then each frame after its parent.
    list: Vec<Frame>,
    /// The frame of each node of the island.
    of: BTreeMap<usize, usize>,
}

impl Frames {
    /// Frame `a` is frame `b` or a frame inside it.
    fn inside(&self, mut a: usize, b: usize) -> bool {
        loop {
            if a == b {
                return true;
            }
            match self.list.get(a) {
                Some(fr) if a != 0 => a = fr.parent,
                _ => return false,
            }
        }
    }

    /// The frame of node `n`.
    fn at(&self, n: usize) -> Option<usize> {
        self.of.get(&n).copied()
    }
}

/// The frames of the island `nodes` of `body` (the entry first), with the
/// sites `isl` of the island ([`Site`]).
fn frames(
    p: &weft_ir::Program,
    body: &Body,
    nodes: &[usize],
    cfg: &Cfg,
    isl: &[usize],
) -> Result<Frames, Out> {
    let site_of_body: BTreeMap<weft_ir::BodyId, usize> = isl
        .iter()
        .enumerate()
        .filter_map(|(i, &s)| cfg.sites.get(s).map(|x| (x.handled, i + 1)))
        .collect();
    let frame_of_body = |b0: weft_ir::BodyId| -> Result<usize, Out> {
        let mut b = b0;
        for _ in 0..=p.bodies.len() {
            if b == body.id {
                return Ok(0);
            }
            if let Some(&fi) = site_of_body.get(&b) {
                return Ok(fi);
            }
            b = p
                .bodies
                .get(b.index())
                .and_then(|x| x.parent)
                .ok_or("a node out of its body")?;
        }
        Err("a node out of its body")
    };
    let frame_of_node = |n: usize| -> Result<usize, Out> {
        match cfg.keys.get(n).copied().flatten() {
            Some(k) => frame_of_body(k.body),
            None => Ok(0),
        }
    };
    let mut of: BTreeMap<usize, usize> = BTreeMap::new();
    for &n in nodes {
        of.insert(n, frame_of_node(n)?);
    }
    let mut list = vec![Frame {
        site: None,
        parent: 0,
        nodes: Vec::new(),
        succ: Vec::new(),
        returns: Vec::new(),
        params: Vec::new(),
        slot_of: BTreeMap::new(),
        env: Vec::new(),
        lifts: BTreeMap::new(),
    }];
    for &s in isl {
        let site = cfg.sites.get(s).ok_or("a site out of range")?;
        list.push(Frame {
            site: Some(s),
            parent: *of.get(&site.main).ok_or("a handle out of the body")?,
            nodes: Vec::new(),
            succ: Vec::new(),
            returns: Vec::new(),
            params: Vec::new(),
            slot_of: BTreeMap::new(),
            env: Vec::new(),
            lifts: BTreeMap::new(),
        });
    }
    for &n in nodes {
        if let Some(fr) = of.get(&n).and_then(|&fi| list.get_mut(fi)) {
            fr.nodes.push(n);
        }
    }
    // The entry of a handled body first.
    for fr in list.iter_mut().skip(1) {
        let entry = fr
            .site
            .and_then(|s| cfg.sites.get(s))
            .and_then(|s| s.entry)
            .ok_or("a handled body with no entry")?;
        let at = fr
            .nodes
            .iter()
            .position(|&n| n == entry)
            .ok_or("a handled body with no entry")?;
        fr.nodes.swap(0, at);
    }
    // The order: each frame after its parent.
    let depth = |mut fi: usize| {
        let mut d = 0usize;
        while fi != 0 && d <= list.len() {
            fi = list.get(fi).map_or(0, |fr| fr.parent);
            d += 1;
        }
        d
    };
    if (1..list.len()).any(|fi| depth(fi) > list.len()) {
        return Err("handled bodies in a cycle");
    }
    let mut order: Vec<usize> = (0..list.len()).collect();
    order.sort_by_key(|&fi| depth(fi));
    let new_index: BTreeMap<usize, usize> =
        order.iter().enumerate().map(|(i, &fi)| (fi, i)).collect();
    let mut sorted: Vec<Option<Frame>> = list.into_iter().map(Some).collect();
    let mut list: Vec<Frame> = Vec::with_capacity(sorted.len());
    for &fi in &order {
        let mut fr = sorted
            .get_mut(fi)
            .and_then(Option::take)
            .ok_or("a frame out of range")?;
        fr.parent = new_index.get(&fr.parent).copied().unwrap_or(0);
        list.push(fr);
    }
    for x in of.values_mut() {
        *x = new_index.get(x).copied().unwrap_or(0);
    }
    let mut out = Frames { list, of };
    // The successors in each frame. The `Main` node of a site goes on to
    // its `Exit` and its `Landing`; the end of a handled body returns.
    let child_main: BTreeMap<usize, usize> = (1..out.list.len())
        .filter_map(|fi| {
            let s = out.list.get(fi)?.site?;
            Some((cfg.sites.get(s)?.main, s))
        })
        .collect();
    for fi in 0..out.list.len() {
        let Some(fr) = out.list.get(fi) else { continue };
        let pos: BTreeMap<usize, usize> =
            fr.nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
        let own_exit = fr.site.and_then(|s| cfg.sites.get(s)).and_then(|s| s.exit);
        let mut succ = Vec::with_capacity(fr.nodes.len());
        let mut returns = Vec::with_capacity(fr.nodes.len());
        for &n in &fr.nodes {
            let mut row = Vec::new();
            let mut ret = false;
            let main_of = child_main.get(&n).and_then(|&s| cfg.sites.get(s));
            for &q in at(&cfg.succs, n) {
                if !out.of.contains_key(&q) {
                    return Err("an edge out of the body");
                }
                if let Some(&j) = pos.get(&q) {
                    row.push(j);
                } else if main_of.is_some_and(|s| s.entry == Some(q)) {
                    // Into the handled body: the `handle` of the mirror.
                } else if own_exit == Some(q) {
                    ret = true;
                } else {
                    return Err("an edge between a handled body and its site");
                }
            }
            if let Some(x) = main_of.and_then(|s| s.exit) {
                if let Some(&j) = pos.get(&x) {
                    row.push(j);
                }
            }
            if ret && !row.is_empty() {
                return Err("a node of a handled body that returns and goes on");
            }
            row.sort_unstable();
            row.dedup();
            succ.push(row);
            returns.push(ret);
        }
        if let Some(fr) = out.list.get_mut(fi) {
            fr.succ = succ;
            fr.returns = returns;
        }
    }
    Ok(out)
}

/// The type pass rejects clause body `b` with W0504.
///
/// A W0504 diagnostic of `diags` is inside the source of the body. A checker that compares the
/// verdict of the effects check on the mirror of a clause of `fail` uses
/// it: W0504 is an error of the type pass, not of the facts.
pub fn w0504_rejects(
    p: &weft_ir::Program,
    b: weft_ir::BodyId,
    diags: &[weft_syntax::diag::Diagnostic],
) -> bool {
    let Some(sp) = p.body(b).map(|x| x.origin.span) else {
        return false;
    };
    diags.iter().any(|d| {
        d.code == weft_syntax::diag::Code::W0504 && sp.lo <= d.span.lo && d.span.hi <= sp.hi
    })
}

/// Body `b` is a clause of `Fail.fail` (the standard effect `Fail`): its
/// operation has no continuation.
fn fail_clause(p: &weft_ir::Program, tys: &weft_ir::TyTable, b: weft_ir::BodyId) -> bool {
    let Some(weft_ir::BodyKind::Clause(h, _)) = p.body(b).map(|x| x.kind) else {
        return false;
    };
    p.handlers
        .get(h.index())
        .and_then(|d| tys.effects().get(d.effect.index()))
        .is_some_and(|d| d.identity == super::frames::FAIL)
}

/// The capabilities of the handlers whose clauses only resume and whose
/// handled body has a frame in `fs` ([`Site::near`]): for each capability,
/// the frame and the token. A `resumes_at` node of a clause of the handler
/// gives its capability.
fn near_caps(
    p: &weft_ir::Program,
    f: &FnFacts,
    cfg: &Cfg,
    fs: &Frames,
) -> BTreeMap<usize, (usize, Tok)> {
    let mut out = BTreeMap::new();
    for &(n, c) in &f.resumes_at {
        let Some(mut b) = cfg.keys.get(n.index()).copied().flatten().map(|k| k.body) else {
            continue;
        };
        let mut h = None;
        for _ in 0..=p.bodies.len() {
            match p.body(b) {
                Some(x) => match x.kind {
                    weft_ir::BodyKind::Clause(hh, _) => {
                        h = Some(hh);
                        break;
                    }
                    _ => match x.parent {
                        Some(q) => b = q,
                        None => break,
                    },
                },
                None => break,
            }
        }
        let Some(h) = h else { continue };
        for (g, fr) in fs.list.iter().enumerate() {
            let Some(s) = fr.site else { continue };
            let Some(site) = cfg.sites.get(s) else {
                continue;
            };
            if let (true, Some(m)) = (site.handler == h, site.near) {
                out.insert(c.index(), (g, Tok::Near(s, m)));
            }
        }
    }
    out
}

/// The handler of [`Site`] `s` has a `multi` operation ([`Site::multi`]).
fn site_multi(cfg: &Cfg, s: usize) -> bool {
    cfg.sites.get(s).is_some_and(|x| x.multi)
}

/// The sites of the `multi` operations of node `n` in frame `fi`, if each
/// one is local: each capability that `n` performs through is a capability
/// of the handler of a [`Site`] with [`Site::multi`] whose frame is around
/// `n`, and `n` resumes no continuation. A copy at `n` then copies only
/// the frames inside the handled bodies of these sites, as the facts give
/// it (`spared_at`). Else `None`: the copy goes to `M`.
fn local_multi(f: &FnFacts, cfg: &Cfg, fs: &Frames, n: usize, fi: usize) -> Option<Vec<usize>> {
    if f.resumes_at.iter().any(|&(m, _)| m.index() == n) {
        return None;
    }
    let mut out = Vec::new();
    for &(m, c) in &f.performs_at {
        if m.index() != n {
            continue;
        }
        // A capability of a site with no `multi` operation, whose frame is
        // around `n`: an abort there goes to that site (an abort token of
        // the node), and it copies no frame.
        let once_site = cfg.sites.iter().enumerate().any(|(s, x)| {
            !x.multi
                && x.caps.contains(&c.index())
                && fs
                    .list
                    .iter()
                    .enumerate()
                    .any(|(g, fr)| fr.site == Some(s) && fs.inside(fi, g))
        });
        if once_site {
            continue;
        }
        let s = cfg
            .sites
            .iter()
            .position(|x| x.multi && x.caps.contains(&c.index()))?;
        let around = fs
            .list
            .iter()
            .enumerate()
            .any(|(g, fr)| fr.site == Some(s) && fs.inside(fi, g));
        if !around {
            return None;
        }
        if !out.contains(&s) {
            out.push(s);
        }
    }
    (!out.is_empty()).then_some(out)
}

/// Node `n` is a `perform` of an operation of the handler of each site
/// `ss`, and the clause of that operation aborts only through a `resume`:
/// no node of the clause body (or of a body inside it) can abort
/// (`may_abort`) but a `resume` (`resumes_at`). An abort at `n` then comes
/// from a run of the rest of the handled body that the `resume` starts, as
/// for `spared_at` (`factgen::handlers`, `spare`).
fn resume_aborts_only(p: &weft_ir::Program, ix: &Index, cfg: &Cfg, n: usize, ss: &[usize]) -> bool {
    let Some(k) = cfg.keys.get(n).copied().flatten() else {
        return false;
    };
    if k.at != super::nodes::TERM || k.phase != Phase::Main || k.dest != NORMAL {
        return false;
    }
    let term = p
        .bodies
        .get(k.body.index())
        .and_then(|b| b.blocks.get(k.block.index()))
        .map(|blk| &blk.term.kind);
    let Some(weft_ir::TermKind::Perform { op, .. }) = term else {
        return false;
    };
    let handlers: Vec<weft_ir::HandlerId> = ss
        .iter()
        .filter_map(|&s| cfg.sites.get(s).map(|x| x.handler))
        .collect();
    let clauses: Vec<weft_ir::BodyId> = p
        .bodies
        .iter()
        .enumerate()
        .filter(|(_, b)| {
            matches!(b.kind, weft_ir::BodyKind::Clause(h, o) if o == *op && handlers.contains(&h))
        })
        .filter_map(|(i, _)| u32::try_from(i).ok().map(weft_ir::BodyId))
        .collect();
    if clauses.is_empty() {
        return false;
    }
    // Body `b` is a body of `clauses` or a body inside one.
    let in_clause = |mut b: weft_ir::BodyId| {
        for _ in 0..=p.bodies.len() {
            if clauses.contains(&b) {
                return true;
            }
            match p.body(b).and_then(|x| x.parent) {
                Some(q) => b = q,
                None => return false,
            }
        }
        false
    };
    cfg.keys.iter().enumerate().all(|(m, key)| {
        !flag(&ix.may_abort, m)
            || flag(&ix.resumes, m)
            || key.is_none_or(|key| !in_clause(key.body))
    })
}

/// The abort destinations of a later run at the `Post` node of site `s`, in
/// frame `fi` (the frame of the node). A later run runs the rest of the
/// handled body and the code of a clause after its `resume`. So its aborts
/// are the aborts of the nodes in the frames of the handled body and of the
/// nodes of the clauses of the handler (and of the bodies inside them),
/// other than a `resume`. Each such node that can abort (`may_abort`) must
/// have an abort edge, and each abort edge goes to a site whose frame is
/// around `fi` (a [`Tok::Local`]) or past the function ([`Tok::Once`]).
/// `None` if a node that can abort has no abort edge, or the handled body
/// has no frame.
fn post_dests(
    p: &weft_ir::Program,
    ix: &Index,
    cfg: &Cfg,
    fs: &Frames,
    (s, fi): (usize, usize),
    smulti: &dyn Fn(usize) -> bool,
) -> Option<BTreeSet<Tok>> {
    let site = cfg.sites.get(s)?;
    let hf = fs.list.iter().position(|fr| fr.site == Some(s))?;
    // Body `b` is a clause of the handler of the site, or a body inside one.
    let in_clause = |mut b: weft_ir::BodyId| {
        for _ in 0..=p.bodies.len() {
            if p.body(b).is_some_and(
                |x| matches!(x.kind, weft_ir::BodyKind::Clause(h, _) if h == site.handler),
            ) {
                return true;
            }
            match p.body(b).and_then(|x| x.parent) {
                Some(q) => b = q,
                None => return false,
            }
        }
        false
    };
    let mut out = BTreeSet::new();
    for (m, key) in cfg.keys.iter().enumerate() {
        if !flag(&ix.may_abort, m) || flag(&ix.resumes, m) || flag(&cfg.dead, m) {
            continue;
        }
        let ours = fs.at(m).is_some_and(|g| fs.inside(g, hf))
            || key.is_some_and(|k| fs.at(m).is_none() && in_clause(k.body));
        if !ours {
            continue;
        }
        let edges: Vec<usize> = at(&cfg.all, m)
            .iter()
            .copied()
            .filter(|&q| flag(&cfg.abort, q))
            .collect();
        if edges.is_empty() {
            return None;
        }
        for q in edges {
            let d = cfg.keys.get(q).copied().flatten().map(|k| k.dest);
            // An abort to the site itself ends the `handle` at its
            // `Landing`: a clause that ends the call with no `resume`.
            if d == Some(site.dest) {
                continue;
            }
            let mut g = fi;
            let mut local = None;
            while g != 0 {
                let Some(fr) = fs.list.get(g) else { break };
                if let Some(x) = fr.site {
                    if cfg.sites.get(x).map(|y| y.dest) == d {
                        local = Some(x);
                        break;
                    }
                }
                g = fr.parent;
            }
            out.insert(local.map_or(Tok::Once, |x| Tok::Local(x, smulti(x))));
        }
    }
    Some(out)
}

/// The handler of [`Site`] `s` has clauses that resume first, and `once`
/// operations: the mirror gives its handled body the flag `near`.
fn near_frame(cfg: &Cfg, s: usize) -> bool {
    cfg.sites.get(s).is_some_and(|x| x.near == Some(false))
}

/// The mirror of one body with nodes `nodes` (the entry first).
#[allow(clippy::too_many_lines)]
fn one_body(
    p: &weft_ir::Program,
    f: &FnFacts,
    ix: &Index,
    (body, nodes, cfg): (&Body, &[usize], &Cfg),
    (near, unw, loose, mixed): (bool, bool, bool, bool),
    used: &mut bool,
) -> Result<EffMirror, Out> {
    // The handler of site `s` gets the effect `EFF_MIXED` (only with
    // `mixed`).
    let smulti = |s: usize| mixed && site_multi(cfg, s);
    let in_body: BTreeMap<usize, usize> = nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    // The sites of the island.
    let isl: Vec<usize> = (0..cfg.sites.len())
        .filter(|&s| {
            cfg.sites.get(s).is_some_and(|x| {
                in_body.contains_key(&x.main) && (near || x.near.is_none()) && (mixed || !x.quiet)
            })
        })
        .collect();
    let landing_of = |r: usize| {
        isl.iter()
            .copied()
            .find(|&s| cfg.sites.get(s).is_some_and(|x| x.landing == r))
    };
    // A body with an edge to a copy of the code after a `handle` (`ROW`):
    // before, the glue took the copy for an abort path that comes back to
    // the normal path. If the check fails on the mirror, the body is out
    // with that reason.
    let mut relaxed: Option<Out> = nodes
        .iter()
        .flat_map(|&p| at(&cfg.all, p).iter().copied())
        .any(|q| {
            cfg.keys
                .get(q)
                .copied()
                .flatten()
                .is_some_and(|k| k.phase == Phase::Copy && k.dest == ROW)
        })
        .then_some("an abort path that comes back to the normal path");
    // The abort paths of the body end out of it, or at the `Landing` of a
    // site of the body.
    let mut work: Vec<usize> = nodes
        .iter()
        .flat_map(|&p| at(&cfg.all, p).iter().copied())
        .filter(|&q| flag(&cfg.abort, q))
        .collect();
    let mut seen = vec![false; cfg.abort.len()];
    while let Some(q) = work.pop() {
        match seen.get_mut(q) {
            Some(x) if !*x => *x = true,
            _ => continue,
        }
        for &r in at(&cfg.all, q) {
            if flag(&cfg.abort, r) {
                work.push(r);
            } else if !flag(&cfg.copy, r) && landing_of(r).is_none() {
                return Err("an abort path that comes back to the normal path");
            }
        }
    }
    let mut fs = frames(p, body, nodes, cfg, &isl)?;
    let nf = fs.list.len();
    let site = |fi: usize| {
        fs.list
            .get(fi)
            .and_then(|fr| fr.site)
            .and_then(|s| cfg.sites.get(s))
    };
    // The linear variables of each frame (not the result of the frame: a
    // move into it gives the value to the caller or to the `handle`).
    let mut home: BTreeMap<usize, usize> = BTreeMap::new();
    let mut own: Vec<Vec<usize>> = vec![Vec::new(); nf];
    let mut lifts: Vec<BTreeMap<usize, Vec<usize>>> = vec![BTreeMap::new(); nf];
    for fi in 0..nf {
        let result: &[usize] = match site(fi) {
            Some(s) => &s.result,
            None => &body.own,
        };
        let mut vars: Vec<usize> = Vec::new();
        for &n in fs.list.get(fi).map_or(&[][..], |fr| fr.nodes.as_slice()) {
            vars.extend(at(&ix.rebound, n).iter().chain(at(&ix.overwrites, n)));
        }
        let made_here: BTreeSet<usize> = vars.iter().copied().collect();
        // The values that a node of the frame makes live (a binding of an
        // empty value, such as `None`, does not).
        let live_here: BTreeSet<usize> = fs
            .list
            .get(fi)
            .map_or(&[][..], |fr| fr.nodes.as_slice())
            .iter()
            .flat_map(|&n| {
                at(&ix.rebound, n)
                    .iter()
                    .filter(move |v| !at(&ix.empty, n).contains(v))
                    .chain(at(&ix.overwrites, n))
            })
            .copied()
            .collect();
        for c in 1..nf {
            if fs.list.get(c).is_some_and(|fr| fr.parent == fi) {
                vars.extend(site(c).map_or(&[][..], |s| s.abort_makes.as_slice()));
            }
        }
        for v in vars {
            let Some(info) = f.vars.get(v) else {
                return Err("a variable out of range");
            };
            if !info.flags.linear || result.contains(&v) {
                continue;
            }
            // A value whose `on abort` comes only from a type argument (a
            // `Task<T>` handle) is in the mirror only without `on abort`:
            // the proof (`weft_check::proof`) clears the flag first, so the
            // mirror holds for each type argument. The mirror has no rule
            // for the portability of a value.
            if !info.generic.linear.is_empty()
                || (info.flags.has_on_abort && !info.generic.on_abort.is_empty())
            {
                return Err("a linear value whose flags depend on a type parameter");
            }
            match home.get(&v) {
                Some(&h) if h != fi && made_here.contains(&v) && fs.inside(fi, h) => {
                    // A value of a frame around that a node of this handled
                    // body binds: the frame around gets the value at the
                    // `handle` of the handled body inside it. The value is
                    // a variable of the frame around, so an abort that a
                    // clause stops does not unwind it, and it can be live
                    // after the `handle`. A node of the handled body can
                    // also end the value (a clause that the node runs moves
                    // it, or an abort past the function unwinds it): the
                    // value has no slot in the handled body, so the
                    // validation (`eff_refines`) needs that no rule of the
                    // facts holds for it at that node (`spec_direct`). If
                    // the check or the validation fails on the mirror, the
                    // body is out with the reason of before.
                    // Only empty values: the frame around needs no value at
                    // the `handle`.
                    if !live_here.contains(&v) {
                        relaxed.get_or_insert(HANDLED);
                        continue;
                    }
                    let mut g = fi;
                    while let Some(fr) = fs.list.get(g) {
                        if fr.parent == h || g == 0 {
                            break;
                        }
                        g = fr.parent;
                    }
                    let main = site(g).ok_or(HANDLED)?.main;
                    if let Some(l) = lifts.get_mut(h) {
                        let row: &mut Vec<usize> = l.entry(main).or_default();
                        if !row.contains(&v) {
                            row.push(v);
                        }
                    }
                    relaxed.get_or_insert(HANDLED);
                }
                Some(&h) if h != fi => return Err(HANDLED),
                Some(_) => {}
                None => {
                    home.insert(v, fi);
                    if let Some(o) = own.get_mut(fi) {
                        o.push(v);
                    }
                }
            }
        }
    }
    for (fr, l) in fs.list.iter_mut().zip(lifts) {
        fr.lifts = l;
    }
    // A linear value of a frame is local to it and to the handled bodies
    // inside it: a clause that sets a variable of the body around it (a
    // shared variable) is out. The value of a clause that stops an abort
    // binds on the abort path (`AbortValue`).
    let value_node = |n: usize| {
        cfg.keys.get(n).copied().flatten().is_some_and(|k| {
            k.phase == Phase::AbortValue
                && isl
                    .iter()
                    .any(|&s| cfg.sites.get(s).is_some_and(|x| x.dest == k.dest))
        })
    };
    // A `Copy` node: a `multi` resume copies the frames there, and each
    // variable of the copied frames gets its copied value (`rebound_at`).
    // The frames of the body are in the copy only if a node of the body
    // can copy them (`multi_at`: the clause or the callee that it runs
    // waits at a `multi` operation). The `M` capability of the stub call
    // at that node is the copy ([`cut_nodes`]), so such a binding is not a
    // change of the value by another body.
    let copies = nodes.iter().any(|&n| flag(&ix.multi, n));
    let copy_here = |n: usize| copies && flag(&cfg.copy, n);
    let dead = |n: usize| flag(&cfg.dead, n);
    let outside_at = |v: usize, n: usize| {
        let Some(&h) = home.get(&v) else {
            return false;
        };
        if dead(n) {
            return false;
        }
        match fs.at(n) {
            Some(fi) => !fs.inside(fi, h),
            None => !value_node(n),
        }
    };
    let mut copied_any = false;
    // A move of a linear value of a frame in another body (a clause body
    // that consumes the value). The facts give each move of a clause also
    // at the node that runs the clause, a node of this body (the `perform`;
    // `factgen::handlers::project`), so the mirror takes the slot there.
    // The node of the clause is in the map of the clause body, and
    // `eff_moves_rest` checks W0302 there on the facts (the value has no
    // slot in the clause body). If the check fails on the mirror, the body
    // is out with the reason of before.
    let moved_elsewhere = |v: usize, n: usize| {
        home.contains_key(&v) && fs.at(n).is_none() && !value_node(n) && !dead(n)
    };
    let mut moved_any = false;
    let mut rebound_any = false;
    let mut over_any = false;
    let outside = f
        .rebound_at
        .iter()
        .filter(|&&(v, n)| {
            let copied = copy_here(n.index()) && home.contains_key(&v.index());
            copied_any |= copied;
            // A clause body that moves the value and then binds it again
            // (`rebound_at` at a node of the clause body). The facts give
            // the result at the node that runs the clause
            // (`factgen::handlers`), so the mirror sees it there.
            let other = !copied && moved_elsewhere(v.index(), n.index());
            rebound_any |= other;
            !copied && !other
        })
        // An overwrite in another body (the node that runs a clause that
        // binds the value again on some paths) is a fact of that body, as
        // a binding there is.
        .chain(f.overwrites.iter().filter(|&&(v, n)| {
            let other = moved_elsewhere(v.index(), n.index());
            over_any |= other;
            !other
        }))
        .chain(f.moved_at.iter().filter(|&&(v, n)| {
            let other = moved_elsewhere(v.index(), n.index());
            moved_any |= other;
            !other
        }))
        .any(|&(v, n)| outside_at(v.index(), n.index()));
    // A use of a linear value of a frame in another body (a closure body or
    // a clause body that reads the value) does not change the value. The
    // mirror of this body does not see it. Each verdict at that node comes
    // from the certificate of the other body: its map covers the node
    // (`eff_cover`), and `eff_moves_rest` checks W0302 there on the facts
    // (the value has no slot in the other body, so its model does not
    // decide it). A use in a frame of this body outside the frame of the
    // value stays out.
    let used_elsewhere = f.uses.iter().any(|&(v, n)| {
        let (v, n) = (v.index(), n.index());
        home.contains_key(&v) && fs.at(n).is_none() && !value_node(n) && !dead(n)
    });
    let used_outside = f.uses.iter().any(|&(v, n)| {
        let (v, n) = (v.index(), n.index());
        fs.at(n).is_some() && outside_at(v, n)
    });
    if outside || used_outside {
        return Err(SHARED);
    }
    if copied_any || used_elsewhere || moved_any || rebound_any || over_any {
        relaxed = Some(SHARED);
    }
    // The slots: the values that a `handle` moves into the handled body
    // first (a move of them in the handled body), then the values of the
    // frame.
    for fi in 0..nf {
        let parent = fs.list.get(fi).map_or(0, |fr| fr.parent);
        let mut params: Vec<usize> = Vec::new();
        if fi > 0 {
            let up: Vec<usize> = fs
                .list
                .get(parent)
                .map(|fr| fr.slot_of.keys().copied().collect())
                .unwrap_or_default();
            for v in up {
                // With `unw`, a value that a node of the handled body ends
                // with no move (`unwound_at` on the normal path) moves into
                // it too.
                let inside = |n: NodeId| fs.at(n.index()).is_some_and(|g| fs.inside(g, fi));
                let moved = f.moved_at.iter().any(|&(x, n)| {
                    x.index() == v && inside(n) && !at(&ix.rest, n.index()).contains(&v)
                });
                let unwound = unw
                    && f.unwound_at
                        .iter()
                        .any(|&(x, n)| x.index() == v && inside(n) && !flag(&cfg.abort, n.index()));
                *used |= unwound && !moved;
                if moved || unwound {
                    params.push(v);
                }
            }
        }
        let mut slot_of: BTreeMap<usize, usize> = BTreeMap::new();
        for &v in params
            .iter()
            .chain(own.get(fi).map_or(&[][..], Vec::as_slice))
        {
            let next = slot_of.len();
            slot_of.entry(v).or_insert(next);
        }
        if let Some(fr) = fs.list.get_mut(fi) {
            fr.params = params;
            fr.slot_of = slot_of;
        }
    }
    // The continuation of a clause body: the continuation variable that
    // the entry binds. It is a value of the root frame.
    let entry = *nodes.first().ok_or("a body with no nodes")?;
    let conts: Vec<usize> = at(&ix.rebound, entry)
        .iter()
        .copied()
        .filter(|&v| {
            f.vars
                .get(v)
                .is_some_and(|i| i.kind == VarKind::Continuation)
        })
        .collect();
    let kvar = match (body.clause, conts.as_slice()) {
        (false, []) => None,
        (true, [k]) => Some(*k),
        (true, []) => return Err("a clause with no continuation"),
        _ => return Err("a continuation outside a clause, or two"),
    };
    let once = kvar.is_some_and(|k| f.vars.get(k).is_some_and(|i| i.flags.once));
    let kmode = kvar.map(|_| {
        if body.fail {
            OpMode::Fail
        } else if once {
            OpMode::Once
        } else {
            OpMode::Multi
        }
    });
    // The capabilities that each node passes up, and the checks of the
    // fragment.
    let near_of = near_caps(p, f, cfg, &fs);
    let mut ups: BTreeMap<usize, BTreeSet<Tok>> = BTreeMap::new();
    let mut spared_here = false;
    let mut bound = Bound::default();
    let mut cancels: BTreeSet<usize> = BTreeSet::new();
    for &n in nodes {
        let fi = fs.at(n).ok_or("a node out of the body")?;
        let slot_of = &fs.list.get(fi).ok_or("a frame out of range")?.slot_of;
        // A value that moves into a block that starts a task: the stub
        // consumes it, as at a node that starts no task. If the check fails
        // on the mirror, the body is out with the reason of before.
        let cancel = match task_moves(f, ix, n) {
            Err(why) if why == INTO_BLOCK => {
                relaxed.get_or_insert(INTO_BLOCK);
                false
            }
            other => other?,
        };
        if cancel {
            cancels.insert(n);
        }
        for &v in at(&ix.uses, n) {
            let cont = f
                .vars
                .get(v)
                .is_some_and(|i| i.kind == VarKind::Continuation);
            // A use of the continuation of the clause: a resume, or the
            // make of a closure that takes it (`Capture`, plan stage F16).
            let own = Some(v) == kvar && (flag(&ix.resumes, n) || flag(&cfg.kont_makes, n));
            if cont && !own {
                return Err("a continuation that is not resumed by its clause");
            }
            if cont && fi != 0 {
                return Err("a resume in a handled body");
            }
        }
        // A linear value that ends at a node of the body with no move
        // (`unwound_at`): the runs of the clauses at the node move it and
        // give the variable an empty value (`factgen::handlers`, `Settle`)
        // before each abort there. The call at the abort point of the node
        // takes the live value, and its callee consumes it before it
        // aborts. If the check fails on the mirror, the body is out with
        // the reason of before. On an abort path, the body stays out.
        if at(&ix.unwound, n).iter().any(|v| slot_of.contains_key(v)) {
            if flag(&cfg.abort, n) {
                return Err(UNWOUND);
            }
            relaxed.get_or_insert(UNWOUND);
        }
        // A node that suspends only to handlers whose clauses only resume,
        // with frames around the node: their capabilities, and no `A` or
        // `M` (the facts spare the values outside these frames).
        let near_toks: Vec<Tok> = {
            let caps: Vec<Option<Tok>> = f
                .performs_at
                .iter()
                .filter(|&&(m, _)| m.index() == n)
                .map(|&(_, c)| {
                    near_of
                        .get(&c.index())
                        .copied()
                        .filter(|&(g, _)| fs.inside(fi, g))
                        .map(|(_, t)| t)
                })
                .collect();
            if caps.iter().all(Option::is_some) {
                caps.into_iter().flatten().collect()
            } else {
                Vec::new()
            }
        };
        // A near perform: the node suspends only to the handler of its own
        // frame, whose clauses resume first. The mirror performs there
        // directly (`build_frame`), and no abort comes at the node: the
        // clause resumes at once, before it can abort (the near rule of
        // the effects model, `Sig::near`).
        let own = fs.list.get(fi).and_then(|fr| fr.site);
        let direct = near
            && !flag(&ix.multi, n)
            && !near_toks.is_empty()
            && near_toks
                .iter()
                .all(|t| own.is_some_and(|s| *t == Tok::Near(s, false)));
        // A copy to a local handler with a `multi` operation
        // ([`local_multi`]).
        let lm = (flag(&ix.multi, n) && mixed)
            .then(|| local_multi(f, cfg, &fs, n, fi))
            .flatten();
        // A perform whose clause aborts only through a `resume`
        // ([`resume_aborts_only`]): each abort at the node comes from a later
        // run of the rest of the handled body. The mirror checks that run
        // statically: it is the code after the node, with its own abort
        // points, and the clause of the local handler can end the `handle`
        // there. The capability of the local handler ([`Tok::Local`]) is
        // the abort point at the node: no `A`, also for an abort path that
        // goes past the `handle`.
        let resumed = lm
            .as_deref()
            .is_some_and(|ss| resume_aborts_only(p, ix, cfg, n, ss));
        // The destinations of the aborts at the node (`may_abort`): a
        // local handler of a site around the node, or `A`.
        let mut toks: BTreeSet<Tok> = BTreeSet::new();
        let mut aborts = false;
        for &q in at(&cfg.all, n) {
            if direct || !flag(&ix.may_abort, n) || !flag(&cfg.abort, q) {
                continue;
            }
            aborts = true;
            if resumed {
                continue;
            }
            let d = cfg.keys.get(q).copied().flatten().map(|k| k.dest);
            let mut g = fi;
            let mut local = None;
            while g != 0 {
                let Some(fr) = fs.list.get(g) else { break };
                if let Some(s) = fr.site {
                    if cfg.sites.get(s).map(|x| x.dest) == d {
                        local = Some(s);
                        break;
                    }
                }
                g = fr.parent;
            }
            toks.insert(local.map_or(Tok::Once, |s| Tok::Local(s, smulti(s))));
        }
        // The `Post` node of a handler whose clauses only resume: the code
        // of a clause after its resume. It suspends only to that handler.
        // The same for a handler with a `multi` operation ([`Site::multi`]):
        // the `Post` node runs the rest of the handled body again, and the
        // `handle` of the site passes up each capability of the site that
        // the handled body uses. The validation (`eff_refines`) asks for an
        // abort point at the node for each live value that the facts do
        // not spare there.
        let near_post = isl.iter().any(|&s| {
            cfg.sites
                .get(s)
                .is_some_and(|x| (x.near.is_some() || mixed && x.multi) && x.post == Some(n))
        });
        // The `Post` node of a handler with a `multi` operation, where the
        // facts spare no value of the frame: an abort of a later run of the
        // rest of the handled body can go past the `handle` (a clause of the
        // handler, or the handled body, aborts past it). The node is then an
        // abort point of `A`, as the facts give it (`may_abort`).
        let post_out = flag(&ix.may_abort, n)
            && isl.iter().any(|&s| {
                cfg.sites
                    .get(s)
                    .is_some_and(|x| mixed && x.multi && x.near.is_none() && x.post == Some(n))
            })
            && slot_of.keys().any(|v| !at(&ix.spared, n).contains(v));
        let near_post = near_post && !post_out;
        // The aborts of a later run at such a `Post` node: the aborts of the
        // nodes of the handled body and of the clauses of the site
        // ([`post_dests`]). If each one goes to a site around the node, the
        // node is an abort point of these sites, not of `A`.
        let post_toks = if post_out {
            isl.iter()
                .copied()
                .find(|&s| cfg.sites.get(s).is_some_and(|x| x.post == Some(n)))
                .and_then(|s| post_dests(p, ix, cfg, &fs, (s, fi), &smulti))
        } else {
            None
        };
        let post_dest = post_toks.is_some();
        if let Some(ts) = post_toks {
            toks.extend(ts);
        }
        let only_near = !near_toks.is_empty()
            && near_toks.iter().any(|t| matches!(t, Tok::Near(_, true))) == flag(&ix.multi, n);
        if only_near {
            toks.extend(near_toks);
        }
        if (flag(&ix.may_abort, n) && !aborts && !only_near && !near_post && !resumed && !post_dest)
            || cancel
        {
            toks.insert(Tok::Once);
        }
        if flag(&ix.multi, n) && !only_near {
            // A copy to a local handler with a `multi` operation: its
            // capability, and no `M` (the facts spare the values outside
            // its handled body).
            match lm.clone().filter(|_| !only_near) {
                Some(ss) => toks.extend(ss.into_iter().map(|s| Tok::Local(s, true))),
                None => {
                    toks.insert(Tok::Multi);
                }
            }
        }
        // A value that a local handler spares: the checker does not count
        // it at the node, so the mirror must not either.
        let outer = toks.contains(&Tok::Once) || toks.contains(&Tok::Multi);
        let suspends = !toks.is_empty() || flag(&ix.resumes, n);
        for &v in at(&ix.spared, n) {
            // A value with no binding on a path to the node has no value
            // there: an abort at the node cannot reach it, in the facts and
            // in the mirror (its slot is empty).
            if !bound.reaches(f, ix, v, n) {
                continue;
            }
            let here = slot_of.contains_key(&v) || (fi == 0 && Some(v) == kvar);
            let above = home.get(&v).is_some_and(|&h| h != fi) || (fi != 0 && Some(v) == kvar);
            // With frames for these handlers, the model checks the values
            // of the frame of the node at a suspension to such a handler.
            let near_only = near && toks.iter().all(|t| matches!(t, Tok::Near(..)));
            let counted = suspends && here && !near_only;
            // An abort past the function (`A`), with no copy to `M`, of a
            // value that the facts spare only from the copies of the node
            // (`factgen::handlers`, `copies_more`): the value is not linear
            // or has `on abort`, so the model accepts it at the abort as
            // the checker does. If the check fails on the mirror, the body
            // is out with the reason of before.
            let abort_only = outer && above && !toks.contains(&Tok::Multi) && {
                let fl = f.vars.get(v).map(|i| i.flags);
                fl.is_some_and(|x| !x.linear || x.has_on_abort)
            };
            if outer && above && !abort_only || counted && !loose {
                return Err(SPARED);
            }
            spared_here |= abort_only;
            // With `loose`, a value of the frame of the node: the mirror
            // counts it at the suspension where the checker does not. If the
            // check fails on the mirror, the body is out with this reason.
            spared_here |= counted;
        }
        ups.insert(n, toks);
    }
    // The capabilities of each frame: the root has `A` and `M` as its
    // nodes need them; a handled body has the capabilities of its site
    // that a node inside it passes up, then its own handler.
    let root_env: Vec<Tok> = [Tok::Once, Tok::Multi]
        .into_iter()
        .filter(|t| ups.values().any(|u| u.contains(t)))
        .collect();
    if let Some(fr) = fs.list.get_mut(0) {
        fr.env = root_env;
    }
    for fi in 1..nf {
        let (parent, s) = match fs.list.get(fi) {
            Some(Frame {
                parent,
                site: Some(s),
                ..
            }) => (*parent, *s),
            _ => return Err("a frame out of range"),
        };
        let need: BTreeSet<Tok> = ups
            .iter()
            .filter(|(&n, _)| fs.at(n).is_some_and(|g| fs.inside(g, fi)))
            .flat_map(|(_, u)| u.iter().copied())
            .filter(|t| match t {
                Tok::Local(x, _) | Tok::Near(x, _) => fs
                    .list
                    .iter()
                    .enumerate()
                    .any(|(g, fr)| fr.site == Some(*x) && g != fi && fs.inside(fi, g)),
                Tok::Once | Tok::Multi => true,
            })
            .collect();
        let penv = fs
            .list
            .get(parent)
            .map(|fr| fr.env.clone())
            .unwrap_or_default();
        if need.iter().any(|t| !penv.contains(t)) {
            return Err("an effect of a handled body out of the row of its site");
        }
        let mut env: Vec<Tok> = penv.into_iter().filter(|t| need.contains(t)).collect();
        env.push(match cfg.sites.get(s).and_then(|x| x.near) {
            Some(m) => Tok::Near(s, m),
            None => Tok::Local(s, smulti(s)),
        });
        if let Some(fr) = fs.list.get_mut(fi) {
            fr.env = env;
        }
    }
    let lives: Vec<FrameLive> = (0..nf).map(|fi| frame_flow(ix, &fs, fi, cfg).0).collect();
    // A value of the site that the handled body takes stays in the frame of
    // the site until the move: an abort that a clause stops before the move
    // leaves it live after the `handle`. The mirror moves it at the
    // `handle`, so it unwinds it at the stop (the checker also needs `on
    // abort` for it there). The frame around the handled body of the site
    // then acquires the value after the call of that handled body
    // (`Frame::lifts`), as it does for a value that a clause binds. That
    // frame must have a slot for the value: the frame of the value, or a
    // handled body between them that takes it. The check of the mirror
    // decides; if it fails, the body is out with this reason.
    let kept = kept_by_stop(ix, &fs, &ups, &lives, cfg);
    for &(_, z, v) in &kept {
        let (p, main) = lift_at(&fs, cfg, z).ok_or(KEPT)?;
        let row = fs
            .list
            .get_mut(p)
            .filter(|fr| fr.slot_of.contains_key(&v))
            .ok_or(KEPT)?
            .lifts
            .entry(main)
            .or_default();
        if !row.contains(&v) {
            row.push(v);
        }
    }
    prune_lifts(ix, &mut fs, &kept, &lives, cfg);
    let (lives, extras): (Vec<_>, Vec<_>) = (0..nf).map(|fi| frame_flow(ix, &fs, fi, cfg)).unzip();
    let kept = kept_by_stop(ix, &fs, &ups, &lives, cfg);
    let (stop_toks, kept_vars) = stop_caps(f, &fs, &kept);
    for &(_, z, v) in &kept {
        let (p, main) = lift_at(&fs, cfg, z).ok_or(KEPT)?;
        let lifted = fs
            .list
            .get(p)
            .and_then(|fr| fr.lifts.get(&main))
            .is_some_and(|l| l.contains(&v));
        if !lifted {
            return Err(KEPT);
        }
        relaxed = Some(KEPT);
    }
    // The blocks: the body, then a `handle` block and a body block for
    // each handled body.
    let toks = tokens(f, ix, &fs, body, kvar);
    let none = Tokens::default();
    let mut b = Builder::new();
    let body_block = b.reserve();
    let mut hblocks: Vec<(usize, usize)> = vec![(body_block, body_block); nf];
    for x in hblocks.iter_mut().skip(1) {
        *x = (b.reserve(), b.reserve());
    }
    let mut first = vec![0usize; nodes.len()];
    let mut chains = vec![Chain::default(); nodes.len()];
    let mut rups: Vec<usize> = Vec::new();
    for fi in 0..nf {
        let fr = fs.list.get(fi).ok_or("a frame out of range")?;
        let built = build_frame(
            f,
            ix,
            &fs,
            fi,
            &ups,
            &cancels,
            kvar,
            once,
            cfg,
            (&lives, &extras),
            &hblocks,
            if fi == 0 { &toks } else { &none },
            &mut b,
        )?;
        let extra = extras.get(fi).map_or(&[][..], Vec::as_slice);
        for (j, &n) in fr.nodes.iter().enumerate() {
            if let (Some(&i), Some(&m)) = (in_body.get(&n), built.first.get(j)) {
                if let Some(x) = first.get_mut(i) {
                    *x = m;
                }
                let end = built.ends.get(j).copied().unwrap_or(m);
                if let Some(c) = chains.get_mut(i) {
                    *c = Chain {
                        frame: fi,
                        len: end.saturating_sub(m),
                        pre: extra.get(j).cloned().unwrap_or_default(),
                    };
                }
            }
        }
        let effs = fr.effs();
        let lins: Vec<bool> = {
            let oa = fr.on_abort(f);
            (0..fr.params.len())
                .map(|s| oa.get(s).copied().unwrap_or(false))
                .collect()
        };
        let (wb, bb) = hblocks.get(fi).copied().ok_or("a frame out of range")?;
        if fi == 0 {
            rups = built.resume_ups.iter().copied().collect();
            b.set(
                bb,
                EffBlock {
                    sig: EffSig {
                        caps: effs,
                        rets: Vec::new(),
                        kmode,
                        lins: Vec::new(),
                        rups: None,
                        kept: Vec::new(),
                        stops: Vec::new(),
                        near: false,
                    },
                    nslots: fr.slot_of.len() + toks.slot.len(),
                    nodes: built.nodes,
                },
            );
            continue;
        }
        // Linear parameter `j` is in slot `j`.
        let kept_slots: Vec<bool> = fr
            .params
            .iter()
            .map(|&v| kept_vars.contains(&(fi, v)))
            .collect();
        let st = stop_toks.get(fi);
        let stops: Vec<bool> = fr
            .env
            .iter()
            .map(|t| st.is_some_and(|x| x.contains(t)))
            .collect();
        let own_stop = stops.last().copied().unwrap_or(false);
        let site_stops: Vec<bool> = stops
            .get(..stops.len().saturating_sub(1))
            .unwrap_or(&[])
            .to_vec();
        let has_kept = kept_slots.contains(&true);
        let has_stops = stops.contains(&true);
        b.set(
            bb,
            EffBlock {
                sig: EffSig {
                    caps: effs.clone(),
                    rets: Vec::new(),
                    kmode: None,
                    lins: lins.clone(),
                    rups: None,
                    kept: if has_kept { kept_slots } else { Vec::new() },
                    stops: if has_stops { stops } else { Vec::new() },
                    // The clause stub of the handler resumes first, so a
                    // perform through the own capability does not abort.
                    near: !own_stop && fr.site.is_some_and(|s| near_frame(cfg, s)),
                },
                nslots: fr.slot_of.len(),
                nodes: built.nodes,
            },
        );
        // The `handle` block: it takes the moved values and handles the
        // operation of the handler (its clause resumes, or a cancel stops
        // it) around the body block.
        let site_effs: Vec<usize> = effs
            .get(..effs.len().saturating_sub(1))
            .unwrap_or(&[])
            .to_vec();
        // A handler of `multi` operations whose clauses only resume: the
        // `handle` of the mirror handles the `multi` effect.
        let multi_site = fr
            .site
            .and_then(|x| cfg.sites.get(x))
            .is_some_and(|x| x.near == Some(true));
        // The handler of a stop capability needs inert clauses: the clause
        // stub returns, so it stops each abort to the handler.
        let (mut heff, mut clauses) = if multi_site {
            (EFF_MULTI, vec![b.clause_stub(&site_effs, true)])
        } else if own_stop {
            (EFF_ONCE, vec![b.clause_stub(&site_effs, false)])
        } else {
            (EFF_ONCE, vec![b.resume_stub(&site_effs)])
        };
        // A handler with a `multi` operation (`EFF_MIXED`): the clause stub
        // of the `multi` operation returns, so it drops the copy. The code
        // after the operation is in the static check of the body block.
        if fr.site.is_some_and(smulti) {
            heff = EFF_MIXED;
            clauses.push(b.clause_stub(&site_effs, true));
        }
        let ann = |live: bool| EffAnn {
            env: site_effs.clone(),
            lin: lins.iter().map(|&oa| live.then_some(oa)).collect(),
            k: false,
        };
        b.set(
            wb,
            EffBlock {
                sig: EffSig {
                    caps: site_effs.clone(),
                    rets: Vec::new(),
                    kmode: None,
                    lins: lins.clone(),
                    rups: None,
                    kept: Vec::new(),
                    stops: if site_stops.contains(&true) {
                        site_stops
                    } else {
                        Vec::new()
                    },
                    near: false,
                },
                nslots: lins.len(),
                nodes: vec![
                    EffNode {
                        instr: EffInstr::Handle {
                            eff: heff,
                            clauses,
                            body: bb,
                            moves: (0..lins.len()).collect(),
                        },
                        succ: vec![1],
                        ann: ann(true),
                    },
                    EffNode {
                        instr: EffInstr::Return,
                        succ: Vec::new(),
                        ann: ann(false),
                    },
                ],
            },
        );
    }
    let env = fs.list.first().map(Frame::effs).unwrap_or_default();
    let main = b.harness(&env, body_block, kmode);
    let handled = hblocks.iter().skip(1).map(|&(_, bb)| bb).collect();
    let frames = fs
        .list
        .iter()
        .zip(&hblocks)
        .enumerate()
        .map(|(fi, (fr, &(_, bb)))| {
            let mut slots = fr.slot_of.clone();
            if fi == 0 {
                slots.extend(toks.slot.iter().map(|(&v, &s)| (v, s)));
            }
            (bb, slots)
        })
        .collect();
    let mut prog = b.finish(main);
    // A `resume` that passes up only what the facts give there (`rups`,
    // `docs/plan/core-ir.md`, "A `resume` that passes up only what the
    // handled body can do"): only for a clause body whose mirror fails the
    // check with each capability, and only if the check then passes. The
    // harness runs the clause with a body that performs once and returns.
    if kmode.is_some() && weft_verified::eff_embed::eff_check(&prog).is_err() {
        let whole = prog.blocks.get(body_block).and_then(|x| x.sig.rups.clone());
        if let Some(x) = prog.blocks.get_mut(body_block) {
            x.sig.rups = Some(rups);
        }
        if weft_verified::eff_embed::eff_check(&prog).is_err() {
            if let Some(x) = prog.blocks.get_mut(body_block) {
                x.sig.rups = whole;
            }
        }
    }
    // The bindings of the copies need the `M` capability: if the check
    // fails on the mirror, the body is out with the reason of before. The
    // check runs only for such a body.
    // The frames of the handlers whose clauses only resume: if the check
    // fails on the mirror, the body is out with the reason of before.
    if (near || spared_here) && weft_verified::eff_embed::eff_check(&prog).is_err() {
        return Err(SPARED);
    }
    if let Some(why) = relaxed {
        if weft_verified::eff_embed::eff_check(&prog).is_err() {
            return Err(why);
        }
    }
    Ok(EffMirror {
        prog,
        block: body_block,
        first,
        handled,
        chains,
        frames,
        tokens: toks.slot.values().copied().collect(),
    })
}

/// The reason of a body where a linear value of a frame of the body has a
/// fact in another body.
const SHARED: Out = "a linear value that another body shares";

/// The reason of a body where a linear value of a handled body is a value
/// of a frame around it too.
const HANDLED: Out = "a linear value of a handled body and its site";

/// The reason of a body where a linear value of a frame ends at a node of
/// the body with no move (`unwound_at`).
const UNWOUND: Out = "an abort path that ends a linear value";

/// The reason of a body where a linear value with no `on abort` moves into
/// a block or a closure that starts a task ([`task_moves`]).
const INTO_BLOCK: Out = "a linear value with no on abort that moves where a task starts";

/// The reason of a body where a local handler spares a value that the
/// suspension of a node of the mirror reaches.
const SPARED: Out = "a value that a local handler spares";

/// The reason of a body where a value that a `handle` moves into its
/// handled body is live at a node where a clause of a [`Site`] around it
/// can stop an abort, before the move, and the site does not get the value
/// back after the `handle`.
const KEPT: Out = "a value of the site that a stopped abort keeps";

/// The values that a `handle` moves into its handled body (`params`) and
/// that are live at a node inside the handled body where the clause of a
/// [`Site`] around it can stop an abort, before the move: each as the frame
/// that has the value as a parameter, the frame of the handled body of the
/// site (the stop gives the value to the frame around it) and the
/// variable. For each such node, the search looks at each frame from the
/// frame of the node up to the frame of the site: before the node (or
/// before the `handle` that leads to it), the values that the frame took
/// from its site and that the node does not end.
fn kept_by_stop(
    ix: &Index,
    fs: &Frames,
    ups: &BTreeMap<usize, BTreeSet<Tok>>,
    lives: &[FrameLive],
    cfg: &Cfg,
) -> BTreeSet<(usize, usize, usize)> {
    let pos = |fi: usize, n: usize| {
        fs.list
            .get(fi)
            .and_then(|fr| fr.nodes.iter().position(|&m| m == n))
    };
    let mut out = BTreeSet::new();
    for (&n, toks) in ups {
        for t in toks {
            let Tok::Local(s, _) = *t else { continue };
            let Some(mut y) = fs.at(n) else { continue };
            let mut m = n;
            // The frame that the loop comes from: its `handle` moves its
            // `params` at `m`.
            let mut from: Option<usize> = None;
            // The values that the frames take, until the frame of the site.
            let mut found: Vec<(usize, usize)> = Vec::new();
            while let Some(fr) = fs.list.get(y) {
                let taken = from
                    .and_then(|c| fs.list.get(c))
                    .map_or(&[][..], |ch| ch.params.as_slice());
                if let Some(i) = pos(y, m) {
                    let row = lives.get(y).and_then(|l| l.get(i));
                    for (j, v) in fr.params.iter().enumerate() {
                        let live = row.and_then(|r| r.get(j)).copied().unwrap_or(false);
                        // A value that the node moves, or ends with no move
                        // (`unwound_at`), is not kept.
                        let ends = m == n
                            && (at(&ix.moved, n).contains(v) && !at(&ix.rest, n).contains(v)
                                || at(&ix.unwound, n).contains(v));
                        if live && !ends && !taken.contains(v) {
                            found.push((y, *v));
                        }
                    }
                }
                if fr.site == Some(s) || y == 0 {
                    // A stop to a site out of the frames of the body: the
                    // frame 0 stands for it, and the value is out.
                    let z = if fr.site == Some(s) { y } else { 0 };
                    out.extend(found.iter().map(|&(x, v)| (x, z, v)));
                    break;
                }
                m = fr.site.and_then(|x| cfg.sites.get(x)).map_or(m, |x| x.main);
                from = Some(y);
                y = fr.parent;
            }
        }
    }
    out
}

/// The stop capabilities of each frame and the kept values (track P,
/// "kept slots"), from the values that a stop keeps ([`kept_by_stop`]).
///
/// A value `v` of frame `x` that a stop to the handler of the site of frame
/// `z` keeps is in a kept slot of `x` (`EffSig::kept`). The capability of
/// that handler ([`Tok::Local`]) is a stop capability of each frame from
/// `x` up to `z` (`EffSig::stops`): the model asks that a stop capability
/// of a handled body is one of its site, or its own. At a node that
/// suspends only through stop capabilities, a value in a kept slot needs
/// no `on abort`: the stop gives it back to the site of `z`, and that site
/// acquires it after the `handle` (`Frame::lifts`). The handler of `z` then
/// has an inert clause stub: the mirror stops each abort there and does not
/// resume. Only a value with no `on abort` gets a kept slot: a value with
/// `on abort` needs none, and its mirror keeps the clause stub that resumes.
fn stop_caps(
    f: &FnFacts,
    fs: &Frames,
    kept: &BTreeSet<(usize, usize, usize)>,
) -> (Vec<BTreeSet<Tok>>, BTreeSet<(usize, usize)>) {
    let mut toks: Vec<BTreeSet<Tok>> = vec![BTreeSet::new(); fs.list.len()];
    let mut vars = BTreeSet::new();
    for &(x, z, v) in kept {
        if f.vars.get(v).is_none_or(|i| i.flags.has_on_abort) {
            continue;
        }
        let own = fs
            .list
            .get(z)
            .filter(|_| z != 0)
            .and_then(|fr| fr.env.last());
        let Some(&t @ Tok::Local(..)) = own else {
            continue;
        };
        let mut path = Vec::new();
        let mut y = x;
        while y != z && y != 0 {
            path.push(y);
            y = fs.list.get(y).map_or(0, |fr| fr.parent);
        }
        if y != z {
            continue;
        }
        path.push(z);
        for y in path {
            if let Some(set) = toks.get_mut(y) {
                set.insert(t);
            }
        }
        vars.insert((x, v));
    }
    (toks, vars)
}

/// Removes from `Frame::lifts` each value that the handled body has as a
/// parameter (the `handle` moves it) when the site does not get it back:
/// no stop to the site of the handled body keeps the value (`kept`), and it
/// is not live at the end of the handled body.
fn prune_lifts(
    ix: &Index,
    fs: &mut Frames,
    kept: &BTreeSet<(usize, usize, usize)>,
    lives: &[FrameLive],
    cfg: &Cfg,
) {
    let mut gone: Vec<(usize, usize, usize)> = Vec::new();
    for (h, fr) in fs.list.iter().enumerate() {
        for (&main, vs) in &fr.lifts {
            // The handled body whose `handle` is at `main`.
            let Some(g) = (1..fs.list.len()).find(|&g| {
                fs.list.get(g).is_some_and(|x| {
                    x.parent == h
                        && x.site.and_then(|s| cfg.sites.get(s)).map(|s| s.main) == Some(main)
                })
            }) else {
                continue;
            };
            let Some(body) = fs.list.get(g) else { continue };
            for &v in vs {
                let Some(&slot) = body.slot_of.get(&v).filter(|_| body.params.contains(&v)) else {
                    continue;
                };
                let by_stop = kept.iter().any(|&(_, z, x)| x == v && z == g);
                let at_end = body.nodes.iter().enumerate().any(|(i, &n)| {
                    let exit = body.succ.get(i).is_none_or(Vec::is_empty)
                        && body.returns.get(i).copied().unwrap_or(false);
                    let live = lives
                        .get(g)
                        .and_then(|l| l.get(i))
                        .and_then(|r| r.get(slot))
                        .copied()
                        .unwrap_or(false);
                    exit && live_after(ix, n, v, live)
                });
                if !by_stop && !at_end {
                    gone.push((h, main, v));
                }
            }
        }
    }
    for &(h, main, v) in &gone {
        if let Some(l) = fs.list.get_mut(h).and_then(|fr| fr.lifts.get_mut(&main)) {
            l.retain(|&x| x != v);
        }
    }
}

/// The frame around the handled body of frame `z` and the node of its
/// `handle`: where the site acquires a value that it gets back.
fn lift_at(fs: &Frames, cfg: &Cfg, z: usize) -> Option<(usize, usize)> {
    let fr = fs.list.get(z).filter(|_| z != 0)?;
    Some((fr.parent, cfg.sites.get(fr.site?)?.main))
}

/// Variable `v` is live after node `p`: `p` makes it live, or it is live
/// before `p` (`live`) and `p` does not end it.
fn live_after(ix: &Index, p: usize, v: usize, live: bool) -> bool {
    let made = (at(&ix.rebound, p).contains(&v) && !at(&ix.empty, p).contains(&v))
        || at(&ix.overwrites, p).contains(&v);
    let ends = at(&ix.moved, p).contains(&v) && !at(&ix.rest, p).contains(&v);
    made || (live && !ends && !at(&ix.unwound, p).contains(&v))
}

/// The live slots before each node of frame `fi` of `fs`
/// ([`live_frame`]), and the variables that each node binds also on an
/// abort path that comes back to it (the `Landing` of a [`Site`]).
fn frame_flow(ix: &Index, fs: &Frames, fi: usize, cfg: &Cfg) -> (FrameLive, FrameExtra) {
    let Some(fr) = fs.list.get(fi) else {
        return (Vec::new(), Vec::new());
    };
    let children: BTreeMap<usize, usize> = (1..fs.list.len())
        .filter_map(|c| {
            let ch = fs.list.get(c)?;
            if ch.parent != fi {
                return None;
            }
            Some((cfg.sites.get(ch.site?)?.main, c))
        })
        .collect();
    // The values that each node moves into a handled body, and the values
    // that the clause value of an abort binds at a `Landing`.
    let mut gone: Vec<Vec<usize>> = vec![Vec::new(); fr.nodes.len()];
    let mut extra: Vec<Vec<usize>> = vec![Vec::new(); fr.nodes.len()];
    for (i, &n) in fr.nodes.iter().enumerate() {
        if let Some(ch) = children.get(&n).and_then(|&c| fs.list.get(c)) {
            if let Some(g) = gone.get_mut(i) {
                *g = ch
                    .params
                    .iter()
                    .filter_map(|v| fr.slot_of.get(v).copied())
                    .collect();
            }
        }
        for c in 1..fs.list.len() {
            let Some(s) = fs
                .list
                .get(c)
                .and_then(|ch| ch.site)
                .and_then(|s| cfg.sites.get(s))
            else {
                continue;
            };
            if s.landing == n && fs.list.get(c).is_some_and(|ch| ch.parent == fi) {
                if let Some(x) = extra.get_mut(i) {
                    x.extend(s.abort_makes.iter().copied());
                }
            }
        }
    }
    // The values that the frame gets at the `handle` of a handled body.
    // The frame gets such a value after the call of the handled body, so
    // the value is live after the node also if the `handle` moves it.
    let mut made = extra.clone();
    for (i, &n) in fr.nodes.iter().enumerate() {
        if let (Some(x), Some(l)) = (made.get_mut(i), fr.lifts.get(&n)) {
            x.extend(l.iter().copied());
            if let Some(g) = gone.get_mut(i) {
                g.retain(|s| !l.iter().any(|v| fr.slot_of.get(v) == Some(s)));
            }
        }
    }
    (live_frame(ix, fr, fi != 0, &gone, &made), extra)
}

/// The mirror nodes of a frame, and the first mirror node of each of its
/// fact nodes.
struct Built {
    /// The nodes.
    nodes: Vec<EffNode>,
    /// The first mirror node of each fact node of the frame.
    first: Vec<usize>,
    /// The end (one past the last mirror node) of the chain of each fact
    /// node of the frame.
    ends: Vec<usize>,
    /// The capabilities (indices into the row of the frame) that the facts
    /// pass up at each `resume` of the frame: the `rups` of a clause block.
    resume_ups: BTreeSet<usize>,
}

/// The mirror nodes of frame `fi` of `fs`. `hblocks` has the `handle`
/// block and the body block of each frame.
#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn build_frame(
    f: &FnFacts,
    ix: &Index,
    fs: &Frames,
    fi: usize,
    ups: &BTreeMap<usize, BTreeSet<Tok>>,
    cancels: &BTreeSet<usize>,
    kvar: Option<usize>,
    once: bool,
    cfg: &Cfg,
    (lives, extras): (&[FrameLive], &[FrameExtra]),
    hblocks: &[(usize, usize)],
    toks: &Tokens,
    b: &mut Builder,
) -> Result<Built, Out> {
    let fr = fs.list.get(fi).ok_or("a frame out of range")?;
    // The linear values of the frame that only a clause body binds: their
    // scope ends in no frame of the body, and the body is not their home.
    let back: BTreeSet<usize> = fr
        .slot_of
        .keys()
        .copied()
        .filter(|&v| {
            f.vars.get(v).is_some_and(|x| x.flags.linear)
                && !f
                    .scope_end
                    .iter()
                    .any(|&(x, n)| x.index() == v && fs.of.contains_key(&n.index()))
        })
        .collect();
    let kvar = if fi == 0 { kvar } else { None };
    let nslots = fr.slot_of.len() + toks.slot.len();
    // A token has `on abort`: the unwinder drops the value.
    let mut on_abort = fr.on_abort(f);
    on_abort.resize(nslots, true);
    let effs = fr.effs();
    let cap_of = |t: Tok| fr.env.iter().position(|&x| x == t);
    // The own capability of a frame of a handler whose clauses resume
    // first (`once` operations): its index and its token.
    let own_near: Option<(usize, Tok)> = fr.site.filter(|&s| near_frame(cfg, s)).and_then(|s| {
        let t = Tok::Near(s, false);
        cap_of(t).filter(|&c| c + 1 == fr.env.len()).map(|c| (c, t))
    });
    // The handled bodies whose `handle` is at a node of the frame.
    let children: BTreeMap<usize, usize> = (1..fs.list.len())
        .filter_map(|c| {
            let ch = fs.list.get(c)?;
            if ch.parent != fi {
                return None;
            }
            Some((cfg.sites.get(ch.site?)?.main, c))
        })
        .collect();
    let live = lives.get(fi).ok_or("a frame out of range")?;
    let extra = extras.get(fi).ok_or("a frame out of range")?;
    let kstate = kvar.map(|k| cont_state(ix, fr, k));
    let mut mnodes: Vec<EffNode> = Vec::new();
    let mut resume_ups: BTreeSet<usize> = BTreeSet::new();
    // A handled body starts with a node that does nothing: its entry
    // state has the moved values.
    if fi != 0 {
        let instr = b.call_stub(&[], &[], &on_abort, &cap_of, false)?;
        mnodes.push(EffNode {
            instr,
            succ: vec![1],
            ann: EffAnn {
                env: effs.clone(),
                lin: (0..nslots)
                    .map(|s| {
                        (s < fr.params.len()).then(|| on_abort.get(s).copied().unwrap_or(false))
                    })
                    .collect(),
                k: false,
            },
        });
    }
    let mut first = Vec::with_capacity(fr.nodes.len());
    let mut ends = Vec::with_capacity(fr.nodes.len());
    let mut lasts: Vec<(usize, usize, EffAnn)> = Vec::new();
    let tok_at = |n: usize| -> Vec<Option<bool>> {
        let mut row = vec![None; toks.slot.len()];
        for (&v, &s) in &toks.slot {
            if let Some(x) = row.get_mut(s.saturating_sub(fr.slot_of.len())) {
                *x = toks.tok(ix, v, n).then_some(true);
            }
        }
        row
    };
    // The prelude of the root: it acquires the tokens of the values that
    // the entry gets from outside the body.
    if let Some(&n0) = fr.nodes.first() {
        let k0 = kstate
            .as_ref()
            .is_some_and(|ks| ks.first().copied().unwrap_or(false));
        let mut ann = EffAnn {
            env: effs.clone(),
            lin: vec![None; nslots],
            k: k0,
        };
        for (i, x) in tok_at(n0).into_iter().enumerate() {
            if x.is_some() {
                let s = fr.slot_of.len() + i;
                let instr = EffInstr::Acquire {
                    slot: s,
                    on_abort: true,
                };
                let next = post(&ann, &instr, once);
                let idx = mnodes.len();
                mnodes.push(EffNode {
                    instr,
                    succ: vec![idx + 1],
                    ann,
                });
                ann = next;
            }
        }
    }
    for (i, &n) in fr.nodes.iter().enumerate() {
        let mut lin_here: Vec<Option<bool>> = (0..fr.slot_of.len())
            .map(|s| {
                live.get(i)
                    .and_then(|row| row.get(s))
                    .copied()
                    .unwrap_or(false)
            })
            .zip(&on_abort)
            .map(|(l, &oa)| l.then_some(oa))
            .collect();
        lin_here.extend(tok_at(n));
        let k_here = kstate
            .as_ref()
            .is_some_and(|ks| ks.get(i).copied().unwrap_or(false));
        let ev = events(
            ix,
            n,
            (kvar, flag(&cfg.kont_makes, n)),
            &fr.slot_of,
            &lin_here,
            extra.get(i).map_or(&[][..], Vec::as_slice),
        );
        let mut ann = EffAnn {
            env: effs.clone(),
            lin: lin_here,
            k: k_here,
        };
        first.push(mnodes.len());
        let mut chain: Vec<EffInstr> = Vec::new();
        let cancel = cancels.contains(&n);
        let caps_up: Vec<Tok> = ups
            .get(&n)
            .map(|u| u.iter().copied().collect())
            .unwrap_or_default();
        if ev.resume && cancel {
            return Err("a resume that starts a task");
        }
        let pre = extra.get(i).map_or(&[][..], Vec::as_slice);
        // The capability of a copy at the node: `M`, or the capability of
        // a local handler with a `multi` operation (`local_multi`).
        let copy_tok = caps_up
            .iter()
            .copied()
            .find(|t| matches!(t, Tok::Local(_, true)))
            .filter(|_| !caps_up.contains(&Tok::Multi))
            .unwrap_or(Tok::Multi);
        // The slots that the call of the node takes with no move of the
        // facts (`unwound_at`).
        let mut taken: BTreeSet<usize> = BTreeSet::new();
        // A linear `once` value that the frame holds across a `multi` node
        // (`live_across_multi` of the checker) is live at a suspension
        // point that can copy the frame (`spec_lin_copy_ok`). The multi
        // rule of the model rejects it.
        for (&v, &s) in &fr.slot_of {
            let once = f
                .vars
                .get(v)
                .is_some_and(|x| x.flags.linear && (x.flags.once || x.flags.immovable));
            if !once
                || !flag(&ix.multi, n)
                || at(&ix.spared, n).contains(&v)
                || pre.contains(&v)
                || !at(&ix.lam, n).contains(&v)
            {
                continue;
            }
            if ann.lin.get(s).copied().flatten().is_none() {
                let oa = on_abort.get(s).copied().ok_or("a slot out of range")?;
                chain.push(EffInstr::Acquire {
                    slot: s,
                    on_abort: oa,
                });
            }
            chain.push(b.call_stub(&[copy_tok], &[], &on_abort, &cap_of, false)?);
        }
        // The tokens: the uses at the node, the copies and the new values.
        let plans: Vec<(usize, TokPlan)> = toks
            .slot
            .iter()
            .map(|(&v, &s)| (s, toks.plan(ix, v, n)))
            .collect();
        let mut tlive: BTreeMap<usize, bool> = BTreeMap::new();
        // The slots of the `once` tokens that the frame holds across the
        // node only for the copy (`spec_held`): a later use of a moved
        // value, a new value of the node, a reference or an argument.
        let mut held: BTreeSet<usize> = BTreeSet::new();
        for &(s, ref pl) in &plans {
            if pl.consume {
                chain.push(EffInstr::Consume { slot: s });
            }
            if pl.again {
                chain.push(EffInstr::Acquire {
                    slot: s,
                    on_abort: true,
                });
            }
            if pl.shared && pl.held && !pl.mid {
                chain.push(EffInstr::Acquire {
                    slot: s,
                    on_abort: true,
                });
                held.insert(s);
            }
            tlive.insert(s, pl.mid || held.contains(&s));
        }
        // A suspension point that can copy the frame: a token that the
        // copy does not share (a `many` value, or a value that the checker
        // does not count there) is consumed before it and acquired again
        // after it. A `once` value at a `multi` node stays.
        let unshared = |tlive: &BTreeMap<usize, bool>, m: bool| -> Vec<usize> {
            plans
                .iter()
                .filter(|(s, pl)| m && !pl.shared && tlive.get(s).copied().unwrap_or(false))
                .map(|&(s, _)| s)
                .collect()
        };
        let multi_cap = cap_of(Tok::Multi).is_some();
        // The make of a closure that takes the continuation: the clause
        // gives it to the value, and keeps the record (plan stage F16).
        if ev.capture {
            chain.push(EffInstr::Capture);
        }
        if ev.resume {
            if !ev.ends.is_empty() {
                chain.push(b.call_stub(&[], &ev.ends, &on_abort, &cap_of, false)?);
            }
            copy(&mut chain, EffInstr::Resume, &unshared(&tlive, multi_cap));
            if caps_up.iter().any(|&t| cap_of(t).is_none()) {
                return Err("a resume that passes up an effect out of the row");
            }
            resume_ups.extend(caps_up.iter().filter_map(|&t| cap_of(t)));
        } else if let Some(cap) = own_near.filter(|&(_, t)| {
            caps_up == [t]
                && ev.ends.is_empty()
                && !cancel
                && !fr.slot_of.keys().any(|v| at(&ix.unwound, n).contains(v))
        }) {
            // A near perform: the node suspends only to the handler of
            // the frame, whose clauses resume first. The perform needs no
            // abort rule (`Sig::near`).
            copy(
                &mut chain,
                EffInstr::Perform { cap: cap.0, op: 0 },
                &unshared(&tlive, false),
            );
        } else if !caps_up.is_empty() || !ev.ends.is_empty() {
            // A live value that the node ends with no move (`unwound_at`):
            // the runs at the node end it before each abort there, so the
            // call takes it (`abort_unhandled` does not hold for it).
            let mut moves = ev.ends.clone();
            if !caps_up.is_empty() {
                let here = chain.iter().fold(copy_ann(&ann), |a, i| post(&a, i, once));
                for (&v, &s) in &fr.slot_of {
                    if at(&ix.unwound, n).contains(&v)
                        && !pre.contains(&v)
                        && !moves.contains(&s)
                        && here.lin.get(s).copied().flatten().is_some()
                    {
                        moves.push(s);
                        taken.insert(s);
                    }
                }
            }
            let call = b.call_stub(&caps_up, &moves, &on_abort, &cap_of, cancel)?;
            copy(
                &mut chain,
                call,
                &unshared(&tlive, caps_up.iter().any(|t| t.copies())),
            );
        }
        // A use of a linear value that the node does not end: the value is
        // consumed and acquired again (a value that is not live: consumed
        // only). The model then needs a live value for the use
        // (`weft_verified::eff_refine::spec_lin_use_ok`).
        // A live value that the node ends with no move (`unwound_at`) and
        // that the call of the node does not take is consumed, and not
        // acquired again.
        for (&v, &s) in &fr.slot_of {
            let unwound = at(&ix.unwound, n).contains(&v);
            let used = at(&ix.uses, n).contains(&v);
            if !(used || unwound) || pre.contains(&v) || ev.ends.contains(&s) || taken.contains(&s)
            {
                continue;
            }
            let live = ann.lin.get(s).copied().flatten();
            let moved = ix.lin_moved.get(&v).is_some_and(|m| flag(m, n));
            if live.is_none() && (!moved || !used) {
                continue;
            }
            chain.push(EffInstr::Consume { slot: s });
            if let Some(oa) = live.filter(|_| !unwound) {
                chain.push(EffInstr::Acquire {
                    slot: s,
                    on_abort: oa,
                });
            }
        }
        for &s in &ev.makes {
            let oa = on_abort.get(s).copied().ok_or("a slot out of range")?;
            // A node of `renews_at` consumes the value that it finds before
            // it gives the new value (ADR 0026): the runs of the clauses
            // there move the value first, on each path.
            let renews = fr
                .slot_of
                .iter()
                .any(|(&v, &x)| x == s && at(&ix.renews, n).contains(&v));
            // A value that the `handle` moves into the handled body with no
            // value (the site acquires it first, so the handled body needs
            // its end): a new value of the handled body ends it first.
            if renews || (fi != 0 && s < fr.params.len()) {
                let here = chain.iter().fold(copy_ann(&ann), |a, i| post(&a, i, once));
                if here.lin.get(s).copied().flatten().is_some() {
                    chain.push(EffInstr::Consume { slot: s });
                }
            }
            chain.push(EffInstr::Acquire {
                slot: s,
                on_abort: oa,
            });
        }
        for &(s, ref pl) in &plans {
            if pl.make && !held.contains(&s) {
                chain.push(EffInstr::Acquire {
                    slot: s,
                    on_abort: true,
                });
                tlive.insert(s, true);
            }
        }
        if let Some(&c) = children.get(&n) {
            let ch = fs.list.get(c).ok_or("a frame out of range")?;
            let (wb, _) = hblocks.get(c).copied().ok_or("a frame out of range")?;
            let caps = ch
                .env
                .iter()
                .take(ch.env.len().saturating_sub(1))
                .map(|&t| cap_of(t).ok_or("an effect out of the row"))
                .collect::<Result<_, _>>()?;
            let moves = ch
                .params
                .iter()
                .map(|v| fr.slot_of.get(v).copied().ok_or("a slot out of range"))
                .collect::<Result<_, _>>()?;
            // A value that moves into the handled body and that is not live
            // here (the variable holds an empty value, such as `None`): the
            // chain acquires it first, so the handled body needs its end, as
            // the checker does on the paths where it is live.
            let here = chain.iter().fold(copy_ann(&ann), |a, i| post(&a, i, once));
            for &m in &moves {
                if here.lin.get(m).copied().flatten().is_none() {
                    let oa = on_abort.get(m).copied().ok_or("a slot out of range")?;
                    chain.push(EffInstr::Acquire {
                        slot: m,
                        on_abort: oa,
                    });
                }
            }
            // The `handle` passes up the capabilities of the site, not the
            // own capability of the handled body (the last one).
            let out = unshared(
                &tlive,
                ch.env
                    .iter()
                    .take(ch.env.len().saturating_sub(1))
                    .any(|t| t.copies()),
            );
            copy(
                &mut chain,
                EffInstr::Call {
                    block: wb,
                    caps,
                    moves,
                },
                &out,
            );
            for v in fr.lifts.get(&n).map_or(&[][..], Vec::as_slice) {
                let s = fr.slot_of.get(v).copied().ok_or("a slot out of range")?;
                let oa = on_abort.get(s).copied().ok_or("a slot out of range")?;
                chain.push(EffInstr::Acquire {
                    slot: s,
                    on_abort: oa,
                });
            }
        }
        let exit = fr.succ.get(i).is_none_or(Vec::is_empty);
        let returns = fr.returns.get(i).copied().unwrap_or(false);
        // A node with only abort successors (it always aborts) stops too.
        // In a handled body, only the end of the body returns: a node with
        // no successor (such as the rest of an operation whose clause never
        // resumes) stops.
        let stop =
            exit && !returns && (fi != 0 || flag(&cfg.stops, n) || !at(&cfg.all, n).is_empty());
        if exit && !stop {
            for (&s, &l) in &tlive {
                if l {
                    chain.push(EffInstr::Consume { slot: s });
                }
            }
            // A linear value of the body that runs this body (a clause
            // body that moves a value of the site and binds it again): the
            // value goes back to that body at the end. The facts give the
            // value to the node that runs the clause (`factgen::handlers`),
            // and the mirror of that body checks it there.
            if fi == 0 {
                let end = chain.iter().fold(copy_ann(&ann), |a, i| post(&a, i, once));
                for (&v, &s) in &fr.slot_of {
                    let live = end.lin.get(s).copied().flatten().is_some();
                    if live && back.contains(&v) {
                        chain.push(EffInstr::Consume { slot: s });
                    }
                }
            } else {
                // A value that the `handle` moved into the handled body and
                // that the site gets back after the `handle`
                // (`Frame::lifts`): the value goes back to the site at the
                // end. The site acquires it after the call.
                let main = fr.site.and_then(|x| cfg.sites.get(x)).map(|x| x.main);
                let lifted = main
                    .and_then(|m| fs.list.get(fr.parent).and_then(|p| p.lifts.get(&m)))
                    .map_or(&[][..], Vec::as_slice);
                let end = chain.iter().fold(copy_ann(&ann), |a, i| post(&a, i, once));
                for v in &fr.params {
                    let Some(&s) = fr.slot_of.get(v) else {
                        continue;
                    };
                    if lifted.contains(v) && end.lin.get(s).copied().flatten().is_some() {
                        chain.push(EffInstr::Consume { slot: s });
                    }
                }
            }
            chain.push(EffInstr::Return);
        }
        if chain.is_empty() || stop {
            chain.push(b.call_stub(&[], &[], &on_abort, &cap_of, false)?);
        }
        let len = chain.len();
        let start = mnodes.len();
        for (j, instr) in chain.into_iter().enumerate() {
            let next = post(&ann, &instr, once);
            let idx = mnodes.len();
            let succ = if j + 1 < len {
                vec![idx + 1]
            } else {
                Vec::new()
            };
            mnodes.push(EffNode { instr, succ, ann });
            ann = next;
        }
        if stop {
            // The loop: the last node of the chain goes to itself.
            let last = mnodes.len() - 1;
            if let Some(m) = mnodes.get_mut(last) {
                m.succ = vec![last];
            }
        } else if !exit {
            lasts.push((mnodes.len() - 1, i, copy_ann(&ann)));
        }
        ends.push(start + len);
    }
    for (last, i, end) in lasts {
        let mut succ: Vec<usize> = Vec::new();
        for &j in fr.succ.get(i).map_or(&[][..], Vec::as_slice) {
            let target = first.get(j).copied().ok_or("a node out of range")?;
            let want = mnodes
                .get(target)
                .map(|m| m.ann.lin.clone())
                .unwrap_or_default();
            // An edge drops the tokens that the target does not have.
            let drops = (fr.slot_of.len()..nslots).filter(|&s| {
                end.lin.get(s).copied().flatten().is_some()
                    && want.get(s).copied().flatten().is_none()
            });
            // An edge from a path where a linear value is not live (the
            // variable holds an empty value, such as `None`) to a join
            // where it can be live (`live_linear` is a may analysis): the
            // edge acquires the value, so the mirror needs its end on each
            // path from the join, as the checker does.
            let gets = (0..fr.slot_of.len()).filter_map(|s| {
                let oa = want.get(s).copied().flatten()?;
                end.lin
                    .get(s)
                    .copied()
                    .flatten()
                    .is_none()
                    .then_some(EffInstr::Acquire {
                        slot: s,
                        on_abort: oa,
                    })
            });
            let instrs: Vec<EffInstr> = drops
                .map(|s| EffInstr::Consume { slot: s })
                .chain(gets)
                .collect();
            if instrs.is_empty() {
                succ.push(target);
                continue;
            }
            succ.push(mnodes.len());
            let mut ann = copy_ann(&end);
            let k = instrs.len();
            for (d, instr) in instrs.into_iter().enumerate() {
                let next = post(&ann, &instr, once);
                let idx = mnodes.len();
                mnodes.push(EffNode {
                    instr,
                    succ: vec![if d + 1 < k { idx + 1 } else { target }],
                    ann,
                });
                ann = next;
            }
        }
        if let Some(m) = mnodes.get_mut(last) {
            m.succ = succ;
        }
    }
    Ok(Built {
        nodes: mnodes,
        first,
        ends,
        resume_ups,
    })
}

/// The tokens of the root frame of a body: the affine values and the
/// `once` values (not linear, not a continuation) that the body moves or
/// that are `once` and that the body uses. A token is a linear value of
/// the mirror with `on abort` (`proofs/effects/src/affine.rs`): a use of the
/// value consumes it, a use that keeps the value acquires it again, a move
/// or a run consumes it, and a drop consumes it. The token is live before
/// a node exactly when a later node uses the value and the value is not
/// moved there ([`Tokens::tok`]); the translation validation checks this
/// (`weft_verified::eff_refine::spec_tok_ok`).
#[derive(Debug, Default)]
struct Tokens {
    /// The slot of each variable with a token (after the linear slots).
    slot: BTreeMap<usize, usize>,
    /// The flows of each variable with a token.
    flows: BTreeMap<usize, TokFlows>,
}

/// The flows of a variable with a token, on all nodes of the component.
#[derive(Debug)]
struct TokFlows {
    /// `moved(v, _)`.
    moved: Vec<bool>,
    /// `live_out(v, _)`.
    lout: Vec<bool>,
    /// `once_var(v)`.
    once: bool,
}

/// What the chain of a node does with a token.
#[derive(Debug)]
struct TokPlan {
    /// The chain consumes the token first: a use, or a move of a live value.
    consume: bool,
    /// The chain acquires the token again after the use: the use keeps the
    /// value, and a later node uses it.
    again: bool,
    /// The token is live at the suspension point of the node.
    mid: bool,
    /// A copy of the frame at the node shares the value: a `once` value at
    /// a `multi` node that no local handler spares.
    shared: bool,
    /// The chain acquires the token for the new value of the node.
    make: bool,
    /// The frame holds the value across the node (`spec_held`): a later
    /// node uses it, or a reference or an argument of the node points into
    /// it.
    held: bool,
}

impl Tokens {
    /// The token of `v` is live before node `n`: `uses(v, n)` or
    /// `live_out(v, n)` with no new value at `n`, and not `moved(v, n)`.
    fn tok(&self, ix: &Index, v: usize, n: usize) -> bool {
        let Some(fl) = self.flows.get(&v) else {
            return false;
        };
        let uses = at(&ix.uses, n).contains(&v);
        let rb = at(&ix.rebound, n).contains(&v);
        (uses || (flag(&fl.lout, n) && !rb)) && !flag(&fl.moved, n)
    }

    /// What the chain of node `n` does with the token of `v`.
    fn plan(&self, ix: &Index, v: usize, n: usize) -> TokPlan {
        let tok = self.tok(ix, v, n);
        let (lout, once) = self
            .flows
            .get(&v)
            .map_or((false, false), |fl| (flag(&fl.lout, n), fl.once));
        let uses = at(&ix.uses, n).contains(&v);
        let moves = at(&ix.moved, n).contains(&v);
        let rb = at(&ix.rebound, n).contains(&v);
        let spared = at(&ix.spared, n).contains(&v);
        let consume = uses || (moves && tok);
        let again = consume && !moves && !rb && lout && tok;
        let mid = if consume { again } else { tok };
        TokPlan {
            consume,
            again,
            mid,
            shared: once && flag(&ix.multi, n) && !spared,
            make: rb && !moves && lout && !mid,
            held: lout || at(&ix.lam, n).contains(&v),
        }
    }
}

/// The tokens of the root frame of the body ([`Tokens`]).
///
/// A variable with a fact at a node of a handled body of the island has no
/// token. Neither has a variable whose token an edge of the root frame
/// cannot carry: an edge can drop a token (the target does not need the
/// value), but it cannot make one.
fn tokens(f: &FnFacts, ix: &Index, fs: &Frames, body: &Body, kvar: Option<usize>) -> Tokens {
    let Some(root) = fs.list.first() else {
        return Tokens::default();
    };
    let mut cand: BTreeSet<usize> = BTreeSet::new();
    let mut out: BTreeSet<usize> = BTreeSet::new();
    for (&n, &fi) in &fs.of {
        if fi != 0 {
            out.extend(at(&ix.rebound, n));
            out.extend(at(&ix.moved, n));
            out.extend(at(&ix.uses, n));
            continue;
        }
        cand.extend(at(&ix.moved, n));
        for &v in at(&ix.uses, n) {
            if f.vars
                .get(v)
                .is_some_and(|i| i.flags.once || i.flags.immovable)
            {
                cand.insert(v);
            }
        }
    }
    cand.retain(|v| {
        !out.contains(v)
            && Some(*v) != kvar
            && !body.own.contains(v)
            && f.vars
                .get(*v)
                .is_some_and(|i| !i.flags.linear && i.kind != VarKind::Continuation)
    });
    if cand.is_empty() {
        return Tokens::default();
    }
    let n = f.nodes.len();
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
    let mut pred: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(a, b) in &f.cfg_edge {
        if let (Some(x), true) = (succ.get_mut(a.index()), b.index() < n) {
            x.push(b.index());
        }
        if let (Some(x), true) = (pred.get_mut(b.index()), a.index() < n) {
            x.push(a.index());
        }
    }
    let mask = |rows: &[Vec<usize>], v: usize| -> Vec<bool> {
        (0..n).map(|p| at(rows, p).contains(&v)).collect()
    };
    let mut toks = Tokens::default();
    for &v in &cand {
        let kill = mask(&ix.rebound, v);
        // A node of `renews_at` moves `v` and then gives it a new value: `v`
        // is not moved after it (ADR 0026, `moved` of the spec).
        let renews = mask(&ix.renews, v);
        let gen: Vec<bool> = mask(&ix.moved, v)
            .into_iter()
            .zip(&renews)
            .map(|(m, &r)| m && !r)
            .collect();
        let moved = weft_verified::dataflow::propagate(&succ, &gen, &kill);
        let lout = weft_verified::dataflow::propagate(&pred, &mask(&ix.uses, v), &kill);
        let once = f
            .vars
            .get(v)
            .is_some_and(|i| i.flags.once || i.flags.immovable);
        toks.flows.insert(v, TokFlows { moved, lout, once });
    }
    // An edge of the root frame can drop a token, but not make one.
    let mut bad: BTreeSet<usize> = BTreeSet::new();
    for (i, &p) in root.nodes.iter().enumerate() {
        for &j in root.succ.get(i).map_or(&[][..], Vec::as_slice) {
            let Some(&q) = root.nodes.get(j) else {
                continue;
            };
            for &v in &cand {
                let pl = toks.plan(ix, v, p);
                if toks.tok(ix, v, q) && !(pl.mid || pl.make) {
                    bad.insert(v);
                }
            }
        }
    }
    for v in &bad {
        toks.flows.remove(v);
    }
    let base = root.slot_of.len();
    for (k, &v) in toks.flows.keys().enumerate() {
        toks.slot.insert(v, base + k);
    }
    toks
}

/// For each variable that a node asks about: the nodes of the component
/// that come after a binding of the variable (`rebound_at`, `overwrites`)
/// on a path of `cfg_edge` ([`Bound::reaches`]).
#[derive(Default)]
struct Bound {
    /// The edges of the component, made at the first question.
    succ: Option<Vec<Vec<usize>>>,
    /// The nodes after a binding, for each variable.
    after: BTreeMap<usize, Vec<bool>>,
}

impl Bound {
    /// True if a path from a binding of `v` comes to node `n`, or if the
    /// facts have no binding of `v` (a value that the body gets from
    /// outside of the component).
    fn reaches(&mut self, f: &FnFacts, ix: &Index, v: usize, n: usize) -> bool {
        let len = f.nodes.len();
        let succ = self.succ.get_or_insert_with(|| {
            let mut succ: Vec<Vec<usize>> = vec![Vec::new(); len];
            for &(a, b) in &f.cfg_edge {
                if let (Some(x), true) = (succ.get_mut(a.index()), b.index() < len) {
                    x.push(b.index());
                }
            }
            succ
        });
        let after = self.after.entry(v).or_insert_with(|| {
            let gen: Vec<bool> = (0..len)
                .map(|p| at(&ix.rebound, p).contains(&v) || at(&ix.overwrites, p).contains(&v))
                .collect();
            if !gen.contains(&true) {
                return vec![true; len];
            }
            weft_verified::dataflow::propagate(succ, &gen, &vec![false; len])
        });
        after.get(n).copied().unwrap_or(true)
    }
}

/// The values that move into a task at node `p` (`spawned_at`).
///
/// A scope can cancel a task before it runs (a sibling fails, or the owner
/// is cancelled). Then the closure of the task goes away with the values
/// that moved into it, and the unwinder finishes each one with its
/// `on abort` (ADR 0010). If the task runs, its closure body is an island
/// of its own, with a mirror of its own. So the stub call of the node
/// stands for the task, and the mirror is faithful when a cancel loses no
/// linear value:
///
/// - `Ok(false)`: `p` starts no task, or each linear value that moves at
///   `p` has `on abort` (a closure has `on abort` only when each linear
///   value that it captures by move has it). The stub consumes the values.
///   A task of `p` can capture a linear value with no `on abort` that does
///   not move at `p` (`captures`: for example the value that a captured
///   function value points into). The task does not hold that value: a
///   value that a closure captures by move moves at the make of the
///   closure, and then the closure value is a linear value with no
///   `on abort` that moves at `p`. So a cancel of the task loses no value of
///   the owner, the value stays in the frame of the owner, and the task
///   rule of W0602 does not hold at `p` (it needs a move at `p`);
/// - `Ok(true)`: a linear value with no `on abort` moves at `p`, and a task
///   of `p` captures a linear value with no `on abort`: the premise of the
///   task rule of W0602. The stub aborts while it holds the values;
/// - `Err(INTO_BLOCK)`: a linear value with no `on abort` moves at `p`,
///   but no task of `p` captures one. The value goes into a block or a
///   closure that starts the task, not into the task. A cancel of the task
///   loses no linear value, and the task rule of W0602 does not hold
///   (`flows_linear::spec_abort_task`). The caller makes the stub consume
///   the values, as at a node that starts no task, if the check passes
///   on the mirror;
fn task_moves(f: &FnFacts, ix: &Index, p: usize) -> Result<bool, Out> {
    if !flag(&ix.spawns, p) {
        return Ok(false);
    }
    let lost = at(&ix.moved, p).iter().any(|&v| {
        f.vars
            .get(v)
            .is_some_and(|i| i.flags.linear && !i.flags.has_on_abort)
    });
    match (lost, flag(&ix.drops, p)) {
        (false, _) => Ok(false),
        (true, true) => Ok(true),
        (true, false) => Err(INTO_BLOCK),
    }
}

/// What fact node `p` does. `lin` is the state before it. `extra`: the
/// variables that the node binds also on an abort path that comes back to
/// it (the `Landing` of a [`Site`]).
fn events(
    ix: &Index,
    p: usize,
    (kvar, kont_make): (Option<usize>, bool),
    slot_of: &BTreeMap<usize, usize>,
    lin: &[Option<bool>],
    extra: &[usize],
) -> Events {
    let live = |s: usize| lin.get(s).copied().flatten().is_some();
    // A live value whose scope ends at `p` is dropped there (`unconsumed`
    // of the checker), also when the node moves it: the stub does not take
    // it, so it stays live after the node.
    let mut ends: Vec<usize> = at(&ix.moved, p)
        .iter()
        .filter(|v| !at(&ix.rest, p).contains(v))
        .filter(|v| !at(&ix.scope_end, p).contains(v))
        .filter_map(|v| slot_of.get(v).copied())
        .filter(|&s| live(s))
        .collect();
    ends.sort_unstable();
    ends.dedup();
    let mut makes: Vec<usize> = at(&ix.rebound, p)
        .iter()
        .filter(|v| !at(&ix.empty, p).contains(v))
        .chain(at(&ix.overwrites, p))
        .chain(extra)
        .filter_map(|v| slot_of.get(v).copied())
        .collect();
    makes.sort_unstable();
    makes.dedup();
    let uses_k = kvar.is_some_and(|k| at(&ix.uses, p).contains(&k));
    let resume = uses_k && flag(&ix.resumes, p);
    Events {
        resume,
        capture: uses_k && !resume && kont_make,
        ends,
        makes,
    }
}

/// Pushes `instr`, a suspension point that can copy the frame, with the
/// tokens in the slots `out` consumed before it and acquired again after
/// it: the copy does not share these values.
fn copy(chain: &mut Vec<EffInstr>, instr: EffInstr, out: &[usize]) {
    chain.extend(out.iter().map(|&s| EffInstr::Consume { slot: s }));
    chain.push(instr);
    chain.extend(out.iter().map(|&s| EffInstr::Acquire {
        slot: s,
        on_abort: true,
    }));
}

/// A copy of the state `a`.
fn copy_ann(a: &EffAnn) -> EffAnn {
    EffAnn {
        env: a.env.clone(),
        lin: a.lin.clone(),
        k: a.k,
    }
}

/// The state after instruction `i` of the mirror (`v_post`), for the
/// instructions of a chain. `once`: the continuation of the body is `once`.
fn post(a: &EffAnn, i: &EffInstr, once: bool) -> EffAnn {
    let mut lin = a.lin.clone();
    let mut k = a.k;
    match i {
        EffInstr::Acquire { slot, on_abort } => {
            if let Some(x) = lin.get_mut(*slot) {
                *x = Some(*on_abort);
            }
        }
        EffInstr::Consume { slot } => {
            if let Some(x) = lin.get_mut(*slot) {
                *x = None;
            }
        }
        EffInstr::Call { moves, .. } | EffInstr::Handle { moves, .. } => {
            for &m in moves {
                if let Some(x) = lin.get_mut(m) {
                    *x = None;
                }
            }
        }
        EffInstr::Resume | EffInstr::Capture => {
            if once {
                k = false;
            }
        }
        EffInstr::Perform { .. } | EffInstr::Return => {}
    }
    EffAnn {
        env: a.env.clone(),
        lin,
        k,
    }
}

/// `live_linear` of the spec for the slots of frame `fr`: for each node of
/// the frame (in the order of its nodes), the slots that are live before
/// it. With `seed`, the moved values (`params`) are live at the entry.
/// `gone`: the slots that a node moves into a handled body. `extra`: the
/// variables that a node binds also on an abort path that comes back to it.
fn live_frame(
    ix: &Index,
    fr: &Frame,
    seed: bool,
    gone: &[Vec<usize>],
    extra: &[Vec<usize>],
) -> Vec<Vec<bool>> {
    let ns = fr.slot_of.len();
    let mut live = vec![vec![false; ns]; fr.nodes.len()];
    if seed {
        if let Some(row) = live.first_mut() {
            for (s, x) in row.iter_mut().enumerate() {
                *x = s < fr.params.len();
            }
        }
    }
    let mut work: Vec<usize> = (0..fr.nodes.len()).collect();
    while let Some(i) = work.pop() {
        let Some(&p) = fr.nodes.get(i) else { continue };
        // The slots that are live after `p`.
        let mut out = vec![false; ns];
        let ex = extra.get(i).map_or(&[][..], Vec::as_slice);
        let gn = gone.get(i).map_or(&[][..], Vec::as_slice);
        for (&v, &s) in &fr.slot_of {
            let made = (at(&ix.rebound, p).contains(&v) && !at(&ix.empty, p).contains(&v))
                || at(&ix.overwrites, p).contains(&v)
                || ex.contains(&v);
            let ends = at(&ix.moved, p).contains(&v) && !at(&ix.rest, p).contains(&v);
            let kept = live.get(i).and_then(|r| r.get(s)).copied().unwrap_or(false)
                && !ends
                && !at(&ix.unwound, p).contains(&v);
            if let Some(x) = out.get_mut(s) {
                *x = (made || kept) && !gn.contains(&s);
            }
        }
        for &j in fr.succ.get(i).map_or(&[][..], Vec::as_slice) {
            let Some(row) = live.get_mut(j) else { continue };
            let mut grew = false;
            for (x, &o) in row.iter_mut().zip(&out) {
                if o && !*x {
                    *x = true;
                    grew = true;
                }
            }
            if grew {
                work.push(j);
            }
        }
    }
    live
}

/// The flag `k` before each node of frame `fr`: the continuation `k` is
/// live (`live_in`) and not moved (`moved`).
fn cont_state(ix: &Index, fr: &Frame, k: usize) -> Vec<bool> {
    let nodes = &fr.nodes;
    let succ = |i: usize| fr.succ.get(i).map_or(&[][..], Vec::as_slice);
    let n = nodes.len();
    // `moved(k, P)`: forward from each move.
    let mut moved = vec![false; n];
    let mut work: Vec<usize> = Vec::new();
    for (i, &p) in nodes.iter().enumerate() {
        if at(&ix.moved, p).contains(&k) {
            work.push(i);
        }
    }
    let mut seen = vec![false; n];
    while let Some(i) = work.pop() {
        if std::mem::replace(&mut seen[i], true) {
            continue;
        }
        for &j in succ(i) {
            if !moved[j] {
                moved[j] = true;
            }
            if !at(&ix.rebound, nodes[j]).contains(&k) {
                work.push(j);
            }
        }
    }
    // `live_in(k, P)`: backward from each use.
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for i in 0..n {
        for &j in succ(i) {
            preds[j].push(i);
        }
    }
    let mut live = vec![false; n];
    let mut work: Vec<usize> = (0..n)
        .filter(|&i| at(&ix.uses, nodes[i]).contains(&k))
        .collect();
    for &i in &work {
        live[i] = true;
    }
    while let Some(j) = work.pop() {
        for &i in &preds[j] {
            // `live_out(k, i)` holds; `live_in(k, i)` unless `i` rebinds it.
            if !live[i] && !at(&ix.rebound, nodes[i]).contains(&k) {
                live[i] = true;
                work.push(i);
            }
        }
    }
    // A node that binds `k` (the entry) has it when a successor needs it:
    // the binding is the parameter of the clause.
    let binds: Vec<bool> = (0..n)
        .map(|i| at(&ix.rebound, nodes[i]).contains(&k) && succ(i).iter().any(|&j| live[j]))
        .collect();
    (0..n).map(|i| (live[i] || binds[i]) && !moved[i]).collect()
}

/// The key of a stub: the capabilities, the flags of the linear parameters,
/// the cancel and the capabilities that it performs.
type StubKey = (Vec<usize>, Vec<bool>, bool, Vec<usize>);

/// For each node of a frame, the live slots before the node.
type FrameLive = Vec<Vec<bool>>;

/// For each node of a frame, the variables that the node binds also on an
/// abort path that comes back to it.
type FrameExtra = Vec<Vec<usize>>;

/// Builds the blocks of a mirror program.
struct Builder {
    blocks: Vec<Option<EffBlock>>,
    /// The stub of each signature: the capabilities, the flags of the
    /// linear parameters, the cancel and the capabilities that it performs.
    stubs: BTreeMap<StubKey, usize>,
    /// The clause stub of each handle site: its capabilities and its mode.
    clause_stubs: BTreeMap<(Vec<usize>, bool), usize>,
    /// The clause stub of the handler of each [`Site`]: its capabilities.
    resume_stubs: BTreeMap<Vec<usize>, usize>,
}

impl Builder {
    const fn new() -> Self {
        Self {
            blocks: Vec::new(),
            stubs: BTreeMap::new(),
            clause_stubs: BTreeMap::new(),
            resume_stubs: BTreeMap::new(),
        }
    }

    fn reserve(&mut self) -> usize {
        self.blocks.push(None);
        self.blocks.len() - 1
    }

    fn set(&mut self, i: usize, b: EffBlock) {
        if let Some(x) = self.blocks.get_mut(i) {
            *x = Some(b);
        }
    }

    fn add(&mut self, b: EffBlock) -> usize {
        self.blocks.push(Some(b));
        self.blocks.len() - 1
    }

    /// A call of the stub that passes up the capabilities `ups` and takes
    /// the linear values in `slots`. With `cancel`, the stub aborts before
    /// it consumes them. The stub performs the operation of each local
    /// handler of `ups` ([`Tok::Local`]) after it consumes them ([`stub`]).
    fn call_stub(
        &mut self,
        ups: &[Tok],
        slots: &[usize],
        on_abort: &[bool],
        cap_of: &dyn Fn(Tok) -> Option<usize>,
        cancel: bool,
    ) -> Result<EffInstr, Out> {
        let lins: Vec<bool> = slots
            .iter()
            .map(|&s| on_abort.get(s).copied().ok_or("a slot out of range"))
            .collect::<Result<_, _>>()?;
        let effs: Vec<usize> = ups.iter().map(|t| t.eff()).collect();
        let performs: Vec<usize> = ups
            .iter()
            .enumerate()
            .filter(|(_, t)| matches!(t, Tok::Local(..) | Tok::Near(..)))
            .map(|(j, _)| j)
            .collect();
        let key = (effs.clone(), lins.clone(), cancel, performs.clone());
        let block = if let Some(&b) = self.stubs.get(&key) {
            b
        } else {
            let b = self.add(stub(&effs, &lins, cancel, &performs));
            self.stubs.insert(key, b);
            b
        };
        let caps = ups
            .iter()
            .map(|&t| cap_of(t).ok_or("an effect out of the row"))
            .collect::<Result<_, _>>()?;
        Ok(EffInstr::Call {
            block,
            caps,
            moves: slots.to_vec(),
        })
    }

    /// The clause stub of the handler of a [`Site`], with capabilities
    /// `caps`: it resumes, then returns. A cancel at the operation is the
    /// abort that the clause stops.
    fn resume_stub(&mut self, caps: &[usize]) -> usize {
        if let Some(&b) = self.resume_stubs.get(caps) {
            return b;
        }
        let ann = |k: bool| EffAnn {
            env: caps.to_vec(),
            lin: Vec::new(),
            k,
        };
        let b = self.add(EffBlock {
            sig: EffSig {
                caps: caps.to_vec(),
                rets: Vec::new(),
                kmode: Some(OpMode::Once),
                lins: Vec::new(),
                rups: None,
                kept: Vec::new(),
                stops: Vec::new(),
                near: false,
            },
            nslots: 0,
            nodes: vec![
                EffNode {
                    instr: EffInstr::Resume,
                    succ: vec![1],
                    ann: ann(true),
                },
                EffNode {
                    instr: EffInstr::Return,
                    succ: Vec::new(),
                    ann: ann(false),
                },
            ],
        });
        self.resume_stubs.insert(caps.to_vec(), b);
        b
    }

    /// The clause stub of a handle site with capabilities `caps` for an
    /// operation of mode `multi`: it returns, so it drops its continuation.
    fn clause_stub(&mut self, caps: &[usize], multi: bool) -> usize {
        let key = (caps.to_vec(), multi);
        if let Some(&b) = self.clause_stubs.get(&key) {
            return b;
        }
        let b = self.add(EffBlock {
            sig: EffSig {
                caps: caps.to_vec(),
                rets: Vec::new(),
                kmode: Some(if multi { OpMode::Multi } else { OpMode::Once }),
                lins: Vec::new(),
                rups: None,
                kept: Vec::new(),
                stops: Vec::new(),
                near: false,
            },
            nslots: 0,
            nodes: vec![EffNode {
                instr: EffInstr::Return,
                succ: Vec::new(),
                ann: EffAnn {
                    env: caps.to_vec(),
                    lin: Vec::new(),
                    k: true,
                },
            }],
        });
        self.clause_stubs.insert(key, b);
        b
    }

    /// The blocks that make the capabilities `env` with `handle` and run
    /// the body: a call, or for a clause body (`kmode`) a `perform` of a
    /// handler whose clause is the body. Returns the main block.
    fn harness(&mut self, env: &[usize], body: usize, kmode: Option<OpMode>) -> usize {
        let n = env.len();
        // The innermost block first.
        let inner = match kmode {
            None => self.add(two(
                env,
                EffInstr::Call {
                    block: body,
                    caps: (0..n).collect(),
                    moves: Vec::new(),
                },
            )),
            Some(mode) => {
                let eff = match mode {
                    OpMode::Once => EFF_ONCE,
                    OpMode::Multi => EFF_MULTI,
                    OpMode::Fail => EFF_FAIL,
                };
                let mut caps = env.to_vec();
                caps.push(eff);
                let run = self.add(two(&caps, EffInstr::Perform { cap: n, op: 0 }));
                self.add(two(
                    env,
                    EffInstr::Handle {
                        eff,
                        clauses: vec![body],
                        body: run,
                        moves: Vec::new(),
                    },
                ))
            }
        };
        let mut next = inner;
        for i in (0..n).rev() {
            let pre = env.get(..i).unwrap_or(&[]);
            let eff = env.get(i).copied().unwrap_or(EFF_ONCE);
            let clause = self.clause_stub(pre, eff == EFF_MULTI);
            next = self.add(two(
                pre,
                EffInstr::Handle {
                    eff,
                    clauses: vec![clause],
                    body: next,
                    moves: Vec::new(),
                },
            ));
        }
        next
    }

    fn finish(self, main: usize) -> EffProg {
        EffProg {
            effs: vec![
                vec![OpMode::Once],
                vec![OpMode::Multi],
                vec![OpMode::Fail],
                vec![OpMode::Once, OpMode::Multi],
            ],
            blocks: self
                .blocks
                .into_iter()
                .map(|b| b.unwrap_or_else(|| stub(&[], &[], false, &[])))
                .collect(),
            main,
        }
    }
}

/// A block with capabilities `caps`, no linear value and no continuation:
/// `instr`, then `return`.
fn two(caps: &[usize], instr: EffInstr) -> EffBlock {
    let ann = || EffAnn {
        env: caps.to_vec(),
        lin: Vec::new(),
        k: false,
    };
    EffBlock {
        sig: EffSig {
            caps: caps.to_vec(),
            rets: Vec::new(),
            kmode: None,
            lins: Vec::new(),
            rups: None,
            kept: Vec::new(),
            stops: Vec::new(),
            near: false,
        },
        nslots: 0,
        nodes: vec![
            EffNode {
                instr,
                succ: vec![1],
                ann: ann(),
            },
            EffNode {
                instr: EffInstr::Return,
                succ: Vec::new(),
                ann: ann(),
            },
        ],
    }
}

/// A callee with the row `caps` and the linear parameters `lins`: it
/// consumes each parameter, then performs through each capability of
/// `performs` (the handler of a [`Site`]: an abort that its clause stops),
/// then returns. With `cancel` (a task that the scope can cancel before it
/// runs, [`task_moves`]), it first performs the `once` operation of `A`
/// while the parameters are live: an abort that unwinds them.
fn stub(caps: &[usize], lins: &[bool], cancel: bool, performs: &[usize]) -> EffBlock {
    let n = lins.len();
    let ann = |j: usize| EffAnn {
        env: caps.to_vec(),
        lin: lins
            .iter()
            .enumerate()
            .map(|(s, &oa)| (s >= j).then_some(oa))
            .collect(),
        k: false,
    };
    let abort = caps.iter().position(|&e| e == EFF_ONCE).filter(|_| cancel);
    let mut nodes: Vec<EffNode> = Vec::with_capacity(n + 2 + performs.len());
    if let Some(cap) = abort {
        nodes.push(EffNode {
            instr: EffInstr::Perform { cap, op: 0 },
            succ: vec![1],
            ann: ann(0),
        });
    }
    for j in 0..n {
        let next = nodes.len() + 1;
        nodes.push(EffNode {
            instr: EffInstr::Consume { slot: j },
            succ: vec![next],
            ann: ann(j),
        });
    }
    for &cap in performs {
        let next = nodes.len() + 1;
        nodes.push(EffNode {
            instr: EffInstr::Perform { cap, op: 0 },
            succ: vec![next],
            ann: ann(n),
        });
    }
    nodes.push(EffNode {
        instr: EffInstr::Return,
        succ: Vec::new(),
        ann: ann(n),
    });
    EffBlock {
        sig: EffSig {
            caps: caps.to_vec(),
            rets: Vec::new(),
            kmode: None,
            lins: lins.to_vec(),
            rups: None,
            kept: Vec::new(),
            stops: Vec::new(),
            near: false,
        },
        nslots: n,
        nodes,
    }
}
