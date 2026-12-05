//! The mirror of the effects fragment of a component for the verified
//! check `weft_verified::eff_embed::eff_check` (track P stage L4, part 3;
//! `docs/plan/core-ir.md`, "L4 part 3 as built").
//!
//! Each body of a component (the entry body, each closure body and each
//! clause body: an island of the facts, as for [`super::embed::mirrors`])
//! gets a mirror program of its own:
//!
//! - two effects: `A` with one `once` operation and `M` with one `multi`
//!   operation;
//! - the block of the body. Its capabilities are `A` if a node of the body
//!   can abort (`may_abort`), and `M` if a node can copy it (`multi_at`). A
//!   clause body has the mode of its continuation (the `once` flag of the
//!   continuation variable);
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
//! too when each value that moves there has `on abort`, and else it aborts
//! while it holds them (`task_moves`; `docs/plan/core-ir.md`, "Effects
//! fragment: tasks as built"). The result of a frame that the body runs in
//! place (a scope body, a handled body) is a linear value of the body
//! (`own_result`). A live value whose scope ends at a node stays live
//! there (`unconsumed`). A move of a part that leaves a linear rest
//! (`rest_linear`) does not end the value.
//!
//! A body that the fragment does not cover gives the reason. The verified
//! check proves nothing about it.

use std::collections::BTreeMap;

use weft_facts::{FnFacts, NodeId, VarId, VarKind};
use weft_verified::eff_embed::{EffAnn, EffBlock, EffInstr, EffNode, EffProg, EffSig};

use super::embed::{islands_with, Islands, Out};
use super::Component;

/// The effect with one `once` operation.
const EFF_ONCE: usize = 0;
/// The effect with one `multi` operation.
const EFF_MULTI: usize = 1;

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
    /// of [`EffMirrored::nodes`]).
    pub first: Vec<usize>,
}

/// Builds the effects mirror of each body of component `c`.
///
/// # Errors
///
/// The reason when the islands of the component are not closed.
pub fn eff_mirrors(p: &weft_ir::Program, c: &Component) -> Result<Vec<EffMirrored>, Out> {
    let f = &c.facts;
    let (abort, copy) = cut_nodes(c);
    let Islands {
        entries,
        members,
        succs,
        has_pred,
    } = islands_with(c, &|_, b| !flag(&abort, b) && !flag(&copy, b))?;
    let mut all: Vec<Vec<usize>> = vec![Vec::new(); f.nodes.len()];
    for &(a, b) in &f.cfg_edge {
        if let Some(s) = all.get_mut(a.index()) {
            s.push(b.index());
        }
    }
    let cfg = Cfg {
        succs,
        all,
        stops: stops(p, c),
        abort,
        copy,
    };
    let ix = Index::new(f);
    let mut out = Vec::with_capacity(entries.len());
    for (i, &(b, en)) in entries.iter().enumerate() {
        let nodes = members.get(i).cloned().unwrap_or_default();
        let mirror = if has_pred.get(en).copied().unwrap_or(true) {
            Err("an edge into the entry")
        } else {
            let clause = i > 0 && i > c.emitted.closure_entries.len();
            one_body(f, &ix, (clause, &own_result(p, c, b)), &nodes, &cfg)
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
    /// abort path.
    succs: Vec<Vec<usize>>,
    /// All successors of each node.
    all: Vec<Vec<usize>>,
    /// The exit nodes that do not return ([`stops`]).
    stops: Vec<bool>,
    /// The nodes of the abort paths ([`cut_nodes`]).
    abort: Vec<bool>,
    /// The nodes of the copies of a `multi` resume ([`cut_nodes`]).
    copy: Vec<bool>,
}

/// The nodes of component `c` that the mirror leaves out, with the edges
/// into them:
///
/// - the nodes of the abort paths: the nodes of an abort destination (not
///   [`super::nodes::NORMAL`]). The `A` capability of the stub call at a
///   node that can abort is the abort: the check of a `once` operation
///   (each live linear value has an `on abort` handler) covers it. A body
///   where an abort path comes back to the normal path (a local handler
///   that stops the abort) is out;
/// - the nodes of the copies of a `multi` resume ([`super::nodes::Phase::Copy`]):
///   the code after a suspension point runs again. The `M` capability of
///   the stub call at the suspension point is the copy: the check of a
///   `multi` operation (no live linear value, no live `once`
///   continuation) covers it.
fn cut_nodes(c: &Component) -> (Vec<bool>, Vec<bool>) {
    let n = c.facts.nodes.len();
    let (mut abort, mut copy) = (vec![false; n], vec![false; n]);
    for (key, node) in c.emitted.table.iter() {
        let row = if key.dest != super::nodes::NORMAL {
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
        // `multi_at` of the spec: the input facts and its three rules.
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
                        .filter(|&&(_, c)| clause_multi(c))
                        .map(|&(p, _)| p),
                )
                .chain(
                    f.resumes_at
                        .iter()
                        .filter(|&&(_, c)| body_multi(c) || clause_multi(c))
                        .map(|&(p, _)| p),
                ),
        );
        Self {
            rebound: rows(&f.rebound_at),
            empty: rows(&f.empty_at),
            overwrites: rows(&f.overwrites),
            moved: rows(&f.moved_at),
            rest: rows(&f.rest_linear),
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
                                .is_some_and(|i| i.linear && !i.has_on_abort)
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
    /// The node passes up `A` (it can abort) and `M` (it can copy the frame).
    ups: (bool, bool),
    /// The slots of the linear values that the node ends.
    ends: Vec<usize>,
    /// The slots of the linear values that the node makes live.
    makes: Vec<usize>,
}

/// The mirror of one body with nodes `nodes` (the entry first).
fn one_body(
    f: &FnFacts,
    ix: &Index,
    (clause, own): (bool, &[usize]),
    nodes: &[usize],
    cfg: &Cfg,
) -> Result<EffMirror, Out> {
    let succs = cfg.succs.as_slice();
    let in_body: BTreeMap<usize, usize> = nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    // The abort paths of the body end out of it.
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
            } else if !flag(&cfg.copy, r) {
                return Err("an abort path that comes back to the normal path");
            }
        }
    }
    // The linear variables (not the result of the body: a move into it
    // gives the value to the caller, [`own_result`]) and their slots.
    let mut slot_of: BTreeMap<usize, usize> = BTreeMap::new();
    for &p in nodes {
        for &v in at(&ix.rebound, p).iter().chain(at(&ix.overwrites, p)) {
            let Some(info) = f.vars.get(v) else {
                return Err("a variable out of range");
            };
            if info.linear && !own.contains(&v) {
                if !info.generic.is_empty() {
                    return Err("a linear value whose flags depend on a type parameter");
                }
                let next = slot_of.len();
                slot_of.entry(v).or_insert(next);
            }
        }
    }
    // A linear value of a slot is local to the body: a clause that sets a
    // variable of the body around it (a shared variable) is out.
    let outside = f
        .rebound_at
        .iter()
        .chain(&f.overwrites)
        .chain(&f.moved_at)
        .chain(&f.uses)
        .any(|&(v, p)| slot_of.contains_key(&v.index()) && !in_body.contains_key(&p.index()));
    if outside {
        return Err("a linear value that another body shares");
    }
    // The continuation of a clause body: the continuation variable that
    // the entry binds.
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
    let kvar = match (clause, conts.as_slice()) {
        (false, []) => None,
        (true, [k]) => Some(*k),
        (true, []) => return Err("a clause with no continuation"),
        _ => return Err("a continuation outside a clause, or two"),
    };
    let once = kvar.is_some_and(|k| f.vars.get(k).is_some_and(|i| i.once));
    // Each fact node of the body, and the checks of the fragment.
    // The nodes where a task can drop a linear value with no `on abort`
    // ([`task_moves`]).
    let mut cancels = vec![false; nodes.len()];
    for (i, &p) in nodes.iter().enumerate() {
        if task_moves(f, ix, p)? {
            if let Some(x) = cancels.get_mut(i) {
                *x = true;
            }
        }
        for &v in at(&ix.uses, p) {
            let cont = f
                .vars
                .get(v)
                .is_some_and(|i| i.kind == VarKind::Continuation);
            if cont && (Some(v) != kvar || !flag(&ix.resumes, p)) {
                return Err("a continuation that is not resumed by its clause");
            }
        }
        if at(&ix.unwound, p).iter().any(|v| slot_of.contains_key(v)) {
            return Err("an abort path that ends a linear value");
        }
        let suspends = flag(&ix.may_abort, p) || flag(&ix.multi, p) || flag(&ix.resumes, p);
        if suspends
            && at(&ix.spared, p)
                .iter()
                .any(|v| slot_of.contains_key(v) || Some(*v) == kvar)
        {
            return Err("a value that a local handler spares");
        }
    }
    let live = live_linear(ix, nodes, succs, &slot_of);
    let kstate = kvar.map(|k| cont_state(ix, nodes, succs, k));
    // The capabilities of the body.
    let mut env: Vec<usize> = Vec::new();
    if nodes.iter().any(|&p| flag(&ix.may_abort, p)) || cancels.contains(&true) {
        env.push(EFF_ONCE);
    }
    if nodes.iter().any(|&p| flag(&ix.multi, p)) {
        env.push(EFF_MULTI);
    }
    let cap_of = |e: usize| env.iter().position(|&x| x == e);
    let nslots = slot_of.len();
    let on_abort: Vec<bool> = {
        let mut v = vec![false; nslots];
        for (&var, &s) in &slot_of {
            if let (Some(x), Some(i)) = (v.get_mut(s), f.vars.get(var)) {
                *x = i.has_on_abort;
            }
        }
        v
    };
    let mut b = Builder::new();
    let body_block = b.reserve();
    let mut mnodes: Vec<EffNode> = Vec::new();
    let mut first = Vec::with_capacity(nodes.len());
    // The chains, in the order of the fact nodes. A chain's last node gets
    // its successors after all chains exist.
    let mut lasts: Vec<(usize, usize)> = Vec::new();
    for (i, &p) in nodes.iter().enumerate() {
        let lin_here: Vec<Option<bool>> = (0..nslots)
            .map(|s| {
                live.get(i)
                    .and_then(|row| row.get(s))
                    .copied()
                    .unwrap_or(false)
            })
            .zip(&on_abort)
            .map(|(l, &oa)| l.then_some(oa))
            .collect();
        let k_here = kstate
            .as_ref()
            .is_some_and(|ks| ks.get(i).copied().unwrap_or(false));
        let ev = events(ix, p, kvar, &slot_of, &lin_here);
        let mut ann = EffAnn {
            env: env.clone(),
            lin: lin_here,
            k: k_here,
        };
        first.push(mnodes.len());
        let mut chain: Vec<EffInstr> = Vec::new();
        let cancel = cancels.get(i).copied().unwrap_or(false);
        let ups: Vec<usize> = [(ev.ups.0 || cancel, EFF_ONCE), (ev.ups.1, EFF_MULTI)]
            .iter()
            .filter(|&&(on, _)| on)
            .map(|&(_, e)| e)
            .collect();
        if ev.resume && cancel {
            return Err("a resume that starts a task");
        }
        if ev.resume {
            if !ev.ends.is_empty() {
                chain.push(b.call_stub(&[], &ev.ends, &on_abort, &cap_of, false)?);
            }
            chain.push(EffInstr::Resume);
            if ev.ups.0 && !env.contains(&EFF_ONCE) || ev.ups.1 && !env.contains(&EFF_MULTI) {
                return Err("a resume that passes up an effect out of the row");
            }
        } else if !ups.is_empty() || !ev.ends.is_empty() {
            chain.push(b.call_stub(&ups, &ev.ends, &on_abort, &cap_of, cancel)?);
        }
        for &s in &ev.makes {
            let oa = on_abort.get(s).copied().ok_or("a slot out of range")?;
            chain.push(EffInstr::Acquire {
                slot: s,
                on_abort: oa,
            });
        }
        let exit = at(succs, p).is_empty();
        // A node with only abort successors (it always aborts) stops too.
        let stop = exit && (flag(&cfg.stops, p) || !at(&cfg.all, p).is_empty());
        if exit && !stop {
            chain.push(EffInstr::Return);
        }
        if chain.is_empty() || stop {
            chain.push(b.call_stub(&[], &[], &on_abort, &cap_of, false)?);
        }
        let len = chain.len();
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
            if let Some(n) = mnodes.get_mut(last) {
                n.succ = vec![last];
            }
        } else if !exit {
            lasts.push((mnodes.len() - 1, p));
        }
    }
    for (last, p) in lasts {
        let mut succ = Vec::new();
        for q in at(succs, p) {
            let i = in_body.get(q).ok_or("an edge out of the body")?;
            succ.push(*first.get(*i).ok_or("a node out of range")?);
        }
        if let Some(n) = mnodes.get_mut(last) {
            n.succ = succ;
        }
    }
    let kmode = kvar.map(|_| !once);
    let sig = EffSig {
        caps: env.clone(),
        rets: Vec::new(),
        kmode,
        lins: Vec::new(),
    };
    b.set(
        body_block,
        EffBlock {
            sig,
            nslots,
            nodes: mnodes,
        },
    );
    let main = b.harness(&env, body_block, kmode);
    Ok(EffMirror {
        prog: b.finish(main),
        block: body_block,
        first,
    })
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
///   value that it captures by move has it), and each linear value that a
///   task of `p` captures has it. The stub consumes the values;
/// - `Ok(true)`: a linear value with no `on abort` moves at `p`, and a task
///   of `p` captures a linear value with no `on abort`: the premise of the
///   task rule of W0602. The stub aborts while it holds the values;
/// - else the body is out: a linear value with no `on abort` moves at `p`,
///   but no task of `p` captures one (the value goes into a block that
///   starts the task, not into the task); or a task of `p` captures a
///   linear value with no `on abort` that does not move at `p`.
fn task_moves(f: &FnFacts, ix: &Index, p: usize) -> Result<bool, Out> {
    if !flag(&ix.spawns, p) {
        return Ok(false);
    }
    let lost = at(&ix.moved, p)
        .iter()
        .any(|&v| f.vars.get(v).is_some_and(|i| i.linear && !i.has_on_abort));
    match (lost, flag(&ix.drops, p)) {
        (false, false) => Ok(false),
        (true, true) => Ok(true),
        (true, false) => Err("a linear value with no on abort that moves where a task starts"),
        (false, true) => Err("a task that captures a linear value with no on abort"),
    }
}

/// What fact node `p` does. `lin` is the state before it.
fn events(
    ix: &Index,
    p: usize,
    kvar: Option<usize>,
    slot_of: &BTreeMap<usize, usize>,
    lin: &[Option<bool>],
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
        .filter_map(|v| slot_of.get(v).copied())
        .collect();
    makes.sort_unstable();
    makes.dedup();
    let resume = kvar.is_some_and(|k| at(&ix.uses, p).contains(&k)) && flag(&ix.resumes, p);
    Events {
        resume,
        ups: (flag(&ix.may_abort, p), flag(&ix.multi, p)),
        ends,
        makes,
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
        EffInstr::Call { moves, .. } => {
            for &m in moves {
                if let Some(x) = lin.get_mut(m) {
                    *x = None;
                }
            }
        }
        EffInstr::Resume => {
            if once {
                k = false;
            }
        }
        EffInstr::Handle { .. } | EffInstr::Perform { .. } | EffInstr::Return => {}
    }
    EffAnn {
        env: a.env.clone(),
        lin,
        k,
    }
}

/// `live_linear` of the spec for the slots of a body: for each node of the
/// body (in the order of `nodes`), the slots that are live before it.
fn live_linear(
    ix: &Index,
    nodes: &[usize],
    succs: &[Vec<usize>],
    slot_of: &BTreeMap<usize, usize>,
) -> Vec<Vec<bool>> {
    let pos: BTreeMap<usize, usize> = nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
    let ns = slot_of.len();
    let mut live = vec![vec![false; ns]; nodes.len()];
    let mut work: Vec<usize> = (0..nodes.len()).collect();
    while let Some(i) = work.pop() {
        let Some(&p) = nodes.get(i) else { continue };
        // The slots that are live after `p`.
        let mut out = vec![false; ns];
        for (&v, &s) in slot_of {
            let made = (at(&ix.rebound, p).contains(&v) && !at(&ix.empty, p).contains(&v))
                || at(&ix.overwrites, p).contains(&v);
            let ends = at(&ix.moved, p).contains(&v) && !at(&ix.rest, p).contains(&v);
            let kept = live.get(i).and_then(|r| r.get(s)).copied().unwrap_or(false)
                && !ends
                && !at(&ix.unwound, p).contains(&v);
            if let Some(x) = out.get_mut(s) {
                *x = made || kept;
            }
        }
        for q in at(succs, p) {
            let Some(&j) = pos.get(q) else { continue };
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

/// The flag `k` before each node of the body: the continuation `k` is
/// live (`live_in`) and not moved (`moved`).
fn cont_state(ix: &Index, nodes: &[usize], succs: &[Vec<usize>], k: usize) -> Vec<bool> {
    let pos: BTreeMap<usize, usize> = nodes.iter().enumerate().map(|(i, &n)| (n, i)).collect();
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
        let p = nodes[i];
        for q in at(succs, p) {
            let Some(&j) = pos.get(q) else { continue };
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
    for (i, &p) in nodes.iter().enumerate() {
        for q in at(succs, p) {
            if let Some(&j) = pos.get(q) {
                preds[j].push(i);
            }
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
        .map(|i| {
            at(&ix.rebound, nodes[i]).contains(&k)
                && at(succs, nodes[i])
                    .iter()
                    .any(|q| pos.get(q).is_some_and(|&j| live[j]))
        })
        .collect();
    (0..n).map(|i| (live[i] || binds[i]) && !moved[i]).collect()
}

/// Builds the blocks of a mirror program.
struct Builder {
    blocks: Vec<Option<EffBlock>>,
    /// The stub of each signature: the capabilities and the flags of the
    /// linear parameters.
    stubs: BTreeMap<(Vec<usize>, Vec<bool>, bool), usize>,
    /// The clause stub of each handle site: its capabilities and its mode.
    clause_stubs: BTreeMap<(Vec<usize>, bool), usize>,
}

impl Builder {
    const fn new() -> Self {
        Self {
            blocks: Vec::new(),
            stubs: BTreeMap::new(),
            clause_stubs: BTreeMap::new(),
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

    /// A call of the stub that passes up the effects `ups` and takes the
    /// linear values in `slots`. With `cancel`, the stub aborts before it
    /// consumes them ([`stub`]).
    fn call_stub(
        &mut self,
        ups: &[usize],
        slots: &[usize],
        on_abort: &[bool],
        cap_of: &dyn Fn(usize) -> Option<usize>,
        cancel: bool,
    ) -> Result<EffInstr, Out> {
        let lins: Vec<bool> = slots
            .iter()
            .map(|&s| on_abort.get(s).copied().ok_or("a slot out of range"))
            .collect::<Result<_, _>>()?;
        let key = (ups.to_vec(), lins.clone(), cancel);
        let block = if let Some(&b) = self.stubs.get(&key) {
            b
        } else {
            let b = self.add(stub(ups, &lins, cancel));
            self.stubs.insert(key, b);
            b
        };
        let caps = ups
            .iter()
            .map(|&e| cap_of(e).ok_or("an effect out of the row"))
            .collect::<Result<_, _>>()?;
        Ok(EffInstr::Call {
            block,
            caps,
            moves: slots.to_vec(),
        })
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
                kmode: Some(multi),
                lins: Vec::new(),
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
    fn harness(&mut self, env: &[usize], body: usize, kmode: Option<bool>) -> usize {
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
            Some(multi) => {
                let eff = if multi { EFF_MULTI } else { EFF_ONCE };
                let mut caps = env.to_vec();
                caps.push(eff);
                let run = self.add(two(&caps, EffInstr::Perform { cap: n, op: 0 }));
                self.add(two(
                    env,
                    EffInstr::Handle {
                        eff,
                        clauses: vec![body],
                        body: run,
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
                },
            ));
        }
        next
    }

    fn finish(self, main: usize) -> EffProg {
        EffProg {
            effs: vec![vec![false], vec![true]],
            blocks: self
                .blocks
                .into_iter()
                .map(|b| b.unwrap_or_else(|| stub(&[], &[], false)))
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
/// consumes each parameter, then returns. With `cancel` (a task that the
/// scope can cancel before it runs, [`task_moves`]), it first performs the
/// `once` operation of `A` while the parameters are live: an abort that
/// unwinds them.
fn stub(caps: &[usize], lins: &[bool], cancel: bool) -> EffBlock {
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
    let off = usize::from(abort.is_some());
    let mut nodes: Vec<EffNode> = Vec::with_capacity(n + 1 + off);
    if let Some(cap) = abort {
        nodes.push(EffNode {
            instr: EffInstr::Perform { cap, op: 0 },
            succ: vec![1],
            ann: ann(0),
        });
    }
    nodes.extend((0..n).map(|j| EffNode {
        instr: EffInstr::Consume { slot: j },
        succ: vec![j + 1 + off],
        ann: ann(j),
    }));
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
        },
        nslots: n,
        nodes,
    }
}
