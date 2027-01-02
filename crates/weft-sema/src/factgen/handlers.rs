//! Handlers in the facts (`docs/ir.md` 6.2 to 6.5 and 6.7; plan stage F14).
//!
//! - A `handle` has the nodes `Main`, `Exit` and `Post`. Its handled body
//!   splices into the component of its site between `Main` and `Exit`
//!   (`super::nodes::NodeTable::splice`). `Main` gives the handler its id,
//!   and the capability local of the handled body binds there
//!   ([`handle_main`]). At `Exit` the value of the handled body is used and
//!   the value of the `handle` binds to its destination ([`handle_exit`]).
//!   At `Post` the code of each clause after its resume points runs
//!   ([`handle_post`]).
//! - A perform through the capability of a local handler is checked as a
//!   call: its arguments are call arguments with the roots of the
//!   parameters, and the node gets the code of the clause before its first
//!   resume point ([`perform_local`]).
//! - A clause body is a component of the facts of its function: a node
//!   `clause entry` where its parameters and its continuation bind
//!   ([`clause_entry`]), then its nodes. A `Resume` uses the continuation
//!   (W0501 for a second `resume` of a `once` continuation) and gives back
//!   what the analysis says ([`resume`]).
//! - [`project`]: after the facts of each component of the function, the
//!   facts of the nodes of each clause go to the nodes that run the clause.
//!   The nodes of a clause from its entry up to and with its resume points
//!   are the `pre` part: their facts go to each perform that runs the clause,
//!   with the places of the parameters of the clause mapped to the places of
//!   the arguments (σ). The nodes after a resume point are the `post` part:
//!   their facts go to the `Post` node of the `handle`, with σ of each
//!   perform. A variable or a place of a local of the clause stays in the
//!   clause. A change of a place of the site by a clause is checked against
//!   the arguments of the perform (W0312, as a call). At each `Resume` the
//!   rest of the handled body runs: the `Resume` node lends each place that
//!   the handled body changes after a perform of the clause, and frees each
//!   place that it frees there, also through the parameters of the clause.
//! - A call that runs a clause (plan stages F14, F15) is a run node of the
//!   clause too: σ of a parameter is the places that the call gives
//!   (`clause::given`), and a change through it has the callee root of the
//!   argument that reaches it ([`call_clauses`]).
//! - A clause that can run more than once runs its `post` part at `Post`
//!   once for each run (`Post` is in a cycle through a `Copy` node); an
//!   abort to a local handler binds the captured locals that no path
//!   assigned ([`unbound_at_aborts`], plan stage F15).
//! - A `multi` resume runs the code after each node that runs its clause
//!   again: an edge from `Post` to the `Copy` node of the node, where the
//!   locals of the copied frames get new values ([`copy_node`], plan stage
//!   F16).

use std::collections::{BTreeMap, BTreeSet, HashMap, HashSet};
use std::rc::Rc;

use weft_facts::{CapId, FnFacts, HandlerInfo, NodeId, PlaceId, VarId};
use weft_ir::{BlockId, BodyId, BodyKind, HandlerId, Place, Program, TermKind, TyTable};

use super::alpha::{AlphaError, Role, Roots};
use super::nodes::{Instructions, NodeKey, NodeTable, Phase, NORMAL, TERM};
use super::templates::{bind_dest, deep_uses, named_refs, operand_moves, CallNodes, Em, Stored};
use super::vars::{VarKey, Vars};
use crate::analysis::clause::{self, inside, ClauseRun, Handlers};
use crate::analysis::domain::{State, Tree};
use crate::analysis::transfer;

/// The result of a template.
type R = Result<(), AlphaError>;

/// The nodes of the component by body, and the bodies below each body: the
/// passes over the clauses read these, not the whole node table (a function
/// with many `handle`s, `s5/h4000.wf`).
struct Index {
    /// The nodes of each body.
    by_body: HashMap<BodyId, Vec<(NodeKey, NodeId)>>,
    /// The body and the block of each `Ret` node.
    rets: HashMap<NodeId, (BodyId, BlockId)>,
    /// The bodies whose parent is each body.
    kids: HashMap<BodyId, Vec<BodyId>>,
}

impl Index {
    /// The index of the node table `table`.
    fn new(p: &Program, table: &NodeTable) -> Self {
        let mut by_body: HashMap<BodyId, Vec<(NodeKey, NodeId)>> = HashMap::new();
        let mut rets = HashMap::new();
        for (k, &n) in table.iter() {
            by_body.entry(k.body).or_default().push((*k, n));
            if k.phase == Phase::Ret {
                rets.insert(n, (k.body, k.block));
            }
        }
        let mut kids: HashMap<BodyId, Vec<BodyId>> = HashMap::new();
        for (i, b) in p.bodies.iter().enumerate() {
            if let Some(parent) = b.parent {
                kids.entry(parent)
                    .or_default()
                    .push(BodyId(u32::try_from(i).unwrap_or(u32::MAX)));
            }
        }
        Self {
            by_body,
            rets,
            kids,
        }
    }

    /// Body `b` and each body below it (`inside(p, x, b)`).
    fn subtree(&self, b: BodyId) -> Vec<BodyId> {
        let mut out = vec![b];
        let mut i = 0;
        while let Some(&x) = out.get(i) {
            i += 1;
            out.extend(self.kids.get(&x).into_iter().flatten().copied());
        }
        out
    }

    /// The nodes of the bodies `bodies`.
    fn nodes<'a>(&'a self, bodies: &'a [BodyId]) -> impl Iterator<Item = &'a (NodeKey, NodeId)> {
        bodies
            .iter()
            .flat_map(|b| self.by_body.get(b).into_iter().flatten())
    }

    /// The nodes of the bodies that splice into the component below body
    /// `hb` (with `hb`): the nodes of a handled body and of the handled
    /// bodies inside it.
    fn spliced_nodes(&self, p: &Program, hb: BodyId, normal: bool) -> HashSet<NodeId> {
        let bodies: Vec<BodyId> = self
            .subtree(hb)
            .into_iter()
            .filter(|&b| splice_root(p, b) != b)
            .collect();
        self.nodes(&bodies)
            .filter(|(k, _)| !normal || k.dest == NORMAL)
            .map(|(_, n)| *n)
            .collect()
    }
}

/// The body that the nodes of body `b` splice into: the site of a handled
/// body or of a scope body (through each such body on the way, plan stage
/// F18), or `b` itself.
pub fn splice_root(p: &Program, b: BodyId) -> BodyId {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        let Some(x) = p.bodies.get(at.index()) else {
            return at;
        };
        match (x.kind, x.parent) {
            (BodyKind::Handled(_) | BodyKind::Scope(_), Some(site)) => at = site,
            _ => return at,
        }
    }
    at
}

/// The frames of the chain of clauses that body `b` runs in (stage R0k-c2).
///
/// The chain is the body that the nodes of `b` splice into, if it is a
/// clause body, then the body that the site of its handler splices into,
/// and so on up to a function, test or closure body (the last one). `None`
/// if `b` does not splice into a clause body, or if the chain does not end
/// at such a body.
///
/// A `multi` resume of an operation of a handler of a caller at a node of
/// `b` copies each of these frames: the clause frames wait at the nodes
/// that run them, and the last body waits until the operation of its
/// caller resumes.
pub fn clause_chain(p: &Program, b: BodyId) -> Option<Vec<BodyId>> {
    let mut out = Vec::new();
    let mut at = splice_root(p, b);
    for _ in 0..=p.bodies.len() {
        let x = p.body(at)?;
        out.push(at);
        match x.kind {
            BodyKind::Clause(h, _) => {
                let site = p.handlers.get(h.index())?.site;
                at = splice_root(p, site);
            }
            BodyKind::Fn(_) | BodyKind::Test(_) | BodyKind::Closure(_) => {
                return (out.len() > 1).then_some(out);
            }
            _ => return None,
        }
    }
    None
}

/// The clause frames between body `b` and the handled body `hb` of a local
/// handler (C8, stage R0k-c2).
///
/// They are the clause bodies on the way from `b` (or from a body that
/// splices into it) up to a body that splices into `hb`, the innermost
/// first. Empty if `b` splices into `hb`; `None` if the way passes a body
/// that is not a clause, a handled body or a scope body (a closure), or
/// does not reach `hb`.
pub fn local_chain(p: &Program, b: BodyId, hb: BodyId) -> Option<Vec<BodyId>> {
    let mut out = Vec::new();
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        if clause::spliced_into(p, at, hb) {
            return Some(out);
        }
        let x = p.body(at)?;
        match x.kind {
            BodyKind::Clause(h, _) => {
                out.push(at);
                at = p.handlers.get(h.index())?.site;
            }
            BodyKind::Handled(_) | BodyKind::Scope(_) => at = x.parent?,
            _ => return None,
        }
    }
    None
}

/// True if body `b` splices into a function, test, clause or closure body.
///
/// `b` is such a body, or a handled body or a scope body whose site is one (through each
/// such body on the way). A scope and the task terminators are in scope
/// only there (plan stage F18; a clause from plan stage F19: the facts of
/// a clause body splice its scope bodies too; a closure body from stage
/// R0e: the facts of a closure splice its scope bodies, as its handled
/// bodies from stage R0d).
pub fn spliceable(p: &Program, b: BodyId) -> bool {
    p.body(splice_root(p, b)).is_some_and(|r| {
        matches!(
            r.kind,
            BodyKind::Fn(_) | BodyKind::Test(_) | BodyKind::Clause(..) | BodyKind::Closure(_)
        )
    })
}

/// True if the spawn site `site` starts its task in a scope whose scope
/// body splices into a function or a test body (plan stage F19): the
/// facts of the component see the scope and end the task there.
pub fn maker_scope(p: &Program, site: weft_ir::SpawnId) -> bool {
    p.spawns
        .get(site.index())
        .and_then(|d| d.scope)
        .and_then(|k| p.scopes.get(k.index()))
        .is_some_and(|d| spliceable(p, d.body))
}

/// True if the spawn site `site` does not name its scope and the analysis
/// finds that its scope is a scope of the closure body `cb` (stage R0e, as
/// [`owned_site`]).
pub fn owned_by_value(
    p: &Program,
    cb: BodyId,
    site_scopes: &std::collections::BTreeMap<weft_ir::SpawnId, crate::analysis::tasks::SiteScope>,
    site: weft_ir::SpawnId,
) -> bool {
    p.spawns
        .get(site.index())
        .is_some_and(|d| !d.fork && d.scope.is_none())
        && site_scopes
            .get(&site)
            .and_then(|r| r.end(p))
            .and_then(|k| p.scopes.get(k.index()))
            .is_some_and(|d| super::alpha::unit_root(p, d.body) == cb)
}

/// True if body `b` splices into a closure body or a clause ([`splice_root`],
/// stage R0e): a spawn there on a scope of a maker starts its task at the
/// node that runs the closure or the clause.
pub fn frame_of_closure_or_clause(p: &Program, b: BodyId) -> bool {
    p.body(splice_root(p, b))
        .is_some_and(|r| matches!(r.kind, BodyKind::Closure(_) | BodyKind::Clause(..)))
}

/// True if the spawn site `site` starts its task in a scope whose scope
/// body is a body of the closure body `cb` (`super::alpha::unit_root`,
/// stage R0e): the task starts and ends in a run of the closure.
pub fn owned_site(p: &Program, cb: BodyId, site: weft_ir::SpawnId) -> bool {
    p.spawns
        .get(site.index())
        .and_then(|d| d.scope)
        .and_then(|k| p.scopes.get(k.index()))
        .is_some_and(|d| super::alpha::unit_root(p, d.body) == cb)
}

/// True if a body of `comp` has the spawn of site `site`.
pub fn spawned_in(p: &Program, comp: &[BodyId], site: weft_ir::SpawnId) -> bool {
    comp.iter().filter_map(|&b| p.body(b)).any(|b| {
        b.blocks
            .iter()
            .any(|x| matches!(&x.term.kind, TermKind::Spawn { site: s, .. } if *s == site))
    })
}

/// True if the spawn site `site` of body `b` starts its task in a scope
/// whose scope body is `b` or a body that `b` splices into (plan stage
/// F18): the facts of the body see each task of the scope.
pub fn own_spawn(p: &Program, b: BodyId, site: weft_ir::SpawnId) -> bool {
    let Some(sb) = p
        .spawns
        .get(site.index())
        .and_then(|d| d.scope)
        .and_then(|k| p.scopes.get(k.index()))
        .map(|d| d.body)
    else {
        return false;
    };
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        if at == sb {
            return true;
        }
        let Some(x) = p.bodies.get(at.index()) else {
            return false;
        };
        match (x.kind, x.parent) {
            (BodyKind::Handled(_) | BodyKind::Scope(_), Some(site)) => at = site,
            _ => return false,
        }
    }
    false
}

/// The bodies whose nodes splice into body `root` (`root` first), in the
/// order of their ids.
pub fn spliced(p: &Program, comp: &[BodyId], root: BodyId) -> Vec<BodyId> {
    let mut out: Vec<BodyId> = comp
        .iter()
        .copied()
        .filter(|&b| b == root || splice_root(p, b) == root)
        .collect();
    out.sort();
    out.dedup();
    out
}

/// [`spliced`] for each body of a component, made one time (stage C1.4: a
/// component with many clauses asked [`spliced`] for each clause).
#[derive(Debug, Default)]
pub struct Splices(HashMap<BodyId, Vec<BodyId>>, HashSet<BodyId>);

impl Splices {
    /// The index of the bodies `comp`.
    pub fn new(p: &Program, comp: &[BodyId]) -> Self {
        let mut by: HashMap<BodyId, Vec<BodyId>> = HashMap::new();
        for &b in comp {
            by.entry(splice_root(p, b)).or_default().push(b);
        }
        for v in by.values_mut() {
            v.sort();
            v.dedup();
        }
        Self(by, comp.iter().copied().collect())
    }

    /// The bodies whose nodes splice into body `root`: [`spliced`] with the
    /// bodies of the index.
    pub fn of(&self, root: BodyId) -> Vec<BodyId> {
        let mut out = self.0.get(&root).cloned().unwrap_or_default();
        if self.1.contains(&root) {
            if let Err(i) = out.binary_search(&root) {
                out.insert(i, root);
            }
        }
        out
    }
}

/// The handler id and the capability id of handler `h` in the facts: made
/// at the first use.
fn ids(em: &mut Em<'_>, h: HandlerId) -> (weft_facts::HandlerId, CapId) {
    if let Some(&x) = em.hx.ids.get(&h) {
        return x;
    }
    let hd = em.p.handlers.get(h.index());
    let effect = hd
        .and_then(|d| em.tys.effects().get(d.effect.index()))
        .map(|e| e.identity.clone())
        .unwrap_or_default();
    let span = hd.and_then(|d| em.p.bodies.get(d.handled.index())).map_or(
        weft_facts::Span { lo: 0, hi: 0 },
        |b| weft_facts::Span {
            lo: b.origin.span.lo,
            hi: b.origin.span.hi,
        },
    );
    let hid = weft_facts::HandlerId(u32::try_from(em.facts.handlers.len()).unwrap_or(u32::MAX));
    em.facts.handlers.push(HandlerInfo {
        rec: weft_facts::THandler {
            effect,
            sim_root: false,
        },
        span,
    });
    let cap = em.facts.add_cap();
    em.hx.ids.insert(h, (hid, cap));
    (hid, cap)
}

/// True if operation `op` of the effect of handler `h` is a `once`
/// operation: it is not `multi`. False if the handler or the operation is
/// not known (the node stays a `multi` point).
fn once_op(em: &Em<'_>, h: HandlerId, op: weft_ir::OpIdx) -> bool {
    em.p.handlers
        .get(h.index())
        .and_then(|d| em.tys.effects().get(d.effect.index()))
        .and_then(|e| e.ops.get(op.index()))
        .is_some_and(|o| !o.multi)
}

/// `Handle` `Main` (`docs/ir.md` 6.4): the handler gets its id
/// (`handler(H, E)`), and the capability local of the handled body binds.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] for a handler that does not exist.
pub fn handle_main(em: &mut Em<'_>, n: NodeId, h: HandlerId) -> R {
    ids(em, h);
    let hb =
        em.p.handlers
            .get(h.index())
            .map(|d| d.handled)
            .ok_or_else(|| AlphaError::BadPlace(format!("no handler h{}", h.0)))?;
    // A clause that can resume a `multi` continuation more than once: each
    // node that runs it is a `multi` point (`multi_at`, W0503).
    if clause::multi_twice(em.p, h) {
        let (_, cap) = ids(em, h);
        em.facts.clause_multi.push(cap);
    }
    let caps: Vec<_> =
        em.p.body(hb)
            .map(|b| b.caps.iter().map(|(_, l)| *l).collect())
            .unwrap_or_default();
    for c in caps {
        if let Some(s) = em.vars.get(&VarKey::S(hb, c)) {
            em.facts.rebound_at.push((s, n));
            em.facts.empty_at.push((s, n));
        }
    }
    Ok(())
}

/// `Handle` `Exit` (`docs/ir.md` 6.4).
///
/// `_0` of the handled body is used, and the value `value` of the `handle`
/// binds to its destination `dest` (a place of the site), in the state `st`
/// at the end of the handled body.
///
/// # Errors
///
/// The errors of α.
pub fn handle_exit(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    h: HandlerId,
    dest: &Place,
    value: &Tree,
) -> R {
    let hb =
        em.p.handlers
            .get(h.index())
            .map(|d| d.handled)
            .ok_or_else(|| AlphaError::BadPlace(format!("no handler h{}", h.0)))?;
    if let Some(ret) = em.p.body(hb).map(|b| b.ret) {
        let k = transfer::key(em.p, hb, ret)?;
        if let Some(s) = em.s_var(k) {
            em.facts.uses.push((s, n));
            // The value leaves the handled body (to a `resume` of a clause,
            // or to the destination): a linear value of `_0` ends there, so
            // a re-run of a `multi` handler gives `_0` a new one.
            if em.facts.var(s).flags.linear {
                em.facts.moved_at.push((s, n));
            }
        }
        let vars = em.vars;
        em.facts.uses.extend(
            vars.parts_of(k.0, k.1)
                .iter()
                .filter(|(kind, _, _)| *kind == super::vars::PartKind::H)
                .map(|(_, _, v)| (*v, n)),
        );
    }
    bind_dest(em, n, st, dest, value)
}

/// `Handle` `Post` (`docs/ir.md` 6.4).
///
/// The code of each clause after its resume points runs at each node of
/// `posts` ([`project`]): `Post` (in a cycle if a clause can run more than
/// once, plan stages F15 and F16). The frames of the clauses end at each
/// one.
pub fn handle_post(
    em: &mut Em<'_>,
    exit: Option<NodeId>,
    posts: &[NodeId],
    (h, spares): (HandlerId, Option<Vec<BodyId>>),
) {
    let clauses: Vec<BodyId> =
        em.p.handlers
            .get(h.index())
            .map(|d| d.clauses.iter().map(|(_, c)| *c).collect())
            .unwrap_or_default();
    for &n in posts {
        for &clause in &clauses {
            em.hx.runs.push(ClauseRun {
                node: n,
                handler: h,
                clause,
                post: true,
                args: Vec::new(),
                helds: Vec::new(),
                deps: Vec::new(),
                at: em.body,
                spares: spares.clone(),
                ins: Vec::new(),
                given: None,
                maker: false,
            });
        }
    }
    if let Some(&first) = posts.first() {
        for &n in posts {
            em.hx.ends.push((h, exit.unwrap_or(first), n));
        }
    }
}

/// `Handle` `PostValue` (issue #198).
///
/// Each variable of `bound` (the variables that `Exit` binds) binds again at
/// node `n`, after the code of the clauses after `resume` (`Post`). A linear
/// variable does not: a second binding of it would be a write over a live
/// value.
pub fn handle_post_value(em: &mut Em<'_>, n: NodeId, bound: &[VarId]) {
    for &v in bound {
        if !em.facts.var(v).flags.linear {
            em.facts.rebound_at.push((v, n));
        }
    }
}

/// `Handle` `PostValue` when the handled body does not end.
///
/// A clause ends the `handle` and the code of a waiting clause gives the
/// value `value` to the destination `dest` in the state `st`. A linear
/// variable does not bind again, as in [`handle_post_value`]: the end of the
/// `handle` bound it (`AbortValue`). So the node has no `empty_at` too.
///
/// # Errors
///
/// The errors of α.
pub fn landed_value(em: &mut Em<'_>, n: NodeId, st: &State, dest: &Place, value: &Tree) -> R {
    let from = em.facts.rebound_at.len();
    let empty = em.facts.empty_at.len();
    bind_dest(em, n, st, dest, value)?;
    em.facts.empty_at.truncate(empty);
    let new = em.facts.rebound_at.split_off(from);
    for (v, at) in new {
        if !em.facts.var(v).flags.linear {
            em.facts.rebound_at.push((v, at));
        }
    }
    Ok(())
}

/// A `Perform` through the capability of a local handler (`docs/ir.md` 6.4,
/// 6.7): its nodes `Main` and `Ret`.
///
/// - `Main`: a read of the capability; the operands; each argument is a
///   call argument with the root of its parameter (`call_arg`, a read of its
///   places); `performs_at` of the capability; `may_abort`; the code of the
///   clause before its first resume point ([`project`]).
/// - `Ret`: the result (what the clause gives to `resume`) binds to `dest`,
///   in the state after the code of the clause.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a function value that the perform
/// gives to the handler (stage F16), and the errors of α and of the
/// analysis.
pub fn perform_local(
    em: &mut Em<'_>,
    nodes: &CallNodes,
    st: &State,
    block: BlockId,
    t: &TermKind,
) -> R {
    let TermKind::Perform {
        cap: weft_ir::CapOperand::Local(cap),
        op,
        args,
        dest,
        ..
    } = t
    else {
        return Err(AlphaError::BadPlace(
            "a perform through the capability of a caller".to_string(),
        ));
    };
    let body = em.body;
    // A function value that the perform gives to the clause (O3-7, plan
    // stage F16): the parameter of the clause holds it in the facts of the
    // clause (`Info::params`), so a run of it in the clause changes the
    // places of its environment there, and the changes reach the perform
    // with the code of the clause.
    let out = clause::perform_run(&mut em.cx(), body, st, cap, *op, args)?;
    let n = nodes.main;
    // The perform reads the capability.
    operand_moves(
        em,
        n,
        st,
        &weft_ir::Operand::Copy(cap.clone()),
        false,
        false,
    )?;
    for a in args {
        operand_moves(em, n, st, a, false, true)?;
        let v = transfer::operand(&mut em.cx(), body, st, a)?;
        let refs = named_refs(em, v.flat().refs);
        deep_uses(em, n, st, a, &refs)?;
    }
    // One value in two arguments of the perform (I-8, follow-up F20.4).
    let at = em.facts.node(n).span;
    super::templates::dup_moves(em, st, &args.iter().collect::<Vec<_>>(), at)?;
    let params: Vec<(weft_ir::TyId, weft_ir::TyId)> =
        em.p.body(out.clause)
            .map(|b| {
                b.params
                    .iter()
                    .filter_map(|&l| b.local(l).map(|d| (d.ty, d.ty)))
                    .collect()
            })
            .unwrap_or_default();
    let inst = transfer::run_inst(body, block);
    let s = crate::analysis::apply::sigma_with(&mut em.cx(), body, st, &params, args, inst)?;
    // A parameter of the operation with an `in` place has the root of the
    // parameter of its place, and its argument must point inside the place
    // (W0203), as for a function (R3RT7).
    let places = op_places(em, out.clause);
    let ins = in_roots(&places, s.args.len());
    for (i, ps) in s.args.iter().enumerate() {
        let root = crate::roots::param(ins.get(i).copied().unwrap_or(i));
        for &q in ps {
            em.facts.reads_at.push((n, q));
            em.facts.call_arg.push((n, q, root));
        }
        // A reference through an `Rc` handle depends on the handle: the
        // clause can move the handle of the site or give it a new value,
        // and that can free the object (W0312).
        for &q in s.deps.get(i).into_iter().flatten() {
            em.facts.call_arg.push((n, q, root));
        }
    }
    check_in_places(em, (n, out.clause), &s, args, &places)?;
    // A function value that the perform gives to the clause: the places of
    // its environment are an argument (O3-7, plan stage F16; a change of the
    // clause there is W0312, as for a call).
    for (i, a) in args.iter().enumerate() {
        if transfer::reach_fns(&mut em.cx(), body, st, a)?.is_empty() {
            continue;
        }
        let root = crate::roots::fn_arg(i);
        let mut refs: Vec<PlaceId> = transfer::operand(&mut em.cx(), body, st, a)?
            .flat()
            .refs
            .into_iter()
            .collect();
        refs.extend(transfer::reach_refs(&mut em.cx(), body, st, a)?);
        refs.sort();
        refs.dedup();
        for q in refs {
            em.facts.reads_at.push((n, q));
            em.facts.call_arg.push((n, q, root));
        }
    }
    let (_, cap_id) = ids(em, out.handler);
    em.facts.performs_at.push((n, cap_id));
    // A `once` operation gives its clause a `once` continuation: the clause
    // resumes the node at most once, also if another clause of the handler
    // can resume more than once (`performs_once_at`, `multi_at`, W0503).
    if once_op(em, out.handler, *op) {
        em.facts.performs_once_at.push((n, cap_id));
    }
    if nodes.may_abort {
        em.facts.may_abort.push(n);
    }
    // The value of the `handle` binds at the `AbortValue` node of the abort
    // to the handler: the value of the clause where it ends with no `resume`
    // (the frames of the handled body unwind after it, `docs/ir.md` 6.5).
    let own = super::frames::FIRST_HANDLER.saturating_add(out.handler.0);
    if let Some((_, av)) = nodes.values.iter().find(|(d, _)| *d == own) {
        bind_handle(em, *av, &out.after, out.handler, &out.landing)?;
    }
    let spared = spares(em, body, t);
    em.hx.runs.push(ClauseRun {
        node: n,
        handler: out.handler,
        clause: out.clause,
        post: false,
        args: s.args,
        helds: s.helds,
        deps: s.deps,
        at: body,
        spares: spared,
        ins,
        given: None,
        maker: false,
    });
    if let Some(r) = nodes.ret {
        // A `multi` resume gives the perform the values of the later
        // `resume`s too (plan stage F16).
        let mut value = out.value.clone();
        if let Some((_, v)) = em.hx.reentry.get(&(body, block)) {
            value.join(v);
        }
        bind_dest(em, r, &out.after, dest, &value)?;
    }
    Ok(())
}

/// The operation of clause `clause` in the program of the old lowering (an
/// effect of the IR has the index of its effect there).
fn op_def<'a>(em: &Em<'a>, clause: BodyId) -> Option<&'a crate::program::OpDef> {
    let Some(weft_ir::BodyKind::Clause(h, op)) = em.p.body(clause).map(|b| b.kind) else {
        return None;
    };
    let e = em.p.handlers.get(h.index())?.effect;
    em.sema.effects.get(e.index())?.ops.get(op.index())
}

/// The `in` place of each parameter of the operation of clause `clause`, if
/// it states one (R3RT7).
fn op_places(em: &Em<'_>, clause: BodyId) -> Vec<Option<crate::program::SigPlace>> {
    op_def(em, clause)
        .map(|o| o.places.clone())
        .unwrap_or_default()
}

/// The parameter whose root each of `n` parameters has: a parameter with an
/// `in` place has the root of the parameter of its place, as a parameter of
/// a function (ADR 0005).
fn in_roots(places: &[Option<crate::program::SigPlace>], n: usize) -> Vec<usize> {
    (0..n)
        .map(|i| {
            let mut j = i;
            for _ in 0..=n {
                match places.get(j).and_then(Option::as_ref).map(|sp| &sp.root) {
                    Some(crate::program::SigRoot::Param(k)) if *k != j => j = *k,
                    _ => break,
                }
            }
            j
        })
        .collect()
}

/// W0203 at the perform node `n` that runs clause `clause`: the argument of
/// a parameter with an `in` place points inside the place (`param_in`,
/// `arg_at`, R3RT7), as the checks of a call do
/// (`crate::analysis::apply::check_args`).
///
/// # Errors
///
/// The errors of α.
fn check_in_places(
    em: &mut Em<'_>,
    (n, clause): (NodeId, BodyId),
    s: &crate::analysis::apply::Sigma,
    args: &[weft_ir::Operand],
    places: &[Option<crate::program::SigPlace>],
) -> R {
    if places.iter().all(Option::is_none) {
        return Ok(());
    }
    let Some(op) = op_def(em, clause) else {
        return Ok(());
    };
    let mut sum = crate::analysis::Summary::default();
    for (i, sp) in places.iter().enumerate() {
        sum.params.push(crate::analysis::summary::ParamIface {
            name: op
                .param_names
                .get(i)
                .cloned()
                .unwrap_or_else(|| format!("parameter {i}")),
            root: crate::roots::param(i),
            in_place: sp.as_ref().map(crate::analysis::sig::sig_place),
        });
    }
    let at = em.facts.node(n).span;
    let spans: Vec<weft_facts::Span> = args
        .iter()
        .map(|a| super::templates::operand_span(em, a, at))
        .collect();
    let site = crate::analysis::apply::Site {
        body: em.body,
        callee: &op.name,
        spans,
        bases: vec![Vec::new(); args.len()],
    };
    crate::analysis::apply::check_args(&mut em.cx(), n, &sum, s, &site)
}

/// The handled bodies of the local handlers of the aborts of a terminator.
///
/// They are the handlers that each abort of terminator `t` of body `body`
/// goes to, if each abort goes to one (none if an abort can go past the
/// function, `super::frames`).
fn spares(em: &Em<'_>, body: BodyId, t: &TermKind) -> Option<Vec<BodyId>> {
    let ds = super::frames::destinations(em.p, em.tys, em.sums, body, t);
    let mut out = Vec::new();
    for d in ds {
        match d {
            super::frames::Dest::Handler { handler, .. } => {
                out.push(em.p.handlers.get(handler.index())?.handled);
            }
            super::frames::Dest::Past => return None,
        }
    }
    // The handler of a clause that resumes on each path is no destination
    // (plan stage F15), but the node still suspends the handled body: the
    // values inside it are not spared (ADR 0005).
    for h in super::frames::clause_handlers(em.p, em.tys, em.sums, body, t) {
        out.push(em.p.handlers.get(h.index())?.handled);
    }
    out.sort();
    out.dedup();
    Some(out)
}

/// The effects that the callee of call `t` has only in its row (issue #187,
/// `Summary::row_only`) and that a local handler handles.
///
/// The effect does not leave the function at the node, as for a perform
/// that the handler serves. But no clause runs there and the node does not
/// abort through it: the closure that performs it runs later, and its run
/// node runs the clause.
fn row_only_handled(em: &mut Em<'_>, nodes: &CallNodes, t: &TermKind) {
    let n = nodes.main;
    let TermKind::Call {
        caps: weft_ir::CapArgs::Lexical(env),
        ..
    } = t
    else {
        return;
    };
    let effects: Vec<String> = em
        .hx
        .row_only_at
        .iter()
        .filter(|(x, _)| *x == n)
        .map(|(_, e)| e.clone())
        .collect();
    for e in effects {
        let handled = matches!(
            super::frames::resolve(em.p, em.tys, *env, &e, true),
            super::frames::Dest::Handler { .. }
        );
        if handled {
            let at = |x: &NodeId| *x == n || Some(*x) == nodes.ret;
            em.facts.escapes_at.retain(|(x, f)| !at(x) || *f != e);
        }
    }
}

/// A call that runs clauses of local handlers (plan stages F14, F15).
///
/// Its `Main` node performs through the capability of each handler
/// (no `escapes_at` of the effect of the handler), and the code of each
/// clause before its resume points runs there ([`project`]). σ of a
/// parameter of a clause that can hold a reference is the places that the
/// call gives (`clause::given`: the callee frame root and what the
/// arguments reach); a change through it is no change of an argument of
/// the call (no `call_mut`: the callee gives the place, as it lends a place
/// to an operation of a caller).
pub fn call_clauses(em: &mut Em<'_>, nodes: &CallNodes, st: &State, t: &TermKind) -> R {
    let n = nodes.main;
    let body = em.body;
    let block = em.at.0;
    // The value of the `handle` binds at the `AbortValue` node of an abort
    // to its handler.
    let landings = clause::call_landings(&mut em.cx(), (body, block), st, t)?;
    for (h, v) in landings {
        if let Some((_, av)) = nodes
            .values
            .iter()
            .find(|(d, _)| *d == super::frames::FIRST_HANDLER.saturating_add(h.0))
        {
            bind_handle(em, *av, st, h, &v)?;
        }
    }
    // The callee can read through a reference that a clause gives back to
    // it (stage R0h, D3 form R): the places of `Handlers::back`. The
    // summary of a function has no reads of the places of its callers.
    let inst = crate::analysis::transfer::run_inst(body, block);
    if let Some(back) = em.hx.back.get(&inst) {
        for &q in back {
            em.facts.reads_at.push((n, q));
        }
    }
    row_only_handled(em, nodes, t);
    let hs = clause::run_handlers(&em.cx(), body, block, t);
    // Each abort of the call goes to a local handler: the abort does not
    // reach a value outside the handled bodies of these handlers, as for
    // a perform (ADR 0005). A call with no clause to run has no spare.
    let spared = if hs.is_empty() {
        None
    } else {
        spares(em, body, t)
    };
    // A node that a `multi` resume runs again (its `Copy` node goes on at
    // `Ret`): the callee runs again from the operation that resumed, and
    // the clauses of the other handlers that it reaches after that
    // operation run again too (stage R0d). The clauses also run at `Ret`.
    let rerun = em.hx.reentry.contains_key(&(body, block))
        || em.hx.dyn_rows.contains(&(body, block))
        || super::frames::row_multi(em.p, em.tys, em.sums, body, t);
    let gv = if hs.is_empty() {
        clause::Given::default()
    } else {
        clause::given(&mut em.cx(), body, block, st, t)?
    };
    let ops = super::frames::call_row_ops(em.p, em.tys, body, t);
    // The first nodes of the abort paths of the call, if an abort can also
    // go from `Ret` ([`ret_aborts`]): the call gets edges from `Ret` to
    // them.
    let mut ret_abort: Option<Vec<NodeId>> = None;
    // Each abort comes after the runs at `Ret`: the abort edges from `Main`
    // go.
    let mut only_ret = false;
    // The handlers with runs at `Ret`. A second one can run at `Ret` while
    // the state of the first one is the state after its run at `Main`: then
    // the abort edges from `Main` stay.
    let mut ret_runs = 0usize;
    let all_hs = hs.clone();
    after_runs(em, nodes, t, &hs);
    for h in hs {
        let (_, cap) = ids(em, h);
        // The effect of the handler does not leave the function there: the
        // local handler handles it (W0702, W0805).
        let effect =
            em.p.handlers
                .get(h.index())
                .and_then(|d| em.tys.effects().get(d.effect.index()))
                .map(|e| e.identity.clone());
        let effect_id = effect.clone();
        em.facts.performs_at.push((n, cap));
        // How many times the callee performs the effect
        // (`Handlers::perform_counts`, from its summary). With no count, it
        // can perform it zero times or more than once.
        let mut count = effect
            .as_ref()
            .and_then(|e| em.hx.perform_counts.get(&(n, e.clone())).cloned())
            .unwrap_or_default();
        // A run at `Ret` of a function value that the callee gets (its
        // summary applies there) performs the effect too: the call performs
        // it more than once, in an order that the counts do not know.
        if let Some(c) = nodes
            .ret
            .zip(effect.as_ref())
            .and_then(|(r, e)| em.hx.perform_counts.get(&(r, e.clone())))
        {
            count.add(c);
        }
        // A function value that the callee runs can perform the effect
        // through a capability that it captured. The summary of the callee
        // does not count that perform (hole hunt round 59).
        if em.hx.cap_active.contains(&(body, block, h)) {
            count.add(&clause::SiteCount::default());
        }
        // A node that is not a call of a function (a `join`, a wait) runs
        // the clause at most once: it gives one failure of a task.
        let call = matches!(t, TermKind::Call { .. });
        let once = count.once || !call;
        if let Some(e) = effect {
            // A handler with no clause for an operation passes it on (stage
            // R0d): to a caller (the effect leaves the function), or out of
            // the closure through a capture (the summary performs through
            // `Cap(k)`, `captured_calls`).
            let paths = clause::serving_paths(em.p, em.tys, h);
            let unit = super::alpha::unit_closure(em.p, body);
            for s in &paths {
                if let clause::Served::Capture(cb, k) = *s {
                    if Some(cb) == unit {
                        em.hx.cap_performs.push((n, k, e.clone()));
                    }
                }
            }
            // An operation that passes on, through the captures on the
            // way, to a caller: a `multi_at` row of the node stays a row of
            // the summary of the closure.
            if clause::serving_all(em.p, em.tys, h).1 {
                em.hx.cap_callers.push(n);
            }
            if !paths.contains(&clause::Served::Caller) {
                let at = |x: &NodeId| *x == n || Some(*x) == nodes.ret;
                em.facts.escapes_at.retain(|(x, f)| !at(x) || *f != e);
            }
        }
        // Only the clauses of the operations that the call can perform to
        // the handler run there (plan stage R0z P-OP).
        let clauses = clause::call_op_clauses(em.p, em.tys, h, ops.as_ref());
        // The counts are for the effect, not for the handler. An operation
        // with no clause here goes to a handler outside it: a perform of it
        // runs no clause of this handler. If the call can perform such an
        // operation, a count of performs is no count of runs here. The order
        // of the operations can still tell: if each operation that can be
        // first has a clause here, the first perform runs a clause here, so
        // the run at `Main` is sure and early. If each operation that can
        // follow has a clause here, each perform after the first runs a
        // clause here, so a callee that performs the effect two times runs
        // a clause at `Ret` too. Else the runs are not sure, not early and
        // not two.
        let served = |k: u32| clauses.iter().any(|&(op, _)| op.0 == k);
        let serves_all = match count.order.as_ref() {
            Some(o) => o.all().all(served),
            None => {
                em.p.handlers
                    .get(h.index())
                    .and_then(|d| em.tys.effects().get(d.effect.index()))
                    .and_then(|e| u32::try_from(e.ops.len()).ok())
                    .is_some_and(|k| (0..k).all(served))
            }
        };
        if !serves_all {
            let o = count.order.as_ref();
            if !o.is_some_and(|o| o.first.iter().all(|&k| served(k))) {
                count.sure = false;
                count.early = false;
            }
            if !o.is_some_and(|o| o.follow.iter().all(|&k| served(k))) {
                count.twice = false;
                count.twice_early = false;
            }
            // `twice_early` does not count a perform of the effect as an
            // abort: it holds only if a perform of each operation that
            // passes on cannot abort either ([`forwards_quiet`]).
            if !o.is_some_and(|o| {
                o.all()
                    .filter(|&k| !served(k))
                    .all(|k| forwards_quiet(em, h, &all_hs, k))
            }) {
                count.twice_early = false;
            }
        }
        // A clause that can end with no resume ends the call: the abort to
        // the handler comes after the other runs at the node.
        if clauses.iter().any(|&(_, c)| clause::lands(em.p, c)) {
            if let Some(&(_, av)) = nodes
                .values
                .iter()
                .find(|(d, _)| *d == super::frames::FIRST_HANDLER.saturating_add(h.0))
            {
                em.hx.land_uses.insert((n, h), av);
            }
        }
        // A callee that can perform the effect more than once runs the
        // clauses again: the clauses also run at `Ret`, after the first
        // run. A callee that can perform it zero times runs no clause on a
        // path: the node has a run that does not touch the values of the
        // site (`project`). A run at `Ret` can be no run too.
        let rerun = rerun && !clause::multi_twice(em.p, h);
        let again = nodes.ret.filter(|_| rerun || !once);
        if let Some(r) = again.filter(|_| !rerun) {
            em.hx.repeat_runs.insert((r, h));
        }
        // The nodes where a run of the handler can be no run. Only a node
        // where a clause of the handler runs gets the entry (after the
        // runs): a handler with no run at a node adds no path there.
        let mut maybe: Vec<NodeId> = Vec::new();
        if !count.sure {
            maybe.push(n);
        }
        // A callee that performs the effect two times on each path that
        // returns runs a clause at `Ret` each time.
        if let Some(r) = nodes.ret.filter(|_| !(once || count.twice && call)) {
            maybe.push(r);
        }
        // The order of the operations (track P): the first run (at `Main`)
        // is of an operation that can be first or lead, the run at `Ret` is
        // of an operation that follows. With a `multi` resume or a re-entry
        // each clause runs at each node. So does each clause if the order
        // does not have the operation of a clause: the call can perform it
        // in another way (such as a function value that it runs). A callee that can abort leaves the
        // call after the run at `Main` (`nodes::abort_phases`): that state
        // can be after each operation, so a clause can run at `Main` for the
        // abort too.
        let order = count.order.as_ref().filter(|o| {
            call && !rerun && clauses.iter().all(|&(op, _)| o.all().any(|k| k == op.0))
        });
        let aborts = (nodes.may_abort || !nodes.aborts.is_empty())
            && aborts_after_run(em, h, effect_id.as_deref(), &count, &clauses);
        // An abort that goes past the function only finishes the values
        // that are live. A clause that cannot abort and does not give a new
        // value to a value of the site that the abort cannot finish
        // (`writes_site`) changes nothing that the abort checks: with no
        // run of it at `Main`, the abort finishes more values or other
        // values that it can finish. So it need not run at `Main` for the
        // abort.
        let past = aborts
            && super::frames::destinations(em.p, em.tys, em.sums, body, t)
                .iter()
                .all(|d| matches!(d, super::frames::Dest::Past));
        // An abort after the runs at `Ret` goes from `Ret` too
        // ([`ret_aborts`]): a clause of an operation that only follows then
        // need not run at `Main` for the abort.
        let to = if aborts
            && again.is_some()
            && (past_only(em, t)
                || count.twice_early && order.is_some_and(|o| !follow_binds(em.p, o, &clauses)))
        {
            order.and_then(|_| ret_aborts(em, nodes, t, h, &all_hs, &clauses))
        } else {
            None
        };
        let from_ret = to.is_some();
        if to.is_some() {
            ret_abort = to;
        }
        only_ret |= from_ret && count.twice_early;
        let follows_only = |op: weft_ir::OpIdx| {
            order.is_some_and(|o| !o.first.contains(&op.0) && !o.lead.contains(&op.0))
        };
        let for_abort: BTreeSet<BodyId> = clauses
            .iter()
            .filter(|&&(op, _)| !(from_ret && follows_only(op)))
            .map(|&(_, c)| c)
            .filter(|&c| aborts && !(past && !writes_site(em.p, c) && !clause_may_abort(em, c)))
            .collect();
        // A clause of the handler runs at `Main` on each path before each
        // abort of the callee: a run of another handler there (such as the
        // clause of a local `Fail` handler that the abort runs) comes after
        // it (`split_moves`).
        if call
            && !rerun
            && count.sure
            && count.early
            && !clauses.iter().any(|&(_, c)| clause_may_abort(em, c))
        {
            em.hx.certain_runs.insert((n, h));
        }
        // The callee can abort before it performs the effect: on that
        // abort no clause of the handler ran.
        if (nodes.may_abort || !nodes.aborts.is_empty()) && !(count.sure && count.early) {
            em.hx.early_aborts.insert((n, h));
        }
        let runs_at = |(op, c): (weft_ir::OpIdx, BodyId), at: NodeId| {
            order.is_none_or(|o| {
                if at == n {
                    o.first.contains(&op.0) || o.lead.contains(&op.0) || for_abort.contains(&c)
                } else {
                    o.follow.contains(&op.0)
                }
            })
        };
        // A run at `Main` of an operation that cannot be first, and that
        // runs at `Ret` too, comes after a run of an operation of `first`
        // (`Handlers::later_runs`). `project` reads it only for a certain
        // handler, which serves each operation of the call.
        let later = |op: weft_ir::OpIdx| {
            again.is_some()
                && order.is_some_and(|o| !o.first.contains(&op.0) && o.follow.contains(&op.0))
        };
        let mut ran_at_ret = false;
        for (op, clause) in clauses {
            if later(op) && runs_at((op, clause), n) {
                em.hx.later_runs.insert((n, h, clause));
            }
            let (args, deps) = gv.sigma(em.p, em.tys, clause);
            for at_node in std::iter::once(n)
                .chain(again)
                .filter(|&x| runs_at((op, clause), x))
            {
                ran_at_ret |= at_node != n;
                em.hx.runs.push(ClauseRun {
                    node: at_node,
                    handler: h,
                    clause,
                    post: false,
                    helds: args.clone(),
                    args: args.clone(),
                    deps: deps.clone(),
                    at: body,
                    // Only at the call node: the abort edges of a later node
                    // that runs the clause again are not in `spares`.
                    spares: spared.clone().filter(|_| at_node == n),
                    ins: Vec::new(),
                    given: Some(gv.roots.clone()),
                    maker: false,
                });
                if maybe.contains(&at_node) {
                    em.hx.maybe_runs.insert((at_node, h));
                }
            }
        }
        // A handler with no clause that runs at `Ret` (each of its
        // operations can only be first) has no run there.
        ret_runs += usize::from(ran_at_ret);
    }
    if let Some(to) = ret_abort {
        if abort_edges_from_ret(em, nodes, &to, only_ret && ret_runs == 1) {
            em.hx.ret_aborts.insert(n);
        }
    }
    // After the local handlers: an operation that one of them passes on out
    // of the closure is a perform through a capture (stage R0d).
    captured_calls(em, nodes, st, t)
}

/// The pairs of `Handlers::after_runs` for the call `t` that runs the
/// clauses of the handlers `hs`. A node that is not a call runs at most one
/// clause.
fn after_runs(em: &mut Em<'_>, nodes: &CallNodes, t: &TermKind, hs: &[HandlerId]) {
    if hs.len() < 2 || !matches!(t, TermKind::Call { .. }) {
        return;
    }
    let n = nodes.main;
    let (body, block) = (em.body, em.at.0);
    // The effect of a handler with its count at `Main`. `None`: the order
    // is not known (also if a run at `Ret` performs the effect, or a function
    // value that the callee runs performs it through a captured capability).
    let counts: Vec<_> = hs
        .iter()
        .map(|&h| {
            if em.hx.cap_active.contains(&(body, block, h)) {
                return None;
            }
            let d = em.p.handlers.get(h.index())?;
            let e = &em.tys.effects().get(d.effect.index())?.identity;
            let at = |x: NodeId| em.hx.perform_counts.get(&(x, e.clone()));
            if nodes.ret.is_some_and(|r| at(r).is_some()) {
                return None;
            }
            Some((e.clone(), at(n)?.clone()))
        })
        .collect();
    let next: Vec<NodeId> = nodes
        .ret
        .into_iter()
        .chain(nodes.values.iter().map(|x| x.1))
        .collect();
    for (&g, a) in hs.iter().zip(&counts) {
        for (&h, b) in hs.iter().zip(&counts).filter(|(&h, _)| h != g) {
            let after = match (a, b) {
                // Two handlers of one effect (one passes operations on).
                (Some((e, c)), Some((f, _))) if e == f => !c.once,
                (Some((_, c)), Some((f, d))) => c.can_precede(f, d),
                _ => true,
            };
            if after {
                em.hx.after_runs.insert((n, g, h), next.clone());
            }
        }
    }
}

/// The first nodes of the abort paths of the call, if an abort of the call
/// can go from its `Ret` node, after the runs of the clauses of handler `h`
/// there (track P).
///
/// The runs at `Main` are of an operation that can be first, the runs at
/// `Ret` are of an operation that follows. The state of an abort after a
/// run that follows is the state at `Ret`. An edge from `Ret` to the abort
/// path gives the abort that state. Then the clauses of the operations that
/// only follow need not run at `Main` for the abort. These conditions make
/// the edge safe:
///
/// - The callee aborts, not a clause: each clause of `h` resumes on each
///   path and cannot abort.
/// - The `Main` node goes to `Ret` with no node between them (no task).
/// - The result of the call is a plain value: its binding at `Ret` on the
///   abort path changes nothing that a rule of an abort reads.
/// - Each clause of each other handler `hs` that runs at the node touches no
///   value of the site. Such a run is at `Main`, but it can come after the
///   runs at `Ret` (the clause of a local `Fail` handler that the abort
///   runs).
/// - `Main` has an abort edge (to an `AbortValue` or a `FrameEnd` node).
fn ret_aborts(
    em: &Em<'_>,
    nodes: &CallNodes,
    t: &TermKind,
    h: HandlerId,
    hs: &[HandlerId],
    clauses: &[(weft_ir::OpIdx, BodyId)],
) -> Option<Vec<NodeId>> {
    let ret = nodes.ret?;
    let resumes = em.p.handlers.get(h.index()).is_some_and(|d| {
        d.clauses
            .iter()
            .all(|&(_, c)| !clause::lands(em.p, c) && !clause_may_abort(em, c))
    });
    let plain = t.dest().is_some_and(|q| {
        q.proj.is_empty()
            && em
                .p
                .body(em.body)
                .and_then(|b| b.local(q.local))
                .is_some_and(|d| {
                    let x = d.props;
                    x.copy && !x.linear && !x.holds_refs && !x.callable && !x.generic
                })
    });
    let others = hs.iter().filter(|&&o| o != h).all(|&o| {
        em.p.handlers
            .get(o.index())
            .is_some_and(|d| d.clauses.iter().all(|&(_, c)| site_free(em.p, c)))
    });
    if !(resumes && !clauses.is_empty() && plain && others) {
        return None;
    }
    // One pass over the edges: the edge to `Ret`, and the abort edges.
    let path = |b: NodeId| nodes.aborts.contains(&b) || nodes.values.iter().any(|&(_, v)| v == b);
    let mut next = false;
    let mut to = Vec::new();
    for &(a, b) in &em.facts.cfg_edge {
        if a != nodes.main {
            continue;
        }
        next |= b == ret;
        if path(b) && !to.contains(&b) {
            to.push(b);
        }
    }
    (next && !to.is_empty()).then_some(to)
}

/// True if a perform of operation `k` of the effect of handler `h` at a
/// call that runs the clauses of handlers `hs` cannot abort, where `h` has
/// no clause of `k`: a handler of `hs` outside `h` has a clause of `k`, and
/// each such clause resumes on each path and cannot abort. With no such
/// handler, the operation goes to a caller.
fn forwards_quiet(em: &Em<'_>, h: HandlerId, hs: &[HandlerId], k: u32) -> bool {
    let Some(effect) = em.p.handlers.get(h.index()).map(|d| d.effect) else {
        return false;
    };
    let clauses: Vec<BodyId> = hs
        .iter()
        .filter(|&&g| g != h)
        .filter_map(|g| em.p.handlers.get(g.index()))
        .filter(|d| d.effect == effect)
        .flat_map(|d| {
            d.clauses
                .iter()
                .filter(|(op, _)| op.0 == k)
                .map(|&(_, c)| c)
        })
        .collect();
    !clauses.is_empty()
        && clauses
            .iter()
            .all(|&c| !clause::lands(em.p, c) && !clause_may_abort(em, c))
}

/// True if each abort of call `t` goes past the function.
fn past_only(em: &Em<'_>, t: &TermKind) -> bool {
    super::frames::destinations(em.p, em.tys, em.sums, em.body, t)
        .iter()
        .all(|d| matches!(d, super::frames::Dest::Past))
}

/// True if a clause of an operation that follows (it runs at `Ret`) can
/// give a value of the site a new value that can have a linear part (an
/// assignment to an upvar of a value that moves in), and a clause of an
/// operation that can be first or lead (it runs at `Main`) can touch that
/// value too (an upvar of the same local).
///
/// An abort from `Ret` that a local handler stops ([`ret_aborts`]) then
/// keeps a value of the site that the handled body changes at `Main` and
/// binds at `Ret`. The mirror of the effects model (`eff_embed`) has no
/// slot for such a value (a value of the site that a stopped abort
/// keeps): the body would have no proof. The checker keeps the less
/// precise facts there.
fn follow_binds(
    p: &Program,
    o: &crate::analysis::summary::OpOrder,
    clauses: &[(weft_ir::OpIdx, BodyId)],
) -> bool {
    let upvar = |b: &weft_ir::Body, l: weft_ir::LocalId| match b.local(l).map(|d| d.kind) {
        Some(weft_ir::LocalKind::Upvar(x)) => Some(x),
        _ => None,
    };
    let touched: BTreeSet<weft_ir::LocalId> = clauses
        .iter()
        .filter(|&&(op, _)| o.first.contains(&op.0) || o.lead.contains(&op.0))
        .filter_map(|&(_, c)| p.body(c))
        .flat_map(|b| {
            b.locals.iter().filter_map(|d| match d.kind {
                weft_ir::LocalKind::Upvar(x) => Some(x),
                _ => None,
            })
        })
        .collect();
    clauses
        .iter()
        .filter(|&&(op, _)| o.follow.contains(&op.0))
        .any(|&(_, c)| {
            p.body(c).is_none_or(|b| {
                b.blocks.iter().filter(|blk| !blk.cleanup).any(|blk| {
                    blk.stmts.iter().any(|st| match &st.kind {
                        weft_ir::StmtKind::Assign(q, rv) => {
                            upvar(b, q.local).is_some_and(|x| touched.contains(&x))
                                && moves_in(b, rv, 4)
                        }
                        _ => false,
                    })
                })
            })
        })
}

/// True if right side `rv` of body `b` moves a value in: only such a value
/// can have a linear part (a copy or a constant has none). A move of a
/// temporary looks at what the body assigns to it (`depth` steps): a
/// temporary that only gets values that move nothing in moves nothing in.
/// A temporary that a terminator binds (the result of a call) can have a
/// linear part.
fn moves_in(b: &weft_ir::Body, rv: &weft_ir::Rvalue, depth: u32) -> bool {
    use weft_ir::{Operand, Rvalue};
    let mv = |o: &Operand| match o {
        Operand::Move(q) => {
            let temp = q.proj.is_empty()
                && b.local(q.local)
                    .is_some_and(|d| matches!(d.kind, weft_ir::LocalKind::Temp(_)));
            if !temp || depth == 0 {
                return true;
            }
            let by_term = b
                .blocks
                .iter()
                .any(|blk| blk.term.kind.dest().is_some_and(|d| d.local == q.local));
            by_term
                || b.blocks.iter().any(|blk| {
                    blk.stmts.iter().any(|st| match &st.kind {
                        weft_ir::StmtKind::Assign(d, r) if d.local == q.local => {
                            moves_in(b, r, depth - 1)
                        }
                        _ => false,
                    })
                })
        }
        _ => false,
    };
    match rv {
        Rvalue::Use(o) | Rvalue::Unary(_, _, o) => mv(o),
        Rvalue::Binary(_, _, a, b) | Rvalue::Iter(weft_ir::IterSource::Range(a, b)) => {
            mv(a) || mv(b)
        }
        Rvalue::Aggregate(_, os) | Rvalue::Concat(os) => os.iter().any(mv),
        Rvalue::Ref(_)
        | Rvalue::Len(_)
        | Rvalue::Discriminant(_)
        | Rvalue::ClosureIs(..)
        | Rvalue::Iter(weft_ir::IterSource::Elems(_)) => false,
    }
}

/// True if clause body `cb` touches no value of the site: it has no upvar
/// and no closure environment, and no body in it (a `handle`, a `scope`, a
/// task, a closure).
fn site_free(p: &Program, cb: BodyId) -> bool {
    let Some(b) = p.body(cb) else {
        return false;
    };
    let locals = b.locals.iter().all(|d| {
        !matches!(
            d.kind,
            weft_ir::LocalKind::Upvar(_) | weft_ir::LocalKind::Env | weft_ir::LocalKind::CopyEnv(_)
        )
    });
    let terms = b.blocks.iter().filter(|blk| !blk.cleanup).all(|blk| {
        matches!(
            blk.term.kind,
            TermKind::Goto(_)
                | TermKind::Switch { .. }
                | TermKind::Return
                | TermKind::Unreachable
                | TermKind::Resume { .. }
                | TermKind::Call {
                    callee: weft_ir::Callee::Fn(..),
                    ..
                }
        )
    });
    let stmts = b.blocks.iter().all(|blk| {
        blk.stmts.iter().all(|st| {
            !matches!(
                st.kind,
                weft_ir::StmtKind::Assign(
                    _,
                    weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(_), _)
                )
            )
        })
    });
    locals && terms && stmts
}

/// Adds an edge from the `Ret` node of a call to each first node `to` of
/// the path of an abort ([`ret_aborts`]). With `only` true, the edges from
/// `Main` to these nodes go: the callee performs the effect of a handler
/// two times on each path before it can abort
/// (`Summary::perform_twice_early`), so each abort comes after a run at
/// `Main` and a run at `Ret`, and `Ret` is the node that can abort. The
/// result is true if the edges from `Main` went.
fn abort_edges_from_ret(em: &mut Em<'_>, nodes: &CallNodes, to: &[NodeId], only: bool) -> bool {
    let Some(ret) = nodes.ret else {
        return false;
    };
    em.facts.cfg_edge.extend(to.iter().map(|&b| (ret, b)));
    // The abort comes after the runs at `Ret`: `Ret` is the node that can
    // abort, not `Main` (`abort_unhandled` reads the state there).
    if only {
        em.facts
            .cfg_edge
            .retain(|&(a, b)| a != nodes.main || !to.contains(&b));
        if !em.facts.may_abort.contains(&ret) {
            em.facts.may_abort.push(ret);
        }
        em.facts.may_abort.retain(|&x| x != nodes.main);
        return true;
    }
    false
}

/// True if a call node with the count `count` of the effect `effect` of
/// handler `h` can abort after a run of a clause of `clauses` (track P).
///
/// The callee can abort in a way other than a perform of `effect`, or
/// through a perform of `effect` if a clause of `h` can end with no resume
/// (`lands`). The code of a clause can abort too: a terminator of the
/// clause body other than a branch, a `resume` or a `Return`, or a call of
/// a function whose summary has an abort.
fn aborts_after_run(
    em: &Em<'_>,
    h: HandlerId,
    effect: Option<&str>,
    count: &clause::SiteCount,
    clauses: &[(weft_ir::OpIdx, BodyId)],
) -> bool {
    let Some(d) = em.p.handlers.get(h.index()) else {
        return true;
    };
    let resumes = d.clauses.iter().all(|&(_, c)| !clause::lands(em.p, c));
    let callee = count
        .abort_by
        .as_ref()
        .is_none_or(|by| by.iter().any(|f| Some(f.as_str()) != effect || !resumes));
    callee || clauses.iter().any(|&(_, c)| clause_may_abort(em, c))
}

/// True if clause body `cb` can give a value of the site (an upvar local)
/// that an abort cannot finish a new value or a change: an assignment to it
/// or into it, a reference to it, a terminator that writes it, or a body
/// inside the clause (a `handle`, a `scope`, a task).
///
/// An abort can finish a value with no linear part, or a linear value with
/// `on abort`. A function value, a value of a generic type and a field of a
/// closure environment count as values that it cannot finish.
fn writes_site(p: &Program, cb: BodyId) -> bool {
    let Some(b) = p.body(cb) else {
        return true;
    };
    let site = |q: &weft_ir::Place| {
        b.local(q.local).is_none_or(|d| match d.kind {
            weft_ir::LocalKind::Upvar(_) => {
                (d.props.linear && !d.props.on_abort) || d.props.callable || d.props.generic
            }
            weft_ir::LocalKind::Env | weft_ir::LocalKind::CopyEnv(_) => true,
            _ => false,
        })
    };
    b.blocks.iter().filter(|blk| !blk.cleanup).any(|blk| {
        let stmts = blk.stmts.iter().any(|st| match &st.kind {
            weft_ir::StmtKind::Assign(q, rv) => {
                site(q) || matches!(rv, weft_ir::Rvalue::Ref(r) if site(r))
            }
            weft_ir::StmtKind::Drop(q) | weft_ir::StmtKind::Uninit(q) => site(q),
            _ => false,
        });
        let term = match &blk.term.kind {
            TermKind::Goto(_)
            | TermKind::Switch { .. }
            | TermKind::Return
            | TermKind::Unreachable
            | TermKind::Call { .. }
            | TermKind::Perform { .. }
            | TermKind::Resume { .. } => blk.term.kind.dest().is_some_and(site),
            _ => true,
        };
        stmts || term
    })
}

/// True if the code of clause body `cb` can abort: a terminator other
/// than a branch, a `resume` or a `Return`, or a call of a function whose
/// summary has an abort (or no summary).
fn clause_may_abort(em: &Em<'_>, cb: BodyId) -> bool {
    let Some(b) = em.p.body(cb) else {
        return true;
    };
    // A cleanup block runs only on an abort.
    b.blocks
        .iter()
        .filter(|blk| !blk.cleanup)
        .any(|blk| match &blk.term.kind {
            TermKind::Goto(_)
            | TermKind::Switch { .. }
            | TermKind::Return
            | TermKind::Unreachable
            | TermKind::Resume { .. } => false,
            TermKind::Call {
                callee: weft_ir::Callee::Fn(g, _),
                ..
            } => em.sums.get(*g).map_or(true, |s| !s.aborts.is_empty()),
            _ => true,
        })
}

/// A call in a closure body whose effect goes to a capability that the
/// closure captures (plan stage F17.2, FP-W0805-FNVAL and D-FNVAL-ROW).
///
/// The call gets the capability of an effect of its row from the
/// environment of the closure: the operation goes to the handler of the
/// captured capability, as a perform through the capability does
/// (`templates::perform`). The effect does not leave the function (no
/// `escapes_at`), the summary of the closure performs through the capture,
/// and the node runs the code of each clause of the handler before its
/// resume points.
fn captured_calls(em: &mut Em<'_>, nodes: &CallNodes, st: &State, t: &TermKind) -> R {
    let TermKind::Call {
        caps: weft_ir::CapArgs::Lexical(env),
        ..
    } = t
    else {
        return Ok(());
    };
    let p = em.p;
    let body = em.body;
    // A call in a handled body or a clause inside the closure body runs
    // with the environment of the closure too (stage R0d).
    let Some(cb) = super::alpha::unit_closure(p, body) else {
        return Ok(());
    };
    let Some((c, _)) = p.closure_of(cb) else {
        return Ok(());
    };
    let Some(own) = p.body(cb).map(|b| b.cap_env) else {
        return Ok(());
    };
    let n = nodes.main;
    let at = |x: &NodeId| *x == n || Some(*x) == nodes.ret;
    let mut effects: Vec<String> = em
        .facts
        .escapes_at
        .iter()
        .filter(|(x, _)| at(x))
        .map(|(_, e)| e.clone())
        .collect();
    effects.sort();
    effects.dedup();
    let mut hs: Vec<HandlerId> = Vec::new();
    for e in effects {
        let Some((id, q)) = super::frames::adding_env(p, em.tys, *env, &e) else {
            continue;
        };
        if id != own {
            continue;
        }
        let Some((k, _)) = clause::captured_cap(p, em.tys, cb, &q) else {
            continue;
        };
        let Some(h) = clause::capture_handler(p, c, k) else {
            continue;
        };
        // A handler that passes an operation on: the handler that serves it
        // runs its clause too, and an operation that no local handler
        // serves leaves the function (stage R0d).
        let (all, caller) = clause::serving_all(p, em.tys, h);
        if caller {
            em.hx.cap_callers.push(n);
        } else {
            em.facts.escapes_at.retain(|(x, f)| !at(x) || *f != e);
        }
        // The runs of the function values are at `Ret`, and the perform is at
        // `Main`: what the runs give counts for the perform.
        let given = em.hx.cap_given.iter().filter(|(x, _)| at(x));
        let given: Vec<_> = given.map(|&(_, q)| (n, q)).collect();
        em.hx.cap_given.extend(given);
        em.hx.cap_performs.push((n, k, e));
        hs.extend(all);
    }
    // A run of a closure that the closure body made and that performs
    // through a capture of a capture of the closure body (stage R0d,
    // `apply::main`, at `Main` or at `Ret` for a late run of a callee): the
    // node runs the clauses of the handler of that capture.
    let again: Vec<(NodeId, u32)> = em
        .hx
        .cap_performs
        .iter()
        .filter(|(x, _, _)| at(x))
        .map(|(x, j, _)| (*x, *j))
        .collect();
    for (x, j) in again {
        if let Some(h) = clause::capture_handler(p, c, j) {
            // The handler can pass an operation on to a caller here too
            // (hole hunt round 25).
            let (all, caller) = clause::serving_all(p, em.tys, h);
            if caller {
                em.hx.cap_callers.push(x);
            }
            hs.extend(all);
        }
    }
    // A capture of a capability of the maker (plan stage R0z Z8, part c):
    // the runs of the clauses are `maker` runs (R-DEAD, `starts`).
    let maker = em.hx.maker_cap_nodes.iter().any(at);
    hs.sort();
    hs.dedup();
    if hs.is_empty() {
        return Ok(());
    }
    let block = em.at.0;
    let gv = clause::given(&mut em.cx(), body, block, st, t)?;
    // A node that a `multi` resume runs again: the clauses run at `Ret` too
    // (stage R0d, as in [`call_clauses`]).
    let rerun = em.hx.reentry.contains_key(&(body, block))
        || em.hx.dyn_rows.contains(&(body, block))
        || super::frames::row_multi(p, em.tys, em.sums, body, t);
    for h in hs {
        let (_, cap) = ids(em, h);
        em.facts.performs_at.push((n, cap));
        // The facts of a closure body have an id of their own for the handler
        // of a captured capability. Its clause can resume more than once here
        // too: a run of another closure of the handled body, which performs
        // the operation, runs the rest of this body again (W0503, hole hunt
        // round 72).
        if clause::multi_twice(p, h) {
            if !em.facts.clause_multi.contains(&cap) {
                em.facts.clause_multi.push(cap);
            }
            if matches!(t, TermKind::Perform { op, .. } if once_op(em, h, *op)) {
                em.facts.performs_once_at.push((n, cap));
            }
        }
        let clauses: Vec<BodyId> = p
            .handlers
            .get(h.index())
            .map(|d| d.clauses.iter().map(|(_, c)| *c).collect())
            .unwrap_or_default();
        let again = nodes.ret.filter(|_| rerun && !clause::multi_twice(p, h));
        for clause in clauses {
            let (args, deps) = gv.sigma(p, em.tys, clause);
            for node in std::iter::once(n).chain(again) {
                em.hx.runs.push(ClauseRun {
                    node,
                    handler: h,
                    clause,
                    post: false,
                    helds: args.clone(),
                    args: args.clone(),
                    deps: deps.clone(),
                    at: body,
                    spares: None,
                    ins: Vec::new(),
                    given: Some(gv.roots.clone()),
                    maker,
                });
            }
        }
    }
    Ok(())
}

/// For each block of body `body`: the locals that a path from the entry to
/// the terminator of the block can assign, one bit for each local (plan
/// stage F15). The sets are computed once for each body
/// (`Handlers::assigned`).
fn assigned<'h>(p: &Program, hx: &'h mut Handlers, body: BodyId) -> &'h [Vec<u64>] {
    let Some(b) = p.body(body) else {
        return &[];
    };
    let words = b.locals.len().div_ceil(64);
    let sets = hx.assigned.entry(body).or_insert_with(|| {
        let set = |v: &mut [u64], l: weft_ir::LocalId| {
            if let Some(w) = v.get_mut(l.index() / 64) {
                *w |= 1u64 << (l.index() % 64);
            }
        };
        // The locals that each block assigns before its terminator, and
        // what its terminator gives to its normal successors.
        let mut own: Vec<Vec<u64>> = vec![vec![0; words]; b.blocks.len()];
        let mut out_term: Vec<Vec<u64>> = vec![vec![0; words]; b.blocks.len()];
        for (i, blk) in b.blocks.iter().enumerate() {
            for st in &blk.stmts {
                if let weft_ir::StmtKind::Assign(q, _) = &st.kind {
                    if let Some(v) = own.get_mut(i) {
                        set(v, q.local);
                    }
                }
            }
            let dest = match &blk.term.kind {
                TermKind::Call { dest, .. }
                | TermKind::Perform { dest, .. }
                | TermKind::Resume { dest, .. }
                | TermKind::Handle { dest, .. }
                | TermKind::IterNext { dest, .. } => Some(dest.local),
                _ => None,
            };
            if let (Some(l), Some(v)) = (dest, out_term.get_mut(i)) {
                set(v, l);
            }
        }
        // A forward may analysis: the set at the terminator of a block is
        // the join of the sets of its predecessors and its own statements.
        // The first block comes first from the stack: a block in the
        // reverse order went to each of its successors again for each
        // block before it (a quadratic number of steps on a long chain).
        let mut at: Vec<Vec<u64>> = own.clone();
        let mut work: Vec<usize> = (0..b.blocks.len()).rev().collect();
        while let Some(i) = work.pop() {
            let Some(blk) = b.blocks.get(i) else {
                continue;
            };
            let mut give = at.get(i).cloned().unwrap_or_default();
            for (g, t) in give.iter_mut().zip(out_term.get(i).into_iter().flatten()) {
                *g |= *t;
            }
            for s in blk.term.kind.successors() {
                let Some(dst) = at.get_mut(s.index()) else {
                    continue;
                };
                let mut grew = false;
                for (d, g) in dst.iter_mut().zip(&give) {
                    let n = *d | *g;
                    grew |= n != *d;
                    *d = n;
                }
                if grew {
                    work.push(s.index());
                }
            }
        }
        at
    });
    sets
}

/// The locals that bind at the `AbortValue` nodes of an abort.
///
/// `values` are the `AbortValue` nodes of the terminator of block `block` of
/// the body of `em` (an abort to a local handler, plan stage F15): each local
/// of the body that no path to the terminator assigns holds no reference
/// on the abort path, so it binds there (`rebound_at`). A closure that
/// the handled body made on another path can run after the `Landing`, and
/// the analysis joins its value with the values of the other paths
/// (`s5r/p/scale400.wf`): its use of a captured local is no use of an old
/// reference. Only a local that a closure captures (`Kept`, `ByRef`) and
/// that can hold a reference.
pub fn unbound_at_aborts(em: &mut Em<'_>, block: BlockId, values: &[(u32, NodeId)]) {
    if values.is_empty() {
        return;
    }
    let body = em.body;
    let p = em.p;
    // The variables of the locals that a closure captures and that can hold
    // a reference, once for each body (`clause::captured_locals` reads each
    // closure of the program).
    if !em.hx.unbound_vars.contains_key(&body) {
        let vars: Vec<(weft_ir::LocalId, VarId)> = clause::captured_locals(p, body)
            .into_iter()
            .filter(|k| k.0 == body)
            .filter_map(|k| {
                // Only a local that can hold a reference: it gets no linear
                // part there (`empty_at`).
                let refs = p
                    .body(body)
                    .and_then(|b| b.local(k.1))
                    .is_some_and(|d| d.props.holds_refs || crate::props::ir_has_fns(em.tys, d.ty));
                let v = em.vars.get(&VarKey::S(body, k.1)).filter(|_| refs)?;
                Some((k.1, v))
            })
            .collect();
        em.hx.unbound_vars.insert(body, vars);
    }
    let Some(vars) = em.hx.unbound_vars.get(&body).cloned() else {
        return;
    };
    if vars.is_empty() {
        return;
    }
    let Some(set) = assigned(p, em.hx, body).get(block.index()).cloned() else {
        return;
    };
    let free = |l: weft_ir::LocalId| {
        set.get(l.index() / 64)
            .is_some_and(|w| w & (1u64 << (l.index() % 64)) == 0)
    };
    for (_, v) in vars.into_iter().filter(|&(l, _)| free(l)) {
        for &(_, n) in values {
            em.facts.rebound_at.push((v, n));
            em.facts.empty_at.push((v, n));
        }
    }
}

/// The value `v` of the `handle` of handler `h` binds to its destination at
/// node `n` (the `AbortValue` node of an abort to the handler, plan stage
/// F15 in its first form), in the state `st`.
///
/// # Errors
///
/// The errors of α.
fn bind_handle(em: &mut Em<'_>, n: NodeId, st: &State, h: HandlerId, v: &Tree) -> R {
    let Some(site) = em.p.handlers.get(h.index()).map(|d| d.site) else {
        return Ok(());
    };
    let dest = em.p.body(site).and_then(|b| {
        b.blocks.iter().find_map(|blk| match &blk.term.kind {
            TermKind::Handle { handler, dest, .. } if *handler == h && !blk.cleanup => {
                Some(dest.clone())
            }
            _ => None,
        })
    });
    let Some(dest) = dest else {
        return Ok(());
    };
    let saved = em.body;
    em.body = site;
    let r = bind_dest(em, n, st, &dest, v);
    em.body = saved;
    r
}

/// A `Resume` of a clause (`docs/ir.md` 6.4, plan stage F14): its nodes
/// `Main` and `Ret`.
///
/// - `Main`: the operand; a use of the continuation, and its move for a
///   `once` continuation (W0501); `resumes_at` of the capability;
///   `may_abort`; the rest of the handled body ([`project`]).
/// - `Ret`: the value of the handled body (or of a clause that resumed)
///   binds to `dest`.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a continuation that the fact generator
/// does not know (in a closure, or in a body inside the clause), and the
/// errors of α.
pub fn resume(em: &mut Em<'_>, nodes: &CallNodes, st: &State, t: &TermKind) -> R {
    let TermKind::Resume {
        kont, arg, dest, ..
    } = t
    else {
        return Err(AlphaError::BadPlace("not a resume".to_string()));
    };
    let body = em.body;
    // A `resume` of the clause body, or of a scope body of the clause
    // through scope bodies only (plan stage R0z Z5).
    let own = clause::resume_point(em.p, body, kont);
    let Some((h, cb, multi)) = own else {
        // A continuation in a closure or in a body inside the clause (stage
        // R0g): the facts do not model the resume point
        // (`clause::KONT_CAPTURED`). The node moves its argument and uses
        // the continuation, and its result is a plain value.
        clause::note_kont_pending(em.p, body);
        let n = nodes.main;
        operand_moves(em, n, st, arg, false, true)?;
        operand_moves(
            em,
            n,
            st,
            &weft_ir::Operand::Copy(kont.clone()),
            false,
            false,
        )?;
        if nodes.may_abort {
            em.facts.may_abort.push(n);
        }
        if let Some(r) = nodes.ret {
            bind_dest(
                em,
                r,
                st,
                dest,
                &Tree::leaf(crate::analysis::AbsVal::plain()),
            )?;
        }
        return Ok(());
    };
    let n = nodes.main;
    // W0705 (ADR 0014): the declared result type of the operation.
    super::flows::resume(em, n, st, cb, arg)?;
    operand_moves(em, n, st, arg, false, true)?;
    // The `resume` reads the continuation, and a `once` continuation moves
    // (W0501).
    operand_moves(
        em,
        n,
        st,
        &weft_ir::Operand::Copy(kont.clone()),
        false,
        false,
    )?;
    let k = em.key(kont.local)?;
    if let (Some(s), false) = (em.s_var(k), multi) {
        em.facts.moved_at.push((s, n));
    }
    let (_, cap_id) = ids(em, h);
    em.facts.resumes_at.push((n, cap_id));
    if nodes.may_abort {
        em.facts.may_abort.push(n);
    }
    em.hx.resumes.push((n, h, cb));
    // A `resume` in a scope body of the clause (plan stage R0z Z5). A
    // `resume` in a handled body of the clause (plan stage R0z Z4 Part B, a
    // chain of handled bodies only) is not one: no task of a scope of the
    // clause is active there.
    if body != cb && matches!(em.p.body(body).map(|b| b.kind), Some(BodyKind::Scope(_))) {
        em.hx.scope_resumes.push(n);
    }
    if let Some(r) = nodes.ret {
        let resumed = em.hx.info(h).map_or_else(Tree::none, |i| i.gives_back(cb));
        bind_dest(em, r, st, dest, &resumed)?;
    }
    Ok(())
}

/// The facts of a runtime resume node at its `Main` node (plan stage R0z
/// Z4b, `clause::runtime_resume`).
///
/// They come after the facts of the call (which apply no summary of the
/// block): `resumes_at` of the capability of the handler,
/// and the region of the rest of the handled body ([`continuations`] reads
/// `Handlers::resumes`). The call has `may_abort` already (the deadline of
/// `with_timeout`, and an abort of the rest). The continuation local of the
/// clause moved at the make of the closure of the block (W0501 for a second
/// use), and the call moves the closure value.
pub fn runtime_resume(em: &mut Em<'_>, nodes: &CallNodes, block: BlockId) {
    let Some(rt) = clause::runtime_resume(em.p, em.body, block) else {
        return;
    };
    let n = nodes.main;
    let (_, cap_id) = ids(em, rt.h);
    em.facts.resumes_at.push((n, cap_id));
    em.hx.resumes.push((n, rt.h, rt.cb));
}

/// The `Copy` node `c` of a node of a handled body that runs a clause that
/// can resume more than once (`docs/ir.md` 6.5, plan stage F16).
///
/// A later `resume` runs the code after the node again, from a copy of the
/// frames of the handled body (`copy_frames` of the machine). Each
/// variable of a local of the copied frames whose value at the node points
/// only into the copied frames gets `rebound_at` and `empty_at`: the copy
/// is a new value. A variable that points outside them (a place of the
/// site, a parameter) keeps its state, so a reference that the first run
/// invalidates stays invalid in the second run (J4). A linear variable
/// gets no `empty_at`: the copy holds a copy of the linear value (W0503 at
/// the node). The node is terminator `t` of block `block` of the body of
/// `em` (a perform, or a call that runs the clause, or a node that waits
/// at a `multi` operation of a caller), and `st` is the state before it:
/// the frames are copied while the node waits. For a call, the
/// callee frame is a copied frame too, and the callee runs its code after
/// the perform again: the changes and the frees of the call apply again at
/// `c`.
/// With `local`, the node also runs a clause of a local `multi` handler
/// that can resume more than once (`Frames::reentry_root`), or runs a known
/// callee that can wait at a `multi` operation of a caller: the node gets
/// a variable for the copy of the callee frame. `row_returns`
/// are the `Return` nodes of the function if the node can also wait at a
/// `multi` operation of a caller. `chain` is the chain of clause frames of a
/// node of a clause (`clause_chain` or `local_chain`, stage R0k-c2): the
/// copied frames are those frames (with the bodies that splice into them)
/// too.
pub fn copy_node(
    em: &mut Em<'_>,
    (c, main): (NodeId, NodeId),
    (block, root, local): (BlockId, BodyId, bool),
    (row_returns, chain): (&[NodeId], Option<&[BodyId]>),
    st: &State,
    t: &TermKind,
) {
    let p = em.p;
    let body = em.body;
    // The copied frames: the frames of body `root` (the handled body of a
    // local handler, or the body of a function or of a closure for a
    // handler of a caller), and of the bodies that splice into it; or the
    // frames of the chain of clauses.
    let hb = root;
    let in_frames = |b: BodyId| {
        (inside(p, b, hb) && !in_clause_or_closure(p, b, hb))
            || chain.is_some_and(|c| c.contains(&splice_root(p, b)))
    };
    let frame = matches!(t, TermKind::Call { .. }).then(|| transfer::run_inst(body, block));
    let roots = &*em.roots;
    let facts = &*em.facts;
    // A closure runs in the handled body of the handler of a capability that
    // it captures: the copy has the frames up to that handler, also the ones
    // of the bodies around the closure.
    let around = (!local).then(|| captured_frames(em, root)).flatten();
    let copied = |q: PlaceId| match roots.role(facts.place(q).root) {
        Some(Role::Local(k) | Role::Cell(k)) => {
            in_frames(k.0) || around.is_some_and(|h| inside(p, k.0, h))
        }
        Some(Role::Frame(i)) => Some(i) == frame,
        _ => false,
    };
    // The locals whose value at the node points outside the copied frames
    // (or holds a task, which a copy cannot hold), and the locals that hold
    // a linear value. A closure value points into the places of its
    // captures.
    let mut outside: HashSet<(BodyId, weft_ir::LocalId)> = HashSet::new();
    let mut held_linear: HashSet<(BodyId, weft_ir::LocalId)> = HashSet::new();
    // The locals whose value points only into the copied frames and into
    // `rc` groups, through an `Rc` handle of a copied frame or a place of it
    // (plan stage R0z Z2). The copy holds a copy of the handle, so the end
    // of the handle in the previous run does not end the object: the copy
    // binds the variable again, and a shadow variable keeps the state of
    // the group part ([`rc_shadows`]).
    let mut split: HashSet<(BodyId, weft_ir::LocalId)> = HashSet::new();
    // The places outside the copied frames that the value of each local
    // points into at the node ([`replaced_refs`]).
    let mut shared: HashMap<(BodyId, weft_ir::LocalId), BTreeSet<PlaceId>> = HashMap::new();
    let group = |q: PlaceId| matches!(roots.role(facts.place(q).root), Some(Role::Group));
    for (k, tree) in st.trees() {
        if !in_frames(k.0) {
            continue;
        }
        let v = tree.flat();
        if !(v.tasks.is_empty()
            && v.refs.iter().all(|&q| copied(q))
            && v.caps.iter().all(|&q| copied(q)))
        {
            outside.insert(*k);
            shared.insert(
                *k,
                v.refs
                    .iter()
                    .chain(&v.caps)
                    .copied()
                    .filter(|&q| !copied(q))
                    .collect(),
            );
            if v.tasks.is_empty()
                && v.caps.iter().all(|&q| copied(q))
                && v.refs.iter().all(|&q| copied(q) || group(q))
                && v.refs.iter().any(|&q| copied(q))
            {
                split.insert(*k);
            }
        }
        if v.linear {
            held_linear.insert(*k);
        }
    }
    // The locals that the node moves at `Main` (its callee value and its
    // arguments): the frames are
    // copied while the node waits, after these moves, so the copies do not
    // hold them.
    let moved = moved_at_main(em, t);
    let fresh = |k: &(BodyId, weft_ir::LocalId)| {
        in_frames(k.0) && !outside.contains(k) && !moved.contains(k)
    };
    let mut vars: Vec<VarId> = Vec::new();
    let mut linear: HashSet<VarId> = HashSet::new();
    let mut kept: Vec<(VarId, Option<BTreeSet<PlaceId>>)> = Vec::new();
    for key in em.vars.keys() {
        let local = match key {
            VarKey::S(b, l) | VarKey::C(b, l) => Some((*b, *l)),
            VarKey::H(b, q) | VarKey::U(b, q) | VarKey::W(b, q, _) => Some((*b, q.local)),
            // The value of a closure is in the frame of the closure: the copy
            // holds a new copy of each `ByMove` capture, also of one that the
            // previous run moved. [`replaced_refs`] keeps the state of the
            // places that it points into.
            VarKey::E(b, _) if in_frames(*b) => {
                if let Some(v) = em.vars.get(key) {
                    vars.push(v);
                    kept.push((v, None));
                    if em.facts.var(v).flags.linear {
                        linear.insert(v);
                    }
                }
                None
            }
            _ => None,
        };
        let Some((b, l)) = local else {
            continue;
        };
        let Ok(k) = super::alpha::owner_local(p, b, l) else {
            continue;
        };
        if let (Some(refs), false, Some(v)) = (shared.get(&k), moved.contains(&k), em.vars.get(key))
        {
            if !refs.is_empty() {
                kept.push((v, Some(refs.clone())));
            }
        }
        let split_k = in_frames(k.0) && split.contains(&k) && !moved.contains(&k);
        if fresh(&k) || split_k {
            if let Some(v) = em.vars.get(key) {
                vars.push(v);
                if held_linear.contains(&k) {
                    linear.insert(v);
                }
                if split_k {
                    em.hx.rc_splits.push((v, c));
                }
            }
        }
    }
    if !kept.is_empty() {
        em.hx.frame_refs.push(FrameRefs {
            copy: c,
            main,
            root: hb,
            row_returns: row_returns.to_vec(),
            vars: kept,
        });
    }
    // The callee frame of a call: the frame root of the call.
    // The value of the `handle` of a local handler: the value of the first
    // run went to the `resume` of the clause, not to the destination of the
    // `handle`, so a linear value there ends before the next run binds it.
    if let Some(BodyKind::Handled(h)) = p.body(hb).map(|b| b.kind) {
        if let Some(v) = handle_dest_var(em, h) {
            if em.facts.var(v).flags.linear {
                em.facts.moved_at.push((v, c));
                em.hx.result_moves.insert((v, c));
            }
        }
    }
    if let Some(i) = frame {
        for &(q, v) in &em.facts.owner {
            if matches!(roots.role(em.facts.place(q).root), Some(Role::Frame(j)) if j == i) {
                vars.push(v);
            }
        }
        // The callee runs its code after the perform again.
        let again: Vec<(NodeId, PlaceId)> = em
            .facts
            .mutates_at
            .iter()
            .filter(|(n, _)| *n == main)
            .map(|&(_, q)| (c, q))
            .collect();
        let lends: Vec<(NodeId, PlaceId)> = em
            .facts
            .lends_mut
            .iter()
            .filter(|(n, _)| *n == main)
            .map(|&(_, q)| (c, q))
            .collect();
        let frees: Vec<(NodeId, PlaceId)> = em
            .facts
            .releases_at
            .iter()
            .filter(|(n, _)| *n == main)
            .map(|&(_, q)| (c, q))
            .collect();
        em.facts.lends_mut.extend(again);
        em.facts.lends_mut.extend(lends);
        em.facts.releases_at.extend(frees);
    }
    vars.sort();
    vars.dedup();
    // The copy of the callee frame (or of the frame of the closure that the
    // node runs) runs again with the references that the node gave it, and
    // with the references into their places that it made and holds across
    // its `multi` point (class D-MULTI-MID of the second review of group D).
    // A variable `the copy of the frame` points into each place below the
    // references that the node uses (a wildcard place), binds at `Ret` and
    // is used at `Copy`: a change between the two (at `Post`, between two
    // `resume`s, or after the node in the caller, D-COPY-WAIT-CALL) makes it
    // invalid there (W0301). A variable that the copy rule binds again (it
    // points only into the copied frames) does not count; a moved one does.
    // For a local handler, and (with `local` from the caller) for a known
    // callee of a `multi` operation of a handler of a caller (class
    // D-ROW-MID, plan stage F17.2): the code of this function after the
    // call runs before the copy, and a change there reaches the copy. Not
    // for an unknown function value.
    let local = local || matches!(p.body(hb).map(|b| b.kind), Some(BodyKind::Handled(_)));
    if frame.is_some() && local {
        // A moved variable counts: the callee frame holds its references
        // (an argument of a call of a function value moves at `Main`).
        let used: HashSet<VarId> = em
            .facts
            .uses
            .iter()
            .filter(|(v, n)| *n == main && vars.binary_search(v).is_err())
            .map(|(v, _)| *v)
            .collect();
        let mut places: Vec<PlaceId> = em
            .facts
            .points_into
            .iter()
            .filter(|(v, _)| used.contains(v))
            .map(|(_, q)| *q)
            .collect();
        // A part of a local (a field of an aggregate, an element, a payload)
        // or a heap slot gets its `points_into` facts only when the
        // component is complete ([`super::holders::Holders::finish`]): take
        // the places that it can hold before the node from the holders.
        for &v in &used {
            if let Some(refs) = em.holders.refs_at(v, main, st) {
                places.extend(refs);
            }
        }
        // A variable that points only into the copied frames gets a new
        // value at the copy, but a local that it points to can hold a
        // reference into another place (`let g = of_field(&h); g()` with
        // `h = H { f: || reads(p) }`): the walk below starts at it too.
        let bound: HashSet<VarId> = em
            .facts
            .uses
            .iter()
            .filter(|(v, n)| *n == main && !used.contains(v))
            .map(|(v, _)| *v)
            .collect();
        let locals: Vec<PlaceId> = em
            .facts
            .points_into
            .iter()
            .filter(|(v, _)| bound.contains(v))
            .map(|(_, q)| *q)
            .filter(|&q| match em.roots.role(em.facts.place(q).root) {
                Some(Role::Local(k) | Role::Cell(k)) => in_frames(k.0),
                _ => false,
            })
            .collect();
        places.extend(locals);
        // A reference to a local of the copied frames: the copy of the local
        // holds the same references into the other places (hole hunt round
        // 25: `let k = K { f: || search(p) }; run(&k); p.clear()`).
        let mut seen: HashSet<(BodyId, weft_ir::LocalId)> = HashSet::new();
        let mut next = 0;
        while let Some(&q) = places.get(next) {
            next += 1;
            let Some(Role::Local(k) | Role::Cell(k)) = em.roots.role(em.facts.place(q).root) else {
                continue;
            };
            if !in_frames(k.0) || !seen.insert(k) {
                continue;
            }
            if let Some(tree) = st.trees().find(|(x, _)| **x == k).map(|(_, t)| t) {
                let v = tree.flat();
                places.extend(v.refs.iter().chain(&v.caps).copied());
            }
        }
        // A closure that captures a local by reference points into the cell
        // of the local: the copy of its frame holds references into the
        // value of the local too.
        let cells: Vec<PlaceId> = places
            .iter()
            .filter_map(|&q| match em.roots.role(em.facts.place(q).root) {
                Some(Role::Cell(k)) => em
                    .roots
                    .local_roots()
                    .find(|(x, _)| *x == k)
                    .map(|(_, r)| r),
                _ => None,
            })
            .collect();
        places.extend(cells);
        // The `rc` groups that the copy of the frame holds a reference into
        // across the operation (plan stage R0z Z2, fix 1): the part
        // `row_refs` of the summary of a known callee, or each group that
        // the node reads, changes, lends or frees. They get a variable of
        // their own ([`copy_group_vars`]).
        let after: Vec<NodeId> = em
            .facts
            .cfg_edge
            .iter()
            .filter(|(a, _)| *a == c)
            .map(|(_, b)| *b)
            .collect();
        let (groups, once) = held_groups(em, t, (main, &after));
        let only = if groups.is_empty() {
            None
        } else {
            post_filter(em, t, (body, block), main, once && row_returns.is_empty())
        };
        // A place in the copied frames gets a new copy too (the `Copy` rule):
        // the copy of the frame holds the copied place, not the old one.
        places.retain(|&q| match em.roots.role(em.facts.place(q).root) {
            Some(Role::Local(k) | Role::Cell(k)) => !in_frames(k.0),
            Some(Role::Frame(i)) => Some(i) != frame,
            _ => true,
        });
        places.sort();
        places.dedup();
        // It binds after the changes of the node itself (at `Ret`, the node
        // after `Copy`): the callee checks its own changes across its
        // `multi` point (the re-entry edges of its own facts). A re-entry
        // through a handler of a caller copies each frame of the function:
        // the copy of the frame is new on that path (the edges from the
        // `Return` nodes of the function).
        let rets = after;
        if !groups.is_empty() {
            let label = em.facts.node(main).label.clone();
            em.hx.copy_groups.push(CopyGroups {
                copy: c,
                main,
                root: hb,
                rets: rets.clone(),
                row_returns: row_returns.to_vec(),
                groups,
                label,
                only,
            });
        }
        if !places.is_empty() {
            let node = em.facts.node(main).clone();
            let name = format!("{FRAME_RUNS}{}` runs", node.label);
            let var = em.facts.add_var(weft_facts::VarInfo::plain(
                name,
                weft_facts::VarKind::Temp,
                node.span,
                "",
            ));
            let mut wild = Vec::with_capacity(places.len());
            for q in places {
                let w = em.facts.wildcard(q);
                em.facts.points_into.push((var, w));
                wild.push(w);
            }
            em.facts.uses.push((var, c));
            em.hx.frame_vars.push(FrameVar {
                copy: c,
                main,
                root: hb,
                rets,
                row_returns: row_returns.to_vec(),
                var,
                places: wild,
            });
        }
    }
    for v in vars {
        em.facts.rebound_at.push((v, c));
        if !linear.contains(&v) {
            em.facts.empty_at.push((v, c));
        }
    }
    // The clause frames that the node copies (stage R0k-c2 fix 1): a
    // variable of such a frame that points into a parameter of its clause
    // keeps its state, and [`project`] relates it to the arguments of the
    // clause ([`reentry_args`]).
    let clauses: Vec<BodyId> = chain
        .into_iter()
        .flatten()
        .copied()
        .filter(|&b| matches!(p.body(b).map(|x| x.kind), Some(BodyKind::Clause(..))))
        .collect();
    if !clauses.is_empty() {
        em.hx.clause_copies.push(ClauseCopy {
            node: c,
            root: hb,
            chain: chain.map(<[BodyId]>::to_vec).unwrap_or_default(),
            clauses,
            frame,
        });
    }
}

/// The groups of the part `row_refs` of the summary `s` of a callee, if it
/// names each group that the copy of the callee frame can hold a reference
/// into. A callee that runs a function value of its caller does not name the
/// groups that the frames of that value hold a reference into.
fn named_row_refs(
    s: &crate::analysis::summary::Summary,
) -> Option<(&crate::analysis::summary::RowGroups, bool)> {
    if s.unknown_runs || !s.runs.is_empty() {
        return None;
    }
    s.row_refs.known()
}

/// The root places of the `rc` groups that the copy of the callee frame of
/// call `t` (its `Main` node `main`) can hold a reference into across the
/// operation (plan stage R0z Z2, fix 1, [`copy_node`]): the part
/// `row_refs` of the summary of a callee that is a function item, if it
/// names the groups; else each group that the node or a node of `rets` (the
/// nodes after the copy, where a function value that the callee gets can
/// run) reads, changes, lends or frees ([`call_groups`]).
fn held_groups(
    em: &mut Em<'_>,
    t: &TermKind,
    (main, rets): (NodeId, &[NodeId]),
) -> (Vec<GroupPlace>, bool) {
    let known = match t {
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, _),
            ..
        } => em
            .sums
            .get(*f)
            .ok()
            .and_then(named_row_refs)
            .map(|(g, twice)| (g.clone(), twice)),
        _ => None,
    };
    match known {
        Some((gs, twice)) => {
            let mut out: Vec<GroupPlace> = Vec::new();
            for (a, steps) in gs {
                let root = em.roots.group_of_adt(&*em.tys, em.facts, a);
                if steps.contains(&None) {
                    out.push(GroupPlace { root, step: None });
                    continue;
                }
                out.extend(steps.into_iter().map(|step| GroupPlace { root, step }));
            }
            out.sort();
            out.dedup();
            (out, !twice)
        }
        None => (
            call_groups(&*em.facts, &*em.roots, |n| n == main || rets.contains(&n))
                .into_iter()
                .map(|root| GroupPlace { root, step: None })
                .collect(),
            false,
        ),
    }
}

/// A place of an `rc` group that the copy of a callee frame can hold a
/// reference into ([`CopyGroups`]).
///
/// It is the group root, and the first step below it (`None`: each place
/// of the group; plan stage R0z Z2, fix 2).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct GroupPlace {
    /// The root place of the group.
    pub root: PlaceId,
    /// The first step below the root.
    pub step: Option<crate::analysis::summary::RowStep>,
}

/// The handler `h` whose `Post` nodes give the variable "the copy of the
/// frame" of the call `t` at block `block` of body `body` (its `Main` node
/// `main`) only the changes of a clause before a later `resume`, if one is
/// sound (plan stage R0z Z2, fix 3; `docs/ir.md` 6.5, "the invariant of the
/// filter"). `once`: the callee waits at a row at most once in a run, and
/// the call waits at no row of a caller.
///
/// The invariant: a change after the last `resume` of a run `I` of a clause
/// of `h` reaches no copy of the callee frame only if, while that frame
/// lives, no other run of a clause of `h` or of a handler around `h` can
/// start after the change and then resume a copy of the frame. A run of a
/// clause starts only at a perform of its effect, so each of these holds:
///
/// 1. `once`, and the callee is a function item whose summary performs only
///    the effect of `h` and effects that no handler of the program handles,
///    and runs no function value and starts no task: the frame itself
///    starts no other run;
/// 2. `h` is the only handler whose clause the call runs, and it can
///    resume more than once;
/// 3. the call is in the handled body of `h` (the same body), and each
///    terminator that a path from the call reaches in that body (up to its
///    end, the `Exit` of the `handle`) is safe ([`safe_term`]), and no such
///    path reaches the call again: the code after the call starts no run;
/// 4. each terminator of each clause of `h` is safe or a `resume`: a run of
///    a clause of `h` starts no run of a handler around `h` that could copy
///    it (and the frame) again.
///
/// After the end of the handled body the frame has returned, so a perform
/// there gives no copy of it. Else (or if a part is not known) `None`.
fn post_filter(
    em: &Em<'_>,
    t: &TermKind,
    (body, block): (BodyId, BlockId),
    main: NodeId,
    once: bool,
) -> Option<HandlerId> {
    let p = em.p;
    if !once {
        return None;
    }
    // 2.
    let hs: BTreeSet<HandlerId> = em
        .hx
        .runs
        .iter()
        .filter(|r| r.node == main && !r.post)
        .map(|r| r.handler)
        .collect();
    let h = match (hs.len(), hs.iter().next()) {
        (1, Some(&h)) if clause::multi_twice(p, h) => h,
        _ => return None,
    };
    let handled: BTreeSet<&str> = p
        .handlers
        .iter()
        .filter_map(|d| em.tys.effects().get(d.effect.index()))
        .map(|e| e.identity.as_str())
        .collect();
    let effect = p
        .handlers
        .get(h.index())
        .and_then(|d| em.tys.effects().get(d.effect.index()))
        .map(|e| e.identity.as_str())?;
    // 1.
    let TermKind::Call {
        callee: weft_ir::Callee::Fn(f, _),
        ..
    } = t
    else {
        return None;
    };
    let s = em.sums.get(*f).ok()?;
    let quiet = s
        .performs
        .iter()
        .all(|pf| pf.effect == effect || !handled.contains(pf.effect.as_str()));
    if !quiet
        || !s.runs.is_empty()
        || s.unknown_runs
        || !s.tasks.is_empty()
        || !s.task_effects.is_empty()
    {
        return None;
    }
    // 3.
    let b = p.body(body)?;
    if b.kind != BodyKind::Handled(h) {
        return None;
    }
    let mut seen: HashSet<BlockId> = HashSet::new();
    let mut work: Vec<BlockId> = b.blocks.get(block.index())?.term.kind.normal_successors();
    while let Some(k) = work.pop() {
        if k == block {
            return None;
        }
        if !seen.insert(k) {
            continue;
        }
        let kind = &b.blocks.get(k.index())?.term.kind;
        if !safe_term(em, &handled, kind) {
            return None;
        }
        work.extend(kind.normal_successors());
    }
    // 4.
    for &(_, c) in &p.handlers.get(h.index())?.clauses {
        let cb = p.body(c)?;
        let ok = cb.blocks.iter().filter(|x| !x.cleanup).all(|x| {
            matches!(x.term.kind, TermKind::Resume { .. }) || safe_term(em, &handled, &x.term.kind)
        });
        if !ok {
            return None;
        }
    }
    Some(h)
}

/// True if terminator `t` starts no run of a clause of a handler of the
/// program ([`post_filter`]): a jump, a branch, the end of the body, an
/// `assert`, or a call of a function item whose summary performs only
/// effects that no handler of the program handles (`handled`), and runs no
/// function value and starts no task.
fn safe_term(em: &Em<'_>, handled: &BTreeSet<&str>, t: &TermKind) -> bool {
    match t {
        TermKind::Goto(_)
        | TermKind::Switch { .. }
        | TermKind::Return
        | TermKind::UnwindExit
        | TermKind::Unreachable
        | TermKind::Assert { .. } => true,
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, _),
            ..
        } => em.sums.get(*f).is_ok_and(|s| {
            s.performs
                .iter()
                .all(|pf| !handled.contains(pf.effect.as_str()))
                && s.runs.is_empty()
                && !s.unknown_runs
                && !s.multi
                && !s.unknown_multi
                && s.tasks.is_empty()
                && s.task_effects.is_empty()
        }),
        _ => false,
    }
}

/// The root places of the `rc` groups that the nodes `nodes` read, change,
/// lend or free (plan stage R0z Z2, [`copy_node`]).
fn call_groups(facts: &FnFacts, roots: &Roots, nodes: impl Fn(NodeId) -> bool) -> Vec<PlaceId> {
    let at = facts
        .reads_at
        .iter()
        .chain(&facts.mutates_at)
        .chain(&facts.lends_mut)
        .chain(&facts.releases_at)
        .filter(|(n, _)| nodes(*n))
        .map(|&(_, q)| q);
    let mut out: Vec<PlaceId> = at
        .filter(|&q| matches!(roots.role(facts.place(q).root), Some(Role::Group)))
        .map(|q| root_place(facts, q))
        .collect();
    out.sort();
    out.dedup();
    out
}

/// The root place of place `q`.
fn root_place(facts: &FnFacts, q: PlaceId) -> PlaceId {
    let mut top = q;
    while let Some(up) = facts.place(top).parent {
        top = up;
    }
    top
}

/// The variables of the `rc` groups of the copy of the frame of a call
/// (plan stage R0z Z2, fix 1, noted by [`copy_node`], made by
/// `copy_group_vars`).
#[derive(Clone, Debug)]
pub struct CopyGroups {
    /// The `Copy` node of the call.
    pub copy: NodeId,
    /// The `Main` node of the call.
    pub main: NodeId,
    /// The `Ret` nodes of the call (after `Copy`).
    pub rets: Vec<NodeId>,
    /// The root body of the copied frames.
    root: BodyId,
    /// The `Return` nodes of the function, as in [`FrameRefs`].
    row_returns: Vec<NodeId>,
    /// The places of the groups.
    pub groups: Vec<GroupPlace>,
    /// The label of the call.
    pub label: String,
    /// The handler whose `Post` nodes give the variable "the copy of the
    /// frame" only the changes of a clause before a later `resume`
    /// (`post_filter`; plan stage R0z Z2, fix 3). `None`: each change.
    pub only: Option<HandlerId>,
}

/// Notes the `rc` groups that the frames hold a reference into at a node
/// that waits at a `multi` operation of a handler of a caller.
///
/// This is the part `row_refs` of the summary (plan stage R0z Z2, fixes 1
/// and 2): the references of the values of the locals in the state `st`
/// before terminator `t` of block `block` of body `body`, the references in
/// the heap slots, and the part of a callee that is a function item, each
/// group with the first step of its place. Another run node (a function
/// value, an intrinsic) can hold a reference into each group. A run of the
/// body can wait at such a node more than once (`twice`) if the node is not
/// in the body of the function itself, if a path from the node reaches such
/// a node again, or if the callee can.
pub fn note_row_refs(em: &mut Em<'_>, st: &State, t: &TermKind, (body, block): (BodyId, BlockId)) {
    use crate::analysis::summary::{RowRefs, RowStep};
    let mut out = std::mem::take(&mut em.hx.row_refs);
    if matches!(out, RowRefs::Unset) {
        out = RowRefs::none();
    }
    let mut refs: BTreeSet<PlaceId> = BTreeSet::new();
    for (_, tree) in st.trees() {
        refs.extend(tree.flat().refs);
    }
    for qs in st.behind().values() {
        refs.extend(qs.iter().copied());
    }
    for q in refs {
        let Some(info) = em.facts.places.get(q.index()) else {
            continue;
        };
        if !matches!(em.roots.role(info.root), Some(Role::Group)) {
            continue;
        }
        let Some(a) = em.roots.group_adt(info.root) else {
            out.any();
            continue;
        };
        // The place one step below the group root.
        let mut top = q;
        while let Some(up) = em.facts.place(top).parent {
            if em.facts.place(up).parent.is_none() {
                break;
            }
            top = up;
        }
        let step = (top != root_place(em.facts, q))
            .then(|| em.facts.place(top).steps.last().copied())
            .flatten()
            .filter(|s| !weft_facts::is_wild_step(s))
            .map(|s| RowStep {
                step: s,
                text: step_text(em.facts, top),
            });
        out.add(a, step);
    }
    match t {
        TermKind::Perform { .. } => {}
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, _),
            ..
        } => match em.sums.get(*f) {
            Ok(r) => match named_row_refs(r) {
                Some((gs, twice)) => {
                    let mut add = RowRefs::Groups {
                        groups: gs.clone(),
                        twice,
                    };
                    std::mem::swap(&mut add, &mut out);
                    let _ = out.join(&add);
                }
                None => out.any(),
            },
            Err(_) => out.any(),
        },
        _ => out.any(),
    }
    if waits_again(em, (body, block)) {
        out.twice();
    }
    em.hx.row_refs = out;
}

/// True if a run of the function can wait at a node of a row again after
/// the node at block `block` of body `body` ([`note_row_refs`]): the body
/// is not the body of a function, or a path from the block reaches a block
/// whose terminator waits at a row (the block too, in a loop).
fn waits_again(em: &Em<'_>, (body, block): (BodyId, BlockId)) -> bool {
    let p = em.p;
    let Some(b) = p.body(body) else {
        return true;
    };
    if !matches!(b.kind, BodyKind::Fn(_) | BodyKind::Test(_)) {
        return true;
    }
    let rows: HashSet<BlockId> = super::frames::row_multi_nodes(p, em.tys, em.sums, body)
        .into_iter()
        .chain(
            em.hx
                .dyn_rows
                .iter()
                .filter(|(x, _)| *x == body)
                .map(|(_, k)| *k),
        )
        .collect();
    let next = |k: BlockId| -> Vec<BlockId> {
        b.blocks
            .get(k.index())
            .map(|x| x.term.kind.normal_successors())
            .unwrap_or_default()
    };
    let mut seen: HashSet<BlockId> = HashSet::new();
    let mut work: Vec<BlockId> = next(block);
    while let Some(k) = work.pop() {
        if !seen.insert(k) {
            continue;
        }
        if rows.contains(&k) {
            return true;
        }
        work.extend(next(k));
    }
    false
}

/// The handled body whose frames each copy of the frame of a closure has too:
/// the innermost handled body of the handlers whose capabilities the closure
/// of body `root` captures, and that can resume more than once.
///
/// Each `multi` operation that the closure waits at goes to such a handler.
/// `None` if the handler of a capability is not known (a handler of a
/// caller), or if no capability has such a handler.
fn captured_frames(em: &Em<'_>, root: BodyId) -> Option<BodyId> {
    let p = em.p;
    let (c, decl) = super::alpha::unit_closure(p, root).and_then(|cb| p.closure_of(cb))?;
    let mut out: Option<BodyId> = None;
    for (k, cap) in decl.captures.iter().enumerate() {
        if cap.mode != weft_ir::CaptureMode::Cap {
            continue;
        }
        let h = clause::capture_handler(p, c, u32::try_from(k).ok()?)?;
        let (served, past) = clause::serving_all(p, em.tys, h);
        if past {
            return None;
        }
        for x in served.into_iter().filter(|&x| clause::multi_twice(p, x)) {
            let hb = p.handlers.get(x.index())?.handled;
            // Handled bodies around one closure are nested.
            if out.is_none_or(|o| inside(p, hb, o)) {
                out = Some(hb);
            }
        }
    }
    out
}

/// The variable "the copy of the frame that `f` runs" of a call
/// ([`copy_node`], [`frame_vars`]).
#[derive(Clone, Debug)]
pub struct FrameVar {
    /// The `Copy` node of the call.
    copy: NodeId,
    /// The `Main` node of the call.
    main: NodeId,
    /// The root body of the copied frames.
    root: BodyId,
    /// The `Ret` nodes of the call (after `Copy`).
    rets: Vec<NodeId>,
    /// The `Return` nodes of the function, as in [`FrameRefs`].
    row_returns: Vec<NodeId>,
    /// The variable.
    var: VarId,
    /// The places of the variable.
    places: Vec<PlaceId>,
}

/// The references of the copied frames of a `Copy` node into places that the
/// copies share ([`copy_node`], [`replaced_refs`]).
#[derive(Clone, Debug)]
pub struct FrameRefs {
    /// The `Copy` node.
    copy: NodeId,
    /// The node of the operation: the frames are copied while it waits.
    main: NodeId,
    /// The root body of the copied frames.
    root: BodyId,
    /// The `Return` nodes of the function, if the node can also wait at a
    /// `multi` operation of a caller: that re-entry copies all the frames of
    /// the function.
    row_returns: Vec<NodeId>,
    /// The variables of the copied frames, each with the shared places that
    /// the value of its local points into at the operation. `None`: each
    /// place of the variable (a capture of a closure).
    vars: Vec<(VarId, Option<BTreeSet<PlaceId>>)>,
}

/// A `Copy` node whose copied frames include frames of clauses (stage
/// R0k-c2 fix 1, [`copy_node`]).
#[derive(Clone, Debug)]
pub struct ClauseCopy {
    /// The `Copy` node.
    pub node: NodeId,
    /// The root body of the copied frames.
    pub root: BodyId,
    /// The chain of clause frames (`clause_chain` or `local_chain`).
    pub chain: Vec<BodyId>,
    /// The clause bodies of the chain.
    pub clauses: Vec<BodyId>,
    /// The callee frame of a call, if the node is a call.
    pub frame: Option<u32>,
}

impl ClauseCopy {
    /// True if the node copies place `q`: a place of a local of a copied
    /// frame, or of the callee frame of the call ([`copy_node`]).
    fn copies(&self, p: &Program, roots: &Roots, facts: &FnFacts, q: PlaceId) -> bool {
        let in_frames = |b: BodyId| {
            (inside(p, b, self.root) && !in_clause_or_closure(p, b, self.root))
                || self.chain.contains(&splice_root(p, b))
        };
        match roots.role(facts.place(q).root) {
            Some(Role::Local(k) | Role::Cell(k)) => in_frames(k.0),
            Some(Role::Frame(i)) => Some(i) == self.frame,
            _ => false,
        }
    }
}

/// The arguments of the clause parameters at the re-entry of a clause
/// frame (stage R0k-c2 fix 1).
///
/// A variable `V` of a copied clause frame that points into a place of a
/// parameter of its clause (a `Param` or `Held` place) keeps its state at
/// the `Copy` node: the place is shared. But the code of the previous run
/// changes the argument of the parameter, not the `Param` place, so `V`
/// stays valid. Thus `V` gets a shadow variable ([`ARG_SHADOW`]) that
/// points into the places of the argument at each node that runs the
/// clause (σ of the run, with the `Rc` handles on the way), but not into
/// the places that the node copies. The shadow variable uses the places of
/// a shadow root for each root of an argument, and only the nodes that a
/// node that runs the clause can reach change them: each change, move or
/// free of a place of that root at such a node is also a change of the
/// same place of the shadow root. A change before the first run (or on a
/// path with no run) does not count. The shadow variable never gets a new
/// value, so a change after an earlier run stays when a later run gives
/// the clause a new argument (`fixes/r0kc2c/n05_two_runs_rebind_bad`). Its
/// uses are the uses of `V` that the `Copy` node can reach before a new
/// value of `V`: W0301 there in the next copy.
///
/// An argument that is a place of a parameter of another clause (an outer
/// clause of the chain, or a clause that runs the clause) maps again
/// through the runs of that clause. A linear or `!Move`
/// variable does not change (E7 gives W0503 for it at the row). An
/// argument in an `rc` group is an argument as the others: a change of the
/// group by a clause of a caller between two `resume`s is in the facts of
/// the caller (plan stage R0z Z2, [`copy_node`]).
fn reentry_args(t: &Tables<'_>, facts: &mut FnFacts, hx: &Handlers, m: &MapCx<'_>) {
    let p = t.p;
    if hx.clause_copies.is_empty() {
        return;
    }
    let keys: HashMap<NodeId, NodeKey> = t.table.iter().map(|(k, &n)| (n, *k)).collect();
    // For each variable: the places of its arguments, the nodes that run
    // its clause, and the `Copy` nodes that keep it.
    let mut found: BTreeMap<VarId, Found> = BTreeMap::new();
    for cc in &hx.clause_copies {
        let rebound: HashSet<VarId> = facts
            .rebound_at
            .iter()
            .filter(|(_, n)| *n == cc.node)
            .map(|(v, _)| *v)
            .collect();
        let clause_of = |facts: &FnFacts, q: PlaceId| match t.roots.role(facts.place(q).root) {
            Some(Role::Param(b, _) | Role::Held(b, _)) if cc.clauses.contains(&b) => Some(b),
            _ => None,
        };
        // An argument can be a place of a parameter of another clause (the
        // clause runs at a node of that clause, `m04_c8_forward_bad`): it
        // maps again through the runs of that clause.
        let any_clause = |facts: &FnFacts, q: PlaceId| match t.roots.role(facts.place(q).root) {
            Some(Role::Param(b, _) | Role::Held(b, _))
                if hx.runs.iter().any(|r| r.clause == b && !r.post) =>
            {
                Some(b)
            }
            _ => None,
        };
        for &cb in &cc.clauses {
            let own = own_vars(m.ix, m.by_body, cb);
            let kept = |v: &VarId| own.contains(v) && !rebound.contains(v);
            let mut work: Vec<(VarId, PlaceId, usize)> = facts
                .points_into
                .iter()
                .filter(|(v, q)| {
                    kept(v) && clause_of(facts, *q) == Some(cb) && {
                        let info = facts.var(*v);
                        !info.flags.linear && !info.flags.immovable
                    }
                })
                .map(|&(v, q)| (v, q, 0))
                .collect();
            while let Some((v, q, depth)) = work.pop() {
                let Some(b) = any_clause(facts, q) else {
                    continue;
                };
                let mapper = Mapper {
                    p,
                    locals: m.locals,
                    roots: t.roots,
                    clause: b,
                    param_runs: m.param_runs,
                    owned: &HashMap::new(),
                };
                for r in hx.runs.iter().filter(|r| r.clause == b && !r.post) {
                    // The callee frame of a call that runs the clause waits
                    // in the continuation too: the copy copies it.
                    let frame = keys
                        .get(&r.node)
                        .map(|k| transfer::run_inst(k.body, k.block));
                    let s = Sigma {
                        args: r.args.clone(),
                        helds: r.helds.clone(),
                        deps: r.deps.clone(),
                    };
                    let mut ps = mapper.places(facts, &s, q);
                    if let Some(Role::Param(_, i)) = t.roots.role(facts.place(q).root) {
                        ps.extend(r.deps.get(i as usize).into_iter().flatten().copied());
                    }
                    let entry = found.entry(v).or_default();
                    entry.1.extend(outer_runs(p, hx, r));
                    entry.2.insert(cc.node);
                    for x in ps {
                        if any_clause(facts, x).is_some() {
                            if depth < MAP_DEPTH {
                                work.push((v, x, depth + 1));
                            }
                        } else if !cc.copies(p, t.roots, facts, x)
                            && !matches!(t.roots.role(facts.place(x).root), Some(Role::Frame(i)) if Some(i) == frame)
                        {
                            if let Some(e) = found.get_mut(&v) {
                                e.0.insert(x);
                            }
                        }
                    }
                }
            }
        }
    }
    found.retain(|_, (xs, _, _)| !xs.is_empty());
    if found.is_empty() {
        return;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    for (v, (xs, runs, copies)) in found {
        shadow(facts, (v, &xs), (&runs, &copies), &succ);
    }
}

/// The node of run `r` of a clause, and if it is in a clause, the nodes that
/// run that clause, and so on (hole hunt round 26): the nodes of a clause are
/// not in the flow of the body that performs its operation.
fn outer_runs(p: &Program, hx: &Handlers, r: &ClauseRun) -> BTreeSet<NodeId> {
    let mut out: BTreeSet<NodeId> = BTreeSet::from([r.node]);
    let mut done: BTreeSet<BodyId> = BTreeSet::new();
    let mut work: Vec<BodyId> = clause::enclosing_clause(p, r.at).into_iter().collect();
    while let Some(c) = work.pop() {
        if !done.insert(c) {
            continue;
        }
        for x in hx.runs.iter().filter(|x| x.clause == c && !x.post) {
            out.insert(x.node);
            work.extend(clause::enclosing_clause(p, x.at));
        }
    }
    out
}

/// A change of a place at a node: a change (`mutates_at`), a lend
/// (`lends_mut`) or a free (`releases_at`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
enum Change {
    /// `mutates_at`.
    Mutate,
    /// `lends_mut`.
    Lend,
    /// `releases_at`.
    Free,
}

/// The changes of the clauses that [`project`] maps to the run nodes, for
/// [`copy_group_vars`] (plan stage R0z Z2, fix 1).
#[derive(Default)]
struct ClauseRows {
    /// For each run node: the changes of the part of a clause before its
    /// first `resume`.
    pre: HashMap<NodeId, Vec<(Change, PlaceId)>>,
    /// For each `Post` node: the handler, and the changes of the part of a
    /// clause after its first `resume` that can reach a later `resume` (not
    /// the changes after the last `resume`).
    post: HashMap<NodeId, (HandlerId, Vec<(Change, PlaceId)>)>,
}

/// The changes of the facts `f`.
fn changes_of(f: &FnFacts) -> Vec<(Change, PlaceId)> {
    f.mutates_at
        .iter()
        .map(|&(_, q)| (Change::Mutate, q))
        .chain(f.lends_mut.iter().map(|&(_, q)| (Change::Lend, q)))
        .chain(f.releases_at.iter().map(|&(_, q)| (Change::Free, q)))
        .collect()
}

/// The nodes of `nodes` from which a path of one edge or more, inside
/// `nodes`, reaches a `Main` node of a `resume` of `resumes`: the code of a
/// clause before a later `resume` ([`project`]).
fn before_a_resume(
    nodes: &HashSet<NodeId>,
    resumes: &HashSet<NodeId>,
    preds: &Preds,
) -> HashSet<NodeId> {
    let mut seen: HashSet<NodeId> = HashSet::new();
    let mut work: Vec<NodeId> = resumes
        .iter()
        .filter(|n| nodes.contains(n))
        .copied()
        .collect();
    while let Some(n) = work.pop() {
        for &x in preds.get(&n).into_iter().flatten() {
            if nodes.contains(&x) && seen.insert(x) {
                work.push(x);
            }
        }
    }
    seen
}

/// The variables of the `rc` groups of the copies of the frames of the
/// calls (plan stage R0z Z2, fixes 1 and 2, [`CopyGroups`]).
///
/// The copy of the callee frame of a call can hold a reference into a place
/// of [`CopyGroups::groups`] across its operation (the part `row_refs` of
/// the summary of the callee). Two variables stand for it. Each one points
/// into the places of a shadow root for each group (below the first step
/// of the place, fix 2), and only the changes below say what changes these
/// places:
///
/// - "the copy of the frame that `f` runs" gets a new value where the copy
///   of the frame is new and is used at the `Copy` node. It gets each change
///   of the group at a node of the function. Only if no later copy can
///   follow a change of a clause after its last `resume` ([`post_filter`],
///   fix 3), a `Post` node of that handler gives only the changes of the
///   part of the clause that can reach a later `resume`.
/// - "the frame that `f` runs while it waits" never gets a new value and is
///   used at the `Ret` nodes of the call: only the changes of the parts of
///   the clauses before their first `resume` at the `Main` node of the call
///   (the clause changes the object, then resumes the frame that holds the
///   reference).
fn copy_group_vars(t: &Tables<'_>, facts: &mut FnFacts, hx: &Handlers, rows: &ClauseRows) {
    if hx.copy_groups.is_empty() {
        return;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let copies = copies(t);
    for cg in &hx.copy_groups {
        let groups: BTreeSet<weft_facts::RootId> =
            cg.groups.iter().map(|g| facts.place(g.root).root).collect();
        let in_group = |facts: &FnFacts, q: PlaceId| groups.contains(&facts.place(q).root);
        // The handler whose `Post` nodes keep only the changes before a
        // later `resume`.
        let only = cg.only;
        let filtered = |n: &NodeId| rows.post.get(n).is_some_and(|(h, _)| Some(*h) == only);
        // The changes of the groups at the nodes of the function.
        let mut all: Vec<(NodeId, Change, PlaceId)> = Vec::new();
        for &(n, q) in &facts.mutates_at {
            all.push((n, Change::Mutate, q));
        }
        for &(n, cap) in &facts.performs_at {
            for &(c, q) in &facts.footprint {
                if c == cap {
                    all.push((n, Change::Mutate, q));
                }
            }
        }
        for &(n, q) in &facts.lends_mut {
            all.push((n, Change::Lend, q));
        }
        for &(n, q) in &facts.releases_at {
            all.push((n, Change::Free, q));
        }
        for &(q, n) in &facts.moved_part {
            all.push((n, Change::Free, q));
        }
        let mut copy_rows: Vec<(NodeId, Change, PlaceId)> = all
            .into_iter()
            .filter(|(n, _, q)| in_group(facts, *q) && !filtered(n))
            .collect();
        for (&n, (_, cs)) in rows.post.iter().filter(|(n, _)| filtered(n)) {
            copy_rows.extend(
                cs.iter()
                    .filter(|&&(_, q)| in_group(facts, q))
                    .map(|&(k, q)| (n, k, q)),
            );
        }
        let wait_rows: Vec<(NodeId, Change, PlaceId)> = rows
            .pre
            .get(&cg.main)
            .into_iter()
            .flatten()
            .filter(|&&(_, q)| in_group(facts, q))
            .map(|&(k, q)| (cg.main, k, q))
            .collect();
        let span = facts.node(cg.main).span;
        let copy = format!("{FRAME_RUNS}{}` runs", cg.label);
        let v = group_var(facts, (&cg.groups, &copy_rows), (copy, span));
        // The copies share the groups: for a re-entry through a handler of a
        // caller, the value is not new at the `Return` nodes, and a loop can
        // have the `handle` in it ([`frame_vars`]).
        let starts = if cg.row_returns.is_empty() {
            handle_starts(t, cg.root)
        } else {
            BTreeSet::new()
        };
        let after = while_waiting(cg.main, &succ, &starts, &copies);
        let binds = new_at((cg.main, &cg.rets), &after, &starts, &facts.cfg_edge);
        // A node that changes a group leaves the value invalid.
        let changes: HashSet<NodeId> = copy_rows.iter().map(|&(n, _, _)| n).collect();
        let binds = binds.into_iter().filter(|n| !changes.contains(n));
        facts.rebound_at.extend(binds.map(|n| (v, n)));
        facts.uses.push((v, cg.copy));
        if !wait_rows.is_empty() && !cg.rets.is_empty() {
            let wait = format!("frame that `{}` runs while it waits", cg.label);
            let w = group_var(facts, (&cg.groups, &wait_rows), (wait, span));
            facts.uses.extend(cg.rets.iter().map(|&n| (w, n)));
        }
    }
}

/// A variable named `name` (at `span`) that points into a shadow root of
/// each group of `groups` (below the first step of the place, if there is
/// one), with the changes `rows` of the groups on the shadow roots
/// ([`copy_group_vars`]).
fn group_var(
    facts: &mut FnFacts,
    (groups, rows): (&[GroupPlace], &[(NodeId, Change, PlaceId)]),
    (name, span): (String, weft_facts::Span),
) -> VarId {
    let v = facts.add_var(weft_facts::VarInfo::plain(
        name,
        weft_facts::VarKind::Temp,
        span,
        "",
    ));
    let mut shadow: BTreeMap<weft_facts::RootId, PlaceId> = BTreeMap::new();
    for g in groups {
        let root = facts.place(g.root).root;
        let s = if let Some(&s) = shadow.get(&root) {
            s
        } else {
            let text = facts.roots[root.index()].name.clone();
            let s = facts.add_root(text, weft_facts::RootKind::Arg);
            shadow.insert(root, s);
            s
        };
        let at = match &g.step {
            Some(st) => facts.child(s, st.step, &st.text),
            None => s,
        };
        let w = facts.wildcard(at);
        facts.points_into.push((v, w));
    }
    for &(n, k, q) in rows {
        let Some(&base) = shadow.get(&facts.place(q).root) else {
            continue;
        };
        let y = reroot(facts, q, base);
        match k {
            Change::Mutate => facts.mutates_at.push((n, y)),
            Change::Lend => facts.lends_mut.push((n, y)),
            Change::Free => facts.releases_at.push((n, y)),
        }
    }
    v
}

/// The shadow variables of the `rc` group parts of the variables that a
/// `Copy` node binds again (plan stage R0z Z2, [`copy_node`]).
///
/// A variable `V` of a copied frame whose value points into the copied
/// frames and into an `rc` group (a reference through an `Rc` handle of the
/// frame) is valid in the copy: the copy holds its own copy of the handle,
/// so the end or a new value of the handle in the previous run does not end
/// the object. So the `Copy` node binds `V` again. But the copies share the
/// object, and a change of the group after the operation (the code of the
/// previous run, or the code of the clause between two `resume`s) reaches
/// the copy. Thus `V` gets a shadow variable ([`RC_SHADOW`]) that points
/// into the group places of `V`. It gets a new value where `V` gets one, but
/// not at these `Copy` nodes; a write through `V` is a write through it;
/// and its uses are the uses of `V` that the `Copy` nodes reach before a new
/// value of `V`. So it is invalid only where `V` was invalid before the
/// stage, and only for a change of the group: the split removes the errors
/// of the end of a copied handle, and adds none. A change of the group by
/// code of a caller between two `resume`s is in the facts of the caller:
/// the variable "the copy of the frame" of its call points into the groups
/// that the call reaches.
fn rc_shadows(facts: &mut FnFacts, roots: &Roots, hx: &Handlers) {
    if hx.rc_splits.is_empty() {
        return;
    }
    let mut copies_of: BTreeMap<VarId, BTreeSet<NodeId>> = BTreeMap::new();
    for &(v, c) in &hx.rc_splits {
        copies_of.entry(v).or_default().insert(c);
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    for (v, copies) in copies_of {
        let xs: BTreeSet<PlaceId> = facts
            .points_into
            .iter()
            .filter(|(w, q)| {
                *w == v && matches!(roots.role(facts.place(*q).root), Some(Role::Group))
            })
            .map(|(_, q)| *q)
            .collect();
        if xs.is_empty() {
            continue;
        }
        let rebound: BTreeSet<NodeId> = facts
            .rebound_at
            .iter()
            .filter(|(w, _)| *w == v)
            .map(|(_, n)| *n)
            .collect();
        let used: HashSet<NodeId> = facts
            .uses
            .iter()
            .filter(|(w, _)| *w == v)
            .map(|(_, n)| *n)
            .collect();
        // The uses of `v` that a `Copy` node reaches before a new value of
        // `v`.
        let mut uses: BTreeSet<NodeId> = BTreeSet::new();
        let mut seen: HashSet<NodeId> = copies.iter().copied().collect();
        let mut work: Vec<NodeId> = copies.iter().copied().collect();
        while let Some(n) = work.pop() {
            for &x in succ.get(&n).into_iter().flatten() {
                if !seen.insert(x) {
                    continue;
                }
                if used.contains(&x) {
                    uses.insert(x);
                }
                if !rebound.contains(&x) {
                    work.push(x);
                }
            }
        }
        let info = facts.var(v).clone();
        let w = facts.add_var(weft_facts::VarInfo::plain(
            rc_shadow_name(&info.name),
            weft_facts::VarKind::Temp,
            info.span,
            &info.ty,
        ));
        facts.points_into.extend(xs.iter().map(|&q| (w, q)));
        facts.rebound_at.extend(
            rebound
                .iter()
                .filter(|n| !copies.contains(n))
                .map(|&n| (w, n)),
        );
        let via: Vec<(NodeId, VarId)> = facts
            .writes_via
            .iter()
            .filter(|(_, x)| *x == v)
            .map(|&(n, _)| (n, w))
            .collect();
        facts.writes_via.extend(via);
        facts.uses.extend(uses.into_iter().map(|n| (w, n)));
    }
}

/// The references of the copied frames that the previous run replaces.
///
/// A later `resume` runs a copy of the frames of the time of the operation.
/// A variable `V` that points into a shared place keeps its state at the
/// `Copy` node, but only while the previous run does not give `V` a new
/// value (or ends the value: a version of a part binds where the part does
/// not hold it):
///
/// ```text
/// let h = &v[0]
/// if pick() { v.push(1); h = q } else { print(h) }
/// ```
///
/// The first run changes `v`, then binds `h` again. The second run starts
/// with the old value of `h`. So `V` gets a variable `W` for the value at the
/// operation. `W` points into the shared places of `V` at the operation. It
/// gets the new values of `V` that the operation cannot reach, and a new
/// value at the start of the `handle`, but no value that a run after the
/// operation gives. A write through `V` is a write through `W`. The use of
/// `W` is the `Copy` node, if the copy can use `V` before a new value.
pub fn replaced_refs(t: &Tables<'_>, facts: &mut FnFacts, hx: &Handlers) {
    if hx.frame_refs.is_empty() {
        return;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    let mut pred: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
        pred.entry(b).or_default().push(a);
    }
    let mut rebound: HashMap<VarId, BTreeSet<NodeId>> = HashMap::new();
    for &(v, n) in &facts.rebound_at {
        rebound.entry(v).or_default().insert(n);
    }
    let mut used: HashMap<VarId, HashSet<NodeId>> = HashMap::new();
    for &(v, n) in &facts.uses {
        used.entry(v).or_default().insert(n);
    }
    let mut points: HashMap<VarId, BTreeSet<PlaceId>> = HashMap::new();
    for &(v, q) in &facts.points_into {
        points.entry(v).or_default().insert(q);
    }
    // The variables with a shadow variable for their group part.
    let with_rc: HashSet<(String, weft_facts::Span)> = facts
        .vars
        .iter()
        .filter(|x| x.name.starts_with(RC_SHADOW))
        .map(|x| (x.name.clone(), x.span))
        .collect();
    let none = BTreeSet::new();
    let no_uses = HashSet::new();
    let mut seen: BTreeSet<(VarId, NodeId, bool)> = BTreeSet::new();
    let copies = copies(t);
    for fr in &hx.frame_refs {
        let starts = handle_starts(t, fr.root);
        // The re-entry through a handler of a caller copies all the frames
        // of the function, up to the entry.
        let row = !fr.row_returns.is_empty();
        let paths = [(starts, false), (BTreeSet::new(), true)];
        for (starts, outer) in paths.iter().filter(|(_, outer)| row || !outer) {
            // The nodes after the operation and before a new start of the
            // `handle`, from which a path leads to the `Copy` node.
            let after = while_waiting(fr.main, &succ, starts, &copies);
            let before = reach_until(fr.copy, &pred, starts);
            for (part, refs) in &fr.vars {
                let one = [*part];
                let vars = hx.versions.get(part).map_or(&one[..], Vec::as_slice);
                for &v in vars {
                    let places: Vec<PlaceId> = points
                        .get(&v)
                        .into_iter()
                        .flatten()
                        .copied()
                        .filter(|q| refs.as_ref().is_none_or(|r| r.contains(q)))
                        .filter(|&q| !outer || outside_the_function(t, facts, q))
                        .collect();
                    let binds = rebound.get(&v).unwrap_or(&none);
                    let replaced =
                        |n: &NodeId| *n != fr.copy && after.contains(n) && before.contains(n);
                    // The `Copy` node itself binds a part that holds a
                    // reference through a copied `Rc` handle.
                    let info = facts.var(v).clone();
                    let lost = binds.contains(&fr.copy)
                        && !with_rc.contains(&(rc_shadow_name(&info.name), info.span));
                    if places.is_empty()
                        || !(lost || binds.iter().any(replaced))
                        || !live_after(fr.copy, &succ, used.get(&v).unwrap_or(&no_uses), binds)
                        || !seen.insert((v, fr.copy, *outer))
                    {
                        continue;
                    }
                    let name = if info.name.contains('`') {
                        format!("{FRAME_COPY} the {}", info.name)
                    } else {
                        format!("{FRAME_COPY} `{}`", info.name)
                    };
                    let w = facts.add_var(weft_facts::VarInfo::plain(
                        name,
                        weft_facts::VarKind::Temp,
                        info.span,
                        &info.ty,
                    ));
                    facts.points_into.extend(places.into_iter().map(|q| (w, q)));
                    let news = binds
                        .iter()
                        .filter(|n| !after.contains(n))
                        .chain(starts)
                        .copied();
                    facts.rebound_at.extend(news.map(|n| (w, n)));
                    if !outer {
                        let row = fr.row_returns.iter().map(|&n| (w, n));
                        facts.rebound_at.extend(row);
                    }
                    let via: Vec<(NodeId, VarId)> = facts
                        .writes_via
                        .iter()
                        .filter(|(_, x)| *x == v)
                        .map(|&(n, _)| (n, w))
                        .collect();
                    facts.writes_via.extend(via);
                    facts.uses.push((w, fr.copy));
                }
            }
        }
    }
}

/// The nodes where the value at an operation is new ([`frame_vars`],
/// [`replaced_refs`]).
///
/// The operation of node `main` runs again in a loop, or after a path that
/// does not run it. A later run of the operation makes a new frame, but the
/// copy of the frame of the first run stays: a change after the first run
/// reaches it, also if the operation runs again after the change. So the
/// value is not new at a node that `main` reaches, up to a new start of the
/// `handle` (`starts`). It is new at each start, at each last node before
/// the nodes that `main` reaches (not at `main`, which can change the
/// places), and at the nodes `rets` after the operation if the operation
/// does not reach itself.
fn new_at(
    (main, rets): (NodeId, &[NodeId]),
    after: &HashSet<NodeId>,
    starts: &BTreeSet<NodeId>,
    edges: &[(NodeId, NodeId)],
) -> BTreeSet<NodeId> {
    let mut out: BTreeSet<NodeId> = starts.clone();
    if !after.contains(&main) {
        out.extend(rets.iter().copied());
    }
    out.extend(
        edges
            .iter()
            .filter(|(a, b)| *a != main && !after.contains(a) && after.contains(b))
            .map(|(a, _)| *a),
    );
    out
}

/// The nodes where the variables "the copy of the frame that `f` runs" get a
/// new value (`new_at`), after the edges of the facts are made.
///
/// A re-entry through a handler of a caller (`row_returns`) copies all the
/// frames of the function. The places of these frames are new on that path:
/// the variable gets a new value at the `Return` nodes. A second variable
/// keeps the other places (the places of a parameter): a change of one after
/// the `handle` reaches the copy.
pub fn frame_vars(t: &Tables<'_>, facts: &mut FnFacts, hx: &Handlers) {
    if hx.frame_vars.is_empty() {
        return;
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let copies = copies(t);
    for fv in &hx.frame_vars {
        let starts = handle_starts(t, fv.root);
        let after = while_waiting(fv.main, &succ, &starts, &copies);
        let binds = new_at((fv.main, &fv.rets), &after, &starts, &facts.cfg_edge);
        let row = fv.row_returns.iter().copied();
        facts
            .rebound_at
            .extend(binds.into_iter().chain(row).map(|n| (fv.var, n)));
        let shared: Vec<PlaceId> = fv
            .places
            .iter()
            .copied()
            .filter(|&q| outside_the_function(t, facts, q))
            .collect();
        if fv.row_returns.is_empty() || shared.is_empty() {
            continue;
        }
        let none = BTreeSet::new();
        let after = while_waiting(fv.main, &succ, &none, &copies);
        let binds = new_at((fv.main, &fv.rets), &after, &none, &facts.cfg_edge);
        let info = facts.var(fv.var).clone();
        let w = facts.add_var(info);
        facts.points_into.extend(shared.into_iter().map(|q| (w, q)));
        facts.rebound_at.extend(binds.into_iter().map(|n| (w, n)));
        facts.uses.push((w, fv.copy));
    }
}

/// True if place `q` is not in a frame of the function.
fn outside_the_function(t: &Tables<'_>, facts: &FnFacts, q: PlaceId) -> bool {
    !matches!(
        t.roots.role(facts.place(q).root),
        Some(Role::Local(_) | Role::Cell(_) | Role::Frame(_))
    )
}

/// The first words of the name of a variable of [`replaced_refs`].
pub const FRAME_COPY: &str = "copy of the frame that holds";

/// The start of the name of the variable "the copy of the frame that `f`
/// runs" ([`frame_vars`]).
pub const FRAME_RUNS: &str = "copy of the frame that `";

/// The `Main` nodes of the `handle` whose handled body is `root` (none for
/// another body).
fn handle_starts(t: &Tables<'_>, root: BodyId) -> BTreeSet<NodeId> {
    let Some(BodyKind::Handled(h)) = t.p.body(root).map(|b| b.kind) else {
        return BTreeSet::new();
    };
    t.table
        .iter()
        .filter(|(k, _)| {
            k.at == super::nodes::TERM
                && k.phase == Phase::Main
                && t.p
                    .body(k.body)
                    .and_then(|b| b.blocks.get(k.block.index()))
                    .is_some_and(
                        |b| matches!(b.term.kind, TermKind::Handle { handler, .. } if handler == h),
                    )
        })
        .map(|(_, &n)| n)
        .collect()
}

/// Each `Copy` node of a node that waits at a `multi` operation, with the
/// `Main` node of that node.
fn copies(t: &Tables<'_>) -> Vec<(NodeId, NodeId)> {
    t.table
        .iter()
        .filter(|(k, _)| k.at == super::nodes::TERM && k.phase == Phase::Copy)
        .filter(|(k, _)| {
            t.p.body(k.body)
                .and_then(|b| b.blocks.get(k.block.index()))
                .is_some_and(|b| !matches!(b.term.kind, TermKind::Handle { .. }))
        })
        .filter_map(|(k, &c)| {
            let main = NodeKey {
                phase: Phase::Main,
                dest: super::nodes::NORMAL,
                ..*k
            };
            t.table.get(main).map(|n| (c, n))
        })
        .collect()
}

/// The nodes that run while the copy of the frame of the operation at `main`
/// can still run: [`reach_until`] from `main`.
///
/// A clause ends each run of the rest of the handled body before the clause
/// of an earlier operation resumes again. So after the `Copy` node of an
/// operation that `main` does not reach, no copy of the frame of `main`
/// runs: a path stops there.
fn while_waiting(
    main: NodeId,
    succ: &HashMap<NodeId, Vec<NodeId>>,
    starts: &BTreeSet<NodeId>,
    copies: &[(NodeId, NodeId)],
) -> HashSet<NodeId> {
    let mut stop = starts.clone();
    stop.extend(copies.iter().filter(|(_, m)| *m != main).map(|(c, _)| *c));
    loop {
        let after = reach_until(main, succ, &stop);
        let len = stop.len();
        for (c, m) in copies {
            if after.contains(m) && !starts.contains(c) {
                stop.remove(c);
            }
        }
        if stop.len() == len {
            return after;
        }
    }
}

/// The nodes that a path of one edge or more from `from` reaches in the
/// graph `next`, with no path through a node of `stop`.
fn reach_until(
    from: NodeId,
    next: &HashMap<NodeId, Vec<NodeId>>,
    stop: &BTreeSet<NodeId>,
) -> HashSet<NodeId> {
    let mut seen: HashSet<NodeId> = HashSet::new();
    let mut work = vec![from];
    while let Some(n) = work.pop() {
        for &x in next.get(&n).into_iter().flatten() {
            if !stop.contains(&x) && seen.insert(x) {
                work.push(x);
            }
        }
    }
    seen
}

/// True if a path from `from` reaches a node of `used` before a node after
/// one of `binds` (a node uses the old value, then binds the new one).
fn live_after(
    from: NodeId,
    succ: &HashMap<NodeId, Vec<NodeId>>,
    used: &HashSet<NodeId>,
    binds: &BTreeSet<NodeId>,
) -> bool {
    let mut seen: HashSet<NodeId> = HashSet::new();
    let mut work = vec![from];
    while let Some(n) = work.pop() {
        for &x in succ.get(&n).into_iter().flatten() {
            if !seen.insert(x) {
                continue;
            }
            if used.contains(&x) {
                return true;
            }
            if !binds.contains(&x) {
                work.push(x);
            }
        }
    }
    false
}

/// The name of the shadow variable of the `rc` group part of a variable
/// named `name` (plan stage R0z Z2, `rc_shadows`): the fact oracle (A4 of
/// re-entries) reads it.
pub fn rc_shadow_name(name: &str) -> String {
    format!("{RC_SHADOW} `{name}`")
}

/// The first words of the name of a shadow variable of an `rc` group part
/// ([`rc_shadow_name`]).
pub const RC_SHADOW: &str = "`rc` object behind";

/// What [`reentry_args`] finds for a variable: the places of its arguments,
/// the nodes that run its clause, and the `Copy` nodes that keep it.
type Found = (BTreeSet<PlaceId>, BTreeSet<NodeId>, BTreeSet<NodeId>);

/// The most times that [`reentry_args`] maps an argument through the runs of
/// another clause.
const MAP_DEPTH: usize = 16;

/// The name of the shadow variable of a variable named `name` (stage
/// R0k-c2 fix 1, `reentry_args`): the fact oracle (A4 of re-entries) reads
/// it.
pub fn arg_shadow_name(name: &str) -> String {
    format!("{ARG_SHADOW} `{name}`")
}

/// The first words of the name of a shadow variable ([`arg_shadow_name`]).
pub const ARG_SHADOW: &str = "the argument of";

/// The nodes that `from` can reach in the graph `succ` (`from` too).
fn reach(from: &BTreeSet<NodeId>, succ: &HashMap<NodeId, Vec<NodeId>>) -> HashSet<NodeId> {
    let mut seen: HashSet<NodeId> = from.iter().copied().collect();
    let mut work: Vec<NodeId> = from.iter().copied().collect();
    while let Some(n) = work.pop() {
        for &x in succ.get(&n).into_iter().flatten() {
            if seen.insert(x) {
                work.push(x);
            }
        }
    }
    seen
}

/// The shadow variable of variable `v`, whose arguments have the places
/// `xs`; `runs` are the nodes that run its clause and `copies` the `Copy`
/// nodes that keep it ([`reentry_args`]).
fn shadow(
    facts: &mut FnFacts,
    (v, xs): (VarId, &BTreeSet<PlaceId>),
    (runs, copies): (&BTreeSet<NodeId>, &BTreeSet<NodeId>),
    succ: &HashMap<NodeId, Vec<NodeId>>,
) {
    // The uses of `v` that a `Copy` node reaches before a new value of `v`.
    let rebound: HashSet<NodeId> = facts
        .rebound_at
        .iter()
        .filter(|(w, _)| *w == v)
        .map(|(_, n)| *n)
        .collect();
    let used: HashSet<NodeId> = facts
        .uses
        .iter()
        .filter(|(w, _)| *w == v)
        .map(|(_, n)| *n)
        .collect();
    let mut uses: BTreeSet<NodeId> = BTreeSet::new();
    let mut seen: HashSet<NodeId> = copies.iter().copied().collect();
    let mut work: Vec<NodeId> = copies.iter().copied().collect();
    while let Some(n) = work.pop() {
        for &x in succ.get(&n).into_iter().flatten() {
            if !seen.insert(x) {
                continue;
            }
            if used.contains(&x) {
                uses.insert(x);
            }
            if !rebound.contains(&x) {
                work.push(x);
            }
        }
    }
    // The nodes that a node that runs the clause reaches.
    let after = reach(runs, succ);
    let info = facts.var(v).clone();
    let w = facts.add_var(weft_facts::VarInfo::plain(
        arg_shadow_name(&info.name),
        weft_facts::VarKind::Temp,
        info.span,
        "",
    ));
    // A shadow root for each root of an argument.
    let mut shadows: BTreeMap<weft_facts::RootId, PlaceId> = BTreeMap::new();
    let mut root_place: BTreeMap<weft_facts::RootId, PlaceId> = BTreeMap::new();
    for &x in xs {
        let root = facts.place(x).root;
        if let std::collections::btree_map::Entry::Vacant(e) = shadows.entry(root) {
            let name = facts.roots[root.index()].name.clone();
            e.insert(facts.add_root(name, weft_facts::RootKind::Arg));
        }
    }
    for i in 0..facts.places.len() {
        let q = PlaceId(u32::try_from(i).unwrap_or(u32::MAX));
        let info = facts.place(q);
        if info.parent.is_none() && shadows.contains_key(&info.root) {
            root_place.entry(info.root).or_insert(q);
        }
    }
    let mirror = |facts: &mut FnFacts, q: PlaceId| -> Option<PlaceId> {
        let base = *shadows.get(&facts.place(q).root)?;
        Some(reroot(facts, q, base))
    };
    for &x in xs {
        if let Some(y) = mirror(facts, x) {
            facts.points_into.push((w, y));
        }
    }
    facts.uses.extend(uses.into_iter().map(|n| (w, n)));
    let at = |n: &NodeId| after.contains(n);
    let muts: Vec<(NodeId, PlaceId)> = facts
        .mutates_at
        .iter()
        .copied()
        .filter(|(n, _)| at(n))
        .chain(
            facts
                .performs_at
                .iter()
                .filter(|(n, _)| at(n))
                .flat_map(|&(n, cap)| {
                    facts
                        .footprint
                        .iter()
                        .filter(move |(c, _)| *c == cap)
                        .map(move |&(_, q)| (n, q))
                }),
        )
        .collect();
    let lends: Vec<(NodeId, PlaceId)> = facts
        .lends_mut
        .iter()
        .copied()
        .filter(|(n, _)| at(n))
        .collect();
    let mut frees: Vec<(NodeId, PlaceId)> = facts
        .releases_at
        .iter()
        .copied()
        .filter(|(n, _)| at(n))
        .collect();
    let parts: Vec<(PlaceId, NodeId)> = facts
        .moved_part
        .iter()
        .copied()
        .filter(|(_, n)| at(n))
        .collect();
    // The end or the move of the owner of a root frees the whole root.
    for &(rt, o) in &facts.owner {
        if !root_place.values().any(|&q| q == rt) {
            continue;
        }
        let ends = facts
            .scope_end
            .iter()
            .chain(&facts.unwound_at)
            .chain(&facts.moved_at)
            .filter(|(x, n)| *x == o && at(n))
            .map(|&(_, n)| (n, rt));
        frees.extend(ends);
    }
    for (n, q) in muts {
        if let Some(y) = mirror(facts, q) {
            facts.mutates_at.push((n, y));
        }
    }
    for (n, q) in lends {
        if let Some(y) = mirror(facts, q) {
            facts.lends_mut.push((n, y));
        }
    }
    for (n, q) in frees {
        if let Some(y) = mirror(facts, q) {
            facts.releases_at.push((n, y));
        }
    }
    for (q, n) in parts {
        if let Some(y) = mirror(facts, q) {
            facts.moved_part.push((y, n));
        }
    }
}

/// The tables of [`project`] that [`reentry_args`] reads.
struct MapCx<'a> {
    /// The index of the nodes.
    ix: &'a Index,
    /// The variables of the component by the body of their local.
    by_body: &'a HashMap<BodyId, Vec<VarId>>,
    /// The `S` variables of the locals of the component.
    locals: &'a HashSet<VarId>,
    /// The nodes that run a function value of a clause parameter.
    param_runs: &'a HashMap<NodeId, u32>,
}

/// The whole locals that terminator `t` of the body of `em` moves at its
/// `Main` node: a moved callee value and each moved argument (also an
/// argument of a type parameter that the callee holds, follow-up F20.2).
fn moved_at_main(em: &Em<'_>, t: &TermKind) -> HashSet<(BodyId, weft_ir::LocalId)> {
    let p = em.p;
    let body = em.body;
    let mut ops: Vec<&weft_ir::Operand> = Vec::new();
    match t {
        TermKind::Call { callee, args, .. } => {
            if let weft_ir::Callee::Value(f) = callee {
                ops.push(f);
            }
            ops.extend(args.iter());
        }
        TermKind::Perform { args, .. } => ops.extend(args.iter()),
        _ => {}
    }
    ops.into_iter()
        .filter_map(|o| match o {
            weft_ir::Operand::Move(q) if q.proj.is_empty() => {
                super::alpha::owner_local(p, body, q.local).ok()
            }
            _ => None,
        })
        .collect()
}

/// The `S` variable of the destination of the `handle` of handler `h`, if
/// it is a whole local.
fn handle_dest_var(em: &Em<'_>, h: HandlerId) -> Option<VarId> {
    let site = em.p.handlers.get(h.index())?.site;
    let dest =
        em.p.body(site)?
            .blocks
            .iter()
            .find_map(|blk| match &blk.term.kind {
                TermKind::Handle { handler, dest, .. } if *handler == h && !blk.cleanup => {
                    Some(dest.clone())
                }
                _ => None,
            })?;
    if !dest.proj.is_empty() {
        return None;
    }
    let k = super::alpha::owner_local(em.p, site, dest.local).ok()?;
    em.vars.get(&VarKey::S(k.0, k.1))
}

/// True if body `b` (inside handled body `hb`) is in a clause body or a
/// closure body inside `hb`: its frames are not frames of the handled body.
fn in_clause_or_closure(p: &Program, b: BodyId, hb: BodyId) -> bool {
    let mut at = Some(b);
    for _ in 0..=p.bodies.len() {
        let Some(x) = at else {
            return false;
        };
        if x == hb {
            return false;
        }
        let Some(d) = p.body(x) else {
            return false;
        };
        if matches!(d.kind, BodyKind::Clause(..) | BodyKind::Closure(_)) {
            return true;
        }
        at = d.parent;
    }
    false
}

/// The entry node `n` of a clause body: its parameters bind as the
/// parameters of a function (`super::templates::entry`), and its
/// continuation binds.
///
/// # Errors
///
/// The errors of `super::templates::entry`.
pub fn clause_entry(em: &mut Em<'_>, n: NodeId, params: &[(weft_ir::LocalId, Tree)]) -> R {
    super::templates::entry(em, n, params)?;
    // A parameter that holds a linear closure of a perform (O3-7, plan stage
    // F16): the clause must run it or give it on (W0601 at its end).
    for (l, v) in params {
        let k = em.key(*l)?;
        super::templates::mark_fn_linear(em, k, &v.flat());
    }
    let kont = em.p.body(em.body).and_then(|b| b.kont).map(|(k, _)| k);
    if let Some(k) = kont {
        let key = em.key(k)?;
        if let Some(s) = em.s_var(key) {
            em.facts.rebound_at.push((s, n));
            em.facts.empty_at.push((s, n));
        }
    }
    Ok(())
}

/// The function values of the parameters of a clause that can wait at a
/// `multi` operation of a handler of a caller: each node that runs the clause
/// gives such a parameter a new value.
///
/// The `Post` nodes of such a clause have edges from the nodes of the site.
/// A change in the site before the operation does not count there.
///
/// # Errors
///
/// Returns `AlphaError::BadPlace` if a parameter does not exist.
pub fn fn_params_bind(em: &mut Em<'_>, params: &[(weft_ir::LocalId, Tree)]) -> R {
    for (l, v) in params {
        let flat = v.flat();
        if flat.fns.is_empty() || flat.refs.is_empty() {
            continue;
        }
        let k = em.key(*l)?;
        if let Some(s) = em.s_var(k) {
            let body = em.body;
            let runs = em.hx.runs.iter().filter(|r| r.clause == body && !r.post);
            em.facts.rebound_at.extend(runs.map(|r| (s, r.node)));
        }
    }
    Ok(())
}

/// The blocks of body `bid` (clause body `c`, or a scope body of its chain
/// with a resume point, plan stage R0z Z5) in the `pre` part (from the
/// entry, up to and with the resume points) and in the `post` part (from the
/// block after each resume point), by the normal edges. A `scope` whose
/// scope body has a resume point of `c` (`clause::resume_scope`) is a resume
/// point too: the `pre` part goes on after it only if its scope body can end
/// with no resume point, and the `post` part starts after it.
fn regions(
    p: &Program,
    bid: BodyId,
    b: &weft_ir::Body,
    c: BodyId,
) -> (BTreeSet<BlockId>, BTreeSet<BlockId>) {
    let walk = |starts: Vec<BlockId>, stop: bool| {
        let mut seen: BTreeSet<BlockId> = BTreeSet::new();
        let mut work = starts;
        while let Some(x) = work.pop() {
            if !seen.insert(x) {
                continue;
            }
            let Some(blk) = b.blocks.get(x.index()) else {
                continue;
            };
            if stop && clause::resume_term(p, bid, x, &blk.term.kind) {
                continue;
            }
            if stop {
                if let Some(sb) = clause::resume_scope(p, bid, &blk.term.kind, c) {
                    if !clause::lands_in(p, sb, c) {
                        continue;
                    }
                }
            }
            work.extend(blk.term.kind.normal_successors());
        }
        seen
    };
    let pre = walk(vec![b.entry], true);
    let nexts: Vec<BlockId> = b
        .blocks
        .iter()
        .enumerate()
        .flat_map(|(i, blk)| match blk.term.kind {
            TermKind::Resume { next, .. } => vec![next],
            // A runtime resume node (plan stage R0z Z4b).
            ref t
                if p.resume_run_at(bid, BlockId(u32::try_from(i).unwrap_or(u32::MAX)))
                    .is_some() =>
            {
                t.normal_successors()
            }
            ref t if clause::resume_scope(p, bid, t, c).is_some() => t.normal_successors(),
            _ => Vec::new(),
        })
        .collect();
    let post = walk(nexts, false);
    (pre, post)
}

/// The blocks of the `pre` part, of the `post` part, and the resume points
/// of a body of [`clause_nodes`].
type ClauseParts = (BTreeSet<BlockId>, BTreeSet<BlockId>, BTreeSet<BlockId>);

/// The nodes of the `pre` part and of the `post` part of clause body `c`,
/// with the nodes of the handled bodies and scope bodies that splice into
/// it (the region of the block of their `handle` or `scope`).
///
/// A scope body of the chain of the clause with a resume point (plan stage
/// R0z Z5, `clause::scope_resumes`) has parts of its own ([`regions`]): a
/// node of its `pre` part runs where the `Main` node of its `scope` runs,
/// and a node of its `post` part runs after a resume point. The nodes of
/// the `scope` after its scope body (`Exit`, `FrameEnd`) run after a resume
/// point too.
fn clause_nodes(p: &Program, ix: &Index, c: BodyId) -> (HashSet<NodeId>, HashSet<NodeId>) {
    let mut pre = HashSet::new();
    let mut post = HashSet::new();
    let Some(b) = p.body(c) else {
        return (pre, post);
    };
    // The parts of the blocks of the clause and of each scope body of its
    // chain with a resume point.
    let mut parts: HashMap<BodyId, ClauseParts> = HashMap::new();
    let mut own_scope: HashMap<BodyId, bool> = HashMap::new();
    // The block of the body around a spliced body `x` whose terminator runs
    // it.
    let site_block = |x: BodyId| -> Option<(BodyId, BlockId)> {
        let xb = p.bodies.get(x.index())?;
        let site = xb.parent?;
        let s = p.body(site)?;
        let blk = s
            .blocks
            .iter()
            .position(|blk| match (xb.kind, &blk.term.kind) {
                (BodyKind::Handled(h), TermKind::Handle { handler, .. }) => *handler == h,
                (BodyKind::Scope(k), TermKind::Scope { scope, .. }) => *scope == k,
                _ => false,
            })?;
        Some((site, BlockId(u32::try_from(blk).ok()?)))
    };
    // The part of a node of body `x` at block `block` (`pre`, `post`).
    let mut class = |key: &NodeKey| -> Option<(bool, bool)> {
        // The chain from the body of the node up to the clause.
        let mut chain: Vec<(BodyId, BlockId, u32, Phase)> =
            vec![(key.body, key.block, key.at, key.phase)];
        for _ in 0..=p.bodies.len() {
            let &(x, ..) = chain.last()?;
            if x == c {
                break;
            }
            let xb = p.bodies.get(x.index())?;
            // A handled body or a scope body splices into the clause at the
            // terminator of its `handle` or `scope` (a scope body from stage
            // R0e fix 2: its code and its spawns run at the nodes that run
            // the clause too).
            if !matches!(xb.kind, BodyKind::Handled(_) | BodyKind::Scope(_)) {
                return None;
            }
            let (site, blk) = site_block(x)?;
            chain.push((site, blk, TERM, Phase::Main));
        }
        if chain.last().map(|x| x.0) != Some(c) {
            return None;
        }
        // From the clause down: the part of each level.
        let mut out = (true, false);
        for &(x, block, at, phase) in chain.iter().rev() {
            let own = x == c
                || *own_scope.entry(x).or_insert_with(|| {
                    matches!(
                        p.body(x).map(|d| d.kind),
                        Some(BodyKind::Scope(_) | BodyKind::Handled(_))
                    ) && clause::scope_resumes(p, x, c)
                });
            if !own {
                // A body with no resume point runs where its site runs.
                break;
            }
            let xb = p.body(x)?;
            let (pre_b, post_b, points) = parts.entry(x).or_insert_with(|| {
                let (pre_b, post_b) = regions(p, x, xb, c);
                let points: BTreeSet<BlockId> = xb
                    .blocks
                    .iter()
                    .enumerate()
                    .filter(|(i, blk)| {
                        let k = BlockId(u32::try_from(*i).unwrap_or(u32::MAX));
                        clause::resume_term(p, x, k, &blk.term.kind)
                            || clause::resume_scope(p, x, &blk.term.kind, c).is_some()
                    })
                    .map(|(i, _)| BlockId(u32::try_from(i).unwrap_or(u32::MAX)))
                    .collect();
                (pre_b, post_b, points)
            });
            let point = points.contains(&block);
            let after = point && at == TERM && phase != Phase::Main;
            let lpre = pre_b.contains(&block) && !after;
            let lpost = post_b.contains(&block) || after;
            out = (out.0 && lpre, lpost || (lpre && out.1));
        }
        Some(out)
    };
    // The clause and the handled bodies and scope bodies that splice into it.
    let mut bodies = vec![c];
    let mut i = 0;
    while let Some(&x) = bodies.get(i) {
        i += 1;
        bodies.extend(ix.kids.get(&x).into_iter().flatten().copied().filter(|&k| {
            p.body(k)
                .is_some_and(|d| matches!(d.kind, BodyKind::Handled(_) | BodyKind::Scope(_)))
        }));
    }
    for (key, n) in ix.nodes(&bodies) {
        let n = *n;
        if key.dest != NORMAL {
            continue;
        }
        // The `Copy` node of a node of the clause that a later `resume` runs
        // again (stage R0k-c2): the re-entry, not code that runs at the node
        // that runs the clause (that node has a `Copy` node of its own).
        if key.phase == Phase::Copy && key.body == c {
            let handle = b
                .blocks
                .get(key.block.index())
                .is_some_and(|blk| matches!(blk.term.kind, TermKind::Handle { .. }));
            if !handle {
                continue;
            }
        }
        if key.phase == Phase::Copy && key.body != c {
            let row = p
                .body(key.body)
                .and_then(|x| x.blocks.get(key.block.index()))
                .is_some_and(|blk| !matches!(blk.term.kind, TermKind::Handle { .. }));
            if row {
                continue;
            }
        }
        let Some((is_pre, is_post)) = class(key) else {
            continue;
        };
        if is_pre {
            pre.insert(n);
        }
        if is_post {
            post.insert(n);
        }
    }
    (pre, post)
}

/// The variables of the locals of body `c` and of the bodies inside it.
fn own_vars(ix: &Index, by_body: &HashMap<BodyId, Vec<VarId>>, c: BodyId) -> HashSet<VarId> {
    ix.subtree(c)
        .iter()
        .flat_map(|b| by_body.get(b).into_iter().flatten().copied())
        .collect()
}

/// The variables of the component by the body of their local.
fn vars_by_body(vars: &Vars) -> HashMap<BodyId, Vec<VarId>> {
    let mut out: HashMap<BodyId, Vec<VarId>> = HashMap::new();
    for k in vars.keys() {
        if let Some(v) = vars.get(k) {
            out.entry(key_body(k)).or_default().push(v);
        }
    }
    out
}

/// The text of the last step of place `q` (the display of `q` after the
/// display of its parent).
fn step_text(facts: &FnFacts, q: PlaceId) -> String {
    let info = facts.place(q);
    let Some(parent) = info.parent else {
        return String::new();
    };
    let pd = &facts.place(parent).display;
    info.display
        .strip_prefix(pd.as_str())
        .map_or_else(|| ".?".to_string(), str::to_string)
}

/// Place `q` with its root replaced by place `base`: the steps of `q` below
/// its root, on `base`.
fn reroot(facts: &mut FnFacts, q: PlaceId, base: PlaceId) -> PlaceId {
    let mut chain: Vec<PlaceId> = Vec::new();
    let mut at = Some(q);
    while let Some(x) = at {
        chain.push(x);
        at = facts.place(x).parent;
    }
    chain.pop();
    let mut out = base;
    for &x in chain.iter().rev() {
        let Some(step) = facts.place(x).steps.last().copied() else {
            continue;
        };
        let text = step_text(facts, x);
        out = facts.child(out, step, &text);
    }
    out
}

/// The places `ps` of the arguments of a clause that runs at node `n`. For
/// a callee that performs, an argument in an `rc` group is the wildcard place
/// of the group: the places that the callee gives (`OpNodes::at`) say which
/// parts of the group it is (none, if the callee has the effect only in its
/// row). A value that the callee runs can give them at another node of the
/// call.
fn exact_places<'a>(
    facts: &FnFacts,
    (hx, calls): (&Handlers, &Instructions),
    n: NodeId,
    ps: impl IntoIterator<Item = &'a PlaceId>,
) -> BTreeSet<PlaceId> {
    let at_node = hx.op_places.at.iter().chain(&hx.inner_ops.at);
    let at_node = at_node.filter(|x| calls.same(x.0, n));
    let given: Vec<PlaceId> = at_node.flat_map(|x| x.1.iter().copied()).collect();
    let mut out = BTreeSet::new();
    for &q in ps {
        let place = facts.place(q);
        let wide = matches!(place.steps.as_slice(), [x] if weft_facts::is_wild_step(x));
        if wide {
            let parts = given.iter().copied();
            out.extend(parts.filter(|&x| facts.place(x).root == place.root));
        } else {
            out.insert(q);
        }
    }
    out
}

/// The places of the arguments for place `q` below a parameter of a clause.
///
/// They are the places of each run of the clause (`Handlers::runs`), with the
/// handles on the way (ADR 0003), also through the clauses around a run. A
/// place that is not below a parameter of a clause has none.
pub fn argument_places(
    facts: &mut FnFacts,
    roots: &Roots,
    (hx, calls): (&Handlers, &Instructions),
    q: PlaceId,
) -> BTreeSet<PlaceId> {
    let mut out = BTreeSet::new();
    let mut work = vec![q];
    while let Some(q) = work.pop() {
        let (b, i, held) = match roots.role(facts.place(q).root) {
            Some(Role::Param(b, i)) => (b, i as usize, false),
            Some(Role::Held(b, i)) => (b, i as usize, true),
            _ => continue,
        };
        for r in hx.runs.iter().filter(|r| r.clause == b) {
            let bases = if held { &r.helds } else { &r.args };
            let bases = bases.get(i).into_iter().flatten();
            for base in exact_places(facts, (hx, calls), r.node, bases) {
                let x = reroot(facts, q, base);
                if out.insert(x) {
                    work.push(x);
                }
            }
            out.extend(r.deps.get(i).into_iter().flatten().copied());
        }
    }
    out
}

/// σ of one run of a clause: the places of each parameter and what the
/// references behind it point into.
#[derive(Clone, Debug, Default)]
struct Sigma {
    /// σ(`Param(i)`).
    args: Vec<Vec<PlaceId>>,
    /// σ(`Held(i)`).
    helds: Vec<Vec<PlaceId>>,
    /// The handle places that the places of each argument depend on.
    deps: Vec<Vec<PlaceId>>,
}

impl Sigma {
    /// Adds the places of `o`.
    fn join(&mut self, o: &Self) {
        for (i, ps) in o.args.iter().enumerate() {
            if self.args.len() <= i {
                self.args.resize(i + 1, Vec::new());
            }
            if let Some(mine) = self.args.get_mut(i) {
                mine.extend(ps.iter().copied());
                mine.sort();
                mine.dedup();
            }
        }
        for (i, ps) in o.helds.iter().enumerate() {
            if self.helds.len() <= i {
                self.helds.resize(i + 1, Vec::new());
            }
            if let Some(mine) = self.helds.get_mut(i) {
                mine.extend(ps.iter().copied());
                mine.sort();
                mine.dedup();
            }
        }
        for (i, ps) in o.deps.iter().enumerate() {
            if self.deps.len() <= i {
                self.deps.resize(i + 1, Vec::new());
            }
            if let Some(mine) = self.deps.get_mut(i) {
                mine.extend(ps.iter().copied());
                mine.sort();
                mine.dedup();
            }
        }
    }
}

/// How a place of a clause maps at a run node.
enum Mapped {
    /// A place of the parameter `i` of the clause, on these places.
    Param(u32, Vec<PlaceId>),
    /// A place outside the clause: the same place.
    Same(PlaceId),
    /// A place of a local of the clause: not seen outside it.
    Own,
}

/// What a place of a clause maps to at a run node.
struct Mapper<'a> {
    /// The program.
    p: &'a Program,
    /// The `S` variables of the locals of the component (a new value of one
    /// in a clause is an `overwrites` at the run node).
    locals: &'a HashSet<VarId>,
    /// The roots of the component.
    roots: &'a Roots,
    /// The clause body.
    clause: BodyId,
    /// The nodes of the clause that run a function value of a parameter of
    /// the clause, with the index of the parameter (O3-7, plan stage F16):
    /// a change there is a change of the run of that argument of the
    /// perform, with its root.
    param_runs: &'a HashMap<NodeId, u32>,
    /// The root places that each variable of a local of the component owns
    /// (`owner`): a move or a new value of the variable in a clause changes
    /// them.
    owned: &'a HashMap<VarId, Vec<PlaceId>>,
}

impl Mapper<'_> {
    /// Place `q` of the clause at a run node with σ `s`.
    fn map(&self, facts: &mut FnFacts, s: &Sigma, q: PlaceId) -> Mapped {
        let root = facts.place(q).root;
        match self.roots.role(root) {
            Some(Role::Param(b, i)) if b == self.clause => {
                let bases = s.args.get(i as usize).cloned().unwrap_or_default();
                Mapped::Param(i, bases.into_iter().map(|b| reroot(facts, q, b)).collect())
            }
            Some(Role::Held(b, i)) if b == self.clause => {
                let bases = s.helds.get(i as usize).cloned().unwrap_or_default();
                Mapped::Param(i, bases.into_iter().map(|b| reroot(facts, q, b)).collect())
            }
            Some(Role::Local(k) | Role::Cell(k)) if inside(self.p, k.0, self.clause) => Mapped::Own,
            _ => Mapped::Same(q),
        }
    }

    /// The parameter of the clause that place `q` is below, if any.
    fn param_of(&self, facts: &FnFacts, q: PlaceId) -> Option<u32> {
        match self.roots.role(facts.place(q).root) {
            Some(Role::Param(b, i) | Role::Held(b, i)) if b == self.clause => Some(i),
            _ => None,
        }
    }

    /// The places of place `q` at a run node with σ `s`.
    fn places(&self, facts: &mut FnFacts, s: &Sigma, q: PlaceId) -> Vec<PlaceId> {
        match self.map(facts, s, q) {
            Mapped::Param(_, ps) => ps,
            Mapped::Same(q) => vec![q],
            Mapped::Own => Vec::new(),
        }
    }
}

/// The tables that [`project`] reads.
pub struct Tables<'a> {
    /// The program.
    pub p: &'a Program,
    /// The types.
    pub tys: &'a TyTable,
    /// The roots of the component.
    pub roots: &'a Roots,
    /// The variables of the component.
    pub vars: &'a Vars,
    /// The nodes of the component.
    pub table: &'a NodeTable,
}

/// `spared_at(V, n)` of each variable `V` of a local outside the handled
/// bodies `hs` (ADR 0005, `docs/ir.md` 6.5): each abort of node `n` goes to
/// a local handler whose handled body is in `hs`, and the unwinding of the
/// handled body does not reach the variable. If a node of the clause part
/// `nodes` can abort (other than a `resume`, whose aborts are of the
/// handled body), the abort can go further: no variable is spared.
fn spare(
    p: &Program,
    facts: &mut FnFacts,
    cands: &[(BodyId, VarId)],
    (n, hs): (NodeId, &[BodyId]),
) {
    facts.spared_at.extend(
        cands
            .iter()
            .filter(|(b, _)| !hs.iter().any(|&hb| inside(p, *b, hb)))
            .map(|&(_, v)| (v, n)),
    );
}

/// Whether a node of the clause part `nodes` can resume a `multi`
/// continuation of a handler other than the handler of the clause: a
/// `multi` node (an operation, or a call, of an effect that goes past the
/// function), or a perform of an operation of a local handler whose clause
/// can resume more than once. A `resume` of the clause resumes only the
/// handled body, so it is not counted. Such a resume copies frames outside
/// the handled body of the clause, so it can copy a value that the handler
/// of the clause spares.
fn copies_more(
    facts: &FnFacts,
    part: &FnFacts,
    nodes: &HashSet<NodeId>,
    resumes: &HashSet<NodeId>,
) -> bool {
    let at = |x: &NodeId| nodes.contains(x) && !resumes.contains(x);
    part.multi_at.iter().any(at)
        || part.performs_at.iter().any(|(x, c)| {
            at(x)
                && (facts.clause_multi.contains(c) || part.clause_multi.contains(c))
                && !part.performs_once_at.contains(&(*x, *c))
                && !facts.performs_once_at.contains(&(*x, *c))
        })
}

/// Whether a perform of effect `e` past the function can resume a `multi`
/// continuation: the effect has a `multi` operation, or the program does
/// not declare it.
fn escape_copies(tys: &weft_ir::TyTable, e: &str) -> bool {
    tys.effects()
        .iter()
        .find(|d| d.identity == e)
        .is_none_or(|d| d.ops.iter().any(|o| o.multi))
}

/// The body of the local of variable key `k`.
const fn key_body(k: &VarKey) -> BodyId {
    match k {
        VarKey::S(b, _)
        | VarKey::H(b, _)
        | VarKey::U(b, _)
        | VarKey::C(b, _)
        | VarKey::E(b, _)
        | VarKey::D(b, _, _)
        | VarKey::W(b, _, _)
        | VarKey::N(b, _, _, _) => *b,
    }
}

/// The number of clause bodies on the parent chain of body `b` (with `b`).
fn clause_depth(p: &Program, b: BodyId) -> usize {
    let mut n = 0;
    let mut at = Some(b);
    for _ in 0..=p.bodies.len() {
        let Some(x) = at.and_then(|x| p.bodies.get(x.index())) else {
            break;
        };
        if matches!(x.kind, BodyKind::Clause(..)) {
            n += 1;
        }
        at = x.parent;
    }
    n
}

/// The runs of the clauses, in the order in which [`project`] copies them.
///
/// A copy of a clause takes the facts that the clause has at that time. So
/// each run at a node of clause `c` comes before each run of `c`. A clause
/// that can run itself again (through a closure that its handled body stores
/// outside) has no such order: the runs of the deepest nodes come first there.
fn inner_first<'r>(
    p: &Program,
    runs: &'r [ClauseRun],
    clause_of: &HashMap<NodeId, BodyId>,
) -> Vec<&'r ClauseRun> {
    let mut deep: Vec<&ClauseRun> = runs.iter().collect();
    deep.sort_by_key(|r| std::cmp::Reverse(clause_depth(p, r.at)));
    let mut inside: HashMap<BodyId, Vec<usize>> = HashMap::new();
    for (i, r) in deep.iter().enumerate() {
        if let Some(&c) = clause_of.get(&r.node) {
            inside.entry(c).or_default().push(i);
        }
    }
    let mut out = Vec::with_capacity(deep.len());
    let mut seen = vec![false; deep.len()];
    // The entry `(i, true)` is run `i` after the runs in its clause.
    let mut work: Vec<(usize, bool)> = (0..deep.len()).rev().map(|i| (i, false)).collect();
    while let Some((i, ready)) = work.pop() {
        let Some(r) = deep.get(i) else { continue };
        if ready {
            out.push(*r);
        } else if let Some(s) = seen.get_mut(i).filter(|s| !**s) {
            *s = true;
            work.push((i, true));
            let first = inside.get(&r.clause).into_iter().flatten().rev();
            work.extend(first.map(|&j| (j, false)));
        }
    }
    out
}

/// The runs of values of the interface in clauses, at the nodes that run them.
///
/// `clause_runs` has the clause, the value, and the node of the clause
/// (stage R0e fix 4). The run is at the perform for a node of the part before
/// the first resume point, and at `Post` for a node after it. A task that runs
/// at such a node runs while the body runs the value (`Run::during`).
pub fn clause_run_at(
    p: &Program,
    table: &NodeTable,
    hx: &Handlers,
    clause_runs: &[(BodyId, (u32, bool, NodeId))],
) -> Vec<(u32, bool, NodeId)> {
    runs_at(p, table, hx, clause_runs, None)
}

/// The runs `clause_turns` of values of the interface in clauses, at the nodes
/// that run the clauses.
///
/// See [`clause_run_at`]. They are for `Run::turns` (hole hunt round 26). The
/// order in the clause itself goes to `TurnAt::turns`. A call can run a clause
/// more than once.
pub fn clause_turns(
    p: &Program,
    table: &NodeTable,
    hx: &Handlers,
    facts: &FnFacts,
    clause_turns: &[(BodyId, crate::analysis::tasks::TurnAt)],
) -> Vec<crate::analysis::tasks::TurnAt> {
    use crate::analysis::tasks::{turns, TurnAt};
    let mut by: BTreeMap<BodyId, Vec<TurnAt>> = BTreeMap::new();
    for (c, t) in clause_turns {
        by.entry(*c).or_default().push(t.clone());
    }
    let calls: BTreeSet<NodeId> = hx
        .runs
        .iter()
        .filter(|r| r.given.is_some())
        .map(|r| r.node)
        .collect();
    let mut out = Vec::new();
    for (c, at) in by {
        let inside = turns(facts, &at);
        let runs: Vec<(BodyId, (u32, bool, NodeId))> =
            at.iter().map(|t| (c, (t.key.0, t.key.1, t.node))).collect();
        for (param, capture, node) in clause_run_at(p, table, hx, &runs) {
            let key = (param, capture);
            let one = |t: &TurnAt| t.key == key && t.again;
            let many = at.iter().filter(|t| t.key == key).count() > 1;
            out.push(TurnAt {
                node,
                key,
                turns: inside.get(&key).cloned().unwrap_or_default(),
                clause: Some(c),
                again: many || at.iter().any(one) || calls.contains(&node),
            });
        }
    }
    out
}

/// The runs of [`clause_run_at`] at a perform of the operation of the clause.
///
/// A run before the first resume point counts if its node performs the
/// operation. At a call the facts give a run for each clause of the handler
/// whose effect the callee can perform, with no regard to the operation. Such a
/// run counts if the callee can perform the operation
/// ([`Handlers::perform_counts`]; each operation if their order is not known).
/// A run after the resume points (at the `Post` node of the `handle`) counts
/// only if the clause also has such a run: the facts give a `Post` run for
/// each clause of the handler, also for an operation that the handled body
/// does not perform (plan stage R0z Z9c-A, review rounds 2 and 3, B2 and
/// B3).
///
/// Before hole hunt round 25, no run at a call counted. So a clause that ran a
/// value of the interface there, while a task of the body ran, was not in the
/// `with` of the task (`analysis::tasks::clause_with`).
pub fn clause_perform_run_at(
    (p, tys, table): (&Program, &weft_ir::TyTable, &NodeTable),
    hx: &Handlers,
    clause_runs: &[(BodyId, (u32, bool, NodeId))],
) -> Vec<(u32, bool, NodeId)> {
    let performs = |r: &crate::analysis::clause::ClauseRun| {
        if r.given.is_none() {
            return true;
        }
        let Some(h) = p.handlers.get(r.handler.index()) else {
            return true;
        };
        let op = h.clauses.iter().find(|(_, b)| *b == r.clause);
        let effect = tys.effects().get(h.effect.index());
        let (Some((op, _)), Some(effect)) = (op, effect) else {
            return true;
        };
        hx.perform_counts
            .get(&(r.node, effect.identity.clone()))
            .and_then(|c| c.order.as_ref())
            .is_none_or(|o| {
                let mut all = o.first.iter().chain(&o.lead).chain(&o.follow);
                all.any(|k| *k == op.0)
            })
    };
    runs_at(p, table, hx, clause_runs, Some(&performs))
}

/// The code of clauses that runs at a call while a task of the callee runs.
///
/// `slots` has the tasks of the call slots, with each operation that the callee
/// performs while the task runs (`tasks::WaitRaw::slots`). The code of the
/// clause before its first resume point runs at that perform, and so does a
/// clause of an outer handler that this code performs an operation of. The
/// code after the resume point is not here: the handled body has ended, or it
/// resumed again.
pub fn clause_slot_code(
    (p, tys, table): (&Program, &weft_ir::TyTable, &NodeTable),
    facts: &FnFacts,
    hx: &Handlers,
    clause_runs: &[(BodyId, (u32, bool, NodeId))],
    slots: &[crate::analysis::tasks::SlotWait],
) -> crate::analysis::tasks::SlotCode {
    let mut out = crate::analysis::tasks::SlotCode::default();
    if slots.is_empty() {
        return out;
    }
    let ix = Index::new(p, table);
    let mut pre_of: HashMap<BodyId, HashSet<NodeId>> = HashMap::new();
    let mut seen: HashSet<(weft_facts::TaskId, BodyId)> = HashSet::new();
    let mut work = Vec::new();
    for r in hx.runs.iter().filter(|r| !r.post && r.given.is_some()) {
        let Some(h) = p.handlers.get(r.handler.index()) else {
            continue;
        };
        let Some(effect) = tys.effects().get(h.effect.index()) else {
            continue;
        };
        let op = h
            .clauses
            .iter()
            .find(|(_, b)| *b == r.clause)
            .map(|(k, _)| k.0);
        work.extend(
            slots
                .iter()
                .filter(|(n, _, (e, k))| {
                    *n == r.node && *e == effect.identity && (k.is_none() || *k == op)
                })
                .map(|&(_, t, _)| (t, r.clause)),
        );
    }
    while let Some((t, c)) = work.pop() {
        if !seen.insert((t, c)) {
            continue;
        }
        let pre = pre_of.entry(c).or_insert_with(|| clause_nodes(p, &ix, c).0);
        for &(_, (param, capture, m)) in clause_runs.iter().filter(|(b, _)| *b == c) {
            if pre.contains(&m) {
                out.with.push((t, param, capture));
            }
        }
        for (rows, write) in [
            (&facts.mutates_at, true),
            (&facts.lends_mut, true),
            (&facts.reads_at, false),
        ] {
            let mine = rows.iter().filter(|(m, _)| pre.contains(m));
            out.places.extend(mine.map(|&(_, q)| (t, q, write)));
        }
        let sends = facts.escapes_at.iter().filter(|(m, _)| pre.contains(m));
        out.slots
            .extend(sends.map(|(m, e)| (*m, t, (e.clone(), None))));
        let inner = hx.runs.iter().filter(|r| !r.post && pre.contains(&r.node));
        work.extend(inner.map(|r| (t, r.clause)));
    }
    out
}

/// [`clause_run_at`], or [`clause_perform_run_at`] with `performs`: true for a
/// run whose node performs the operation of the clause.
///
/// The node of a run can be in another clause (a handler in a clause). The run
/// is also at each node that runs that clause.
fn runs_at(
    p: &Program,
    table: &NodeTable,
    hx: &Handlers,
    clause_runs: &[(BodyId, (u32, bool, NodeId))],
    performs: Option<&dyn Fn(&crate::analysis::clause::ClauseRun) -> bool>,
) -> Vec<(u32, bool, NodeId)> {
    let mut out = BTreeSet::new();
    let mut work: Vec<(BodyId, (u32, bool, NodeId))> = clause_runs.to_vec();
    if work.is_empty() {
        return Vec::new();
    }
    let ix = Index::new(p, table);
    let clauses: BTreeSet<BodyId> = hx.runs.iter().map(|r| r.clause).collect();
    let regions: BTreeMap<BodyId, (HashSet<NodeId>, HashSet<NodeId>)> = clauses
        .into_iter()
        .map(|c| (c, clause_nodes(p, &ix, c)))
        .collect();
    while let Some((c, (param, capture, m))) = work.pop() {
        let Some((pre, post)) = regions.get(&c) else {
            continue;
        };
        // The clause runs at a perform of its operation, before its first
        // resume point.
        let mut mine = hx.runs.iter().filter(|r| r.clause == c && !r.post);
        let performed = performs.is_none_or(|f| mine.any(f));
        for r in hx.runs.iter().filter(|r| r.clause == c) {
            let runs = if r.post {
                performed && post.contains(&m)
            } else {
                performs.is_none_or(|f| f(r)) && pre.contains(&m)
            };
            if runs && out.insert((param, capture, r.node)) {
                let around = regions
                    .iter()
                    .filter(|(_, (a, b))| a.contains(&r.node) || b.contains(&r.node));
                work.extend(around.map(|(&d, _)| (d, (param, capture, r.node))));
            }
        }
    }
    out.into_iter().collect()
}

/// True if the task of spawn site `site` starts and ends in a run of clause
/// `c` (stage R0e fix 2, R2-B1 of the review): a spawn on the capability of a
/// scope whose scope body is in the clause (through handled bodies and scope
/// bodies), or a branch of a `fork` there. Such a task does not start at the
/// node that runs the clause. A join of a task of an outer scope in the
/// clause, also on each path, does not make it a task of the clause.
fn owned_by_clause(p: &Program, hx: &Handlers, site: weft_ir::SpawnId, c: BodyId) -> bool {
    let inside = |b: BodyId| {
        let mut at = b;
        for _ in 0..=p.bodies.len() {
            if at == c {
                return true;
            }
            let Some(x) = p.bodies.get(at.index()) else {
                return false;
            };
            match (x.kind, x.parent) {
                (BodyKind::Handled(_) | BodyKind::Scope(_), Some(up)) => at = up,
                _ => return false,
            }
        }
        false
    };
    let Some(d) = p.spawns.get(site.index()) else {
        return false;
    };
    if d.fork {
        return p.bodies.iter().enumerate().any(|(i, b)| {
            b.blocks.iter().any(|blk| {
                matches!(&blk.term.kind, TermKind::Fork { sites, .. } if sites.contains(&site))
            }) && inside(BodyId(u32::try_from(i).unwrap_or(u32::MAX)))
        });
    }
    let scope = d
        .scope
        .or_else(|| hx.site_scopes.get(&site).and_then(|r| r.end(p)));
    scope
        .and_then(|k| p.scopes.get(k.index()))
        .is_some_and(|sd| inside(sd.body))
}

/// True if each path of the clause from the start `n` of task `task` passes
/// a `joined_at` node of the task before it leaves the nodes of the clause
/// (`pre`, `post`) or reaches a `resume` of clause `c` (stage R0e fix 4): the
/// task ends in the run of the clause. A path that leaves the clause (an end
/// with no `resume`, an abort) or a `resume` that runs the rest of the
/// handled body while the task runs makes the task run past the clause.
fn joined_in_clause(
    facts: &FnFacts,
    hx: &Handlers,
    (task, n): (weft_facts::TaskId, NodeId),
    c: BodyId,
    (pre, post): (&HashSet<NodeId>, &HashSet<NodeId>),
) -> bool {
    let joins: HashSet<NodeId> = facts
        .joined_at
        .iter()
        .filter(|(t, _)| *t == task)
        .map(|(_, m)| *m)
        .collect();
    if joins.is_empty() {
        return false;
    }
    let resumes: HashSet<NodeId> = hx
        .resumes
        .iter()
        .filter(|(_, _, b)| *b == c)
        .map(|(m, _, _)| *m)
        .collect();
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    let mut seen: HashSet<NodeId> = HashSet::new();
    let mut work: Vec<NodeId> = succ.get(&n).cloned().unwrap_or_default();
    if work.is_empty() {
        return false;
    }
    while let Some(q) = work.pop() {
        if joins.contains(&q) || !seen.insert(q) {
            continue;
        }
        // A `resume`, a node outside the clause, or an end of the clause (a
        // node with no edge: its `Return`).
        let next = succ.get(&q).map_or(&[][..], Vec::as_slice);
        if resumes.contains(&q) || !(pre.contains(&q) || post.contains(&q)) || next.is_empty() {
            return false;
        }
        work.extend(next.iter().copied());
    }
    true
}

/// The facts of the clauses at the nodes that run them (see the module
/// text): the `pre` part at each perform, the `post` part at `Post`, then
/// the rest of the handled body at each `Resume`.
pub fn project(t: &Tables<'_>, facts: &mut FnFacts, hx: &Handlers) -> LateUses {
    let p = t.p;
    let _ = t.tys;
    let ix = Index::new(p, t.table);
    // The join of σ over the runs of a clause (for `Post`).
    let joined = joined_sigma(hx);
    let locals: HashSet<VarId> = t
        .vars
        .keys()
        .filter(|k| matches!(k, VarKey::S(..)))
        .filter_map(|k| t.vars.get(k))
        .collect();
    let mut owned_roots: HashMap<VarId, Vec<PlaceId>> = HashMap::new();
    for (k, r) in t.roots.local_roots() {
        if let Some(v) = t.vars.get(&VarKey::S(k.0, k.1)) {
            owned_roots.entry(v).or_default().push(r);
        }
    }
    let by_body = vars_by_body(t.vars);
    let mut regions: HashMap<BodyId, (HashSet<NodeId>, HashSet<NodeId>)> = HashMap::new();
    for r in &hx.runs {
        regions
            .entry(r.clause)
            .or_insert_with(|| clause_nodes(p, &ix, r.clause));
    }
    let param_runs = param_run_nodes(p, t.table, regions.keys().copied());
    // A task that a clause starts in a scope of the site (plan stage F19,
    // O3-12): it starts at each node that runs the part of the clause with
    // its spawn (the perform for the part before the first resume point,
    // `Post` for the part after it).
    // A task that the clause also ends (a task of a scope inside the clause,
    // stage R0e fix 2) starts and ends in the run of the clause: it does not
    // start at the node that runs the clause.
    let mut starts = Vec::new();
    let site_of: HashMap<weft_facts::TaskId, weft_ir::SpawnId> =
        hx.task_ids.iter().map(|(&s, &t)| (t, s)).collect();
    for &(task, n) in &facts.spawned_at {
        for r in &hx.runs {
            let Some((pre, post)) = regions.get(&r.clause) else {
                continue;
            };
            if site_of
                .get(&task)
                .is_some_and(|&site| owned_by_clause(p, hx, site, r.clause))
            {
                continue;
            }
            if joined_in_clause(facts, hx, (task, n), r.clause, (pre, post)) {
                continue;
            }
            if (!r.post && pre.contains(&n)) || (r.post && post.contains(&n)) {
                starts.push((task, r.node));
            }
        }
    }
    facts.spawned_at.extend(starts);
    let mut owned: HashMap<BodyId, HashSet<VarId>> = HashMap::new();
    // The rows of the facts at the nodes of each clause: each run of the
    // clause reads these, and a run node in a clause adds its rows to the
    // rows of that clause.
    let mut clause_of: HashMap<NodeId, BodyId> = HashMap::new();
    for (&c, (pre, post)) in &regions {
        for &x in pre.iter().chain(post) {
            clause_of.insert(x, c);
        }
    }
    let mut parts: HashMap<BodyId, FnFacts> = clause_rows(facts, &clause_of);
    // The nodes whose callee runs code of a caller before an operation, and
    // what this code changes ([`late_uses`]).
    let first = || hx.op_places.first.iter().chain(&hx.inner_ops.first);
    let op_first: HashSet<(NodeId, &str)> = first()
        .flat_map(|f| f.op_first.iter().map(|e| (f.node, e.as_str())))
        .collect();
    let run_first: BTreeSet<NodeId> = first().filter(|f| f.run_first).map(|f| f.node).collect();
    let mut run_changes: HashMap<NodeId, Vec<(NodeId, PlaceId)>> = HashMap::new();
    let run_nodes = call_nodes(t.table, &run_first);
    for &(n, q) in (hx.op_places.run_changes.iter()).chain(&hx.inner_ops.run_changes) {
        for &call in run_nodes.get(&n).into_iter().flatten() {
            run_changes.entry(call).or_default().push((n, q));
        }
    }
    // The moves of the run nodes before the clauses come: the arguments that
    // a call or a perform moves at its `Main` node (follow-up F20.3, B-1).
    let mut late = LateUses {
        run_changes,
        run_nodes,
        moves: facts.moved_at.iter().copied().collect(),
        parts: facts.moved_part.iter().copied().collect(),
        uses: Vec::new(),
        handlers: Vec::new(),
        op_changes: HashMap::new(),
        own_post: HashMap::new(),
        call_changes: HashMap::new(),
        run_rows: HashMap::new(),
        clause_rows: HashMap::new(),
        site_uses: facts.uses.clone(),
        landings: HashMap::new(),
    };
    // The `Main` nodes of the `Resume`s (their aborts are of the handled
    // body), and the variables that `spared_at` can matter for: a linear or
    // `!Move` value (W0602, W0503), and a function value (plan stage R0z Z3,
    // fix 1). A `multi` resume does not copy a `once` closure outside the
    // handled body, and each run of it moves it, so a second run of the rest
    // of the handled body moves a moved value (W0502). The flag `once` of a
    // function value comes later than this pass (`not_many`), so each
    // function value is a candidate, and `prune` keeps the rows of the
    // variables that a rule reads. A continuation, or a value that holds a
    // `once` value in another way (an `Rc` handle), is no candidate: the
    // facts of a second run of the rest do not see a second `resume` or a
    // second run through a handle, so W0503 stays for it.
    let resumes: HashSet<NodeId> = t
        .table
        .iter()
        .filter(|(k, _)| {
            k.at == TERM
                && k.phase == Phase::Main
                && p.body(k.body)
                    .and_then(|b| b.blocks.get(k.block.index()))
                    .is_some_and(|b| matches!(b.term.kind, TermKind::Resume { .. }))
        })
        .map(|(_, &x)| x)
        .collect();
    let cands: Vec<(BodyId, VarId)> = t
        .vars
        .keys()
        .filter_map(|k| t.vars.get(k).map(|v| (key_body(k), v)))
        .filter(|&(_, v)| {
            let info = facts.var(v);
            info.flags.linear || info.flags.immovable || info.callable
        })
        .collect();
    // A run node in a clause gets the facts of the clauses that it runs
    // before that clause goes to its own run nodes: the runs of the deepest
    // clauses first.
    // The depth is not enough: a clause can run at a node of a clause that is
    // nested deeper than the nodes of its own `handle` ([`inner_first`]).
    let order = inner_first(p, &hx.runs, &clause_of);
    // The edges inside each part of each clause, for [`exposed`]. The loop
    // adds no edge.
    let mut all_preds: Preds = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        all_preds.entry(b).or_default().push(a);
    }
    let mut clause_preds: HashMap<(BodyId, bool), Preds> = HashMap::new();
    let (quiet, loud_aborts) = quiet_reruns(p, &ix, facts, hx);
    // The changes of the clauses for the variables of the `rc` groups of
    // the copies of the frames (plan stage R0z Z2, fix 1,
    // [`copy_group_vars`]): the part before the first `resume` at each run
    // node, and the part after it that can reach a later `resume` at each
    // `Post` node.
    let mut rows = ClauseRows::default();
    // The clauses with a resume point in a scope body (plan stage R0z Z5),
    // the rows of their `Post` nodes before the projection, and the rows
    // that each `post` part gives there ([`LateUses::own_post`]).
    let z5: HashSet<BodyId> = hx
        .resumes
        .iter()
        .filter(|(n, _, _)| hx.scope_resumes.contains(n))
        .map(|&(_, _, c)| c)
        .collect();
    let native: HashMap<NodeId, OwnRows> = hx
        .runs
        .iter()
        .filter(|r| z5.contains(&r.clause))
        .map(|r| (r.node, OwnRows::of(facts, Some(r.node))))
        .collect();
    let mut post_rec: HashMap<NodeId, Vec<(BodyId, OwnRows)>> = HashMap::new();
    // The first key of each node in the order of the table, made once: a
    // search of the table for each run node made the work grow with the
    // product of the runs and the nodes.
    // The runs of a clause that moves a linear value of the site and binds
    // a new value to it on each path ([`renew`]).
    let mut renews: Vec<(VarId, NodeId, bool)> = Vec::new();
    // The pairs of `renews` of a clause that changes the value after its
    // `resume`: they get no `renews_at` (ADR 0026 counts only the changes
    // before the `resume`).
    let mut renews_post: HashSet<VarAt> = HashSet::new();
    // The uses of the clauses that end a call with no resume, each with its
    // run node, the `AbortValue` node of its abort and its handler
    // (`Handlers::land_uses`), and the moves of each run at its node.
    let mut land_cands: Vec<(VarId, NodeId, NodeId, HandlerId)> = Vec::new();
    let mut run_moves: Vec<(VarId, NodeId, HandlerId)> = Vec::new();
    // The uses of the clauses that run after a task failed, at the end of
    // the unwinding of the scope (`Handlers::stop_uses`).
    let mut stop_cands: BTreeSet<(VarId, NodeId)> = BTreeSet::new();
    // For `Handlers::after_runs`: the uses of the runs of each second
    // handler, and the moves of each run that a path of the run ends with.
    let mut after_uses: BTreeSet<(NodeId, HandlerId, VarId)> = BTreeSet::new();
    let mut gone: BTreeSet<(NodeId, HandlerId, VarId)> = BTreeSet::new();
    let paired: HashSet<NodeId> = hx.after_runs.keys().map(|k| k.0).collect();
    // The `Main` node of each node that follows one of `after_runs`.
    let main_of: HashMap<NodeId, NodeId> = hx
        .after_runs
        .iter()
        .flat_map(|(k, xs)| xs.iter().map(|&x| (x, k.0)))
        .collect();
    // The pairs (variable, node) whose move or overwrite at the node does
    // not come only from such runs: a fact of the site itself, or a run of
    // another clause at the same node that does not renew the variable.
    // The renew step keeps their facts.
    let mut kept: HashSet<(VarId, NodeId)> = facts
        .moved_at
        .iter()
        .chain(&facts.overwrites)
        .chain(&facts.rebound_at)
        .copied()
        .collect();
    // The pairs of `kept` that the site itself gives, before the runs.
    let site_kept = kept.clone();
    // For each variable and run node: the runs there whose paths each stop
    // with an empty value of the variable after a move (`Held::Empty`), the
    // runs whose paths each stop with a new value after a move, and the
    // runs whose paths each stop with a new value and that do not move it
    // (`Held::New`). The pairs that another run moves or gives a value in
    // another way ([`Settle`]).
    let mut kinds: BTreeMap<VarAt, [usize; 3]> = BTreeMap::new();
    let mut kind_handlers: BTreeMap<VarAt, BTreeSet<HandlerId>> = BTreeMap::new();
    let mut mixed: HashSet<VarAt> = HashSet::new();
    // The overwrites at a run node that a clause gives only after a move of
    // the value on each path (`quiet`), and the overwrites that stay (of the
    // site itself, or of a run that is not quiet). The renew step drops an
    // overwrite of the first set only if the value is live before the node
    // on each path: else the overwrite makes the new value live.
    let mut ow_drop: BTreeSet<(VarId, NodeId)> = BTreeSet::new();
    let mut ow_kept: HashSet<(VarId, NodeId)> = facts
        .overwrites
        .iter()
        .chain(&facts.rebound_at)
        .copied()
        .collect();
    // The number of runs at each run node: a call node can run more than
    // one clause (`call_op_clauses`). For each variable that a run moves or
    // renews at a node: the number of such runs, and if a path of one of
    // them stops with the variable live ([`split_moves`]).
    // The runs of each certain handler (`Handlers::certain_runs`) at a node, and
    // for each variable, the runs of that handler that move it on each path.
    let mut certain_at: HashMap<(NodeId, HandlerId), usize> = HashMap::new();
    let mut certain_moves: HashMap<(VarId, NodeId, HandlerId), usize> = HashMap::new();
    let mut runs_at: HashMap<NodeId, usize> = HashMap::new();
    // The runs of each certain handler at a node that are not later runs
    // (`Handlers::later_runs`), and the pairs (variable, node) that a later
    // run there moves or gives a new value. A later run that does not touch
    // a variable comes after a run of `first`: if each such run ends the
    // variable, the later run does not keep the old value.
    let later = |r: &ClauseRun| !r.post && hx.later_runs.contains(&(r.node, r.handler, r.clause));
    let mut first_at: HashMap<(NodeId, HandlerId), usize> = HashMap::new();
    let mut later_touch: HashSet<(VarId, NodeId)> = HashSet::new();
    for r in &order {
        if regions.contains_key(&r.clause) {
            *runs_at.entry(r.node).or_default() += 1;
            if hx.certain_runs.contains(&(r.node, r.handler)) {
                *certain_at.entry((r.node, r.handler)).or_default() += 1;
                if !later(r) {
                    *first_at.entry((r.node, r.handler)).or_default() += 1;
                }
            }
        }
    }
    // A call whose callee can perform the effect zero times: one more run
    // that does not touch the values of the site.
    for &(n, _) in &hx.maybe_runs {
        if let Some(k) = runs_at.get_mut(&n) {
            *k += 1;
        }
    }
    other_changes(t, facts, hx, &mut late);
    let mut touched: BTreeMap<(VarId, NodeId), (usize, bool)> = BTreeMap::new();
    let mut key_of: HashMap<NodeId, NodeKey> = HashMap::new();
    for (k, &n) in t.table.iter() {
        key_of.entry(n).or_insert(*k);
    }
    let abort_at_site = abort_starts(t.table, facts, &key_of);
    // The body and the block of each node, made at the first run node that
    // needs it ([`slot_drops`]).
    let mut slot_nodes: Option<HashMap<NodeId, (BodyId, BlockId)>> = None;
    // The spares of the runs with a local handler, the nodes with a run
    // whose clause can abort past the function (or with no clause part),
    // and the nodes with a run whose clause can resume a `multi`
    // continuation of another handler (or with no clause part). A call node
    // can run more than one clause: a spare holds only if no run at the
    // node aborts (W0602) or copies more frames (W0503).
    let mut spare_runs: Vec<(NodeId, &[BodyId])> = Vec::new();
    // The clauses whose parts have the moves in part ([`split_moves`]).
    let mut split: HashSet<BodyId> = HashSet::new();
    let mut abort_at: HashSet<NodeId> = HashSet::new();
    // The nodes of the clause parts that can abort, for each run node with
    // a local handler. An abort at such a node can land at a local handler
    // outside the handled bodies of the run node: then it does not reach a
    // value outside that handler.
    let mut abort_via: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    let mut copy_at: HashSet<NodeId> = HashSet::new();
    let mut loud_posts: Vec<(NodeId, HandlerId)> = Vec::new();
    let mut spare_post: Vec<(NodeId, BodyId)> = Vec::new();
    let calls = if hx.op_places.at.is_empty() && hx.inner_ops.at.is_empty() {
        Instructions::default()
    } else {
        t.table.instructions()
    };
    let mut given_rows: HashMap<BodyId, GivenRows> = HashMap::new();
    let given_index = GivenIndex::new(t, facts);
    for r in order {
        let Some((pre, post)) = regions.get(&r.clause) else {
            abort_at.insert(r.node);
            copy_at.insert(r.node);
            continue;
        };
        let nodes = if r.post { post } else { pre };
        let own = owned
            .entry(r.clause)
            .or_insert_with(|| own_vars(&ix, &by_body, r.clause));
        let s = if r.post {
            joined.get(&r.clause).cloned().unwrap_or_default()
        } else {
            Sigma {
                args: r.args.clone(),
                helds: r.helds.clone(),
                deps: r.deps.clone(),
            }
        };
        let cap = hx.ids.get(&r.handler).map(|x| x.1);
        let m = Mapper {
            p,
            locals: &locals,
            roots: t.roots,
            clause: r.clause,
            param_runs: &param_runs,
            owned: &owned_roots,
        };
        let empty = FnFacts::default();
        // A node of the clause that runs other clauses can move a value on
        // some of its paths only. The copy must know that now: the step
        // after the loop is too late for it (W0601).
        if split.insert(r.clause) {
            if let Some(part) = parts.get_mut(&r.clause) {
                let certain = (&certain_at, &first_at);
                let full = moved_in_full(&certain_moves, &touched, &later_touch, certain);
                split_moves(part, &runs_at, &touched, &full);
            }
        }
        let part = parts.get(&r.clause).unwrap_or(&empty);
        let mut new = copy_part(
            facts,
            part,
            &m,
            (nodes, own),
            (&s, &r.ins, r.given.as_deref()),
            (r.node, cap),
        );
        // What the first part of the clause does to its own locals that a
        // variable outside the clause points into ([`own_rows`]).
        if !r.post {
            let own = given_rows.entry(r.clause).or_insert_with(|| {
                own_rows(
                    t,
                    facts,
                    hx,
                    (&ix, &given_index),
                    r.clause,
                    (part, pre, post),
                )
            });
            new.reads_at.extend(own.read.iter().map(|&q| (r.node, q)));
            new.lends_mut
                .extend(own.changed.iter().map(|&q| (r.node, q)));
            new.releases_at
                .extend(own.freed.iter().map(|&q| (r.node, q)));
        }
        // A clause that moves a part of a value and then reads the whole
        // value through its parameter ([`OpenMove`], W0312).
        let open = open_moves(facts, (part, pre, post), nodes, &all_preds, &owned_roots);
        for q in moved_under_param(facts, part, &m, &s, &open) {
            new.lends_mut.push((r.node, q));
            let root = cap.map_or(crate::roots::STORED, crate::roots::clause);
            new.call_mut.push((r.node, q, root));
        }
        // A run again at `Ret` of a callee that performs the effect more
        // than once gets the arguments of `Main`: `Main` checks them.
        if hx.repeat_runs.contains(&(r.node, r.handler)) {
            new.call_mut.clear();
        }
        // Each abort of the call comes after the runs at `Ret`
        // (`Handlers::ret_aborts`): a run at `Main` does not make `Main` a
        // node that can abort.
        if hx.ret_aborts.contains(&r.node) {
            new.may_abort.retain(|&x| x != r.node);
        }
        // A value that the part moves only on some paths is still live after
        // the run node on the other paths (W0601, W0602): the run node moves
        // it only in part.
        let entry = p
            .body(r.clause)
            .and_then(|b| t.table.first(r.clause, b.entry, NORMAL));
        let leave = |x: NodeId| match key_of.get(&x) {
            Some(k) if k.phase == Phase::Copy => Leave::Copy,
            Some(k) if k.dest != NORMAL => Leave::Abort,
            Some(k) if matches!(k.phase, Phase::Ret | Phase::FrameEnd) => Leave::Return,
            _ => Leave::Normal,
        };
        // The variables of the site that the part gives a new value
        // (`copy_part` makes each one an overwrite at the run node): a
        // linear value, or a value that the part moves (such as a `once`
        // closure that the part calls and then binds again).
        let moves_of = |v: VarId| new.moved_at.iter().any(|&(w, _)| w == v);
        let renewed: Vec<VarId> = part
            .rebound_at
            .iter()
            .filter(|(v, x)| {
                nodes.contains(x)
                    && !own.contains(v)
                    && locals.contains(v)
                    && (facts.var(*v).flags.linear || moves_of(*v))
            })
            .map(|&(v, _)| v)
            .collect();
        let moved: Vec<(VarId, bool, bool)> = new
            .moved_at
            .iter()
            .map(|&(v, _)| v)
            .chain(renewed.iter().copied())
            .map(|v| {
                (
                    v,
                    facts.var(v).flags.has_on_abort,
                    facts.var(v).flags.linear,
                )
            })
            .collect();
        let ends = kept_on_a_path((&facts.cfg_edge, &leave), part, (nodes, entry), &moved);
        let in_part = |rows: &[(VarId, NodeId)], v: VarId| {
            rows.iter().any(|&(w, x)| w == v && nodes.contains(&x))
        };
        // The variables that this run renews ([`renew`]).
        let mut mine: Vec<VarId> = Vec::new();
        // The variables whose overwrite this run can drop.
        let mut quiet_mine: Vec<VarId> = Vec::new();
        // The variables that this run gives one kind of new value.
        let mut classed: Vec<VarId> = Vec::new();
        // The moves on the paths of the aborts that leave the clause.
        let mut left: Vec<(VarId, NodeId, bool)> = Vec::new();
        for (v, e) in ends {
            let moves = new.moved_at.iter().any(|&(w, _)| w == v);
            // The clause moves the value, and it gives a new value on each
            // normal path. An abort between the two leaves the variable
            // moved (hole hunt round 21).
            if moves && !e.moved {
                for &(x, _) in e.aborts.iter().filter(|a| a.1 == Held::Moved) {
                    let held = |h| e.aborts.contains(&(x, h));
                    let rest = held(Held::Old) || held(Held::New);
                    let (Some(k), Some(at)) = (key_of.get(&r.node), key_of.get(&x)) else {
                        continue;
                    };
                    // The value of the handler can go to the variable.
                    let value = t.table.get(NodeKey {
                        phase: Phase::AbortValue,
                        dest: at.dest,
                        ..*k
                    });
                    if value.is_some_and(|n| facts.rebound_at.contains(&(v, n))) {
                        continue;
                    }
                    let to = abort_nodes_of(t, &abort_at_site, (k, r.post), at.dest);
                    left.extend(to.into_iter().map(|n| (v, n, rest)));
                }
            }
            if moves && e.moved && !r.post {
                gone.insert((
                    main_of.get(&r.node).copied().unwrap_or(r.node),
                    r.handler,
                    v,
                ));
            }
            // A run that gives the variable only empty values, each after a
            // move, overwrites no live value, and the variable holds no new
            // linear value after it: the overwrite at the run node goes.
            if renewed.contains(&v)
                && !e.over_old
                && !e.leak
                && !e.states.contains(&Held::New)
                && !in_part(&part.overwrites, v)
            {
                new.overwrites.retain(|&(w, x)| w != v || x != r.node);
            }
            // The callee can abort before the run: a value with no
            // `on abort` that the part moves is still live on that abort.
            // The move is a move in part (`rest_linear`): if the value is
            // live before the node, the abort is an error there (W0602).
            // If not, the move in part changes nothing.
            let raw = facts.var(v).flags.linear && !facts.var(v).flags.has_on_abort;
            if moves && raw && hx.early_aborts.contains(&(r.node, r.handler)) {
                new.rest_linear.push((v, r.node));
            }
            // A run whose paths each stop with the same kind of new value
            // ([`Settle`]). A move needs a use at the run node: the use
            // after a move before the node stays an error (W0302).
            let used = new.uses.iter().any(|&(w, _)| w == v);
            if facts.var(v).flags.linear && renewed.contains(&v) {
                let kind = if moves && used && !e.over_old && e.only(Held::Empty) {
                    Some(0)
                } else if moves && used && e.only(Held::New) {
                    Some(1)
                } else if !moves && e.only(Held::New) {
                    Some(2)
                } else {
                    None
                };
                if let Some(i) = kind {
                    if let Some(c) = kinds.entry((v, r.node)).or_default().get_mut(i) {
                        *c += 1;
                    }
                    kind_handlers
                        .entry((v, r.node))
                        .or_default()
                        .insert(r.handler);
                    classed.push(v);
                }
            }
            if later(r) {
                later_touch.insert((v, r.node));
            }
            let tv = touched.entry((v, r.node)).or_default();
            tv.0 += 1;
            tv.1 |= e.held;
            if moves && !e.held && hx.certain_runs.contains(&(r.node, r.handler)) {
                *certain_moves.entry((v, r.node, r.handler)).or_default() += 1;
            }
            if renewed.contains(&v) {
                // Each new value of the part comes after a move of the
                // value on its path: no overwrite at the run node.
                let quiet = !e.overwrite && !in_part(&part.overwrites, v);
                if quiet {
                    quiet_mine.push(v);
                    ow_drop.insert((v, r.node));
                }
                // Each path that stops has the variable live (a new value
                // after each move). The run node keeps the facts of
                // `copy_part` (a move and an overwrite) for now. After all
                // runs, if the variable is live before the run node on each
                // path, the move and the overwrite go ([`renew`]).
                if moves && e.live && !e.moved {
                    renews.push((v, r.node, quiet));
                    if r.post {
                        renews_post.insert((v, r.node));
                    }
                    mine.push(v);
                    continue;
                }
            }
            if moves && e.held {
                new.rest_linear.push((v, r.node));
            }
        }
        mixed.extend(
            new.moved_at
                .iter()
                .chain(&new.overwrites)
                .chain(&new.rebound_at)
                .filter(|(w, _)| !classed.contains(w))
                .copied(),
        );
        // The slot filter (plan stage R0z Z3b): a use of a local of another
        // region of the same slot is no use at this node.
        if !r.post && !new.uses.is_empty() {
            let drops = slot_drops(t, &mut slot_nodes, r);
            new.uses.retain(|(v, _)| !drops.contains(v));
        }
        // A clause that ends the call with no resume runs after the other
        // runs at the node (`Handlers::land_uses`): its uses of the values
        // of the site that it can see from the site ([`exposed`]) are
        // candidates for a use on the path of its abort.
        if let Some(&av) = hx.land_uses.get(&(r.node, r.handler)).filter(|_| !r.post) {
            let site_uses: Vec<(VarId, NodeId)> = new
                .uses
                .iter()
                .filter(|&&(v, x)| x == r.node && locals.contains(&v) && !own.contains(&v))
                .copied()
                .collect();
            let preds = clause_preds
                .entry((r.clause, r.post))
                .or_insert_with(|| preds_in(&all_preds, nodes));
            land_cands.extend(
                clause_uses((part, nodes, preds), &site_uses)
                    .into_iter()
                    .map(|(v, x, _)| (v, x, av, r.handler)),
            );
        }
        // The clause of `Fail` for a task that failed runs after the code of
        // the scope unwinds: its uses are uses after the end of the locals of
        // the scope body, too (`Handlers::stop_uses`).
        if let Some(ends) = hx.stop_uses.get(&(r.node, r.handler)).filter(|_| !r.post) {
            let site_uses: Vec<(VarId, NodeId)> = new
                .uses
                .iter()
                .filter(|&&(v, x)| x == r.node && !own.contains(&v))
                .copied()
                .collect();
            let preds = clause_preds
                .entry((r.clause, r.post))
                .or_insert_with(|| preds_in(&all_preds, nodes));
            for (v, _, _) in clause_uses((part, nodes, preds), &site_uses) {
                stop_cands.extend(ends.iter().map(|&x| (v, x)));
            }
        }
        for (v, n, rest) in left {
            new.moved_at.push((v, n));
            if rest {
                new.rest_linear.push((v, n));
            }
        }
        let main = main_of.get(&r.node).copied().unwrap_or(r.node);
        if !r.post {
            let all = new.mutates_at.iter().chain(&new.lends_mut);
            let all: BTreeSet<PlaceId> = all.chain(&new.releases_at).map(|x| x.1).collect();
            let rows = late.clause_rows.entry(r.node).or_default();
            let rows = rows.entry((r.handler, r.clause)).or_default();
            rows.extend(all.iter().copied());
            let rows = late.run_rows.entry(main).or_default();
            rows.entry(r.handler).or_default().extend(all);
        }
        if paired.contains(&main) && !r.post {
            let site_uses: Vec<(VarId, NodeId)> = new
                .uses
                .iter()
                .filter(|&&(v, x)| x == r.node && locals.contains(&v) && !own.contains(&v))
                .copied()
                .collect();
            let preds = clause_preds
                .entry((r.clause, r.post))
                .or_insert_with(|| preds_in(&all_preds, nodes));
            after_uses.extend(
                clause_uses((part, nodes, preds), &site_uses)
                    .into_iter()
                    .map(|(v, _, _)| (main, r.handler, v)),
            );
        }
        run_moves.extend(new.moved_at.iter().map(|&(v, x)| (v, x, r.handler)));
        if !hx.copy_groups.is_empty() {
            if r.post {
                let between = before_a_resume(nodes, &resumes, &all_preds);
                let nb = copy_part(
                    facts,
                    part,
                    &m,
                    (&between, own),
                    (&s, &r.ins, r.given.as_deref()),
                    (r.node, cap),
                );
                rows.post
                    .entry(r.node)
                    .or_insert_with(|| (r.handler, Vec::new()))
                    .1
                    .extend(changes_of(&nb));
            } else {
                rows.pre.entry(r.node).or_default().extend(changes_of(&new));
            }
        }
        if native.contains_key(&r.node) {
            post_rec
                .entry(r.node)
                .or_default()
                .push((r.clause, OwnRows::of(&new, None)));
        }
        let abort_nodes: Vec<NodeId> = part
            .may_abort
            .iter()
            .filter(|x| nodes.contains(x) && !resumes.contains(x))
            .copied()
            .collect();
        let abort = !abort_nodes.is_empty();
        if copies_more(facts, part, nodes, &resumes) {
            copy_at.insert(r.node);
        }
        // A call whose clause runs while a task of the call can run
        // (follow-up F19.5): the task node of the handler reads each place
        // that the code of the clause accesses, and the second task of the
        // handler changes what the code of the clause changes, so the tasks
        // of the call (`templates::wait_tasks`) conflict with the clause.
        if !r.post {
            for &(_, _, c, back) in hx
                .wait_copies
                .iter()
                .filter(|(m, h, _, _)| *m == r.node && *h == r.handler)
            {
                let changes: Vec<PlaceId> = new
                    .mutates_at
                    .iter()
                    .chain(&new.lends_mut)
                    .chain(&new.releases_at)
                    .map(|&(_, q)| q)
                    .collect();
                let reads = new.reads_at.iter().map(|&(_, q)| q);
                facts
                    .reads_at
                    .extend(reads.chain(changes.iter().copied()).map(|q| (c, q)));
                facts
                    .task_writes
                    .extend(changes.into_iter().map(|q| (back, q)));
            }
        }
        // The clause runs after the run node moves its arguments
        // ([`late_uses`], follow-up F20.3 and F20.4).
        if !new.uses.is_empty() {
            let preds = clause_preds
                .entry((r.clause, r.post))
                .or_insert_with(|| preds_in(&all_preds, nodes));
            late.uses
                .extend(clause_uses((part, nodes, preds), &new.uses));
            late.handlers.resize(late.uses.len(), r.handler);
        }
        let effect = p
            .handlers
            .get(r.handler.index())
            .and_then(|d| t.tys.effects().get(d.effect.index()));
        // A call whose callee performs the operation: the clause gets a
        // reference into a place that the callee gives (an `rc` group), and
        // must not change that place in another way, as at a perform of the
        // body (W0312). An argument of the call has its `call_arg` already.
        if let Some(given) = r.given.as_deref().filter(|_| !r.post) {
            let through: HashSet<u32> = given.iter().map(|x| x.1).collect();
            let others: Vec<PlaceId> = new
                .call_mut
                .iter()
                .filter(|x| !through.contains(&x.2))
                .map(|x| x.1)
                .collect();
            let all = r.args.iter().chain(&r.helds).chain(&r.deps).flatten();
            let all: BTreeSet<PlaceId> = exact_places(facts, (hx, &calls), r.node, all);
            for q in all {
                let hit = |&m: &PlaceId| at_or_below(facts, q, m) || at_or_below(facts, m, q);
                if given_roots(facts, given, q).is_empty() && others.iter().any(hit) {
                    facts.call_arg.push((r.node, q, crate::roots::KEPT_OP));
                }
            }
        }
        // The callee of the node keeps a reference across the operation
        // (`OpNodes::kept`): the clause must not make it invalid (W0312).
        let kept_here = hx
            .op_places
            .kept
            .iter()
            .chain(&hx.inner_ops.kept)
            .filter(|(n, e, _)| {
                !r.post && calls.same(*n, r.node) && effect.is_some_and(|d| d.identity == *e)
            })
            .map(|x| x.2);
        for x in kept_here {
            // The variables of the copies of the frame ([`copy_group_vars`])
            // find a change of these places (W0301).
            let root = facts.place(x).root;
            let found = hx.copy_groups.iter().any(|g| {
                let mut groups = g.groups.iter();
                g.main == r.node
                    && !g.rets.is_empty()
                    && groups.any(|g| facts.place(g.root).root == root)
            });
            if found {
                continue;
            }
            let n = r.node;
            let changed = new.mutates_at.iter().chain(&new.lends_mut);
            let changed = changed.map(|&(_, m)| m);
            let changed = changed.filter(|&m| crate::analysis::apply::may_invalidate(facts, m, x));
            // A move of a part, or the end of a place, ends each reference
            // to the place and into it.
            let freed = new.releases_at.iter().map(|&(_, m)| m);
            let freed = freed.chain(new.moved_part.iter().map(|&(m, _)| m));
            let freed = freed.filter(|&m| part_overlaps(facts, x, m));
            // The callee goes on after a `resume`: the value of the
            // reference must be whole there.
            let gone = open
                .iter()
                .filter(|o| o.after.iter().any(|x| resumes.contains(x)))
                .map(|o| o.place)
                .filter(|&m| m != x && at_or_below(facts, m, x))
                .filter(|&m| {
                    let read = hx.op_places.read.iter().chain(&hx.inner_ops.read);
                    let read = read.filter(|(n, e, _)| {
                        calls.same(*n, r.node) && effect.is_some_and(|d| d.identity == *e)
                    });
                    read.map(|x| x.2)
                        .any(|q| part_overlaps(facts, m, q) || part_overlaps(facts, q, m))
                });
            let bad: Vec<PlaceId> = changed.chain(freed).chain(gone).collect();
            if !bad.is_empty() {
                facts.call_arg.push((n, x, crate::roots::KEPT_OP));
                facts
                    .call_mut
                    .extend(bad.iter().map(|&m| (n, m, crate::roots::KEPT_CHANGE)));
            }
        }
        // A function value that the callee runs first can perform the effect
        // through a capability that it captured (hole hunt round 59).
        let by_value = run_first.contains(&r.node)
            && key_of.get(&r.node).is_some_and(|k| {
                let site = (k.body, k.block, r.handler);
                hx.cap_active.contains(&site)
            });
        let by_op = effect.is_some_and(|e| op_first.contains(&(r.node, e.identity.as_str())));
        if !r.post && (by_op || by_value) {
            late.op_changes.entry(r.node).or_default().extend(
                new.mutates_at
                    .iter()
                    .chain(&new.lends_mut)
                    .chain(&new.releases_at)
                    .map(|&(_, q)| (r.handler, q)),
            );
        }
        // A timeout of `with_timeout` unwinds the frames of the handled
        // body first, then the clause runs: its reads and changes happen at
        // the `UnwindExit` nodes of the abort to the handler too (A3 of the
        // summary oracle). Only the reads and the changes: a move or a use
        // there would count two times.
        for x in timeout_unwind_nodes(t, &key_of, r) {
            facts
                .reads_at
                .extend(new.reads_at.iter().map(|&(_, q)| (x, q)));
            facts
                .mutates_at
                .extend(new.mutates_at.iter().map(|&(_, q)| (x, q)));
            facts
                .lends_mut
                .extend(new.lends_mut.iter().map(|&(_, q)| (x, q)));
        }
        ow_kept.extend(
            new.overwrites
                .iter()
                .chain(&new.rebound_at)
                .filter(|&&(w, x)| x != r.node || !quiet_mine.contains(&w))
                .copied(),
        );
        kept.extend(
            new.moved_at
                .iter()
                .chain(&new.overwrites)
                .chain(&new.rebound_at)
                .filter(|&&(w, x)| x != r.node || !mine.contains(&w))
                .copied(),
        );
        add_rows(facts, &new);
        if let Some(c) = clause_of.get(&r.node) {
            add_rows(parts.entry(*c).or_default(), &new);
        }
        if abort && r.spares.is_none() {
            abort_at.insert(r.node);
        }
        if abort {
            abort_via.entry(r.node).or_default().extend(abort_nodes);
        }
        if let Some(hs) = &r.spares {
            spare_runs.push((r.node, hs));
        } else if r.post && !abort && quiet.contains(&r.handler) {
            if let Some(hb) = p.handlers.get(r.handler.index()).map(|d| d.handled) {
                spare(p, facts, &cands, (r.node, &[hb]));
            }
        } else if r.post && !abort && loud_aborts.contains_key(&r.handler) {
            loud_posts.push((r.node, r.handler));
        }
    }
    // The `Post` nodes of the handlers whose handled body can abort past
    // the function (`quiet_reruns`): if no node of the handled body (with
    // the code of its clauses now) copies more than the handled body,
    // the copy at `Post` does not reach a value outside the handled body.
    for (n, h) in loud_posts {
        let (Some(hb), Some(body)) = (
            p.handlers.get(h.index()).map(|d| d.handled),
            loud_aborts.get(&h),
        ) else {
            continue;
        };
        let own = hx.ids.get(&h).map(|x| x.1);
        let mine = |x: &NodeId| {
            facts
                .performs_at
                .iter()
                .any(|&(y, c)| y == *x && Some(c) == own)
        };
        let copies = copy_at.contains(&n)
            || copy_at.iter().any(|x| body.contains(x))
            || facts.multi_at.iter().any(|x| body.contains(x) && !mine(x))
            || facts
                .escapes_at
                .iter()
                .any(|(x, e)| body.contains(x) && escape_copies(t.tys, e))
            || facts.performs_at.iter().any(|&(x, c)| {
                body.contains(&x)
                    && Some(c) != own
                    && facts.clause_multi.contains(&c)
                    && !facts.performs_once_at.contains(&(x, c))
            });
        if !copies {
            spare_post.push((n, hb));
        }
    }
    let raw_free: Vec<(BodyId, VarId)> = cands
        .iter()
        .filter(|&&(_, v)| {
            let f = facts.var(v).flags;
            !f.linear || f.has_on_abort
        })
        .copied()
        .collect();
    for (n, hb) in spare_post {
        spare(p, facts, &raw_free, (n, &[hb]));
    }
    // The pairs (variable, run node) that no abort and no copy of the run
    // node reaches. The runs come with the deepest clauses first, so the
    // pairs of the nodes of a clause part are known before its run node.
    let mut full: HashSet<(VarId, NodeId)> = HashSet::new();
    for (n, hs) in spare_runs {
        // An abort of the clause part reaches `v` if it is at a node that
        // does not spare `v` in full: the abort can go past the function,
        // or to a local handler whose handled body holds `v`.
        let reached = |full: &HashSet<(VarId, NodeId)>, v: VarId| {
            abort_at.contains(&n)
                || abort_via
                    .get(&n)
                    .is_some_and(|xs| xs.iter().any(|&x| !full.contains(&(v, x))))
        };
        let outside: Vec<(BodyId, VarId)> = cands
            .iter()
            .filter(|(b, _)| !hs.iter().any(|&hb| inside(p, *b, hb)))
            .copied()
            .collect();
        let quiet_vars: Vec<(BodyId, VarId)> = outside
            .iter()
            .filter(|&&(_, v)| !reached(&full, v))
            .copied()
            .collect();
        full.extend(quiet_vars.iter().map(|&(_, v)| (v, n)));
        spare(p, facts, &quiet_vars, (n, hs));
        if !copy_at.contains(&n) {
            // The clause can abort past the function, or to a local handler
            // that holds the value, but it copies no frame outside the
            // handled bodies `hs`: the copies of the node do not reach a
            // value outside them (W0503). The abort unwinds the value, so a
            // linear value with no `on abort` is not spared (W0602). The
            // other values are spared: the abort finishes a linear value
            // with its `on abort`, and W0602 does not apply to a value that
            // is not linear.
            let rest: Vec<(BodyId, VarId)> = raw_free
                .iter()
                .filter(|&&(_, v)| !full.contains(&(v, n)))
                .copied()
                .collect();
            spare(p, facts, &rest, (n, hs));
        }
    }
    // A use of a clause that ends the call with no resume, of a value that
    // a run of another handler at the node moves: the clause runs after
    // that run, so the use is a use on the path of its abort (W0302).
    facts.uses.extend(stop_cands);
    for &(v, x, av, h) in &land_cands {
        if run_moves
            .iter()
            .any(|&(w, y, g)| w == v && y == x && g != h)
        {
            facts.uses.push((v, av));
        }
    }
    // A pair goes to [`Settle`] only if the site gives no fact of the
    // variable at the node, and no run there moves it or gives it a value
    // in another way. A run of another clause there, a run that does not
    // run a clause (`maybe_runs`), or an abort of the callee before the
    // runs (`early_aborts`) leaves the old value. But if the runs are each
    // run of a certain handler at the node (`Handlers::certain_runs`), they
    // come before each other run there and before each abort.
    let early: HashSet<NodeId> = hx.early_aborts.iter().map(|&(n, _)| n).collect();
    let need = |v: VarId, n: NodeId, h: HandlerId| {
        certain_need(&later_touch, (&certain_at, &first_at), (v, n, h))
    };
    let mut settle = Settle::default();
    for (&(v, n), &[empty, renewed, bound]) in &kinds {
        if mixed.contains(&(v, n)) || site_kept.contains(&(v, n)) {
            continue;
        }
        let all = runs_at.get(&n).copied().unwrap_or(0);
        let k = empty + renewed + bound;
        let certain = kind_handlers.get(&(v, n)).is_some_and(|hs| {
            hs.len() == 1
                && hs
                    .iter()
                    .all(|&h| hx.certain_runs.contains(&(n, h)) && need(v, n, h) == Some(k))
        });
        let old = !certain && (early.contains(&n) || k < all);
        let all = if certain { k } else { all };
        if !old && empty == all {
            settle.unwinds.insert((v, n));
        } else if !old && bound == all {
            settle.binds.insert((v, n));
        } else {
            let q = Quiet {
                old,
                empty: empty > 0,
                new: renewed + bound > 0,
                moves: empty + renewed > 0,
            };
            settle.quiet.insert((v, n), q);
        }
    }
    renew(t, facts, &renews, &kept, (&ow_drop, &ow_kept), settle);
    facts.renews_at.retain(|vn| !renews_post.contains(vn));
    let certain = (&certain_at, &first_at);
    let full = moved_in_full(&certain_moves, &touched, &later_touch, certain);
    split_moves(facts, &runs_at, &touched, &full);
    use_after_runs(facts, hx, &gone, &after_uses);
    // The rows that only a part of a clause of `z5` gives to a node that
    // runs it (the `pre` part at a run node, the `post` part at `Post`): no
    // row there before the projection, and no row of the projection of
    // another clause there.
    for (x, list) in &post_rec {
        for (i, (c, mine)) in list.iter().enumerate() {
            if !z5.contains(c) {
                continue;
            }
            let mut other = native.get(x).cloned().unwrap_or_default();
            for (j, (d, theirs)) in list.iter().enumerate() {
                if j != i && d != c {
                    other.add(theirs);
                }
            }
            let mut own = mine.clone();
            own.remove(&other);
            late.own_post.entry((*x, *c)).or_default().add(&own);
        }
    }
    // A clause that puts a reference of its parameter into a place outside
    // it (`keep = x`): the variable points into the places of the
    // arguments. Only a row whose place is below a parameter of a clause
    // can map.
    let mut rows_of: HashMap<BodyId, Vec<(VarId, PlaceId)>> = HashMap::new();
    for &(v, q) in &facts.points_into {
        if let Some(Role::Param(b, _) | Role::Held(b, _)) = t.roots.role(facts.place(q).root) {
            if joined.contains_key(&b) {
                rows_of.entry(b).or_default().push((v, q));
            }
        }
    }
    for (&c, s) in &joined {
        let own = owned.entry(c).or_insert_with(|| own_vars(&ix, &by_body, c));
        let m = Mapper {
            p,
            locals: &locals,
            roots: t.roots,
            clause: c,
            param_runs: &param_runs,
            owned: &owned_roots,
        };
        let rows: Vec<(VarId, PlaceId)> = rows_of
            .get(&c)
            .into_iter()
            .flatten()
            .filter(|(v, _)| !own.contains(v))
            .copied()
            .collect();
        for (v, q) in rows {
            if let Mapped::Param(_, ps) = m.map(facts, s, q) {
                facts.points_into.extend(ps.into_iter().map(|x| (v, x)));
            }
        }
    }
    reentry_args(
        t,
        facts,
        hx,
        &MapCx {
            ix: &ix,
            by_body: &by_body,
            locals: &locals,
            param_runs: &param_runs,
        },
    );
    rc_shadows(facts, t.roots, hx);
    copy_group_vars(t, facts, hx, &rows);
    // The handler of the first run of each clause.
    let mut first_handler: HashMap<BodyId, HandlerId> = HashMap::new();
    for r in &hx.runs {
        first_handler.entry(r.clause).or_insert(r.handler);
    }
    for (c, (pre, post)) in &regions {
        let Some(&h) = first_handler.get(c) else {
            continue;
        };
        let Some(&(hid, _)) = hx.ids.get(&h) else {
            continue;
        };
        let mut escapes: BTreeSet<String> = parts
            .get(c)
            .into_iter()
            .flat_map(|x| x.escapes_at.iter())
            .filter(|(n, _)| pre.contains(n) || post.contains(n))
            .map(|(_, e)| e.clone())
            .collect();
        // A perform through a captured capability in the clause (a clause
        // of a handler in a closure body, stage R0d) forwards the effect to
        // the handler of the capture.
        escapes.extend(
            hx.cap_performs
                .iter()
                .filter(|(n, _, _)| pre.contains(n) || post.contains(n))
                .map(|(_, _, e)| e.clone()),
        );
        // A perform through the capability of a local handler outside the
        // clause (not a handler that the clause itself installs) forwards
        // the effect too (corpus 15, `nested`; plan stage F19).
        escapes.extend(
            parts
                .get(c)
                .into_iter()
                .flat_map(|x| x.performs_at.iter())
                .filter(|(n, _)| pre.contains(n) || post.contains(n))
                .filter_map(|(_, cap)| {
                    hx.ids
                        .iter()
                        .find(|(_, &(_, k))| k == *cap)
                        .and_then(|(&h2, _)| p.handlers.get(h2.index()))
                        .filter(|d| !crate::analysis::clause::inside(p, d.site, *c))
                        .and_then(|d| t.tys.effects().get(d.effect.index()))
                        .map(|e| e.identity.clone())
                }),
        );
        facts
            .clause_performs
            .extend(escapes.into_iter().map(|e| (hid, e)));
    }
    drop_slot_vecs(t, facts);
    late
}

thread_local! {
    /// The mode of the slot filter ([`set_slot_filter`]).
    static SLOT_FILTER: std::cell::Cell<SlotFilter> = const { std::cell::Cell::new(SlotFilter::On) };
}

/// The mode of the slot filter of [`project`] (plan stage R0z Z3b). A test
/// hook: the tests show what the filter removes, and that a filter that
/// removes more loses an error.
#[doc(hidden)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SlotFilter {
    /// The filter of the stage.
    On,
    /// No filter: the facts of the join of the clause over its nodes.
    Off,
    /// A wrong filter (a mutation): it also removes each use of the `Vec` of
    /// each slot, at each node of the frame.
    DropsVec,
}

/// Sets the mode of the slot filter for this thread, and gives the mode
/// before ([`SlotFilter`]).
#[doc(hidden)]
pub fn set_slot_filter(mode: SlotFilter) -> SlotFilter {
    SLOT_FILTER.with(|f| f.replace(mode))
}

/// The variables whose uses the projection of a clause does not copy to the
/// run node of `r` (the slot filter, plan stage R0z Z3b).
///
/// The node is in a slot region R of slot `v` (`weft_ir::CopyRegion::slot`,
/// not a kont region). The facts of a clause join its parameters over the
/// nodes that run it, so the uses of the argument that another region of the
/// slot makes come to this node too. A variable is in the result if it is
/// the variable of the value local or of the environment local of another
/// region of the same slot with another value local, or of a local of the
/// frame whose every mention is in the blocks of one such region
/// (`instantiate::slot_region_locals`: a local of the copy of the closure
/// body). The code of that region runs only between its entry and its exits,
/// and it makes its own argument: no value at this node comes from such a
/// local. A capture variable of a closure of the slot, the `Vec`, and a local
/// that a block outside that region names are never in the result: the `Vec`
/// and the value local of R have the references of each element, and their
/// uses stay.
fn slot_drops(
    t: &Tables<'_>,
    nodes: &mut Option<HashMap<NodeId, (BodyId, BlockId)>>,
    r: &ClauseRun,
) -> HashSet<VarId> {
    let mut out = HashSet::new();
    let mode = SLOT_FILTER.with(std::cell::Cell::get);
    let p = t.p;
    if mode == SlotFilter::Off
        || !p
            .regions
            .iter()
            .any(|x| x.slot.is_some() && x.kont.is_none())
    {
        return out;
    }
    let nodes = nodes.get_or_insert_with(|| {
        t.table
            .iter()
            .map(|(k, &n)| (n, (k.body, k.block)))
            .collect()
    });
    let Some(&(body, block)) = nodes.get(&r.node) else {
        return out;
    };
    let Some(here) = p
        .region_of(body, block)
        .filter(|x| x.slot.is_some() && x.kont.is_none())
    else {
        return out;
    };
    let var = |l: weft_ir::LocalId| t.vars.get(&VarKey::S(body, l));
    for o in &p.regions {
        if o.body != body
            || o.slot != here.slot
            || o.kont.is_some()
            || o.value.local == here.value.local
        {
            continue;
        }
        out.extend(var(o.value.local));
        out.extend(o.env_local.and_then(var));
        out.extend(
            super::instantiate::slot_region_locals(p, o)
                .into_iter()
                .filter_map(var),
        );
    }
    // The value local and the environment local of the region of the node
    // are never in the set.
    for l in std::iter::once(here.value.local).chain(here.env_local) {
        if let Some(v) = var(l) {
            out.remove(&v);
        }
    }
    out
}

/// The mutation [`SlotFilter::DropsVec`]: removes each use of the `Vec` of
/// each slot region of the C2 copies from `facts`. A test shows that the
/// facts then lose the W0301 of the a02 bad twin, so the filter must never
/// drop the `Vec`.
fn drop_slot_vecs(t: &Tables<'_>, facts: &mut FnFacts) {
    if SLOT_FILTER.with(std::cell::Cell::get) != SlotFilter::DropsVec {
        return;
    }
    let vecs: HashSet<VarId> =
        t.p.regions
            .iter()
            .filter(|r| r.kont.is_none())
            .filter_map(|r| r.slot.and_then(|v| t.vars.get(&VarKey::S(r.body, v))))
            .collect();
    facts.uses.retain(|(v, _)| !vecs.contains(v));
}

/// The `UnwindExit` nodes of the block of a `with_timeout` call whose
/// timeout runs clause run `r` (stage R0d). A timeout unwinds the frame of
/// the block first; the clause runs while that frame waits at its
/// `UnwindExit`. Empty for another run.
///
/// `key_of` has the first key of each node in the order of the table.
fn timeout_unwind_nodes(
    t: &Tables<'_>,
    key_of: &HashMap<NodeId, NodeKey>,
    r: &ClauseRun,
) -> Vec<NodeId> {
    let p = t.p;
    if r.post {
        return Vec::new();
    }
    let Some(&key) = key_of.get(&r.node) else {
        return Vec::new();
    };
    let Some(b) = p.body(key.body) else {
        return Vec::new();
    };
    let Some(TermKind::Call {
        callee: weft_ir::Callee::Fn(f, _),
        args,
        ..
    }) = b.blocks.get(key.block.index()).map(|x| &x.term.kind)
    else {
        return Vec::new();
    };
    if p.fns.get(f.index()).and_then(|d| d.intrinsic) != Some(weft_ir::Intrinsic::WithTimeout) {
        return Vec::new();
    }
    let locals: Vec<weft_ir::LocalId> = args
        .iter()
        .filter_map(|a| match a {
            weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) if q.proj.is_empty() => {
                Some(q.local)
            }
            _ => None,
        })
        .collect();
    let blocks: HashSet<BodyId> = b
        .blocks
        .iter()
        .flat_map(|x| &x.stmts)
        .filter_map(|s| match &s.kind {
            weft_ir::StmtKind::Assign(
                q,
                weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(c), _),
            ) if q.proj.is_empty() && locals.contains(&q.local) => {
                p.closures.get(c.index()).map(|d| d.body)
            }
            _ => None,
        })
        .collect();
    t.table
        .iter()
        .filter(|(k, _)| {
            blocks.contains(&k.body)
                && k.at == TERM
                && k.phase == Phase::Main
                && p.body(k.body).is_some_and(|x| x.unwind_exit == k.block)
        })
        .map(|(_, &n)| n)
        .collect()
}

/// The handlers of `multi` clauses whose handled body cannot abort in the
/// facts (stage R0d; issue #57). A later `resume` of such a clause runs the
/// rest of the handled body again at `Post`, so an abort there unwinds only
/// what the handled body unwinds: with no node of the handled body (or of a
/// body that splices into it) that can abort, the values outside the handled
/// body are spared at `Post`, as at a perform of the handler (ADR 0005). The
/// static destinations (`frames::rerun_spares`) count each run of a function
/// value as an abort past the function; the facts have the summaries of the
/// values. Before [`project`] no node has the code of a clause yet: a node
/// that runs a clause of another handler counts as one that can abort.
///
/// The second set: the handlers whose handled body can abort, but whose
/// nodes run no clause of another handler, with the nodes of the handled
/// body. An abort at `Post` then unwinds the values outside the handled
/// body, but a copy at `Post` copies only the handled body if no node of
/// it copies more ([`copies_more`]): [`project`] spares there each value
/// that W0602 does not read.
fn quiet_reruns(
    p: &Program,
    ix: &Index,
    facts: &FnFacts,
    hx: &Handlers,
) -> (HashSet<HandlerId>, HashMap<HandlerId, HashSet<NodeId>>) {
    let aborts: HashSet<NodeId> = facts.may_abort.iter().copied().collect();
    let mut out = HashSet::new();
    let mut loud_aborts = HashMap::new();
    let mut seen = HashSet::new();
    for r in hx.runs.iter().filter(|r| r.post && r.spares.is_none()) {
        let h = r.handler;
        if !seen.insert(h) || !clause::multi_twice(p, h) {
            continue;
        }
        let Some(hb) = p.handlers.get(h.index()).map(|d| d.handled) else {
            continue;
        };
        let bodies: Vec<BodyId> = ix
            .subtree(hb)
            .into_iter()
            .filter(|&b| splice_root(p, b) != b)
            .collect();
        let nodes: HashSet<NodeId> = ix.nodes(&bodies).map(|(_, n)| *n).collect();
        let other = hx
            .runs
            .iter()
            .any(|x| x.handler != h && nodes.contains(&x.node));
        if other {
            continue;
        }
        if nodes.iter().any(|n| aborts.contains(n)) {
            loud_aborts.insert(h, nodes);
        } else {
            out.insert(h);
        }
    }
    (out, loud_aborts)
}

/// The nodes of the clauses `clauses` that call a function value of a
/// parameter of the clause, with the index of the parameter (O3-7).
fn param_run_nodes(
    p: &Program,
    table: &NodeTable,
    clauses: impl Iterator<Item = BodyId>,
) -> HashMap<NodeId, u32> {
    let mut out = HashMap::new();
    for c in clauses {
        let Some(b) = p.body(c) else {
            continue;
        };
        for (bi, blk) in b.blocks.iter().enumerate() {
            let TermKind::Call {
                callee:
                    weft_ir::Callee::Value(weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q)),
                ..
            } = &blk.term.kind
            else {
                continue;
            };
            let Some(i) = b.params.iter().position(|&l| l == q.local) else {
                continue;
            };
            if !q.proj.is_empty() {
                continue;
            }
            let block = BlockId(u32::try_from(bi).unwrap_or(u32::MAX));
            for phase in [Phase::Main, Phase::Ret] {
                let key = NodeKey {
                    body: c,
                    block,
                    at: TERM,
                    phase,
                    dest: NORMAL,
                };
                if let Some(n) = table.get(key) {
                    out.insert(n, u32::try_from(i).unwrap_or(u32::MAX));
                }
            }
        }
    }
    out
}

/// The rows of `facts` at the nodes of each clause (`clause_of`), of the
/// relations that [`copy_part`] reads.
fn clause_rows(facts: &FnFacts, clause_of: &HashMap<NodeId, BodyId>) -> HashMap<BodyId, FnFacts> {
    let mut out: HashMap<BodyId, FnFacts> = HashMap::new();
    let at = |x: &NodeId| clause_of.get(x).copied();
    macro_rules! rows {
        ($rel:ident, $node:expr) => {
            for row in &facts.$rel {
                if let Some(c) = at(&$node(row)) {
                    out.entry(c).or_default().$rel.push(row.clone());
                }
            }
        };
    }
    rows!(uses, |r: &(VarId, NodeId)| r.1);
    rows!(moved_at, |r: &(VarId, NodeId)| r.1);
    rows!(rest_linear, |r: &(VarId, NodeId)| r.1);
    rows!(overwrites, |r: &(VarId, NodeId)| r.1);
    rows!(rebound_at, |r: &(VarId, NodeId)| r.1);
    rows!(empty_at, |r: &(VarId, NodeId)| r.1);
    rows!(unset_at, |r: &(VarId, NodeId)| r.1);
    rows!(mutates_at, |r: &(NodeId, PlaceId)| r.0);
    rows!(lends_mut, |r: &(NodeId, PlaceId)| r.0);
    rows!(reads_at, |r: &(NodeId, PlaceId)| r.0);
    rows!(releases_at, |r: &(NodeId, PlaceId)| r.0);
    rows!(moved_part, |r: &(PlaceId, NodeId)| r.1);
    rows!(performs_at, |r: &(NodeId, CapId)| r.0);
    rows!(escapes_at, |r: &(NodeId, String)| r.0);
    rows!(may_abort, |r: &NodeId| *r);
    rows!(multi_at, |r: &NodeId| *r);
    out
}

/// Adds the rows of the relations of [`copy_part`] of `src` to `dst`.
fn add_rows(dst: &mut FnFacts, src: &FnFacts) {
    dst.uses.extend(src.uses.iter().copied());
    dst.moved_at.extend(src.moved_at.iter().copied());
    dst.rest_linear.extend(src.rest_linear.iter().copied());
    dst.overwrites.extend(src.overwrites.iter().copied());
    dst.unset_at.extend(src.unset_at.iter().copied());
    dst.mutates_at.extend(src.mutates_at.iter().copied());
    dst.lends_mut.extend(src.lends_mut.iter().copied());
    dst.call_mut.extend(src.call_mut.iter().copied());
    dst.reads_at.extend(src.reads_at.iter().copied());
    dst.releases_at.extend(src.releases_at.iter().copied());
    dst.moved_part.extend(src.moved_part.iter().copied());
    dst.performs_at.extend(src.performs_at.iter().copied());
    dst.escapes_at.extend(src.escapes_at.iter().cloned());
    dst.may_abort.extend(src.may_abort.iter().copied());
    dst.multi_at.extend(src.multi_at.iter().copied());
}

/// σ of each clause: the join of σ of its performs.
fn joined_sigma(hx: &Handlers) -> BTreeMap<BodyId, Sigma> {
    let mut joined: BTreeMap<BodyId, Sigma> = BTreeMap::new();
    for r in hx.runs.iter().filter(|r| !r.post) {
        let s = Sigma {
            args: r.args.clone(),
            helds: r.helds.clone(),
            deps: r.deps.clone(),
        };
        joined.entry(r.clause).or_default().join(&s);
    }
    joined
}

/// The edges of the facts, and the kind of each node out of the part of a
/// clause ([`kept_on_a_path`]).
type PartEdges<'a> = (&'a [(NodeId, NodeId)], &'a dyn Fn(NodeId) -> Leave);

/// The kind of a node out of the part of a clause that an edge from the
/// part goes to ([`kept_on_a_path`]).
#[derive(Clone, Copy, PartialEq, Eq)]
enum Leave {
    /// The code after the part on the normal path: the code after a
    /// `resume`, or the code after the clause.
    Normal,
    /// A node of an abort path.
    Abort,
    /// A `Copy` node: a `multi` resume runs the code after the node again.
    /// The node after the `Copy` node is a start of the part.
    Copy,
    /// A node where a call returns (`Ret`, `FrameEnd`). Such a node of the
    /// part with no successor follows a call that does not return (`fail`):
    /// no path goes on from it.
    Return,
}

/// The variables of `vars` that the part of a clause with the rows `part`
/// and the nodes `nodes` can keep: a path through the part from a node
/// where the part starts to a node where it stops has no move that ends the
/// variable (`moved_at` with no `rest_linear`). The part starts at the
/// entry `entry` of the clause (if it is in the part) and at each node with
/// a predecessor out of the part (the code after a `resume`). A node with no
/// predecessor (code after a call that does not return) is no start. The
/// part stops at a node with no successor or with an edge out of the part
/// (`leave` gives the kind of the node of the edge): on the normal path (a
/// `resume`, the end of the clause), and on an abort path that leaves the
/// clause for a variable with no `on abort` (the flag of each variable in
/// `vars`). The unwinder finishes a value with `on abort`. An abort path
/// that comes back to the part (a `handle` in the clause catches the abort)
/// goes on at its `Landing`. An edge into a `Copy` node is no stop, and
/// the return of a call that does not return (a `Ret` node with no
/// successor) is no stop.
/// `edges` are the edges of the facts.
///
/// The facts give each move of the part at the node that runs the part. A
/// move on some paths only is a move in part there (`rest_linear`): the
/// value can still be live after that node (W0601), and live at that node
/// on an abort (W0602).
///
/// A path goes on after a move: a new value of the variable after the move
/// (`rebound_at`, the clause gives the value of the site a new value) makes
/// it live again. So the result gives, for each variable, if a path stops
/// with it live, if a path stops with it moved, and if a path gives it a new
/// value while it holds a value (an overwrite).
fn kept_on_a_path(
    (edges, leave): PartEdges<'_>,
    part: &FnFacts,
    (nodes, entry): (&HashSet<NodeId>, Option<NodeId>),
    vars: &[(VarId, bool, bool)],
) -> Vec<(VarId, PathEnds)> {
    if vars.is_empty() {
        return Vec::new();
    }
    let mut all: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in edges {
        all.entry(a).or_default().push(b);
    }
    // The abort paths from the part: the nodes out of the part that an
    // abort edge from the part reaches through abort edges. A path that
    // comes back to the part (the `Landing` of a `handle` in the clause
    // that catches the abort) goes on there.
    let mut region: HashSet<NodeId> = HashSet::new();
    let mut work: Vec<NodeId> = edges
        .iter()
        .filter(|&&(a, b)| nodes.contains(&a) && !nodes.contains(&b) && leave(b) == Leave::Abort)
        .map(|&(_, b)| b)
        .collect();
    while let Some(y) = work.pop() {
        if !region.insert(y) {
            continue;
        }
        for &z in all.get(&y).into_iter().flatten() {
            if !nodes.contains(&z) && leave(z) == Leave::Abort {
                work.push(z);
            }
        }
    }
    let inside = |x: &NodeId| nodes.contains(x) || region.contains(x);
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    // The nodes of the part with a predecessor out of the part and out of
    // its abort paths.
    let mut entered: HashSet<NodeId> = HashSet::new();
    // The nodes where a path leaves on the normal path, and where an abort
    // leaves the clause.
    let mut stops: HashSet<NodeId> = HashSet::new();
    let mut abort_stops: HashSet<NodeId> = HashSet::new();
    for &(a, b) in edges {
        match (inside(&a), inside(&b)) {
            (true, true) => {
                succ.entry(a).or_default().push(b);
            }
            (true, false) => match leave(b) {
                Leave::Copy => {}
                _ if region.contains(&a) => {
                    abort_stops.insert(a);
                }
                _ => {
                    stops.insert(a);
                }
            },
            (false, true) if nodes.contains(&b) => {
                entered.insert(b);
            }
            _ => {}
        }
    }
    for x in nodes.iter().chain(&region) {
        if !all.contains_key(x) && leave(*x) != Leave::Return {
            if region.contains(x) {
                abort_stops.insert(*x);
            } else {
                stops.insert(*x);
            }
        }
    }
    let starts: Vec<NodeId> = entered
        .into_iter()
        .chain(entry.filter(|x| nodes.contains(x)))
        .collect();
    let mut out: Vec<(VarId, PathEnds)> = Vec::new();
    for &(v, on_abort, linear) in vars {
        if out.iter().any(|(w, _)| *w == v) {
            continue;
        }
        let ends =
            |x: &NodeId| part.moved_at.contains(&(v, *x)) && !part.rest_linear.contains(&(v, *x));
        let in_part =
            |x: &NodeId| part.moved_at.contains(&(v, *x)) && part.rest_linear.contains(&(v, *x));
        // A new value (`rebound_at`). An empty value (`empty_at`, such as
        // `None`) of a live variable is an overwrite too, but it does not
        // make a moved variable live again.
        let binds = |x: &NodeId| part.rebound_at.contains(&(v, *x));
        // A new value with no linear part (`empty_at`) of a linear
        // variable. A value that is not linear (a `once` closure) has a
        // value again after each new value.
        let empty = |x: &NodeId| linear && part.empty_at.contains(&(v, *x));
        // The walk goes on after a move: the variable is moved on the path
        // until a new value.
        let mut work: Vec<(NodeId, Held)> = starts.iter().map(|&x| (x, Held::Old)).collect();
        let mut seen: HashSet<(NodeId, Held)> = HashSet::new();
        let mut e = PathEnds::default();
        while let Some((x, before)) = work.pop() {
            if !seen.insert((x, before)) {
                continue;
            }
            let moved_before = before == Held::Moved;
            if !moved_before && binds(&x) && !ends(&x) {
                e.overwrite = true;
            }
            let after = if binds(&x) {
                if !ends(&x) {
                    match before {
                        Held::Old => e.over_old = true,
                        Held::New => e.leak = true,
                        Held::Moved | Held::Empty => {}
                    }
                }
                if empty(&x) {
                    Held::Empty
                } else {
                    Held::New
                }
            } else if ends(&x) {
                Held::Moved
            } else {
                before
            };
            // A node that runs other clauses can move the variable on some of
            // its paths only: the walk goes on with each of the two results.
            let gone = in_part(&x).then_some(Held::Moved);
            for after in [Some(after), gone].into_iter().flatten() {
                let moved = after == Held::Moved;
                let held = matches!(after, Held::Old | Held::New);
                if stops.contains(&x) {
                    if moved {
                        e.moved = true;
                    } else {
                        e.live = true;
                    }
                    e.held |= held;
                    e.states.insert(after);
                } else if abort_stops.contains(&x) {
                    if !on_abort && !moved {
                        e.live = true;
                    }
                    e.held |= !on_abort && held;
                    e.states.insert(after);
                    e.aborts.insert((x, after));
                }
                work.extend(succ.get(&x).into_iter().flatten().map(|&y| (y, after)));
            }
        }
        out.push((v, e));
    }
    out
}

/// A variable at a node.
type VarAt = (VarId, NodeId);

/// The runs of a clause that moves a linear value `v` of the site and then
/// binds a new value to it on each path (`renews`: the variable, the run
/// node, and if no path of the clause overwrites a live value). If `v` is
/// live before the run node on each path ([`live_before`]), the clause
/// consumes the old value and gives the new value back: the run node does
/// not move `v` (it stays live), and it has no overwrite of `v`. The move
/// of the old value still frees its memory: the run node gets `releases_at`
/// of each root of `v`. Else (`v` can hold no value before the run node,
/// such as `None`) the facts of `copy_part` stay: the overwrite makes the
/// new value live. The run node then gets `renews_at` (ADR 0026): `v` is
/// not moved after the node, and the overwrite drops no live value. A move
/// before the node still goes through it, and the use at the node finds
/// it. The facts stay too if another fact gives the move or the
/// overwrite at that node (`kept`: the site itself, or a run of another
/// clause at the same node that does not renew `v`).
///
/// The overwrite of a clause that gives a new value only after a move
/// (`ow_drop`, also when some paths end with the value moved) goes by the
/// same rule: only if the value is live before the node on each path, and
/// no other fact gives the overwrite there (`ow_kept`).
///
/// The pairs of `settle` get their facts here too ([`Settle`]).
fn renew(
    t: &Tables<'_>,
    facts: &mut FnFacts,
    renews: &[(VarId, NodeId, bool)],
    kept: &HashSet<(VarId, NodeId)>,
    (ow_drop, ow_kept): (&BTreeSet<VarAt>, &HashSet<VarAt>),
    mut settle: Settle,
) {
    // The moves to drop: one entry for each (variable, node) where each run
    // renews the variable. The overwrites to drop: each run there is quiet.
    // A pair of `settle.unwinds` or `settle.binds` gets its own facts.
    let mut moves: BTreeSet<(VarId, NodeId)> = renews
        .iter()
        .map(|&(v, n, _)| (v, n))
        .filter(|vn| !kept.contains(vn) && !settle.sure(*vn))
        .collect();
    let mut ows: BTreeSet<(VarId, NodeId)> = ow_drop
        .iter()
        .filter(|vn| !ow_kept.contains(vn) && !settle.sure(**vn))
        .copied()
        .collect();
    if moves.is_empty() && ows.is_empty() && settle.is_empty() {
        return;
    }
    // The pairs where each run renews the variable, before the check below.
    let all_moves = moves.clone();
    // Each drop needs the value live before its node on each path, and each
    // pair of `settle.quiet` needs the value not live before its node on
    // any path, on the facts with all the changes. A change that fails
    // comes back, and the check runs again (a move that comes back can end
    // a value before another node). The sets only get smaller, so the loop
    // ends.
    loop {
        let mut trial = facts.clone();
        trial.moved_at.retain(|vn| !moves.contains(vn));
        trial.overwrites.retain(|vn| !ows.contains(vn));
        settle.apply(&mut trial, &BTreeSet::new());
        let mut vs: Vec<VarId> = moves.iter().chain(&ows).map(|&(v, _)| v).collect();
        vs.sort();
        vs.dedup();
        let live: HashMap<VarId, Vec<bool>> = vs
            .into_iter()
            .map(|v| (v, live_before(&trial, v)))
            .collect();
        let ok = |&(v, n): &(VarId, NodeId)| {
            live.get(&v)
                .and_then(|l| l.get(n.index()).copied())
                .unwrap_or(false)
        };
        let mut ws: Vec<VarId> = settle.quiet.keys().map(|&(v, _)| v).collect();
        ws.dedup();
        let may: HashMap<VarId, Vec<bool>> = ws
            .into_iter()
            .map(|v| (v, may_live_before(&trial, v)))
            .collect();
        let none = |&(v, n): &(VarId, NodeId)| {
            !may.get(&v)
                .and_then(|l| l.get(n.index()).copied())
                .unwrap_or(true)
        };
        let (m0, o0, r0) = (moves.len(), ows.len(), settle.quiet.len());
        moves.retain(ok);
        ows.retain(ok);
        settle
            .quiet
            .retain(|vn, _| none(vn) && !moves.contains(vn) && !ows.contains(vn));
        if moves.len() == m0 && ows.len() == o0 && settle.quiet.len() == r0 {
            break;
        }
    }
    let owners: Vec<(PlaceId, VarId)> = t
        .roots
        .local_roots()
        .filter_map(|(k, r)| t.vars.get(&VarKey::S(k.0, k.1)).map(|v| (r, v)))
        .chain(
            t.roots
                .cell_roots()
                .filter_map(|(k, r)| t.vars.get(&VarKey::C(k.0, k.1)).map(|v| (r, v))),
        )
        .collect();
    facts.moved_at.retain(|vn| !moves.contains(vn));
    facts.overwrites.retain(|vn| !ows.contains(vn));
    // A pair where each run renews the variable, but the value is not live
    // before the node on each path (such as `None`): the move and the
    // overwrite stay, and `renews_at` says that each run moves the value
    // and then gives the variable a new value (ADR 0026). The pair needs a
    // use at the node, so a use after a move before the node stays an
    // error (W0302), and each overwrite at the node comes after a move
    // (not in `ow_kept`).
    let renewed: Vec<VarAt> = all_moves
        .iter()
        .filter(|vn| {
            !moves.contains(vn)
                && !settle.quiet.contains_key(vn)
                && !ow_kept.contains(vn)
                && facts.moved_at.contains(vn)
                && facts.overwrites.contains(vn)
                && facts.uses.contains(vn)
        })
        .copied()
        .collect();
    facts.renews_at.extend(renewed);
    // An empty value at a node where the variable holds no linear value
    // before ([`may_live_before`]) is a new value there: the use after a
    // move before the node stays an error, and a use after the node is not.
    let mut quiet: BTreeSet<VarAt> = BTreeSet::new();
    let mut ws: Vec<VarId> = settle.unwinds.iter().map(|&(v, _)| v).collect();
    ws.dedup();
    let mut trial = facts.clone();
    settle.apply(&mut trial, &BTreeSet::new());
    for v in ws {
        let may = may_live_before(&trial, v);
        quiet.extend(
            settle
                .unwinds
                .iter()
                .filter(|&&(w, n)| w == v && !may.get(n.index()).copied().unwrap_or(true)),
        );
    }
    settle.apply(facts, &quiet);
    // The memory of an old value that a run moves is free after the node.
    let freed = moves
        .iter()
        .chain(&settle.unwinds)
        .chain(
            settle
                .quiet
                .iter()
                .filter(|(_, q)| q.moves)
                .map(|(vn, _)| vn),
        )
        .copied()
        .collect::<Vec<_>>();
    for (v, n) in freed {
        for &(rt, o) in &owners {
            if o == v && !facts.releases_at.contains(&(n, rt)) {
                facts.releases_at.push((n, rt));
            }
        }
    }
}

/// The pairs (variable, run node) where the runs of the clauses at the node
/// give a linear variable of the site a new value of one kind on each path,
/// and no other fact at the node moves it or gives it a value.
/// `copy_part` gives each such pair a move and an overwrite (or only an
/// overwrite) at the node: a new value on some paths. These facts are more
/// precise:
///
/// - `unwinds`: each run moves the value and then gives the variable an
///   empty value (`t = None`) on each path. The old value ends at the node
///   with no move (`unwound_at`), so a use after the node is no use after a
///   move. If the variable holds no linear value before the node, the node
///   gives it the empty value (`rebound_at` and `empty_at`) in place of
///   that.
/// - `binds`: each run gives a new value on each path and does not move
///   it. The new value is sure (`rebound_at` in place of `overwrites`): an
///   overwrite of a live value stays an error (W0601), and a use after the
///   node is no use after a move.
/// - `quiet`: each run that touches the variable gives it an empty value
///   (after a move) or a new value on each path ([`Quiet`]). If the
///   variable holds no linear value before the node on any path
///   ([`may_live_before`]), the move ends nothing: it goes. A use after a
///   move before the node stays an error (W0302), because each such run
///   uses the variable at the node. [`renew`] treats the case where the
///   value is live on each path.
#[derive(Default)]
struct Settle {
    unwinds: BTreeSet<VarAt>,
    binds: BTreeSet<VarAt>,
    quiet: BTreeMap<VarAt, Quiet>,
}

/// The runs at a node of a pair of [`Settle::quiet`].
#[derive(Clone, Copy)]
struct Quiet {
    /// A path through the node keeps the old value: a run that does not
    /// touch the variable, or an abort before the runs.
    old: bool,
    /// A run gives an empty value.
    empty: bool,
    /// A run gives a new value with a linear part.
    new: bool,
    /// A run moves the old value.
    moves: bool,
}

impl Settle {
    fn is_empty(&self) -> bool {
        self.unwinds.is_empty() && self.binds.is_empty() && self.quiet.is_empty()
    }

    /// True if the pair gets its facts here on each path: the pairs of
    /// `quiet` need a check first.
    fn sure(&self, vn: VarAt) -> bool {
        self.unwinds.contains(&vn) || self.binds.contains(&vn)
    }

    /// Changes the facts of each pair. The pairs of `unwinds` in `none`
    /// (the variable holds no linear value before the node) get the empty
    /// value in place of the end of the old value.
    fn apply(&self, facts: &mut FnFacts, none: &BTreeSet<VarAt>) {
        let moved = |vn: &VarAt| self.unwinds.contains(vn) || self.quiet.contains_key(vn);
        // The overwrite stays only if a path can give a new value with a
        // linear part, and not on each path.
        let ow = |vn: &VarAt| {
            self.unwinds.contains(vn)
                || self.binds.contains(vn)
                || self
                    .quiet
                    .get(vn)
                    .is_some_and(|q| !q.new || (!q.old && !q.empty))
        };
        facts.moved_at.retain(|vn| !moved(vn));
        facts.rest_linear.retain(|vn| !moved(vn));
        facts.overwrites.retain(|vn| !ow(vn));
        let add = |rows: &mut Vec<VarAt>, vn: VarAt| {
            if !rows.contains(&vn) {
                rows.push(vn);
            }
        };
        for &vn in &self.unwinds {
            if none.contains(&vn) {
                add(&mut facts.rebound_at, vn);
                add(&mut facts.empty_at, vn);
            } else {
                add(&mut facts.unwound_at, vn);
            }
        }
        for &vn in &self.binds {
            add(&mut facts.rebound_at, vn);
        }
        // Each path gives one kind of new value: the variable is sure to
        // hold it after the node.
        for (&vn, q) in &self.quiet {
            if q.old || q.empty == q.new {
                continue;
            }
            add(&mut facts.rebound_at, vn);
            if q.empty {
                add(&mut facts.empty_at, vn);
            }
        }
    }
}

/// For each node, if the linear variable `v` can hold a live value before
/// the node on some path from the entry: the rules of `live_linear` of the
/// spec, as a may analysis. A new value with a linear part (`rebound_at`
/// with no `empty_at`) or an overwrite makes it live. A move of all of it
/// (no `rest_linear`) or an unwind ends it.
fn may_live_before(facts: &FnFacts, v: VarId) -> Vec<bool> {
    let n = facts.nodes.len();
    let at = |rows: &[(VarId, NodeId)]| -> Vec<bool> {
        let mut out = vec![false; n];
        for &(w, x) in rows {
            if w == v {
                if let Some(b) = out.get_mut(x.index()) {
                    *b = true;
                }
            }
        }
        out
    };
    let (rb, empty, ow) = (
        at(&facts.rebound_at),
        at(&facts.empty_at),
        at(&facts.overwrites),
    );
    let (mv, rest, unw) = (
        at(&facts.moved_at),
        at(&facts.rest_linear),
        at(&facts.unwound_at),
    );
    let flag = |f: &[bool], i: usize| f.get(i).copied().unwrap_or(false);
    let mut succs: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(a, b) in &facts.cfg_edge {
        if let Some(s) = succs.get_mut(a.index()) {
            s.push(b.index());
        }
    }
    let out_of = |i: usize, inp: bool| {
        let gen = (flag(&rb, i) && !flag(&empty, i)) || flag(&ow, i);
        let kill = (flag(&mv, i) && !flag(&rest, i)) || flag(&unw, i);
        gen || (inp && !kill)
    };
    // The least solution: start with no node live, and add.
    let mut inp = vec![false; n];
    let mut work: Vec<usize> = (0..n).collect();
    while let Some(i) = work.pop() {
        if !out_of(i, inp.get(i).copied().unwrap_or(false)) {
            continue;
        }
        for &j in succs.get(i).map_or(&[][..], Vec::as_slice) {
            if let Some(b) = inp.get_mut(j) {
                if !*b {
                    *b = true;
                    work.push(j);
                }
            }
        }
    }
    inp
}

/// The numbers of the runs of each certain handler at each node: all runs,
/// and the runs that are not later runs (`Handlers::later_runs`).
type CertainRuns<'a> = (
    &'a HashMap<(NodeId, HandlerId), usize>,
    &'a HashMap<(NodeId, HandlerId), usize>,
);

/// The runs of the certain handler `h` at node `n` that can keep the old
/// value of `v`: each run, or each run that is not a later run if no later
/// run touches `v`.
fn certain_need(
    later_touch: &HashSet<VarAt>,
    (all, first): CertainRuns<'_>,
    (v, n, h): (VarId, NodeId, HandlerId),
) -> Option<usize> {
    if later_touch.contains(&(v, n)) {
        all.get(&(n, h)).copied()
    } else {
        first.get(&(n, h)).copied()
    }
}

/// The variables that each run of a certain handler at a node moves on each
/// path, and that no other run there touches: the node moves all of them.
fn moved_in_full(
    certain_moves: &HashMap<(VarId, NodeId, HandlerId), usize>,
    touched: &BTreeMap<VarAt, (usize, bool)>,
    later_touch: &HashSet<VarAt>,
    certain: CertainRuns<'_>,
) -> BTreeSet<VarAt> {
    certain_moves
        .iter()
        .filter(|&(&(v, n, h), &k)| {
            certain_need(later_touch, certain, (v, n, h)) == Some(k)
                && touched.get(&(v, n)).is_some_and(|t| t.0 == k && !t.1)
        })
        .map(|(&(v, n, _), _)| (v, n))
        .collect()
}

/// The uses of the pairs of `Handlers::after_runs`. A run of handler `g` can
/// end with a value of the site moved (`gone`), and a later run of `h` at the
/// same call uses it (`uses`): the value moves at the `Main` node, and the use
/// is at the nodes that follow it (W0302, W0502). The two runs are not
/// alternatives there, as [`split_moves`] has them.
fn use_after_runs(
    facts: &mut FnFacts,
    hx: &Handlers,
    gone: &BTreeSet<(NodeId, HandlerId, VarId)>,
    uses: &BTreeSet<(NodeId, HandlerId, VarId)>,
) {
    for ((n, g, h), next) in &hx.after_runs {
        let from = (*n, *h, VarId(0));
        for &(_, _, v) in (uses.range(from..)).take_while(|x| (x.0, x.1) == (*n, *h)) {
            if !gone.contains(&(*n, *g, v)) {
                continue;
            }
            // A value that a run gives the variable does not hide the use.
            facts.rebound_at.retain(|&vn| vn != (v, *n));
            facts.overwrites.retain(|&vn| vn != (v, *n));
            if !facts.moved_at.contains(&(v, *n)) {
                facts.moved_at.push((v, *n));
            }
            facts.uses.extend(next.iter().map(|&x| (v, x)));
        }
    }
}

/// A run node with more than one run of a clause: each run is a path
/// (`call_op_clauses`). A move of a variable at that node that stays after
/// [`renew`] is a move of all of it only if each run moves it on each path.
/// If a run does not touch the variable, or a path of a run stops with it
/// live, the node moves it only in part (`rest_linear`): the value can still
/// be live after the node (W0601). A move in `full` is a move of all of it:
/// each run of a handler that runs on each path before the other runs
/// moves it, and no other run touches it. If no later run of the handler
/// (`Handlers::later_runs`) touches it, only the runs that are not later
/// runs must move it: a later run comes after one of them.
fn split_moves(
    facts: &mut FnFacts,
    runs_at: &HashMap<NodeId, usize>,
    touched: &BTreeMap<(VarId, NodeId), (usize, bool)>,
    full: &BTreeSet<(VarId, NodeId)>,
) {
    for (&(v, n), &(count, live)) in touched {
        let runs = runs_at.get(&n).copied().unwrap_or(0);
        let part = (count < runs || live) && !full.contains(&(v, n));
        if part && facts.moved_at.contains(&(v, n)) && !facts.rest_linear.contains(&(v, n)) {
            facts.rest_linear.push((v, n));
        }
    }
}

/// For each node, if the linear variable `v` holds a live value before the
/// node on each path from the entry: the rules of `live_linear` of the spec,
/// as a must analysis. A new value with a linear part (`rebound_at` with no
/// `empty_at`) or an overwrite makes it live. A move of all of it (no
/// `rest_linear`), an empty value, the end of its scope or an unwind ends it.
fn live_before(facts: &FnFacts, v: VarId) -> Vec<bool> {
    let n = facts.nodes.len();
    let at = |rows: &[(VarId, NodeId)]| -> Vec<bool> {
        let mut out = vec![false; n];
        for &(w, x) in rows {
            if w == v {
                if let Some(b) = out.get_mut(x.index()) {
                    *b = true;
                }
            }
        }
        out
    };
    // A value that is not linear (a `once` closure) has a value after each
    // new value: `empty_at` only says that it has no linear part. An
    // `overwrites` (a new value on some paths) does not stop `moved` for it.
    let none: [(VarId, NodeId); 0] = [];
    let linear = facts.var(v).flags.linear;
    let (rb, empty, ow) = (
        at(&facts.rebound_at),
        at(if linear { &facts.empty_at } else { &none }),
        at(if linear { &facts.overwrites } else { &none }),
    );
    let (mv, rest, end, unw) = (
        at(&facts.moved_at),
        at(&facts.rest_linear),
        at(&facts.scope_end),
        at(&facts.unwound_at),
    );
    let flag = |f: &[bool], i: usize| f.get(i).copied().unwrap_or(false);
    let mut preds: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(a, b) in &facts.cfg_edge {
        if let Some(p) = preds.get_mut(b.index()) {
            p.push(a.index());
        }
    }
    let out_of = |i: usize, inp: bool| {
        let gen = (flag(&rb, i) && !flag(&empty, i)) || flag(&ow, i);
        let kill = (flag(&mv, i) && !flag(&rest, i))
            || (flag(&rb, i) && flag(&empty, i))
            || flag(&end, i)
            || flag(&unw, i);
        gen || (inp && !kill)
    };
    // The greatest solution: start with each node live, and remove.
    let mut inp: Vec<bool> = preds.iter().map(|p| !p.is_empty()).collect();
    loop {
        let mut changed = false;
        for i in 0..n {
            let ps = preds.get(i).map_or(&[][..], Vec::as_slice);
            let new = !ps.is_empty()
                && ps
                    .iter()
                    .all(|&p| out_of(p, inp.get(p).copied().unwrap_or(false)));
            if inp.get(i).copied() != Some(new) {
                if let Some(b) = inp.get_mut(i) {
                    *b = new;
                }
                changed = true;
            }
        }
        if !changed {
            return inp;
        }
    }
}

/// The value of a variable of the site on a path through the part of a
/// clause ([`kept_on_a_path`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
enum Held {
    /// The value before the run node: the part did not move it or bind it.
    Old,
    /// The part moved the value, and gave it no new value after.
    Moved,
    /// The part gave the variable a new value with a linear part.
    New,
    /// The part gave the variable a new value with no linear part
    /// (`empty_at`, such as `None`).
    Empty,
}

/// The ends of the paths through the part of a clause for one variable
/// ([`kept_on_a_path`]).
#[derive(Clone, Debug, Default)]
struct PathEnds {
    /// A path stops with the variable live: no move, or a new value after
    /// the last move.
    live: bool,
    /// A path stops on the normal path with the variable moved.
    moved: bool,
    /// As `live`, but only for a value with a linear part: an empty value
    /// (`Held::Empty`) is not live.
    held: bool,
    /// A path gives the variable a new value while it holds a value: an
    /// overwrite.
    overwrite: bool,
    /// A path gives the variable a new value while it holds the old value.
    over_old: bool,
    /// A path gives the variable a new value while it holds a new value of
    /// the part with a linear part.
    leak: bool,
    /// The values of the variable where the paths stop, on the normal path
    /// and on an abort path.
    states: BTreeSet<Held>,
    /// The nodes where an abort leaves the clause, each with the values of
    /// the variable there.
    aborts: BTreeSet<(NodeId, Held)>,
}

impl PathEnds {
    /// Each path stops with the value `h`, and no path gives the variable a
    /// new value while it holds a new value of the part.
    fn only(&self, h: Held) -> bool {
        !self.leak && self.states.len() == 1 && self.states.contains(&h)
    }
}

/// Copies the facts of the nodes `nodes` of a clause to the node `n` that
/// runs it, with σ `s`: the variables that are not in `own` and the places
/// that the clause can see. A change of a place gets a `call_mut` with the
/// root of the parameter, or the root of the clauses of the capability
/// `cap` for a place of the site. With `given` (a call that runs the
/// clause), a change through a parameter has the callee root of the
/// argument whose given place it is below (none for a place of the callee
/// frame or of an `rc` group).
fn copy_part(
    facts: &mut FnFacts,
    part: &FnFacts,
    m: &Mapper<'_>,
    (nodes, own): (&HashSet<NodeId>, &HashSet<VarId>),
    (s, ins, given): (&Sigma, &[usize], Option<&GivenRoots>),
    (n, cap): (NodeId, Option<CapId>),
) -> FnFacts {
    let mut new = FnFacts::default();
    let at = |x: &NodeId| nodes.contains(x);
    let vars = |rows: &[(VarId, NodeId)]| -> Vec<VarId> {
        rows.iter()
            .filter(|(v, x)| at(x) && !own.contains(v))
            .map(|(v, _)| *v)
            .collect()
    };
    new.uses = vars(&part.uses).into_iter().map(|v| (v, n)).collect();
    new.moved_at = vars(&part.moved_at).into_iter().map(|v| (v, n)).collect();
    new.rest_linear = vars(&part.rest_linear)
        .into_iter()
        .map(|v| (v, n))
        .collect();
    let mut over = vars(&part.overwrites);
    // A new value of a variable outside the clause is a new value at the
    // run node on some paths: the old value can be overwritten, and the
    // variable can hold the new value after (no `rebound_at`: the clause
    // need not give it on each path).
    over.extend(
        vars(&part.rebound_at)
            .into_iter()
            .filter(|v| m.locals.contains(v)),
    );
    new.overwrites = over.into_iter().map(|v| (v, n)).collect();
    new.unset_at = vars(&part.unset_at).into_iter().map(|v| (v, n)).collect();
    let places = |rows: &[(NodeId, PlaceId)]| -> Vec<PlaceId> {
        rows.iter()
            .filter(|(x, _)| at(x))
            .map(|(_, q)| *q)
            .collect()
    };
    let clause_root = cap.map_or(crate::roots::STORED, crate::roots::clause);
    // A parameter of the clause points into its own root and into the places
    // of the arguments (plan stage F15): a change through it has a row for
    // each. The row of the place of an argument at a node that has a row
    // below the root of that parameter is the same change: the row of the
    // parameter maps it.
    let rows: Vec<(NodeId, PlaceId, bool)> = part
        .mutates_at
        .iter()
        .map(|&(x, q)| (x, q, false))
        .chain(part.lends_mut.iter().map(|&(x, q)| (x, q, true)))
        .filter(|(x, _, _)| at(x))
        .collect();
    let mut through: HashSet<(NodeId, u32)> = HashSet::new();
    for &(x, q, _) in &rows {
        if let Some(i) = m.param_of(facts, q) {
            through.insert((x, i));
        }
    }
    for (x, q, lends) in rows {
        let same = through.iter().any(|&(y, i)| {
            y == x && {
                let i = i as usize;
                s.args
                    .get(i)
                    .into_iter()
                    .chain(s.helds.get(i))
                    .flatten()
                    .any(|&b| at_or_below(facts, q, b))
            }
        });
        if same && m.param_of(facts, q).is_none() {
            continue;
        }
        let (root, ps) = match m.map(facts, s, q) {
            Mapped::Param(_, ps) if given.is_some() => (None, ps),
            Mapped::Param(i, ps) => {
                let i = i as usize;
                (
                    Some(crate::roots::param(ins.get(i).copied().unwrap_or(i))),
                    ps,
                )
            }
            Mapped::Same(q) => {
                let root = m
                    .param_runs
                    .get(&x)
                    .map_or(clause_root, |&i| crate::roots::fn_arg(i as usize));
                (Some(root), vec![q])
            }
            Mapped::Own => continue,
        };
        for x in ps {
            if lends {
                new.lends_mut.push((n, x));
            } else {
                new.mutates_at.push((n, x));
            }
            match (root, given) {
                (Some(root), _) => new.call_mut.push((n, x, root)),
                (None, Some(g)) => {
                    for r in given_roots(facts, g, x) {
                        new.call_mut.push((n, x, r));
                    }
                }
                (None, None) => {}
            }
        }
    }
    // A move of a variable of the site, or a new value of it, in the clause
    // is a change of its root place at the run node. A reference argument
    // of the operation that points into that place is invalid in the
    // clause after the change (W0312), as after a write. The change is a
    // `lends_mut`, not a `mutates_at`: a move or a new value after a move
    // needs no `mut` in the signature (W0703), as outside a clause.
    let changed: Vec<(VarId, NodeId)> = part
        .moved_at
        .iter()
        .filter(|(v, x)| at(x) && !own.contains(v))
        .chain(
            part.rebound_at
                .iter()
                .filter(|(v, x)| at(x) && !own.contains(v) && m.locals.contains(v)),
        )
        .copied()
        .collect();
    for (v, x) in changed {
        let root = m
            .param_runs
            .get(&x)
            .map_or(clause_root, |&i| crate::roots::fn_arg(i as usize));
        let roots = m.owned.get(&v).map_or(&[][..], Vec::as_slice);
        // A move of a part (`give(s.a)`, `match w.s { A(xs) => .. }`)
        // changes only the part. It is a change for an argument that points
        // into the part, not for an argument that points to the whole value
        // (the callee can write the part again).
        let parts: Vec<PlaceId> = part
            .moved_part
            .iter()
            .filter(|&&(q, y)| y == x && roots.iter().any(|&r| q != r && at_or_below(facts, q, r)))
            .map(|&(q, _)| q)
            .collect();
        let hit: Vec<PlaceId> = if parts.is_empty() {
            roots.to_vec()
        } else {
            parts
                .into_iter()
                .filter(|&q| {
                    s.args
                        .iter()
                        .chain(&s.helds)
                        .flatten()
                        .any(|&a| part_overlaps(facts, a, q))
                })
                .collect()
        };
        for q in hit {
            new.lends_mut.push((n, q));
            new.call_mut.push((n, q, root));
        }
    }
    for q in places(&part.reads_at) {
        let ps = m.places(facts, s, q);
        new.reads_at.extend(ps.into_iter().map(|x| (n, x)));
    }
    for q in places(&part.releases_at) {
        let ps = m.places(facts, s, q);
        new.releases_at.extend(ps.into_iter().map(|x| (n, x)));
    }
    let parts: Vec<PlaceId> = part
        .moved_part
        .iter()
        .filter(|(_, x)| at(x))
        .map(|(q, _)| *q)
        .collect();
    for q in parts {
        let ps = m.places(facts, s, q);
        new.moved_part.extend(ps.into_iter().map(|x| (x, n)));
    }
    new.performs_at = part
        .performs_at
        .iter()
        .filter(|(x, _)| at(x))
        .map(|(_, c)| (n, *c))
        .collect();
    new.escapes_at = part
        .escapes_at
        .iter()
        .filter(|(x, _)| at(x))
        .map(|(_, e)| (n, e.clone()))
        .collect();
    // A node that runs a clause is a suspension point: it can abort if a
    // node of the clause can, a `resume` too (ADR 0005: each named effect
    // can abort, W0602), also when the clause resumes on each path and the
    // node has no abort edge to the handler (plan stage F15).
    if part.may_abort.iter().any(at) {
        new.may_abort.push(n);
    }
    if part.multi_at.iter().any(at) {
        new.multi_at.push(n);
    }
    new
}

/// The uses of the clauses at their run nodes ([`project`]), for
/// [`late_uses`].
#[derive(Debug, Default)]
pub struct LateUses {
    /// The moves of the run nodes before the clauses come: the arguments
    /// that a call or a perform moves at its `Main` node.
    moves: HashSet<(VarId, NodeId)>,
    /// The parts that these moves move.
    parts: HashSet<(PlaceId, NodeId)>,
    /// Each use `(v, n)` of a clause at its run node `n` that can see the
    /// value of `v` from the site, with the places that the clause reads,
    /// changes or lends. The uses of one clause share one set of places.
    uses: Vec<(VarId, NodeId, Rc<[PlaceId]>)>,
    /// The handler of each row of `uses`.
    handlers: Vec<HandlerId>,
    /// For each node of `OpNodes::first` where a run of a value comes first:
    /// the places that the runs of the call change, each with its node of the
    /// call ([`call_nodes`]).
    run_changes: HashMap<NodeId, Vec<(NodeId, PlaceId)>>,
    /// The nodes of these calls ([`call_nodes`]). The frame of the run ends
    /// at some of them.
    run_nodes: BTreeMap<NodeId, Vec<NodeId>>,
    /// The places that the clauses of each handler change at a node of
    /// `OpNodes::first` where an operation of its effect comes first.
    op_changes: HashMap<NodeId, Vec<(HandlerId, PlaceId)>>,
    /// The rows that only a part of a clause with a resume point in a scope
    /// body gives to a node that runs it (the `pre` part at a run node, the
    /// `post` part at `Post`), by the node and the clause (plan stage R0z
    /// Z5, [`OwnRows`]).
    own_post: HashMap<(NodeId, BodyId), OwnRows>,
    /// For each `Main` node of a terminator that runs a clause: the places
    /// that the other code there changes (the callee, function values).
    call_changes: HashMap<NodeId, BTreeSet<PlaceId>>,
    /// For the same nodes and each handler: the places that the first parts
    /// of its clauses change.
    run_rows: HashMap<NodeId, BTreeMap<HandlerId, BTreeSet<PlaceId>>>,
    /// The uses of the variables before the clauses come: the site, the
    /// callees and the function values that they run.
    site_uses: Vec<VarAt>,
    /// For each node that runs a clause: the places that the first part of
    /// each clause changes there.
    clause_rows: HashMap<NodeId, BTreeMap<(HandlerId, BodyId), BTreeSet<PlaceId>>>,
    /// For the same nodes: the `AbortValue` nodes of their aborts, each with
    /// its handler.
    landings: HashMap<NodeId, BTreeSet<(Option<HandlerId>, NodeId)>>,
}

impl LateUses {
    /// The places of `op_changes`, each with its node.
    pub fn clause_changes(&self) -> Vec<(NodeId, PlaceId)> {
        self.op_changes
            .iter()
            .flat_map(|(&n, all)| all.iter().map(move |&(_, q)| (n, q)))
            .collect()
    }
}

/// The rows of a node that [`continuations`] reads for a region (plan stage
/// R0z Z5): the places that the node changes, reads and frees, and the
/// variables that it moves.
#[derive(Clone, Debug, Default)]
struct OwnRows {
    changes: BTreeSet<PlaceId>,
    reads: BTreeSet<PlaceId>,
    frees: BTreeSet<PlaceId>,
    moves: BTreeSet<VarId>,
}

impl OwnRows {
    /// The rows of the facts `f` at node `x`, or at each node if `x` is
    /// `None`.
    fn of(f: &FnFacts, x: Option<NodeId>) -> Self {
        let at = |n: NodeId| x.is_none_or(|x| x == n);
        Self {
            changes: f
                .mutates_at
                .iter()
                .chain(&f.lends_mut)
                .filter(|r| at(r.0))
                .map(|r| r.1)
                .collect(),
            reads: f.reads_at.iter().filter(|r| at(r.0)).map(|r| r.1).collect(),
            frees: f
                .releases_at
                .iter()
                .filter(|r| at(r.0))
                .map(|r| r.1)
                .chain(f.moved_part.iter().filter(|r| at(r.1)).map(|r| r.0))
                .collect(),
            moves: f.moved_at.iter().filter(|r| at(r.1)).map(|r| r.0).collect(),
        }
    }

    /// Adds the rows of `o`.
    fn add(&mut self, o: &Self) {
        self.changes.extend(o.changes.iter().copied());
        self.reads.extend(o.reads.iter().copied());
        self.frees.extend(o.frees.iter().copied());
        self.moves.extend(o.moves.iter().copied());
    }

    /// Removes the rows of `o`.
    fn remove(&mut self, o: &Self) {
        self.changes.retain(|q| !o.changes.contains(q));
        self.reads.retain(|q| !o.reads.contains(q));
        self.frees.retain(|q| !o.frees.contains(q));
        self.moves.retain(|v| !o.moves.contains(v));
    }
}

/// The uses `uses` of a clause at its run node that can see the value of
/// their variable from the site ([`exposed`]), each with the places that the
/// clause (rows `part`, nodes `nodes`) reads, changes or lends.
///
/// The places are a set: each use of the result only asks if a place of the
/// set is in a relation. So the places come sorted and once each, and the
/// uses share them. A clause that runs other clauses has the rows of their
/// runs many times, and a copy for each use made the memory grow with the
/// square of the runs.
fn clause_uses(
    (part, nodes, preds): (&FnFacts, &HashSet<NodeId>, &Preds),
    uses: &[(VarId, NodeId)],
) -> Vec<(VarId, NodeId, Rc<[PlaceId]>)> {
    let places: BTreeSet<PlaceId> = part
        .reads_at
        .iter()
        .chain(&part.mutates_at)
        .chain(&part.lends_mut)
        .filter(|(x, _)| nodes.contains(x))
        .map(|&(_, q)| q)
        .collect();
    let places: Rc<[PlaceId]> = places.into_iter().collect();
    // The test of `exposed` reads only the variable, not the node: each
    // variable gets one test. The rows of a clause that runs other clauses
    // can have the same variable many times.
    let mut seen: HashMap<VarId, bool> = HashMap::new();
    uses.iter()
        .filter(|&&(v, _)| {
            *seen
                .entry(v)
                .or_insert_with(|| exposed((part, nodes, preds), v))
        })
        .map(|&(v, n)| (v, n, Rc::clone(&places)))
        .collect()
}

/// A move of a part of a value in a clause ([`open_moves`]).
///
/// A reference to the whole value stays valid if the clause gives the part
/// a new value. But nobody can read through it while the part is away.
struct OpenMove {
    /// The part.
    place: PlaceId,
    /// The nodes of the clause that a path from the move reaches before the
    /// part gets a new value.
    after: HashSet<NodeId>,
}

/// The moves of parts of values at the nodes `nodes` of a clause, with the
/// rows `part` of the clause and its nodes `pre` and `post`. `owned` has the
/// root places of each variable.
fn open_moves(
    facts: &FnFacts,
    (part, pre, post): (&FnFacts, &HashSet<NodeId>, &HashSet<NodeId>),
    nodes: &HashSet<NodeId>,
    preds: &Preds,
    owned: &HashMap<VarId, Vec<PlaceId>>,
) -> Vec<OpenMove> {
    let moves: Vec<(PlaceId, NodeId)> = part
        .moved_part
        .iter()
        .filter(|(_, y)| nodes.contains(y))
        .copied()
        .collect();
    if moves.is_empty() {
        return Vec::new();
    }
    let mut succs: Preds = HashMap::new();
    for &b in pre.union(post) {
        for &a in preds.get(&b).into_iter().flatten() {
            succs.entry(a).or_default().push(b);
        }
    }
    let mut filled: HashMap<NodeId, Vec<PlaceId>> = HashMap::new();
    for &(x, q) in &part.mutates_at {
        filled.entry(x).or_default().push(q);
    }
    for &(v, x) in &part.rebound_at {
        let roots = owned.get(&v).into_iter().flatten();
        filled.entry(x).or_default().extend(roots);
    }
    moves
        .into_iter()
        .map(|(place, y)| {
            let mut after: HashSet<NodeId> = HashSet::new();
            let mut work = vec![y];
            while let Some(x) = work.pop() {
                for &z in succs.get(&x).into_iter().flatten() {
                    if !after.insert(z) {
                        continue;
                    }
                    let mut new = filled.get(&z).into_iter().flatten();
                    if !new.any(|&q| at_or_below(facts, place, q)) {
                        work.push(z);
                    }
                }
            }
            OpenMove { place, after }
        })
        .collect()
}

/// The parts of `open` that a clause moves before it reads them, or a value
/// that has them, through a parameter. `s` has the places of the arguments of
/// the run.
fn moved_under_param(
    facts: &mut FnFacts,
    part: &FnFacts,
    m: &Mapper<'_>,
    s: &Sigma,
    open: &[OpenMove],
) -> Vec<PlaceId> {
    let mut out = Vec::new();
    for o in open {
        let mut reads: Vec<PlaceId> = part
            .reads_at
            .iter()
            .filter(|(x, q)| o.after.contains(x) && m.param_of(facts, *q).is_some())
            .map(|x| x.1)
            .collect();
        reads.sort();
        reads.dedup();
        for q in reads {
            let ps = m.places(facts, s, q);
            let hit =
                |&p: &PlaceId| part_overlaps(facts, p, o.place) || part_overlaps(facts, o.place, p);
            if ps.iter().any(hit) {
                out.push(o.place);
                break;
            }
        }
    }
    out
}

/// The predecessors of each node of `nodes` through the edges of `facts`
/// inside `nodes`.
type Preds = HashMap<NodeId, Vec<NodeId>>;

/// The [`Preds`] of the nodes `nodes`, from the predecessors `all` of each
/// node of the facts.
fn preds_in(all: &Preds, nodes: &HashSet<NodeId>) -> Preds {
    let mut preds: Preds = HashMap::new();
    for &b in nodes {
        for &a in all.get(&b).into_iter().flatten() {
            if nodes.contains(&a) {
                preds.entry(b).or_default().push(a);
            }
        }
    }
    preds
}

/// Each node of the calls (or other instructions) with a node in `nodes`, and
/// the nodes of the call in `nodes`: a call can have more than one (the
/// callee at `Main` and the value that it runs at `Ret`).
pub fn call_nodes(table: &NodeTable, nodes: &BTreeSet<NodeId>) -> BTreeMap<NodeId, Vec<NodeId>> {
    let mut calls: HashMap<(BodyId, BlockId, u32), Vec<NodeId>> = HashMap::new();
    if nodes.is_empty() {
        return BTreeMap::new();
    }
    for (k, n) in table.iter() {
        if nodes.contains(n) {
            calls.entry((k.body, k.block, k.at)).or_default().push(*n);
        }
    }
    table
        .iter()
        .filter_map(|(k, &n)| Some((n, calls.get(&(k.body, k.block, k.at))?.clone())))
        .collect()
}

/// The uses of the clauses that the run nodes see after the moves of their
/// arguments.
///
/// B-1 of the second review of group F (follow-up F20.3) and B-2 of the
/// third review (follow-up F20.4). It runs when the facts have their owners
/// and the versions of the parts.
///
/// A clause runs while the call waits, after the call moved its arguments
/// at the run node. The spec gives `moved` and `invalid` only at a node after
/// the node of the move, and the operand use of an argument is at that node
/// too. So a use `(v, n)` of a clause also goes to each successor of the
/// run node `n`, if:
///
/// - the run node moves `v`: all of `v`, or a part of `v` that the clause
///   reads, changes or lends (W0302); or
/// - `v` points into a place that a move of the run node frees: the root of
///   a variable that moves, or a part that moves (W0301); or
/// - `v` points into a place that the callee of the run node changes before
///   the clause runs (`OpNodes::first`, W0301); or
/// - `v` points into a local of a value that the callee runs before the
///   clause runs: the frame of the run is gone then (W0301). The local ends
///   at the nodes after the run, so the use goes to their successors.
///
/// A clause that gives `v` a new value on each path to the use does not use
/// the value of the site (`exposed`, I-10 of the third review).
pub fn late_uses(facts: &mut FnFacts, hx: &Handlers, late: &LateUses) {
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    // The rows by variable and by node: each use reads only its own rows
    // (stage C1.4; a scan of all rows for each use was quadratic).
    let mut roots: HashMap<VarId, Vec<PlaceId>> = HashMap::new();
    for &(r, w) in &facts.owner {
        roots.entry(w).or_default().push(r);
    }
    let mut points: HashMap<VarId, Vec<PlaceId>> = HashMap::new();
    for &(w, q) in &facts.points_into {
        points.entry(w).or_default().push(q);
    }
    let mut parts_by: HashMap<NodeId, Vec<PlaceId>> = HashMap::new();
    for &(m, x) in &late.parts {
        parts_by.entry(x).or_default().push(m);
    }
    let mut moves_by: HashMap<NodeId, Vec<VarId>> = HashMap::new();
    for &(w, x) in &late.moves {
        moves_by.entry(x).or_default().push(w);
    }
    let none: Vec<PlaceId> = Vec::new();
    let roots_of = |w: VarId| roots.get(&w).unwrap_or(&none);
    let mut firsts: HashMap<NodeId, Vec<(NodeId, PlaceId)>> = HashMap::new();
    for f in hx.op_places.first.iter().chain(&hx.inner_ops.first) {
        let to = firsts.entry(f.node).or_default();
        to.extend(f.before.iter().map(|&q| (f.node, q)));
        if f.run_first {
            to.extend(late.run_changes.get(&f.node).into_iter().flatten());
        }
    }
    // The locals of the runs that come first, by the call: each with the node
    // where it ends.
    let mut ended: HashMap<NodeId, Vec<(NodeId, PlaceId)>> = HashMap::new();
    for &(w, x) in &facts.scope_end {
        for &call in late.run_nodes.get(&x).into_iter().flatten() {
            let ends = roots_of(w).iter().map(|&r| (x, r));
            ended.entry(call).or_default().extend(ends);
        }
    }
    let rebound: HashSet<VarAt> = facts.rebound_at.iter().copied().collect();
    let mut out = Vec::new();
    let mut kept = Vec::new();
    for ((v, n, places), h) in late.uses.iter().zip(&late.handlers) {
        let (v, n) = (*v, *n);
        let parts_at: &[PlaceId] = parts_by.get(&n).map_or(&[], Vec::as_slice);
        // The places that the moves of the run node free.
        let mut freed: Vec<PlaceId> = parts_at.to_vec();
        for &w in moves_by.get(&n).into_iter().flatten() {
            for &r in roots_of(w) {
                if !parts_at.iter().any(|&m| at_or_below(facts, m, r)) {
                    freed.push(r);
                }
            }
        }
        let moved = late.moves.contains(&(v, n)) && {
            let roots = roots_of(v);
            let mine: Vec<PlaceId> = parts_at
                .iter()
                .copied()
                .filter(|&m| roots.iter().any(|&r| at_or_below(facts, m, r)))
                .collect();
            // A move of a part: the clause must access that part.
            mine.is_empty()
                || places.iter().any(|&q| {
                    mine.iter()
                        .any(|&m| at_or_below(facts, q, m) || at_or_below(facts, m, q))
                })
        };
        let into = points
            .get(&v)
            .into_iter()
            .flatten()
            .any(|&q| freed.iter().any(|&f| at_or_below(facts, q, f)));
        // The place of a reference that the callee changes before the clause
        // runs (`OpNodes::first`).
        let others = late
            .op_changes
            .get(&n)
            .into_iter()
            .flatten()
            .filter(|(o, _)| o != h)
            .map(|&(_, q)| (n, q));
        let changed: Vec<(NodeId, PlaceId)> = firsts
            .get(&n)
            .into_iter()
            .flatten()
            .copied()
            .chain(others)
            .collect();
        let mut gone: Vec<(NodeId, PlaceId)> = Vec::new();
        for &q in points.get(&v).into_iter().flatten() {
            let ends =
                |&&(_, m): &&(NodeId, PlaceId)| crate::analysis::apply::may_invalidate(facts, m, q);
            gone.extend(changed.iter().filter(ends).map(|&(x, _)| (x, q)));
        }
        // A clause that gives the variable a new value at the node can run
        // after this one: the use after the node does not see the old value.
        if rebound.contains(&(v, n)) {
            kept.extend(gone.iter().map(|&(_, q)| (n, q)));
        }
        for &(x, r) in ended.get(&n).into_iter().flatten() {
            let targets = points.get(&v).into_iter().flatten().copied();
            gone.extend(
                targets
                    .filter(|&q| at_or_below(facts, q, r))
                    .map(|q| (x, q)),
            );
        }
        // A callee that never returns, in a closure body: no node comes after
        // the change, so no node can have the use.
        let last = |x: &NodeId| succ.get(x).is_none_or(Vec::is_empty);
        if gone.iter().all(|(x, _)| last(x)) {
            kept.extend(gone.iter().map(|&(_, q)| (n, q)));
        }
        // The use comes after each node that has the change.
        let mut at: BTreeSet<NodeId> = gone.iter().map(|&(x, _)| x).collect();
        if moved || into {
            at.insert(n);
        }
        for n in at {
            out.extend(succ.get(&n).into_iter().flatten().map(|&x| (v, x)));
        }
    }
    facts.uses.extend(out);
    for (n, q) in kept {
        facts.call_arg.push((n, q, crate::roots::KEPT));
        facts.call_mut.push((n, q, crate::roots::KEPT_CHANGE));
    }
}

/// True if a use of variable `v` in the clause with the rows `part`, the
/// nodes `nodes` and the edges `preds` between them can see the value of `v`
/// from the site: a path from a node of the clause with no predecessor in
/// the clause to the use has no new value of `v` (`rebound_at`) before the
/// use.
fn exposed((part, nodes, preds): (&FnFacts, &HashSet<NodeId>, &Preds), v: VarId) -> bool {
    let rebound: HashSet<NodeId> = part
        .rebound_at
        .iter()
        .filter(|(x, n)| *x == v && nodes.contains(n))
        .map(|(_, n)| *n)
        .collect();
    let uses: Vec<NodeId> = part
        .uses
        .iter()
        .filter(|(x, n)| *x == v && nodes.contains(n))
        .map(|(_, n)| *n)
        .collect();
    // A use with no use row in the clause (a run node of a nested clause):
    // the value can come from the site.
    if uses.is_empty() {
        return true;
    }
    // The use node itself can give `v` a new value: its use comes first.
    let mut work: Vec<NodeId> = Vec::new();
    for u in uses {
        match preds.get(&u) {
            None => return true,
            Some(ps) => work.extend(ps.iter().copied()),
        }
    }
    let mut seen: HashSet<NodeId> = HashSet::new();
    while let Some(n) = work.pop() {
        if rebound.contains(&n) || !seen.insert(n) {
            continue;
        }
        match preds.get(&n) {
            None => return true,
            Some(ps) => work.extend(ps.iter().copied()),
        }
    }
    false
}

/// True if place `q` is place `b` or a place below it; a wildcard place `b`
/// stands for each place below its base.
pub fn at_or_below(facts: &FnFacts, q: PlaceId, b: PlaceId) -> bool {
    let b = facts.wild_base(b).unwrap_or(b);
    let mut at = Some(q);
    while let Some(x) = at {
        if x == b {
            return true;
        }
        at = facts.place(x).parent;
    }
    false
}

/// True if a reference to place `a` can point to the part `q` of a value or
/// into it: a wildcard place `a` can be a place in the part.
fn part_overlaps(facts: &FnFacts, a: PlaceId, q: PlaceId) -> bool {
    at_or_below(facts, a, q) || (facts.wild_base(a).is_some() && at_or_below(facts, q, a))
}

/// The given places of the arguments of a call that runs a clause, each
/// with the callee root of its parameter (`ClauseRun::given`).
type GivenRoots = [(PlaceId, u32)];

/// The callee roots of the given places `given` at or above place `x`.
fn given_roots(facts: &FnFacts, given: &[(PlaceId, u32)], x: PlaceId) -> Vec<u32> {
    let mut out = Vec::new();
    let mut at = Some(x);
    while let Some(q) = at {
        out.extend(given.iter().filter(|(b, _)| *b == q).map(|(_, r)| *r));
        at = facts.place(q).parent;
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// The references that the clauses put behind a reference parameter of the
/// function or into an `rc` object (the W0204 store check).
///
/// The places of the parameters of each clause map onto the places of the
/// arguments of its performs.
pub fn map_stored(
    t: &Tables<'_>,
    facts: &mut FnFacts,
    (hx, holders): (&Handlers, &mut super::holders::Holders),
    stored: Vec<(BodyId, Stored)>,
) -> Vec<Stored> {
    let joined = joined_sigma(hx);
    let mut out = Vec::new();
    for (c, mut st) in stored {
        let s = joined.get(&c).cloned().unwrap_or_default();
        let m = Mapper {
            p: t.p,
            locals: &HashSet::new(),
            roots: t.roots,
            clause: c,
            param_runs: &HashMap::new(),
            owned: &HashMap::new(),
        };
        let mut refs = Vec::new();
        // The places of the locals of the clause. They end with the clause, so
        // a place of a caller must not get a reference into them (hole hunt
        // round 41).
        let mut own = Vec::new();
        for &r in &st.refs {
            match m.map(facts, &s, r) {
                Mapped::Param(_, ps) => refs.extend(ps),
                Mapped::Same(q) => refs.push(q),
                Mapped::Own => own.push(r),
            }
        }
        refs.sort();
        refs.dedup();
        st.refs = refs;
        let into = m.places(facts, &s, st.into);
        // The nodes where the clause runs: a store there is a weak new value
        // of the place.
        let nodes: Vec<NodeId> = hx
            .runs
            .iter()
            .filter(|r| r.clause == c)
            .map(|r| r.node)
            .collect();
        for i in into {
            // A place of a local of the site: its holder variable points into
            // the stored places, as at the `Ret` of a call (part `stores`).
            if let Some((k, path)) = t.roots.path_of(facts, i) {
                let holder = t
                    .vars
                    .parts_of(k.0, k.1)
                    .iter()
                    .filter(|(kind, _, _)| *kind == super::vars::PartKind::H)
                    .filter_map(|(_, proj, v)| super::templates::steps(proj).map(|p| (p, *v)))
                    .filter(|(p, _)| path.starts_with(p))
                    .max_by_key(|(p, _)| p.len())
                    .map(|(_, v)| v)
                    .or_else(|| t.vars.get(&VarKey::S(k.0, k.1)));
                if let Some(h) = holder {
                    let mut part = false;
                    for &n in &nodes {
                        part |= holders.add(n, h, &st.refs);
                    }
                    if !part {
                        facts.points_into.extend(st.refs.iter().map(|&r| (h, r)));
                    }
                }
                continue;
            }
            let mut x = st.clone();
            x.into = i;
            x.refs.extend(own.iter().copied());
            out.push(x);
        }
    }
    out
}

/// The clause `c` and the clauses that its code runs: at a perform or a call
/// in it, and in the clauses that run there.
fn clauses_run_by(
    ix: &Index,
    hx: &Handlers,
    key_of: &HashMap<NodeId, NodeKey>,
    c: BodyId,
) -> BTreeSet<BodyId> {
    let mut out = BTreeSet::from([c]);
    let mut todo = vec![c];
    while let Some(c) = todo.pop() {
        let bodies: BTreeSet<BodyId> = ix.subtree(c).into_iter().collect();
        for r in &hx.runs {
            let here = key_of
                .get(&r.node)
                .is_some_and(|k| bodies.contains(&k.body));
            if here && out.insert(r.clause) {
                todo.push(r.clause);
            }
        }
    }
    out
}

/// The locals of the site that the code of clause `c` names. `None`: the code
/// can write any local, because it gets a function value or a reference.
fn written_locals(t: &Tables<'_>, ix: &Index, c: BodyId) -> Option<BTreeSet<crate::analysis::Key>> {
    let mut out = BTreeSet::new();
    for b in ix.subtree(c) {
        for (i, d) in t.p.body(b)?.locals.iter().enumerate() {
            let outside = matches!(d.kind, weft_ir::LocalKind::Upvar(_));
            let param = b == c && matches!(d.kind, weft_ir::LocalKind::Param(_));
            if !outside && !param {
                continue;
            }
            if crate::props::ir_has_fns(t.tys, d.ty)
                || matches!(t.tys.try_get(d.ty), Some(weft_ir::Ty::Ref(x))
                    if crate::props::ir_has_refs(t.tys, *x))
            {
                return None;
            }
            if outside {
                let l = weft_ir::LocalId(u32::try_from(i).ok()?);
                out.insert(super::alpha::owner_local(t.p, b, l).ok()?);
            }
        }
    }
    Some(out)
}

/// Sets [`LateUses::call_changes`] and [`LateUses::landings`]. `facts` has no
/// changes of the clauses yet.
fn other_changes(t: &Tables<'_>, facts: &FnFacts, hx: &Handlers, late: &mut LateUses) {
    let at: HashSet<NodeId> = hx.runs.iter().filter(|r| !r.post).map(|r| r.node).collect();
    if at.is_empty() {
        return;
    }
    let mut mains: HashMap<(BodyId, BlockId), NodeId> = HashMap::new();
    for (k, n) in t
        .table
        .iter()
        .filter(|(k, n)| k.at == TERM && at.contains(n))
    {
        let main = NodeKey {
            phase: Phase::Main,
            dest: NORMAL,
            ..*k
        };
        mains.insert((k.body, k.block), t.table.get(main).unwrap_or(*n));
    }
    // A late run of a function value has its changes at a later node of the
    // call (`emit_apps`).
    let nodes: HashMap<NodeId, NodeId> = t
        .table
        .iter()
        .filter(|(k, _)| k.at == TERM && k.dest == NORMAL)
        .filter_map(|(k, &n)| Some((n, *mains.get(&(k.body, k.block))?)))
        .collect();
    let rows = facts.mutates_at.iter().chain(&facts.lends_mut);
    for &(n, q) in rows.chain(&facts.releases_at) {
        if let Some(&main) = nodes.get(&n) {
            late.call_changes.entry(main).or_default().insert(q);
        }
    }
    let mut key_of: HashMap<NodeId, NodeKey> = HashMap::new();
    for (k, &n) in t.table.iter() {
        key_of.entry(n).or_insert(*k);
    }
    for ((b, block, at), ends) in abort_starts(t.table, facts, &key_of) {
        let Some(&main) = mains.get(&(b, block)) else {
            continue;
        };
        for (dest, n) in ends {
            let value = NodeKey {
                body: b,
                block,
                at,
                phase: Phase::AbortValue,
                dest,
            };
            // A clause ends with no `resume` only at a destination with a
            // value. Each clause can abort to the other destinations.
            let h = dest.checked_sub(super::frames::FIRST_HANDLER);
            let h = h.filter(|_| t.table.get(value).is_some()).map(HandlerId);
            late.landings.entry(main).or_default().insert((h, n));
        }
    }
}

/// The body, the block and the place in the block of a node.
const fn at_term(k: &NodeKey) -> (BodyId, BlockId, u32) {
    (k.body, k.block, k.at)
}

/// See [`abort_starts`].
type AbortStarts = HashMap<(BodyId, BlockId, u32), BTreeSet<(u32, NodeId)>>;

/// The nodes where the site goes on after an abort of each terminator, with
/// the id of the destination: the last node of the terminator on that path,
/// or else the first node of the cleanup copy.
///
/// The node after it is in the state after the abort. The nodes of the
/// terminator before it are in the state before the terminator.
fn abort_starts(
    table: &NodeTable,
    facts: &FnFacts,
    key_of: &HashMap<NodeId, NodeKey>,
) -> AbortStarts {
    let mut out = AbortStarts::new();
    for (a, b) in &facts.cfg_edge {
        let (Some(from), Some(to)) = (key_of.get(a), key_of.get(b)) else {
            continue;
        };
        if from.at != TERM || from.dest != NORMAL || to.dest == NORMAL {
            continue;
        }
        let end = [Phase::FrameEnd, Phase::AbortValue].map(|phase| NodeKey {
            phase,
            dest: to.dest,
            ..*from
        });
        let end = end.iter().find_map(|k| table.get(*k)).unwrap_or(*b);
        out.entry(at_term(from)).or_default().insert((to.dest, end));
    }
    out
}

/// The nodes of `starts` for an abort to destination `dest` of a clause that
/// the node `k` runs. `post`: the code after its `resume`.
///
/// `Post` has no abort edge: the abort goes on in the cleanup chain of the
/// `handle`.
fn abort_nodes_of(
    t: &Tables<'_>,
    starts: &AbortStarts,
    (k, post): (&NodeKey, bool),
    dest: u32,
) -> BTreeSet<NodeId> {
    let of_term = starts.get(&at_term(k)).into_iter().flatten();
    let mut out: BTreeSet<NodeId> = of_term.filter(|x| x.0 == dest).map(|x| x.1).collect();
    if post {
        let term = t.p.body(k.body).and_then(|b| b.blocks.get(k.block.index()));
        let chain = term.and_then(|x| x.term.kind.unwind());
        out.extend(chain.and_then(|u| t.table.first(k.body, u, dest)));
    }
    out
}

/// The nodes of `part`, a part of a clause, and the nodes of the cleanup code
/// that an abort in the part runs: the locals of the clause end there (hole
/// hunt round 43).
fn with_cleanup(
    gx: &GivenIndex,
    key_of: &HashMap<NodeId, NodeKey>,
    part: &HashSet<NodeId>,
) -> HashSet<NodeId> {
    let mut out = part.clone();
    let mut work: Vec<NodeId> = part.iter().copied().collect();
    while let Some(n) = work.pop() {
        for &x in gx.succs.get(&n).into_iter().flatten() {
            if key_of.get(&x).is_some_and(|k| k.dest != NORMAL) && out.insert(x) {
                work.push(x);
            }
        }
    }
    out
}

/// See [`abort_ends`].
type AbortEnds = BTreeMap<u32, Vec<NodeId>>;

/// The nodes where an abort leaves the clause body `c` (`b`), for each
/// destination.
fn abort_ends(table: &NodeTable, c: BodyId, b: &weft_ir::Body) -> AbortEnds {
    let mut out = AbortEnds::new();
    for (k, &n) in table.nodes_at(c, b.unwind_exit, TERM) {
        if k.dest != NORMAL {
            out.entry(k.dest).or_default().push(n);
        }
    }
    out
}

/// True if handler `h` is a handler of `Fail`.
fn fails(p: &Program, tys: &TyTable, h: HandlerId) -> bool {
    p.handlers
        .get(h.index())
        .and_then(|d| tys.effects().get(d.effect.index()))
        .is_some_and(|e| e.identity == super::frames::FAIL)
}

/// The last nodes of the scope bodies that a failure of a task stops
/// ([`Handlers::stop_uses`], hole hunt round 46).
///
/// The key is a run node of a clause of `Fail` that can run for that failure.
/// The locals of the scope body ended before these nodes.
pub fn stop_uses(
    p: &Program,
    tys: &TyTable,
    sums: &crate::analysis::Summaries,
    table: &NodeTable,
    runs: &[ClauseRun],
) -> BTreeMap<(NodeId, HandlerId), BTreeSet<NodeId>> {
    let mut out: BTreeMap<(NodeId, HandlerId), BTreeSet<NodeId>> = BTreeMap::new();
    let sites: BTreeSet<(NodeId, HandlerId)> = (runs.iter().filter(|r| !r.post))
        .map(|r| (r.node, r.handler))
        .collect();
    if sites.is_empty() {
        return out;
    }
    // The last nodes of each scope body, by the destination of the abort.
    let mut last: HashMap<BodyId, BTreeMap<u32, Vec<NodeId>>> = HashMap::new();
    for (k, &n) in table.iter() {
        if k.at != TERM || k.dest != NORMAL {
            continue;
        }
        let block = p.body(k.body).and_then(|b| b.blocks.get(k.block.index()));
        let Some(block) = block else { continue };
        let here = sites.range((n, HandlerId(0))..=(n, HandlerId(u32::MAX)));
        let here: Vec<HandlerId> = here.map(|x| x.1).collect();
        if here.is_empty() {
            continue;
        }
        for (sb, h) in super::frames::stopped_by(p, tys, sums, k.body, &block.term.kind) {
            if !here.contains(&h) {
                continue;
            }
            let ends = last.entry(sb).or_insert_with(|| {
                let ends = p.body(sb).map(|b| abort_ends(table, sb, b));
                ends.unwrap_or_default()
            });
            let dest = super::frames::FIRST_HANDLER.saturating_add(h.0);
            let ends = ends.get(&dest).into_iter().flatten();
            out.entry((n, h)).or_default().extend(ends.copied());
        }
        // The frames of a callee end before the cleanup code of the caller.
        let unwind = block.term.kind.unwind();
        if let Some(u) = unwind.filter(|_| super::frames::fails_inside(p, sums, &block.term.kind)) {
            for h in here {
                let dest = super::frames::FIRST_HANDLER.saturating_add(h.0);
                if fails(p, tys, h) {
                    let first = table.first(k.body, u, dest);
                    out.entry((n, h)).or_default().extend(first);
                }
            }
        }
    }
    out
}

/// The changes that can come after a run of clause `c` of handler `h` at the
/// call with the nodes `main` and `ret` ([`clause_stale`]): the place of the
/// change, the handler that makes it (`None`: other code of the call), and a
/// node after the call where it comes again. `end` is the last node of the
/// call on its normal path.
fn later_changes(
    p: &Program,
    late: &LateUses,
    hx: &Handlers,
    (main, ret): (NodeId, Option<NodeId>),
    (h, c): (HandlerId, BodyId),
    end: Option<NodeId>,
) -> Vec<(PlaceId, Option<HandlerId>, NodeId)> {
    let mut out = Vec::new();
    let clauses_of = |g: &HandlerId| {
        let d = p.handlers.get(g.index());
        d.into_iter().flat_map(|d| d.clauses.iter().map(|x| x.1))
    };
    let landed = late.landings.get(&main).into_iter().flatten();
    for &q in late.call_changes.get(&main).into_iter().flatten() {
        let to = end.iter().copied().chain(landed.clone().map(|x| x.1));
        out.extend(to.map(|x| (q, None, x)));
    }
    let resumes = |x: BodyId| hx.resumes.iter().any(|r| r.2 == x);
    let others = late.run_rows.get(&main).into_iter().flatten();
    let others = others
        .filter(|(g, _)| hx.after_runs.contains_key(&(main, h, **g)))
        .map(|(g, rows)| (*g, clauses_of(g).any(resumes), rows));
    // The next run of the same handler, at `Ret`, can be of another clause.
    // The next run of `c` is in `SlotHolds::stale_again`.
    let next = ret.and_then(|r| late.clause_rows.get(&r));
    let next = next.into_iter().flatten();
    let next = next
        .filter(|((g, x), _)| *g == h && *x != c)
        .map(|((g, x), rows)| (*g, resumes(*x), rows));
    for (g, goes_on, rows) in others.chain(next) {
        // A clause with no `resume` runs only on the path to its handler.
        let to = end.iter().copied().filter(|_| goes_on).chain(
            landed
                .clone()
                .filter(|x| goes_on || x.0.is_none_or(|l| l == g))
                .map(|x| x.1),
        );
        let to: Vec<NodeId> = to.collect();
        for &q in rows {
            out.extend(to.iter().map(|&x| (q, Some(g), x)));
        }
    }
    out
}

/// The references that the clauses leave and that a clause makes invalid
/// (hole hunt round 19).
///
/// The clause leaves them behind a reference, in an `rc` object or in a
/// capture. A change of the clause after the store, or the next run of the
/// clause, makes them invalid.
///
/// The site has the store after the node that runs the clause and that has
/// its changes ([`project`]): such a change is also at the last node of the
/// terminator, as for a call (`templates::stale_at_end`).
pub fn clause_stale(
    t: &Tables<'_>,
    facts: &mut FnFacts,
    hx: &Handlers,
    holds: &super::holders::SlotHolds,
    late: &LateUses,
) -> BTreeSet<LostRead> {
    let mut lost: BTreeSet<LostRead> = BTreeSet::new();
    if hx.runs.is_empty() || !holds.any() {
        return lost;
    }
    let ix = Index::new(t.p, t.table);
    let clauses: BTreeSet<BodyId> = hx.runs.iter().map(|r| r.clause).collect();
    let inside: HashSet<BodyId> = clauses.iter().flat_map(|&c| ix.subtree(c)).collect();
    let nodes: HashSet<NodeId> = t
        .table
        .iter()
        .filter(|(k, _)| inside.contains(&k.body))
        .map(|x| *x.1)
        .collect();
    let gx = GivenIndex::new(t, facts);
    // A change that comes again in the code of a clause is a change of that
    // clause for its own site (hole hunt round 21), and so is the end of a
    // local (hole hunt round 53): one round for each level of nesting.
    let mut gone: BTreeSet<(NodeId, PlaceId)> = BTreeSet::new();
    for _ in 0..=clauses.len() {
        let first = facts.mutates_at.len();
        let (more, frees) = clause_stale_round(t, (&ix, &gx), facts, (hx, holds, late), &gone);
        lost.extend(more);
        let new = facts.mutates_at.get(first..).unwrap_or_default();
        let ends = frees.difference(&gone).any(|x| nodes.contains(&x.0));
        gone.extend(frees);
        if !ends && !new.iter().any(|x| nodes.contains(&x.0)) {
            break;
        }
    }
    lost
}

/// One round of [`clause_stale`].
///
/// `gone` has the locals of the inner clauses that ended in the rounds before,
/// each with the node of the site of its clause. The second result has those
/// of this round.
fn clause_stale_round(
    t: &Tables<'_>,
    (ix, gx): (&Index, &GivenIndex),
    facts: &mut FnFacts,
    (hx, holds, late): (&Handlers, &super::holders::SlotHolds, &LateUses),
    gone: &BTreeSet<(NodeId, PlaceId)>,
) -> (BTreeSet<LostRead>, BTreeSet<(NodeId, PlaceId)>) {
    let mut lost: BTreeSet<LostRead> = BTreeSet::new();
    let joined = joined_sigma(hx);
    let mut key_of: HashMap<NodeId, NodeKey> = HashMap::new();
    for (k, &n) in t.table.iter() {
        key_of.entry(n).or_insert(*k);
    }
    // A move of a local ends its places.
    let mut roots_of: HashMap<VarId, Vec<PlaceId>> = HashMap::new();
    for (k, r) in t.roots.local_roots() {
        if let Some(v) = t.vars.get(&VarKey::S(k.0, k.1)) {
            roots_of.entry(v).or_default().push(r);
        }
    }
    let moves = facts.moved_at.iter().flat_map(|(v, n)| {
        let all = roots_of.get(v).into_iter().flatten();
        all.map(move |&q| (*n, q))
    });
    let changes: Vec<(NodeId, PlaceId)> = facts
        .mutates_at
        .iter()
        .chain(&facts.lends_mut)
        .chain(&facts.releases_at)
        .copied()
        .chain(moves)
        .collect();
    let mut frees: BTreeSet<(NodeId, PlaceId)> = BTreeSet::new();
    let readers = slot_readers(t.table, hx, late);
    let aborts = abort_starts(t.table, facts, &key_of);
    let mut new: BTreeSet<(NodeId, PlaceId)> = BTreeSet::new();
    let mut after: BTreeSet<(NodeId, PlaceId)> = BTreeSet::new();
    let clauses: BTreeSet<(HandlerId, BodyId)> =
        hx.runs.iter().map(|r| (r.handler, r.clause)).collect();
    for (h, c) in clauses {
        let Some(b) = t.p.body(c) else { continue };
        let (pre, post) = clause_nodes(t.p, ix, c);
        // An abort in a part can land at a handler in the clause, and the part
        // goes on there: the changes in its cleanup code count too (hole hunt
        // round 53).
        let all_pre = with_cleanup(gx, &key_of, &pre);
        let all_post = with_cleanup(gx, &key_of, &post);
        let returns = super::return_nodes(t.table, c, b);
        let in_part = |part: &HashSet<NodeId>| -> Vec<(NodeId, PlaceId)> {
            let rows = changes.iter().filter(|x| part.contains(&x.0));
            rows.copied().collect()
        };
        // A clause that cannot write a local of the site leaves no reference
        // there: the analysis can have the store of another clause of the same
        // call in the state of this one ([`later_changes`] has the changes
        // that come after that store). A clause with no `resume` runs after
        // each other clause of the call: the reference is there before it.
        let resumed = hx.resumes.iter().any(|x| x.2 == c);
        let all = resumed.then(|| clauses_run_by(ix, hx, &key_of, c));
        let writes: Option<BTreeSet<_>> = all.and_then(|all| {
            let each = all.into_iter().map(|x| written_locals(t, ix, x));
            let sets: Option<Vec<_>> = each.collect();
            sets.map(|x| x.into_iter().flatten().collect())
        });
        let skip = |k: crate::analysis::Key| {
            ix.subtree(c).contains(&k.0)
                || writes.as_ref().is_some_and(|w| {
                    // The key can be an upvar local of a handled body.
                    let owner = super::alpha::owner_local(t.p, k.0, k.1);
                    owner.is_ok_and(|o| !w.contains(&o))
                })
        };
        // The nodes where the code of the site goes on: each `resume` (the
        // first part), and each `Return` (the second part, or a clause with
        // no `resume`).
        let resumes = resume_nodes(gx, hx, c, (&pre, &post));
        let ends = |part: &HashSet<NodeId>| -> Vec<NodeId> {
            let all = returns.iter().filter(|n| part.contains(n));
            all.copied().collect()
        };
        let entries = |facts: &FnFacts, part: &HashSet<NodeId>| -> Vec<NodeId> {
            let later: HashSet<NodeId> = facts
                .cfg_edge
                .iter()
                .filter(|(a, _)| part.contains(a))
                .map(|x| x.1)
                .collect();
            part.difference(&later).copied().collect()
        };
        let m = Mapper {
            p: t.p,
            locals: &HashSet::new(),
            roots: t.roots,
            clause: c,
            param_runs: &HashMap::new(),
            owned: &HashMap::new(),
        };
        let s = joined.get(&c).cloned().unwrap_or_default();
        // The references that are invalid at a node of `ends` of the part.
        let stale = |facts: &mut FnFacts, part: &HashSet<NodeId>, ends: &[NodeId], again| {
            let own = in_part(part);
            let mut refs = holds.stale(facts, ends, &own, &skip);
            if again {
                refs.extend(holds.stale_again(facts, &entries(facts, part), ends, &own));
            }
            let mut out: BTreeSet<PlaceId> = BTreeSet::new();
            for r in refs {
                // The site can hold a reference to a local of the clause
                // (hole hunt round 42).
                match m.map(facts, &s, r) {
                    Mapped::Param(_, ps) => out.extend(ps),
                    Mapped::Same(q) => {
                        out.insert(q);
                    }
                    Mapped::Own => {
                        out.insert(r);
                    }
                }
            }
            out
        };
        // The locals of the clause that end in the part while a variable of
        // the site points into them (hole hunt round 42).
        let ended = |facts: &FnFacts, part: &HashSet<NodeId>, ends: &[NodeId]| {
            let mut rows = local_ends(t, facts, hx, (ix, gx), part);
            rows.extend(moved_cells(facts, gx, ends, part));
            rows.extend(gone.iter().filter(|x| part.contains(&x.0)));
            rows.sort_unstable();
            rows.dedup();
            holds.ended(facts, ends, &rows, &skip)
        };
        let runs = || {
            hx.runs
                .iter()
                .filter(move |r| r.handler == h && r.clause == c)
        };
        let site = |r: &ClauseRun| key_of.get(&r.node).map(|k| (k.body, k.block, k.at));
        let first: Vec<&ClauseRun> = runs().filter(|r| !r.post).collect();
        let node = |k: &NodeKey, phase| t.table.get(NodeKey { phase, ..*k });
        let same_site =
            |a: &NodeKey, b: &NodeKey| (a.body, a.block, a.at) == (b.body, b.block, b.at);
        // The changes at the nodes `from`, and those of `part` that change a
        // local of the clause: they are only in the clause.
        let mine = ix.subtree(c);
        let of_clause = |facts: &FnFacts, m: PlaceId| {
            frame_body(t.roots, facts.place(m).root).is_some_and(|b| mine.contains(&b))
        };
        let mut add = |facts: &FnFacts,
                       (from, part): (&[NodeId], &HashSet<NodeId>),
                       end: NodeId,
                       refs: &BTreeSet<PlaceId>| {
            for &(n, m) in &changes {
                let hit = |&r: &PlaceId| crate::analysis::apply::may_invalidate(facts, m, r);
                let here = from.contains(&n) || (part.contains(&n) && of_clause(facts, m));
                if n != end && here && refs.iter().any(hit) {
                    new.insert((end, m));
                }
            }
        };
        for again in [false, true] {
            // The runs at one terminator: with a second node there, the
            // clause can run more than one time.
            let here = |r: &&&ClauseRun| {
                let n = first.iter().filter(|x| site(x) == site(r)).count();
                (n > 1) == again
            };
            let at: Vec<&ClauseRun> = first.iter().filter(here).copied().collect();
            if at.is_empty() {
                continue;
            }
            let refs = stale(facts, &all_pre, &resumes, again);
            let gone = ended(facts, &all_pre, &resumes);
            if refs.is_empty() && gone.is_empty() {
                continue;
            }
            for r in at {
                let Some(k) = key_of.get(&r.node) else {
                    continue;
                };
                let end = [Phase::FrameEnd, Phase::Ret]
                    .into_iter()
                    .find_map(|x| node(k, x))
                    .unwrap_or(r.node);
                // The rest of the call can stop after the `resume`: the site goes
                // on at the destination of that abort (hole hunt round 57). A
                // perform has no code of its own after the clause.
                let term = t.p.body(k.body).and_then(|b| b.blocks.get(k.block.index()));
                let stops = term.is_some_and(|x| !matches!(x.term.kind, TermKind::Perform { .. }));
                let to = aborts.get(&at_term(k)).filter(|_| stops);
                let to = to.into_iter().flatten().map(|x| x.1);
                for end in to.chain([end]) {
                    add(facts, (&[r.node], &all_pre), end, &refs);
                    frees.extend(gone.iter().map(|&q| (end, q)));
                }
            }
        }
        // Other code of the same call can run after the clause: the callee, a
        // function value, a clause of another handler. The facts have its
        // changes at the node of the store, so they come again after it.
        let left = holds.held(&resumes, &skip);
        let own_stale = holds.stale_slots(facts, &resumes, &in_part(&all_pre), &skip);
        let m_places = |facts: &mut FnFacts, q: PlaceId| m.places(facts, &s, q);
        for r in first.iter().filter(|_| !left.is_empty()) {
            let Some(k) = key_of.get(&r.node) else {
                continue;
            };
            let Some(main) = node(k, Phase::Main) else {
                continue;
            };
            let end = [Phase::FrameEnd, Phase::Ret]
                .into_iter()
                .find_map(|x| node(k, x));
            let mut refs: BTreeSet<PlaceId> = BTreeSet::new();
            for &(i, q) in &left {
                let all = m.places(facts, &s, q);
                refs.extend(all.into_iter().filter(|&q| !holds.holds(r.node, i, q)));
            }
            let at = (main, node(k, Phase::Ret));
            let later = later_changes(t.p, late, hx, at, (h, c), end);
            for &(m, _, to) in &later {
                let hit = |&r: &PlaceId| crate::analysis::apply::may_invalidate(facts, m, r);
                if main != to && refs.iter().any(hit) {
                    after.insert((to, m));
                }
            }
            // Another run of the call can read the reference after the
            // change (hole hunt round 20).
            let mut ended: Vec<(usize, PlaceId, PlaceId, Option<HandlerId>)> = Vec::new();
            let mut end_at = |slots: &BTreeSet<(usize, PlaceId)>, m, g| {
                for &(i, q) in slots {
                    let all = m_places(facts, q);
                    let hit = |q: &PlaceId| crate::analysis::apply::may_invalidate(facts, m, *q);
                    ended.extend(all.into_iter().filter(hit).map(|q| (i, q, m, g)));
                }
            };
            for &(_, m) in changes.iter().filter(|x| x.0 == r.node) {
                end_at(&own_stale, m, None);
            }
            for &(m, g, _) in &later {
                end_at(&left, m, g);
            }
            for (i, q, m, g) in ended {
                let Some(var) = holds.var(i) else { continue };
                let reads = |x: &(NodeId, Option<HandlerId>)| {
                    let (n, Some(by)) = *x else { return true };
                    let follows = |a: HandlerId| {
                        if a == by {
                            Some(n) == at.1
                        } else {
                            hx.after_runs.contains_key(&(main, a, by))
                        }
                    };
                    follows(h) && g.is_none_or(follows)
                };
                let here = |n: &NodeId| key_of.get(n).is_some_and(|x| same_site(x, k));
                let mut all = readers.get(&var).into_iter().flatten();
                if all.any(|x| here(&x.0) && reads(x)) {
                    after.insert((main, m));
                    lost.insert(LostRead {
                        var,
                        to: q,
                        at: main,
                    });
                }
            }
        }
        // A clause that aborts past its handler: the code of the site goes on
        // at the destination of the abort (hole hunt round 21).
        for (d, ends) in abort_ends(t.table, c, b) {
            for (part, late) in [(&all_pre, false), (&all_post, true)] {
                let refs = stale(facts, part, &ends, first.len() > 1);
                let gone = ended(facts, part, &ends);
                if refs.is_empty() && gone.is_empty() {
                    continue;
                }
                for r in runs().filter(|r| r.post == late) {
                    let Some(k) = key_of.get(&r.node) else {
                        continue;
                    };
                    for end in abort_nodes_of(t, &aborts, (k, late), d) {
                        add(facts, (&[r.node], part), end, &refs);
                        frees.extend(gone.iter().map(|&q| (end, q)));
                    }
                }
            }
        }
        // The code after the `resume` runs at `Post`.
        for r in runs().filter(|r| r.post) {
            let refs = stale(facts, &all_post, &ends(&post), first.len() > 1);
            let end = key_of
                .get(&r.node)
                .and_then(|k| node(k, Phase::PostValue))
                .unwrap_or(r.node);
            add(facts, (&[r.node], &all_post), end, &refs);
        }
        // A clause with no `resume` ends the `handle` at its `Landing` node.
        let out = ends(&pre);
        if out.is_empty() {
            continue;
        }
        let refs = stale(facts, &all_pre, &out, first.len() > 1);
        if refs.is_empty() {
            continue;
        }
        let from: Vec<NodeId> = first.iter().map(|r| r.node).collect();
        for (k, &end) in t.table.iter().filter(|(k, _)| k.phase == Phase::Landing) {
            let term = t.p.body(k.body).and_then(|b| b.blocks.get(k.block.index()));
            let mine = term.is_some_and(
                |x| matches!(x.term.kind, TermKind::Handle { handler, .. } if handler == h),
            );
            if mine {
                add(facts, (&from, &all_pre), end, &refs);
            }
        }
    }
    let muts: HashSet<(NodeId, PlaceId)> = facts.mutates_at.iter().copied().collect();
    facts
        .mutates_at
        .extend(new.union(&after).filter(|x| !muts.contains(x)));
    let released: HashSet<(NodeId, PlaceId)> = facts.releases_at.iter().copied().collect();
    let more = frees.iter().filter(|x| !released.contains(x));
    facts.releases_at.extend(more);
    (lost, frees)
}

/// A read of a reference by a run of a call, after another run of the same
/// call ends the reference ([`clause_stale`]).
///
/// The facts have the runs at one node, and the new value of the variable
/// comes after the call.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct LostRead {
    /// The variable of the slot that holds the reference, before its versions.
    var: VarId,
    /// The place that the reference points into.
    to: PlaceId,
    /// The `Main` node of the call.
    at: NodeId,
}

/// The nodes that read each variable: the runs of clauses, with the handler,
/// and the other code at the node.
fn slot_readers(
    table: &NodeTable,
    hx: &Handlers,
    late: &LateUses,
) -> HashMap<VarId, BTreeSet<(NodeId, Option<HandlerId>)>> {
    // The code of a function value can be at each node of the call.
    let runs: BTreeSet<NodeId> = hx.runs.iter().map(|r| r.node).collect();
    let nodes = call_nodes(table, &runs);
    let mut out: HashMap<VarId, BTreeSet<(NodeId, Option<HandlerId>)>> = HashMap::new();
    let clauses = late.uses.iter().zip(&late.handlers);
    for ((v, n, _), h) in clauses {
        out.entry(*v).or_default().insert((*n, Some(*h)));
    }
    for &(v, n) in late.site_uses.iter().filter(|x| nodes.contains_key(&x.1)) {
        out.entry(v).or_default().insert((n, None));
    }
    out
}

/// The uses of the reads `lost`, after [`super::holders::Holders::finish`]
/// makes the versions `versions` of the variables: the use is at the nodes
/// after the change (W0301), as in `use_after_runs`.
pub fn use_lost_reads<'a>(
    facts: &mut FnFacts,
    lost: &BTreeSet<LostRead>,
    versions: impl Iterator<Item = &'a Vec<VarId>>,
) {
    if lost.is_empty() {
        return;
    }
    let of: HashMap<VarId, &Vec<VarId>> =
        versions.filter_map(|vs| Some((*vs.first()?, vs))).collect();
    let mut out: BTreeSet<VarAt> = BTreeSet::new();
    for x in lost {
        let own = vec![x.var];
        let all = of.get(&x.var).copied().unwrap_or(&own);
        let holds = |v: &&VarId| facts.points_into.contains(&(**v, x.to));
        for &v in all.iter().filter(holds) {
            let next = facts.cfg_edge.iter().filter(|e| e.0 == x.at);
            out.extend(next.map(|e| (v, e.1)));
        }
    }
    facts.uses.extend(out);
}

/// The `resume` nodes of the clauses of handler `h` (capability `cap`,
/// nodes of the handled body `nodes`) whose run a later run of a waiting
/// clause copies.
///
/// A run of clause `X` waits in its `resume` while the handled body runs.
/// If the handled body then runs clause `Y` of `h` again (a run node of `Y`
/// that a run node of `X` reaches), and `Y` waits at a `multi` operation of
/// a handler outside `Y`, a later resume of that operation copies the
/// frames of the handled computation, also the frame of the run of `X`. So
/// each `resume` of `X` can resume more than once (`multi_at`, W0503).
///
/// A node of `Y` waits so if it is a `multi` node of the facts (a `multi`
/// operation of a handler of a caller), or if it performs through a
/// capability whose clause can resume more than once (`clause_multi`) and
/// whose handled body (`handled`) is not inside `Y`. Only the clauses that
/// a run node runs count ([`ClauseRun`]). A perform of `cap` with no clause
/// run (a call into a function that performs) counts as a run of each
/// clause of `h`.
fn copied_resumes(
    t: (&Program, &Index),
    cx: &CopyCx,
    (h, cap): (HandlerId, CapId),
    nodes: &HashSet<NodeId>,
) -> Vec<NodeId> {
    let (p, ix) = t;
    let Some(d) = p.handlers.get(h.index()) else {
        return Vec::new();
    };
    let all: Vec<BodyId> = d.clauses.iter().map(|&(_, c)| c).collect();
    // The nodes of each clause body (with the bodies that splice into it).
    let clause_nodes = |cb: BodyId| -> HashSet<NodeId> {
        let bodies: Vec<BodyId> = ix
            .subtree(cb)
            .into_iter()
            .filter(|&b| splice_root(p, b) == cb)
            .collect();
        let out: HashSet<NodeId> = ix.nodes(&bodies).map(|&(_, n)| n).collect();
        out
    };
    let waits = |cb: BodyId| {
        clause_nodes(cb).iter().any(|q| {
            cx.multi_at.contains(q)
                || cx.caps_at.get(q).into_iter().flatten().any(|c| {
                    cx.clause_multi.contains(c)
                        && cx.handled.get(c).is_none_or(|&hb2| !inside(p, hb2, cb))
                })
        })
    };
    let waiting: BTreeSet<BodyId> = all.iter().copied().filter(|&c| waits(c)).collect();
    if waiting.is_empty() {
        return Vec::new();
    }
    // The clauses of `h` that each run node in the handled body runs.
    let mut runs: HashMap<NodeId, BTreeSet<BodyId>> = HashMap::new();
    for r in cx
        .runs_of
        .get(&h)
        .into_iter()
        .flatten()
        .filter(|&&(n, _)| nodes.contains(&n))
    {
        runs.entry(r.0).or_default().insert(r.1);
    }
    for &n in cx.performs_of.get(&cap).into_iter().flatten() {
        if nodes.contains(&n) && !runs.contains_key(&n) {
            runs.insert(n, all.iter().copied().collect());
        }
    }
    // The nodes of the handled body that reach a run node of a waiting
    // clause (the run node too): one search back from these run nodes.
    let mut reach: HashSet<NodeId> = HashSet::new();
    let mut work: Vec<NodeId> = runs
        .iter()
        .filter(|(_, ys)| ys.iter().any(|y| waiting.contains(y)))
        .map(|(&n, _)| n)
        .collect();
    while let Some(n) = work.pop() {
        if !reach.insert(n) {
            continue;
        }
        work.extend(
            cx.pred
                .get(&n)
                .into_iter()
                .flatten()
                .copied()
                .filter(|m| nodes.contains(m) && !reach.contains(m)),
        );
    }
    // The clauses whose run a later run of a waiting clause copies.
    let mut copied: BTreeSet<BodyId> = BTreeSet::new();
    for (r, xs) in &runs {
        let later = cx
            .succ
            .get(r)
            .into_iter()
            .flatten()
            .any(|m| nodes.contains(m) && reach.contains(m));
        if later {
            copied.extend(xs.iter().copied());
        }
    }
    let mut out = Vec::new();
    for cb in copied {
        let ns = clause_nodes(cb);
        out.extend(
            cx.resumes_of
                .get(&cap)
                .into_iter()
                .flatten()
                .copied()
                .filter(|n| ns.contains(n)),
        );
    }
    out
}

/// The tables of the facts of one function that [`copied_resumes`] reads,
/// made one time for all the handlers of the function.
struct CopyCx {
    /// The `multi_at` nodes.
    multi_at: HashSet<NodeId>,
    /// The `clause_multi` capabilities.
    clause_multi: HashSet<CapId>,
    /// The handled body of the handler of each capability.
    handled: HashMap<CapId, BodyId>,
    /// The capabilities of the `performs_at` rows of each node.
    caps_at: HashMap<NodeId, Vec<CapId>>,
    /// The `performs_at` nodes of each capability.
    performs_of: HashMap<CapId, Vec<NodeId>>,
    /// The `resumes_at` nodes of each capability.
    resumes_of: HashMap<CapId, Vec<NodeId>>,
    /// The run node and the clause of each [`ClauseRun`] of each handler
    /// that is not at `Post`.
    runs_of: HashMap<HandlerId, Vec<(NodeId, BodyId)>>,
    /// The successors of each node (`cfg_edge`).
    succ: HashMap<NodeId, Vec<NodeId>>,
    /// The predecessors of each node (`cfg_edge`).
    pred: HashMap<NodeId, Vec<NodeId>>,
}

impl CopyCx {
    fn new(p: &Program, facts: &FnFacts, hx: &Handlers) -> Self {
        let mut cx = Self {
            multi_at: facts.multi_at.iter().copied().collect(),
            clause_multi: facts.clause_multi.iter().copied().collect(),
            handled: hx
                .ids
                .iter()
                .filter_map(|(&h, &(_, cap))| p.handlers.get(h.index()).map(|d| (cap, d.handled)))
                .collect(),
            caps_at: HashMap::new(),
            performs_of: HashMap::new(),
            resumes_of: HashMap::new(),
            runs_of: HashMap::new(),
            succ: HashMap::new(),
            pred: HashMap::new(),
        };
        for &(n, c) in &facts.performs_at {
            cx.caps_at.entry(n).or_default().push(c);
            cx.performs_of.entry(c).or_default().push(n);
        }
        for &(n, c) in &facts.resumes_at {
            cx.resumes_of.entry(c).or_default().push(n);
        }
        for r in hx.runs.iter().filter(|r| !r.post) {
            cx.runs_of
                .entry(r.handler)
                .or_default()
                .push((r.node, r.clause));
        }
        for &(a, b) in &facts.cfg_edge {
            cx.succ.entry(a).or_default().push(b);
            cx.pred.entry(b).or_default().push(a);
        }
        cx
    }
}

/// The locals that start at each node (`Live`).
fn starts(t: &Tables<'_>) -> HashMap<NodeId, Vec<crate::analysis::Key>> {
    let mut out: HashMap<NodeId, Vec<crate::analysis::Key>> = HashMap::new();
    for (k, &n) in t.table.iter() {
        let block = t.p.body(k.body).and_then(|b| b.blocks.get(k.block.index()));
        let stmt = block.and_then(|b| b.stmts.get(usize::try_from(k.at).ok()?));
        if let Some(weft_ir::StmtKind::Live(l)) = stmt.map(|s| &s.kind) {
            out.entry(n).or_default().push((k.body, *l));
        }
    }
    out
}

/// The locals of clause `c` that start only after a `resume` of the clause.
/// They are not there while the clause waits. `starts` is [`starts`]: one map
/// for all clauses, because a look at each node for each clause is quadratic.
fn locals_after_resume(
    t: &Tables<'_>,
    ix: &Index,
    starts: &HashMap<NodeId, Vec<crate::analysis::Key>>,
    c: BodyId,
) -> HashSet<crate::analysis::Key> {
    let (pre, post) = clause_nodes(t.p, ix, c);
    let of = |part: &HashSet<NodeId>| -> HashSet<crate::analysis::Key> {
        let keys = part.iter().filter_map(|n| starts.get(n));
        keys.flatten().copied().collect()
    };
    let before = of(&pre);
    let mut out = of(&post);
    out.retain(|k| !before.contains(k));
    out
}

/// What an abort of a clause leaves where the site goes on after it (hole
/// hunt round 54).
///
/// An abort past the handler of the clause does not come to the `Post` or the
/// `Landing` node of that handler. The code after its `handle` can give a
/// variable a new value, so these are not sufficient there:
///
/// - the end of the frame of the clause;
/// - the changes of the code after a `resume`, which the site has at `Post`.
fn abort_changes(
    t: &Tables<'_>,
    facts: &mut FnFacts,
    hx: &Handlers,
    ix: &Index,
    of_clause: &dyn Fn(BodyId) -> Vec<PlaceId>,
) {
    let mut key_of: HashMap<NodeId, NodeKey> = HashMap::new();
    let mut parts: BTreeMap<BodyId, (AbortEnds, Vec<PlaceId>)> = BTreeMap::new();
    for r in &hx.runs {
        parts.entry(r.clause).or_insert_with(|| {
            let ends = t.p.body(r.clause);
            let ends = ends.map(|b| abort_ends(t.table, r.clause, b));
            (ends.unwrap_or_default(), of_clause(r.clause))
        });
    }
    for (k, &n) in t.table.iter() {
        key_of.entry(n).or_insert(*k);
    }
    let aborts = abort_starts(t.table, facts, &key_of);
    let mut preds: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        preds.entry(b).or_default().push(a);
    }
    let mut changed: HashMap<NodeId, BTreeSet<PlaceId>> = HashMap::new();
    for &(n, q) in facts.mutates_at.iter().chain(&facts.lends_mut) {
        changed.entry(n).or_default().insert(q);
    }
    let changes_in = |nodes: &mut dyn Iterator<Item = &NodeId>| -> BTreeSet<PlaceId> {
        let rows = nodes.filter_map(|n| changed.get(n));
        rows.flatten().copied().collect()
    };
    let mut freed: BTreeSet<(NodeId, PlaceId)> = BTreeSet::new();
    let mut late: BTreeSet<(NodeId, PlaceId)> = BTreeSet::new();
    for r in &hx.runs {
        let (Some((ends, rs)), Some(k)) = (parts.get(&r.clause), key_of.get(&r.node)) else {
            continue;
        };
        for (&d, ends) in ends {
            let to = abort_nodes_of(t, &aborts, (k, r.post), d);
            freed.extend(to.iter().flat_map(|&n| rs.iter().map(move |&q| (n, q))));
            let at_post = changed.get(&r.node).filter(|_| r.post && !to.is_empty());
            let Some(at_post) = at_post else {
                continue;
            };
            // A change that is only after each abort does not come before it.
            let (_, post) = clause_nodes(t.p, ix, r.clause);
            let mut before: HashSet<NodeId> = HashSet::new();
            let mut work = ends.clone();
            while let Some(n) = work.pop() {
                if before.insert(n) {
                    work.extend(preds.get(&n).into_iter().flatten());
                }
            }
            let none = changes_in(&mut post.difference(&before));
            let some = changes_in(&mut post.intersection(&before));
            let here = at_post
                .iter()
                .filter(|q| some.contains(q) || !none.contains(q));
            let here: Vec<PlaceId> = here.copied().collect();
            late.extend(to.iter().flat_map(|&n| here.iter().map(move |&q| (n, q))));
        }
    }
    // A clause that waits at its `resume`: an abort of the handled body past the
    // handler ends its frame too (hole hunt round 57). Such an abort leaves the
    // handled body at its unwind exit.
    let waits: BTreeSet<BodyId> = hx.resumes.iter().map(|x| x.2).collect();
    let starts = starts(t);
    for (h, decl) in t.p.handlers.iter().enumerate() {
        let own = u32::try_from(h).map_or(NORMAL, |h| super::frames::FIRST_HANDLER + h);
        let clauses = decl.clauses.iter().map(|x| x.1);
        let clauses = clauses.filter(|c| waits.contains(c));
        let mut rs: Vec<PlaceId> = Vec::new();
        for c in clauses {
            let later = locals_after_resume(t, ix, &starts, c);
            let role = |q: &PlaceId| t.roots.role(facts.place(*q).root);
            rs.extend(of_clause(c).into_iter().filter(|q| match role(q) {
                Some(Role::Local(k)) => !later.contains(&k),
                _ => true,
            }));
        }
        let Some(b) = t.p.body(decl.handled).filter(|_| !rs.is_empty()) else {
            continue;
        };
        for (d, ends) in abort_ends(t.table, decl.handled, b) {
            if d != own {
                freed.extend(ends.iter().flat_map(|&n| rs.iter().map(move |&q| (n, q))));
            }
        }
    }
    facts.releases_at.extend(freed);
    facts.mutates_at.extend(late);
}

/// The nodes of the rest of the handled body at each `Resume` node.
pub type Rests = Vec<(NodeId, HashSet<NodeId>)>;

/// The rest of the handled body at each `Resume` of a clause (see the
/// module text).
///
/// The rest is the nodes of the handled body that a perform of the clause
/// reaches, and the `Exit` and `Post` nodes of the `handle`. The `Resume`
/// lends each place that they change and frees each place that they free.
/// A change or a free of a place that a parameter of the clause points into
/// (σ of a perform) is a change or a free of the place of the parameter.
///
/// Returns the nodes of the rest at each `Resume`.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a clause whose run nodes the region
/// does not find in the handled body.
pub fn continuations(
    t: &Tables<'_>,
    facts: &mut FnFacts,
    hx: &Handlers,
    late: &LateUses,
) -> Result<Rests, AlphaError> {
    let p = t.p;
    let joined = &joined_sigma(hx);
    // The frames of the clauses end at `Post`: a reference into a local of a
    // clause that a variable outside the clause holds is invalid there.
    let ends: Vec<(HandlerId, NodeId)> = hx
        .ends
        .iter()
        .map(|&(h, _, post)| (h, post))
        .chain(hx.landings.iter().copied())
        .collect();
    let ix = Index::new(p, t.table);
    let mut roots_of: HashMap<BodyId, Vec<PlaceId>> = HashMap::new();
    for (k, r) in t.roots.local_roots().chain(t.roots.cell_roots()) {
        roots_of.entry(k.0).or_default().push(r);
    }
    // The frames of the callees that a body runs: a clause can give a clause
    // of an outer handler a place of such a frame (`fn op() { h() }`).
    let mut frames_of: HashMap<BodyId, Vec<PlaceId>> = HashMap::new();
    for (inst, r) in t.roots.frame_roots() {
        let b = crate::analysis::transfer::inst_body(inst);
        frames_of.entry(b).or_default().push(r);
    }
    let of_clause = |c: BodyId| -> Vec<PlaceId> {
        let bodies = ix.subtree(c);
        let all = bodies.iter().flat_map(|b| {
            let own = roots_of.get(b).into_iter().flatten();
            own.chain(frames_of.get(b).into_iter().flatten())
        });
        all.copied().collect()
    };
    abort_changes(t, facts, hx, &ix, &of_clause);
    for &(h, post) in &ends {
        let clauses: Vec<BodyId> = p
            .handlers
            .get(h.index())
            .map(|d| d.clauses.iter().map(|(_, c)| *c).collect())
            .unwrap_or_default();
        let mut rs: Vec<PlaceId> = clauses.iter().flat_map(|&c| of_clause(c)).collect();
        rs.sort();
        rs.dedup();
        facts.releases_at.extend(rs.into_iter().map(|r| (post, r)));
    }
    // The `multi` points: `multi_at`, and each node that runs a clause that
    // can resume more than once (`performs_at` of a `clause_multi`
    // capability with no `performs_once_at`, plan stage F16).
    let multi_caps: HashSet<CapId> = facts.clause_multi.iter().copied().collect();
    let multi: HashSet<NodeId> = facts
        .multi_at
        .iter()
        .copied()
        .chain(
            facts
                .performs_at
                .iter()
                .filter(|&x| multi_caps.contains(&x.1) && !facts.performs_once_at.contains(x))
                .map(|(n, _)| *n),
        )
        .collect();
    // `body_multi`: a node of the handled body can resume more than once,
    // so a `resume` of a clause is a `multi` point (`multi_at` by the rule of
    // the spec, W0503).
    let copy_cx = CopyCx::new(p, facts, hx);
    let mut copied: Vec<NodeId> = Vec::new();
    for (&h, &(_, cap)) in &hx.ids {
        let Some(hb) = p.handlers.get(h.index()).map(|d| d.handled) else {
            continue;
        };
        let nodes = ix.spliced_nodes(p, hb, false);
        if multi.iter().any(|n| nodes.contains(n)) {
            facts.body_multi.push(cap);
        }
        copied.extend(copied_resumes((p, &ix), &copy_cx, (h, cap), &nodes));
    }
    // The `resume` nodes of the clauses whose run a later run copies.
    facts.multi_at.extend(copied);
    let mut rests: Rests = Vec::new();
    if hx.resumes.is_empty() {
        return Ok(rests);
    }
    let mut succ: HashMap<NodeId, Vec<NodeId>> = HashMap::new();
    for &(a, b) in &facts.cfg_edge {
        succ.entry(a).or_default().push(b);
    }
    // The rows of the relations that a continuation reads, by node. A
    // `Resume` adds its rows to them (a resume node of an inner clause can
    // be in the region of an outer continuation).
    let mut changes: HashMap<NodeId, Vec<PlaceId>> = HashMap::new();
    for &(x, q) in facts.mutates_at.iter().chain(&facts.lends_mut) {
        changes.entry(x).or_default().push(q);
    }
    let mut ends_of: HashMap<NodeId, Vec<VarId>> = HashMap::new();
    for &(v, x) in facts
        .moved_at
        .iter()
        .chain(&facts.scope_end)
        .chain(&facts.unwound_at)
    {
        ends_of.entry(x).or_default().push(v);
    }
    // The reads of each node (plan stage R0z Z5): a `resume` in a scope body
    // of the clause reads what its region reads.
    let scope_resumes: HashSet<NodeId> = hx.scope_resumes.iter().copied().collect();
    let mut reads_of: HashMap<NodeId, Vec<PlaceId>> = HashMap::new();
    if !scope_resumes.is_empty() {
        for &(x, q) in &facts.reads_at {
            reads_of.entry(x).or_default().push(q);
        }
    }
    let mut frees_of: HashMap<NodeId, Vec<PlaceId>> = HashMap::new();
    for &(q, x) in &facts.moved_part {
        frees_of.entry(x).or_default().push(q);
    }
    for &(x, q) in &facts.releases_at {
        frees_of.entry(x).or_default().push(q);
    }
    let owners: HashMap<VarId, Vec<PlaceId>> = {
        let mut m: HashMap<VarId, Vec<PlaceId>> = HashMap::new();
        for &(q, v) in &facts.owner {
            m.entry(v).or_default().push(q);
        }
        m
    };
    let own_changes: BTreeSet<PlaceId> = changes.values().flatten().copied().collect();
    let rg = Region::new(
        (p, t.tys),
        &ix,
        hx,
        &succ,
        multi_handlers(facts, hx, &multi),
    );
    let mut given_index: Option<GivenIndex> = None;
    for &(r, h, c) in &hx.resumes {
        let Some(seen) = rg.of(h, c) else {
            continue;
        };
        // The frame of the clause waits at its `resume`: the rest of the
        // handled body does not free a local of the clause (the release at
        // `Post` and `Landing` is for the frames of the clauses of the
        // handlers inside the handled body).
        let own: HashSet<weft_facts::RootId> = ix
            .subtree(c)
            .iter()
            .flat_map(|b| roots_of.get(b).into_iter().flatten())
            .map(|&q| facts.place(q).root)
            .collect();
        let mut changed: BTreeSet<PlaceId> = BTreeSet::new();
        let mut freed: BTreeSet<PlaceId> = BTreeSet::new();
        // A task of the scope that is active at a `resume` in a scope body of
        // the clause stays active while the region runs, up to the end of the
        // scope (plan stage R0z Z5): the `resume` reads what the region
        // reads, so a write of the task conflicts with it (W0405). It also
        // changes and frees what the region changes and frees (below).
        //
        // The `post` part of the clause at `Post` runs after the `resume`
        // returns, and its `pre` part at a run node in the region (a call
        // that runs the clause, D-CONT-RUN) runs before the `resume`: their
        // rows there do not count for such a `resume`
        // ([`LateUses::own_post`]). Another run of the clause in the region
        // runs while this run waits: then the facts keep this weak form, and
        // the program is in scope only if the `ir` pipeline rejects it.
        let z5 = scope_resumes.contains(&r);
        let empty = OwnRows::default();
        let own_rows = |x: &NodeId| -> &OwnRows {
            if z5 {
                late.own_post.get(&(*x, c)).unwrap_or(&empty)
            } else {
                &empty
            }
        };
        if z5 {
            if rg.reruns(h, c) {
                clause::note_pending(crate::factgen::Unsupported {
                    group: crate::irbuild::scope::Group::D,
                    reason: SCOPE_RESUME_AGAIN.to_string(),
                });
            }
            let mut read: BTreeSet<PlaceId> = BTreeSet::new();
            for x in &seen {
                let o = own_rows(x);
                read.extend(
                    reads_of
                        .get(x)
                        .into_iter()
                        .flatten()
                        .copied()
                        .filter(|q| !o.reads.contains(q)),
                );
            }
            reads_of.entry(r).or_default().extend(read.iter().copied());
            facts.reads_at.extend(read.into_iter().map(|q| (r, q)));
        }
        for x in &seen {
            let o = own_rows(x);
            changed.extend(
                changes
                    .get(x)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|q| !o.changes.contains(q)),
            );
            for v in ends_of
                .get(x)
                .into_iter()
                .flatten()
                .filter(|v| !o.moves.contains(v))
            {
                freed.extend(owners.get(v).into_iter().flatten().copied());
            }
            freed.extend(
                frees_of
                    .get(x)
                    .into_iter()
                    .flatten()
                    .copied()
                    .filter(|q| !o.frees.contains(q)),
            );
        }
        freed.retain(|&q| !own.contains(&facts.place(q).root));
        if rg.reruns(h, c) {
            let gx = given_index.get_or_insert_with(|| GivenIndex::new(t, facts));
            let given = GivenLocals::of(
                t,
                facts,
                gx,
                &ix.subtree(c),
                (hx.waiting.held(c), hx.waiting.shared(c)),
            );
            changed.extend(own_changes.iter().filter(|&&q| given.has(facts, q)));
        }
        // The places of the parameters of the clause.
        let mut params: Vec<(PlaceId, PlaceId)> = Vec::new();
        if let Some(s) = joined.get(&c) {
            let names: Vec<(usize, String)> = p
                .body(c)
                .map(|b| {
                    b.params
                        .iter()
                        .enumerate()
                        .map(|(i, &l)| {
                            (
                                i,
                                b.local(l)
                                    .and_then(|d| d.name.clone())
                                    .unwrap_or_else(|| format!("parameter {i}")),
                            )
                        })
                        .collect()
                })
                .unwrap_or_default();
            for (i, _) in names {
                let i32 = u32::try_from(i).unwrap_or(u32::MAX);
                let Some(pr) = t.roots.param_of(c, i32) else {
                    continue;
                };
                for &a in s
                    .args
                    .get(i)
                    .into_iter()
                    .flatten()
                    .chain(s.deps.get(i).into_iter().flatten())
                {
                    params.push((pr, a));
                }
                if let Some(hr) = t.roots.held_of(c, i32) {
                    for &a in s.helds.get(i).into_iter().flatten() {
                        params.push((hr, a));
                    }
                }
            }
        }
        let mut lends: BTreeSet<PlaceId> = changed.clone();
        let mut frees: BTreeSet<PlaceId> = freed.clone();
        for &(pr, a) in &params {
            for &q in &changed {
                match through_param(facts, pr, a, q, false) {
                    Through::Lend(x) => {
                        lends.insert(x);
                    }
                    Through::Free(x) => {
                        frees.insert(x);
                    }
                    Through::None => {}
                }
            }
            for &q in &freed {
                if let Through::Free(x) | Through::Lend(x) = through_param(facts, pr, a, q, true) {
                    frees.insert(x);
                }
            }
        }
        changes.entry(r).or_default().extend(lends.iter().copied());
        frees_of.entry(r).or_default().extend(frees.iter().copied());
        facts.lends_mut.extend(lends.into_iter().map(|q| (r, q)));
        facts.releases_at.extend(frees.into_iter().map(|q| (r, q)));
        // The code of this run of the clause after its `resume` runs at `Post`
        // too, but not while the run waits. With no other run of a clause of
        // the handler in the rest, `Post` runs no other code of a clause.
        let mut nodes = seen;
        let runs = || rg.runs_of_handler.get(&h).into_iter().flatten();
        let mut others = runs().filter(|x| !x.post);
        if !others.any(|x| x.clause != c && nodes.contains(&x.node)) && !rg.reruns(h, c) {
            for x in runs().filter(|x| x.post) {
                nodes.remove(&x.node);
            }
        }
        rests.push((r, nodes));
    }
    Ok(rests)
}

/// What a clause gives away of its frame: a variable outside the clause points
/// into it.
///
/// The clause can store a closure over its local, or a reference to it, in a
/// variable of the function (issue #78, hole hunt round 42).
#[derive(Debug, Default)]
struct GivenLocals {
    /// The roots of the locals of the clause, of their cells, and of the
    /// frames of the callees that the clause runs.
    roots: HashSet<weft_facts::RootId>,
    /// The variables outside the clause that reach one of them.
    vars: HashSet<VarId>,
    /// The locals of these variables.
    holders: HashSet<crate::analysis::Key>,
}

/// The tables that [`GivenLocals`] and [`own_rows`] read, made one time for
/// all the clauses of a function. The loop over the runs of the clauses adds
/// no row to the relations that they come from.
struct GivenIndex {
    /// The local of each variable that a value or a part of a local has.
    local_of: HashMap<VarId, (BodyId, Option<crate::analysis::Key>)>,
    /// The `points_into` rows into the frame of each body ([`frame_body`]):
    /// the variable and the root.
    into_body: HashMap<BodyId, Vec<(VarId, weft_facts::RootId)>>,
    /// The variables that point into each local or into its cell.
    into_local: HashMap<crate::analysis::Key, Vec<VarId>>,
    /// The roots of the frame of each body ([`frame_roots`]).
    roots: HashMap<BodyId, Vec<PlaceId>>,
    /// The roots that end with each variable.
    ends: HashMap<VarId, Vec<PlaceId>>,
    /// The locals with a cell: the variable of the value, the root of the
    /// value and the cell.
    cells: Vec<(VarId, PlaceId, PlaceId)>,
    /// The successors of each node (`cfg_edge`).
    succs: Preds,
    /// The predecessors of each node (`cfg_edge`).
    preds: Preds,
}

impl GivenIndex {
    fn new(t: &Tables<'_>, facts: &FnFacts) -> Self {
        let mut out = Self {
            local_of: HashMap::new(),
            into_body: HashMap::new(),
            into_local: HashMap::new(),
            roots: HashMap::new(),
            ends: HashMap::new(),
            cells: Vec::new(),
            succs: HashMap::new(),
            preds: HashMap::new(),
        };
        for k in t.vars.keys() {
            if let Some(v) = t.vars.get(k) {
                out.local_of.insert(v, (k.body(), k.local()));
            }
        }
        for &(v, q) in &facts.points_into {
            let root = facts.place(q).root;
            if let Some(b) = frame_body(t.roots, root) {
                out.into_body.entry(b).or_default().push((v, root));
            }
            if let Some(k) = root_local(t.roots, root) {
                out.into_local.entry(k).or_default().push(v);
            }
        }
        for (b, r) in frame_roots(t.roots) {
            out.roots.entry(b).or_default().push(r);
        }
        let values: HashMap<_, PlaceId> = t.roots.local_roots().collect();
        for (k, &r) in &values {
            if let Some(v) = t.vars.get(&VarKey::S(k.0, k.1)) {
                out.ends.entry(v).or_default().push(r);
            }
        }
        for (k, r) in t.roots.cell_roots() {
            if let Some(v) = t.vars.get(&VarKey::C(k.0, k.1)) {
                out.ends.entry(v).or_default().push(r);
            }
            if let (Some(v), Some(&value)) = (t.vars.get(&VarKey::S(k.0, k.1)), values.get(&k)) {
                out.cells.push((v, value, r));
            }
        }
        // The rows of the frames (those of the locals can come later).
        for &(r, v) in &facts.owner {
            out.ends.entry(v).or_default().push(r);
        }
        for &(a, b) in &facts.cfg_edge {
            out.succs.entry(a).or_default().push(b);
            out.preds.entry(b).or_default().push(a);
        }
        out
    }
}

/// The local whose value or cell is root `root`. The cell of a local and its
/// value are one local.
fn root_local(roots: &Roots, root: weft_facts::RootId) -> Option<crate::analysis::Key> {
    match roots.role(root) {
        Some(Role::Local(k) | Role::Cell(k)) => Some(k),
        _ => None,
    }
}

impl GivenLocals {
    /// What the clause with the bodies `bodies` gives away.
    fn of(
        t: &Tables<'_>,
        facts: &FnFacts,
        ix: &GivenIndex,
        bodies: &[BodyId],
        (held, shared): (Option<&clause::Held>, Option<&clause::Shared>),
    ) -> Self {
        let outside = |v: VarId| ix.local_of.get(&v).filter(|x| !bodies.contains(&x.0));
        let mine = |root| frame_body(t.roots, root).is_some_and(|b| bodies.contains(&b));
        let root_of = |q: PlaceId| facts.place(q).root;
        let mut out = Self::default();
        let mut own: HashSet<weft_facts::RootId> = HashSet::new();
        for &(v, root) in bodies.iter().filter_map(|b| ix.into_body.get(b)).flatten() {
            if let Some((_, k)) = outside(v) {
                own.insert(root);
                out.vars.insert(v);
                out.holders.extend(*k);
            }
        }
        // The parts of a variable (`m.f`) have no rows yet: the analysis knows
        // what their values hold.
        for (k, ps) in held.into_iter().flatten() {
            if !bodies.contains(&k.0) && ps.iter().any(|&q| mine(root_of(q))) {
                own.extend(ps.iter().map(|&q| root_of(q)).filter(|&x| mine(x)));
                out.holders.insert(*k);
            }
        }
        let mut keys: HashSet<_> = own.iter().filter_map(|&r| root_local(t.roots, r)).collect();
        for (k, vars) in shared.into_iter().flatten() {
            let mut of_clause = vars.iter().filter(|x| bodies.contains(&x.0)).peekable();
            if !bodies.contains(&k.0) && of_clause.peek().is_some() {
                keys.extend(of_clause);
                out.holders.insert(*k);
            }
        }
        if own.is_empty() && keys.is_empty() {
            return out;
        }
        // What a local that the clause gives away points into, or shares, goes
        // with it.
        let mut work: Vec<_> = keys.iter().copied().collect();
        while let Some(k) = work.pop() {
            let points = held.and_then(|h| h.get(&k)).into_iter().flatten();
            let roots: Vec<_> = points.map(|&q| root_of(q)).filter(|&x| mine(x)).collect();
            let vars = shared.and_then(|h| h.get(&k)).into_iter().flatten();
            let more = roots
                .iter()
                .filter_map(|&r| root_local(t.roots, r))
                .chain(vars.copied().filter(|x| bodies.contains(&x.0)));
            work.extend(more.filter(|&x| keys.insert(x)));
            own.extend(roots);
        }
        out.roots = bodies
            .iter()
            .filter_map(|b| ix.roots.get(b))
            .flatten()
            .map(|&q| root_of(q))
            .filter(|r| {
                own.contains(r) || root_local(t.roots, *r).is_some_and(|k| keys.contains(&k))
            })
            .collect();
        // A variable that points into a holder reaches the locals too.
        let mut work: Vec<_> = out.holders.iter().copied().collect();
        while let Some(k) = work.pop() {
            for &v in ix.into_local.get(&k).into_iter().flatten() {
                let Some((_, of)) = outside(v) else {
                    continue;
                };
                out.vars.insert(v);
                work.extend(of.filter(|&x| out.holders.insert(x)));
            }
        }
        out
    }

    /// True if place `q` is in one of the roots.
    fn has(&self, facts: &FnFacts, q: PlaceId) -> bool {
        self.roots.contains(&facts.place(q).root)
    }
}

/// The body whose frame has root `root`: the body of a local or of its cell,
/// or the body that runs the callee of a frame root.
fn frame_body(roots: &Roots, root: weft_facts::RootId) -> Option<BodyId> {
    match roots.role(root) {
        Some(Role::Local(k) | Role::Cell(k)) => Some(k.0),
        Some(Role::Frame(inst)) => Some(crate::analysis::transfer::inst_body(inst)),
        _ => None,
    }
}

/// The roots that [`frame_body`] knows, each with its body.
fn frame_roots(roots: &Roots) -> impl Iterator<Item = (BodyId, PlaceId)> + '_ {
    let locals = roots.local_roots().chain(roots.cell_roots());
    let frames = roots.frame_roots();
    locals
        .map(|(k, r)| (k.0, r))
        .chain(frames.map(|(i, r)| (crate::analysis::transfer::inst_body(i), r)))
}

/// What the first part of a clause does to its own locals that a variable
/// outside the clause points into ([`own_rows`]).
#[derive(Default)]
struct GivenRows {
    /// The places that it reads.
    read: Vec<PlaceId>,
    /// The places that it changes.
    changed: Vec<PlaceId>,
    /// The places that it frees.
    freed: Vec<PlaceId>,
}

/// The places that clause `c` gives away ([`GivenLocals`]) and that the nodes
/// `nodes` of the clause read or change, and those that they free: a move, the
/// end of a scope or of a callee, or the end of a handler inside the clause.
///
/// The code after a perform can use the variable that has the reference, so
/// the node that runs the clause has these rows too. A change counts only
/// after a node that uses such a variable: a clause can change its local
/// before it gives it away.
fn own_rows(
    t: &Tables<'_>,
    facts: &FnFacts,
    hx: &Handlers,
    (ix, gx): (&Index, &GivenIndex),
    c: BodyId,
    (part, pre, post): (&FnFacts, &HashSet<NodeId>, &HashSet<NodeId>),
) -> GivenRows {
    let given = GivenLocals::of(
        t,
        facts,
        gx,
        &ix.subtree(c),
        (hx.waiting.held(c), hx.waiting.shared(c)),
    );
    if given.roots.is_empty() {
        return GivenRows::default();
    }
    let mut after = after_holders(t, facts, gx, &given, (part, pre));
    // The code after the perform runs only from a `resume` on.
    let resumes = resume_nodes(gx, hx, c, (pre, post));
    let goes_on = before_resumes(gx, &resumes, |x| pre.contains(&x));
    after.retain(|x| goes_on.contains(x));
    let changed: BTreeSet<PlaceId> = part
        .mutates_at
        .iter()
        .chain(&part.lends_mut)
        .filter(|&&(x, q)| after.contains(&x) && given.has(facts, q))
        .map(|x| x.1)
        .collect();
    let moved: HashSet<VarId> = part
        .moved_at
        .iter()
        .filter(|x| after.contains(&x.1))
        .map(|x| x.0)
        .collect();
    let bodies = ix.subtree(c);
    let own_locals = bodies.iter().filter_map(|b| gx.roots.get(b)).flatten();
    let freed: BTreeSet<PlaceId> = own_locals
        .filter(|&&q| match t.roots.role(facts.place(q).root) {
            Some(Role::Local(k)) => {
                let v = t.vars.get(&VarKey::S(k.0, k.1));
                v.is_some_and(|v| moved.contains(&v))
            }
            _ => false,
        })
        .copied()
        .chain(
            local_ends(t, facts, hx, (ix, gx), &after)
                .into_iter()
                .chain(moved_cells(facts, gx, &resumes, &after))
                .chain(part.releases_at.iter().copied())
                .chain(part.moved_part.iter().map(|&(q, x)| (x, q)))
                .filter(|x| after.contains(&x.0))
                .map(|x| x.1),
        )
        .filter(|&q| given.has(facts, q))
        .collect();
    let read: BTreeSet<PlaceId> = part
        .reads_at
        .iter()
        .filter(|&&(x, q)| after.contains(&x) && given.has(facts, q))
        .map(|x| x.1)
        .collect();
    GivenRows {
        read: read.into_iter().collect(),
        changed: changed.into_iter().collect(),
        freed: freed.into_iter().collect(),
    }
}

/// The roots of the locals of the component, of their cells and of the frames
/// of callees that end at a node of `nodes`, with the node: the end of a
/// scope (on an abort path too, hole hunt round 43), and the end of a handler (the frames of its clauses).
fn local_ends(
    t: &Tables<'_>,
    facts: &FnFacts,
    hx: &Handlers,
    (ix, gx): (&Index, &GivenIndex),
    nodes: &HashSet<NodeId>,
) -> Vec<(NodeId, PlaceId)> {
    let mut out: Vec<(NodeId, PlaceId)> = facts
        .scope_end
        .iter()
        .chain(&facts.unwound_at)
        .filter(|(_, n)| nodes.contains(n))
        .flat_map(|(v, n)| gx.ends.get(v).into_iter().flatten().map(|&r| (*n, r)))
        .collect();
    let posts = hx.ends.iter().map(|&(h, _, post)| (h, post));
    for (h, post) in posts
        .chain(hx.landings.iter().copied())
        .filter(|x| nodes.contains(&x.1))
    {
        let clauses = t.p.handlers.get(h.index()).into_iter();
        let inner = clauses.flat_map(|d| d.clauses.iter().flat_map(|x| ix.subtree(x.1)));
        let ends = inner.filter_map(|b| gx.roots.get(&b)).flatten();
        out.extend(ends.map(|&r| (post, r)));
    }
    out
}

/// The cells of the captured variables that a node of `nodes` moves, or moves
/// a part of, each with the node, if a path from the move to a node of `ends` gives the variable
/// (or the part) no new value.
///
/// The move of a part ends the whole cell: a reference to the cell does not
/// say which parts the closure reads.
///
/// A closure that the clause stored in a place of the site reads the cell
/// after the `resume` (hole hunt round 42: `m.push(|| print(v[0])); eat(v)`).
fn moved_cells(
    facts: &FnFacts,
    gx: &GivenIndex,
    ends: &[NodeId],
    nodes: &HashSet<NodeId>,
) -> Vec<(NodeId, PlaceId)> {
    let mut out = Vec::new();
    let mut moves: HashMap<VarId, Vec<NodeId>> = HashMap::new();
    for &(v, n) in facts.moved_at.iter().filter(|x| nodes.contains(&x.1)) {
        moves.entry(v).or_default().push(n);
    }
    if moves.is_empty() {
        return out;
    }
    for &(v, root, cell) in &gx.cells {
        for &n in moves.get(&v).into_iter().flatten() {
            let top = facts.place(root).root;
            let own = |q: PlaceId| facts.place(q).root == top;
            let mut parts: Vec<PlaceId> = facts
                .moved_part
                .iter()
                .filter(|x| x.1 == n && own(x.0))
                .map(|x| x.0)
                .collect();
            if parts.is_empty() {
                parts.push(root);
            }
            let rebound = facts.rebound_at.iter().filter(|x| x.0 == v);
            let rebound: Vec<NodeId> = rebound.map(|x| x.1).filter(|&x| x != n).collect();
            for q in parts {
                let filled = |x: NodeId| {
                    let mut of = facts.mutates_at.iter().filter(|m| m.0 == x && own(m.1));
                    let whole = of.clone().next().is_none();
                    let steps = &facts.place(q).steps;
                    whole || of.any(|m| steps.starts_with(&facts.place(m.1).steps))
                };
                let closed: HashSet<NodeId> =
                    rebound.iter().copied().filter(|&x| filled(x)).collect();
                if before_resumes(gx, ends, |x| !closed.contains(&x)).contains(&n) {
                    out.push((n, cell));
                }
            }
        }
    }
    out
}

/// The nodes of clause `c` where the code after its perform goes on: each
/// `resume`, and each last node of the part `pre` before the part `post`.
fn resume_nodes(
    gx: &GivenIndex,
    hx: &Handlers,
    c: BodyId,
    (pre, post): (&HashSet<NodeId>, &HashSet<NodeId>),
) -> Vec<NodeId> {
    // A `resume` in a loop is in both parts.
    let own = hx.resumes.iter().filter(|x| x.2 == c).map(|x| x.0);
    let next = |a: &NodeId| gx.succs.get(a).into_iter().flatten();
    let mut out: Vec<NodeId> = pre
        .iter()
        .filter(|&a| !post.contains(a) && next(a).any(|b| post.contains(b)))
        .copied()
        .chain(own.filter(|x| pre.contains(x)))
        .collect();
    out.sort_unstable();
    out.dedup();
    out
}

/// The nodes from which a path of nodes with `open` reaches a node of `to`,
/// and the nodes of `to`.
fn before_resumes(
    gx: &GivenIndex,
    to: &[NodeId],
    open: impl Fn(NodeId) -> bool,
) -> HashSet<NodeId> {
    let mut seen: HashSet<NodeId> = to.iter().copied().collect();
    let mut work: Vec<NodeId> = to.to_vec();
    while let Some(x) = work.pop() {
        if !open(x) {
            continue;
        }
        for &y in gx.preds.get(&x).into_iter().flatten() {
            if open(y) && seen.insert(y) {
                work.push(y);
            }
        }
    }
    seen
}

/// The nodes of `nodes` that use a variable of `given` outside the clause,
/// and each node that a path from one of them reaches.
fn after_holders(
    t: &Tables<'_>,
    facts: &FnFacts,
    gx: &GivenIndex,
    given: &GivenLocals,
    (part, nodes): (&FnFacts, &HashSet<NodeId>),
) -> HashSet<NodeId> {
    let held = |q: PlaceId| match t.roots.role(facts.place(q).root) {
        Some(Role::Local(k) | Role::Cell(k)) => given.holders.contains(&k),
        _ => false,
    };
    let of_places = [&part.reads_at, &part.mutates_at, &part.lends_mut];
    let places = of_places.into_iter().flatten().filter(|x| held(x.1));
    let mut work: Vec<NodeId> = part
        .uses
        .iter()
        .filter(|(v, _)| given.vars.contains(v))
        .map(|x| x.1)
        .chain(places.map(|x| x.0))
        .filter(|x| nodes.contains(x))
        .collect();
    let mut after: HashSet<NodeId> = work.iter().copied().collect();
    while let Some(x) = work.pop() {
        for &y in gx.succs.get(&x).into_iter().flatten() {
            if nodes.contains(&y) && after.insert(y) {
                work.push(y);
            }
        }
    }
    after
}

/// The handler of each node that runs a clause that can resume more than
/// once: the handler of the clause, or `None` for a `multi` operation of a
/// handler of a caller (`multi_at`).
fn multi_handlers(
    facts: &FnFacts,
    hx: &Handlers,
    multi: &HashSet<NodeId>,
) -> HashMap<NodeId, Option<HandlerId>> {
    let by_cap: HashMap<CapId, HandlerId> = hx.ids.iter().map(|(&h, &(_, c))| (c, h)).collect();
    let caps: HashSet<CapId> = facts.clause_multi.iter().copied().collect();
    let mut out: HashMap<NodeId, Option<HandlerId>> = HashMap::new();
    for &n in &facts.multi_at {
        out.insert(n, None);
    }
    for &(n, c) in &facts.performs_at {
        if multi.contains(&n) && caps.contains(&c) {
            if let Some(&h) = by_cap.get(&c) {
                out.insert(n, Some(h));
            }
        }
    }
    out
}

/// The region of the continuation of a `resume` (`docs/ir.md` 6.7, plan
/// stage F17): the nodes that can run while a clause waits at its `resume`.
struct Region<'a> {
    p: &'a Program,
    ix: &'a Index,
    hx: &'a Handlers,
    succ: &'a HashMap<NodeId, Vec<NodeId>>,
    /// The nodes that run a clause that can resume more than once, with its
    /// handler ([`multi_handlers`]).
    multi: HashMap<NodeId, Option<HandlerId>>,
    /// The runs of each clause and of each handler (`hx.runs`), and the ends
    /// of each handler (`hx.ends`). A look at all of them for each clause is
    /// quadratic.
    runs_of_clause: HashMap<BodyId, Vec<&'a ClauseRun>>,
    runs_of_handler: HashMap<HandlerId, Vec<&'a ClauseRun>>,
    ends_of: HashMap<HandlerId, Vec<NodeId>>,
    /// The handlers of each handled body.
    handlers_of: HashMap<BodyId, Vec<u32>>,
    /// The closures that no code can run (`super::unrun`).
    unrun: super::unrun::Unrun<'a>,
}

impl<'a> Region<'a> {
    /// The tables of the regions of all clauses.
    fn new(
        (p, tys): (&'a Program, &'a TyTable),
        ix: &'a Index,
        hx: &'a Handlers,
        succ: &'a HashMap<NodeId, Vec<NodeId>>,
        multi: HashMap<NodeId, Option<HandlerId>>,
    ) -> Self {
        let mut rg = Region {
            p,
            ix,
            hx,
            succ,
            multi,
            runs_of_clause: HashMap::new(),
            runs_of_handler: HashMap::new(),
            ends_of: HashMap::new(),
            handlers_of: HashMap::new(),
            unrun: super::unrun::Unrun::new(p, tys),
        };
        for x in &hx.runs {
            rg.runs_of_clause.entry(x.clause).or_default().push(x);
            rg.runs_of_handler.entry(x.handler).or_default().push(x);
        }
        for &(h, e, po) in &hx.ends {
            rg.ends_of.entry(h).or_default().extend([e, po]);
        }
        for (i, d) in p.handlers.iter().enumerate() {
            let i = u32::try_from(i).unwrap_or(u32::MAX);
            rg.handlers_of.entry(d.handled).or_default().push(i);
        }
        rg
    }

    /// The runs of clause `c`.
    fn runs(&self, c: BodyId) -> impl Iterator<Item = &'a ClauseRun> + '_ {
        self.runs_of_clause.get(&c).into_iter().flatten().copied()
    }

    /// The handled body of handler `h`.
    fn handled(&self, h: HandlerId) -> Option<BodyId> {
        self.p.handlers.get(h.index()).map(|d| d.handled)
    }

    /// The `Exit` and `Post` nodes of handler `h`.
    fn ends(&self, h: HandlerId) -> Vec<NodeId> {
        self.ends_of.get(&h).cloned().unwrap_or_default()
    }

    /// The nodes of handled body `hb` and of the bodies that splice into it,
    /// on the normal path or on a cleanup path whose abort lands in a
    /// handler inside `hb` (D-CONT-UNWIND of the review of group D).
    ///
    /// A handled body in a clause or a closure inside `hb` splices into that
    /// clause or closure: its nodes are not in the flow of `hb` (hole hunt
    /// round 26).
    fn body_nodes(&self, hb: BodyId) -> HashSet<NodeId> {
        let root = splice_root(self.p, hb);
        let bodies: Vec<BodyId> = self
            .ix
            .subtree(hb)
            .into_iter()
            .filter(|&b| splice_root(self.p, b) == root && b != root)
            .collect();
        let dests: HashSet<u32> = bodies
            .iter()
            .filter_map(|b| self.handlers_of.get(b))
            .flatten()
            .map(|&i| super::frames::FIRST_HANDLER.saturating_add(i))
            .collect();
        self.ix
            .nodes(&bodies)
            .filter(|(k, _)| k.dest == NORMAL || dests.contains(&k.dest))
            .map(|(_, n)| *n)
            .collect()
    }

    /// The nodes of the component of body `root` (the body and the bodies
    /// that splice into it) on the normal path.
    fn component_nodes(&self, root: BodyId) -> HashSet<NodeId> {
        let bodies: Vec<BodyId> = self
            .ix
            .subtree(root)
            .into_iter()
            .filter(|&b| splice_root(self.p, b) == root)
            .collect();
        self.ix
            .nodes(&bodies)
            .filter(|(k, _)| k.dest == NORMAL)
            .map(|(_, n)| *n)
            .collect()
    }

    /// The start points of the region of clause `c` in the nodes `body` of
    /// its handled body: each node that runs the clause, and if the node
    /// itself runs code after the perform (a call, the run of a function
    /// value, or the run of an inner clause), the node too (D-CONT-RUN). A
    /// perform in a clause of an inner handler maps to the nodes that run
    /// that clause (D-CONT-NEST).
    ///
    /// Returns `None` if a run of the clause maps to no node of `body`.
    fn starts(&self, c: BodyId, body: &HashSet<NodeId>) -> Option<Vec<(NodeId, bool)>> {
        let mut out: Vec<(NodeId, bool)> = Vec::new();
        let mut todo: Vec<(&ClauseRun, bool)> = self
            .runs(c)
            .filter(|x| !x.post)
            .map(|x| (x, false))
            .collect();
        let mut done: HashSet<BodyId> = HashSet::new();
        while let Some((x, mapped)) = todo.pop() {
            if body.contains(&x.node) {
                out.push((x.node, mapped || x.given.is_some()));
                continue;
            }
            // The body of a closure whose only runs are copy regions never
            // runs (plan stage R0k-b1'): its perform runs no clause.
            if self.p.never_runs(x.at) {
                continue;
            }
            match clause::enclosing_clause(self.p, x.at) {
                // A perform in a closure body that a node of the handled
                // body runs: that node is a run of the clause too (a call
                // that runs a clause, plan stage F16). A closure that no
                // node runs (dead code) runs no clause. A run in the body
                // of a task that W0314 rejects is on another task: the
                // rest of the handled body does not run after it (stage
                // R0c). A run of an inner clause whose handler is in a
                // closure body (stage R0d) is the same: the node that runs
                // the closure is a run of the clause.
                None => {
                    // The runs of a closure body through a capture of a
                    // capability of its maker (plan stage R0z Z8, part c)
                    // are no node that runs a closure.
                    let mut runs = self
                        .runs(c)
                        .filter(|y| y.given.is_some() && !y.maker && !self.in_w0314_task(y.at))
                        .peekable();
                    let some = runs.peek().is_some();
                    let in_body = runs.any(|y| body.contains(&y.node));
                    // R-DEAD (the review of Z8, round 2): such a run where
                    // no node of the handled body runs a closure (a closure
                    // that no code runs, or that runs outside the handler).
                    // Main noted a run outside the handler there
                    // (`transfer::check_cap_apps`): W0313 or W0314 must
                    // reject the program (`emit`). The same here, not a
                    // pending `REST_NOT_FOUND`. A closure that no code can
                    // run (`super::unrun`, program 533) has no such run.
                    if x.maker {
                        if !in_body && !self.unrun.inside(x.at) {
                            clause::note_pending_escape(
                                x.handler,
                                true,
                                clause::in_copy(self.p, x.at),
                            );
                        }
                        continue;
                    }
                    // A closure that no code can run (program 533: a
                    // closure that a maker closure makes, and that no code
                    // runs) runs no clause: its perform needs no region.
                    if some && !in_body && !self.unrun.inside(x.at) {
                        return None;
                    }
                }
                Some(c1) if c1 != c => {
                    if done.insert(c1) {
                        todo.extend(self.runs(c1).map(|y| (y, true)));
                    }
                }
                _ => return None,
            }
        }
        Some(out)
    }

    /// True if clause `c` of handler `h` can run again while it waits at a
    /// `resume` (plan stage R0z Z5): a run of the clause in the region of
    /// the continuation after a path of one edge or more, or a run node that
    /// is in the region because it runs code after the perform (D-CONT-RUN:
    /// a callee or a closure that can perform the operation again). A region
    /// with no start counts as a run again.
    fn reruns(&self, h: HandlerId, c: BodyId) -> bool {
        let Some(hb) = self.handled(h) else {
            return true;
        };
        let body = self.body_nodes(hb);
        let Some(starts) = self.starts(c, &body) else {
            return true;
        };
        if starts.iter().any(|&(_, with)| with) {
            return true;
        }
        let from: Vec<(NodeId, bool)> = starts.iter().map(|&(n, _)| (n, false)).collect();
        let mut seen: HashSet<NodeId> = HashSet::new();
        self.walk(&from, &body, &mut seen);
        // The nodes of an outer `multi` handler that runs the region again
        // (D-COPY-WAIT) count too.
        let all = self.of_quiet(h, c).unwrap_or_default();
        let firsts: HashSet<NodeId> = starts.iter().map(|&(n, _)| n).collect();
        self.runs(c).any(|x| {
            !x.post
                && (seen.contains(&x.node) || (all.contains(&x.node) && !firsts.contains(&x.node)))
        })
    }

    /// True if body `b` is inside the body of a task that W0314 rejects
    /// (`Handlers::w0314_bodies`): `b` or a body around it.
    fn in_w0314_task(&self, b: BodyId) -> bool {
        let mut at = Some(b);
        let mut steps = 0usize;
        while let Some(x) = at {
            if self.hx.w0314_bodies.contains(&x) {
                return true;
            }
            steps += 1;
            if steps > self.p.bodies.len() {
                return false;
            }
            at = self.p.body(x).and_then(|d| d.parent);
        }
        false
    }

    /// The nodes from the nodes `starts` (each with the node itself or only
    /// the nodes after it) on, inside the nodes `body`.
    fn walk(&self, starts: &[(NodeId, bool)], body: &HashSet<NodeId>, seen: &mut HashSet<NodeId>) {
        let mut work: Vec<NodeId> = Vec::new();
        for &(n, with) in starts {
            if with && body.contains(&n) {
                seen.insert(n);
            }
            work.extend(self.succ.get(&n).into_iter().flatten().copied());
        }
        while let Some(x) = work.pop() {
            if !body.contains(&x) || !seen.insert(x) {
                continue;
            }
            work.extend(self.succ.get(&x).into_iter().flatten().copied());
        }
    }

    /// The region of the continuation of each `resume` of clause `c` of
    /// handler `h`: the nodes of the handled body after each node that runs
    /// the clause, and `Exit` and `Post` of the `handle`. If a node of the
    /// region runs a clause of an outer `multi` handler, a copy of the frame
    /// of the clause waits while the rest of that handled body runs, and
    /// runs again from the node (D-COPY-WAIT): the region has those nodes
    /// too.
    ///
    /// A run of the clause that maps to no node of the handled body (a run
    /// outside the handled body: an escape, W0313) gives no region: the
    /// weak form of stage R0k-d1. With no region the resume has no change
    /// and no free of the rest of the handled body, so the facts can only
    /// miss an error, and the program is in scope only if the `ir`
    /// pipeline rejects it (`clause::note_pending`, [`REST_NOT_FOUND`]).
    fn of(&self, h: HandlerId, c: BodyId) -> Option<HashSet<NodeId>> {
        let hb = self.handled(h)?;
        let body = self.body_nodes(hb);
        if self.starts(c, &body).is_none() {
            clause::note_pending(crate::factgen::Unsupported {
                group: crate::irbuild::scope::Group::A,
                reason: REST_NOT_FOUND.to_string(),
            });
            return None;
        }
        self.of_quiet(h, c)
    }

    /// [`Self::of`] with no note.
    fn of_quiet(&self, h: HandlerId, c: BodyId) -> Option<HashSet<NodeId>> {
        let hb = self.handled(h)?;
        let body = self.body_nodes(hb);
        let starts = self.starts(c, &body)?;
        let mut seen: HashSet<NodeId> = HashSet::new();
        self.walk(&starts, &body, &mut seen);
        // A call that performs more than once runs the clause of a later
        // operation at its `Ret` node. The code of the callee after that
        // operation has its changes at `Main` of the call.
        let late: HashSet<(BodyId, BlockId)> = starts
            .iter()
            .filter(|(_, with)| *with)
            .filter_map(|(n, _)| self.ix.rets.get(n).copied())
            .collect();
        if !late.is_empty() {
            let bodies: Vec<BodyId> = late.iter().map(|x| x.0).collect();
            seen.extend(
                self.ix
                    .nodes(&bodies)
                    .filter(|(k, n)| {
                        k.phase == Phase::Main
                            && k.at == super::nodes::TERM
                            && k.dest == NORMAL
                            && late.contains(&(k.body, k.block))
                            && body.contains(n)
                    })
                    .map(|(_, n)| *n),
            );
        }
        let ends = self.ends(h);
        seen.extend(ends.iter().copied());
        // The outer `multi` handlers whose clauses a node of the region runs.
        let mut done: HashSet<Option<HandlerId>> = HashSet::new();
        loop {
            let found: Vec<Option<HandlerId>> = seen
                .iter()
                .filter_map(|n| self.multi.get(n).copied())
                .filter(|m| !done.contains(m))
                .collect();
            let Some(m) = found.first().copied() else {
                break;
            };
            done.insert(m);
            let outer = match m {
                Some(hm) if hm == h => continue,
                Some(hm) => match self.handled(hm) {
                    Some(hbm) if inside(self.p, hb, hbm) => {
                        let mut b = self.body_nodes(hbm);
                        b.extend(self.ends(hm));
                        b
                    }
                    _ => continue,
                },
                None => self.component_nodes(splice_root(self.p, hb)),
            };
            let from: Vec<(NodeId, bool)> = ends.iter().map(|&n| (n, false)).collect();
            self.walk(&from, &outer, &mut seen);
            if let Some(hm) = m {
                seen.extend(self.ends(hm));
            }
        }
        Some(seen)
    }
}

/// Why the facts of a `resume` in a scope body of a clause are weak: another
/// run of the clause is in the region of the `resume` (plan stage R0z Z5).
pub const SCOPE_RESUME_AGAIN: &str =
    "a clause with a resume point in a scope body that runs again in the rest of its handled body (plan stage R0z Z5)";

/// Why the facts of a resume have no region: a run of the clause maps to
/// no node of the handled body (stage F17; pending from stage R0k-d1).
pub const REST_NOT_FOUND: &str =
    "a perform whose rest of the handled body the facts do not find (stage F17)";

/// What a change or a free of a place is for a parameter of a clause
/// ([`through_param`]).
enum Through {
    /// A change of this place of the parameter.
    Lend(PlaceId),
    /// A free of this place of the parameter.
    Free(PlaceId),
    /// The places do not overlap.
    None,
}

/// What a change (or with `free`, a free) of place `q` is for the
/// parameter root `pr` whose argument is place `a`.
///
/// - `q` is `a`: a change (a free) of the root of the parameter.
/// - `q` is above `a`: a free of the root of the parameter if `free`, or if
///   the steps from `q` to `a` cross an unstable step (the change can end
///   the place of the argument); else nothing (a change of a place above
///   through stable steps keeps the place).
/// - `q` is below `a`: a change (a free) of the place below the root of the
///   parameter with the steps of `q` after `a`.
fn through_param(facts: &mut FnFacts, pr: PlaceId, a: PlaceId, q: PlaceId, free: bool) -> Through {
    // A wildcard argument place (the places that a call gives, plan stage
    // F15) stands for each place at or below its base: the argument can be
    // below a changed place there, also through an unstable step, so a
    // change at or below the base frees the root of the parameter; a change
    // above the base is a change above the parameter.
    if let Some(b) = facts.wild_base(a).filter(|&b| b != a) {
        if at_or_below(facts, q, b) {
            return Through::Free(pr);
        }
        return match through_param(facts, pr, b, q, free) {
            Through::Free(_) => Through::Free(pr),
            _ => Through::None,
        };
    }
    let pa = facts.place(a).clone();
    let pq = facts.place(q).clone();
    if pa.root != pq.root {
        return Through::None;
    }
    let n = pa.steps.len().min(pq.steps.len());
    if pa.steps.get(..n) != pq.steps.get(..n) {
        return Through::None;
    }
    let kind = |x| {
        if free {
            Through::Free(x)
        } else {
            Through::Lend(x)
        }
    };
    if pq.steps.len() == pa.steps.len() {
        return kind(pr);
    }
    if pq.steps.len() < pa.steps.len() {
        let unstable = pa
            .steps
            .get(pq.steps.len()..)
            .is_some_and(|st| st.iter().any(|x| x.unstable));
        return if free || unstable {
            Through::Free(pr)
        } else {
            Through::None
        };
    }
    // `q` is below `a`: the steps of `q` after `a`, on the parameter root.
    let mut chain: Vec<PlaceId> = Vec::new();
    let mut at = Some(q);
    while let Some(x) = at {
        if x == a {
            break;
        }
        chain.push(x);
        at = facts.place(x).parent;
    }
    if at != Some(a) {
        return kind(facts.wildcard(pr));
    }
    let mut out = pr;
    for &x in chain.iter().rev() {
        let Some(step) = facts.place(x).steps.last().copied() else {
            continue;
        };
        let text = step_text(facts, x);
        out = facts.child(out, step, &text);
    }
    kind(out)
}
