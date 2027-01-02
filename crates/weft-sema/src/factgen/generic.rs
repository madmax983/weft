//! The parts `drops` and `holds` of the summary of a generic body
//! (`docs/ir.md` 5.20, 6.7; plan stage F20).
//!
//! A generic body does not know if a value of a type parameter is linear: a
//! caller can give a linear type there. The fact generator writes the facts
//! of the component of such a body with each type parameter linear
//! (`crate::props::GenericBody`). A variable that is linear only through a
//! type parameter has these type parameters in `VarInfo::generic`.
//! [`finish`] then asks two queries over the facts, with the rules of the
//! spec for a linear value (`spec/weft.dl`, W0601 and W0602):
//!
//! - `drops`: the value is live where its variable goes out of scope or gets
//!   a new value (`unconsumed`, `overwritten`): the body drops it, or a `Dead`
//!   or an overwrite ends a value that can still be there.
//! - `holds`: the value is live at a node that can abort, or that can resume
//!   a `multi` continuation more than once (`abort_unhandled`, W0503), or it
//!   moves into a task that a scope can cancel before it runs.
//!
//! - `relocates`: the body moves a value that a type argument can make `!Move`
//!   (W0604, hole hunt round 84);
//! - `forks`: a `fork` branch captures a value that a type argument can make
//!   nonportable (OL-NR-ptrfork).
//!
//! A linear value whose `on abort` comes from a type argument (a `Task<T>`
//! handle) that is live at a node that can abort gives `holds` too (OL-3a).
//!
//! The type parameters of each such variable go to the part. Then the
//! variable loses the flag `linear`: the body itself has no error for a
//! value that is linear only if a caller makes it so. A caller checks the
//! parts with the type arguments of its call (`crate::factgen::templates`):
//! a variable of the type argument in a part of the graph of its own
//! ([`held_across`]), a dropped value, a `fork` branch.
//!
//! [`item_values`] gives the same checks to a generic function item as a
//! value (RR9, V081).

use std::collections::{BTreeSet, HashMap, HashSet};

use weft_facts::{FnFacts, NodeId, VarId};

/// The type parameters that a generic body drops and holds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Found {
    /// The type parameters of the values that the body drops (part `drops`).
    pub drops: BTreeSet<u32>,
    /// The type parameters of the values that the body holds across a node
    /// that can abort or resume more than once (part `holds`).
    pub holds: BTreeSet<u32>,
    /// The type parameters of `holds` whose value goes away in an abort that
    /// a handler of the component catches (part `lost`).
    pub lost: BTreeSet<u32>,
    /// The type parameters of the values that a `fork` branch captures
    /// (part `forks`, OL-NR-ptrfork): a nonportable type argument is W0401
    /// at a call.
    pub forks: BTreeSet<u32>,
    /// The type parameters of the values that the body moves (part
    /// `relocates`, issue #54): a `!Move` type argument is W0604 at a call.
    pub relocates: BTreeSet<u32>,
    /// The part `Summary::copied`.
    pub copied: BTreeSet<u32>,
    /// The part `Summary::held_over`.
    pub held_over: BTreeSet<(u32, (u32, bool))>,
}

/// True if a body of component `comp` has a local whose type names a type
/// parameter: the component of a generic body.
pub fn is_generic(p: &weft_ir::Program, tys: &weft_ir::TyTable, comp: &[weft_ir::BodyId]) -> bool {
    comp.iter().any(|&b| {
        p.bodies
            .get(b.index())
            .is_some_and(|x| x.locals.iter().any(|d| tys.mentions_param(d.ty)))
    })
}

/// The parts `drops`, `holds` and `forks` of the facts `facts` of a generic body (see the
/// module comment).
///
/// Each variable that is linear only through a type parameter then loses the flags `linear`
/// and `has_on_abort`. `lost_at` has the nodes whose abort a handler of the
/// component or of a callee catches.
///
/// `result_moves` has the moves that end the value of a `handle` only for the
/// facts of a linear value: no code moves the value there. `run_at` has the
/// nodes that run a value of the interface, and `runs_only` the nodes that
/// resume more than once only through such a value.
pub fn finish(
    facts: &mut FnFacts,
    lost_at: &BTreeSet<NodeId>,
    result_moves: &BTreeSet<(VarId, NodeId)>,
    (run_at, runs_only): (&BTreeSet<(u32, bool, NodeId)>, &BTreeSet<NodeId>),
) -> Found {
    let mut out = Found::default();
    // A `fork` branch that captures a value that a type argument can make
    // nonportable.
    let forks: HashSet<_> = facts
        .tasks
        .iter()
        .enumerate()
        .filter(|(_, t)| t.kind == weft_facts::TaskKind::Fork)
        .map(|(i, _)| i)
        .collect();
    for &(t, v) in &facts.captures {
        if forks.contains(&t.index()) {
            if let Some(info) = facts.vars.get(v.index()) {
                out.forks.extend(info.generic.nonportable.iter().copied());
            }
        }
    }
    // A move of a value that a type argument can make `!Move`.
    for &(v, n) in &facts.moved_at {
        if result_moves.contains(&(v, n)) {
            continue;
        }
        if let Some(info) = facts.vars.get(v.index()) {
            out.relocates.extend(info.generic.immovable.iter().copied());
        }
    }
    // A spawned task that captures such a value stays on its worker (the rule
    // `pinned`): the task has one mode for each type argument (hole hunt
    // round 24).
    let pinned: BTreeSet<_> = facts
        .captures
        .iter()
        .filter(|(t, v)| {
            !forks.contains(&t.index())
                && facts
                    .vars
                    .get(v.index())
                    .is_some_and(|x| !x.generic.nonportable.is_empty())
                && !facts.opaque.contains(t)
        })
        .map(|&(t, _)| t)
        .collect();
    facts.opaque.extend(pinned);
    let wanted: Vec<VarId> = facts
        .vars
        .iter()
        .enumerate()
        .filter(|(_, v)| {
            v.flags.linear
                && (!v.generic.linear.is_empty()
                    || !v.generic.parts.is_empty()
                    || (v.flags.has_on_abort && !v.generic.on_abort.is_empty()))
        })
        .map(|(i, _)| VarId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect();
    if wanted.is_empty() {
        return out;
    }
    let n = facts.nodes.len();
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
    for &(a, b) in &facts.cfg_edge {
        if let Some(s) = succ.get_mut(a.index()) {
            s.push(b.index());
        }
    }
    let node_set = |rel: &[NodeId]| -> HashSet<usize> { rel.iter().map(|x| x.index()).collect() };
    let may_abort = node_set(&facts.may_abort);
    let caught: HashSet<usize> = lost_at.iter().map(|x| x.index()).collect();
    // A node that can resume more than once: `multi_at`, and the rules of
    // the spec over the clauses and the resumes.
    let mut multi = node_set(&facts.multi_at);
    // The nodes of `multi` that do so for each value of the interface.
    let mut own_multi = multi.clone();
    for n in runs_only {
        own_multi.remove(&n.index());
    }
    let clause_multi: HashSet<_> = facts.clause_multi.iter().copied().collect();
    let body_multi: HashSet<_> = facts.body_multi.iter().copied().collect();
    let once: HashSet<_> = facts.performs_once_at.iter().copied().collect();
    for &(p, c) in &facts.performs_at {
        if clause_multi.contains(&c) && !once.contains(&(p, c)) {
            own_multi.insert(p.index());
            multi.insert(p.index());
        }
    }
    for &(p, c) in &facts.resumes_at {
        if clause_multi.contains(&c) || body_multi.contains(&c) {
            own_multi.insert(p.index());
            multi.insert(p.index());
        }
    }
    let mut runs: HashMap<usize, Vec<(u32, bool)>> = HashMap::new();
    for &(i, capture, p) in run_at {
        runs.entry(p.index()).or_default().push((i, capture));
    }
    let spawns: HashSet<usize> = facts.spawned_at.iter().map(|(_, p)| p.index()).collect();
    for v in wanted {
        let pairs = |rel: &[(VarId, NodeId)]| -> HashSet<usize> {
            rel.iter()
                .filter(|(x, _)| *x == v)
                .map(|(_, p)| p.index())
                .collect()
        };
        let rebound = pairs(&facts.rebound_at);
        let empty = pairs(&facts.empty_at);
        let over = pairs(&facts.overwrites);
        let moved = pairs(&facts.moved_at);
        let rest = pairs(&facts.rest_linear);
        let ends_at = pairs(&facts.scope_end);
        let unwound = pairs(&facts.unwound_at);
        let spared = pairs(&facts.spared_at);
        let renews = pairs(&facts.renews_at);
        let ends_linear = |p: usize| moved.contains(&p) && !rest.contains(&p);
        // `live_linear` of the spec: the nodes where the value is live.
        let mut live = vec![false; n];
        let mut work: Vec<usize> = Vec::new();
        for &p in rebound.iter().filter(|p| !empty.contains(p)).chain(&over) {
            work.extend(succ.get(p).into_iter().flatten().copied());
        }
        let (mut dropped, mut held, mut held_abort, mut lost) = (false, false, false, false);
        let mut across: BTreeSet<(u32, bool)> = BTreeSet::new();
        let mut copied = false;
        while let Some(p) = work.pop() {
            if p >= n || std::mem::replace(&mut live[p], true) {
                continue;
            }
            // A node of `renews_at` consumes the value before its overwrite.
            if ends_at.contains(&p)
                || rebound.contains(&p)
                || (over.contains(&p) && !renews.contains(&p))
            {
                dropped = true;
            }
            if (may_abort.contains(&p) || multi.contains(&p))
                && !ends_linear(p)
                && !spared.contains(&p)
            {
                held = true;
                copied |= own_multi.contains(&p);
                held_abort |= may_abort.contains(&p);
                lost |= may_abort.contains(&p) && caught.contains(&p);
            }
            // A call can give the value of the interface to a callee, so the
            // node has no abort of its own here.
            if !ends_linear(p) && !spared.contains(&p) {
                across.extend(runs.get(&p).into_iter().flatten().copied());
            }
            if !ends_linear(p) && !unwound.contains(&p) {
                work.extend(succ.get(p).into_iter().flatten().copied());
            }
        }
        // A value that moves into a task: a scope can cancel the task before
        // it runs, and the closure of the task goes away with the value.
        if moved.iter().any(|p| spawns.contains(p)) {
            held = true;
        }
        let Some(info) = facts.vars.get_mut(v.index()) else {
            continue;
        };
        // A value that is linear with no type parameter: its `on abort`
        // comes from the type arguments of a caller (part `holds`), and
        // the body checks the rest itself. The parts of a type parameter
        // in it (`Generic::parts`) go away or stay with the value, so the
        // body drops or holds them too.
        let params = [
            &info.generic.linear,
            &info.generic.parts,
            &info.generic.on_abort,
        ];
        for &j in params.into_iter().flatten() {
            out.held_over.extend(across.iter().map(|&k| (j, k)));
            if copied {
                out.copied.insert(j);
            }
        }
        if info.generic.linear.is_empty() {
            if held_abort {
                out.holds.extend(info.generic.on_abort.iter().copied());
            }
            if lost {
                out.lost.extend(info.generic.on_abort.iter().copied());
                out.lost.extend(info.generic.parts.iter().copied());
            }
            if dropped {
                out.drops.extend(info.generic.parts.iter().copied());
            }
            if held {
                out.holds.extend(info.generic.parts.iter().copied());
            }
            continue;
        }
        if dropped {
            out.drops.extend(info.generic.linear.iter().copied());
        }
        if held {
            out.holds.extend(info.generic.linear.iter().copied());
        }
        if lost {
            out.lost.extend(info.generic.linear.iter().copied());
        }
        info.flags.linear = false;
        info.flags.has_on_abort = false;
    }
    out
}

/// The checks of each generic function item as a value in the bodies
/// `comp` (`docs/ir.md` 5.20, 5.35; RR9, V081; `check_item_value` of the
/// old lowering).
///
/// Code that the body does not follow can run the value, so the checks of
/// a call of the item with the type arguments of the value apply at the
/// value, in a part of the graph of its own (no other value is live there):
/// a type argument in the part `holds` of the summary of the item gets a
/// variable that is live across a node that can abort or resume more than
/// once, as the item can (W0602, W0503); a type argument in the part
/// `drops` gets a value that goes away (W0601); a type argument in the part
/// `forks` gets a value that a `fork` branch captures (W0401); a type argument
/// in the part `relocates` gets a value that moves (W0604). In a generic body these
/// variables are linear through a type parameter too, so [`finish`] finds
/// them. `names` gives the name of a type parameter of an item. Returns the nodes
/// whose abort the summary of the body does not have: a handler of the item
/// catches it (`Summary::lost`), or a value that the item runs has it
/// (`Summary::held_over`).
pub fn item_values(
    p: &weft_ir::Program,
    tys: &weft_ir::TyTable,
    sums: &crate::analysis::Summaries,
    comp: &[weft_ir::BodyId],
    names: &dyn Fn(weft_ir::FnId, u32) -> String,
    facts: &mut FnFacts,
) -> BTreeSet<NodeId> {
    use weft_ir::{Operand, StmtKind, TermKind};
    let mut found: Vec<(weft_ir::FnId, Vec<weft_ir::TyId>, weft_ir::Span)> = Vec::new();
    let mut add = |op: &Operand, at: weft_ir::Span| {
        if let Operand::Const(weft_ir::Const::Fn(f, targs)) = op {
            if !targs.is_empty() {
                found.push((*f, targs.clone(), at));
            }
        }
    };
    for &b in comp {
        let Some(body) = p.bodies.get(b.index()) else {
            continue;
        };
        for blk in &body.blocks {
            for s in &blk.stmts {
                if let StmtKind::Assign(_, rv) = &s.kind {
                    for op in crate::analysis::transfer::rvalue_operands(rv) {
                        add(op, s.origin.span);
                    }
                }
            }
            match &blk.term.kind {
                TermKind::Call { args, .. } | TermKind::Perform { args, .. } => {
                    for op in args {
                        add(op, blk.term.origin.span);
                    }
                }
                _ => {}
            }
        }
    }
    let mut lost_at = BTreeSet::new();
    for (f, targs, at) in found {
        let (Ok(sum), Some(decl)) = (sums.get(f), p.fns.get(f.index())) else {
            continue;
        };
        let parts = [&sum.holds, &sum.drops, &sum.forks, &sum.relocates];
        if parts.iter().all(|x| x.is_empty()) && sum.held_over.is_empty() {
            continue;
        }
        let item = decl
            .name
            .rsplit('.')
            .next()
            .unwrap_or(decl.name.as_str())
            .to_string();
        let span = weft_facts::Span {
            lo: at.lo,
            hi: at.hi,
        };
        // The code that runs the item can give it each function value.
        let over: BTreeSet<u32> = sum.held_over.iter().map(|x| x.0).collect();
        for &j in sum.holds.union(&over) {
            let Some(&t) = targs.get(j as usize) else {
                continue;
            };
            let mut how = held_how(sum, j);
            if over.contains(&j) {
                let multi = super::frames::has_multi_ops(tys);
                how.abort = true;
                how.multi |= multi;
                how.copied |= multi;
            }
            if how.abort || how.multi {
                let a = held_across(facts, tys, span, (names(f, j), &item), t, how);
                // The body does not say which values it gives the item, so a
                // caller of a generic body has the abort too (hole hunt
                // round 85).
                let caught = sum.lost.contains(&j) || over.contains(&j);
                lost_at.extend(a.filter(|_| caught));
            }
        }
        for &j in &sum.drops {
            let Some(&t) = targs.get(j as usize) else {
                continue;
            };
            dropped_value(facts, tys, span, &item, t);
        }
        for &j in &sum.forks {
            if let Some(&t) = targs.get(j as usize) {
                forked_value(facts, tys, span, &item, t);
            }
        }
        for &j in &sum.relocates {
            if let Some(&t) = targs.get(j as usize) {
                moved_value(facts, tys, span, &item, t);
            }
        }
    }
    lost_at
}

/// The callee `callee` moves a value of type `t` (the part `relocates`): a
/// `!Move` value keeps its address, so this is W0604. The value is not live
/// in the caller: the move has a part of the graph of its own.
pub(super) fn moved_value(
    facts: &mut FnFacts,
    tys: &weft_ir::TyTable,
    span: weft_facts::Span,
    callee: &str,
    t: weft_ir::TyId,
) {
    let immovable = crate::props::ir_props(tys, t).immovable;
    let generic = super::vars::generic_immovable(tys, t);
    if !immovable && generic.is_empty() {
        return;
    }
    let mut info = weft_facts::VarInfo::plain(
        format!("{{value that `{callee}` moves}}"),
        weft_facts::VarKind::Temp,
        span,
        tys.show(t),
    );
    info.flags.immovable = immovable;
    info.generic.immovable = generic;
    let v = facts.add_var(info);
    let b = facts.add_ir_node(span, callee, "moved", "");
    let m = facts.add_ir_node(span, "moved by the callee", "moved", "");
    facts.cfg_edge.push((b, m));
    facts.rebound_at.push((v, b));
    facts.moved_at.push((v, m));
}

/// A `fork` branch of the function item `item` captures a value of type `t`
/// (the part `forks`): the code that runs the item can give it a nonportable
/// value (W0401, issue #54). The type of a function value does not say what
/// the value captures, so a value that holds one can be nonportable.
fn forked_value(
    facts: &mut FnFacts,
    tys: &weft_ir::TyTable,
    span: weft_facts::Span,
    item: &str,
    t: weft_ir::TyId,
) {
    let nonportable =
        crate::props::ir_props(tys, t).nonportable || crate::props::ir_has_fns(tys, t);
    let generic = super::vars::generic_nonportable(tys, t);
    if !nonportable && generic.is_empty() {
        return;
    }
    let mut info = weft_facts::VarInfo::plain(
        format!("{{value that `{item}` forks with}}"),
        weft_facts::VarKind::Temp,
        span,
        tys.show(t),
    );
    info.flags.nonportable = nonportable;
    info.generic.nonportable = generic;
    let v = facts.add_var(info);
    let task = facts.add_task(weft_facts::TaskKind::Fork, span);
    facts.captures.push((task, v));
}

/// How a callee with summary `sum` holds a value of its type parameter `j`,
/// of the part `holds`: across an abort, and across a node that can resume
/// more than once. An abort that a handler of the callee catches ends the
/// value too (`Summary::lost`).
pub(super) fn held_how(sum: &crate::analysis::Summary, j: u32) -> HeldHow {
    HeldHow {
        abort: sum.can_abort() || !sum.performs.is_empty() || sum.lost.contains(&j),
        multi: sum.multi || sum.unknown_multi,
        copied: sum.copied.contains(&j) || sum.unknown_multi,
    }
}

/// How a callee holds a value (`held_how`).
#[derive(Clone, Copy, Debug, Default)]
pub struct HeldHow {
    /// A node of the callee can abort.
    pub abort: bool,
    /// A node of the callee can resume more than once.
    pub multi: bool,
    /// The callee holds the value at such a node (`Summary::copied`): a value
    /// that is not linear counts only then.
    pub copied: bool,
}

/// A variable of a value of type `t`, if the value can be linear (also
/// through a type parameter of a generic body).
pub(super) fn linear_var(
    facts: &mut FnFacts,
    tys: &weft_ir::TyTable,
    span: weft_facts::Span,
    name: String,
    kind: weft_facts::VarKind,
    t: weft_ir::TyId,
) -> Option<VarId> {
    let props = crate::props::ir_props(tys, t);
    let (linear, generic) =
        super::vars::generic_linear(tys, t, crate::props::ir_strict_linear(tys, t));
    if !linear {
        return None;
    }
    let mut info = weft_facts::VarInfo::plain(name, kind, span, tys.show(t));
    info.flags.linear = true;
    info.flags.has_on_abort = props.on_abort;
    info.flags.once = props.once;
    info.flags.nonportable = props.nonportable;
    if props.on_abort && generic.is_empty() {
        info.generic.on_abort = super::vars::generic_abort(tys, t);
    }
    info.generic.nonportable = super::vars::generic_nonportable(tys, t);
    info.generic.linear = generic;
    info.generic.parts = super::vars::generic_parts(tys, t);
    Some(facts.add_var(info))
}

/// A variable of a value of type `t` that a callee holds and that an
/// argument gives (follow-up F20.2): a linear value ([`linear_var`]) if the
/// argument can hold one (`linear`; `None` holds none), or a value that is
/// not `many` (W0503 across a `multi` node): a `once` type (`Rc`, `Task`),
/// or a `!Move` value (a resume copies it).
pub(super) fn held_var(
    facts: &mut FnFacts,
    tys: &weft_ir::TyTable,
    span: weft_facts::Span,
    (name, linear): (String, bool),
    t: weft_ir::TyId,
) -> Option<VarId> {
    if linear {
        if let Some(v) = linear_var(facts, tys, span, name.clone(), weft_facts::VarKind::Temp, t) {
            return Some(v);
        }
    }
    let props = crate::props::ir_props(tys, t);
    if !props.once && !props.immovable {
        return None;
    }
    let mut info = weft_facts::VarInfo::plain(name, weft_facts::VarKind::Temp, span, tys.show(t));
    info.flags.once = true;
    info.flags.nonportable = props.nonportable;
    Some(facts.add_var(info))
}

/// A value of type `t` that a callee holds across a node of its own.
///
/// The node can abort (`abort`) or resume more than once (`multi`), and it is in a
/// part of the graph of its own: a variable named `name.0` binds, the node of the
/// callee `name.1` comes, and the callee gives the value back (W0602, W0503 of the
/// variable; `hold_generic` of the old lowering). Returns the node of the callee,
/// if the value has a variable.
pub fn held_across(
    facts: &mut FnFacts,
    tys: &weft_ir::TyTable,
    span: weft_facts::Span,
    name: (String, &str),
    t: weft_ir::TyId,
    how: HeldHow,
) -> Option<NodeId> {
    let temp = weft_facts::VarKind::Temp;
    let v = if how.copied {
        // Each resume runs with a copy of the value, so a `!Move` value has
        // W0503 too (hole hunt round 84).
        held_var(facts, tys, span, (name.0, true), t)
    } else {
        linear_var(facts, tys, span, name.0, temp, t)
    };
    let a = held_node(facts, span, v?, name.1);
    if how.abort {
        facts.may_abort.push(a);
    }
    if how.multi || how.copied {
        facts.multi_at.push(a);
    }
    Some(a)
}

/// The part of the graph of its own of a value of variable `v` that the
/// callee `callee` holds: the variable binds, the node of the callee comes,
/// and the callee gives the value back. Returns the node of the callee: the
/// caller gives it the abort and the `multi` of the callee.
pub(super) fn held_node(
    facts: &mut FnFacts,
    span: weft_facts::Span,
    v: VarId,
    callee: &str,
) -> NodeId {
    let b = facts.add_ir_node(span, "held by the callee", "held", "");
    let a = facts.add_ir_node(span, callee, "held", "");
    let r = facts.add_ir_node(span, "given back by the callee", "held", "");
    facts.cfg_edge.push((b, a));
    facts.cfg_edge.push((a, r));
    facts.rebound_at.push((v, b));
    facts.uses.push((v, r));
    facts.moved_at.push((v, r));
    a
}

/// Gives each node `a` of a held value the abort and the `multi` of its
/// call node `main` (each pair `(a, main)` of `like`, follow-up F20.2).
///
/// The facts of `main` are complete only after the clauses of the local
/// handlers (`super::handlers::project`). A node that can resume more than
/// once is a node of `multi_at`, or a perform or a resume of a capability
/// whose clause or handled body is `multi` (the rules of the spec).
pub fn copy_held(facts: &mut FnFacts, like: &[(NodeId, NodeId)]) {
    if like.is_empty() {
        return;
    }
    let caps = |rel: &[(NodeId, weft_facts::CapId)], m: NodeId| -> Vec<weft_facts::CapId> {
        rel.iter()
            .filter(|(x, _)| *x == m)
            .map(|(_, c)| *c)
            .collect()
    };
    for &(a, main) in like {
        if facts.may_abort.contains(&main) && !facts.may_abort.contains(&a) {
            facts.may_abort.push(a);
        }
        let performs = caps(&facts.performs_at, main);
        let resumes = caps(&facts.resumes_at, main);
        let multi = facts.multi_at.contains(&main)
            || performs.iter().any(|c| {
                facts.clause_multi.contains(c) && !facts.performs_once_at.contains(&(main, *c))
            })
            || resumes
                .iter()
                .any(|c| facts.clause_multi.contains(c) || facts.body_multi.contains(c));
        if multi {
            facts.multi_at.push(a);
        }
    }
}

/// A value of type `t` that the function item `item` drops, in a part of
/// the graph of its own (W0601 of the variable).
fn dropped_value(
    facts: &mut FnFacts,
    tys: &weft_ir::TyTable,
    span: weft_facts::Span,
    item: &str,
    t: weft_ir::TyId,
) {
    let Some(v) = linear_var(
        facts,
        tys,
        span,
        item.to_string(),
        weft_facts::VarKind::Dropped,
        t,
    ) else {
        return;
    };
    let b = facts.add_ir_node(span, item, "dropped", "");
    let d = facts.add_ir_node(span, "drop", "dropped", "");
    facts.cfg_edge.push((b, d));
    facts.rebound_at.push((v, b));
    facts.scope_end.push((v, d));
}
