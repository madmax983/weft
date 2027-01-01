//! Frames in the facts (`docs/ir.md` 6.5): the abort destinations of each
//! node.
//!
//! Each terminator that can abort has a set of destinations ([`Dest`]):
//!
//! - past the function ([`Dest::Past`]): an abort that no local handler of
//!   the component stops;
//! - a local handler ([`Dest::Handler`]): the handler of a `handle` of the
//!   component. With `value`, a clause of the handler ends with no `resume`,
//!   and its value binds to the destination of the `handle` before the
//!   frames unwind (the `AbortValue` phase).
//!
//! The rules of `docs/ir.md` 6.5 ([`destinations`]):
//!
//! - a `Call` of a function item aborts as its summary says: an effect
//!   through the capability of a caller goes to the handler of the effect in
//!   the capability environment of the call; a failure of the runtime
//!   (`raises`) goes to the `Fail` handler of that environment; an `assert`
//!   goes past the function. A call whose summary cannot abort has no
//!   destination: the fact generator does not emit its abort edge.
//! - A `Call` of a function value aborts past the function, through the
//!   `Fail` handler of the capability environment of the call, and to the
//!   handler there of each effect that the value can perform (plan stage
//!   F17.2: a function item or a parameter runs with the handlers of the
//!   call).
//! - `Join` and `Fork` abort past the function when the task is cancelled.
//!   A child failure is `Fail.fail` through the capability environment at
//!   the node: to the local `Fail` handler (its clause cannot resume, W0504,
//!   so it gives a value), or past the function. `ScopeWait` is the same,
//!   with the environment of the `Scope` site.
//! - A terminator in a scope body that can wait (`sleep`, a `join`, a call of
//!   code that can wait) stops when a task of the scope fails: it aborts to
//!   the `Fail` handler of the `Scope` site too.
//! - `Assert`, `Scope`, a `perform` through the capability of a caller and
//!   a `resume` abort past the function. A `perform` through the capability
//!   of a local handler aborts to that handler.
//!
//! The node table (`super::nodes::NodeTable`) makes one copy of each cleanup
//! block for each destination that reaches it ([`super::nodes::NodeKey::dest`]),
//! and the abort phases of each terminator for each of its destinations.
//!
//! Plan stage F7 makes the destinations. Stage F14 joins the cleanup chain of
//! a handled body to its site ([`Frames::of_bodies`]: a `handle` aborts where
//! its handled body aborts past its handler), and gives the node that runs
//! a clause the aborts of the clause past its handler. Stage F15 keeps the
//! abort to a local handler only if a clause that the node runs can end with
//! no `resume` (`clause::lands`); [`clause_handlers`] gives the handlers
//! whose clauses a node runs. Until then a capability of a closure
//! environment counts as one of a caller. Stage F18: a `scope` aborts where
//! its scope body aborts, and past the function.

use std::collections::BTreeMap;

use weft_ir::{
    BlockId, BodyId, BodyKind, Callee, CapArgs, CapEnvId, CapOperand, HandlerId, Program, TermKind,
    TyTable,
};

use super::nodes::PAST;
use crate::analysis::clause;
use crate::analysis::summary::{Abort, CapIface};
use crate::analysis::Summaries;

/// The identity of the effect of a failure (`Fail`).
pub const FAIL: &str = "Fail";

/// The destination id of the first handler: the id of handler `h` is
/// `FIRST_HANDLER + h`.
pub const FIRST_HANDLER: u32 = 2;

/// An abort destination (`docs/ir.md` 6.5).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Dest {
    /// Past the function: no local handler stops the abort.
    Past,
    /// A local handler.
    Handler {
        /// The handler.
        handler: HandlerId,
        /// A clause ends with no `resume`: its value binds to the destination
        /// of the `handle` (the `AbortValue` phase).
        value: bool,
    },
}

impl Dest {
    /// The id of the destination in [`super::nodes::NodeKey::dest`].
    pub const fn id(self) -> u32 {
        match self {
            Self::Past => PAST,
            Self::Handler { handler, .. } => FIRST_HANDLER.saturating_add(handler.0),
        }
    }

    /// True if the abort binds the value of a clause before the frames
    /// unwind.
    pub const fn value(self) -> bool {
        match self {
            Self::Past => false,
            Self::Handler { value, .. } => value,
        }
    }
}

/// True if the program declares an operation that is `multi`.
pub fn has_multi_ops(tys: &TyTable) -> bool {
    tys.effects().iter().any(|e| e.ops.iter().any(|o| o.multi))
}

thread_local! {
    /// The run nodes of clauses (and of the bodies inside clauses) whose
    /// function values can resume more than once, that an earlier run of
    /// the analysis of the program found (`clause::Handlers::dyn_rows`,
    /// plan stage R0z Z7). While a [`ClauseDynRows`] is live, they are rows
    /// of their clauses before the analysis ([`clause_rows`],
    /// [`row_multi_nodes`]).
    static CLAUSE_DYN_ROWS: std::cell::RefCell<std::collections::BTreeSet<(BodyId, BlockId)>> =
        const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
    /// The run nodes of clauses that the analysis found as rows, and that
    /// are not in [`CLAUSE_DYN_ROWS`] ([`note_clause_dyn_row`]).
    static CLAUSE_DYN_FOUND: std::cell::RefCell<std::collections::BTreeSet<(BodyId, BlockId)>> =
        const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
    /// The nodes of [`CLAUSE_DYN_FOUND`] that stay pending
    /// ([`refuse_clause_dyn_row`]).
    static CLAUSE_DYN_REFUSED: std::cell::RefCell<std::collections::BTreeSet<(BodyId, BlockId)>> =
        const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
}

/// While a value of this type is live, the run nodes of
/// [`ClauseDynRows::add`] are rows of their clauses (plan stage R0z Z7).
///
/// The analysis finds a run of a function value that can resume more than
/// once in a clause (`clause::Handlers::dyn_rows`) only after the facts of
/// the nodes that run the clause have their re-entry edges. So the fact
/// generator runs the analysis of the program again with such a node as a
/// row of its clause (`super::emit_each`): the node that runs the clause
/// gets the re-entry of stage R0k-c2.
#[derive(Debug)]
pub struct ClauseDynRows {
    old: std::collections::BTreeSet<(BodyId, BlockId)>,
    found: std::collections::BTreeSet<(BodyId, BlockId)>,
    refused: std::collections::BTreeSet<(BodyId, BlockId)>,
}

impl ClauseDynRows {
    /// Starts with no such node.
    pub fn enter() -> Self {
        let old = CLAUSE_DYN_ROWS.with(|c| c.replace(std::collections::BTreeSet::new()));
        let found = CLAUSE_DYN_FOUND.with(|c| c.replace(std::collections::BTreeSet::new()));
        let refused = CLAUSE_DYN_REFUSED.with(|c| c.replace(std::collections::BTreeSet::new()));
        Self {
            old,
            found,
            refused,
        }
    }

    /// Adds the nodes `rows`. Returns true if one of them is new.
    pub fn add(&self, rows: &std::collections::BTreeSet<(BodyId, BlockId)>) -> bool {
        CLAUSE_DYN_ROWS.with(|c| {
            let mut c = c.borrow_mut();
            let n = c.len();
            c.extend(rows.iter().copied());
            c.len() > n
        })
    }
}

impl Drop for ClauseDynRows {
    fn drop(&mut self) {
        let old = std::mem::take(&mut self.old);
        let found = std::mem::take(&mut self.found);
        let refused = std::mem::take(&mut self.refused);
        CLAUSE_DYN_ROWS.with(|c| c.replace(old));
        CLAUSE_DYN_FOUND.with(|c| c.replace(found));
        CLAUSE_DYN_REFUSED.with(|c| c.replace(refused));
    }
}

thread_local! {
    /// The local handlers that a function value of a run node reaches, that
    /// an earlier run of the analysis of the program found (plan stage R0z
    /// O97B, part 2): `(body, block, handler)`. While a [`ValueDests`] is
    /// live, [`reach`] gives them as destinations of the terminator of the
    /// block.
    static VALUE_DESTS: std::cell::RefCell<std::collections::BTreeSet<(BodyId, BlockId, HandlerId)>> =
        const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
    /// The triples that the analysis found and that are not in
    /// [`VALUE_DESTS`] ([`note_value_dest`]).
    static VALUE_FOUND: std::cell::RefCell<std::collections::BTreeSet<(BodyId, BlockId, HandlerId)>> =
        const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
}

thread_local! {
    /// The function items that only code of the program can call, while a
    /// [`ClosedFns`] is live. Each other function (a function of a library,
    /// a copy) can get each value from code outside the program.
    static CLOSED_FNS: std::cell::RefCell<std::collections::BTreeSet<weft_ir::FnId>> =
        const { std::cell::RefCell::new(std::collections::BTreeSet::new()) };
}

/// While a value of this type is live, [`param_row_ops`] knows which
/// function items only code of the program can call (plan stage R0z O97B,
/// class U1). With no live value, no function is closed.
#[derive(Debug)]
pub struct ClosedFns {
    old: std::collections::BTreeSet<weft_ir::FnId>,
}

impl ClosedFns {
    /// Starts with the function items `closed`.
    pub fn enter(closed: std::collections::BTreeSet<weft_ir::FnId>) -> Self {
        let old = CLOSED_FNS.with(|c| c.replace(closed));
        Self { old }
    }
}

impl Drop for ClosedFns {
    fn drop(&mut self) {
        let old = std::mem::take(&mut self.old);
        CLOSED_FNS.with(|c| c.replace(old));
    }
}

/// While a value of this type is live, the triples of [`ValueDests::add`]
/// are destinations of their run nodes (plan stage R0z O97B, part 2).
///
/// A callee that runs a function value of the node performs the effects of
/// the value that it does not serve itself to the handlers of the node
/// (`Run::handled`). The analysis knows the values of a node only when it
/// runs, after the frames, the landing edges and the cycles exist. So the
/// fact generator runs the analysis of the program again with the new
/// destinations (`super::infer_rows`), as for the rows of a clause
/// ([`ClauseDynRows`]).
#[derive(Debug)]
pub struct ValueDests {
    old: std::collections::BTreeSet<(BodyId, BlockId, HandlerId)>,
    found: std::collections::BTreeSet<(BodyId, BlockId, HandlerId)>,
}

impl ValueDests {
    /// Starts with no such destination.
    pub fn enter() -> Self {
        let old = VALUE_DESTS.with(|c| c.replace(std::collections::BTreeSet::new()));
        let found = VALUE_FOUND.with(|c| c.replace(std::collections::BTreeSet::new()));
        Self { old, found }
    }

    /// Adds the triples `ds`. Returns true if one of them is new.
    pub fn add(&self, ds: &std::collections::BTreeSet<(BodyId, BlockId, HandlerId)>) -> bool {
        VALUE_DESTS.with(|c| {
            let mut c = c.borrow_mut();
            let n = c.len();
            c.extend(ds.iter().copied());
            c.len() > n
        })
    }
}

impl Drop for ValueDests {
    fn drop(&mut self) {
        let old = std::mem::take(&mut self.old);
        let found = std::mem::take(&mut self.found);
        VALUE_DESTS.with(|c| c.replace(old));
        VALUE_FOUND.with(|c| c.replace(found));
    }
}

/// Notes a value destination (plan stage R0z O97B, part 2).
///
/// A function value of the run node at block `block` of body `body`
/// performs to local handler `h`. A triple that is not a destination yet goes to [`take_value_found`].
pub fn note_value_dest(body: BodyId, block: BlockId, h: HandlerId) {
    let known = VALUE_DESTS.with(|c| c.borrow().contains(&(body, block, h)));
    if !known {
        VALUE_FOUND.with(|c| {
            c.borrow_mut().insert((body, block, h));
        });
    }
}

/// The triples of [`note_value_dest`] since the last call.
pub fn take_value_found() -> std::collections::BTreeSet<(BodyId, BlockId, HandlerId)> {
    VALUE_FOUND.with(|c| std::mem::take(&mut *c.borrow_mut()))
}

/// True if handler `h` is a destination of the run node at block `block`
/// of body `body` that an earlier run of the analysis found ([`ValueDests`]).
pub fn value_dest(body: BodyId, block: BlockId, h: HandlerId) -> bool {
    VALUE_DESTS.with(|c| c.borrow().contains(&(body, block, h)))
}

/// The handlers of [`ValueDests`] for terminator `t` of body `body`.
fn value_dests_of(p: &Program, body: BodyId, t: &TermKind) -> Vec<HandlerId> {
    VALUE_DESTS.with(|c| {
        let c = c.borrow();
        if c.is_empty() {
            return Vec::new();
        }
        let Some(b) = p.body(body) else {
            return Vec::new();
        };
        // The block of the terminator: the same value in the program, else
        // an equal terminator (each one counts: one more clause run is
        // sound).
        let blocks: Vec<BlockId> = match b
            .blocks
            .iter()
            .position(|blk| std::ptr::eq(&raw const blk.term.kind, t))
        {
            Some(i) => vec![BlockId(u32::try_from(i).unwrap_or(u32::MAX))],
            None => b
                .blocks
                .iter()
                .enumerate()
                .filter(|(_, blk)| blk.term.kind == *t)
                .map(|(i, _)| BlockId(u32::try_from(i).unwrap_or(u32::MAX)))
                .collect(),
        };
        c.iter()
            .filter(|(x, k, _)| *x == body && blocks.contains(k))
            .map(|(_, _, h)| *h)
            .collect()
    })
}

/// True if block `block` of body `body` is a row of its clause that an
/// earlier run of the analysis found ([`ClauseDynRows`]).
pub fn clause_dyn_row(body: BodyId, block: BlockId) -> bool {
    CLAUSE_DYN_ROWS.with(|c| c.borrow().contains(&(body, block)))
}

/// Notes a run node of a clause whose function values can resume more than
/// once, and that is not a row of the clause before the analysis (plan
/// stage R0z Z7): [`take_clause_dyn_found`] gives it.
pub fn note_clause_dyn_row(body: BodyId, block: BlockId) {
    CLAUSE_DYN_FOUND.with(|c| {
        c.borrow_mut().insert((body, block));
    });
}

/// Notes that the run node at block `block` of body `body` stays pending
/// (plan stage R0z Z7, review round 3: the environment of its value can hold
/// references): [`take_clause_dyn_found`] leaves it out.
pub fn refuse_clause_dyn_row(body: BodyId, block: BlockId) {
    CLAUSE_DYN_REFUSED.with(|c| {
        c.borrow_mut().insert((body, block));
    });
}

/// True if a run of the analysis noted block `block` of body `body` with
/// [`note_clause_dyn_row`] since the last [`take_clause_dyn_found`].
pub fn clause_dyn_found(body: BodyId, block: BlockId) -> bool {
    CLAUSE_DYN_FOUND.with(|c| c.borrow().contains(&(body, block)))
}

/// The nodes of [`note_clause_dyn_row`] since the last call, which clears
/// them.
pub fn take_clause_dyn_found() -> std::collections::BTreeSet<(BodyId, BlockId)> {
    let refused = CLAUSE_DYN_REFUSED.with(|c| c.borrow().clone());
    let mut found = CLAUSE_DYN_FOUND.with(|c| std::mem::take(&mut *c.borrow_mut()));
    found.retain(|k| !refused.contains(k));
    found
}

/// True if terminator `t` of body `body` can wait at a `multi` operation of
/// a handler of a caller (OL-R2a, plan stage F16).
///
/// The handler can resume it more than once: then the code after it runs
/// again, up to the `Return` of the body, from a copy of the frames of the
/// body (the re-entry edges of `docs/ir.md` 6.5).
///
/// It is a `perform` of a `multi` operation through the row; a call of a
/// function whose summary performs a `multi` operation through the row that
/// no local handler handles, or that can resume more than once for another
/// reason; a call of a function value whose type states a row with a
/// `multi` operation. The analysis adds the run nodes whose function values
/// can resume more than once (`clause::Handlers::dyn_rows`).
/// Only in a program that declares a `multi` operation and a handler (a
/// program with no handler, group D off, has no `resume`).
pub fn row_multi(p: &Program, tys: &TyTable, sums: &Summaries, body: BodyId, t: &TermKind) -> bool {
    // A program with no handler cannot resume a continuation more than once.
    if p.handlers.is_empty() || !has_multi_ops(tys) {
        return false;
    }
    // A node that runs a clause that can wait at a `multi` operation of a
    // caller before its first `resume` waits there too (stage R0k-c2): a
    // later `resume` runs the rest of the clause again, then the code after
    // the node.
    own_row_multi(p, tys, sums, body, t) || runs_row_clause(p, tys, sums, body, t)
}

/// [`row_multi`] with no clause that the node runs.
fn own_row_multi(p: &Program, tys: &TyTable, sums: &Summaries, body: BodyId, t: &TermKind) -> bool {
    let multi_effect = |id: &str| {
        tys.effects()
            .iter()
            .any(|e| e.identity == id && e.ops.iter().any(|o| o.multi))
    };
    match t {
        TermKind::Perform {
            cap: CapOperand::Row(e),
            op,
            ..
        } => tys
            .effects()
            .get(e.index())
            .and_then(|d| d.ops.get(op.index()))
            .is_some_and(|o| o.multi),
        TermKind::Perform {
            cap: CapOperand::Local(place),
            op,
            ..
        } => captured_multi(p, tys, body, (place, *op)),

        TermKind::Call {
            callee: Callee::Fn(f, _),
            caps,
            ..
        } => {
            let env = match caps {
                CapArgs::Lexical(e) => Some(*e),
                CapArgs::Root => None,
            };
            // An effect that a local handler with no clause for an operation
            // passes on to a caller goes past the function too (stage R0d,
            // `clause::serving_all`).
            let past = |effect: &str| {
                env.is_none_or(|e| match resolve(p, tys, e, effect, true) {
                    Dest::Past => true,
                    Dest::Handler { handler, .. } => clause::serving_all(p, tys, handler).1,
                })
            };
            match sums.get(*f) {
                Ok(s) => {
                    let mut multi_ops = s
                        .performs
                        .iter()
                        .filter(|pf| multi_effect(&pf.effect))
                        .peekable();
                    let explained = multi_ops.peek().is_some();
                    let by_row = s.performs.iter().any(|pf| {
                        matches!(pf.cap, CapIface::Row)
                            && multi_effect(&pf.effect)
                            && past(&pf.effect)
                    });
                    by_row || (s.multi && !explained)
                }
                Err(_) => true,
            }
        }
        TermKind::Call {
            callee: Callee::Value(f),
            ..
        } => {
            let ty = p.body(body).and_then(|b| match f {
                weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) if q.proj.is_empty() => {
                    b.local(q.local).map(|d| d.ty)
                }
                _ => None,
            });
            // A value with no stated row, or that runs a function value of
            // its own: the analysis finds the summaries that it applies
            // (`clause::Handlers::dyn_rows`).
            match ty.and_then(|t| tys.try_get(t)) {
                Some(weft_ir::Ty::Fn(fty)) => fty.row.as_ref().is_some_and(|row| {
                    row.iter().any(|e| {
                        tys.effects()
                            .get(e.index())
                            .is_some_and(|d| d.ops.iter().any(|o| o.multi))
                    })
                }),
                _ => false,
            }
        }
        _ => false,
    }
}

/// True if a perform of operation `op` in body `body` through the captured
/// capability in `place` runs a clause of a handler outside the closure that
/// can resume more than once.
fn captured_multi(
    p: &Program,
    tys: &TyTable,
    body: BodyId,
    (place, op): (&weft_ir::Place, weft_ir::OpIdx),
) -> bool {
    let Some((c, _)) = super::alpha::unit_closure(p, body).and_then(|cb| p.closure_of(cb)) else {
        return false;
    };
    clause::captured_cap(p, tys, body, place)
        .map(|(k, _)| k)
        .or_else(|| clause::passes_to_capture(p, body, place, op).map(|(k, _)| k))
        .and_then(|k| clause::capture_handler(p, c, k))
        .and_then(|h| clause::serving(p, h, op))
        .is_some_and(|h| clause::multi_twice(p, h))
}

/// The blocks of closure body `body` whose terminator performs through a
/// captured capability whose handler can resume more than once (hole
/// C1-H4, follow-up C1.3).
///
/// The clause runs where a caller runs the closure, and a second resume
/// runs the code of the closure after the perform again. The blocks after
/// such a node are in a cycle for the runs of the values of the interface
/// (`Run::many`: the caller runs them again), but they get no re-entry edge:
/// the copy of the frames gives a value that the closure moved a new copy.
pub fn captured_multi_nodes(p: &Program, tys: &TyTable, body: BodyId) -> Vec<BlockId> {
    // A handled body or a clause inside the closure body performs through
    // the environment of the closure too (stage R0d).
    let Some((c, _)) = super::alpha::unit_closure(p, body).and_then(|cb| p.closure_of(cb)) else {
        return Vec::new();
    };
    let Some(b) = p.body(body) else {
        return Vec::new();
    };
    b.blocks
        .iter()
        .enumerate()
        .filter(|(_, blk)| !blk.cleanup)
        .filter(|(_, blk)| match &blk.term.kind {
            TermKind::Perform {
                cap: CapOperand::Local(place),
                op,
                ..
            } => captured_multi(p, tys, body, (place, *op)),
            // A run of a function value, if a closure that the closure body
            // made captures a capability of a `multi` handler of the closure
            // again (stage R0d): the value can be that closure.
            TermKind::Call {
                callee: Callee::Value(_),
                ..
            } if recaptures_multi(p, tys, c) => true,
            // A call in the handled body of a handler of the closure that
            // passes an operation on out of the closure, to a capture of a
            // `multi` handler (stage R0d): the callee can perform it.
            TermKind::Call { .. } => passes_out_multi(p, tys, c, body),
            _ => false,
        })
        .map(|(i, _)| BlockId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect()
}

/// True if a run of a value in body `body` can perform a `multi` operation of
/// a handler outside the closure of the body, through a captured capability.
///
/// The value is a closure that captures the capability again, or the run is in
/// the handled body of a handler of the closure that passes the operation on
/// ([`captured_multi_nodes`]).
pub fn captures_multi_again(p: &Program, tys: &TyTable, body: BodyId) -> bool {
    super::alpha::unit_closure(p, body)
        .and_then(|cb| p.closure_of(cb))
        .is_some_and(|(c, _)| recaptures_multi(p, tys, c) || passes_out_multi(p, tys, c, body))
}

/// True if body `body` of closure `c` is inside the handled body of a
/// handler of the closure that passes an operation on out of the closure
/// to a capture whose handler (or a handler that serves an operation that it
/// passes on) can resume more than once (stage R0d).
fn passes_out_multi(p: &Program, tys: &TyTable, c: weft_ir::ClosureId, body: BodyId) -> bool {
    let Some(cb) = p.closures.get(c.index()).map(|d| d.body) else {
        return false;
    };
    p.handlers.iter().enumerate().any(|(i, d)| {
        let h = HandlerId(u32::try_from(i).unwrap_or(u32::MAX));
        super::alpha::unit_root(p, d.handled) == cb
            && clause::inside(p, body, d.handled)
            && clause::serving_paths(p, tys, h).iter().any(|s| match *s {
                clause::Served::Capture(x, k) if x == cb => clause::capture_handler(p, c, k)
                    .is_some_and(|ch| {
                        clause::serving_all(p, tys, ch)
                            .0
                            .iter()
                            .any(|&y| clause::multi_twice(p, y))
                    }),
                _ => false,
            })
    })
}

/// True if a closure that the body of closure `c` (or a body inside it)
/// makes captures a `Cap` capture of `c` again whose handler, or a handler
/// that serves an operation that it passes on, can resume more than once
/// (stage R0d).
fn recaptures_multi(p: &Program, tys: &TyTable, c: weft_ir::ClosureId) -> bool {
    let Some(cb) = p.closures.get(c.index()).map(|d| d.body) else {
        return false;
    };
    p.closures.iter().any(|d| {
        super::alpha::unit_root(p, d.maker) == cb
            && d.captures.iter().any(|cap| {
                cap.mode == weft_ir::CaptureMode::Cap
                    && super::alpha::env_capture(p, d.maker, &cap.source)
                        .filter(|(oc, _, m)| *oc == c && *m == weft_ir::CaptureMode::Cap)
                        .and_then(|(_, k, _)| clause::capture_handler(p, c, k))
                        .is_some_and(|h| {
                            clause::serving_all(p, tys, h)
                                .0
                                .iter()
                                .any(|&x| clause::multi_twice(p, x))
                        })
            })
    })
}

/// Where the nodes of a clause can wait at a `multi` operation of a handler
/// of a caller (stage R0k-c2, [`clause_rows`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct ClauseRows {
    /// Such a node runs before the first `resume` of the clause (the
    /// `pre` part): the node that runs the clause waits there too.
    pub pre: bool,
    /// Such a node runs after a `resume` of the clause (the `post` part,
    /// at `Post` of the `handle`).
    pub post: bool,
}

/// The most levels of clauses inside clauses that [`clause_rows`] reads.
/// A deeper level counts as a row in both parts (a conservative result).
const CLAUSE_ROW_DEPTH: usize = 8;

thread_local! {
    /// The levels of [`clause_rows`] that run now.
    static CLAUSE_ROW_LEVEL: std::cell::Cell<usize> = const { std::cell::Cell::new(0) };
}

/// The rows of clause body `cb` (stage R0k-c2), and where they run.
///
/// A row is a node of the clause, or of a body that splices into it, that
/// can wait at a `multi` operation of a handler of a caller ([`row_multi`]).
/// It runs before or after the first `resume` of the clause. A node of a
/// body that splices into the clause runs where the block of the clause
/// that runs that body runs.
pub fn clause_rows(p: &Program, tys: &TyTable, sums: &Summaries, cb: BodyId) -> ClauseRows {
    let level = CLAUSE_ROW_LEVEL.with(std::cell::Cell::get);
    if level >= CLAUSE_ROW_DEPTH {
        return ClauseRows {
            pre: true,
            post: true,
        };
    }
    CLAUSE_ROW_LEVEL.with(|c| c.set(level + 1));
    let out = clause_rows_at(p, tys, sums, cb);
    CLAUSE_ROW_LEVEL.with(|c| c.set(level));
    out
}

/// [`clause_rows`] at one level.
fn clause_rows_at(p: &Program, tys: &TyTable, sums: &Summaries, cb: BodyId) -> ClauseRows {
    let mut out = ClauseRows::default();
    let Some(b) = p.body(cb) else {
        return out;
    };
    if !matches!(b.kind, BodyKind::Clause(..)) {
        return out;
    }
    let (pre, post) = resume_parts(p, cb, b);
    for (i, x) in p.bodies.iter().enumerate() {
        let sb = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        if super::handlers::splice_root(p, sb) != cb {
            continue;
        }
        // A body inside a scope body of the clause with a resume point (plan
        // stage R0z Z5): a row there counts in both parts (a conservative
        // result).
        let in_point = sb != cb && {
            let mut at = Some(sb);
            let mut hit = false;
            for _ in 0..=p.bodies.len() {
                let Some(y) = at.filter(|&y| y != cb) else {
                    break;
                };
                if crate::analysis::clause::scope_resumes(p, y, cb) {
                    hit = true;
                    break;
                }
                at = p.body(y).and_then(|d| d.parent);
            }
            hit
        };
        let Some(anchor) = anchor_block(p, sb, cb) else {
            continue;
        };
        let is_row = |t: &TermKind| {
            own_row_multi(p, tys, sums, sb, t) || runs_row_clause(p, tys, sums, sb, t)
        };
        for (j, blk) in x.blocks.iter().enumerate() {
            // A run node that an earlier run of the analysis found (plan
            // stage R0z Z7, [`ClauseDynRows`]) is a row too.
            let dynamic = clause_dyn_row(sb, BlockId(u32::try_from(j).unwrap_or(u32::MAX)));
            if blk.cleanup || !(dynamic || is_row(&blk.term.kind)) {
                continue;
            }
            // A block of the clause counts where it is; a block of a body
            // that splices into the clause counts where its site block is.
            let at = if sb == cb { j } else { anchor.index() };
            out.pre |= in_point || pre.get(at).copied().unwrap_or(true);
            out.post |= in_point || post.get(at).copied().unwrap_or(true);
        }
    }
    out
}

/// The blocks of clause body `b` (body `cb`) that run before its first
/// `resume` (reached from the entry with no `Resume` on the way) and the
/// blocks that run after a `resume`, by block index. The `Resume` block
/// itself runs before. A `scope` whose scope body has a resume point of the
/// clause (plan stage R0z Z5) counts as a `Resume` here.
fn resume_parts(p: &Program, cb: BodyId, b: &weft_ir::Body) -> (Vec<bool>, Vec<bool>) {
    let n = b.blocks.len();
    let mut pre = vec![false; n];
    let mut post = vec![false; n];
    let mut work = vec![b.entry];
    let mut after: Vec<BlockId> = Vec::new();
    while let Some(x) = work.pop() {
        match pre.get_mut(x.index()) {
            Some(s) if !*s => *s = true,
            _ => continue,
        }
        let Some(blk) = b.blocks.get(x.index()) else {
            continue;
        };
        let succ = blk.term.kind.successors();
        let scope = crate::analysis::clause::resume_scope(p, cb, &blk.term.kind, cb);
        if let Some(sb) = scope {
            // The scope body can also end with no resume point: the blocks
            // after it run before a `resume` too.
            if crate::analysis::clause::lands_in(p, sb, cb) {
                work.extend(succ.iter().copied());
            }
            after.extend(succ);
        } else if crate::analysis::clause::resume_term(p, cb, x, &blk.term.kind) {
            // A `Resume`, or a runtime resume node (plan stage R0z Z4b).
            after.extend(succ);
        } else {
            work.extend(succ);
        }
    }
    let mut work = after;
    while let Some(x) = work.pop() {
        match post.get_mut(x.index()) {
            Some(s) if !*s => *s = true,
            _ => continue,
        }
        if let Some(blk) = b.blocks.get(x.index()) {
            work.extend(blk.term.kind.successors());
        }
    }
    (pre, post)
}

/// The block of body `root` whose terminator runs body `sb` (a handled body
/// or a scope body that splices into `root`, through each body on the
/// way); `sb` itself if it is `root`.
fn anchor_block(p: &Program, sb: BodyId, root: BodyId) -> Option<BlockId> {
    if sb == root {
        return p.body(root).map(|b| b.entry);
    }
    let mut at = sb;
    for _ in 0..=p.bodies.len() {
        let x = p.body(at)?;
        let site = x.parent?;
        let sbody = p.body(site)?;
        let blk = sbody.blocks.iter().position(|blk| match &blk.term.kind {
            TermKind::Handle { handler, .. } => p
                .handlers
                .get(handler.index())
                .is_some_and(|d| d.handled == at),
            TermKind::Scope { scope, .. } => {
                p.scopes.get(scope.index()).is_some_and(|d| d.body == at)
            }
            _ => false,
        })?;
        if site == root {
            return Some(BlockId(u32::try_from(blk).unwrap_or(u32::MAX)));
        }
        at = site;
    }
    None
}

/// True if terminator `t` of body `body` runs a clause of a local handler
/// that can wait at a `multi` operation of a handler of a caller before its
/// first `resume` ([`clause_rows`], stage R0k-c2).
pub fn runs_row_clause(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    t: &TermKind,
) -> bool {
    let op = match t {
        TermKind::Perform {
            cap: CapOperand::Local(_),
            op,
            ..
        } => Some(*op),
        TermKind::Call { .. } => None,
        _ => return false,
    };
    clause_handlers(p, tys, sums, body, t).iter().any(|&h| {
        let Some(d) = p.handlers.get(h.index()) else {
            return false;
        };
        d.clauses
            .iter()
            .filter(|(o, _)| op.is_none_or(|x| x == *o))
            .any(|&(_, c)| clause_rows(p, tys, sums, c).pre)
    })
}

/// The blocks of body `body` whose `handle` has a row after a `resume`.
///
/// The handler has a clause that can wait at a `multi` operation of a
/// handler of a caller after its first `resume` ([`ClauseRows::post`],
/// stage R0k-c2): a later `resume` runs the rest of that clause again, then
/// the code after the `handle`.
pub fn post_row_handles(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
) -> Vec<BlockId> {
    let Some(b) = p.body(body) else {
        return Vec::new();
    };
    if p.handlers.is_empty() || !has_multi_ops(tys) {
        return Vec::new();
    }
    b.blocks
        .iter()
        .enumerate()
        .filter(|(_, blk)| !blk.cleanup)
        .filter(|(_, blk)| match &blk.term.kind {
            TermKind::Handle { handler, .. } => p.handlers.get(handler.index()).is_some_and(|d| {
                d.clauses
                    .iter()
                    .any(|&(_, c)| clause_rows(p, tys, sums, c).post)
            }),
            _ => false,
        })
        .map(|(i, _)| BlockId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect()
}

/// The blocks of body `body` whose terminator can wait at a `multi`
/// operation of a handler of a caller ([`row_multi`]), and the run nodes of
/// [`ClauseDynRows`] in it (plan stage R0z Z7).
pub fn row_multi_nodes(p: &Program, tys: &TyTable, sums: &Summaries, body: BodyId) -> Vec<BlockId> {
    let Some(b) = p.body(body) else {
        return Vec::new();
    };
    if p.handlers.is_empty() || !has_multi_ops(tys) {
        return Vec::new();
    }
    b.blocks
        .iter()
        .enumerate()
        .filter(|(i, blk)| {
            !blk.cleanup
                && (row_multi(p, tys, sums, body, &blk.term.kind)
                    || clause_dyn_row(body, BlockId(u32::try_from(*i).unwrap_or(u32::MAX))))
        })
        .map(|(i, _)| BlockId(u32::try_from(i).unwrap_or(u32::MAX)))
        .collect()
}

/// The identity of effect `e`.
fn identity(tys: &TyTable, e: weft_ir::EffectId) -> Option<&str> {
    tys.effects().get(e.index()).map(|d| d.identity.as_str())
}

/// The destination of an abort of the effect with identity `effect` in the
/// capability environment `env`.
///
/// It is the handler of the first environment of
/// the chain that adds the effect, if a handled body adds it; else past the
/// function. With `value`, the clause gives a value.
pub fn resolve(p: &Program, tys: &TyTable, env: CapEnvId, effect: &str, value: bool) -> Dest {
    let mut at = Some(env);
    // The chain has at most one environment for each id.
    for _ in 0..=p.cap_envs.len() {
        let Some(id) = at else { break };
        let Some(e) = p.cap_envs.get(id.index()) else {
            break;
        };
        if e.adds
            .iter()
            .any(|(x, _)| identity(tys, *x) == Some(effect))
        {
            // The handled body that opens the environment names its handler.
            // A closure environment holds a captured capability: the closure
            // can run where the analysis cannot see (stage F14).
            let handler = p.bodies.iter().find_map(|b| match b.kind {
                BodyKind::Handled(h) if b.cap_env == id => Some(h),
                _ => None,
            });
            return handler.map_or(Dest::Past, |handler| Dest::Handler { handler, value });
        }
        at = e.parent;
    }
    Dest::Past
}

/// Each destination of an abort of the effect `effect` from a function
/// value in the capability environment `env` (HENV-SHADOW).
///
/// The facts do not know the handler environment of the value
/// ([`henv_unknown`]).
///
/// A closure runs with the handlers where it was made. If a call made it in
/// the handled body of a local handler H of the effect, and it runs in the
/// handled body of an inner handler H2 of the same effect, its perform goes
/// to H, not to H2. So the result has the handler of each handled body on
/// the chain of `env` that adds the effect, up to the first environment
/// that adds it and is not a handled body (a captured capability: past the
/// function from there), and past the function. The first one is
/// [`resolve`].
pub fn resolve_all(
    p: &Program,
    tys: &TyTable,
    env: CapEnvId,
    effect: &str,
    value: bool,
) -> Vec<Dest> {
    let (_, rows) = env_chain(p, tys, env, effect);
    // The verified walk (`weft_verified::eff_sites`, L5 part 2).
    let mut out = handler_dests(&weft_verified::eff_sites::resolve_chain(&rows, 0), value);
    out.push(Dest::Past);
    out
}

/// The chain of capability environment `env` for the effect with identity
/// `effect`, from `env` to the outer environment: the id of each
/// environment, and its row for `weft_verified::eff_sites` (does it add the
/// effect, and the handler of the handled body that opens it). The chain
/// has at most one environment for each id.
fn env_chain(
    p: &Program,
    tys: &TyTable,
    env: CapEnvId,
    effect: &str,
) -> (Vec<CapEnvId>, Vec<weft_verified::eff_sites::EnvRow>) {
    let mut ids = Vec::new();
    let mut rows = Vec::new();
    let mut at = Some(env);
    for _ in 0..=p.cap_envs.len() {
        let Some(id) = at else { break };
        let Some(e) = p.cap_envs.get(id.index()) else {
            break;
        };
        let adds = e
            .adds
            .iter()
            .any(|(x, _)| identity(tys, *x) == Some(effect));
        // Only an environment that adds the effect needs its handler.
        let handler = if adds {
            p.bodies.iter().find_map(|b| match b.kind {
                BodyKind::Handled(h) if b.cap_env == id => Some(u64::from(h.0)),
                _ => None,
            })
        } else {
            None
        };
        ids.push(id);
        rows.push(weft_verified::eff_sites::EnvRow { adds, handler });
        at = e.parent;
    }
    (ids, rows)
}

/// The destinations of the handler ids `hs` of the verified walk.
fn handler_dests(hs: &[u64], value: bool) -> Vec<Dest> {
    hs.iter()
        .filter_map(|h| u32::try_from(*h).ok())
        .map(|h| Dest::Handler {
            handler: HandlerId(h),
            value,
        })
        .collect()
}

/// The destinations of an abort of the effect with identity `effect` in the
/// capability environment `env` of call `at` (a body and its terminator),
/// which can run a function value (HENV-SHADOW).
///
/// It is [`resolve`], or each destination of [`resolve_all`] if the chain has
/// more than one local handler of the effect and the call can run a value
/// whose handler environment is not known for the effect
/// ([`henv_unknown`]). The check runs only if the chain has more than one
/// such handler.
///
/// A known value goes to [`resolve`] and, at a run of a function value,
/// past the function: a function item runs with the handlers of the run
/// node (the innermost local handler), and a closure of a caller performs
/// past the function.
pub fn run_dests(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    at: (BodyId, &TermKind),
    env: CapEnvId,
    effect: &str,
) -> Vec<Dest> {
    let mut all = resolve_all(p, tys, env, effect, true);
    let handlers = all
        .iter()
        .filter(|d| matches!(d, Dest::Handler { .. }))
        .count();
    if handlers < 2 || !henv_unknown(p, tys, sums, at, env, effect) {
        all.truncate(1);
    }
    all
}

/// The first environment on the chain of `env` that adds the capability of
/// `effect`, with the place of the capability there.
pub fn adding_env(
    p: &Program,
    tys: &TyTable,
    env: CapEnvId,
    effect: &str,
) -> Option<(CapEnvId, weft_ir::Place)> {
    let mut at = Some(env);
    for _ in 0..=p.cap_envs.len() {
        let id = at?;
        let e = p.cap_envs.get(id.index())?;
        if let Some((_, q)) = e
            .adds
            .iter()
            .find(|(x, _)| identity(tys, *x) == Some(effect))
        {
            return Some((id, q.clone()));
        }
        at = e.parent;
    }
    None
}

/// The capability environment of body `body`.
fn env_of(p: &Program, body: BodyId) -> Option<CapEnvId> {
    p.bodies.get(body.index()).map(|b| b.cap_env)
}

/// The capability environment of the `Scope` site of the scope body `body`:
/// a child failure at `ScopeWait` goes there (`scope_fail_unwind`).
fn site_env_of(p: &Program, body: BodyId) -> Option<CapEnvId> {
    match p.bodies.get(body.index())?.kind {
        BodyKind::Scope(s) => p.scopes.get(s.index()).and_then(|d| env_of(p, d.site)),
        _ => env_of(p, body),
    }
}

/// The destinations of terminator `t` of body `body` (`docs/ir.md` 6.5).
/// A terminator that cannot abort has none.
///
/// A local handler is a destination only if a clause that the terminator
/// runs can end with no resume point (`clause::lands`, plan stage F15): the
/// clause of the operation for a `perform`, a clause of the handler for a
/// call. A clause that resumes on each path gives no abort to its handler.
pub fn destinations(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    t: &TermKind,
) -> Vec<Dest> {
    let op = match t {
        TermKind::Perform { op, .. } => Some(*op),
        _ => None,
    };
    reach(p, tys, sums, body, t, true)
        .into_iter()
        .filter(|d| match d {
            Dest::Handler { handler, .. } => clause::handler_lands(p, *handler, op),
            Dest::Past => true,
        })
        .collect()
}

/// True if each effect of the row of call `t` goes to a local handler.
///
/// The call is a call of a function item whose summary performs effects
/// through the capability of a caller, and each such effect goes to a local
/// handler (plan stage F15): the call runs the clauses of the operations
/// itself.
pub fn row_local(p: &Program, tys: &TyTable, sums: &Summaries, t: &TermKind) -> bool {
    let TermKind::Call {
        callee: Callee::Fn(f, _),
        caps: CapArgs::Lexical(env),
        ..
    } = t
    else {
        return false;
    };
    let Ok(sum) = sums.get(*f) else {
        return false;
    };
    let mut row = sum
        .performs
        .iter()
        .filter(|pf| matches!(pf.cap, CapIface::Row))
        .peekable();
    row.peek().is_some()
        && row.all(|pf| {
            matches!(
                resolve(p, tys, *env, &pf.effect, true),
                Dest::Handler { .. }
            )
        })
}

/// The local handlers whose clauses terminator `t` of body `body` runs.
///
/// They are the handler of a `perform` through a local capability, and each
/// local handler that a call performs through or fails to. The clauses run
/// also if they resume on each path ([`destinations`] has no abort to them
/// then).
pub fn clause_handlers(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    t: &TermKind,
) -> Vec<HandlerId> {
    handlers_of(reach(p, tys, sums, body, t, true))
}

/// [`clause_handlers`] with no handler that only the function values reach.
///
/// Such a handler is the local `Fail` handler of a failure of a function
/// value that the terminator or a callee runs, or a handler whose
/// capability a closure captures. The analysis tells if a value that the
/// terminator runs can reach it (`clause::run_handlers`, issues #57 and
/// #58).
pub fn own_clause_handlers(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    t: &TermKind,
) -> Vec<HandlerId> {
    handlers_of(reach(p, tys, sums, body, t, false))
}

/// The handlers of the maker that the capabilities that a closure captures
/// can reach, if `body` is code of a closure: a call there can run a clause
/// of each one.
pub(crate) fn captured_handlers(p: &Program, tys: &TyTable, body: BodyId) -> Vec<HandlerId> {
    let c = super::alpha::unit_closure(p, body).and_then(|cb| p.closure_of(cb));
    let Some((c, decl)) = c else {
        return Vec::new();
    };
    (0..)
        .zip(&decl.captures)
        .filter_map(|(k, _)| clause::capture_handler(p, c, k))
        .flat_map(|h| clause::serving_all(p, tys, h).0)
        .collect()
}

/// The handlers of the destinations `ds`, sorted, each one time.
fn handlers_of(ds: Vec<Dest>) -> Vec<HandlerId> {
    let mut out: Vec<HandlerId> = ds
        .into_iter()
        .filter_map(|d| match d {
            Dest::Handler { handler, .. } => Some(handler),
            Dest::Past => None,
        })
        .collect();
    out.sort();
    out.dedup();
    out
}

/// The destinations of terminator `t` of body `body` if each clause can end
/// with no resume point: a [`Dest::Handler`] is a handler whose clauses the
/// terminator runs. With `full`, also the destinations of the function
/// values that the terminator or a callee runs: the local `Fail` handler of
/// the call, and each active handler whose capability a closure captures. With no `full`, the
/// analysis tells which of them the values at the node reach
/// (`clause::run_handlers`, issues #57 and #58).
fn reach(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    t: &TermKind,
    full: bool,
) -> Vec<Dest> {
    if t.unwind().is_none() {
        return Vec::new();
    }
    let mut out: Vec<Dest> = Vec::new();
    // A child failure: `Fail.fail` through the environment `env`.
    let fails = |env: Option<CapEnvId>| env.map_or(Dest::Past, |e| resolve(p, tys, e, FAIL, true));
    match t {
        TermKind::Call {
            callee: Callee::Fn(f, _),
            caps,
            ..
        } => {
            let env = match caps {
                CapArgs::Lexical(e) => Some(*e),
                CapArgs::Root => None,
            };
            let intrinsic = p.fns.get(f.index()).is_some_and(|d| d.intrinsic.is_some());
            // A function value of an argument that the callee runs performs
            // through the handlers where it was made (HENV-SHADOW): each
            // local handler of the chain of the call.
            let through = |effect: &str| match env {
                Some(e) if !intrinsic => run_dests(p, tys, sums, (body, t), e, effect),
                Some(e) => vec![resolve(p, tys, e, effect, true)],
                None => vec![Dest::Past],
            };
            match sums.get(*f) {
                Ok(sum) if !intrinsic => {
                    // A function value that the callee runs can abort in
                    // each way (stage F12, part `runs`).
                    if !sum.runs.is_empty() {
                        out.push(Dest::Past);
                        if full {
                            out.extend(through(FAIL));
                        }
                    }
                    for a in &sum.aborts {
                        match a {
                            Abort::Perform(pf) => match pf.cap {
                                CapIface::Row => out.extend(through(&pf.effect)),
                                CapIface::Cap(_) => out.push(Dest::Past),
                            },
                            Abort::Raises => out.extend(through(FAIL)),
                            Abort::Assert => out.push(Dest::Past),
                        }
                    }
                }
                // `sim.run`, `with_timeout` (a timeout is a failure at the
                // call, 5.31), or a callee with no summary: each way.
                _ => {
                    out.push(Dest::Past);
                    out.extend(through(FAIL));
                }
            }
        }
        TermKind::Perform {
            cap: CapOperand::Local(place),
            op,
            ..
        } => {
            // The perform goes to the handler that serves its operation: a
            // handler with no clause for it passes it on (stage R0d,
            // `clause::serving`), maybe to a caller. A field of a closure
            // environment holds a captured capability.
            match clause::perform_target(p, body, place, *op) {
                Some(Some(handler)) => out.push(Dest::Handler {
                    handler,
                    value: true,
                }),
                Some(None) => out.push(Dest::Past),
                None => {
                    let effect = cap_effect(p, tys, body, place);
                    out.push(match (effect, env_of(p, body)) {
                        (Some(e), Some(env)) => resolve(p, tys, env, e, true),
                        _ => Dest::Past,
                    });
                }
            }
        }
        TermKind::Join { .. } | TermKind::Fork { .. } => {
            out.push(Dest::Past);
            out.push(fails(env_of(p, body)));
        }
        // A scope with no task cannot fail or be cancelled at its end (plan
        // stage F18, as the old lowering).
        TermKind::ScopeWait { .. } => {
            let k = match p.bodies.get(body.index()).map(|b| b.kind) {
                Some(BodyKind::Scope(k)) => Some(k),
                _ => None,
            };
            // A spawn that does not name its scope can start a task in each
            // scope (stage R0e).
            if k.is_none_or(|k| p.spawns.iter().any(|d| d.scope == Some(k)))
                || crate::analysis::tasks::unowned(p)
            {
                out.push(Dest::Past);
                out.push(fails(site_env_of(p, body)));
            }
        }
        // A function item or a function parameter runs with the handlers of
        // the call: an effect of its row goes to the handler of the effect in
        // the capability environment of the call, and a failure of the
        // runtime goes to the `Fail` handler there (plan stage F17.2,
        // D-FNVAL-ROW). A closure runs with the handlers where it was made:
        // its effects can go past the function too. A closure that a call
        // made (also through a field, a container or a clause) can hold a
        // local handler that is not the innermost one of its effect at the
        // run node: each local handler of the chain gets the effect
        // (HENV-SHADOW, [`henv_unknown`]).
        TermKind::Call {
            callee: Callee::Value(f),
            caps: CapArgs::Lexical(e),
            ..
        } => {
            // The made-site rule (issue #120): a closure that the facts know
            // performs through the environment where it was made.
            let to = |effect: &str| value_run_dests(p, tys, sums, (body, t), *e, effect);
            out.push(Dest::Past);
            if full {
                out.extend(to(FAIL));
            }
            for effect in value_effects(p, tys, sums, body, f, *e) {
                out.extend(to(&effect));
            }
        }
        _ => out.push(Dest::Past),
    }
    // A task of a scope around the terminator fails while the code waits: the
    // code stops here, and the failure goes to the handlers of the scope.
    if can_wait(p, tys, sums, body, t) {
        out.extend(open_scopes(p, body).map(|sb| fails(site_env_of(p, sb))));
    }
    // A call does not name the operation: a handler with no clause for an
    // operation passes it on to the handler that serves it, out of the
    // closure, or to a caller (stage R0d, `clause::serving_paths`).
    if matches!(t, TermKind::Call { .. }) {
        out = out
            .into_iter()
            .flat_map(|d| served_dests(p, tys, d))
            .collect();
    }
    // A local handler that a function value of the node reaches through a
    // callee, or through its own run (plan stage R0z O97B, part 2): an
    // earlier run of the analysis found it ([`ValueDests`]).
    if matches!(t, TermKind::Call { .. }) {
        out.extend(
            value_dests_of(p, body, t)
                .into_iter()
                .map(|handler| Dest::Handler {
                    handler,
                    value: true,
                }),
        );
    }
    // A run of a function value can run a closure that performs through a
    // captured capability of a local handler: the node runs the clauses of
    // the handler (plan stage F16).
    if full && runs_values(p, tys, sums, body, t) {
        for h in clause::captured_handlers(p, tys) {
            let active = p
                .handlers
                .get(h.index())
                .is_some_and(|d| clause::runs_inside(p, body, d.handled));
            if active {
                out.push(Dest::Handler {
                    handler: h,
                    value: true,
                });
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The destinations of destination `d` of a call with each operation of the
/// effect of its handler (stage R0d): the handler that serves each operation
/// (`clause::serving_path`), and past the function for an operation that
/// passes on to a caller or out of the closure.
fn served_dests(p: &Program, tys: &TyTable, d: Dest) -> Vec<Dest> {
    match d {
        Dest::Past => vec![Dest::Past],
        Dest::Handler { handler, value } => clause::serving_paths(p, tys, handler)
            .into_iter()
            .map(|s| match s {
                clause::Served::Local(x) => Dest::Handler { handler: x, value },
                clause::Served::Capture(..) | clause::Served::Caller => Dest::Past,
            })
            .collect(),
    }
}

/// The effects of local handlers that a run of the function value `f` of
/// body `body` can perform through the capability environment `env` of the
/// call (plan stage F17.2, D-FNVAL-ROW).
///
/// The handled bodies on the chain of `env` give the local handlers. A
/// value whose type states a row can perform the effects of the row. A
/// value with no stated row passes the effects of the call through: each
/// effect of a local handler, except for a value that only a closure can
/// give (a closure runs with the handlers where it was made), if the
/// closure captures no function value other than such a closure or a
/// function item (`plain_closures` with `items`). The analysis applies the
/// item that the closure runs and finds its effects (issue #148,
/// `clause::note_value_dests`).
fn value_effects(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    f: &weft_ir::Operand,
    env: CapEnvId,
) -> Vec<String> {
    let local = local_effects(p, tys, env);
    if local.is_empty() {
        return local;
    }
    let q = match f {
        weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) if q.proj.is_empty() => q,
        _ => return local,
    };
    let ty = p.body(body).and_then(|b| b.local(q.local)).map(|d| d.ty);
    match ty.and_then(|t| tys.try_get(t)) {
        Some(weft_ir::Ty::Fn(fty)) => match &fty.row {
            Some(row) => row
                .iter()
                .filter_map(|&e| identity(tys, e))
                .filter(|e| local.iter().any(|x| x == e))
                .map(str::to_string)
                .collect(),
            // A closure that captures a function value runs it with the
            // handlers where that value was made (HENV-SHADOW).
            None if closure_only(p, Some(sums), body, q.local, 0)
                && plain_closures(p, tys, sums, (body, q.local), true, 0) =>
            {
                Vec::new()
            }
            None => local,
        },
        _ => local,
    }
}

/// The scope bodies around body `body` in the same frame that can have a task:
/// the frame of each one is on the stack while the code of `body` runs.
///
/// A failure of a task stops the code of its scope where the code waits, not
/// only at a `join` or at the end of the scope (ADR 0010, hole hunt round
/// 43).
fn open_scopes(p: &Program, body: BodyId) -> impl Iterator<Item = BodyId> + '_ {
    let up = move |b: &BodyId| {
        let x = p.bodies.get(b.index())?;
        x.kind.has_upvars().then_some(x.parent).flatten()
    };
    let unowned = crate::analysis::tasks::unowned(p);
    std::iter::successors(Some(body), up)
        .take(p.bodies.len())
        .filter(move |b| match p.bodies.get(b.index()).map(|x| x.kind) {
            Some(BodyKind::Scope(k)) => unowned || p.spawns.iter().any(|d| d.scope == Some(k)),
            _ => false,
        })
}

/// The scope bodies that a failure of a task can stop while terminator `t` of
/// body `body` waits, each with the local handler whose clause of `Fail`
/// runs then.
///
/// The code of the scope body unwinds first, and the clause runs after that,
/// outside the scope (hole hunt round 46).
pub fn stopped_by(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    t: &TermKind,
) -> Vec<(BodyId, HandlerId)> {
    if t.unwind().is_none() || !can_wait(p, tys, sums, body, t) {
        return Vec::new();
    }
    let to = |sb: BodyId| {
        let env = site_env_of(p, sb)?;
        match resolve(p, tys, env, FAIL, true) {
            Dest::Handler { handler, .. } => Some((sb, handler)),
            Dest::Past => None,
        }
    };
    open_scopes(p, body).filter_map(to).collect()
}

/// True if the code of a callee of call `t` can unwind before the clause of
/// `Fail` runs: a task of a scope of the callee fails, or a time limit ends
/// (hole hunt round 47).
///
/// A callee that performs `fail` itself runs the clause first.
pub fn fails_inside(p: &Program, sums: &Summaries, t: &TermKind) -> bool {
    match t {
        TermKind::Call {
            callee: Callee::Fn(f, _),
            ..
        } => {
            let intrinsic = p.fns.get(f.index()).is_some_and(|d| d.intrinsic.is_some());
            sums.get(*f).map_or(true, |sum| {
                intrinsic || !sum.runs.is_empty() || sum.aborts.contains(&Abort::Raises)
            })
        }
        // A branch of a `fork` is a task: its frames end first too (round 48).
        TermKind::Call { .. } | TermKind::Fork { .. } => true,
        _ => false,
    }
}

/// True if terminator `t` of body `body` can wait, so that a failure of a
/// task can stop the code there: a `join`, an operation of the runtime such as
/// `sleep`, or a call of code that can do so.
///
/// An operation of a handler of the program does not wait: its clause runs,
/// and a `resume` is no check (ADR 0010).
fn can_wait(p: &Program, tys: &TyTable, sums: &Summaries, body: BodyId, t: &TermKind) -> bool {
    let waits =
        |e: &str| crate::effects::is_std(e) && !matches!(e, "Log" | "Rand" | "Fail" | "Par");
    match t {
        TermKind::Join { .. }
        | TermKind::Fork { .. }
        | TermKind::ScopeWait { .. }
        | TermKind::Resume { .. } => true,
        TermKind::Perform {
            cap: CapOperand::Row(e),
            ..
        } => identity(tys, *e).is_some_and(waits),
        TermKind::Call {
            callee: Callee::Fn(f, _),
            ..
        } => {
            let intrinsic = p.fns.get(f.index()).is_some_and(|d| d.intrinsic.is_some());
            sums.get(*f).map_or(true, |sum| {
                intrinsic
                    || !sum.runs.is_empty()
                    || sum.aborts.iter().any(|a| match a {
                        Abort::Perform(pf) => waits(&pf.effect),
                        Abort::Raises => true,
                        Abort::Assert => false,
                    })
            })
        }
        TermKind::Call {
            callee: Callee::Value(f),
            ..
        } => {
            let q = match f {
                weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) if q.proj.is_empty() => q,
                _ => return true,
            };
            let ty = p.body(body).and_then(|b| b.local(q.local)).map(|d| d.ty);
            match ty.and_then(|t| tys.try_get(t)) {
                Some(weft_ir::Ty::Fn(fty)) => fty.row.as_ref().is_none_or(|row| {
                    let mut row = row.iter().filter_map(|&e| identity(tys, e));
                    row.any(waits)
                }),
                _ => true,
            }
        }
        _ => false,
    }
}

/// The effects that a local handler serves at call `t` (plan stage R0z
/// O97B, part 1).
///
/// An effect E of [`local_effects`] of the environment of the call whose
/// innermost local handler serves each operation of E with a clause of a
/// local handler (`clause::serving_paths`, each one `Served::Local`).
///
/// A function item, or code of a caller that is an item, that the call
/// runs (also through a callee) performs E to that handler, not to a
/// handler of a caller (`Run::handled`).
pub fn served_at(p: &Program, tys: &TyTable, t: &TermKind) -> std::collections::BTreeSet<String> {
    let TermKind::Call {
        caps: CapArgs::Lexical(env),
        ..
    } = t
    else {
        return std::collections::BTreeSet::new();
    };
    served_in(p, tys, *env)
}

/// [`served_at`] for the capability environment `env`.
///
/// The set also has the key [`op_key`](crate::analysis::summary::op_key)
/// of each operation that a local handler serves (plan stage R0z O97B,
/// P-OP): a value that performs only those operations of the effect runs
/// with them served.
pub fn served_in(p: &Program, tys: &TyTable, env: CapEnvId) -> std::collections::BTreeSet<String> {
    let mut out = std::collections::BTreeSet::new();
    for e in local_effects(p, tys, env) {
        let Dest::Handler { handler, .. } = resolve(p, tys, env, &e, true) else {
            continue;
        };
        let n = p
            .handlers
            .get(handler.index())
            .and_then(|d| tys.effects().get(d.effect.index()))
            .map_or(0, |x| x.ops.len());
        let mut all = true;
        for i in 0..n {
            let op = u32::try_from(i).unwrap_or(u32::MAX);
            if matches!(
                clause::serving_path(p, handler, weft_ir::OpIdx(op)),
                clause::Served::Local(_)
            ) {
                out.insert(crate::analysis::summary::op_key(&e, op));
            } else {
                all = false;
            }
        }
        if all {
            out.insert(e);
        }
    }
    out
}

/// The operations of each effect that a call of function item `f` can
/// perform to the handlers of its caller (plan stage R0z O97B, P-OP).
///
/// A walk of the bodies of `f` (not its closures) and of the function items
/// that they call: a perform through the row, a perform through a local
/// handler that passes the operation on, and an operation of a callee that
/// no local handler at the call serves. `None` if the walk does not know
/// (a call of a function value, a task, an item with no body and no row,
/// a captured capability).
pub fn item_row_ops(
    p: &Program,
    tys: &TyTable,
    f: weft_ir::FnId,
) -> Option<BTreeMap<String, std::collections::BTreeSet<u32>>> {
    let mut visiting = std::collections::BTreeSet::new();
    item_ops_walk(p, tys, f, &mut visiting)
}

/// The operations of each effect that call `t` of body `body` can perform
/// to the handlers of `body` (plan stage R0z P-OP): only the clauses of
/// these operations run at the call.
///
/// A call of a function item `g`: the walk of [`item_row_ops`], and a run
/// of a parameter of `g` that no code writes adds the row operations of the
/// argument (`operand_row_ops`). `None` if the walk does not know (each
/// operation): a call of a function value, a task, a captured capability.
pub fn call_row_ops(p: &Program, tys: &TyTable, body: BodyId, t: &TermKind) -> Option<RowOps> {
    let TermKind::Call {
        callee: Callee::Fn(g, _),
        caps: CapArgs::Lexical(_),
        args,
        ..
    } = t
    else {
        return None;
    };
    let mut visiting = std::collections::BTreeSet::new();
    let mut arg_ops = |i: u32| -> Option<RowOps> {
        let o = args.get(i as usize)?;
        let mut seen = std::collections::BTreeSet::new();
        operand_row_ops(p, tys, body, o, &mut seen, 0)
    };
    let same = |i: u32| Some(i);
    fn_ops_walk(
        p,
        tys,
        *g,
        &mut visiting,
        Some(&mut arg_ops),
        Some(Hook {
            depth: 0,
            left: &std::cell::Cell::new(HOOK_WALKS),
        }),
        Some((*g, &same)),
    )
}

/// The top function of a walk of [`call_row_ops`], and for each parameter of
/// the function that the walk is in, the parameter of the top function that
/// it is a copy of (no code writes either).
type TopSrc<'a> = (weft_ir::FnId, &'a dyn Fn(u32) -> Option<u32>);

/// True if call `t` of body `bid` (a body of a function with root body
/// `root`) calls the top function `top` of the walk and gives each of its
/// parameters whose type can hold a function value a copy of that same
/// parameter of the first call (`src`). Such a call runs only the values
/// that the first call runs ([`same_params`] through callees).
fn same_as_top(
    p: &Program,
    tys: &TyTable,
    top: weft_ir::FnId,
    root: BodyId,
    bid: BodyId,
    t: &TermKind,
    src: &dyn Fn(u32) -> Option<u32>,
) -> bool {
    let (TermKind::Call { args, .. }, Some(d)) = (t, p.fns.get(top.index())) else {
        return false;
    };
    args.len() == d.params.len()
        && args.iter().zip(&d.params).enumerate().all(|(j, (a, ty))| {
            !crate::props::ir_has_fns(tys, *ty)
                || stable_param(p, root, bid, a)
                    .and_then(src)
                    .is_some_and(|i| Some(i) == u32::try_from(j).ok())
        })
}

/// The most levels of callees that [`fn_ops_walk`] walks with the values
/// of their parameters.
const HOOK_DEPTH: usize = 8;

/// The most callees that one walk of [`call_row_ops`] walks with the values of
/// their parameters. Functions that call each other more than once can give
/// `calls ^ HOOK_DEPTH` walks. Past the limit, a callee is walked without the
/// values, as past [`HOOK_DEPTH`].
const HOOK_WALKS: usize = 2000;

/// The place of [`fn_ops_walk`] in a walk of [`call_row_ops`].
#[derive(Clone, Copy)]
struct Hook<'a> {
    /// The levels of callees above ([`HOOK_DEPTH`]).
    depth: usize,
    /// The number of callees that the walk can still walk ([`HOOK_WALKS`]).
    left: &'a std::cell::Cell<usize>,
}

impl Hook<'_> {
    /// True if the walk can walk one more callee.
    fn open(self) -> bool {
        self.depth < HOOK_DEPTH && self.left.get() > 0
    }

    /// The hook for a callee, or `None` past a limit.
    fn enter(self) -> Option<Self> {
        let left = self.left.get().checked_sub(1)?;
        self.left.set(left);
        Some(Self {
            depth: self.depth + 1,
            left: self.left,
        })
    }
}

/// True if call `t` of body `bid` (a body of the function with root body
/// `root`) gives a callee a parameter of that function that no code writes
/// ([`stable_param`]): [`fn_ops_walk`] walks the callee with the values of
/// its arguments.
fn passes_param(p: &Program, root: BodyId, bid: BodyId, t: &TermKind) -> bool {
    let TermKind::Call { args, .. } = t else {
        return false;
    };
    args.iter().any(|a| stable_param(p, root, bid, a).is_some())
}

/// True if call `t` of body `bid` (a body of function `f` with root body
/// `root`) gives each parameter of `f` whose type can hold a function value
/// that parameter itself, and no code writes it ([`stable_param`]). Such a
/// recursive call runs only the values that the first call runs.
fn same_params(
    p: &Program,
    tys: &TyTable,
    f: weft_ir::FnId,
    root: BodyId,
    bid: BodyId,
    t: &TermKind,
) -> bool {
    let (TermKind::Call { args, .. }, Some(d)) = (t, p.fns.get(f.index())) else {
        return false;
    };
    args.len() == d.params.len()
        && args.iter().zip(&d.params).enumerate().all(|(i, (a, ty))| {
            !crate::props::ir_has_fns(tys, *ty)
                || stable_param(p, root, bid, a) == u32::try_from(i).ok()
        })
}

/// The index of the parameter of the function with root body `root` that
/// operand `o` of body `bid` names, if no code writes the parameter, takes
/// a reference to it or captures it ([`call_row_ops`]): each run of it runs
/// a value of the argument of the call. A temporary of `bid` whose one write
/// is a copy of such a parameter names it too.
fn stable_param(p: &Program, root: BodyId, bid: BodyId, o: &weft_ir::Operand) -> Option<u32> {
    stable_param_at(p, root, bid, o, 0)
}

/// [`stable_param`] at depth `depth` of the copies.
fn stable_param_at(
    p: &Program,
    root: BodyId,
    bid: BodyId,
    o: &weft_ir::Operand,
    depth: usize,
) -> Option<u32> {
    use weft_ir::{LocalKind, Operand, Rvalue};
    if depth > 4 {
        return None;
    }
    let (Operand::Copy(pl) | Operand::Move(pl)) = o else {
        return None;
    };
    if !pl.proj.is_empty() {
        return None;
    }
    let key = super::alpha::owner_local(p, bid, pl.local).ok()?;
    if key.0 != root {
        return None;
    }
    let writes = local_writes(p, key, false)?;
    match p.body(root)?.local(key.1)?.kind {
        LocalKind::Param(i) if writes.is_empty() => Some(i),
        // A temporary or a variable of the function body whose each write
        // is a copy of the same such parameter (`let g = f`). The writes
        // are in the function body (`local_writes`), so a read of the local
        // reads that value.
        LocalKind::Temp(_) | LocalKind::User if !writes.is_empty() => {
            let mut one = None;
            for w in &writes {
                let Rvalue::Use(src) = w else {
                    return None;
                };
                let i = stable_param_at(p, root, key.0, src, depth + 1)?;
                if one.is_some_and(|x| x != i) {
                    return None;
                }
                one = Some(i);
            }
            one
        }
        _ => None,
    }
}

/// The values of each write of local `key` in the program (`stable_param`).
///
/// `None` if code takes a reference to it, captures it, or writes it
/// (or a part of it) in another way than an assignment of the whole local.
///
/// With `by_move`, a `ByMove` capture is no such reason: it takes the value
/// out of the local, and the code of the closure has its own cell.
pub fn local_writes(
    p: &Program,
    key: (BodyId, weft_ir::LocalId),
    by_move: bool,
) -> Option<Vec<weft_ir::Rvalue>> {
    use weft_ir::{Rvalue, StmtKind};
    let mine = |b: BodyId, l: weft_ir::LocalId| -> bool {
        // A local whose owner the walk does not know can be this local.
        super::alpha::owner_local(p, b, l).map_or(true, |k| k == key)
    };
    let mut out = Vec::new();
    for (bi, x) in p.bodies.iter().enumerate() {
        let b = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        for blk in &x.blocks {
            for st in &blk.stmts {
                match &st.kind {
                    StmtKind::Assign(w, rv) => {
                        if let Rvalue::Ref(r) = rv {
                            if mine(b, r.local) {
                                return None;
                            }
                        }
                        if mine(b, w.local) {
                            if !w.proj.is_empty() || b != key.0 {
                                return None;
                            }
                            out.push(rv.clone());
                        }
                    }
                    StmtKind::Drop(w) | StmtKind::Uninit(w) if mine(b, w.local) => return None,
                    _ => {}
                }
            }
            let dest = match &blk.term.kind {
                TermKind::Call { dest, .. }
                | TermKind::Perform { dest, .. }
                | TermKind::Resume { dest, .. }
                | TermKind::Handle { dest, .. }
                | TermKind::Scope { dest, .. }
                | TermKind::Join { dest, .. }
                | TermKind::Fork { dest, .. }
                | TermKind::IterNext { dest, .. } => Some(dest),
                TermKind::Spawn { dest, .. } => dest.as_ref(),
                _ => None,
            };
            if dest.is_some_and(|d| mine(b, d.local)) {
                return None;
            }
        }
    }
    // A closure that captures the local can write it or run it later.
    let captured = p.closures.iter().any(|d| {
        d.captures
            .iter()
            .filter(|c| !by_move || c.mode != weft_ir::CaptureMode::ByMove)
            .any(|c| super::alpha::owner_local(p, d.maker, c.source.local).ok() == Some(key))
    });
    (!captured).then_some(out)
}

/// The operations of each effect that the values of parameter `i` of
/// function item `f` can perform to the handlers of the frame that runs
/// them (plan stage R0z O97B, the class U1 of the review).
///
/// A whole-program walk: `f` is never a function value (only direct calls),
/// and the argument `i` of each direct call is a function item, a local
/// whose only writes are copies of such operands, or a parameter of the
/// caller with the same property. The result is the union of
/// [`item_row_ops`] of these items. `None` if the walk does not know, if `f`
/// has no direct call, or if code outside the program can call `f` or a
/// caller whose parameter it gets (not in [`ClosedFns`]: a library).
pub fn param_row_ops(
    p: &Program,
    tys: &TyTable,
    f: weft_ir::FnId,
    i: u32,
) -> Option<BTreeMap<String, std::collections::BTreeSet<u32>>> {
    let mut visiting = std::collections::BTreeSet::new();
    param_ops_walk(p, tys, f, i, &mut visiting)
}

fn param_ops_walk(
    p: &Program,
    tys: &TyTable,
    f: weft_ir::FnId,
    i: u32,
    visiting: &mut std::collections::BTreeSet<(weft_ir::FnId, u32)>,
) -> Option<BTreeMap<String, std::collections::BTreeSet<u32>>> {
    use weft_ir::{Const, Operand, StmtKind};
    if visiting.len() >= ITEM_OPS_DEPTH {
        return None;
    }
    // Code outside the program can call `f` with each value.
    if !CLOSED_FNS.with(|c| c.borrow().contains(&f)) {
        return None;
    }
    // A recursive call gives the parameter its own values again: nothing new.
    if !visiting.insert((f, i)) {
        return Some(BTreeMap::new());
    }
    let mut out: BTreeMap<String, std::collections::BTreeSet<u32>> = BTreeMap::new();
    let mut value_use = false;
    let mut args: Vec<(BodyId, Operand)> = Vec::new();
    for (bi, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        let mut see = |o: &Operand| {
            if matches!(o, Operand::Const(Const::Fn(g, _)) if *g == f) {
                value_use = true;
            }
        };
        for blk in &b.blocks {
            for st in &blk.stmts {
                match &st.kind {
                    StmtKind::Assign(_, rv) => {
                        crate::irbuild::closure::each_operand_rv(rv, &mut see);
                    }
                    StmtKind::Print(ops) => ops.iter().for_each(&mut see),
                    StmtKind::Bounds(_, o) => see(o),
                    _ => {}
                }
            }
            crate::irbuild::closure::each_operand_term(&blk.term.kind, &mut see);
            if let TermKind::Call {
                callee: Callee::Fn(g, _),
                args: a,
                ..
            } = &blk.term.kind
            {
                if *g == f {
                    args.push((bid, a.get(i as usize)?.clone()));
                }
            }
        }
    }
    // A function with no call is checked for each caller (no call gives
    // its parameter no value, but the rules are modular).
    if value_use || args.is_empty() {
        return None;
    }
    for (b, o) in args {
        for (e, ops) in operand_row_ops(p, tys, b, &o, visiting, 0)? {
            out.entry(e).or_default().extend(ops);
        }
    }
    visiting.remove(&(f, i));
    Some(out)
}

/// The row operations of the function values of operand `o` of body `b`
/// ([`param_row_ops`]).
fn operand_row_ops(
    p: &Program,
    tys: &TyTable,
    b: BodyId,
    o: &weft_ir::Operand,
    visiting: &mut std::collections::BTreeSet<(weft_ir::FnId, u32)>,
    depth: usize,
) -> Option<BTreeMap<String, std::collections::BTreeSet<u32>>> {
    use weft_ir::{Const, LocalKind, Operand, Rvalue, StmtKind};
    if depth > ITEM_OPS_DEPTH {
        return None;
    }
    let place = match o {
        Operand::Const(Const::Fn(g, _)) => return item_row_ops(p, tys, *g),
        Operand::Const(_) => return Some(BTreeMap::new()),
        Operand::Copy(pl) | Operand::Move(pl) => pl,
    };
    if !place.proj.is_empty() {
        return None;
    }
    let root = super::alpha::owner_local(p, b, place.local).ok()?;
    let rb = p.body(root.0)?;
    // A parameter of the caller: its values are the arguments of the calls
    // of the caller, if no code writes it (the scan below).
    let param = match rb.local(root.1)?.kind {
        LocalKind::Param(j) => {
            let BodyKind::Fn(g) = rb.kind else {
                return None;
            };
            Some((g, j))
        }
        LocalKind::User | LocalKind::Temp(_) => None,
        _ => return None,
    };
    // Each write of the local in the program: a copy of an operand, in the
    // body of the local, with no projection. No reference to it, no write
    // through a closure environment, and no terminator writes it.
    let owner = |bid: BodyId, pl: &weft_ir::Place| -> Option<bool> {
        let d = p.body(bid)?.local(pl.local)?;
        if matches!(d.kind, LocalKind::Env | LocalKind::CopyEnv(_)) {
            return None;
        }
        Some(super::alpha::owner_local(p, bid, pl.local).ok()? == root)
    };
    let mut sources: Vec<weft_ir::Operand> = Vec::new();
    for (bi, x) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        for blk in &x.blocks {
            for st in &blk.stmts {
                let (pl, rv) = match &st.kind {
                    StmtKind::Assign(pl, rv) => (pl, Some(rv)),
                    StmtKind::Drop(pl) | StmtKind::Uninit(pl) => (pl, None),
                    _ => continue,
                };
                if let Some(Rvalue::Ref(r)) = rv {
                    if owner(bid, r) != Some(false) {
                        return None;
                    }
                }
                match owner(bid, pl) {
                    Some(false) => {}
                    None => {
                        // A write below a closure environment: it can write
                        // the local only through a capture of it.
                        if rv.is_some() && captures_root(p, bid, root) {
                            return None;
                        }
                    }
                    Some(true) => match rv {
                        Some(Rvalue::Use(src)) if pl.proj.is_empty() && bid == root.0 => {
                            sources.push(src.clone());
                        }
                        _ => return None,
                    },
                }
            }
            let dest = match &blk.term.kind {
                TermKind::Call { dest, .. }
                | TermKind::Perform { dest, .. }
                | TermKind::Resume { dest, .. }
                | TermKind::Handle { dest, .. }
                | TermKind::Scope { dest, .. }
                | TermKind::Join { dest, .. }
                | TermKind::Fork { dest, .. }
                | TermKind::IterNext { dest, .. } => Some(dest),
                TermKind::Spawn { dest, .. } => dest.as_ref(),
                _ => None,
            };
            if let Some(d) = dest {
                if owner(bid, d) != Some(false) {
                    return None;
                }
            }
        }
    }
    if let Some((g, j)) = param {
        // A write of the parameter gives it a value that is not an
        // argument of a call (the review of the fix of class U1).
        if !sources.is_empty() {
            return None;
        }
        return param_ops_walk(p, tys, g, j, visiting);
    }
    let mut out: BTreeMap<String, std::collections::BTreeSet<u32>> = BTreeMap::new();
    for src in sources {
        for (e, ops) in operand_row_ops(p, tys, root.0, &src, visiting, depth + 1)? {
            out.entry(e).or_default().extend(ops);
        }
    }
    Some(out)
}

/// True if the closure body `b` (or a closure body that it is in) has a
/// capture whose source is local `root` ([`operand_row_ops`]).
fn captures_root(p: &Program, b: BodyId, root: (BodyId, weft_ir::LocalId)) -> bool {
    p.closures.iter().any(|d| {
        clause::inside(p, b, d.body)
            && d.captures
                .iter()
                .any(|c| super::alpha::owner_local(p, d.maker, c.source.local).ok() == Some(root))
    })
}

/// The most levels of [`item_row_ops`].
const ITEM_OPS_DEPTH: usize = 64;

fn item_ops_walk(
    p: &Program,
    tys: &TyTable,
    f: weft_ir::FnId,
    visiting: &mut std::collections::BTreeSet<weft_ir::FnId>,
) -> Option<BTreeMap<String, std::collections::BTreeSet<u32>>> {
    fn_ops_walk(p, tys, f, visiting, None, None, None)
}

/// The row operations of the values of a parameter of the function that
/// [`fn_ops_walk`] walks: `None` if they are not known.
type ParamOps<'a> = &'a mut dyn FnMut(u32) -> Option<RowOps>;

/// The operations of each effect, by identity ([`item_row_ops`]).
pub type RowOps = BTreeMap<String, std::collections::BTreeSet<u32>>;

/// [`item_ops_walk`]. If `params` is given, a run of a parameter of `f` that
/// no code writes ([`stable_param`]) adds the row operations of its values
/// (`params`), through the handlers around the run (plan stage R0z P-OP).
/// Else such a run gives `None`, as each other run of a function value.
fn fn_ops_walk(
    p: &Program,
    tys: &TyTable,
    f: weft_ir::FnId,
    visiting: &mut std::collections::BTreeSet<weft_ir::FnId>,
    mut params: Option<ParamOps<'_>>,
    hook: Option<Hook<'_>>,
    top: Option<TopSrc<'_>>,
) -> Option<BTreeMap<String, std::collections::BTreeSet<u32>>> {
    if visiting.len() >= ITEM_OPS_DEPTH {
        return None;
    }
    // A recursive call adds no operation that the walk of the first visit
    // does not add (a handler only takes operations away). Not so for a walk
    // with `params`: a recursive call can give the parameter other values,
    // so it is not a visit, and the inner walk of `f` has no `params`.
    if params.is_none() && !visiting.insert(f) {
        return Some(BTreeMap::new());
    }
    let decl = p.fns.get(f.index())?;
    let Some(root) = decl.body.filter(|_| decl.intrinsic.is_none()) else {
        // An item with no body: its stated row names each operation. An
        // intrinsic that gets a function value (`with_timeout`, `sim.run`)
        // runs it, and the walk does not see its operations (the review of
        // stage R0z P-OP): the walk does not know.
        if decl
            .params
            .iter()
            .any(|t| crate::props::ir_has_fns(tys, *t))
        {
            return None;
        }
        let row = decl.stated_row.as_ref()?;
        let mut out: BTreeMap<String, std::collections::BTreeSet<u32>> = BTreeMap::new();
        for e in row {
            let d = tys.effects().get(e.index())?;
            let n = u32::try_from(d.ops.len()).unwrap_or(u32::MAX);
            out.entry(d.identity.clone()).or_default().extend(0..n);
        }
        visiting.remove(&f);
        return Some(out);
    };
    let mut out: BTreeMap<String, std::collections::BTreeSet<u32>> = BTreeMap::new();
    for (bi, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        // A body of `f`: `f` itself, or a clause, handled or scope body in it
        // (not a closure body: a closure runs where its value goes).
        let mut at = Some(bid);
        let mut mine = false;
        for _ in 0..=p.bodies.len() {
            let Some(x) = at else { break };
            if x == root {
                mine = true;
                break;
            }
            let Some(xb) = p.body(x) else { break };
            if matches!(
                xb.kind,
                BodyKind::Closure(_) | BodyKind::Fn(_) | BodyKind::Test(_)
            ) {
                break;
            }
            at = xb.parent;
        }
        if !mine {
            continue;
        }
        for blk in &b.blocks {
            match &blk.term.kind {
                TermKind::Perform { cap, op, .. } => match cap {
                    CapOperand::Row(e) => {
                        let id = identity(tys, *e)?.to_string();
                        out.entry(id).or_default().insert(op.0);
                    }
                    CapOperand::Local(place) => {
                        // The handler of the capability local: it serves the
                        // operation, or passes it on to the caller.
                        let (hb, _) = super::alpha::owner_local(p, bid, place.local).ok()?;
                        let BodyKind::Handled(h) = p.body(hb)?.kind else {
                            return None;
                        };
                        match clause::serving_path(p, h, *op) {
                            clause::Served::Local(_) => {}
                            clause::Served::Caller => {
                                let e = p.handlers.get(h.index())?.effect;
                                let id = identity(tys, e)?.to_string();
                                out.entry(id).or_default().insert(op.0);
                            }
                            clause::Served::Capture(..) => return None,
                        }
                    }
                },
                TermKind::Call {
                    callee,
                    caps: CapArgs::Lexical(env),
                    ..
                } if matches!(callee, Callee::Fn(..)) || params.is_some() => {
                    let sub = match callee {
                        // A recursive call that gives each function value
                        // parameter its own value again: no new operation.
                        Callee::Fn(g, _)
                            if params.is_some()
                                && ((*g == f
                                    && same_params(p, tys, f, root, bid, &blk.term.kind))
                                    || top.is_some_and(|(t, src)| {
                                        *g == t
                                            && same_as_top(
                                                p,
                                                tys,
                                                t,
                                                root,
                                                bid,
                                                &blk.term.kind,
                                                src,
                                            )
                                    })) =>
                        {
                            BTreeMap::new()
                        }
                        // A callee that gets a parameter of `f` that no code
                        // writes: walk it with the values of the arguments
                        // (a parameter of `f` gives the values of `params`).
                        Callee::Fn(g, _)
                            if params.is_some()
                                && passes_param(p, root, bid, &blk.term.kind)
                                && hook.is_some_and(Hook::open) =>
                        {
                            let TermKind::Call { args, .. } = &blk.term.kind else {
                                return None;
                            };
                            let mut inner = |j: u32| -> Option<RowOps> {
                                let a = args.get(j as usize)?;
                                if let Some(i) = stable_param(p, root, bid, a) {
                                    return params.as_mut().and_then(|h| h(i));
                                }
                                let mut seen = std::collections::BTreeSet::new();
                                operand_row_ops(p, tys, bid, a, &mut seen, 0)
                            };
                            // The parameter of the top function that each
                            // parameter of the callee is a copy of.
                            let inner_src = |j: u32| -> Option<u32> {
                                let a = args.get(j as usize)?;
                                let i = stable_param(p, root, bid, a)?;
                                top.and_then(|(_, src)| src(i))
                            };
                            let mut fresh = std::collections::BTreeSet::new();
                            fn_ops_walk(
                                p,
                                tys,
                                *g,
                                &mut fresh,
                                Some(&mut inner),
                                hook.and_then(Hook::enter),
                                top.map(|(t, _)| (t, &inner_src as &dyn Fn(u32) -> Option<u32>)),
                            )?
                        }
                        Callee::Fn(g, _) => item_ops_walk(p, tys, *g, visiting)?,
                        Callee::Value(o) => {
                            let i = stable_param(p, root, bid, o)?;
                            params.as_mut().and_then(|h| h(i))?
                        }
                    };
                    for (e, ops) in sub {
                        let ops: Vec<u32> = ops.into_iter().collect();
                        let handler = match resolve(p, tys, *env, &e, true) {
                            Dest::Past => None,
                            Dest::Handler { handler, .. } => Some(handler),
                        };
                        // How the handler around the call serves each
                        // operation of the callee.
                        let serve: Vec<u8> = handler.map_or_else(Vec::new, |h| {
                            ops.iter()
                                .map(|op| {
                                    use weft_verified::eff_sites as v;
                                    match clause::serving_path(p, h, weft_ir::OpIdx(*op)) {
                                        clause::Served::Local(_) => v::SERVED_LOCAL,
                                        clause::Served::Caller => v::SERVED_CALLER,
                                        clause::Served::Capture(..) => v::SERVED_CAPTURE,
                                    }
                                })
                                .collect()
                        });
                        // The verified step (`weft_verified::eff_sites::pass_ops`,
                        // L5 part 2): the operations that go on to the caller.
                        let passed =
                            weft_verified::eff_sites::pass_ops(&ops, handler.is_some(), &serve)?;
                        // With no handler, the effect has an entry also with
                        // no operation.
                        if handler.is_none() || !passed.is_empty() {
                            out.entry(e).or_default().extend(passed);
                        }
                    }
                }
                TermKind::Call { .. }
                | TermKind::Spawn { .. }
                | TermKind::Fork { .. }
                | TermKind::Scope { .. }
                | TermKind::ScopeWait { .. }
                | TermKind::Join { .. }
                | TermKind::Detach { .. } => return None,
                _ => {}
            }
        }
    }
    visiting.remove(&f);
    Some(out)
}

/// The identities of the effects that a handled body on the chain of
/// capability environment `env` handles, and that no inner environment of
/// the chain adds first.
pub fn local_effects(p: &Program, tys: &TyTable, env: CapEnvId) -> Vec<String> {
    let mut seen: Vec<String> = Vec::new();
    let mut out = Vec::new();
    let mut at = Some(env);
    for _ in 0..=p.cap_envs.len() {
        let Some(id) = at else { break };
        let Some(e) = p.cap_envs.get(id.index()) else {
            break;
        };
        let handled = p
            .bodies
            .iter()
            .any(|b| matches!(b.kind, BodyKind::Handled(_)) && b.cap_env == id);
        for (x, _) in &e.adds {
            let Some(name) = identity(tys, *x) else {
                continue;
            };
            if seen.iter().any(|s| s == name) {
                continue;
            }
            seen.push(name.to_string());
            if handled {
                out.push(name.to_string());
            }
        }
        at = e.parent;
    }
    out
}

/// True if terminator `t` of body `body` is a call of a function value
/// that only a closure can give (`closure_only`): the analysis knows the
/// summaries that it applies.
pub fn runs_closure(p: &Program, body: BodyId, t: &TermKind) -> bool {
    match t {
        TermKind::Call {
            callee: Callee::Value(weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q)),
            ..
        } if q.proj.is_empty() => closure_only(p, None, body, q.local, 0),
        _ => false,
    }
}

/// True if call `at` can run a function value whose handler environment
/// the facts do not know (HENV-SHADOW).
///
/// `at` is a body and its terminator; `env` is the capability environment
/// of the call, and `effect` is the identity of the effect.
///
/// A closure runs with the handlers where it was made (the interpreter
/// takes the handler environment of the closure value). A closure that a
/// call made in the handled body of a local handler H of an effect, and
/// that runs in the handled body of an inner handler H2 of the same
/// effect, performs to H, not to H2. Then each local handler of the chain
/// of the run node gets the effect ([`resolve_all`]).
///
/// The handler environment is known for these values only:
///
/// - a constant (a function item: it runs with the handlers of the run
///   node);
/// - a local that can only hold closures of this function or closures that
///   perform nothing (`closure_only`): such a closure captures the
///   capability of each local handler that it performs through;
/// - a parameter of a function or a closure that gets no other value
///   (`entry_param`): the value existed before the frame, so its handler
///   environment holds no handler of the frame;
/// - a value that was made in this run of the handled body of the innermost
///   local handler of the effect at the call (`made_under`), also through a
///   field or an element: the chain of its maker goes through that handler
///   first.
///
/// The call can run each function value of its arguments (a callee whose
/// summary runs a value, or a function value), and the callee itself for a
/// call of a function value. Each other value counts: for example the result
/// of an operation (a value that a clause gives), or the result of a call in
/// the handled body of an outer handler (`q02`).
pub fn henv_unknown(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    at: (BodyId, &TermKind),
    env: CapEnvId,
    effect: &str,
) -> bool {
    let (body, t) = at;
    let TermKind::Call { callee, args, .. } = t else {
        return false;
    };
    let Some(b) = p.body(body) else {
        return true;
    };
    let inner = match resolve(p, tys, env, effect, true) {
        Dest::Handler { handler, .. } => Some(handler),
        Dest::Past => None,
    };
    let unknown = |op: &weft_ir::Operand| match op {
        weft_ir::Operand::Const(_) => false,
        weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) => {
            let fns = b
                .local(q.local)
                .is_none_or(|d| crate::props::ir_has_fns(tys, d.ty));
            let whole = q.proj.is_empty()
                && ((closure_only(p, Some(sums), body, q.local, 0)
                    && plain_closures(p, tys, sums, (body, q.local), false, 0))
                    || entry_param(p, body, q.local));
            let made =
                inner.is_some_and(|h| made_under(p, tys, sums, (body, q.local), h, effect, 0));
            fns && !whole && !made
        }
    };
    let runs_args = match callee {
        Callee::Value(f) if unknown(f) => return true,
        Callee::Value(_) => true,
        Callee::Fn(f, _) => sums
            .get(*f)
            .map_or(true, |s| !s.runs.is_empty() || s.unknown_runs),
    };
    runs_args && args.iter().any(unknown)
}

/// The bodies that can write a local of body `owner`: the body itself and
/// the bodies that name locals of a parent as upvar locals (clauses,
/// handled bodies and scope bodies).
fn writers(p: &Program, owner: BodyId) -> impl Iterator<Item = (BodyId, &weft_ir::Body)> {
    p.bodies
        .iter()
        .enumerate()
        .map(|(i, b)| (BodyId(u32::try_from(i).unwrap_or(u32::MAX)), b))
        .filter(move |(id, b)| *id == owner || b.kind.has_upvars())
}

/// True if body `b` runs in each run of handled body `handled`: it is that
/// body, or a handled body, a clause or a scope body inside it (no closure
/// body and no function body between them).
fn in_run_of(p: &Program, b: BodyId, handled: BodyId) -> bool {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        if at == handled {
            return true;
        }
        let Some(x) = p.body(at) else {
            return false;
        };
        match (x.kind, x.parent) {
            (BodyKind::Handled(_) | BodyKind::Clause(..) | BodyKind::Scope(_), Some(up)) => at = up,
            _ => return false,
        }
    }
    false
}

/// True if each value that local `at.1` of body `at.0` can hold was made in
/// this run of the handled body of local handler `h`, by code whose
/// capability environment sends the effect with identity `effect` to `h`
/// first (HENV-SHADOW). Then the effect of such a value goes to `h` (or past
/// the function), as [`resolve`] at a run node inside `h` says.
///
/// The local belongs to a body that runs in each run of the handled body
/// (`in_run_of`), so its values do not outlive the run of the handler. Each
/// whole write of it is a constant, a copy of a local with the same property
/// (also of a field or an element of it), an aggregate (also a new closure:
/// its operands are its captures, and it captures the capabilities that it
/// performs through) whose operands with a function part have the same
/// property, or the result of a call of a function item with an IR body
/// through such an environment whose result can be closures that the callee
/// makes and function items only (part `ret.fns`, not empty: a declaration
/// such as `Vec.pop` gives no part), if each argument with a function part
/// has the same property. No write of a part, no reference to the
/// local, and no closure that shares its cell (`shares_cell`): a callee or
/// the closure could put another value into it.
fn made_under(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    at: (BodyId, weft_ir::LocalId),
    h: HandlerId,
    effect: &str,
    depth: usize,
) -> bool {
    if depth > COPY_DEPTH {
        return false;
    }
    let Ok(owner) = super::alpha::owner_local(p, at.0, at.1) else {
        return false;
    };
    let Some(handled) = p.handlers.get(h.index()).map(|d| d.handled) else {
        return false;
    };
    if !in_run_of(p, owner.0, handled) {
        return false;
    }
    let is_owner = |b: BodyId, q: &weft_ir::Place| {
        super::alpha::owner_local(p, b, q.local).ok() == Some(owner)
    };
    let maker = |t: &TermKind| match t {
        TermKind::Call {
            callee: Callee::Fn(f, _),
            caps: CapArgs::Lexical(e),
            ..
        } => {
            let body = p
                .fns
                .get(f.index())
                .is_some_and(|d| d.body.is_some() && d.intrinsic.is_none());
            body && matches!(resolve(p, tys, *e, effect, true), Dest::Handler { handler, .. } if handler == h)
                && sums.get(*f).is_ok_and(|s| {
                    !s.ret.fns.is_empty()
                        && s.ret.fns.iter().all(|x| {
                            matches!(
                                x,
                                crate::analysis::summary::RetFn::Made(_)
                                    | crate::analysis::summary::RetFn::Item(..)
                            )
                        })
                })
        }
        _ => false,
    };
    if shares_cell(p, owner) {
        return false;
    }
    let mut any = false;
    for (bid, b) in writers(p, owner.0) {
        // An operand of an aggregate: a value with a function part must
        // have the same property.
        let part_ok = |op: &weft_ir::Operand| match op {
            weft_ir::Operand::Const(_) => true,
            weft_ir::Operand::Copy(src) | weft_ir::Operand::Move(src) => {
                b.local(src.local)
                    .is_some_and(|d| !crate::props::ir_has_fns(tys, d.ty))
                    || made_under(p, tys, sums, (bid, src.local), h, effect, depth + 1)
            }
        };
        for blk in &b.blocks {
            for s in &blk.stmts {
                let weft_ir::StmtKind::Assign(q, rv) = &s.kind else {
                    continue;
                };
                if matches!(rv, weft_ir::Rvalue::Ref(src) if is_owner(bid, src)) {
                    return false;
                }
                if !is_owner(bid, q) {
                    continue;
                }
                if !q.proj.is_empty() {
                    return false;
                }
                any = true;
                let ok = match rv {
                    weft_ir::Rvalue::Aggregate(_, ops) => ops.iter().all(&part_ok),
                    weft_ir::Rvalue::Use(op) => part_ok(op),
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
            if let Some(q) = term_dest(&blk.term.kind).filter(|q| is_owner(bid, q)) {
                // A closure that the callee makes can hold the arguments, also
                // behind a reference (`of_field(&h)`): it runs their
                // values with the handlers where they were made (hole hunt
                // round 26).
                let args_ok = match &blk.term.kind {
                    TermKind::Call { args, .. } => args.iter().all(&part_ok),
                    _ => false,
                };
                if !q.proj.is_empty() || !maker(&blk.term.kind) || !args_ok {
                    return false;
                }
                any = true;
            }
        }
    }
    any
}

/// The made-site rule of plan stage R0z O97B, part 2.
///
/// True if each value that local `at.1` of body `at.0` can hold is a
/// closure that a callee made outside the handled body of local handler `h`.
/// Such a closure
/// performs with the handlers of the call that made it, so `h` is no
/// destination of its effects.
///
/// It is a must scan, fail-closed: each write of the local (through copies
/// of locals with the same property, up to `COPY_DEPTH`) is the result of
/// a call of a function item with a body whose result gives back only
/// closures that it made, in a body that is not inside the handled body of
/// `h` and is not a clause. No reference to the local, no write of a part of
/// it, and no closure that shares its cell.
pub fn made_outside(
    p: &Program,
    sums: &Summaries,
    at: (BodyId, weft_ir::LocalId),
    h: HandlerId,
    depth: usize,
) -> bool {
    if depth > COPY_DEPTH {
        return false;
    }
    let Ok(owner) = super::alpha::owner_local(p, at.0, at.1) else {
        return false;
    };
    let Some(handled) = p.handlers.get(h.index()).map(|d| d.handled) else {
        return false;
    };
    if shares_cell(p, owner) {
        return false;
    }
    // True if body `b` is the handled body of `h` or a body inside it.
    let inside = |b: BodyId| {
        let mut x = Some(b);
        for _ in 0..=p.bodies.len() {
            match x {
                Some(y) if y == handled => return true,
                Some(y) => x = p.body(y).and_then(|d| d.parent),
                None => return false,
            }
        }
        true
    };
    let is_owner = |b: BodyId, q: &weft_ir::Place| {
        super::alpha::owner_local(p, b, q.local).ok() == Some(owner)
    };
    let maker = |t: &TermKind| match t {
        TermKind::Call {
            callee: Callee::Fn(f, _),
            ..
        } => {
            p.fns
                .get(f.index())
                .is_some_and(|d| d.body.is_some() && d.intrinsic.is_none())
                && sums.get(*f).is_ok_and(|s| {
                    !s.ret.fns.is_empty()
                        && s.ret
                            .fns
                            .iter()
                            .all(|x| matches!(x, crate::analysis::summary::RetFn::Made(_)))
                })
        }
        _ => false,
    };
    let mut any = false;
    for (bid, b) in writers(p, owner.0) {
        let wrote = b.blocks.iter().any(|blk| {
            blk.stmts.iter().any(|s| match &s.kind {
                weft_ir::StmtKind::Assign(q, rv) => {
                    is_owner(bid, q)
                        || matches!(rv, weft_ir::Rvalue::Ref(src) if is_owner(bid, src))
                }
                _ => false,
            }) || term_dest(&blk.term.kind).is_some_and(|q| is_owner(bid, q))
        });
        if !wrote {
            continue;
        }
        if inside(bid) || matches!(b.kind, BodyKind::Clause(..)) {
            return false;
        }
        for blk in &b.blocks {
            for s in &blk.stmts {
                let weft_ir::StmtKind::Assign(q, rv) = &s.kind else {
                    continue;
                };
                if matches!(rv, weft_ir::Rvalue::Ref(src) if is_owner(bid, src)) {
                    return false;
                }
                if !is_owner(bid, q) {
                    continue;
                }
                if !q.proj.is_empty() {
                    return false;
                }
                any = true;
                let ok = match rv {
                    weft_ir::Rvalue::Use(
                        weft_ir::Operand::Copy(src) | weft_ir::Operand::Move(src),
                    ) if src.proj.is_empty() => {
                        made_outside(p, sums, (bid, src.local), h, depth + 1)
                    }
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
            if let Some(q) = term_dest(&blk.term.kind).filter(|q| is_owner(bid, q)) {
                if !q.proj.is_empty() || !maker(&blk.term.kind) {
                    return false;
                }
                any = true;
            }
        }
    }
    any
}

/// The made-site rule of a run of a function value (issue #120).
///
/// A closure runs with the handlers of the capability environment where it
/// was made (`ClosureDecl::cap_env`), not with the handlers of the run node.
/// This gives the destinations of the effect with identity `effect` of call
/// `at` (a body and its call of a function value) in the capability
/// environment `env`, if the facts know where each value that the call can
/// run was made (`made_envs`), and each such environment is on the chain
/// of `env`: [`resolve_all`] in each such environment, and past the
/// function, less each handler that [`run_dests`] does not give.
/// Else `None`, and the caller uses [`run_dests`] (fail-closed).
///
/// A handler of the run node whose handled body starts after the closure
/// was made is not on the chain of the environment of the closure, so it
/// is no destination (`pr4`, `m4b` of stage O97B).
///
/// `old` is the result of [`run_dests`] for the same call and effect.
fn made_site_dests(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    at: (BodyId, &TermKind),
    env: CapEnvId,
    effect: &str,
    old: &[Dest],
) -> Option<Vec<Dest>> {
    let (body, t) = at;
    let TermKind::Call { callee, args, .. } = t else {
        return None;
    };
    let b = p.body(body)?;
    let mut envs = std::collections::BTreeSet::new();
    match callee {
        // The call runs the closure, and the closure runs the arguments in
        // its own frame.
        Callee::Value(weft_ir::Operand::Copy(f) | weft_ir::Operand::Move(f))
            if f.proj.is_empty() =>
        {
            if !made_envs(p, tys, sums, (body, f.local), 0, &mut envs)
                || !args
                    .iter()
                    .all(|op| arg_made(p, tys, sums, body, op, 0, &mut envs))
            {
                return None;
            }
        }
        Callee::Value(_) => return None,
        // The callee runs the arguments. A function item, or a value of a
        // caller, runs with the handlers of the call. The summary must say
        // that the callee runs only the arguments themselves: not a value
        // that a run of an argument gives back (a function item there runs
        // with the handlers of the call), and no value that it does not
        // know (for example a closure that a clause gives).
        Callee::Fn(g, _) => {
            let only_args = sums
                .get(*g)
                .is_ok_and(|s| !s.unknown_runs && s.runs.iter().all(|r| !r.result && !r.capture));
            if !only_args {
                return None;
            }
            for op in args {
                let fns = match op {
                    weft_ir::Operand::Const(weft_ir::Const::Fn(..)) => true,
                    weft_ir::Operand::Const(_) => false,
                    weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) => b
                        .local(q.local)
                        .is_none_or(|d| crate::props::ir_has_fns(tys, d.ty)),
                };
                if !fns {
                    continue;
                }
                let known = match op {
                    weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) if q.proj.is_empty() => {
                        if entry_param(p, body, q.local) {
                            envs.insert(env);
                            true
                        } else if let Some(items) = const_items(p, body, q.local) {
                            // A function item that cannot perform the
                            // effect adds no destination (`apply2(k, calm)`).
                            if items.iter().any(|g| item_may(sums, *g, effect)) {
                                envs.insert(env);
                            }
                            true
                        } else {
                            made_envs(p, tys, sums, (body, q.local), 0, &mut envs)
                        }
                    }
                    weft_ir::Operand::Const(c) => {
                        if !matches!(c, weft_ir::Const::Fn(g, _) if !item_may(sums, *g, effect)) {
                            envs.insert(env);
                        }
                        true
                    }
                    weft_ir::Operand::Copy(_) | weft_ir::Operand::Move(_) => false,
                };
                if !known {
                    return None;
                }
            }
        }
    }
    // The decision is verified (`weft_verified::eff_sites::made_site_core`,
    // L5 part 2): each made environment must be on the chain of `env` (an
    // index of the chain), and there must be one at least. The result has
    // each local handler of the effect on the chain of each such
    // environment (`resolve_all`), not only the first one: a value made in
    // an earlier run of a handled body performs past the handler of that
    // run, which has ended. Both this set and [`run_dests`] (with past the
    // function) hold each destination, so their intersection does too.
    // [`run_dests`] knows a value that was made in this run of the handled
    // body of the innermost handler (`made_under`): then the outer handlers
    // go (`fp01`, `fp03` of HENV-SHADOW).
    let (ids, rows) = env_chain(p, tys, env, effect);
    let made: Vec<usize> = envs
        .iter()
        .map(|m| ids.iter().position(|x| x == m).unwrap_or(ids.len()))
        .collect();
    let old: Vec<u64> = old
        .iter()
        .filter_map(|d| match d {
            Dest::Handler { handler, .. } => Some(u64::from(handler.0)),
            Dest::Past => None,
        })
        .collect();
    let hs = weft_verified::eff_sites::made_site_core(&rows, &made, &old)?;
    let mut out = handler_dests(&hs, true);
    out.push(Dest::Past);
    out.sort();
    out.dedup();
    Some(out)
}

/// The destinations of an effect of a function value that a call runs.
///
/// `effect` is the identity of the effect, `at` the call, and `env` its
/// capability environment. It is `made_site_dests` if the facts know
/// where each value was made, else [`run_dests`].
///
/// `made_site_dests` gives only handlers that [`run_dests`] gives, and past
/// the function. So if [`run_dests`] gives no handler, the result is only past
/// the function, and the walk of the places where the values were made does
/// not run. That walk looks at each closure of the program, and most calls
/// have no local handler.
pub fn value_run_dests(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    at: (BodyId, &TermKind),
    env: CapEnvId,
    effect: &str,
) -> Vec<Dest> {
    let old = run_dests(p, tys, sums, at, env, effect);
    if old == [Dest::Past] {
        return old;
    }
    made_site_dests(p, tys, sums, at, env, effect, &old).unwrap_or(old)
}

/// True if the function values of operand `op` of body `body` are known for
/// the made-site rule (issue #120), and adds their environments to `out`.
///
/// A constant (a function item runs with the handlers of the closure that
/// runs it, or of the call that makes a closure), a value with no function
/// part, a parameter that gets no other value (`entry_param`: a value of a
/// caller, made outside each local handler), or a local of [`made_envs`].
fn arg_made(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    op: &weft_ir::Operand,
    depth: usize,
    out: &mut std::collections::BTreeSet<CapEnvId>,
) -> bool {
    match op {
        weft_ir::Operand::Const(_) => true,
        weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) => {
            let fns = p
                .body(body)
                .and_then(|b| b.local(q.local))
                .is_none_or(|d| crate::props::ir_has_fns(tys, d.ty));
            !fns || (q.proj.is_empty()
                && (entry_param(p, body, q.local)
                    || consts_only(p, body, q.local)
                    || made_envs(p, tys, sums, (body, q.local), depth + 1, out)))
        }
    }
}

/// True if each value that local `at.1` of body `at.0` can hold is a
/// closure whose capability environment the facts know (issue #120), and
/// adds each such environment to `out`. It is a must scan, fail-closed.
///
/// Each write of the local is:
///
/// - a new closure: its environment is `ClosureDecl::cap_env`. Each capture
///   with a function part must be known too ([`arg_made`]), and no body
///   writes it (`writes_capture`): the closure runs that value, which
///   performs through its own environment;
/// - a copy of a local with the same property (up to `COPY_DEPTH`);
/// - the result of a call of a function item with an IR body whose result
///   gives back only closures that it made (`RetFn::Made`): a closure that
///   the call made has the environment of the call around its own
///   environment. Each argument with a function part must be known too.
///
/// No write in a clause, no reference to the local, no write of a part of
/// it, and no closure that shares its cell (`shares_cell`).
fn made_envs(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    at: (BodyId, weft_ir::LocalId),
    depth: usize,
    out: &mut std::collections::BTreeSet<CapEnvId>,
) -> bool {
    if depth > COPY_DEPTH {
        return false;
    }
    let Ok(owner) = super::alpha::owner_local(p, at.0, at.1) else {
        return false;
    };
    if shares_cell(p, owner) {
        return false;
    }
    let is_owner = |b: BodyId, q: &weft_ir::Place| {
        super::alpha::owner_local(p, b, q.local).ok() == Some(owner)
    };
    let mut any = false;
    for (bid, b) in writers(p, owner.0) {
        let clause = matches!(b.kind, BodyKind::Clause(..));
        for blk in &b.blocks {
            for s in &blk.stmts {
                let weft_ir::StmtKind::Assign(q, rv) = &s.kind else {
                    continue;
                };
                if matches!(rv, weft_ir::Rvalue::Ref(src) if is_owner(bid, src)) {
                    return false;
                }
                if !is_owner(bid, q) {
                    continue;
                }
                if clause || !q.proj.is_empty() {
                    return false;
                }
                any = true;
                let ok = match rv {
                    weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(c), _) => {
                        made_closure(p, tys, sums, *c, depth, out)
                    }
                    weft_ir::Rvalue::Use(
                        weft_ir::Operand::Copy(src) | weft_ir::Operand::Move(src),
                    ) if src.proj.is_empty() => {
                        made_envs(p, tys, sums, (bid, src.local), depth + 1, out)
                    }
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
            if let Some(q) = term_dest(&blk.term.kind).filter(|q| is_owner(bid, q)) {
                if clause || !q.proj.is_empty() {
                    return false;
                }
                any = true;
                if !made_by_call(p, tys, sums, bid, &blk.term.kind, depth, out) {
                    return false;
                }
            }
        }
    }
    any
}

/// [`made_envs`] for a new closure `c`.
fn made_closure(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    c: weft_ir::ClosureId,
    depth: usize,
    out: &mut std::collections::BTreeSet<CapEnvId>,
) -> bool {
    let Some(decl) = p.closures.get(c.index()) else {
        return false;
    };
    out.insert(decl.cap_env);
    decl.captures
        .iter()
        .enumerate()
        .all(|(k, cap)| match cap.mode {
            weft_ir::CaptureMode::Cap | weft_ir::CaptureMode::Kont => true,
            _ => {
                let op = weft_ir::Operand::Copy(cap.source.clone());
                let fns = p
                    .body(decl.maker)
                    .and_then(|b| b.local(cap.source.local))
                    .is_none_or(|d| crate::props::ir_has_fns(tys, d.ty));
                !fns || (!writes_capture(p, decl, k)
                    && arg_made(p, tys, sums, decl.maker, &op, depth, out))
            }
        })
}

/// [`made_envs`] for the result of terminator `t` of body `body`.
fn made_by_call(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    t: &TermKind,
    depth: usize,
    out: &mut std::collections::BTreeSet<CapEnvId>,
) -> bool {
    let TermKind::Call {
        callee: Callee::Fn(f, _),
        args,
        caps: CapArgs::Lexical(env),
        ..
    } = t
    else {
        return false;
    };
    if !p
        .fns
        .get(f.index())
        .is_some_and(|d| d.body.is_some() && d.intrinsic.is_none())
    {
        return false;
    }
    let Ok(sum) = sums.get(*f) else {
        return false;
    };
    if sum.ret.fns.is_empty() {
        return false;
    }
    for x in &sum.ret.fns {
        match x {
            crate::analysis::summary::RetFn::Made(_) => {}
            // The result can be the value of argument `i` itself (or a
            // closure that captures it): it must be a closure whose
            // environment the facts know. A function item there would run
            // with the handlers of the run node.
            // The callee gives back only closures that it makes: a `Param`
            // or an `Item` part is a value that such a closure captures, and it runs in
            // the frame of the closure (the arguments are checked below).
            crate::analysis::summary::RetFn::Param(_)
            | crate::analysis::summary::RetFn::Item(..)
                if fresh_result(p, *f) => {}
            crate::analysis::summary::RetFn::Param(i) => {
                // `RetFn::Param` also stands for a value that a run of the
                // argument gives back (`FnVal::ParamResult`): the result
                // type of the argument must have no function part.
                let known = match args.get(*i as usize) {
                    Some(weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q))
                        if q.proj.is_empty() =>
                    {
                        let plain_ret = p
                            .body(body)
                            .and_then(|b| b.local(q.local))
                            .and_then(|d| tys.try_get(d.ty))
                            .is_some_and(|t| match t {
                                weft_ir::Ty::Fn(fty) => !crate::props::ir_has_fns(tys, fty.ret),
                                _ => false,
                            });
                        plain_ret && made_envs(p, tys, sums, (body, q.local), depth + 1, out)
                    }
                    _ => false,
                };
                if !known {
                    return false;
                }
            }
            crate::analysis::summary::RetFn::Item(..)
            | crate::analysis::summary::RetFn::Capture(_)
            | crate::analysis::summary::RetFn::Unknown => return false,
        }
    }
    out.insert(*env);
    args.iter()
        .all(|op| arg_made(p, tys, sums, body, op, depth, out))
}

/// True if each write of local `l` of body `body` is a whole constant (a
/// function item there): no other write, no write of a part, no reference
/// to it, and no closure that shares its cell. As an argument or a capture
/// it is like a function item constant ([`arg_made`]).
fn consts_only(p: &Program, body: BodyId, l: weft_ir::LocalId) -> bool {
    const_items(p, body, l).is_some()
}

/// The function items of [`consts_only`] local `l` of body `body`, or `None`
/// if the local is not `consts_only`. A constant that is not a function
/// item gives no item.
fn const_items(p: &Program, body: BodyId, l: weft_ir::LocalId) -> Option<Vec<weft_ir::FnId>> {
    let owner = super::alpha::owner_local(p, body, l).ok()?;
    if shares_cell(p, owner) {
        return None;
    }
    let is_owner = |b: BodyId, q: &weft_ir::Place| {
        super::alpha::owner_local(p, b, q.local).ok() == Some(owner)
    };
    let mut items = Vec::new();
    let mut any = false;
    for (bid, b) in writers(p, owner.0) {
        for blk in &b.blocks {
            for s in &blk.stmts {
                let weft_ir::StmtKind::Assign(q, rv) = &s.kind else {
                    continue;
                };
                if matches!(rv, weft_ir::Rvalue::Ref(src) if is_owner(bid, src)) {
                    return None;
                }
                if !is_owner(bid, q) {
                    continue;
                }
                if !q.proj.is_empty() {
                    return None;
                }
                match rv {
                    weft_ir::Rvalue::Use(weft_ir::Operand::Const(weft_ir::Const::Fn(g, _))) => {
                        items.push(*g);
                    }
                    weft_ir::Rvalue::Use(weft_ir::Operand::Const(_)) => {}
                    _ => return None,
                }
                any = true;
            }
            if term_dest(&blk.term.kind).is_some_and(|q| is_owner(bid, q)) {
                return None;
            }
        }
    }
    any.then_some(items)
}

/// True if a run of function item `g` can perform the effect with identity
/// `effect` (also a failure, for `FAIL`), or run a function value: its
/// summary says so, or it has no summary.
fn item_may(sums: &Summaries, g: weft_ir::FnId, effect: &str) -> bool {
    sums.get(g).map_or(true, |s| {
        !s.runs.is_empty()
            || s.unknown_runs
            || s.performs.iter().any(|pf| pf.effect == effect)
            || s.aborts.iter().any(|a| match a {
                Abort::Perform(pf) => pf.effect == effect,
                Abort::Raises => effect == FAIL,
                Abort::Assert => false,
            })
    })
}

/// True if each value that function `f` gives back is a closure that its
/// body makes (issue #120): each write of the result local `_0` is a new
/// closure, or a copy of a local with the same property ([`fresh_local`]).
/// A parameter of `f` can then be in the result only as a capture of such a
/// closure.
fn fresh_result(p: &Program, f: weft_ir::FnId) -> bool {
    p.fns
        .get(f.index())
        .and_then(|d| d.body)
        .is_some_and(|fb| fresh_local(p, fb, weft_ir::LocalId(0), 0))
}

/// True if each value of local `l` of body `body` is a closure that the
/// program makes there: each write is a new closure or a copy of a local
/// with the same property (up to `COPY_DEPTH`). No other write, no write of
/// a part, no reference to the local, and no closure that shares its cell
/// (`shares_cell`).
fn fresh_local(p: &Program, body: BodyId, l: weft_ir::LocalId, depth: usize) -> bool {
    if depth > COPY_DEPTH {
        return false;
    }
    let Ok(owner) = super::alpha::owner_local(p, body, l) else {
        return false;
    };
    if shares_cell(p, owner) {
        return false;
    }
    let is_owner = |b: BodyId, q: &weft_ir::Place| {
        super::alpha::owner_local(p, b, q.local).ok() == Some(owner)
    };
    let mut any = false;
    for (bid, b) in writers(p, owner.0) {
        for blk in &b.blocks {
            for s in &blk.stmts {
                let weft_ir::StmtKind::Assign(q, rv) = &s.kind else {
                    continue;
                };
                if matches!(rv, weft_ir::Rvalue::Ref(src) if is_owner(bid, src)) {
                    return false;
                }
                if !is_owner(bid, q) {
                    continue;
                }
                if !q.proj.is_empty() {
                    return false;
                }
                any = true;
                let ok = match rv {
                    weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(_), _) => true,
                    weft_ir::Rvalue::Use(
                        weft_ir::Operand::Copy(src) | weft_ir::Operand::Move(src),
                    ) if src.proj.is_empty() => fresh_local(p, bid, src.local, depth + 1),
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
            if term_dest(&blk.term.kind).is_some_and(|q| is_owner(bid, q)) {
                return false;
            }
        }
    }
    any
}

/// True if a capture of mode `mode` shares the cell of its variable.
const fn sharing(mode: weft_ir::CaptureMode) -> bool {
    !matches!(
        mode,
        weft_ir::CaptureMode::ByMove | weft_ir::CaptureMode::Cap
    )
}

/// True if a closure shares the cell of local `owner` (a `ByRef`, `Kept` or
/// `Kont` capture of it) and can write the cell (`writes_capture`)
/// (HENV-SHADOW).
fn shares_cell(p: &Program, owner: (BodyId, weft_ir::LocalId)) -> bool {
    p.closures.iter().any(|c| {
        c.captures.iter().enumerate().any(|(k, cap)| {
            sharing(cap.mode)
                && super::alpha::owner_local(p, c.maker, cap.source.local).ok() == Some(owner)
                && writes_capture(p, c, k)
        })
    })
}

/// True if the body of closure `c` (or a body with upvar locals inside it)
/// can write capture `k` of its environment: a write of a place below
/// `env.k`, a reference to such a place, or a closure that captures such a
/// place again and shares its cell.
fn writes_capture(p: &Program, c: &weft_ir::ClosureDecl, k: usize) -> bool {
    writes_capture_by(p, c, k, None)
}

/// [`writes_capture`], but a closure that captures the place again and
/// shares its cell counts only if it can write that capture too (to depth
/// [`COPY_DEPTH`], issue #148).
fn writes_capture_deep(p: &Program, c: &weft_ir::ClosureDecl, k: usize, depth: usize) -> bool {
    writes_capture_by(p, c, k, Some(depth))
}

/// [`writes_capture`] (`deep` is `None`) or [`writes_capture_deep`] (`deep`
/// is the depth).
fn writes_capture_by(p: &Program, c: &weft_ir::ClosureDecl, k: usize, deep: Option<usize>) -> bool {
    if deep.is_some_and(|d| d > COPY_DEPTH) {
        return true;
    }
    let Some(env) = p.body(c.body).and_then(|b| {
        b.locals
            .iter()
            .position(|d| matches!(d.kind, weft_ir::LocalKind::Env))
            .and_then(|i| u32::try_from(i).ok())
            .map(weft_ir::LocalId)
    }) else {
        return true;
    };
    let at_k = |b: BodyId, q: &weft_ir::Place| {
        super::alpha::owner_local(p, b, q.local).ok() == Some((c.body, env))
            && matches!(q.proj.first(), Some(weft_ir::Proj::Field(i)) if i.index() == k)
    };
    let in_bodies = writers(p, c.body).any(|(bid, b)| {
        b.blocks.iter().any(|blk| {
            blk.stmts.iter().any(|s| match &s.kind {
                weft_ir::StmtKind::Assign(q, rv) => {
                    at_k(bid, q) || matches!(rv, weft_ir::Rvalue::Ref(src) if at_k(bid, src))
                }
                _ => false,
            }) || term_dest(&blk.term.kind).is_some_and(|q| at_k(bid, q))
        })
    });
    in_bodies
        || p.closures.iter().any(|d| {
            d.captures.iter().enumerate().any(|(j, cap)| {
                sharing(cap.mode)
                    && at_k(d.maker, &cap.source)
                    && deep.is_none_or(|n| {
                        // A capture of a place below `env.k` (not `env.k`
                        // itself) can write a part of it.
                        cap.source.proj.len() != 1 || writes_capture_by(p, d, j, Some(n + 1))
                    })
            })
        })
}

/// True if the closures that local `l` of body `body` can hold (the local
/// is `closure_only`) capture no value with a function part other than a
/// local with the same property, and no closure shares the cell of the
/// local (`shares_cell`). A closure captures the capability of each local
/// handler that it performs through, but another function value that it
/// captures runs with the handlers where that value was made (HENV-SHADOW).
///
/// With `items`, a capture of a local that can only hold function items
/// ([`item_only`]) counts too (issue #148). Such a closure runs the item
/// with the handlers where the closure was made, so the handler
/// environment of the closure is not known for HENV-SHADOW: only the
/// effects of the closure use `items` ([`value_effects`]), and the analysis
/// finds the effects of the item.
fn plain_closures(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    (body, l): (BodyId, weft_ir::LocalId),
    items: bool,
    depth: usize,
) -> bool {
    if depth > COPY_DEPTH {
        return false;
    }
    let Ok(owner) = super::alpha::owner_local(p, body, l) else {
        return false;
    };
    if shares_cell(p, owner) {
        return false;
    }
    let is_owner = |b: BodyId, q: &weft_ir::Place| {
        super::alpha::owner_local(p, b, q.local).ok() == Some(owner)
    };
    writers(p, owner.0).all(|(bid, b)| {
        b.blocks.iter().all(|blk| {
            blk.stmts.iter().all(|s| match &s.kind {
                weft_ir::StmtKind::Assign(q, rv) if is_owner(bid, q) => match rv {
                    weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(cid), ops) => {
                        let decl = p.closures.get(cid.index());
                        ops.iter().enumerate().all(|(k, op)| match op {
                            weft_ir::Operand::Const(_) => true,
                            weft_ir::Operand::Copy(src) | weft_ir::Operand::Move(src) => {
                                b.local(src.local)
                                    .is_some_and(|d| !crate::props::ir_has_fns(tys, d.ty))
                                    || (src.proj.is_empty()
                                        && closure_only(p, Some(sums), bid, src.local, 0)
                                        && plain_closures(
                                            p,
                                            tys,
                                            sums,
                                            (bid, src.local),
                                            items,
                                            depth + 1,
                                        ))
                                    || (items
                                        && decl.is_some_and(|c| !writes_capture_deep(p, c, k, 0))
                                        && item_source(p, tys, sums, bid, src, 0))
                            }
                        })
                    }
                    weft_ir::Rvalue::Use(
                        weft_ir::Operand::Copy(src) | weft_ir::Operand::Move(src),
                    ) => plain_closures(p, tys, sums, (bid, src.local), items, depth + 1),
                    _ => true,
                },
                _ => true,
            })
        })
    })
}

/// True if place `src` of body `body`, a capture operand of a new closure,
/// can only hold function items that the analysis finds where the closure
/// is made (issue #148).
///
/// The place is a local ([`item_only`]) or a field `env.k` of the
/// environment of the closure that `body` is or is in (a `Kept` or `ByMove` capture
/// that the closure body does not write, whose source has the same
/// property).
fn item_source(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    src: &weft_ir::Place,
    depth: usize,
) -> bool {
    if depth > COPY_DEPTH {
        return false;
    }
    if src.proj.is_empty() {
        let env = p
            .body(body)
            .and_then(|b| b.local(src.local))
            .is_some_and(|d| matches!(d.kind, weft_ir::LocalKind::Env));
        return !env && item_only(p, (tys, sums), (body, src.local), RowOf::Own, depth);
    }
    let [weft_ir::Proj::Field(k)] = src.proj.as_slice() else {
        return false;
    };
    // The environment local, also through upvar locals of a body in the
    // closure body (a handled body or a clause).
    let Ok((cb, el)) = super::alpha::owner_local(p, body, src.local) else {
        return false;
    };
    let env = p
        .body(cb)
        .and_then(|b| b.local(el))
        .is_some_and(|d| matches!(d.kind, weft_ir::LocalKind::Env));
    let Some(c) = p.closures.iter().find(|c| c.body == cb) else {
        return false;
    };
    let Some(cap) = c.captures.get(k.index()) else {
        return false;
    };
    env && matches!(
        cap.mode,
        weft_ir::CaptureMode::Kept | weft_ir::CaptureMode::ByMove
    ) && !writes_capture_deep(p, c, k.index(), 0)
        && item_source(p, tys, sums, c.maker, &cap.source, depth + 1)
}

/// True if local `l` of body `body` (also through upvar locals) can only
/// hold function items, and each closure that captures it sees only the
/// values that the local can hold where the closure is made (issue #148).
///
/// Each write of the local is a function item or a copy of a local with
/// the same property. A body can take a reference to the local, because no
/// write goes through the whole target of a reference ([`writes_pointee`]).
/// No closure shares its cell and can write it (as [`shares_cell`], with
/// [`writes_capture_deep`]). With more than one write, all writes are in
/// one body and no write comes after a closure that captures the local is
/// made ([`no_write_after_make`]). A parameter, a result of a terminator
/// and each other value give false.
fn item_only(
    p: &Program,
    (tys, sums): (&TyTable, &Summaries),
    (body, l): (BodyId, weft_ir::LocalId),
    row: RowOf<'_>,
    depth: usize,
) -> bool {
    if depth > COPY_DEPTH {
        return false;
    }
    let Ok(owner) = super::alpha::owner_local(p, body, l) else {
        return false;
    };
    // The row of the type of the captured local: the closure gets the
    // capabilities of that row only (`irbuild::caps`). A copy keeps the row
    // of the first local.
    let ty = p.body(owner.0).and_then(|b| b.local(owner.1)).map(|d| d.ty);
    let own_row = match ty.and_then(|t| tys.try_get(t)) {
        Some(weft_ir::Ty::Fn(f)) => f.row.as_deref(),
        _ => None,
    };
    let row = match row {
        RowOf::Own => own_row,
        RowOf::Kept(r) => r,
    };
    let user = p
        .body(owner.0)
        .and_then(|b| b.local(owner.1))
        .is_some_and(|d| {
            matches!(
                d.kind,
                weft_ir::LocalKind::User | weft_ir::LocalKind::Temp(_)
            )
        });
    // A closure that shares the cell and can write it (`shares_cell`, with
    // `writes_capture_deep`).
    let shared = p.closures.iter().any(|c| {
        c.captures.iter().enumerate().any(|(k, cap)| {
            sharing(cap.mode)
                && super::alpha::owner_local(p, c.maker, cap.source.local).ok() == Some(owner)
                && writes_capture_deep(p, c, k, 0)
        })
    });
    if !user || shared {
        return false;
    }
    let is_owner = |b: BodyId, q: &weft_ir::Place| {
        super::alpha::owner_local(p, b, q.local).ok() == Some(owner)
    };
    let mut writes = Vec::new();
    for (i, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        for blk in &b.blocks {
            for s in &blk.stmts {
                let weft_ir::StmtKind::Assign(q, rv) = &s.kind else {
                    continue;
                };
                if matches!(rv, weft_ir::Rvalue::Ref(src) if is_owner(bid, src))
                    && writes_pointee(p)
                {
                    return false;
                }
                if !is_owner(bid, q) {
                    continue;
                }
                writes.push(bid);
                let item = q.proj.is_empty()
                    && match rv {
                        weft_ir::Rvalue::Use(weft_ir::Operand::Const(weft_ir::Const::Fn(g, _))) => {
                            item_in_row(tys, sums, *g, row)
                        }
                        weft_ir::Rvalue::Use(
                            weft_ir::Operand::Copy(src) | weft_ir::Operand::Move(src),
                        ) if src.proj.is_empty() => item_only(
                            p,
                            (tys, sums),
                            (bid, src.local),
                            RowOf::Kept(row),
                            depth + 1,
                        ),
                        _ => false,
                    };
                if !item {
                    return false;
                }
            }
            if term_dest(&blk.term.kind).is_some_and(|q| is_owner(bid, q)) {
                return false;
            }
        }
    }
    match writes.as_slice() {
        [] => false,
        [_] => true,
        [w, rest @ ..] => rest.iter().all(|x| x == w) && no_write_after_make(p, *w, &is_owner),
    }
}

/// True if no write of a local (`is_owner`, all writes in body `body`) can
/// come after a closure that captures the local is made (issue #148, a
/// local with more than one write). The analysis applies the values that
/// the local can hold where the closure is made, so a later write that the
/// closure sees (a capture that shares the cell) is not in them. Each such
/// closure must be made in `body`, and no write can be reached from the
/// statement that makes it (also through a loop).
fn no_write_after_make(
    p: &Program,
    body: BodyId,
    is_owner: &dyn Fn(BodyId, &weft_ir::Place) -> bool,
) -> bool {
    let Some(b) = p.body(body) else {
        return false;
    };
    let writes_from = |blk: &weft_ir::Block, from: usize| {
        blk.stmts
            .iter()
            .skip(from)
            .any(|s| matches!(&s.kind, weft_ir::StmtKind::Assign(q, _) if is_owner(body, q)))
    };
    // The blocks reachable from the end of `blk` (also `blk` itself through
    // a loop) have no write.
    let none_after = |blk: &weft_ir::Block| {
        let mut seen = vec![false; b.blocks.len()];
        let mut work = blk.term.kind.successors();
        while let Some(n) = work.pop() {
            let (Some(nb), Some(mark)) = (b.blocks.get(n.index()), seen.get_mut(n.index())) else {
                return false;
            };
            if std::mem::replace(mark, true) {
                continue;
            }
            if writes_from(nb, 0) {
                return false;
            }
            work.extend(nb.term.kind.successors());
        }
        true
    };
    p.closures.iter().enumerate().all(|(cid, c)| {
        if !c.captures.iter().any(|cap| is_owner(c.maker, &cap.source)) {
            return true;
        }
        c.maker == body
            && b.blocks.iter().all(|blk| {
                blk.stmts.iter().enumerate().all(|(si, st)| {
                    let made = matches!(
                        &st.kind,
                        weft_ir::StmtKind::Assign(
                            _,
                            weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(id), _),
                        ) if id.index() == cid
                    );
                    !made || (!writes_from(blk, si + 1) && none_after(blk))
                })
            })
    })
}

/// The row that [`item_only`] checks the items against.
#[derive(Clone, Copy)]
enum RowOf<'a> {
    /// The row of the type of the local itself.
    Own,
    /// The row of the type of the captured local that the copies go to
    /// (`None`: no stated row).
    Kept(Option<&'a [weft_ir::EffectId]>),
}

/// True if function item `g` can perform only effects of `row` (a stated
/// row), or `row` is `None` (no stated row: a closure that runs the value
/// gets each capability). A local can get an item with more effects than
/// the row that its type has from its first value, and a closure that
/// captures the local then has no capability for them (issue #148).
fn item_in_row(
    tys: &TyTable,
    sums: &Summaries,
    g: weft_ir::FnId,
    row: Option<&[weft_ir::EffectId]>,
) -> bool {
    let Some(row) = row else {
        return true;
    };
    let in_row = |effect: &str| row.iter().any(|&e| identity(tys, e) == Some(effect));
    // The effects of a value that the item runs: a parameter gets a value
    // of the code in the closure body (its capabilities come from that
    // code), so only a run of a value that the item does not know counts.
    sums.get(g).is_ok_and(|s| {
        !s.unknown_runs
            && s.performs.iter().all(|pf| in_row(&pf.effect))
            && s.aborts.iter().all(|a| match a {
                Abort::Perform(pf) => in_row(&pf.effect),
                Abort::Raises => in_row(FAIL) || !tys.effects().iter().any(|d| d.identity == FAIL),
                Abort::Assert => true,
            })
    })
}

/// True if a statement or a terminator of program `p` writes the whole
/// target of a reference: its place ends with a `Deref` step. The source
/// language has no such write (an assignment `r = v` to a reference `r`
/// writes `r`), but the check does not depend on this.
fn writes_pointee(p: &Program) -> bool {
    let whole = |q: &weft_ir::Place| matches!(q.proj.last(), Some(weft_ir::Proj::Deref(_)));
    p.bodies.iter().any(|b| {
        b.blocks.iter().any(|blk| {
            blk.stmts.iter().any(|s| match &s.kind {
                weft_ir::StmtKind::Assign(q, _) => whole(q),
                _ => false,
            }) || term_dest(&blk.term.kind).is_some_and(whole)
        })
    })
}

/// True if local `l` of body `body` is a parameter of a function or a
/// closure (also through upvar locals) that no statement and no terminator
/// of the program writes: its value is the value of the call. Only the body
/// of the parameter and the bodies with upvar locals can write it.
fn entry_param(p: &Program, body: BodyId, l: weft_ir::LocalId) -> bool {
    let Ok(owner) = super::alpha::owner_local(p, body, l) else {
        return false;
    };
    let param = p.body(owner.0).is_some_and(|b| {
        matches!(b.kind, BodyKind::Fn(_) | BodyKind::Closure(_))
            && b.local(owner.1)
                .is_some_and(|d| matches!(d.kind, weft_ir::LocalKind::Param(_)))
    });
    if !param {
        return false;
    }
    let writes = |b: BodyId, q: &weft_ir::Place| {
        super::alpha::owner_local(p, b, q.local).ok() == Some(owner)
    };
    !writers(p, owner.0).any(|(bid, b)| {
        b.blocks.iter().any(|blk| {
            blk.stmts.iter().any(|s| match &s.kind {
                weft_ir::StmtKind::Assign(q, _) => writes(bid, q),
                _ => false,
            }) || term_dest(&blk.term.kind).is_some_and(|q| writes(bid, q))
        })
    })
}

/// The most copies of a function value that [`closure_only`] follows.
const COPY_DEPTH: usize = 8;

/// True if local `l` of body `body` can only hold closures: each value that
/// goes into the local (or a local of a parent body that it names) is a new
/// closure or a copy of a local that can only hold closures. With the
/// summaries `sums`, the result of a call of a function whose result can
/// only be closures that call and perform nothing ([`inert`]) counts too
/// (the closure runs with the handlers of the call that made it). A
/// parameter, another result of a terminator or another value can be a
/// function item.
fn closure_only(
    p: &Program,
    sums: Option<&Summaries>,
    body: BodyId,
    l: weft_ir::LocalId,
    depth: usize,
) -> bool {
    if depth > COPY_DEPTH {
        return false;
    }
    let Ok(owner) = super::alpha::owner_local(p, body, l) else {
        return false;
    };
    let is_owner = |b: BodyId, q: &weft_ir::Place| {
        q.proj.is_empty() && super::alpha::owner_local(p, b, q.local).ok() == Some(owner)
    };
    let param = p
        .body(owner.0)
        .and_then(|b| b.local(owner.1))
        .is_none_or(|d| {
            !matches!(
                d.kind,
                weft_ir::LocalKind::User | weft_ir::LocalKind::Temp(_)
            )
        });
    if param {
        return false;
    }
    let mut any = false;
    for (i, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        for blk in &b.blocks {
            for s in &blk.stmts {
                let weft_ir::StmtKind::Assign(q, rv) = &s.kind else {
                    continue;
                };
                if !is_owner(bid, q) {
                    continue;
                }
                any = true;
                let ok = match rv {
                    weft_ir::Rvalue::Aggregate(weft_ir::AggKind::Closure(_), _) => true,
                    weft_ir::Rvalue::Use(
                        weft_ir::Operand::Copy(src) | weft_ir::Operand::Move(src),
                    ) if src.proj.is_empty() => closure_only(p, sums, bid, src.local, depth + 1),
                    _ => false,
                };
                if !ok {
                    return false;
                }
            }
            if term_dest(&blk.term.kind).is_some_and(|q| is_owner(bid, q)) {
                if !makes_inert(p, sums, &blk.term.kind) {
                    return false;
                }
                any = true;
            }
        }
    }
    any
}

/// True if terminator `t` is a call of a function whose result can only be
/// closures that call and perform nothing ([`inert`]).
fn makes_inert(p: &Program, sums: Option<&Summaries>, t: &TermKind) -> bool {
    let (
        Some(sums),
        TermKind::Call {
            callee: Callee::Fn(f, _),
            ..
        },
    ) = (sums, t)
    else {
        return false;
    };
    sums.get(*f).is_ok_and(|s| {
        !s.ret.fns.is_empty()
            && s.ret.fns.iter().all(|x| match x {
                crate::analysis::summary::RetFn::Made(c) => inert(p, *c),
                _ => false,
            })
    })
}

/// True if the body of closure `c` has no call, no perform and no other
/// terminator that can run code of another body or suspend.
fn inert(p: &Program, c: weft_ir::ClosureId) -> bool {
    p.closures
        .get(c.index())
        .and_then(|d| p.body(d.body))
        .is_some_and(|b| {
            b.blocks.iter().all(|blk| {
                matches!(
                    blk.term.kind,
                    TermKind::Goto(_)
                        | TermKind::Switch { .. }
                        | TermKind::Return
                        | TermKind::UnwindExit
                        | TermKind::Unreachable
                        | TermKind::Assert { .. }
                )
            })
        })
}

/// The destination place of terminator `t`, if it has one.
const fn term_dest(t: &TermKind) -> Option<&weft_ir::Place> {
    match t {
        TermKind::Call { dest, .. }
        | TermKind::Perform { dest, .. }
        | TermKind::Resume { dest, .. }
        | TermKind::Handle { dest, .. }
        | TermKind::Scope { dest, .. }
        | TermKind::Join { dest, .. }
        | TermKind::Fork { dest, .. }
        | TermKind::IterNext { dest, .. } => Some(dest),
        TermKind::Spawn { dest, .. } => dest.as_ref(),
        _ => None,
    }
}

/// True if terminator `t` of body `body` can run a function value: a call
/// of a function value, or a call of a function whose summary runs one or
/// whose arguments can hold one (plan stage F16).
pub fn runs_values(
    p: &Program,
    tys: &TyTable,
    sums: &Summaries,
    body: BodyId,
    t: &TermKind,
) -> bool {
    match t {
        TermKind::Call {
            callee: Callee::Value(_),
            ..
        } => true,
        TermKind::Call {
            callee: Callee::Fn(f, _),
            args,
            ..
        } => {
            if sums.get(*f).map_or(true, |s| !s.runs.is_empty()) {
                return true;
            }
            let Some(b) = p.body(body) else {
                return true;
            };
            args.iter().any(|a| match a {
                weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) => b
                    .local(q.local)
                    .is_none_or(|d| crate::props::ir_has_fns(tys, d.ty)),
                weft_ir::Operand::Const(_) => false,
            })
        }
        _ => false,
    }
}

/// The identity of the effect of the capability in the whole local `place`
/// of body `body` (a capability local or an upvar local of one).
fn cap_effect<'t>(
    p: &Program,
    tys: &'t TyTable,
    body: BodyId,
    place: &weft_ir::Place,
) -> Option<&'t str> {
    if !place.proj.is_empty() {
        return None;
    }
    let ty = p
        .bodies
        .get(body.index())?
        .locals
        .get(place.local.index())?
        .ty;
    match tys.try_get(ty) {
        Some(weft_ir::Ty::Cap(e)) => identity(tys, *e),
        _ => None,
    }
}

/// The number of [`super::nodes::Phase::Task`] nodes of a call for each
/// value that the callee runs as a task (plan stage F19).
pub const TASK_NODES: usize = 4;

/// The number of task nodes of a call for each wait handler (follow-up F19.5).
///
/// The [`super::nodes::Phase::Task`] nodes of a local handler of
/// [`Frames::wait_handlers`]: the start of the task that stands for the
/// tasks that can run while the clause runs, the node of the reads of the
/// clause, where it ends; the start of the task of the changes of the
/// clause, and the node of the reads of the tasks, where it ends
/// (`templates::WaitTask`).
pub const WAIT_NODES: usize = 4;

/// The entries of the part `runs` of summary `s` that the body runs as a
/// task, in order: a run node applies each at its task nodes.
pub fn task_runs(
    s: &crate::analysis::Summary,
) -> impl Iterator<Item = (usize, &crate::analysis::summary::Run)> {
    s.runs
        .iter()
        .enumerate()
        .filter(|(_, r)| r.task && !r.capture)
}

/// True if a perform through `cap` of operation `op` in body `body` goes to
/// a handler of a caller, as `templates::perform` takes it (stage R0h).
///
/// It is a perform through the row, an operation that a local handler with no
/// clause passes on, and a captured capability whose handlers pass it on.
pub fn perform_to_caller(
    p: &Program,
    tys: &TyTable,
    body: BodyId,
    cap: &CapOperand,
    op: weft_ir::OpIdx,
) -> bool {
    match cap {
        CapOperand::Row(_) => true,
        CapOperand::Local(c) => {
            if clause::passes_to_caller(p, body, c, op).is_some() {
                return true;
            }
            if clause::passes_to_capture(p, body, c, op).is_some() {
                return false;
            }
            let Some((k, _)) = clause::captured_cap(p, tys, body, c) else {
                return false;
            };
            super::alpha::unit_closure(p, body)
                .and_then(|cb| p.closure_of(cb))
                .and_then(|(cl, _)| clause::capture_handler(p, cl, k))
                .and_then(|h| clause::serving(p, h, op))
                .is_none()
        }
    }
}

/// The arguments of a call of a function value that can hold a function
/// value (stage R0f): each one has [`TASK_NODES`] task nodes, in order. A
/// place with a projection counts.
pub fn value_task_args(
    p: &Program,
    tys: &TyTable,
    body: BodyId,
    args: &[weft_ir::Operand],
) -> Vec<u32> {
    let decl = |q: &weft_ir::Place| {
        p.bodies
            .get(body.index())
            .and_then(|b| b.locals.get(q.local.index()))
            .map(|d| d.ty)
    };
    args.iter()
        .enumerate()
        .filter(|(_, op)| match op {
            weft_ir::Operand::Const(_) => false,
            weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) => {
                !q.proj.is_empty() || decl(q).is_none_or(|t| crate::props::ir_has_fns(tys, t))
            }
        })
        .map(|(i, _)| u32::try_from(i).unwrap_or(u32::MAX))
        .collect()
}

/// The destinations of each terminator of some bodies.
#[derive(Clone, Debug, Default)]
pub struct Frames {
    /// The destinations of the terminator of each block.
    by: BTreeMap<(BodyId, BlockId), Vec<Dest>>,
    /// The local handlers whose clauses the terminator of each block runs
    /// ([`clause_handlers`]).
    runs: BTreeMap<(BodyId, BlockId), Vec<HandlerId>>,
    /// The handlers whose clauses can run more than once in one run of the
    /// handled body ([`Frames::runs_twice`]).
    twice: std::collections::BTreeSet<HandlerId>,
    /// The handlers whose handled body can return with no run of a clause
    /// ([`Frames::post_maybe`]).
    post_maybe: std::collections::BTreeSet<HandlerId>,
    /// The nodes of the handled body of each `multi` handler that run a
    /// clause that can resume more than once ([`Frames::reentries`]).
    reentry: BTreeMap<HandlerId, Vec<(BodyId, BlockId)>>,
    /// The number of [`super::nodes::Phase::Task`] nodes of the call of
    /// each block whose callee runs a function value as a task (plan stage
    /// F19, `docs/ir.md` 6.7).
    tasks: BTreeMap<(BodyId, BlockId), u32>,
    /// The local handlers whose clauses the call of each block runs while a
    /// task of the call can run (follow-up F19.5): [`WAIT_NODES`] more
    /// [`super::nodes::Phase::Task`] nodes for each, after the nodes of
    /// `tasks` ([`Frames::wait_handlers`]).
    waits: BTreeMap<(BodyId, BlockId), Vec<HandlerId>>,
    /// The performs through the capability of a local handler whose clause
    /// has no `resume` (plan stage F19): they do not go on to their next
    /// block (`fail` of a local `Fail` handler).
    noreturn: std::collections::BTreeSet<(BodyId, BlockId)>,
}

impl Frames {
    /// The number of [`super::nodes::Phase::Task`] nodes of the call of
    /// block `block` of body `body`.
    pub fn task_nodes(&self, body: BodyId, block: BlockId) -> u32 {
        let waits = self.waits.get(&(body, block)).map_or(0, Vec::len);
        let waits = u32::try_from(waits.saturating_mul(WAIT_NODES)).unwrap_or(u32::MAX);
        self.run_task_nodes(body, block).saturating_add(waits)
    }

    /// The number of [`super::nodes::Phase::Task`] nodes of the call of
    /// block `block` of body `body` for the values that the callee runs as
    /// tasks: the first nodes of [`Frames::task_nodes`].
    pub fn run_task_nodes(&self, body: BodyId, block: BlockId) -> u32 {
        self.tasks.get(&(body, block)).copied().unwrap_or(0)
    }

    /// The local handlers whose clauses the call of block `block` of body
    /// `body` runs while a task of the call can run (follow-up F19.5, issue
    /// #50). The call has [`WAIT_NODES`] [`super::nodes::Phase::Task`]
    /// nodes for each, in order, after the nodes of
    /// [`Frames::run_task_nodes`] (`templates::WaitTask`).
    pub fn wait_handlers(&self, body: BodyId, block: BlockId) -> &[HandlerId] {
        self.waits.get(&(body, block)).map_or(&[], Vec::as_slice)
    }

    /// True if the terminator of block `block` of body `body` is a perform
    /// whose clause has no `resume`, or a call of a function that never
    /// returns (`Summary::no_return`): it has no normal successor.
    pub fn no_return(&self, body: BodyId, block: BlockId) -> bool {
        self.noreturn.contains(&(body, block))
    }

    /// The destinations of each terminator of body `body`, with the
    /// summaries `sums` of the callees ([`destinations`]).
    pub fn of_body(p: &Program, tys: &TyTable, sums: &Summaries, body: BodyId) -> Self {
        let mut f = Self::default();
        f.add(body, p, |t| destinations(p, tys, sums, body, t));
        f.add_tasks(p, tys, sums, &[body]);
        f
    }

    /// The [`super::nodes::Phase::Task`] nodes of each call of the bodies
    /// `bodies` whose callee runs a function value as a task: four for each
    /// such entry of the part `runs` of the summary of the callee (the
    /// start of the task, its second start, the code that runs at the same
    /// time, its end; plan stage F19, `docs/ir.md` 6.7). Then
    /// [`WAIT_NODES`] for each local handler of [`Frames::wait_handlers`]
    /// (follow-up F19.5).
    fn add_tasks(&mut self, p: &Program, tys: &TyTable, sums: &Summaries, bodies: &[BodyId]) {
        for &body in bodies {
            let Some(b) = p.bodies.get(body.index()) else {
                continue;
            };
            for (i, blk) in b.blocks.iter().enumerate() {
                if blk.cleanup {
                    continue;
                }
                let block = BlockId(u32::try_from(i).unwrap_or(u32::MAX));
                if crate::analysis::clause::perform_never_returns(p, body, &blk.term.kind)
                    || call_never_returns(sums, &blk.term.kind)
                {
                    self.noreturn.insert((body, block));
                }
                // A call that runs a clause of a local handler while a task
                // of the call can run: a task of the callee (part `waits`),
                // a task that a value of the call starts (part `runs`), or a
                // value of a function value (follow-up F19.5).
                let waits = match &blk.term.kind {
                    TermKind::Call {
                        callee: Callee::Fn(f, _),
                        ..
                    } => sums
                        .get(*f)
                        .is_ok_and(|s| !s.waits.is_empty() || !s.runs.is_empty()),
                    TermKind::Call { .. } => true,
                    _ => false,
                };
                if waits {
                    let mut hs = clause_handlers(p, tys, sums, body, &blk.term.kind);
                    // In a closure, the call can run a clause of a handler
                    // of the maker too (`super::handlers`, `captured_calls`).
                    hs.extend(captured_handlers(p, tys, body));
                    hs.sort();
                    hs.dedup();
                    if !hs.is_empty() {
                        self.waits.insert((body, block), hs);
                    }
                }
                let k = match &blk.term.kind {
                    TermKind::Call {
                        callee: Callee::Fn(f, _),
                        ..
                    } => sums.get(*f).map_or(0, |s| task_runs(s).count()),
                    TermKind::Call { args, .. } => value_task_args(p, tys, body, args).len(),
                    // A perform of an operation of a handler of a caller: the
                    // code of the clause can run a function value of an
                    // argument as a task (stage R0h).
                    TermKind::Perform { cap, op, args, .. }
                        if perform_to_caller(p, tys, body, cap, *op) =>
                    {
                        value_task_args(p, tys, body, args).len()
                    }
                    _ => continue,
                };
                if k > 0 {
                    let n = u32::try_from(k.saturating_mul(TASK_NODES)).unwrap_or(u32::MAX);
                    self.tasks.insert((body, block), n);
                }
            }
        }
    }

    /// The destinations of each terminator of the bodies `bodies` of a
    /// component (plan stage F14). A `handle` aborts where an abort of its
    /// handled body goes past its handler: the handled body splices into
    /// the site, so its cleanup chain goes on in the cleanup chain of the
    /// site (`docs/ir.md` 6.5). A `handle` whose handled body cannot abort
    /// past the handler has no abort edge.
    pub fn of_bodies(p: &Program, tys: &TyTable, sums: &Summaries, bodies: &[BodyId]) -> Self {
        let mut f = Self::default();
        // A handled body has a higher id than its site: the destinations of
        // its terminators are known before the `handle`.
        let mut order: Vec<BodyId> = bodies.to_vec();
        order.sort();
        order.dedup();
        for &body in order.iter().rev() {
            let Some(b) = p.bodies.get(body.index()) else {
                continue;
            };
            for (i, blk) in b.blocks.iter().enumerate() {
                if blk.cleanup {
                    continue;
                }
                let block = BlockId(u32::try_from(i).unwrap_or(u32::MAX));
                let ds = match &blk.term.kind {
                    TermKind::Handle {
                        handler, unwind, ..
                    } => {
                        if unwind.is_none() {
                            Vec::new()
                        } else {
                            f.past_handler(p, *handler)
                        }
                    }
                    // A `scope` aborts where an abort of its scope body goes,
                    // and past the function (a cancel, plan stage F18).
                    TermKind::Scope { scope, unwind, .. } => {
                        if unwind.is_none() {
                            Vec::new()
                        } else {
                            f.past_scope(p, *scope)
                        }
                    }
                    t => {
                        let hs = clause_handlers(p, tys, sums, body, t);
                        if !hs.is_empty() {
                            f.runs.insert((body, block), hs);
                        }
                        destinations(p, tys, sums, body, t)
                    }
                };
                if !ds.is_empty() {
                    f.by.insert((body, block), ds);
                }
            }
        }
        f.add_tasks(p, tys, sums, &order);
        f.clause_aborts(p, &order);
        let (again, maybe) = f.call_counts(p, tys, sums);
        f.twice = f.twice_of(p, &again);
        f.twice.extend(again);
        f.post_maybe = maybe;
        for (&(body, block), hs) in &f.runs {
            for &h in hs {
                let hb = p.handlers.get(h.index()).map(|d| d.handled);
                // A node in a clause inside the handled body too (C8,
                // stage R0k-c2).
                let inside = |hb: BodyId| {
                    crate::analysis::clause::spliced_into(p, body, hb)
                        || super::handlers::local_chain(p, body, hb).is_some_and(|c| !c.is_empty())
                };
                // A perform of a `once` operation runs a clause that resumes
                // at most once: no re-entry (`runs_twice_at`).
                let twice = p
                    .body(body)
                    .and_then(|b| b.blocks.get(block.index()))
                    .is_none_or(|blk| crate::analysis::clause::runs_twice_at(p, h, &blk.term.kind));
                if hb.is_some_and(inside) && crate::analysis::clause::multi_twice(p, h) && twice {
                    f.reentry.entry(h).or_default().push((body, block));
                }
            }
        }
        f
    }

    /// The nodes of the handled body of handler `h` that run a clause that
    /// can resume more than once (a `multi` operation, plan stage F16): a
    /// later `resume` runs the code after each of them again. The fact
    /// generator links `Post` of the `handle` to the `Copy` node of each
    /// (the re-entry edges, `docs/ir.md` 6.5).
    pub fn reentries(&self, h: HandlerId) -> &[(BodyId, BlockId)] {
        self.reentry.get(&h).map_or(&[], Vec::as_slice)
    }

    /// The handlers that have [`Self::reentries`], in their order.
    pub fn reentry_handlers(&self) -> impl Iterator<Item = HandlerId> + '_ {
        self.reentry.keys().copied()
    }

    /// The handled body of the outermost local handler whose later `resume`
    /// runs the terminator of block `block` of body `body` again
    /// ([`Self::reentries`]): the frames up to it are copied.
    pub fn reentry_root(&self, p: &Program, body: BodyId, block: BlockId) -> Option<BodyId> {
        self.reentry
            .iter()
            .filter(|(_, v)| v.contains(&(body, block)))
            .filter_map(|(h, _)| p.handlers.get(h.index()).map(|d| d.handled))
            .min()
    }

    /// True if a clause of handler `h` can run more than once in one run
    /// of its handled body: the code of each run after its `resume` runs at
    /// the end of the handled body, so `Post` runs that code once for each
    /// run (a cycle through a `Copy` node of the `handle`, plan stages F15
    /// and F16).
    pub fn runs_twice(&self, h: HandlerId) -> bool {
        self.twice.contains(&h)
    }

    /// True if the handled body of handler `h` can return with no run of a
    /// clause of `h`: then `Post` runs no code of a clause on that path.
    pub fn post_maybe(&self, h: HandlerId) -> bool {
        self.post_maybe.contains(&h)
    }

    /// The counts of the runs of the clauses that the summaries of the
    /// callees give (track P).
    ///
    /// The first set has each handler whose clause a node can run more than
    /// once: a call of a function whose summary can perform the effect more
    /// than once (not in `perform_once`), or a node of another kind than a
    /// `perform` of the handler only. [`Self::twice_of`] counts each node of
    /// the other handlers one time.
    ///
    /// The second set has each handler whose handled body can return with no
    /// run of a clause: a path of the handled body from its entry to a
    /// `Return` goes through no block of that body that runs a clause each
    /// time (a `perform` of the handler only, or a call of a function whose
    /// summary performs the effect on each path, `perform_sure`).
    fn call_counts(
        &self,
        p: &Program,
        tys: &TyTable,
        sums: &Summaries,
    ) -> (
        std::collections::BTreeSet<HandlerId>,
        std::collections::BTreeSet<HandlerId>,
    ) {
        let mut again = std::collections::BTreeSet::new();
        // The handlers whose clause each node runs each time it runs.
        let mut each_at: BTreeMap<(BodyId, BlockId), Vec<HandlerId>> = BTreeMap::new();
        for (&(body, block), hs) in &self.runs {
            let Some(t) = p
                .bodies
                .get(body.index())
                .and_then(|b| b.blocks.get(block.index()))
                .map(|b| &b.term.kind)
            else {
                continue;
            };
            for &h in hs {
                let effect = p
                    .handlers
                    .get(h.index())
                    .and_then(|d| tys.effects().get(d.effect.index()))
                    .map(|e| e.identity.as_str());
                let (once, each) = match t {
                    TermKind::Perform { .. } if hs.len() == 1 => (true, true),
                    TermKind::Call {
                        callee: weft_ir::Callee::Fn(g, _),
                        ..
                    } => sums.get(*g).map_or((false, false), |s| {
                        let has = |set: &std::collections::BTreeSet<String>| {
                            effect.is_some_and(|e| set.contains(e))
                        };
                        (has(&s.perform_once), has(&s.perform_sure))
                    }),
                    _ => (false, false),
                };
                if !once {
                    again.insert(h);
                }
                if each {
                    each_at.entry((body, block)).or_default().push(h);
                }
            }
        }
        // The bodies in each body, and the nodes of `each_at` of each
        // handler: [`sure_runs`] reads only the bodies in the handled body.
        let mut inner: BTreeMap<BodyId, Vec<BodyId>> = BTreeMap::new();
        for (i, b) in p.bodies.iter().enumerate() {
            if let (Some(up), Ok(i)) = (b.parent, u32::try_from(i)) {
                inner.entry(up).or_default().push(BodyId(i));
            }
        }
        let mut each_of: BTreeMap<HandlerId, Vec<(BodyId, BlockId)>> = BTreeMap::new();
        for (&at, hs) in &each_at {
            for &h in hs {
                each_of.entry(h).or_default().push(at);
            }
        }
        let maybe = p
            .handlers
            .iter()
            .enumerate()
            .filter_map(|(i, d)| {
                let h = HandlerId(u32::try_from(i).ok()?);
                let b = p.bodies.get(d.handled.index())?;
                // With no node that runs a clause of `h` each time, no block
                // runs one each time.
                let Some(own) = each_of.get(&h) else {
                    return Some(h);
                };
                let sure = sure_runs(p, (&each_at, own), &inner, h);
                let none = std::collections::BTreeSet::new();
                returns_without_blocks(b, sure.get(&d.handled).unwrap_or(&none), false).then_some(h)
            })
            .collect();
        (again, maybe)
    }

    /// The handlers whose clauses can run more than once in one run of the
    /// handled body: two nodes run a clause of the handler, or one node in
    /// a cycle of the handled body (also through the `handle`s on the way,
    /// [`run_weight`]), or one node in a clause that itself can run more
    /// than once. `again` has the handlers whose clause one node can run
    /// more than once ([`Self::call_counts`]).
    fn twice_of(
        &self,
        p: &Program,
        again: &std::collections::BTreeSet<HandlerId>,
    ) -> std::collections::BTreeSet<HandlerId> {
        let mut by: BTreeMap<HandlerId, Vec<(BodyId, BlockId)>> = BTreeMap::new();
        for (k, hs) in &self.runs {
            for &h in hs {
                let at = by.entry(h).or_default();
                if at.last() != Some(k) {
                    at.push(*k);
                }
            }
        }
        let mut w = Weights {
            p,
            by,
            cyc: BTreeMap::new(),
            count: again.iter().map(|&h| (h, 2)).collect(),
            handles: BTreeMap::new(),
        };
        let hs: std::collections::BTreeSet<HandlerId> =
            self.runs.values().flatten().copied().collect();
        hs.into_iter().filter(|&h| w.count(h, 0) > 1).collect()
    }

    /// Adds the aborts of the clauses to the nodes that run them. A clause
    /// can abort past its handler: to a handler outside the clause, or past
    /// the function. The abort starts at the node of the handled body that
    /// runs the clause (a `perform`, a call that performs, or a wait for a
    /// task that fails), and the frames of the handled body unwind too. A
    /// `handle` then gets the new destinations of its handled body, and a
    /// `scope` those of its scope body. The loop stops when nothing
    /// changes (one round for each level of nesting).
    fn clause_aborts(&mut self, p: &Program, order: &[BodyId]) {
        for _ in 0..=order.len() {
            let mut changed = false;
            for &body in order.iter().rev() {
                let Some(b) = p.bodies.get(body.index()) else {
                    continue;
                };
                for (i, blk) in b.blocks.iter().enumerate() {
                    if blk.cleanup {
                        continue;
                    }
                    let block = BlockId(u32::try_from(i).unwrap_or(u32::MAX));
                    let old = self.dests(body, block).to_vec();
                    let mut ds = old.clone();
                    match &blk.term.kind {
                        TermKind::Handle {
                            handler,
                            unwind: Some(_),
                            ..
                        } => ds.extend(self.past_handler(p, *handler)),
                        TermKind::Scope {
                            scope,
                            unwind: Some(_),
                            ..
                        } => ds.extend(self.past_scope(p, *scope)),
                        // A failure of a task runs a `fail` clause too.
                        TermKind::Perform { .. }
                        | TermKind::Call { .. }
                        | TermKind::Join { .. }
                        | TermKind::Fork { .. }
                        | TermKind::ScopeWait { .. } => {
                            let hs = self.runs.get(&(body, block)).cloned().unwrap_or_default();
                            for h in hs {
                                ds.extend(self.past_clauses(p, h));
                            }
                        }
                        _ => {}
                    }
                    ds.sort();
                    ds.dedup();
                    if ds != old {
                        self.by.insert((body, block), ds);
                        changed = true;
                    }
                }
            }
            if !changed {
                break;
            }
        }
    }

    /// The destinations of the aborts of the clauses of handler `h` that go
    /// past the clause: an abort to a handler outside the clause, or past
    /// the function. The abort of a `resume` is an abort of the handled
    /// body: the nodes of the handled body have it.
    fn past_clauses(&self, p: &Program, h: HandlerId) -> Vec<Dest> {
        let Some(hd) = p.handlers.get(h.index()) else {
            return vec![Dest::Past];
        };
        let mut out = Vec::new();
        for &(_, c) in &hd.clauses {
            let Some(cb) = p.bodies.get(c.index()) else {
                continue;
            };
            for (i, blk) in cb.blocks.iter().enumerate() {
                if blk.cleanup || matches!(blk.term.kind, TermKind::Resume { .. }) {
                    continue;
                }
                let block = BlockId(u32::try_from(i).unwrap_or(u32::MAX));
                out.extend(self.dests(c, block).iter().copied().filter(|d| {
                    match d {
                        Dest::Past => true,
                        Dest::Handler { handler, .. } => {
                            *handler != h
                                && p.handlers
                                    .get(handler.index())
                                    .is_none_or(|x| !crate::analysis::clause::inside(p, x.site, c))
                        }
                    }
                }));
            }
        }
        out
    }

    /// The handled bodies that an abort of a re-run of the handled body of
    /// handler `h` unwinds (plan stage F16): a `resume` of a clause of `h`
    /// after the first one runs the rest of the handled body again, so the
    /// `Post` node of the `handle` can abort where the handled body can. An
    /// abort to `h` unwinds the handled body of `h`, an abort to an outer
    /// local handler the handled bodies up to it. None if an abort can go
    /// past the function (no variable is spared).
    pub fn rerun_spares(&self, p: &Program, h: HandlerId) -> Option<Vec<BodyId>> {
        let mut out = vec![p.handlers.get(h.index())?.handled];
        for d in self.past_handler(p, h) {
            match d {
                Dest::Past => return None,
                Dest::Handler { handler, .. } => out.push(p.handlers.get(handler.index())?.handled),
            }
        }
        out.sort();
        out.dedup();
        Some(out)
    }

    /// The destinations of the aborts of the handled body of handler `h`
    /// (and of the bodies that it splices) that go past `h`.
    fn past_handler(&self, p: &Program, h: HandlerId) -> Vec<Dest> {
        let Some(hb) = p.handlers.get(h.index()).map(|d| d.handled) else {
            return vec![Dest::Past];
        };
        let mut out: Vec<Dest> = self
            .by
            .range((hb, BlockId(0))..=(hb, BlockId(u32::MAX)))
            .flat_map(|(_, ds)| ds.iter().copied())
            .filter(|d| !matches!(d, Dest::Handler { handler, .. } if *handler == h))
            .collect();
        out.sort();
        out.dedup();
        out
    }

    /// The destinations of the abort of the scope body of scope `k`: each
    /// destination of a terminator of the scope body, and past the
    /// function (plan stage F18).
    fn past_scope(&self, p: &Program, k: weft_ir::ScopeId) -> Vec<Dest> {
        let Some(sb) = p.scopes.get(k.index()).map(|d| d.body) else {
            return vec![Dest::Past];
        };
        let mut out: Vec<Dest> = self
            .by
            .range((sb, BlockId(0))..=(sb, BlockId(u32::MAX)))
            .flat_map(|(_, ds)| ds.iter().copied())
            .collect();
        out.push(Dest::Past);
        out.sort();
        out.dedup();
        out
    }

    /// Each terminator of body `body` that has a cleanup block aborts past
    /// the function, with no value. For the parts of the fact generator
    /// that do not need the summaries (the skeleton of plan stage F2).
    pub fn past(p: &Program, body: BodyId) -> Self {
        let mut f = Self::default();
        f.add(body, p, |t| {
            if t.unwind().is_some() {
                vec![Dest::Past]
            } else {
                Vec::new()
            }
        });
        f
    }

    /// Adds the destinations `dests` of each terminator of body `body`.
    fn add(&mut self, body: BodyId, p: &Program, dests: impl Fn(&TermKind) -> Vec<Dest>) {
        let Some(b) = p.bodies.get(body.index()) else {
            return;
        };
        for (i, blk) in b.blocks.iter().enumerate() {
            if blk.cleanup {
                continue;
            }
            let ds = dests(&blk.term.kind);
            if !ds.is_empty() {
                let block = BlockId(u32::try_from(i).unwrap_or(u32::MAX));
                self.by.insert((body, block), ds);
            }
        }
    }

    /// The destinations of the terminator of block `block` of body `body`.
    pub fn dests(&self, body: BodyId, block: BlockId) -> &[Dest] {
        self.by.get(&(body, block)).map_or(&[], Vec::as_slice)
    }
}

/// The blocks of body `b` that are in a cycle of its normal edges.
///
/// A block is in a cycle if its strongly connected component has more than
/// one block, or if it is its own successor. The components come from one
/// pass of Tarjan's algorithm (stage C1.4: a walk from each block was
/// quadratic in a body with many blocks, `s5/h4000.wf`).
pub fn cyclic(b: &weft_ir::Body) -> std::collections::BTreeSet<BlockId> {
    let n = b.blocks.len();
    let succ: Vec<Vec<usize>> = b
        .blocks
        .iter()
        .map(|x| {
            x.term
                .kind
                .normal_successors()
                .into_iter()
                .map(BlockId::index)
                .filter(|&j| j < n)
                .collect()
        })
        .collect();
    cyclic_of(&succ)
        .into_iter()
        .map(|w| BlockId(u32::try_from(w).unwrap_or(u32::MAX)))
        .collect()
}

/// The nodes of the graph `succ` (the successors of each node) that are in
/// a cycle ([`cyclic`]).
fn cyclic_of(succ: &[Vec<usize>]) -> std::collections::BTreeSet<usize> {
    let n = succ.len();
    let mut out = std::collections::BTreeSet::new();
    let none = usize::MAX;
    let mut index = vec![none; n];
    let mut low = vec![0usize; n];
    let mut on_stack = vec![false; n];
    let mut stack: Vec<usize> = Vec::new();
    let mut next = 0usize;
    for root in 0..n {
        if index.get(root).copied() != Some(none) {
            continue;
        }
        // The frames of the walk: a block and the index of its next edge.
        let mut walk: Vec<(usize, usize)> = vec![(root, 0)];
        if let (Some(i), Some(l), Some(o)) = (
            index.get_mut(root),
            low.get_mut(root),
            on_stack.get_mut(root),
        ) {
            *i = next;
            *l = next;
            *o = true;
        }
        next += 1;
        stack.push(root);
        while let Some(&(v, e)) = walk.last() {
            if let Some(&w) = edges_of(succ, v).get(e) {
                if let Some(top) = walk.last_mut() {
                    top.1 += 1;
                }
                let wi = index.get(w).copied().unwrap_or(none);
                if wi == none {
                    if let (Some(i), Some(l), Some(o)) =
                        (index.get_mut(w), low.get_mut(w), on_stack.get_mut(w))
                    {
                        *i = next;
                        *l = next;
                        *o = true;
                    }
                    next += 1;
                    stack.push(w);
                    walk.push((w, 0));
                } else if on_stack.get(w).copied().unwrap_or(false) {
                    let lv = low.get(v).copied().unwrap_or(0).min(wi);
                    if let Some(l) = low.get_mut(v) {
                        *l = lv;
                    }
                }
                continue;
            }
            walk.pop();
            let lv = low.get(v).copied().unwrap_or(0);
            if let Some(&(u, _)) = walk.last() {
                let lu = low.get(u).copied().unwrap_or(0).min(lv);
                if let Some(l) = low.get_mut(u) {
                    *l = lu;
                }
            }
            if Some(lv) == index.get(v).copied() {
                let mut comp = Vec::new();
                while let Some(w) = stack.pop() {
                    if let Some(o) = on_stack.get_mut(w) {
                        *o = false;
                    }
                    comp.push(w);
                    if w == v {
                        break;
                    }
                }
                let looped = comp.len() > 1 || edges_of(succ, v).contains(&v);
                if looped {
                    out.extend(comp);
                }
            }
        }
    }
    out
}

/// The successors of block `v` in `succ`.
fn edges_of(succ: &[Vec<usize>], v: usize) -> &[usize] {
    succ.get(v).map_or(&[], Vec::as_slice)
}

/// The number of runs of the clauses of each handler in one run of its
/// handled body, capped at 2 ([`Frames::runs_twice`]).
struct Weights<'a> {
    /// The program.
    p: &'a Program,
    /// The nodes that run a clause of each handler, in the order of
    /// [`Frames::runs`].
    by: BTreeMap<HandlerId, Vec<(BodyId, BlockId)>>,
    /// The cyclic blocks of each body.
    cyc: BTreeMap<BodyId, std::collections::BTreeSet<BlockId>>,
    /// The count of each handler, once known.
    count: BTreeMap<HandlerId, u32>,
    /// The first block of each body (not a cleanup block) whose terminator
    /// is the `handle` of each handler, once known.
    handles: BTreeMap<BodyId, BTreeMap<HandlerId, usize>>,
}

impl Weights<'_> {
    /// How many times (at most 2) a clause of handler `h` can run in one
    /// run of its handled body: the sum over the nodes that run it.
    /// `depth` bounds the walk through the clauses of other handlers.
    fn count(&mut self, h: HandlerId, depth: usize) -> u32 {
        if let Some(&c) = self.count.get(&h) {
            return c;
        }
        let Some(hb) = self.p.handlers.get(h.index()).map(|d| d.handled) else {
            return 2;
        };
        let nodes: Vec<(BodyId, BlockId)> = self.by.get(&h).cloned().unwrap_or_default();
        let mut c = 0u32;
        for at in nodes {
            c = c.saturating_add(self.weight(at, hb, depth));
            if c > 1 {
                break;
            }
        }
        let c = c.min(2);
        self.count.insert(h, c);
        c
    }

    /// How many times (at most 2) the node at (`body`, `block`) can run in
    /// one run of the handled body `hb`: 2 if it is in a cycle of its body,
    /// or the `handle` of a handled body on the way to `hb` is; in a clause
    /// of another handler on the way, the count of that handler; else 1.
    fn weight(&mut self, (body, block): (BodyId, BlockId), hb: BodyId, depth: usize) -> u32 {
        let p = self.p;
        let (mut b, mut blk) = (body, block);
        let mut times = 1u32;
        for _ in 0..=p.bodies.len() {
            let Some(d) = p.bodies.get(b.index()) else {
                return 2;
            };
            let cyclic = self.cyc.entry(b).or_insert_with(|| cyclic(d));
            if cyclic.contains(&blk) {
                return 2;
            }
            if b == hb {
                return times.min(2);
            }
            let (h2, site) = match (d.kind, d.parent) {
                (BodyKind::Handled(h2), Some(site)) => (h2, site),
                (BodyKind::Clause(h2, _), _) if depth < p.handlers.len() => {
                    // The clause of handler `h2` runs once for each run of
                    // it; its handle is in the handled body of `hb` or above.
                    times = times.saturating_mul(self.count(h2, depth + 1));
                    if times > 1 {
                        return 2;
                    }
                    let Some(site) = p.handlers.get(h2.index()).map(|x| x.site) else {
                        return 2;
                    };
                    (h2, site)
                }
                _ => return 2,
            };
            let Some(sb) = p.bodies.get(site.index()) else {
                return 2;
            };
            let at = self.handles.entry(site).or_insert_with(|| {
                let mut m: BTreeMap<HandlerId, usize> = BTreeMap::new();
                for (i, x) in sb.blocks.iter().enumerate() {
                    if let (false, TermKind::Handle { handler, .. }) = (x.cleanup, &x.term.kind) {
                        m.entry(*handler).or_insert(i);
                    }
                }
                m
            });
            let Some(&i) = at.get(&h2) else {
                return 2;
            };
            b = site;
            blk = BlockId(u32::try_from(i).unwrap_or(u32::MAX));
        }
        2
    }
}

/// True if terminator `t` is a call of a function whose summary in `sums`
/// never returns (`Summary::no_return`, track P).
fn call_never_returns(sums: &Summaries, t: &TermKind) -> bool {
    match t {
        TermKind::Call {
            callee: Callee::Fn(g, _),
            ..
        } => sums.get(*g).is_ok_and(|s| s.no_return),
        _ => false,
    }
}

/// True if a normal path of body `b` from its entry reaches a `Return` (or,
/// with `resume`, a `resume`) through no block of `blocks`.
fn returns_without_blocks(
    b: &weft_ir::Body,
    blocks: &std::collections::BTreeSet<BlockId>,
    resume: bool,
) -> bool {
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![b.entry];
    while let Some(id) = work.pop() {
        if !seen.insert(id) || blocks.contains(&id) {
            continue;
        }
        let Some(blk) = b.blocks.get(id.index()) else {
            continue;
        };
        if blk.cleanup {
            continue;
        }
        let end = match blk.term.kind {
            TermKind::Return => true,
            TermKind::Resume { .. } => resume,
            _ => false,
        };
        if end {
            return true;
        }
        work.extend(blk.term.kind.normal_successors());
    }
    false
}

/// The handlers whose clauses run each time at a node.
type EachAt = BTreeMap<(BodyId, BlockId), Vec<HandlerId>>;

/// The blocks of the handled body of handler `h`, and of the bodies in it,
/// that run a clause of `h` each time they run (track P,
/// [`Frames::post_maybe`]):
///
/// - a node of `own` (the nodes of `each_at` that run a clause of `h` each
///   time);
/// - a node of `each_at` that runs a clause of another handler each time,
///   if each clause of that handler runs a clause of `h` on each path to
///   its end (a `Return` or a `resume`);
/// - the `handle` of a handled body that runs a clause of `h` on each path
///   to its `Return`, if each clause of its handler resumes on each path
///   (`clause::lands`): else a clause can stop the handled body early;
/// - the `scope` of a scope body that runs a clause of `h` on each path to
///   its `Return`.
///
/// `inner` gives the bodies in each body. Only the bodies in the handled
/// body count: the work grows with their size, not with the program.
fn sure_runs(
    p: &Program,
    (each_at, own): (&EachAt, &[(BodyId, BlockId)]),
    inner: &BTreeMap<BodyId, Vec<BodyId>>,
    h: HandlerId,
) -> BTreeMap<BodyId, std::collections::BTreeSet<BlockId>> {
    let mut sure: BTreeMap<BodyId, std::collections::BTreeSet<BlockId>> = BTreeMap::new();
    for &(body, block) in own {
        sure.entry(body).or_default().insert(block);
    }
    let Some(hb) = p.handlers.get(h.index()).map(|d| d.handled) else {
        return sure;
    };
    // The handled body and the bodies in it, the innermost first.
    let mut bodies = vec![hb];
    let mut i = 0;
    while let Some(&b) = bodies.get(i) {
        bodies.extend(inner.get(&b).into_iter().flatten().copied());
        i += 1;
    }
    bodies.reverse();
    let none = std::collections::BTreeSet::new();
    let each_path =
        |sure: &BTreeMap<BodyId, std::collections::BTreeSet<BlockId>>, b: BodyId, resume: bool| {
            p.bodies
                .get(b.index())
                .is_some_and(|x| !returns_without_blocks(x, sure.get(&b).unwrap_or(&none), resume))
        };
    let clauses_run = |sure: &BTreeMap<BodyId, std::collections::BTreeSet<BlockId>>,
                       h2: HandlerId| {
        p.handlers.get(h2.index()).is_some_and(|d| {
            !d.clauses.is_empty() && d.clauses.iter().all(|&(_, c)| each_path(sure, c, true))
        })
    };
    for _ in 0..=bodies.len() {
        let mut changed = false;
        for &body in &bodies {
            let Some(b) = p.bodies.get(body.index()) else {
                continue;
            };
            for (i, blk) in b.blocks.iter().enumerate() {
                let Ok(i) = u32::try_from(i) else {
                    continue;
                };
                let block = BlockId(i);
                if blk.cleanup || sure.get(&body).is_some_and(|s| s.contains(&block)) {
                    continue;
                }
                let ok = match &blk.term.kind {
                    TermKind::Handle { handler, .. } => {
                        p.handlers.get(handler.index()).is_some_and(|d| {
                            d.clauses.iter().all(|&(_, c)| !clause::lands(p, c))
                                && each_path(&sure, d.handled, false)
                        })
                    }
                    TermKind::Scope { scope, .. } => inner
                        .get(&body)
                        .into_iter()
                        .flatten()
                        .filter(|&&sb| {
                            p.bodies
                                .get(sb.index())
                                .is_some_and(|x| x.kind == BodyKind::Scope(*scope))
                        })
                        .any(|&sb| each_path(&sure, sb, false)),
                    TermKind::Perform { .. } | TermKind::Call { .. } => each_at
                        .get(&(body, block))
                        .is_some_and(|hs| hs.iter().any(|&h2| h2 != h && clauses_run(&sure, h2))),
                    _ => false,
                };
                if ok {
                    changed |= sure.entry(body).or_default().insert(block);
                }
            }
        }
        if !changed {
            break;
        }
    }
    sure
}

#[cfg(test)]
mod tests {
    use super::cyclic_of;

    /// The nodes in a cycle, with a walk from each node (the first form of
    /// [`super::cyclic`]).
    fn cyclic_slow(succ: &[Vec<usize>]) -> std::collections::BTreeSet<usize> {
        let mut out = std::collections::BTreeSet::new();
        for start in 0..succ.len() {
            let mut seen = vec![false; succ.len()];
            let mut work: Vec<usize> = succ[start].clone();
            while let Some(x) = work.pop() {
                if x == start {
                    out.insert(start);
                    break;
                }
                if std::mem::replace(&mut seen[x], true) {
                    continue;
                }
                work.extend(succ[x].iter().copied());
            }
        }
        out
    }

    /// Tarjan's components give the nodes of the walks on random graphs.
    #[test]
    fn cyclic_nodes_are_the_nodes_of_the_walks() {
        let mut seed: u64 = 0x2545_f491_4f6c_dd1d;
        let mut next = |m: u64| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            usize::try_from((seed >> 33) % m).unwrap_or(0)
        };
        for _ in 0..500 {
            let n = 1 + next(12);
            let edges = next(30);
            let mut succ = vec![Vec::new(); n];
            for _ in 0..edges {
                let a = next(n as u64);
                let b = next(n as u64);
                succ[a].push(b);
            }
            assert_eq!(cyclic_of(&succ), cyclic_slow(&succ), "{succ:?}");
        }
    }
}
