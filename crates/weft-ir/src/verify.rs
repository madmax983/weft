//! The well-formedness rules of the IR (`docs/ir.md` section 4).
//!
//! The builder makes bodies that obey these rules. The verifier checks them in each
//! test, in debug builds after each build, and on each input of the gate. A broken
//! rule is a bug of the builder, not an error of the program. The invariants that
//! the design calls "by construction" follow from these rules and from one fact
//! template for each instruction.
//!
//! [`verify_program`] checks V1 to V18. Each [`Broken`] value names its rule, the
//! body, and the block and the local if the rule has them.
//!
//! Some rules are partly structural, because the IR does not keep all the facts that
//! the statement of the rule names:
//!
//! - V9: the builder moves a temporary when it uses the temporary, so a `Move` of a
//!   whole temporary is valid for each type (`move _3` of a `&Vec<u64>` receiver, as
//!   the M3 example of `docs/ir.md` 5.37 shows). For a whole local the verifier
//!   reads [`Props::copy`](crate::Props::copy) of the local. For a part it computes
//!   the property from the type table ([`TyTable::not_copy`], which
//!   `weft_sema::props::ir_props` uses too). A part of a function type can be a closure, whose
//!   properties come from the analysis and not from the type, so the verifier does
//!   not check `Copy` or `Move` of such a part. The same holds for a part of a
//!   continuation type: a `multi` continuation is plain data, a `once` one is not.
//! - V10: an extern function with an empty stated row and no intrinsic meaning
//!   cannot abort. The IR does not record an `assert` in an extern function.
//! - V12: the verifier checks that each temporary has one `Live`, and that at a
//!   `Return` the parameters, the capability and the continuation end last, after
//!   `_0` gets its value and after the temporaries end. A missing `Dead` of a
//!   temporary is a [`Rule::LeakedCell`] (V6). The verified rules of
//!   `weft_verified::ir_temps` decide V12 on a mirror of the body.
//! - V4, V5, V6 and a promoted temporary (`docs/ir.md` 5.10): its one `Live`
//!   can run again in a loop (each run makes a new cell), and can be on one
//!   path only. Its `Dead` is at each exit of the frame and needs no cell.
//!   No cleanup chain ends it, so it can have a cell at `UnwindExit`.
//! - V16: the verifier takes "newest first" for temporaries as "highest index
//!   first", because the builder makes each temporary when it needs it.

use std::cmp::Reverse;
use std::collections::{BTreeMap, BTreeSet, BinaryHeap, HashSet};
use std::fmt;

use weft_verified::ir_cells::{CellBlock, CellBody, CellError, CellOp, ExitClass};
use weft_verified::ir_temps::{EndOp, TempBody, TempError};

use crate::ty::{AdtKind, ExternDeref, FnTy, Lang, Ty};
use crate::{
    id_of, AggKind, BlockId, Body, BodyId, BodyKind, Callee, CapEnvId, CapOperand, CaptureMode,
    ClosureId, EffectId, IterSource, LocalId, LocalKind, OpIdx, Operand, Place, Program, Proj,
    Rvalue, StmtKind, TempKind, TermKind, TyId, TyTable, VariantIdx,
};

/// One broken rule: the rule, and where the verifier found it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Broken {
    /// The rule and its details.
    pub rule: Rule,
    /// The body.
    pub body: BodyId,
    /// The block, if the rule is about one block.
    pub block: Option<BlockId>,
    /// The local, if the rule is about one local.
    pub local: Option<LocalId>,
}

/// A rule that a body or a program breaks. [`Rule::number`] gives the rule of
/// `docs/ir.md` section 4.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Rule {
    /// V1: a successor (this block) is not a block of the body. The entry or the
    /// unwind exit can be the missing block too.
    NoBlock(BlockId),
    /// V2: an edge to this block breaks the cleanup split: a normal edge goes from a
    /// normal block to a cleanup block or back, or an abort edge goes to a normal
    /// block.
    CleanupEdge(BlockId),
    /// V3: a cleanup block ends with a terminator other than `Goto` or `UnwindExit`
    /// (a `Return` among them).
    CleanupTerm,
    /// V4: a local is used where it has no cell on some path from the entry.
    NotLive,
    /// V5: a local gets `Live` while it has a cell.
    LiveTwice,
    /// V6: a local still has a cell at `Return` (other than `_0`) or at `UnwindExit`.
    /// The upvar locals and the environment are not in this rule.
    LeakedCell,
    /// V4 to V6: the state of the cells that the analysis gives at the start of
    /// this block is not a valid must state (`weft_verified::ir_cells`). This is
    /// an error of the analysis, not of the body.
    CellState,
    /// V7: `UnwindExit` is in a block that is not the unwind exit, or the unwind exit
    /// has another terminator.
    UnwindExit,
    /// V8: the projection at this index of the place does not fit the type.
    BadProj(usize),
    /// V8: a `Variant` projection is in a block that no `Switch` on the discriminant
    /// of the same place (for this variant) dominates.
    VariantUntested,
    /// V9: a `Copy` of a value that is not plain data.
    CopyNotCopy,
    /// V9: a `Move` of plain data (not a temporary and not an upvar local).
    MoveOfCopy,
    /// V9: a `Move` through a reference.
    MoveThroughRef,
    /// V10: a terminator that can abort has no `unwind` block.
    NoUnwind,
    /// V11: a capability operand is not a capability value, or a `Row` operand names
    /// an effect that the capability environment of the body binds. One `Row`
    /// operand is valid there: an operation that the handler of a handled body
    /// has no clause for, if no environment around the handler binds the effect
    /// (the operation goes to the handler of a caller, `docs/ir.md` 5.1.8).
    BadCap,
    /// V11: a `Resume` names a place that is not a continuation of the clause, an
    /// upvar local of one, or a `Kont` field of an environment.
    BadKont,
    /// V12: a temporary does not have exactly one `Live`.
    TempLive,
    /// V12: at a `Return`, a statement other than the end of a parameter, the
    /// capability or the continuation comes after the end of one of them.
    FrameEndOrder,
    /// V13: a `Kept` capture is borrowed in the closure body (or through a view of
    /// the environment in a nested body), or its operand in the closure aggregate is
    /// not a copy of its source cell (a whole local, or a capture of the maker
    /// closure or of a view).
    KeptBorrowed,
    /// V13: the stated capture mode is not the mode of rule CAPTURE.
    CaptureMode {
        /// The mode in the closure declaration.
        stated: CaptureMode,
        /// The mode that rule CAPTURE gives.
        rule: CaptureMode,
    },
    /// V14: an upvar local is in a body that cannot have upvar locals, or names a
    /// local that the parent body does not have; the environment is in a body that
    /// is not a closure; or one of them has `Live` or `Dead`.
    BadUpvar,
    /// V14: a `Move` of a place below the environment, or below a view of it in a
    /// nested body (`docs/ir.md` 5.1.7), in a closure that is not `once`.
    EnvMove,
    /// V15: a handled body or a scope body is not named by exactly one terminator, a
    /// clause by exactly one handler, or a closure body by exactly one closure.
    NotOnceRun,
    /// V15: the declaration that the body kind names does not name the body.
    BadKind,
    /// V16: the cleanup chain of a clause does not start with `UnwindKont` of its
    /// continuation.
    KontNotFirst,
    /// V16: a value of a cleanup chain is out of order: the cancel of the tasks of a
    /// scope body (`UnwindValue` of its scope capability), `_0` with a value, then the
    /// temporaries newest first, then the locals from the highest index, then `_0`
    /// with no value, then the parameters.
    UnwindOrder,
    /// V17: a `Drop` is on a place with no `Deref`, or the next statement is not an
    /// `Assign` of the same place.
    BadDrop,
    /// V18: a write of `_0` that reaches a `Return` is not inside the origin of the
    /// `Return`.
    ReturnOrigin,
    /// V19: a copy region (plan stage R0k-b1') is not well formed: a block, the
    /// value or the environment is missing, an edge from outside goes to a block
    /// that is not its entry, an edge out of it is not a `Goto`, or two regions
    /// share a block.
    BadRegion,
    /// V20: a dispatch (plan stage R0z Z6) is not well formed: a test block, an
    /// arm, the miss block or a group is not as `docs/ir.md` 6.1 gives, or a
    /// `ClosureIs` is not the test of a dispatch.
    BadDispatch,
    /// V22: a runtime resume node (plan stage R0z Z4b) is not well formed: its
    /// block does not end with a call of `sim.run` or `with_timeout` in a clause
    /// body whose last argument is a move of a whole local that the block makes a
    /// closure of the record in, or the capture of the record is not a `Kont`
    /// capture of the continuation of that clause.
    BadResumeRun,
    /// V23: a handled body with a resume point of a clause (plan stage R0z Z4
    /// Part B) is not well formed: two records name one handler, the `handle`
    /// of the handler is not in the clause body or in a handled body of another
    /// record of the clause, the continuation of the clause is not `once`, or
    /// no `Resume` of the continuation of the clause is in the handled body or
    /// in a handled body of a record inside it.
    BadResumeHandle,
    /// V24: a closure that no code runs (plan stage R0z C16,
    /// [`Program::unrun`]) is not well formed: the list is not sorted, an id is
    /// in it two times or names no closure, the closure is the closure of a
    /// copy region, or its value is not the value of one make statement of a
    /// whole local that no terminator of the body names.
    BadUnrun,
    /// V25: a slot region (plan stage R0z Z3b) is not well formed: its value
    /// is not a whole local, its slot is not a local of its body of a type
    /// `Vec<F>` of the prelude, or `F` is not the type of the value.
    BadSlot,
}

impl Rule {
    /// Returns the number of the rule in `docs/ir.md` section 4.
    pub const fn number(&self) -> u8 {
        match self {
            Self::NoBlock(_) => 1,
            Self::CleanupEdge(_) => 2,
            Self::CleanupTerm => 3,
            Self::NotLive | Self::CellState => 4,
            Self::LiveTwice => 5,
            Self::LeakedCell => 6,
            Self::UnwindExit => 7,
            Self::BadProj(_) | Self::VariantUntested => 8,
            Self::CopyNotCopy | Self::MoveOfCopy | Self::MoveThroughRef => 9,
            Self::NoUnwind => 10,
            Self::BadCap | Self::BadKont => 11,
            Self::TempLive | Self::FrameEndOrder => 12,
            Self::KeptBorrowed | Self::CaptureMode { .. } => 13,
            Self::BadUpvar | Self::EnvMove => 14,
            Self::NotOnceRun | Self::BadKind => 15,
            Self::KontNotFirst | Self::UnwindOrder => 16,
            Self::BadDrop => 17,
            Self::ReturnOrigin => 18,
            Self::BadRegion => 19,
            Self::BadDispatch => 20,
            Self::BadResumeRun => 22,
            Self::BadResumeHandle => 23,
            Self::BadUnrun => 24,
            Self::BadSlot => 25,
        }
    }

    /// Returns a short text of the rule.
    pub fn text(&self) -> String {
        match self {
            Self::NoBlock(b) => format!("bb{} is not a block of the body", b.0),
            Self::CleanupEdge(b) => format!("the edge to bb{} breaks the cleanup split", b.0),
            Self::CleanupTerm => "a cleanup block ends with a wrong terminator".to_string(),
            Self::NotLive => "a local is used where it can have no cell".to_string(),
            Self::LiveTwice => "a local gets `Live` while it has a cell".to_string(),
            Self::LeakedCell => "a local still has a cell at the end of the frame".to_string(),
            Self::CellState => "the analysis of the cells gave a wrong state".to_string(),
            Self::UnwindExit => "`UnwindExit` is not only in the unwind exit".to_string(),
            Self::BadProj(i) => format!("projection {i} does not fit the type"),
            Self::VariantUntested => {
                "a variant projection has no test of the variant before it".to_string()
            }
            Self::CopyNotCopy => "a copy of a value that is not plain data".to_string(),
            Self::MoveOfCopy => "a move of plain data".to_string(),
            Self::MoveThroughRef => "a move through a reference".to_string(),
            Self::NoUnwind => "a terminator that can abort has no unwind block".to_string(),
            Self::BadCap => "a capability operand is not valid here".to_string(),
            Self::BadKont => "a resume does not name a continuation".to_string(),
            Self::TempLive => "a temporary does not have exactly one `Live`".to_string(),
            Self::FrameEndOrder => "the frame end is out of order".to_string(),
            Self::KeptBorrowed => "a kept capture is borrowed".to_string(),
            Self::CaptureMode { stated, rule } => {
                format!("the capture is {stated:?}, but rule CAPTURE gives {rule:?}")
            }
            Self::BadUpvar => "an upvar local or the environment is not valid".to_string(),
            Self::EnvMove => {
                "a move below the environment of a closure that is not once".to_string()
            }
            Self::NotOnceRun => "a frame is not named exactly once".to_string(),
            Self::BadKind => "the declaration of the body kind does not name the body".to_string(),
            Self::KontNotFirst => {
                "the cleanup chain of a clause does not start with `UnwindKont`".to_string()
            }
            Self::UnwindOrder => "a value of the cleanup chain is out of order".to_string(),
            Self::BadDrop => {
                "a `Drop` is not right before an `Assign` behind a pointer".to_string()
            }
            Self::ReturnOrigin => {
                "a write of `_0` is not inside the origin of the `Return`".to_string()
            }
            Self::BadRegion => "a copy region is not well formed".to_string(),
            Self::BadDispatch => "a dispatch is not well formed".to_string(),
            Self::BadResumeRun => "a runtime resume node is not well formed".to_string(),
            Self::BadResumeHandle => {
                "a handled body with a resume point of a clause is not well formed".to_string()
            }
            Self::BadUnrun => "a closure that no code runs is not well formed".to_string(),
            Self::BadSlot => "a slot region is not well formed".to_string(),
        }
    }
}

impl fmt::Display for Broken {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "V{}: body b{}", self.rule.number(), self.body.0)?;
        if let Some(b) = self.block {
            write!(f, ", bb{}", b.0)?;
        }
        if let Some(l) = self.local {
            write!(f, ", _{}", l.0)?;
        }
        write!(f, ": {}", self.rule.text())
    }
}

/// Checks the rules V1 to V18 on each body of program `p`, with the type table
/// `tys`. Returns each broken rule once, in the order of the bodies.
pub fn verify_program(p: &Program, tys: &TyTable) -> Vec<Broken> {
    let mut out = Vec::new();
    for i in 0..p.bodies.len() {
        out.extend(verify_body(p, tys, BodyId(id_of(i))));
    }
    once_run(p, &mut out);
    regions(p, &mut out);
    slots(p, tys, &mut out);
    dispatches(p, &mut out);
    resume_runs(p, &mut out);
    resume_handles(p, &mut out);
    unrun(p, &mut out);
    let views = env_views(p);
    let made = closure_sites(p);
    for (ci, c) in p.closures.iter().enumerate() {
        let id = ClosureId(id_of(ci));
        let v = views.get(&id).map_or(&[][..], Vec::as_slice);
        let m = made.get(&id).map_or(&[][..], Vec::as_slice);
        kept(p, tys, c, m, v, &mut out);
    }
    let mut seen = HashSet::new();
    out.retain(|b| seen.insert(b.clone()));
    out
}

/// V19: each copy region of program `p` (plan stage R0k-b1') is well formed. Its
/// blocks and its value are in its body, its environment exists, only its entry
/// has an edge from a block outside it, and each edge out of it is a `Goto`. Two
/// regions do not share a block.
fn regions(p: &Program, out: &mut Vec<Broken>) {
    let mut seen: HashSet<(BodyId, BlockId)> = HashSet::new();
    for r in &p.regions {
        let bad = |out: &mut Vec<Broken>, block: Option<BlockId>| {
            out.push(Broken {
                body: r.body,
                block,
                local: None,
                rule: Rule::BadRegion,
            });
        };
        let Some(body) = p.body(r.body) else {
            bad(out, None);
            continue;
        };
        let sorted = r.blocks.windows(2).all(|w| w.first() < w.get(1));
        if !sorted
            || r.blocks.binary_search(&r.entry).is_err()
            || r.blocks.iter().any(|b| body.block(*b).is_none())
            || body.local(r.value.local).is_none()
            || p.cap_envs.get(r.env.index()).is_none()
            || r.env_local.is_some_and(|l| {
                body.local_kind(l) != Some(LocalKind::CopyEnv(r.closure)) || !r.value.is_local()
            })
            // The other closures of the value (plan stage R0z Z3) have the
            // captures of the closure, and the region reads them through
            // its environment local.
            || (!r.also.is_empty() && r.env_local.is_none())
            || r.also.iter().any(|c| {
                let (Some(a), Some(d)) = (p.closures.get(c.index()), p.closures.get(r.closure.index()))
                else {
                    return true;
                };
                a.captures.len() != d.captures.len()
                    || a.captures.iter().zip(&d.captures).any(|(x, y)| x.mode != y.mode)
            })
        {
            bad(out, None);
            continue;
        }
        let inside = |b: BlockId| r.blocks.binary_search(&b).is_ok();
        for (i, blk) in body.blocks.iter().enumerate() {
            let from = bid(i);
            if inside(from) && !seen.insert((r.body, from)) {
                bad(out, Some(from));
            }
            for to in blk.term.kind.successors() {
                let edge_in = !inside(from) && inside(to) && to != r.entry;
                let edge_out =
                    inside(from) && !inside(to) && !matches!(blk.term.kind, TermKind::Goto(_));
                if edge_in || edge_out {
                    bad(out, Some(from));
                }
            }
        }
    }
}

/// V25: each slot region of program `p` (plan stage R0z Z3b,
/// [`crate::CopyRegion::slot`]) is well formed. Its value is a whole local of
/// its body, its slot is a local of its body of a type `Vec<F>` of the
/// prelude, and `F` is the type of the value. The rule reads no other part of
/// the region, so a slot region can also be a kont region.
fn slots(p: &Program, tys: &TyTable, out: &mut Vec<Broken>) {
    for r in &p.regions {
        let Some(v) = r.slot else { continue };
        let ok = p.body(r.body).is_some_and(|body| {
            let elem = body
                .local(v)
                .and_then(|d| tys.lang(d.ty))
                .and_then(|(l, args)| match (l, args) {
                    (crate::ty::Lang::Vec, [t]) => Some(*t),
                    _ => None,
                });
            let value = body.local(r.value.local).map(|d| d.ty);
            r.value.is_local() && elem.is_some() && elem == value
        });
        if !ok {
            out.push(Broken {
                body: r.body,
                block: None,
                local: Some(v),
                rule: Rule::BadSlot,
            });
        }
    }
}

/// V20: each dispatch of program `p` (plan stage R0z Z6) is well formed.
///
/// - The value is a whole local of the body. (An upvar local has no `Live`, so
///   the rule does not ask for one.)
/// - There are two arms or more. The groups are not empty, they do not meet, the
///   closures exist and have distinct bodies (distinct code units: the
///   interpreter tests the code of the value), and they agree on `once`.
/// - The last statement of each test block is `g = ClosureIs(value, group)`, with
///   `g` a whole local, and its terminator is `switch g -> [1: entry,
///   otherwise: next]`: the test of the next arm, or the miss block after the
///   last arm.
/// - The miss block has only `Dead` statements (the end of the result of the
///   last test, as each successor of a test has) and `Unreachable`.
/// - The one edge into an arm entry is from its test. A plain arm ends with a
///   call of the value. The region of a copy arm is in the body and copies the
///   closures of the group, and its value is the value of the dispatch or a
///   local that the arm entry moves it into.
/// - Each `ClosureIs` of the program is the test of an arm.
fn dispatches(p: &Program, out: &mut Vec<Broken>) {
    let bad = |out: &mut Vec<Broken>, body: BodyId, block: Option<BlockId>| {
        out.push(Broken {
            body,
            block,
            local: None,
            rule: Rule::BadDispatch,
        });
    };
    let mut tests: HashSet<(BodyId, BlockId)> = HashSet::new();
    for d in &p.dispatches {
        let Some(body) = p.body(d.body) else {
            bad(out, d.body, None);
            continue;
        };
        let mut seen_c: HashSet<crate::ClosureId> = HashSet::new();
        let mut seen_b: HashSet<BodyId> = HashSet::new();
        let mut once: Option<bool> = None;
        let mut groups_ok =
            d.arms.len() >= 2 && d.value.is_local() && body.local(d.value.local).is_some();
        for a in &d.arms {
            groups_ok &= !a.closures.is_empty();
            for c in &a.closures {
                let Some(cd) = p.closures.get(c.index()) else {
                    groups_ok = false;
                    continue;
                };
                groups_ok &= seen_c.insert(*c) && seen_b.insert(cd.body);
                groups_ok &= *once.get_or_insert(cd.once) == cd.once;
            }
        }
        if !groups_ok {
            bad(out, d.body, None);
            continue;
        }
        let mut preds: Vec<Vec<BlockId>> = vec![Vec::new(); body.blocks.len()];
        for (i, blk) in body.blocks.iter().enumerate() {
            for s in blk.term.kind.successors() {
                if let Some(x) = preds.get_mut(s.index()) {
                    x.push(bid(i));
                }
            }
        }
        for (i, a) in d.arms.iter().enumerate() {
            let next = d.arms.get(i + 1).map_or(d.miss, |n| n.test);
            let Some(t) = body.block(a.test) else {
                bad(out, d.body, Some(a.test));
                continue;
            };
            tests.insert((d.body, a.test));
            let test_ok = match (t.stmts.last().map(|x| &x.kind), &t.term.kind) {
                (
                    Some(StmtKind::Assign(g, Rvalue::ClosureIs(q, cs))),
                    TermKind::Switch {
                        on: Operand::Move(o) | Operand::Copy(o),
                        arms,
                        otherwise,
                    },
                ) => {
                    g.is_local()
                        && o == g
                        && *q == d.value
                        && *cs == a.closures
                        && arms.as_slice() == [(1, a.entry)]
                        && *otherwise == next
                }
                _ => false,
            };
            let one_in = preds
                .get(a.entry.index())
                .is_some_and(|x| x.as_slice() == [a.test]);
            let Some(e) = body.block(a.entry) else {
                bad(out, d.body, Some(a.entry));
                continue;
            };
            let arm_ok = match a.region {
                None => matches!(&e.term.kind, TermKind::Call {
                    callee: crate::Callee::Value(Operand::Move(v) | Operand::Copy(v)),
                    ..
                } if *v == d.value),
                Some(ri) => p.regions.get(ri).is_some_and(|r| {
                    let mut cs: Vec<crate::ClosureId> = r.closures().collect();
                    let mut want = a.closures.clone();
                    cs.sort();
                    want.sort();
                    let moved = e.stmts.iter().any(|x| {
                        matches!(&x.kind, StmtKind::Assign(t, Rvalue::Use(Operand::Move(v)))
                            if *t == r.value && *v == d.value)
                    });
                    r.body == d.body && cs == want && (r.value == d.value || moved)
                }),
            };
            if !test_ok || !one_in || !arm_ok {
                bad(out, d.body, Some(a.test));
            }
        }
        let miss_ok = body.block(d.miss).is_some_and(|m| {
            matches!(m.term.kind, TermKind::Unreachable)
                && m.stmts.iter().all(|x| matches!(x.kind, StmtKind::Dead(_)))
        });
        if !miss_ok {
            bad(out, d.body, Some(d.miss));
        }
    }
    for (bi, body) in p.bodies.iter().enumerate() {
        for (ki, blk) in body.blocks.iter().enumerate() {
            let last = blk.stmts.len().checked_sub(1);
            for (si, x) in blk.stmts.iter().enumerate() {
                if let StmtKind::Assign(_, Rvalue::ClosureIs(..)) = x.kind {
                    if Some(si) != last || !tests.contains(&(BodyId(id_of(bi)), bid(ki))) {
                        bad(out, BodyId(id_of(bi)), Some(bid(ki)));
                    }
                }
            }
        }
    }
}

/// Checks the rules of one body of program `p`: V1 to V12, V14, V16 to V18. The
/// rules V13 and V15 are about more than one body; [`verify_program`] checks them.
pub fn verify_body(p: &Program, tys: &TyTable, id: BodyId) -> Vec<Broken> {
    let Some(body) = p.body(id) else {
        return Vec::new();
    };
    let mut cx = Cx {
        p,
        tys,
        id,
        body,
        out: Vec::new(),
    };
    cx.edges();
    if cx.out.iter().any(|b| matches!(b.rule, Rule::NoBlock(_))) {
        return cx.out;
    }
    let g = Graph::new(body);
    cx.storage(&g);
    cx.types(&g);
    cx.unwinds();
    cx.caps();
    cx.temps();
    cx.upvars();
    cx.chains(&g);
    cx.drops();
    cx.returns(&g);
    cx.out
}

/// The suffixes of cleanup chains that a walk of V16 checked with no broken order:
/// the first value of each one (its rank and local), by its first block and the
/// rank of `_0` in the chain.
type CleanSuffixes = BTreeMap<(usize, Option<u8>), Option<(u8, LocalId)>>;

/// Returns block id `i`.
fn bid(i: usize) -> BlockId {
    BlockId(id_of(i))
}

/// Returns local id `i`.
fn lid(i: usize) -> LocalId {
    LocalId(id_of(i))
}

// ---------------------------------------------------------------------------
// The control-flow graph
// ---------------------------------------------------------------------------

/// The edges of one body (normal and abort edges), the blocks that the entry
/// reaches, and the immediate dominators.
struct Graph {
    /// The successors of each block, one for each edge, in the order of
    /// [`TermKind::successors`].
    succs: Vec<Vec<usize>>,
    /// The predecessors of each block, one for each edge.
    preds: Vec<Vec<usize>>,
    /// The index of each block that the entry reaches in reverse post-order,
    /// or `usize::MAX` for a block that the entry does not reach.
    pos: Vec<usize>,
    /// The immediate dominator of each block that the entry reaches. The entry is
    /// its own dominator.
    idom: Vec<Option<usize>>,
}

impl Graph {
    /// Makes the graph of `body`. Each successor is a block (rule V1 holds).
    fn new(body: &Body) -> Self {
        let n = body.blocks.len();
        let succs: Vec<Vec<usize>> = body
            .blocks
            .iter()
            .map(|b| {
                b.term
                    .kind
                    .successors()
                    .iter()
                    .map(|s| s.index())
                    .filter(|&s| s < n)
                    .collect()
            })
            .collect();
        let mut preds = vec![Vec::new(); n];
        for (b, ss) in succs.iter().enumerate() {
            for &s in ss {
                if let Some(p) = preds.get_mut(s) {
                    p.push(b);
                }
            }
        }
        // Post-order with an explicit stack: long chains of blocks must not use
        // the call stack.
        let entry = body.entry.index();
        let mut post = Vec::new();
        let mut seen = vec![false; n];
        if entry < n {
            let mut stack = vec![(entry, 0usize)];
            seen[entry] = true;
            while let Some((b, i)) = stack.pop() {
                if let Some(&s) = succs[b].get(i) {
                    stack.push((b, i + 1));
                    if !seen[s] {
                        seen[s] = true;
                        stack.push((s, 0));
                    }
                } else {
                    post.push(b);
                }
            }
        }
        let rpo: Vec<usize> = post.into_iter().rev().collect();
        let mut pos = vec![usize::MAX; n];
        for (i, &b) in rpo.iter().enumerate() {
            pos[b] = i;
        }
        let idom = dominators(entry, &succs, &preds);
        Self {
            succs,
            preds,
            pos,
            idom,
        }
    }

    /// Returns true if the entry reaches block `b`.
    fn reached(&self, b: usize) -> bool {
        self.idom.get(b).is_some_and(Option::is_some)
    }
}

/// No vertex: the ancestor of a root of the forest of [`dominators`].
const NONE: usize = usize::MAX;

/// Returns the immediate dominator of each block that `entry` reaches
/// (Lengauer and Tarjan, "A fast algorithm for finding dominators in a
/// flowgraph", the simple version with path compression).
///
/// The cost is close to linear in the edges. The iterative algorithm of Cooper,
/// Harvey and Kennedy is quadratic on a block with many edges in from deep
/// blocks: the failed tests of a wide `match` all go to the next arm.
fn dominators(entry: usize, succs: &[Vec<usize>], preds: &[Vec<usize>]) -> Vec<Option<usize>> {
    let n = succs.len();
    let mut idom: Vec<Option<usize>> = vec![None; n];
    if entry >= n {
        return idom;
    }
    // A depth-first spanning tree: the pre-order number of each block, the
    // block of each number, and the parent of each number.
    let mut pre = vec![NONE; n];
    let mut vertex: Vec<usize> = Vec::new();
    let mut parent: Vec<usize> = Vec::new();
    let mut stack = vec![(entry, NONE)];
    while let Some((b, par)) = stack.pop() {
        if pre[b] != NONE {
            continue;
        }
        pre[b] = vertex.len();
        vertex.push(b);
        parent.push(par);
        for &s in succs[b].iter().rev() {
            if pre[s] == NONE {
                stack.push((s, pre[b]));
            }
        }
    }
    let k = vertex.len();
    let mut semi: Vec<usize> = (0..k).collect();
    let mut dom: Vec<usize> = vec![0; k];
    let mut forest = Forest {
        ancestor: vec![NONE; k],
        label: (0..k).collect(),
    };
    let mut bucket: Vec<Vec<usize>> = vec![Vec::new(); k];
    for w in (1..k).rev() {
        for &pb in &preds[vertex[w]] {
            let v = pre[pb];
            if v == NONE {
                continue;
            }
            let u = forest.eval(v, &semi);
            if semi[u] < semi[w] {
                semi[w] = semi[u];
            }
        }
        bucket[semi[w]].push(w);
        let p = parent[w];
        forest.ancestor[w] = p;
        for v in std::mem::take(&mut bucket[p]) {
            let u = forest.eval(v, &semi);
            dom[v] = if semi[u] < semi[v] { u } else { p };
        }
    }
    for w in 1..k {
        if dom[w] != semi[w] {
            dom[w] = dom[dom[w]];
        }
    }
    for w in 1..k {
        idom[vertex[w]] = Some(vertex[dom[w]]);
    }
    idom[entry] = Some(entry);
    idom
}

/// The forest of [`dominators`]: the ancestor of each vertex (after path
/// compression) and the vertex with the least semidominator on its path.
struct Forest {
    ancestor: Vec<usize>,
    label: Vec<usize>,
}

impl Forest {
    /// Returns the vertex with the least semidominator on the path from `v` to
    /// the root of its tree, the root not included.
    fn eval(&mut self, v: usize, semi: &[usize]) -> usize {
        if self.ancestor[v] == NONE {
            return v;
        }
        // Path compression with an explicit stack: the path can be long.
        let mut path = Vec::new();
        let mut x = v;
        while self.ancestor[x] != NONE && self.ancestor[self.ancestor[x]] != NONE {
            path.push(x);
            x = self.ancestor[x];
        }
        for &y in path.iter().rev() {
            let a = self.ancestor[y];
            if semi[self.label[a]] < semi[self.label[y]] {
                self.label[y] = self.label[a];
            }
            self.ancestor[y] = self.ancestor[a];
        }
        self.label[v]
    }
}

// ---------------------------------------------------------------------------
// Uses of places
// ---------------------------------------------------------------------------

/// One use of a place or a local in a statement or a terminator.
#[derive(Clone, Copy)]
enum Use<'a> {
    /// An operand.
    Op(&'a Operand),
    /// A place that is written, read whole (a length, a discriminant) or named.
    Place(&'a Place),
    /// A place that a reference (or an iterator over elements) points into.
    Borrow(&'a Place),
    /// A local that is not in a place (the orphans of a `ScopeWait`).
    Local(LocalId),
}

/// Calls `f` for each use of a right side.
fn rvalue_uses<'a>(r: &'a Rvalue, f: &mut impl FnMut(Use<'a>)) {
    match r {
        Rvalue::Use(o) | Rvalue::Unary(_, _, o) => f(Use::Op(o)),
        Rvalue::Binary(_, _, x, y) | Rvalue::Iter(IterSource::Range(x, y)) => {
            f(Use::Op(x));
            f(Use::Op(y));
        }
        Rvalue::Ref(p) | Rvalue::Iter(IterSource::Elems(p)) => f(Use::Borrow(p)),
        Rvalue::Len(p) | Rvalue::Discriminant(p) | Rvalue::ClosureIs(p, _) => f(Use::Place(p)),
        Rvalue::Aggregate(_, ops) | Rvalue::Concat(ops) => {
            for o in ops {
                f(Use::Op(o));
            }
        }
    }
}

/// Calls `f` for each use of a statement. `Live`, `Dead` and `UnwindKont` have no
/// uses: the storage rules check them.
fn stmt_uses<'a>(k: &'a StmtKind, f: &mut impl FnMut(Use<'a>)) {
    match k {
        StmtKind::Live(_) | StmtKind::Dead(_) | StmtKind::UnwindKont(_) => {}
        StmtKind::Assign(p, r) => {
            rvalue_uses(r, f);
            f(Use::Place(p));
        }
        StmtKind::Drop(p)
        | StmtKind::Consume(p)
        | StmtKind::Uninit(p)
        | StmtKind::Mention(p)
        | StmtKind::UnwindValue(p, _) => f(Use::Place(p)),
        StmtKind::Bounds(p, o) => {
            f(Use::Place(p));
            f(Use::Op(o));
        }
        StmtKind::Print(ops) => {
            for o in ops {
                f(Use::Op(o));
            }
        }
    }
}

/// Calls `f` for each use of a terminator.
fn term_uses<'a>(k: &'a TermKind, f: &mut impl FnMut(Use<'a>)) {
    match k {
        TermKind::Switch { on, .. } => f(Use::Op(on)),
        TermKind::Call {
            callee, args, dest, ..
        } => {
            if let Callee::Value(o) = callee {
                f(Use::Op(o));
            }
            for o in args {
                f(Use::Op(o));
            }
            f(Use::Place(dest));
        }
        TermKind::Perform {
            cap, args, dest, ..
        } => {
            if let CapOperand::Local(p) = cap {
                f(Use::Place(p));
            }
            for o in args {
                f(Use::Op(o));
            }
            f(Use::Place(dest));
        }
        TermKind::Resume {
            kont, arg, dest, ..
        } => {
            f(Use::Place(kont));
            f(Use::Op(arg));
            f(Use::Place(dest));
        }
        TermKind::Handle { dest, .. } | TermKind::Scope { dest, .. } => f(Use::Place(dest)),
        TermKind::ScopeWait { scope, orphans, .. } => {
            f(Use::Place(scope));
            for l in orphans {
                f(Use::Local(*l));
            }
        }
        TermKind::Spawn {
            scope, task, dest, ..
        } => {
            f(Use::Op(scope));
            f(Use::Op(task));
            if let Some(d) = dest {
                f(Use::Place(d));
            }
        }
        TermKind::Join { task, dest, .. } => {
            f(Use::Op(task));
            f(Use::Place(dest));
        }
        TermKind::Detach { task, .. } => f(Use::Op(task)),
        TermKind::Fork { branches, dest, .. } => {
            for o in branches {
                f(Use::Op(o));
            }
            f(Use::Place(dest));
        }
        TermKind::Assert { cond, .. } => f(Use::Op(cond)),
        TermKind::IterNext { iter, dest, .. } => {
            f(Use::Place(iter));
            f(Use::Place(dest));
        }
        TermKind::Goto(_) | TermKind::Return | TermKind::UnwindExit | TermKind::Unreachable => {}
    }
}

/// Returns the places of a use, if it has one.
const fn use_place<'a>(u: &Use<'a>) -> Option<&'a Place> {
    match u {
        Use::Op(o) => o.place(),
        Use::Place(p) | Use::Borrow(p) => Some(p),
        Use::Local(_) => None,
    }
}

/// Adds a [`CellOp::Use`] for each local that use `u` names: the local, or
/// the base local of the place and each index local of it (V4).
fn use_locals(u: &Use<'_>, ops: &mut Vec<CellOp>) {
    if let Use::Local(l) = u {
        ops.push(CellOp::Use(l.index()));
    }
    let Some(p) = use_place(u) else { return };
    ops.push(CellOp::Use(p.local.index()));
    for pr in &p.proj {
        if let Proj::Index(i) = pr {
            ops.push(CellOp::Use(i.index()));
        }
    }
}

// ---------------------------------------------------------------------------
// The type of a place
// ---------------------------------------------------------------------------

/// The type of a place after some projections.
#[derive(Clone, Copy, Debug)]
enum Pt {
    /// A value of this type.
    Ty(TyId),
    /// The payload of a variant of this enum type.
    Variant(TyId, VariantIdx),
    /// The environment of this closure.
    Env(ClosureId),
    /// The verifier cannot find the type (the table has no interned form of it).
    Unknown,
}

/// Returns type `t` with the type parameters replaced by `args`, if the table has
/// the result. A type with no parameter is the same type.
fn subst(tys: &TyTable, t: TyId, args: &[TyId]) -> Option<TyId> {
    if args.is_empty() || !tys.mentions_param(t) {
        return Some(t);
    }
    let s = |x: TyId| subst(tys, x, args);
    let list = |xs: &[TyId]| xs.iter().map(|&x| s(x)).collect::<Option<Vec<TyId>>>();
    let new = match tys.try_get(t)? {
        Ty::Param(i) => return args.get(*i as usize).copied(),
        Ty::Tuple(ts) => Ty::Tuple(list(ts)?),
        Ty::Array(x, n) => Ty::Array(s(*x)?, *n),
        Ty::Slice(x) => Ty::Slice(s(*x)?),
        Ty::Ref(x) => Ty::Ref(s(*x)?),
        Ty::Iter(x) => Ty::Iter(s(*x)?),
        Ty::Adt(a, xs) => Ty::Adt(*a, list(xs)?),
        Ty::Cont(a, b) => Ty::Cont(s(*a)?, s(*b)?),
        Ty::Fn(f) => Ty::Fn(FnTy {
            params: list(&f.params)?,
            ret: s(f.ret)?,
            row: f.row.clone(),
        }),
        Ty::Unit | Ty::Bool | Ty::Never | Ty::Int(_) | Ty::Scope | Ty::Cap(_) => return Some(t),
    };
    tys.find(&new)
}

/// Returns the first type argument as a place type, or `Unknown`.
fn first_arg(args: &[TyId]) -> Pt {
    args.first().map_or(Pt::Unknown, |&x| Pt::Ty(x))
}

// ---------------------------------------------------------------------------
// The rules of one body
// ---------------------------------------------------------------------------

/// The context of the checks of one body.
struct Cx<'a> {
    p: &'a Program,
    tys: &'a TyTable,
    id: BodyId,
    body: &'a Body,
    out: Vec<Broken>,
}

/// The cells of the locals at a point: one bit for each local.
#[derive(Clone, Debug, PartialEq, Eq)]
struct Cells {
    /// The number of locals.
    len: usize,
    /// The bits, 64 locals in each word.
    words: Vec<u64>,
}

impl Cells {
    /// No local has a cell.
    fn new(len: usize) -> Self {
        Self {
            len,
            words: vec![0; len.div_ceil(64)],
        }
    }

    /// Gives local `i` a cell, or ends its cell.
    fn set(&mut self, i: usize, on: bool) {
        if i >= self.len {
            return;
        }
        if let Some(w) = self.words.get_mut(i / 64) {
            let bit = 1u64 << (i % 64);
            if on {
                *w |= bit;
            } else {
                *w &= !bit;
            }
        }
    }

    /// Keeps only the cells that `other` has too. Returns true if a cell ends.
    fn meet(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for (a, b) in self.words.iter_mut().zip(&other.words) {
            let x = *a & *b;
            if x != *a {
                *a = x;
                changed = true;
            }
        }
        changed
    }
}

/// The writes of `_0` that reach a point. A write is a statement (block, index) or
/// a terminator (block, `usize::MAX`).
type Writes = BTreeSet<(usize, usize)>;

impl<'a> Cx<'a> {
    /// Records a broken rule of this body.
    fn push(&mut self, rule: Rule, block: Option<BlockId>, local: Option<LocalId>) {
        self.out.push(Broken {
            rule,
            body: self.id,
            block,
            local,
        });
    }

    /// Returns the kind of local `l`.
    fn kind(&self, l: LocalId) -> Option<LocalKind> {
        self.body.local_kind(l)
    }

    /// Returns true for a local whose cell belongs to another frame: an upvar local
    /// or the environment of a closure. It has no `Live` and no `Dead`.
    fn foreign(&self, l: LocalId) -> bool {
        matches!(
            self.kind(l),
            Some(LocalKind::Upvar(_) | LocalKind::Env | LocalKind::CopyEnv(_))
        )
    }

    /// Returns true for a promoted temporary (`docs/ir.md` 5.10): each `Live`
    /// of it makes a new cell, its `Dead` at a frame exit needs no cell, and
    /// no cleanup chain ends it.
    fn promoted(&self, l: LocalId) -> bool {
        matches!(self.kind(l), Some(LocalKind::Temp(TempKind::Promoted)))
    }

    /// Returns true for a local that ends last at the frame end: a parameter, the
    /// capability parameter or the continuation.
    fn is_param(&self, l: LocalId) -> bool {
        self.body.params.contains(&l)
            || self.body.caps.iter().any(|(_, c)| *c == l)
            || self.body.kont.is_some_and(|(k, _)| k == l)
    }

    /// V1, V2, V3, V7: the edges and the exits. The verified rules of
    /// `weft_verified::ir_wf` decide them on a mirror of the body.
    fn edges(&mut self) {
        use weft_verified::ir_wf::{EdgeError, TermClass, WfBlock, WfBody};
        let mirror = WfBody {
            entry: self.body.entry.index(),
            unwind_exit: self.body.unwind_exit.index(),
            blocks: self
                .body
                .blocks
                .iter()
                .map(|blk| WfBlock {
                    cleanup: blk.cleanup,
                    normal: blk
                        .term
                        .kind
                        .normal_successors()
                        .iter()
                        .map(|s| s.index())
                        .collect(),
                    unwind: blk.term.kind.unwind().map(BlockId::index),
                    term: match blk.term.kind {
                        TermKind::Goto(_) => TermClass::Goto,
                        TermKind::UnwindExit => TermClass::UnwindExit,
                        _ => TermClass::Other,
                    },
                })
                .collect(),
        };
        for e in weft_verified::ir_wf::edge_errors(&mirror) {
            match e {
                EdgeError::NoBlock { from, to } => {
                    self.push(Rule::NoBlock(bid(to)), from.map(bid), None);
                }
                EdgeError::CleanupEdge { at, to } => {
                    self.push(Rule::CleanupEdge(bid(to)), Some(bid(at)), None);
                }
                EdgeError::CleanupTerm { at } => self.push(Rule::CleanupTerm, Some(bid(at)), None),
                EdgeError::UnwindExit { at } => self.push(Rule::UnwindExit, Some(bid(at)), None),
            }
        }
    }

    /// Applies the storage effect of statement `k` to `cells`.
    fn step_cells(&self, k: &StmtKind, cells: &mut Cells) {
        match k {
            StmtKind::Live(l) => cells.set(l.index(), true),
            StmtKind::Dead(l) if !self.foreign(*l) => cells.set(l.index(), false),
            _ => {}
        }
    }

    /// V4, V5, V6: a must analysis of the cells. A use needs a cell on each path from
    /// the entry. This rule is the source of `bound_before_use` for each component.
    ///
    /// Only a root keeps its state: the entry and each block with more than one
    /// edge in. Any other block gets the state at the end of its one
    /// predecessor, so a walk from a root goes on into it. A worklist takes the
    /// roots in reverse post-order. So on a graph with no loop each root runs
    /// once, after each block that goes to it, and the cost is the blocks times
    /// the words of a state at a branch, not the blocks times the locals.
    fn storage(&mut self, g: &Graph) {
        let n = self.body.locals.len();
        let mut entry = Cells::new(n);
        for l in self.body.entry_locals() {
            entry.set(l.index(), true);
        }
        let entry_cells = entry.words.clone();
        let e = self.body.entry.index();
        let root = |b: usize| b == e || g.preds.get(b).is_none_or(|p| p.len() != 1);
        let mut at: Vec<Option<Cells>> = vec![None; self.body.blocks.len()];
        let mut queued = vec![false; self.body.blocks.len()];
        let mut work: BinaryHeap<Reverse<(usize, usize)>> = BinaryHeap::new();
        if e < at.len() {
            at[e] = Some(entry);
            queued[e] = true;
            work.push(Reverse((g.pos[e], e)));
        }
        while let Some(Reverse((_, r))) = work.pop() {
            queued[r] = false;
            let Some(start) = at[r].clone() else {
                continue;
            };
            let mut walk = vec![(r, start)];
            while let Some((b, mut cells)) = walk.pop() {
                for s in &self.body.blocks[b].stmts {
                    self.step_cells(&s.kind, &mut cells);
                }
                let mut inner: Vec<usize> = Vec::new();
                for &s in &g.succs[b] {
                    if !root(s) {
                        inner.push(s);
                        continue;
                    }
                    let changed = match &mut at[s] {
                        slot @ None => {
                            *slot = Some(cells.clone());
                            true
                        }
                        Some(old) => old.meet(&cells),
                    };
                    if changed && !queued[s] {
                        queued[s] = true;
                        work.push(Reverse((g.pos[s], s)));
                    }
                }
                if let Some(last) = inner.pop() {
                    for s in inner {
                        walk.push((s, cells.clone()));
                    }
                    walk.push((last, cells));
                }
            }
        }
        // The checks: the verified rules of `weft_verified::ir_cells` check
        // the states of the roots, compute the states of the other blocks, and
        // decide V4, V5 and V6 with them.
        let roots: Vec<Option<Vec<u64>>> = at.into_iter().map(|c| c.map(|c| c.words)).collect();
        let mirror = self.cell_mirror(g, entry_cells);
        for e in weft_verified::ir_cells::cell_errors(&mirror, &roots) {
            match e {
                CellError::NotLive { at, local } => {
                    self.push(Rule::NotLive, Some(bid(at)), Some(lid(local)));
                }
                CellError::LiveTwice { at, local } => {
                    self.push(Rule::LiveTwice, Some(bid(at)), Some(lid(local)));
                }
                CellError::Leaked { at, local } => {
                    self.push(Rule::LeakedCell, Some(bid(at)), Some(lid(local)));
                }
                CellError::BadState { block } => self.push(Rule::CellState, block.map(bid), None),
            }
        }
    }

    /// The mirror of the body for the cell rules: the cell operations of each
    /// block, as [`Cx::check_cells`] and [`Cx::step_cells`] see them.
    fn cell_mirror(&self, g: &Graph, entry_cells: Vec<u64>) -> CellBody {
        let body = self.body;
        let n = body.locals.len();
        let flags = |f: &dyn Fn(LocalId) -> bool| (0..n).map(|i| f(lid(i))).collect::<Vec<_>>();
        let blocks = body
            .blocks
            .iter()
            .enumerate()
            .map(|(b, blk)| {
                let mut ops = Vec::new();
                for s in &blk.stmts {
                    match &s.kind {
                        StmtKind::Live(l) => ops.push(CellOp::Live(l.index())),
                        StmtKind::Dead(l) if self.promoted(*l) => ops.push(CellOp::Kill(l.index())),
                        StmtKind::Dead(l) => {
                            ops.push(CellOp::Use(l.index()));
                            if !self.foreign(*l) {
                                ops.push(CellOp::Kill(l.index()));
                            }
                        }
                        StmtKind::UnwindKont(l) => ops.push(CellOp::Use(l.index())),
                        k => stmt_uses(k, &mut |u| use_locals(&u, &mut ops)),
                    }
                }
                term_uses(&blk.term.kind, &mut |u| use_locals(&u, &mut ops));
                CellBlock {
                    ops,
                    succs: g.succs[b].clone(),
                    exit: match blk.term.kind {
                        TermKind::Return => ExitClass::Return,
                        TermKind::UnwindExit => ExitClass::Unwind,
                        _ => ExitClass::Other,
                    },
                }
            })
            .collect();
        CellBody {
            entry: body.entry.index(),
            locals: n,
            entry_cells,
            renew: flags(&|l| self.promoted(l)),
            // An upvar local and the environment keep their cells; `_0` keeps
            // its cell at a `Return`. No cleanup chain ends a promoted
            // temporary.
            kept_return: flags(&|l| self.foreign(l) || l == body.ret),
            kept_unwind: flags(&|l| self.foreign(l) || self.promoted(l)),
            blocks,
        }
    }

    /// V8 and V9: each place fits its type, and each operand fits the properties of
    /// its place.
    fn types(&mut self, g: &Graph) {
        let discr = self.discriminants();
        for (i, blk) in self.body.blocks.iter().enumerate() {
            let id = bid(i);
            let mut uses = Vec::new();
            for s in &blk.stmts {
                // An `Uninit` names the path of a place field of a value built
                // in place, also below a variant that no test chose: it reads
                // nothing (`docs/ir.md` 5.2, 5.17). An `UnwindValue` names a
                // linear part, also the payload of a variant: the unwinder
                // finishes it only if the value has the variant (5.1.6).
                if let StmtKind::Uninit(p) | StmtKind::UnwindValue(p, _) = &s.kind {
                    if let Err(i) = self.place_ty(p) {
                        self.push(Rule::BadProj(i), Some(id), Some(p.local));
                    }
                    continue;
                }
                stmt_uses(&s.kind, &mut |u| uses.push(u));
            }
            term_uses(&blk.term.kind, &mut |u| uses.push(u));
            for u in uses {
                if let Some(p) = use_place(&u) {
                    self.place_fits(p, id, g, &discr);
                }
                if let Use::Op(o) = u {
                    self.operand_fits(o, id);
                }
            }
        }
    }

    /// Returns, for each local, the places whose discriminant the body assigns to it.
    fn discriminants(&self) -> BTreeMap<LocalId, Vec<&'a Place>> {
        let body: &'a Body = self.body;
        let mut m: BTreeMap<LocalId, Vec<&'a Place>> = BTreeMap::new();
        for blk in &body.blocks {
            for s in &blk.stmts {
                if let StmtKind::Assign(t, Rvalue::Discriminant(q)) = &s.kind {
                    if t.is_local() {
                        m.entry(t.local).or_default().push(q);
                    }
                }
            }
        }
        m
    }

    /// Returns the place type of the local of place `p`, before its projections.
    /// The environment of a closure and each view of it (`docs/ir.md` 5.1.7)
    /// have the place type of the environment.
    fn local_pt(&self, l: LocalId) -> Pt {
        let Some(d) = self.body.local(l) else {
            return Pt::Unknown;
        };
        match d.kind {
            LocalKind::Env | LocalKind::Upvar(_) => {
                env_of(self.p, self.id, l).map_or(Pt::Ty(d.ty), Pt::Env)
            }
            // The environment local of a copy region (plan stage R0k-b2) has
            // the place type of the environment of its closure.
            LocalKind::CopyEnv(c) => Pt::Env(c),
            _ => Pt::Ty(d.ty),
        }
    }

    /// Returns the type of place `p`, or the index of the first projection that does
    /// not fit the type.
    fn place_ty(&self, p: &Place) -> Result<Pt, usize> {
        let mut pt = self.local_pt(p.local);
        for (i, pr) in p.proj.iter().enumerate() {
            pt = self.project(pt, pr).ok_or(i)?;
        }
        Ok(pt)
    }

    /// Returns the type after projection `pr` of a place of type `pt`, or `None` if
    /// the projection does not fit the type.
    fn project(&self, pt: Pt, pr: &Proj) -> Option<Pt> {
        let t = match pt {
            Pt::Unknown => return Some(Pt::Unknown),
            Pt::Env(c) => {
                let Proj::Field(f) = pr else { return None };
                return self.env_field_ty(c, f.index());
            }
            Pt::Variant(t, v) => {
                let Proj::Field(f) = pr else { return None };
                let (Ty::Adt(_, args), Some(AdtKind::Enum(vs))) = self.adt_kind(t)? else {
                    return None;
                };
                let fty = *vs.get(v.index())?.fields.get(f.index())?;
                return Some(subst(self.tys, fty, args).map_or(Pt::Unknown, Pt::Ty));
            }
            Pt::Ty(t) => t,
        };
        let Some(ty) = self.tys.try_get(t) else {
            return Some(Pt::Unknown);
        };
        let lang = |a: &crate::AdtId| self.tys.adts().get(a.index()).and_then(|d| d.lang);
        let ext = |a: &crate::AdtId| match self.tys.adts().get(a.index()).map(|d| &d.kind) {
            Some(AdtKind::Extern {
                elem_unstable,
                deref,
            }) => Some((*elem_unstable, *deref)),
            _ => None,
        };
        match (pr, ty) {
            (Proj::Deref(k), Ty::Adt(a, args)) => {
                let ok = lang(a) != Some(Lang::Ptr)
                    && match (k, lang(a), ext(a)) {
                        (crate::DerefKind::Box, Some(Lang::Box), _)
                        | (crate::DerefKind::Rc, Some(Lang::Rc), _) => true,
                        (kind, _, Some((_, Some(d)))) => matches!(
                            (kind, d),
                            (
                                crate::DerefKind::Box | crate::DerefKind::Ref,
                                ExternDeref::Stable
                            ) | (crate::DerefKind::Box, ExternDeref::Unstable)
                                | (crate::DerefKind::Rc, ExternDeref::Group)
                        ),
                        _ => false,
                    };
                ok.then(|| first_arg(args))
            }
            (Proj::Field(f), Ty::Tuple(ts)) => ts.get(f.index()).map(|&x| Pt::Ty(x)),
            (Proj::Field(f), Ty::Adt(a, args)) => {
                match self.tys.adts().get(a.index()).map(|d| &d.kind) {
                    Some(AdtKind::Struct(fs)) => {
                        let fty = fs.get(f.index())?.ty;
                        Some(subst(self.tys, fty, args).map_or(Pt::Unknown, Pt::Ty))
                    }
                    _ => None,
                }
            }
            (Proj::Variant(v), Ty::Adt(a, _)) => {
                match self.tys.adts().get(a.index()).map(|d| &d.kind) {
                    Some(AdtKind::Enum(vs)) if v.index() < vs.len() => Some(Pt::Variant(t, *v)),
                    _ => None,
                }
            }
            (Proj::Deref(crate::DerefKind::Ref), Ty::Ref(x))
            | (Proj::Index(_), Ty::Array(x, _) | Ty::Slice(x)) => Some(Pt::Ty(*x)),
            (Proj::Index(_), Ty::Adt(a, args)) => (lang(a) == Some(Lang::Vec)
                || ext(a).is_some_and(|(e, _)| e.is_some()))
            .then(|| first_arg(args)),
            (Proj::Elems, Ty::Array(x, _) | Ty::Slice(x)) => Some(self.slice_of(*x)),
            (Proj::Elems, Ty::Adt(a, args)) => (lang(a) == Some(Lang::Vec)
                || ext(a).is_some_and(|(e, _)| e.is_some()))
            .then(|| args.first().map_or(Pt::Unknown, |&x| self.slice_of(x))),
            (Proj::Split(..), Ty::Slice(_)) => Some(Pt::Ty(t)),
            _ => None,
        }
    }

    /// Returns `[x]` as a place type.
    fn slice_of(&self, x: TyId) -> Pt {
        self.tys.find(&Ty::Slice(x)).map_or(Pt::Unknown, Pt::Ty)
    }

    /// Returns type `t` and the shape of its definition, if it is a definition.
    fn adt_kind(&self, t: TyId) -> Option<(&Ty, Option<&AdtKind>)> {
        let ty = self.tys.try_get(t)?;
        match ty {
            Ty::Adt(a, _) => Some((ty, self.tys.adts().get(a.index()).map(|d| &d.kind))),
            _ => None,
        }
    }

    /// Returns the type of field `k` of the environment of closure `c`: the type
    /// of its source place in the maker, or a reference to it for `ByRef`.
    fn env_field_ty(&self, c: ClosureId, k: usize) -> Option<Pt> {
        let decl = self.p.closures.get(c.index())?;
        let cap = decl.captures.get(k)?;
        let Some(src) = source_ty(self.p, self.tys, decl, &cap.source) else {
            return Some(Pt::Unknown);
        };
        Some(match cap.mode {
            CaptureMode::ByRef => self.tys.find(&Ty::Ref(src)).map_or(Pt::Unknown, Pt::Ty),
            _ => Pt::Ty(src),
        })
    }

    /// V8 for place `p` in block `b`.
    fn place_fits(
        &mut self,
        p: &Place,
        b: BlockId,
        g: &Graph,
        discr: &BTreeMap<LocalId, Vec<&Place>>,
    ) {
        if let Err(i) = self.place_ty(p) {
            self.push(Rule::BadProj(i), Some(b), Some(p.local));
            return;
        }
        for (i, pr) in p.proj.iter().enumerate() {
            match pr {
                Proj::Index(x) => {
                    let usize_ty = self
                        .body
                        .local(*x)
                        .and_then(|d| self.tys.try_get(d.ty))
                        .is_some_and(|t| *t == Ty::Int(crate::IntTy::Usize));
                    if !usize_ty {
                        self.push(Rule::BadProj(i), Some(b), Some(p.local));
                        return;
                    }
                }
                Proj::Variant(v) => {
                    let prefix = Place {
                        local: p.local,
                        proj: p.proj[..i].to_vec(),
                    };
                    if !self.tested(g, b, &prefix, *v, discr) {
                        self.push(Rule::VariantUntested, Some(b), Some(p.local));
                        return;
                    }
                }
                _ => {}
            }
        }
    }

    /// Returns true if a block that dominates `b` is the arm of variant `v` of a
    /// `Switch` on the discriminant of `prefix`, and that `Switch` is its only way in.
    fn tested(
        &self,
        g: &Graph,
        b: BlockId,
        prefix: &Place,
        v: VariantIdx,
        discr: &BTreeMap<LocalId, Vec<&Place>>,
    ) -> bool {
        if !g.reached(b.index()) {
            return true;
        }
        let mut cur = b.index();
        loop {
            if self.arm_of(g, cur, prefix, v, discr) {
                return true;
            }
            match g.idom.get(cur).copied().flatten() {
                Some(d) if d != cur => cur = d,
                _ => return false,
            }
        }
    }

    /// Returns true if block `a` has one edge in, from a `Switch` on the
    /// discriminant of `prefix`, on the arm of variant `v`.
    fn arm_of(
        &self,
        g: &Graph,
        a: usize,
        prefix: &Place,
        v: VariantIdx,
        discr: &BTreeMap<LocalId, Vec<&Place>>,
    ) -> bool {
        let [s] = g.preds.get(a).map_or(&[][..], Vec::as_slice) else {
            return false;
        };
        let Some(TermKind::Switch { on, arms, .. }) =
            self.body.block(bid(*s)).map(|x| &x.term.kind)
        else {
            return false;
        };
        let arm = arms
            .iter()
            .any(|(val, t)| t.index() == a && *val == u128::from(v.0));
        let on_discr = on.place().is_some_and(|t| {
            t.is_local() && discr.get(&t.local).is_some_and(|qs| qs.contains(&prefix))
        });
        arm && on_discr
    }

    /// Returns whether place `p` holds plain data, or `None` if the verifier cannot
    /// tell (a part of a function type or of a continuation type, or an unknown
    /// type). A continuation is plain data if its operation is `multi`, and its
    /// type does not show that.
    fn place_copy(&self, p: &Place) -> Option<bool> {
        if p.is_local() {
            return self.body.local(p.local).map(|d| d.props.copy);
        }
        let t = match self.place_ty(p).ok()? {
            Pt::Ty(t) | Pt::Variant(t, _) => t,
            Pt::Env(_) | Pt::Unknown => return None,
        };
        match self.tys.try_get(t)? {
            Ty::Fn(_) | Ty::Cont(..) => None,
            _ => Some(!self.tys.not_copy(t)),
        }
    }

    /// V9 for operand `o` in block `b`.
    fn operand_fits(&mut self, o: &Operand, b: BlockId) {
        match o {
            Operand::Const(_) => {}
            Operand::Copy(p) => {
                if self.place_copy(p) == Some(false) {
                    self.push(Rule::CopyNotCopy, Some(b), Some(p.local));
                }
            }
            Operand::Move(p) => {
                if p.proj.contains(&Proj::Deref(crate::DerefKind::Ref)) {
                    self.push(Rule::MoveThroughRef, Some(b), Some(p.local));
                    return;
                }
                let whole_ok = p.is_local()
                    && matches!(
                        self.kind(p.local),
                        Some(LocalKind::Temp(_) | LocalKind::Upvar(_))
                    );
                if !whole_ok && self.place_copy(p) == Some(true) {
                    self.push(Rule::MoveOfCopy, Some(b), Some(p.local));
                }
            }
        }
    }

    /// Returns true if a call of `f` cannot abort: an extern function with an empty
    /// stated row and no meaning of its own.
    fn cannot_abort(&self, callee: &Callee) -> bool {
        let Callee::Fn(f, _) = callee else {
            return false;
        };
        self.p.fns.get(f.index()).is_some_and(|d| {
            d.body.is_none()
                && d.intrinsic.is_none()
                && d.stated_row.as_ref().is_some_and(Vec::is_empty)
        })
    }

    /// V10: each terminator that can abort has an `unwind` block.
    fn unwinds(&mut self) {
        for (i, blk) in self.body.blocks.iter().enumerate() {
            let k = &blk.term.kind;
            if !k.can_abort() || k.unwind().is_some() {
                continue;
            }
            if let TermKind::Call { callee, .. } = k {
                if self.cannot_abort(callee) {
                    continue;
                }
            }
            self.push(Rule::NoUnwind, Some(bid(i)), None);
        }
    }

    /// V21 (plan stage R0z Z4): place `p` of a `Resume` at block `b` is the
    /// `Kont` field of the environment local of the kont region that holds
    /// `b`: a local of kind `CopyEnv(c)`, the `env_local` of the region, one
    /// `Field(i)` projection with `i` the `kont` of the region, and capture
    /// `i` of `c` of mode `Kont`.
    fn region_kont(&self, b: BlockId, p: &Place) -> bool {
        let [Proj::Field(k)] = p.proj.as_slice() else {
            return false;
        };
        let Some(r) = self.p.region_of(self.id, b) else {
            return false;
        };
        r.env_local == Some(p.local)
            && r.kont == Some(k.0)
            && self.body.local_kind(p.local) == Some(LocalKind::CopyEnv(r.closure))
            && self
                .p
                .closures
                .get(r.closure.index())
                .and_then(|d| d.captures.get(k.index()))
                .is_some_and(|c| c.mode == CaptureMode::Kont)
    }

    /// Returns the capture mode of place `p` if it is field `k` of the environment of
    /// this closure body (`env.k`), or of a view of the environment of a closure
    /// around this body (`u.k`).
    fn env_field(&self, p: &Place) -> Option<CaptureMode> {
        let [Proj::Field(k)] = p.proj.as_slice() else {
            return None;
        };
        let c = env_of(self.p, self.id, p.local)?;
        let decl = self.p.closures.get(c.index())?;
        decl.captures.get(k.index()).map(|x| x.mode)
    }

    /// Returns true if the capability environment chain from `env` binds `effect`.
    fn env_binds(&self, env: CapEnvId, effect: EffectId) -> bool {
        let mut cur = Some(env);
        let mut steps = 0;
        while let Some(e) = cur {
            let Some(ce) = self.p.cap_envs.get(e.index()) else {
                return false;
            };
            if ce.adds.iter().any(|(eff, _)| *eff == effect) {
                return true;
            }
            cur = ce.parent;
            steps += 1;
            if steps > self.p.cap_envs.len() {
                return false;
            }
        }
        false
    }

    /// True if this body is the handled body of a handler of effect `e` with no
    /// clause for operation `op`, and no capability environment around the handler
    /// binds `e`: the handler passes the operation on to the handler of a caller
    /// (`docs/ir.md` 5.1.8).
    fn passes_on(&self, e: EffectId, op: OpIdx) -> bool {
        let BodyKind::Handled(h) = self.body.kind else {
            return false;
        };
        let Some(d) = self.p.handlers.get(h.index()) else {
            return false;
        };
        if d.effect != e || d.clauses.iter().any(|(o, _)| *o == op) {
            return false;
        }
        self.p
            .cap_envs
            .get(self.body.cap_env.index())
            .and_then(|c| c.parent)
            .is_none_or(|outer| !self.env_binds(outer, e))
    }

    /// V11: capability operands and continuations.
    fn caps(&mut self) {
        for (i, blk) in self.body.blocks.iter().enumerate() {
            let id = bid(i);
            match &blk.term.kind {
                TermKind::Perform {
                    cap: CapOperand::Local(pl),
                    ..
                } => {
                    let ok = if pl.is_local() {
                        let d = self.body.local(pl.local);
                        let cap_ty = d
                            .and_then(|d| self.tys.try_get(d.ty))
                            .is_some_and(|t| matches!(t, Ty::Cap(_)));
                        match d.map(|d| d.kind) {
                            Some(LocalKind::Cap(_)) => true,
                            Some(LocalKind::Upvar(_)) => cap_ty,
                            _ => false,
                        }
                    } else {
                        self.env_field(pl) == Some(CaptureMode::Cap)
                    };
                    if !ok {
                        self.push(Rule::BadCap, Some(id), Some(pl.local));
                    }
                }
                TermKind::Perform {
                    cap: CapOperand::Row(e),
                    op,
                    ..
                } => {
                    // In a copy region the environment of the region holds
                    // (plan stage R0k-b1'): a `Row` perform there goes past the
                    // function, also in a handled body of the effect.
                    let region = self.p.region_of(self.id, id).map(|r| r.env);
                    let env = region.unwrap_or(self.body.cap_env);
                    if self.env_binds(env, *e) && (region.is_some() || !self.passes_on(*e, *op)) {
                        self.push(Rule::BadCap, Some(id), None);
                    }
                }
                TermKind::Resume { kont, .. } => {
                    let ok = if kont.is_local() {
                        let d = self.body.local(kont.local);
                        let cont_ty = d
                            .and_then(|d| self.tys.try_get(d.ty))
                            .is_some_and(|t| matches!(t, Ty::Cont(..)));
                        match d.map(|d| d.kind) {
                            Some(LocalKind::Kont(_)) => {
                                matches!(self.body.kind, BodyKind::Clause(..))
                            }
                            // A body inside a clause names the continuation
                            // through an upvar local.
                            Some(LocalKind::Upvar(_)) => cont_ty,
                            _ => false,
                        }
                    } else {
                        self.env_field(kont) == Some(CaptureMode::Kont)
                            || self.region_kont(id, kont)
                    };
                    if !ok {
                        self.push(Rule::BadKont, Some(id), Some(kont.local));
                    }
                }
                _ => {}
            }
        }
    }

    /// V12: each temporary has one `Live`; at a `Return` the parameters end last.
    fn temps(&mut self) {
        let body = self.body;
        let mirror = TempBody {
            temp: body
                .locals
                .iter()
                .map(|d| matches!(d.kind, LocalKind::Temp(_)))
                .collect(),
            lives: body
                .blocks
                .iter()
                .map(|blk| {
                    blk.stmts
                        .iter()
                        .filter_map(|s| match s.kind {
                            StmtKind::Live(l) => Some(l.index()),
                            _ => None,
                        })
                        .collect()
                })
                .collect(),
            ends: body
                .blocks
                .iter()
                .map(|blk| {
                    (blk.term.kind == TermKind::Return)
                        .then(|| blk.stmts.iter().map(|s| self.end_op(&s.kind)).collect())
                })
                .collect(),
        };
        for e in weft_verified::ir_temps::temp_errors(&mirror) {
            match e {
                TempError::TempLive { local, block } => {
                    self.push(Rule::TempLive, block.map(bid), Some(lid(local)));
                }
                TempError::EndOrder { at, named } => {
                    self.push(Rule::FrameEndOrder, Some(bid(at)), named.map(lid));
                }
            }
        }
    }

    /// The kind of statement `k` in a block that ends with `Return` (V12): the
    /// end of a parameter, the capability or the continuation, or another
    /// statement with the local that it names first.
    fn end_op(&self, k: &StmtKind) -> EndOp {
        match k {
            StmtKind::Dead(l) if self.is_param(*l) => EndOp::Param,
            StmtKind::Live(l) | StmtKind::Dead(l) | StmtKind::UnwindKont(l) => {
                EndOp::Other(Some(l.index()))
            }
            other => {
                let mut first = None;
                stmt_uses(other, &mut |u| {
                    if first.is_none() {
                        first = use_place(&u).map(|p| p.local.index());
                    }
                });
                EndOp::Other(first)
            }
        }
    }

    /// V14: upvar locals and the environment of a closure.
    fn upvars(&mut self) {
        for (i, d) in self.body.locals.iter().enumerate() {
            let ok =
                match d.kind {
                    LocalKind::Upvar(src) => {
                        self.body.kind.has_upvars()
                            && self
                                .body
                                .parent
                                .and_then(|pb| self.p.body(pb))
                                .is_some_and(|pb| src.index() < pb.locals.len())
                    }
                    LocalKind::Env => matches!(self.body.kind, BodyKind::Closure(_)),
                    // The environment local of a copy region (plan stage R0k-b2):
                    // a region of this body names it, for the same closure.
                    LocalKind::CopyEnv(c) => self.p.regions.iter().any(|r| {
                        r.body == self.id && r.env_local == Some(lid(i)) && r.closure == c
                    }),
                    _ => continue,
                };
            if !ok {
                self.push(Rule::BadUpvar, None, Some(lid(i)));
            }
        }
        for (i, blk) in self.body.blocks.iter().enumerate() {
            for s in &blk.stmts {
                if let StmtKind::Live(l) | StmtKind::Dead(l) = s.kind {
                    if self.foreign(l) {
                        self.push(Rule::BadUpvar, Some(bid(i)), Some(l));
                    }
                }
            }
        }
        // A move below the environment, or below a view of it in a nested body,
        // is valid only in a `once` closure.
        let mut not_once: BTreeMap<LocalId, bool> = BTreeMap::new();
        for (i, d) in self.body.locals.iter().enumerate() {
            if matches!(d.kind, LocalKind::Env | LocalKind::Upvar(_)) {
                if let Some(c) = env_of(self.p, self.id, lid(i)) {
                    let once = self.p.closures.get(c.index()).is_some_and(|x| x.once);
                    not_once.insert(lid(i), !once);
                }
            }
            // The environment local of a copy region (plan stage R0k-b2): a
            // move below it is valid only for a `once` closure (plan stage
            // R0z Z3: the copy moves the value of the closure first). Else the
            // copy only reads its captures.
            if let LocalKind::CopyEnv(c) = d.kind {
                let once = self.p.closures.get(c.index()).is_some_and(|x| x.once);
                not_once.insert(lid(i), !once);
            }
        }
        if !not_once.values().any(|&x| x) {
            return;
        }
        for (i, blk) in self.body.blocks.iter().enumerate() {
            let mut uses = Vec::new();
            for s in &blk.stmts {
                stmt_uses(&s.kind, &mut |u| uses.push(u));
            }
            term_uses(&blk.term.kind, &mut |u| uses.push(u));
            for u in uses {
                if let Use::Op(Operand::Move(p)) = u {
                    if !p.proj.is_empty() && not_once.get(&p.local) == Some(&true) {
                        self.push(Rule::EnvMove, Some(bid(i)), Some(p.local));
                    }
                }
            }
        }
    }

    /// Returns, for each block that the entry reaches on normal edges, whether `_0`
    /// has a value on each path to the start of the block (`must`) and on some path
    /// (`may`).
    fn ret_written(&self) -> Vec<Option<(bool, bool)>> {
        let n = self.body.blocks.len();
        let mut at: Vec<Option<(bool, bool)>> = vec![None; n];
        let e = self.body.entry.index();
        at[e] = Some((false, false));
        let mut work = vec![e];
        while let Some(b) = work.pop() {
            let Some(mut st) = at[b] else { continue };
            let blk = &self.body.blocks[b];
            if blk.stmts.iter().any(|s| self.writes_ret_stmt(&s.kind)) {
                st = (true, true);
            }
            if blk
                .term
                .kind
                .dest()
                .is_some_and(|d| d.local == self.body.ret)
            {
                st = (true, true);
            }
            for s in blk.term.kind.normal_successors() {
                let s = s.index();
                let new = match at[s] {
                    None => st,
                    Some((m, y)) => (m && st.0, y || st.1),
                };
                if at[s] != Some(new) {
                    at[s] = Some(new);
                    work.push(s);
                }
            }
        }
        at
    }

    /// Returns true if statement `k` writes `_0` or a part of it.
    fn writes_ret_stmt(&self, k: &StmtKind) -> bool {
        matches!(k, StmtKind::Assign(p, _) if p.local == self.body.ret)
    }

    /// V16: the order of each cleanup chain.
    ///
    /// Chains share their suffixes (`docs/ir.md` 5.1.6). A suffix that one walk
    /// checked with no broken order is not walked again: the next walk compares
    /// its last value with the first value of the suffix and stops there. So the
    /// cost is linear in the blocks of the chains, not in their lengths.
    fn chains(&mut self, g: &Graph) {
        let written = self.ret_written();
        // The head of each chain, with the state of `_0` at each abort edge into it.
        let mut heads: BTreeMap<usize, Vec<(bool, bool)>> = BTreeMap::new();
        for (i, blk) in self.body.blocks.iter().enumerate() {
            if blk.cleanup || !g.reached(i) {
                continue;
            }
            let Some(u) = blk.term.kind.unwind() else {
                continue;
            };
            let Some(mut st) = written[i] else { continue };
            if blk.stmts.iter().any(|s| self.writes_ret_stmt(&s.kind)) {
                st = (true, true);
            }
            heads.entry(u.index()).or_default().push(st);
        }
        let mut clean = BTreeMap::new();
        for (head, states) in heads {
            let ret_rank = if states.iter().all(|s| s.0) {
                Some(1)
            } else if states.iter().all(|s| !s.1) {
                Some(4)
            } else {
                None
            };
            self.chain(head, ret_rank, &mut clean);
        }
    }

    /// Returns true if `l` is the scope capability of a scope body.
    fn is_scope_cap(&self, l: LocalId) -> bool {
        matches!(self.body.kind, BodyKind::Scope(_))
            && matches!(self.kind(l), Some(LocalKind::ScopeCap))
    }

    /// Returns the rank of local `l` in a cleanup chain (V16): 1 for `_0` with a
    /// value, 2 for a temporary, 3 for another local, 4 for `_0` with no value, 5
    /// for a parameter. `None` for a value that the order skips: the continuation
    /// of a clause, a local of another frame, and `_0` if the paths into the chain
    /// do not agree (`ret_rank` is `None`).
    fn rank(&self, l: LocalId, kont: Option<LocalId>, ret_rank: Option<u8>) -> Option<u8> {
        if Some(l) == kont || self.foreign(l) {
            return None;
        }
        Some(if l == self.body.ret {
            ret_rank?
        } else if matches!(self.kind(l), Some(LocalKind::Temp(_))) {
            2
        } else if self.is_param(l) {
            5
        } else {
            3
        })
    }

    /// V16 for the chain that starts at block `head`. `ret_rank` is the place of `_0`
    /// in the order (1 with a value, 4 with no value), or `None` if the paths into
    /// the chain do not agree. `clean` has the first value of each suffix that a
    /// walk checked with no broken order, by its first block and `ret_rank`.
    fn chain(&mut self, head: usize, ret_rank: Option<u8>, clean: &mut CleanSuffixes) {
        let kont = match (self.body.kind, self.body.kont) {
            (BodyKind::Clause(..), Some((k, _))) => Some(k),
            _ => None,
        };
        let body = self.body;
        if let Some(k) = kont {
            // The first statement of the chain.
            let mut cur = head;
            let mut seen = BTreeSet::new();
            let mut first = None;
            while let Some(blk) = body.blocks.get(cur) {
                if !blk.cleanup || !seen.insert(cur) {
                    break;
                }
                if let Some(s) = blk.stmts.first() {
                    first = Some(&s.kind);
                    break;
                }
                match blk.term.kind {
                    TermKind::Goto(t) => cur = t.index(),
                    _ => break,
                }
            }
            if first != Some(&StmtKind::UnwindKont(k)) {
                self.push(Rule::KontNotFirst, Some(bid(head)), Some(k));
            }
        }
        let bad = |(lr, ll): (u8, LocalId), (rank, l): (u8, LocalId)| {
            rank < lr || (rank == lr && (rank == 2 || rank == 3) && l > ll)
        };
        let mut last: Option<(u8, LocalId)> = None;
        // The blocks of this walk, each with its first value.
        let mut walked: Vec<(usize, Option<(u8, LocalId)>)> = Vec::new();
        let mut ok = true;
        let mut tail: Option<(u8, LocalId)> = None;
        let mut cur = head;
        let mut seen = BTreeSet::new();
        while let Some(blk) = body.blocks.get(cur) {
            if !blk.cleanup || !seen.insert(cur) {
                break;
            }
            if ok {
                if let Some(&first) = clean.get(&(cur, ret_rank)) {
                    let fits = match (last, first) {
                        (Some(a), Some(b)) => a.1 == b.1 || !bad(a, b),
                        _ => true,
                    };
                    if fits {
                        tail = first;
                        break;
                    }
                }
            }
            let mut own = None;
            for s in &blk.stmts {
                let (l, cancel) = match &s.kind {
                    StmtKind::Dead(l) => (*l, false),
                    StmtKind::UnwindValue(p, _) => (p.local, self.is_scope_cap(p.local)),
                    _ => continue,
                };
                // The cancel of the tasks of a scope body comes first: the
                // unwinder cancels them before it frees a value.
                let rank = if cancel {
                    Some(0)
                } else {
                    self.rank(l, kont, ret_rank)
                };
                let Some(rank) = rank else {
                    continue;
                };
                own = own.or(Some((rank, l)));
                let Some(prev) = last else {
                    last = Some((rank, l));
                    continue;
                };
                if prev.1 == l {
                    continue;
                }
                if bad(prev, (rank, l)) {
                    ok = false;
                    self.push(Rule::UnwindOrder, Some(bid(cur)), Some(l));
                } else {
                    last = Some((rank, l));
                }
            }
            walked.push((cur, own));
            match blk.term.kind {
                TermKind::Goto(t) => cur = t.index(),
                _ => break,
            }
        }
        if ok {
            for (b, own) in walked.into_iter().rev() {
                tail = own.or(tail);
                clean.insert((b, ret_rank), tail);
            }
        }
    }

    /// V17: `Drop` only behind a pointer, right before an `Assign` of the same place.
    fn drops(&mut self) {
        for (i, blk) in self.body.blocks.iter().enumerate() {
            for (j, s) in blk.stmts.iter().enumerate() {
                let StmtKind::Drop(p) = &s.kind else { continue };
                let next_ok = matches!(
                    blk.stmts.get(j + 1).map(|n| &n.kind),
                    Some(StmtKind::Assign(q, _)) if q == p
                );
                if !p.has_deref() || !next_ok {
                    self.push(Rule::BadDrop, Some(bid(i)), Some(p.local));
                }
            }
        }
    }

    /// V18: each write of `_0` that reaches a `Return` is inside the origin of the
    /// `Return`: the origin is the expression whose value the frame gives back.
    fn returns(&mut self, g: &Graph) {
        let ret = self.body.ret;
        let n = self.body.blocks.len();
        let step = |set: &mut Writes, w: (usize, usize), p: &Place| {
            if p.is_local() {
                set.clear();
            }
            set.insert(w);
        };
        let mut at: Vec<Option<Writes>> = vec![None; n];
        let e = self.body.entry.index();
        // A worklist in reverse post-order: a join block runs after each block
        // that goes to it (except on a back edge), so it runs once on a graph
        // with no loop. A LIFO worklist runs it again for each edge in.
        let mut queued = vec![false; n];
        let mut work: BinaryHeap<Reverse<(usize, usize)>> = BinaryHeap::new();
        if e < n {
            at[e] = Some(Writes::new());
            queued[e] = true;
            work.push(Reverse((g.pos[e], e)));
        }
        let mut ends: Vec<(usize, Writes)> = Vec::new();
        while let Some(Reverse((_, b))) = work.pop() {
            queued[b] = false;
            let Some(mut set) = at[b].clone() else {
                continue;
            };
            let blk = &self.body.blocks[b];
            for (j, s) in blk.stmts.iter().enumerate() {
                if let StmtKind::Assign(p, _) = &s.kind {
                    if p.local == ret {
                        step(&mut set, (b, j), p);
                    }
                }
            }
            if let Some(d) = blk.term.kind.dest() {
                if d.local == ret {
                    step(&mut set, (b, usize::MAX), d);
                }
            }
            for s in blk.term.kind.normal_successors() {
                let s = s.index();
                let changed = match &mut at[s] {
                    slot @ None => {
                        *slot = Some(set.clone());
                        true
                    }
                    Some(old) => {
                        let before = old.len();
                        old.extend(set.iter().copied());
                        old.len() != before
                    }
                };
                if changed && !queued[s] {
                    queued[s] = true;
                    work.push(Reverse((g.pos[s], s)));
                }
            }
        }
        for (b, blk) in self.body.blocks.iter().enumerate() {
            if blk.term.kind != TermKind::Return {
                continue;
            }
            let Some(mut set) = at[b].clone() else {
                continue;
            };
            for (j, s) in blk.stmts.iter().enumerate() {
                if let StmtKind::Assign(p, _) = &s.kind {
                    if p.local == ret {
                        step(&mut set, (b, j), p);
                    }
                }
            }
            ends.push((b, set));
        }
        for (b, set) in ends {
            let span = self.body.blocks[b].term.origin.span;
            let outside = set.iter().any(|&(wb, wi)| {
                let blk = &self.body.blocks[wb];
                let o = if wi == usize::MAX {
                    blk.term.origin
                } else {
                    blk.stmts[wi].origin
                };
                !span.contains(o.span)
            });
            if outside {
                self.push(Rule::ReturnOrigin, Some(bid(b)), Some(ret));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The rules of more than one body
// ---------------------------------------------------------------------------

/// V15: each handled body and each scope body is named by exactly one terminator,
/// each clause by exactly one handler, and each closure body by exactly one closure.
/// The declaration that a body kind names names the body.
fn once_run(p: &Program, out: &mut Vec<Broken>) {
    let mut named = vec![0u32; p.bodies.len()];
    let mut add = |b: BodyId| {
        if let Some(x) = named.get_mut(b.index()) {
            *x += 1;
        }
    };
    for body in &p.bodies {
        for blk in &body.blocks {
            match &blk.term.kind {
                TermKind::Handle { handler, .. } => {
                    if let Some(h) = p.handlers.get(handler.index()) {
                        add(h.handled);
                    }
                }
                TermKind::Scope { scope, .. } => {
                    if let Some(s) = p.scopes.get(scope.index()) {
                        add(s.body);
                    }
                }
                _ => {}
            }
        }
    }
    for h in &p.handlers {
        for (_, c) in &h.clauses {
            add(*c);
        }
    }
    for c in &p.closures {
        add(c.body);
    }
    for (i, body) in p.bodies.iter().enumerate() {
        let id = BodyId(id_of(i));
        let once = matches!(
            body.kind,
            BodyKind::Handled(_) | BodyKind::Scope(_) | BodyKind::Clause(..) | BodyKind::Closure(_)
        );
        let broken = |rule| Broken {
            rule,
            body: id,
            block: None,
            local: None,
        };
        if once && named[i] != 1 {
            out.push(broken(Rule::NotOnceRun));
            continue;
        }
        let names = match body.kind {
            BodyKind::Fn(f) => p.fns.get(f.index()).is_some_and(|d| d.body == Some(id)),
            BodyKind::Test(t) => p.tests.get(t.index()).is_some_and(|d| d.body == id),
            BodyKind::Closure(c) => p.closures.get(c.index()).is_some_and(|d| d.body == id),
            BodyKind::Clause(h, op) => p
                .handlers
                .get(h.index())
                .is_some_and(|d| d.clauses.contains(&(op, id))),
            BodyKind::Handled(h) => p.handlers.get(h.index()).is_some_and(|d| d.handled == id),
            BodyKind::Scope(s) => p.scopes.get(s.index()).is_some_and(|d| d.body == id),
        };
        if !names {
            out.push(broken(Rule::BadKind));
        }
    }
}

/// Returns the closure whose environment local `l` of body `body` is, or views
/// (`docs/ir.md` 5.1.7): the environment local of a closure body, or an upvar
/// local whose chain of `Upvar` kinds ends at one. A parent has a lower id than
/// its nested bodies, so the walk ends.
fn env_of(p: &Program, body: BodyId, l: LocalId) -> Option<ClosureId> {
    let (mut at, mut l) = (body, l);
    loop {
        let b = p.body(at)?;
        match b.local_kind(l)? {
            LocalKind::Env => {
                return match b.kind {
                    BodyKind::Closure(c) if b.params.first() == Some(&l) => Some(c),
                    _ => None,
                };
            }
            LocalKind::Upvar(src) => {
                let parent = b.parent.filter(|x| x.index() < at.index())?;
                at = parent;
                l = src;
            }
            _ => return None,
        }
    }
}

/// Returns the views of the environment of each closure of `p` (`docs/ir.md`
/// 5.1.7): its environment local in its body, then each upvar local of it in the
/// bodies nested in the closure body, in body order.
fn env_views(p: &Program) -> BTreeMap<ClosureId, Vec<(BodyId, LocalId)>> {
    let mut out: BTreeMap<ClosureId, Vec<(BodyId, LocalId)>> = BTreeMap::new();
    for (bi, b) in p.bodies.iter().enumerate() {
        let id = BodyId(id_of(bi));
        for (li, d) in b.locals.iter().enumerate() {
            if !matches!(d.kind, LocalKind::Env | LocalKind::Upvar(_)) {
                continue;
            }
            if let Some(c) = env_of(p, id, lid(li)) {
                out.entry(c).or_default().push((id, lid(li)));
            }
        }
    }
    out
}

/// Returns true if place `p` of the closure body is at or below field `k` of the
/// environment local `env`.
fn below_field(p: &Place, env: LocalId, k: usize) -> bool {
    p.local == env && matches!(p.proj.first(), Some(Proj::Field(f)) if f.index() == k)
}

/// Returns true if a borrow of place `p` of the closure body borrows the captured
/// variable `k` (rule CAPTURE): `p` is at or below the variable (`env.k`, or
/// `(*env.k)` for a `ByRef` capture) and no `Deref(Ref)` follows it. A borrow
/// through a captured reference points into the target of the reference, not into
/// the cell of the variable.
fn borrows_var(p: &Place, env: LocalId, k: usize, mode: CaptureMode) -> bool {
    if !below_field(p, env, k) {
        return false;
    }
    let skip = if mode == CaptureMode::ByRef {
        if p.proj.get(1) != Some(&Proj::Deref(crate::DerefKind::Ref)) {
            return false;
        }
        2
    } else {
        1
    };
    !p.proj
        .iter()
        .skip(skip)
        .any(|x| *x == Proj::Deref(crate::DerefKind::Ref))
}

/// Returns the type of place `src` of the maker of closure `c`, if the verifier
/// can find it. The maker of a closure has a lower id than the closure body, so
/// the walk through the makers ends.
fn source_ty(p: &Program, tys: &TyTable, c: &crate::ClosureDecl, src: &Place) -> Option<TyId> {
    if c.maker.index() >= c.body.index() {
        return None;
    }
    let maker = p.body(c.maker)?;
    let cx = Cx {
        p,
        tys,
        id: c.maker,
        body: maker,
        out: Vec::new(),
    };
    match cx.place_ty(src).ok()? {
        Pt::Ty(t) => Some(t),
        Pt::Variant(..) | Pt::Env(_) | Pt::Unknown => None,
    }
}

/// Returns the type of each field of the environment of each closure of `p`.
///
/// The type of field `k` is the place type of `env.k` in the closure body, or `None`
/// where the verifier cannot find it. Track M reads them from the JSON form
/// (`json::to_json`, field `envs`).
#[must_use]
pub fn env_tys(p: &Program, tys: &TyTable) -> Vec<Vec<Option<TyId>>> {
    p.closures
        .iter()
        .map(|c| {
            c.captures
                .iter()
                .map(|cap| {
                    let src = source_ty(p, tys, c, &cap.source)?;
                    match cap.mode {
                        CaptureMode::ByRef => tys.find(&Ty::Ref(src)),
                        _ => Some(src),
                    }
                })
                .collect()
        })
        .collect()
}

/// Returns true if the source of capture `k` of closure `c` holds plain data: the
/// properties of a whole local, or of the capture of the maker that the source
/// names, or else the type.
fn source_copy(p: &Program, tys: &TyTable, c: &crate::ClosureDecl, k: usize) -> Option<bool> {
    let cap = c.captures.get(k)?;
    let maker = p.body(c.maker)?;
    let d = maker.local(cap.source.local)?;
    if cap.source.is_local() {
        return Some(d.props.copy);
    }
    let t = source_ty(p, tys, c, &cap.source)?;
    if !matches!(tys.try_get(t), Some(Ty::Fn(_))) {
        return Some(!tys.not_copy(t));
    }
    // A function value of a capture of the maker (or of a view of the
    // environment of a closure around the maker): the properties of its source.
    let (Some(mc), Some(Proj::Field(j))) = (
        env_of(p, c.maker, cap.source.local),
        cap.source.proj.first(),
    ) else {
        return None;
    };
    let outer = p.closures.get(mc.index())?;
    if outer.body.index() >= c.body.index() {
        return None;
    }
    source_copy(p, tys, outer, j.index())
}

/// Returns true if `src` is a cell that a `Kept` capture can share: a whole local
/// of the maker, or a capture `env.j` (or `(*env.j)`) of the maker closure, or a
/// capture `u.j` (or `(*u.j)`) of a view of the environment of a closure around the
/// maker.
fn kept_cell(p: &Program, maker: BodyId, src: &Place) -> bool {
    if src.is_local() {
        return true;
    }
    // A capture of the environment local of a copy region (plan stage R0k-b2)
    // shares the cell of the closure value.
    if matches!(
        p.body(maker).and_then(|b| b.local_kind(src.local)),
        Some(LocalKind::CopyEnv(_))
    ) {
        return matches!(src.proj.as_slice(), [Proj::Field(_)]);
    }
    env_of(p, maker, src.local).is_some()
        && matches!(
            src.proj.as_slice(),
            [Proj::Field(_)] | [Proj::Field(_), Proj::Deref(crate::DerefKind::Ref)]
        )
}

/// Returns the mode that rule CAPTURE (`docs/ir.md` 5.1.7) gives capture `k` of
/// closure `c`, from the views of its environment (`views`: the closure body and
/// the bodies nested in it) and the source local.
fn capture_rule(
    p: &Program,
    tys: &TyTable,
    c: &crate::ClosureDecl,
    k: usize,
    views: &[(BodyId, LocalId)],
) -> Option<CaptureMode> {
    let cap = c.captures.get(k)?;
    let src = p.body(c.maker)?.local(cap.source.local)?;
    let src_ty = if cap.source.is_local() {
        Some(src.ty)
    } else {
        source_ty(p, tys, c, &cap.source)
    };
    let kind = cap.source.is_local().then_some(src.kind);
    match (kind, src_ty.and_then(|t| tys.try_get(t))) {
        (Some(LocalKind::Cap(_)), _) | (_, Some(Ty::Cap(_))) => return Some(CaptureMode::Cap),
        (Some(LocalKind::Kont(_)), _) | (_, Some(Ty::Cont(..))) => return Some(CaptureMode::Kont),
        _ => {}
    }
    if views.is_empty() {
        return None;
    }
    let mut moved = false;
    let mut consumed = false;
    let mut borrowed = false;
    for &(bid, env) in views {
        let Some(body) = p.body(bid) else {
            continue;
        };
        for blk in &body.blocks {
            let mut f = |u: Use<'_>| match u {
                Use::Op(Operand::Move(q)) if below_field(q, env, k) => moved = true,
                Use::Borrow(q) if borrows_var(q, env, k, cap.mode) => borrowed = true,
                _ => {}
            };
            for s in &blk.stmts {
                // A by-value pattern that consumes a linear value takes it, as a move.
                if let StmtKind::Consume(q) = &s.kind {
                    consumed |= below_field(q, env, k);
                }
                stmt_uses(&s.kind, &mut f);
            }
            term_uses(&blk.term.kind, &mut f);
        }
    }
    moved |= consumed;
    let copy = source_copy(p, tys, c, k)?;
    Some(if moved {
        CaptureMode::ByMove
    } else if copy && !borrowed {
        CaptureMode::Kept
    } else {
        CaptureMode::ByRef
    })
}

/// One aggregate that makes a closure: the body, the block and the operands.
type Made<'a> = (BodyId, BlockId, &'a [Operand]);

/// Returns the aggregates that make each closure, in the order of the bodies
/// and the blocks. One pass over the program: a search of the maker for each
/// closure is quadratic in a body that makes many closures.
fn closure_sites(p: &Program) -> BTreeMap<ClosureId, Vec<Made<'_>>> {
    let mut out: BTreeMap<ClosureId, Vec<Made<'_>>> = BTreeMap::new();
    for (i, body) in p.bodies.iter().enumerate() {
        for (bi, blk) in body.blocks.iter().enumerate() {
            for s in &blk.stmts {
                if let StmtKind::Assign(_, Rvalue::Aggregate(AggKind::Closure(cid), ops)) = &s.kind
                {
                    out.entry(*cid)
                        .or_default()
                        .push((BodyId(id_of(i)), bid(bi), ops.as_slice()));
                }
            }
        }
    }
    out
}

/// V13 for closure `c`: a `Kept` capture is never borrowed, its aggregate operand
/// is a copy of its source cell, and each stated mode is the mode of rule CAPTURE.
/// `made` are the aggregates that make the closure ([`closure_sites`]); `views` are
/// the views of the environment of the closure (`docs/ir.md` 5.1.7).
fn kept(
    p: &Program,
    tys: &TyTable,
    c: &crate::ClosureDecl,
    made: &[Made<'_>],
    views: &[(BodyId, LocalId)],
    out: &mut Vec<Broken>,
) {
    let mut first_agg: Option<BlockId> = None;
    for &(body, bi, ops) in made {
        if body != c.maker {
            continue;
        }
        first_agg.get_or_insert(bi);
        for (k, cap) in c.captures.iter().enumerate() {
            if cap.mode != CaptureMode::Kept {
                continue;
            }
            let cell_copy = kept_cell(p, c.maker, &cap.source)
                && matches!(ops.get(k), Some(Operand::Copy(pl)) if *pl == cap.source);
            if !cell_copy {
                out.push(Broken {
                    rule: Rule::KeptBorrowed,
                    body: c.maker,
                    block: Some(bi),
                    local: Some(cap.source.local),
                });
            }
        }
    }
    for &(vb, env) in views {
        let Some(body) = p.body(vb) else {
            continue;
        };
        for (bi, blk) in body.blocks.iter().enumerate() {
            let mut hit = false;
            let mut f = |u: Use<'_>| {
                if let Use::Borrow(q) = u {
                    hit |= c.captures.iter().enumerate().any(|(k, cap)| {
                        cap.mode == CaptureMode::Kept && borrows_var(q, env, k, CaptureMode::Kept)
                    });
                }
            };
            for s in &blk.stmts {
                stmt_uses(&s.kind, &mut f);
            }
            if hit {
                out.push(Broken {
                    rule: Rule::KeptBorrowed,
                    body: vb,
                    block: Some(bid(bi)),
                    local: Some(env),
                });
            }
        }
    }
    for (k, cap) in c.captures.iter().enumerate() {
        let Some(rule) = capture_rule(p, tys, c, k, views) else {
            continue;
        };
        if rule != cap.mode {
            out.push(Broken {
                rule: Rule::CaptureMode {
                    stated: cap.mode,
                    rule,
                },
                body: c.maker,
                block: first_agg,
                local: Some(cap.source.local),
            });
        }
    }
}

/// V22 (plan stage R0z Z4b): each runtime resume node (`Program::resume_runs`,
/// `docs/ir.md` 6.1) is the terminator of a block of a clause body, and the
/// terminator is a call of `sim.run` or `with_timeout` with an `unwind` block.
/// The last argument of the call is a move of a whole local `t`, and the last
/// statement of the block that is not `Live` or `Dead` is `t = closure c(move k)`,
/// with `c` the closure of the record and `k` the continuation local of the
/// clause, which is `once`. The clause body is the maker of `c`, and `c` has one
/// capture, `kont` (index 0), of the mode `Kont` with the source `k`. Two records
/// do not name one block. The form of the block (R-RESUMER) is a rule of the
/// fact generator at the one maker of `c` (`Inst::resume_run`), not of V22.
fn resume_runs(p: &Program, out: &mut Vec<Broken>) {
    let mut seen: HashSet<(BodyId, BlockId)> = HashSet::new();
    for r in &p.resume_runs {
        let ok = seen.insert((r.body, r.block)) && resume_run_ok(p, r);
        if !ok {
            out.push(Broken {
                body: r.body,
                block: Some(r.block),
                local: None,
                rule: Rule::BadResumeRun,
            });
        }
    }
}

/// True if the runtime resume node `r` has the form of V22 ([`resume_runs`]).
fn resume_run_ok(p: &Program, r: &crate::ResumeRun) -> bool {
    let Some(body) = p.body(r.body) else {
        return false;
    };
    let Some((kont, false)) = body.kont else {
        return false;
    };
    if !matches!(body.kind, BodyKind::Clause(..)) {
        return false;
    }
    let Some(blk) = body.block(r.block) else {
        return false;
    };
    let TermKind::Call {
        callee: Callee::Fn(f, _),
        args,
        unwind: Some(_),
        ..
    } = &blk.term.kind
    else {
        return false;
    };
    let intrinsic = p.fns.get(f.index()).and_then(|d| d.intrinsic);
    if !matches!(
        intrinsic,
        Some(crate::Intrinsic::SimRun | crate::Intrinsic::WithTimeout)
    ) {
        return false;
    }
    let Some(Operand::Move(t)) = args.last() else {
        return false;
    };
    if !t.is_local() {
        return false;
    }
    let made = blk
        .stmts
        .iter()
        .rev()
        .find(|x| !matches!(x.kind, StmtKind::Live(_) | StmtKind::Dead(_)));
    let Some(StmtKind::Assign(q, Rvalue::Aggregate(crate::AggKind::Closure(c), ops))) =
        made.map(|x| &x.kind)
    else {
        return false;
    };
    if q != t || *c != r.closure || ops.as_slice() != [Operand::Move(Place::local(kont))] {
        return false;
    }
    let Some(d) = p.closures.get(c.index()) else {
        return false;
    };
    let ([cap], 0) = (d.captures.as_slice(), r.kont) else {
        return false;
    };
    d.maker == r.body
        && cap.mode == CaptureMode::Kont
        && cap.source.is_local()
        && cap.source.local == kont
}

/// V23 (plan stage R0z Z4 Part B): each handled body with a resume point of a
/// clause (`Program::resume_handles`, `docs/ir.md` 6.1). The `handle` of the
/// handler of the record is in the clause body of the record, or in the handled
/// body of another record of the same clause (so the chain from the handled
/// body up to the clause has only handled bodies of records). The clause body
/// has a `once` continuation. At least one `Resume` of that continuation is in the
/// handled body, or in a handled body of a record inside it: its place is an
/// upvar local whose chain of `Upvar` kinds ends at the continuation local, or
/// field `i` of the environment of a kont region of its body whose closure has
/// a `Kont` capture `i` of such a place. One handler has one record. The cause
/// of a record (no clause of the handler can run) is a rule of the fact
/// generator (`Inst::resume_handles`), not of V23.
fn resume_handles(p: &Program, out: &mut Vec<Broken>) {
    let mut seen: HashSet<crate::HandlerId> = HashSet::new();
    for r in &p.resume_handles {
        let ok = seen.insert(r.handler) && resume_handle_ok(p, r);
        if !ok {
            out.push(Broken {
                body: r.clause,
                block: None,
                local: None,
                rule: Rule::BadResumeHandle,
            });
        }
    }
}

/// V24: each closure of [`Program::unrun`] (plan stage R0z C16) is well formed.
///
/// The list is sorted and has no id two times. Each id names a closure that
/// is not the closure of a copy region. One statement of the program makes
/// the closure, into a whole local, and no terminator of that body names the
/// local: no call runs the value there, and no call, perform, `resume`, spawn
/// or fork gives it away. The fact generator checks each other use of the
/// value (`sole_runs`), also in the bodies inside.
fn unrun(p: &Program, out: &mut Vec<Broken>) {
    let bad = |out: &mut Vec<Broken>, body: BodyId| {
        out.push(Broken {
            body,
            block: None,
            local: None,
            rule: Rule::BadUnrun,
        });
    };
    if !p.unrun.windows(2).all(|w| w.first() < w.get(1)) {
        bad(out, BodyId(0));
    }
    for c in &p.unrun {
        let body = p.closures.get(c.index()).map(|d| d.body);
        let ok = body.is_some()
            && !p.regions.iter().any(|r| r.closures().any(|x| x == *c))
            && unrun_ok(p, *c);
        if !ok {
            bad(out, body.unwrap_or(BodyId(0)));
        }
    }
}

/// True if closure `c` has the form of V24 ([`unrun`]): one make statement,
/// into a whole local that no call, perform, `resume`, spawn or fork of its
/// body names.
fn unrun_ok(p: &Program, c: ClosureId) -> bool {
    let mut makes: Vec<(&Body, LocalId)> = Vec::new();
    for b in &p.bodies {
        for blk in &b.blocks {
            for s in &blk.stmts {
                let StmtKind::Assign(q, Rvalue::Aggregate(AggKind::Closure(x), _)) = &s.kind else {
                    continue;
                };
                if *x != c {
                    continue;
                }
                if !q.is_local() {
                    return false;
                }
                makes.push((b, q.local));
            }
        }
    }
    let [(b, l)] = makes.as_slice() else {
        return false;
    };
    let names = |o: &Operand| match o {
        Operand::Copy(q) | Operand::Move(q) => q.local == *l,
        Operand::Const(_) => false,
    };
    b.blocks.iter().all(|blk| match &blk.term.kind {
        TermKind::Call { callee, args, .. } => {
            !matches!(callee, Callee::Value(o) if names(o)) && !args.iter().any(names)
        }
        TermKind::Perform { args, .. } => !args.iter().any(names),
        TermKind::Resume { arg, .. } => !names(arg),
        TermKind::Spawn { task, .. } => !names(task),
        TermKind::Fork { branches, .. } => !branches.iter().any(names),
        _ => true,
    })
}

/// True if the record `r` has the form of V23 ([`resume_handles`]).
fn resume_handle_ok(p: &Program, r: &crate::ResumeHandle) -> bool {
    let Some(cb) = p.body(r.clause) else {
        return false;
    };
    let Some((kont, false)) = cb.kont else {
        return false;
    };
    if !matches!(cb.kind, BodyKind::Clause(..)) {
        return false;
    }
    let Some(hb) = p.handlers.get(r.handler.index()).map(|d| d.handled) else {
        return false;
    };
    // The chain from the handled body up to the clause body: only handled
    // bodies of records of the clause.
    let of_clause = |b: BodyId| -> bool {
        p.body(b).is_some_and(|x| match x.kind {
            BodyKind::Handled(h) => p
                .resume_handles
                .iter()
                .any(|y| y.handler == h && y.clause == r.clause),
            _ => false,
        })
    };
    let mut at = hb;
    let mut chain = vec![hb];
    for _ in 0..=p.bodies.len() {
        let Some(up) = p.body(at).and_then(|x| x.parent) else {
            return false;
        };
        if up == r.clause {
            break;
        }
        if !of_clause(up) {
            return false;
        }
        chain.push(up);
        at = up;
    }
    if !chain.iter().all(|&b| of_clause(b)) {
        return false;
    }
    // A `Resume` of the continuation in the handled body or in a handled body
    // of a record inside it.
    let kont_of = |b: BodyId, place: &Place| -> bool {
        let Some(x) = p.body(b) else {
            return false;
        };
        let upvar_of = |b0: BodyId, l0: crate::LocalId| -> bool {
            let (mut at, mut l) = (b0, l0);
            for _ in 0..=p.bodies.len() {
                let Some(y) = p.body(at) else {
                    return false;
                };
                if at == r.clause {
                    return l == kont;
                }
                let Some(LocalKind::Upvar(src)) = y.local_kind(l) else {
                    return false;
                };
                let Some(up) = y.parent.filter(|u| u.index() < at.index()) else {
                    return false;
                };
                at = up;
                l = src;
            }
            false
        };
        match place.proj.as_slice() {
            [] => {
                matches!(x.local_kind(place.local), Some(LocalKind::Upvar(_)))
                    && upvar_of(b, place.local)
            }
            [crate::Proj::Field(i)] => {
                let Some(LocalKind::CopyEnv(c)) = x.local_kind(place.local) else {
                    return false;
                };
                let region = p.regions.iter().any(|g| {
                    g.body == b
                        && g.env_local == Some(place.local)
                        && g.closure == c
                        && g.kont == Some(i.0)
                });
                let Some(d) = p.closures.get(c.index()) else {
                    return false;
                };
                let Some(cap) = d.captures.get(i.index()) else {
                    return false;
                };
                region
                    && cap.mode == CaptureMode::Kont
                    && cap.source.is_local()
                    && (d.maker == r.clause && cap.source.local == kont
                        || d.maker != r.clause && upvar_of(d.maker, cap.source.local))
            }
            _ => false,
        }
    };
    p.bodies.iter().enumerate().any(|(i, x)| {
        let b = BodyId(id_of(i));
        let in_chain = b == hb
            || (of_clause(b) && {
                let mut at = b;
                let mut hit = false;
                for _ in 0..=p.bodies.len() {
                    if at == hb {
                        hit = true;
                        break;
                    }
                    let Some(up) = p.body(at).and_then(|y| y.parent) else {
                        break;
                    };
                    if !of_clause(up) && up != hb {
                        break;
                    }
                    at = up;
                }
                hit
            });
        in_chain
            && x.blocks.iter().any(|blk| {
                !blk.cleanup
                    && matches!(&blk.term.kind, TermKind::Resume { kont: k, .. } if kont_of(b, k))
            })
    })
}

#[cfg(test)]
mod tests {
    use super::dominators;

    /// The dominators of each block by the definition: a block `d` dominates
    /// `b` if each path from the entry to `b` goes through `d`. A data-flow
    /// fixpoint over sets of blocks; slow, but simple.
    fn by_definition(entry: usize, succs: &[Vec<usize>]) -> Vec<Option<Vec<bool>>> {
        let n = succs.len();
        let mut reach = vec![false; n];
        let mut stack = vec![entry];
        reach[entry] = true;
        while let Some(b) = stack.pop() {
            for &s in &succs[b] {
                if !reach[s] {
                    reach[s] = true;
                    stack.push(s);
                }
            }
        }
        let mut preds = vec![Vec::new(); n];
        for (b, ss) in succs.iter().enumerate() {
            for &s in ss {
                preds[s].push(b);
            }
        }
        let mut dom: Vec<Vec<bool>> = (0..n)
            .map(|b| (0..n).map(|d| b != entry || d == entry).collect())
            .collect();
        let mut changed = true;
        while changed {
            changed = false;
            for b in 0..n {
                if b == entry || !reach[b] {
                    continue;
                }
                let mut new = vec![true; n];
                for &p in preds[b].iter().filter(|&&p| reach[p]) {
                    for d in 0..n {
                        new[d] &= dom[p][d];
                    }
                }
                new[b] = true;
                if new != dom[b] {
                    dom[b] = new;
                    changed = true;
                }
            }
        }
        (0..n).map(|b| reach[b].then(|| dom[b].clone())).collect()
    }

    #[test]
    fn the_dominators_agree_with_the_definition_on_random_graphs() {
        let mut seed: u64 = 0x9e37_79b9_7f4a_7c15;
        let mut next = |m: usize| {
            seed = seed
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            usize::try_from(seed >> 33).unwrap_or(0) % m
        };
        for round in 0..400 {
            let n = 1 + next(14);
            let succs: Vec<Vec<usize>> = (0..n)
                .map(|_| (0..next(4)).map(|_| next(n)).collect())
                .collect();
            let mut preds = vec![Vec::new(); n];
            for (b, ss) in succs.iter().enumerate() {
                for &s in ss {
                    preds[s].push(b);
                }
            }
            let idom = dominators(0, &succs, &preds);
            let want = by_definition(0, &succs);
            for b in 0..n {
                match (&want[b], idom[b]) {
                    (None, None) => {}
                    (Some(doms), Some(i)) => {
                        // The immediate dominator dominates `b`, and each other
                        // strict dominator of `b` dominates it.
                        assert!(doms[i], "round {round}: {succs:?}, block {b}");
                        if b != 0 {
                            assert_ne!(i, b, "round {round}: {succs:?}");
                            let mut chain = vec![false; n];
                            let mut cur = i;
                            loop {
                                chain[cur] = true;
                                match idom[cur] {
                                    Some(d) if d != cur => cur = d,
                                    _ => break,
                                }
                            }
                            for d in 0..n {
                                if d != b {
                                    assert_eq!(
                                        doms[d], chain[d],
                                        "round {round}: {succs:?}, block {b}"
                                    );
                                }
                            }
                        }
                    }
                    other => panic!("round {round}: {succs:?}, block {b}: {other:?}"),
                }
            }
        }
    }
}
