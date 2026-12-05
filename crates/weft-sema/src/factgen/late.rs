//! Rule R-LATE (track P, `docs/plan/core-ir.md` 6): a `resume` of a
//! captured continuation that runs only after the end of its clause.
//!
//! A clause body `cb` makes a closure `c` with a `Kont` capture of the
//! continuation of `cb`. The facts do not model the `resume` of `c`
//! (`clause::KONT_CAPTURED`): its node moves its argument, uses the
//! continuation and goes on (the weak form). If the `resume` runs while the
//! clause runs, the rest of the handled body runs there, and the weak facts
//! miss it. So a component with such a note has no full facts.
//!
//! The rule R-LATE finds closures whose `resume` can run only after the
//! clause frame left the stack:
//!
//! - `c` has exactly one `Kont` capture, and its source is the continuation
//!   local of its maker `cb`, a clause body;
//! - the program makes `c` at exactly one statement, in `cb`;
//! - each block on each path in `cb` from the block of the make has a quiet
//!   terminator (the verified `weft_verified::kont_late::late_quiet`).
//!
//! A quiet terminator runs no code and does not wait: a `Goto`, a `Switch`,
//! a `Return`, an `Unreachable`, a call of `Vec.push` or `Vec.new`, or a
//! call of a function item whose code is quiet too ([`quiet_fn`]). So no
//! code runs between the make and the end of the clause, and no other task
//! runs there (the scheduler switches tasks only at a wait). The exit of the
//! clause frame ends the continuation record (the verified
//! `Continuation::exit_clause`), and each later resume of it fails
//! (`AlreadyDropped`): the run stops at the `resume`.
//!
//! Thus the weak facts have more paths than each run, and the facts of each
//! other node are those of the code that runs: the facts are full for the
//! proofs. A note of such a closure ([`clause::KontSrc`]) does not put its
//! component outside the proofs ([`super::components_split`]). The rule
//! changes no facts and no verdict of the checker.

use std::collections::BTreeSet;

use weft_ir::{
    AggKind, BlockId, BodyId, BodyKind, Callee, CaptureMode, ClosureId, FnId, Place, Program,
    Rvalue, StmtKind, TermKind,
};

use crate::analysis::clause::KontSrc;

/// The closures of program `p` that keep rule R-LATE (see the module text).
pub fn late_konts(p: &Program) -> BTreeSet<ClosureId> {
    let makes = makes(p);
    let mut out = BTreeSet::new();
    for (i, d) in p.closures.iter().enumerate() {
        let Ok(raw) = u32::try_from(i) else { continue };
        let c = ClosureId(raw);
        let Some(cb) = p.body(d.maker) else { continue };
        let (BodyKind::Clause(..), Some((kl, _))) = (cb.kind, cb.kont) else {
            continue;
        };
        let konts: Vec<_> = d
            .captures
            .iter()
            .filter(|x| x.mode == CaptureMode::Kont)
            .collect();
        let [k] = konts.as_slice() else { continue };
        if k.source != Place::local(kl) {
            continue;
        }
        let at: Vec<&(BodyId, BlockId)> = makes
            .iter()
            .filter(|(x, _)| *x == c)
            .map(|(_, at)| at)
            .collect();
        let [&(mb, start)] = at.as_slice() else {
            continue;
        };
        if mb != d.maker {
            continue;
        }
        if quiet_from(p, d.maker, start) {
            out.insert(c);
        }
    }
    out
}

/// True if the construct `src` of a note is a closure of `late`, or a
/// `Resume` in the body of such a closure.
pub fn is_late(p: &Program, late: &BTreeSet<ClosureId>, src: KontSrc) -> bool {
    match src {
        KontSrc::Run(c) => late.contains(&c),
        KontSrc::Resume(b) => late
            .iter()
            .any(|c| p.closures.get(c.index()).is_some_and(|d| d.body == b)),
    }
}

/// Each make of a closure in program `p`: the closure and its body and
/// block.
fn makes(p: &Program) -> Vec<(ClosureId, (BodyId, BlockId))> {
    let mut out = Vec::new();
    for (bi, b) in p.bodies.iter().enumerate() {
        let Ok(raw) = u32::try_from(bi) else { continue };
        for k in b.block_ids() {
            let Some(blk) = b.block(k) else { continue };
            for s in &blk.stmts {
                if let StmtKind::Assign(_, Rvalue::Aggregate(AggKind::Closure(c), _)) = &s.kind {
                    out.push((*c, (BodyId(raw), k)));
                }
            }
        }
    }
    out
}

/// True if each block on each path from block `start` of body `b` has a
/// quiet terminator. The verified `late_quiet` decides it on a mirror of the
/// body: the flag and the successors of each block.
fn quiet_from(p: &Program, b: BodyId, start: BlockId) -> bool {
    let Some(body) = p.body(b) else { return false };
    let mut quiet = Vec::new();
    let mut succ = Vec::new();
    for k in body.block_ids() {
        let Some(blk) = body.block(k) else {
            return false;
        };
        let q = quiet_term(p, &blk.term.kind, &mut BTreeSet::new());
        quiet.push(q);
        succ.push(if q {
            quiet_successors(&blk.term.kind)
        } else {
            Vec::new()
        });
    }
    weft_verified::kont_late::late_quiet(&quiet, &succ, start.index())
}

/// The normal successors of a quiet terminator. The cleanup block of a
/// quiet call is not one: a quiet callee cannot abort (it performs
/// nothing, asserts nothing and calls only quiet code; a failed bounds
/// check is a fault, which stops the program).
fn quiet_successors(t: &TermKind) -> Vec<usize> {
    match t {
        TermKind::Call { next, .. } => next.iter().map(|n| n.index()).collect(),
        _ => t.normal_successors().iter().map(|n| n.index()).collect(),
    }
}

/// True if terminator `t` runs no code and does not wait. `seen` holds the
/// functions on the current path of the walk of [`quiet_fn`] (a cycle is not
/// quiet).
fn quiet_term(p: &Program, t: &TermKind, seen: &mut BTreeSet<FnId>) -> bool {
    match t {
        TermKind::Goto(_) | TermKind::Switch { .. } | TermKind::Return | TermKind::Unreachable => {
            true
        }
        TermKind::Call {
            callee: Callee::Fn(f, _),
            ..
        } => quiet_fn(p, *f, seen),
        _ => false,
    }
}

/// True if a call of function `f` runs no code that is not quiet: `f` is
/// `Vec.push` or `Vec.new` of the prelude, or its body has only quiet
/// terminators.
fn quiet_fn(p: &Program, f: FnId, seen: &mut BTreeSet<FnId>) -> bool {
    let Some(d) = p.fns.get(f.index()) else {
        return false;
    };
    if d.intrinsic.is_some() {
        return false;
    }
    let Some(b) = d.body else {
        return matches!(d.name.as_str(), "Vec.push" | "Vec.new");
    };
    if !seen.insert(f) {
        return false;
    }
    let Some(body) = p.body(b) else {
        return false;
    };
    let ok = body
        .blocks
        .iter()
        .filter(|blk| !blk.cleanup)
        .all(|blk| quiet_term(p, &blk.term.kind, seen));
    seen.remove(&f);
    ok
}
