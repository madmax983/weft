//! Translation validation of the effects mirror (track P, "Effects glue
//! validation as built" in `docs/plan/core-ir.md` 6).
//!
//! The glue `weft_sema::factgen::eff_embed` builds a mirror ([`EffProg`]) of
//! each body from the facts. [`crate::eff_embed::eff_check`] checks the
//! rules of the effects model on the mirror. This module checks that the
//! mirror holds the linear values and the continuation state of the facts
//! that the checker decides on.
//!
//! The facts are the facts mirror of the flow analyses ([`FlowFacts`]). The
//! checker computes W0601 and W0602 on them with
//! [`crate::flows_linear::linear_violations`], and W0501 with
//! [`crate::flows_moves::moves_violations`]. Their postconditions are the
//! spec relations `spec_unconsumed`, `spec_overwritten`,
//! `spec_abort_unhandled` and `spec_use_after_move`.
//!
//! An [`EffRefinement`] maps each node of the body to a chain of mirror
//! nodes: `len` nodes from `first` in the block of a frame. Each node of a
//! chain but the last goes on to the next node. The map also gives the
//! slot of each linear variable in each frame, and the variables that are
//! continuations.
//!
//! [`eff_refines`] gives true only when `spec_eff_refines` holds. At each
//! node `n` of the body:
//!
//! - for each variable `v` that is live (`live_linear(v, n)`, which the
//!   check computes with the verified `propagate`): the first node of the
//!   chain has the slot of `v` live, with the `on abort` flag of `v`. The
//!   scope of `v` does not end at `n`. If `n` gives `v` a new value, the
//!   chain has an `Acquire` of the slot while the slot is still live. If
//!   `n` can abort, does not end `v` (with a move, or with no move:
//!   `unwound_at`), and no local handler spares `v` at `n` (`spared_at`:
//!   the abort does not reach `v`), the chain has an
//!   abort point (a call whose callee can perform a `once` operation, or a
//!   `resume` with such a capability in scope) while the slot is still
//!   live, and the
//!   abort point does not take the slot. A variable that the frame has no
//!   slot for (the result of the body, a value of the frame around a
//!   handled body), or that an abort path makes live into `n`, has no
//!   error at `n` on the facts: none of the premises of the rules holds;
//! - for each continuation `v`: if `moved(v, n)`, the first node of the
//!   chain cannot resume. If `n` uses `v`, the chain has a `resume`, or a `capture` that gives `v` to a value (plan stage F16);
//! - for each linear value `v` with no `on abort` that moves into a task
//!   that can lose it (`spec_abort_task`): the chain has a call that takes
//!   the slot of `v` (live, with no `on abort`) and whose callee performs a
//!   `once` operation at its first node;
//! - for each token `v` (an affine value or a `once` value with a slot of
//!   the frame, `spec_tok_ok`): the first node of the chain has the slot
//!   live (with `on abort`) exactly when `spec_tok` holds (a node from `n`
//!   on uses the value, and the value is not moved). If `n` uses `v`, the
//!   chain has a `Consume` of the slot with that state. If `v` is a `once`
//!   value and `n` is a `multi` node, the chain has a suspension point that
//!   can copy the frame, with the slot live there exactly when the frame
//!   holds the value across `n` (`spec_held`: the value is live after `n`,
//!   or a live reference or an argument of `n` points into it);
//! - for each linear value `v` with a slot (`spec_lin_use_ok`): if `n` uses
//!   `v`, and the slot is live at the first node or `v` is moved, the slot
//!   is live only when `v` is not moved, and the chain has a node that
//!   takes the value out of the slot with the state of the first node.
//!
//! `proofs/link` (`eff_refine_link.rs`, `thm_eff_refines_sound`) proves: if
//! `spec_eff_refines` holds and the mirror keeps the rules
//! (`eff_embed::spec_eff_ok`), then the facts have no `unconsumed`,
//! `overwritten`, `abort_unhandled` or (for a continuation)
//! `use_after_move` at a node of the body. `affine_link.rs` adds: no
//! `use_after_move` of a token or of a linear value with a slot (W0302,
//! W0502), and no `live_across_multi` of a token (W0503, all three rules).
//! [`eff_moves_rest`] checks the other pairs on the facts, and
//! `thm_eff_moves_model` gives `spec_eff_moves` from it.
//!
//! `proofs/link` includes this file. `cargo xtask verify` verifies it.

use crate::dataflow::propagate;
use crate::eff_embed::{EffInstr, EffProg, OpMode};
use crate::flows::{adjacency, falses, mark, minus, FlowFacts};
use crate::flows_linear::rows_of;
use vstd::prelude::*;

verus! {

/// The chain of mirror nodes of one node of the body.
#[derive(Debug)]
pub struct EffAt {
    /// The frame (an index into [`EffRefinement::frames`]).
    pub frame: usize,
    /// The first mirror node of the chain, in the block of the frame.
    pub first: usize,
    /// The number of mirror nodes of the chain.
    pub len: usize,
    /// The variables that an abort path makes live into the node (the
    /// value of a clause that stops an abort, at the `Landing` of its
    /// `handle`). The mirror makes them live in the chain of the node.
    pub pre: Vec<usize>,
}

/// A frame of the mirror: a block and the slots of its linear variables.
#[derive(Debug)]
pub struct EffFrame {
    /// The block.
    pub block: usize,
    /// For each variable of the facts, its slot in the block, or `None`.
    pub slot_of: Vec<Option<usize>>,
}

/// The map from the facts of a component to the mirror of one body.
#[derive(Debug)]
pub struct EffRefinement {
    /// For each node of the facts, its chain, or `None` if the node is not
    /// in the body.
    pub node_of: Vec<Option<EffAt>>,
    /// The frames.
    pub frames: Vec<EffFrame>,
    /// For each variable of the facts: it is a continuation.
    pub cont: Vec<bool>,
}

// ---------------------------------------------------------------------------
// The mirror side
// ---------------------------------------------------------------------------

/// Instruction `i` takes the linear value out of slot `s`.
pub open spec fn spec_removes(i: crate::eff_embed::VInstr, s: nat) -> bool {
    match i {
        crate::eff_embed::VInstr::Consume { slot } => slot == s,
        crate::eff_embed::VInstr::Call { moves, .. } => moves.contains(s),
        crate::eff_embed::VInstr::Handle { moves, .. } => moves.contains(s),
        _ => false,
    }
}

/// Instruction `i` is an `Acquire` of slot `s`.
pub open spec fn spec_is_acquire(i: crate::eff_embed::VInstr, s: nat) -> bool {
    match i {
        crate::eff_embed::VInstr::Acquire { slot, .. } => slot == s,
        _ => false,
    }
}

/// No node of the chain before node `j` takes the value out of slot `s`.
pub open spec fn spec_kept(blk: crate::eff_embed::VBlock, first: int, j: int, s: nat) -> bool {
    forall|i: int| 0 <= i < j ==> !#[trigger] spec_removes(blk.nodes[first + i].instr, s)
}

/// The chain of `len` nodes from `first` is a path of the block: each node
/// but the last is not a `return` and goes on to the next node.
pub open spec fn spec_chain_ok(blk: crate::eff_embed::VBlock, first: int, len: int) -> bool {
    &&& 1 <= len
    &&& 0 <= first
    &&& first + len <= blk.nodes.len()
    &&& forall|j: int|
        0 <= j < len - 1 ==> !((#[trigger] blk.nodes[first + j]).instr is Return) && blk.nodes[first + j].succ.len()
            > 0 && blk.nodes[first + j].succ[0] == first + j + 1
}

/// Instruction `i` with the state `a` before it is an abort point that
/// keeps slot `s`: a call whose callee can perform a `once` operation and
/// that does not take the slot, or a `resume` with a capability of a
/// `once` operation in scope. A call that passes only stop capabilities is
/// not an abort point for a kept slot: the abort stops at the handler of a
/// stop capability, and the value goes back to its handle site
/// (`v_kept_abortable`).
pub open spec fn spec_abort_point(p: crate::eff_embed::VProg, sig: crate::eff_embed::VSig, a: crate::eff_embed::VAnn, i: crate::eff_embed::VInstr, s: nat) -> bool {
    match i {
        crate::eff_embed::VInstr::Call { block, caps, moves } => block < p.blocks.len() && crate::eff_embed::v_any_mode(
            p,
            p.blocks[block as int].sig.caps,
            OpMode::Once,
        ) && !moves.contains(s) && !(crate::eff_embed::v_stops_only(sig, caps) && crate::eff_embed::v_is_kept(sig, s as int)),
        crate::eff_embed::VInstr::Resume => crate::eff_embed::v_rups_in(sig, a.env) && crate::eff_embed::v_any_mode(
            p,
            crate::eff_embed::v_resume_ups(sig, a.env),
            OpMode::Once,
        ),
        _ => false,
    }
}

/// Block `c` performs a `once` operation at its first node, through a
/// capability that is not a stop capability.
pub open spec fn spec_aborts_first(p: crate::eff_embed::VProg, c: nat) -> bool {
    &&& c < p.blocks.len()
    &&& p.blocks[c as int].nodes.len() > 0
    &&& match p.blocks[c as int].nodes[0].instr {
        crate::eff_embed::VInstr::Perform { cap, op } => {
            let caps = p.blocks[c as int].sig.caps;
            &&& cap < caps.len()
            &&& caps[cap as int] < p.effs.len()
            &&& op < p.effs[caps[cap as int] as int].len()
            &&& p.effs[caps[cap as int] as int][op as int] == OpMode::Once
            &&& !crate::eff_embed::v_is_stop(p.blocks[c as int].sig, cap as int)
        },
        _ => false,
    }
}

/// Instruction `i` is a call that takes slot `s` into a callee that
/// performs a `once` operation at its first node.
pub open spec fn spec_cancel_call(p: crate::eff_embed::VProg, i: crate::eff_embed::VInstr, s: nat) -> bool {
    match i {
        crate::eff_embed::VInstr::Call { block, moves, .. } => moves.contains(s) && spec_aborts_first(p, block),
        _ => false,
    }
}

/// The chain has an `Acquire` of slot `s` before a node takes the value
/// out of the slot.
pub open spec fn spec_acquire_kept(blk: crate::eff_embed::VBlock, first: int, len: int, s: nat) -> bool {
    exists|j: int|
        0 <= j < len && #[trigger] spec_is_acquire(blk.nodes[first + j].instr, s) && spec_kept(blk, first, j, s)
}

/// The chain has an abort point that keeps slot `s`, before a node takes
/// the value out of the slot.
pub open spec fn spec_aborts_at(p: crate::eff_embed::VProg, blk: crate::eff_embed::VBlock, first: int, len: int, s: nat) -> bool {
    exists|j: int|
        0 <= j < len && #[trigger] spec_abort_point(p, blk.sig, blk.nodes[first + j].ann, blk.nodes[first + j].instr, s)
            && spec_kept(blk, first, j, s)
}

/// The chain has a call that takes slot `s` into a callee that aborts,
/// before a node takes the value out of the slot.
pub open spec fn spec_cancels_at(p: crate::eff_embed::VProg, blk: crate::eff_embed::VBlock, first: int, len: int, s: nat) -> bool {
    exists|j: int|
        0 <= j < len && #[trigger] spec_cancel_call(p, blk.nodes[first + j].instr, s) && spec_kept(blk, first, j, s)
}

/// Instruction `i` uses the continuation of the block: a `resume`, or a
/// `capture` that gives it to a value (plan stage F16).
pub open spec fn spec_k_use(i: crate::eff_embed::VInstr) -> bool {
    i is Resume || i is Capture
}

/// The chain has a node that uses the continuation ([`spec_k_use`]).
pub open spec fn spec_has_k_use(blk: crate::eff_embed::VBlock, first: int, len: int) -> bool {
    exists|j: int| 0 <= j < len && spec_k_use((#[trigger] blk.nodes[first + j]).instr)
}

// ---------------------------------------------------------------------------
// The refinement
// ---------------------------------------------------------------------------

/// Node `n` of the facts is in the body.
pub open spec fn spec_eff_mapped(r: EffRefinement, n: int) -> bool {
    0 <= n < r.node_of@.len() && r.node_of@[n] is Some
}

/// The slot of variable `v` in frame `fr`.
pub open spec fn spec_slot(r: EffRefinement, fr: int, v: int) -> Option<usize> {
    if 0 <= v < r.frames@[fr].slot_of@.len() {
        r.frames@[fr].slot_of@[v]
    } else {
        None
    }
}

/// Variable `v` is a continuation.
pub open spec fn spec_cont(r: EffRefinement, v: int) -> bool {
    crate::flows::spec_flag(r.cont@, v)
}

/// No premise of `unconsumed`, `overwritten` and the first rule of
/// `abort_unhandled` other than `live_linear` holds for `v` at `n`.
pub open spec fn spec_direct(f: &FlowFacts, v: int, n: int) -> bool {
    &&& !crate::flows::spec_has(f.scope_end@, v, n)
    &&& !crate::flows::spec_rebound_at(f, v, n)
    &&& !crate::flows_linear::spec_overwrite_at(f, v, n)
    &&& !(crate::flows::spec_flag(f.may_abort@, n) && !crate::flows_linear::spec_ends_linear(f, v, n)
        && !crate::flows::spec_has(f.unwound_at@, v, n) && !crate::flows_linear::spec_has_on_abort(f, v)
        && !crate::flows::spec_spared_at(f, v, n))
}

/// The block of the frame of node `n`.
pub open spec fn spec_blk(p: crate::eff_embed::VProg, r: EffRefinement, n: int) -> crate::eff_embed::VBlock {
    p.blocks[r.frames@[r.node_of@[n].unwrap().frame as int].block as int]
}

/// The rules of a live value `v` at node `n` of the body.
pub open spec fn spec_live_ok(f: &FlowFacts, p: crate::eff_embed::VProg, r: EffRefinement, n: int, v: int) -> bool {
    let at = r.node_of@[n].unwrap();
    let blk = spec_blk(p, r, n);
    let a0 = blk.nodes[at.first as int].ann;
    crate::flows_linear::spec_live_linear(f, v, n) ==> match spec_slot(r, at.frame as int, v) {
        Some(s) => if at.pre@.contains(v as usize) {
            spec_direct(f, v, n)
        } else {
            &&& s < a0.lin.len()
            &&& a0.lin[s as int] == Some(crate::flows_linear::spec_has_on_abort(f, v))
            &&& !crate::flows::spec_has(f.scope_end@, v, n)
            &&& crate::flows::spec_rebound_at(f, v, n) || crate::flows_linear::spec_overwrite_at(f, v, n) ==> spec_acquire_kept(
                blk,
                at.first as int,
                at.len as int,
                s as nat,
            )
            &&& crate::flows::spec_flag(f.may_abort@, n) && !crate::flows_linear::spec_ends_linear(f, v, n)
                && !crate::flows::spec_has(f.unwound_at@, v, n) && !crate::flows::spec_spared_at(f, v, n)
                ==> spec_aborts_at(
                p,
                blk,
                at.first as int,
                at.len as int,
                s as nat,
            )
        },
        None => spec_direct(f, v, n),
    }
}

/// The rules of a continuation `v` at node `n` of the body.
pub open spec fn spec_cont_ok(f: &FlowFacts, p: crate::eff_embed::VProg, r: EffRefinement, n: int, v: int) -> bool {
    let at = r.node_of@[n].unwrap();
    let blk = spec_blk(p, r, n);
    spec_cont(r, v) ==> {
        &&& crate::flows_moves::spec_moved(f, v, n) ==> !blk.nodes[at.first as int].ann.k
        &&& crate::flows::spec_uses(f, v, n) ==> spec_has_k_use(blk, at.first as int, at.len as int)
    }
}

/// The rules of a value `v` that moves into a task at node `n` of the
/// body, where the task can lose it (`spec_abort_task`).
pub open spec fn spec_task_ok(f: &FlowFacts, p: crate::eff_embed::VProg, r: EffRefinement, n: int, v: int) -> bool {
    let at = r.node_of@[n].unwrap();
    let blk = spec_blk(p, r, n);
    let a0 = blk.nodes[at.first as int].ann;
    crate::flows_linear::spec_abort_task(f, v, n) ==> match spec_slot(r, at.frame as int, v) {
        Some(s) => {
            &&& s < a0.lin.len()
            &&& a0.lin[s as int] == Some(false)
            &&& spec_cancels_at(p, blk, at.first as int, at.len as int, s as nat)
        },
        None => false,
    }
}

// ---------------------------------------------------------------------------
// The tokens: affine values and `once` values
// ---------------------------------------------------------------------------

/// Variable `v` has a token in frame `fr`: a slot of the frame, and `v` is
/// not linear and not a continuation. The token stands for an affine value
/// or a `once` value (a `once` closure, a `uniq` value): a linear value of
/// the model with `on abort` (the unwinder drops it). A move or a run of
/// the value consumes the token. A use that keeps the value consumes the
/// token and acquires it again. A drop is a `Consume` too.
pub open spec fn spec_token(f: &FlowFacts, r: EffRefinement, fr: int, v: int) -> bool {
    &&& spec_slot(r, fr, v) is Some
    &&& !crate::flows_linear::spec_linear(f, v)
    &&& !spec_cont(r, v)
}

/// The token of `v` is live before node `n`: a node from `n` on uses the
/// value (`uses(v, n)`, or `live_out(v, n)` and `n` does not give `v` a new
/// value), and the value is not moved (`moved(v, n)`).
pub open spec fn spec_tok(f: &FlowFacts, v: int, n: int) -> bool {
    &&& crate::flows::spec_uses(f, v, n) || (crate::flows_multi::spec_live_out(f, v, n)
        && !crate::flows::spec_rebound_at(f, v, n))
    &&& !crate::flows_moves::spec_moved(f, v, n)
}

/// A reference into the `!Move` value `v` is live after node `n`: a
/// variable `r` points into a place `a` inside `v` (`spec_inside`), and a
/// later node uses `r`.
pub open spec fn spec_ref_held(f: &FlowFacts, v: int, n: int) -> bool {
    exists|r: int, a: int|
        #[trigger] crate::flows::spec_has(f.points_into@, r, a) && crate::flows_multi::spec_live_out(f, r, n)
            && crate::flows_multi::spec_inside(f, a, v)
}

/// A reference argument of node `n` points into a place inside the `!Move`
/// value `v`: the callee holds the reference while it runs.
pub open spec fn spec_arg_held(f: &FlowFacts, v: int, n: int) -> bool {
    exists|a: int| #[trigger] crate::flows::spec_has(f.call_arg@, n, a) && crate::flows_multi::spec_inside(f, a, v)
}

/// The frame holds the value `v` across the suspension point of node `n`:
/// a later node uses `v` (`live_out`), a live reference points into it
/// ([`spec_ref_held`]), or an argument of `n` points into it
/// ([`spec_arg_held`]). A copy of the frame at `n` then has the value.
/// The value of a node that gives `v` a new value is in the frame before
/// the copy, and a moved value that a later node uses is too: the encoding
/// keeps the value in the frame where the checker counts it.
pub open spec fn spec_held(f: &FlowFacts, v: int, n: int) -> bool {
    ||| crate::flows_multi::spec_live_out(f, v, n)
    ||| spec_ref_held(f, v, n)
    ||| spec_arg_held(f, v, n)
}

/// Instruction `i` is a `Consume` of slot `s`.
pub open spec fn spec_is_consume(i: crate::eff_embed::VInstr, s: nat) -> bool {
    match i {
        crate::eff_embed::VInstr::Consume { slot } => slot == s,
        _ => false,
    }
}

/// Instruction `i` with the state `a` before it is a suspension point
/// that can copy the frame and that keeps slot `s`: a call whose callee
/// can perform a `multi` operation and that does not take the slot, or a
/// `resume` with a capability of a `multi` operation in scope.
pub open spec fn spec_copy_point(p: crate::eff_embed::VProg, sig: crate::eff_embed::VSig, a: crate::eff_embed::VAnn, i: crate::eff_embed::VInstr, s: nat) -> bool {
    match i {
        crate::eff_embed::VInstr::Call { block, moves, .. } => !moves.contains(s) && block < p.blocks.len()
            && crate::eff_embed::v_any_mode(p, p.blocks[block as int].sig.caps, OpMode::Multi),
        crate::eff_embed::VInstr::Resume => crate::eff_embed::v_rups_in(sig, a.env) && crate::eff_embed::v_any_mode(
            p,
            crate::eff_embed::v_resume_ups(sig, a.env),
            OpMode::Multi,
        ),
        _ => false,
    }
}

/// The chain has a `Consume` of slot `s` with the state of the slot at the
/// first node: the use of the value at the node.
pub open spec fn spec_use_at(blk: crate::eff_embed::VBlock, first: int, len: int, s: nat) -> bool {
    exists|j: int|
        0 <= j < len && #[trigger] spec_is_consume(blk.nodes[first + j].instr, s) && s < blk.nodes[first + j].ann.lin.len()
            && blk.nodes[first + j].ann.lin[s as int] == blk.nodes[first].ann.lin[s as int]
}

/// The chain has a suspension point that can copy the frame and keeps slot
/// `s`, with the slot live there exactly when `mid` holds.
pub open spec fn spec_copy_at(p: crate::eff_embed::VProg, blk: crate::eff_embed::VBlock, first: int, len: int, s: nat, mid: bool) -> bool {
    exists|j: int|
        0 <= j < len && #[trigger] spec_copy_point(p, blk.sig, blk.nodes[first + j].ann, blk.nodes[first + j].instr, s)
            && s < blk.nodes[first + j].ann.lin.len() && (blk.nodes[first + j].ann.lin[s as int] is Some) == mid
}

/// The rules of the token of `v` at node `n` of the body:
///
/// - the state: the slot of `v` is live at the first node of the chain
///   exactly when `spec_tok` holds (with `on abort`);
/// - a use: if `n` uses `v`, the chain has a `Consume` of the slot with
///   the state of the first node;
/// - a copy: if `n` is a `multi` node and `v` is a `once` value that no
///   local handler spares there, the chain has a suspension point that can
///   copy the frame, and the slot is live there exactly when the frame
///   holds the value across `n` ([`spec_held`]).
pub open spec fn spec_tok_ok(f: &FlowFacts, p: crate::eff_embed::VProg, r: EffRefinement, n: int, v: int) -> bool {
    let at = r.node_of@[n].unwrap();
    let blk = spec_blk(p, r, n);
    let a0 = blk.nodes[at.first as int].ann;
    let s = spec_slot(r, at.frame as int, v).unwrap();
    spec_token(f, r, at.frame as int, v) ==> {
        &&& s < a0.lin.len()
        &&& a0.lin[s as int] == (if spec_tok(f, v, n) { Some(true) } else { None })
        &&& crate::flows::spec_uses(f, v, n) ==> spec_use_at(blk, at.first as int, at.len as int, s as nat)
        &&& crate::flows_multi::spec_once_var(f, v) && crate::flows_multi::spec_multi_at(f, n)
            && !crate::flows::spec_spared_at(f, v, n) ==> spec_copy_at(
            p,
            blk,
            at.first as int,
            at.len as int,
            s as nat,
            spec_held(f, v, n),
        )
    }
}

/// The copy rule of a linear value `v` with a slot at node `n` of the
/// body (W0503 of a linear value): if `v` is a `once` value, `n` is a
/// `multi` node that no local handler spares for `v`, and the frame holds
/// `v` across `n` ([`spec_held`]), the chain has a suspension point that
/// can copy the frame with the slot live. The multi rule of the model
/// rejects a live linear value there.
pub open spec fn spec_lin_copy_ok(f: &FlowFacts, p: crate::eff_embed::VProg, r: EffRefinement, n: int, v: int) -> bool {
    let at = r.node_of@[n].unwrap();
    let blk = spec_blk(p, r, n);
    let s = spec_slot(r, at.frame as int, v).unwrap();
    spec_lin_slot(f, r, at, v) && crate::flows_multi::spec_once_var(f, v) && crate::flows_multi::spec_multi_at(f, n)
        && !crate::flows::spec_spared_at(f, v, n) && spec_held(f, v, n) ==> spec_copy_at(
        p,
        blk,
        at.first as int,
        at.len as int,
        s as nat,
        true,
    )
}

/// Variable `v` is a linear value with a slot in the frame of the chain
/// `at`, and no abort path makes it live into the node (`at.pre`).
pub open spec fn spec_lin_slot(f: &FlowFacts, r: EffRefinement, at: EffAt, v: int) -> bool {
    &&& spec_slot(r, at.frame as int, v) is Some
    &&& crate::flows_linear::spec_linear(f, v)
    &&& !spec_cont(r, v)
    &&& !at.pre@.contains(v as usize)
}

/// The chain has a node that takes the value out of slot `s` (a `Consume`,
/// or a call or a `handle` that moves it), with the state of the slot at
/// the first node: the use of a linear value at the node.
pub open spec fn spec_lin_use_at(blk: crate::eff_embed::VBlock, first: int, len: int, s: nat) -> bool {
    exists|j: int|
        0 <= j < len && #[trigger] spec_removes(blk.nodes[first + j].instr, s) && s < blk.nodes[first + j].ann.lin.len()
            && blk.nodes[first + j].ann.lin[s as int] == blk.nodes[first].ann.lin[s as int]
}

/// The rule of a use of a linear value `v` at node `n` of the body (W0302
/// of a linear value, W0502 of a linear `once` closure). If `n` uses `v`,
/// and the slot of `v` is live at the first node of the chain or `v` is
/// moved at `n`:
///
/// - the slot is live at the first node only when `v` is not moved at
///   `n`;
/// - the chain has a node that takes the value out of the slot with the
///   state of the first node ([`spec_lin_use_at`]). A use that keeps the
///   value is a `Consume` and an `Acquire`, as for a token.
///
/// The model needs a live slot at that node. So a use of a moved value
/// makes the mirror fail the rules of the model.
pub open spec fn spec_lin_use_ok(f: &FlowFacts, p: crate::eff_embed::VProg, r: EffRefinement, n: int, v: int) -> bool {
    let at = r.node_of@[n].unwrap();
    let blk = spec_blk(p, r, n);
    let a0 = blk.nodes[at.first as int].ann;
    let s = spec_slot(r, at.frame as int, v).unwrap();
    spec_lin_slot(f, r, at, v) && crate::flows::spec_uses(f, v, n) && ((s < a0.lin.len() && a0.lin[s as int] is Some)
        || crate::flows_moves::spec_moved(f, v, n)) ==> {
        &&& s < a0.lin.len()
        &&& a0.lin[s as int] is Some ==> !crate::flows_moves::spec_moved(f, v, n)
        &&& spec_lin_use_at(blk, at.first as int, at.len as int, s as nat)
    }
}

/// The rules at node `n` of the body.
pub open spec fn spec_eff_node_ok(f: &FlowFacts, p: crate::eff_embed::VProg, r: EffRefinement, n: int) -> bool {
    let at = r.node_of@[n].unwrap();
    &&& at.frame < r.frames@.len()
    &&& r.frames@[at.frame as int].block < p.blocks.len()
    &&& spec_chain_ok(spec_blk(p, r, n), at.first as int, at.len as int)
    &&& forall|v: int| #[trigger] spec_live_ok(f, p, r, n, v)
    &&& forall|v: int| #[trigger] spec_cont_ok(f, p, r, n, v)
    &&& forall|v: int| #[trigger] spec_task_ok(f, p, r, n, v)
    &&& forall|v: int| #[trigger] spec_tok_ok(f, p, r, n, v)
    &&& forall|v: int| #[trigger] spec_lin_use_ok(f, p, r, n, v)
    &&& forall|v: int| #[trigger] spec_lin_copy_ok(f, p, r, n, v)
}

/// The mirror `p` holds the linear values and the continuation state of
/// the facts `f` on the nodes of the body, under the map `r`.
pub open spec fn spec_eff_refines(f: &FlowFacts, p: crate::eff_embed::VProg, r: EffRefinement) -> bool {
    &&& r.node_of@.len() == f.nodes
    &&& forall|n: int| #[trigger] spec_eff_mapped(r, n) ==> spec_eff_node_ok(f, p, r, n)
}

// ---------------------------------------------------------------------------
// The flows of the facts
// ---------------------------------------------------------------------------

/// With no gen node of `moved(v, _)` (`spec_move_gen`), `moved(v, _)` is
/// empty: the empty set is closed.
pub proof fn lemma_no_moved(f: &FlowFacts, v: int)
    requires
        forall|p: int| !#[trigger] crate::flows_moves::spec_move_gen(f, v, p),
    ensures
        forall|q: int| !crate::flows_moves::spec_moved(f, v, q),
{
    let e = Set::<int>::empty();
    assert forall|p: int, q: int|
        crate::flows_moves::spec_move_gen(f, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q) implies e.contains(
        q,
    ) by {
        assert(!crate::flows_moves::spec_move_gen(f, v, p));
    }
    assert(crate::flows_moves::spec_moved_closed(f, v, e));
}

/// The propagation with these gen and kill nodes gives `moved(V, _)`: the
/// closed sets of the two are the same.
pub proof fn lemma_moved(f: &FlowFacts, sv: Seq<Seq<usize>>, gen: Seq<bool>, kill: Seq<bool>, v: int)
    requires
        crate::flows::spec_flow_wf(f),
        sv.len() == f.nodes,
        gen.len() == f.nodes,
        kill.len() == f.nodes,
        forall|p: int, q: int| #[trigger]
            crate::dataflow::spec_edge(sv, p, q) == (0 <= p < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
        forall|p: int| 0 <= p < f.nodes ==> #[trigger] gen[p] == crate::flows_moves::spec_move_gen(f, v, p),
        forall|p: int| 0 <= p < f.nodes ==> #[trigger] kill[p] == crate::flows::spec_rebound_at(f, v, p),
    ensures
        forall|q: int| #[trigger] crate::dataflow::spec_in_lfp(sv, gen, kill, q) == crate::flows_moves::spec_moved(f, v, q),
{
    assert forall|s: Set<int>| #[trigger]
        crate::dataflow::spec_closed(sv, gen, kill, s) == crate::flows_moves::spec_moved_closed(f, v, s) by {
        if crate::dataflow::spec_closed(sv, gen, kill, s) {
            assert forall|p: int, q: int|
                crate::flows_moves::spec_move_gen(f, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)
                    implies s.contains(q) by {
                let i = choose|i: int|
                    0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                        && f.cfg_edge@[i].1 as int == q;
                assert(crate::dataflow::spec_edge(sv, p, q));
                assert(gen[p]);
            }
            assert forall|p: int, q: int|
                s.contains(p) && !crate::flows::spec_rebound_at(f, v, p) && #[trigger] crate::flows::spec_cfg_edge(
                    f,
                    p,
                    q,
                ) implies s.contains(q) by {
                let i = choose|i: int|
                    0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                        && f.cfg_edge@[i].1 as int == q;
                assert(crate::dataflow::spec_edge(sv, p, q));
                assert(!kill[p]);
            }
        }
        if crate::flows_moves::spec_moved_closed(f, v, s) {
            assert forall|p: int, q: int|
                0 <= p < gen.len() && gen[p] && #[trigger] crate::dataflow::spec_edge(sv, p, q) implies s.contains(
                q,
            ) by {
                assert(crate::flows::spec_cfg_edge(f, p, q));
            }
            assert forall|p: int, q: int|
                0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(sv, p, q)
                    implies s.contains(q) by {
                assert(crate::flows::spec_cfg_edge(f, p, q));
            }
        }
    }
    assert forall|q: int| #[trigger] crate::dataflow::spec_in_lfp(sv, gen, kill, q) == crate::flows_moves::spec_moved(f, v, q) by {
        if crate::dataflow::spec_in_lfp(sv, gen, kill, q) {
            assert forall|s: Set<int>| #[trigger] crate::flows_moves::spec_moved_closed(f, v, s) implies s.contains(q) by {
                assert(crate::dataflow::spec_closed(sv, gen, kill, s));
            }
        }
        if crate::flows_moves::spec_moved(f, v, q) {
            assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(sv, gen, kill, s) implies s.contains(
                q,
            ) by {
                assert(crate::flows_moves::spec_moved_closed(f, v, s));
            }
        }
    }
}

/// `t` is the table of a relation `rel(v, _)` over `n` nodes: `rel` at
/// each node, or empty when `rel(v, _)` is empty.
pub open spec fn spec_table(t: Seq<bool>, n: int, rel: spec_fn(int) -> bool) -> bool {
    ||| t.len() == n && forall|q: int| 0 <= q < n ==> #[trigger] t[q] == rel(q)
    ||| t.len() == 0 && forall|q: int| !#[trigger] rel(q)
}

/// A table gives its relation at each node.
pub proof fn lemma_table(t: Seq<bool>, n: int, rel: spec_fn(int) -> bool, q: int)
    requires
        spec_table(t, n, rel),
        0 <= q < n,
    ensures
        (t.len() > 0 && t[q]) == rel(q),
{
    if t.len() == 0 {
        assert(!rel(q));
    } else {
        assert(t[q] == rel(q));
    }
}

/// The tables of `live_linear` and of `moved` for each variable. `moved` is
/// only for the continuations of `r`.
pub open spec fn spec_tables_ok(f: &FlowFacts, r: EffRefinement, lt: Seq<Vec<bool>>, mt: Seq<Vec<bool>>) -> bool {
    &&& lt.len() == f.vars
    &&& mt.len() == f.vars
    &&& forall|v: int| 0 <= v < f.vars ==> spec_table(#[trigger] lt[v]@, f.nodes as int, |q: int| crate::flows_linear::spec_live_linear(f, v, q))
    &&& forall|v: int|
        0 <= v < f.vars && spec_cont(r, v) ==> spec_table(#[trigger] mt[v]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, v, q))
}

/// The tables of `live_linear` and of `moved` (for the continuations).
fn tables(f: &FlowFacts, r: &EffRefinement) -> (res: (Vec<Vec<bool>>, Vec<Vec<bool>>))
    requires
        crate::flows::spec_flow_wf(f),
    ensures
        spec_tables_ok(f, *r, res.0@, res.1@),
{
    let n = f.nodes;
    let nv = f.vars;
    let (succ, _pred) = adjacency(f);
    let sl = succ.as_slice();
    let ghost sv = crate::dataflow::spec_view(sl);
    proof {
        assert(sv =~= Seq::new(succ@.len(), |i: int| succ@[i]@));
    }
    let rb = rows_of(f, &f.rebound_at);
    let ow = rows_of(f, &f.overwrites);
    let em = rows_of(f, &f.empty_at);
    let mv = rows_of(f, &f.moved_at);
    let rs = rows_of(f, &f.rest_linear);
    let uw = rows_of(f, &f.unwound_at);
    // The gen nodes of `moved`: `moved_at` with no `renews_at`.
    let gm = minus(&f.moved_at, &f.renews_at);
    let mg = rows_of(f, &gm);
    let mut lt: Vec<Vec<bool>> = Vec::new();
    let mut mt: Vec<Vec<bool>> = Vec::new();
    let mut v: usize = 0;
    while v < nv
        invariant
            v <= nv,
            n == f.nodes,
            nv == f.vars,
            crate::flows::spec_flow_wf(f),
            succ@.len() == n,
            sl@ == succ@,
            sv == crate::dataflow::spec_view(sl),
            forall|p: int, q: int| #[trigger]
                crate::dataflow::spec_edge(sv, p, q) == (0 <= p < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
            forall|p: int, j: int|
                0 <= p < sv.len() && 0 <= j < sv[p].len() ==> (#[trigger] sv[p][j]) < sv.len(),
            crate::flows_linear::spec_rows_of(f, rb@, f.rebound_at@),
            crate::flows_linear::spec_rows_of(f, ow@, f.overwrites@),
            crate::flows_linear::spec_rows_of(f, em@, f.empty_at@),
            crate::flows_linear::spec_rows_of(f, mv@, f.moved_at@),
            crate::flows_linear::spec_rows_of(f, rs@, f.rest_linear@),
            crate::flows_linear::spec_rows_of(f, uw@, f.unwound_at@),
            crate::flows_linear::spec_rows_of(f, mg@, gm@),
            forall|w: int, p: int| #[trigger] crate::flows::spec_has(gm@, w, p) == crate::flows_moves::spec_move_gen(f, w, p),
            lt@.len() == v,
            mt@.len() == v,
            forall|w: int| 0 <= w < v ==> spec_table(#[trigger] lt@[w]@, f.nodes as int, |q: int| crate::flows_linear::spec_live_linear(f, w, q)),
            forall|w: int|
                0 <= w < v && spec_cont(*r, w) ==> spec_table(#[trigger] mt@[w]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, w, q)),
        decreases nv - v,
    {
        let ghost vi = v as int;
        // `live_linear(v, _)`.
        if f.linear[v] && (!rb[v].is_empty() || !ow[v].is_empty()) {
            let mut gen = falses(n);
            mark(&mut gen, rb[v].as_slice(), true);
            mark(&mut gen, em[v].as_slice(), false);
            mark(&mut gen, ow[v].as_slice(), true);
            let mut kill = falses(n);
            mark(&mut kill, mv[v].as_slice(), true);
            mark(&mut kill, rs[v].as_slice(), false);
            mark(&mut kill, uw[v].as_slice(), true);
            proof {
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] gen@[p] == (crate::flows_linear::spec_linear(f, vi) && ((crate::flows::spec_rebound_at(f, vi, p) && !crate::flows::spec_has(f.empty_at@, vi, p)) || crate::flows::spec_has(
                    f.overwrites@,
                    vi,
                    p,
                ))) by {
                    assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                    assert(crate::flows::spec_row_has(em@[vi]@, p) == crate::flows::spec_has(f.empty_at@, vi, p));
                    assert(crate::flows::spec_row_has(ow@[vi]@, p) == crate::flows::spec_has(f.overwrites@, vi, p));
                }
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] kill@[p] == (
                crate::flows_linear::spec_ends_linear(f, vi, p) || crate::flows::spec_has(f.unwound_at@, vi, p)) by {
                    assert(crate::flows::spec_row_has(mv@[vi]@, p) == crate::flows::spec_moved_at(f, vi, p));
                    assert(crate::flows::spec_row_has(rs@[vi]@, p) == crate::flows::spec_has(f.rest_linear@, vi, p));
                    assert(crate::flows::spec_row_has(uw@[vi]@, p) == crate::flows::spec_has(f.unwound_at@, vi, p));
                }
                crate::flows_linear::lemma_live_linear(f, sv, gen@, kill@, vi);
            }
            let live = propagate(sl, &gen, &kill);
            lt.push(live);
        } else {
            proof {
                if crate::flows_linear::spec_linear(f, vi) {
                    assert(f.linear@[vi]);
                    assert(rb@[vi]@.len() == 0 && ow@[vi]@.len() == 0);
                    assert forall|p: int|
                        !#[trigger] crate::flows::spec_rebound_at(f, vi, p) && !crate::flows::spec_has(f.overwrites@, vi, p) by {
                        if 0 <= vi < f.vars {
                            assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                            assert(crate::flows::spec_row_has(ow@[vi]@, p) == crate::flows::spec_has(f.overwrites@, vi, p));
                        }
                    }
                    crate::flows_linear::lemma_no_live(f, vi);
                } else {
                    crate::flows_linear::lemma_no_live(f, vi);
                }
            }
            lt.push(Vec::new());
        }
        // `moved(v, _)` for a continuation.
        let cont = v < r.cont.len() && r.cont[v];
        if cont && !mg[v].is_empty() {
            let gen = crate::flows::mask_of(n, mg[v].as_slice());
            let kill = crate::flows::mask_of(n, rb[v].as_slice());
            proof {
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] gen@[p] == crate::flows_moves::spec_move_gen(f, vi, p) by {
                    assert(crate::flows::spec_row_has(mg@[vi]@, p) == crate::flows::spec_has(gm@, vi, p));
                }
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] kill@[p] == crate::flows::spec_rebound_at(f, vi, p) by {
                    assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                }
                lemma_moved(f, sv, gen@, kill@, vi);
            }
            let moved = propagate(sl, &gen, &kill);
            mt.push(moved);
        } else {
            proof {
                if mg@[vi]@.len() == 0 {
                    assert forall|p: int| !#[trigger] crate::flows_moves::spec_move_gen(f, vi, p) by {
                        if crate::flows_moves::spec_move_gen(f, vi, p) {
                            assert(crate::flows::spec_has(gm@, vi, p));
                            assert(crate::flows::spec_row_has(mg@[vi]@, p));
                        }
                    }
                    lemma_no_moved(f, vi);
                }
            }
            mt.push(Vec::new());
        }
        proof {
            assert(spec_table(lt@[vi]@, f.nodes as int, |q: int| crate::flows_linear::spec_live_linear(f, vi, q)));
            assert(spec_cont(*r, vi) ==> spec_table(mt@[vi]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, vi, q)));
        }
        v += 1;
    }
    (lt, mt)
}

// ---------------------------------------------------------------------------
// The exec check
// ---------------------------------------------------------------------------

/// `row` has the value `b`.
fn row_has(row: &[usize], b: usize) -> (r: bool)
    ensures
        r == crate::flows::spec_row_has(row@, b as int),
{
    let mut j: usize = 0;
    while j < row.len()
        invariant
            j <= row.len(),
            forall|j2: int| 0 <= j2 < j ==> row@[j2] != b,
        decreases row.len() - j,
    {
        if row[j] == b {
            return true;
        }
        j += 1;
    }
    false
}

/// `s` (as `nat`s) has the value `x`.
fn holds_nat(s: &[usize], x: usize) -> (r: bool)
    ensures
        r == crate::eff_embed::nats(s@).contains(x as nat),
{
    let mut j: usize = 0;
    while j < s.len()
        invariant
            j <= s.len(),
            forall|j2: int| 0 <= j2 < j ==> s@[j2] != x,
        decreases s.len() - j,
    {
        if s[j] == x {
            assert(crate::eff_embed::nats(s@)[j as int] == x as nat);
            return true;
        }
        j += 1;
    }
    proof {
        if crate::eff_embed::nats(s@).contains(x as nat) {
            let k = choose|k: int| 0 <= k < crate::eff_embed::nats(s@).len() && crate::eff_embed::nats(s@)[k] == x as nat;
            assert(s@[k] == x);
        }
    }
    false
}

/// `s` has the value `x`.
fn holds_item(s: &[usize], x: usize) -> (r: bool)
    ensures
        r == s@.contains(x),
{
    let mut j: usize = 0;
    while j < s.len()
        invariant
            j <= s.len(),
            forall|j2: int| 0 <= j2 < j ==> s@[j2] != x,
        decreases s.len() - j,
    {
        if s[j] == x {
            return true;
        }
        j += 1;
    }
    false
}

/// [`spec_removes`].
#[allow(clippy::match_same_arms)]
fn removes(i: &EffInstr, s: usize) -> (r: bool)
    ensures
        r == spec_removes(i@, s as nat),
{
    match i {
        EffInstr::Consume { slot } => *slot == s,
        EffInstr::Call { moves, .. } => holds_nat(moves.as_slice(), s),
        EffInstr::Handle { moves, .. } => holds_nat(moves.as_slice(), s),
        _ => false,
    }
}

/// [`spec_is_acquire`].
const fn is_acquire(i: &EffInstr, s: usize) -> (r: bool)
    ensures
        r == spec_is_acquire(i@, s as nat),
{
    match i {
        EffInstr::Acquire { slot, .. } => *slot == s,
        _ => false,
    }
}

/// One of the effects `es` has a `once` operation (`v_any_mode`).
fn any_once(p: &EffProg, es: &[usize]) -> (r: bool)
    ensures
        r == crate::eff_embed::v_any_mode(p@, crate::eff_embed::nats(es@), OpMode::Once),
{
    let mut j: usize = 0;
    while j < es.len()
        invariant
            j <= es.len(),
            forall|j2: int| 0 <= j2 < j ==> !#[trigger] crate::eff_embed::v_has_mode(p@, crate::eff_embed::nats(es@)[j2], OpMode::Once),
        decreases es.len() - j,
    {
        let e = es[j];
        if e < p.effs.len() {
            let ops = &p.effs[e];
            assert(ops@ == p@.effs[e as int]);
            let mut o: usize = 0;
            while o < ops.len()
                invariant
                    o <= ops.len(),
                    j < es.len(),
                    e == es@[j as int],
                    e < p.effs.len(),
                    ops@ == p@.effs[e as int],
                    forall|o2: int| 0 <= o2 < o ==> ops@[o2] != OpMode::Once,
                decreases ops.len() - o,
            {
                if matches!(ops[o], OpMode::Once) {
                    assert(p@.effs[e as int][o as int] == OpMode::Once);
                    assert(crate::eff_embed::nats(es@)[j as int] == e as nat);
                    assert(crate::eff_embed::v_has_mode(p@, crate::eff_embed::nats(es@)[j as int], OpMode::Once));
                    return true;
                }
                o += 1;
            }
        }
        assert(!crate::eff_embed::v_has_mode(p@, crate::eff_embed::nats(es@)[j as int], OpMode::Once));
        j += 1;
    }
    false
}

/// [`spec_abort_point`].
fn abort_point(p: &EffProg, sig: &crate::eff_embed::EffSig, a: &crate::eff_embed::EffAnn, i: &EffInstr, s: usize) -> (r: bool)
    ensures
        r == spec_abort_point(p@, sig@, a@, i@, s as nat),
{
    match i {
        EffInstr::Call { block, caps: passed, moves } => {
            if *block >= p.blocks.len() {
                return false;
            }
            let caps = &p.blocks[*block].sig.caps;
            assert(crate::eff_embed::nats(caps@) == p@.blocks[*block as int].sig.caps);
            let kept = s < sig.kept.len() && sig.kept[s];
            any_once(p, caps.as_slice()) && !holds_nat(moves.as_slice(), s) && !(crate::eff_embed::stops_only(sig, passed.as_slice()) && kept)
        },
        EffInstr::Resume => match crate::eff_embed::rups_effects(sig, a.env.as_slice()) {
            Some(ups) => any_once(p, ups.as_slice()),
            None => false,
        },
        _ => false,
    }
}

/// [`spec_aborts_first`].
fn aborts_first(p: &EffProg, c: usize) -> (r: bool)
    ensures
        r == spec_aborts_first(p@, c as nat),
{
    if c >= p.blocks.len() {
        return false;
    }
    let b = &p.blocks[c];
    assert(b@ == p@.blocks[c as int]);
    if b.nodes.is_empty() {
        return false;
    }
    assert(b.nodes@[0]@ == p@.blocks[c as int].nodes[0]);
    match &b.nodes[0].instr {
        EffInstr::Perform { cap, op } => {
            let caps = &b.sig.caps;
            if *cap >= caps.len() {
                return false;
            }
            let e = caps[*cap];
            if e >= p.effs.len() {
                return false;
            }
            assert(p.effs@[e as int]@ == p@.effs[e as int]);
            if *op >= p.effs[e].len() {
                return false;
            }
            matches!(p.effs[e][*op], OpMode::Once) && !crate::eff_embed::is_stop(&b.sig, *cap)
        },
        _ => false,
    }
}

/// [`spec_cancel_call`].
fn cancel_call(p: &EffProg, i: &EffInstr, s: usize) -> (r: bool)
    ensures
        r == spec_cancel_call(p@, i@, s as nat),
{
    match i {
        EffInstr::Call { block, moves, .. } => holds_nat(moves.as_slice(), s) && aborts_first(p, *block),
        _ => false,
    }
}

/// What a scan of a chain looks for at a node, for slot `s`.
#[derive(Clone, Copy, Debug)]
pub enum Find {
    /// An `Acquire` of the slot.
    Acquire,
    /// An abort point that keeps the slot.
    Abort,
    /// A call that takes the slot into a callee that aborts.
    Cancel,
}

/// The node with instruction `i` and state `a` is what `what` looks for.
pub open spec fn spec_found(p: crate::eff_embed::VProg, sig: crate::eff_embed::VSig, a: crate::eff_embed::VAnn, i: crate::eff_embed::VInstr, s: nat, what: Find) -> bool {
    match what {
        Find::Acquire => spec_is_acquire(i, s),
        Find::Abort => spec_abort_point(p, sig, a, i, s),
        Find::Cancel => spec_cancel_call(p, i, s),
    }
}

/// Scans the chain of `len` nodes from `first` of block `b`: a node that
/// `what` looks for, before a node takes the value out of slot `s`.
fn scan(p: &EffProg, b: usize, first: usize, len: usize, s: usize, what: Find) -> (r: bool)
    requires
        b < p.blocks@.len(),
        first + len <= p.blocks@[b as int].nodes@.len(),
    ensures
        r ==> exists|j: int|
            0 <= j < len && #[trigger] spec_found(
                p@,
                p@.blocks[b as int].sig,
                p@.blocks[b as int].nodes[first + j].ann,
                p@.blocks[b as int].nodes[first + j].instr,
                s as nat,
                what,
            ) && spec_kept(p@.blocks[b as int], first as int, j, s as nat),
        !r ==> !exists|j: int|
            0 <= j < len && #[trigger] spec_found(
                p@,
                p@.blocks[b as int].sig,
                p@.blocks[b as int].nodes[first + j].ann,
                p@.blocks[b as int].nodes[first + j].instr,
                s as nat,
                what,
            ) && spec_kept(p@.blocks[b as int], first as int, j, s as nat),
{
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    let mut j: usize = 0;
    while j < len
        invariant
            j <= len,
            b < p.blocks@.len(),
            first + len <= p.blocks@[b as int].nodes@.len(),
            first + len <= blk.nodes.len(),
            blk == p.blocks@[b as int],
            vb == p@.blocks[b as int],
            blk@ == vb,
            spec_kept(vb, first as int, j as int, s as nat),
            forall|j2: int|
                0 <= j2 < j ==> !#[trigger] spec_found(
                    p@,
                    vb.sig,
                    vb.nodes[first + j2].ann,
                    vb.nodes[first + j2].instr,
                    s as nat,
                    what,
                ),
        decreases len - j,
    {
        let nd = &blk.nodes[first + j];
        assert(nd@ == vb.nodes[first + j]);
        let hit = match what {
            Find::Acquire => is_acquire(&nd.instr, s),
            Find::Abort => abort_point(p, &blk.sig, &nd.ann, &nd.instr, s),
            Find::Cancel => cancel_call(p, &nd.instr, s),
        };
        if hit {
            assert(spec_found(p@, vb.sig, vb.nodes[first + j].ann, vb.nodes[first + j].instr, s as nat, what));
            return true;
        }
        assert(!spec_found(p@, vb.sig, vb.nodes[first + j].ann, vb.nodes[first + j].instr, s as nat, what));
        if removes(&nd.instr, s) {
            proof {
                assert forall|j2: int|
                    0 <= j2 < len && #[trigger] spec_found(
                        p@,
                        vb.sig,
                        vb.nodes[first + j2].ann,
                        vb.nodes[first + j2].instr,
                        s as nat,
                        what,
                    ) implies !spec_kept(vb, first as int, j2, s as nat) by {
                    assert(spec_removes(vb.nodes[first + j].instr, s as nat));
                }
            }
            return false;
        }
        proof {
            assert forall|i: int| 0 <= i < j + 1 implies !#[trigger] spec_removes(
                vb.nodes[first + i].instr,
                s as nat,
            ) by {
                if i < j {
                    assert(spec_kept(vb, first as int, j as int, s as nat));
                }
            }
        }
        j += 1;
    }
    false
}

/// [`spec_has_k_use`].
fn has_k_use(p: &EffProg, b: usize, first: usize, len: usize) -> (r: bool)
    requires
        b < p.blocks@.len(),
        first + len <= p.blocks@[b as int].nodes@.len(),
    ensures
        r ==> spec_has_k_use(p@.blocks[b as int], first as int, len as int),
{
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    let mut j: usize = 0;
    while j < len
        invariant
            j <= len,
            b < p.blocks@.len(),
            first + len <= p.blocks@[b as int].nodes@.len(),
            first + len <= blk.nodes.len(),
            blk == p.blocks@[b as int],
            blk@ == vb,
            vb == p@.blocks[b as int],
        decreases len - j,
    {
        if matches!(&blk.nodes[first + j].instr, EffInstr::Resume | EffInstr::Capture) {
            assert(blk.nodes@[first + j]@ == vb.nodes[first + j]);
            assert(spec_k_use((vb.nodes[first + j]).instr));
            return true;
        }
        j += 1;
    }
    false
}

/// [`spec_chain_ok`].
fn chain_ok(p: &EffProg, b: usize, first: usize, len: usize) -> (r: bool)
    requires
        b < p.blocks@.len(),
    ensures
        r ==> spec_chain_ok(p@.blocks[b as int], first as int, len as int),
{
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    if len == 0 || first > blk.nodes.len() || len > blk.nodes.len() - first {
        return false;
    }
    let mut j: usize = 0;
    while j + 1 < len
        invariant
            j < len,
            b < p.blocks@.len(),
            first + len <= blk.nodes@.len(),
            first + len <= blk.nodes.len(),
            blk == p.blocks@[b as int],
            blk@ == vb,
            forall|j2: int|
                0 <= j2 < j ==> !((#[trigger] vb.nodes[first + j2]).instr is Return) && vb.nodes[first + j2].succ.len()
                    > 0 && vb.nodes[first + j2].succ[0] == first + j2 + 1,
        decreases len - j,
    {
        let nd = &blk.nodes[first + j];
        assert(nd@ == vb.nodes[first + j]);
        if matches!(&nd.instr, EffInstr::Return) {
            return false;
        }
        if nd.succ.is_empty() || nd.succ[0] != first + j + 1 {
            return false;
        }
        assert(crate::eff_embed::nats(nd.succ@)[0] == nd.succ@[0] as nat);
        j += 1;
    }
    true
}

/// The facts of a node, by variable: the rows of the relations.
struct Rows {
    rb: Vec<Vec<usize>>,
    ow: Vec<Vec<usize>>,
    mv: Vec<Vec<usize>>,
    rs: Vec<Vec<usize>>,
    se: Vec<Vec<usize>>,
    sp: Vec<Vec<usize>>,
    us: Vec<Vec<usize>>,
    uw: Vec<Vec<usize>>,
    rn: Vec<Vec<usize>>,
}

/// The rows are the relations of `f`.
spec fn spec_rows_ok(f: &FlowFacts, w: Rows) -> bool {
    &&& crate::flows_linear::spec_rows_of(f, w.rb@, f.rebound_at@)
    &&& crate::flows_linear::spec_rows_of(f, w.ow@, f.overwrites@)
    &&& crate::flows_linear::spec_rows_of(f, w.mv@, f.moved_at@)
    &&& crate::flows_linear::spec_rows_of(f, w.rs@, f.rest_linear@)
    &&& crate::flows_linear::spec_rows_of(f, w.se@, f.scope_end@)
    &&& crate::flows_linear::spec_rows_of(f, w.sp@, f.spared_at@)
    &&& crate::flows_linear::spec_rows_of(f, w.us@, f.uses@)
    &&& crate::flows_linear::spec_rows_of(f, w.uw@, f.unwound_at@)
    &&& crate::flows_linear::spec_rows_of(f, w.rn@, f.renews_at@)
}

/// The nodes that start a task that captures a linear variable with no
/// `on abort` (`spec_starts_linear_task`).
fn starts(f: &FlowFacts) -> (out: Vec<bool>)
    requires
        crate::flows::spec_flow_wf(f),
    ensures
        out@.len() == f.nodes,
        forall|p: int| 0 <= p < f.nodes && !#[trigger] out@[p] ==> !crate::flows_linear::spec_starts_linear_task(f, p),
{
    let mut out = falses(f.nodes);
    let mut i: usize = 0;
    while i < f.spawned_at.len()
        invariant
            i <= f.spawned_at@.len(),
            crate::flows::spec_flow_wf(f),
            out@.len() == f.nodes,
            forall|i2: int|
                0 <= i2 < i && crate::flows_linear::spec_linear_task(f, (#[trigger] f.spawned_at@[i2]).0 as int)
                    ==> out@[f.spawned_at@[i2].1 as int],
        decreases f.spawned_at@.len() - i,
    {
        let (t, p) = f.spawned_at[i];
        assert(f.spawned_at@[i as int].1 < f.nodes);
        // Does task `t` capture a linear variable with no `on abort`?
        let mut hit = false;
        let mut k: usize = 0;
        while k < f.captures.len()
            invariant
                k <= f.captures@.len(),
                crate::flows::spec_flow_wf(f),
                hit ==> crate::flows_linear::spec_linear_task(f, t as int),
                !hit ==> forall|k2: int|
                    0 <= k2 < k && (#[trigger] f.captures@[k2]).0 == t ==> !(crate::flows_linear::spec_linear(f, f.captures@[k2].1 as int)
                        && !crate::flows_linear::spec_has_on_abort(f, f.captures@[k2].1 as int)),
            decreases f.captures@.len() - k,
        {
            let (u, x) = f.captures[k];
            assert(f.captures@[k as int].1 < f.vars);
            if u == t && f.linear[x] && !f.has_on_abort[x] {
                assert(crate::flows::spec_has(f.captures@, t as int, x as int));
                hit = true;
            }
            k += 1;
        }
        proof {
            if !hit {
                assert forall|x: int| !(#[trigger] crate::flows::spec_has(f.captures@, t as int, x) && crate::flows_linear::spec_linear(f, x)
                    && !crate::flows_linear::spec_has_on_abort(f, x)) by {
                    if crate::flows::spec_has(f.captures@, t as int, x) {
                        let k2 = choose|k2: int|
                            0 <= k2 < f.captures@.len() && (#[trigger] f.captures@[k2]).0 as int == t as int
                                && f.captures@[k2].1 as int == x;
                        assert(f.captures@[k2].0 == t);
                    }
                }
            }
        }
        if hit {
            out.set(p, true);
        }
        i += 1;
    }
    proof {
        assert forall|p: int| 0 <= p < f.nodes && !#[trigger] out@[p] implies !crate::flows_linear::spec_starts_linear_task(
            f,
            p,
        ) by {
            if crate::flows_linear::spec_starts_linear_task(f, p) {
                let t = choose|t: int| #[trigger] crate::flows::spec_has(f.spawned_at@, t, p) && crate::flows_linear::spec_linear_task(f, t);
                let i2 = choose|i2: int|
                    0 <= i2 < f.spawned_at@.len() && (#[trigger] f.spawned_at@[i2]).0 as int == t
                        && f.spawned_at@[i2].1 as int == p;
                assert(out@[f.spawned_at@[i2].1 as int]);
            }
        }
    }
    out
}

/// The rules of the live values at node `n` ([`spec_live_ok`]) for each
/// variable.
#[allow(clippy::too_many_arguments)]
fn live_ok(
    f: &FlowFacts,
    p: &EffProg,
    r: &EffRefinement,
    w: &Rows,
    lt: &[Vec<bool>],
    n: usize,
    fr: usize,
    b: usize,
    first: usize,
    len: usize,
) -> (res: bool)
    requires
        crate::flows::spec_flow_wf(f),
        spec_rows_ok(f, *w),
        lt@.len() == f.vars,
        forall|v: int| 0 <= v < f.vars ==> spec_table(#[trigger] lt@[v]@, f.nodes as int, |q: int| crate::flows_linear::spec_live_linear(f, v, q)),
        n < f.nodes,
        r.node_of@.len() == f.nodes,
        r.node_of@[n as int] is Some,
        r.node_of@[n as int].unwrap().frame == fr,
        r.node_of@[n as int].unwrap().first == first,
        r.node_of@[n as int].unwrap().len == len,
        fr < r.frames@.len(),
        r.frames@[fr as int].block == b,
        b < p.blocks@.len(),
        spec_chain_ok(p@.blocks[b as int], first as int, len as int),
    ensures
        res ==> forall|v: int| #[trigger] spec_live_ok(f, p@, *r, n as int, v),
        !res ==> !forall|v: int| #[trigger] spec_live_ok(f, p@, *r, n as int, v),
{
    let Some(at) = &r.node_of[n] else {
        return false;
    };
    let slots = &r.frames[fr].slot_of;
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    assert(spec_blk(p@, *r, n as int) == vb);
    let a0 = &blk.nodes[first].ann;
    assert(a0@ == vb.nodes[first as int].ann);
    let mut v: usize = 0;
    while v < f.vars
        invariant
            v <= f.vars,
            crate::flows::spec_flow_wf(f),
            spec_rows_ok(f, *w),
            lt@.len() == f.vars,
            forall|v2: int| 0 <= v2 < f.vars ==> spec_table(#[trigger] lt@[v2]@, f.nodes as int, |q: int| crate::flows_linear::spec_live_linear(f, v2, q)),
            n < f.nodes,
            r.node_of@.len() == f.nodes,
            r.node_of@[n as int] == Some(*at),
            at.frame == fr,
            at.first == first,
            at.len == len,
            fr < r.frames@.len(),
            slots == r.frames@[fr as int].slot_of,
            r.frames@[fr as int].block == b,
            b < p.blocks@.len(),
            blk == p.blocks@[b as int],
            blk@ == vb,
            spec_blk(p@, *r, n as int) == vb,
            spec_chain_ok(vb, first as int, len as int),
            a0@ == vb.nodes[first as int].ann,
            forall|v2: int| 0 <= v2 < v ==> #[trigger] spec_live_ok(f, p@, *r, n as int, v2),
        decreases f.vars - v,
    {
        let ghost vi = v as int;
        let t = &lt[v];
        proof {
            assert(spec_table(lt@[vi]@, f.nodes as int, |q: int| crate::flows_linear::spec_live_linear(f, vi, q)));
            lemma_table(lt@[vi]@, f.nodes as int, |q: int| crate::flows_linear::spec_live_linear(f, vi, q), n as int);
        }
        if t.is_empty() || !t[n] {
            v += 1;
            continue;
        }
        assert(w.se@[vi]@ == w.se@[vi]@);
        let se = row_has(w.se[v].as_slice(), n);
        let rb = row_has(w.rb[v].as_slice(), n);
        // An overwrite at a node of `renews_at` consumes the old value
        // first (ADR 0026).
        let ow = row_has(w.ow[v].as_slice(), n) && !row_has(w.rn[v].as_slice(), n);
        let ends = row_has(w.mv[v].as_slice(), n) && !row_has(w.rs[v].as_slice(), n);
        let sp = row_has(w.sp[v].as_slice(), n);
        // A value that the node ends with no move (`unwound_at`).
        let uw = row_has(w.uw[v].as_slice(), n);
        let ma = f.may_abort[n];
        let oa = f.has_on_abort[v];
        proof {
            assert(se == crate::flows::spec_has(f.scope_end@, vi, n as int));
            assert(rb == crate::flows::spec_rebound_at(f, vi, n as int));
            assert(ow == crate::flows_linear::spec_overwrite_at(f, vi, n as int));
            assert(ends == crate::flows_linear::spec_ends_linear(f, vi, n as int));
            assert(sp == crate::flows::spec_spared_at(f, vi, n as int));
            assert(uw == crate::flows::spec_has(f.unwound_at@, vi, n as int));
            assert(ma == crate::flows::spec_flag(f.may_abort@, n as int));
            assert(oa == crate::flows_linear::spec_has_on_abort(f, vi));
        }
        let direct = !se && !rb && !ow && (!ma || ends || uw || oa || sp);
        assert(direct == spec_direct(f, vi, n as int));
        let slot = if v < slots.len() {
            slots[v]
        } else {
            None
        };
        assert(slot == spec_slot(*r, fr as int, vi));
        match slot {
            Some(s) => {
                if holds_item(at.pre.as_slice(), v) {
                    if !direct {
                        proof {
                            assert(!spec_live_ok(f, p@, *r, n as int, vi));
                        }
                        return false;
                    }
                } else {
                    if s >= a0.lin.len() || se {
                        proof {
                            assert(!spec_live_ok(f, p@, *r, n as int, vi));
                        }
                        return false;
                    }
                    if let Some(x) = a0.lin[s] {
                        if x != oa {
                            proof {
                                assert(!spec_live_ok(f, p@, *r, n as int, vi));
                            }
                            return false;
                        }
                    } else {
                        proof {
                            assert(!spec_live_ok(f, p@, *r, n as int, vi));
                        }
                        return false;
                    }
                    if (rb || ow) && !scan(p, b, first, len, s, Find::Acquire) {
                        proof {
                            assert forall|j: int|
                                0 <= j < len && #[trigger] spec_is_acquire(vb.nodes[first + j].instr, s as nat) implies !spec_kept(
                                vb,
                                first as int,
                                j,
                                s as nat,
                            ) by {
                                assert(spec_found(p@, vb.sig, vb.nodes[first + j].ann, vb.nodes[first + j].instr, s as nat, Find::Acquire));
                            }
                            assert(!spec_acquire_kept(vb, first as int, len as int, s as nat));
                            assert(!spec_live_ok(f, p@, *r, n as int, vi));
                        }
                        return false;
                    }
                    if ma && !ends && !uw && !sp && !scan(p, b, first, len, s, Find::Abort) {
                        proof {
                            assert forall|j: int|
                                0 <= j < len && #[trigger] spec_abort_point(
                                    p@,
                                    vb.sig,
                                    vb.nodes[first + j].ann,
                                    vb.nodes[first + j].instr,
                                    s as nat,
                                ) implies !spec_kept(vb, first as int, j, s as nat) by {
                                assert(spec_found(p@, vb.sig, vb.nodes[first + j].ann, vb.nodes[first + j].instr, s as nat, Find::Abort));
                            }
                            assert(!spec_aborts_at(p@, vb, first as int, len as int, s as nat));
                            assert(!spec_live_ok(f, p@, *r, n as int, vi));
                        }
                        return false;
                    }
                }
            },
            None => {
                if !direct {
                    proof {
                        assert(!spec_live_ok(f, p@, *r, n as int, vi));
                    }
                    return false;
                }
            },
        }
        proof {
            assert(spec_live_ok(f, p@, *r, n as int, vi));
        }
        v += 1;
    }
    proof {
        assert forall|v2: int| #[trigger] spec_live_ok(f, p@, *r, n as int, v2) by {
            if !(0 <= v2 < f.vars) {
                // A variable out of range is not linear.
                assert(!crate::flows_linear::spec_linear(f, v2));
                crate::flows_linear::lemma_no_live(f, v2);
            }
        }
    }
    true
}

/// The rules of the continuations at node `n` ([`spec_cont_ok`]) for each
/// variable.
#[allow(clippy::too_many_arguments)]
fn cont_ok(
    f: &FlowFacts,
    p: &EffProg,
    r: &EffRefinement,
    w: &Rows,
    mt: &[Vec<bool>],
    n: usize,
    fr: usize,
    b: usize,
    first: usize,
    len: usize,
) -> (res: bool)
    requires
        crate::flows::spec_flow_wf(f),
        spec_rows_ok(f, *w),
        mt@.len() == f.vars,
        forall|v: int|
            0 <= v < f.vars && spec_cont(*r, v) ==> spec_table(#[trigger] mt@[v]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, v, q)),
        n < f.nodes,
        r.node_of@.len() == f.nodes,
        r.node_of@[n as int] is Some,
        r.node_of@[n as int].unwrap().frame == fr,
        r.node_of@[n as int].unwrap().first == first,
        r.node_of@[n as int].unwrap().len == len,
        fr < r.frames@.len(),
        r.frames@[fr as int].block == b,
        b < p.blocks@.len(),
        spec_chain_ok(p@.blocks[b as int], first as int, len as int),
    ensures
        res ==> forall|v: int| #[trigger] spec_cont_ok(f, p@, *r, n as int, v),
{
    // `fr` is a part of the precondition only.
    let _ = fr;
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    assert(spec_blk(p@, *r, n as int) == vb);
    let k0 = blk.nodes[first].ann.k;
    assert(k0 == vb.nodes[first as int].ann.k);
    let mut v: usize = 0;
    while v < f.vars
        invariant
            v <= f.vars,
            crate::flows::spec_flow_wf(f),
            spec_rows_ok(f, *w),
            mt@.len() == f.vars,
            forall|v2: int|
                0 <= v2 < f.vars && spec_cont(*r, v2) ==> spec_table(#[trigger] mt@[v2]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, v2, q)),
            n < f.nodes,
            r.node_of@.len() == f.nodes,
            r.node_of@[n as int] is Some,
            r.node_of@[n as int].unwrap().frame == fr,
            r.node_of@[n as int].unwrap().first == first,
            r.node_of@[n as int].unwrap().len == len,
            fr < r.frames@.len(),
            r.frames@[fr as int].block == b,
            b < p.blocks@.len(),
            spec_chain_ok(vb, first as int, len as int),
            vb == p@.blocks[b as int],
            spec_blk(p@, *r, n as int) == vb,
            k0 == vb.nodes[first as int].ann.k,
            forall|v2: int| 0 <= v2 < v ==> #[trigger] spec_cont_ok(f, p@, *r, n as int, v2),
        decreases f.vars - v,
    {
        let ghost vi = v as int;
        if v < r.cont.len() && r.cont[v] {
            proof {
                assert(spec_table(mt@[vi]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, vi, q)));
                lemma_table(mt@[vi]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, vi, q), n as int);
            }
            let t = &mt[v];
            if !t.is_empty() && t[n] && k0 {
                return false;
            }
            if row_has(w.us[v].as_slice(), n) && !has_k_use(p, b, first, len) {
                return false;
            }
            proof {
                assert(crate::flows::spec_row_has(w.us@[vi]@, n as int) == crate::flows::spec_uses(f, vi, n as int));
                assert(spec_cont_ok(f, p@, *r, n as int, vi));
            };
        }
        v += 1;
    }
    proof {
        assert forall|v2: int| #[trigger] spec_cont_ok(f, p@, *r, n as int, v2) by {
            if !(0 <= v2 < f.vars) && spec_cont(*r, v2) {
                assert forall|q: int| !#[trigger] crate::flows::spec_moved_at(f, v2, q) by {
                    if crate::flows::spec_moved_at(f, v2, q) {
                        let i = choose|i: int|
                            0 <= i < f.moved_at@.len() && (#[trigger] f.moved_at@[i]).0 as int == v2
                                && f.moved_at@[i].1 as int == q;
                    }
                }
                lemma_no_moved(f, v2);
                if crate::flows::spec_uses(f, v2, n as int) {
                    let i = choose|i: int|
                        0 <= i < f.uses@.len() && (#[trigger] f.uses@[i]).0 as int == v2
                            && f.uses@[i].1 as int == n as int;
                }
            }
        }
    }
    true
}

/// The rules of the values that move into a task at node `n`
/// ([`spec_task_ok`]) for each variable.
// Verus removes the proof blocks, so the branches can end the same.
#[allow(clippy::too_many_arguments, clippy::branches_sharing_code)]
fn task_ok(
    f: &FlowFacts,
    p: &EffProg,
    r: &EffRefinement,
    w: &Rows,
    st: &[bool],
    n: usize,
    fr: usize,
    b: usize,
    first: usize,
    len: usize,
) -> (res: bool)
    requires
        crate::flows::spec_flow_wf(f),
        spec_rows_ok(f, *w),
        st@.len() == f.nodes,
        forall|q: int| 0 <= q < f.nodes && !#[trigger] st@[q] ==> !crate::flows_linear::spec_starts_linear_task(f, q),
        n < f.nodes,
        r.node_of@.len() == f.nodes,
        r.node_of@[n as int] is Some,
        r.node_of@[n as int].unwrap().frame == fr,
        r.node_of@[n as int].unwrap().first == first,
        r.node_of@[n as int].unwrap().len == len,
        fr < r.frames@.len(),
        r.frames@[fr as int].block == b,
        b < p.blocks@.len(),
        spec_chain_ok(p@.blocks[b as int], first as int, len as int),
    ensures
        res ==> forall|v: int| #[trigger] spec_task_ok(f, p@, *r, n as int, v),
{
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    assert(spec_blk(p@, *r, n as int) == vb);
    if !st[n] {
        assert forall|v: int| #[trigger] spec_task_ok(f, p@, *r, n as int, v) by {
            assert(!crate::flows_linear::spec_starts_linear_task(f, n as int));
        }
        return true;
    }
    let slots = &r.frames[fr].slot_of;
    let a0 = &blk.nodes[first].ann;
    assert(a0@ == vb.nodes[first as int].ann);
    let mut v: usize = 0;
    while v < f.vars
        invariant
            v <= f.vars,
            crate::flows::spec_flow_wf(f),
            spec_rows_ok(f, *w),
            n < f.nodes,
            r.node_of@.len() == f.nodes,
            r.node_of@[n as int] is Some,
            r.node_of@[n as int].unwrap().frame == fr,
            r.node_of@[n as int].unwrap().first == first,
            r.node_of@[n as int].unwrap().len == len,
            fr < r.frames@.len(),
            slots == r.frames@[fr as int].slot_of,
            r.frames@[fr as int].block == b,
            b < p.blocks@.len(),
            blk == p.blocks@[b as int],
            vb == p@.blocks[b as int],
            spec_blk(p@, *r, n as int) == vb,
            spec_chain_ok(vb, first as int, len as int),
            a0@ == vb.nodes[first as int].ann,
            forall|v2: int| 0 <= v2 < v ==> #[trigger] spec_task_ok(f, p@, *r, n as int, v2),
        decreases f.vars - v,
    {
        let ghost vi = v as int;
        if f.linear[v] && !f.has_on_abort[v] && row_has(w.mv[v].as_slice(), n) {
            let slot = if v < slots.len() {
                slots[v]
            } else {
                None
            };
            assert(slot == spec_slot(*r, fr as int, vi));
            let Some(s) = slot else {
                return false;
            };
            if s >= a0.lin.len() {
                return false;
            }
            match a0.lin[s] {
                Some(false) => {},
                _ => {
                    return false;
                },
            }
            if !scan(p, b, first, len, s, Find::Cancel) {
                return false;
            }
            proof {
                assert(spec_task_ok(f, p@, *r, n as int, vi));
            };
        } else {
            proof {
                assert(crate::flows::spec_row_has(w.mv@[vi]@, n as int) == crate::flows::spec_moved_at(f, vi, n as int));
                assert(!crate::flows_linear::spec_abort_task(f, vi, n as int));
            };
        }
        v += 1;
    }
    proof {
        assert forall|v2: int| #[trigger] spec_task_ok(f, p@, *r, n as int, v2) by {
            if !(0 <= v2 < f.vars) {
                assert(!crate::flows_linear::spec_linear(f, v2));
            }
        }
    }
    true
}

/// The tables of the tokens: for each variable `v` with a set flag in
/// `need`, `moved(v, _)` and `live_out(v, _)`.
pub open spec fn spec_tok_tables_ok(f: &FlowFacts, need: Seq<bool>, mt: Seq<Vec<bool>>, lo: Seq<Vec<bool>>) -> bool {
    &&& need.len() == f.vars
    &&& mt.len() == f.vars
    &&& lo.len() == f.vars
    &&& forall|v: int|
        0 <= v < f.vars && need[v] ==> spec_table(#[trigger] mt[v]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, v, q))
    &&& forall|v: int|
        0 <= v < f.vars && need[v] ==> spec_table(#[trigger] lo[v]@, f.nodes as int, |q: int| crate::flows_multi::spec_live_out(f, v, q))
}

/// The variables with a slot in a frame of `r` that are not
/// continuations (the tokens and the linear values), and the tables of
/// `moved` and `live_out` for them.
fn tok_tables(f: &FlowFacts, r: &EffRefinement) -> (res: (Vec<bool>, Vec<Vec<bool>>, Vec<Vec<bool>>))
    requires
        crate::flows::spec_flow_wf(f),
    ensures
        spec_tok_tables_ok(f, res.0@, res.1@, res.2@),
{
    let n = f.nodes;
    let nv = f.vars;
    let mut need = falses(nv);
    let mut fi: usize = 0;
    while fi < r.frames.len()
        invariant
            nv == f.vars,
            need@.len() == nv,
            crate::flows::spec_flow_wf(f),
        decreases r.frames.len() - fi,
    {
        let so = &r.frames[fi].slot_of;
        let mut v: usize = 0;
        while v < so.len() && v < nv
            invariant
                nv == f.vars,
                need@.len() == nv,
                crate::flows::spec_flow_wf(f),
            decreases so.len() - v,
        {
            if so[v].is_some() && !(v < r.cont.len() && r.cont[v]) {
                need.set(v, true);
            }
            v += 1;
        }
        fi += 1;
    }
    let (succ, pred) = adjacency(f);
    let sl = succ.as_slice();
    let pl = pred.as_slice();
    let ghost sv = crate::dataflow::spec_view(sl);
    let ghost pv = crate::dataflow::spec_view(pl);
    proof {
        assert(sv =~= Seq::new(succ@.len(), |i: int| succ@[i]@));
        assert(pv =~= Seq::new(pred@.len(), |i: int| pred@[i]@));
    }
    let rb = rows_of(f, &f.rebound_at);
    // The gen nodes of `moved`: `moved_at` with no `renews_at`.
    let gm = minus(&f.moved_at, &f.renews_at);
    let mv = rows_of(f, &gm);
    let us = rows_of(f, &f.uses);
    let mut mt: Vec<Vec<bool>> = Vec::new();
    let mut lo: Vec<Vec<bool>> = Vec::new();
    let mut v: usize = 0;
    while v < nv
        invariant
            v <= nv,
            n == f.nodes,
            nv == f.vars,
            need@.len() == nv,
            crate::flows::spec_flow_wf(f),
            succ@.len() == n,
            pred@.len() == n,
            sl@ == succ@,
            pl@ == pred@,
            sv == crate::dataflow::spec_view(sl),
            pv == crate::dataflow::spec_view(pl),
            forall|p: int, q: int| #[trigger]
                crate::dataflow::spec_edge(sv, p, q) == (0 <= p < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
            forall|q: int, p: int| #[trigger]
                crate::dataflow::spec_edge(pv, q, p) == (0 <= q < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
            forall|p: int, j: int|
                0 <= p < sv.len() && 0 <= j < sv[p].len() ==> (#[trigger] sv[p][j]) < sv.len(),
            forall|p: int, j: int|
                0 <= p < pv.len() && 0 <= j < pv[p].len() ==> (#[trigger] pv[p][j]) < pv.len(),
            crate::flows_linear::spec_rows_of(f, rb@, f.rebound_at@),
            crate::flows_linear::spec_rows_of(f, mv@, gm@),
            forall|w: int, p: int| #[trigger] crate::flows::spec_has(gm@, w, p) == crate::flows_moves::spec_move_gen(f, w, p),
            crate::flows_linear::spec_rows_of(f, us@, f.uses@),
            mt@.len() == v,
            lo@.len() == v,
            forall|w: int|
                0 <= w < v && need@[w] ==> spec_table(#[trigger] mt@[w]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, w, q)),
            forall|w: int|
                0 <= w < v && need@[w] ==> spec_table(#[trigger] lo@[w]@, f.nodes as int, |q: int| crate::flows_multi::spec_live_out(f, w, q)),
        decreases nv - v,
    {
        let ghost vi = v as int;
        if need[v] && !mv[v].is_empty() {
            let gen = crate::flows::mask_of(n, mv[v].as_slice());
            let kill = crate::flows::mask_of(n, rb[v].as_slice());
            proof {
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] gen@[p] == crate::flows_moves::spec_move_gen(f, vi, p) by {
                    assert(crate::flows::spec_row_has(mv@[vi]@, p) == crate::flows::spec_has(gm@, vi, p));
                }
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] kill@[p] == crate::flows::spec_rebound_at(f, vi, p) by {
                    assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                }
                lemma_moved(f, sv, gen@, kill@, vi);
            }
            let moved = propagate(sl, &gen, &kill);
            mt.push(moved);
        } else {
            proof {
                if mv@[vi]@.len() == 0 {
                    assert forall|p: int| !#[trigger] crate::flows_moves::spec_move_gen(f, vi, p) by {
                        if crate::flows_moves::spec_move_gen(f, vi, p) {
                            assert(crate::flows::spec_has(gm@, vi, p));
                            assert(crate::flows::spec_row_has(mv@[vi]@, p));
                        }
                    }
                    lemma_no_moved(f, vi);
                }
            }
            mt.push(Vec::new());
        }
        if need[v] && !us[v].is_empty() {
            let gen = crate::flows::mask_of(n, us[v].as_slice());
            let kill = crate::flows::mask_of(n, rb[v].as_slice());
            proof {
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] gen@[p] == crate::flows::spec_uses(f, vi, p) by {
                    assert(crate::flows::spec_row_has(us@[vi]@, p) == crate::flows::spec_uses(f, vi, p));
                }
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] kill@[p] == crate::flows::spec_rebound_at(f, vi, p) by {
                    assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                }
                crate::flows_multi::lemma_live_out(f, pv, gen@, kill@, vi);
            }
            let live = propagate(pl, &gen, &kill);
            lo.push(live);
        } else {
            proof {
                if us@[vi]@.len() == 0 {
                    assert forall|p: int| !#[trigger] crate::flows::spec_uses(f, vi, p) by {
                        if crate::flows::spec_uses(f, vi, p) {
                            assert(crate::flows::spec_row_has(us@[vi]@, p));
                        }
                    }
                    crate::flows_multi::lemma_no_live_out(f, vi);
                }
            }
            lo.push(Vec::new());
        }
        proof {
            assert(need@[vi] ==> spec_table(mt@[vi]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, vi, q)));
            assert(need@[vi] ==> spec_table(lo@[vi]@, f.nodes as int, |q: int| crate::flows_multi::spec_live_out(f, vi, q)));
        }
        v += 1;
    }
    (need, mt, lo)
}

/// `a == b` for two optional flags.
const fn same_flag(a: Option<bool>, b: Option<bool>) -> (r: bool)
    ensures
        r == (a == b),
{
    match (a, b) {
        (None, None) => true,
        (Some(x), Some(y)) => x == y,
        _ => false,
    }
}

/// One of the effects `es` has a `multi` operation (`v_any_mode`).
fn any_multi(p: &EffProg, es: &[usize]) -> (r: bool)
    ensures
        r == crate::eff_embed::v_any_mode(p@, crate::eff_embed::nats(es@), OpMode::Multi),
{
    let mut j: usize = 0;
    while j < es.len()
        invariant
            j <= es.len(),
            forall|j2: int| 0 <= j2 < j ==> !#[trigger] crate::eff_embed::v_has_mode(p@, crate::eff_embed::nats(es@)[j2], OpMode::Multi),
        decreases es.len() - j,
    {
        let e = es[j];
        if e < p.effs.len() {
            let ops = &p.effs[e];
            assert(ops@ == p@.effs[e as int]);
            let mut o: usize = 0;
            while o < ops.len()
                invariant
                    o <= ops.len(),
                    j < es.len(),
                    e == es@[j as int],
                    e < p.effs.len(),
                    ops@ == p@.effs[e as int],
                    forall|o2: int| 0 <= o2 < o ==> ops@[o2] != OpMode::Multi,
                decreases ops.len() - o,
            {
                if matches!(ops[o], OpMode::Multi) {
                    assert(p@.effs[e as int][o as int] == OpMode::Multi);
                    assert(crate::eff_embed::nats(es@)[j as int] == e as nat);
                    assert(crate::eff_embed::v_has_mode(p@, crate::eff_embed::nats(es@)[j as int], OpMode::Multi));
                    return true;
                }
                o += 1;
            }
        }
        assert(!crate::eff_embed::v_has_mode(p@, crate::eff_embed::nats(es@)[j as int], OpMode::Multi));
        j += 1;
    }
    false
}

/// [`spec_copy_point`].
fn copy_point(p: &EffProg, sig: &crate::eff_embed::EffSig, a: &crate::eff_embed::EffAnn, i: &EffInstr, s: usize) -> (r: bool)
    ensures
        r == spec_copy_point(p@, sig@, a@, i@, s as nat),
{
    match i {
        EffInstr::Call { block, moves, .. } => {
            if holds_nat(moves.as_slice(), s) || *block >= p.blocks.len() {
                return false;
            }
            let caps = &p.blocks[*block].sig.caps;
            assert(crate::eff_embed::nats(caps@) == p@.blocks[*block as int].sig.caps);
            any_multi(p, caps.as_slice())
        },
        EffInstr::Resume => match crate::eff_embed::rups_effects(sig, a.env.as_slice()) {
            Some(ups) => any_multi(p, ups.as_slice()),
            None => false,
        },
        _ => false,
    }
}

/// Finds the use of the token in slot `s` in the chain of `len` nodes from
/// `first` of block `b` ([`spec_use_at`]).
fn find_use(p: &EffProg, b: usize, first: usize, len: usize, s: usize) -> (r: bool)
    requires
        b < p.blocks@.len(),
        first + len <= p.blocks@[b as int].nodes@.len(),
        len > 0,
    ensures
        r ==> spec_use_at(p@.blocks[b as int], first as int, len as int, s as nat),
{
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    let a0 = &blk.nodes[first].ann;
    assert(a0@ == vb.nodes[first as int].ann);
    if s >= a0.lin.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < len
        invariant
            j <= len,
            b < p.blocks@.len(),
            first + len <= blk.nodes.len(),
            blk@ == vb,
            vb == p@.blocks[b as int],
            a0@ == vb.nodes[first as int].ann,
            s < a0.lin.len(),
        decreases len - j,
    {
        let nd = &blk.nodes[first + j];
        assert(nd@ == vb.nodes[first + j]);
        let hit = match &nd.instr {
            EffInstr::Consume { slot } => *slot == s,
            _ => false,
        };
        if hit && s < nd.ann.lin.len() && same_flag(nd.ann.lin[s], a0.lin[s]) {
            assert(spec_is_consume(vb.nodes[first + j].instr, s as nat));
            return true;
        }
        j += 1;
    }
    false
}

/// Finds a suspension point that can copy the frame in the chain of `len`
/// nodes from `first` of block `b`, with slot `s` live there exactly when
/// `mid` holds ([`spec_copy_at`]).
fn find_copy(p: &EffProg, b: usize, first: usize, len: usize, s: usize, mid: bool) -> (r: bool)
    requires
        b < p.blocks@.len(),
        first + len <= p.blocks@[b as int].nodes@.len(),
    ensures
        r ==> spec_copy_at(p@, p@.blocks[b as int], first as int, len as int, s as nat, mid),
{
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    let mut j: usize = 0;
    while j < len
        invariant
            j <= len,
            b < p.blocks@.len(),
            first + len <= blk.nodes.len(),
            blk@ == vb,
            vb == p@.blocks[b as int],
        decreases len - j,
    {
        let nd = &blk.nodes[first + j];
        assert(nd@ == vb.nodes[first + j]);
        if copy_point(p, &blk.sig, &nd.ann, &nd.instr, s) && s < nd.ann.lin.len() && nd.ann.lin[s].is_some() == mid {
            assert(spec_copy_point(p@, vb.sig, vb.nodes[first + j].ann, vb.nodes[first + j].instr, s as nat));
            return true;
        }
        j += 1;
    }
    false
}

/// Finds the use of the linear value in slot `s` in the chain of `len`
/// nodes from `first` of block `b` ([`spec_lin_use_at`]).
fn find_touch(p: &EffProg, b: usize, first: usize, len: usize, s: usize) -> (r: bool)
    requires
        b < p.blocks@.len(),
        first + len <= p.blocks@[b as int].nodes@.len(),
        len > 0,
    ensures
        r ==> spec_lin_use_at(p@.blocks[b as int], first as int, len as int, s as nat),
{
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    let a0 = &blk.nodes[first].ann;
    assert(a0@ == vb.nodes[first as int].ann);
    if s >= a0.lin.len() {
        return false;
    }
    let mut j: usize = 0;
    while j < len
        invariant
            j <= len,
            b < p.blocks@.len(),
            first + len <= blk.nodes.len(),
            blk@ == vb,
            vb == p@.blocks[b as int],
            a0@ == vb.nodes[first as int].ann,
            s < a0.lin.len(),
        decreases len - j,
    {
        let nd = &blk.nodes[first + j];
        assert(nd@ == vb.nodes[first + j]);
        if removes(&nd.instr, s) && s < nd.ann.lin.len() && same_flag(nd.ann.lin[s], a0.lin[s]) {
            assert(spec_removes(vb.nodes[first + j].instr, s as nat));
            return true;
        }
        j += 1;
    }
    false
}

/// The pair `(a, b)` is in `r`.
pub fn has_pair(r: &[(usize, usize)], a: usize, b: usize) -> (res: bool)
    ensures
        res == crate::flows::spec_has(r@, a as int, b as int),
{
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            forall|j: int| 0 <= j < i ==> !((#[trigger] r@[j]).0 == a && r@[j].1 == b),
        decreases r@.len() - i,
    {
        if r[i].0 == a && r[i].1 == b {
            return true;
        }
        i += 1;
    }
    false
}

/// At a `multi` node `n` that no local handler spares for the `once`
/// variable `v`, the frame holds `v` across `n` exactly when `v` is live
/// after `n` or `live_across_multi(v, n)` holds: the second and the third
/// rules of `live_across_multi` are [`spec_ref_held`] and
/// [`spec_arg_held`] with these premises.
pub proof fn lemma_held(f: &FlowFacts, v: int, n: int)
    requires
        crate::flows_multi::spec_multi_at(f, n),
        crate::flows_multi::spec_once_var(f, v),
        !crate::flows::spec_spared_at(f, v, n),
    ensures
        spec_held(f, v, n) == (crate::flows_multi::spec_live_out(f, v, n)
            || crate::flows_multi::spec_live_across_multi(f, v, n)),
{
    if spec_ref_held(f, v, n) {
        let (r, a) = choose|r: int, a: int|
            #[trigger] crate::flows::spec_has(f.points_into@, r, a) && crate::flows_multi::spec_live_out(f, r, n)
                && crate::flows_multi::spec_inside(f, a, v);
        assert(crate::flows_multi::spec_lam_ref(f, v, n));
    }
    if spec_arg_held(f, v, n) {
        let a = choose|a: int| #[trigger] crate::flows::spec_has(f.call_arg@, n, a) && crate::flows_multi::spec_inside(f, a, v);
        assert(crate::flows_multi::spec_lam_arg(f, v, n));
    }
    if crate::flows_multi::spec_lam_ref(f, v, n) {
        let (r, a) = choose|r: int, a: int|
            #[trigger] crate::flows::spec_has(f.points_into@, r, a) && crate::flows_multi::spec_multi_at(f, n)
                && crate::flows_multi::spec_live_out(f, r, n) && crate::flows_multi::spec_inside(f, a, v)
                && !crate::flows::spec_spared_at(f, v, n);
        assert(spec_ref_held(f, v, n));
    }
    if crate::flows_multi::spec_lam_arg(f, v, n) {
        let a = choose|a: int|
            #[trigger] crate::flows::spec_has(f.call_arg@, n, a) && crate::flows_multi::spec_multi_at(f, n)
                && crate::flows_multi::spec_inside(f, a, v) && !crate::flows::spec_spared_at(f, v, n);
        assert(spec_arg_held(f, v, n));
    }
}

/// The rules of the tokens at node `n` ([`spec_tok_ok`]) for each
/// variable.
#[allow(clippy::too_many_arguments, clippy::branches_sharing_code)]
fn tok_ok(
    f: &FlowFacts,
    p: &EffProg,
    r: &EffRefinement,
    w: &Rows,
    tt: (&[bool], &[Vec<bool>], &[Vec<bool>]),
    mm: &[bool],
    lam: &[(usize, usize)],
    n: usize,
    fr: usize,
    b: usize,
    first: usize,
    len: usize,
) -> (res: bool)
    requires
        crate::flows::spec_flow_wf(f),
        spec_rows_ok(f, *w),
        spec_tok_tables_ok(f, tt.0@, tt.1@, tt.2@),
        forall|v: int, q: int| #[trigger]
            crate::flows::spec_has(lam@, v, q) == crate::flows_multi::spec_live_across_multi(f, v, q),
        mm@.len() == f.nodes,
        forall|q: int| 0 <= q < f.nodes ==> #[trigger] mm@[q] == crate::flows_multi::spec_multi_at(f, q),
        n < f.nodes,
        r.node_of@.len() == f.nodes,
        r.node_of@[n as int] is Some,
        r.node_of@[n as int].unwrap().frame == fr,
        r.node_of@[n as int].unwrap().first == first,
        r.node_of@[n as int].unwrap().len == len,
        fr < r.frames@.len(),
        r.frames@[fr as int].block == b,
        b < p.blocks@.len(),
        spec_chain_ok(p@.blocks[b as int], first as int, len as int),
    ensures
        res ==> forall|v: int| #[trigger] spec_tok_ok(f, p@, *r, n as int, v),
{
    let (need, mt, lo) = tt;
    let slots = &r.frames[fr].slot_of;
    if slots.len() > f.vars {
        return false;
    }
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    assert(spec_blk(p@, *r, n as int) == vb);
    let a0 = &blk.nodes[first].ann;
    assert(a0@ == vb.nodes[first as int].ann);
    let mut v: usize = 0;
    while v < f.vars
        invariant
            v <= f.vars,
            crate::flows::spec_flow_wf(f),
            spec_rows_ok(f, *w),
            spec_tok_tables_ok(f, need@, mt@, lo@),
            forall|v2: int, q: int| #[trigger]
                crate::flows::spec_has(lam@, v2, q) == crate::flows_multi::spec_live_across_multi(f, v2, q),
            mm@.len() == f.nodes,
            forall|q: int| 0 <= q < f.nodes ==> #[trigger] mm@[q] == crate::flows_multi::spec_multi_at(f, q),
            n < f.nodes,
            r.node_of@.len() == f.nodes,
            r.node_of@[n as int] is Some,
            r.node_of@[n as int].unwrap().frame == fr,
            r.node_of@[n as int].unwrap().first == first,
            r.node_of@[n as int].unwrap().len == len,
            fr < r.frames@.len(),
            slots == r.frames@[fr as int].slot_of,
            slots@.len() <= f.vars,
            r.frames@[fr as int].block == b,
            b < p.blocks@.len(),
            blk == p.blocks@[b as int],
            blk@ == vb,
            vb == p@.blocks[b as int],
            spec_blk(p@, *r, n as int) == vb,
            spec_chain_ok(vb, first as int, len as int),
            a0@ == vb.nodes[first as int].ann,
            forall|v2: int| 0 <= v2 < v ==> #[trigger] spec_tok_ok(f, p@, *r, n as int, v2),
        decreases f.vars - v,
    {
        let ghost vi = v as int;
        let slot = if v < slots.len() {
            slots[v]
        } else {
            None
        };
        assert(slot == spec_slot(*r, fr as int, vi));
        let cont = v < r.cont.len() && r.cont[v];
        assert(cont == spec_cont(*r, vi));
        if let Some(s) = slot {
            if !f.linear[v] && !cont {
                if !need[v] {
                    return false;
                }
                proof {
                    assert(spec_table(mt@[vi]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, vi, q)));
                    lemma_table(mt@[vi]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, vi, q), n as int);
                    assert(spec_table(lo@[vi]@, f.nodes as int, |q: int| crate::flows_multi::spec_live_out(f, vi, q)));
                    lemma_table(lo@[vi]@, f.nodes as int, |q: int| crate::flows_multi::spec_live_out(f, vi, q), n as int);
                }
                let moved = !mt[v].is_empty() && mt[v][n];
                let lout = !lo[v].is_empty() && lo[v][n];
                let uses = row_has(w.us[v].as_slice(), n);
                let rb = row_has(w.rb[v].as_slice(), n);
                let sp = row_has(w.sp[v].as_slice(), n);
                proof {
                    assert(uses == crate::flows::spec_uses(f, vi, n as int));
                    assert(rb == crate::flows::spec_rebound_at(f, vi, n as int));
                    assert(sp == crate::flows::spec_spared_at(f, vi, n as int));
                }
                let tok = (uses || (lout && !rb)) && !moved;
                if s >= a0.lin.len() || !same_flag(a0.lin[s], if tok { Some(true) } else { None }) {
                    return false;
                }
                if uses && !find_use(p, b, first, len, s) {
                    return false;
                }
                let once = f.once[v] || f.immovable[v];
                if once && mm[n] && !sp {
                    proof {
                        assert(crate::flows_multi::spec_once_var(f, vi));
                        lemma_held(f, vi, n as int);
                    }
                    let held = lout || has_pair(lam, v, n);
                    if !find_copy(p, b, first, len, s, held) {
                        return false;
                    }
                }
                assert(spec_tok_ok(f, p@, *r, n as int, vi));
            } else {
                assert(!spec_token(f, *r, fr as int, vi));
            }
        }
        v += 1;
    }
    proof {
        assert forall|v2: int| #[trigger] spec_tok_ok(f, p@, *r, n as int, v2) by {
            if !(0 <= v2 < f.vars) {
                assert(spec_slot(*r, fr as int, v2) is None);
            }
        }
    }
    true
}

/// The rule of the uses of the linear values at node `n`
/// ([`spec_lin_use_ok`]) for each variable.
#[allow(clippy::too_many_arguments)]
fn lin_use_ok(
    f: &FlowFacts,
    p: &EffProg,
    r: &EffRefinement,
    w: &Rows,
    tt: (&[bool], &[Vec<bool>], &[Vec<bool>]),
    mm: &[bool],
    lam: &[(usize, usize)],
    n: usize,
    fr: usize,
    b: usize,
    first: usize,
    len: usize,
) -> (res: bool)
    requires
        crate::flows::spec_flow_wf(f),
        spec_rows_ok(f, *w),
        spec_tok_tables_ok(f, tt.0@, tt.1@, tt.2@),
        forall|v: int, q: int| #[trigger]
            crate::flows::spec_has(lam@, v, q) == crate::flows_multi::spec_live_across_multi(f, v, q),
        mm@.len() == f.nodes,
        forall|q: int| 0 <= q < f.nodes ==> #[trigger] mm@[q] == crate::flows_multi::spec_multi_at(f, q),
        n < f.nodes,
        r.node_of@.len() == f.nodes,
        r.node_of@[n as int] is Some,
        r.node_of@[n as int].unwrap().frame == fr,
        r.node_of@[n as int].unwrap().first == first,
        r.node_of@[n as int].unwrap().len == len,
        fr < r.frames@.len(),
        r.frames@[fr as int].block == b,
        b < p.blocks@.len(),
        spec_chain_ok(p@.blocks[b as int], first as int, len as int),
    ensures
        res ==> forall|v: int| #[trigger] spec_lin_use_ok(f, p@, *r, n as int, v),
        res ==> forall|v: int| #[trigger] spec_lin_copy_ok(f, p@, *r, n as int, v),
{
    let (need, mt, lo) = tt;
    let slots = &r.frames[fr].slot_of;
    if slots.len() > f.vars {
        return false;
    }
    let ghost at = r.node_of@[n as int].unwrap();
    let pre = match &r.node_of[n] {
        Some(x) => &x.pre,
        None => {
            return false;
        },
    };
    assert(pre@ == at.pre@);
    let blk = &p.blocks[b];
    let ghost vb = p@.blocks[b as int];
    assert(blk@ == vb);
    assert(spec_blk(p@, *r, n as int) == vb);
    let a0 = &blk.nodes[first].ann;
    assert(a0@ == vb.nodes[first as int].ann);
    let mut v: usize = 0;
    while v < f.vars
        invariant
            v <= f.vars,
            crate::flows::spec_flow_wf(f),
            spec_rows_ok(f, *w),
            spec_tok_tables_ok(f, need@, mt@, lo@),
            forall|v2: int, q: int| #[trigger]
                crate::flows::spec_has(lam@, v2, q) == crate::flows_multi::spec_live_across_multi(f, v2, q),
            mm@.len() == f.nodes,
            forall|q: int| 0 <= q < f.nodes ==> #[trigger] mm@[q] == crate::flows_multi::spec_multi_at(f, q),
            n < f.nodes,
            r.node_of@.len() == f.nodes,
            r.node_of@[n as int] is Some,
            at == r.node_of@[n as int].unwrap(),
            pre@ == at.pre@,
            at.frame == fr,
            at.first == first,
            at.len == len,
            fr < r.frames@.len(),
            slots == r.frames@[fr as int].slot_of,
            slots@.len() <= f.vars,
            r.frames@[fr as int].block == b,
            b < p.blocks@.len(),
            blk == p.blocks@[b as int],
            blk@ == vb,
            vb == p@.blocks[b as int],
            spec_blk(p@, *r, n as int) == vb,
            spec_chain_ok(vb, first as int, len as int),
            a0@ == vb.nodes[first as int].ann,
            forall|v2: int| 0 <= v2 < v ==> #[trigger] spec_lin_use_ok(f, p@, *r, n as int, v2),
            forall|v2: int| 0 <= v2 < v ==> #[trigger] spec_lin_copy_ok(f, p@, *r, n as int, v2),
        decreases f.vars - v,
    {
        let ghost vi = v as int;
        let slot = if v < slots.len() {
            slots[v]
        } else {
            None
        };
        assert(slot == spec_slot(*r, fr as int, vi));
        let cont = v < r.cont.len() && r.cont[v];
        assert(cont == spec_cont(*r, vi));
        if let Some(s) = slot {
            let uses = row_has(w.us[v].as_slice(), n);
            assert(uses == crate::flows::spec_uses(f, vi, n as int));
            let lin = f.linear[v] && !cont && !holds_item(pre.as_slice(), v);
            assert(lin == spec_lin_slot(f, *r, at, vi));
            let sp = row_has(w.sp[v].as_slice(), n);
            assert(sp == crate::flows::spec_spared_at(f, vi, n as int));
            let once = f.once[v] || f.immovable[v];
            assert(once == crate::flows_multi::spec_once_var(f, vi));
            if lin && once && mm[n] && !sp {
                if !need[v] {
                    return false;
                }
                proof {
                    lemma_held(f, vi, n as int);
                    assert(spec_table(lo@[vi]@, f.nodes as int, |q: int| crate::flows_multi::spec_live_out(f, vi, q)));
                    lemma_table(lo@[vi]@, f.nodes as int, |q: int| crate::flows_multi::spec_live_out(f, vi, q), n as int);
                }
                let lout = !lo[v].is_empty() && lo[v][n];
                if (lout || has_pair(lam, v, n)) && !find_copy(p, b, first, len, s, true) {
                    return false;
                }
            }
            assert(spec_lin_copy_ok(f, p@, *r, n as int, vi));
            if lin && uses {
                if !need[v] {
                    return false;
                }
                proof {
                    assert(spec_table(mt@[vi]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, vi, q)));
                    lemma_table(mt@[vi]@, f.nodes as int, |q: int| crate::flows_moves::spec_moved(f, vi, q), n as int);
                }
                let moved = !mt[v].is_empty() && mt[v][n];
                let live = s < a0.lin.len() && a0.lin[s].is_some();
                if live || moved {
                    if s >= a0.lin.len() || (live && moved) {
                        return false;
                    }
                    if !find_touch(p, b, first, len, s) {
                        return false;
                    }
                }
                assert(spec_lin_use_ok(f, p@, *r, n as int, vi));
            } else {
                proof {
                    assert(!(spec_lin_slot(f, *r, at, vi) && crate::flows::spec_uses(f, vi, n as int)));
                };
            }
        }
        v += 1;
    }
    proof {
        assert forall|v2: int| #[trigger] spec_lin_use_ok(f, p@, *r, n as int, v2) by {
            if !(0 <= v2 < f.vars) {
                assert(spec_slot(*r, fr as int, v2) is None);
            }
        }
        assert forall|v2: int| #[trigger] spec_lin_copy_ok(f, p@, *r, n as int, v2) by {
            if !(0 <= v2 < f.vars) {
                assert(spec_slot(*r, fr as int, v2) is None);
            }
        }
    }
    true
}

/// Decides `spec_eff_refines`.
///
/// The mirror `p` holds the linear values and the continuation state of
/// the facts `f` on the nodes of the body, under the map `r`. The checker
/// calls it on each mirror that passes `eff_check`; a mirror that fails is
/// not a proof of its body. `m` gives the pairs of `live_across_multi`
/// ([`moves_multi`]): at a `multi` node, they give the values that a
/// reference or an argument holds across the node (`lemma_held`).
pub fn eff_refines(f: &FlowFacts, m: &MovesMulti, p: &EffProg, r: &EffRefinement) -> (res: bool)
    requires
        crate::flows::spec_flow_wf(f),
        spec_moves_multi(f, m),
    ensures
        res ==> spec_eff_refines(f, p@, *r),
{
    if r.node_of.len() != f.nodes {
        return false;
    }
    let (lt, mt) = tables(f, r);
    let w = Rows {
        rb: rows_of(f, &f.rebound_at),
        ow: rows_of(f, &f.overwrites),
        mv: rows_of(f, &f.moved_at),
        rs: rows_of(f, &f.rest_linear),
        se: rows_of(f, &f.scope_end),
        sp: rows_of(f, &f.spared_at),
        us: rows_of(f, &f.uses),
        uw: rows_of(f, &f.unwound_at),
        rn: rows_of(f, &f.renews_at),
    };
    let st = starts(f);
    let (need, tm, tl) = tok_tables(f, r);
    let mm = crate::flows_multi::multi_nodes(f);
    let mut n: usize = 0;
    while n < f.nodes
        invariant
            n <= f.nodes,
            crate::flows::spec_flow_wf(f),
            r.node_of@.len() == f.nodes,
            spec_tables_ok(f, *r, lt@, mt@),
            spec_rows_ok(f, w),
            st@.len() == f.nodes,
            forall|q: int| 0 <= q < f.nodes && !#[trigger] st@[q] ==> !crate::flows_linear::spec_starts_linear_task(f, q),
            spec_tok_tables_ok(f, need@, tm@, tl@),
            spec_moves_multi(f, m),
            mm@.len() == f.nodes,
            forall|q: int| 0 <= q < f.nodes ==> #[trigger] mm@[q] == crate::flows_multi::spec_multi_at(f, q),
            forall|k: int| 0 <= k < n && #[trigger] spec_eff_mapped(*r, k) ==> spec_eff_node_ok(f, p@, *r, k),
        decreases f.nodes - n,
    {
        if let Some(at) = &r.node_of[n] {
            let fr = at.frame;
            if fr >= r.frames.len() {
                return false;
            }
            let b = r.frames[fr].block;
            if b >= p.blocks.len() {
                return false;
            }
            let (first, len) = (at.first, at.len);
            if !chain_ok(p, b, first, len) {
                return false;
            }
            if !live_ok(f, p, r, &w, lt.as_slice(), n, fr, b, first, len) {
                return false;
            }
            if !cont_ok(f, p, r, &w, mt.as_slice(), n, fr, b, first, len) {
                return false;
            }
            if !task_ok(f, p, r, &w, st.as_slice(), n, fr, b, first, len) {
                return false;
            }
            let tt = (need.as_slice(), tm.as_slice(), tl.as_slice());
            if !tok_ok(f, p, r, &w, tt, mm.as_slice(), m.live_across_multi.as_slice(), n, fr, b, first, len) {
                return false;
            }
            if !lin_use_ok(f, p, r, &w, tt, mm.as_slice(), m.live_across_multi.as_slice(), n, fr, b, first, len) {
                return false;
            }
            proof {
                assert(spec_blk(p@, *r, n as int) == p@.blocks[b as int]);
                assert(spec_eff_node_ok(f, p@, *r, n as int));
            };
        }
        n += 1;
    }
    true
}

/// The pairs of `r` are in range: each first item is below `a`, each
/// second item below `b`.
fn pairs_in(r: &[(usize, usize)], a: usize, b: usize) -> (ok: bool)
    ensures
        ok == crate::flows::spec_pairs_in(r@, a as int, b as int),
{
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] r@[j]).0 < a && r@[j].1 < b,
        decreases r@.len() - i,
    {
        if r[i].0 >= a || r[i].1 >= b {
            proof {
                assert(!(r@[i as int].0 < a && r@[i as int].1 < b));
            };
            return false;
        }
        i += 1;
    }
    true
}

/// Gives `spec_flow_wf(f)`: each index of the facts mirror is in range.
/// The checker calls it before [`eff_refines`] and [`eff_rest`], which
/// require it.
pub fn flow_wf(f: &FlowFacts) -> (ok: bool)
    ensures
        ok == crate::flows::spec_flow_wf(f),
{
    let n = f.nodes;
    let v = f.vars;
    let nc = f.clause_multi.len();
    let np = f.places.len();
    let edges = n < usize::MAX && pairs_in(f.cfg_edge.as_slice(), n, n);
    let at_nodes = pairs_in(f.uses.as_slice(), v, n) && pairs_in(f.rebound_at.as_slice(), v, n)
        && pairs_in(f.moved_at.as_slice(), v, n) && pairs_in(f.unset_at.as_slice(), v, n)
        && pairs_in(f.scope_end.as_slice(), v, n) && pairs_in(f.overwrites.as_slice(), v, n)
        && pairs_in(f.empty_at.as_slice(), v, n) && pairs_in(f.unwound_at.as_slice(), v, n)
        && pairs_in(f.rest_linear.as_slice(), v, n) && pairs_in(f.spared_at.as_slice(), v, n)
        && pairs_in(f.renews_at.as_slice(), v, n);
    let flags = f.linear.len() == v && f.has_on_abort.len() == v && f.once.len() == v
        && f.immovable.len() == v && f.may_abort.len() == n && f.multi_at.len() == n;
    let caps = pairs_in(f.performs_at.as_slice(), n, nc) && pairs_in(f.resumes_at.as_slice(), n, nc)
        && f.body_multi.len() == nc;
    let rest = pairs_in(f.spawned_at.as_slice(), f.tasks, n) && pairs_in(f.captures.as_slice(), f.tasks, v)
        && pairs_in(f.owner.as_slice(), np, v) && pairs_in(f.points_into.as_slice(), v, np)
        && pairs_in(f.call_arg.as_slice(), n, np);
    edges && at_nodes && flags && caps && rest
}

/// Node `n` is in a body of the component: `cover` has a set flag for it.
pub open spec fn spec_covered(cover: Seq<bool>, n: int) -> bool {
    0 <= n < cover.len() && cover[n]
}

/// The facts have no error of the effects certificate for `v` at `n`:
/// no `unconsumed`, `overwritten`, `abort_unhandled`, `use_after_move` or
/// `live_across_multi`.
pub open spec fn spec_rest_ok(f: &FlowFacts, v: int, n: int) -> bool {
    &&& !crate::flows_linear::spec_unconsumed(f, v, n)
    &&& !crate::flows_linear::spec_overwritten(f, v, n)
    &&& !crate::flows_linear::spec_abort_unhandled(f, v, n)
    &&& !crate::flows_moves::spec_use_after_move(f, v, n)
    &&& !crate::flows_multi::spec_live_across_multi(f, v, n)
}

/// At each node in no body (a node that the glue cuts from the islands,
/// such as a `Copy` node or a node of an abort path), the facts have no
/// error of the effects certificate.
pub open spec fn spec_eff_rest(f: &FlowFacts, cover: Seq<bool>) -> bool {
    forall|v: int, n: int| !spec_covered(cover, n) ==> #[trigger] spec_rest_ok(f, v, n)
}

/// Each pair of `r` has its node in a body.
fn all_covered(r: &[(usize, usize)], cover: &[bool]) -> (ok: bool)
    ensures
        ok ==> forall|v: int, n: int| #[trigger] crate::flows::spec_has(r@, v, n) ==> spec_covered(cover@, n),
{
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            forall|j: int| 0 <= j < i ==> spec_covered(cover@, (#[trigger] r@[j]).1 as int),
        decreases r@.len() - i,
    {
        let n = r[i].1;
        if n >= cover.len() || !cover[n] {
            return false;
        }
        i += 1;
    }
    true
}

/// The pairs of the two relations that the effects certificate checks
/// directly on the facts: `use_after_move` (W0302, W0501, W0502) and
/// `live_across_multi` (W0503).
#[derive(Debug)]
pub struct MovesMulti {
    /// `use_after_move(V, P)`.
    pub use_after_move: Vec<(usize, usize)>,
    /// `live_across_multi(V, P)`.
    pub live_across_multi: Vec<(usize, usize)>,
}

/// `m` has exactly the pairs of `use_after_move` and `live_across_multi`
/// of the facts `f`.
pub open spec fn spec_moves_multi(f: &FlowFacts, m: &MovesMulti) -> bool {
    &&& forall|v: int, p: int| #[trigger]
        crate::flows::spec_has(m.use_after_move@, v, p) == crate::flows_moves::spec_use_after_move(f, v, p)
    &&& forall|v: int, p: int| #[trigger]
        crate::flows::spec_has(m.live_across_multi@, v, p) == crate::flows_multi::spec_live_across_multi(f, v, p)
}

/// Computes the pairs of `use_after_move` and `live_across_multi` with the
/// verified analyses of the checker.
pub fn moves_multi(f: &FlowFacts) -> (m: MovesMulti)
    requires
        crate::flows::spec_flow_wf(f),
    ensures
        spec_moves_multi(f, &m),
{
    let mv = crate::flows_moves::moves_violations(f, &[]);
    let lam = crate::flows_multi::multi_violations(f);
    MovesMulti { use_after_move: mv.use_after_move, live_across_multi: lam }
}

/// The facts have no `use_after_move` (W0302, W0501, W0502) and no
/// `live_across_multi` (W0503) for `v` at `n`.
pub open spec fn spec_moves_ok(f: &FlowFacts, v: int, n: int) -> bool {
    &&& !crate::flows_moves::spec_use_after_move(f, v, n)
    &&& !crate::flows_multi::spec_live_across_multi(f, v, n)
}

/// At each node of the body (each node that `r` maps), the facts have no
/// `use_after_move` and no `live_across_multi`.
///
/// The model decides most of these pairs (`proofs/link`,
/// `affine_link::thm_eff_moves_model`). The certificate checks the others
/// on the facts with [`eff_moves_rest`].
pub open spec fn spec_eff_moves(f: &FlowFacts, r: EffRefinement) -> bool {
    forall|v: int, n: int| spec_eff_mapped(r, n) ==> #[trigger] spec_moves_ok(f, v, n)
}

/// No pair of `pr` has its node in the body of `r`.
fn none_mapped(pr: &[(usize, usize)], r: &EffRefinement) -> (ok: bool)
    ensures
        ok == forall|v: int, n: int| #[trigger] crate::flows::spec_has(pr@, v, n) ==> !spec_eff_mapped(*r, n),
{
    let mut i: usize = 0;
    while i < pr.len()
        invariant
            i <= pr@.len(),
            forall|j: int| 0 <= j < i ==> !spec_eff_mapped(*r, (#[trigger] pr@[j]).1 as int),
        decreases pr@.len() - i,
    {
        let n = pr[i].1;
        if n < r.node_of.len() && r.node_of[n].is_some() {
            proof {
                assert(crate::flows::spec_has(pr@, pr@[i as int].0 as int, n as int));
                assert(spec_eff_mapped(*r, n as int));
            };
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|v: int, n: int| #[trigger] crate::flows::spec_has(pr@, v, n) implies !spec_eff_mapped(*r, n) by {
            let j = choose|j: int| 0 <= j < pr@.len() && (#[trigger] pr@[j]).0 as int == v && pr@[j].1 as int == n;
        }
    };
    true
}

/// The direct check of W0302, W0501, W0502 and W0503 on the nodes of a
/// body.
///
/// The result is true exactly when `spec_eff_moves` holds. `f` is
/// only in the specification: `m` holds its pairs. The certificate calls
/// [`eff_moves_rest`]: the model decides the other pairs.
#[allow(unused_variables)]
pub fn eff_moves(f: &FlowFacts, m: &MovesMulti, r: &EffRefinement) -> (ok: bool)
    requires
        spec_moves_multi(f, m),
    ensures
        ok == spec_eff_moves(f, *r),
{
    let a = none_mapped(m.use_after_move.as_slice(), r);
    let b = none_mapped(m.live_across_multi.as_slice(), r);
    proof {
        if a && b {
            assert forall|v: int, n: int| spec_eff_mapped(*r, n) implies #[trigger] spec_moves_ok(f, v, n) by {
                assert(!crate::flows::spec_has(m.use_after_move@, v, n));
                assert(!crate::flows::spec_has(m.live_across_multi@, v, n));
            }
        }
        if !a {
            let (v, n) = choose|v: int, n: int| #[trigger] crate::flows::spec_has(m.use_after_move@, v, n) && spec_eff_mapped(*r, n);
            assert(!spec_moves_ok(f, v, n));
        }
        if !b {
            let (v, n) = choose|v: int, n: int| #[trigger] crate::flows::spec_has(m.live_across_multi@, v, n) && spec_eff_mapped(*r, n);
            assert(!spec_moves_ok(f, v, n));
        }
    };
    a && b
}

/// The model decides `use_after_move(v, n)` at node `n` of the body: `v`
/// has a token in the frame of `n` (`spec_tok_ok`), `v` is a continuation
/// (`spec_cont_ok`), or `v` is a linear value with a slot of the frame
/// that no abort path makes live into `n` (`spec_lin_use_ok`).
pub open spec fn spec_uam_on_model(f: &FlowFacts, r: EffRefinement, v: int, n: int) -> bool {
    let at = r.node_of@[n].unwrap();
    ||| spec_token(f, r, at.frame as int, v)
    ||| spec_cont(r, v)
    ||| spec_lin_slot(f, r, at, v)
}

/// The facts have no `use_after_move` and no `live_across_multi` for `v`
/// at `n` that the model does not decide. The model decides
/// `use_after_move` for [`spec_uam_on_model`], and `live_across_multi` for
/// [`spec_lam_on_model`] (the copy rules, with [`spec_held`]).
pub open spec fn spec_moves_rest_ok(f: &FlowFacts, r: EffRefinement, v: int, n: int) -> bool {
    &&& !spec_uam_on_model(f, r, v, n) ==> !crate::flows_moves::spec_use_after_move(f, v, n)
    &&& !spec_lam_on_model(f, r, v, n) ==> !crate::flows_multi::spec_live_across_multi(f, v, n)
}

/// The model decides `live_across_multi(v, n)` at node `n` of the body:
/// `v` has a token in the frame of `n` (`spec_tok_ok`), or `v` is a linear
/// value with a slot of the frame that no abort path makes live into `n`
/// (`spec_lin_copy_ok`).
pub open spec fn spec_lam_on_model(f: &FlowFacts, r: EffRefinement, v: int, n: int) -> bool {
    let at = r.node_of@[n].unwrap();
    spec_token(f, r, at.frame as int, v) || spec_lin_slot(f, r, at, v)
}

/// At each node of the body, the facts have no `use_after_move` and no
/// `live_across_multi` that the model does not decide. This is the part
/// of W0302, W0502 and W0503 that the certificate checks on the facts
/// only. `proofs/link` (`affine_link.rs`, `thm_eff_moves_model`) proves
/// `spec_eff_moves` from it, `spec_eff_refines` and the rules of the model.
pub open spec fn spec_eff_moves_rest(f: &FlowFacts, r: EffRefinement) -> bool {
    forall|v: int, n: int| spec_eff_mapped(r, n) ==> #[trigger] spec_moves_rest_ok(f, r, v, n)
}

/// The model decides the pair `(v, n)` ([`spec_uam_on_model`] for `uam`,
/// [`spec_lam_on_model`] for `!uam`). `n` is a node of the body.
fn on_model(f: &FlowFacts, r: &EffRefinement, v: usize, n: usize, uam: bool) -> (res: Option<bool>)
    requires
        crate::flows::spec_flow_wf(f),
        spec_eff_mapped(*r, n as int),
    ensures
        res is Some ==> r.node_of@[n as int].unwrap().frame < r.frames@.len(),
        res == Some(true) && uam ==> spec_uam_on_model(f, *r, v as int, n as int),
        res == Some(true) && !uam ==> spec_lam_on_model(f, *r, v as int, n as int),
        res == Some(false) && uam ==> !spec_uam_on_model(f, *r, v as int, n as int),
        res == Some(false) && !uam ==> !spec_lam_on_model(f, *r, v as int, n as int),
{
    let Some(at) = &r.node_of[n] else {
        return None;
    };
    let ghost ga = r.node_of@[n as int].unwrap();
    assert(at.frame == ga.frame && at.pre@ == ga.pre@);
    let fr = at.frame;
    if fr >= r.frames.len() {
        return None;
    }
    let slots = &r.frames[fr].slot_of;
    let slot = v < slots.len() && slots[v].is_some();
    assert(slot == spec_slot(*r, fr as int, v as int) is Some);
    let cont = v < r.cont.len() && r.cont[v];
    assert(cont == spec_cont(*r, v as int));
    let linear = v < f.linear.len() && f.linear[v];
    assert(linear == crate::flows_linear::spec_linear(f, v as int));
    let token = slot && !linear && !cont;
    let lin = slot && linear && !cont && !holds_item(at.pre.as_slice(), v);
    if !uam {
        return Some(token || lin);
    }
    Some(token || cont || lin)
}

/// Decides `spec_eff_moves_rest` (the result true gives it). `f` is
/// only in the specification: `m` holds its pairs.
pub fn eff_moves_rest(f: &FlowFacts, m: &MovesMulti, r: &EffRefinement) -> (ok: bool)
    requires
        crate::flows::spec_flow_wf(f),
        spec_moves_multi(f, m),
    ensures
        ok ==> spec_eff_moves_rest(f, *r),
{
    let mut k: usize = 0;
    while k < 2
        invariant
            crate::flows::spec_flow_wf(f),
            spec_moves_multi(f, m),
            k <= 2,
            k >= 1 ==> forall|v: int, n: int|
                spec_eff_mapped(*r, n) && !spec_uam_on_model(f, *r, v, n) ==> !#[trigger] crate::flows::spec_has(
                    m.use_after_move@,
                    v,
                    n,
                ),
            k >= 2 ==> forall|v: int, n: int|
                spec_eff_mapped(*r, n) && !spec_lam_on_model(f, *r, v, n) ==> !#[trigger] crate::flows::spec_has(
                    m.live_across_multi@,
                    v,
                    n,
                ),
        decreases 2 - k,
    {
        let uam = k == 0;
        let pr = if uam {
            &m.use_after_move
        } else {
            &m.live_across_multi
        };
        let mut i: usize = 0;
        while i < pr.len()
            invariant
                crate::flows::spec_flow_wf(f),
                spec_moves_multi(f, m),
                k < 2,
                uam == (k == 0),
                pr@ == (if uam { m.use_after_move@ } else { m.live_across_multi@ }),
                i <= pr@.len(),
                k >= 1 ==> forall|v: int, n: int|
                    spec_eff_mapped(*r, n) && !spec_uam_on_model(f, *r, v, n) ==> !#[trigger] crate::flows::spec_has(
                        m.use_after_move@,
                        v,
                        n,
                    ),
                forall|j: int|
                    0 <= j < i && #[trigger] spec_eff_mapped(*r, pr@[j].1 as int) ==> (if uam {
                        spec_uam_on_model(f, *r, pr@[j].0 as int, pr@[j].1 as int)
                    } else {
                        spec_lam_on_model(f, *r, pr@[j].0 as int, pr@[j].1 as int)
                    }),
            decreases pr@.len() - i,
        {
            let (v, n) = pr[i];
            if n < r.node_of.len() && r.node_of[n].is_some() {
                assert(spec_eff_mapped(*r, n as int));
                match on_model(f, r, v, n, uam) {
                    Some(true) => {},
                    _ => {
                        return false;
                    },
                }
            }
            i += 1;
        }
        proof {
            assert forall|v: int, n: int|
                spec_eff_mapped(*r, n) && !(if uam {
                    spec_uam_on_model(f, *r, v, n)
                } else {
                    spec_lam_on_model(f, *r, v, n)
                }) implies !#[trigger] crate::flows::spec_has(pr@, v, n) by {
                if crate::flows::spec_has(pr@, v, n) {
                    let j = choose|j: int| 0 <= j < pr@.len() && (#[trigger] pr@[j]).0 as int == v && pr@[j].1 as int == n;
                    assert(spec_eff_mapped(*r, pr@[j].1 as int));
                }
            }
        }
        k += 1;
    }
    proof {
        assert forall|v: int, n: int| spec_eff_mapped(*r, n) implies #[trigger] spec_moves_rest_ok(f, *r, v, n) by {
            if !spec_uam_on_model(f, *r, v, n) {
                assert(!crate::flows::spec_has(m.use_after_move@, v, n));
            }
            if !spec_lam_on_model(f, *r, v, n) {
                assert(!crate::flows::spec_has(m.live_across_multi@, v, n));
            }
        }
    }
    true
}

/// The check of the nodes in no body.
///
/// The mirror has no node for a node that the glue cuts from the islands.
/// These nodes can run in a body, so the check computes the errors there
/// directly on the facts, with the verified analyses of the checker. The
/// result is true only when no error is at such a node. `m` gives the
/// pairs of `use_after_move` and `live_across_multi` ([`moves_multi`]).
pub fn eff_rest(f: &FlowFacts, m: &MovesMulti, cover: &[bool]) -> (res: bool)
    requires
        crate::flows::spec_flow_wf(f),
        spec_moves_multi(f, m),
    ensures
        res ==> spec_eff_rest(f, cover@),
{
    let l = crate::flows_linear::linear_violations(f);
    let linear = all_covered(l.unconsumed.as_slice(), cover) && all_covered(l.overwritten.as_slice(), cover);
    let aborts = all_covered(l.abort_unhandled.as_slice(), cover);
    let moves = all_covered(m.use_after_move.as_slice(), cover);
    let multi = all_covered(m.live_across_multi.as_slice(), cover);
    let ok = linear && aborts && moves && multi;
    proof {
        if ok {
            assert forall|v: int, n: int| !spec_covered(cover@, n) implies #[trigger] spec_rest_ok(f, v, n) by {
                assert(!crate::flows::spec_has(l.unconsumed@, v, n));
                assert(!crate::flows::spec_has(l.overwritten@, v, n));
                assert(!crate::flows::spec_has(l.abort_unhandled@, v, n));
                assert(!crate::flows::spec_has(m.use_after_move@, v, n));
                assert(!crate::flows::spec_has(m.live_across_multi@, v, n));
            };
        }
    };
    ok
}

} // verus!
