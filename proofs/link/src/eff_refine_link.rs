//! # L4-glue. Translation validation of the effects mirror
//!
//! Track P, "Effects glue validation as built" (`docs/plan/core-ir.md` 6).
//! The glue `weft_sema::factgen::eff_embed` builds the effects mirror of a
//! body from the facts. No proof shows that the glue is correct. So the
//! checker runs the verified check `eff_refine::eff_refines` on each mirror
//! against the facts mirror of the flow analyses (`FlowFacts`), the facts
//! on which the checker computes W0601, W0602 and W0501.
//!
//! This file proves what the check gives:
//!
//! * `thm_eff_refines_sound`: if `spec_eff_refines` holds and the mirror
//!   keeps the rules of the effects model (`spec_eff_ok`, which
//!   `eff_embed::eff_check` decides), then at each node of the body the
//!   facts have no `unconsumed` and no `overwritten` (W0601), no
//!   `abort_unhandled` (W0602, both rules), and no `use_after_move` of a
//!   continuation (W0501). These are the spec relations of `spec/weft.dl`
//!   that `flows_linear::linear_violations` and
//!   `flows_moves::moves_violations` compute exactly.
//! * `thm_eff_body_sound`: the nodes that the glue cuts from the islands
//!   (a `Copy` node, a node of an abort path) have no node in a mirror. The
//!   check `eff_refine::eff_rest` computes the errors at these nodes
//!   directly on the facts. With it, no node of the component that is in
//!   no body has one of these errors (W0501: no `use_after_move` at all).
//! * `thm_glue_effects`: with `thm_eff_sound`, if a mirror passes
//!   `eff_check` and `eff_refines`, and the component passes `eff_rest`,
//!   then (1) the facts of the checker have none of these errors in the
//!   body or in no body, and (2) no run of the embedding of
//!   the mirror in the effects model reaches an error state or gets stuck.
//! * `ex_eff_refines_not_vacuous`: a vacuity guard. A body with a live
//!   linear value passes the rules, and the mirror without the value does
//!   not.
//!
//! The proof follows the chain of mirror nodes of a node. Along a chain,
//! the rules of the model keep the state of a slot that no node takes:
//! each edge of the mirror copies the linear state, and an `Acquire` of a
//! live slot breaks a rule. So a value that the facts keep live is live at
//! the node of the chain that the check found, and the rule of that node
//! (an `Acquire`, an abort point, a call of a callee that aborts, a
//! `resume` with no continuation) fails. That contradicts `spec_eff_ok`.

use vstd::prelude::*;
use crate::eff_embed::*;
use crate::eff_refine::*;
use crate::flows::FlowFacts;
use crate::flows_linear::{
    spec_unconsumed, spec_overwritten, spec_abort_unhandled, spec_abort_live, spec_abort_task,
    spec_live_linear, spec_has_on_abort, spec_ends_linear,
};
use crate::flows_moves::{spec_use_after_move, spec_moved};
use crate::flows_multi::spec_live_across_multi;
use crate::effects::model::{State, is_trace, init, error, final_state, step};
use crate::eff_link::{embed_eff, thm_eff_sound};

verus! {

/// Along a chain, a live slot that no node before node `j` takes has the
/// same state at node `j` as at the first node.
proof fn lemma_chain_lin(p: VProg, blk: VBlock, first: int, len: int, s: nat, j: int)
    requires
        v_block_ok(p, blk),
        spec_chain_ok(blk, first, len),
        0 <= j < len,
        s < blk.nodes[first].ann.lin.len(),
        blk.nodes[first].ann.lin[s as int] is Some,
        spec_kept(blk, first, j, s),
    ensures
        s < blk.nodes[first + j].ann.lin.len(),
        blk.nodes[first + j].ann.lin[s as int] == blk.nodes[first].ann.lin[s as int],
    decreases j,
{
    assert(v_node_ok(p, blk, first));
    assert(v_node_ok(p, blk, first + j));
    if j > 0 {
        assert(spec_kept(blk, first, j - 1, s)) by {
            assert forall|i: int| 0 <= i < j - 1 implies !#[trigger] spec_removes(blk.nodes[first + i].instr, s) by {
                assert(!spec_removes(blk.nodes[first + i].instr, s));
            }
        }
        lemma_chain_lin(p, blk, first, len, s, j - 1);
        let i = first + j - 1;
        assert(i == first + (j - 1));
        let nd = blk.nodes[i];
        assert(v_node_ok(p, blk, i));
        assert(!(nd.instr is Return));
        assert(nd.succ.len() > 0 && nd.succ[0] == i + 1);
        let post = v_post(p, blk.sig, nd.ann, nd.instr);
        assert(v_flows(post, blk.nodes[nd.succ[0] as int].ann));
        assert(!spec_removes(nd.instr, s));
        assert(post.lin[s as int] == nd.ann.lin[s as int]) by {
            match nd.instr {
                VInstr::Acquire { slot, on_abort } => {
                    assert(v_instr_ok(p, blk.sig, nd.ann, nd.instr));
                    assert(slot != s);
                },
                VInstr::Consume { slot } => {},
                VInstr::Call { block, caps, moves } => {
                    assert(!moves.contains(s));
                },
                VInstr::Handle { eff, clauses, body, moves } => {
                    assert(!moves.contains(s));
                },
                _ => {},
            }
        }
    }
}

/// Along a chain, a node with no continuation to resume goes on to nodes
/// with none.
proof fn lemma_chain_k(p: VProg, blk: VBlock, first: int, len: int, j: int)
    requires
        v_block_ok(p, blk),
        spec_chain_ok(blk, first, len),
        0 <= j < len,
        !blk.nodes[first].ann.k,
    ensures
        !blk.nodes[first + j].ann.k,
    decreases j,
{
    if j > 0 {
        lemma_chain_k(p, blk, first, len, j - 1);
        let i = first + j - 1;
        assert(i == first + (j - 1));
        let nd = blk.nodes[i];
        assert(v_node_ok(p, blk, i));
        assert(!(nd.instr is Return));
        let post = v_post(p, blk.sig, nd.ann, nd.instr);
        assert(v_flows(post, blk.nodes[nd.succ[0] as int].ann));
        assert(!post.k);
    }
}

/// The facts have no error of the effects certificate for `v` at node `n`
/// of the body.
proof fn lemma_one(f: &FlowFacts, p: VProg, r: EffRefinement, v: int, n: int)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
        spec_eff_mapped(r, n),
    ensures
        !spec_unconsumed(f, v, n),
        !spec_overwritten(f, v, n),
        !spec_abort_unhandled(f, v, n),
        !(spec_cont(r, v) && spec_use_after_move(f, v, n)),
{
    assert(spec_eff_node_ok(f, p, r, n));
    let at = r.node_of@[n].unwrap();
    let b = r.frames@[at.frame as int].block as int;
    let blk = p.blocks[b];
    assert(blk == spec_blk(p, r, n));
    assert(v_block_ok(p, p.blocks[b]));
    let first = at.first as int;
    let len = at.len as int;
    assert(spec_chain_ok(blk, first, len));
    let a0 = blk.nodes[first].ann;
    assert(spec_live_ok(f, p, r, n, v));
    assert(spec_cont_ok(f, p, r, n, v));
    assert(spec_task_ok(f, p, r, n, v));
    let slot = spec_slot(r, at.frame as int, v);
    // W0601: `overwritten`.
    if spec_overwritten(f, v, n) {
        if let Some(s) = slot {
            if !at.pre@.contains(v as usize) {
                let j = choose|j: int|
                    0 <= j < len && #[trigger] spec_is_acquire(blk.nodes[first + j].instr, s as nat) && spec_kept(
                        blk,
                        first,
                        j,
                        s as nat,
                    );
                lemma_chain_lin(p, blk, first, len, s as nat, j);
                assert(v_node_ok(p, blk, first + j));
                assert(v_instr_ok(p, blk.sig, blk.nodes[first + j].ann, blk.nodes[first + j].instr));
            }
        }
    }
    // W0602: a live value at an abort. The rule needs that no local handler
    // spares `v` at `n` (`spared_at`: each handler that `n` suspends to is
    // local, and `v` lives outside its handled body, so the abort does not
    // reach `v`). So the validation asks for an abort point only for a value
    // that is not spared (`spec_live_ok`), and that is the case here.
    if spec_abort_live(f, v, n) {
        assert(!crate::flows::spec_spared_at(f, v, n));
        if let Some(s) = slot {
            if !at.pre@.contains(v as usize) {
                let s = s as nat;
                assert(a0.lin[s as int] == Some(false));
                let j = choose|j: int|
                    0 <= j < len && #[trigger] spec_abort_point(p, blk.sig, blk.nodes[first + j].ann, blk.nodes[first + j].instr, s)
                        && spec_kept(blk, first, j, s);
                lemma_chain_lin(p, blk, first, len, s, j);
                let nd = blk.nodes[first + j];
                assert(v_node_ok(p, blk, first + j));
                assert(v_instr_ok(p, blk.sig, nd.ann, nd.instr));
                let post = v_post(p, blk.sig, nd.ann, nd.instr);
                match nd.instr {
                    VInstr::Call { block, caps, moves } => {
                        assert(v_call_ok(p, blk.sig, nd.ann, block, caps, moves));
                        assert(post.lin[s as int] == Some(false));
                        assert(v_all_abortable(post.lin));
                    },
                    VInstr::Resume => {
                        assert(post.lin == nd.ann.lin);
                        assert(v_all_abortable(post.lin));
                    },
                    _ => {},
                }
            }
        }
    }
    // W0602: a value that moves into a task that can lose it.
    if spec_abort_task(f, v, n) {
        let s = slot.unwrap() as nat;
        let j = choose|j: int|
            0 <= j < len && #[trigger] spec_cancel_call(p, blk.nodes[first + j].instr, s) && spec_kept(blk, first, j, s);
        lemma_chain_lin(p, blk, first, len, s, j);
        let nd = blk.nodes[first + j];
        assert(v_node_ok(p, blk, first + j));
        assert(v_instr_ok(p, blk.sig, nd.ann, nd.instr));
        match nd.instr {
            VInstr::Call { block, caps, moves } => {
                assert(v_call_ok(p, blk.sig, nd.ann, block, caps, moves));
                let m = choose|m: int| 0 <= m < moves.len() && moves[m] == s;
                let cb = p.blocks[block as int];
                assert(v_live(nd.ann.lin, moves[m]) && nd.ann.lin[moves[m] as int] == Some(cb.sig.lins[m]));
                assert(cb.sig.lins[m] == false);
                assert(v_block_ok(p, p.blocks[block as int]));
                assert(v_flows(v_entry(cb), cb.nodes[0].ann));
                assert(v_entry(cb).lin[m] == Some(false));
                assert(cb.nodes[0].ann.lin[m] == Some(false));
                assert(v_node_ok(p, cb, 0));
                assert(v_instr_ok(p, cb.sig, cb.nodes[0].ann, cb.nodes[0].instr));
                match cb.nodes[0].instr {
                    VInstr::Perform { cap, op } => {
                        assert(cb.nodes[0].ann.env == cb.sig.caps);
                        assert(v_perform_ok(p, cb.sig, cb.nodes[0].ann, cap, op));
                        assert(v_all_abortable(cb.nodes[0].ann.lin));
                    },
                    _ => {},
                }
            },
            _ => {},
        }
    }
    // W0501: a `resume` or a `capture` of a continuation after a move.
    if spec_cont(r, v) && spec_use_after_move(f, v, n) {
        assert(spec_moved(f, v, n));
        assert(!a0.k);
        let j = choose|j: int| 0 <= j < len && spec_k_use((#[trigger] blk.nodes[first + j]).instr);
        lemma_chain_k(p, blk, first, len, j);
        assert(v_node_ok(p, blk, first + j));
        assert(v_instr_ok(p, blk.sig, blk.nodes[first + j].ann, blk.nodes[first + j].instr));
    }
}

/// **Effects glue.** If the mirror holds the state of the facts
/// (`spec_eff_refines`) and keeps the rules of the effects model
/// (`spec_eff_ok`), the facts have no W0601, W0602 or (for a continuation)
/// W0501 error at a node of the body.
pub proof fn thm_eff_refines_sound(f: &FlowFacts, p: VProg, r: EffRefinement)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
    ensures
        forall|v: int, n: int| spec_eff_mapped(r, n) ==> !#[trigger] spec_unconsumed(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) ==> !#[trigger] spec_overwritten(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) ==> !#[trigger] spec_abort_unhandled(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) && spec_cont(r, v) ==> !#[trigger] spec_use_after_move(f, v, n),
{
    assert forall|v: int, n: int| spec_eff_mapped(r, n) implies !#[trigger] spec_unconsumed(f, v, n) by {
        lemma_one(f, p, r, v, n);
    }
    assert forall|v: int, n: int| spec_eff_mapped(r, n) implies !#[trigger] spec_overwritten(f, v, n) by {
        lemma_one(f, p, r, v, n);
    }
    assert forall|v: int, n: int| spec_eff_mapped(r, n) implies !#[trigger] spec_abort_unhandled(f, v, n) by {
        lemma_one(f, p, r, v, n);
    }
    assert forall|v: int, n: int| spec_eff_mapped(r, n) && spec_cont(r, v) implies !#[trigger] spec_use_after_move(
        f,
        v,
        n,
    ) by {
        lemma_one(f, p, r, v, n);
    }
}

/// **Effects glue, all nodes.** The check `eff_rest` covers the nodes in no
/// body (`spec_covered`): the nodes that the glue cuts from the islands. With
/// [`thm_eff_refines_sound`], the facts have no W0601 or W0602 error at a
/// node of the body or at a node in no body, and no W0501 error at a node
/// in no body or for a continuation at a node of the body.
pub proof fn thm_eff_body_sound(f: &FlowFacts, p: VProg, r: EffRefinement, cover: Seq<bool>)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
        spec_eff_rest(f, cover),
    ensures
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_unconsumed(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_overwritten(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_abort_unhandled(f, v, n),
        forall|v: int, n: int|
            (spec_eff_mapped(r, n) && spec_cont(r, v)) || !spec_covered(cover, n) ==> !#[trigger] spec_use_after_move(f, v, n),
        forall|v: int, n: int| !spec_covered(cover, n) ==> !#[trigger] spec_live_across_multi(f, v, n),
{
    thm_eff_refines_sound(f, p, r);
    assert forall|v: int, n: int| !spec_covered(cover, n) implies #[trigger] spec_rest_ok(f, v, n) by {};
    assert forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) implies !#[trigger] spec_unconsumed(f, v, n) by {
        if !spec_covered(cover, n) {
            assert(spec_rest_ok(f, v, n));
        }
    };
    assert forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) implies !#[trigger] spec_overwritten(f, v, n) by {
        if !spec_covered(cover, n) {
            assert(spec_rest_ok(f, v, n));
        }
    };
    assert forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) implies !#[trigger] spec_abort_unhandled(f, v, n) by {
        if !spec_covered(cover, n) {
            assert(spec_rest_ok(f, v, n));
        }
    };
    assert forall|v: int, n: int|
        (spec_eff_mapped(r, n) && spec_cont(r, v)) || !spec_covered(cover, n) implies !#[trigger] spec_use_after_move(f, v, n) by {
        if !spec_covered(cover, n) {
            assert(spec_rest_ok(f, v, n));
        }
    };
    assert forall|v: int, n: int| !spec_covered(cover, n) implies !#[trigger] spec_live_across_multi(f, v, n) by {
        assert(spec_rest_ok(f, v, n));
    };
}

/// **W0302, W0502 and W0503 on the facts.** The mirror has no affine
/// values and no closure values, and it does not compute `live_out`. So
/// the certificate checks `use_after_move` and `live_across_multi`
/// directly on the facts (`eff_refine::eff_moves`, exact). With
/// `spec_eff_moves` and `spec_eff_rest`, no node of the body and no node in
/// no body has one of these errors, for each variable. This is a check of
/// the spec rules, not a proof on the model.
pub proof fn thm_eff_moves_sound(f: &FlowFacts, r: EffRefinement, cover: Seq<bool>)
    requires
        spec_eff_moves(f, r),
        spec_eff_rest(f, cover),
    ensures
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_use_after_move(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_live_across_multi(f, v, n),
{
    assert forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) implies !#[trigger] spec_use_after_move(f, v, n) by {
        if spec_eff_mapped(r, n) {
            assert(spec_moves_ok(f, v, n));
        } else {
            assert(spec_rest_ok(f, v, n));
        }
    };
    assert forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) implies !#[trigger] spec_live_across_multi(f, v, n) by {
        if spec_eff_mapped(r, n) {
            assert(spec_moves_ok(f, v, n));
        } else {
            assert(spec_rest_ok(f, v, n));
        }
    };
}

/// The certificate of the effects rules with the glue validated: if the
/// mirror passes `eff_check` and `eff_refines`, the body passes `eff_moves`
/// and the component passes `eff_rest`, the facts of the checker have no
/// W0601, W0602, W0501, W0302, W0502 or W0503 error at a node of the body
/// or at a node in no body, and no run of the embedding of the mirror
/// reaches an error state or gets stuck. The model decides W0601, W0602
/// and W0501 (for a continuation); `eff_moves` decides W0302, W0502 and
/// W0503 on the facts.
pub proof fn thm_glue_effects(f: &FlowFacts, p: VProg, r: EffRefinement, cover: Seq<bool>, tr: Seq<State>)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
        spec_eff_rest(f, cover),
        spec_eff_moves(f, r),
        is_trace(embed_eff(p), tr),
        tr[0] == init(embed_eff(p)),
    ensures
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_unconsumed(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_overwritten(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_abort_unhandled(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_use_after_move(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_live_across_multi(f, v, n),
        forall|i: int| 0 <= i < tr.len() ==> !#[trigger] error(embed_eff(p), tr[i]),
        forall|i: int|
            #![trigger tr[i]]
            0 <= i < tr.len() ==> final_state(tr[i]) || exists|s2: State| #[trigger] step(embed_eff(p), tr[i], s2),
{
    thm_eff_body_sound(f, p, r, cover);
    thm_eff_moves_sound(f, r, cover);
    thm_eff_sound(p, tr);
}

} // verus!

verus! {

/// The mirror of the vacuity guard: `Acquire` slot 0 (with `on abort`),
/// then `Consume` it, then `return`. `held` is the state of slot 0 before
/// the `Consume`.
pub open spec fn ex_mirror(held: Option<bool>) -> VProg {
    let a = |l: Option<bool>| VAnn { env: seq![], lin: seq![l], k: false };
    VProg {
        effs: seq![],
        blocks: seq![
            VBlock {
                sig: VSig { caps: seq![], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                nslots: 1,
                nodes: seq![
                    VNode { instr: VInstr::Acquire { slot: 0, on_abort: true }, succ: seq![1], ann: a(None) },
                    VNode { instr: VInstr::Consume { slot: 0 }, succ: seq![2], ann: a(held) },
                    VNode { instr: VInstr::Return, succ: seq![], ann: a(None) },
                ],
            },
        ],
        main: 0,
    }
}

/// Vacuity guard: the facts of `let x = acquire(); consume(x)` (node 0
/// binds the linear `x`, node 1 moves it) and the mirror with `x` live in
/// slot 0 before the `Consume` pass the rules of `spec_eff_refines`, and
/// `x` is live at node 1 (`live_linear`). The mirror that forgets the value
/// there does not pass them.
pub fn ex_eff_refines_not_vacuous() {
    use crate::flows::*;
    let mut cfg_edge: Vec<(usize, usize)> = Vec::new();
    cfg_edge.push((0, 1));
    let mut rebound_at: Vec<(usize, usize)> = Vec::new();
    rebound_at.push((0, 0));
    let mut moved_at: Vec<(usize, usize)> = Vec::new();
    moved_at.push((0, 1));
    let mut uses: Vec<(usize, usize)> = Vec::new();
    uses.push((0, 1));
    let mut linear: Vec<bool> = Vec::new();
    linear.push(true);
    let mut has_on_abort: Vec<bool> = Vec::new();
    has_on_abort.push(true);
    let mut once: Vec<bool> = Vec::new();
    once.push(true);
    let mut immovable: Vec<bool> = Vec::new();
    immovable.push(false);
    let mut may_abort: Vec<bool> = Vec::new();
    may_abort.push(false);
    may_abort.push(false);
    let mut multi_at: Vec<bool> = Vec::new();
    multi_at.push(false);
    multi_at.push(false);
    let f = FlowFacts {
        nodes: 2,
        vars: 1,
        tasks: 0,
        cfg_edge,
        uses,
        rebound_at,
        moved_at,
        unset_at: Vec::new(),
        scope_end: Vec::new(),
        overwrites: Vec::new(),
        empty_at: Vec::new(),
        unwound_at: Vec::new(),
        rest_linear: Vec::new(),
        renews_at: Vec::new(),
        spared_at: Vec::new(),
        linear,
        has_on_abort,
        once,
        immovable,
        may_abort,
        multi_at,
        performs_at: Vec::new(),
        performs_once_at: Vec::new(),
        resumes_at: Vec::new(),
        clause_multi: Vec::new(),
        body_multi: Vec::new(),
        spawned_at: Vec::new(),
        captures: Vec::new(),
        places: Vec::new(),
        owner: Vec::new(),
        points_into: Vec::new(),
        call_arg: Vec::new(),
    };
    let mut node_of: Vec<Option<EffAt>> = Vec::new();
    node_of.push(Some(EffAt { frame: 0, first: 0, len: 1, pre: Vec::new() }));
    node_of.push(Some(EffAt { frame: 0, first: 1, len: 2, pre: Vec::new() }));
    let mut slot_of: Vec<Option<usize>> = Vec::new();
    slot_of.push(Some(0));
    let mut frames: Vec<EffFrame> = Vec::new();
    frames.push(EffFrame { block: 0, slot_of });
    let r = EffRefinement { node_of, frames, cont: Vec::new() };
    proof {
        let good = ex_mirror(Some(true));
        let bad = ex_mirror(None);
        // No node has a predecessor but node 1: `{1}` is closed, so
        // nothing is live at node 0.
        let one = Set::<int>::empty().insert(1);
        assert forall|v: int| #[trigger] crate::flows_linear::spec_live_linear_closed(&f, v, one) by {
            assert forall|p: int, q: int| #[trigger] spec_cfg_edge(&f, p, q) implies q == 1 by {
                let i = choose|i: int| 0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                    && f.cfg_edge@[i].1 as int == q;
                assert(f.cfg_edge@[i] == (0usize, 1usize));
            }
        }
        assert forall|v: int| !#[trigger] spec_live_linear(&f, v, 0) by {
            assert(crate::flows_linear::spec_live_linear_closed(&f, v, one));
        }
        // Nothing is moved: node 1 moves `x`, but it has no successor.
        assert forall|v: int, q: int| !#[trigger] crate::flows_moves::spec_moved(&f, v, q) by {
            let e = Set::<int>::empty();
            assert forall|p: int, q2: int|
                crate::flows_moves::spec_move_gen(&f, v, p) && #[trigger] spec_cfg_edge(&f, p, q2) implies e.contains(q2) by {
                let i = choose|i: int| 0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                    && f.cfg_edge@[i].1 as int == q2;
                let k = choose|k: int| 0 <= k < f.moved_at@.len() && (#[trigger] f.moved_at@[k]).0 as int == v
                    && f.moved_at@[k].1 as int == p;
            }
            assert(crate::flows_moves::spec_moved_closed(&f, v, e));
        }
        // `x` is live at node 1: node 0 gives it a value.
        assert(f.rebound_at@[0] == (0usize, 0usize));
        assert(f.cfg_edge@[0] == (0usize, 1usize));
        assert(spec_rebound_at(&f, 0, 0));
        assert(spec_cfg_edge(&f, 0, 1));
        assert(!spec_has(f.empty_at@, 0, 0));
        assert(crate::flows_linear::spec_linear(&f, 0));
        assert(spec_live_linear(&f, 0, 1));
        // The other variables are not linear.
        assert forall|v: int, q: int| v != 0 implies !#[trigger] spec_live_linear(&f, v, q) by {
            assert(!crate::flows_linear::spec_linear(&f, v));
            crate::flows_linear::lemma_no_live(&f, v);
        }
        assert forall|n: int, v: int| 0 <= n < 2 implies #[trigger] spec_task_ok(&f, good, r, n, v) by {
            assert(!spec_abort_task(&f, v, n));
        }
        assert forall|n: int, v: int| 0 <= n < 2 implies #[trigger] spec_cont_ok(&f, good, r, n, v) by {
            assert(!spec_cont(r, v));
        }
        assert forall|n: int, v: int| 0 <= n < 2 implies #[trigger] spec_live_ok(&f, good, r, n, v) by {
            if n == 1 && v == 0 {
                assert(spec_slot(r, 0, 0) == Some(0usize));
                assert(!spec_has(f.scope_end@, 0, 1));
                assert(!spec_rebound_at(&f, 0, 1)) by {
                    if spec_rebound_at(&f, 0, 1) {
                        let i = choose|i: int| 0 <= i < f.rebound_at@.len() && (#[trigger] f.rebound_at@[i]).0 as int == 0
                            && f.rebound_at@[i].1 as int == 1;
                        assert(f.rebound_at@[i] == (0usize, 0usize));
                    }
                }
                assert(!spec_has(f.overwrites@, 0, 1));
                assert(!spec_flag(f.may_abort@, 1));
                assert(spec_has_on_abort(&f, 0));
            }
        }
        assert forall|n: int| #[trigger] spec_eff_mapped(r, n) implies spec_eff_node_ok(&f, good, r, n) by {
            assert(spec_blk(good, r, n) == good.blocks[0]);
            assert(spec_chain_ok(good.blocks[0], r.node_of@[n].unwrap().first as int, r.node_of@[n].unwrap().len as int));
            assert forall|v: int| #[trigger] spec_live_ok(&f, good, r, n, v) by {
                assert(spec_live_ok(&f, good, r, n, v));
            }
            assert forall|v: int| #[trigger] spec_cont_ok(&f, good, r, n, v) by {
                assert(spec_cont_ok(&f, good, r, n, v));
            }
            assert forall|v: int| #[trigger] spec_task_ok(&f, good, r, n, v) by {
                assert(spec_task_ok(&f, good, r, n, v));
            }
            assert forall|v: int| #[trigger] spec_lin_copy_ok(&f, good, r, n, v) by {
                assert(!spec_flag(f.multi_at@, n));
                assert(!crate::flows_multi::spec_multi_at(&f, n));
            }
            assert forall|v: int| #[trigger] spec_lin_use_ok(&f, good, r, n, v) by {
                if v == 0 && n == 1 {
                    let blk = good.blocks[0];
                    assert(spec_removes(blk.nodes[1int + 0int].instr, 0));
                    assert(blk.nodes[1int + 0int].ann.lin[0] == blk.nodes[1].ann.lin[0]);
                    assert(spec_lin_use_at(blk, 1, 2, 0));
                    assert(!crate::flows_moves::spec_moved(&f, 0, 1));
                } else if v != 0 {
                    assert(!crate::flows_linear::spec_linear(&f, v));
                } else {
                    assert(!spec_uses(&f, 0, n)) by {
                        if spec_uses(&f, 0, n) {
                            let i = choose|i: int| 0 <= i < f.uses@.len() && (#[trigger] f.uses@[i]).0 as int == 0
                                && f.uses@[i].1 as int == n;
                        }
                    }
                }
            }
        }
        assert(spec_eff_refines(&f, good, r));
        // Without the value before the `Consume`, node 1 breaks the rule.
        assert(spec_eff_mapped(r, 1));
        assert(spec_slot(r, 0, 0) == Some(0usize));
        assert(spec_blk(bad, r, 1) == bad.blocks[0]);
        assert(!spec_live_ok(&f, bad, r, 1, 0));
        assert(!spec_eff_node_ok(&f, bad, r, 1));
        assert(!spec_eff_refines(&f, bad, r));
    }
}

} // verus!

verus! {

/// The facts of the vacuity guard of `eff_moves`: three nodes in a line
/// (0, 1, 2). Node 0 is a `multi` node. Variable 0 is affine: node 1 moves
/// it and node 2 uses it (W0302 at node 2). Variable 1 is a `once` value
/// that node 1 uses, so it is live out of node 0 (W0503 at node 0).
fn ex_moves_facts() -> (f: FlowFacts)
    ensures
        f.cfg_edge@ == seq![(0usize, 1usize), (1usize, 2usize)],
        f.uses@ == seq![(0usize, 2usize), (1usize, 1usize)],
        f.moved_at@ == seq![(0usize, 1usize)],
        f.once@ == seq![false, true],
        f.multi_at@ == seq![true, false, false],
        f.spared_at@.len() == 0,
        f.renews_at@.len() == 0,
        f.performs_at@.len() == 0,
        f.resumes_at@.len() == 0,
{
    let mut cfg_edge: Vec<(usize, usize)> = Vec::new();
    cfg_edge.push((0, 1));
    cfg_edge.push((1, 2));
    let mut uses: Vec<(usize, usize)> = Vec::new();
    uses.push((0, 2));
    uses.push((1, 1));
    let mut moved_at: Vec<(usize, usize)> = Vec::new();
    moved_at.push((0, 1));
    let mut once: Vec<bool> = Vec::new();
    once.push(false);
    once.push(true);
    let mut multi_at: Vec<bool> = Vec::new();
    multi_at.push(true);
    multi_at.push(false);
    multi_at.push(false);
    let mut flags: Vec<bool> = Vec::new();
    flags.push(false);
    flags.push(false);
    let mut nodes3: Vec<bool> = Vec::new();
    nodes3.push(false);
    nodes3.push(false);
    nodes3.push(false);
    let f = FlowFacts {
        nodes: 3,
        vars: 2,
        tasks: 0,
        cfg_edge,
        uses,
        rebound_at: Vec::new(),
        moved_at,
        unset_at: Vec::new(),
        scope_end: Vec::new(),
        overwrites: Vec::new(),
        empty_at: Vec::new(),
        unwound_at: Vec::new(),
        rest_linear: Vec::new(),
        renews_at: Vec::new(),
        spared_at: Vec::new(),
        linear: flags.clone(),
        has_on_abort: flags.clone(),
        once,
        immovable: flags,
        may_abort: nodes3,
        multi_at,
        performs_at: Vec::new(),
        performs_once_at: Vec::new(),
        resumes_at: Vec::new(),
        clause_multi: Vec::new(),
        body_multi: Vec::new(),
        spawned_at: Vec::new(),
        captures: Vec::new(),
        places: Vec::new(),
        owner: Vec::new(),
        points_into: Vec::new(),
        call_arg: Vec::new(),
    };
    f
}

/// A map whose body is node `at` of three nodes.
fn ex_moves_map(at: usize) -> (r: EffRefinement)
    requires
        at < 3,
    ensures
        forall|n: int| #[trigger] spec_eff_mapped(r, n) == (n == at as int),
{
    let mut node_of: Vec<Option<EffAt>> = Vec::new();
    let mut i: usize = 0;
    while i < 3
        invariant
            i <= 3,
            node_of@.len() == i,
            forall|n: int| 0 <= n < i ==> (node_of@[n] is Some) == (n == at as int),
        decreases 3 - i,
    {
        if i == at {
            node_of.push(Some(EffAt { frame: 0, first: 0, len: 1, pre: Vec::new() }));
        } else {
            node_of.push(None);
        }
        i += 1;
    }
    EffRefinement { node_of, frames: Vec::new(), cont: Vec::new() }
}

/// Vacuity guard of the direct check of W0302, W0502 and W0503
/// (`spec_eff_moves`): the body of node 1 passes it, the body of node 2
/// does not (a use after move, W0302), and the body of node 0 does not (a
/// `once` value live across `multi`, W0503).
pub fn ex_eff_moves_not_vacuous() {
    use crate::flows::*;
    let f = ex_moves_facts();
    let r0 = ex_moves_map(0);
    let r1 = ex_moves_map(1);
    let r2 = ex_moves_map(2);
    proof {
        // Only variable 0 has a `moved_at` fact.
        assert forall|p: int| !#[trigger] spec_moved_at(&f, 1, p) by {
            if spec_moved_at(&f, 1, p) {
                let i = choose|i: int| 0 <= i < f.moved_at@.len() && (#[trigger] f.moved_at@[i]).0 as int == 1
                    && f.moved_at@[i].1 as int == p;
                assert(f.moved_at@[i] == (0usize, 1usize));
            }
        }
        lemma_no_moved(&f, 1);
        // Node 1 is not a `multi` node.
        assert(!crate::flows_multi::spec_multi_at(&f, 1)) by {
            assert(!spec_flag(f.multi_at@, 1));
            assert forall|c: int| !#[trigger] spec_has(f.performs_at@, 1, c) by {}
            assert forall|c: int| !#[trigger] spec_has(f.resumes_at@, 1, c) by {}
        }
        // The body of node 1 passes.
        assert forall|v: int, n: int| spec_eff_mapped(r1, n) implies #[trigger] spec_moves_ok(&f, v, n) by {
            assert(n == 1);
            if v != 1 {
                assert(!spec_uses(&f, v, 1)) by {
                    if spec_uses(&f, v, 1) {
                        let i = choose|i: int| 0 <= i < f.uses@.len() && (#[trigger] f.uses@[i]).0 as int == v
                            && f.uses@[i].1 as int == 1;
                        assert(i == 0 || i == 1);
                    }
                }
            }
            assert(!crate::flows_multi::spec_live_across_multi(&f, v, 1));
        }
        assert(spec_eff_moves(&f, r1));
        // W0302 at node 2: node 1 moves variable 0, and node 2 uses it.
        assert(f.moved_at@[0] == (0usize, 1usize));
        assert(f.cfg_edge@[1] == (1usize, 2usize));
        assert(f.uses@[0] == (0usize, 2usize));
        assert(spec_has(f.moved_at@, 0, 1));
        assert(spec_cfg_edge(&f, 1, 2));
        assert(spec_uses(&f, 0, 2));
        assert(f.renews_at@.len() == 0);
        assert(!spec_has(f.renews_at@, 0, 1));
        assert(crate::flows_moves::spec_move_gen(&f, 0, 1));
        assert forall|s: Set<int>| #[trigger] crate::flows_moves::spec_moved_closed(&f, 0, s) implies s.contains(2) by {
            assert(crate::flows_moves::spec_move_gen(&f, 0, 1) && spec_cfg_edge(&f, 1, 2));
        }
        assert(crate::flows_moves::spec_moved(&f, 0, 2));
        assert(crate::flows_moves::spec_use_after_move(&f, 0, 2));
        assert(spec_eff_mapped(r2, 2));
        assert(!spec_moves_ok(&f, 0, 2));
        assert(!spec_eff_moves(&f, r2));
        // W0503 at node 0: variable 1 is `once`, and node 1 uses it.
        assert(f.cfg_edge@[0] == (0usize, 1usize));
        assert(f.uses@[1] == (1usize, 1usize));
        assert(spec_cfg_edge(&f, 0, 1));
        assert(spec_uses(&f, 1, 1));
        assert forall|si: Set<int>, so: Set<int>| #[trigger] crate::flows_multi::spec_live_closed(&f, 1, si, so) implies so.contains(0) by {
            assert(si.contains(1));
            assert(spec_cfg_edge(&f, 0, 1) && si.contains(1));
        }
        assert(crate::flows_multi::spec_live_out(&f, 1, 0));
        assert(spec_flag(f.multi_at@, 0));
        assert(crate::flows_multi::spec_multi_at(&f, 0));
        assert(spec_flag(f.once@, 1));
        assert(crate::flows_multi::spec_once_var(&f, 1));
        assert(!spec_spared_at(&f, 1, 0));
        assert(crate::flows_multi::spec_lam_once(&f, 1, 0));
        assert(crate::flows_multi::spec_live_across_multi(&f, 1, 0));
        assert(spec_eff_mapped(r0, 0));
        assert(!spec_moves_ok(&f, 1, 0));
        assert(!spec_eff_moves(&f, r0));
    }
}

} // verus!
