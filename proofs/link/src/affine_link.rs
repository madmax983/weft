//! # L4-tokens. W0302, W0502 and W0503 on the effects model
//!
//! Track P, "W0302, W0502 and W0503 on the effects model as built" and
//! "W0302, W0502 and W0503 of the other values on the effects model as
//! built" (`docs/plan/core-ir.md` 6). The glue gives an affine value and a
//! `once` value (not linear, not a continuation) a slot of the mirror: a
//! token (`proofs/effects/src/affine.rs` has the encoding). The translation
//! validation (`eff_refine::spec_tok_ok`) checks three rules for each
//! token at each node of the body: the state of the slot at the first node
//! of the chain is `spec_tok` (the value is live and not moved), a use of
//! the value is a `Consume` of the slot with that state, and at a `multi`
//! node a suspension point that can copy the frame holds the slot exactly
//! when the frame holds the value across the node (`spec_held`: the value
//! is live after the node, or a live reference or an argument of the node
//! points into it). For a linear value with a slot, `spec_lin_use_ok`
//! checks that a use has a node that takes the value out of the slot with
//! the state of the first node, and that a live slot there means that the
//! value is not moved.
//!
//! This file proves what these rules give with the rules of the model:
//!
//! * `thm_tok_use_sound`: no `use_after_move` (W0302, W0502) of a variable
//!   with a token at a node of the body. A use is a `Consume`, which needs
//!   a live slot; the slot is live only when the value is not moved.
//! * `thm_tok_copy_sound`: no `live_across_multi` (W0503, all three rules)
//!   of a variable with a token, or of a linear value with a slot
//!   (`spec_lin_copy_ok`), at a node of the body. Each rule gives
//!   `spec_held`, so the slot is live at the copy, and the multi rule of the
//!   model fails. There is no hypothesis on the moves of the variable, and
//!   the node can give it a new value.
//! * `thm_lin_use_sound`: no `use_after_move` (W0302, W0502) of a linear
//!   value with a slot of the frame of the node.
//! * `thm_eff_moves_model`: with the check of the other pairs on the facts
//!   (`spec_eff_moves_rest`), no `use_after_move` and no
//!   `live_across_multi` at a node of the body (`spec_eff_moves`).
//! * `thm_glue_tokens`: with `thm_glue_effects`, the facts of the checker
//!   have no effects error at a node of the body or at a node in no body,
//!   and in each run of the embedding of the mirror, each `Consume` (a use,
//!   a move, a run or a drop of a token, or a use or a consume of a linear
//!   value) finds a live value in its slot.
//! * The vacuity guards `ex_tok_not_vacuous`, `ex_lin_use_not_vacuous` and
//!   `ex_held_not_vacuous`.

use vstd::prelude::*;
use crate::eff_embed::*;
use crate::eff_refine::*;
use crate::flows::FlowFacts;
use crate::flows_linear::{spec_unconsumed, spec_overwritten, spec_abort_unhandled};
use crate::flows_moves::{spec_use_after_move, spec_moved, spec_moved_closed};
use crate::flows_multi::{
    spec_live_out, spec_live_closed, spec_live_across_multi, spec_lam_ref, spec_lam_arg, spec_inside, spec_once_var,
    spec_multi_at,
};
use crate::effects::model::{State, is_trace, init, at_instr, instr_at, tf, slot_live, err_use_moved, err_consumed_twice, error};
use crate::eff_link::{embed_eff, thm_eff_sound};
use crate::eff_refine_link::{thm_glue_effects, thm_eff_refines_sound};

verus! {

/// The rules of the token of `v` at node `n`, and the rules of the mirror
/// at each node of the chain of `n`.
proof fn lemma_tok_rules(f: &FlowFacts, p: VProg, r: EffRefinement, n: int, v: int, j: int)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
        spec_eff_mapped(r, n),
        0 <= j < r.node_of@[n].unwrap().len,
    ensures
        spec_tok_ok(f, p, r, n, v),
        r.frames@[r.node_of@[n].unwrap().frame as int].block < p.blocks.len(),
        spec_blk(p, r, n) == p.blocks[r.frames@[r.node_of@[n].unwrap().frame as int].block as int],
        v_node_ok(p, spec_blk(p, r, n), r.node_of@[n].unwrap().first + j),
        r.node_of@[n].unwrap().first < spec_blk(p, r, n).nodes.len(),
{
    assert(spec_eff_node_ok(f, p, r, n));
    let at = r.node_of@[n].unwrap();
    let b = r.frames@[at.frame as int].block as int;
    assert(v_block_ok(p, p.blocks[b]));
    assert(spec_chain_ok(spec_blk(p, r, n), at.first as int, at.len as int));
    assert(v_node_ok(p, p.blocks[b], at.first + j));
}

/// **W0302 and W0502 on the model.** If the mirror holds the state of the
/// facts (`spec_eff_refines`) and keeps the rules of the effects model
/// (`spec_eff_ok`), no variable with a token at a node of the body has a
/// `use_after_move` there.
pub proof fn thm_tok_use_sound(f: &FlowFacts, p: VProg, r: EffRefinement)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
    ensures
        forall|v: int, n: int|
            spec_eff_mapped(r, n) && spec_token(f, r, r.node_of@[n].unwrap().frame as int, v)
                ==> !#[trigger] spec_use_after_move(f, v, n),
{
    assert forall|v: int, n: int|
        spec_eff_mapped(r, n) && spec_token(f, r, r.node_of@[n].unwrap().frame as int, v)
            implies !#[trigger] spec_use_after_move(f, v, n) by {
        if spec_use_after_move(f, v, n) {
            let at = r.node_of@[n].unwrap();
            let blk = spec_blk(p, r, n);
            let s = spec_slot(r, at.frame as int, v).unwrap();
            assert(spec_eff_node_ok(f, p, r, n));
            assert(spec_tok_ok(f, p, r, n, v));
            assert(spec_use_at(blk, at.first as int, at.len as int, s as nat));
            let j = choose|j: int|
                0 <= j < at.len && #[trigger] spec_is_consume(blk.nodes[at.first + j].instr, s as nat)
                    && s < blk.nodes[at.first + j].ann.lin.len()
                    && blk.nodes[at.first + j].ann.lin[s as int] == blk.nodes[at.first as int].ann.lin[s as int];
            lemma_tok_rules(f, p, r, n, v, j);
            let nd = blk.nodes[at.first + j];
            assert(v_instr_ok(p, blk.sig, nd.ann, nd.instr));
            assert(nd.ann.lin[s as int] is Some);
            assert(spec_tok(f, v, n));
        }
    }
}

/// A mirror that keeps the rules of the model has no suspension point
/// that can copy the frame with slot `s` live in the chain of node `n`:
/// the multi rule needs no live linear value there.
proof fn lemma_no_live_copy(f: &FlowFacts, p: VProg, r: EffRefinement, n: int, v: int, s: nat)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
        spec_eff_mapped(r, n),
        spec_copy_at(p, spec_blk(p, r, n), r.node_of@[n].unwrap().first as int, r.node_of@[n].unwrap().len as int, s, true),
    ensures
        false,
{
    let at = r.node_of@[n].unwrap();
    let blk = spec_blk(p, r, n);
    let j = choose|j: int|
        0 <= j < at.len && #[trigger] spec_copy_point(p, blk.sig, blk.nodes[at.first + j].ann, blk.nodes[at.first + j].instr, s)
            && s < blk.nodes[at.first + j].ann.lin.len() && (blk.nodes[at.first + j].ann.lin[s as int] is Some) == true;
    lemma_tok_rules(f, p, r, n, v, j);
    let nd = blk.nodes[at.first + j];
    assert(v_instr_ok(p, blk.sig, nd.ann, nd.instr));
    let post = v_post(p, blk.sig, nd.ann, nd.instr);
    match nd.instr {
        VInstr::Call { block, caps, moves } => {
            assert(v_call_ok(p, blk.sig, nd.ann, block, caps, moves));
            assert(v_all_many(blk.sig, post));
            assert(post.lin[s as int] == nd.ann.lin[s as int]);
            assert(post.lin[s as int] is None);
        },
        VInstr::Resume => {
            assert(v_all_many(blk.sig, post));
            assert(post.lin[s as int] is None);
        },
        _ => {
            assert(false);
        },
    }
}

/// Each rule of `live_across_multi(v, n)` gives the premise of the copy
/// rules (a `once` value at a `multi` node that no local handler spares)
/// and [`spec_held`]: `v` is live after `n` (the first rule), a live
/// reference points into `v` (the second rule), or an argument of `n`
/// points into `v` (the third rule).
proof fn lemma_lam_held(f: &FlowFacts, v: int, n: int)
    requires
        spec_live_across_multi(f, v, n),
    ensures
        spec_once_var(f, v),
        spec_multi_at(f, n),
        !crate::flows::spec_spared_at(f, v, n),
        spec_held(f, v, n),
{
    if spec_lam_ref(f, v, n) {
        let (x, a) = choose|x: int, a: int|
            #[trigger] crate::flows::spec_has(f.points_into@, x, a) && spec_multi_at(f, n) && spec_live_out(f, x, n)
                && spec_inside(f, a, v) && !crate::flows::spec_spared_at(f, v, n);
        assert(spec_ref_held(f, v, n));
    } else if spec_lam_arg(f, v, n) {
        let a = choose|a: int|
            #[trigger] crate::flows::spec_has(f.call_arg@, n, a) && spec_multi_at(f, n) && spec_inside(f, a, v)
                && !crate::flows::spec_spared_at(f, v, n);
        assert(spec_arg_held(f, v, n));
    }
}

/// **W0503 on the model.** With `thm_tok_use_sound`'s hypotheses, no
/// node `n` of the body has a `live_across_multi` of `v` (W0503, all three
/// rules) if `v` has a token in the frame of `n` or is a linear value with
/// a slot there (`spec_lin_slot`). Each rule gives the premise of the copy
/// rule and [`spec_held`] (`lemma_lam_held`). Then the slot is live at a
/// suspension point that can copy the frame, and the multi rule of the
/// model fails (`lemma_no_live_copy`). The theorem needs no hypothesis on
/// the moves of `v` and holds also at a node that gives `v` a new value.
pub proof fn thm_tok_copy_sound(f: &FlowFacts, p: VProg, r: EffRefinement)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
    ensures
        forall|v: int, n: int|
            spec_eff_mapped(r, n) && spec_lam_on_model(f, r, v, n) ==> !#[trigger] spec_live_across_multi(f, v, n),
{
    assert forall|v: int, n: int|
        spec_eff_mapped(r, n) && spec_lam_on_model(f, r, v, n) implies !#[trigger] spec_live_across_multi(f, v, n) by {
        if spec_live_across_multi(f, v, n) {
            lemma_lam_held(f, v, n);
            let at = r.node_of@[n].unwrap();
            let s = spec_slot(r, at.frame as int, v).unwrap();
            assert(spec_eff_node_ok(f, p, r, n));
            if spec_token(f, r, at.frame as int, v) {
                assert(spec_tok_ok(f, p, r, n, v));
            } else {
                assert(spec_lin_copy_ok(f, p, r, n, v));
            }
            lemma_no_live_copy(f, p, r, n, v, s as nat);
        }
    }
}

/// **W0302 and W0502 of a linear value on the model.** With
/// `thm_tok_use_sound`'s hypotheses, no node `n` of the body has a
/// `use_after_move` of a linear value `v` with a slot in the frame of `n`
/// that no abort path makes live into `n` (`spec_lin_slot`). A use of a
/// moved value gives the premise of `spec_lin_use_ok`, so the chain has a
/// node that takes the value out of the slot with the state of the first
/// node. The model needs a live slot there, and a live slot at the first
/// node means that `v` is not moved.
pub proof fn thm_lin_use_sound(f: &FlowFacts, p: VProg, r: EffRefinement)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
    ensures
        forall|v: int, n: int|
            spec_eff_mapped(r, n) && spec_lin_slot(f, r, r.node_of@[n].unwrap(), v)
                ==> !#[trigger] spec_use_after_move(f, v, n),
{
    assert forall|v: int, n: int|
        spec_eff_mapped(r, n) && spec_lin_slot(f, r, r.node_of@[n].unwrap(), v)
            implies !#[trigger] spec_use_after_move(f, v, n) by {
        if spec_use_after_move(f, v, n) {
            let at = r.node_of@[n].unwrap();
            let blk = spec_blk(p, r, n);
            let s = spec_slot(r, at.frame as int, v).unwrap();
            assert(spec_eff_node_ok(f, p, r, n));
            assert(spec_lin_use_ok(f, p, r, n, v));
            assert(spec_lin_use_at(blk, at.first as int, at.len as int, s as nat));
            let j = choose|j: int|
                0 <= j < at.len && #[trigger] spec_removes(blk.nodes[at.first + j].instr, s as nat)
                    && s < blk.nodes[at.first + j].ann.lin.len()
                    && blk.nodes[at.first + j].ann.lin[s as int] == blk.nodes[at.first as int].ann.lin[s as int];
            lemma_tok_rules(f, p, r, n, v, j);
            let nd = blk.nodes[at.first + j];
            assert(v_instr_ok(p, blk.sig, nd.ann, nd.instr));
            match nd.instr {
                VInstr::Consume { slot } => {
                    assert(v_live(nd.ann.lin, s as nat));
                },
                VInstr::Call { block, caps, moves } => {
                    assert(v_call_ok(p, blk.sig, nd.ann, block, caps, moves));
                    let i = choose|i: int| 0 <= i < moves.len() && moves[i] == s as nat;
                    assert(v_live(nd.ann.lin, moves[i]));
                },
                VInstr::Handle { eff, clauses, body, moves } => {
                    assert(v_handle_ok(p, blk.sig, nd.ann, eff, clauses, body, moves));
                    let i = choose|i: int| 0 <= i < moves.len() && moves[i] == s as nat;
                    assert(v_live(nd.ann.lin, moves[i]));
                },
                _ => {
                    assert(false);
                },
            }
            assert(blk.nodes[at.first as int].ann.lin[s as int] is Some);
        }
    }
}

/// **W0302, W0502 and W0503 on the model, with the part on the facts.**
/// If the mirror holds the state of the facts and keeps the rules of the
/// model, the check of the facts `spec_eff_moves_rest` (the pairs that the
/// model does not decide) gives `spec_eff_moves`: no `use_after_move` and
/// no `live_across_multi` at a node of the body, for each variable. The
/// model decides `use_after_move` of a token (`thm_tok_use_sound`), of a
/// continuation (`thm_eff_refines_sound`) and of a linear value with a slot
/// (`thm_lin_use_sound`), and `live_across_multi` of a token or of a linear
/// value with a slot (`thm_tok_copy_sound`).
pub proof fn thm_eff_moves_model(f: &FlowFacts, p: VProg, r: EffRefinement)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
        spec_eff_moves_rest(f, r),
    ensures
        spec_eff_moves(f, r),
{
    thm_tok_use_sound(f, p, r);
    thm_tok_copy_sound(f, p, r);
    thm_lin_use_sound(f, p, r);
    thm_eff_refines_sound(f, p, r);
    assert forall|v: int, n: int| spec_eff_mapped(r, n) implies #[trigger] spec_moves_ok(f, v, n) by {
        assert(spec_moves_rest_ok(f, r, v, n));
        if spec_uam_on_model(f, r, v, n) {
            let at = r.node_of@[n].unwrap();
            if spec_token(f, r, at.frame as int, v) {
                assert(!spec_use_after_move(f, v, n));
            } else if spec_cont(r, v) {
                assert(!spec_use_after_move(f, v, n));
            } else {
                assert(spec_lin_slot(f, r, at, v));
                assert(!spec_use_after_move(f, v, n));
            }
        }
    }
}

/// **W0302, W0502 and W0503 on the model, with the certificate.** With the
/// hypotheses of `thm_glue_effects`, but `spec_eff_moves_rest` (the pairs
/// that the model does not decide) in place of `spec_eff_moves`: the facts
/// of the checker have no W0601, W0602, W0501, W0302, W0502 or W0503
/// error at a node of the body or at a node in no body, and in each run of
/// the embedding of the mirror, each `Consume` (a use, a move, a run or a
/// drop of a token, or a use or a consume of a linear value) finds a live
/// value in its slot.
pub proof fn thm_glue_tokens(f: &FlowFacts, p: VProg, r: EffRefinement, cover: Seq<bool>, tr: Seq<State>)
    requires
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
        spec_eff_rest(f, cover),
        spec_eff_moves_rest(f, r),
        is_trace(embed_eff(p), tr),
        tr[0] == init(embed_eff(p)),
    ensures
        spec_eff_moves(f, r),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_unconsumed(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_overwritten(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_abort_unhandled(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_use_after_move(f, v, n),
        forall|v: int, n: int| spec_eff_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_live_across_multi(f, v, n),
        forall|i: int|
            0 <= i < tr.len() && at_instr(embed_eff(p), #[trigger] tr[i]) && instr_at(embed_eff(p), tf(tr[i])) is Consume
                ==> slot_live(tr[i], tf(tr[i]), instr_at(embed_eff(p), tf(tr[i]))->Consume_slot),
{
    thm_eff_moves_model(f, p, r);
    thm_glue_effects(f, p, r, cover, tr);
    thm_eff_sound(p, tr);
    assert forall|i: int|
        0 <= i < tr.len() && at_instr(embed_eff(p), #[trigger] tr[i]) && instr_at(embed_eff(p), tf(tr[i])) is Consume
            implies slot_live(tr[i], tf(tr[i]), instr_at(embed_eff(p), tf(tr[i]))->Consume_slot) by {
        assert(!error(embed_eff(p), tr[i]));
        assert(!err_use_moved(embed_eff(p), tr[i]));
        assert(!err_consumed_twice(embed_eff(p), tr[i]));
    }
}

/// Vacuity guard of the token rules: the facts of `let x = make(); move x`
/// for an affine `x` (node 0 gives `x` a value, node 1 uses and moves it)
/// and the mirror `acquire x ; consume x ; return` with the token of `x`
/// live before the `Consume` pass `spec_eff_refines`, and the rules of the
/// token hold for a variable with a token. The mirror without the token
/// there does not pass them.
pub fn ex_tok_not_vacuous() {
    use crate::flows::*;
    let mut cfg_edge: Vec<(usize, usize)> = Vec::new();
    cfg_edge.push((0, 1));
    let mut rebound_at: Vec<(usize, usize)> = Vec::new();
    rebound_at.push((0, 0));
    let mut moved_at: Vec<(usize, usize)> = Vec::new();
    moved_at.push((0, 1));
    let mut uses: Vec<(usize, usize)> = Vec::new();
    uses.push((0, 1));
    let mut flag: Vec<bool> = Vec::new();
    flag.push(false);
    let mut two: Vec<bool> = Vec::new();
    two.push(false);
    two.push(false);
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
        linear: flag.clone(),
        has_on_abort: flag.clone(),
        once: flag.clone(),
        immovable: flag,
        may_abort: two.clone(),
        multi_at: two,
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
        let good = crate::eff_refine_link::ex_mirror(Some(true));
        let bad = crate::eff_refine_link::ex_mirror(None);
        assert(f.cfg_edge@[0] == (0usize, 1usize));
        assert(f.rebound_at@[0] == (0usize, 0usize));
        assert(f.uses@[0] == (0usize, 1usize));
        assert(f.moved_at@[0] == (0usize, 1usize));
        // Nothing is moved: node 1 moves `x`, but it has no successor.
        assert forall|v: int, q: int| !#[trigger] spec_moved(&f, v, q) by {
            let e = Set::<int>::empty();
            assert forall|p: int, q2: int|
                crate::flows_moves::spec_move_gen(&f, v, p) && #[trigger] spec_cfg_edge(&f, p, q2) implies e.contains(q2) by {
                let i = choose|i: int| 0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                    && f.cfg_edge@[i].1 as int == q2;
                let k = choose|k: int| 0 <= k < f.moved_at@.len() && (#[trigger] f.moved_at@[k]).0 as int == v
                    && f.moved_at@[k].1 as int == p;
            }
            assert(spec_moved_closed(&f, v, e));
        }
        assert(spec_rebound_at(&f, 0, 0));
        assert(spec_uses(&f, 0, 1));
        assert(!spec_uses(&f, 0, 0)) by {
            if spec_uses(&f, 0, 0) {
                let i = choose|i: int| 0 <= i < f.uses@.len() && (#[trigger] f.uses@[i]).0 as int == 0
                    && f.uses@[i].1 as int == 0;
            }
        }
        assert(!crate::flows_linear::spec_linear(&f, 0));
        assert(spec_slot(r, 0, 0) == Some(0usize));
        assert(!spec_cont(r, 0));
        assert(spec_token(&f, r, 0, 0));
        assert(!spec_tok(&f, 0, 0));
        assert(spec_tok(&f, 0, 1));
        assert(!crate::flows_multi::spec_once_var(&f, 0));
        assert forall|v: int, q: int| !#[trigger] crate::flows_linear::spec_live_linear(&f, v, q) by {
            assert(!crate::flows_linear::spec_linear(&f, v));
            crate::flows_linear::lemma_no_live(&f, v);
        }
        assert forall|n: int| #[trigger] spec_eff_mapped(r, n) implies spec_eff_node_ok(&f, good, r, n) by {
            assert(spec_blk(good, r, n) == good.blocks[0]);
            assert(spec_chain_ok(good.blocks[0], r.node_of@[n].unwrap().first as int, r.node_of@[n].unwrap().len as int));
            assert forall|v: int| #[trigger] spec_live_ok(&f, good, r, n, v) by {}
            assert forall|v: int| #[trigger] spec_cont_ok(&f, good, r, n, v) by {
                assert(!spec_cont(r, v));
            }
            assert forall|v: int| #[trigger] spec_task_ok(&f, good, r, n, v) by {
                assert(!crate::flows_linear::spec_abort_task(&f, v, n));
            }
            assert forall|v: int| #[trigger] spec_lin_copy_ok(&f, good, r, n, v) by {
                assert(!spec_flag(f.multi_at@, n));
                assert(!crate::flows_multi::spec_multi_at(&f, n));
            }
            assert forall|v: int| #[trigger] spec_lin_use_ok(&f, good, r, n, v) by {
                assert(!crate::flows_linear::spec_linear(&f, v));
            }
            assert forall|v: int| #[trigger] spec_tok_ok(&f, good, r, n, v) by {
                if v == 0 && n == 1 {
                    let blk = good.blocks[0];
                    assert(spec_is_consume(blk.nodes[1int + 0int].instr, 0));
                    assert(0 < blk.nodes[1int + 0int].ann.lin.len());
                    assert(blk.nodes[1int + 0int].ann.lin[0] == blk.nodes[1].ann.lin[0]);
                    assert(spec_use_at(blk, 1, 2, 0));
                }
            }
        }
        assert(spec_eff_refines(&f, good, r));
        // Without the token before the `Consume`, node 1 breaks the rule.
        assert(spec_eff_mapped(r, 1));
        assert(spec_blk(bad, r, 1) == bad.blocks[0]);
        assert(!spec_tok_ok(&f, bad, r, 1, 0));
        assert(!spec_eff_node_ok(&f, bad, r, 1));
        assert(!spec_eff_refines(&f, bad, r));
    }
}

/// The mirror of `ex_lin_use_not_vacuous`: `acquire x ; consume x ;`
/// then the chain of node 2: `consume x` (the use of node 2) if `tail`,
/// else `acquire x` (no use); then `return`.
pub open spec fn ex_lin_mirror(tail: bool) -> VProg {
    let a = |l: Option<bool>| VAnn { env: seq![], lin: seq![l], k: false };
    let end = VNode { instr: VInstr::Return, succ: seq![], ann: a(None) };
    VProg {
        effs: seq![],
        blocks: seq![
            VBlock {
                sig: VSig { caps: seq![], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false },
                nslots: 1,
                nodes: if tail {
                    seq![
                        VNode { instr: VInstr::Acquire { slot: 0, on_abort: true }, succ: seq![1], ann: a(None) },
                        VNode { instr: VInstr::Consume { slot: 0 }, succ: seq![2], ann: a(Some(true)) },
                        VNode { instr: VInstr::Consume { slot: 0 }, succ: seq![3], ann: a(None) },
                        end,
                    ]
                } else {
                    seq![
                        VNode { instr: VInstr::Acquire { slot: 0, on_abort: true }, succ: seq![1], ann: a(None) },
                        VNode { instr: VInstr::Consume { slot: 0 }, succ: seq![2], ann: a(Some(true)) },
                        VNode { instr: VInstr::Acquire { slot: 0, on_abort: true }, succ: seq![3], ann: a(None) },
                        end,
                    ]
                },
            },
        ],
        main: 0,
    }
}

/// Vacuity guard of the rule of the linear uses (`spec_lin_use_ok`): the
/// facts of `let x = begin(); rollback(x); rollback(x)` for a linear `x`
/// (node 0 gives `x` a value, nodes 1 and 2 use and move it: W0302 at node
/// 2). The mirror with the use of node 2 (a `Consume` of the empty slot)
/// passes `spec_eff_refines`, and the model rejects it (`spec_eff_ok`
/// fails at that `Consume`). The mirror with no node that takes the value
/// out of the slot at node 2 does not pass `spec_eff_refines`.
pub fn ex_lin_use_not_vacuous() {
    use crate::flows::*;
    let mut cfg_edge: Vec<(usize, usize)> = Vec::new();
    cfg_edge.push((0, 1));
    cfg_edge.push((1, 2));
    let mut rebound_at: Vec<(usize, usize)> = Vec::new();
    rebound_at.push((0, 0));
    let mut moved_at: Vec<(usize, usize)> = Vec::new();
    moved_at.push((0, 1));
    moved_at.push((0, 2));
    let mut uses: Vec<(usize, usize)> = Vec::new();
    uses.push((0, 1));
    uses.push((0, 2));
    let mut yes: Vec<bool> = Vec::new();
    yes.push(true);
    let mut no: Vec<bool> = Vec::new();
    no.push(false);
    let mut three: Vec<bool> = Vec::new();
    three.push(false);
    three.push(false);
    three.push(false);
    let f = FlowFacts {
        nodes: 3,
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
        linear: yes.clone(),
        has_on_abort: yes,
        once: no.clone(),
        immovable: no,
        may_abort: three.clone(),
        multi_at: three,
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
    node_of.push(Some(EffAt { frame: 0, first: 1, len: 1, pre: Vec::new() }));
    node_of.push(Some(EffAt { frame: 0, first: 2, len: 2, pre: Vec::new() }));
    let mut slot_of: Vec<Option<usize>> = Vec::new();
    slot_of.push(Some(0));
    let mut frames: Vec<EffFrame> = Vec::new();
    frames.push(EffFrame { block: 0, slot_of });
    let r = EffRefinement { node_of, frames, cont: Vec::new() };
    proof {
        let good = ex_lin_mirror(true);
        let bad = ex_lin_mirror(false);
        assert(f.cfg_edge@[0] == (0usize, 1usize));
        assert(f.cfg_edge@[1] == (1usize, 2usize));
        assert(f.rebound_at@[0] == (0usize, 0usize));
        assert(f.moved_at@[0] == (0usize, 1usize));
        assert(f.moved_at@[1] == (0usize, 2usize));
        assert(f.uses@[0] == (0usize, 1usize));
        assert(f.uses@[1] == (0usize, 2usize));
        assert(spec_cfg_edge(&f, 0, 1));
        assert(spec_cfg_edge(&f, 1, 2));
        assert(spec_rebound_at(&f, 0, 0));
        assert(spec_moved_at(&f, 0, 1));
        assert(spec_uses(&f, 0, 1));
        assert(spec_uses(&f, 0, 2));
        // `moved(x, _)` is `{2}`: node 1 moves `x`, and node 2 has no
        // successor.
        let two = Set::<int>::empty().insert(2);
        assert forall|p: int, q: int|
            crate::flows_moves::spec_move_gen(&f, 0, p) && #[trigger] spec_cfg_edge(&f, p, q) implies two.contains(q) by {
            let i = choose|i: int| 0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                && f.cfg_edge@[i].1 as int == q;
            let k = choose|k: int| 0 <= k < f.moved_at@.len() && (#[trigger] f.moved_at@[k]).0 as int == 0
                && f.moved_at@[k].1 as int == p;
        }
        assert forall|p: int, q: int|
            two.contains(p) && !spec_rebound_at(&f, 0, p) && #[trigger] spec_cfg_edge(&f, p, q) implies two.contains(q) by {
            let i = choose|i: int| 0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                && f.cfg_edge@[i].1 as int == q;
        }
        assert(spec_moved_closed(&f, 0, two));
        assert(!spec_moved(&f, 0, 1));
        assert(!spec_moved(&f, 0, 0));
        assert(f.renews_at@.len() == 0);
        assert(!spec_has(f.renews_at@, 0, 1));
        assert(crate::flows_moves::spec_move_gen(&f, 0, 1));
        assert forall|s: Set<int>| #[trigger] spec_moved_closed(&f, 0, s) implies s.contains(2) by {
            assert(crate::flows_moves::spec_move_gen(&f, 0, 1) && spec_cfg_edge(&f, 1, 2));
        }
        assert(spec_moved(&f, 0, 2));
        // `live_linear(x, _)` is `{1}`: node 1 ends `x`.
        let one = Set::<int>::empty().insert(1);
        assert(crate::flows_linear::spec_live_linear_closed(&f, 0, one)) by {
            assert forall|p: int, q: int| #[trigger] spec_cfg_edge(&f, p, q) && p != 1 implies q == 1 by {
                let i = choose|i: int| 0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                    && f.cfg_edge@[i].1 as int == q;
            }
            assert(crate::flows_linear::spec_ends_linear(&f, 0, 1));
        }
        assert forall|v: int, q: int| v != 0 implies !#[trigger] crate::flows_linear::spec_live_linear(&f, v, q) by {
            assert(!crate::flows_linear::spec_linear(&f, v));
            crate::flows_linear::lemma_no_live(&f, v);
        }
        assert(!crate::flows_linear::spec_live_linear(&f, 0, 0));
        assert(!crate::flows_linear::spec_live_linear(&f, 0, 2));
        assert(crate::flows_linear::spec_live_linear(&f, 0, 1));
        assert(!spec_rebound_at(&f, 0, 1)) by {
            if spec_rebound_at(&f, 0, 1) {
                let i = choose|i: int| 0 <= i < f.rebound_at@.len() && (#[trigger] f.rebound_at@[i]).0 as int == 0
                    && f.rebound_at@[i].1 as int == 1;
            }
        }
        assert(!spec_uses(&f, 0, 0)) by {
            if spec_uses(&f, 0, 0) {
                let i = choose|i: int| 0 <= i < f.uses@.len() && (#[trigger] f.uses@[i]).0 as int == 0
                    && f.uses@[i].1 as int == 0;
            }
        }
        assert(spec_slot(r, 0, 0) == Some(0usize));
        assert(!spec_cont(r, 0));
        assert forall|n: int| #[trigger] spec_eff_mapped(r, n) implies spec_eff_node_ok(&f, good, r, n) by {
            assert(spec_blk(good, r, n) == good.blocks[0]);
            assert(spec_chain_ok(good.blocks[0], r.node_of@[n].unwrap().first as int, r.node_of@[n].unwrap().len as int));
            assert forall|v: int| #[trigger] spec_live_ok(&f, good, r, n, v) by {
                if n == 1 && v == 0 {
                    assert(!spec_has(f.scope_end@, 0, 1));
                    assert(!spec_has(f.overwrites@, 0, 1));
                    assert(!spec_flag(f.may_abort@, 1));
                    assert(crate::flows_linear::spec_has_on_abort(&f, 0));
                }
            }
            assert forall|v: int| #[trigger] spec_cont_ok(&f, good, r, n, v) by {
                assert(!spec_cont(r, v));
            }
            assert forall|v: int| #[trigger] spec_task_ok(&f, good, r, n, v) by {
                assert(!crate::flows_linear::spec_abort_task(&f, v, n));
            }
            assert forall|v: int| #[trigger] spec_tok_ok(&f, good, r, n, v) by {
                if v == 0 {
                    assert(crate::flows_linear::spec_linear(&f, 0));
                }
            }
            assert forall|v: int| #[trigger] spec_lin_copy_ok(&f, good, r, n, v) by {
                assert(!spec_flag(f.multi_at@, n));
                assert(!crate::flows_multi::spec_multi_at(&f, n));
            }
            assert forall|v: int| #[trigger] spec_lin_use_ok(&f, good, r, n, v) by {
                let blk = good.blocks[0];
                if v == 0 && n == 1 {
                    assert(spec_removes(blk.nodes[1int + 0int].instr, 0));
                    assert(spec_lin_use_at(blk, 1, 1, 0));
                } else if v == 0 && n == 2 {
                    assert(spec_removes(blk.nodes[2int + 0int].instr, 0));
                    assert(spec_lin_use_at(blk, 2, 2, 0));
                } else if v != 0 {
                    assert(!crate::flows_linear::spec_linear(&f, v));
                }
            }
        }
        assert(spec_eff_refines(&f, good, r));
        // The model rejects the mirror: node 2 consumes an empty slot.
        assert(!v_instr_ok(good, good.blocks[0].sig, good.blocks[0].nodes[2].ann, good.blocks[0].nodes[2].instr));
        assert(!v_node_ok(good, good.blocks[0], 2));
        assert(!v_block_ok(good, good.blocks[0]));
        assert(!spec_eff_ok(good));
        // Without a node for the use of node 2, the rule fails there.
        assert(spec_eff_mapped(r, 2));
        assert(spec_blk(bad, r, 2) == bad.blocks[0]);
        assert(!spec_lin_use_at(bad.blocks[0], 2, 2, 0)) by {
            assert forall|j: int| 0 <= j < 2 implies !#[trigger] spec_removes(bad.blocks[0].nodes[2 + j].instr, 0) by {}
        }
        assert(!spec_lin_use_ok(&f, bad, r, 2, 0));
        assert(!spec_eff_node_ok(&f, bad, r, 2));
        assert(!spec_eff_refines(&f, bad, r));
    }
}

/// The mirror of `ex_held_not_vacuous`: block 0 has capability 0 of
/// effect 0 (one `multi` operation). The chain of node 1 is `acquire f`
/// (if `hold`) and a call of block 1 that can perform the operation (a
/// suspension point that can copy the frame).
pub open spec fn ex_held_mirror(hold: bool) -> VProg {
    let a = |l: Option<bool>| VAnn { env: seq![0nat], lin: seq![l], k: false };
    let call = VNode { instr: VInstr::Call { block: 1, caps: seq![0nat], moves: seq![] }, succ: seq![], ann: a(if hold { Some(true) } else { None }) };
    let sig = VSig { caps: seq![0nat], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false };
    VProg {
        effs: seq![seq![OpMode::Multi]],
        blocks: seq![
            VBlock {
                sig,
                nslots: 1,
                nodes: if hold {
                    seq![VNode { instr: VInstr::Acquire { slot: 0, on_abort: true }, succ: seq![1], ann: a(None) }, call]
                } else {
                    seq![call]
                },
            },
            VBlock { sig, nslots: 0, nodes: seq![VNode { instr: VInstr::Return, succ: seq![], ann: VAnn { env: seq![0nat], lin: seq![], k: false } }] },
        ],
        main: 0,
    }
}

/// Vacuity guard of the copy rule with a reference (`spec_ref_held`, the
/// second rule of W0503): the facts of `let f = Frame { .. }; let r =
/// &f.buf; choose(); r` for a `!Move` value `f` (variable 0) and a
/// reference `r` into it (variable 1). Node 1 is the `multi` node; only
/// node 2 uses `r`, and no node uses `f`, so `f` is not live after node 1
/// (no first rule), but `r` is. The chain of node 1 with the token of `f`
/// live at the call passes the token rules there; the chain with the
/// token empty at the call does not.
pub fn ex_held_not_vacuous() {
    use crate::flows::*;
    let mut cfg_edge: Vec<(usize, usize)> = Vec::new();
    cfg_edge.push((0, 1));
    cfg_edge.push((1, 2));
    let mut uses: Vec<(usize, usize)> = Vec::new();
    uses.push((1, 2));
    let mut no: Vec<bool> = Vec::new();
    no.push(false);
    no.push(false);
    let mut immovable: Vec<bool> = Vec::new();
    immovable.push(true);
    immovable.push(false);
    let mut three: Vec<bool> = Vec::new();
    three.push(false);
    three.push(false);
    three.push(false);
    let mut multi_at: Vec<bool> = Vec::new();
    multi_at.push(false);
    multi_at.push(true);
    multi_at.push(false);
    let mut places: Vec<FlowPlace> = Vec::new();
    places.push(FlowPlace { root: 0, steps: Vec::new() });
    let mut owner: Vec<(usize, usize)> = Vec::new();
    owner.push((0, 0));
    let mut points_into: Vec<(usize, usize)> = Vec::new();
    points_into.push((1, 0));
    let f = FlowFacts {
        nodes: 3,
        vars: 2,
        tasks: 0,
        cfg_edge,
        uses,
        rebound_at: Vec::new(),
        moved_at: Vec::new(),
        unset_at: Vec::new(),
        scope_end: Vec::new(),
        overwrites: Vec::new(),
        empty_at: Vec::new(),
        unwound_at: Vec::new(),
        rest_linear: Vec::new(),
        renews_at: Vec::new(),
        spared_at: Vec::new(),
        linear: no.clone(),
        has_on_abort: no.clone(),
        once: no,
        immovable,
        may_abort: three,
        multi_at,
        performs_at: Vec::new(),
        performs_once_at: Vec::new(),
        resumes_at: Vec::new(),
        clause_multi: Vec::new(),
        body_multi: Vec::new(),
        spawned_at: Vec::new(),
        captures: Vec::new(),
        places,
        owner,
        points_into,
        call_arg: Vec::new(),
    };
    let mut node_of: Vec<Option<EffAt>> = Vec::new();
    node_of.push(None);
    node_of.push(Some(EffAt { frame: 0, first: 0, len: 2, pre: Vec::new() }));
    node_of.push(None);
    let mut slot_of: Vec<Option<usize>> = Vec::new();
    slot_of.push(Some(0));
    slot_of.push(None);
    let mut frames: Vec<EffFrame> = Vec::new();
    frames.push(EffFrame { block: 0, slot_of });
    let r = EffRefinement { node_of, frames, cont: Vec::new() };
    let mut node_of2: Vec<Option<EffAt>> = Vec::new();
    node_of2.push(None);
    node_of2.push(Some(EffAt { frame: 0, first: 0, len: 1, pre: Vec::new() }));
    node_of2.push(None);
    let mut slot_of2: Vec<Option<usize>> = Vec::new();
    slot_of2.push(Some(0));
    slot_of2.push(None);
    let mut frames2: Vec<EffFrame> = Vec::new();
    frames2.push(EffFrame { block: 0, slot_of: slot_of2 });
    let r2 = EffRefinement { node_of: node_of2, frames: frames2, cont: Vec::new() };
    proof {
        let good = ex_held_mirror(true);
        let bad = ex_held_mirror(false);
        assert(f.cfg_edge@[1] == (1usize, 2usize));
        assert(f.uses@[0] == (1usize, 2usize));
        assert(f.owner@[0] == (0usize, 0usize));
        assert(f.points_into@[0] == (1usize, 0usize));
        assert(spec_cfg_edge(&f, 1, 2));
        assert(spec_uses(&f, 1, 2));
        // `f` has no use, so it is not live after node 1: no first rule.
        assert forall|p: int| !spec_uses(&f, 0, p) by {
            if spec_uses(&f, 0, p) {
                let i = choose|i: int| 0 <= i < f.uses@.len() && (#[trigger] f.uses@[i]).0 as int == 0
                    && f.uses@[i].1 as int == p;
            }
        }
        crate::flows_multi::lemma_no_live_out(&f, 0);
        assert(!spec_live_out(&f, 0, 1));
        assert(!crate::flows_multi::spec_lam_once(&f, 0, 1));
        // `r` is live after node 1, and it points into `f`.
        assert forall|si: Set<int>, so: Set<int>| #[trigger] spec_live_closed(&f, 1, si, so) implies so.contains(1) by {
            assert(si.contains(2));
        }
        assert(spec_live_out(&f, 1, 1));
        assert(spec_prefix(&f, 0, 0));
        assert(spec_immovable(&f, 0));
        assert(spec_has(f.owner@, 0, 0));
        assert(spec_inside(&f, 0, 0));
        assert(spec_has(f.points_into@, 1, 0));
        assert(spec_ref_held(&f, 0, 1));
        assert(spec_held(&f, 0, 1));
        assert(spec_flag(f.multi_at@, 1));
        assert(spec_multi_at(&f, 1));
        assert(crate::flows_multi::spec_lam_ref(&f, 0, 1));
        assert(spec_once_var(&f, 0));
        assert(!spec_spared_at(&f, 0, 1));
        assert(spec_token(&f, r, 0, 0));
        assert(!crate::flows_moves::spec_moved(&f, 0, 1)) by {
            lemma_no_moved(&f, 0);
        }
        assert(!spec_tok(&f, 0, 1));
        assert(spec_blk(good, r, 1) == good.blocks[0]);
        assert(v_has_mode(good, 0, OpMode::Multi)) by {
            assert(good.effs[0][0] == OpMode::Multi);
        }
        assert(v_any_mode(good, good.blocks[1].sig.caps, OpMode::Multi)) by {
            assert(v_has_mode(good, good.blocks[1].sig.caps[0], OpMode::Multi));
        }
        assert(spec_copy_point(good, good.blocks[0].sig, good.blocks[0].nodes[0int + 1int].ann, good.blocks[0].nodes[0int + 1int].instr, 0));
        assert(spec_copy_at(good, good.blocks[0], 0, 2, 0, true));
        assert(spec_tok_ok(&f, good, r, 1, 0));
        // With the token empty at the call, the copy rule fails at node 1.
        assert(spec_token(&f, r2, 0, 0));
        assert(spec_blk(bad, r2, 1) == bad.blocks[0]);
        assert(!spec_copy_at(bad, bad.blocks[0], 0, 1, 0, true));
        assert(!spec_tok_ok(&f, bad, r2, 1, 0));
    }
}

/// The facts of one node that performs through capability 0, whose handler
/// has a clause that can resume more than once (`clause_multi`), with the
/// rows `once` of `performs_once_at`.
fn ex_perform_facts(once: Vec<(usize, usize)>) -> (f: FlowFacts)
    ensures
        f.performs_at@ == seq![(0usize, 0usize)],
        f.performs_once_at@ == once@,
        f.clause_multi@ == seq![true],
        f.body_multi@ == seq![false],
        f.multi_at@ == seq![false],
        f.resumes_at@.len() == 0,
        f.nodes == 1,
        once@.len() == 0 || once@ == seq![(0usize, 0usize)] ==> crate::flows::spec_flow_wf(&f),
{
    let mut performs_at: Vec<(usize, usize)> = Vec::new();
    performs_at.push((0, 0));
    let mut yes: Vec<bool> = Vec::new();
    yes.push(true);
    let mut no: Vec<bool> = Vec::new();
    no.push(false);
    let f = FlowFacts {
        nodes: 1,
        vars: 0,
        tasks: 0,
        cfg_edge: Vec::new(),
        uses: Vec::new(),
        rebound_at: Vec::new(),
        moved_at: Vec::new(),
        unset_at: Vec::new(),
        scope_end: Vec::new(),
        overwrites: Vec::new(),
        empty_at: Vec::new(),
        unwound_at: Vec::new(),
        rest_linear: Vec::new(),
        renews_at: Vec::new(),
        spared_at: Vec::new(),
        linear: Vec::new(),
        has_on_abort: Vec::new(),
        once: Vec::new(),
        immovable: Vec::new(),
        may_abort: no.clone(),
        multi_at: no.clone(),
        performs_at,
        performs_once_at: once,
        resumes_at: Vec::new(),
        clause_multi: yes,
        body_multi: no,
        spawned_at: Vec::new(),
        captures: Vec::new(),
        places: Vec::new(),
        owner: Vec::new(),
        points_into: Vec::new(),
        call_arg: Vec::new(),
    };
    proof {
        assert(f.performs_at@[0] == (0usize, 0usize));
    }
    f
}

/// The rule `multi_at(P) :- performs_at(P, Cap), clause_multi(Cap),
/// !performs_once_at(P, Cap)` is not vacuous: a perform through a
/// capability of `clause_multi` is a `multi` point, and a perform of a
/// `once` operation through it (`performs_once_at`) is not. The verified
/// `multi_nodes` gives the same.
pub fn ex_once_perform_not_vacuous() {
    let f = ex_perform_facts(Vec::new());
    let mut once: Vec<(usize, usize)> = Vec::new();
    once.push((0, 0));
    let g = ex_perform_facts(once);
    proof {
        assert(f.performs_at@[0] == (0usize, 0usize));
        assert(crate::flows::spec_has(f.performs_at@, 0, 0));
        assert(!crate::flows::spec_has(f.performs_once_at@, 0, 0));
        assert(spec_multi_at(&f, 0));
        assert(crate::flows::spec_has(g.performs_once_at@, 0, 0)) by {
            assert(g.performs_once_at@[0] == (0usize, 0usize));
        }
        assert(!spec_multi_at(&g, 0)) by {
            if exists|c: int| #[trigger]
                crate::flows::spec_has(g.performs_at@, 0, c) && crate::flows_multi::spec_multi_perform(&g, 0, c) {
                let c = choose|c: int| #[trigger]
                    crate::flows::spec_has(g.performs_at@, 0, c) && crate::flows_multi::spec_multi_perform(&g, 0, c);
                let i = choose|i: int| 0 <= i < g.performs_at@.len() && (#[trigger] g.performs_at@[i]).0 as int == 0
                    && g.performs_at@[i].1 as int == c;
                assert(c == 0);
            }
        }
        assert(g.performs_once_at@ == seq![(0usize, 0usize)]);
    }
    let mf = crate::flows_multi::multi_nodes(&f);
    let mg = crate::flows_multi::multi_nodes(&g);
    proof {
        assert(mf@[0]);
        assert(!mg@[0]);
    }
}

} // verus!
