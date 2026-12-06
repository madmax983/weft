//! # L4-tokens. W0302, W0502 and W0503 on the effects model
//!
//! Track P, "W0302, W0502 and W0503 on the effects model as built"
//! (`docs/plan/core-ir.md` 6). The glue gives an affine value and a `once`
//! value (not linear, not a continuation) a slot of the mirror: a token
//! (`proofs/effects/src/affine.rs` has the encoding). The translation
//! validation (`eff_refine::spec_tok_ok`) checks three rules for each
//! token at each node of the body: the state of the slot at the first node
//! of the chain is `spec_tok` (the value is live and not moved), a use of
//! the value is a `Consume` of the slot with that state, and at a `multi`
//! node a suspension point that can copy the frame holds the slot exactly
//! when the value stays live across the node (`spec_tok_mid`).
//!
//! This file proves what these rules give with the rules of the model:
//!
//! * `thm_tok_use_sound`: no `use_after_move` (W0302, W0502) of a variable
//!   with a token at a node of the body. A use is a `Consume`, which needs
//!   a live slot; the slot is live only when the value is not moved.
//! * `thm_tok_copy_sound`: no `live_across_multi` of the first rule
//!   (W0503) for a variable with a token at a node of the body that does
//!   not give the variable a new value, if no node has a `use_after_move`
//!   of the variable. Then a value that is live after the node is not
//!   moved (`lemma_live_not_moved`), so the slot is live at the copy, and
//!   the multi rule of the model fails.
//! * `thm_glue_tokens`: with `thm_glue_effects`, the facts of the checker
//!   have these results for each variable with a token, and in each run of
//!   the embedding of the mirror, each `Consume` (a use, a move, a run or a
//!   drop of a token) finds a live value in its slot.

use vstd::prelude::*;
use crate::eff_embed::*;
use crate::eff_refine::*;
use crate::flows::FlowFacts;
use crate::flows_moves::{spec_use_after_move, spec_moved, spec_flow_closed};
use crate::flows_multi::{spec_live_out, spec_lam_once, spec_live_closed};
use crate::effects::model::{State, is_trace, init, at_instr, instr_at, tf, slot_live, err_use_moved, err_consumed_twice, error};
use crate::eff_link::{embed_eff, thm_eff_sound};
use crate::eff_refine_link::thm_glue_effects;

verus! {

/// `moved` goes along an edge: from a move at `p`, or from a value that is
/// moved at `p` and that `p` does not give a new value.
proof fn lemma_moved_step(f: &FlowFacts, v: int, p: int, q: int)
    requires
        crate::flows::spec_cfg_edge(f, p, q),
        crate::flows::spec_moved_at(f, v, p) || (spec_moved(f, v, p) && !crate::flows::spec_rebound_at(f, v, p)),
    ensures
        spec_moved(f, v, q),
{
    assert forall|s: Set<int>| #[trigger] spec_flow_closed(f, f.moved_at@, v, s) implies s.contains(q) by {
        if !crate::flows::spec_moved_at(f, v, p) {
            assert(s.contains(p));
        }
    }
}

/// With no `use_after_move` of `v`, a value that a later node uses is not
/// moved: at a node `n` with `live_out(v, n)`, `n` does not move `v`, and
/// `v` is not moved at `n` unless `n` gives it a new value.
pub proof fn lemma_live_not_moved(f: &FlowFacts, v: int, n: int)
    requires
        crate::flows::spec_flow_wf(f),
        forall|u: int| !#[trigger] spec_use_after_move(f, v, u),
        spec_live_out(f, v, n),
        0 <= n < f.nodes,
    ensures
        !crate::flows::spec_moved_at(f, v, n),
        !spec_moved(f, v, n) || crate::flows::spec_rebound_at(f, v, n),
{
    let nn = f.nodes as int;
    vstd::set_lib::lemma_int_range(0, nn);
    let si = vstd::set_lib::set_int_range(0, nn).filter(|p: int| !spec_moved(f, v, p));
    let so = vstd::set_lib::set_int_range(0, nn).filter(
        |p: int|
            !crate::flows::spec_moved_at(f, v, p) && (!spec_moved(f, v, p) || crate::flows::spec_rebound_at(f, v, p)),
    );
    assert forall|p: int| #[trigger] crate::flows::spec_uses(f, v, p) implies si.contains(p) by {
        assert(!spec_use_after_move(f, v, p));
        let i = choose|i: int| 0 <= i < f.uses@.len() && (#[trigger] f.uses@[i]).0 as int == v && f.uses@[i].1 as int == p;
    }
    assert forall|p: int| #[trigger] so.contains(p) && !crate::flows::spec_rebound_at(f, v, p) implies si.contains(p) by {}
    assert forall|p: int, q: int| #[trigger] crate::flows::spec_cfg_edge(f, p, q) && si.contains(q) implies so.contains(p) by {
        let i = choose|i: int| 0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p && f.cfg_edge@[i].1 as int == q;
        if crate::flows::spec_moved_at(f, v, p) || (spec_moved(f, v, p) && !crate::flows::spec_rebound_at(f, v, p)) {
            lemma_moved_step(f, v, p, q);
        }
    }
    assert(spec_live_closed(f, v, si, so));
}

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

/// **W0503 on the model.** With `thm_tok_use_sound`'s hypotheses, if no
/// node has a `use_after_move` of `v`, no node of the body where `v` has a
/// token and that does not give `v` a new value has a `live_across_multi`
/// of the first rule (a `once` value live across a `multi` node).
pub proof fn thm_tok_copy_sound(f: &FlowFacts, p: VProg, r: EffRefinement, v: int)
    requires
        crate::flows::spec_flow_wf(f),
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
        forall|u: int| !#[trigger] spec_use_after_move(f, v, u),
    ensures
        forall|n: int|
            spec_eff_mapped(r, n) && spec_token(f, r, r.node_of@[n].unwrap().frame as int, v)
                && !crate::flows::spec_rebound_at(f, v, n) ==> !#[trigger] spec_lam_once(f, v, n),
{
    assert forall|n: int|
        spec_eff_mapped(r, n) && spec_token(f, r, r.node_of@[n].unwrap().frame as int, v)
            && !crate::flows::spec_rebound_at(f, v, n) implies !#[trigger] spec_lam_once(f, v, n) by {
        if spec_lam_once(f, v, n) {
            lemma_live_not_moved(f, v, n);
            assert(spec_tok_mid(f, v, n));
            let at = r.node_of@[n].unwrap();
            let blk = spec_blk(p, r, n);
            let s = spec_slot(r, at.frame as int, v).unwrap();
            assert(spec_eff_node_ok(f, p, r, n));
            assert(spec_tok_ok(f, p, r, n, v));
            assert(spec_copy_at(p, blk, at.first as int, at.len as int, s as nat, true));
            let j = choose|j: int|
                0 <= j < at.len && #[trigger] spec_copy_point(p, blk.nodes[at.first + j].ann, blk.nodes[at.first + j].instr, s as nat)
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
    }
}

/// **W0302, W0502 and W0503 on the model, with the certificate.** With the
/// hypotheses of `thm_glue_effects`: for each variable `v` with a token at
/// a node `n` of the body, the model decides that `n` has no
/// `use_after_move` of `v`, and, if `n` does not give `v` a new value and
/// no node of the component has a `use_after_move` of `v`, no
/// `live_across_multi` of `v` by the first rule. In each run of the
/// embedding of the mirror, each `Consume` (a use, a move, a run or a drop
/// of a token, or a consume of a linear value) finds a live value in its
/// slot.
pub proof fn thm_glue_tokens(f: &FlowFacts, p: VProg, r: EffRefinement, cover: Seq<bool>, tr: Seq<State>)
    requires
        crate::flows::spec_flow_wf(f),
        spec_eff_refines(f, p, r),
        spec_eff_ok(p),
        spec_eff_rest(f, cover),
        spec_eff_moves(f, r),
        is_trace(embed_eff(p), tr),
        tr[0] == init(embed_eff(p)),
    ensures
        forall|v: int, n: int|
            spec_eff_mapped(r, n) && spec_token(f, r, r.node_of@[n].unwrap().frame as int, v)
                ==> !#[trigger] spec_use_after_move(f, v, n),
        forall|v: int, n: int|
            (forall|u: int| !#[trigger] spec_use_after_move(f, v, u)) && spec_eff_mapped(r, n) && spec_token(
                f,
                r,
                r.node_of@[n].unwrap().frame as int,
                v,
            ) && !crate::flows::spec_rebound_at(f, v, n) ==> !#[trigger] spec_lam_once(f, v, n),
        forall|i: int|
            0 <= i < tr.len() && at_instr(embed_eff(p), #[trigger] tr[i]) && instr_at(embed_eff(p), tf(tr[i])) is Consume
                ==> slot_live(tr[i], tf(tr[i]), instr_at(embed_eff(p), tf(tr[i]))->Consume_slot),
{
    thm_glue_effects(f, p, r, cover, tr);
    thm_tok_use_sound(f, p, r);
    assert forall|v: int, n: int|
        (forall|u: int| !#[trigger] spec_use_after_move(f, v, u)) && spec_eff_mapped(r, n) && spec_token(
            f,
            r,
            r.node_of@[n].unwrap().frame as int,
            v,
        ) && !crate::flows::spec_rebound_at(f, v, n) implies !#[trigger] spec_lam_once(f, v, n) by {
        thm_tok_copy_sound(f, p, r, v);
    }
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
        spared_at: Vec::new(),
        linear: flag.clone(),
        has_on_abort: flag.clone(),
        once: flag.clone(),
        immovable: flag,
        may_abort: two.clone(),
        multi_at: two,
        performs_at: Vec::new(),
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
                spec_has(f.moved_at@, v, p) && #[trigger] spec_cfg_edge(&f, p, q2) implies e.contains(q2) by {
                let i = choose|i: int| 0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                    && f.cfg_edge@[i].1 as int == q2;
                let k = choose|k: int| 0 <= k < f.moved_at@.len() && (#[trigger] f.moved_at@[k]).0 as int == v
                    && f.moved_at@[k].1 as int == p;
            }
            assert(spec_flow_closed(&f, f.moved_at@, v, e));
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

} // verus!
