//! # Vacuity guards of L4
//!
//! The mirror of the probe of `proofs/effects/src/dead_copy.rs`:
//!
//! ```text
//! handle Choice { fn choose() { resume(true); resume(false) } } in {
//!     handle Ask { fn ask() { if choose() { 1 } else { 2 } } } in ask()
//! }
//! ```
//!
//! * `ex_probe_ok`: the mirror keeps the rules (`spec_eff_ok`). The clause of
//!   `ask` performs the `multi` operation `choose` with a dead `once`
//!   continuation (`k` is false at the perform). Thus the hypothesis of
//!   `lemma_eff_check` and `thm_eff_sound` can hold, and the embedding is a
//!   checked program.
//! * `ex_twin_rejected`: the twin resumes after `choose`. No annotation of
//!   its nodes keeps the rules.
//! * `ex_capture_ok`: the clause of `ask` gives its continuation to a value
//!   (`capture`, plan stage F16) and returns. The mirror keeps the rules, and
//!   its embedding is a checked program.
//! * `ex_capture_after_resume_rejected`: the clause of `ask` resumes, then
//!   captures. No annotation of its nodes keeps the rules: the capture needs
//!   `k`, and the `resume` of a `once` continuation ends it.

#![allow(non_snake_case)]

use vstd::prelude::*;
use crate::eff_embed::*;
use crate::eff_link::*;
use crate::effects::checker::check;

verus! {

/// An annotation with no linear value.
pub open spec fn xa(env: Seq<nat>, k: bool) -> VAnn {
    VAnn { env, lin: seq![], k }
}

/// A node.
pub open spec fn xn(instr: VInstr, succ: Seq<nat>, ann: VAnn) -> VNode {
    VNode { instr, succ, ann }
}

/// A block with no slots, no returned capability and no linear parameter.
pub open spec fn xb(caps: Seq<nat>, kmode: Option<OpMode>, nodes: Seq<VNode>) -> VBlock {
    VBlock { sig: VSig { caps, rets: seq![], kmode, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }, nslots: 0, nodes }
}

/// The nodes of the clause of `ask`: perform `choose`, return. `k` is false
/// at the perform: the continuation of `ask` is dead.
pub open spec fn ca_nodes() -> Seq<VNode> {
    seq![
        xn(VInstr::Perform { cap: 0, op: 0 }, seq![1], xa(seq![0], false)),
        xn(VInstr::Return, seq![], xa(seq![0], false)),
    ]
}

/// The mirror of the probe, with the nodes `ca` for the clause of `ask`.
/// Effect 0 is `Choice` (`multi`), effect 1 is `Ask` (`once`). The blocks:
/// main, the body of `Choice`, the body of `Ask`, the clause of `ask`, the
/// clause of `choose`.
pub open spec fn ex_probe(ca: Seq<VNode>) -> VProg {
    VProg {
        effs: seq![seq![OpMode::Multi], seq![OpMode::Once]],
        blocks: seq![
            xb(seq![], None, seq![
                xn(VInstr::Handle { eff: 0, clauses: seq![4], body: 1, moves: seq![] }, seq![1], xa(seq![], false)),
                xn(VInstr::Return, seq![], xa(seq![], false)),
            ]),
            xb(seq![0], None, seq![
                xn(VInstr::Handle { eff: 1, clauses: seq![3], body: 2, moves: seq![] }, seq![1], xa(seq![0], false)),
                xn(VInstr::Return, seq![], xa(seq![0], false)),
            ]),
            xb(seq![0, 1], None, seq![
                xn(VInstr::Perform { cap: 1, op: 0 }, seq![1], xa(seq![0, 1], false)),
                xn(VInstr::Return, seq![], xa(seq![0, 1], false)),
            ]),
            xb(seq![0], Some(OpMode::Once), ca),
            xb(seq![], Some(OpMode::Multi), seq![
                xn(VInstr::Resume, seq![1], xa(seq![], true)),
                xn(VInstr::Resume, seq![2], xa(seq![], true)),
                xn(VInstr::Return, seq![], xa(seq![], true)),
            ]),
        ],
        main: 0,
    }
}

/// `Choice` has no `once` operation, and `Ask` no `multi` one.
pub proof fn lemma_probe_modes(ca: Seq<VNode>)
    ensures
        !v_any_mode(ex_probe(ca), seq![0nat], OpMode::Once),
        !v_has_mode(ex_probe(ca), 0, OpMode::Once),
        !v_has_mode(ex_probe(ca), 1, OpMode::Multi),
{
    let p = ex_probe(ca);
    assert(p.effs[0] == seq![OpMode::Multi]);
    assert(p.effs[1] == seq![OpMode::Once]);
    if v_any_mode(p, seq![0nat], OpMode::Once) {
        let j = choose|j: int| 0 <= j < 1 && #[trigger] v_has_mode(p, seq![0nat][j], OpMode::Once);
        assert(seq![0nat][j] == 0);
    }
}

/// The mirror of the probe keeps the rules.
pub proof fn ex_probe_ok()
    ensures
        spec_eff_ok(ex_probe(ca_nodes())),
        check(embed_eff(ex_probe(ca_nodes()))),
{
    let p = ex_probe(ca_nodes());
    lemma_probe_modes(ca_nodes());
    assert(p.effs[0][0] == OpMode::Multi);
    assert(p.effs[1][0] == OpMode::Once);
    assert forall|b: int| 0 <= b < p.blocks.len() implies #[trigger] v_block_ok(p, p.blocks[b]) by {
        let blk = p.blocks[b];
        assert(v_entry(blk).lin =~= seq![]);
        assert forall|n: int| 0 <= n < blk.nodes.len() implies #[trigger] v_node_ok(p, blk, n) by {
            let nd = blk.nodes[n];
            if b == 0 && n == 0 {
                assert(v_clause_ok(p, seq![], 0, 4, 0));
                assert(p.blocks[1].sig.caps =~= seq![].push(0nat));
                assert(v_remove_moves(nd.ann.lin, seq![]) =~= nd.ann.lin);
                assert(v_post(p, blk.sig, nd.ann, nd.instr).env =~= seq![]);
            } else if b == 1 && n == 0 {
                assert(v_clause_ok(p, seq![0nat], 1, 3, 0));
                assert(p.blocks[2].sig.caps =~= seq![0nat].push(1nat));
                assert(v_remove_moves(nd.ann.lin, seq![]) =~= nd.ann.lin);
                assert(v_post(p, blk.sig, nd.ann, nd.instr).env =~= seq![0nat]);
            }
        }
    }
    lemma_eff_check(p);
}

/// The twin: after `choose`, the clause of `ask` resumes. Each mirror with
/// its code (any annotation) breaks the rules: the multi rule at the perform
/// needs no `k`, and the resume needs `k`, which can only flow from the
/// perform.
pub proof fn ex_twin_rejected(q: VProg)
    requires
        q.blocks.len() == 5,
        q.effs == seq![seq![OpMode::Multi], seq![OpMode::Once]],
        q.blocks[3].sig == (VSig { caps: seq![0], rets: seq![], kmode: Some(OpMode::Once), lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }),
        q.blocks[3].nodes.len() == 3,
        q.blocks[3].nodes[0].instr == (VInstr::Perform { cap: 0, op: 0 }),
        q.blocks[3].nodes[0].succ == seq![1nat],
        q.blocks[3].nodes[1].instr == VInstr::Resume,
    ensures
        !spec_eff_ok(q),
{
    if spec_eff_ok(q) {
        let b = q.blocks[3];
        assert(v_block_ok(q, b));
        assert(v_node_ok(q, b, 0));
        assert(v_node_ok(q, b, 1));
        let a0 = b.nodes[0].ann;
        assert(a0.env == seq![0nat]);
        assert(q.effs[0][0] == OpMode::Multi);
        assert(!a0.k);
        assert(b.nodes[0].succ[0] == 1);
        assert(v_flows(v_post(q, b.sig, a0, b.nodes[0].instr), b.nodes[1].ann));
    }
}

/// The nodes of a clause of `ask` that gives its continuation to a value
/// and returns: capture, return.
pub open spec fn ca_capture() -> Seq<VNode> {
    seq![
        xn(VInstr::Capture, seq![1], xa(seq![0], true)),
        xn(VInstr::Return, seq![], xa(seq![0], false)),
    ]
}

/// The mirror with a capture keeps the rules.
pub proof fn ex_capture_ok()
    ensures
        spec_eff_ok(ex_probe(ca_capture())),
        check(embed_eff(ex_probe(ca_capture()))),
{
    let p = ex_probe(ca_capture());
    lemma_probe_modes(ca_capture());
    assert(p.effs[0][0] == OpMode::Multi);
    assert(p.effs[1][0] == OpMode::Once);
    assert forall|b: int| 0 <= b < p.blocks.len() implies #[trigger] v_block_ok(p, p.blocks[b]) by {
        let blk = p.blocks[b];
        assert(v_entry(blk).lin =~= seq![]);
        assert forall|n: int| 0 <= n < blk.nodes.len() implies #[trigger] v_node_ok(p, blk, n) by {
            let nd = blk.nodes[n];
            if b == 0 && n == 0 {
                assert(v_clause_ok(p, seq![], 0, 4, 0));
                assert(p.blocks[1].sig.caps =~= seq![].push(0nat));
                assert(v_remove_moves(nd.ann.lin, seq![]) =~= nd.ann.lin);
                assert(v_post(p, blk.sig, nd.ann, nd.instr).env =~= seq![]);
            } else if b == 1 && n == 0 {
                assert(v_clause_ok(p, seq![0nat], 1, 3, 0));
                assert(p.blocks[2].sig.caps =~= seq![0nat].push(1nat));
                assert(v_remove_moves(nd.ann.lin, seq![]) =~= nd.ann.lin);
                assert(v_post(p, blk.sig, nd.ann, nd.instr).env =~= seq![0nat]);
            }
        }
    }
    lemma_eff_check(p);
}

/// A clause of `ask` that resumes, then captures. Each mirror with this
/// code (any annotation) breaks the rules: the capture needs `k`, and the
/// `resume` of the `once` continuation ends it.
pub proof fn ex_capture_after_resume_rejected(q: VProg)
    requires
        q.blocks.len() == 5,
        q.blocks[3].sig == (VSig { caps: seq![0], rets: seq![], kmode: Some(OpMode::Once), lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }),
        q.blocks[3].nodes.len() == 3,
        q.blocks[3].nodes[0].instr == VInstr::Resume,
        q.blocks[3].nodes[0].succ == seq![1nat],
        q.blocks[3].nodes[1].instr == VInstr::Capture,
    ensures
        !spec_eff_ok(q),
{
    if spec_eff_ok(q) {
        let b = q.blocks[3];
        assert(v_block_ok(q, b));
        assert(v_node_ok(q, b, 0));
        assert(v_node_ok(q, b, 1));
        let a0 = b.nodes[0].ann;
        assert(!v_post(q, b.sig, a0, b.nodes[0].instr).k);
        assert(b.nodes[0].succ[0] == 1);
        assert(v_flows(v_post(q, b.sig, a0, b.nodes[0].instr), b.nodes[1].ann));
    }
}

} // verus!
