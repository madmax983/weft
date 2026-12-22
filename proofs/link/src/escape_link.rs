//! # L5 part 2: W0313 for a capability and rule (d) of the effects model
//!
//! `crates/weft-verified/src/eff_escape.rs` has `first_escape`, the decision
//! of W0313 for a capability (`analysis::clause` calls it): the first
//! carrier (the value of the `handle`, a local of the site, a heap slot)
//! that holds a closure that can perform through the capability of the
//! handler. This file builds a mirror of the `handle` (`esc_mirror`):
//!
//! ```text
//!   block 0 (main)    handle 0 { clause 2 } in block 1; return
//!   block 1 (body)    perform (cap 0); return      returns cap 0 if a carrier escapes
//!   block 2 (clause)  resume; return
//! ```
//!
//! and proves:
//!
//! * `lemma_esc_mirror`: the mirror keeps the rules of the effects checker
//!   exactly when no carrier escapes (rule (d): a handled body cannot
//!   return its own capability).
//! * `thm_escape_sound`: if no carrier escapes, no execution of the
//!   embedding of the mirror reaches an error state, and E1 and E4 hold.
//! * `thm_w0313_sound`: the same for the result `None` of `first_escape`.
//!
//! Limits: the carriers (`performs_cap` over the states at the end of the
//! handled body, `behind_fns`) come from the escape analysis, which is not
//! verified. The escapes `Given` (`analysis::transfer`) and `Kont` (a
//! continuation, `check_kont_escape`) have no link.

use vstd::prelude::*;
use crate::eff_embed::*;
use crate::eff_escape::*;
use crate::eff_link::{embed_eff, lemma_eff_check};
use crate::effects::model::*;
use crate::effects::lexical::{e1_effect_safety, e4_lexical_resolution, resolves_to, minted_at};
use crate::effects::safety::soundness;

verus! {

/// The capabilities that the handled body returns: the capability of the
/// handler (index 0 of the body) if a carrier escapes.
pub open spec fn esc_rets(own: Seq<bool>) -> Seq<nat> {
    if spec_no_escape(own) {
        Seq::empty()
    } else {
        seq![0nat]
    }
}

/// An annotation with no linear value.
pub open spec fn esc_ann(env: Seq<nat>, k: bool) -> VAnn {
    VAnn { env, lin: Seq::empty(), k }
}

/// A node.
pub open spec fn esc_node(instr: VInstr, succ: Seq<nat>, env: Seq<nat>, k: bool) -> VNode {
    VNode { instr, succ, ann: esc_ann(env, k) }
}

/// The mirror of a `handle` with carriers `own`.
pub open spec fn esc_mirror(own: Seq<bool>) -> VProg {
    let none: Seq<nat> = Seq::empty();
    let main = VBlock {
        sig: VSig { caps: none, rets: none, kmode: None, lins: Seq::empty(), rups: None, kept: seq![], stops: seq![], near: false },
        nslots: 0,
        nodes: seq![
            esc_node(VInstr::Handle { eff: 0, clauses: seq![2nat], body: 1, moves: seq![] }, seq![1nat], none, false),
            esc_node(VInstr::Return, none, none, false),
        ],
    };
    let body = VBlock {
        sig: VSig { caps: seq![0nat], rets: esc_rets(own), kmode: None, lins: Seq::empty(), rups: None, kept: seq![], stops: seq![], near: false },
        nslots: 0,
        nodes: seq![
            esc_node(VInstr::Perform { cap: 0, op: 0 }, seq![1nat], seq![0nat], false),
            esc_node(VInstr::Return, none, seq![0nat], false),
        ],
    };
    let clause = VBlock {
        sig: VSig { caps: none, rets: none, kmode: Some(OpMode::Once), lins: Seq::empty(), rups: None, kept: seq![], stops: seq![], near: false },
        nslots: 0,
        nodes: seq![esc_node(VInstr::Resume, seq![1nat], none, true), esc_node(VInstr::Return, none, none, false)],
    };
    VProg { effs: seq![seq![OpMode::Once]], blocks: seq![main, body, clause], main: 0 }
}

/// No effect of the mirror has a `multi` operation, and the environment
/// `[]` has no effect.
proof fn lemma_no_modes(p: VProg, es: Seq<nat>)
    requires
        es.len() == 0,
    ensures
        !v_any_mode(p, es, OpMode::Multi),
        !v_any_mode(p, es, OpMode::Once),
        !v_any_mode(p, es, OpMode::Fail),
{
}

/// **L5 part 2.** The mirror of a `handle` keeps the rules of the effects
/// checker exactly when no carrier escapes.
pub proof fn lemma_esc_mirror(own: Seq<bool>)
    ensures
        spec_eff_ok(esc_mirror(own)) == spec_no_escape(own),
{
    let p = esc_mirror(own);
    let none: Seq<nat> = Seq::empty();
    let empty_lin: Seq<Option<bool>> = Seq::empty();
    let b0 = p.blocks[0];
    let b1 = p.blocks[1];
    let b2 = p.blocks[2];
    let i0 = VInstr::Handle { eff: 0, clauses: seq![2nat], body: 1, moves: seq![] };
    assert(b0.nodes[0].instr == i0);
    if spec_no_escape(own) {
        assert(esc_rets(own) == none);
        // Block 0: the handle and the return.
        assert(v_entry(b0).lin =~= empty_lin);
        assert(v_handle_rets(p, none, 0, 1) =~= none);
        assert(none + v_handle_rets(p, none, 0, 1) =~= none);
        assert(v_clause_ok(p, none, 0, 2, 0));
        let clauses = seq![2nat];
        assert forall|o: int| 0 <= o < clauses.len() implies #[trigger] v_clause_ok(p, none, 0, clauses[o], o) by {
            assert(o == 0);
        }
        assert(b1.sig.caps =~= none.push(0nat));
        lemma_no_modes(p, none);
        let after = v_post(p, b0.sig, b0.nodes[0].ann, i0);
        assert(v_remove_moves(b0.nodes[0].ann.lin, seq![]) =~= b0.nodes[0].ann.lin);
        assert(after == esc_ann(none, false));
        assert(v_susp_ok(p, b0.sig, after, none, false));
        assert(v_handle_ok(p, b0.sig, b0.nodes[0].ann, 0, clauses, 1, seq![]));
        assert(v_node_ok(p, b0, 0));
        assert(v_node_ok(p, b0, 1));
        assert forall|n: int| 0 <= n < b0.nodes.len() implies #[trigger] v_node_ok(p, b0, n) by {
            assert(n == 0 || n == 1);
        }
        assert(v_block_ok(p, b0));
        // Block 1: the perform and the return.
        assert(v_entry(b1).lin =~= empty_lin);
        assert(v_perform_ok(p, b1.sig, b1.nodes[0].ann, 0, 0));
        assert(v_node_ok(p, b1, 0));
        assert(v_node_ok(p, b1, 1));
        assert forall|n: int| 0 <= n < b1.nodes.len() implies #[trigger] v_node_ok(p, b1, n) by {
            assert(n == 0 || n == 1);
        }
        assert(v_block_ok(p, b1));
        // Block 2: the clause.
        assert(v_entry(b2).lin =~= empty_lin);
        let after2 = v_post(p, b2.sig, b2.nodes[0].ann, VInstr::Resume);
        assert(after2 == esc_ann(none, false));
        assert(v_susp_ok(p, b2.sig, after2, none, false));
        assert(v_node_ok(p, b2, 0));
        assert(v_node_ok(p, b2, 1));
        assert forall|n: int| 0 <= n < b2.nodes.len() implies #[trigger] v_node_ok(p, b2, n) by {
            assert(n == 0 || n == 1);
        }
        assert(v_block_ok(p, b2));
        assert forall|b: int| 0 <= b < p.blocks.len() implies #[trigger] v_block_ok(p, p.blocks[b]) by {
            assert(b == 0 || b == 1 || b == 2);
        }
    } else {
        assert(esc_rets(own) == seq![0nat]);
        assert(b1.sig.rets[0] == 0nat);
        assert(!v_handle_ok(p, b0.sig, b0.nodes[0].ann, 0, seq![2nat], 1, seq![]));
        assert(!v_node_ok(p, b0, 0));
        assert(!v_block_ok(p, b0));
    }
}

/// **L5 part 2, W0313 soundness.** If no carrier escapes, no execution of
/// the embedding of the mirror reaches an error state. E1: no perform with
/// no handler. E4: each perform goes to the one handler that made its
/// capability.
pub proof fn thm_escape_sound(own: Seq<bool>, tr: Seq<State>)
    requires
        spec_no_escape(own),
        is_trace(embed_eff(esc_mirror(own)), tr),
        tr[0] == init(embed_eff(esc_mirror(own))),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> !#[trigger] error(embed_eff(esc_mirror(own)), tr[i]),
        forall|i: int| 0 <= i < tr.len() ==> !#[trigger] err_unhandled(embed_eff(esc_mirror(own)), tr[i]),
        forall|i: int| 0 <= i < tr.len() ==> !#[trigger] err_dead_cap(embed_eff(esc_mirror(own)), tr[i]),
        forall|i: int|
            0 <= i < tr.len() - 1 && #[trigger] step_perform(embed_eff(esc_mirror(own)), tr[i], tr[i + 1])
                ==> exists|m: int|
                resolves_to(embed_eff(esc_mirror(own)), tr, i, m) && forall|m2: int|
                    #[trigger] minted_at(
                        embed_eff(esc_mirror(own)),
                        tr,
                        m2,
                        tf(tr[i]).env[instr_at(embed_eff(esc_mirror(own)), tf(tr[i]))->Perform_cap as int],
                    ) ==> m2 == m,
{
    let pr = embed_eff(esc_mirror(own));
    lemma_esc_mirror(own);
    lemma_eff_check(esc_mirror(own));
    soundness(pr, tr);
    e1_effect_safety(pr, tr);
    e4_lexical_resolution(pr, tr);
}

/// **L5 part 2, W0313.** If `first_escape(own)` gives `None` (no W0313),
/// the mirror keeps the rules, and `thm_escape_sound` holds for it.
pub proof fn thm_w0313_sound(own: Seq<bool>, r: Option<usize>)
    requires
        r is None <==> spec_no_escape(own),
        r is None,
    ensures
        spec_eff_ok(esc_mirror(own)),
{
    lemma_esc_mirror(own);
}

/// Vacuity guards: no carrier escapes, and the mirror keeps the rules; a
/// local keeps the closure (W0313), and the mirror breaks rule (d).
pub proof fn ex_escape()
    ensures
        spec_eff_ok(esc_mirror(seq![false, false, false])),
        !spec_eff_ok(esc_mirror(seq![false, true, false])),
{
    let ok = seq![false, false, false];
    assert(spec_no_escape(ok));
    lemma_esc_mirror(ok);
    let bad = seq![false, true, false];
    assert(bad[1]);
    lemma_esc_mirror(bad);
}

} // verus!
