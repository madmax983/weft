//! # L4: the mirror of the effects fragment and the effects checker
//!
//! `crates/weft-verified/src/eff_embed.rs` has a mirror of the effects
//! fragment of a program (`VProg`, the view of `EffProg`) and the exec check
//! `eff_check`. If it returns `Ok`, `spec_eff_ok` holds. This file embeds the
//! view in the effects model (`embed_eff`) and proves:
//!
//! * `lemma_eff_check`: `spec_eff_ok(p)` gives `check(embed_eff(p))`. The
//!   annotation of each block is `e_ann`, built from the annotation of the
//!   mirror.
//! * `thm_eff_sound`: thus no execution of the embedding reaches an error
//!   state, and each state of it is final or has a next state (the
//!   theorems `soundness` and `no_stuck` of `proofs/effects`). The other
//!   theorems E2, E3 and E5 need only `check`, so they hold too.
//!
//! The embedding of a block with nodes `0 .. n` (one instruction each):
//!
//! ```text
//!   pc 0        goto 1                  (an edge can drop `k`)
//!   pc 2i + 1   the instruction of node i
//!   pc 2i + 2   goto (2j + 1 for each successor j of node i)
//!               (goto 2i + 1 for a `return` node: dead code)
//!   pc 2n + 1   return                  (dead code: the model needs it last)
//! ```
//!
//! A block whose node 0 is `resume` (`v_resume_first`) swaps pc 0 and pc 1:
//! pc 0 is the `resume` and pc 1 is `goto 2`. Then the model code of such
//! a clause starts with `resume`, as the near rule of the model needs
//! (`near_clauses`). The `resume` of node 0 needs `k`, so the edge from
//! pc 0 to node 0 drops nothing, and the state at pc 0 is the state of
//! node 0.
//!
//! The annotation: `entry` at pc 0, the state of node `i` at pc `2i + 1`,
//! `post` of it at pc `2i + 2`, and a state with no linear value at
//! pc `2n + 1`. For a block that starts with `resume`, pc 1 has the state
//! `post` of node 0. A slot of the mirror holds `None` or the `on abort` flag;
//! `e_lin` is its map.
//!
//! Limits: the theorem is about the mirror. The glue that makes the mirror
//! from the facts of a Weft program (`lin` from `live_linear`, `k` from
//! `moved` of the continuation) is not here and is not verified.

use vstd::prelude::*;
use crate::eff_embed::*;
use crate::effects::model::*;
use crate::effects::checker::*;
use crate::effects::own::{lemma_remove_all, lemma_seq_map};
use crate::effects::safety::soundness;
use crate::effects::progress::no_stuck;

verus! {

// ---------------------------------------------------------------------------
// The embedding
// ---------------------------------------------------------------------------

/// The mode of an operation of the mirror.
pub open spec fn mode_of(m: OpMode) -> Mode {
    match m {
        OpMode::Once => Mode::Once,
        OpMode::Multi => Mode::Multi,
        OpMode::Fail => Mode::Fail,
    }
}

/// The mode of the continuation of a block of the mirror.
pub open spec fn e_kmode(k: Option<OpMode>) -> Option<Mode> {
    match k {
        Some(m) => Some(mode_of(m)),
        None => None,
    }
}

/// The signature of a block of the mirror.
pub open spec fn e_sig(s: VSig) -> Sig {
    Sig { caps: s.caps, rets: s.rets, kmode: e_kmode(s.kmode), lins: s.lins, rups: s.rups, kept: s.kept, stops: s.stops, near: s.near }
}

/// The model instruction of a node.
pub open spec fn e_instr(i: VInstr) -> Instr {
    match i {
        VInstr::Acquire { slot, on_abort } => Instr::Acquire { slot, on_abort },
        VInstr::Consume { slot } => Instr::Consume { slot },
        VInstr::Call { block, caps, moves } => Instr::Call { block, caps, moves },
        VInstr::Handle { eff, clauses, body, moves } => Instr::Handle { eff, clauses, body, moves },
        VInstr::Perform { cap, op } => Instr::Perform { cap, op },
        VInstr::Resume => Instr::Resume,
        VInstr::Capture => Instr::Capture,
        VInstr::Return => Instr::Return,
    }
}

/// The targets of the `goto` after node `n`: the pc of the instruction of
/// each successor. In a block that starts with `resume`, an edge to node 0
/// goes to pc 0, so the edge runs the `resume` again.
pub open spec fn e_targets(b: VBlock, nd: VNode, n: int) -> Seq<nat> {
    if nd.instr is Return {
        seq![(2 * n + 1) as nat]
    } else {
        nd.succ.map_values(|m: nat| if m == 0 && v_resume_first(b) { 0nat } else { (2 * m + 1) as nat })
    }
}

/// The model code of a block.
pub open spec fn e_code(b: VBlock) -> Seq<Instr> {
    let nn = b.nodes.len() as int;
    Seq::new(
        (2 * nn + 2) as nat,
        |pc: int|
            if pc == 0 {
                if v_resume_first(b) {
                    Instr::Resume
                } else {
                    Instr::Goto { targets: seq![1nat] }
                }
            } else if pc == 2 * nn + 1 {
                Instr::Return
            } else if pc == 1 && v_resume_first(b) {
                Instr::Goto { targets: seq![2nat] }
            } else if pc % 2 == 1 {
                e_instr(b.nodes[(pc - 1) / 2].instr)
            } else {
                Instr::Goto { targets: e_targets(b, b.nodes[(pc - 2) / 2], (pc - 2) / 2) }
            },
    )
}

/// The model block of a block of the mirror.
pub open spec fn e_block(b: VBlock) -> Block {
    Block { sig: e_sig(b.sig), code: e_code(b) }
}

/// The model program of the mirror.
pub open spec fn embed_eff(p: VProg) -> Prog {
    Prog {
        effs: Map::new(Set::<nat>::range(0, p.effs.len()), |e: nat| p.effs[e as int].map_values(|m: OpMode| mode_of(m))),
        blocks: Map::new(Set::<nat>::range(0, p.blocks.len()), |b: nat| e_block(p.blocks[b as int])),
        main: p.main,
    }
}

/// The map of the live slots of the mirror.
pub open spec fn e_lin(lin: Seq<Option<bool>>) -> Map<Slot, bool> {
    Map::new(Set::<nat>::range(0, lin.len()).filter(|s: nat| v_live(lin, s)), |s: nat| lin[s as int]->Some_0)
}

/// The checker state of an annotation of the mirror.
pub open spec fn e_ss(a: VAnn) -> SS {
    SS { env: a.env, lin: e_lin(a.lin), k: a.k }
}

/// The annotation of the model code of block `b`.
pub open spec fn e_ann(p: VProg, b: VBlock) -> Seq<SS> {
    let nn = b.nodes.len() as int;
    Seq::new(
        (2 * nn + 2) as nat,
        |pc: int|
            if pc == 0 {
                entry(e_sig(b.sig))
            } else if pc == 2 * nn + 1 {
                SS { env: b.sig.caps, lin: Map::empty(), k: false }
            } else if pc == 1 && v_resume_first(b) {
                post(embed_eff(p), e_sig(b.sig), e_ss(b.nodes[0].ann), Instr::Resume)
            } else if pc % 2 == 1 {
                e_ss(b.nodes[(pc - 1) / 2].ann)
            } else {
                post(
                    embed_eff(p),
                    e_sig(b.sig),
                    e_ss(b.nodes[(pc - 2) / 2].ann),
                    e_instr(b.nodes[(pc - 2) / 2].instr),
                )
            },
    )
}

/// The annotation of the model for each block.
pub open spec fn e_anns(p: VProg) -> Map<BlockId, Seq<SS>> {
    Map::new(Set::<nat>::range(0, p.blocks.len()), |b: nat| e_ann(p, p.blocks[b as int]))
}

// ---------------------------------------------------------------------------
// The rules, one by one
// ---------------------------------------------------------------------------

/// The modes of the effects are the same.
pub proof fn lemma_has_mode(p: VProg, e: nat, m: OpMode)
    ensures
        has_mode(embed_eff(p), e, mode_of(m)) == v_has_mode(p, e, m),
{
    let pr = embed_eff(p);
    if v_has_mode(p, e, m) {
        let o = choose|o: int| 0 <= o < p.effs[e as int].len() && #[trigger] p.effs[e as int][o] == m;
        assert(pr.effs[e][o] == mode_of(m));
    }
    if has_mode(pr, e, mode_of(m)) {
        let o = choose|o: int| 0 <= o < pr.effs[e].len() && #[trigger] pr.effs[e][o] == mode_of(m);
        assert(mode_of(p.effs[e as int][o]) == mode_of(m));
        assert(p.effs[e as int][o] == m);
    }
}

/// `any_mode` is the same.
pub proof fn lemma_any_mode(p: VProg, es: Seq<nat>, m: OpMode)
    ensures
        any_mode(embed_eff(p), es, mode_of(m)) == v_any_mode(p, es, m),
{
    let pr = embed_eff(p);
    if v_any_mode(p, es, m) {
        let j = choose|j: int| 0 <= j < es.len() && #[trigger] v_has_mode(p, es[j], m);
        lemma_has_mode(p, es[j], m);
        assert(has_mode(pr, es[j], mode_of(m)));
    }
    if any_mode(pr, es, mode_of(m)) {
        let j = choose|j: int| 0 <= j < es.len() && #[trigger] has_mode(pr, es[j], mode_of(m));
        lemma_has_mode(p, es[j], m);
        assert(v_has_mode(p, es[j], m));
    }
}

/// The suspension rules of the mirror give the rules of the model.
pub proof fn lemma_susp(p: VProg, sig: VSig, after: VAnn, ups: Seq<nat>, own: bool)
    requires
        v_susp_ok(p, sig, after, ups, own),
    ensures
        susp_ok(embed_eff(p), e_sig(sig), e_ss(after), ups, own),
{
    lemma_any_mode(p, ups, OpMode::Once);
    lemma_any_mode(p, ups, OpMode::Fail);
    lemma_any_mode(p, ups, OpMode::Multi);
    let ss = e_ss(after);
    if v_any_mode(p, ups, OpMode::Once) || v_any_mode(p, ups, OpMode::Fail) {
        lemma_abort_rule(sig, after, own);
    }
    if v_any_mode(p, ups, OpMode::Multi) {
        assert forall|sl: Slot| !#[trigger] ss.lin.contains_key(sl) by {
            if sl < after.lin.len() {
                assert(after.lin[sl as int] is None);
            }
        }
    }
}

/// The abort rule of the mirror gives the abort rule of the model.
pub proof fn lemma_abort_rule(sig: VSig, a: VAnn, own: bool)
    requires
        v_abort_rule(sig, a.lin, own),
    ensures
        abort_rule(e_sig(sig), e_ss(a), own),
{
    let lin = a.lin;
    let m = e_lin(lin);
    if own {
        assert forall|sl: Slot| #[trigger] m.contains_key(sl) implies m[sl] || is_kept(e_sig(sig), sl) by {
            assert(lin[sl as int] != Some(false) || v_is_kept(sig, sl as int));
        }
    } else {
        assert forall|sl: Slot| #[trigger] m.contains_key(sl) implies m[sl] by {
            assert(lin[sl as int] != Some(false));
        }
    }
}

/// An inert block of the mirror is an inert block of the model.
pub proof fn lemma_inert(p: VProg, b: nat)
    requires
        v_inert(p, b),
    ensures
        inert(embed_eff(p), b),
{
    let pr = embed_eff(p);
    let vb = p.blocks[b as int];
    let code = pr.blocks[b].code;
    let nn = vb.nodes.len() as int;
    assert(pr.blocks[b] == e_block(vb));
    if nn > 0 {
        assert(!(vb.nodes[0].instr is Resume));
    }
    assert forall|pc: int| 0 <= pc < code.len() implies !(#[trigger] code[pc] is Perform) && !(code[pc] is Handle)
        && !(code[pc] is Resume) && (code[pc] is Call ==> code[pc]->Call_caps.len() == 0) by {
        if pc == 0 {
        } else if pc == 2 * nn + 1 {
        } else {
            lemma_pc(nn, pc);
            if pc % 2 == 1 {
                lemma_code_at(vb, (pc - 1) / 2);
            } else {
                lemma_code_at(vb, (pc - 2) / 2);
            }
        }
    }
}

/// The state after an instruction is the same.
pub proof fn lemma_post(p: VProg, sig: VSig, a: VAnn, i: VInstr)
    requires
        v_instr_ok(p, sig, a, i),
    ensures
        e_ss(v_post(p, sig, a, i)) == post(embed_eff(p), e_sig(sig), e_ss(a), e_instr(i)),
{
    let pr = embed_eff(p);
    let x = e_ss(v_post(p, sig, a, i));
    let y = post(pr, e_sig(sig), e_ss(a), e_instr(i));
    match i {
        VInstr::Acquire { slot, on_abort } => {
            assert(x.lin =~= y.lin);
        },
        VInstr::Consume { slot } => {
            assert(x.lin =~= y.lin);
        },
        VInstr::Call { block, caps, moves } => {
            assert(pr.blocks[block].sig.rets == p.blocks[block as int].sig.rets);
            assert(x.env =~= y.env);
            lemma_remove_all(e_lin(a.lin), moves);
            let rl = v_remove_moves(a.lin, moves);
            assert forall|sl: Slot| #[trigger] x.lin.contains_key(sl) == y.lin.contains_key(sl) by {
                if sl < a.lin.len() {
                    assert(rl[sl as int] == if moves.contains(sl) {
                        None
                    } else {
                        a.lin[sl as int]
                    });
                }
            }
            assert forall|sl: Slot| #[trigger] x.lin.contains_key(sl) implies x.lin[sl] == y.lin[sl] by {
                assert(rl[sl as int] == a.lin[sl as int]);
            }
            assert(x.lin =~= y.lin);
        },
        VInstr::Handle { eff, clauses, body, moves } => {
            assert(pr.blocks[body].sig.rets == p.blocks[body as int].sig.rets);
            assert(x.env =~= y.env);
            lemma_remove_all(e_lin(a.lin), moves);
            let rl = v_remove_moves(a.lin, moves);
            assert forall|sl: Slot| #[trigger] x.lin.contains_key(sl) == y.lin.contains_key(sl) by {
                if sl < a.lin.len() {
                    assert(rl[sl as int] == if moves.contains(sl) {
                        None
                    } else {
                        a.lin[sl as int]
                    });
                }
            }
            assert forall|sl: Slot| #[trigger] x.lin.contains_key(sl) implies x.lin[sl] == y.lin[sl] by {
                assert(rl[sl as int] == a.lin[sl as int]);
            }
            assert(x.lin =~= y.lin);
        },
        _ => {},
    }
}

/// A block of the mirror that is quiet after each perform embeds as one.
pub proof fn lemma_quiet_body(p: VProg, b: nat)
    requires
        v_quiet_body(p, b),
    ensures
        quiet_body(embed_eff(p), b),
{
    let pr = embed_eff(p);
    let vb = p.blocks[b as int];
    let code = pr.blocks[b].code;
    let nn = vb.nodes.len() as int;
    assert(pr.blocks[b] == e_block(vb));
    if nn > 0 {
        assert(v_quiet_node(p, b, 0));
        assert(!(vb.nodes[0].instr is Resume));
    }
    assert forall|pc: int| 0 <= pc < code.len() implies (#[trigger] code[pc] is Perform && quiet_at(code, pc + 1))
        || code[pc] is Goto || code[pc] is Return by {
        if pc == 0 {
        } else if pc == 2 * nn + 1 {
        } else {
            lemma_pc(nn, pc);
            if pc % 2 == 1 {
                let n = (pc - 1) / 2;
                let nd = vb.nodes[n];
                lemma_code_at(vb, n);
                assert(v_quiet_node(p, b, n));
                if nd.instr is Perform {
                    assert(code[pc + 1] == (Instr::Goto { targets: e_targets(vb, nd, n) }));
                    let ts = e_targets(vb, nd, n);
                    assert forall|i: int| 0 <= i < ts.len() implies #[trigger] ts[i] < code.len() && code[ts[i] as int] is Return by {
                        let m = nd.succ[i] as int;
                        assert(ts[i] == 2 * m + 1);
                        lemma_code_at(vb, m);
                    }
                }
            } else {
                let n = (pc - 2) / 2;
                lemma_code_at(vb, n);
            }
        }
    }
}

/// The rules of an instruction of the mirror give the rules of the model.
pub proof fn lemma_instr(p: VProg, sig: VSig, a: VAnn, i: VInstr)
    requires
        v_instr_ok(p, sig, a, i),
    ensures
        instr_ok(embed_eff(p), e_sig(sig), e_ss(a), e_instr(i)),
{
    let pr = embed_eff(p);
    let ss = e_ss(a);
    lemma_post(p, sig, a, i);
    match i {
        VInstr::Acquire { slot, .. } => {},
        VInstr::Consume { slot } => {},
        VInstr::Call { block, caps, moves } => {
            let cs = p.blocks[block as int].sig;
            assert(pr.blocks[block].sig == e_sig(cs));
            lemma_susp(p, sig, v_post(p, sig, a, i), cs.caps, v_stops_only(sig, caps));
            assert(crate::effects::checker::stops_only(e_sig(sig), caps) == v_stops_only(sig, caps));
            assert forall|j: int| 0 <= j < caps.len() && #[trigger] crate::effects::model::is_stop(pr.blocks[block].sig, j)
                implies crate::effects::model::is_stop(e_sig(sig), caps[j] as int) by {
                assert(v_is_stop(cs, j));
            }
            assert forall|j: int| 0 <= j < moves.len() implies ss.lin.contains_key(#[trigger] moves[j])
                && ss.lin[moves[j]] == pr.blocks[block].sig.lins[j] by {
                assert(v_live(a.lin, moves[j]));
            }
        },
        VInstr::Handle { eff, clauses, body, moves } => {
            let bs = p.blocks[body as int].sig;
            assert(pr.blocks[body].sig == e_sig(bs));
            lemma_susp(p, sig, v_post(p, sig, a, i), a.env, false);
            assert forall|j: int| 0 <= j < ss.env.len() && #[trigger] crate::effects::model::is_stop(pr.blocks[body].sig, j)
                implies crate::effects::model::is_stop(e_sig(sig), j) by {
                assert(v_is_stop(bs, j));
            }
            if crate::effects::model::is_stop(e_sig(bs), ss.env.len() as int) {
                assert(v_is_stop(bs, a.env.len() as int));
                assert forall|o: int| 0 <= o < clauses.len() implies #[trigger] inert(pr, clauses[o]) by {
                    lemma_inert(p, clauses[o]);
                }
            }
            assert forall|j: int| 0 <= j < moves.len() implies ss.lin.contains_key(#[trigger] moves[j])
                && ss.lin[moves[j]] == pr.blocks[body].sig.lins[j] by {
                assert(v_live(a.lin, moves[j]));
            }
            assert forall|o: int| 0 <= o < clauses.len() implies pr.blocks.contains_key(#[trigger] clauses[o]) && {
                let sg = pr.blocks[clauses[o]].sig;
                &&& sg.caps == ss.env
                &&& sg.rets == Seq::<nat>::empty()
                &&& sg.kmode == Some(pr.effs[eff][o])
                &&& sg.lins == Seq::<bool>::empty()
                &&& sg.stops == Seq::<bool>::empty()
                &&& !sg.near
            } by {
                assert(v_clause_ok(p, a.env, eff, clauses[o], o));
                let cs = p.blocks[clauses[o] as int].sig;
                assert(cs.rets =~= Seq::<nat>::empty());
                assert(cs.lins =~= Seq::<bool>::empty());
                assert(cs.stops =~= Seq::<bool>::empty());
                assert(pr.effs[eff][o] == mode_of(p.effs[eff as int][o]));
            }
            if bs.near {
                assert(v_near_clauses(p, clauses));
                assert forall|o: int| 0 <= o < clauses.len() implies {
                    let code = pr.blocks[#[trigger] clauses[o]].code;
                    &&& code.len() > 0
                    &&& code[0] is Resume
                } by {
                    let cb = p.blocks[clauses[o] as int];
                    assert(clauses[o] < p.blocks.len() && v_resume_first(cb));
                    assert(pr.blocks[clauses[o]] == e_block(cb));
                    lemma_code_at(cb, 0);
                }
                assert(near_clauses(pr, clauses));
            }
            assert(rups_quiet(pr, clauses, body)) by {
                assert forall|o: int| 0 <= o < clauses.len() && (#[trigger] pr.blocks[clauses[o]]).sig.rups is Some implies quiet_body(pr, body) by {
                    assert(v_clause_ok(p, a.env, eff, clauses[o], o));
                    assert(pr.blocks[clauses[o]].sig == e_sig(p.blocks[clauses[o] as int].sig));
                    assert(p.blocks[clauses[o] as int].sig.rups is Some);
                    lemma_quiet_body(p, body);
                }
            }
        },
        VInstr::Perform { cap, op } => {
            let e = a.env[cap as int];
            assert(pr.effs[e][op as int] == mode_of(p.effs[e as int][op as int]));
            if p.effs[e as int][op as int] == OpMode::Once && v_near_cap(sig, cap) {
                assert(near_cap(e_sig(sig), cap as int));
            } else if p.effs[e as int][op as int] == OpMode::Multi {
                assert forall|sl: Slot| !#[trigger] ss.lin.contains_key(sl) by {
                    if sl < a.lin.len() {
                        assert(a.lin[sl as int] is None);
                    }
                }
            } else {
                lemma_abort_rule(sig, a, v_is_stop(sig, cap as int));
            }
        },
        VInstr::Resume => {
            assert(v_resume_ups(sig, a.env) =~= resume_ups(e_sig(sig), ss.env));
            lemma_susp(p, sig, v_post(p, sig, a, i), v_resume_ups(sig, a.env), false);
        },
        VInstr::Capture => {},
        VInstr::Return => {
            assert forall|sl: Slot| !#[trigger] ss.lin.contains_key(sl) by {
                if sl < a.lin.len() {
                    assert(a.lin[sl as int] is None);
                }
            }
        },
    }
}

/// An edge of the mirror is an edge of the model.
pub proof fn lemma_flows(a: VAnn, b: VAnn)
    requires
        v_flows(a, b),
    ensures
        flows(e_ss(a), e_ss(b)),
{
}

/// The entry state is the same.
pub proof fn lemma_entry(b: VBlock)
    requires
        b.sig.lins.len() <= b.nslots,
    ensures
        e_ss(v_entry(b)) == entry(e_sig(b.sig)),
{
    lemma_seq_map(b.sig.lins);
    let l = e_lin(v_entry(b).lin);
    assert forall|s: Slot| #[trigger] l.contains_key(s) == seq_map(b.sig.lins).contains_key(s) by {}
    assert(l =~= seq_map(b.sig.lins));
}

/// The pc of the model code: the entry, a node, the `goto` after a node, or the last `return`.
pub proof fn lemma_pc(nn: int, pc: int)
    requires
        0 < pc < 2 * nn + 1,
    ensures
        pc % 2 == 1 ==> pc == 2 * ((pc - 1) / 2) + 1 && 0 <= (pc - 1) / 2 < nn,
        pc % 2 != 1 ==> pc == 2 * ((pc - 2) / 2) + 2 && 0 <= (pc - 2) / 2 < nn,
{
}

/// The code at the pcs of node `n`.
pub proof fn lemma_code_at(b: VBlock, n: int)
    requires
        0 <= n < b.nodes.len(),
    ensures
        !(n == 0 && v_resume_first(b)) ==> e_code(b)[2 * n + 1] == e_instr(b.nodes[n].instr),
        n == 0 && v_resume_first(b) ==> e_code(b)[0] == Instr::Resume && e_code(b)[1] == (Instr::Goto { targets: seq![2nat] }),
        e_code(b)[2 * n + 2] == (Instr::Goto { targets: e_targets(b, b.nodes[n], n) }),
        e_code(b).len() == 2 * b.nodes.len() + 2,
{
    assert((2 * n + 1) % 2 == 1);
    assert((2 * n + 1 - 1) / 2 == n);
    assert((2 * n + 2) % 2 == 0);
    assert((2 * n + 2 - 2) / 2 == n);
}

/// The embedding is faithful on the edges: each target of the `goto` after
/// node `n` is the pc of the instruction of its successor. (A block that
/// starts with `resume` has that instruction at pc 0, not at pc 1.)
pub proof fn lemma_edge_target(b: VBlock, n: int, i: int)
    requires
        0 <= n < b.nodes.len(),
        !(b.nodes[n].instr is Return),
        0 <= i < b.nodes[n].succ.len(),
        b.nodes[n].succ[i] < b.nodes.len(),
    ensures
        e_targets(b, b.nodes[n], n)[i] < e_code(b).len(),
        e_code(b)[e_targets(b, b.nodes[n], n)[i] as int] == e_instr(b.nodes[b.nodes[n].succ[i] as int].instr),
{
    let m = b.nodes[n].succ[i] as int;
    lemma_code_at(b, m);
}

/// The annotation at the pcs of node `n`.
pub proof fn lemma_ann_at(p: VProg, b: VBlock, n: int)
    requires
        0 <= n < b.nodes.len(),
    ensures
        !(n == 0 && v_resume_first(b)) ==> e_ann(p, b)[2 * n + 1] == e_ss(b.nodes[n].ann),
        n == 0 && v_resume_first(b) ==> e_ann(p, b)[1] == post(embed_eff(p), e_sig(b.sig), e_ss(b.nodes[0].ann), Instr::Resume),
        e_ann(p, b)[2 * n + 2] == post(embed_eff(p), e_sig(b.sig), e_ss(b.nodes[n].ann), e_instr(b.nodes[n].instr)),
        e_ann(p, b).len() == 2 * b.nodes.len() + 2,
{
    assert((2 * n + 1) % 2 == 1);
    assert((2 * n + 1 - 1) / 2 == n);
    assert((2 * n + 2) % 2 == 0);
    assert((2 * n + 2 - 2) / 2 == n);
}

/// For a block that starts with `resume`, the entry state is the state of
/// node 0: the `resume` needs `k`, so the edge drops nothing.
pub proof fn lemma_rf_entry(p: VProg, b: VBlock)
    requires
        v_block_ok(p, b),
        v_resume_first(b),
    ensures
        entry(e_sig(b.sig)) == e_ss(b.nodes[0].ann),
{
    assert(v_node_ok(p, b, 0));
    lemma_entry(b);
    let x = v_entry(b);
    let y = b.nodes[0].ann;
    assert(y.k);
    assert(x.env == y.env && x.lin == y.lin && x.k == y.k);
    assert(e_ss(x) == e_ss(y));
}

/// The annotation `e_ann` keeps the rules of the model for block `bi`.
pub proof fn lemma_ann_ok(p: VProg, bi: nat)
    requires
        spec_eff_ok(p),
        bi < p.blocks.len(),
    ensures
        ann_ok(embed_eff(p), bi, e_ann(p, p.blocks[bi as int])),
{
    let pr = embed_eff(p);
    let b = p.blocks[bi as int];
    let blk = pr.blocks[bi];
    let a = e_ann(p, b);
    let nn = b.nodes.len() as int;
    let rf = v_resume_first(b);
    assert(v_block_ok(p, b));
    assert(blk == e_block(b));
    assert(a.len() == blk.code.len());
    if rf {
        lemma_rf_entry(p, b);
        lemma_code_at(b, 0);
        lemma_ann_at(p, b, 0);
        assert(v_node_ok(p, b, 0));
        lemma_instr(p, b.sig, b.nodes[0].ann, b.nodes[0].instr);
        assert(a[0] == e_ss(b.nodes[0].ann));
        assert(e_instr(b.nodes[0].instr) == Instr::Resume);
    }
    assert forall|pc: int| 0 <= pc < a.len() implies #[trigger] instr_ok(pr, blk.sig, a[pc], blk.code[pc]) by {
        if pc == 0 {
        } else if pc == 2 * nn + 1 {
        } else {
            lemma_pc(nn, pc);
            if pc % 2 == 1 {
                let n = (pc - 1) / 2;
                lemma_code_at(b, n);
                lemma_ann_at(p, b, n);
                assert(v_node_ok(p, b, n));
                lemma_instr(p, b.sig, b.nodes[n].ann, b.nodes[n].instr);
            } else {
                let n = (pc - 2) / 2;
                lemma_code_at(b, n);
                lemma_ann_at(p, b, n);
                assert(v_node_ok(p, b, n));
            }
        }
    }
    assert forall|pc: int|
        0 <= pc < a.len() - 1 && !(blk.code[pc] is Goto) implies #[trigger] a[pc + 1] == post(
        pr,
        blk.sig,
        a[pc],
        blk.code[pc],
    ) by {
        if pc == 0 {
        } else {
            lemma_pc(nn, pc);
            if pc % 2 == 1 {
                let n = (pc - 1) / 2;
                lemma_code_at(b, n);
                lemma_ann_at(p, b, n);
            } else {
                let n = (pc - 2) / 2;
                lemma_code_at(b, n);
            }
        }
    }
    assert forall|pc: int, i: int|
        0 <= pc < a.len() && blk.code[pc] is Goto && 0 <= i < blk.code[pc]->Goto_targets.len() implies #[trigger] blk.code[pc]->Goto_targets[i]
        < a.len() && flows(a[pc], a[blk.code[pc]->Goto_targets[i] as int]) by {
        if pc == 0 {
            lemma_ann_at(p, b, 0);
            lemma_entry(b);
            lemma_flows(v_entry(b), b.nodes[0].ann);
        } else if pc == 2 * nn + 1 {
        } else {
            lemma_pc(nn, pc);
            if pc % 2 == 1 {
                let n = (pc - 1) / 2;
                lemma_code_at(b, n);
                lemma_ann_at(p, b, n);
            } else {
                let n = (pc - 2) / 2;
                let nd = b.nodes[n];
                lemma_code_at(b, n);
                lemma_ann_at(p, b, n);
                assert(v_node_ok(p, b, n));
                if nd.instr is Return {
                    assert(post(pr, blk.sig, e_ss(nd.ann), e_instr(nd.instr)) == e_ss(nd.ann));
                } else {
                    let m = nd.succ[i] as int;
                    lemma_ann_at(p, b, m);
                    lemma_post(p, b.sig, nd.ann, nd.instr);
                    lemma_flows(v_post(p, b.sig, nd.ann, nd.instr), b.nodes[m].ann);
                    if m == 0 && rf {
                        // The edge goes to pc 0, the `resume`: its state is
                        // `entry`, the state of node 0.
                        assert(blk.code[pc]->Goto_targets[i] == 0);
                        lemma_rf_entry(p, b);
                    } else {
                        assert(blk.code[pc]->Goto_targets[i] == 2 * m + 1);
                    }
                }
            }
        }
    }
}

/// **L4.** A mirror that keeps the rules embeds as a program that the
/// effects checker accepts.
pub proof fn lemma_eff_check(p: VProg)
    requires
        spec_eff_ok(p),
    ensures
        check(embed_eff(p)),
{
    let pr = embed_eff(p);
    let anns = e_anns(p);
    assert forall|b: BlockId| #[trigger] pr.blocks.contains_key(b) implies anns.contains_key(b) && ann_ok(
        pr,
        b,
        anns[b],
    ) by {
        lemma_ann_ok(p, b);
    }
    assert(anns_ok(pr, anns));
    let the = the_anns(pr);
    assert(anns_ok(pr, the));
    let ms = p.blocks[p.main as int].sig;
    assert(ms.caps =~= Seq::<nat>::empty());
    assert(ms.rets =~= Seq::<nat>::empty());
    assert(ms.kept =~= Seq::<bool>::empty());
    assert(ms.stops =~= Seq::<bool>::empty());
    assert(ms.lins =~= Seq::<bool>::empty());
    assert forall|b: BlockId| pr.blocks.contains_key(b) implies #[trigger] block_ok(pr, b) by {
        let vb = p.blocks[b as int];
        assert(v_block_ok(p, vb));
        let nn = vb.nodes.len() as int;
        assert(pr.blocks[b].code[2 * nn + 1] is Return);
    }
}

/// **L4 soundness.** No execution of the embedding of a mirror that keeps
/// the rules reaches an error state, and each state of it is final or has a
/// next state.
pub proof fn thm_eff_sound(p: VProg, tr: Seq<State>)
    requires
        spec_eff_ok(p),
        is_trace(embed_eff(p), tr),
        tr[0] == init(embed_eff(p)),
    ensures
        forall|i: int| 0 <= i < tr.len() ==> !#[trigger] error(embed_eff(p), tr[i]),
        forall|i: int|
            #![trigger tr[i]]
            0 <= i < tr.len() ==> final_state(tr[i]) || exists|s2: State| #[trigger] step(embed_eff(p), tr[i], s2),
{
    lemma_eff_check(p);
    soundness(embed_eff(p), tr);
    no_stuck(embed_eff(p), tr);
}

// ---------------------------------------------------------------------------
// W0504: the decision of the type pass gives the rule of the model
// ---------------------------------------------------------------------------

/// The result of `rejected_uses(mode, uses)` (its exact postcondition).
pub open spec fn rejected(mode: OpMode, uses: Seq<nat>) -> Seq<nat> {
    if v_resume_allowed(Some(mode)) {
        Seq::empty()
    } else {
        uses
    }
}

/// W0504 passes on block `b` of the mirror: each `resume` node and each
/// `capture` node of the block is one of the uses `uses` of its
/// continuation, and for a clause
/// the decision `rejected_uses` of the type pass rejects no use.
pub open spec fn w0504_passes(b: VBlock, uses: Seq<nat>) -> bool {
    &&& forall|n: int| 0 <= n < b.nodes.len() && uses_k(e_instr((#[trigger] b.nodes[n]).instr)) ==> uses.contains(n as nat)
    &&& forall|m: OpMode| b.sig.kmode == Some(m) ==> #[trigger] rejected(m, uses).len() == 0
}

/// **W0504.** If the decision passes on each block of the mirror, the
/// embedding has no `resume` in a clause of a `fail` operation: no state of
/// it (reachable or not) is `err_resume_fail`. This is the hypothesis of
/// the model for the mode `Fail`: with `check`, the theorems E1 to E5 hold
/// (`thm_eff_sound`).
pub proof fn thm_w0504_hyp(p: VProg, uses: Seq<Seq<nat>>, s: State)
    requires
        uses.len() == p.blocks.len(),
        forall|b: int| 0 <= b < p.blocks.len() ==> #[trigger] w0504_passes(p.blocks[b], uses[b]),
    ensures
        !err_resume_fail(embed_eff(p), s),
{
    let pr = embed_eff(p);
    if err_resume_fail(pr, s) {
        let f = tf(s);
        let bi = f.block;
        let b = p.blocks[bi as int];
        let nn = b.nodes.len() as int;
        let pc = f.pc as int;
        assert(pr.blocks.contains_key(bi));
        assert(pr.blocks[bi] == e_block(b));
        assert(uses_k(pr.blocks[bi].code[pc]));
        assert(pc != 2 * nn + 1);
        if pc == 0 {
            // A block that starts with `resume`: the `resume` of node 0.
            assert(v_resume_first(b));
            lemma_code_at(b, 0);
            assert(uses_k(e_instr(b.nodes[0].instr)));
            assert(w0504_passes(b, uses[bi as int]));
            assert(uses[bi as int].contains(0nat));
            assert(e_kmode(b.sig.kmode) == Some(Mode::Fail));
            assert(b.sig.kmode == Some(OpMode::Fail));
            assert(rejected(OpMode::Fail, uses[bi as int]).len() == 0);
        } else if pc % 2 == 1 {
            lemma_pc(nn, pc);
            let n = (pc - 1) / 2;
            lemma_code_at(b, n);
            assert(uses_k(e_instr(b.nodes[n].instr)));
            assert(w0504_passes(b, uses[bi as int]));
            assert(uses[bi as int].contains(n as nat));
            assert(e_kmode(b.sig.kmode) == Some(Mode::Fail));
            assert(b.sig.kmode == Some(OpMode::Fail));
            assert(rejected(OpMode::Fail, uses[bi as int]).len() == 0);
        } else {
            lemma_pc(nn, pc);
            let n = (pc - 2) / 2;
            lemma_code_at(b, n);
        }
    }
}

/// The rule of `resume` and of `capture` in `eff_check` is the same
/// decision (`resume_allowed`): in a mirror that keeps the rules, each
/// `resume` node and each `capture` node is in a block whose continuation
/// the decision allows.
pub proof fn lemma_eff_ok_w0504(p: VProg, bi: int, n: int)
    requires
        spec_eff_ok(p),
        0 <= bi < p.blocks.len(),
        0 <= n < p.blocks[bi].nodes.len(),
        uses_k(e_instr(p.blocks[bi].nodes[n].instr)),
    ensures
        v_resume_allowed(p.blocks[bi].sig.kmode),
        rejected(p.blocks[bi].sig.kmode->Some_0, seq![n as nat]).len() == 0,
{
    assert(v_block_ok(p, p.blocks[bi]));
    assert(v_node_ok(p, p.blocks[bi], n));
}

} // verus!
