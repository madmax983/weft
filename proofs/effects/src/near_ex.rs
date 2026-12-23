//! # Vacuity guards: a near capability
//!
//! A `handle` moves a linear value with no `on abort` into its body. The
//! clause of the handler resumes first, and the body is near
//! (`Sig::near`). The body performs through its own capability, then
//! consumes the value (track P, "near capabilities").
//!
//! * `example_near_checks`, `example_near_trace`, `example_near_sound`: the
//!   checker accepts the program, and a full execution of it meets every
//!   hypothesis of the theorems. The perform is a near step: the value
//!   stays live, the body consumes it, and the program ends.
//! * `example_far_rejected`: the same program with a body that is not near.
//!   The checker rejects it (the abort rule at the perform), as a cancel
//!   there can abort the value.
//! * `example_near_return_rejected`: the body is near, but the clause
//!   returns with no `resume`. The checker rejects it (the near rule at the
//!   `handle`).

#![allow(non_snake_case)]

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::line::*;
use super::safety::*;
use super::lexical::*;

verus! {

/// The effect `E`: one `once` operation.
pub open spec fn NE() -> EffId {
    0
}

/// The main block.
pub open spec fn NMAIN() -> BlockId {
    0
}

/// The handled body.
pub open spec fn NBODY() -> BlockId {
    1
}

/// The clause.
pub open spec fn NCLAUSE() -> BlockId {
    2
}

/// `handle E { op => clause } in body`, which moves slot 0 into the body.
pub open spec fn nhandle() -> Instr {
    Instr::Handle { eff: NE(), clauses: seq![NCLAUSE()], body: NBODY(), moves: seq![0nat] }
}

/// `acquire x (no on abort) ; handle E { op => clause } in body(x) ; return`
pub open spec fn nmain() -> Seq<Instr> {
    seq![Instr::Acquire { slot: 0, on_abort: false }, nhandle(), Instr::Return]
}

/// `perform E.op ; consume x ; return`
pub open spec fn nbody() -> Seq<Instr> {
    seq![Instr::Perform { cap: 0, op: 0 }, Instr::Consume { slot: 0 }, Instr::Return]
}

/// `resume ; return`
pub open spec fn nclause() -> Seq<Instr> {
    seq![Instr::Resume, Instr::Return]
}

/// The program: the `near` flag of the body and the code of the clause.
pub open spec fn p_near(near: bool, clause: Seq<Instr>) -> Prog {
    Prog {
        effs: map![NE() => seq![Mode::Once]],
        blocks: map![
            NMAIN() => Block { sig: Sig { caps: seq![], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }, code: nmain() },
            NBODY() => Block { sig: Sig { caps: seq![NE()], rets: seq![], kmode: None, lins: seq![false], rups: None, kept: seq![], stops: seq![], near }, code: nbody() },
            NCLAUSE() => Block { sig: Sig { caps: seq![], rets: seq![], kmode: Some(Mode::Once), lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }, code: clause },
        ],
        main: NMAIN(),
    }
}

/// The accepted program.
pub open spec fn p_near_ok() -> Prog {
    p_near(true, nclause())
}

/// The state of the body at its entry: the value is live with no `on abort`.
pub proof fn lemma_nbody_entry(near: bool, clause: Seq<Instr>)
    ensures
        ss_line(p_near(near, clause), NBODY(), 0) == (SS {
            env: seq![NE()],
            lin: Map::<Slot, bool>::empty().insert(0, false),
            k: false,
        }),
{
    assert(seq![false].drop_last() =~= Seq::<bool>::empty());
    assert(seq_map(seq![false]) == seq_map(Seq::<bool>::empty()).insert(0, false));
}

/// The checker accepts the program.
pub proof fn example_near_checks()
    ensures
        check(p_near_ok()),
{
    let prog = p_near_ok();
    assert(prog.blocks.dom() =~= set![NMAIN(), NBODY(), NCLAUSE()]);
    // main
    let msig = prog.blocks[NMAIN()].sig;
    let m0 = ss_line(prog, NMAIN(), 0);
    let m1 = ss_line(prog, NMAIN(), 1);
    let m2 = ss_line(prog, NMAIN(), 2);
    assert(m0 == SS { env: seq![], lin: Map::empty(), k: false });
    assert(m1 == SS { env: seq![], lin: Map::<Slot, bool>::empty().insert(0, false), k: false });
    assert(handle_ret_effs(prog, seq![], NE(), NBODY()) =~= Seq::<EffId>::empty());
    assert(remove_all(m1.lin, seq![0nat]) == remove_all(m1.lin, seq![0nat].drop_last()).remove(0));
    assert(seq![0nat].drop_last() =~= Seq::<Slot>::empty());
    assert(m2.lin =~= Map::<Slot, bool>::empty());
    assert(m2.env =~= Seq::<EffId>::empty());
    assert(clause_sig_ok(prog, m1.env, NE(), seq![NCLAUSE()]));
    assert(near_clauses(prog, seq![NCLAUSE()]));
    assert(seq![0nat].no_duplicates());
    assert(!any_mode(prog, m1.env, Mode::Once));
    assert(!any_mode(prog, m1.env, Mode::Fail));
    assert(!any_mode(prog, m1.env, Mode::Multi));
    assert(instr_ok_line(prog, msig, m1, nhandle()));
    assert forall|pc: nat| pc < nmain().len() implies #[trigger] instr_ok_line(
        prog,
        msig,
        ss_line(prog, NMAIN(), pc),
        prog.blocks[NMAIN()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else {
            assert(pc == 2);
        }
    }
    assert(block_ok_line(prog, NMAIN()));
    // body: the perform through the own near capability needs no `on abort`
    let bsig = prog.blocks[NBODY()].sig;
    lemma_nbody_entry(true, nclause());
    let b0 = ss_line(prog, NBODY(), 0);
    let b1 = ss_line(prog, NBODY(), 1);
    let b2 = ss_line(prog, NBODY(), 2);
    assert(b1 == b0);
    assert(b2.lin =~= Map::<Slot, bool>::empty());
    assert(near_cap(bsig, 0));
    assert(instr_ok_line(prog, bsig, b0, Instr::Perform { cap: 0, op: 0 }));
    assert forall|pc: nat| pc < nbody().len() implies #[trigger] instr_ok_line(
        prog,
        bsig,
        ss_line(prog, NBODY(), pc),
        prog.blocks[NBODY()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else {
            assert(pc == 2);
        }
    }
    assert(block_ok_line(prog, NBODY()));
    // clause
    let csig = prog.blocks[NCLAUSE()].sig;
    let c0 = ss_line(prog, NCLAUSE(), 0);
    let c1 = ss_line(prog, NCLAUSE(), 1);
    assert(c0 == SS { env: seq![], lin: Map::empty(), k: true });
    assert(c1 == SS { env: seq![], lin: Map::empty(), k: false });
    assert(resume_ups(csig, c0.env) =~= Seq::<EffId>::empty());
    assert(!any_mode(prog, Seq::<EffId>::empty(), Mode::Once));
    assert(!any_mode(prog, Seq::<EffId>::empty(), Mode::Fail));
    assert(!any_mode(prog, Seq::<EffId>::empty(), Mode::Multi));
    assert(instr_ok_line(prog, csig, c0, Instr::Resume));
    assert(instr_ok_line(prog, csig, c1, Instr::Return));
    assert forall|pc: nat| pc < nclause().len() implies #[trigger] instr_ok_line(
        prog,
        csig,
        ss_line(prog, NCLAUSE(), pc),
        prog.blocks[NCLAUSE()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    assert(block_ok_line(prog, NCLAUSE()));
    assert(check_line(prog));
    lemma_check_line(prog);
}

/// The checker rejects the program with a body that is not near: the
/// perform can abort the value, which has no `on abort`.
pub proof fn example_far_rejected()
    ensures
        !check(p_near(false, nclause())),
{
    let prog = p_near(false, nclause());
    lemma_nbody_entry(false, nclause());
    let b0 = ss_line(prog, NBODY(), 0);
    assert(b0.lin.contains_key(0) && !b0.lin[0]);
    assert(!all_abortable(b0));
    assert(!near_cap(prog.blocks[NBODY()].sig, 0));
    assert(!instr_ok_line(prog, prog.blocks[NBODY()].sig, b0, prog.blocks[NBODY()].code[0]));
    assert(!block_ok_line(prog, NBODY()));
    lemma_reject_line(prog, NBODY());
}

/// The checker rejects a near body whose clause returns with no `resume`.
pub proof fn example_near_return_rejected()
    ensures
        !check(p_near(true, seq![Instr::Return])),
{
    let prog = p_near(true, seq![Instr::Return]);
    let m1 = ss_line(prog, NMAIN(), 1);
    assert(prog.blocks[NCLAUSE()].code[0] is Return);
    assert(seq![NCLAUSE()][0] == NCLAUSE());
    assert(!(prog.blocks[seq![NCLAUSE()][0]].code[0] is Resume));
    assert(!near_clauses(prog, seq![NCLAUSE()]));
    assert(!instr_ok_line(prog, prog.blocks[NMAIN()].sig, m1, prog.blocks[NMAIN()].code[1]));
    assert(!block_ok_line(prog, NMAIN()));
    lemma_reject_line(prog, NMAIN());
}

// ---------------------------------------------------------------------------
// The execution
// ---------------------------------------------------------------------------

/// A code frame.
pub open spec fn ncf(block: BlockId, pc: nat, env: Seq<HId>, slots: Map<Slot, ResId>, k: Option<KId>) -> Frame {
    Frame::Code(CFrame { block, pc, env, slots, k })
}

/// Slot 0 holds resource 0.
pub open spec fn nx() -> Map<Slot, ResId> {
    Map::empty().insert(0, 0)
}

/// No linear value.
pub open spec fn nnone() -> Map<Slot, ResId> {
    Map::empty()
}

/// The initial state.
pub open spec fn n0() -> State {
    State {
        stack: seq![ncf(NMAIN(), 0, seq![], nnone(), None)],
        pending: seq![],
        res: Map::empty(),
        konts: Map::empty(),
        hinfo: Map::empty(),
        next_res: 0,
        next_k: 0,
        next_h: 0,
    }
}

/// After `acquire x`.
pub open spec fn n1() -> State {
    State {
        stack: seq![ncf(NMAIN(), 1, seq![], nx(), None)],
        res: Map::empty().insert(0, Res { st: RState::Live, on_abort: false }),
        next_res: 1,
        ..n0()
    }
}

/// After `handle`: the value is in slot 0 of the body.
pub open spec fn n2() -> State {
    State {
        stack: seq![ncf(NMAIN(), 2, seq![], nnone(), None), Frame::Handler(0), ncf(NBODY(), 0, seq![0], nx(), None)],
        hinfo: Map::empty().insert(0, HInfo { eff: NE(), clauses: seq![NCLAUSE()], env: seq![] }),
        next_h: 1,
        ..n1()
    }
}

/// After the near perform: the clause is below the handler frame after its
/// `resume`, and the body goes on.
pub open spec fn n3() -> State {
    State {
        stack: seq![
            ncf(NMAIN(), 2, seq![], nnone(), None),
            ncf(NCLAUSE(), 1, seq![], nnone(), Some(0)),
            Frame::Handler(0),
            ncf(NBODY(), 1, seq![0], nx(), None),
        ],
        konts: Map::empty().insert(
            0,
            Kont { frames: seq![Frame::Handler(0), ncf(NBODY(), 1, seq![0], nx(), None)], multi: false, used: true },
        ),
        next_k: 1,
        ..n2()
    }
}

/// After the body consumes the value.
pub open spec fn n4() -> State {
    State {
        stack: seq![
            ncf(NMAIN(), 2, seq![], nnone(), None),
            ncf(NCLAUSE(), 1, seq![], nnone(), Some(0)),
            Frame::Handler(0),
            ncf(NBODY(), 2, seq![0], nnone(), None),
        ],
        res: Map::empty().insert(0, Res { st: RState::Consumed, on_abort: false }),
        ..n3()
    }
}

/// After the body returns.
pub open spec fn n5() -> State {
    State {
        stack: seq![ncf(NMAIN(), 2, seq![], nnone(), None), ncf(NCLAUSE(), 1, seq![], nnone(), Some(0)), Frame::Handler(0)],
        ..n4()
    }
}

/// After the handler frame goes.
pub open spec fn n6() -> State {
    State { stack: seq![ncf(NMAIN(), 2, seq![], nnone(), None), ncf(NCLAUSE(), 1, seq![], nnone(), Some(0))], ..n5() }
}

/// After the clause returns: its continuation is used, so nothing aborts.
pub open spec fn n7() -> State {
    State { stack: seq![ncf(NMAIN(), 2, seq![], nnone(), None)], ..n6() }
}

/// After main returns.
pub open spec fn n8() -> State {
    State { stack: seq![], ..n7() }
}

/// The full execution of the accepted program.
pub open spec fn tr_near() -> Seq<State> {
    seq![n0(), n1(), n2(), n3(), n4(), n5(), n6(), n7(), n8()]
}

/// The execution steps from the initial state to the end. Step 2 is a
/// near step.
pub proof fn example_near_trace()
    ensures
        is_trace(p_near_ok(), tr_near()),
        tr_near()[0] == init(p_near_ok()),
        step_near(p_near_ok(), n2(), n3()),
        final_state(tr_near()[8]),
{
    let prog = p_near_ok();
    assert(init(prog) == n0());
    // acquire
    let d1 = do_acquire(n0(), 0, false);
    assert(d1.stack =~= n1().stack);
    assert(d1.res =~= n1().res);
    assert(step_acquire(prog, n0(), n1()));
    // handle: the value moves into the body
    let s = n1();
    let f = tf(s);
    assert(moves_held(f, seq![0nat]));
    assert(handle_rets(prog, seq![0], NBODY()) =~= Seq::<HId>::empty());
    assert(seq![0nat].drop_last() =~= Seq::<Slot>::empty());
    assert(remove_all(f.slots, seq![0nat]) == remove_all(f.slots, Seq::<Slot>::empty()).remove(0));
    assert(remove_all(f.slots, seq![0nat]) =~= nnone());
    let mv = moved_vals(f.slots, seq![0nat]);
    assert(mv =~= seq![0nat]);
    assert(mv.drop_last() =~= Seq::<ResId>::empty());
    assert(seq_map(mv) == seq_map(mv.drop_last()).insert(0, 0));
    assert(seq_map(mv) =~= nx());
    let d2 = do_handle(prog, s, NE(), seq![NCLAUSE()], NBODY(), seq![0nat]);
    assert(d2.stack =~= n2().stack);
    assert(d2.hinfo =~= n2().hinfo);
    assert(d2 == n2());
    assert(step_handle(prog, s, n2()));
    // the near perform
    let s = n2();
    assert(is_handler(s.stack[1], 0));
    assert(on_stack(s.stack, 0));
    assert(topmost(s.stack, 0, 1));
    assert(perform_ok_dyn(prog, s, 0, 0, 1));
    assert(near_at(prog, s, 0, 0, 1));
    let sm = do_perform(prog, s, 0, 0, 1);
    assert(tf(sm) == CFrame { block: NCLAUSE(), pc: 0, env: seq![], slots: nnone(), k: Some(0) });
    let d3 = do_near(prog, s, 0, 0, 1);
    assert(captured(s, 1) =~= seq![Frame::Handler(0), ncf(NBODY(), 1, seq![0], nx(), None)]);
    assert(d3.stack =~= n3().stack);
    assert(d3.konts =~= n3().konts);
    assert(d3 == n3());
    let i = instr_at(prog, tf(s));
    assert(i == Instr::Perform { cap: 0, op: 0 });
    assert(tf(s).env[0] == 0);
    assert(i->Perform_cap == 0 && i->Perform_op == 0);
    assert(perform_ok_dyn(prog, s, i->Perform_cap, i->Perform_op, 1));
    assert(near_at(prog, s, i->Perform_cap, i->Perform_op, 1));
    assert(n3() == do_near(prog, s, tf(s).env[i->Perform_cap as int], i->Perform_op, 1));
    assert(exists|j: int|
        #[trigger] perform_ok_dyn(prog, s, i->Perform_cap, i->Perform_op, j) && near_at(prog, s, i->Perform_cap, i->Perform_op, j)
            && n3() == do_near(prog, s, tf(s).env[i->Perform_cap as int], i->Perform_op, j));
    assert(step_near(prog, s, n3()));
    // consume
    let s = n3();
    assert(slot_live(s, tf(s), 0));
    let d4 = do_consume(s, 0);
    assert(nx().remove(0) =~= nnone());
    assert(d4.stack =~= n4().stack);
    assert(d4.res =~= n4().res);
    assert(step_consume(prog, s, n4()));
    // the body returns
    let s = n4();
    assert(!holds_fresh(s, tf(s)));
    assert(!nonempty(tf(s).slots));
    assert(s.stack.drop_last() =~= n5().stack);
    assert(step_return(prog, s, n5()));
    // the handler frame goes
    assert(n5().stack.drop_last() =~= n6().stack);
    assert(step_pop(n5(), n6()));
    // the clause returns
    let s = n6();
    assert(!holds_fresh(s, tf(s)));
    assert(!nonempty(tf(s).slots));
    assert(s.stack.drop_last() =~= n7().stack);
    assert(step_return(prog, s, n7()));
    // main returns
    let s = n7();
    assert(!holds_fresh(s, tf(s)));
    assert(!nonempty(tf(s).slots));
    assert(s.stack.drop_last() =~= n8().stack);
    assert(step_return(prog, s, n8()));
    let tr = tr_near();
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {}
        else if i == 5 {} else if i == 6 {} else {}
    }
}

/// **The hypotheses are satisfiable.** The theorems certify the execution:
/// no error, and the value with no `on abort` ends consumed.
pub proof fn example_near_sound()
    ensures
        check(p_near_ok()),
        is_trace(p_near_ok(), tr_near()),
        forall|i: int| 0 <= i < tr_near().len() ==> !#[trigger] error(p_near_ok(), tr_near()[i]),
        tr_near()[8].res[0].st == RState::Consumed,
        final_state(tr_near()[8]),
{
    example_near_checks();
    example_near_trace();
    assert(forall|i: int| 0 <= i < tr_near().len() ==> !#[trigger] error(p_near_ok(), tr_near()[i])) by {
        soundness(p_near_ok(), tr_near());
    }
    assert(is_trace(p_near_ok(), tr_near())) by {
        e2_one_shot_safety(p_near_ok(), tr_near());
    }
    assert(is_trace(p_near_ok(), tr_near())) by {
        e4_lexical_resolution(p_near_ok(), tr_near());
    }
    assert(tr_near()[8].res.contains_key(0));
}

/// **E2 is not vacuous for a near step.** Step 2 is a near perform: it
/// makes continuation `n2().next_k` and resumes it at once (`resumes`).
pub proof fn example_near_resumes()
    ensures
        resumes(p_near_ok(), tr_near(), 2, n2().next_k),
{
    example_near_trace();
    assert(tr_near()[2] == n2());
    assert(tr_near()[3] == n3());
}

} // verus!
