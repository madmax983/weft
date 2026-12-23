//! # Vacuity guards: a local copy spares the values of the site
//!
//! The effect `E` has a `once` operation and a `multi` operation (as the
//! effect `EFF_MIXED` of the mirror of `weft_sema::factgen::eff_embed`: the
//! handler of a local `handle` with a `multi` operation and a clause that
//! can stop an abort). The clause of the `once` operation resumes, and the
//! clause of the `multi` operation returns. The site holds a linear value
//! with no `on abort` across the `handle`. The handled body performs the
//! `multi` operation through its own capability (track P, "a local copy").
//!
//! * `example_mx_checks`, `example_mx_trace`, `example_mx_sound`: the
//!   checker accepts the program, and a full execution of it meets every
//!   hypothesis of the theorems. The perform captures only the frames from
//!   the handler frame up (a `multi` continuation), the clause drops it,
//!   and the value of the site stays live. The site consumes it, and the
//!   program ends.
//! * `example_mx_copy_rejected`: the `handle` moves the value into the
//!   handled body, which holds it across the `multi` perform. The checker
//!   rejects it (the multi rule at the perform), also with `on abort`.
//! * `example_mx_call_rejected`: as `example_mx_copy_rejected`, but a
//!   callee performs the `multi` operation. The checker rejects it (the
//!   multi rule at the call that passes up the capability).

#![allow(non_snake_case)]

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::line::*;
use super::safety::*;
use super::lexical::*;
use super::own::all_clean;

verus! {

/// The effect `E`: operation 0 is `once`, operation 1 is `multi`.
pub open spec fn XE() -> EffId {
    0
}

/// The main block.
pub open spec fn XMAIN() -> BlockId {
    0
}

/// The handled body.
pub open spec fn XBODY() -> BlockId {
    1
}

/// The clause of the `once` operation.
pub open spec fn XONCE() -> BlockId {
    2
}

/// The clause of the `multi` operation.
pub open spec fn XMULTI() -> BlockId {
    3
}

/// A callee that performs the `multi` operation.
pub open spec fn XCALLEE() -> BlockId {
    4
}

/// `perform E.multi`
pub open spec fn xperform() -> Instr {
    Instr::Perform { cap: 0, op: 1 }
}

/// `handle E { once => resume ; multi => return } in body`. With `moved`,
/// the `handle` moves slot 0 into the body.
pub open spec fn xhandle(moved: bool) -> Instr {
    Instr::Handle {
        eff: XE(),
        clauses: seq![XONCE(), XMULTI()],
        body: XBODY(),
        moves: if moved { seq![0nat] } else { seq![] },
    }
}

/// With `moved`: `acquire x (on abort) ; handle .. in body(x) ; return`.
/// Else: `acquire x (no on abort) ; handle .. in body ; consume x ; return`.
pub open spec fn xmain(moved: bool) -> Seq<Instr> {
    if moved {
        seq![Instr::Acquire { slot: 0, on_abort: true }, xhandle(true), Instr::Return]
    } else {
        seq![Instr::Acquire { slot: 0, on_abort: false }, xhandle(false), Instr::Consume { slot: 0 }, Instr::Return]
    }
}

/// The accepted body: `perform E.multi ; return`.
pub open spec fn xbody_ok() -> Seq<Instr> {
    seq![xperform(), Instr::Return]
}

/// A body that holds the moved value across the `multi` perform:
/// `perform E.multi ; consume x ; return`.
pub open spec fn xbody_copy() -> Seq<Instr> {
    seq![xperform(), Instr::Consume { slot: 0 }, Instr::Return]
}

/// A body that holds the moved value across a call that performs the
/// `multi` operation: `call callee(E) ; consume x ; return`.
pub open spec fn xbody_call() -> Seq<Instr> {
    seq![Instr::Call { block: XCALLEE(), caps: seq![0nat], moves: seq![] }, Instr::Consume { slot: 0 }, Instr::Return]
}

/// A plain signature with the capabilities `caps`, the continuation mode
/// `kmode` and the linear parameters `lins`.
pub open spec fn xsig(caps: Seq<EffId>, kmode: Option<Mode>, lins: Seq<bool>) -> Sig {
    Sig { caps, rets: seq![], kmode, lins, rups: None, kept: seq![], stops: seq![], near: false }
}

/// The program: `moved` and the code of the body.
pub open spec fn p_mx(moved: bool, body: Seq<Instr>) -> Prog {
    Prog {
        effs: map![XE() => seq![Mode::Once, Mode::Multi]],
        blocks: map![
            XMAIN() => Block { sig: xsig(seq![], None, seq![]), code: xmain(moved) },
            XBODY() => Block { sig: xsig(seq![XE()], None, if moved { seq![true] } else { seq![] }), code: body },
            XONCE() => Block { sig: xsig(seq![], Some(Mode::Once), seq![]), code: seq![Instr::Resume, Instr::Return] },
            XMULTI() => Block { sig: xsig(seq![], Some(Mode::Multi), seq![]), code: seq![Instr::Return] },
            XCALLEE() => Block { sig: xsig(seq![XE()], None, seq![]), code: xbody_ok() },
        ],
        main: XMAIN(),
    }
}

/// The accepted program.
pub open spec fn p_mx_ok() -> Prog {
    p_mx(false, xbody_ok())
}

/// The effect `E` has a `once` and a `multi` operation, and no `fail`
/// operation.
pub proof fn lemma_xe_modes(moved: bool, body: Seq<Instr>)
    ensures
        has_mode(p_mx(moved, body), XE(), Mode::Once),
        has_mode(p_mx(moved, body), XE(), Mode::Multi),
        !has_mode(p_mx(moved, body), XE(), Mode::Fail),
        any_mode(p_mx(moved, body), seq![XE()], Mode::Once),
        any_mode(p_mx(moved, body), seq![XE()], Mode::Multi),
        !any_mode(p_mx(moved, body), seq![XE()], Mode::Fail),
{
    let prog = p_mx(moved, body);
    assert(prog.effs[XE()][0] == Mode::Once);
    assert(prog.effs[XE()][1] == Mode::Multi);
    assert(seq![XE()][0] == XE());
    assert(has_mode(prog, seq![XE()][0], Mode::Once));
    assert(has_mode(prog, seq![XE()][0], Mode::Multi));
}

/// The state of the body at its entry: with `moved`, the value is live
/// with `on abort`.
pub proof fn lemma_xbody_entry(moved: bool, body: Seq<Instr>)
    ensures
        ss_line(p_mx(moved, body), XBODY(), 0) == (SS {
            env: seq![XE()],
            lin: if moved { Map::<Slot, bool>::empty().insert(0, true) } else { Map::<Slot, bool>::empty() },
            k: false,
        }),
{
    if moved {
        assert(seq![true].drop_last() =~= Seq::<bool>::empty());
        assert(seq_map(seq![true]) == seq_map(Seq::<bool>::empty()).insert(0, true));
    }
}

/// The checker accepts the program.
pub proof fn example_mx_checks()
    ensures
        check(p_mx_ok()),
{
    let prog = p_mx_ok();
    assert(prog.blocks.dom() =~= set![XMAIN(), XBODY(), XONCE(), XMULTI(), XCALLEE()]);
    lemma_xe_modes(false, xbody_ok());
    // main: the value of the site is live across the `handle`, which
    // passes up no capability
    let msig = prog.blocks[XMAIN()].sig;
    let m0 = ss_line(prog, XMAIN(), 0);
    let m1 = ss_line(prog, XMAIN(), 1);
    let m2 = ss_line(prog, XMAIN(), 2);
    let m3 = ss_line(prog, XMAIN(), 3);
    assert(m0 == SS { env: seq![], lin: Map::empty(), k: false });
    assert(m1 == SS { env: seq![], lin: Map::<Slot, bool>::empty().insert(0, false), k: false });
    assert(handle_ret_effs(prog, seq![], XE(), XBODY()) =~= Seq::<EffId>::empty());
    assert(remove_all(m1.lin, Seq::<Slot>::empty()) == m1.lin);
    assert(m2.lin == m1.lin);
    assert(m2.env =~= Seq::<EffId>::empty());
    assert(m3.lin =~= Map::<Slot, bool>::empty());
    assert(prog.effs[XE()].len() == 2);
    assert(seq![XONCE(), XMULTI()][0] == XONCE());
    assert(seq![XONCE(), XMULTI()][1] == XMULTI());
    assert(clause_sig_ok(prog, m1.env, XE(), seq![XONCE(), XMULTI()]));
    assert(rups_quiet(prog, seq![XONCE(), XMULTI()], XBODY()));
    assert(Seq::<Slot>::empty().no_duplicates());
    assert(!any_mode(prog, m1.env, Mode::Once));
    assert(!any_mode(prog, m1.env, Mode::Fail));
    assert(!any_mode(prog, m1.env, Mode::Multi));
    assert(!is_stop(prog.blocks[XBODY()].sig, 0));
    assert(instr_ok_line(prog, msig, m1, xhandle(false)));
    assert forall|pc: nat| pc < xmain(false).len() implies #[trigger] instr_ok_line(
        prog,
        msig,
        ss_line(prog, XMAIN(), pc),
        prog.blocks[XMAIN()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else if pc == 2 {
        } else {
            assert(pc == 3);
        }
    }
    assert(block_ok_line(prog, XMAIN()));
    // body: the `multi` perform copies no linear value
    let bsig = prog.blocks[XBODY()].sig;
    lemma_xbody_entry(false, xbody_ok());
    let b0 = ss_line(prog, XBODY(), 0);
    let b1 = ss_line(prog, XBODY(), 1);
    assert(b1 == b0);
    assert(all_many(bsig, b0));
    assert(instr_ok_line(prog, bsig, b0, xperform()));
    assert forall|pc: nat| pc < xbody_ok().len() implies #[trigger] instr_ok_line(
        prog,
        bsig,
        ss_line(prog, XBODY(), pc),
        prog.blocks[XBODY()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    assert(block_ok_line(prog, XBODY()));
    // the callee: the same code
    let fsig = prog.blocks[XCALLEE()].sig;
    let f0 = ss_line(prog, XCALLEE(), 0);
    assert(f0 == b0);
    assert(ss_line(prog, XCALLEE(), 1) == f0);
    assert(all_many(fsig, f0));
    assert forall|pc: nat| pc < xbody_ok().len() implies #[trigger] instr_ok_line(
        prog,
        fsig,
        ss_line(prog, XCALLEE(), pc),
        prog.blocks[XCALLEE()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    assert(block_ok_line(prog, XCALLEE()));
    // the clause of the `once` operation resumes
    let csig = prog.blocks[XONCE()].sig;
    let c0 = ss_line(prog, XONCE(), 0);
    let c1 = ss_line(prog, XONCE(), 1);
    assert(c0 == SS { env: seq![], lin: Map::empty(), k: true });
    assert(c1 == SS { env: seq![], lin: Map::empty(), k: false });
    assert(resume_ups(csig, c0.env) =~= Seq::<EffId>::empty());
    assert(!any_mode(prog, Seq::<EffId>::empty(), Mode::Once));
    assert(!any_mode(prog, Seq::<EffId>::empty(), Mode::Fail));
    assert(!any_mode(prog, Seq::<EffId>::empty(), Mode::Multi));
    assert(instr_ok_line(prog, csig, c0, Instr::Resume));
    assert(instr_ok_line(prog, csig, c1, Instr::Return));
    assert forall|pc: nat| pc < 2 implies #[trigger] instr_ok_line(
        prog,
        csig,
        ss_line(prog, XONCE(), pc),
        prog.blocks[XONCE()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    assert(block_ok_line(prog, XONCE()));
    // the clause of the `multi` operation returns
    let dsig = prog.blocks[XMULTI()].sig;
    let d0 = ss_line(prog, XMULTI(), 0);
    assert(d0 == SS { env: seq![], lin: Map::empty(), k: true });
    assert(instr_ok_line(prog, dsig, d0, Instr::Return));
    assert forall|pc: nat| pc < 1 implies #[trigger] instr_ok_line(
        prog,
        dsig,
        ss_line(prog, XMULTI(), pc),
        prog.blocks[XMULTI()].code[pc as int],
    ) by {
        assert(pc == 0);
    }
    assert(block_ok_line(prog, XMULTI()));
    assert(check_line(prog));
    lemma_check_line(prog);
}

/// The checker rejects a body that holds a value across the `multi`
/// perform, also a value with `on abort`: a copy of the body frame would
/// copy it.
pub proof fn example_mx_copy_rejected()
    ensures
        !check(p_mx(true, xbody_copy())),
{
    let prog = p_mx(true, xbody_copy());
    lemma_xbody_entry(true, xbody_copy());
    let b0 = ss_line(prog, XBODY(), 0);
    assert(b0.lin.contains_key(0));
    assert(!all_many(prog.blocks[XBODY()].sig, b0));
    assert(prog.effs[b0.env[0]][1] == Mode::Multi);
    assert(!instr_ok_line(prog, prog.blocks[XBODY()].sig, b0, prog.blocks[XBODY()].code[0]));
    assert(!block_ok_line(prog, XBODY()));
    lemma_reject_line(prog, XBODY());
}

/// The checker rejects a body that holds a value with `on abort` across a
/// call that passes up the capability: the callee can perform the `multi`
/// operation.
pub proof fn example_mx_call_rejected()
    ensures
        !check(p_mx(true, xbody_call())),
{
    let prog = p_mx(true, xbody_call());
    lemma_xbody_entry(true, xbody_call());
    lemma_xe_modes(true, xbody_call());
    let bsig = prog.blocks[XBODY()].sig;
    let b0 = ss_line(prog, XBODY(), 0);
    let i = prog.blocks[XBODY()].code[0];
    assert(i == Instr::Call { block: XCALLEE(), caps: seq![0nat], moves: seq![] });
    let after = post(prog, bsig, b0, i);
    assert(remove_all(b0.lin, Seq::<Slot>::empty()) == b0.lin);
    assert(after.lin == b0.lin);
    assert(after.lin.contains_key(0));
    assert(!all_many(bsig, after));
    assert(prog.blocks[XCALLEE()].sig.caps == seq![XE()]);
    assert(!susp_ok(prog, bsig, after, prog.blocks[XCALLEE()].sig.caps, stops_only(bsig, seq![0nat])));
    assert(!instr_ok_line(prog, bsig, b0, i));
    assert(!block_ok_line(prog, XBODY()));
    lemma_reject_line(prog, XBODY());
}

// ---------------------------------------------------------------------------
// The execution
// ---------------------------------------------------------------------------

/// A code frame.
pub open spec fn xcf(block: BlockId, pc: nat, env: Seq<HId>, slots: Map<Slot, ResId>, k: Option<KId>) -> Frame {
    Frame::Code(CFrame { block, pc, env, slots, k })
}

/// Slot 0 holds resource 0.
pub open spec fn xx() -> Map<Slot, ResId> {
    Map::empty().insert(0, 0)
}

/// No linear value.
pub open spec fn xnone() -> Map<Slot, ResId> {
    Map::empty()
}

/// The initial state.
pub open spec fn x0() -> State {
    State {
        stack: seq![xcf(XMAIN(), 0, seq![], xnone(), None)],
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
pub open spec fn x1() -> State {
    State {
        stack: seq![xcf(XMAIN(), 1, seq![], xx(), None)],
        res: Map::empty().insert(0, Res { st: RState::Live, on_abort: false }),
        next_res: 1,
        ..x0()
    }
}

/// After `handle`: the value stays in slot 0 of the site.
pub open spec fn x2() -> State {
    State {
        stack: seq![xcf(XMAIN(), 2, seq![], xx(), None), Frame::Handler(0), xcf(XBODY(), 0, seq![0], xnone(), None)],
        hinfo: Map::empty().insert(0, HInfo { eff: XE(), clauses: seq![XONCE(), XMULTI()], env: seq![] }),
        next_h: 1,
        ..x1()
    }
}

/// The continuation of the `multi` perform: the handler frame and the body.
pub open spec fn xk() -> Seq<Frame> {
    seq![Frame::Handler(0), xcf(XBODY(), 1, seq![0], xnone(), None)]
}

/// After the `multi` perform: the clause runs in place of the handler
/// frame. The site frame is below it, and the continuation does not hold
/// it.
pub open spec fn x3() -> State {
    State {
        stack: seq![xcf(XMAIN(), 2, seq![], xx(), None), xcf(XMULTI(), 0, seq![], xnone(), Some(0))],
        konts: Map::empty().insert(0, Kont { frames: xk(), multi: true, used: false }),
        next_k: 1,
        ..x2()
    }
}

/// After the clause returns: it drops its fresh continuation, whose frames
/// go to the unwinder.
pub open spec fn x4() -> State {
    State {
        stack: seq![xcf(XMAIN(), 2, seq![], xx(), None)],
        pending: xk(),
        konts: Map::empty().insert(0, Kont { frames: xk(), multi: true, used: true }),
        ..x3()
    }
}

/// After the unwinder removes the body frame.
pub open spec fn x5() -> State {
    State { pending: seq![Frame::Handler(0)], ..x4() }
}

/// After the unwinder removes the handler frame: the site goes on.
pub open spec fn x6() -> State {
    State { pending: seq![], ..x5() }
}

/// After the site consumes the value.
pub open spec fn x7() -> State {
    State {
        stack: seq![xcf(XMAIN(), 3, seq![], xnone(), None)],
        res: Map::empty().insert(0, Res { st: RState::Consumed, on_abort: false }),
        ..x6()
    }
}

/// After main returns.
pub open spec fn x8() -> State {
    State { stack: seq![], ..x7() }
}

/// The full execution of the accepted program.
pub open spec fn tr_mx() -> Seq<State> {
    seq![x0(), x1(), x2(), x3(), x4(), x5(), x6(), x7(), x8()]
}

/// The execution steps from the initial state to the end. Step 2 is the
/// `multi` perform.
pub proof fn example_mx_trace()
    ensures
        is_trace(p_mx_ok(), tr_mx()),
        tr_mx()[0] == init(p_mx_ok()),
        step_perform(p_mx_ok(), x2(), x3()),
        tr_mx()[3].konts[0].multi,
        final_state(tr_mx()[8]),
{
    let prog = p_mx_ok();
    assert(init(prog) == x0());
    // acquire
    let d1 = do_acquire(x0(), 0, false);
    assert(d1.stack =~= x1().stack);
    assert(d1.res =~= x1().res);
    assert(step_acquire(prog, x0(), x1()));
    // handle: the value stays in the site
    let s = x1();
    let f = tf(s);
    assert(moves_held(f, Seq::<Slot>::empty()));
    assert(handle_rets(prog, seq![0], XBODY()) =~= Seq::<HId>::empty());
    assert(remove_all(f.slots, Seq::<Slot>::empty()) == f.slots);
    let mv = moved_vals(f.slots, Seq::<Slot>::empty());
    assert(mv =~= Seq::<ResId>::empty());
    assert(seq_map(mv) =~= xnone());
    let d2 = do_handle(prog, s, XE(), seq![XONCE(), XMULTI()], XBODY(), Seq::<Slot>::empty());
    assert(d2.stack =~= x2().stack);
    assert(d2.hinfo =~= x2().hinfo);
    assert(d2 == x2());
    assert(step_handle(prog, s, x2()));
    // the `multi` perform: it captures the handler frame and the body
    let s = x2();
    assert(is_handler(s.stack[1], 0));
    assert(on_stack(s.stack, 0));
    assert(topmost(s.stack, 0, 1));
    assert(seq![XONCE(), XMULTI()][1] == XMULTI());
    assert(perform_ok_dyn(prog, s, 0, 1, 1));
    assert(!near_at(prog, s, 0, 1, 1));
    let d3 = do_perform(prog, s, 0, 1, 1);
    assert(captured(s, 1) =~= xk());
    assert(op_mode(prog, s, 0, 1) == Mode::Multi);
    assert(d3.stack =~= x3().stack);
    assert(d3.konts =~= x3().konts);
    assert(d3 == x3());
    let i = instr_at(prog, tf(s));
    assert(i == xperform());
    assert(tf(s).env[0] == 0);
    assert(perform_ok_dyn(prog, s, i->Perform_cap, i->Perform_op, 1));
    assert(!near_at(prog, s, i->Perform_cap, i->Perform_op, 1));
    assert(x3() == do_perform(prog, s, tf(s).env[i->Perform_cap as int], i->Perform_op, 1));
    assert(step_perform(prog, s, x3()));
    // the clause returns: it drops the fresh continuation
    let s = x3();
    assert(holds_fresh(s, tf(s)));
    assert(!nonempty(tf(s).slots));
    let d4 = do_return(s);
    assert(d4.stack =~= x4().stack);
    assert(d4.pending =~= x4().pending);
    assert(d4.konts =~= x4().konts);
    assert(d4 == x4());
    assert(step_return(prog, s, x4()));
    // the unwinder removes the frames
    let s = x4();
    assert(!holds_fresh(s, pf(s)));
    assert(!nonempty(pf(s).slots));
    assert(s.pending.drop_last() =~= x5().pending);
    assert(step_unwind_pop(s, x5()));
    assert(x5().pending.drop_last() =~= x6().pending);
    assert(step_unwind_pop(x5(), x6()));
    // the site consumes the value
    let s = x6();
    assert(slot_live(s, tf(s), 0));
    let d7 = do_consume(s, 0);
    assert(xx().remove(0) =~= xnone());
    assert(d7.stack =~= x7().stack);
    assert(d7.res =~= x7().res);
    assert(step_consume(prog, s, x7()));
    // main returns
    let s = x7();
    assert(!holds_fresh(s, tf(s)));
    assert(!nonempty(tf(s).slots));
    assert(s.stack.drop_last() =~= x8().stack);
    assert(step_return(prog, s, x8()));
    let tr = tr_mx();
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {}
        else if i == 5 {} else if i == 6 {} else {}
    }
}

/// **The hypotheses are satisfiable.** The theorems certify the execution:
/// no error, the `multi` continuation holds only clean frames (E5), and
/// the value of the site with no `on abort` ends consumed.
pub proof fn example_mx_sound()
    ensures
        check(p_mx_ok()),
        is_trace(p_mx_ok(), tr_mx()),
        forall|i: int| 0 <= i < tr_mx().len() ==> !#[trigger] error(p_mx_ok(), tr_mx()[i]),
        all_clean(p_mx_ok(), tr_mx()[3], tr_mx()[3].konts[0].frames),
        tr_mx()[8].res[0].st == RState::Consumed,
        final_state(tr_mx()[8]),
{
    example_mx_checks();
    example_mx_trace();
    assert(forall|i: int| 0 <= i < tr_mx().len() ==> !#[trigger] error(p_mx_ok(), tr_mx()[i])) by {
        soundness(p_mx_ok(), tr_mx());
    }
    assert(all_clean(p_mx_ok(), tr_mx()[3], tr_mx()[3].konts[0].frames)) by {
        e5_multi_shot_restriction(p_mx_ok(), tr_mx());
        assert(tr_mx()[3].konts.contains_key(0));
    }
    assert(is_trace(p_mx_ok(), tr_mx())) by {
        e4_lexical_resolution(p_mx_ok(), tr_mx());
    }
    assert(tr_mx()[8].res.contains_key(0));
}

} // verus!
