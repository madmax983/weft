//! # Vacuity guards: a handler that stops an abort
//!
//! A `handle` moves a linear value into its body. The body performs, and the
//! clause returns with no `resume`: it stops the abort. The unwinder finishes
//! the moved value with its `on abort`, and the handle site goes on and
//! returns (`docs/plan/core-ir.md`, "Effects model: handlers that stop an
//! abort as built").
//!
//! * `example_stop_checks`, `example_stop_trace`, `example_stop_sound`: the
//!   checker accepts the program, and a full execution of it meets every
//!   hypothesis of the theorems. The value ends aborted, and the program
//!   ends.
//! * `example_stop_no_on_abort_rejected`, `example_stop_no_on_abort_is_error`:
//!   the moved value has no `on abort`. The checker rejects the program (the
//!   abort rule at the perform in the body), and the execution reaches
//!   `err_no_on_abort`.
//! * `example_stop_use_after_move_rejected`, `example_stop_use_after_move_is_error`:
//!   the site consumes the value after the handle moved it. The checker
//!   rejects the program (`post` of the handle removes the moved slot), and
//!   the execution reaches `err_use_moved`.
//! * `example_release_needs_kept`, `example_release_needs_stop`: the
//!   unwinder gives a value back to its site only from a kept slot and at
//!   the handler of a stop capability (`releasable`). With only one of the
//!   two, the value with no `on abort` is `err_no_on_abort`.

#![allow(non_snake_case)]

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::line::*;
use super::safety::*;
use super::lexical::*;

verus! {

/// The effect `E`: one `once` operation.
pub open spec fn SE() -> EffId {
    0
}

/// The main block.
pub open spec fn SMAIN() -> BlockId {
    0
}

/// The handled body.
pub open spec fn SBODY() -> BlockId {
    1
}

/// The clause: it returns with no `resume`.
pub open spec fn SCLAUSE() -> BlockId {
    2
}

/// `handle E { op => clause } in body`, which moves slot 0 into the body.
pub open spec fn handle_moves() -> Instr {
    Instr::Handle { eff: SE(), clauses: seq![SCLAUSE()], body: SBODY(), moves: seq![0nat] }
}

/// `acquire x (on abort: oa) ; handle E { op => clause } in body(x) ; tail ; return`
pub open spec fn smain(oa: bool, tail: Seq<Instr>) -> Seq<Instr> {
    seq![Instr::Acquire { slot: 0, on_abort: oa }, handle_moves()] + tail + seq![Instr::Return]
}

/// `perform E.op ; consume x ; return`
pub open spec fn sbody() -> Seq<Instr> {
    seq![Instr::Perform { cap: 0, op: 0 }, Instr::Consume { slot: 0 }, Instr::Return]
}

/// The program: the flag `oa` of the value and the code `tail` of the site
/// after the handle.
pub open spec fn p_stop(oa: bool, tail: Seq<Instr>) -> Prog {
    p_stopk(oa, tail, seq![])
}

/// The program with the kept slots `kept` of the body (`keep.rs`). Its
/// capability is a stop capability when `kept` is not empty.
pub open spec fn p_stopk(oa: bool, tail: Seq<Instr>, kept: Seq<bool>) -> Prog {
    p_stopks(oa, tail, kept, kept)
}

/// The program with the kept slots `kept` and the stop capabilities `stops`
/// of the body.
pub open spec fn p_stopks(oa: bool, tail: Seq<Instr>, kept: Seq<bool>, stops: Seq<bool>) -> Prog {
    Prog {
        effs: map![SE() => seq![Mode::Once]],
        blocks: map![
            SMAIN() => Block { sig: Sig { caps: seq![], rets: seq![], kmode: None, lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }, code: smain(oa, tail) },
            SBODY() => Block { sig: Sig { caps: seq![SE()], rets: seq![], kmode: None, lins: seq![oa], rups: None, kept, stops, near: false }, code: sbody() },
            SCLAUSE() => Block { sig: Sig { caps: seq![], rets: seq![], kmode: Some(Mode::Once), lins: seq![], rups: None, kept: seq![], stops: seq![], near: false }, code: seq![Instr::Return] },
        ],
        main: SMAIN(),
    }
}

/// The accepted program.
pub open spec fn p_stop_ok() -> Prog {
    p_stop(true, seq![])
}

/// The checker accepts the program.
pub proof fn example_stop_checks()
    ensures
        check(p_stop_ok()),
{
    let prog = p_stop_ok();
    assert(prog.blocks.dom() =~= set![SMAIN(), SBODY(), SCLAUSE()]);
    let code = smain(true, seq![]);
    assert(code =~= seq![Instr::Acquire { slot: 0, on_abort: true }, handle_moves(), Instr::Return]);
    // main
    let msig = prog.blocks[SMAIN()].sig;
    let m0 = ss_line(prog, SMAIN(), 0);
    let m1 = ss_line(prog, SMAIN(), 1);
    let m2 = ss_line(prog, SMAIN(), 2);
    assert(m0 == SS { env: seq![], lin: Map::empty(), k: false });
    assert(m1 == SS { env: seq![], lin: Map::<Slot, bool>::empty().insert(0, true), k: false });
    assert(handle_ret_effs(prog, seq![], SE(), SBODY()) =~= Seq::<EffId>::empty());
    assert(remove_all(m1.lin, seq![0nat]) == remove_all(m1.lin, seq![0nat].drop_last()).remove(0));
    assert(seq![0nat].drop_last() =~= Seq::<Slot>::empty());
    assert(m2.lin =~= Map::<Slot, bool>::empty());
    assert(m2.env =~= Seq::<EffId>::empty());
    assert(clause_sig_ok(prog, m1.env, SE(), seq![SCLAUSE()]));
    assert(seq![0nat].no_duplicates());
    assert(!any_mode(prog, m1.env, Mode::Once));
    assert(!any_mode(prog, m1.env, Mode::Multi));
    assert(instr_ok_line(prog, msig, m1, handle_moves()));
    assert forall|pc: nat| pc < code.len() implies #[trigger] instr_ok_line(
        prog,
        msig,
        ss_line(prog, SMAIN(), pc),
        prog.blocks[SMAIN()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else {
            assert(pc == 2);
        }
    }
    assert(block_ok_line(prog, SMAIN()));
    // body: the moved value is live in slot 0, with `on abort`
    let bsig = prog.blocks[SBODY()].sig;
    let b0 = ss_line(prog, SBODY(), 0);
    let b1 = ss_line(prog, SBODY(), 1);
    let b2 = ss_line(prog, SBODY(), 2);
    assert(seq![true].drop_last() =~= Seq::<bool>::empty());
    assert(seq_map(seq![true]) == seq_map(Seq::<bool>::empty()).insert(0, true));
    assert(b0 == SS { env: seq![SE()], lin: Map::<Slot, bool>::empty().insert(0, true), k: false });
    assert(b1 == b0);
    assert(b2.lin =~= Map::<Slot, bool>::empty());
    assert(all_abortable(b0));
    assert(instr_ok_line(prog, bsig, b0, Instr::Perform { cap: 0, op: 0 }));
    assert forall|pc: nat| pc < sbody().len() implies #[trigger] instr_ok_line(
        prog,
        bsig,
        ss_line(prog, SBODY(), pc),
        prog.blocks[SBODY()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else {
            assert(pc == 2);
        }
    }
    assert(block_ok_line(prog, SBODY()));
    // clause
    assert(instr_ok_line(prog, prog.blocks[SCLAUSE()].sig, ss_line(prog, SCLAUSE(), 0), Instr::Return));
    assert(block_ok_line(prog, SCLAUSE()));
    assert(check_line(prog));
    lemma_check_line(prog);
}

// ---------------------------------------------------------------------------
// The execution
// ---------------------------------------------------------------------------

/// A code frame.
pub open spec fn scf(block: BlockId, pc: nat, env: Seq<HId>, slots: Map<Slot, ResId>, k: Option<KId>) -> Frame {
    Frame::Code(CFrame { block, pc, env, slots, k })
}

/// Slot 0 holds resource 0.
pub open spec fn sx() -> Map<Slot, ResId> {
    Map::empty().insert(0, 0)
}

/// No linear value.
pub open spec fn snone() -> Map<Slot, ResId> {
    Map::empty()
}

/// The continuation that the perform in the body captures.
pub open spec fn skont(used: bool) -> Kont {
    Kont { frames: seq![Frame::Handler(0), scf(SBODY(), 1, seq![0], sx(), None)], multi: false, used }
}

/// The initial state.
pub open spec fn t0() -> State {
    State {
        stack: seq![scf(SMAIN(), 0, seq![], snone(), None)],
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
pub open spec fn t1(oa: bool) -> State {
    State {
        stack: seq![scf(SMAIN(), 1, seq![], sx(), None)],
        res: Map::empty().insert(0, Res { st: RState::Live, on_abort: oa }),
        next_res: 1,
        ..t0()
    }
}

/// After `handle`: the value is in slot 0 of the body.
pub open spec fn t2(oa: bool) -> State {
    State {
        stack: seq![scf(SMAIN(), 2, seq![], snone(), None), Frame::Handler(0), scf(SBODY(), 0, seq![0], sx(), None)],
        hinfo: Map::empty().insert(0, HInfo { eff: SE(), clauses: seq![SCLAUSE()], env: seq![] }),
        next_h: 1,
        ..t1(oa)
    }
}

/// After `perform`: the clause runs, the continuation holds the body.
pub open spec fn t3(oa: bool) -> State {
    State {
        stack: seq![scf(SMAIN(), 2, seq![], snone(), None), scf(SCLAUSE(), 0, seq![], snone(), Some(0))],
        konts: Map::empty().insert(0, skont(false)),
        next_k: 1,
        ..t2(oa)
    }
}

/// After the clause returns with no `resume`: the body goes to the unwinder.
pub open spec fn t4(oa: bool) -> State {
    State {
        stack: seq![scf(SMAIN(), 2, seq![], snone(), None)],
        pending: seq![Frame::Handler(0), scf(SBODY(), 1, seq![0], sx(), None)],
        konts: Map::empty().insert(0, skont(true)),
        ..t3(oa)
    }
}

/// After the unwinder runs `on abort` for the value.
pub open spec fn t5() -> State {
    State {
        pending: seq![Frame::Handler(0), scf(SBODY(), 1, seq![0], snone(), None)],
        res: Map::empty().insert(0, Res { st: RState::Aborted, on_abort: true }),
        ..t4(true)
    }
}

/// After the unwinder removes the body frame.
pub open spec fn t6() -> State {
    State { pending: seq![Frame::Handler(0)], ..t5() }
}

/// After the unwinder removes the handler frame: the site goes on.
pub open spec fn t7() -> State {
    State { pending: seq![], ..t6() }
}

/// After main returns.
pub open spec fn t8() -> State {
    State { stack: seq![], ..t7() }
}

/// Steps 0 to 4 for the program with flag `oa` and no tail.
pub proof fn lemma_stop_steps_0_4(oa: bool)
    ensures
        init(p_stop(oa, seq![])) == t0(),
        step(p_stop(oa, seq![]), t0(), t1(oa)),
        step(p_stop(oa, seq![]), t1(oa), t2(oa)),
        step(p_stop(oa, seq![]), t2(oa), t3(oa)),
        step(p_stop(oa, seq![]), t3(oa), t4(oa)),
{
    lemma_stopk_steps_0_4(oa, seq![], seq![]);
}

/// Steps 0 to 4 for the program with flag `oa`, tail `tail` and the kept
/// slots `kept` of the body.
pub proof fn lemma_stopk_steps_0_4(oa: bool, tail: Seq<Instr>, kept: Seq<bool>)
    ensures
        init(p_stopk(oa, tail, kept)) == t0(),
        step(p_stopk(oa, tail, kept), t0(), t1(oa)),
        step(p_stopk(oa, tail, kept), t1(oa), t2(oa)),
        step(p_stopk(oa, tail, kept), t2(oa), t3(oa)),
        step(p_stopk(oa, tail, kept), t3(oa), t4(oa)),
{
    lemma_stopks_steps_0_4(oa, tail, kept, kept);
}

/// Steps 0 to 4 for the program with flag `oa`, tail `tail`, the kept slots
/// `kept` and the stop capabilities `stops` of the body.
pub proof fn lemma_stopks_steps_0_4(oa: bool, tail: Seq<Instr>, kept: Seq<bool>, stops: Seq<bool>)
    ensures
        init(p_stopks(oa, tail, kept, stops)) == t0(),
        step(p_stopks(oa, tail, kept, stops), t0(), t1(oa)),
        step(p_stopks(oa, tail, kept, stops), t1(oa), t2(oa)),
        step(p_stopks(oa, tail, kept, stops), t2(oa), t3(oa)),
        step(p_stopks(oa, tail, kept, stops), t3(oa), t4(oa)),
{
    let prog = p_stopks(oa, tail, kept, stops);
    let code = smain(oa, tail);
    assert(code[0] == Instr::Acquire { slot: 0, on_abort: oa });
    assert(code[1] == handle_moves());
    assert(init(prog) == t0());
    // acquire
    let d1 = do_acquire(t0(), 0, oa);
    assert(d1.stack =~= t1(oa).stack);
    assert(d1.res =~= t1(oa).res);
    assert(step_acquire(prog, t0(), t1(oa)));
    // handle: the value moves into the body
    let s = t1(oa);
    let f = tf(s);
    assert(moves_held(f, seq![0nat]));
    assert(handle_rets(prog, seq![0], SBODY()) =~= Seq::<HId>::empty());
    assert(seq![0nat].drop_last() =~= Seq::<Slot>::empty());
    assert(remove_all(f.slots, seq![0nat]) == remove_all(f.slots, Seq::<Slot>::empty()).remove(0));
    assert(remove_all(f.slots, seq![0nat]) =~= snone());
    let mv = moved_vals(f.slots, seq![0nat]);
    assert(mv =~= seq![0nat]);
    assert(mv.drop_last() =~= Seq::<ResId>::empty());
    assert(seq_map(mv) == seq_map(mv.drop_last()).insert(0, 0));
    assert(seq_map(mv) =~= sx());
    let d2 = do_handle(prog, s, SE(), seq![SCLAUSE()], SBODY(), seq![0nat]);
    assert(d2.stack =~= t2(oa).stack);
    assert(d2.hinfo =~= t2(oa).hinfo);
    assert(d2 == t2(oa));
    assert(step_handle(prog, s, t2(oa)));
    // perform
    let s = t2(oa);
    assert(is_handler(s.stack[1], 0));
    assert(on_stack(s.stack, 0));
    assert(topmost(s.stack, 0, 1));
    assert(perform_ok_dyn(prog, s, 0, 0, 1));
    let d3 = do_perform(prog, s, 0, 0, 1);
    assert(captured(s, 1) =~= skont(false).frames);
    assert(d3.stack =~= t3(oa).stack);
    assert(d3.konts =~= t3(oa).konts);
    assert(d3 == t3(oa));
    let i = instr_at(prog, tf(s));
    assert(i == Instr::Perform { cap: 0, op: 0 });
    assert(tf(s).env[0] == 0);
    assert(perform_ok_dyn(prog, s, 0, 0, 1) && t3(oa) == do_perform(prog, s, tf(s).env[0], 0, 1));
    assert(i->Perform_cap == 0 && i->Perform_op == 0);
    assert(exists|j: int| #[trigger] perform_ok_dyn(prog, s, i->Perform_cap, i->Perform_op, j) && t3(oa) == do_perform(prog, s, tf(s).env[i->Perform_cap as int], i->Perform_op, j));
    assert(step_perform(prog, s, t3(oa)));
    // the clause returns with no resume: the body goes to the unwinder
    let s = t3(oa);
    assert(holds_fresh(s, tf(s)));
    assert(!nonempty(tf(s).slots));
    let d4 = do_return(s);
    assert(d4.stack =~= t4(oa).stack);
    assert(d4.pending =~= t4(oa).pending);
    assert(d4.konts =~= t4(oa).konts);
    assert(d4 == t4(oa));
    assert(step_return(prog, s, t4(oa)));
}

/// The full execution of the accepted program.
pub open spec fn tr_stop() -> Seq<State> {
    seq![t0(), t1(true), t2(true), t3(true), t4(true), t5(), t6(), t7(), t8()]
}

/// The execution steps from the initial state to the end.
pub proof fn example_stop_trace()
    ensures
        is_trace(p_stop_ok(), tr_stop()),
        tr_stop()[0] == init(p_stop_ok()),
        final_state(tr_stop()[8]),
{
    let prog = p_stop_ok();
    lemma_stop_steps_0_4(true);
    // `on abort` for the value in slot 0 of the body
    let s = t4(true);
    assert(!holds_fresh(s, pf(s)));
    assert(max_slot(pf(s).slots, 0));
    assert(slot_live(s, pf(s), 0));
    let d5 = do_abort(s, 0);
    assert(sx().remove(0) =~= snone());
    assert(d5.pending =~= t5().pending);
    assert(d5.res =~= t5().res);
    assert(d5 == t5());
    assert(step_unwind_abort(s, t5()));
    // the unwinder removes the frames
    assert(!holds_fresh(t5(), pf(t5())));
    assert(!nonempty(pf(t5()).slots));
    assert(t5().pending.drop_last() =~= t6().pending);
    assert(step_unwind_pop(t5(), t6()));
    assert(t6().pending.drop_last() =~= t7().pending);
    assert(step_unwind_pop(t6(), t7()));
    // main goes on and returns
    assert(smain(true, seq![]) =~= seq![Instr::Acquire { slot: 0, on_abort: true }, handle_moves(), Instr::Return]);
    assert(!holds_fresh(t7(), tf(t7())));
    assert(!nonempty(tf(t7()).slots));
    assert(t7().stack.drop_last() =~= t8().stack);
    assert(step_return(prog, t7(), t8()));
    let tr = tr_stop();
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {}
        else if i == 5 {} else if i == 6 {} else {}
    }
}

/// **The hypotheses are satisfiable.** The theorems certify the execution:
/// no error, the clause stops the abort, the unwinder finishes the moved
/// value with its `on abort` (E3), and the program ends.
pub proof fn example_stop_sound()
    ensures
        check(p_stop_ok()),
        is_trace(p_stop_ok(), tr_stop()),
        forall|i: int| 0 <= i < tr_stop().len() ==> !#[trigger] error(p_stop_ok(), tr_stop()[i]),
        unwinding(tr_stop()[4]),
        tr_stop()[8].res[0].st == RState::Aborted,
        final_state(tr_stop()[8]),
{
    example_stop_checks();
    example_stop_trace();
    assert(forall|i: int| 0 <= i < tr_stop().len() ==> !#[trigger] error(p_stop_ok(), tr_stop()[i])) by {
        soundness(p_stop_ok(), tr_stop());
    }
    // E1 to E5 apply too (each in its own context).
    assert(is_trace(p_stop_ok(), tr_stop())) by {
        e1_effect_safety(p_stop_ok(), tr_stop());
    }
    assert(is_trace(p_stop_ok(), tr_stop())) by {
        e2_one_shot_safety(p_stop_ok(), tr_stop());
    }
    assert(is_trace(p_stop_ok(), tr_stop())) by {
        e3_abort_safety(p_stop_ok(), tr_stop());
    }
    assert(is_trace(p_stop_ok(), tr_stop())) by {
        e4_lexical_resolution(p_stop_ok(), tr_stop());
    }
    assert(is_trace(p_stop_ok(), tr_stop())) by {
        e5_multi_shot_restriction(p_stop_ok(), tr_stop());
    }
    assert(tr_stop()[8].res.contains_key(0));
}

// ---------------------------------------------------------------------------
// The abort rule is necessary for a moved value
// ---------------------------------------------------------------------------

/// The checker rejects the program when the moved value has no `on abort`:
/// the perform in the body can abort it.
pub proof fn example_stop_no_on_abort_rejected()
    ensures
        !check(p_stop(false, seq![])),
{
    let prog = p_stop(false, seq![]);
    let b0 = ss_line(prog, SBODY(), 0);
    assert(seq![false].drop_last() =~= Seq::<bool>::empty());
    assert(seq_map(seq![false]) == seq_map(Seq::<bool>::empty()).insert(0, false));
    assert(b0.lin =~= Map::<Slot, bool>::empty().insert(0, false));
    assert(b0.lin.contains_key(0) && !b0.lin[0]);
    assert(!all_abortable(b0));
    assert(!instr_ok_line(prog, prog.blocks[SBODY()].sig, b0, prog.blocks[SBODY()].code[0]));
    assert(!block_ok_line(prog, SBODY()));
    lemma_reject_line(prog, SBODY());
}

/// Without the rule, the clause stops the abort and the unwinder finds a
/// live value with no `on abort`.
pub proof fn example_stop_no_on_abort_is_error()
    ensures
        is_trace(p_stop(false, seq![]), seq![t0(), t1(false), t2(false), t3(false), t4(false)]),
        err_no_on_abort(p_stop(false, seq![]), t4(false)),
{
    let prog = p_stop(false, seq![]);
    lemma_stop_steps_0_4(false);
    let tr = seq![t0(), t1(false), t2(false), t3(false), t4(false)];
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else {}
    }
    let s = t4(false);
    assert(!holds_fresh(s, pf(s)));
    assert(max_slot(pf(s).slots, 0));
    assert(slot_live(s, pf(s), 0));
}

/// The unwinder gives a value back to its site only from a kept slot
/// (`releasable`, `is_kept`): with a stop capability but no kept slot, the
/// value with no `on abort` is an error.
pub proof fn example_release_needs_kept()
    ensures
        err_no_on_abort(p_stopks(false, seq![], seq![false], seq![true]), t4(false)),
{
    let prog = p_stopks(false, seq![], seq![false], seq![true]);
    lemma_stopks_steps_0_4(false, seq![], seq![false], seq![true]);
    let s = t4(false);
    assert(!holds_fresh(s, pf(s)));
    assert(max_slot(pf(s).slots, 0));
    assert(slot_live(s, pf(s), 0));
    assert(!is_kept(prog.blocks[SBODY()].sig, 0));
}

/// The unwinder gives a value back to its site only when the abort stops at
/// the handler of a stop capability of the frame (`releasable`,
/// `stop_base`): with a kept slot but no stop capability, the value with no
/// `on abort` is an error.
pub proof fn example_release_needs_stop()
    ensures
        err_no_on_abort(p_stopks(false, seq![], seq![true], seq![false]), t4(false)),
{
    let prog = p_stopks(false, seq![], seq![true], seq![false]);
    lemma_stopks_steps_0_4(false, seq![], seq![true], seq![false]);
    let s = t4(false);
    assert(!holds_fresh(s, pf(s)));
    assert(max_slot(pf(s).slots, 0));
    assert(slot_live(s, pf(s), 0));
    assert(!stop_h(prog, pf(s), 0)) by {
        if stop_h(prog, pf(s), 0) {
            let j = choose|j: int| #[trigger] is_stop(prog.blocks[pf(s).block].sig, j) && j < pf(s).env.len() && pf(s).env[j] == 0;
            assert(j == 0);
        }
    }
}

// ---------------------------------------------------------------------------
// The handle ends the moved value in the site
// ---------------------------------------------------------------------------

/// The site consumes the value after the handle moved it into the body.
pub open spec fn p_stop_twice() -> Prog {
    p_stop(true, seq![Instr::Consume { slot: 0 }])
}

/// The checker rejects it: after the handle, slot 0 of the site is empty.
pub proof fn example_stop_use_after_move_rejected()
    ensures
        !check(p_stop_twice()),
{
    let prog = p_stop_twice();
    let code = smain(true, seq![Instr::Consume { slot: 0 }]);
    assert(code =~= seq![
        Instr::Acquire { slot: 0, on_abort: true },
        handle_moves(),
        Instr::Consume { slot: 0 },
        Instr::Return,
    ]);
    let m0 = ss_line(prog, SMAIN(), 0);
    let m1 = ss_line(prog, SMAIN(), 1);
    let m2 = ss_line(prog, SMAIN(), 2);
    assert(m0.lin =~= Map::<Slot, bool>::empty());
    assert(m1.lin == Map::<Slot, bool>::empty().insert(0, true));
    assert(seq![0nat].drop_last() =~= Seq::<Slot>::empty());
    assert(remove_all(m1.lin, seq![0nat]) == remove_all(m1.lin, Seq::<Slot>::empty()).remove(0));
    assert(m2.lin =~= Map::<Slot, bool>::empty());
    assert(!instr_ok_line(prog, prog.blocks[SMAIN()].sig, m2, prog.blocks[SMAIN()].code[2]));
    assert(!block_ok_line(prog, SMAIN()));
    lemma_reject_line(prog, SMAIN());
}

/// Without the rule, the body takes the value and the site then consumes an
/// empty slot.
pub proof fn example_stop_use_after_move_is_error()
    ensures
        step(p_stop_twice(), t0(), t1(true)),
        step(p_stop_twice(), t1(true), t2(true)),
        err_use_moved(p_stop_twice(), State { stack: seq![scf(SMAIN(), 2, seq![], snone(), None)], ..t2(true) }),
{
    let prog = p_stop_twice();
    let code = smain(true, seq![Instr::Consume { slot: 0 }]);
    assert(code =~= seq![
        Instr::Acquire { slot: 0, on_abort: true },
        handle_moves(),
        Instr::Consume { slot: 0 },
        Instr::Return,
    ]);
    let d1 = do_acquire(t0(), 0, true);
    assert(d1.stack =~= t1(true).stack);
    assert(d1.res =~= t1(true).res);
    assert(step_acquire(prog, t0(), t1(true)));
    let s = t1(true);
    let f = tf(s);
    assert(moves_held(f, seq![0nat]));
    assert(handle_rets(prog, seq![0], SBODY()) =~= Seq::<HId>::empty());
    assert(seq![0nat].drop_last() =~= Seq::<Slot>::empty());
    assert(remove_all(f.slots, seq![0nat]) == remove_all(f.slots, Seq::<Slot>::empty()).remove(0));
    assert(remove_all(f.slots, seq![0nat]) =~= snone());
    let mv = moved_vals(f.slots, seq![0nat]);
    assert(mv =~= seq![0nat]);
    assert(mv.drop_last() =~= Seq::<ResId>::empty());
    assert(seq_map(mv) == seq_map(mv.drop_last()).insert(0, 0));
    assert(seq_map(mv) =~= sx());
    let d2 = do_handle(prog, s, SE(), seq![SCLAUSE()], SBODY(), seq![0nat]);
    assert(d2.stack =~= t2(true).stack);
    assert(d2.hinfo =~= t2(true).hinfo);
    assert(d2 == t2(true));
    assert(step_handle(prog, s, t2(true)));
}

} // verus!
