//! # Vacuity guards: a kept slot goes back to the handle site
//!
//! A `handle` moves a value with no `on abort` into a kept slot of its body
//! (`Sig::kept`). The body performs through the capability of its own
//! handler, and the clause returns with no `resume`: it stops the abort. The
//! unwinder gives the value back to the site with no `on abort`
//! (`step_unwind_keep`). The site acquires it again after the `handle` and
//! consumes it (track P, "kept slots").
//!
//! * `example_keep_checks`, `example_keep_trace`, `example_keep_sound`: the
//!   checker accepts the program, and a full execution of it meets every
//!   hypothesis of the theorems. The execution takes the step
//!   `step_unwind_keep`, the value ends released, and the program ends.
//! * `example_stop_no_on_abort_rejected` (`stop.rs`): the same program with
//!   no kept slot is rejected.

#![allow(non_snake_case)]

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::line::*;
use super::safety::*;
use super::lexical::*;
use super::stop::*;

verus! {

/// The site acquires the value again after the `handle` and consumes it.
pub open spec fn keep_tail() -> Seq<Instr> {
    seq![Instr::Acquire { slot: 0, on_abort: false }, Instr::Consume { slot: 0 }]
}

/// The program: a value with no `on abort` in a kept slot of the body.
pub open spec fn p_keep() -> Prog {
    p_stopk(false, keep_tail(), seq![true])
}

/// The checker accepts the program.
pub proof fn example_keep_checks()
    ensures
        check(p_keep()),
{
    let prog = p_keep();
    assert(prog.blocks.dom() =~= set![SMAIN(), SBODY(), SCLAUSE()]);
    let code = smain(false, keep_tail());
    assert(code =~= seq![
        Instr::Acquire { slot: 0, on_abort: false },
        handle_moves(),
        Instr::Acquire { slot: 0, on_abort: false },
        Instr::Consume { slot: 0 },
        Instr::Return,
    ]);
    // main
    let msig = prog.blocks[SMAIN()].sig;
    let m1 = ss_line(prog, SMAIN(), 1);
    let m2 = ss_line(prog, SMAIN(), 2);
    let m3 = ss_line(prog, SMAIN(), 3);
    let m4 = ss_line(prog, SMAIN(), 4);
    assert(ss_line(prog, SMAIN(), 0) == SS { env: seq![], lin: Map::empty(), k: false });
    assert(m1 == SS { env: seq![], lin: Map::<Slot, bool>::empty().insert(0, false), k: false });
    assert(handle_ret_effs(prog, seq![], SE(), SBODY()) =~= Seq::<EffId>::empty());
    assert(remove_all(m1.lin, seq![0nat]) == remove_all(m1.lin, seq![0nat].drop_last()).remove(0));
    assert(seq![0nat].drop_last() =~= Seq::<Slot>::empty());
    assert(m2.lin =~= Map::<Slot, bool>::empty());
    assert(m2.env =~= Seq::<EffId>::empty());
    assert(m3.lin =~= Map::<Slot, bool>::empty().insert(0, false));
    assert(m4.lin =~= Map::<Slot, bool>::empty());
    assert(clause_sig_ok(prog, m1.env, SE(), seq![SCLAUSE()]));
    assert(seq![0nat].no_duplicates());
    assert(!any_mode(prog, m1.env, Mode::Once));
    assert(!any_mode(prog, m1.env, Mode::Fail));
    assert(!any_mode(prog, m1.env, Mode::Multi));
    assert(inert(prog, SCLAUSE()));
    assert(instr_ok_line(prog, msig, m1, handle_moves()));
    assert forall|pc: nat| pc < code.len() implies #[trigger] instr_ok_line(
        prog,
        msig,
        ss_line(prog, SMAIN(), pc),
        prog.blocks[SMAIN()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else if pc == 2 {
        } else if pc == 3 {
        } else {
            assert(pc == 4);
        }
    }
    assert(block_ok_line(prog, SMAIN()));
    // body: the value is live in kept slot 0, with no `on abort`
    let bsig = prog.blocks[SBODY()].sig;
    let b0 = ss_line(prog, SBODY(), 0);
    let b1 = ss_line(prog, SBODY(), 1);
    let b2 = ss_line(prog, SBODY(), 2);
    assert(seq![false].drop_last() =~= Seq::<bool>::empty());
    assert(seq_map(seq![false]) == seq_map(Seq::<bool>::empty()).insert(0, false));
    assert(b0 == SS { env: seq![SE()], lin: Map::<Slot, bool>::empty().insert(0, false), k: false });
    assert(b1 == b0);
    assert(b2.lin =~= Map::<Slot, bool>::empty());
    assert(is_kept(bsig, 0));
    assert(kept_abortable(bsig, b0));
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

/// After the unwinder gives the value back to the site.
pub open spec fn k5() -> State {
    State {
        pending: seq![Frame::Handler(0), scf(SBODY(), 1, seq![0], snone(), None)],
        res: Map::empty().insert(0, Res { st: RState::Released, on_abort: false }),
        ..t4(false)
    }
}

/// After the unwinder removes the body frame.
pub open spec fn k6() -> State {
    State { pending: seq![Frame::Handler(0)], ..k5() }
}

/// After the unwinder removes the handler frame: the site goes on.
pub open spec fn k7() -> State {
    State { pending: seq![], ..k6() }
}

/// After the site acquires the value again.
pub open spec fn k8() -> State {
    State {
        stack: seq![scf(SMAIN(), 3, seq![], Map::empty().insert(0, 1), None)],
        res: k7().res.insert(1, Res { st: RState::Live, on_abort: false }),
        next_res: 2,
        ..k7()
    }
}

/// After the site consumes it.
pub open spec fn k9() -> State {
    State {
        stack: seq![scf(SMAIN(), 4, seq![], snone(), None)],
        res: k7().res.insert(1, Res { st: RState::Consumed, on_abort: false }),
        ..k8()
    }
}

/// After main returns.
pub open spec fn k10() -> State {
    State { stack: seq![], ..k9() }
}

/// The full execution of the program.
pub open spec fn tr_keep() -> Seq<State> {
    seq![t0(), t1(false), t2(false), t3(false), t4(false), k5(), k6(), k7(), k8(), k9(), k10()]
}

/// The execution steps from the initial state to the end. The unwinder
/// gives the value back to the site (`step_unwind_keep`).
pub proof fn example_keep_trace()
    ensures
        is_trace(p_keep(), tr_keep()),
        tr_keep()[0] == init(p_keep()),
        step_unwind_keep(p_keep(), tr_keep()[4], tr_keep()[5]),
        final_state(tr_keep()[10]),
{
    let prog = p_keep();
    lemma_stopk_steps_0_4(false, keep_tail(), seq![true]);
    let code = smain(false, keep_tail());
    assert(code =~= seq![
        Instr::Acquire { slot: 0, on_abort: false },
        handle_moves(),
        Instr::Acquire { slot: 0, on_abort: false },
        Instr::Consume { slot: 0 },
        Instr::Return,
    ]);
    // the value in kept slot 0 of the body goes back to the site
    let s = t4(false);
    assert(!holds_fresh(s, pf(s)));
    assert(max_slot(pf(s).slots, 0));
    assert(slot_live(s, pf(s), 0));
    assert(is_stop(prog.blocks[pf(s).block].sig, 0) && pf(s).env[0] == 0);
    assert(stop_h(prog, pf(s), 0));
    assert(releasable(prog, s, pf(s), 0));
    let d5 = do_release(s, 0);
    assert(sx().remove(0) =~= snone());
    assert(d5.pending =~= k5().pending);
    assert(d5.res =~= k5().res);
    assert(d5 == k5());
    assert(step_unwind_keep(prog, s, k5()));
    // the unwinder removes the frames
    assert(!holds_fresh(k5(), pf(k5())));
    assert(!nonempty(pf(k5()).slots));
    assert(k5().pending.drop_last() =~= k6().pending);
    assert(step_unwind_pop(k5(), k6()));
    assert(k6().pending.drop_last() =~= k7().pending);
    assert(step_unwind_pop(k6(), k7()));
    // the site acquires the value again, consumes it and returns
    let d8 = do_acquire(k7(), 0, false);
    assert(snone().insert(0, 1) =~= Map::<Slot, ResId>::empty().insert(0, 1));
    assert(d8.stack =~= k8().stack);
    assert(d8 == k8());
    assert(step_acquire(prog, k7(), k8()));
    let s8 = k8();
    assert(slot_live(s8, tf(s8), 0));
    let d9 = do_consume(s8, 0);
    assert(Map::<Slot, ResId>::empty().insert(0, 1).remove(0) =~= snone());
    assert(d9.stack =~= k9().stack);
    assert(d9.res =~= k9().res);
    assert(d9 == k9());
    assert(step_consume(prog, s8, k9()));
    assert(!holds_fresh(k9(), tf(k9())));
    assert(!nonempty(tf(k9()).slots));
    assert(k9().stack.drop_last() =~= k10().stack);
    assert(step_return(prog, k9(), k10()));
    let tr = tr_keep();
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {}
        else if i == 5 {} else if i == 6 {} else if i == 7 {} else if i == 8 {} else {}
    }
}

/// **The hypotheses are satisfiable.** The theorems certify the execution:
/// no error, the clause stops the abort, the unwinder gives the kept value
/// back to the site with no `on abort` (E3), and the program ends.
pub proof fn example_keep_sound()
    ensures
        check(p_keep()),
        is_trace(p_keep(), tr_keep()),
        forall|i: int| 0 <= i < tr_keep().len() ==> !#[trigger] error(p_keep(), tr_keep()[i]),
        step_unwind_keep(p_keep(), tr_keep()[4], tr_keep()[5]),
        tr_keep()[10].res[0].st == RState::Released,
        tr_keep()[10].res[1].st == RState::Consumed,
        final_state(tr_keep()[10]),
{
    example_keep_checks();
    example_keep_trace();
    assert(forall|i: int| 0 <= i < tr_keep().len() ==> !#[trigger] error(p_keep(), tr_keep()[i])) by {
        soundness(p_keep(), tr_keep());
    }
    assert(is_trace(p_keep(), tr_keep())) by {
        e3_abort_safety(p_keep(), tr_keep());
    }
    assert(is_trace(p_keep(), tr_keep())) by {
        e4_lexical_resolution(p_keep(), tr_keep());
    }
    assert(tr_keep()[10].res.contains_key(0));
}

} // verus!
