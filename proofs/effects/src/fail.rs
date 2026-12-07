//! # The no-continuation mode (W0504): vacuity guards
//!
//! An operation of mode `Fail` has no continuation for its clause (a
//! `fail`-like operation). The perform captures the frames as for a `once`
//! operation. The clause cannot resume them: the checker rejects a `resume`
//! in such a clause (`instr_ok`), and the machine has no step for it
//! (`err_resume_fail`). So the clause returns, and the unwinder aborts the
//! captured frames.
//!
//! * An accepted program and a full execution of it: the body holds a linear
//!   value with `on abort` across a `fail`; the clause returns; the unwinder
//!   aborts the value. The theorems certify the execution.
//! * A rejected program (the clause resumes) and a concrete execution that
//!   reaches `err_resume_fail`. So the rule is necessary.

#![allow(non_snake_case)]

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::line::*;
use super::lexical::*;
use super::safety::*;
use super::examples::*;

verus! {

// ---------------------------------------------------------------------------
// 1. The accepted program
// ---------------------------------------------------------------------------
//
//   E.op is fail (no continuation).
//   main:   handle E { op => clause } in body ; return
//   body:   acquire x (on abort) ; perform E.op ; consume x ; return
//   clause: return                      (gives the value of the handle)

/// The accepted program with a `fail` operation.
pub open spec fn p_fail_ok() -> Prog {
    prog_of(Mode::Fail, main_ok(), seq![], body_ok(), clause_drop())
}

/// `main` and `body` keep the rules when `E.op` is a `fail` operation, with
/// any clause code.
pub proof fn lemma_main_body_fail(clause_code: Seq<Instr>)
    ensures
        block_ok_line(prog_of(Mode::Fail, main_ok(), seq![], body_ok(), clause_code), MAIN()),
        block_ok_line(prog_of(Mode::Fail, main_ok(), seq![], body_ok(), clause_code), BODY()),
{
    let prog = prog_of(Mode::Fail, main_ok(), seq![], body_ok(), clause_code);
    // main
    let ss_m0 = ss_line(prog, MAIN(), 0);
    let ss_m1 = ss_line(prog, MAIN(), 1);
    assert(ss_m0 == SS { env: seq![], lin: Map::empty(), k: false });
    assert(ss_m1 == post(prog, prog.blocks[MAIN()].sig, ss_m0, handle_E()));
    assert(handle_ret_effs(prog, seq![], E(), BODY()) =~= Seq::<EffId>::empty());
    assert(ss_m1.env =~= Seq::<EffId>::empty());
    assert(clause_sig_ok(prog, ss_m0.env, E(), seq![CLAUSE()]));
    assert(!any_mode(prog, ss_m0.env, Mode::Once));
    assert(!any_mode(prog, ss_m0.env, Mode::Fail));
    assert(!any_mode(prog, ss_m0.env, Mode::Multi));
    assert(instr_ok_line(prog, prog.blocks[MAIN()].sig, ss_m0, handle_E()));
    assert(block_ok_line(prog, MAIN()));
    // body
    let bsig = prog.blocks[BODY()].sig;
    let b0 = ss_line(prog, BODY(), 0);
    let b1 = ss_line(prog, BODY(), 1);
    let b2 = ss_line(prog, BODY(), 2);
    let b3 = ss_line(prog, BODY(), 3);
    assert(b0 == SS { env: seq![E()], lin: Map::empty(), k: false });
    assert(b1 == SS { env: seq![E()], lin: Map::<Slot, bool>::empty().insert(0, true), k: false });
    assert(b2 == b1);
    assert(b3.lin =~= Map::<Slot, bool>::empty());
    assert(prog.effs[E()][0] == Mode::Fail);
    assert(instr_ok_line(prog, bsig, b1, Instr::Perform { cap: 0, op: 0 }));
    assert forall|pc: nat| pc < prog.blocks[BODY()].code.len() implies #[trigger] instr_ok_line(
        prog,
        bsig,
        ss_line(prog, BODY(), pc),
        prog.blocks[BODY()].code[pc as int],
    ) by {
        if pc == 0 {
        } else if pc == 1 {
        } else if pc == 2 {
        } else {
            assert(pc == 3);
        }
    }
    assert(block_ok_line(prog, BODY()));
}

/// The checker accepts the program.
pub proof fn example_fail_ok_checks()
    ensures
        check(p_fail_ok()),
{
    let prog = p_fail_ok();
    assert(prog.blocks.dom() =~= set![MAIN(), BODY(), CLAUSE()]);
    lemma_main_body_fail(clause_drop());
    let csig = prog.blocks[CLAUSE()].sig;
    let c0 = ss_line(prog, CLAUSE(), 0);
    assert(c0 == SS { env: seq![], lin: Map::empty(), k: true });
    assert(instr_ok_line(prog, csig, c0, Instr::Return));
    assert(block_ok_line(prog, CLAUSE()));
    lemma_check_line(prog);
}

/// After the clause returns: the unwinder has the captured frames.
pub open spec fn f4() -> State {
    State {
        stack: seq![cf(MAIN(), 1, seq![], no_slots(), None)],
        pending: kont0(false, false).frames,
        konts: Map::empty().insert(0, kont0(false, true)),
        ..s3(true, false)
    }
}

/// After the unwinder runs `on abort` for `x`.
pub open spec fn f5() -> State {
    State {
        pending: seq![Frame::Handler(0), cf(BODY(), 2, seq![0], no_slots(), None)],
        res: Map::empty().insert(0, Res { st: RState::Aborted, on_abort: true }),
        ..f4()
    }
}

/// After the unwinder removes the frame of the body.
pub open spec fn f6() -> State {
    State { pending: seq![Frame::Handler(0)], ..f5() }
}

/// After the unwinder removes the handler frame.
pub open spec fn f7() -> State {
    State { pending: seq![], ..f6() }
}

/// After main returns: the program is done.
pub open spec fn f8() -> State {
    State { stack: seq![], ..f7() }
}

/// The full execution of the accepted program.
pub open spec fn tr_fail_ok() -> Seq<State> {
    seq![s0(), s1(), s2(true), s3(true, false), f4(), f5(), f6(), f7(), f8()]
}

/// The execution steps from the initial state to the end.
pub proof fn example_fail_ok_trace()
    ensures
        is_trace(p_fail_ok(), tr_fail_ok()),
        tr_fail_ok()[0] == init(p_fail_ok()),
        final_state(tr_fail_ok()[8]),
{
    let prog = p_fail_ok();
    lemma_steps_0_3(prog, Mode::Fail, main_ok(), seq![], body_ok(), clause_drop(), true);
    // the clause returns: it drops the fresh continuation
    let s = s3(true, false);
    assert(holds_fresh(s, tf(s)));
    let d = do_return(s);
    assert(d.stack =~= f4().stack);
    assert(d.pending =~= f4().pending);
    assert(d.konts =~= f4().konts);
    assert(!nonempty(no_slots()));
    assert(step_return(prog, s, f4()));
    // the unwinder aborts `x`
    let u = f4();
    assert(!holds_fresh(u, pf(u)));
    assert(max_slot(pf(u).slots, 0));
    assert(slot_live(u, pf(u), 0));
    let d5 = do_abort(u, 0);
    assert(x_slots().remove(0) =~= no_slots());
    assert(d5.pending =~= f5().pending);
    assert(d5.res =~= f5().res);
    assert(step_unwind_abort(u, f5()));
    // the unwinder removes the frames
    assert(!holds_fresh(f5(), pf(f5())));
    assert(f5().pending.drop_last() =~= f6().pending);
    assert(step_unwind_pop(f5(), f6()));
    assert(f6().pending.drop_last() =~= f7().pending);
    assert(step_unwind_pop(f6(), f7()));
    // main returns
    assert(!holds_fresh(f7(), tf(f7())));
    assert(f7().stack.drop_last() =~= f8().stack);
    assert(step_return(prog, f7(), f8()));
    let tr = tr_fail_ok();
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {}
        else if i == 5 {} else if i == 6 {} else {}
    }
}

/// **The hypotheses are satisfiable with a `fail` operation.** The accepted
/// program and its execution meet every hypothesis of E1-E5. The theorems
/// certify the execution: it reaches the end, no state resumes in the clause,
/// and the unwinder aborts the resource (it declares `on abort`).
pub proof fn example_fail_hypotheses_satisfiable()
    ensures
        check(p_fail_ok()),
        is_trace(p_fail_ok(), tr_fail_ok()),
        tr_fail_ok()[0] == init(p_fail_ok()),
        forall|i: int| 0 <= i < tr_fail_ok().len() ==> !#[trigger] error(p_fail_ok(), tr_fail_ok()[i]),
        forall|i: int| 0 <= i < tr_fail_ok().len() ==> !#[trigger] err_resume_fail(p_fail_ok(), tr_fail_ok()[i]),
        final_state(tr_fail_ok()[8]),
        tr_fail_ok()[8].res[0].st == RState::Aborted,
{
    example_fail_ok_checks();
    example_fail_ok_trace();
    soundness(p_fail_ok(), tr_fail_ok());
    lemma_fail_ok_theorems();
    assert(tr_fail_ok()[8].res.contains_key(0));
}

/// The theorems E1 to E5 apply to the accepted program with a `fail`
/// operation and its execution: their hypotheses hold. A lemma of its own
/// keeps the facts of the five theorems out of the proof of the example.
proof fn lemma_fail_ok_theorems()
    requires
        check(p_fail_ok()),
        is_trace(p_fail_ok(), tr_fail_ok()),
        tr_fail_ok()[0] == init(p_fail_ok()),
{
    e1_effect_safety(p_fail_ok(), tr_fail_ok());
    e2_one_shot_safety(p_fail_ok(), tr_fail_ok());
    e3_abort_safety(p_fail_ok(), tr_fail_ok());
    e4_lexical_resolution(p_fail_ok(), tr_fail_ok());
    e5_multi_shot_restriction(p_fail_ok(), tr_fail_ok());
}

// ---------------------------------------------------------------------------
// 2. The no-continuation rule is necessary: a clause of `fail` that resumes
// ---------------------------------------------------------------------------
//
//   clause: resume ; return

/// A program whose clause of a `fail` operation resumes.
pub open spec fn p_fail_resume() -> Prog {
    prog_of(Mode::Fail, main_ok(), seq![], body_ok(), clause_ok_code())
}

/// The checker rejects it (W0504: `resume` in a clause of `fail`). The
/// clause keeps every other rule: its `k` is true and it resumes one time.
pub proof fn example_fail_resume_rejected()
    ensures
        !check(p_fail_resume()),
{
    let prog = p_fail_resume();
    let c0 = ss_line(prog, CLAUSE(), 0);
    assert(c0.k);
    assert(prog.blocks[CLAUSE()].sig.kmode == Some(Mode::Fail));
    assert(!instr_ok_line(prog, prog.blocks[CLAUSE()].sig, c0, prog.blocks[CLAUSE()].code[0]));
    assert(!block_ok_line(prog, CLAUSE()));
    lemma_reject_line(prog, CLAUSE());
}

/// Without the rule, the clause reaches a `resume` with no continuation to
/// go on with: an error state, with no `resume` step.
pub proof fn example_fail_resume_is_error()
    ensures
        is_trace(p_fail_resume(), seq![s0(), s1(), s2(true), s3(true, false)]),
        init(p_fail_resume()) == s0(),
        err_resume_fail(p_fail_resume(), s3(true, false)),
        forall|s2: State| !#[trigger] step_resume(p_fail_resume(), s3(true, false), s2),
{
    let prog = p_fail_resume();
    lemma_steps_0_3(prog, Mode::Fail, main_ok(), seq![], body_ok(), clause_ok_code(), true);
    let tr = seq![s0(), s1(), s2(true), s3(true, false)];
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {} else if i == 1 {} else {}
    }
    let s = s3(true, false);
    assert(tf(s).block == CLAUSE());
    assert(prog.blocks[CLAUSE()].sig.kmode == Some(Mode::Fail));
}

} // verus!
