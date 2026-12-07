//! # The capture of a continuation into a value (plan stage F16): vacuity guards
//!
//! `Capture` gives the continuation of a clause frame to a value: a closure
//! that can resume it. The frame keeps the record of the continuation. So a
//! return of the clause drops a fresh continuation as before, as the
//! interpreter does at the exit of a clause frame (`exit_clause`). After the
//! capture, a `once` continuation cannot resume in the frame. The model
//! does not follow the value.
//!
//! * An accepted program and a full execution of it: the body holds a linear
//!   value with `on abort` across a `once` perform; the clause captures the
//!   continuation and returns; the return drops it; the unwinder aborts the
//!   value. The theorems certify the execution.
//! * A rejected program (the clause resumes, then captures) and a concrete
//!   execution that reaches `err_resume_used` at the capture. So the rule
//!   (`Capture` needs `k`) is necessary.
//! * A rejected program (the clause captures, then resumes): a `once`
//!   continuation cannot resume in the frame after a capture.

#![allow(non_snake_case)]

use vstd::prelude::*;
use super::model::*;
use super::checker::*;
use super::line::*;
use super::lexical::*;
use super::safety::*;
use super::examples::*;
use super::fail::{f5, f6, f7, f8};

verus! {

// ---------------------------------------------------------------------------
// 1. The accepted program
// ---------------------------------------------------------------------------
//
//   E.op is once.
//   main:   handle E { op => clause } in body ; return
//   body:   acquire x (on abort) ; perform E.op ; consume x ; return
//   clause: capture ; return             (the value does not resume)

/// `capture ; return`
pub open spec fn clause_capture() -> Seq<Instr> {
    seq![Instr::Capture, Instr::Return]
}

/// The accepted program with a capture.
pub open spec fn p_capture_ok() -> Prog {
    prog_of(Mode::Once, main_ok(), seq![], body_ok(), clause_capture())
}

/// The checker accepts the program.
pub proof fn example_capture_ok_checks()
    ensures
        check(p_capture_ok()),
{
    let prog = p_capture_ok();
    assert(prog.blocks.dom() =~= set![MAIN(), BODY(), CLAUSE()]);
    lemma_main_body_ok(clause_capture());
    let csig = prog.blocks[CLAUSE()].sig;
    let c0 = ss_line(prog, CLAUSE(), 0);
    let c1 = ss_line(prog, CLAUSE(), 1);
    assert(c0 == SS { env: seq![], lin: Map::empty(), k: true });
    assert(instr_ok_line(prog, csig, c0, Instr::Capture));
    assert(!c1.k);
    assert(instr_ok_line(prog, csig, c1, Instr::Return));
    assert forall|pc: nat| pc < prog.blocks[CLAUSE()].code.len() implies #[trigger] instr_ok_line(
        prog,
        csig,
        ss_line(prog, CLAUSE(), pc),
        prog.blocks[CLAUSE()].code[pc as int],
    ) by {
        if pc == 0 {
        } else {
            assert(pc == 1);
        }
    }
    assert(block_ok_line(prog, CLAUSE()));
    lemma_check_line(prog);
}

/// After `capture`: the clause frame keeps the fresh continuation.
pub open spec fn g4() -> State {
    State {
        stack: seq![cf(MAIN(), 1, seq![], no_slots(), None), cf(CLAUSE(), 1, seq![], no_slots(), Some(0))],
        ..s3(true, false)
    }
}

/// After the clause returns: the return drops the fresh continuation, and
/// the unwinder has the captured frames.
pub open spec fn g5() -> State {
    State {
        stack: seq![cf(MAIN(), 1, seq![], no_slots(), None)],
        pending: kont0(false, false).frames,
        konts: Map::empty().insert(0, kont0(false, true)),
        ..s3(true, false)
    }
}

/// The full execution of the accepted program.
pub open spec fn tr_capture_ok() -> Seq<State> {
    seq![s0(), s1(), s2(true), s3(true, false), g4(), g5(), f5(), f6(), f7(), f8()]
}

/// The execution steps from the initial state to the end.
pub proof fn example_capture_ok_trace()
    ensures
        is_trace(p_capture_ok(), tr_capture_ok()),
        tr_capture_ok()[0] == init(p_capture_ok()),
        final_state(tr_capture_ok()[9]),
{
    let prog = p_capture_ok();
    lemma_steps_0_3(prog, Mode::Once, main_ok(), seq![], body_ok(), clause_capture(), true);
    // the clause captures its continuation
    let s = s3(true, false);
    assert(resume_ok_dyn(s, tf(s)));
    assert(upd_top(s, adv(tf(s))) =~= g4().stack);
    assert(step_capture(prog, s, g4()));
    // the clause returns: it drops the fresh continuation
    let t = g4();
    assert(holds_fresh(t, tf(t)));
    let d = do_return(t);
    assert(d.stack =~= g5().stack);
    assert(d.pending =~= g5().pending);
    assert(d.konts =~= g5().konts);
    assert(!nonempty(no_slots()));
    assert(step_return(prog, t, g5()));
    // the unwinder aborts `x`
    let u = g5();
    assert(!holds_fresh(u, pf(u)));
    assert(max_slot(pf(u).slots, 0));
    assert(slot_live(u, pf(u), 0));
    let d6 = do_abort(u, 0);
    assert(x_slots().remove(0) =~= no_slots());
    assert(d6.pending =~= f5().pending);
    assert(d6.res =~= f5().res);
    assert(d6.stack =~= f5().stack);
    assert(d6.konts =~= f5().konts);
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
    let tr = tr_capture_ok();
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {}
        else if i == 5 {} else if i == 6 {} else if i == 7 {} else {}
    }
}

/// **The hypotheses are satisfiable with a capture.** The accepted program
/// and its execution meet every hypothesis of E1-E5. The theorems certify
/// the execution: it reaches the end, and the unwinder aborts the resource
/// (it declares `on abort`), because the clause frame dropped the captured
/// continuation at its return.
pub proof fn example_capture_hypotheses_satisfiable()
    ensures
        check(p_capture_ok()),
        is_trace(p_capture_ok(), tr_capture_ok()),
        tr_capture_ok()[0] == init(p_capture_ok()),
        forall|i: int| 0 <= i < tr_capture_ok().len() ==> !#[trigger] error(p_capture_ok(), tr_capture_ok()[i]),
        final_state(tr_capture_ok()[9]),
        tr_capture_ok()[9].res[0].st == RState::Aborted,
{
    example_capture_ok_checks();
    example_capture_ok_trace();
    soundness(p_capture_ok(), tr_capture_ok());
    lemma_capture_ok_theorems();
    assert(tr_capture_ok()[9].res.contains_key(0));
}

/// The theorems E1 to E5 apply to the accepted program with a capture and
/// its execution: their hypotheses hold.
proof fn lemma_capture_ok_theorems()
    requires
        check(p_capture_ok()),
        is_trace(p_capture_ok(), tr_capture_ok()),
        tr_capture_ok()[0] == init(p_capture_ok()),
{
    e1_effect_safety(p_capture_ok(), tr_capture_ok());
    e2_one_shot_safety(p_capture_ok(), tr_capture_ok());
    e3_abort_safety(p_capture_ok(), tr_capture_ok());
    e4_lexical_resolution(p_capture_ok(), tr_capture_ok());
    e5_multi_shot_restriction(p_capture_ok(), tr_capture_ok());
}

// ---------------------------------------------------------------------------
// 2. The capture rule is necessary: a capture after a `resume`
// ---------------------------------------------------------------------------
//
//   clause: resume ; capture ; return

/// `resume ; capture ; return`
pub open spec fn clause_resume_capture() -> Seq<Instr> {
    seq![Instr::Resume, Instr::Capture, Instr::Return]
}

/// A program whose clause captures a `once` continuation that resumed.
pub open spec fn p_resume_capture() -> Prog {
    prog_of(Mode::Once, main_ok(), seq![], body_ok(), clause_resume_capture())
}

/// The checker rejects it (`Capture` needs `k`, and `resume` consumes a
/// `once` `k`).
pub proof fn example_resume_capture_rejected()
    ensures
        !check(p_resume_capture()),
{
    let prog = p_resume_capture();
    let c1 = ss_line(prog, CLAUSE(), 1);
    assert(ss_line(prog, CLAUSE(), 0).k);
    assert(!c1.k);
    assert(!instr_ok_line(prog, prog.blocks[CLAUSE()].sig, c1, prog.blocks[CLAUSE()].code[1]));
    assert(!block_ok_line(prog, CLAUSE()));
    lemma_reject_line(prog, CLAUSE());
}

/// Without the rule, the capture takes a used `once` continuation.
pub proof fn example_resume_capture_is_error()
    ensures
        is_trace(p_resume_capture(), seq![s0(), s1(), s2(true), s3(true, false), s4(), s5(), s6(), s7()]),
        init(p_resume_capture()) == s0(),
        err_resume_used(p_resume_capture(), s7()),
{
    let prog = p_resume_capture();
    lemma_steps_0_3(prog, Mode::Once, main_ok(), seq![], body_ok(), clause_resume_capture(), true);
    lemma_steps_3_7(prog, main_ok(), clause_resume_capture());
    let tr = seq![s0(), s1(), s2(true), s3(true, false), s4(), s5(), s6(), s7()];
    assert forall|i: int| 0 <= i < tr.len() - 1 implies step(prog, #[trigger] tr[i], tr[i + 1]) by {
        if i == 0 {} else if i == 1 {} else if i == 2 {} else if i == 3 {} else if i == 4 {}
        else if i == 5 {} else {}
    }
}

// ---------------------------------------------------------------------------
// 3. A `once` continuation does not resume in the frame after a capture
// ---------------------------------------------------------------------------
//
//   clause: capture ; resume ; return

/// `capture ; resume ; return`
pub open spec fn clause_capture_resume() -> Seq<Instr> {
    seq![Instr::Capture, Instr::Resume, Instr::Return]
}

/// A program whose clause resumes a `once` continuation that it captured.
pub open spec fn p_capture_resume() -> Prog {
    prog_of(Mode::Once, main_ok(), seq![], body_ok(), clause_capture_resume())
}

/// The checker rejects it: the capture consumes a `once` `k`.
pub proof fn example_capture_resume_rejected()
    ensures
        !check(p_capture_resume()),
{
    let prog = p_capture_resume();
    let c1 = ss_line(prog, CLAUSE(), 1);
    assert(ss_line(prog, CLAUSE(), 0).k);
    assert(!c1.k);
    assert(!instr_ok_line(prog, prog.blocks[CLAUSE()].sig, c1, prog.blocks[CLAUSE()].code[1]));
    assert(!block_ok_line(prog, CLAUSE()));
    lemma_reject_line(prog, CLAUSE());
}

} // verus!
