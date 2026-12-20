//! # L3. Lifecycle: the exec state machines and the effects model
//!
//! The interpreter keeps one exec record per continuation (`Continuation`)
//! and per linear value (`Linear`), from
//! `crates/weft-verified/src/lifecycle.rs`. The effects model
//! (`proofs/effects/src/model.rs`) keeps a `Kont` record per continuation
//! and a `Res` record per linear resource.
//!
//! `kont_rel` and `lin_rel` relate an exec record to a model record. Each
//! function below calls one exec operation and proves, from the
//! postcondition of that operation only:
//!
//! * the exec operation succeeds only where the model allows the step, and
//!   the relation holds between the new exec record and the model record
//!   after that step;
//! * where the model step is an error, the exec operation fails and does
//!   not change the record.
//!
//! The steps are the model functions themselves: `do_perform`, `do_resume`,
//! `do_return`, `do_drop`, `do_acquire`, `do_consume`, `do_abort` and `do_call`.
//!
//! The exec records are not `Copy` and not `Clone`. A new record comes only
//! from `new` or from `fork_multi` (`fork_linked`), so each function below
//! changes one record.
//!
//! Each function requires `kont_rel` or `lin_rel` and gives it again after a
//! step that the model takes. Thus the relations hold along each sequence of
//! these operations, as long as each exec operation is a model step.
//!
//! Two differences are proved, not hidden. Both are about copies and
//! `multi` continuations. Since track P stage L4, the model drops a fresh
//! `multi` continuation at a return and in the unwinder (as `drop_now`
//! does), and marks a `multi` continuation used at its first resume (as
//! `resume` does). So a return, an unwind and a resume of one record are the
//! model steps exactly, for `once` and for `multi` records.
//!
//! * After a drop or an `end`, the exec record is `Dropped`, and an exec
//!   resume fails. The model allows a resume of a `multi` continuation that
//!   is used (`ex_multi_dropped_resume`). A closure that resumes cannot leave
//!   its clause (W0313, W0314), so a checked program does not resume there.
//! * The interpreter gives each copy of a clause frame in a `multi`
//!   continuation a fork of its record (`fork_multi`), with a copy of its
//!   frames. The model shares the record and the frames between the copies.
//!   `fork_linked` proves that each fork relates to the shared record at the
//!   copy. After one copy uses the shared record, the fork of another copy
//!   is still `Fresh`. For a `multi` record, `kont_rel` allows that, and the
//!   fork can resume (`ex_multi_fork_resume`). For a `once` record, the
//!   link gives no relation after that use. E5 proves that no copy resumes a
//!   shared `once` continuation in a checked program; a copy can still drop
//!   its fork, and the interpreter then aborts the copy of the frames (W0503
//!   gives that these frames hold no linear value).

use vstd::prelude::*;
use crate::lifecycle::{Continuation, ContState, ContError, Linear, LinState, LinError};
use crate::effects::model::{
    State, Kont, Prog, Res, RState, Mode, Instr, HId, Slot, at_instr, instr_at, tf, pf, op_mode,
    do_perform, resume_ok_dyn, do_resume, step_resume, err_resume_used, do_return, step_return,
    holds_fresh, nonempty, unwinding, do_drop, step_unwind_drop, do_acquire, step_acquire,
    do_consume, step_consume, slot_live, err_consumed_twice, do_abort, step_unwind_abort, max_slot,
    err_unwind_dead, err_no_on_abort, releasable, BlockId, do_call, step_call, moved_vals, seq_map,
};

verus! {

// ---------------------------------------------------------------------------
// Continuations
// ---------------------------------------------------------------------------

/// The model record `kt` is the record of the exec continuation `c`.
///
/// * `Fresh`: the same mode, not used, or a `multi` record that another
///   copy used (the model shares it, see the module comment).
/// * `Resumed`: the same mode, used.
/// * `Dropped`: the same mode, used.
pub open spec fn kont_rel(c: Continuation, kt: Kont) -> bool {
    &&& kt.multi == c.multi
    &&& match c.state {
        ContState::Fresh => !kt.used || kt.multi,
        ContState::Resumed => kt.used,
        ContState::Dropped => kt.used,
    }
}

/// A perform makes a continuation. `kont_rel` holds between the exec record
/// of `Continuation::new` and the record that `do_perform` adds.
pub fn perform_linked(
    multi: bool,
    Ghost(prog): Ghost<Prog>,
    Ghost(s): Ghost<State>,
    Ghost(c): Ghost<HId>,
    Ghost(op): Ghost<nat>,
    Ghost(j): Ghost<int>,
) -> (k: Continuation)
    requires
        multi == (op_mode(prog, s, c, op) == Mode::Multi),
    ensures
        k.state == ContState::Fresh,
        do_perform(prog, s, c, op, j).konts.contains_key(s.next_k),
        kont_rel(k, do_perform(prog, s, c, op, j).konts[s.next_k]),
{
    Continuation::new(multi)
}

/// **Resume.** A successful exec resume is the model step `step_resume`. A
/// resume that the model calls an error (`err_resume_used`) fails in exec.
/// Before a drop, the exec resume succeeds exactly when the model allows it.
/// After a drop, the exec resume fails. For a `multi` record, the model can
/// still allow it (see the module comment). The resume is not in a clause
/// of a `fail` operation: the type pass rejects that (W0504), so the
/// interpreter never runs it, and the model has no step for it.
pub fn resume_linked(k: &mut Continuation, Ghost(prog): Ghost<Prog>, Ghost(s): Ghost<State>) -> (r: Result<(), ContError>)
    requires
        at_instr(prog, s),
        instr_at(prog, tf(s)) is Resume,
        tf(s).k is Some,
        s.konts.contains_key(tf(s).k->0),
        kont_rel(*old(k), s.konts[tf(s).k->0]),
        prog.blocks[tf(s).block].sig.kmode != Some(Mode::Fail),
    ensures
        r is Ok ==> step_resume(prog, s, do_resume(s)) && do_resume(s).konts.contains_key(tf(s).k->0)
            && kont_rel(*final(k), do_resume(s).konts[tf(s).k->0]),
        r is Err ==> *final(k) == *old(k),
        err_resume_used(prog, s) ==> r is Err,
        old(k).state != ContState::Dropped ==> (r is Ok <==> resume_ok_dyn(s, tf(s))),
        old(k).state == ContState::Dropped ==> r is Err,
{
    k.resume()
}

/// **Return of a clause.** The exec drop is the drop in `do_return`. The
/// exec reports an abort when the model sends the captured frames to the
/// unwinder, and for a `once` continuation only then.
pub fn return_linked(k: &mut Continuation, Ghost(prog): Ghost<Prog>, Ghost(s): Ghost<State>) -> (aborts: bool)
    requires
        at_instr(prog, s),
        instr_at(prog, tf(s)) is Return,
        !nonempty(tf(s).slots),
        tf(s).k is Some,
        s.konts.contains_key(tf(s).k->0),
        kont_rel(*old(k), s.konts[tf(s).k->0]),
    ensures
        step_return(prog, s, do_return(s)),
        do_return(s).konts.contains_key(tf(s).k->0),
        kont_rel(*final(k), do_return(s).konts[tf(s).k->0]),
        holds_fresh(s, tf(s)) ==> aborts && do_return(s).pending == s.pending + s.konts[tf(s).k->0].frames,
        !old(k).multi ==> (aborts == holds_fresh(s, tf(s))),
        aborts ==> final(k).state == ContState::Dropped,
        !aborts ==> *final(k) == *old(k),
{
    k.drop_now()
}

/// **Exit of a clause frame.** `exit_clause` is the `drop_now`, then the
/// `end`, that the interpreter does when a clause frame leaves the stack at
/// a return. It is the model step
/// `step_return`, as `return_linked`, and the exec record is ended after it:
/// each later exec resume fails (`resume_linked`, `late_link.rs`).
pub fn exit_linked(k: &mut Continuation, Ghost(prog): Ghost<Prog>, Ghost(s): Ghost<State>) -> (aborts: bool)
    requires
        at_instr(prog, s),
        instr_at(prog, tf(s)) is Return,
        !nonempty(tf(s).slots),
        tf(s).k is Some,
        s.konts.contains_key(tf(s).k->0),
        kont_rel(*old(k), s.konts[tf(s).k->0]),
    ensures
        step_return(prog, s, do_return(s)),
        do_return(s).konts.contains_key(tf(s).k->0),
        kont_rel(*final(k), do_return(s).konts[tf(s).k->0]),
        holds_fresh(s, tf(s)) ==> aborts && do_return(s).pending == s.pending + s.konts[tf(s).k->0].frames,
        !old(k).multi ==> (aborts == holds_fresh(s, tf(s))),
        final(k).state == ContState::Dropped,
{
    k.exit_clause()
}

/// **End of a clause.** The interpreter ends the exec record after the drop
/// of a clause return, of an unwind or of a frame that does not run. Then an
/// exec resume fails. The model has no step here: its record does not change,
/// and the records stay related. For a `multi` record the model can still
/// allow a resume, so the exec is stricter (see the module comment).
pub fn end_linked(k: &mut Continuation, Ghost(kt): Ghost<Kont>)
    requires
        old(k).state != ContState::Fresh,
        kont_rel(*old(k), kt),
    ensures
        final(k).state == ContState::Dropped,
        final(k).multi == old(k).multi,
        kont_rel(*final(k), kt),
{
    k.end()
}

/// **Unwind of a clause frame.** The exec drop is the model step
/// `step_unwind_drop`. If the model does not drop, the model record stays
/// related.
pub fn unwind_drop_linked(k: &mut Continuation, Ghost(s): Ghost<State>) -> (aborts: bool)
    requires
        unwinding(s),
        s.pending.last() is Code,
        pf(s).k is Some,
        s.konts.contains_key(pf(s).k->0),
        kont_rel(*old(k), s.konts[pf(s).k->0]),
    ensures
        holds_fresh(s, pf(s)) ==> aborts && step_unwind_drop(s, do_drop(s)) && do_drop(s).konts.contains_key(
            pf(s).k->0,
        ) && kont_rel(*final(k), do_drop(s).konts[pf(s).k->0]),
        !holds_fresh(s, pf(s)) ==> kont_rel(*final(k), s.konts[pf(s).k->0]),
        !old(k).multi ==> (aborts == holds_fresh(s, pf(s))),
        aborts ==> final(k).state == ContState::Dropped,
        !aborts ==> *final(k) == *old(k),
{
    k.drop_now()
}

/// The model step `s` resumes a `multi` continuation. `do_resume` pushes
/// the frames of its record, and only that record changes (it is used).
/// Thus each copy of a clause frame in the pushed frames shares the model
/// record of the original frame.
pub open spec fn multi_resume(prog: Prog, s: State) -> bool {
    &&& at_instr(prog, s)
    &&& instr_at(prog, tf(s)) is Resume
    &&& resume_ok_dyn(s, tf(s))
    &&& prog.blocks[tf(s).block].sig.kmode != Some(Mode::Fail)
    &&& s.konts[tf(s).k->0].multi
}

/// Frame `i` of the record of the continuation that `s` resumes is a code
/// frame that holds the continuation `kid`.
pub open spec fn copied_holds(s: State, i: int, kid: crate::effects::model::KId) -> bool {
    let kt = s.konts[tf(s).k->0];
    &&& 0 <= i < kt.frames.len()
    &&& kt.frames[i] is Code
    &&& kt.frames[i]->Code_0.k == Some(kid)
}

/// **Copy of a clause frame in a `multi` resume.** The interpreter copies
/// the frames of a `multi` continuation at each resume, and gives each copy
/// of a clause frame a new record from `fork_multi`
/// (`crates/weft-interp/src/machine/effects.rs`, `copy_frames`). The model
/// step `do_resume` pushes the same frames. The record `kid` of a copied
/// clause frame does not change.
///
/// * A fork is the exec record of the copy. It relates to the model record
///   of the original frame after the step, and it has the state of the
///   original record.
/// * The original record is a fresh `once` record exactly when the model
///   record is `fresh_once`. If the step copies a frame that holds that
///   record (`copied_holds`), two frames that can run hold it after the step
///   (the copy and the frame in the `multi` continuation). Before track P
///   stage L4 that was the error `err_dup`. Now the copies share the record:
///   E5 proves that in a checked program none of them can resume it, and E2
///   that a second resume is `err_resume_used`.
pub fn fork_linked(
    t: &Continuation,
    Ghost(prog): Ghost<Prog>,
    Ghost(s): Ghost<State>,
    Ghost(kid): Ghost<crate::effects::model::KId>,
    Ghost(i): Ghost<int>,
) -> (r: Continuation)
    requires
        multi_resume(prog, s),
        s.konts.contains_key(kid),
        kid != tf(s).k->0,
        kont_rel(*t, s.konts[kid]),
    ensures
        step_resume(prog, s, do_resume(s)),
        do_resume(s).konts[kid] == s.konts[kid],
        r == *t,
        kont_rel(r, do_resume(s).konts[kid]),
        (t.state == ContState::Fresh && !t.multi) ==> crate::effects::model::fresh_once(s, kid),
        crate::effects::model::fresh_once(s, kid) && copied_holds(s, i, kid) ==> {
            let s2 = do_resume(s);
            let base = crate::effects::model::upd_top(s, crate::effects::model::adv(tf(s)));
            &&& crate::effects::model::fresh_once(s2, kid)
            &&& crate::effects::model::k_at(s2, crate::effects::model::Pos::Stk((base.len() + i) as nat), kid)
            &&& crate::effects::model::k_at(s2, crate::effects::model::Pos::Knt(tf(s).k->0, i as nat), kid)
        },
{
    let r = t.fork_multi();
    proof {
        let s2 = do_resume(s);
        assert(s2.konts[kid] == s.konts[kid]);
        if crate::effects::model::fresh_once(s, kid) && copied_holds(s, i, kid) {
            let kt = s.konts[tf(s).k->0];
            let base = crate::effects::model::upd_top(s, crate::effects::model::adv(tf(s)));
            assert(s2.stack == base + kt.frames);
            let p1 = crate::effects::model::Pos::Stk((base.len() + i) as nat);
            let p2 = crate::effects::model::Pos::Knt(tf(s).k->0, i as nat);
            assert(s2.stack[base.len() + i] == kt.frames[i]);
            assert(s2.konts[tf(s).k->0].frames == kt.frames);
            assert(crate::effects::model::frame_at(s2, p1) == kt.frames[i]);
            assert(crate::effects::model::frame_at(s2, p2) == kt.frames[i]);
            assert(crate::effects::model::k_at(s2, p1, kid));
            assert(crate::effects::model::k_at(s2, p2, kid));
        }
    }
    r
}

// ---------------------------------------------------------------------------
// Linear values
// ---------------------------------------------------------------------------

/// The model resource `r` has the state and the `on abort` flag of the exec
/// record `l`.
pub open spec fn lin_rel(l: Linear, r: Res) -> bool {
    &&& l.on_abort == r.on_abort
    &&& match l.state {
        LinState::Live => r.st == RState::Live,
        LinState::Consumed => r.st == RState::Consumed,
        LinState::Aborted => r.st == RState::Aborted,
    }
}

/// **Acquire.** `lin_rel` holds between the exec record of `Linear::new` and
/// the resource that `do_acquire` adds.
pub fn acquire_linked(Ghost(prog): Ghost<Prog>, Ghost(s): Ghost<State>, Ghost(slot): Ghost<Slot>, on_abort: bool) -> (l: Linear)
    requires
        at_instr(prog, s),
        instr_at(prog, tf(s)) == (Instr::Acquire { slot, on_abort }),
        !tf(s).slots.contains_key(slot),
    ensures
        step_acquire(prog, s, do_acquire(s, slot, on_abort)),
        do_acquire(s, slot, on_abort).res.contains_key(s.next_res),
        lin_rel(l, do_acquire(s, slot, on_abort).res[s.next_res]),
{
    Linear::new(on_abort)
}

/// **Consume with a fault.** The interpreter consumes a linear value with
/// `consume_or_fault` and stops with its fault (`consume_lin` in
/// `crates/weft-interp/src/machine/exec.rs`). A success is the model step
/// `step_consume`. A fault is exactly the model error `err_consumed_twice`,
/// and it does not change the record. The fault tells the model state of
/// the resource: `Twice` for `Consumed`, `AfterAbort` for `Aborted`.
pub fn consume_fault_linked(
    l: &mut Linear,
    Ghost(prog): Ghost<Prog>,
    Ghost(s): Ghost<State>,
    Ghost(slot): Ghost<Slot>,
) -> (r: Result<(), crate::lifecycle::ConsumeFault>)
    requires
        at_instr(prog, s),
        instr_at(prog, tf(s)) == (Instr::Consume { slot }),
        tf(s).slots.contains_key(slot),
        s.res.contains_key(tf(s).slots[slot]),
        lin_rel(*old(l), s.res[tf(s).slots[slot]]),
    ensures
        r is Ok <==> slot_live(s, tf(s), slot),
        r is Ok ==> step_consume(prog, s, do_consume(s, slot)) && do_consume(s, slot).res.contains_key(
            tf(s).slots[slot],
        ) && lin_rel(*final(l), do_consume(s, slot).res[tf(s).slots[slot]]),
        r is Err <==> err_consumed_twice(prog, s),
        r is Err ==> *final(l) == *old(l),
        r == Err::<(), crate::lifecycle::ConsumeFault>(crate::lifecycle::ConsumeFault::Twice) <==> s.res[tf(
            s,
        ).slots[slot]].st == RState::Consumed,
        r == Err::<(), crate::lifecycle::ConsumeFault>(crate::lifecycle::ConsumeFault::AfterAbort) <==> s.res[tf(
            s,
        ).slots[slot]].st == RState::Aborted,
{
    l.consume_or_fault()
}

/// **Consume.** A successful exec consume is the model step `step_consume`.
/// A consume that the model calls an error (`err_consumed_twice`) fails in
/// exec and does not change the record.
pub fn consume_linked(l: &mut Linear, Ghost(prog): Ghost<Prog>, Ghost(s): Ghost<State>, Ghost(slot): Ghost<Slot>) -> (r: Result<(), LinError>)
    requires
        at_instr(prog, s),
        instr_at(prog, tf(s)) == (Instr::Consume { slot }),
        tf(s).slots.contains_key(slot),
        s.res.contains_key(tf(s).slots[slot]),
        lin_rel(*old(l), s.res[tf(s).slots[slot]]),
    ensures
        r is Ok <==> slot_live(s, tf(s), slot),
        r is Ok ==> step_consume(prog, s, do_consume(s, slot)) && do_consume(s, slot).res.contains_key(
            tf(s).slots[slot],
        ) && lin_rel(*final(l), do_consume(s, slot).res[tf(s).slots[slot]]),
        r is Err ==> err_consumed_twice(prog, s) && *final(l) == *old(l),
{
    l.consume()
}

/// **Move into a call.** A call can move linear values into the callee
/// (`Call { moves }`). The exec record moves with the value, and the call
/// does not change the resource table. So `lin_rel` holds again for the
/// value in slot `j` of the callee.
pub proof fn move_linked(
    l: Linear,
    prog: Prog,
    s: State,
    block: BlockId,
    caps: Seq<nat>,
    moves: Seq<Slot>,
    j: int,
)
    requires
        at_instr(prog, s),
        instr_at(prog, tf(s)) == (Instr::Call { block, caps, moves }),
        step_call(prog, s, do_call(prog, s, block, caps, moves)),
        0 <= j < moves.len(),
        s.res.contains_key(tf(s).slots[moves[j]]),
        lin_rel(l, s.res[tf(s).slots[moves[j]]]),
    ensures
        do_call(prog, s, block, caps, moves).res == s.res,
        do_call(prog, s, block, caps, moves).stack.last() is Code,
        do_call(prog, s, block, caps, moves).stack.last()->Code_0.slots == seq_map(
            moved_vals(tf(s).slots, moves),
        ),
        moved_vals(tf(s).slots, moves)[j] == tf(s).slots[moves[j]],
        lin_rel(l, do_call(prog, s, block, caps, moves).res[moved_vals(tf(s).slots, moves)[j]]),
{
    let s2 = do_call(prog, s, block, caps, moves);
    assert(s2.stack.last() == s2.stack[s2.stack.len() - 1]);
}

/// **Unwind of a linear value.** The unwinder takes the value in the highest
/// slot `sl` of the top pending frame (a static order, `docs/ir.md` 9.5). The exec record runs `on abort` exactly when
/// the model resource is live and its type has `on abort`. Then the exec
/// step is the model step `step_unwind_abort`. For a live value with no
/// `on abort`, the exec unwind fails, and the model state is the error
/// `err_no_on_abort`. For a value that is not live, the exec unwind does not
/// run `on abort`, and the model state is the error `err_unwind_dead`. A
/// result other than `Ok(true)` does not change the exec record. A value
/// in a kept slot that the unwinder gives back to its handle site
/// (`releasable`, the model step `step_unwind_keep`) does not come here:
/// the interpreter does not unwind it, and its record stays live.
pub fn unwind_linked(l: &mut Linear, Ghost(prog): Ghost<Prog>, Ghost(s): Ghost<State>, Ghost(sl): Ghost<Slot>) -> (r: Result<bool, LinError>)
    requires
        !releasable(prog, s, pf(s), sl),
        unwinding(s),
        s.pending.last() is Code,
        !holds_fresh(s, pf(s)),
        max_slot(pf(s).slots, sl),
        s.res.contains_key(pf(s).slots[sl]),
        lin_rel(*old(l), s.res[pf(s).slots[sl]]),
    ensures
        r == Ok::<bool, LinError>(true) <==> slot_live(s, pf(s), sl) && s.res[pf(s).slots[sl]].on_abort,
        r == Ok::<bool, LinError>(true) ==> step_unwind_abort(s, do_abort(s, sl))
            && do_abort(s, sl).res.contains_key(pf(s).slots[sl]) && lin_rel(
            *final(l),
            do_abort(s, sl).res[pf(s).slots[sl]],
        ),
        r is Err <==> slot_live(s, pf(s), sl) && !s.res[pf(s).slots[sl]].on_abort,
        r is Err ==> err_no_on_abort(prog, s) && *final(l) == *old(l),
        r == Ok::<bool, LinError>(false) <==> !slot_live(s, pf(s), sl),
        r == Ok::<bool, LinError>(false) ==> err_unwind_dead(s) && *final(l) == *old(l),
{
    l.unwind()
}

} // verus!
