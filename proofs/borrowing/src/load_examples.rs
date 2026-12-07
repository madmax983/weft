//! Sanity checks of `Load` (a reference that a referent holds). The checker
//! accepts a load through a valid reference, and the soundness theorem
//! applies to it. The checker rejects a load through a killed reference, and
//! a load of a killed held reference followed by a read: each rejected
//! program has a run that dereferences a freed allocation. So the two rules
//! of `Load` (the source must be valid, and the destination gets the group
//! of the held reference) are necessary.

#![allow(non_snake_case)]

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::examples::*;

verus! {

/// The prefix `damage_prefix`, then `a = *rd.f` (the held reference is
/// `rd`), then a read through `a`.
pub open spec fn load_ok() -> Seq<Instr> {
    damage_prefix().push(Instr::Load { dst: A(), src: RD(), held: RD() }).push(Instr::Read { src: A(), field: 0 })
}

/// The prefix, then a load through `ring` after `d.damage(10)`.
pub open spec fn load_bad_src() -> Seq<Instr> {
    damage_prefix().push(Instr::Load { dst: A(), src: RING(), held: RD() })
}

/// The prefix, then a load of the held reference `ring` (killed by
/// `d.damage(10)`) through `rd`, then a read through the loaded reference.
pub open spec fn load_bad_held() -> Seq<Instr> {
    damage_prefix().push(Instr::Load { dst: A(), src: RD(), held: RING() }).push(Instr::Read { src: A(), field: 0 })
}

/// The checker states of the prefix `damage_prefix` in a program that
/// starts with it.
proof fn lemma_prefix_states(p: Seq<Instr>, k: nat)
    requires
        damage_prefix().len() <= p.len(),
        forall|j: int| 0 <= j < damage_prefix().len() ==> p[j] == #[trigger] damage_prefix()[j],
        k <= 5,
    ensures
        ss_at(ss0(), p, k) == ss_at(ss0(), damage_bad(), k),
{
    lemma_ss_at_prefix(ss0(), damage_prefix(), p, k);
    lemma_ss_at_prefix(ss0(), damage_prefix(), damage_bad(), k);
}

/// After the prefix, only `rd` is valid.
proof fn lemma_s5()
    ensures
        ss_at(ss0(), damage_bad(), 5).vars == map![RD() => g(D(), seq![])],
{
    let sts = lemma_damage_states();
    assert(ss_at(ss0(), damage_bad(), 5) == sts[5]);
}

/// The checker accepts `load_ok`: `a` gets the group of `rd`.
pub proof fn example_load_ok()
    ensures
        check(ss0(), load_ok()),
{
    let p = load_ok();
    lemma_s5();
    example_damage_ok();
    let s6 = post(ss_at(ss0(), damage_bad(), 5), p[5]);
    assert(s6.vars =~= map![RD() => g(D(), seq![]), A() => g(D(), seq![])]);
    assert forall|k: nat| k < p.len() implies #[trigger] instr_ok(ss_at(ss0(), p, k), p[k as int]) by {
        if k < 5 {
            lemma_prefix_states(p, k);
            lemma_ss_at_prefix(ss0(), damage_prefix(), p, k);
            assert(instr_ok(ss_at(ss0(), damage_prefix(), k), damage_prefix()[k as int]));
        } else if k == 5 {
            lemma_prefix_states(p, 5);
        } else {
            lemma_prefix_states(p, 5);
            assert(ss_at(ss0(), p, 6) == post(ss_at(ss0(), p, 5), p[5]));
        }
    }
}

/// The checker rejects `load_bad_src`: `d.damage(10)` kills `ring`.
pub proof fn example_load_bad_src_rejected()
    ensures
        !check(ss0(), load_bad_src()),
{
    let p = load_bad_src();
    lemma_s5();
    lemma_prefix_states(p, 5);
    assert(!instr_ok(ss_at(ss0(), p, 5), p[5]));
}

/// The checker rejects `load_bad_held`: the load of the killed `ring`
/// gives no valid `a`, so the read through `a` fails.
pub proof fn example_load_bad_held_rejected()
    ensures
        !check(ss0(), load_bad_held()),
{
    let p = load_bad_held();
    lemma_s5();
    lemma_prefix_states(p, 5);
    let s6 = post(ss_at(ss0(), damage_bad(), 5), p[5]);
    assert(s6.vars =~= map![RD() => g(D(), seq![])].remove(A()));
    assert(ss_at(ss0(), p, 6) == post(ss_at(ss0(), p, 5), p[5]));
    assert(!instr_ok(ss_at(ss0(), p, 6), p[6]));
}

/// The state after `a = *rd.f` with the held reference `rd`.
pub open spec fn t5a() -> DState {
    DState { vars: t4().vars.insert(A(), t4().vars[RD()]), ..t4() }
}

/// The state after `a = *rd.f` with the held reference `ring` (dangling).
pub open spec fn t5r() -> DState {
    DState { vars: t4().vars.insert(A(), t4().vars[RING()]), ..t4() }
}

/// The steps of the concrete runs after the prefix.
proof fn lemma_load_steps()
    ensures
        step(t4(), load_ok()[5], t5a()),
        step(t5a(), load_ok()[6], t5a()),
        ub(t4(), load_bad_src()[5]),
        step(t4(), load_bad_held()[5], t5r()),
        ub(t5r(), load_bad_held()[6]),
{
    assert(t4().heap.contains_key(0nat));
    assert(!dangling(t4(), RD()));
    assert(t5a().vars[A()] == ptr_to(st0().heap, 0));
    assert(t5a().heap[0nat].data.len() == 1);
    assert(!t4().heap.contains_key(1nat));
    assert(t5r().vars[A()] == ptr_to(st0().heap, 1));
    assert(!t5r().heap.contains_key(1nat));
}

/// The run of the prefix from `st0` in which `damage` frees the ring.
proof fn lemma_prefix_run(p: Seq<Instr>) -> (t: Seq<DState>)
    requires
        p.len() >= 5,
        forall|j: int| 0 <= j < 5 ==> p[j] == #[trigger] damage_bad()[j],
    ensures
        t == seq![st0(), t1(), t2(), t2(), t4(), t4()],
        forall|k: int| 0 <= k < 5 ==> step(#[trigger] t[k], p[k], t[k + 1]),
        wf(t[0]),
{
    hide(step);
    hide(wf);
    hide(st0);
    hide(t1);
    hide(t2);
    hide(t4);
    lemma_st0_wf();
    lemma_damage_steps_0_2();
    lemma_damage_step_3();
    lemma_damage_steps_4_5();
    let t = seq![st0(), t1(), t2(), t2(), t4(), t4()];
    assert forall|k: int| 0 <= k < 5 implies step(#[trigger] t[k], p[k], t[k + 1]) by {
        assert(p[k] == damage_bad()[k]);
        if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {} else {}
    }
    t
}

/// A run of `load_bad_src` from `st0` in which `damage` frees the ring: the
/// load reads through the freed ring.
pub proof fn example_load_bad_src_is_ub() -> (trace: Seq<DState>)
    ensures
        is_trace(load_bad_src(), trace),
        trace[0] == st0(),
        wf(trace[0]),
        ub(trace[5], load_bad_src()[5]),
{
    hide(step);
    hide(ub);
    hide(t4);
    let p = load_bad_src();
    assert forall|j: int| 0 <= j < 5 implies #[trigger] p[j] == damage_bad()[j] by {}
    let t = lemma_prefix_run(p);
    lemma_load_steps();
    assert(is_trace(p, t));
    t
}

/// A run of `load_bad_held` from `st0`: the load copies the dangling `ring`,
/// and the read through `a` reads the freed ring.
pub proof fn example_load_bad_held_is_ub() -> (trace: Seq<DState>)
    ensures
        is_trace(load_bad_held(), trace),
        trace[0] == st0(),
        wf(trace[0]),
        ub(trace[6], load_bad_held()[6]),
{
    hide(step);
    hide(ub);
    hide(t4);
    hide(t5r);
    let p = load_bad_held();
    assert forall|j: int| 0 <= j < 5 implies #[trigger] p[j] == damage_bad()[j] by {}
    let t = lemma_prefix_run(p);
    lemma_load_steps();
    let trace = t.push(t5r());
    assert(is_trace(p, trace)) by {
        assert forall|k: int| 0 <= k < trace.len() - 1 implies step(#[trigger] trace[k], p[k], trace[k + 1]) by {
            if k < 5 {
                assert(trace[k] == t[k] && trace[k + 1] == t[k + 1]);
            } else {
                assert(trace[5] == t4() && trace[6] == t5r());
            }
        }
    }
    trace
}

/// A run of `load_ok` meets each hypothesis of `soundness_from_start`, so
/// the theorem applies to a program with a load.
pub proof fn example_load_soundness_applies()
    ensures
        exists|trace: Seq<DState>|
            #![trigger is_trace(load_ok(), trace)]
            is_trace(load_ok(), trace) && trace.len() == 8 && forall|k: int|
                0 <= k < 7 ==> !#[trigger] ub(trace[k], load_ok()[k]),
{
    hide(step);
    hide(ub);
    hide(t4);
    hide(t5a);
    let p = load_ok();
    assert forall|j: int| 0 <= j < 5 implies #[trigger] p[j] == damage_bad()[j] by {}
    let t = lemma_prefix_run(p);
    lemma_load_steps();
    let trace = t.push(t5a()).push(t5a());
    assert(is_trace(p, trace)) by {
        assert forall|k: int| 0 <= k < trace.len() - 1 implies step(#[trigger] trace[k], p[k], trace[k + 1]) by {
            if k < 5 {
                assert(trace[k] == t[k] && trace[k + 1] == t[k + 1]);
            } else if k == 5 {
                assert(trace[5] == t4() && trace[6] == t5a());
            } else {
                assert(trace[6] == t5a() && trace[7] == t5a());
            }
        }
    }
    example_load_ok();
    lemma_st0_wf();
    assert(initial_sstate(trace[0]) == ss0()) by {
        assert(st0().locals.dom() =~= Set::empty().insert(D()));
    }
    soundness_from_start(p, trace);
}

} // verus!
