//! Examples of the `in` form of a returned reference (ADR 0005; track P,
//! gap 2 of the link). They guard the generalized `ret_ok` against vacuity:
//!
//! * the checker accepts a call that changes `d` and returns a reference
//!   in `d.rings*` with the anchor `d` (`up` 1), although the call kills its
//!   argument `ring` (the `in` form: `pick(d: &Entity, r: &Ring in
//!   d.rings[]) -> &Ring in d.rings[] / mut(d)`);
//! * the checker rejects the same call with the anchor `ring` (`up` 0): the
//!   call kills the anchor;
//! * a run of the accepted program meets every hypothesis of `soundness`:
//!   the callee frees the ring of the argument and makes a new ring, and
//!   the result is the new ring. So the theorem applies to it.

#![allow(non_snake_case)]

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::examples::{D, RINGS, RD, RING, A, ss0, g, entity, ring, st0, lemma_st0_wf, t1, t2};

verus! {

/// `rd = &d; ring = &d.rings[i]; a = pick(rd, ring) / mut(d)` with the
/// result in the group of `ring`, found from the anchor `up` steps above
/// `ring`; then `a.hp`.
pub open spec fn pick_prog(up: nat) -> Seq<Instr> {
    seq![
        Instr::Borrow { dst: RD(), x: D() },
        Instr::Child { dst: RING(), src: RD(), label: RINGS() },
        Instr::Call {
            args: seq![(RD(), true), (RING(), false)],
            ret: Some(Ret { dst: A(), arg: 1, path: seq![], up }),
        },
        Instr::Read { src: A(), field: 0 },
    ]
}

/// The `in` form: the anchor is `d`.
pub open spec fn in_ok() -> Seq<Instr> {
    pick_prog(1)
}

/// The anchor is `ring`, and the call kills it.
pub open spec fn in_bad() -> Seq<Instr> {
    pick_prog(0)
}

/// The checker state with `rd` and `ring`.
pub open spec fn ss_rd_ring() -> SState {
    SState { vars: map![RD() => g(D(), seq![]), RING() => g(D(), seq![RINGS()])], ..ss0() }
}

/// The checker states of the first two instructions.
proof fn lemma_pick_states(up: nat)
    ensures
        ss_at(ss0(), pick_prog(up), 0) == ss0(),
        ss_at(ss0(), pick_prog(up), 2) == ss_rd_ring(),
{
    let p = pick_prog(up);
    let s1 = post(ss0(), p[0]);
    let s2 = post(s1, p[1]);
    assert(s2.vars =~= ss_rd_ring().vars);
    assert(ss_at(ss0(), p, 0) == ss0());
    assert(ss_at(ss0(), p, 1) == s1);
    assert(ss_at(ss0(), p, 2) == s2);
}

/// The groups of the arguments of the call.
proof fn lemma_pick_groups(up: nat)
    ensures
        arg_groups(ss_rd_ring(), pick_prog(up)[2]->Call_args) == seq![
            (g(D(), seq![]), true),
            (g(D(), seq![RINGS()]), false),
        ],
{
    let gs = arg_groups(ss_rd_ring(), pick_prog(up)[2]->Call_args);
    assert(gs =~= seq![(g(D(), seq![]), true), (g(D(), seq![RINGS()]), false)]);
}

/// The checker accepts `in_ok`: the call kills `ring`, and `a` is valid in
/// `d.rings*`.
pub proof fn example_in_ok()
    ensures
        check(ss0(), in_ok()),
{
    let p = in_ok();
    lemma_pick_states(1);
    lemma_pick_groups(1);
    let gs = seq![(g(D(), seq![]), true), (g(D(), seq![RINGS()]), false)];
    let an = anchor_group(gs[1].0, 1);
    assert(an.path =~= Seq::<Label>::empty());
    assert(!killed(gs, an));
    assert(strict_child(gs[1].0, gs[0].0)) by {
        assert(gs[1].0.path.subrange(0, 0) =~= gs[0].0.path);
    }
    let s2 = ss_rd_ring();
    let s3 = post(s2, p[2]);
    assert(s3.vars.contains_key(A()));
    assert(ss_at(ss0(), p, 3) == s3);
    assert forall|k: nat| k < p.len() implies #[trigger] instr_ok(ss_at(ss0(), p, k), p[k as int]) by {
        if k == 1 {
            assert(ss_at(ss0(), p, 1) == post(ss0(), p[0]));
        }
    }
}

/// The checker rejects `in_bad`: the call kills `ring`, which is the anchor
/// of the result.
pub proof fn example_in_rejected()
    ensures
        !check(ss0(), in_bad()),
{
    let p = in_bad();
    lemma_pick_states(0);
    lemma_pick_groups(0);
    let gs = seq![(g(D(), seq![]), true), (g(D(), seq![RINGS()]), false)];
    let an = anchor_group(gs[1].0, 0);
    assert(an.path =~= seq![RINGS()]);
    assert(strict_child(an, gs[0].0)) by {
        assert(an.path.subrange(0, 0) =~= gs[0].0.path);
    }
    assert(killed(gs, an));
    assert(!instr_ok(ss_at(ss0(), p, 2), p[2]));
}

// ---------------------------------------------------------------------------
// A concrete run of `in_ok`
// ---------------------------------------------------------------------------

/// The new ring that the callee makes, at address 2.
pub open spec fn ring2() -> Obj {
    Obj { stamp: 2, ty: 1, data: seq![9], kids: seq![] }
}

/// The entity after the call: its ring is the new ring.
pub open spec fn entity2() -> Obj {
    Obj { stamp: 0, ty: 0, data: seq![100], kids: seq![(RINGS(), 2nat)] }
}

/// The heap after the call: the old ring is gone.
pub open spec fn h_pick() -> Heap {
    map![0nat => entity2(), 2nat => ring2()]
}

/// The state after `a = pick(rd, ring)`: `a` points to the new ring, and
/// `ring` dangles.
pub open spec fn t3() -> DState {
    DState { heap: h_pick(), vars: t2().vars.insert(A(), ptr_to(h_pick(), 2)), next_stamp: 3, ..t2() }
}

/// The callee of the run is a valid callee: it frees the ring of the
/// argument and makes a new ring below `d`.
proof fn lemma_pick_effect(ps: Seq<(Ptr, bool)>)
    requires
        ps == seq![(ptr_to(st0().heap, 0), true), (ptr_to(st0().heap, 1), false)],
    ensures
        callee_effect(t2(), ps, h_pick(), 3),
{
    let s = t2();
    let h2 = h_pick();
    let s4 = DState { heap: h2, next_stamp: 3, ..s };
    assert(h2.dom() =~= set![0nat, 2nat]);
    assert forall|b: Addr, i: int, c: Addr| #[trigger] owns(h2, b, i, c) implies b == 0 && i == 0 && c == 2 by {}
    assert(wf(s4));
    assert(is_mut_root(ps, 0)) by {
        assert(ps[0].0.addr == 0 && ps[0].1);
    }
    let r1 = seq![(RINGS(), 0nat)];
    assert(r1.drop_last() =~= Seq::<Step>::empty());
    assert(resolve(s.heap, 0, Seq::<Step>::empty()) == Some(0nat));
    assert(kid_at(s.heap, 0, (RINGS(), 0nat)) == Some(1nat));
    assert(resolve(s.heap, 0, r1) == Some(1nat));
    assert(below(s.heap, 0, 1));
    assert(below_mut(s.heap, ps, 1));
    assert(s.heap.dom() =~= set![0nat, 1nat]);
    assert forall|a: Addr| #[trigger] s.heap.contains_key(a) implies footprint(s.heap, ps, a) by {
        if a == 1 {
            assert(below_mut(s.heap, ps, 1));
        }
    }
    assert forall|m: Addr| is_mut_root(ps, m) implies m == 0 by {
        let k = choose|k: int| 0 <= k < ps.len() && ps[k].1 && #[trigger] ps[k].0.addr == m;
        assert(k == 0);
    }
}

/// The steps of the run.
proof fn lemma_pick_steps()
    ensures
        step(st0(), in_ok()[0], t1()),
        step(t1(), in_ok()[1], t2()),
        step(t2(), in_ok()[2], t3()),
        step(t3(), in_ok()[3], t3()),
{
    let p = in_ok();
    assert(st0().vars.insert(RD(), ptr_to(st0().heap, 0)) =~= t1().vars);
    assert(kid_at(t1().heap, t1().vars[RD()].addr, (RINGS(), 0nat)) == Some(1nat));
    assert(t1().vars.insert(RING(), ptr_to(st0().heap, 1)) =~= t2().vars);
    assert(p[1] == Instr::Child { dst: RING(), src: RD(), label: RINGS() });
    // The call.
    let args = seq![(RD(), true), (RING(), false)];
    let ret = Some(Ret { dst: A(), arg: 1, path: seq![], up: 1 });
    assert(p[2] == Instr::Call { args, ret });
    let s = t2();
    let ps = arg_ptrs(s, args);
    assert(ps =~= seq![(ptr_to(st0().heap, 0), true), (ptr_to(st0().heap, 1), false)]);
    lemma_pick_effect(ps);
    let down = seq![(RINGS(), 0nat)];
    assert(down.drop_last() =~= Seq::<Step>::empty());
    assert(resolve(s.heap, 0, Seq::<Step>::empty()) == Some(0nat));
    assert(kid_at(s.heap, 0, (RINGS(), 0nat)) == Some(1nat));
    assert(resolve(s.heap, 0, down) == Some(1nat));
    assert(anchored(s.heap, 0, down, ps[1].0.addr, 1));
    let route = seq![(RINGS(), 0nat)];
    assert(route.drop_last() =~= Seq::<Step>::empty());
    assert(resolve(h_pick(), 0, Seq::<Step>::empty()) == Some(0nat));
    assert(kid_at(h_pick(), 0, (RINGS(), 0nat)) == Some(2nat));
    assert(resolve(h_pick(), 0, route) == Some(2nat));
    assert(labels(route) =~= labels(down) + Seq::<Label>::empty());
    let r = ret->0;
    assert(r.path =~= Seq::<Label>::empty());
    assert(labels(route) == labels(down) + r.path);
    assert(anchored(s.heap, 0, down, ps[r.arg as int].0.addr, r.up));
    assert(h_pick().contains_key(2nat));
    assert(t3() == DState { heap: h_pick(), vars: s.vars.insert(r.dst, ptr_to(h_pick(), resolve(h_pick(), 0, route)->0)), next_stamp: 3, ..s });
    assert(call_result(s, ps, ret, h_pick(), 3, t3()));
    assert(call_step(s, ps, ret, t3()));
    assert forall|k: int| 0 <= k < args.len() implies !#[trigger] dangling(s, args[k].0) by {
        if k == 1 {
            assert(s.vars[RING()] == ptr_to(st0().heap, 1));
        }
    }
    assert(step(s, p[2], t3()));
    // The read of `a`: the new ring.
    assert(t3().vars[A()] == ptr_to(h_pick(), 2));
    assert(p[3] == Instr::Read { src: A(), field: 0 });
}

/// A run of `in_ok` in which the callee frees the ring of its argument:
/// it meets every hypothesis of `soundness`, and the theorem certifies it
/// free of UB, the read of the result too.
pub proof fn example_in_soundness_applies() -> (trace: Seq<DState>)
    ensures
        is_trace(in_ok(), trace),
        trace.len() == 5,
        wf(trace[0]),
        check(initial_sstate(trace[0]), in_ok()),
        !trace[4].heap.contains_key(t2().vars[RING()].addr),
        forall|k: int| 0 <= k < trace.len() && k < in_ok().len() ==> !#[trigger] ub(trace[k], in_ok()[k]),
{
    hide(step);
    hide(st0);
    hide(t1);
    hide(t2);
    hide(t3);
    lemma_st0_wf();
    lemma_pick_steps();
    example_in_ok();
    let p = in_ok();
    let trace = seq![st0(), t1(), t2(), t3(), t3()];
    assert(trace[0] == st0() && trace[1] == t1() && trace[2] == t2() && trace[3] == t3() && trace[4] == t3());
    assert forall|k: int| 0 <= k < trace.len() - 1 implies step(#[trigger] trace[k], p[k], trace[k + 1]) by {
        if k == 0 {} else if k == 1 {} else if k == 2 {} else {}
    }
    assert(initial_sstate(trace[0]) == ss0()) by {
        reveal(st0);
        assert(st0().locals.dom() =~= Set::empty().insert(D()));
    }
    reveal(t2);
    reveal(t3);
    reveal(st0);
    assert(t2().vars[RING()].addr == 1);
    assert(!h_pick().contains_key(1nat));
    soundness_from_start(p, trace);
    trace
}

} // verus!
