//! B1+ examples: `Alloc` and `Free` (track P stage P5). They guard the
//! theorems against vacuity:
//!
//! * the checker accepts a program that frees a local after the last use of
//!   a reference into it, and borrows the local again after a new `Alloc`;
//! * the checker rejects a read through a reference after a free of its local;
//! * the rejected program really has UB: a run where the read hits a freed
//!   allocation;
//! * a run of the accepted program meets every hypothesis of `soundness`, so
//!   the theorem applies to it.

#![allow(non_snake_case)]

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::examples::{D, RD, ss0, g};

verus! {

/// `rd = &d; d ends; rd.hp`: a use after free.
pub open spec fn free_bad() -> Seq<Instr> {
    seq![
        Instr::Borrow { dst: RD(), x: D() },
        Instr::Free { x: D() },
        Instr::Read { src: RD(), field: 0 },
    ]
}

/// `rd = &d; rd.hp; d ends; d starts again; rd = &d; rd.hp`.
pub open spec fn free_ok() -> Seq<Instr> {
    seq![
        Instr::Borrow { dst: RD(), x: D() },
        Instr::Read { src: RD(), field: 0 },
        Instr::Free { x: D() },
        Instr::Alloc { x: D() },
        Instr::Borrow { dst: RD(), x: D() },
        Instr::Read { src: RD(), field: 0 },
    ]
}

/// The checker state with `rd` in group `d`.
pub open spec fn ss_rd_d() -> SState {
    SState { vars: map![RD() => g(D(), seq![])], ..ss0() }
}

/// The checker state with no locals and no references.
pub open spec fn ss_none() -> SState {
    SState { locals: Set::empty(), vars: Map::empty(), clos: Map::empty() }
}

/// The free of `d` kills `rd` and removes `d`.
proof fn lemma_post_free_rd()
    ensures
        post(ss_rd_d(), Instr::Free { x: D() }) == ss_none(),
{
    let ss2 = post(ss_rd_d(), Instr::Free { x: D() });
    assert(ss2.locals =~= Set::<Local>::empty());
    assert(ss2.vars =~= Map::<Var, Group>::empty());
    assert(ss2.clos =~= Map::<CVar, Seq<(Group, bool)>>::empty());
}

/// The checker accepts `free_ok`.
pub proof fn example_free_ok()
    ensures
        check(ss0(), free_ok()),
{
    let p = free_ok();
    let s1 = post(ss0(), p[0]);
    assert(s1.vars =~= ss_rd_d().vars);
    assert(s1 == ss_rd_d());
    let s2 = post(s1, p[1]);
    lemma_post_free_rd();
    let s3 = post(s2, p[2]);
    assert(s3 == ss_none());
    let s4 = post(s3, p[3]);
    assert(s4.locals =~= ss0().locals);
    assert(s4 == ss0());
    let s5 = post(s4, p[4]);
    assert forall|k: nat| k < p.len() implies #[trigger] instr_ok(ss_at(ss0(), p, k), p[k as int]) by {
        assert(ss_at(ss0(), p, 0) == ss0());
        assert(ss_at(ss0(), p, 1) == s1);
        assert(ss_at(ss0(), p, 2) == s2);
        assert(ss_at(ss0(), p, 3) == s3);
        assert(ss_at(ss0(), p, 4) == s4);
        assert(ss_at(ss0(), p, 5) == s5);
        assert(s5.vars.contains_key(RD()));
    }
}

/// The checker rejects `free_bad`: the free of `d` kills `rd`.
pub proof fn example_free_rejected()
    ensures
        !check(ss0(), free_bad()),
{
    let p = free_bad();
    let s1 = post(ss0(), p[0]);
    assert(s1.vars =~= ss_rd_d().vars);
    assert(s1 == ss_rd_d());
    lemma_post_free_rd();
    assert(ss_at(ss0(), p, 0) == ss0());
    assert(ss_at(ss0(), p, 1) == s1);
    assert(ss_at(ss0(), p, 2) == ss_none());
    assert(!instr_ok(ss_at(ss0(), p, 2), p[2]));
}

// ---------------------------------------------------------------------------
// Concrete runs
// ---------------------------------------------------------------------------

/// The allocation of `d` at address 0.
pub open spec fn o0() -> Obj {
    Obj { stamp: 0, ty: 0, data: seq![7], kids: seq![] }
}

/// The new allocation of `d` at address 1.
pub open spec fn o1() -> Obj {
    Obj { stamp: 1, ty: 0, data: seq![3], kids: seq![] }
}

/// The start: `d` at address 0.
pub open spec fn f0() -> DState {
    DState { heap: map![0nat => o0()], locals: map![D() => 0nat], vars: Map::empty(), clos: Map::empty(), next_stamp: 1 }
}

/// After `rd = &d`.
pub open spec fn f1() -> DState {
    DState { vars: map![RD() => ptr_to(f0().heap, 0)], ..f0() }
}

/// After the free of `d`.
pub open spec fn f2() -> DState {
    drop_local(f1(), D())
}

/// After the new `Alloc` of `d` at address 1.
pub open spec fn f3() -> DState {
    DState { heap: f2().heap.insert(1, o1()), locals: f2().locals.insert(D(), 1), next_stamp: 2, ..f2() }
}

/// After `rd = &d` again.
pub open spec fn f4() -> DState {
    DState { vars: f3().vars.insert(RD(), ptr_to(f3().heap, 1)), ..f3() }
}

/// The start state is well formed and meets the invariant.
proof fn lemma_f0_inv()
    ensures
        inv(f0(), ss0()),
{
    let h = f0().heap;
    assert forall|b: Addr, i: int, c: Addr| !#[trigger] owns(h, b, i, c) by {}
    assert(ss0().locals =~= f0().locals.dom());
}

/// The free of `d` in the run: a callee that does nothing, then the root goes away.
pub proof fn lemma_free_step()
    ensures
        step(f1(), Instr::Free { x: D() }, f2()),
{
    let s = f1();
    let ps = free_ptrs(s, D());
    assert forall|b: Addr, i: int, c: Addr| !#[trigger] owns(s.heap, b, i, c) by {}
    assert(wf(s));
    assert(DState { heap: s.heap, next_stamp: s.next_stamp, ..s } == s);
    assert(ps[0].0.addr == 0);
    assert forall|m: Addr| is_mut_root(ps, m) && !below_mut(s.heap, ps, m) implies #[trigger] s.heap.contains_key(m)
        && s.heap[m].stamp == s.heap[m].stamp && s.heap[m].ty == s.heap[m].ty by {
        assert(m == 0);
    }
    assert(callee_effect(s, ps, s.heap, s.next_stamp));
    assert(call_result(s, ps, None, s.heap, s.next_stamp, s));
    assert(call_step(s, ps, None, s));
}

/// `free_bad` really has UB: after the free, `rd` points to a freed allocation.
pub proof fn example_free_bad_has_ub()
    ensures
        step(f0(), free_bad()[0], f1()),
        step(f1(), free_bad()[1], f2()),
        ub(f2(), free_bad()[2]),
{
    assert(f0().vars.insert(RD(), ptr_to(f0().heap, 0)) =~= f1().vars);
    lemma_free_step();
    assert(!f2().heap.contains_key(0));
    assert(dangling(f2(), RD()));
}

/// A run of `free_ok` from `f0`.
pub open spec fn ok_trace() -> Seq<DState> {
    seq![f0(), f1(), f1(), f2(), f3(), f4(), f4()]
}

/// The run follows the steps of `free_ok`.
proof fn lemma_ok_trace()
    ensures
        is_trace(free_ok(), ok_trace()),
{
    let p = free_ok();
    let t = ok_trace();
    assert(f0().vars.insert(RD(), ptr_to(f0().heap, 0)) =~= f1().vars);
    assert(step(f0(), p[0], f1()));
    assert(step(f1(), p[1], f1()));
    lemma_free_step();
    assert(step(f1(), p[2], f2()));
    assert(f2().heap =~= Map::<Addr, Obj>::empty());
    assert(fresh_obj(f2(), 1, o1()));
    assert(!f2().locals.contains_key(D()));
    assert(step(f2(), p[3], f3()));
    assert(step(f3(), p[4], f4()));
    assert(f4().heap[f4().vars[RD()].addr].data.len() == 1);
    assert(step(f4(), p[5], f4()));
    assert forall|k: int| 0 <= k < t.len() - 1 implies step(#[trigger] t[k], p[k], t[k + 1]) by {
        if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {} else if k == 4 {} else {}
    }
}

/// The run of `free_ok` meets each hypothesis of `soundness`: the theorem
/// applies, and no step of the run has UB.
pub proof fn example_free_ok_sound()
    ensures
        forall|k: int| 0 <= k < 6 ==> !#[trigger] ub(ok_trace()[k], free_ok()[k]),
{
    lemma_f0_inv();
    example_free_ok();
    lemma_ok_trace();
    soundness(ss0(), free_ok(), ok_trace());
}

} // verus!
