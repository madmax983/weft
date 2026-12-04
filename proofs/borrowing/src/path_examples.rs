//! Examples for `BorrowPath` (a borrow of a place below a local through
//! child groups, such as `&d.rings[i]`). They guard the theorems against
//! vacuity:
//!
//! * the checker accepts `ring = &d.rings[i]; ring.hp; d.damage(10); d.hp`:
//!   the change of `d` kills `ring` only, and `ring` is not used after it;
//! * the checker rejects `ring = &d.rings[i]; d.damage(10); ring.hp`;
//! * a run of the accepted program meets every hypothesis of `soundness`,
//!   so the theorem applies to it.
//!
//! The base examples (`examples.rs`) have the run with UB of the same kill
//! through `Child`.

#![allow(non_snake_case)]

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::examples::{D, RD, RING, RINGS, ss0, g};

verus! {

/// `ring = &d.rings[i]; ring.hp; rd = &d; d.damage(10); rd.hp`.
pub open spec fn path_ok() -> Seq<Instr> {
    seq![
        Instr::BorrowPath { dst: RING(), x: D(), path: seq![RINGS()] },
        Instr::Read { src: RING(), field: 0 },
        Instr::Borrow { dst: RD(), x: D() },
        Instr::Call { args: seq![(RD(), true)], ret: None },
        Instr::Read { src: RD(), field: 0 },
    ]
}

/// `ring = &d.rings[i]; rd = &d; d.damage(10); ring.hp`.
pub open spec fn path_bad() -> Seq<Instr> {
    seq![
        Instr::BorrowPath { dst: RING(), x: D(), path: seq![RINGS()] },
        Instr::Borrow { dst: RD(), x: D() },
        Instr::Call { args: seq![(RD(), true)], ret: None },
        Instr::Read { src: RING(), field: 0 },
    ]
}

/// The checker state with `ring` in `d.rings*`.
pub open spec fn ss_ring() -> SState {
    SState { vars: map![RING() => g(D(), seq![RINGS()])], ..ss0() }
}

/// The checker state with `ring` and `rd`.
pub open spec fn ss_both() -> SState {
    SState { vars: map![RING() => g(D(), seq![RINGS()]), RD() => g(D(), seq![])], ..ss0() }
}

/// The checker state with `rd` only.
pub open spec fn ss_rd() -> SState {
    SState { vars: map![RD() => g(D(), seq![])], ..ss0() }
}

/// The change of `d` kills `ring` and keeps `rd`.
proof fn lemma_damage_kills_ring()
    ensures
        post(ss_both(), Instr::Call { args: seq![(RD(), true)], ret: None }) == ss_rd(),
{
    let ss = ss_both();
    let args = seq![(RD(), true)];
    let gs = arg_groups(ss, args);
    assert(gs[0] == (g(D(), seq![]), true));
    assert(seq![RINGS()].subrange(0, 0) =~= Seq::<Label>::empty());
    assert(strict_child(g(D(), seq![RINGS()]), g(D(), seq![])));
    assert(ss.vars[RING()] == g(D(), seq![RINGS()]));
    assert(strict_child(ss.vars[RING()], gs[0].0));
    assert(killed(gs, ss.vars[RING()]));
    if killed(gs, ss.vars[RD()]) {
        let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] strict_child(ss.vars[RD()], gs[k].0);
        assert(k == 0);
    }
    let p = post(ss, Instr::Call { args, ret: None });
    assert(p.vars =~= ss_rd().vars);
    assert(p.clos =~= ss_rd().clos);
}

/// The checker accepts `path_ok`.
pub proof fn example_path_ok()
    ensures
        check(ss0(), path_ok()),
{
    let p = path_ok();
    let s1 = post(ss0(), p[0]);
    assert(s1.vars =~= ss_ring().vars);
    assert(s1 == ss_ring());
    let s3 = post(s1, p[2]);
    assert(s3.vars =~= ss_both().vars);
    assert(s3 == ss_both());
    lemma_damage_kills_ring();
    assert forall|k: nat| k < p.len() implies #[trigger] instr_ok(ss_at(ss0(), p, k), p[k as int]) by {
        assert(ss_at(ss0(), p, 0) == ss0());
        assert(ss_at(ss0(), p, 1) == s1);
        assert(ss_at(ss0(), p, 2) == s1);
        assert(ss_at(ss0(), p, 3) == s3);
        assert(ss_at(ss0(), p, 4) == ss_rd());
        if k == 3 {
            let args = seq![(RD(), true)];
            assert forall|j: int| 0 <= j < args.len() implies ss_both().vars.contains_key(#[trigger] args[j].0) by {
                assert(j == 0);
            }
        }
    }
}

/// The checker rejects `path_bad`: the change of `d` kills `ring`.
pub proof fn example_path_rejected()
    ensures
        !check(ss0(), path_bad()),
{
    let p = path_bad();
    let s1 = post(ss0(), p[0]);
    assert(s1.vars =~= ss_ring().vars);
    assert(s1 == ss_ring());
    let s2 = post(s1, p[1]);
    assert(s2.vars =~= ss_both().vars);
    assert(s2 == ss_both());
    lemma_damage_kills_ring();
    assert(ss_at(ss0(), p, 0) == ss0());
    assert(ss_at(ss0(), p, 1) == s1);
    assert(ss_at(ss0(), p, 2) == s2);
    assert(ss_at(ss0(), p, 3) == ss_rd());
    assert(!instr_ok(ss_at(ss0(), p, 3), p[3]));
}

// ---------------------------------------------------------------------------
// A concrete run
// ---------------------------------------------------------------------------

/// `d` at address 0, with one ring at address 1.
pub open spec fn p0() -> DState {
    DState {
        heap: map![
            0nat => Obj { stamp: 0, ty: 0, data: seq![7], kids: seq![(RINGS(), 1nat)] },
            1nat => Obj { stamp: 1, ty: 1, data: seq![3], kids: seq![] }
        ],
        locals: map![D() => 0nat],
        vars: Map::empty(),
        clos: Map::empty(),
        next_stamp: 2,
    }
}

/// After `ring = &d.rings[0]`.
pub open spec fn p1() -> DState {
    DState { vars: map![RING() => ptr_to(p0().heap, 1)], ..p0() }
}

/// After `rd = &d`.
pub open spec fn p2() -> DState {
    DState { vars: map![RING() => ptr_to(p0().heap, 1), RD() => ptr_to(p0().heap, 0)], ..p0() }
}

/// The run: `d.damage` does nothing.
pub open spec fn path_trace() -> Seq<DState> {
    seq![p0(), p1(), p1(), p2(), p2(), p2()]
}

proof fn lemma_p0_wf()
    ensures
        wf(p0()),
        wf(p2()),
{
    let h = p0().heap;
    assert forall|b: Addr, i: int, c: Addr| #[trigger] owns(h, b, i, c) implies b == 0 && i == 0 && c == 1 by {}
    assert(p2().heap == h);
}

/// The run follows the steps of `path_ok`.
proof fn lemma_path_trace()
    ensures
        is_trace(path_ok(), path_trace()),
{
    let p = path_ok();
    let t = path_trace();
    lemma_p0_wf();
    // `ring = &d.rings[0]`: the route `[(rings, 0)]`.
    let r: Route = seq![(RINGS(), 0nat)];
    assert(r.drop_last() =~= Seq::<Step>::empty());
    assert(resolve(p0().heap, 0, r.drop_last()) == Some(0nat));
    assert(r.last() == (RINGS(), 0nat));
    assert(kid_at(p0().heap, 0, (RINGS(), 0nat)) == Some(1nat));
    assert(resolve(p0().heap, 0, r) == Some(1nat));
    assert(labels(r) =~= seq![RINGS()]);
    assert(p0().vars.insert(RING(), ptr_to(p0().heap, 1)) =~= p1().vars);
    assert(step(p0(), p[0], p1()));
    assert(step(p1(), p[1], p1()));
    assert(p1().vars.insert(RD(), ptr_to(p1().heap, 0)) =~= p2().vars);
    assert(step(p1(), p[2], p2()));
    // `d.damage(10)`: a callee that changes nothing.
    let s = p2();
    let args = seq![(RD(), true)];
    let ps = arg_ptrs(s, args);
    assert(ps[0] == (ptr_to(s.heap, 0), true));
    assert(!dangling(s, args[0].0));
    assert forall|m: Addr| is_mut_root(ps, m) && !below_mut(s.heap, ps, m) implies #[trigger] s.heap.contains_key(m)
        && s.heap[m].stamp == s.heap[m].stamp && s.heap[m].ty == s.heap[m].ty by {
        let k = choose|k: int| 0 <= k < ps.len() && ps[k].1 && #[trigger] ps[k].0.addr == m;
        assert(k == 0);
    }
    assert(DState { heap: s.heap, next_stamp: s.next_stamp, ..s } == s);
    assert(callee_effect(s, ps, s.heap, s.next_stamp));
    assert(call_result(s, ps, None, s.heap, s.next_stamp, s));
    assert(step(p2(), p[3], p2()));
    assert(step(p2(), p[4], p2()));
    assert forall|k: int| 0 <= k < t.len() - 1 implies step(#[trigger] t[k], p[k], t[k + 1]) by {
        if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {} else {}
    }
}

/// The run of `path_ok` meets each hypothesis of `soundness`: the theorem
/// applies, and no step of the run has UB.
pub proof fn example_path_ok_sound()
    ensures
        forall|k: int| 0 <= k < 5 ==> !#[trigger] ub(path_trace()[k], path_ok()[k]),
{
    lemma_p0_wf();
    assert(ss0().locals =~= p0().locals.dom());
    assert(inv(p0(), ss0()));
    example_path_ok();
    lemma_path_trace();
    soundness(ss0(), path_ok(), path_trace());
}

} // verus!
