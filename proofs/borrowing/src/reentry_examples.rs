//! B1+ examples: the re-entry of a `multi` resume (track P, "locals that
//! differ at a join"). They guard the encoding of the glue against vacuity.
//!
//! A `multi` resume runs the code after a suspension point again, on a copy
//! of the frames of the continuation. The copied region ends the locals of
//! these frames (`Free`), and the re-entry edge goes back to the `Ret` node
//! of the suspension point, where the locals exist. The glue
//! (`weft_sema::factgen::embed::reentry_starts`) puts the start of each
//! copied local on the re-entry edge: an `Alloc`, then a call that changes
//! the new local through a new mutable reference (the copy gives it any
//! value). A reference whose places are all in the copied frames points
//! into the copy: the `Copy` node borrows it again.
//!
//! * `reentry_ok` (the encoding): the checker accepts it.
//! * `reentry_no_start` (the re-entry edge with no start): the locals of the
//!   two sides of the join at the `Ret` node differ, so no annotation makes
//!   the checker accept it. This is the reason the glue needs the start.
//! * `reentry_stale` (the start, but no new borrow of `rd`): the free of `d`
//!   at the end of the region kills `rd`, so no annotation makes the checker
//!   accept the read of `rd` after the re-entry.
//! * The rule is necessary: a run of `reentry_stale` reads the freed first
//!   allocation of `d`.
//! * The hypotheses of `cfg_soundness_from_start` are satisfiable: a run of
//!   `reentry_ok` that takes the re-entry edge meets all of them.

#![allow(non_snake_case)]

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::examples::{D, RD, ss0, g};
use crate::cfg::*;
use crate::cfg_examples::{cnode, sd, gd};
use crate::free_examples::{ss_rd_d, ss_none, o1, f0, f1, f2, f3, lemma_free_step};

verus! {

/// The new mutable reference of the start of a copied local.
pub open spec fn TV() -> Var { 5 }

/// `t = &d; change(t)`: the copy gives the new local `d` a value.
pub open spec fn fill_call() -> Instr {
    Instr::Call { args: seq![(TV(), true)], ret: None }
}

/// ```text
/// 0: rd = &d
/// 1: read rd            <- the `Ret` node of the suspension point
/// 2: d ends             <- the end of the copied region
/// 3: d starts           <- the re-entry edge: the copy of `d`
/// 4: t = &d
/// 5: change(t)
/// 6: rd = &d            <- the `Copy` node: `rd` points into the copy
///                          -> 1
/// ```
pub open spec fn reentry_ok() -> Cfg {
    seq![
        cnode(Instr::Borrow { dst: RD(), x: D() }, seq![1nat]),
        cnode(Instr::Read { src: RD(), field: 0 }, seq![2nat]),
        cnode(Instr::Free { x: D() }, seq![3nat]),
        cnode(Instr::Alloc { x: D() }, seq![4nat]),
        cnode(Instr::Borrow { dst: TV(), x: D() }, seq![5nat]),
        cnode(fill_call(), seq![6nat]),
        cnode(Instr::Borrow { dst: RD(), x: D() }, seq![1nat]),
    ]
}

/// The re-entry edge with no start of `d`: `0: rd = &d; 1: read rd; 2: d
/// ends -> 1`.
pub open spec fn reentry_no_start() -> Cfg {
    seq![
        cnode(Instr::Borrow { dst: RD(), x: D() }, seq![1nat]),
        cnode(Instr::Read { src: RD(), field: 0 }, seq![2nat]),
        cnode(Instr::Free { x: D() }, seq![1nat]),
    ]
}

/// `reentry_ok` with no new borrow at the `Copy` node (node 6 is a call
/// with no arguments): `rd` keeps its pointer into the first allocation.
pub open spec fn reentry_stale() -> Cfg {
    seq![
        cnode(Instr::Borrow { dst: RD(), x: D() }, seq![1nat]),
        cnode(Instr::Read { src: RD(), field: 0 }, seq![2nat]),
        cnode(Instr::Free { x: D() }, seq![3nat]),
        cnode(Instr::Alloc { x: D() }, seq![4nat]),
        cnode(Instr::Borrow { dst: TV(), x: D() }, seq![5nat]),
        cnode(fill_call(), seq![6nat]),
        cnode(Instr::Call { args: seq![], ret: None }, seq![1nat]),
    ]
}

/// The annotation of `reentry_ok`.
pub open spec fn ann_re() -> Seq<SState> {
    seq![
        sd(map![]),
        sd(map![RD() => gd()]),
        sd(map![RD() => gd()]),
        ss_none(),
        sd(map![]),
        sd(map![TV() => gd()]),
        sd(map![]),
    ]
}

/// The free of `d` kills `rd` and removes `d`.
proof fn lemma_post_free_rd_re()
    ensures
        post(ss_rd_d(), Instr::Free { x: D() }) == ss_none(),
{
    let ss2 = post(ss_rd_d(), Instr::Free { x: D() });
    assert(ss2.locals =~= Set::<Local>::empty());
    assert(ss2.vars =~= Map::<Var, Group>::empty());
    assert(ss2.clos =~= Map::<CVar, Seq<(Group, bool)>>::empty());
}

/// The call `change(t)` with `t` in group `d` keeps the locals.
proof fn lemma_fill_locals(ss: SState)
    requires
        ss.vars.contains_key(TV()),
    ensures
        post(ss, fill_call()).locals == ss.locals,
        instr_ok(ss, fill_call()),
{
    let args = seq![(TV(), true)];
    assert(args[0].0 == TV());
}

/// The checker accepts `reentry_ok`.
pub proof fn example_reentry_ok()
    ensures
        cfg_check(reentry_ok(), ss0(), ann_re()),
{
    let c = reentry_ok();
    let a = ann_re();
    assert(sd(map![]).vars =~= ss0().vars);
    assert(sd(map![]) == ss0());
    assert(sd(map![RD() => gd()]) == ss_rd_d());
    lemma_post_free_rd_re();
    let p0 = post(a[0], c[0].instr);
    assert(p0.vars =~= map![RD() => gd()]);
    let p3 = post(a[3], c[3].instr);
    assert(p3.locals =~= ss0().locals);
    assert(p3.vars =~= ss0().vars);
    assert(p3.clos =~= ss0().clos);
    let p4 = post(a[4], c[4].instr);
    assert(p4.vars =~= map![TV() => gd()]);
    let p5 = post(a[5], c[5].instr);
    lemma_fill_locals(a[5]);
    assert(a[6].vars.submap_of(p5.vars));
    assert(a[6].clos.submap_of(p5.clos));
    let p6 = post(a[6], c[6].instr);
    assert(p6.vars =~= map![RD() => gd()]);
    assert forall|n: int| 0 <= n < c.len() implies #[trigger] instr_ok(a[n], c[n].instr) by {
        if n == 1 {
            assert(a[1].vars.contains_key(RD()));
        } else if n == 5 {
            lemma_fill_locals(a[5]);
        }
    }
    assert forall|n: int, j: int| 0 <= n < c.len() && 0 <= j < c[n].succs.len() implies #[trigger] c[n].succs[j]
        < c.len() && sub_state(a[c[n].succs[j] as int], post(a[n], c[n].instr)) by {
        assert(j == 0);
        if n == 1 {
            assert(post(a[1], c[1].instr) == a[1]);
        }
    }
}

/// No annotation makes the checker accept `reentry_no_start`: the join at
/// node 1 gets `d` from node 0 and no `d` from the end of the region.
pub proof fn example_reentry_no_start_rejected()
    ensures
        forall|ann: Seq<SState>| !#[trigger] cfg_check(reentry_no_start(), ss0(), ann),
{
    assert forall|ann: Seq<SState>| !#[trigger] cfg_check(reentry_no_start(), ss0(), ann) by {
        if cfg_check(reentry_no_start(), ss0(), ann) {
            let c = reentry_no_start();
            assert(c[0].succs[0] == 1);
            assert(c[1].succs[0] == 2);
            assert(c[2].succs[0] == 1);
            assert(sub_state(ann[1], post(ann[0], c[0].instr)));
            assert(sub_state(ann[2], post(ann[1], c[1].instr)));
            assert(sub_state(ann[1], post(ann[2], c[2].instr)));
            assert(ann[0].locals == ss0().locals);
            assert(ann[1].locals.contains(D()));
            assert(ann[2].locals.contains(D()));
            assert(!post(ann[2], c[2].instr).locals.contains(D()));
        }
    }
}

/// The variable `rd` is not valid after a call with no arguments, if it was
/// not valid before.
proof fn lemma_nop_keeps_out(ss: SState)
    requires
        !ss.vars.contains_key(RD()),
    ensures
        !post(ss, Instr::Call { args: seq![], ret: None }).vars.contains_key(RD()),
{
}

/// No annotation makes the checker accept `reentry_stale`: the free of `d`
/// kills `rd`, and no node on the way back to node 1 binds it.
pub proof fn example_reentry_stale_rejected()
    ensures
        forall|ann: Seq<SState>| !#[trigger] cfg_check(reentry_stale(), ss0(), ann),
{
    assert forall|ann: Seq<SState>| !#[trigger] cfg_check(reentry_stale(), ss0(), ann) by {
        if cfg_check(reentry_stale(), ss0(), ann) {
            let c = reentry_stale();
            assert(c[1].succs[0] == 2 && c[2].succs[0] == 3 && c[3].succs[0] == 4);
            assert(c[4].succs[0] == 5 && c[5].succs[0] == 6 && c[6].succs[0] == 1);
            assert(c[0].succs[0] == 1);
            // node 2: the free removes each reference with root `d`
            let p2 = post(ann[2], c[2].instr);
            assert(sub_state(ann[3], p2));
            assert(!p2.vars.contains_key(RD())) by {
                if ann[2].vars.contains_key(RD()) {
                    assert(sub_state(ann[2], post(ann[1], c[1].instr)));
                    assert(post(ann[1], c[1].instr) == ann[1]);
                    assert(ann[1].vars.contains_key(RD()));
                    assert(ann[2].vars[RD()] == ann[1].vars[RD()]);
                    let p0 = post(ann[0], c[0].instr);
                    assert(sub_state(ann[1], p0));
                    assert(p0.vars.contains_key(RD()));
                    assert(ann[1].vars[RD()] == p0.vars[RD()]);
                    assert(p0.vars[RD()] == gd());
                    assert(ann[2].vars[RD()].root == D());
                }
            }
            assert(!ann[3].vars.contains_key(RD()));
            // node 3: the start of `d` binds no reference
            assert(sub_state(ann[4], post(ann[3], c[3].instr)));
            assert(!ann[4].vars.contains_key(RD()));
            // node 4: the borrow binds `t` only
            assert(sub_state(ann[5], post(ann[4], c[4].instr)));
            assert(!post(ann[4], c[4].instr).vars.contains_key(RD()));
            assert(!ann[5].vars.contains_key(RD()));
            // node 5: a call binds nothing
            assert(sub_state(ann[6], post(ann[5], c[5].instr)));
            assert(!post(ann[5], c[5].instr).vars.contains_key(RD()));
            assert(!ann[6].vars.contains_key(RD()));
            // node 6 goes back to node 1, which reads `rd`
            assert(sub_state(ann[1], post(ann[6], c[6].instr)));
            lemma_nop_keeps_out(ann[6]);
            assert(!ann[1].vars.contains_key(RD()));
            assert(instr_ok(ann[1], c[1].instr));
        }
    }
}

// ---------------------------------------------------------------------------
// Concrete runs
// ---------------------------------------------------------------------------

/// After `t = &d` on the new allocation of `d` at address 1.
pub open spec fn r4() -> DState {
    DState { vars: f3().vars.insert(TV(), ptr_to(f3().heap, 1)), ..f3() }
}

/// After the new `rd = &d` of the `Copy` node.
pub open spec fn r6() -> DState {
    DState { vars: r4().vars.insert(RD(), ptr_to(r4().heap, 1)), ..r4() }
}

/// The start state meets the invariant.
proof fn lemma_f0_inv_re()
    ensures
        inv(f0(), ss0()),
{
    let h = f0().heap;
    assert forall|b: Addr, i: int, c: Addr| !#[trigger] owns(h, b, i, c) by {}
    assert(ss0().locals =~= f0().locals.dom());
}

/// A call that changes nothing: its callee does nothing.
proof fn lemma_noop_call(s: DState, ps: Seq<(Ptr, bool)>)
    requires
        wf(s),
        forall|k: int| 0 <= k < ps.len() && #[trigger] ps[k].1 ==> s.heap.contains_key(ps[k].0.addr),
    ensures
        call_step(s, ps, None, s),
{
    assert(DState { heap: s.heap, next_stamp: s.next_stamp, ..s } == s);
    assert forall|m: Addr| is_mut_root(ps, m) && !below_mut(s.heap, ps, m) implies #[trigger] s.heap.contains_key(m)
        && s.heap[m].stamp == s.heap[m].stamp && s.heap[m].ty == s.heap[m].ty by {
        let k = choose|k: int| 0 <= k < ps.len() && ps[k].1 && #[trigger] ps[k].0.addr == m;
        assert(ps[k].1);
    }
    assert(callee_effect(s, ps, s.heap, s.next_stamp));
    assert(call_result(s, ps, None, s.heap, s.next_stamp, s));
}

/// The steps of the region, up to the start of the copy of `d`.
proof fn lemma_re_steps_a()
    ensures
        step(f0(), reentry_ok()[0].instr, f1()),
        step(f1(), reentry_ok()[1].instr, f1()),
        step(f1(), reentry_ok()[2].instr, f2()),
        step(f2(), reentry_ok()[3].instr, f3()),
{
    let c = reentry_ok();
    assert(f0().vars.insert(RD(), ptr_to(f0().heap, 0)) =~= f1().vars);
    assert(step(f0(), c[0].instr, f1()));
    assert(f1().heap[f1().vars[RD()].addr].data.len() == 1);
    assert(step(f1(), c[1].instr, f1()));
    lemma_free_step();
    assert(f2().heap =~= Map::<Addr, Obj>::empty());
    assert(fresh_obj(f2(), 1, o1()));
    assert(!f2().locals.contains_key(D()));
    assert(step(f2(), c[3].instr, f3()));
}

/// The state after `t = &d` is well formed.
proof fn lemma_r4_wf()
    ensures
        wf(r4()),
        r4().heap.contains_key(1),
        r4().vars[TV()].addr == 1,
        r4().vars[RD()].addr == 0,
        !r4().heap.contains_key(0),
{
    let r = r4();
    assert(f2().heap =~= Map::<Addr, Obj>::empty());
    assert(r.heap =~= map![1nat => o1()]);
    assert forall|b: Addr, i: int, c: Addr| !#[trigger] owns(r.heap, b, i, c) by {}
}

/// The steps of the re-entry, from the start of the copy of `d`.
proof fn lemma_re_steps_b()
    ensures
        step(f3(), reentry_ok()[4].instr, r4()),
        step(r4(), reentry_ok()[5].instr, r4()),
        step(r4(), reentry_ok()[6].instr, r6()),
        step(r4(), reentry_stale()[6].instr, r4()),
{
    let c = reentry_ok();
    assert(step(f3(), c[4].instr, r4()));
    lemma_r4_wf();
    let r = r4();
    let args = seq![(TV(), true)];
    assert(args[0].0 == TV());
    assert(!dangling(r, TV()));
    let ps5 = arg_ptrs(r, args);
    assert(ps5[0].0.addr == 1);
    lemma_noop_call(r, ps5);
    assert(step(r, c[5].instr, r));
    assert(step(r, c[6].instr, r6()));
    let ps6 = arg_ptrs(r, seq![]);
    lemma_noop_call(r, ps6);
    assert(step(r, reentry_stale()[6].instr, r));
}

/// The steps of the region and of the re-entry.
proof fn lemma_re_steps()
    ensures
        step(f0(), reentry_ok()[0].instr, f1()),
        step(f1(), reentry_ok()[1].instr, f1()),
        step(f1(), reentry_ok()[2].instr, f2()),
        step(f2(), reentry_ok()[3].instr, f3()),
        step(f3(), reentry_ok()[4].instr, r4()),
        step(r4(), reentry_ok()[5].instr, r4()),
        step(r4(), reentry_ok()[6].instr, r6()),
        step(r4(), reentry_stale()[6].instr, r4()),
{
    lemma_re_steps_a();
    lemma_re_steps_b();
}

/// The read of `rd` after the re-entry with no new borrow is UB.
proof fn lemma_stale_read_ub()
    ensures
        ub(r4(), Instr::Read { src: RD(), field: 0 }),
{
    lemma_r4_wf();
    assert(dangling(r4(), RD()));
}

/// The read of `rd` after the new borrow of the `Copy` node is a step.
proof fn lemma_ok_read_step()
    ensures
        step(r6(), Instr::Read { src: RD(), field: 0 }, r6()),
{
    lemma_r4_wf();
    assert(r6().heap[r6().vars[RD()].addr].data.len() == 1);
}

/// `reentry_stale` really has UB: after the re-entry, `rd` still points to
/// the first allocation of `d`, which the end of the region freed.
pub proof fn example_reentry_stale_is_ub() -> (r: (Seq<nat>, Seq<DState>))
    ensures
        is_cfg_trace(reentry_stale(), r.0, r.1),
        r.1[0] == f0(),
        wf(r.1[0]),
        r.1.len() == 8,
        r.0[7] == 1,
        ub(r.1[7], reentry_stale()[r.0[7] as int].instr),
{
    hide(step);
    hide(wf);
    hide(ub);
    lemma_re_steps();
    lemma_f0_inv_re();
    lemma_stale_read_ub();
    let c = reentry_stale();
    let o = reentry_ok();
    let path = seq![0nat, 1, 2, 3, 4, 5, 6, 1];
    let trace = seq![f0(), f1(), f1(), f2(), f3(), r4(), r4(), r4()];
    assert forall|k: int| 0 <= k < trace.len() - 1 implies step(#[trigger] trace[k], c[path[k] as int].instr, trace[k + 1])
        && c[path[k] as int].succs.contains(path[k + 1]) by {
        assert(c[path[k] as int].succs[0] == path[k + 1]);
        if k < 6 {
            assert(c[path[k] as int] == o[path[k] as int]);
        }
    }
    assert(c[1].instr == Instr::Read { src: RD(), field: 0 });
    (path, trace)
}

/// A run of `reentry_ok` that takes the re-entry edge meets every
/// hypothesis of `cfg_soundness_from_start`, so the theorem applies to it.
pub proof fn example_reentry_soundness_applies()
    ensures
        exists|path: Seq<nat>, trace: Seq<DState>|
            #![trigger is_cfg_trace(reentry_ok(), path, trace)]
            {
                &&& is_cfg_trace(reentry_ok(), path, trace)
                &&& wf(trace[0])
                &&& cfg_check(reentry_ok(), initial_sstate(trace[0]), ann_re())
                &&& trace.len() == 9
                &&& path[8] == 2
                &&& forall|k: int| 0 <= k < 9 ==> !#[trigger] ub(trace[k], reentry_ok()[path[k] as int].instr)
            },
{
    hide(step);
    hide(wf);
    hide(ub);
    lemma_re_steps();
    lemma_f0_inv_re();
    lemma_ok_read_step();
    example_reentry_ok();
    assert(initial_sstate(f0()) == ss0()) by {
        assert(f0().locals.dom() =~= Set::empty().insert(D()));
    }
    let c = reentry_ok();
    let path = seq![0nat, 1, 2, 3, 4, 5, 6, 1, 2];
    let trace = seq![f0(), f1(), f1(), f2(), f3(), r4(), r4(), r6(), r6()];
    assert(c[1].instr == Instr::Read { src: RD(), field: 0 });
    assert forall|k: int| 0 <= k < trace.len() - 1 implies step(#[trigger] trace[k], c[path[k] as int].instr, trace[k + 1])
        && c[path[k] as int].succs.contains(path[k + 1]) by {
        assert(c[path[k] as int].succs[0] == path[k + 1]);
    }
    assert(is_cfg_trace(c, path, trace));
    cfg_soundness_from_start(c, ann_re(), path, trace);
}

} // verus!
