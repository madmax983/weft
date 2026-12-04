//! # B2+. Closure values as call arguments: sanity checks
//!
//! B2 lets a program make a closure value and invoke it. B2+ (track P stage
//! P8) also lets a program copy a closure value (`CopyClo`) and give it to
//! a call as an argument (`CallClo`). The callee can invoke the closure
//! value, so the call passes the captured pointers too, with their modes.
//! The checker uses the captured groups of each closure argument as
//! arguments of the call (`hcall_groups`).
//!
//! The theorems (`soundness`, `cfg_soundness`, `progress`, `task_soundness`)
//! cover the two instructions. This file has the vacuity guards: an accepted
//! program, a rejected program, a run of the rejected program with UB, and
//! a run of the accepted program that meets each hypothesis of
//! `soundness_from_start`.

#![allow(non_snake_case)]

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::examples::*;
use crate::closures::*;

verus! {

/// The closure variable of the copy.
pub open spec fn G() -> CVar { 3 }

/// ```text
/// 0: rd = &d
/// 1: ring = &d.rings[i]
/// 2: h = closure capturing (rd, mut)     // h changes d
/// 3: g = copy h                          // a copy of the closure value
/// 4: apply(g)                            // apply can invoke g: kills d.rings*
/// ```
pub open spec fn hcall_prefix() -> Seq<Instr> {
    seq![
        Instr::Borrow { dst: RD(), x: D() },
        Instr::Child { dst: RING(), src: RD(), label: RINGS() },
        Instr::MkClosure { clo: H(), caps: seq![(RD(), true)] },
        Instr::CopyClo { cdst: G(), csrc: H() },
        Instr::CallClo { args: seq![], clos: seq![G()], ret: None },
    ]
}

/// After the call, `d` and the closure values are still valid.
pub open spec fn hcall_ok() -> Seq<Instr> {
    hcall_prefix().push(Instr::Read { src: RD(), field: 0 })
}

/// After the call, `ring` is used: rejected.
pub open spec fn hcall_bad() -> Seq<Instr> {
    hcall_prefix().push(Instr::Read { src: RING(), field: 0 })
}

proof fn lemma_cat_one<A>(m: Map<CVar, Seq<A>>, c: CVar)
    ensures
        cat_clos(m, seq![c]) == m[c],
{
    assert(seq![c].drop_last() =~= Seq::<CVar>::empty());
    assert(cat_clos(m, Seq::<CVar>::empty()) == Seq::<A>::empty());
    assert(Seq::<A>::empty() + m[c] =~= m[c]);
}

proof fn lemma_hcall_states() -> (sts: Seq<SState>)
    ensures
        sts.len() == 6,
        forall|k: nat| k < 6 ==> #[trigger] ss_at(ss0(), hcall_bad(), k) == sts[k as int],
        sts[2].vars == map![RD() => gd(), RING() => gr()],
        sts[4].clos == map![H() => seq![(gd(), true)], G() => seq![(gd(), true)]],
        sts[5].vars == map![RD() => gd()],
        sts[5].clos == sts[4].clos,
{
    let p = hcall_bad();
    let s0 = ss0();
    let s1 = post(s0, p[0]);
    let s2 = post(s1, p[1]);
    let s3 = post(s2, p[2]);
    let s4 = post(s3, p[3]);
    let s5 = post(s4, p[4]);
    lemma_groups();
    assert(s1.vars =~= map![RD() => gd()]);
    assert(seq![].push(RINGS()) =~= seq![RINGS()]);
    assert(s2.vars =~= map![RD() => gd(), RING() => gr()]);
    let caps = p[2]->MkClosure_caps;
    assert(arg_groups(s2, caps) =~= seq![(gd(), true)]);
    assert(s3.clos =~= map![H() => seq![(gd(), true)]]);
    assert(s4.clos =~= map![H() => seq![(gd(), true)], G() => seq![(gd(), true)]]);
    assert(s4.vars == s2.vars);
    lemma_cat_one(s4.clos, G());
    let gs = hcall_groups(s4, p[4]->CallClo_args, p[4]->CallClo_clos);
    assert(arg_groups(s4, p[4]->CallClo_args) =~= Seq::<(Group, bool)>::empty());
    assert(gs =~= seq![(gd(), true)]);
    assert(killed(gs, gr())) by {
        assert(strict_child(gr(), gs[0].0));
    }
    assert(!killed(gs, gd()));
    assert(s5.vars =~= map![RD() => gd()]);
    assert(!caps_killed(gs, s4.clos[H()]));
    assert(!caps_killed(gs, s4.clos[G()]));
    assert(s5.clos =~= s4.clos);
    let sts = seq![s0, s1, s2, s3, s4, s5];
    assert forall|k: nat| k < 6 implies #[trigger] ss_at(s0, p, k) == sts[k as int] by {
        assert(ss_at(s0, p, 0) == s0);
        assert(ss_at(s0, p, 1) == s1);
        assert(ss_at(s0, p, 2) == s2);
        assert(ss_at(s0, p, 3) == s3);
        assert(ss_at(s0, p, 4) == s4);
        assert(ss_at(s0, p, 5) == s5);
    }
    sts
}

/// The checker accepts `hcall_ok`.
pub proof fn example_hcall_ok()
    ensures
        check(ss0(), hcall_ok()),
{
    let sts = lemma_hcall_states();
    let p = hcall_ok();
    assert forall|k: nat| k < p.len() implies #[trigger] instr_ok(ss_at(ss0(), p, k), p[k as int]) by {
        lemma_ss_at_prefix(ss0(), hcall_prefix(), p, k);
        lemma_ss_at_prefix(ss0(), hcall_prefix(), hcall_bad(), k);
        if k < 5 {
            assert(ss_at(ss0(), p, k) == sts[k as int]);
        } else {
            lemma_ss_at_prefix(ss0(), hcall_prefix(), p, 5);
            lemma_ss_at_prefix(ss0(), hcall_prefix(), hcall_bad(), 5);
            assert(ss_at(ss0(), p, 5) == sts[5]);
        }
        if k == 2 {
            let caps = p[2]->MkClosure_caps;
            assert(sts[2].vars.contains_key(caps[0].0));
        }
        if k == 4 {
            let cs = p[4]->CallClo_clos;
            assert(sts[4].clos.contains_key(cs[0]));
        }
    }
}

/// The checker rejects `hcall_bad`: the call with the closure argument
/// kills `ring`.
pub proof fn example_hcall_rejected()
    ensures
        !check(ss0(), hcall_bad()),
{
    let sts = lemma_hcall_states();
    assert(ss_at(ss0(), hcall_bad(), 5) == sts[5]);
    assert(!instr_ok(ss_at(ss0(), hcall_bad(), 5), hcall_bad()[5]));
}

/// The state after `g = copy h`.
pub open spec fn t3g() -> DState {
    DState { clos: map![H() => seq![(ptr_d(), true)], G() => seq![(ptr_d(), true)]], ..t2() }
}

/// The state after `apply(g)`: the callee invoked `g`, and `g` freed the ring.
pub open spec fn t4g() -> DState {
    DState { heap: h_damaged(), ..t3g() }
}

proof fn lemma_hcall_steps()
    ensures
        step(t2(), hcall_bad()[2], t2h()),
        step(t2h(), hcall_bad()[3], t3g()),
        step(t3g(), hcall_bad()[4], t4g()),
        step(t4g(), hcall_ok()[5], t4g()),
        ub(t4g(), hcall_bad()[5]),
{
    let p = hcall_bad();
    let caps = p[2]->MkClosure_caps;
    assert(t2().vars.contains_key(caps[0].0));
    assert(arg_ptrs(t2(), caps) =~= seq![(ptr_d(), true)]);
    assert(t2().clos.insert(H(), arg_ptrs(t2(), caps)) =~= t2h().clos);
    assert(step(t2(), p[2], t2h()));
    assert(t2h().clos.insert(G(), t2h().clos[H()]) =~= t3g().clos);
    assert(step(t2h(), p[3], t3g()));
    let s = t3g();
    let cs = p[4]->CallClo_clos;
    lemma_cat_one(s.clos, G());
    let ps = hcall_ptrs(s, p[4]->CallClo_args, cs);
    assert(arg_ptrs(s, p[4]->CallClo_args) =~= Seq::<(Ptr, bool)>::empty());
    assert(ps =~= seq![(ptr_d(), true)]);
    lemma_free_ring_effect(s, ps);
    assert(call_result(s, ps, None, h_damaged(), 2, t4g()));
    assert(call_step(s, ps, None, t4g()));
    assert(clos_live(s, cs)) by {
        assert(cs[0] == G());
        assert(caps_live(s, G())) by {
            assert(s.clos[G()][0].0 == ptr_d());
        }
    }
    assert(step(t3g(), p[4], t4g()));
    assert(!t4g().heap.contains_key(1nat));
}

/// A concrete run of `hcall_bad`: the callee invokes the copy of the
/// closure value, the closure frees the ring, and the read of `ring` is a
/// use after free. So a call with a closure argument must kill `ring`.
pub proof fn example_hcall_bad_is_ub() -> (trace: Seq<DState>)
    ensures
        is_trace(hcall_bad(), trace),
        trace == seq![st0(), t1(), t2(), t2h(), t3g(), t4g()],
        trace[0] == st0(),
        wf(trace[0]),
        trace.len() == 6,
        ub(trace[5], hcall_bad()[5]),
{
    hide(step);
    hide(wf);
    hide(ub);
    hide(st0);
    hide(t1);
    hide(t2);
    hide(t2h);
    hide(t3g);
    hide(t4g);
    lemma_st0_wf();
    lemma_damage_steps_0_2();
    lemma_hcall_steps();
    let p = hcall_bad();
    assert(p[0] == damage_bad()[0] && p[1] == damage_bad()[1]);
    let trace = seq![st0(), t1(), t2(), t2h(), t3g(), t4g()];
    assert forall|k: int| 0 <= k < trace.len() - 1 implies step(#[trigger] trace[k], p[k], trace[k + 1]) by {
        if k == 0 {} else if k == 1 {} else if k == 2 {} else if k == 3 {} else {}
    }
    trace
}

/// A run of `hcall_ok` meets every hypothesis of `soundness_from_start`, so
/// the theorem applies to a program that copies a closure value and gives
/// it to a call.
pub proof fn example_hcall_soundness_applies()
    ensures
        exists|trace: Seq<DState>|
            #![trigger is_trace(hcall_ok(), trace)]
            is_trace(hcall_ok(), trace) && trace.len() == 7 && forall|k: int|
                0 <= k < 6 ==> !#[trigger] ub(trace[k], hcall_ok()[k]),
{
    hide(step);
    let t = example_hcall_bad_is_ub();
    lemma_hcall_steps();
    let p = hcall_ok();
    let trace = t.push(t4g());
    assert forall|j: int| 0 <= j < 5 implies #[trigger] p[j] == hcall_bad()[j] by {}
    assert(is_trace(p, trace)) by {
        assert forall|k: int| 0 <= k < trace.len() - 1 implies step(#[trigger] trace[k], p[k], trace[k + 1]) by {
            if k < 5 {
                assert(trace[k] == t[k] && trace[k + 1] == t[k + 1]);
                assert(step(t[k], hcall_bad()[k], t[k + 1]));
            } else {
                assert(trace[5] == t4g() && trace[6] == t4g());
            }
        }
    }
    example_hcall_ok();
    lemma_st0_wf();
    assert(initial_sstate(trace[0]) == ss0()) by {
        assert(st0().locals.dom() =~= Set::empty().insert(D()));
    }
    soundness_from_start(p, trace);
}

} // verus!
