//! B4+ sanity checks.
//!
//! * Accepted: task 0 runs `power_up(mut ring)` (it writes `d.rings*`), task 1
//!   writes `armor.hp` (it writes `d.armor*`). `separated_acc` holds in the two
//!   directions, and an interleaving meets each hypothesis of
//!   `task_soundness` (`example_acc_applies`).
//! * More permissive than B4: if task 1 also holds `rd` (group `d`) and does
//!   not use it, the held-groups rule of B4 rejects the pair, but
//!   `separated_acc` accepts it (`example_held_rejects_acc_accepts`).
//! * Rejected: task 0 runs `d.damage(10)` (it writes `d`), task 1 reads `ring`
//!   (it accesses `d.rings*`). `separated_acc` is false. In a concrete
//!   interleaving the write of task 0 races with the read of task 1, and the
//!   read is then UB (`example_acc_rejected`).
//! * Spawn and join: a parent spawns the `power_up` task, writes `armor.hp`
//!   while the task runs, and reads `armor.hp` at the join. The hypotheses of
//!   `task_soundness_spawn` hold, and a run with the four steps meets them
//!   (`example_spawn_applies`). If the parent instead runs `d.damage(10)`
//!   while the task runs, `w0405` is false (`example_spawn_rejected`).

#![allow(non_snake_case)]

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;
use crate::examples::*;
use crate::progress::*;
use crate::tasks::*;
use crate::tasks_examples::*;
use crate::tasks_cfg::*;

verus! {

/// A CFG with one node and no successor.
pub open spec fn one(i: Instr) -> Cfg {
    seq![Node { instr: i, succs: seq![] }]
}

/// The state `{ring: d.rings*}`.
pub open spec fn s_ring() -> SState {
    sv(map![RING() => gr()])
}

/// The state `{arm: d.armor*}`.
pub open spec fn s_arm() -> SState {
    sv(map![ARM() => ga()])
}

/// The state `{rd: d, arm: d.armor*}`.
pub open spec fn s_rd_arm() -> SState {
    sv(map![RD() => gd(), ARM() => ga()])
}

/// The state `{rd: d}`.
pub open spec fn s_rd() -> SState {
    sv(map![RD() => gd()])
}

/// The groups of a call with one mutable argument `v`.
proof fn lemma_call1(ss: SState, v: Var, gv: Group, g: Group)
    requires
        ss.vars.contains_key(v),
        ss.vars[v] == gv,
    ensures
        mut_group(ss, Instr::Call { args: seq![(v, true)], ret: None }, g) ==> g == gv,
        acc_group(ss, Instr::Call { args: seq![(v, true)], ret: None }, g) ==> g == gv,
        mut_group(ss, Instr::Call { args: seq![(v, true)], ret: None }, gv),
        acc_group(ss, Instr::Call { args: seq![(v, true)], ret: None }, gv),
{
    let args = seq![(v, true)];
    let i = Instr::Call { args, ret: None };
    assert(eff_groups(ss, i) == arg_groups(ss, args));
    assert(arg_groups(ss, args)[0] == (gv, true));
    if mut_group(ss, i, g) {
        let k = choose|k: int| 0 <= k < eff_groups(ss, i).len() && eff_groups(ss, i)[k].1 && #[trigger] eff_groups(ss, i)[k].0 == g;
        assert(k == 0);
    }
    if acc_group(ss, i, g) {
        let k = choose|k: int| 0 <= k < args.len() && g == #[trigger] arg_groups(ss, args)[k].0;
        assert(k == 0);
    }
}

/// The groups of a write through `v`.
proof fn lemma_write1(ss: SState, v: Var, gv: Group, g: Group, f: nat, x: int)
    requires
        ss.vars.contains_key(v),
        ss.vars[v] == gv,
    ensures
        mut_group(ss, Instr::Write { src: v, field: f, val: x }, g) ==> g == gv,
        acc_group(ss, Instr::Write { src: v, field: f, val: x }, g) ==> g == gv,
        mut_group(ss, Instr::Write { src: v, field: f, val: x }, gv),
{
    let i = Instr::Write { src: v, field: f, val: x };
    assert(eff_groups(ss, i) =~= seq![(gv, true)]);
    assert(eff_groups(ss, i)[0].1 && eff_groups(ss, i)[0].0 == gv);
    if mut_group(ss, i, g) {
        let k = choose|k: int| 0 <= k < eff_groups(ss, i).len() && eff_groups(ss, i)[k].1 && #[trigger] eff_groups(ss, i)[k].0 == g;
        assert(k == 0);
    }
}

/// The groups of a read through `v`.
proof fn lemma_read1(ss: SState, v: Var, gv: Group, g: Group, f: nat)
    requires
        ss.vars.contains_key(v),
        ss.vars[v] == gv,
    ensures
        !mut_group(ss, Instr::Read { src: v, field: f }, g),
        acc_group(ss, Instr::Read { src: v, field: f }, g) ==> g == gv,
        acc_group(ss, Instr::Read { src: v, field: f }, gv),
{
    let i = Instr::Read { src: v, field: f };
    assert(eff_groups(ss, i).len() == 0);
}

/// A one-node CFG with an accepted instruction passes `cfg_check`.
proof fn lemma_one_check(i: Instr, ss: SState)
    requires
        instr_ok(ss, i),
    ensures
        cfg_check(one(i), ss, seq![ss]),
{
    let c = one(i);
    assert forall|n: int, j: int| 0 <= n < c.len() && 0 <= j < c[n].succs.len() implies #[trigger] c[n].succs[j]
        < c.len() && sub_state(seq![ss][c[n].succs[j] as int], post(seq![ss][n], c[n].instr)) by {
        assert(c[n].succs.len() == 0);
    }
}

// ---------------------------------------------------------------------------
// Two tasks
// ---------------------------------------------------------------------------

/// The accepted pair follows `separated_acc` in the two directions.
pub proof fn example_acc_separated()
    ensures
        separated_acc(one(pa()[0]), seq![s_ring()], one(pb()[0]), seq![s_arm()]),
        separated_acc(one(pb()[0]), seq![s_arm()], one(pa()[0]), seq![s_ring()]),
{
    lemma_groups();
    let c0 = one(pa()[0]);
    let c1 = one(pb()[0]);
    let a0 = seq![s_ring()];
    let a1 = seq![s_arm()];
    assert forall|g: Group, h: Group| #[trigger] cwrites(c0, a0, g) && #[trigger] caccs(c1, a1, h) implies !overlap(g, h) by {
        lemma_call1(s_ring(), RING(), gr(), g);
        lemma_write1(s_arm(), ARM(), ga(), h, 0, 7);
        assert(mut_group(a0[0], c0[0].instr, g));
        assert(acc_group(a1[0], c1[0].instr, h));
    }
    assert forall|g: Group, h: Group| #[trigger] cwrites(c1, a1, g) && #[trigger] caccs(c0, a0, h) implies !overlap(g, h) by {
        lemma_write1(s_arm(), ARM(), ga(), g, 0, 7);
        lemma_call1(s_ring(), RING(), gr(), h);
        assert(mut_group(a1[0], c1[0].instr, g));
        assert(acc_group(a0[0], c0[0].instr, h));
    }
}

/// The interleaving `tok_trace` of B4 is an interleaving on the one-node CFGs.
proof fn lemma_tok_ctrace()
    ensures
        is_ctrace(one(pa()[0]), one(pb()[0]), seq![0nat, 1nat], tok_trace()),
{
    lemma_tok_steps();
    let c0 = one(pa()[0]);
    let c1 = one(pb()[0]);
    let trace = tok_trace();
    let sched = seq![0nat, 1nat];
    assert forall|k: int| 0 <= k < sched.len() implies ctstep(c0, c1, #[trigger] trace[k], sched[k], trace[k + 1]) by {
        assert(tstep(pa(), pb(), trace[k], sched[k], trace[k + 1]));
        let t = sched[k];
        let ts = trace[k];
        let p = prog_of(pa(), pb(), t);
        let c = cfg_of(c0, c1, t);
        let d2 = choose|d2: DState| #[trigger] step(tview(ts, t), p[task(ts, t).pc as int], d2) && trace[k + 1] == merge(ts, t, d2);
        assert(task(ts, t).pc == 0);
        assert(c[0].instr == p[0]);
        lemma_step_locals(tview(ts, t), p[0], d2);
        assert(next_pc(c, 0, 1));
        assert(cmerge(ts, t, d2, 1) == merge(ts, t, d2));
        assert(step(tview(ts, t), c[0].instr, d2) && next_pc(c, 0, 1) && trace[k + 1] == cmerge(ts, t, d2, 1));
    }
}

/// An interleaving of the accepted pair meets each hypothesis of
/// `task_soundness`. The theorem then gives no UB and no race at the start.
pub proof fn example_acc_applies()
    ensures
        !ub(tview(tok0(), 0), pa()[0]),
        acc_race_free(tview(tok0(), 0), pa()[0], tview(tok0(), 1), pb()[0]),
        acc_race_free(tview(tok0(), 1), pb()[0], tview(tok0(), 0), pa()[0]),
{
    let c0 = one(pa()[0]);
    let c1 = one(pb()[0]);
    example_tasks_checked();
    assert(ss_at(s_ring(), pa(), 0) == s_ring());
    assert(ss_at(s_arm(), pb(), 0) == s_arm());
    lemma_one_check(pa()[0], s_ring());
    lemma_one_check(pb()[0], s_arm());
    example_acc_separated();
    lemma_tok_inv();
    lemma_tok_ctrace();
    assert(cfg_no_frees(c0) && cfg_no_frees(c1));
    assert(tok_trace()[0] == tok0());
    task_soundness(c0, c1, s_ring(), s_arm(), seq![s_ring()], seq![s_arm()], seq![0nat, 1nat], tok_trace());
    assert(task(tok_trace()[0], 0).pc < cfg_of(c0, c1, 0).len());
    assert(task(tok_trace()[0], 1).pc < cfg_of(c0, c1, 1).len());
}

/// Task 1 holds `rd` (group `d`) and does not use it. The held-groups rule of
/// B4 rejects the pair, because `d` overlaps `d.rings*`. `separated_acc`
/// accepts it.
pub proof fn example_held_rejects_acc_accepts()
    ensures
        !separated(s_ring(), pa(), s_rd_arm(), pb()),
        separated_acc(one(pa()[0]), seq![s_ring()], one(pb()[0]), seq![s_rd_arm()]),
        separated_acc(one(pb()[0]), seq![s_rd_arm()], one(pa()[0]), seq![s_ring()]),
{
    lemma_groups();
    let c0 = one(pa()[0]);
    let c1 = one(pb()[0]);
    let a0 = seq![s_ring()];
    let a1 = seq![s_rd_arm()];
    // the held rule
    assert(ss_at(s_ring(), pa(), 0) == s_ring());
    assert(ss_at(s_rd_arm(), pb(), 0) == s_rd_arm());
    lemma_call1(s_ring(), RING(), gr(), gr());
    assert(mut_group(ss_at(s_ring(), pa(), 0), pa()[0], gr()));
    assert(s_rd_arm().vars.contains_key(RD()) && s_rd_arm().vars[RD()] == gd());
    assert(held(ss_at(s_rd_arm(), pb(), 0), gd()));
    assert(Seq::<Label>::empty().is_prefix_of(seq![RINGS()])) by {
        assert(Seq::<Label>::empty() =~= seq![RINGS()].subrange(0, 0));
    }
    assert(overlap(gr(), gd()));
    // the access rule
    assert forall|g: Group, h: Group| #[trigger] cwrites(c0, a0, g) && #[trigger] caccs(c1, a1, h) implies !overlap(g, h) by {
        lemma_call1(s_ring(), RING(), gr(), g);
        lemma_write1(s_rd_arm(), ARM(), ga(), h, 0, 7);
        assert(mut_group(a0[0], c0[0].instr, g));
        assert(acc_group(a1[0], c1[0].instr, h));
    }
    assert forall|g: Group, h: Group| #[trigger] cwrites(c1, a1, g) && #[trigger] caccs(c0, a0, h) implies !overlap(g, h) by {
        lemma_write1(s_rd_arm(), ARM(), ga(), g, 0, 7);
        lemma_call1(s_ring(), RING(), gr(), h);
        assert(mut_group(a1[0], c1[0].instr, g));
        assert(acc_group(a0[0], c0[0].instr, h));
    }
}

/// The rejected pair breaks `separated_acc`. In a concrete interleaving the
/// write of task 0 races with the pending read of task 1, and the read is
/// then UB.
pub proof fn example_acc_rejected()
    ensures
        !separated_acc(one(pa_bad()[0]), seq![s_rd()], one(pb_bad()[0]), seq![s_ring()]),
        is_ctrace(one(pa_bad()[0]), one(pb_bad()[0]), seq![0nat], seq![tbad0(), tbad1()]),
        !acc_race_free(tview(tbad0(), 0), pa_bad()[0], tview(tbad0(), 1), pb_bad()[0]),
        ub(tview(tbad1(), 1), pb_bad()[0]),
{
    lemma_groups();
    let c0 = one(pa_bad()[0]);
    let c1 = one(pb_bad()[0]);
    let a0 = seq![s_rd()];
    let a1 = seq![s_ring()];
    lemma_call1(s_rd(), RD(), gd(), gd());
    assert(c0[0].instr == pa_bad()[0] && a0[0] == s_rd());
    assert(mut_group(a0[0], c0[0].instr, gd()));
    assert(cwrites(c0, a0, gd()));
    lemma_read1(s_ring(), RING(), gr(), gr(), 0);
    assert(acc_group(a1[0], c1[0].instr, gr()));
    assert(caccs(c1, a1, gr()));
    // the run
    example_race_is_ub();
    let trace = seq![tbad0(), tbad1()];
    assert(tstep(pa_bad(), pb_bad(), trace[0], 0, trace[1]));
    let ts = tbad0();
    let d2 = choose|d2: DState| #[trigger] step(tview(ts, 0), pa_bad()[0], d2) && tbad1() == merge(ts, 0, d2);
    assert(next_pc(c0, 0, 1));
    lemma_step_locals(tview(ts, 0), pa_bad()[0], d2);
    assert(cmerge(ts, 0, d2, 1) == merge(ts, 0, d2));
    assert(step(tview(ts, 0), c0[0].instr, d2) && next_pc(c0, 0, 1) && tbad1() == cmerge(ts, 0, d2, 1));
    assert(ctstep(c0, c1, trace[0], 0, trace[1]));
    assert forall|k: int| 0 <= k < 1 implies ctstep(c0, c1, #[trigger] trace[k], seq![0nat][k], trace[k + 1]) by {
        assert(k == 0);
    }
    // the race
    let d1 = tview(ts, 1);
    assert(resolve(d1.heap, d1.vars[RING()].addr, Seq::<Step>::empty()) == Some(1nat));
    assert(touches(d1, pb_bad()[0], 1));
    assert(writes(tview(ts, 0), pa_bad()[0], 1));
}

// ---------------------------------------------------------------------------
// Spawn and join
// ---------------------------------------------------------------------------

/// The variable that the no-op `Copy` of the spawn node names. No state binds it.
pub open spec fn NOP() -> Var {
    9
}

/// The parent state `{ring: d.rings*, arm: d.armor*}`.
pub open spec fn s_par() -> SState {
    sv(map![RING() => gr(), ARM() => ga()])
}

/// The parent: node 0 spawns the task (a no-op), node 1 writes `armor.hp`,
/// node 2 reads `armor.hp` and joins the task.
pub open spec fn cpar() -> Cfg {
    seq![
        Node { instr: Instr::Copy { dst: NOP(), src: NOP() }, succs: seq![1nat] },
        Node { instr: Instr::Write { src: ARM(), field: 0, val: 7 }, succs: seq![2nat] },
        Node { instr: Instr::Read { src: ARM(), field: 0 }, succs: seq![] },
    ]
}

/// The parent of the rejected example: node 1 runs `d.damage(10)`.
pub open spec fn cpar_bad() -> Cfg {
    seq![
        Node { instr: Instr::Copy { dst: NOP(), src: NOP() }, succs: seq![1nat] },
        Node { instr: Instr::Call { args: seq![(RD(), true)], ret: None }, succs: seq![2nat] },
        Node { instr: Instr::Read { src: RD(), field: 0 }, succs: seq![] },
    ]
}

/// The child: `power_up(mut ring)`.
pub open spec fn ckid() -> Cfg {
    one(pa()[0])
}

/// The spawn nodes.
pub open spec fn spn() -> Seq<bool> {
    seq![true, false, false]
}

/// The join nodes.
pub open spec fn jnn() -> Seq<bool> {
    seq![false, false, true]
}

/// The nodes where the task is active.
pub open spec fn actn() -> spec_fn(int) -> bool {
    |n: int| n == 1 || n == 2
}

/// The parent annotation.
pub open spec fn apar() -> Seq<SState> {
    seq![s_par(), s_par(), s_par()]
}

/// The child annotation.
pub open spec fn akid() -> Seq<SState> {
    seq![s_ring()]
}

proof fn lemma_kid_groups(g: Group)
    ensures
        cwrites(ckid(), akid(), g) ==> g == gr(),
        caccs(ckid(), akid(), g) ==> g == gr(),
        cwrites(ckid(), akid(), gr()),
{
    lemma_call1(s_ring(), RING(), gr(), g);
    lemma_call1(s_ring(), RING(), gr(), gr());
    assert(mut_group(akid()[0], ckid()[0].instr, gr()));
    if cwrites(ckid(), akid(), g) {
        let n = choose|n: int| 0 <= n < ckid().len() && #[trigger] mut_group(akid()[n], ckid()[n].instr, g);
        assert(n == 0);
    }
    if caccs(ckid(), akid(), g) {
        let n = choose|n: int| 0 <= n < ckid().len() && #[trigger] acc_group(akid()[n], ckid()[n].instr, g);
        assert(n == 0);
    }
}

/// The parent state after the no-op `Copy` is the same state.
proof fn lemma_nop_post(ss: SState)
    requires
        !ss.vars.contains_key(NOP()),
    ensures
        post(ss, Instr::Copy { dst: NOP(), src: NOP() }) == ss,
{
    assert(ss.vars.remove(NOP()) =~= ss.vars);
}

/// The example meets each static hypothesis of `task_soundness_spawn`.
pub proof fn example_spawn_ok()
    ensures
        cfg_check(cpar(), s_par(), apar()),
        cfg_check(ckid(), akid()[0], akid()),
        spawn_start(cpar(), apar(), spn(), akid()),
        spawn_kill(cpar(), apar(), spn(), wr(ckid(), akid())),
        act_closed(cpar(), spn(), jnn(), actn()),
        w0405(cpar(), apar(), actn(), ckid(), akid()),
        cfg_no_frees(ckid()),
        pno_frees(cpar(), spn(), actn()),
{
    lemma_groups();
    let cp = cpar();
    let ap = apar();
    let wc = wr(ckid(), akid());
    lemma_nop_post(s_par());
    assert(post(s_par(), cp[1].instr) == s_par());
    // the parent passes the checker
    assert forall|n: int| 0 <= n < cp.len() implies #[trigger] instr_ok(ap[n], cp[n].instr) by {
        assert(s_par().vars.contains_key(ARM()));
    }
    assert forall|n: int, j: int| 0 <= n < cp.len() && 0 <= j < cp[n].succs.len() implies #[trigger] cp[n].succs[j]
        < cp.len() && sub_state(ap[cp[n].succs[j] as int], post(ap[n], cp[n].instr)) by {
        assert(j == 0 && n < 2);
    }
    // the child passes the checker
    example_tasks_checked();
    assert(ss_at(s_ring(), pa(), 0) == s_ring());
    lemma_one_check(pa()[0], s_ring());
    // the child starts with a part of the parent state
    assert(sub_state(s_ring(), s_par()));
    assert forall|n: int| 0 <= n < cp.len() && #[trigger] spn()[n] implies sub_state(akid()[0], post(ap[n], cp[n].instr)) by {
        assert(n == 0);
    }
    // the spawn kills nothing of the parent
    assert(filt(s_par(), wc) == s_par()) by {
        assert forall|v: Var| s_par().vars.contains_key(v) implies !hit(wc, #[trigger] s_par().vars[v]) by {
            let h = s_par().vars[v];
            if hit(wc, h) {
                let g = choose|g: Group| #[trigger] wc(g) && strict_child(h, g);
                lemma_kid_groups(g);
                assert(v == RING() || v == ARM());
            }
        }
        assert(filt(s_par(), wc).vars =~= s_par().vars);
        assert(filt(s_par(), wc).clos =~= s_par().clos);
    }
    assert forall|n: int, j: int| 0 <= n < cp.len() && spn()[n] && 0 <= j < cp[n].succs.len() implies sub_state(
        ap[#[trigger] cp[n].succs[j] as int],
        filt(post(ap[n], cp[n].instr), wc),
    ) by {
        assert(n == 0 && j == 0);
    }
    // `act` is closed
    assert forall|n: int, j: int|
        0 <= n < cp.len() && 0 <= j < cp[n].succs.len() && (spn()[n] || (actn()(n) && !jnn()[n])) implies actn()(
            #[trigger] cp[n].succs[j] as int,
        ) by {
        assert(j == 0 && n < 2);
    }
    // W0405
    assert forall|n: int, g: Group, h: Group|
        0 <= n < cp.len() && actn()(n) && #[trigger] mut_group(ap[n], cp[n].instr, g) && #[trigger] caccs(ckid(), akid(), h)
            implies !overlap(g, h) by {
        lemma_kid_groups(h);
        if n == 1 {
            lemma_write1(s_par(), ARM(), ga(), g, 0, 7);
        } else {
            lemma_read1(s_par(), ARM(), ga(), g, 0);
        }
    }
    assert forall|n: int, g: Group, h: Group|
        0 <= n < cp.len() && actn()(n) && #[trigger] acc_group(ap[n], cp[n].instr, h) && #[trigger] cwrites(ckid(), akid(), g)
            implies !overlap(g, h) by {
        lemma_kid_groups(g);
        if n == 1 {
            lemma_write1(s_par(), ARM(), ga(), h, 0, 7);
        } else {
            lemma_read1(s_par(), ARM(), ga(), h, 0);
        }
    }
}

/// The references of the parent at the start.
pub open spec fn vpar() -> Map<Var, Ptr> {
    map![RING() => ptr_to(h3(), 1), ARM() => ptr_to(h3(), 2)]
}

/// A run state: the heap, the parent at `pp`, and the child at `pk` with the references `vk`.
pub open spec fn sp_at(h: Heap, pp: nat, vk: Map<Var, Ptr>, pk: nat) -> TState {
    TState { heap: h, locals: map![D() => 0nat], next_stamp: 3, t0: task_of(vpar(), pp), t1: task_of(vk, pk) }
}

/// The run: spawn, the child call, the parent write, the join.
pub open spec fn sp_trace() -> Seq<TState> {
    seq![
        sp_at(h3(), 0, Map::empty(), 1),
        sp_at(h3(), 1, vpar(), 0),
        sp_at(h3(), 1, vpar(), 1),
        sp_at(h3w(), 2, vpar(), 1),
        sp_at(h3w(), 3, vpar(), 1),
    ]
}

/// The schedule of the run.
pub open spec fn sp_sched() -> Seq<nat> {
    seq![0nat, 1nat, 0nat, 0nat]
}

proof fn lemma_sp_trace()
    ensures
        is_strace(cpar(), ckid(), spn(), jnn(), sp_sched(), sp_trace()),
{
    lemma_h3_wf();
    let cp = cpar();
    let cc = ckid();
    let tr = sp_trace();
    assert(tr[0] == sp_at(h3(), 0, Map::empty(), 1));
    assert(tr[1] == sp_at(h3(), 1, vpar(), 0));
    assert(tr[2] == sp_at(h3(), 1, vpar(), 1));
    assert(tr[3] == sp_at(h3w(), 2, vpar(), 1));
    assert(tr[4] == sp_at(h3w(), 3, vpar(), 1));
    assert(cp[0].succs[0] == 1nat);
    assert(cp[1].succs[0] == 2nat);
    // step 0: the parent spawns the child
    let t0 = tr[0];
    let d0 = tview(t0, 0);
    assert(d0.vars.remove(NOP()) =~= d0.vars);
    assert(step(d0, cp[0].instr, d0));
    assert(next_pc(cp, 0, 1));
    assert(pmerge(true, t0, d0, 1) == tr[1]);
    assert(pstep(cp, cc, spn(), jnn(), tr[0], tr[1]));
    // step 1: the child runs `power_up(mut ring)` (a callee that changes nothing)
    let t1 = tr[1];
    let d1 = tview(t1, 1);
    assert(wf(d1));
    let args = pa()[0]->Call_args;
    let ps = arg_ptrs(d1, args);
    assert(ps[0] == (ptr_to(h3(), 1), true));
    assert forall|k: int| 0 <= k < ps.len() implies d1.heap.contains_key(#[trigger] ps[k].0.addr) by {
        assert(k == 0);
    }
    lemma_identity_effect(d1, ps);
    assert(call_result(d1, ps, None, d1.heap, d1.next_stamp, d1));
    assert(call_step(d1, ps, None, d1));
    assert forall|k: int| 0 <= k < args.len() implies !#[trigger] dangling(d1, args[k].0) by {
        assert(k == 0);
    }
    assert(step(d1, cc[0].instr, d1));
    assert(next_pc(cc, 0, 1));
    assert(cmerge(t1, 1, d1, 1) == tr[2]);
    assert(kstep(cc, tr[1], tr[2]));
    // step 2: the parent writes `armor.hp`
    let t2 = tr[2];
    let d2 = tview(t2, 0);
    let d2b = DState { heap: h3w(), ..d2 };
    assert(step(d2, cp[1].instr, d2b));
    assert(next_pc(cp, 1, 2));
    assert(pmerge(false, t2, d2b, 2) == tr[3]);
    assert(pstep(cp, cc, spn(), jnn(), tr[2], tr[3]));
    // step 3: the parent reads `armor.hp` at the join; the child is finished
    let t3 = tr[3];
    let d3 = tview(t3, 0);
    assert(h3w()[2nat].data.len() == 1);
    assert(step(d3, cp[2].instr, d3));
    assert(next_pc(cp, 2, 3));
    assert(pmerge(false, t3, d3, 3) == tr[4]);
    assert(pstep(cp, cc, spn(), jnn(), tr[3], tr[4]));
    assert forall|k: int| 0 <= k < sp_sched().len() implies if sp_sched()[k] == 0 {
        pstep(cp, cc, spn(), jnn(), #[trigger] tr[k], tr[k + 1])
    } else {
        kstep(cc, tr[k], tr[k + 1])
    } by {
        if k == 0 {
        } else if k == 1 {
        } else if k == 2 {
        } else {
        }
    }
}

proof fn lemma_sp_inv()
    ensures
        inv(tview(sp_trace()[0], 0), s_par()),
{
    lemma_h3_wf();
    let d = tview(sp_trace()[0], 0);
    assert(wf(d));
    let e = Seq::<Step>::empty();
    assert(resolve(h3(), 0, e) == Some(0nat));
    let r1 = seq![(RINGS(), 0nat)];
    assert(r1.drop_last() =~= e);
    assert(resolve(d.heap, d.locals[D()], r1) == Some(1nat));
    assert(labels(r1) =~= seq![RINGS()]);
    assert(ref_ok(d, gr(), RING()));
    let r2 = seq![(ARMOR(), 1nat)];
    assert(r2.drop_last() =~= e);
    assert(resolve(d.heap, d.locals[D()], r2) == Some(2nat));
    assert(labels(r2) =~= seq![ARMOR()]);
    assert(ref_ok(d, ga(), ARM()));
    assert(s_par().locals =~= d.locals.dom());
}

/// A run of the spawn example meets each hypothesis of
/// `task_soundness_spawn`. The theorem then gives no UB of the child and
/// no race at the point where the parent writes `armor.hp` and the child
/// runs `power_up(mut ring)`.
pub proof fn example_spawn_applies()
    ensures
        !ub(tview(sp_trace()[1], 1), ckid()[0].instr),
        acc_race_free(tview(sp_trace()[1], 0), cpar()[1].instr, tview(sp_trace()[1], 1), ckid()[0].instr),
        acc_race_free(tview(sp_trace()[1], 1), ckid()[0].instr, tview(sp_trace()[1], 0), cpar()[1].instr),
{
    example_spawn_ok();
    lemma_sp_trace();
    lemma_sp_inv();
    task_soundness_spawn(
        cpar(),
        s_par(),
        apar(),
        spn(),
        jnn(),
        actn(),
        ckid(),
        akid(),
        sp_sched(),
        sp_trace(),
    );
    assert(running(ckid(), sp_trace()[1]));
    assert(sp_trace()[1].t0.pc < cpar().len());
}

/// The parent runs `d.damage(10)` while the task runs `power_up(mut ring)`:
/// the write of `d` overlaps the access of `d.rings*`, so `w0405` is false.
pub proof fn example_spawn_rejected()
    ensures
        !w0405(cpar_bad(), seq![s_rd(), s_rd(), s_rd()], actn(), ckid(), akid()),
{
    lemma_groups();
    let ap = seq![s_rd(), s_rd(), s_rd()];
    lemma_call1(s_rd(), RD(), gd(), gd());
    assert(mut_group(ap[1], cpar_bad()[1].instr, gd()));
    lemma_call1(s_ring(), RING(), gr(), gr());
    assert(acc_group(akid()[0], ckid()[0].instr, gr()));
    assert(caccs(ckid(), akid(), gr()));
    assert(actn()(1));
}

} // verus!
