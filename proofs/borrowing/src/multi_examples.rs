//! B1m examples: a reference with two possible groups (track P, the
//! fragment "a reference with more than one place"). They guard the
//! theorem `cfg_soundness_m` against vacuity:
//!
//! * B1m accepts a join of two borrows of different locals and a read after
//!   the join (`join_cfg`). B1 rejects it with each annotation: its join
//!   keeps a reference only with one group. So B1m accepts more programs.
//! * B1m rejects the same join with a free of one of the two locals before
//!   the read (`join_free_cfg`).
//! * The rejected program really has UB: a run through the second borrow
//!   reads a freed allocation.
//! * A run of the accepted program meets every hypothesis of
//!   `cfg_soundness_m`, so the theorem applies to it.
//!
//! Wildcard sets and the own argument (`down_set`, `killed_mo`):
//!
//! * A mutable argument below the base of a wildcard reference kills it
//!   (kill by overlap), but it does not kill a reference to the base group
//!   only (`example_overlap_kills`).
//! * A call with the wildcard reference itself as its mutable argument does
//!   not kill it, but the rule without the own argument does
//!   (`example_own_keeps`).
//! * The result of a call in the `in` form on a wildcard argument keeps its
//!   anchor, but the anchor rule without the own argument kills it
//!   (`example_own_anchor`).

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;
use crate::multi::*;

verus! {

/// The two locals `a` (0) and `b` (1), and the reference `r` (0).
pub open spec fn two_locals() -> Set<Local> {
    Set::empty().insert(0nat).insert(1nat)
}

/// The start state: the two locals, no reference.
pub open spec fn jss0() -> SState {
    SState { locals: two_locals(), vars: Map::empty(), clos: Map::empty() }
}

/// A node.
pub open spec fn nd(instr: Instr, succs: Seq<nat>) -> Node {
    Node { instr, succs }
}

/// A call with no argument: a branch point.
pub open spec fn nop() -> Instr {
    Instr::Call { args: Seq::empty(), ret: None }
}

/// `if .. { r = &a } else { r = &b }; read r`.
pub open spec fn join_cfg() -> Cfg {
    seq![
        nd(nop(), seq![1nat, 2nat]),
        nd(Instr::Borrow { dst: 0, x: 0 }, seq![3nat]),
        nd(Instr::Borrow { dst: 0, x: 1 }, seq![3nat]),
        nd(Instr::Read { src: 0, field: 0 }, seq![]),
    ]
}

/// `if .. { r = &a } else { r = &b }; b ends; read r`.
pub open spec fn join_free_cfg() -> Cfg {
    seq![
        nd(nop(), seq![1nat, 2nat]),
        nd(Instr::Borrow { dst: 0, x: 0 }, seq![3nat]),
        nd(Instr::Borrow { dst: 0, x: 1 }, seq![3nat]),
        nd(Instr::Free { x: 1 }, seq![4nat]),
        nd(Instr::Read { src: 0, field: 0 }, seq![]),
    ]
}

/// The B1m state with no reference.
pub open spec fn m_none() -> MState {
    MState { locals: two_locals(), vars: Map::empty(), clos: Map::empty() }
}

/// The two possible groups of `r` after the join.
pub open spec fn both() -> ISet<Group> {
    iset![root_group(0), root_group(1)]
}

/// The B1m annotation of `join_cfg`: `r` with the groups `a` and `b` after the join.
pub open spec fn join_ann() -> Seq<MState> {
    seq![m_none(), m_none(), m_none(), MState { vars: map![0nat => both()], ..m_none() }]
}

/// The lift of the start state has no reference.
proof fn lemma_lift_jss0()
    ensures
        lift(jss0()) == m_none(),
{
    assert(lift(jss0()).vars =~= Map::<Var, ISet<Group>>::empty());
    assert(lift(jss0()).clos =~= Map::<CVar, Seq<(ISet<Group>, bool)>>::empty());
}

/// B1m accepts `join_cfg`.
pub proof fn example_join_ok_m()
    ensures
        cfg_check_m(join_cfg(), lift(jss0()), join_ann()),
{
    let c = join_cfg();
    let a = join_ann();
    lemma_lift_jss0();
    let p0 = post_m(m_none(), nop());
    assert(p0.vars =~= m_none().vars);
    assert(p0.clos =~= m_none().clos);
    assert(sub_m(a[1], p0));
    assert(sub_m(a[2], p0));
    let p1 = post_m(m_none(), Instr::Borrow { dst: 0, x: 0 });
    let p2 = post_m(m_none(), Instr::Borrow { dst: 0, x: 1 });
    assert(p1.vars[0] =~= iset![root_group(0)]);
    assert(p2.vars[0] =~= iset![root_group(1)]);
    assert(p1.vars[0].subset_of(both()));
    assert(p2.vars[0].subset_of(both()));
    assert(sub_m(a[3], p1));
    assert(sub_m(a[3], p2));
    assert forall|n: int| 0 <= n < c.len() implies #[trigger] instr_ok_m(a[n], c[n].instr) by {
        if n == 0 {
            assert(ret_ok_m(arg_sets(a[0], Seq::empty()), Seq::empty(), None));
        }
    }
    assert forall|n: int, j: int| 0 <= n < c.len() && 0 <= j < c[n].succs.len() implies #[trigger] c[n].succs[j]
        < c.len() && sub_m(a[c[n].succs[j] as int], post_m(a[n], c[n].instr)) by {
        if n == 0 {
            assert(j == 0 || j == 1);
        }
    }
}

/// B1 rejects `join_cfg` with each annotation: the read needs `r`, and the
/// two sides of the join give `r` two different groups.
pub proof fn example_join_rejected_b1(ann: Seq<SState>)
    ensures
        !cfg_check(join_cfg(), jss0(), ann),
{
    let c = join_cfg();
    if cfg_check(c, jss0(), ann) {
        assert(instr_ok(ann[3], c[3].instr));
        assert(ann[3].vars.contains_key(0));
        assert(c[1].succs[0] == 3);
        assert(c[2].succs[0] == 3);
        assert(sub_state(ann[3], post(ann[1], c[1].instr)));
        assert(sub_state(ann[3], post(ann[2], c[2].instr)));
        let p1 = post(ann[1], c[1].instr);
        let p2 = post(ann[2], c[2].instr);
        assert(p1.vars[0] == root_group(0));
        assert(p2.vars[0] == root_group(1));
        assert(p1.vars.contains_key(0));
        assert(p2.vars.contains_key(0));
        assert(ann[3].vars.submap_of(p1.vars));
        assert(ann[3].vars.submap_of(p2.vars));
        assert(ann[3].vars[0] == p1.vars[0]);
        assert(ann[3].vars[0] == p2.vars[0]);
        assert(root_group(0) != root_group(1));
    }
}

/// B1m rejects `join_free_cfg` with each annotation: the free of `b` kills
/// `r`, because `b` is one of its possible groups.
pub proof fn example_join_free_rejected_m(ms0: MState, ann: Seq<MState>)
    ensures
        !cfg_check_m(join_free_cfg(), ms0, ann),
{
    let c = join_free_cfg();
    if cfg_check_m(c, ms0, ann) {
        assert(instr_ok_m(ann[4], c[4].instr));
        assert(ann[4].vars.contains_key(0));
        assert(c[2].succs[0] == 3);
        assert(c[3].succs[0] == 4);
        let p2 = post_m(ann[2], c[2].instr);
        assert(sub_m(ann[3], p2));
        assert(p2.vars[0] == iset![root_group(1)]);
        let p3 = post_m(ann[3], c[3].instr);
        assert(sub_m(ann[4], p3));
        assert(p3.vars.contains_key(0));
        assert(ann[3].vars.contains_key(0));
        assert(ann[3].vars[0].contains(root_group(1)));
        assert(!(forall|g: Group| #[trigger] ann[3].vars[0].contains(g) ==> g.root != 1));
    }
}

// ---------------------------------------------------------------------------
// Concrete runs
// ---------------------------------------------------------------------------

/// An allocation with no kids.
pub open spec fn jobj(stamp: Stamp) -> Obj {
    Obj { stamp, ty: 0, data: seq![5], kids: seq![] }
}

/// The start: `a` at address 0, `b` at address 1.
pub open spec fn j0() -> DState {
    DState {
        heap: map![0nat => jobj(0), 1nat => jobj(1)],
        locals: map![0nat => 0nat, 1nat => 1nat],
        vars: Map::empty(),
        clos: Map::empty(),
        next_stamp: 2,
    }
}

/// After `r = &b`.
pub open spec fn j1() -> DState {
    DState { vars: map![0nat => ptr_to(j0().heap, 1)], ..j0() }
}

/// After the free of `b`.
pub open spec fn j2() -> DState {
    drop_local(j1(), 1)
}

/// The states of the run are well formed: no allocation has kids.
proof fn lemma_j_wf(s: DState)
    requires
        s.heap == j0().heap,
        s.locals == j0().locals,
        s.next_stamp == 2,
    ensures
        wf(s),
{
    let h = s.heap;
    assert forall|b: Addr, i: int, c: Addr| !#[trigger] owns(h, b, i, c) by {}
}

/// A callee that does nothing: a call step that keeps the state.
proof fn lemma_call_keeps(s: DState, ps: Seq<(Ptr, bool)>)
    requires
        wf(s),
        forall|m: Addr| is_mut_root(ps, m) ==> #[trigger] s.heap.contains_key(m),
    ensures
        call_step(s, ps, None, s),
{
    assert(DState { heap: s.heap, next_stamp: s.next_stamp, ..s } == s);
    assert(callee_effect(s, ps, s.heap, s.next_stamp));
    assert(call_result(s, ps, None, s.heap, s.next_stamp, s));
}

/// The start state meets the invariant.
proof fn lemma_j0_inv()
    ensures
        inv(j0(), jss0()),
{
    lemma_j_wf(j0());
    assert(jss0().locals =~= j0().locals.dom());
}

/// The branch at node 0 keeps the state.
proof fn lemma_nop_step(s: DState)
    requires
        wf(s),
    ensures
        step(s, nop(), s),
{
    let ps = arg_ptrs(s, Seq::empty());
    assert forall|m: Addr| is_mut_root(ps, m) implies #[trigger] s.heap.contains_key(m) by {}
    lemma_call_keeps(s, ps);
}

/// `r = &b` in the run.
proof fn lemma_borrow_step()
    ensures
        step(j0(), Instr::Borrow { dst: 0, x: 1 }, j1()),
{
    assert(j0().vars.insert(0, ptr_to(j0().heap, 1)) =~= j1().vars);
}

/// The free of `b` in the run: a callee that does nothing, then the root goes away.
proof fn lemma_free_step()
    ensures
        step(j1(), Instr::Free { x: 1 }, j2()),
{
    let s = j1();
    lemma_j_wf(s);
    let ps = free_ptrs(s, 1);
    assert forall|m: Addr| is_mut_root(ps, m) implies #[trigger] s.heap.contains_key(m) by {
        assert(ps[0].0.addr == 1);
    }
    lemma_call_keeps(s, ps);
}

/// `join_free_cfg` really has UB: the run through `r = &b` reads `b` after
/// its free.
pub proof fn example_join_free_has_ub()
    ensures
        is_cfg_trace(join_free_cfg(), seq![0nat, 2nat, 3nat, 4nat], seq![j0(), j0(), j1(), j2()]),
        ub(j2(), join_free_cfg()[4].instr),
{
    hide(step);
    hide(ub);
    let c = join_free_cfg();
    let path = seq![0nat, 2nat, 3nat, 4nat];
    let t = seq![j0(), j0(), j1(), j2()];
    lemma_j_wf(j0());
    lemma_nop_step(j0());
    lemma_borrow_step();
    lemma_free_step();
    assert forall|k: int| 0 <= k < t.len() - 1 implies step(#[trigger] t[k], c[path[k] as int].instr, t[k + 1])
        && c[path[k] as int].succs.contains(path[k + 1]) by {
        if k == 0 {
            assert(c[0].succs[1] == 2);
        } else if k == 1 {
            assert(c[2].succs[0] == 3);
        } else {
            assert(c[3].succs[0] == 4);
        }
    }
    lemma_j2_ub();
}

/// The read of `r` after the free of `b` has UB.
proof fn lemma_j2_ub()
    ensures
        ub(j2(), Instr::Read { src: 0, field: 0 }),
{
    assert(!j2().heap.contains_key(1));
    assert(dangling(j2(), 0));
}

/// The nodes of a run of `join_cfg` through `r = &b`.
pub open spec fn sound_path() -> Seq<nat> {
    seq![0nat, 2nat, 3nat]
}

/// The states of that run.
pub open spec fn sound_trace() -> Seq<DState> {
    seq![j0(), j0(), j1()]
}

/// A run of `join_cfg` through `r = &b` meets each hypothesis of
/// `cfg_soundness_m`: the theorem applies, and no step of the run has UB.
pub proof fn example_join_sound()
    ensures
        forall|k: int| 0 <= k < 3 ==> !#[trigger] ub(sound_trace()[k], join_cfg()[sound_path()[k] as int].instr),
{
    hide(step);
    hide(ub);
    hide(cfg_check_m);
    hide(inv);
    hide(sel);
    let c = join_cfg();
    let path = sound_path();
    let t = sound_trace();
    lemma_j0_inv();
    lemma_sel_lift(jss0());
    example_join_ok_m();
    lemma_j_wf(j0());
    lemma_nop_step(j0());
    lemma_borrow_step();
    assert forall|k: int| 0 <= k < t.len() - 1 implies step(#[trigger] t[k], c[path[k] as int].instr, t[k + 1])
        && c[path[k] as int].succs.contains(path[k + 1]) by {
        if k == 0 {
            assert(c[0].succs[1] == 2);
        } else {
            assert(c[2].succs[0] == 3);
        }
    }
    assert(is_cfg_trace(c, path, t));
    cfg_soundness_m(c, jss0(), lift(jss0()), join_ann(), path, t);
}

// ---------------------------------------------------------------------------
// Wildcard sets and the own argument
// ---------------------------------------------------------------------------

/// The group of local 0 with the path `p`.
pub open spec fn g0(p: Seq<Label>) -> Group {
    Group { root: 0, path: p }
}

/// A mutable argument with the group `[3]` kills the wildcard set of `[]`
/// (the group `[3, 0]` is below both), but not the set with the group `[]`
/// only.
pub proof fn example_overlap_kills()
    ensures
        killed_mo(seq![(iset![g0(seq![3nat])], true)], seq![1nat], Some(0nat), down_set(g0(Seq::empty()))),
        !killed_mo(seq![(iset![g0(seq![3nat])], true)], seq![1nat], Some(0nat), iset![g0(Seq::empty())]),
{
    let gs = seq![(iset![g0(seq![3nat])], true)];
    let vs = seq![1nat];
    let m = g0(seq![3nat]);
    assert(gs[0].0.contains(m));
    assert(!is_own(vs, Some(0nat), 0));
    assert(Seq::<Label>::empty().is_prefix_of(m.path));
    lemma_killed_down(gs, vs, Some(0nat), g0(Seq::empty()));
    if killed_mo(gs, vs, Some(0nat), iset![g0(Seq::empty())]) {
        let (k, m2, g) = choose|k: int, m2: Group, g: Group|
            #![trigger gs[k], strict_child(g, m2)]
            0 <= k < gs.len() && gs[k].1 && !is_own(vs, Some(0nat), k) && gs[k].0.contains(m2) && iset![
                g0(Seq::empty()),
            ].contains(g) && strict_child(g, m2);
        assert(m2 == m);
        assert(g == g0(Seq::empty()));
    }
}

/// A call with the wildcard reference `r` (0) as its only mutable argument
/// keeps `r`: the own argument does not count. Without that rule, the call
/// kills `r` (each group below `[1]` is a strict child group of another).
pub proof fn example_own_keeps()
    ensures
        !killed_mo(seq![(down_set(g0(seq![1nat])), true)], seq![0nat], Some(0nat), down_set(g0(seq![1nat]))),
        killed_m(seq![(down_set(g0(seq![1nat])), true)], down_set(g0(seq![1nat]))),
{
    let d = down_set(g0(seq![1nat]));
    let gs = seq![(d, true)];
    let vs = seq![0nat];
    assert(is_own(vs, Some(0nat), 0));
    let m = g0(seq![1nat]);
    let g = g0(seq![1nat, 2nat]);
    broadcast use vstd::iset::lemma_iset_new;
    assert(m.path.is_prefix_of(m.path));
    assert(m.path.is_prefix_of(g.path)) by {
        assert(g.path.subrange(0, 1) =~= m.path);
    }
    assert(d.contains(m));
    assert(d.contains(g));
    assert(g.path.subrange(0, 1) =~= m.path);
    assert(strict_child(g, m));
    assert(gs[0].0.contains(m) && d.contains(g) && strict_child(g, m));
}

/// A call in the `in` form (`up` 1) on a wildcard argument below `[1]`
/// keeps the anchor of its result: in a run the argument has one group,
/// and its anchor is above it. Without the own rule the anchor of `[1, 2,
/// 5]` (the group `[1, 2]`) is killed by the group `[1]` of the argument.
pub proof fn example_own_anchor()
    ensures
        ret_ok_m(
            seq![(down_set(g0(seq![1nat])), true)],
            seq![0nat],
            Some(Ret { dst: 1, arg: 0, path: Seq::empty(), up: 1 }),
        ),
        killed_m(seq![(down_set(g0(seq![1nat])), true)], anchor_set(down_set(g0(seq![1nat])), 1)),
{
    let d = down_set(g0(seq![1nat]));
    let gs = seq![(d, true)];
    let vs = seq![0nat];
    let r = Ret { dst: 1, arg: 0, path: Seq::empty(), up: 1 };
    broadcast use vstd::iset::lemma_iset_new;
    assert forall|g: Group| #[trigger] gs[0].0.contains(g) implies 1 <= g.path.len() by {
        assert(seq![1nat].is_prefix_of(g.path));
    }
    assert(ret_own(vs, r) == Some(0nat));
    assert(!killed_mo(gs, vs, ret_own(vs, r), anchor_set(d, 1))) by {
        if killed_mo(gs, vs, ret_own(vs, r), anchor_set(d, 1)) {
            let (k, m, g) = choose|k: int, m: Group, g: Group|
                #![trigger gs[k], strict_child(g, m)]
                0 <= k < gs.len() && gs[k].1 && !is_own(vs, ret_own(vs, r), k) && gs[k].0.contains(m)
                    && anchor_set(d, 1).contains(g) && strict_child(g, m);
            assert(k == 0);
            assert(is_own(vs, ret_own(vs, r), 0));
        }
    }
    let m = g0(seq![1nat]);
    let h = g0(seq![1nat, 2nat, 5nat]);
    let a = g0(seq![1nat, 2nat]);
    assert(m.path.is_prefix_of(m.path));
    assert(h.path.subrange(0, 1) =~= m.path);
    assert(m.path.is_prefix_of(h.path));
    assert(d.contains(m));
    assert(d.contains(h));
    assert(h.path.subrange(0, 2) =~= a.path);
    assert(anchor_group(h, 1) == a);
    assert(anchor_set(d, 1).contains(a));
    assert(a.path.subrange(0, 1) =~= m.path);
    assert(strict_child(a, m));
    assert(gs[0].0.contains(m) && anchor_set(d, 1).contains(a) && strict_child(a, m));
}

} // verus!
