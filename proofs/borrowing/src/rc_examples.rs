//! B1rc examples: shared `rc` objects (`rc.rs`). They guard the theorem
//! against vacuity:
//!
//! * the checker accepts `r = &a.*; b ends; read r` for two handles `a` and
//!   `b` of one object: the end of the other handle does not kill `r`;
//! * the checker rejects `r = &a.*; a ends; read r` with each annotation:
//!   the end of the handle kills `r` through the handle group;
//! * the rejected program really has UB: a run where the object goes away
//!   with its last handle (`gc`) and the read hits the freed object;
//! * a run of the accepted program (with `adopt` and `init` steps) meets
//!   each hypothesis of `cfg_soundness_rc`, so the theorem applies to it.

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;
use crate::multi::*;
use crate::rc::*;

verus! {

// ---------------------------------------------------------------------------
// The programs
// ---------------------------------------------------------------------------

/// The real locals are below 3: the handles `a` (0) and `b` (1). The group
/// root of the object type is 2. The handle place label is 1.
pub open spec fn rk() -> nat {
    3
}

/// The group roots.
pub open spec fn rrs() -> Set<Local> {
    Set::empty().insert(2nat)
}

/// The handles, each with the group root of its object type.
pub open spec fn hgs() -> Map<Local, Local> {
    map![0nat => 2nat, 1nat => 2nat]
}

/// A node.
pub open spec fn rnd(instr: Instr, succs: Seq<nat>) -> Node {
    Node { instr, succs }
}

/// `r = &a.*` (through handle `a`), then the end of handle `x`, then `read r`.
pub open spec fn rc_cfg(x: Local) -> Cfg {
    seq![
        rnd(Instr::BorrowPath { dst: 0, x: 2, path: seq![] }, seq![1nat]),
        rnd(Instr::Free { x }, seq![2nat]),
        rnd(Instr::Read { src: 0, field: 0 }, seq![]),
    ]
}

/// Node 0 is a borrow through handle `a`.
pub open spec fn rc_rb() -> Seq<Option<Local>> {
    seq![Some(0nat), None, None]
}

/// The locals of the checker: the handles and the group root.
pub open spec fn rc_locals() -> Set<Local> {
    Set::empty().insert(0nat).insert(1nat).insert(2nat)
}

/// The start state of the checker.
pub open spec fn rms0() -> MState {
    MState { locals: rc_locals(), vars: Map::empty(), clos: Map::empty() }
}

/// The groups of `r`: the object root, and the handle place `a.*`.
pub open spec fn r_groups() -> ISet<Group> {
    iset![Group { root: 2nat, path: seq![] }, Group { root: 0nat, path: seq![1nat] }]
}

/// The annotation of `rc_cfg(1)`.
pub open spec fn rc_ann() -> Seq<MState> {
    seq![
        rms0(),
        MState { vars: map![0nat => r_groups()], ..rms0() },
        MState { locals: rc_locals().remove(1nat), vars: map![0nat => r_groups()], clos: Map::empty() },
    ]
}

/// The parameters are well formed.
pub proof fn lemma_rc_params()
    ensures
        params_ok(rk(), rrs(), hgs()),
{
}

/// The checker accepts `rc_cfg(1)`: the end of `b` keeps `r`, and the
/// conditions of B1rc hold.
pub proof fn example_rc_ok()
    ensures
        cfg_check_m(rc_cfg(1), rms0(), rc_ann()),
        rc_cfg_ok(rk(), rrs(), hgs(), rc_cfg(1), rc_rb(), rc_ann()),
{
    let c = rc_cfg(1);
    let a = rc_ann();
    let p0 = post_m(a[0], c[0].instr);
    assert(p0.vars[0] =~= iset![Group { root: 2nat, path: seq![] }]);
    assert(p0.vars[0].subset_of(r_groups()));
    assert(sub_m(a[1], p0));
    let p1 = post_m(a[1], c[1].instr);
    assert forall|g: Group| #[trigger] a[1].vars[0].contains(g) implies g.root != 1 by {
        broadcast use vstd::iset::lemma_iset_new;
    }
    assert(p1.vars.contains_key(0));
    assert(p1.locals =~= a[2].locals);
    assert(sub_m(a[2], p1));
    assert forall|n: int, j: int| 0 <= n < c.len() && 0 <= j < c[n].succs.len() implies #[trigger] c[n].succs[j]
        < c.len() && sub_m(a[c[n].succs[j] as int], post_m(a[n], c[n].instr)) by {}
    assert forall|n: int| 0 <= n < c.len() implies #[trigger] instr_ok_m(a[n], c[n].instr) by {}
    assert(cfg_check_m(c, rms0(), a));
    assert(a[1].vars[0].contains(Group { root: 0nat, path: seq![1nat] }));
    assert(rc_node_ok(hgs(), c, a, 0, 0));
    assert forall|n: int| 0 <= n < c.len() implies match #[trigger] rc_rb()[n] {
        Some(h) => rc_node_ok(hgs(), c, a, n, h),
        None => plain_node_ok(rk(), rrs(), hgs(), c[n].instr, a[n]),
    } by {}
}

/// The checker rejects `rc_cfg(0)` with each annotation: the end of `a`
/// kills `r`, which has a group of `a` below its root.
pub proof fn example_rc_rejected(ms0: MState, ann: Seq<MState>)
    ensures
        !(cfg_check_m(rc_cfg(0), ms0, ann) && rc_cfg_ok(rk(), rrs(), hgs(), rc_cfg(0), rc_rb(), ann)),
{
    let c = rc_cfg(0);
    if cfg_check_m(c, ms0, ann) && rc_cfg_ok(rk(), rrs(), hgs(), c, rc_rb(), ann) {
        assert(instr_ok_m(ann[2], c[2].instr));
        assert(c[1].succs[0] == 2);
        let p1 = post_m(ann[1], c[1].instr);
        assert(sub_m(ann[2], p1));
        assert(p1.vars.contains_key(0));
        assert(ann[1].vars.contains_key(0));
        assert(rc_rb()[0] == Some(0nat));
        assert(rc_node_ok(hgs(), c, ann, 0, 0));
        assert(c[0].succs[0] == 1);
        assert(ann[c[0].succs[0] as int].vars.contains_key(0));
        let q = choose|q: Seq<Label>| q.len() > 0 && #[trigger] ann[1].vars[0].contains(Group { root: 0nat, path: q });
        assert(ann[1].vars[0].contains(Group { root: 0nat, path: q }));
    }
}

// ---------------------------------------------------------------------------
// Concrete runs
// ---------------------------------------------------------------------------

/// The root allocation of a handle.
pub open spec fn hobj(stamp: Stamp) -> Obj {
    Obj { stamp, ty: 0, data: seq![0], kids: seq![] }
}

/// The object at address 5.
pub open spec fn robj() -> Obj {
    Obj { stamp: 2, ty: 1, data: seq![7], kids: seq![] }
}

/// A run state with the B1 state `v`, the objects `og` and the handles `held`.
pub open spec fn rst(v: DState, og: Map<Addr, Local>, held: Map<Local, Addr>) -> RState {
    RState { v, held, og }
}

/// A callee that does nothing: a call step that keeps the state.
proof fn lemma_keeps(s: DState, ps: Seq<(Ptr, bool)>)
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

/// A heap with no kids has no owner edges.
proof fn lemma_no_owns(h: Heap)
    requires
        forall|a: Addr| #[trigger] h.contains_key(a) ==> h[a].kids.len() == 0,
    ensures
        forall|b: Addr, i: int, c: Addr| !#[trigger] owns(h, b, i, c),
{
}

/// The free of local `x` with a callee that does nothing.
proof fn lemma_free(s: DState, x: Local)
    requires
        wf(s),
        s.locals.contains_key(x),
    ensures
        step(s, Instr::Free { x }, drop_local(s, x)),
{
    let ps = free_ptrs(s, x);
    assert forall|m: Addr| is_mut_root(ps, m) implies #[trigger] s.heap.contains_key(m) by {
        assert(ps[0].0.addr == s.locals[x]);
    }
    lemma_keeps(s, ps);
}

// The rejected run: `a` holds the object; `r = &a.*`; `a` ends; the object
// goes away; `read r`.

/// The start: `a` at address 0, the object at address 5 (ghost local 8).
pub open spec fn bv0() -> DState {
    DState {
        heap: map![0nat => hobj(0), 5nat => robj()],
        locals: map![0nat => 0nat, 8nat => 5nat],
        vars: Map::empty(),
        clos: Map::empty(),
        next_stamp: 3,
    }
}

/// After `r = &a.*`.
pub open spec fn bv1() -> DState {
    DState { vars: map![0nat => ptr_to(bv0().heap, 5)], ..bv0() }
}

/// After the end of `a`.
pub open spec fn bv2() -> DState {
    drop_local(bv1(), 0)
}

/// After the object goes away.
pub open spec fn bv3() -> DState {
    drop_local(bv2(), 8)
}

/// The rejected run.
pub open spec fn bad_trace() -> Seq<RState> {
    seq![
        rst(bv0(), map![5nat => 2nat], map![0nat => 5nat]),
        rst(bv1(), map![5nat => 2nat], map![0nat => 5nat]),
        rst(bv2(), map![5nat => 2nat], Map::empty()),
        rst(bv3(), map![5nat => 2nat].remove(5nat), Map::empty()),
    ]
}

/// The nodes of the rejected run: the object goes away before the read.
pub open spec fn bad_path() -> Seq<nat> {
    seq![0nat, 1nat, 2nat, 2nat]
}

/// `rc_cfg(0)` really has UB: the end of `a` lets the object go away, and
/// the read of `r` hits it.
pub proof fn example_rc_bad_has_ub()
    ensures
        is_rc_trace(rk(), rrs(), hgs(), rc_cfg(0), rc_rb(), bad_path(), bad_trace()),
        ub(bad_trace()[3].v, rc_cfg(0)[bad_path()[3] as int].instr),
{
    let t = bad_trace();
    let c = rc_cfg(0);
    let path = bad_path();
    lemma_no_owns(bv0().heap);
    assert(wf(bv1()));
    // `r = &a.*`.
    assert(resolve(bv0().heap, 5, Seq::<Step>::empty()) == Some(5nat));
    assert(labels(Seq::<Step>::empty()) =~= Seq::<Label>::empty());
    assert(bv0().vars.insert(0, ptr_to(bv0().heap, 5)) =~= bv1().vars);
    assert(step(bv0(), Instr::BorrowPath { dst: 0, x: 8, path: seq![] }, bv1()));
    assert(rc_step(rk(), 0, c[0].instr, t[0], t[1]));
    assert(node_step(rk(), c, rc_rb(), 0, t[0], t[1]));
    // The end of `a`.
    lemma_free(bv1(), 0);
    assert(fp_handle(bv1(), Instr::Free { x: 0 }, 0));
    assert(plain_step(t[1], c[1].instr, t[2]));
    assert(node_step(rk(), c, rc_rb(), 1, t[1], t[2]));
    // The object goes away.
    lemma_no_owns(bv2().heap);
    assert(wf(bv2()));
    lemma_free(bv2(), 8);
    assert(t[2].og.contains_key(5nat));
    assert(t[2].v == bv2() && t[3].v == bv3());
    assert(step(t[2].v, Instr::Free { x: rk() + 5nat }, t[3].v));
    assert(gc(rk(), t[2], t[3]));
    assert(env_step(rk(), rrs(), hgs(), t[2], t[3]));
    assert forall|j: int| 0 <= j < t.len() - 1 implies {
        ||| (env_step(rk(), rrs(), hgs(), #[trigger] t[j], t[j + 1]) && path[j + 1] == path[j])
        ||| (node_step(rk(), c, rc_rb(), path[j] as int, t[j], t[j + 1]) && c[path[j] as int].succs.contains(path[j + 1]))
    } by {
        if j == 0 {
            assert(c[0].succs[0] == 1);
        } else if j == 1 {
            assert(c[1].succs[0] == 2);
        }
    }
    assert(!bv3().heap.contains_key(5));
    assert(dangling(bv3(), 0));
}

// The accepted run: an allocation becomes the object; `a` and `b` get it;
// `r = &a.*`; `b` ends; `read r`.

/// The start: `a` at 0, `b` at 1, an allocation with no owner at 5.
pub open spec fn av0() -> DState {
    DState {
        heap: map![0nat => hobj(0), 1nat => hobj(1), 5nat => robj()],
        locals: map![0nat => 0nat, 1nat => 1nat],
        vars: Map::empty(),
        clos: Map::empty(),
        next_stamp: 3,
    }
}

/// After `adopt`: the allocation at 5 is an object (ghost local 8).
pub open spec fn av1() -> DState {
    DState { locals: av0().locals.insert(8, 5), ..av0() }
}

/// After `r = &a.*`.
pub open spec fn av2() -> DState {
    DState { vars: av1().vars.insert(0, ptr_to(av1().heap, 5)), ..av1() }
}

/// After the end of `b`.
pub open spec fn av3() -> DState {
    drop_local(av2(), 1)
}

/// The objects after `adopt`.
pub open spec fn aog() -> Map<Addr, Local> {
    Map::<Addr, Local>::empty().insert(5nat, 2nat)
}

/// The accepted run.
pub open spec fn ok_trace() -> Seq<RState> {
    seq![
        rst(av0(), Map::empty(), Map::empty()),
        rst(av1(), aog(), Map::empty()),
        rst(av1(), aog(), Map::<Local, Addr>::empty().insert(0nat, 5nat)),
        rst(av1(), aog(), Map::<Local, Addr>::empty().insert(0nat, 5nat).insert(1nat, 5nat)),
        rst(av2(), aog(), Map::<Local, Addr>::empty().insert(0nat, 5nat).insert(1nat, 5nat)),
        rst(av3(), aog(), Map::<Local, Addr>::empty().insert(0nat, 5nat)),
    ]
}

/// The nodes of the accepted run.
pub open spec fn ok_path() -> Seq<nat> {
    seq![0nat, 0nat, 0nat, 0nat, 1nat, 2nat]
}

/// The B1 state at the start.
pub open spec fn ass0() -> SState {
    SState { locals: Set::empty().insert(0nat).insert(1nat), vars: Map::empty(), clos: Map::empty() }
}

/// The accepted run follows the steps of B1rc.
proof fn lemma_ok_trace()
    ensures
        is_rc_trace(rk(), rrs(), hgs(), rc_cfg(1), rc_rb(), ok_path(), ok_trace()),
{
    let t = ok_trace();
    let c = rc_cfg(1);
    let path = ok_path();
    lemma_no_owns(av0().heap);
    // adopt
    assert(rrs().contains(2nat) && av0().heap.contains_key(5nat));
    assert(t[1] == RState {
        v: DState { locals: t[0].v.locals.insert(rk() + 5nat, 5nat), ..t[0].v },
        og: t[0].og.insert(5nat, 2nat),
        held: t[0].held,
    });
    assert(adopt(rk(), rrs(), t[0], t[1]));
    // init `a`, then `b`
    assert(hgs().contains_key(0nat) && t[1].og.contains_key(5nat));
    assert(t[2] == RState { held: t[1].held.insert(0nat, 5nat), ..t[1] });
    assert(init(hgs(), t[1], t[2]));
    assert(hgs().contains_key(1nat) && t[2].og.contains_key(5nat));
    assert(t[3] == RState { held: t[2].held.insert(1nat, 5nat), ..t[2] });
    assert(init(hgs(), t[2], t[3]));
    // `r = &a.*`
    assert(resolve(av1().heap, 5, Seq::<Step>::empty()) == Some(5nat));
    assert(labels(Seq::<Step>::empty()) =~= Seq::<Label>::empty());
    assert(step(av1(), Instr::BorrowPath { dst: 0, x: 8, path: seq![] }, av2()));
    assert(rc_step(rk(), 0, c[0].instr, t[3], t[4]));
    // the end of `b`
    assert(wf(av2()));
    lemma_free(av2(), 1);
    assert(fp_handle(av2(), Instr::Free { x: 1 }, 1));
    assert(plain_step(t[4], c[1].instr, t[5]));
    assert forall|j: int| 0 <= j < t.len() - 1 implies {
        ||| (env_step(rk(), rrs(), hgs(), #[trigger] t[j], t[j + 1]) && path[j + 1] == path[j])
        ||| (node_step(rk(), c, rc_rb(), path[j] as int, t[j], t[j + 1]) && c[path[j] as int].succs.contains(path[j + 1]))
    } by {
        if j == 3 {
            assert(c[0].succs[0] == 1);
        } else if j == 4 {
            assert(c[1].succs[0] == 2);
        }
    }
}

/// The start of the accepted run meets the invariant of B1rc.
proof fn lemma_ok_start()
    ensures
        rc_inv(rk(), rrs(), hgs(), ok_trace()[0], ass0(), rms0()),
{
    lemma_no_owns(av0().heap);
    assert(ass0().locals =~= av0().locals.dom());
}

/// A run of `rc_cfg(1)` with two handles of one object meets each
/// hypothesis of `cfg_soundness_rc`: the theorem applies, and no step of
/// the run has UB.
pub proof fn example_rc_sound()
    ensures
        forall|j: int| 0 <= j < 6 ==> !#[trigger] ub(ok_trace()[j].v, rc_cfg(1)[ok_path()[j] as int].instr),
{
    lemma_rc_params();
    example_rc_ok();
    lemma_ok_trace();
    lemma_ok_start();
    lemma_cfg_check_m_w(rc_cfg(1), rms0(), rc_ann());
    cfg_soundness_rc(rk(), rrs(), hgs(), rc_cfg(1), rc_rb(), ass0(), rms0(), rc_ann(), Set::empty(), ok_path(), ok_trace());
}

} // verus!
