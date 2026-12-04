//! Gap 4 sanity checks.
//!
//! * `body_good` (`fn hit(d: &mut Entity) { d.rings[i].hp = 7 }`) meets
//!   `body_ok` with the argument `d` flagged `is_mut`, and a run of it meets
//!   every hypothesis of `modular_soundness` (`example_modular_applies`).
//! * `body_bad` gets a reference to the ring as its only argument, but writes
//!   into the local `d` of the caller (a global of the callee). No origins
//!   make `body_ok` true (`example_body_bad_rejected`), and a concrete run of
//!   it changes the heap outside the footprint of the argument, so the change
//!   is not a `callee_effect` (`example_body_bad_breaks_frame`). The premise
//!   is necessary.
//! * `body_own` (`let x = ..; x.hp = 7;` then `x` ends) writes through a
//!   borrow of its own local. It meets `body_ok` with no parameters
//!   (`example_body_own_ok`), so the rule for own locals is not vacuous.

#![allow(non_snake_case)]

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;
use crate::examples::*;
use crate::cfg_examples::*;
use crate::modular::*;

verus! {

/// `rd = &d; rd.hp = 7; read rd`.
pub open spec fn body_bad() -> Cfg {
    seq![
        cnode(Instr::Borrow { dst: RD(), x: D() }, seq![1nat]),
        cnode(Instr::Write { src: RD(), field: 0, val: 7 }, seq![2nat]),
        cnode(Instr::Read { src: RD(), field: 0 }, seq![]),
    ]
}

/// The argument of `body_bad`: a mutable reference to the ring (address 1).
pub open spec fn bad_ps() -> Seq<(Ptr, bool)> {
    seq![(ptr_to(st0().heap, 1), true)]
}

/// No origins make `body_bad` meet `body_ok`: the write target comes from a
/// `Borrow` of a local of the caller, not from a parameter.
pub proof fn example_body_bad_rejected()
    ensures
        forall|ann: Seq<SState>, org: Seq<Org>| !#[trigger] body_ok(body_bad(), ann, org, bad_ps()),
{
    assert forall|ann: Seq<SState>, org: Seq<Org>| !#[trigger] body_ok(body_bad(), ann, org, bad_ps()) by {
        if body_ok(body_bad(), ann, org, bad_ps()) {
            let c = body_bad();
            assert(c[0].succs[0] == 1);
            assert(org_sub(org[1], post_org(org[0], c[0].instr)));
            assert(org[0].own == Set::<Local>::empty());
            assert(!org[0].own.contains(D()));
            assert(!post_org(org[0], c[0].instr).vars.contains_key(RD()));
            assert(!org[1].vars.contains_key(RD()));
            assert(mut_ok(bad_ps(), ann[1], org[1], c[1].instr));
        }
    }
}

/// The heap after `rd.hp = 7` in `body_bad`.
pub open spec fn h_bad() -> Heap {
    st0().heap.insert(0, Obj { data: entity().data.update(0, 7), ..entity() })
}

/// No route that is not empty leads anywhere from the ring: it has no kids.
proof fn lemma_ring_leaf(r: Route)
    ensures
        resolve(st0().heap, 1, r) == if r.len() == 0 { Some(1nat) } else { None::<Addr> },
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_ring_leaf(r.drop_last());
    }
}

/// A concrete run of `body_bad`. Its change of `d` is outside the footprint
/// of the argument, so it is not a callee effect.
pub proof fn example_body_bad_breaks_frame() -> (r: (Seq<nat>, Seq<DState>))
    ensures
        is_cfg_trace(body_bad(), r.0, r.1),
        r.1[0] == t1(),
        wf(r.1[0]),
        no_garbage(r.1[0]),
        params_live(r.1[0], bad_ps()),
        !callee_effect(r.1[0], bad_ps(), r.1[2].heap, r.1[2].next_stamp),
{
    lemma_st0_wf();
    let s0 = t1();
    let s1 = DState { vars: s0.vars.insert(RD(), ptr_to(s0.heap, 0)), ..s0 };
    let s2 = DState { heap: h_bad(), ..s1 };
    assert(s1 == s0) by {
        assert(s0.vars.insert(RD(), ptr_to(s0.heap, 0)) =~= s0.vars);
    }
    let c = body_bad();
    let path = seq![0nat, 1, 2];
    let trace = seq![s0, s1, s2];
    assert(step(s0, c[0].instr, s1));
    assert(step(s1, c[1].instr, s2));
    assert forall|k: int| 0 <= k < trace.len() - 1 implies step(#[trigger] trace[k], c[path[k] as int].instr, trace[k + 1])
        && c[path[k] as int].succs.contains(path[k + 1]) by {
        assert(c[path[k] as int].succs[0] == path[k + 1]);
    }
    let h = st0().heap;
    assert(wf(s0));
    assert forall|a: Addr| #[trigger] s0.heap.contains_key(a) && unowned(s0.heap, a) implies exists|x: Local|
        #[trigger] s0.locals.contains_key(x) && s0.locals[x] == a by {
        if a == 1 {
            assert(owns(h, 0, 0, 1));
        }
        assert(s0.locals.contains_key(D()));
    }
    let ps = bad_ps();
    assert(params_live(s0, ps));
    assert(!is_mut_root(ps, 0));
    assert(!below_mut(h, ps, 0)) by {
        if below_mut(h, ps, 0) {
            let m = choose|m: Addr| is_mut_root(ps, m) && #[trigger] below(h, m, 0);
            assert(m == 1);
            let q = choose|q: Route| q.len() > 0 && #[trigger] resolve(h, 1, q) == Some(0nat);
            lemma_ring_leaf(q);
        }
    }
    assert(h_bad()[0] != h[0]) by {
        assert(h_bad()[0].data[0] == 7);
    }
    (path, trace)
}

/// `ring = &d.rings[i]; ring.hp = 7; read d`.
pub open spec fn body_good() -> Cfg {
    seq![
        cnode(Instr::Child { dst: RING(), src: RD(), label: RINGS() }, seq![1nat]),
        cnode(Instr::Write { src: RING(), field: 0, val: 7 }, seq![2nat]),
        cnode(Instr::Read { src: RD(), field: 0 }, seq![]),
    ]
}

/// The argument of `body_good`: a mutable reference to `d` (address 0).
pub open spec fn good_ps() -> Seq<(Ptr, bool)> {
    seq![(ptr_to(st0().heap, 0), true)]
}

/// The checker states of `body_good`.
pub open spec fn good_ann() -> Seq<SState> {
    seq![sd(map![RD() => gd()]), sd(map![RD() => gd(), RING() => gr()]), sd(map![RD() => gd(), RING() => gr()])]
}

/// The origins of `body_good`: each reference comes from argument 0.
pub open spec fn good_org() -> Seq<Org> {
    seq![
        Org { vars: map![RD() => Src::Param(0)], clos: Map::empty(), own: Set::empty() },
        Org { vars: map![RD() => Src::Param(0), RING() => Src::Param(0)], clos: Map::empty(), own: Set::empty() },
        Org { vars: map![RD() => Src::Param(0), RING() => Src::Param(0)], clos: Map::empty(), own: Set::empty() },
    ]
}

/// The heap after `ring.hp = 7`.
pub open spec fn h_good() -> Heap {
    st0().heap.insert(1, Obj { data: ring().data.update(0, 7), ..ring() })
}

/// The checker accepts `body_good`, and it meets `body_ok`.
pub proof fn example_body_good_ok()
    ensures
        cfg_check(body_good(), sd(map![RD() => gd()]), good_ann()),
        body_ok(body_good(), good_ann(), good_org(), good_ps()),
{
    let c = body_good();
    let a = good_ann();
    let o = good_org();
    assert(seq![].push(RINGS()) =~= seq![RINGS()]);
    assert(post(a[0], c[0].instr).vars =~= map![RD() => gd(), RING() => gr()]);
    assert(post_org(o[0], c[0].instr).vars =~= o[1].vars);
    assert forall|n: int, j: int| 0 <= n < c.len() && 0 <= j < c[n].succs.len() implies #[trigger] c[n].succs[j]
        < c.len() && sub_state(a[c[n].succs[j] as int], post(a[n], c[n].instr)) by {
        assert(c[n].succs[j] == n + 1);
    }
    assert forall|n: int, j: int| 0 <= n < c.len() && 0 <= j < c[n].succs.len() implies #[trigger] org_sub(
        o[c[n].succs[j] as int], post_org(o[n], c[n].instr)) by {
        assert(c[n].succs[j] == n + 1);
    }
    assert forall|n: int| 0 <= n < c.len() implies #[trigger] mut_ok(good_ps(), a[n], o[n], c[n].instr) by {
        if n == 1 {
            assert(org_of(o[1], RING()) == Some(Src::Param(0)));
        }
    }
    assert forall|n: int| 0 <= n < c.len() implies #[trigger] org_in(o[n], a[n]) by {}
}

/// A run of `body_good` meets every hypothesis of `modular_soundness`, so
/// its change of the heap is a callee effect of the argument `d`.
pub proof fn example_modular_applies()
    ensures
        exists|path: Seq<nat>, trace: Seq<DState>|
            #![trigger is_cfg_trace(body_good(), path, trace)]
            {
                &&& is_cfg_trace(body_good(), path, trace)
                &&& trace.len() == 3
                &&& trace[2].heap == h_good()
                &&& inv(trace[0], sd(map![RD() => gd()]))
                &&& no_garbage(trace[0])
                &&& params_live(trace[0], good_ps())
                &&& org_ok(trace[0], good_ps(), good_org()[0])
                &&& callee_effect(trace[0], good_ps(), trace[2].heap, trace[2].next_stamp)
            },
{
    lemma_st0_wf();
    lemma_damage_steps_0_2();
    example_body_good_ok();
    let s0 = t1();
    let s1 = t2();
    let s2 = DState { heap: h_good(), ..s1 };
    let c = body_good();
    assert(c[0].instr == damage_bad()[1]);
    let path = seq![0nat, 1, 2];
    let trace = seq![s0, s1, s2];
    assert(step(s1, c[1].instr, s2));
    assert forall|k: int| 0 <= k < trace.len() - 1 implies step(#[trigger] trace[k], c[path[k] as int].instr, trace[k + 1])
        && c[path[k] as int].succs.contains(path[k + 1]) by {
        assert(c[path[k] as int].succs[0] == path[k + 1]);
    }
    let h = st0().heap;
    let ss0 = sd(map![RD() => gd()]);
    assert(resolve(h, 0, Seq::<Step>::empty()) == Some(0nat));
    assert(labels(Seq::<Step>::empty()) =~= Seq::<Label>::empty());
    assert(ref_ok(s0, gd(), RD()));
    assert(ss0.locals =~= s0.locals.dom());
    assert(inv(s0, ss0));
    assert forall|a: Addr| #[trigger] s0.heap.contains_key(a) && unowned(s0.heap, a) implies exists|x: Local|
        #[trigger] s0.locals.contains_key(x) && s0.locals[x] == a by {
        if a == 1 {
            assert(owns(h, 0, 0, 1));
        }
        assert(s0.locals.contains_key(D()));
    }
    assert(under(h, 0, 0));
    assert(org_ok(s0, good_ps(), good_org()[0]));
    assert(params_live(s0, good_ps()));
    assert(is_cfg_trace(c, path, trace));
    modular_soundness(c, ss0, good_ann(), good_org(), good_ps(), path, trace);
    assert(callee_effect(trace[0], good_ps(), trace[2].heap, trace[2].next_stamp));
}

/// The own local `x` of `body_own`.
pub open spec fn X() -> Local { 1 }

/// `x = new; a = &x; a.hp = 7; free x`.
pub open spec fn body_own() -> Cfg {
    seq![
        cnode(Instr::Alloc { x: X() }, seq![1nat]),
        cnode(Instr::Borrow { dst: A(), x: X() }, seq![2nat]),
        cnode(Instr::Write { src: A(), field: 0, val: 7 }, seq![3nat]),
        cnode(Instr::Free { x: X() }, seq![]),
    ]
}

/// A checker state with the locals `d` and `x`.
pub open spec fn sx(vars: Map<Var, Group>) -> SState {
    SState { locals: ss0().locals.insert(X()), vars, clos: Map::empty() }
}

/// The checker states of `body_own`.
pub open spec fn own_ann() -> Seq<SState> {
    seq![ss0(), sx(map![]), sx(map![A() => g(X(), seq![])]), sx(map![A() => g(X(), seq![])])]
}

/// The origins of `body_own`: `a` comes from the own local `x`.
pub open spec fn own_org() -> Seq<Org> {
    let own = Set::<Local>::empty().insert(X());
    seq![
        Org { vars: Map::empty(), clos: Map::empty(), own: Set::empty() },
        Org { vars: Map::empty(), clos: Map::empty(), own },
        Org { vars: map![A() => Src::Own(X())], clos: Map::empty(), own },
        Org { vars: map![A() => Src::Own(X())], clos: Map::empty(), own },
    ]
}

/// The checker accepts `body_own`, and it meets `body_ok` with no
/// parameters: the write target comes from the own local `x`.
pub proof fn example_body_own_ok()
    ensures
        cfg_check(body_own(), ss0(), own_ann()),
        body_ok(body_own(), own_ann(), own_org(), Seq::<(Ptr, bool)>::empty()),
{
    let c = body_own();
    let a = own_ann();
    let o = own_org();
    let ps = Seq::<(Ptr, bool)>::empty();
    assert(post(a[0], c[0].instr).locals =~= a[1].locals);
    assert(post(a[1], c[1].instr).vars =~= a[2].vars);
    assert(post_org(o[0], c[0].instr).own =~= o[1].own);
    assert(post_org(o[1], c[1].instr).vars =~= o[2].vars);
    assert(sub_state(a[0], ss0()));
    assert forall|n: int| 0 <= n < c.len() implies #[trigger] instr_ok(a[n], c[n].instr) by {
        if n == 0 {
            assert(!a[0].locals.contains(X()));
        }
    }
    assert forall|n: int, j: int| 0 <= n < c.len() && 0 <= j < c[n].succs.len() implies #[trigger] c[n].succs[j]
        < c.len() && sub_state(a[c[n].succs[j] as int], post(a[n], c[n].instr)) by {
        assert(c[n].succs[j] == n + 1);
    }
    assert forall|n: int, j: int| 0 <= n < c.len() && 0 <= j < c[n].succs.len() implies #[trigger] org_sub(
        o[c[n].succs[j] as int], post_org(o[n], c[n].instr)) by {
        assert(c[n].succs[j] == n + 1);
    }
    assert forall|n: int| 0 <= n < c.len() implies #[trigger] mut_ok(ps, a[n], o[n], c[n].instr) by {
        if n == 2 {
            assert(org_of(o[2], A()) == Some(Src::Own(X())));
        }
    }
    assert forall|n: int| 0 <= n < c.len() implies #[trigger] org_in(o[n], a[n]) by {}
    assert(o[0].own =~= Set::<Local>::empty());
}

} // verus!
