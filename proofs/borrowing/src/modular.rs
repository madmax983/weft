//! # Gap 4: the callee effect of a checked body
//!
//! Each theorem of the model treats a callee as `callee_effect`: any new heap
//! that keeps the ownership forest and changes only what the mutable arguments
//! own. This file proves that a real body gives such an effect.
//!
//! The body is a CFG that `cfg_check` accepts. It runs in the state of the
//! caller, with the argument pointers `ps` of the call. The body has a second
//! static annotation, the *origins* (`Org`): for each reference variable (and
//! each captured reference of a closure value of the body), the index of the
//! parameter that it comes from. A `Borrow` gives no origin: the local of the
//! caller is not a parameter. `body_ok` requires that the origins follow the
//! instructions on each edge, and that each mutable target (the source of a
//! `Write`, a mutable argument of a `Call`, a mutable argument or a mutable
//! capture of an `Invoke`) comes from a parameter that `ps` flags `is_mut`.
//!
//! Main theorem: `modular_soundness`. Each state of each run of such a body
//! is a heap change that satisfies `callee_effect(trace[0], ps, ..)`.
//!
//! Why origins and not groups: two parameters can have the same group (`&d.rings[0]`
//! and `&d.rings[1]` both have the group `d.rings*`). A change below the
//! immutable one is in the group of the mutable one, but not in its footprint.
//! The origin of a reference names the parameter, as a place of a summary
//! names its root parameter (`IRoot::Param` in `crates/weft-sema`).
//!
//! Why `no_garbage`: `wf` allows an allocation that has no owner and is not
//! the root of a local. `callee_effect` lets a callee take ownership of it
//! (its frame keeps the allocation, not the owner edges). Then a second call
//! can change it, and the body changes an allocation outside its footprint.
//! `no_garbage` excludes such an allocation in the start state.

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;

verus! {

// ---------------------------------------------------------------------------
// Definitions
// ---------------------------------------------------------------------------

/// `c` is at or below `a`: a route (it can be empty) from `a` leads to `c`.
pub open spec fn under(h: Heap, a: Addr, c: Addr) -> bool {
    exists|r: Route| #[trigger] resolve(h, a, r) == Some(c)
}

/// Each allocation that has no owner is the root of a local.
pub open spec fn no_garbage(s: DState) -> bool {
    forall|a: Addr|
        #[trigger] s.heap.contains_key(a) && unowned(s.heap, a) ==> exists|x: Local|
            #[trigger] s.locals.contains_key(x) && s.locals[x] == a
}

/// Each argument pointer is live.
pub open spec fn params_live(s: DState, ps: Seq<(Ptr, bool)>) -> bool {
    forall|j: int| 0 <= j < ps.len() ==> live(s, #[trigger] ps[j].0)
}

/// The origins of the body at one node: the parameter index of each
/// reference variable, and of each captured reference of each closure value
/// (`None`: no parameter).
pub struct Org {
    pub vars: Map<Var, nat>,
    pub clos: Map<CVar, Seq<Option<nat>>>,
}

/// The origin of variable `v`.
pub open spec fn org_of(o: Org, v: Var) -> Option<nat> {
    if o.vars.contains_key(v) {
        Some(o.vars[v])
    } else {
        None
    }
}

/// The origins of the arguments of a call.
pub open spec fn arg_orgs(o: Org, args: Seq<(Var, bool)>) -> Seq<Option<nat>> {
    Seq::new(args.len(), |k: int| org_of(o, args[k].0))
}

/// The origins of the arguments of an invoke: explicit, then captured.
pub open spec fn invoke_orgs(o: Org, clo: CVar, args: Seq<(Var, bool)>) -> Seq<Option<nat>> {
    if o.clos.contains_key(clo) {
        arg_orgs(o, args) + o.clos[clo]
    } else {
        arg_orgs(o, args)
    }
}

/// Variable `dst` gets the origin `x`.
pub open spec fn set_org(o: Org, dst: Var, x: Option<nat>) -> Org {
    match x {
        Some(j) => Org { vars: o.vars.insert(dst, j), ..o },
        None => Org { vars: o.vars.remove(dst), ..o },
    }
}

/// The origin of a returned reference: the origin of the argument it comes from.
pub open spec fn ret_org(xs: Seq<Option<nat>>, r: Ret) -> Option<nat> {
    if r.arg < xs.len() {
        xs[r.arg as int]
    } else {
        None
    }
}

/// The origins after instruction `i`.
pub open spec fn post_org(o: Org, i: Instr) -> Org {
    match i {
        Instr::Borrow { dst, .. } => set_org(o, dst, None),
        Instr::Child { dst, src, .. } => set_org(o, dst, org_of(o, src)),
        Instr::Copy { dst, src } => set_org(o, dst, org_of(o, src)),
        Instr::Read { .. } => o,
        Instr::Write { .. } => o,
        Instr::Call { args, ret } => match ret {
            None => o,
            Some(r) => set_org(o, r.dst, ret_org(arg_orgs(o, args), r)),
        },
        Instr::MkClosure { clo, caps } => Org { clos: o.clos.insert(clo, arg_orgs(o, caps)), ..o },
        Instr::Invoke { clo, args, ret, once } => {
            let o1 = if once {
                Org { clos: o.clos.remove(clo), ..o }
            } else {
                o
            };
            match ret {
                None => o1,
                Some(r) => set_org(o1, r.dst, ret_org(invoke_orgs(o, clo, args), r)),
            }
        },
    }
}

/// Origin `x` is a parameter that `ps` flags `is_mut`.
pub open spec fn mut_org(ps: Seq<(Ptr, bool)>, x: Option<nat>) -> bool {
    x is Some && x->0 < ps.len() && ps[x->0 as int].1
}

/// Each mutable entry of the modes `ms` has a mutable origin in `xs`.
pub open spec fn muts_from(ps: Seq<(Ptr, bool)>, ms: Seq<(Group, bool)>, xs: Seq<Option<nat>>) -> bool {
    &&& xs.len() == ms.len()
    &&& forall|k: int| 0 <= k < ms.len() && #[trigger] ms[k].1 ==> mut_org(ps, xs[k])
}

/// The mutable target of instruction `i` comes from a mutable parameter.
pub open spec fn mut_ok(ps: Seq<(Ptr, bool)>, ss: SState, o: Org, i: Instr) -> bool {
    match i {
        Instr::Write { src, .. } => mut_org(ps, org_of(o, src)),
        Instr::Call { args, .. } => muts_from(ps, arg_groups(ss, args), arg_orgs(o, args)),
        Instr::Invoke { clo, args, .. } => muts_from(ps, invoke_groups(ss, clo, args), invoke_orgs(o, clo, args)),
        _ => true,
    }
}

/// `a` keeps some of the origins of `b`.
pub open spec fn org_sub(a: Org, b: Org) -> bool {
    a.vars.submap_of(b.vars) && a.clos.submap_of(b.clos)
}

/// The origins name only references that the checker state `ss` holds.
pub open spec fn org_in(o: Org, ss: SState) -> bool {
    &&& forall|v: Var| #[trigger] o.vars.contains_key(v) ==> ss.vars.contains_key(v)
    &&& forall|c: CVar| #[trigger] o.clos.contains_key(c) ==> ss.clos.contains_key(c)
}

/// The origins `org` follow each edge of the CFG and name only references
/// that the checker states `ann` hold.
pub open spec fn org_flow(cfg: Cfg, ann: Seq<SState>, org: Seq<Org>) -> bool {
    &&& org.len() == cfg.len()
    &&& ann.len() == cfg.len()
    &&& forall|n: int| 0 <= n < cfg.len() ==> #[trigger] org_in(org[n], ann[n])
    &&& forall|n: int, j: int|
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() ==> #[trigger] org_sub(
            org[cfg[n].succs[j] as int],
            post_org(org[n], cfg[n].instr),
        )
}

/// **The body condition.** The origins follow the CFG (`org_flow`), and
/// each mutable target comes from a mutable parameter (`mut_ok`).
pub open spec fn body_ok(cfg: Cfg, ann: Seq<SState>, org: Seq<Org>, ps: Seq<(Ptr, bool)>) -> bool {
    &&& org_flow(cfg, ann, org)
    &&& forall|n: int| 0 <= n < cfg.len() ==> #[trigger] mut_ok(ps, ann[n], org[n], cfg[n].instr)
}

/// Pointer `p` with origin `x` is at or below that parameter.
pub open spec fn org_ptr_ok(h: Heap, ps: Seq<(Ptr, bool)>, x: Option<nat>, p: Ptr) -> bool {
    x is Some ==> x->0 < ps.len() && under(h, ps[x->0 as int].0.addr, p.addr)
}

/// Each pointer of `qs` is at or below the parameter that its origin names.
pub open spec fn org_ptrs_ok(h: Heap, ps: Seq<(Ptr, bool)>, xs: Seq<Option<nat>>, qs: Seq<(Ptr, bool)>) -> bool {
    &&& xs.len() == qs.len()
    &&& forall|k: int| 0 <= k < xs.len() ==> #[trigger] org_ptr_ok(h, ps, xs[k], qs[k].0)
}

/// The origins are true in state `s`.
pub open spec fn org_ok(s: DState, ps: Seq<(Ptr, bool)>, o: Org) -> bool {
    &&& forall|v: Var|
        #[trigger] o.vars.contains_key(v) ==> s.vars.contains_key(v) && org_ptr_ok(s.heap, ps, Some(o.vars[v]), s.vars[v])
    &&& forall|c: CVar|
        #[trigger] o.clos.contains_key(c) ==> s.clos.contains_key(c) && org_ptrs_ok(s.heap, ps, o.clos[c], s.clos[c])
}

/// The heap of `s` is a change of the heap of `s0` that keeps the frame of
/// the arguments `ps` (the parts of `callee_effect` other than `wf`).
pub open spec fn frame_ok(s0: DState, ps: Seq<(Ptr, bool)>, s: DState) -> bool {
    &&& s.locals == s0.locals
    &&& s.next_stamp >= s0.next_stamp
    &&& forall|a: Addr|
        #[trigger] s0.heap.contains_key(a) && !footprint(s0.heap, ps, a) ==> s.heap.contains_key(a) && s.heap[a]
            == s0.heap[a]
    &&& forall|m: Addr|
        #[trigger] is_mut_root(ps, m) && !below_mut(s0.heap, ps, m) ==> s0.heap.contains_key(m) && s.heap.contains_key(m)
            && s.heap[m].stamp == s0.heap[m].stamp && s.heap[m].ty == s0.heap[m].ty
    &&& forall|a: Addr|
        #[trigger] s.heap.contains_key(a) ==> s.heap[a].stamp >= s0.next_stamp || (s0.heap.contains_key(a)
            && s0.heap[a].stamp == s.heap[a].stamp && s0.heap[a].ty == s.heap[a].ty)
}

/// Each mutable pointer of `qs` is at or below a mutable parameter.
pub open spec fn muts_under(h: Heap, ps: Seq<(Ptr, bool)>, qs: Seq<(Ptr, bool)>) -> bool {
    forall|k: int|
        0 <= k < qs.len() && #[trigger] qs[k].1 ==> exists|j: int|
            0 <= j < ps.len() && ps[j].1 && #[trigger] under(h, ps[j].0.addr, qs[k].0.addr)
}

// ---------------------------------------------------------------------------
// The frame across one step
// ---------------------------------------------------------------------------

/// The owner of `a` in `h0` is outside the footprint, if `a` is not below a
/// mutable argument.
proof fn lemma_owner_outside(h0: Heap, ps: Seq<(Ptr, bool)>, b0: Addr, i0: int, a: Addr)
    requires
        owns(h0, b0, i0, a),
        !below_mut(h0, ps, a),
    ensures
        !footprint(h0, ps, b0),
{
    let st: Step = (h0[b0].kids[i0].0, i0 as nat);
    assert(kid_at(h0, b0, st) == Some(a));
    if is_mut_root(ps, b0) {
        let w = Seq::<Step>::empty().push(st);
        lemma_resolve_push(h0, b0, Seq::empty(), st);
        assert(resolve(h0, b0, w) == Some(a));
        assert(below(h0, b0, a));
        assert(below_mut(h0, ps, a));
    }
    if below_mut(h0, ps, b0) {
        let m = choose|m: Addr| is_mut_root(ps, m) && #[trigger] below(h0, m, b0);
        let q = choose|q: Route| q.len() > 0 && #[trigger] resolve(h0, m, q) == Some(b0);
        lemma_resolve_push(h0, m, q, st);
        assert(resolve(h0, m, q.push(st)) == Some(a));
        assert(below(h0, m, a));
        assert(below_mut(h0, ps, a));
    }
}

/// **Key lemma.** An allocation of the start heap that is not below a
/// mutable argument is not strictly below a mutable argument now: its owner
/// is outside the footprint, so it did not change, and ownership is unique.
pub proof fn lemma_not_below_now(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, p: Addr, t: Route, a: Addr)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        no_garbage(s0),
        is_mut_root(ps, p),
        t.len() > 0,
        resolve(s.heap, p, t) == Some(a),
        s0.heap.contains_key(a),
        !below_mut(s0.heap, ps, a),
    ensures
        false,
    decreases t.len(),
{
    let h0 = s0.heap;
    let b = lemma_resolve_owner(s.heap, p, t, a);
    let i = t.last().1 as int;
    if unowned(h0, a) {
        let x = choose|x: Local| #[trigger] s0.locals.contains_key(x) && s0.locals[x] == a;
        assert(s.locals.contains_key(x));
        assert(unowned(s.heap, s.locals[x]));
        assert(owns(s.heap, b, i, a));
    } else {
        let (b0, i0) = choose|b0: Addr, i0: int| #[trigger] owns(h0, b0, i0, a);
        assert(owns(h0, b0, i0, a));
        lemma_owner_outside(h0, ps, b0, i0, a);
        assert(h0.contains_key(b0));
        assert(s.heap.contains_key(b0) && s.heap[b0] == h0[b0]);
        assert(owns(s.heap, b0, i0, a));
        assert(owns(s.heap, b, i, a));
        assert(b == b0);
        let tp = t.drop_last();
        if tp.len() == 0 {
            assert(resolve(s.heap, p, tp) == Some(p));
            assert(b0 == p);
            assert(footprint(h0, ps, b0));
        } else {
            lemma_not_below_now(s0, ps, s, p, tp, b0);
        }
    }
}

/// An allocation of the start heap outside the footprint is not in the
/// footprint of a step whose mutable pointers are below mutable parameters.
proof fn lemma_fp_outside(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, qs: Seq<(Ptr, bool)>, a: Addr)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        no_garbage(s0),
        muts_under(s.heap, ps, qs),
        s0.heap.contains_key(a),
        !below_mut(s0.heap, ps, a),
        !is_mut_root(ps, a),
    ensures
        !footprint(s.heap, qs, a),
{
    if is_mut_root(qs, a) {
        let k = choose|k: int| 0 <= k < qs.len() && qs[k].1 && #[trigger] qs[k].0.addr == a;
        assert(qs[k].1);
        let j = choose|j: int| 0 <= j < ps.len() && ps[j].1 && #[trigger] under(s.heap, ps[j].0.addr, qs[k].0.addr);
        let t = choose|t: Route| #[trigger] resolve(s.heap, ps[j].0.addr, t) == Some(a);
        assert(is_mut_root(ps, ps[j].0.addr));
        if t.len() == 0 {
            assert(a == ps[j].0.addr);
        } else {
            lemma_not_below_now(s0, ps, s, ps[j].0.addr, t, a);
        }
    }
    if below_mut(s.heap, qs, a) {
        lemma_below_mut_step(s0, ps, s, qs, a);
    }
}

/// An allocation of the start heap that is not below a mutable argument is
/// not strictly below a mutable pointer of the step.
proof fn lemma_below_mut_step(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, qs: Seq<(Ptr, bool)>, a: Addr)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        no_garbage(s0),
        muts_under(s.heap, ps, qs),
        s0.heap.contains_key(a),
        !below_mut(s0.heap, ps, a),
    ensures
        !below_mut(s.heap, qs, a),
{
    if below_mut(s.heap, qs, a) {
        let m = choose|m: Addr| is_mut_root(qs, m) && #[trigger] below(s.heap, m, a);
        let q = choose|q: Route| q.len() > 0 && #[trigger] resolve(s.heap, m, q) == Some(a);
        let k = choose|k: int| 0 <= k < qs.len() && qs[k].1 && #[trigger] qs[k].0.addr == m;
        assert(qs[k].1);
        let j = choose|j: int| 0 <= j < ps.len() && ps[j].1 && #[trigger] under(s.heap, ps[j].0.addr, qs[k].0.addr);
        let t = choose|t: Route| #[trigger] resolve(s.heap, ps[j].0.addr, t) == Some(m);
        lemma_resolve_concat(s.heap, ps[j].0.addr, t, q, m);
        assert(is_mut_root(ps, ps[j].0.addr));
        lemma_not_below_now(s0, ps, s, ps[j].0.addr, t + q, a);
    }
}

/// The frame holds after a callee effect whose mutable pointers are below
/// mutable parameters.
pub proof fn lemma_call_frame(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, qs: Seq<(Ptr, bool)>, h2: Heap, n2: Stamp, s2: DState)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        no_garbage(s0),
        muts_under(s.heap, ps, qs),
        callee_effect(s, qs, h2, n2),
        s2.heap == h2,
        s2.next_stamp == n2,
        s2.locals == s.locals,
    ensures
        frame_ok(s0, ps, s2),
{
    let h0 = s0.heap;
    assert forall|a: Addr| #[trigger] h0.contains_key(a) && !footprint(h0, ps, a) implies h2.contains_key(a)
        && h2[a] == h0[a] by {
        lemma_fp_outside(s0, ps, s, qs, a);
    }
    assert forall|m: Addr| #[trigger] is_mut_root(ps, m) && !below_mut(h0, ps, m) implies h0.contains_key(m)
        && h2.contains_key(m) && h2[m].stamp == h0[m].stamp && h2[m].ty == h0[m].ty by {
        assert(s.heap.contains_key(m));
        assert(h0.contains_key(m));
        lemma_below_mut_step(s0, ps, s, qs, m);
    }
    assert forall|a: Addr| #[trigger] h2.contains_key(a) implies h2[a].stamp >= s0.next_stamp || (h0.contains_key(a)
        && h0[a].stamp == h2[a].stamp && h0[a].ty == h2[a].ty) by {
        if h2[a].stamp < s.next_stamp {
            assert(s.heap.contains_key(a));
        }
    }
}

/// The frame holds after a write through a pointer below a mutable parameter.
proof fn lemma_write_frame(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, src: Var, field: nat, val: int, s2: DState)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        no_garbage(s0),
        step(s, Instr::Write { src, field, val }, s2),
        exists|j: int| 0 <= j < ps.len() && ps[j].1 && #[trigger] under(s.heap, ps[j].0.addr, s.vars[src].addr),
    ensures
        frame_ok(s0, ps, s2),
{
    let h0 = s0.heap;
    let a = s.vars[src].addr;
    let j = choose|j: int| 0 <= j < ps.len() && ps[j].1 && #[trigger] under(s.heap, ps[j].0.addr, s.vars[src].addr);
    assert(is_mut_root(ps, ps[j].0.addr));
    assert forall|b: Addr| #[trigger] h0.contains_key(b) && !footprint(h0, ps, b) implies s2.heap.contains_key(b)
        && s2.heap[b] == h0[b] by {
        if b == a {
            let t = choose|t: Route| #[trigger] resolve(s.heap, ps[j].0.addr, t) == Some(a);
            if t.len() > 0 {
                lemma_not_below_now(s0, ps, s, ps[j].0.addr, t, a);
            }
        }
    }
    assert forall|m: Addr| #[trigger] is_mut_root(ps, m) && !below_mut(h0, ps, m) implies h0.contains_key(m)
        && s2.heap.contains_key(m) && s2.heap[m].stamp == h0[m].stamp && s2.heap[m].ty == h0[m].ty by {
        assert(s.heap.contains_key(m));
    }
    assert forall|b: Addr| #[trigger] s2.heap.contains_key(b) implies s2.heap[b].stamp >= s0.next_stamp || (h0.contains_key(b)
        && h0[b].stamp == s2.heap[b].stamp && h0[b].ty == s2.heap[b].ty) by {
        assert(s.heap.contains_key(b));
    }
}

// ---------------------------------------------------------------------------
// The origins across one step
// ---------------------------------------------------------------------------

/// `under` survives a callee effect when the end is not below a mutable pointer.
proof fn lemma_under_survives(s: DState, qs: Seq<(Ptr, bool)>, h2: Heap, n2: Stamp, p: Addr, c: Addr)
    requires
        callee_effect(s, qs, h2, n2),
        under(s.heap, p, c),
        !below_mut(s.heap, qs, c),
    ensures
        under(h2, p, c),
{
    let t = choose|t: Route| #[trigger] resolve(s.heap, p, t) == Some(c);
    lemma_route_preserved(s, qs, h2, n2, p, t, c);
}

/// The origins of the arguments of a call are true.
proof fn lemma_arg_orgs(s: DState, ps: Seq<(Ptr, bool)>, o: Org, args: Seq<(Var, bool)>)
    requires
        org_ok(s, ps, o),
    ensures
        org_ptrs_ok(s.heap, ps, arg_orgs(o, args), arg_ptrs(s, args)),
{
    let xs = arg_orgs(o, args);
    let qs = arg_ptrs(s, args);
    assert forall|k: int| 0 <= k < xs.len() implies #[trigger] org_ptr_ok(s.heap, ps, xs[k], qs[k].0) by {
        if o.vars.contains_key(args[k].0) {
            assert(org_ptr_ok(s.heap, ps, Some(o.vars[args[k].0]), s.vars[args[k].0]));
        }
    }
}

/// The origins of the arguments of an invoke are true.
proof fn lemma_invoke_orgs(s: DState, ps: Seq<(Ptr, bool)>, o: Org, clo: CVar, args: Seq<(Var, bool)>)
    requires
        org_ok(s, ps, o),
        o.clos.contains_key(clo),
    ensures
        org_ptrs_ok(s.heap, ps, invoke_orgs(o, clo, args), invoke_ptrs(s, clo, args)),
{
    lemma_arg_orgs(s, ps, o, args);
    let x1 = arg_orgs(o, args);
    let q1 = arg_ptrs(s, args);
    let x2 = o.clos[clo];
    let q2 = s.clos[clo];
    assert(org_ptrs_ok(s.heap, ps, x2, q2));
    let xs = x1 + x2;
    let qs = q1 + q2;
    assert forall|k: int| 0 <= k < xs.len() implies #[trigger] org_ptr_ok(s.heap, ps, xs[k], qs[k].0) by {
        if k < x1.len() {
            assert(xs[k] == x1[k] && qs[k] == q1[k]);
        } else {
            assert(xs[k] == x2[k - x1.len()] && qs[k] == q2[k - x1.len()]);
        }
    }
}

/// Mutable pointers with mutable origins are below mutable parameters.
proof fn lemma_muts_under(s: DState, ps: Seq<(Ptr, bool)>, gs: Seq<(Group, bool)>, xs: Seq<Option<nat>>, qs: Seq<(Ptr, bool)>)
    requires
        args_ok(s, gs, qs),
        muts_from(ps, gs, xs),
        org_ptrs_ok(s.heap, ps, xs, qs),
    ensures
        muts_under(s.heap, ps, qs),
{
    assert forall|k: int| 0 <= k < qs.len() && #[trigger] qs[k].1 implies exists|j: int|
        0 <= j < ps.len() && ps[j].1 && #[trigger] under(s.heap, ps[j].0.addr, qs[k].0.addr) by {
        assert(gs[k].1 == qs[k].1);
        assert(mut_org(ps, xs[k]));
        assert(org_ptr_ok(s.heap, ps, xs[k], qs[k].0));
        let j = xs[k]->0 as int;
        assert(0 <= j < ps.len() && ps[j].1 && under(s.heap, ps[j].0.addr, qs[k].0.addr));
    }
}

/// The origins after a call. A variable of the new origins is the result
/// of the call (below the argument it comes from), or a variable whose group
/// the call does not kill (its route from its parameter survives). A closure
/// value of the new origins is one that the call does not kill.
proof fn lemma_call_orgs(
    s: DState,
    ss: SState,
    ps: Seq<(Ptr, bool)>,
    o: Org,
    gs: Seq<(Group, bool)>,
    xs: Seq<Option<nat>>,
    qs: Seq<(Ptr, bool)>,
    s1: DState,
    ret: Option<Ret>,
    s2: DState,
    o2: Org,
)
    requires
        inv(s, ss),
        org_ok(s, ps, o),
        args_ok(s, gs, qs),
        org_ptrs_ok(s.heap, ps, xs, qs),
        ret_ok(gs, ret),
        s1.heap == s.heap,
        s1.locals == s.locals,
        s1.vars == s.vars,
        call_step(s1, qs, ret, s2),
        forall|v: Var|
            #[trigger] o2.vars.contains_key(v) ==> (ret is Some && v == ret->0.dst && ret_org(xs, ret->0) == Some(
                o2.vars[v],
            )) || (o.vars.contains_key(v) && o2.vars[v] == o.vars[v] && ss.vars.contains_key(v) && !killed(
                gs,
                ss.vars[v],
            ) && (ret is Some ==> v != ret->0.dst)),
        forall|c: CVar|
            #[trigger] o2.clos.contains_key(c) ==> o.clos.contains_key(c) && o2.clos[c] == o.clos[c]
                && s1.clos.contains_key(c) && s1.clos[c] == s.clos[c] && ss.clos.contains_key(c) && !caps_killed(
                gs,
                ss.clos[c],
            ),
    ensures
        org_ok(s2, ps, o2),
{
    let (h2, n2) = choose|h2: Heap, n2: Stamp|
        #[trigger] callee_effect(s1, qs, h2, n2) && call_result(s1, qs, ret, h2, n2, s2);
    assert(callee_effect(s1, qs, h2, n2));
    assert(s2.heap == h2);
    assert(s2.clos == s1.clos);
    assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
        s2.heap,
        ps,
        Some(o2.vars[v]),
        s2.vars[v],
    ) by {
        if ret is Some && v == ret->0.dst && ret_org(xs, ret->0) == Some(o2.vars[v]) {
            let r = ret->0;
            let k = r.arg as int;
            assert(r.arg < xs.len());
            assert(org_ptr_ok(s.heap, ps, xs[k], qs[k].0));
            assert(ptr_ok(s, gs[k].0, qs[k].0));
            let pj = ps[o2.vars[v] as int].0.addr;
            lemma_ptr_not_below(s, gs, qs, gs[k].0, qs[k].0);
            lemma_under_survives(s1, qs, h2, n2, pj, qs[k].0.addr);
            let route = choose|route: Route|
                {
                    let res = #[trigger] resolve(h2, qs[r.arg as int].0.addr, route);
                    &&& labels(route) == r.path
                    &&& res is Some
                    &&& h2.contains_key(res->0)
                    &&& s2 == DState { heap: h2, vars: s1.vars.insert(r.dst, ptr_to(h2, res->0)), next_stamp: n2, ..s1 }
                };
            let res = resolve(h2, qs[k].0.addr, route)->0;
            let t = choose|t: Route| #[trigger] resolve(h2, pj, t) == Some(qs[k].0.addr);
            lemma_resolve_concat(h2, pj, t, route, qs[k].0.addr);
            assert(resolve(h2, pj, t + route) == Some(res));
            assert(s2.vars[v].addr == res);
        } else {
            assert(ref_ok(s, ss.vars[v], v));
            assert(org_ptr_ok(s.heap, ps, Some(o.vars[v]), s.vars[v]));
            lemma_ptr_not_below(s, gs, qs, ss.vars[v], s.vars[v]);
            lemma_under_survives(s1, qs, h2, n2, ps[o.vars[v] as int].0.addr, s.vars[v].addr);
            assert(s2.vars.contains_key(v) && s2.vars[v] == s.vars[v]);
        }
    }
    assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
        s2.heap,
        ps,
        o2.clos[c],
        s2.clos[c],
    ) by {
        let cg = ss.clos[c];
        let cp = s.clos[c];
        assert(args_ok(s, cg, cp));
        assert(org_ptrs_ok(s.heap, ps, o.clos[c], cp));
        assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(h2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
            assert(org_ptr_ok(s.heap, ps, o.clos[c][j], cp[j].0));
            assert(ptr_ok(s, cg[j].0, cp[j].0));
            if !killed(gs, cg[j].0) {
                if o.clos[c][j] is Some {
                    lemma_ptr_not_below(s, gs, qs, cg[j].0, cp[j].0);
                    lemma_under_survives(s1, qs, h2, n2, ps[o.clos[c][j]->0 as int].0.addr, cp[j].0.addr);
                }
            } else {
                assert(caps_killed(gs, cg));
            }
        }
    }
}

/// The origins after one accepted step.
pub proof fn lemma_step_orgs(s: DState, ss: SState, ps: Seq<(Ptr, bool)>, o: Org, i: Instr, s2: DState, o2: Org)
    requires
        inv(s, ss),
        instr_ok(ss, i),
        step(s, i, s2),
        org_ok(s, ps, o),
        org_in(o, ss),
        org_sub(o2, post_org(o, i)),
        org_in(o2, post(ss, i)),
    ensures
        org_ok(s2, ps, o2),
{
    let po = post_org(o, i);
    let ss2 = post(ss, i);
    match i {
        Instr::Borrow { dst, x } => {
            assert(po.vars == o.vars.remove(dst));
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2.heap, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(o2.vars.dom().contains(v));
                assert(po.vars.dom().contains(v));
                assert(v != dst);
                assert(o.vars.contains_key(v) && po.vars[v] == o.vars[v]);
                assert(org_ptr_ok(s.heap, ps, Some(o.vars[v]), s.vars[v]));
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2.heap, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
            }
        },
        Instr::Child { dst, src, label } => {
            let idx = choose|idx: nat|
                {
                    let res = #[trigger] kid_at(s.heap, s.vars[src].addr, (label, idx));
                    res is Some && s2 == DState { vars: s.vars.insert(dst, ptr_to(s.heap, res->0)), ..s }
                };
            let st: Step = (label, idx);
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2.heap, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                if v == dst {
                    assert(o.vars.contains_key(src) && o2.vars[v] == o.vars[src]);
                    assert(org_ptr_ok(s.heap, ps, Some(o.vars[src]), s.vars[src]));
                    let pj = ps[o.vars[src] as int].0.addr;
                    let t = choose|t: Route| #[trigger] resolve(s.heap, pj, t) == Some(s.vars[src].addr);
                    lemma_resolve_push(s.heap, pj, t, st);
                    assert(resolve(s.heap, pj, t.push(st)) == Some(s2.vars[dst].addr));
                } else {
                    assert(org_ptr_ok(s.heap, ps, Some(o.vars[v]), s.vars[v]));
                }
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2.heap, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
            }
        },
        Instr::Copy { dst, src } => {
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2.heap, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                if v == dst {
                    assert(o.vars.contains_key(src) && o2.vars[v] == o.vars[src]);
                    assert(org_ptr_ok(s.heap, ps, Some(o.vars[src]), s.vars[src]));
                } else {
                    assert(org_ptr_ok(s.heap, ps, Some(o.vars[v]), s.vars[v]));
                }
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2.heap, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
            }
        },
        Instr::Read { .. } => {
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2.heap, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2.heap, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
            }
        },
        Instr::Write { .. } => {
            let h = s.heap;
            let h2 = s2.heap;
            assert(h2.dom() =~= h.dom());
            assert forall|b: Addr| #[trigger] h.contains_key(b) implies h2[b].kids == h[b].kids by {}
            assert forall|a: Addr, c: Addr| #[trigger] under(h, a, c) implies under(h2, a, c) by {
                let t = choose|t: Route| #[trigger] resolve(h, a, t) == Some(c);
                lemma_resolve_same_kids(h, h2, a, t);
            }
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2.heap, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                assert(org_ptr_ok(s.heap, ps, Some(o.vars[v]), s.vars[v]));
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2.heap, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
                assert(org_ptrs_ok(s.heap, ps, o.clos[c], s.clos[c]));
                assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(h2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
                    assert(org_ptr_ok(h, ps, o.clos[c][j], s.clos[c][j].0));
                }
            }
        },
        Instr::MkClosure { clo, caps } => {
            lemma_arg_orgs(s, ps, o, caps);
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2.heap, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                assert(org_ptr_ok(s.heap, ps, Some(o.vars[v]), s.vars[v]));
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2.heap, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
                if c != clo {
                    assert(org_ptrs_ok(s.heap, ps, o.clos[c], s.clos[c]));
                }
            }
        },
        Instr::Call { args, ret } => {
            let gs = arg_groups(ss, args);
            let qs = arg_ptrs(s, args);
            let xs = arg_orgs(o, args);
            lemma_args_ok_vars(s, ss, args);
            lemma_arg_orgs(s, ps, o, args);
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies (ret is Some && v == ret->0.dst && ret_org(
                xs, ret->0) == Some(o2.vars[v])) || (o.vars.contains_key(v) && o2.vars[v] == o.vars[v]
                && ss.vars.contains_key(v) && !killed(gs, ss.vars[v]) && (ret is Some ==> v != ret->0.dst)) by {
                assert(po.vars.contains_key(v));
                assert(ss2.vars.contains_key(v));
                if !(ret is Some && v == ret->0.dst) {
                    assert(o.vars.contains_key(v));
                    assert(ss.vars.contains_key(v));
                    assert(survivors(ss, gs).dom().contains(v));
                }
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies o.clos.contains_key(c) && o2.clos[c] == o.clos[c]
                && s.clos.contains_key(c) && s.clos[c] == s.clos[c] && ss.clos.contains_key(c) && !caps_killed(gs, ss.clos[c]) by {
                assert(po.clos.contains_key(c));
                assert(ss2.clos.contains_key(c));
                assert(clos_survivors(ss, gs).dom().contains(c));
                assert(org_ptrs_ok(s.heap, ps, o.clos[c], s.clos[c]));
            }
            lemma_call_orgs(s, ss, ps, o, gs, xs, qs, s, ret, s2, o2);
        },
        Instr::Invoke { clo, args, ret, once } => {
            let gs = invoke_groups(ss, clo, args);
            let qs = invoke_ptrs(s, clo, args);
            let xs0 = invoke_orgs(o, clo, args);
            lemma_args_ok_vars(s, ss, args);
            lemma_args_ok_concat(s, arg_groups(ss, args), arg_ptrs(s, args), ss.clos[clo], s.clos[clo]);
            lemma_arg_orgs(s, ps, o, args);
            // The origins of the arguments as the call sees them: unknown
            // captures if the origins have no entry for `clo`.
            let xs = if o.clos.contains_key(clo) {
                xs0
            } else {
                arg_orgs(o, args) + Seq::new(s.clos[clo].len(), |j: int| None::<nat>)
            };
            if o.clos.contains_key(clo) {
                lemma_invoke_orgs(s, ps, o, clo, args);
            } else {
                let x1 = arg_orgs(o, args);
                let q1 = arg_ptrs(s, args);
                assert forall|k: int| 0 <= k < xs.len() implies #[trigger] org_ptr_ok(s.heap, ps, xs[k], qs[k].0) by {
                    if k < x1.len() {
                        assert(xs[k] == x1[k] && qs[k] == q1[k]);
                    }
                }
            }
            assert(forall|r: Ret| #[trigger] ret_org(xs, r) is Some ==> ret_org(xs, r) == ret_org(xs0, r)) by {
                assert forall|r: Ret| #[trigger] ret_org(xs, r) is Some implies ret_org(xs, r) == ret_org(xs0, r) by {
                    if !o.clos.contains_key(clo) {
                        assert(r.arg < arg_orgs(o, args).len());
                        assert(xs[r.arg as int] == arg_orgs(o, args)[r.arg as int]);
                    }
                }
            }
            let s1 = consume(s, clo, once);
            let o1 = if once { Org { clos: o.clos.remove(clo), ..o } } else { o };
            let ss1 = consume_s(ss, clo, once);
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies (ret is Some && v == ret->0.dst && ret_org(
                xs, ret->0) == Some(o2.vars[v])) || (o.vars.contains_key(v) && o2.vars[v] == o.vars[v]
                && ss.vars.contains_key(v) && !killed(gs, ss.vars[v]) && (ret is Some ==> v != ret->0.dst)) by {
                assert(po.vars.contains_key(v));
                assert(ss2.vars.contains_key(v));
                if !(ret is Some && v == ret->0.dst) {
                    assert(o.vars.contains_key(v));
                    assert(ss1.vars.contains_key(v));
                    assert(survivors(ss1, gs).dom().contains(v));
                } else {
                    assert(ret_org(xs0, ret->0) == Some(o2.vars[v]));
                    if !o.clos.contains_key(clo) {
                        assert(ret->0.arg < arg_orgs(o, args).len());
                        assert(xs[ret->0.arg as int] == arg_orgs(o, args)[ret->0.arg as int]);
                    }
                }
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies o.clos.contains_key(c) && o2.clos[c] == o.clos[c]
                && s1.clos.contains_key(c) && s1.clos[c] == s.clos[c] && ss.clos.contains_key(c) && !caps_killed(gs, ss.clos[c]) by {
                assert(po.clos.contains_key(c));
                assert(o1.clos.contains_key(c));
                assert(ss2.clos.contains_key(c));
                assert(clos_survivors(ss1, gs).dom().contains(c));
                assert(org_ptrs_ok(s.heap, ps, o.clos[c], s.clos[c]));
                if once {
                    assert(c != clo);
                }
            }
            lemma_call_orgs(s, ss, ps, o, gs, xs, qs, s1, ret, s2, o2);
        },
    }
}

/// The frame after an accepted call.
proof fn lemma_call_step_frame(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, ss: SState, o: Org, args: Seq<(Var, bool)>, ret: Option<Ret>, s2: DState)
    requires
        frame_ok(s0, ps, s),
        inv(s, ss),
        no_garbage(s0),
        instr_ok(ss, Instr::Call { args, ret }),
        step(s, Instr::Call { args, ret }, s2),
        org_ok(s, ps, o),
        mut_ok(ps, ss, o, Instr::Call { args, ret }),
    ensures
        frame_ok(s0, ps, s2),
{
    let gs = arg_groups(ss, args);
    let qs = arg_ptrs(s, args);
    lemma_args_ok_vars(s, ss, args);
    lemma_arg_orgs(s, ps, o, args);
    lemma_muts_under(s, ps, gs, arg_orgs(o, args), qs);
    let (h2, n2) = choose|h2: Heap, n2: Stamp|
        #[trigger] callee_effect(s, qs, h2, n2) && call_result(s, qs, ret, h2, n2, s2);
    lemma_call_frame(s0, ps, s, qs, h2, n2, s2);
}

/// The frame after an accepted invoke.
proof fn lemma_invoke_step_frame(
    s0: DState,
    ps: Seq<(Ptr, bool)>,
    s: DState,
    ss: SState,
    o: Org,
    clo: CVar,
    args: Seq<(Var, bool)>,
    ret: Option<Ret>,
    once: bool,
    s2: DState,
)
    requires
        frame_ok(s0, ps, s),
        inv(s, ss),
        no_garbage(s0),
        instr_ok(ss, Instr::Invoke { clo, args, ret, once }),
        step(s, Instr::Invoke { clo, args, ret, once }, s2),
        org_ok(s, ps, o),
        mut_ok(ps, ss, o, Instr::Invoke { clo, args, ret, once }),
    ensures
        frame_ok(s0, ps, s2),
{
    let gs = invoke_groups(ss, clo, args);
    let qs = invoke_ptrs(s, clo, args);
    lemma_args_ok_vars(s, ss, args);
    lemma_args_ok_concat(s, arg_groups(ss, args), arg_ptrs(s, args), ss.clos[clo], s.clos[clo]);
    let xs = invoke_orgs(o, clo, args);
    if o.clos.contains_key(clo) {
        lemma_invoke_orgs(s, ps, o, clo, args);
    } else {
        lemma_arg_orgs(s, ps, o, args);
    }
    lemma_muts_under(s, ps, gs, xs, qs);
    let s1 = consume(s, clo, once);
    assert(s1.heap == s.heap && s1.locals == s.locals && s1.next_stamp == s.next_stamp);
    let (h2, n2) = choose|h2: Heap, n2: Stamp|
        #[trigger] callee_effect(s1, qs, h2, n2) && call_result(s1, qs, ret, h2, n2, s2);
    assert(wf(s1));
    lemma_call_frame(s0, ps, s1, qs, h2, n2, s2);
}

/// The frame after one accepted step whose mutable target comes from a
/// mutable parameter.
pub proof fn lemma_step_frame(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, ss: SState, o: Org, i: Instr, s2: DState)
    requires
        frame_ok(s0, ps, s),
        inv(s, ss),
        no_garbage(s0),
        instr_ok(ss, i),
        step(s, i, s2),
        org_ok(s, ps, o),
        mut_ok(ps, ss, o, i),
    ensures
        frame_ok(s0, ps, s2),
{
    match i {
        Instr::Write { src, field, val } => {
            let x = org_of(o, src);
            assert(o.vars.contains_key(src));
            assert(org_ptr_ok(s.heap, ps, Some(o.vars[src]), s.vars[src]));
            let j = x->0 as int;
            assert(0 <= j < ps.len() && ps[j].1 && under(s.heap, ps[j].0.addr, s.vars[src].addr));
            lemma_write_frame(s0, ps, s, src, field, val, s2);
        },
        Instr::Call { args, ret } => {
            lemma_call_step_frame(s0, ps, s, ss, o, args, ret, s2);
        },
        Instr::Invoke { clo, args, ret, once } => {
            lemma_invoke_step_frame(s0, ps, s, ss, o, clo, args, ret, once, s2);
        },
        Instr::Borrow { .. } => {},
        Instr::Child { .. } => {},
        Instr::Copy { .. } => {},
        Instr::Read { .. } => {},
        Instr::MkClosure { .. } => {},
    }
}

// ---------------------------------------------------------------------------
// The main theorem
// ---------------------------------------------------------------------------

/// The premises of the main theorem.
pub open spec fn modular_pre(
    cfg: Cfg,
    ss0: SState,
    ann: Seq<SState>,
    org: Seq<Org>,
    ps: Seq<(Ptr, bool)>,
    path: Seq<nat>,
    trace: Seq<DState>,
) -> bool {
    &&& inv(trace[0], ss0)
    &&& no_garbage(trace[0])
    &&& params_live(trace[0], ps)
    &&& cfg_check(cfg, ss0, ann)
    &&& body_ok(cfg, ann, org, ps)
    &&& org_ok(trace[0], ps, org[0])
    &&& is_cfg_trace(cfg, path, trace)
}

/// The frame and the origins hold at each point of the run.
pub proof fn lemma_modular_along(
    cfg: Cfg,
    ss0: SState,
    ann: Seq<SState>,
    org: Seq<Org>,
    ps: Seq<(Ptr, bool)>,
    path: Seq<nat>,
    trace: Seq<DState>,
    k: nat,
)
    requires
        modular_pre(cfg, ss0, ann, org, ps, path, trace),
        k < trace.len(),
    ensures
        frame_ok(trace[0], ps, trace[k as int]),
        org_ok(trace[k as int], ps, org[path[k as int] as int]),
    decreases k,
{
    let s0 = trace[0];
    if k == 0 {
        assert forall|m: Addr| #[trigger] is_mut_root(ps, m) && !below_mut(s0.heap, ps, m) implies s0.heap.contains_key(m)
            && s0.heap.contains_key(m) && s0.heap[m].stamp == s0.heap[m].stamp && s0.heap[m].ty == s0.heap[m].ty by {
            let j = choose|j: int| 0 <= j < ps.len() && ps[j].1 && #[trigger] ps[j].0.addr == m;
            assert(live(s0, ps[j].0));
        }
    } else {
        let km = (k - 1) as int;
        lemma_modular_along(cfg, ss0, ann, org, ps, path, trace, km as nat);
        lemma_cfg_inv_along(cfg, ss0, ann, path, trace, km as nat);
        let n = path[km] as int;
        assert(path[km] < cfg.len());
        let i = cfg[n].instr;
        assert(instr_ok(ann[n], i));
        assert(step(trace[km], i, trace[km + 1]));
        assert(org_in(org[n], ann[n]));
        assert(mut_ok(ps, ann[n], org[n], i));
        lemma_step_frame(s0, ps, trace[km], ann[n], org[n], i, trace[km + 1]);
        assert(cfg[n].succs.contains(path[km + 1]));
        let j = choose|j: int| 0 <= j < cfg[n].succs.len() && cfg[n].succs[j] == path[km + 1];
        let m = path[k as int] as int;
        assert(org_sub(org[cfg[n].succs[j] as int], post_org(org[n], i)));
        assert(sub_state(ann[cfg[n].succs[j] as int], post(ann[n], i)));
        assert(org_in(org[m], ann[m]));
        assert(org_in(org[m], post(ann[n], i))) by {
            assert forall|v: Var| #[trigger] org[m].vars.contains_key(v) implies post(ann[n], i).vars.contains_key(v) by {
                assert(ann[m].vars.dom().contains(v));
            }
            assert forall|c: CVar| #[trigger] org[m].clos.contains_key(c) implies post(ann[n], i).clos.contains_key(c) by {
                assert(ann[m].clos.dom().contains(c));
            }
        }
        lemma_step_orgs(trace[km], ann[n], ps, org[n], i, trace[km + 1], org[m]);
    }
}

/// **Gap 4: modular soundness.** A body that `cfg_check` accepts, and whose
/// mutable targets come from the parameters that `ps` flags `is_mut`
/// (`body_ok`), changes the heap of the caller only as `callee_effect` allows,
/// at each point of each run. So each B-theorem that models this call as
/// `callee_effect` covers the body too.
pub proof fn modular_soundness(
    cfg: Cfg,
    ss0: SState,
    ann: Seq<SState>,
    org: Seq<Org>,
    ps: Seq<(Ptr, bool)>,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        inv(trace[0], ss0),
        no_garbage(trace[0]),
        params_live(trace[0], ps),
        cfg_check(cfg, ss0, ann),
        body_ok(cfg, ann, org, ps),
        org_ok(trace[0], ps, org[0]),
        is_cfg_trace(cfg, path, trace),
    ensures
        forall|k: int|
            0 <= k < trace.len() ==> #[trigger] callee_effect(trace[0], ps, trace[k].heap, trace[k].next_stamp),
{
    assert forall|k: int| 0 <= k < trace.len() implies #[trigger] callee_effect(
        trace[0],
        ps,
        trace[k].heap,
        trace[k].next_stamp,
    ) by {
        lemma_modular_along(cfg, ss0, ann, org, ps, path, trace, k as nat);
        lemma_cfg_inv_along(cfg, ss0, ann, path, trace, k as nat);
        let s0 = trace[0];
        let s2 = DState { heap: trace[k].heap, next_stamp: trace[k].next_stamp, ..s0 };
        assert(wf(trace[k]));
        assert(s2.locals == trace[k].locals);
        assert(wf(s2));
    }
}

} // verus!
