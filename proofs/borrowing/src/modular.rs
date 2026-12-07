//! # Gap 4: the callee effect of a checked body
//!
//! Each theorem of the model treats a callee as `callee_effect`: any new heap
//! that keeps the ownership forest and changes only what the mutable arguments
//! own. This file proves that a real body gives such an effect.
//!
//! The body is a CFG that `cfg_check` accepts. It runs in the state of the
//! caller, with the argument pointers `ps` of the call. It can have its own
//! locals (B1+ `Alloc` and `Free`): a local that the body allocates is a new
//! allocation, so a change below it is not a change of the caller.
//!
//! The body has a second static annotation, the *origins* (`Org`). For each
//! reference variable (and each captured reference of a closure value), the
//! origin is the parameter that it comes from (`Src::Param`) or an own local
//! of the body (`Src::Own`). `own` is the set of the own locals at the node.
//! A `Borrow` of a local of the caller gives no origin (that local is a
//! global of the callee). `body_ok` requires that the origins follow the
//! instructions on each edge, and that each mutable target comes from a
//! parameter that `ps` flags `is_mut` or from an own local: the source of a
//! `Write`, a mutable argument of a `Call`, an `Invoke` or a `CallClo`. A
//! `Free` frees only an own local.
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
//!
//! A returned reference gets the origin of its argument only in the plain
//! form (`up` 0). The `in` form (ADR 0005) starts above the argument, so it
//! gets no origin, and the body cannot change the heap through it.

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

/// The origin of a reference: a parameter of the body, or an own local.
pub enum Src {
    Param(nat),
    Own(Local),
}

/// The origins of the body at one node: the origin of each reference
/// variable, and of each captured reference of each closure value (`None`:
/// no origin), and the own locals of the body.
pub struct Org {
    pub vars: Map<Var, Src>,
    pub clos: Map<CVar, Seq<Option<Src>>>,
    pub own: Set<Local>,
}

/// The origin of variable `v`.
pub open spec fn org_of(o: Org, v: Var) -> Option<Src> {
    if o.vars.contains_key(v) {
        Some(o.vars[v])
    } else {
        None
    }
}

/// The origins of the arguments of a call.
pub open spec fn arg_orgs(o: Org, args: Seq<(Var, bool)>) -> Seq<Option<Src>> {
    Seq::new(args.len(), |k: int| org_of(o, args[k].0))
}

/// The origins of the arguments of an invoke: explicit, then captured.
pub open spec fn invoke_orgs(o: Org, clo: CVar, args: Seq<(Var, bool)>) -> Seq<Option<Src>> {
    if o.clos.contains_key(clo) {
        arg_orgs(o, args) + o.clos[clo]
    } else {
        arg_orgs(o, args)
    }
}

/// The origins of the arguments of a call with closure arguments:
/// explicit, then the captured origins of each closure value.
pub open spec fn hcall_orgs(o: Org, args: Seq<(Var, bool)>, cs: Seq<CVar>) -> Seq<Option<Src>> {
    arg_orgs(o, args) + cat_clos(o.clos, cs)
}

/// Variable `dst` gets the origin `x`.
pub open spec fn set_org(o: Org, dst: Var, x: Option<Src>) -> Org {
    match x {
        Some(j) => Org { vars: o.vars.insert(dst, j), ..o },
        None => Org { vars: o.vars.remove(dst), ..o },
    }
}

/// The origin of a returned reference: the origin of the argument it comes
/// from, in the plain form only (`up` 0).
pub open spec fn ret_org(xs: Seq<Option<Src>>, r: Ret) -> Option<Src> {
    if r.arg < xs.len() && r.up == 0 {
        xs[r.arg as int]
    } else {
        None
    }
}

/// The origin of a borrow of local `x`: `x` if it is an own local.
pub open spec fn borrow_org(o: Org, x: Local) -> Option<Src> {
    if o.own.contains(x) {
        Some(Src::Own(x))
    } else {
        None
    }
}

/// The origins after a free of `x`: no origin names `x`.
pub open spec fn free_org(o: Org, x: Local) -> Org {
    Org {
        vars: Map::new(o.vars.dom().filter(|v: Var| o.vars[v] != Src::Own(x)), |v: Var| o.vars[v]),
        clos: Map::new(
            o.clos.dom().filter(
                |c: CVar| forall|j: int| 0 <= j < o.clos[c].len() ==> #[trigger] o.clos[c][j] != Some(Src::Own(x)),
            ),
            |c: CVar| o.clos[c],
        ),
        own: o.own.remove(x),
    }
}

/// The origins after instruction `i`.
pub open spec fn post_org(o: Org, i: Instr) -> Org {
    match i {
        Instr::Borrow { dst, x } => set_org(o, dst, borrow_org(o, x)),
        Instr::Child { dst, src, .. } => set_org(o, dst, org_of(o, src)),
        Instr::Copy { dst, src } => set_org(o, dst, org_of(o, src)),
        Instr::Load { dst, held, .. } => set_org(o, dst, org_of(o, held)),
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
        Instr::Alloc { x } => Org { own: o.own.insert(x), ..o },
        Instr::Free { x } => free_org(o, x),
        Instr::CopyClo { cdst, csrc } => Org {
            clos: if o.clos.contains_key(csrc) {
                o.clos.insert(cdst, o.clos[csrc])
            } else {
                o.clos.remove(cdst)
            },
            ..o
        },
        Instr::JoinClo { cdst, cs } => Org { clos: join_clos(o.clos, cdst, cs), ..o },
        Instr::CallClo { args, ret, .. } => match ret {
            None => o,
            Some(r) => set_org(o, r.dst, ret_org(arg_orgs(o, args), r)),
        },
        Instr::BorrowPath { dst, x, .. } => set_org(o, dst, borrow_org(o, x)),
    }
}

/// Origin `x` is a parameter that `ps` flags `is_mut`, or an own local.
pub open spec fn mut_src(ps: Seq<(Ptr, bool)>, own: Set<Local>, x: Option<Src>) -> bool {
    match x {
        Some(Src::Param(j)) => j < ps.len() && ps[j as int].1,
        Some(Src::Own(l)) => own.contains(l),
        None => false,
    }
}

/// Each mutable entry of the modes `ms` has a mutable origin in `xs`.
pub open spec fn muts_from(ps: Seq<(Ptr, bool)>, own: Set<Local>, ms: Seq<(Group, bool)>, xs: Seq<Option<Src>>) -> bool {
    &&& xs.len() == ms.len()
    &&& forall|k: int| 0 <= k < ms.len() && #[trigger] ms[k].1 ==> mut_src(ps, own, xs[k])
}

/// The mutable target of instruction `i` comes from a mutable parameter or
/// an own local, and a free frees an own local.
pub open spec fn mut_ok(ps: Seq<(Ptr, bool)>, ss: SState, o: Org, i: Instr) -> bool {
    match i {
        Instr::Write { src, .. } => mut_src(ps, o.own, org_of(o, src)),
        Instr::Call { args, .. } => muts_from(ps, o.own, arg_groups(ss, args), arg_orgs(o, args)),
        Instr::Invoke { clo, args, .. } => muts_from(ps, o.own, invoke_groups(ss, clo, args), invoke_orgs(o, clo, args)),
        Instr::CallClo { args, clos, .. } => {
            &&& forall|j: int| 0 <= j < clos.len() ==> o.clos.contains_key(#[trigger] clos[j])
            &&& muts_from(ps, o.own, hcall_groups(ss, args, clos), hcall_orgs(o, args, clos))
        },
        Instr::Free { x } => o.own.contains(x),
        _ => true,
    }
}

/// `a` keeps some of the origins and own locals of `b`.
pub open spec fn org_sub(a: Org, b: Org) -> bool {
    &&& a.vars.submap_of(b.vars)
    &&& a.clos.submap_of(b.clos)
    &&& a.own.subset_of(b.own)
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

/// **The body condition.** The body owns no local at the entry, the origins
/// follow the CFG (`org_flow`), and each mutable target comes from a
/// mutable parameter or an own local (`mut_ok`).
pub open spec fn body_ok(cfg: Cfg, ann: Seq<SState>, org: Seq<Org>, ps: Seq<(Ptr, bool)>) -> bool {
    &&& org_flow(cfg, ann, org)
    &&& org[0].own == Set::<Local>::empty()
    &&& forall|n: int| 0 <= n < cfg.len() ==> #[trigger] mut_ok(ps, ann[n], org[n], cfg[n].instr)
}

/// The allocation that origin `x` names in state `s`.
pub open spec fn anchor(s: DState, ps: Seq<(Ptr, bool)>, x: Src) -> Addr {
    match x {
        Src::Param(j) => ps[j as int].0.addr,
        Src::Own(l) => s.locals[l],
    }
}

/// Origin `x` names a parameter or a local of `s`.
pub open spec fn src_ok(s: DState, ps: Seq<(Ptr, bool)>, x: Src) -> bool {
    match x {
        Src::Param(j) => j < ps.len(),
        Src::Own(l) => s.locals.contains_key(l),
    }
}

/// Pointer `p` with origin `x` is at or below the allocation of the origin.
pub open spec fn org_ptr_ok(s: DState, ps: Seq<(Ptr, bool)>, x: Option<Src>, p: Ptr) -> bool {
    x is Some ==> src_ok(s, ps, x->0) && under(s.heap, anchor(s, ps, x->0), p.addr)
}

/// Each pointer of `qs` is at or below the allocation of its origin.
pub open spec fn org_ptrs_ok(s: DState, ps: Seq<(Ptr, bool)>, xs: Seq<Option<Src>>, qs: Seq<(Ptr, bool)>) -> bool {
    &&& xs.len() == qs.len()
    &&& forall|k: int| 0 <= k < xs.len() ==> #[trigger] org_ptr_ok(s, ps, xs[k], qs[k].0)
}

/// The origins are true in state `s`.
pub open spec fn org_ok(s: DState, ps: Seq<(Ptr, bool)>, o: Org) -> bool {
    &&& forall|v: Var|
        #[trigger] o.vars.contains_key(v) ==> s.vars.contains_key(v) && org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v])
    &&& forall|c: CVar|
        #[trigger] o.clos.contains_key(c) ==> s.clos.contains_key(c) && org_ptrs_ok(s, ps, o.clos[c], s.clos[c])
}

/// Each own local of the body exists in `s`, is not a local of the caller,
/// and its root allocation is new: its stamp is not older than the call.
pub open spec fn own_ok(s0: DState, s: DState, own: Set<Local>) -> bool {
    forall|l: Local|
        #[trigger] own.contains(l) ==> {
            &&& s.locals.contains_key(l)
            &&& !s0.locals.contains_key(l)
            &&& s.heap.contains_key(s.locals[l])
            &&& s.heap[s.locals[l]].stamp >= s0.next_stamp
        }
}

/// The heap of `s` is a change of the heap of `s0` that keeps the frame of
/// the arguments `ps` (the parts of `callee_effect` other than `wf`). The
/// locals of the caller stay.
pub open spec fn frame_ok(s0: DState, ps: Seq<(Ptr, bool)>, s: DState) -> bool {
    &&& s0.locals.submap_of(s.locals)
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

/// `a` is a mutable parameter, or a new allocation (not older than the call).
pub open spec fn good_anchor(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, a: Addr) -> bool {
    is_mut_root(ps, a) || (s.heap.contains_key(a) && s.heap[a].stamp >= s0.next_stamp)
}

/// Each mutable pointer of `qs` is at or below a good anchor.
pub open spec fn muts_under(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, qs: Seq<(Ptr, bool)>) -> bool {
    forall|k: int|
        0 <= k < qs.len() && #[trigger] qs[k].1 ==> exists|a: Addr|
            good_anchor(s0, ps, s, a) && #[trigger] under(s.heap, a, qs[k].0.addr)
}

// ---------------------------------------------------------------------------
// Routes
// ---------------------------------------------------------------------------

/// A route that is not empty starts at an allocation.
proof fn lemma_resolve_start(h: Heap, a: Addr, r: Route, c: Addr)
    requires
        r.len() > 0,
        resolve(h, a, r) == Some(c),
    ensures
        h.contains_key(a),
    decreases r.len(),
{
    let b = lemma_resolve_owner(h, a, r, c);
    if r.drop_last().len() > 0 {
        lemma_resolve_start(h, a, r.drop_last(), b);
    }
}

/// An allocation that no allocation owns is not strictly below another one.
proof fn lemma_unowned_not_below(h: Heap, m: Addr, a: Addr)
    requires
        unowned(h, a),
    ensures
        !below(h, m, a),
{
    if below(h, m, a) {
        let q = choose|q: Route| q.len() > 0 && #[trigger] resolve(h, m, q) == Some(a);
        let b = lemma_resolve_owner(h, m, q, a);
        assert(owns(h, b, q.last().1 as int, a));
    }
}

/// A callee effect keeps the stamp and the type of an allocation that no
/// allocation owns.
proof fn lemma_unowned_kept(s: DState, qs: Seq<(Ptr, bool)>, h2: Heap, n2: Stamp, r: Addr)
    requires
        callee_effect(s, qs, h2, n2),
        s.heap.contains_key(r),
        unowned(s.heap, r),
    ensures
        h2.contains_key(r),
        h2[r].stamp == s.heap[r].stamp,
        h2[r].ty == s.heap[r].ty,
{
    assert forall|m: Addr| is_mut_root(qs, m) implies !#[trigger] below(s.heap, m, r) by {
        lemma_unowned_not_below(s.heap, m, r);
    }
    assert(!below_mut(s.heap, qs, r));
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

/// A good anchor is not an allocation of the start heap outside the footprint.
proof fn lemma_anchor_outside(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, p: Addr)
    requires
        frame_ok(s0, ps, s),
        wf(s0),
        good_anchor(s0, ps, s, p),
        s0.heap.contains_key(p),
        !footprint(s0.heap, ps, p),
    ensures
        false,
{
    assert(s.heap.contains_key(p) && s.heap[p] == s0.heap[p]);
    assert(s0.heap[p].stamp < s0.next_stamp);
}

/// **Key lemma.** An allocation of the start heap that is not below a
/// mutable argument is not strictly below a good anchor now: its owner is
/// outside the footprint, so it did not change, and ownership is unique.
pub proof fn lemma_not_below_now(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, p: Addr, t: Route, a: Addr)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        wf(s0),
        no_garbage(s0),
        good_anchor(s0, ps, s, p),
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
        assert(s.locals.contains_key(x) && s.locals[x] == a);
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
            lemma_anchor_outside(s0, ps, s, p);
        } else {
            lemma_not_below_now(s0, ps, s, p, tp, b0);
        }
    }
}

/// An allocation of the start heap outside the footprint is not at or
/// below a good anchor now.
proof fn lemma_under_outside(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, p: Addr, a: Addr)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        wf(s0),
        no_garbage(s0),
        good_anchor(s0, ps, s, p),
        under(s.heap, p, a),
        s0.heap.contains_key(a),
        !footprint(s0.heap, ps, a),
    ensures
        false,
{
    let t = choose|t: Route| #[trigger] resolve(s.heap, p, t) == Some(a);
    if t.len() == 0 {
        assert(a == p);
        lemma_anchor_outside(s0, ps, s, p);
    } else {
        lemma_not_below_now(s0, ps, s, p, t, a);
    }
}

/// An allocation of the start heap that is not below a mutable argument is
/// not strictly below a mutable pointer of the step.
proof fn lemma_below_mut_step(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, qs: Seq<(Ptr, bool)>, a: Addr)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        wf(s0),
        no_garbage(s0),
        muts_under(s0, ps, s, qs),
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
        let p = choose|p: Addr| good_anchor(s0, ps, s, p) && #[trigger] under(s.heap, p, qs[k].0.addr);
        let t = choose|t: Route| #[trigger] resolve(s.heap, p, t) == Some(m);
        lemma_resolve_concat(s.heap, p, t, q, m);
        lemma_not_below_now(s0, ps, s, p, t + q, a);
    }
}

/// An allocation of the start heap outside the footprint is not in the
/// footprint of a step whose mutable pointers are below good anchors.
proof fn lemma_fp_outside(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, qs: Seq<(Ptr, bool)>, a: Addr)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        wf(s0),
        no_garbage(s0),
        muts_under(s0, ps, s, qs),
        s0.heap.contains_key(a),
        !footprint(s0.heap, ps, a),
    ensures
        !footprint(s.heap, qs, a),
{
    if is_mut_root(qs, a) {
        let k = choose|k: int| 0 <= k < qs.len() && qs[k].1 && #[trigger] qs[k].0.addr == a;
        assert(qs[k].1);
        let p = choose|p: Addr| good_anchor(s0, ps, s, p) && #[trigger] under(s.heap, p, qs[k].0.addr);
        lemma_under_outside(s0, ps, s, p, a);
    }
    lemma_below_mut_step(s0, ps, s, qs, a);
}

/// The frame holds after a callee effect whose mutable pointers are below
/// good anchors.
pub proof fn lemma_call_frame(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, qs: Seq<(Ptr, bool)>, h2: Heap, n2: Stamp, s2: DState)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        wf(s0),
        no_garbage(s0),
        muts_under(s0, ps, s, qs),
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

/// The frame holds after a write through a pointer below a good anchor.
proof fn lemma_write_frame(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, src: Var, field: nat, val: int, s2: DState, p: Addr)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        wf(s0),
        no_garbage(s0),
        step(s, Instr::Write { src, field, val }, s2),
        good_anchor(s0, ps, s, p),
        under(s.heap, p, s.vars[src].addr),
    ensures
        frame_ok(s0, ps, s2),
{
    let h0 = s0.heap;
    let a = s.vars[src].addr;
    assert forall|b: Addr| #[trigger] h0.contains_key(b) && !footprint(h0, ps, b) implies s2.heap.contains_key(b)
        && s2.heap[b] == h0[b] by {
        if b == a {
            lemma_under_outside(s0, ps, s, p, a);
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

/// The frame holds after a new local.
proof fn lemma_alloc_frame(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, x: Local, s2: DState)
    requires
        frame_ok(s0, ps, s),
        step(s, Instr::Alloc { x }, s2),
    ensures
        frame_ok(s0, ps, s2),
{
    let (a, o) = choose|a: Addr, o: Obj| #[trigger] fresh_obj(s, a, o) && s2 == DState {
        heap: s.heap.insert(a, o),
        locals: s.locals.insert(x, a),
        next_stamp: s.next_stamp + 1,
        ..s
    };
    let h0 = s0.heap;
    assert(!s0.locals.contains_key(x));
    assert(s0.locals.submap_of(s2.locals));
    assert forall|b: Addr| #[trigger] h0.contains_key(b) && !footprint(h0, ps, b) implies s2.heap.contains_key(b)
        && s2.heap[b] == h0[b] by {
        assert(s.heap.contains_key(b));
    }
    assert forall|m: Addr| #[trigger] is_mut_root(ps, m) && !below_mut(h0, ps, m) implies h0.contains_key(m)
        && s2.heap.contains_key(m) && s2.heap[m].stamp == h0[m].stamp && s2.heap[m].ty == h0[m].ty by {
        assert(s.heap.contains_key(m));
    }
}

/// The pointer to the root of local `x` is valid in the root group of `x`.
proof fn lemma_free_args(s: DState, x: Local)
    requires
        wf(s),
        s.locals.contains_key(x),
    ensures
        args_ok(s, seq![(root_group(x), true)], free_ptrs(s, x)),
{
    let g = root_group(x);
    let a = s.locals[x];
    assert(resolve(s.heap, s.locals[g.root], Seq::<Step>::empty()) == Some(a));
    assert(labels(Seq::<Step>::empty()) =~= g.path);
    assert(ptr_ok(s, g, free_ptrs(s, x)[0].0));
}

/// The frame holds after a free of an own local.
proof fn lemma_free_frame(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, x: Local, own: Set<Local>, s2: DState)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        wf(s0),
        no_garbage(s0),
        step(s, Instr::Free { x }, s2),
        own_ok(s0, s, own),
        own.contains(x),
    ensures
        frame_ok(s0, ps, s2),
{
    let h0 = s0.heap;
    let r = s.locals[x];
    let qs = free_ptrs(s, x);
    let sm = choose|sm: DState| #[trigger] call_step(s, qs, None, sm) && s2 == drop_local(sm, x);
    let (h2, n2) = choose|h2: Heap, n2: Stamp| #[trigger] callee_effect(s, qs, h2, n2) && call_result(s, qs, None, h2, n2, sm);
    assert(sm == DState { heap: h2, next_stamp: n2, ..s });
    assert(good_anchor(s0, ps, s, r));
    assert(resolve(s.heap, r, Seq::<Step>::empty()) == Some(r));
    assert(under(s.heap, r, r));
    assert forall|k: int| 0 <= k < qs.len() && #[trigger] qs[k].1 implies exists|a: Addr|
        good_anchor(s0, ps, s, a) && #[trigger] under(s.heap, a, qs[k].0.addr) by {
        assert(qs[k].0.addr == r);
    }
    lemma_call_frame(s0, ps, s, qs, h2, n2, sm);
    lemma_unowned_kept(s, qs, h2, n2, r);
    assert(s2.heap == h2.remove(r));
    assert forall|b: Addr| #[trigger] h0.contains_key(b) && !footprint(h0, ps, b) implies s2.heap.contains_key(b)
        && s2.heap[b] == h0[b] by {
        assert(h2.contains_key(b) && h2[b] == h0[b]);
        assert(h0[b].stamp < s0.next_stamp);
    }
    assert forall|m: Addr| #[trigger] is_mut_root(ps, m) && !below_mut(h0, ps, m) implies h0.contains_key(m)
        && s2.heap.contains_key(m) && s2.heap[m].stamp == h0[m].stamp && s2.heap[m].ty == h0[m].ty by {
        assert(h2.contains_key(m) && h2[m].stamp == h0[m].stamp);
        assert(h0[m].stamp < s0.next_stamp);
    }
    assert forall|b: Addr| #[trigger] s2.heap.contains_key(b) implies s2.heap[b].stamp >= s0.next_stamp || (h0.contains_key(b)
        && h0[b].stamp == s2.heap[b].stamp && h0[b].ty == s2.heap[b].ty) by {
        assert(h2.contains_key(b));
    }
    assert(!s0.locals.contains_key(x));
    assert(s0.locals.submap_of(s2.locals));
}

// ---------------------------------------------------------------------------
// The origins of mutable targets
// ---------------------------------------------------------------------------

/// A pointer with a mutable origin is at or below a good anchor.
proof fn lemma_src_anchor(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, own: Set<Local>, x: Option<Src>, p: Ptr)
    requires
        own_ok(s0, s, own),
        mut_src(ps, own, x),
        org_ptr_ok(s, ps, x, p),
    ensures
        good_anchor(s0, ps, s, anchor(s, ps, x->0)),
        under(s.heap, anchor(s, ps, x->0), p.addr),
{
    match x->0 {
        Src::Param(j) => {
            assert(is_mut_root(ps, ps[j as int].0.addr));
        },
        Src::Own(l) => {
            assert(own.contains(l));
        },
    }
}

/// Mutable pointers with mutable origins are below good anchors.
proof fn lemma_muts_under(
    s0: DState,
    s: DState,
    ps: Seq<(Ptr, bool)>,
    own: Set<Local>,
    gs: Seq<(Group, bool)>,
    xs: Seq<Option<Src>>,
    qs: Seq<(Ptr, bool)>,
)
    requires
        own_ok(s0, s, own),
        args_ok(s, gs, qs),
        muts_from(ps, own, gs, xs),
        org_ptrs_ok(s, ps, xs, qs),
    ensures
        muts_under(s0, ps, s, qs),
{
    assert forall|k: int| 0 <= k < qs.len() && #[trigger] qs[k].1 implies exists|a: Addr|
        good_anchor(s0, ps, s, a) && #[trigger] under(s.heap, a, qs[k].0.addr) by {
        assert(gs[k].1 == qs[k].1);
        assert(mut_src(ps, own, xs[k]));
        assert(org_ptr_ok(s, ps, xs[k], qs[k].0));
        lemma_src_anchor(s0, ps, s, own, xs[k], qs[k].0);
    }
}

/// The origins of the arguments of a call are true.
proof fn lemma_arg_orgs(s: DState, ps: Seq<(Ptr, bool)>, o: Org, args: Seq<(Var, bool)>)
    requires
        org_ok(s, ps, o),
    ensures
        org_ptrs_ok(s, ps, arg_orgs(o, args), arg_ptrs(s, args)),
{
    let xs = arg_orgs(o, args);
    let qs = arg_ptrs(s, args);
    assert forall|k: int| 0 <= k < xs.len() implies #[trigger] org_ptr_ok(s, ps, xs[k], qs[k].0) by {
        if o.vars.contains_key(args[k].0) {
            assert(org_ptr_ok(s, ps, Some(o.vars[args[k].0]), s.vars[args[k].0]));
        }
    }
}

/// `org_ptrs_ok` holds for a concatenation.
proof fn lemma_org_ptrs_concat(
    s: DState,
    ps: Seq<(Ptr, bool)>,
    x1: Seq<Option<Src>>,
    q1: Seq<(Ptr, bool)>,
    x2: Seq<Option<Src>>,
    q2: Seq<(Ptr, bool)>,
)
    requires
        org_ptrs_ok(s, ps, x1, q1),
        org_ptrs_ok(s, ps, x2, q2),
    ensures
        org_ptrs_ok(s, ps, x1 + x2, q1 + q2),
{
    let xs = x1 + x2;
    let qs = q1 + q2;
    assert forall|k: int| 0 <= k < xs.len() implies #[trigger] org_ptr_ok(s, ps, xs[k], qs[k].0) by {
        if k < x1.len() {
            assert(xs[k] == x1[k] && qs[k] == q1[k]);
        } else {
            assert(xs[k] == x2[k - x1.len()] && qs[k] == q2[k - x1.len()]);
        }
    }
}

/// The origins of the arguments of an invoke are true.
proof fn lemma_invoke_orgs(s: DState, ps: Seq<(Ptr, bool)>, o: Org, clo: CVar, args: Seq<(Var, bool)>)
    requires
        org_ok(s, ps, o),
        o.clos.contains_key(clo),
    ensures
        org_ptrs_ok(s, ps, invoke_orgs(o, clo, args), invoke_ptrs(s, clo, args)),
{
    lemma_arg_orgs(s, ps, o, args);
    lemma_org_ptrs_concat(s, ps, arg_orgs(o, args), arg_ptrs(s, args), o.clos[clo], s.clos[clo]);
}

/// The captured origins of closure values with origins are true.
proof fn lemma_cat_orgs(s: DState, ps: Seq<(Ptr, bool)>, o: Org, cs: Seq<CVar>)
    requires
        org_ok(s, ps, o),
        forall|j: int| 0 <= j < cs.len() ==> o.clos.contains_key(#[trigger] cs[j]),
    ensures
        org_ptrs_ok(s, ps, cat_clos(o.clos, cs), cat_clos(s.clos, cs)),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let init = cs.drop_last();
        assert forall|j: int| 0 <= j < init.len() implies o.clos.contains_key(#[trigger] init[j]) by {
            assert(init[j] == cs[j]);
        }
        lemma_cat_orgs(s, ps, o, init);
        assert(o.clos.contains_key(cs[cs.len() - 1]));
        lemma_org_ptrs_concat(s, ps, cat_clos(o.clos, init), cat_clos(s.clos, init), o.clos[cs.last()], s.clos[cs.last()]);
    } else {
        assert(org_ptrs_ok(s, ps, cat_clos(o.clos, cs), cat_clos(s.clos, cs)));
    }
}

/// The origins of the arguments of a call with closure arguments are true.
proof fn lemma_hcall_orgs(s: DState, ps: Seq<(Ptr, bool)>, o: Org, args: Seq<(Var, bool)>, cs: Seq<CVar>)
    requires
        org_ok(s, ps, o),
        forall|j: int| 0 <= j < cs.len() ==> o.clos.contains_key(#[trigger] cs[j]),
    ensures
        org_ptrs_ok(s, ps, hcall_orgs(o, args, cs), hcall_ptrs(s, args, cs)),
{
    lemma_arg_orgs(s, ps, o, args);
    lemma_cat_orgs(s, ps, o, cs);
    lemma_org_ptrs_concat(s, ps, arg_orgs(o, args), arg_ptrs(s, args), cat_clos(o.clos, cs), cat_clos(s.clos, cs));
}

/// The frame after an accepted call with any argument pointers `qs`.
proof fn lemma_call_ptrs_frame(
    s0: DState,
    ps: Seq<(Ptr, bool)>,
    s: DState,
    own: Set<Local>,
    gs: Seq<(Group, bool)>,
    xs: Seq<Option<Src>>,
    qs: Seq<(Ptr, bool)>,
    ret: Option<Ret>,
    s2: DState,
)
    requires
        frame_ok(s0, ps, s),
        wf(s),
        wf(s0),
        no_garbage(s0),
        own_ok(s0, s, own),
        args_ok(s, gs, qs),
        muts_from(ps, own, gs, xs),
        org_ptrs_ok(s, ps, xs, qs),
        call_step(s, qs, ret, s2),
    ensures
        frame_ok(s0, ps, s2),
{
    lemma_muts_under(s0, s, ps, own, gs, xs, qs);
    let (h2, n2) = choose|h2: Heap, n2: Stamp|
        #[trigger] callee_effect(s, qs, h2, n2) && call_result(s, qs, ret, h2, n2, s2);
    lemma_call_frame(s0, ps, s, qs, h2, n2, s2);
}

/// The frame after one accepted step whose mutable target comes from a
/// mutable parameter or an own local.
pub proof fn lemma_step_frame(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, ss: SState, o: Org, i: Instr, s2: DState)
    requires
        frame_ok(s0, ps, s),
        inv(s, ss),
        wf(s0),
        no_garbage(s0),
        instr_ok(ss, i),
        step(s, i, s2),
        org_ok(s, ps, o),
        own_ok(s0, s, o.own),
        mut_ok(ps, ss, o, i),
    ensures
        frame_ok(s0, ps, s2),
{
    match i {
        Instr::Write { src, field, val } => {
            let x = org_of(o, src);
            assert(o.vars.contains_key(src));
            assert(org_ptr_ok(s, ps, Some(o.vars[src]), s.vars[src]));
            lemma_src_anchor(s0, ps, s, o.own, x, s.vars[src]);
            lemma_write_frame(s0, ps, s, src, field, val, s2, anchor(s, ps, x->0));
        },
        Instr::Call { args, ret } => {
            lemma_args_ok_vars(s, ss, args);
            lemma_arg_orgs(s, ps, o, args);
            lemma_call_ptrs_frame(s0, ps, s, o.own, arg_groups(ss, args), arg_orgs(o, args), arg_ptrs(s, args), ret, s2);
        },
        Instr::Invoke { clo, args, ret, once } => {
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
            let s1 = consume(s, clo, once);
            assert(s1.heap == s.heap && s1.locals == s.locals && s1.next_stamp == s.next_stamp);
            assert(wf(s1));
            assert(frame_ok(s0, ps, s1));
            assert(own_ok(s0, s1, o.own));
            assert(args_ok(s1, gs, qs)) by {
                assert forall|k: int| 0 <= k < gs.len() implies gs[k].1 == qs[k].1 && ptr_ok(s1, #[trigger] gs[k].0, qs[k].0) by {
                    lemma_ptr_ok_transfer(s, s1, gs[k].0, qs[k].0);
                }
            }
            assert(org_ptrs_ok(s1, ps, xs, qs)) by {
                assert forall|k: int| 0 <= k < xs.len() implies #[trigger] org_ptr_ok(s1, ps, xs[k], qs[k].0) by {
                    assert(org_ptr_ok(s, ps, xs[k], qs[k].0));
                }
            }
            lemma_call_ptrs_frame(s0, ps, s1, o.own, gs, xs, qs, ret, s2);
        },
        Instr::CallClo { args, clos, ret } => {
            lemma_args_ok_vars(s, ss, args);
            lemma_args_ok_clos(s, ss, clos);
            lemma_args_ok_concat(s, arg_groups(ss, args), arg_ptrs(s, args), cat_clos(ss.clos, clos), cat_clos(s.clos, clos));
            lemma_hcall_orgs(s, ps, o, args, clos);
            lemma_call_ptrs_frame(
                s0, ps, s, o.own, hcall_groups(ss, args, clos), hcall_orgs(o, args, clos), hcall_ptrs(s, args, clos), ret, s2);
        },
        Instr::Alloc { x } => {
            lemma_alloc_frame(s0, ps, s, x, s2);
        },
        Instr::Free { x } => {
            lemma_free_frame(s0, ps, s, x, o.own, s2);
        },
        Instr::Borrow { .. } => {},
        Instr::Child { .. } => {},
        Instr::Copy { .. } => {},
        Instr::Load { .. } => {},
        Instr::Read { .. } => {},
        Instr::MkClosure { .. } => {},
        Instr::CopyClo { .. } => {},
        Instr::JoinClo { .. } => {},
        Instr::BorrowPath { .. } => {},
    }
}

// ---------------------------------------------------------------------------
// The own locals across one step
// ---------------------------------------------------------------------------

/// The own locals stay new across one step.
pub proof fn lemma_step_own(s0: DState, ps: Seq<(Ptr, bool)>, s: DState, ss: SState, o: Org, i: Instr, s2: DState, o2: Org)
    requires
        frame_ok(s0, ps, s),
        inv(s, ss),
        step(s, i, s2),
        own_ok(s0, s, o.own),
        org_sub(o2, post_org(o, i)),
    ensures
        own_ok(s0, s2, o2.own),
{
    let po = post_org(o, i);
    match i {
        Instr::Write { src, field, val } => {
            assert(po.own == o.own);
            assert forall|l: Local| #[trigger] o2.own.contains(l) implies {
                &&& s2.locals.contains_key(l)
                &&& !s0.locals.contains_key(l)
                &&& s2.heap.contains_key(s2.locals[l])
                &&& s2.heap[s2.locals[l]].stamp >= s0.next_stamp
            } by {
                assert(o.own.contains(l));
            }
        },
        Instr::Call { args, ret } => {
            let qs = arg_ptrs(s, args);
            let (h2, n2) = choose|h2: Heap, n2: Stamp|
                #[trigger] callee_effect(s, qs, h2, n2) && call_result(s, qs, ret, h2, n2, s2);
            assert(s2.heap == h2 && s2.locals == s.locals);
            assert(po.own == o.own);
            assert forall|l: Local| #[trigger] o2.own.contains(l) implies {
                &&& s2.locals.contains_key(l)
                &&& !s0.locals.contains_key(l)
                &&& s2.heap.contains_key(s2.locals[l])
                &&& s2.heap[s2.locals[l]].stamp >= s0.next_stamp
            } by {
                assert(o.own.contains(l));
                lemma_unowned_kept(s, qs, h2, n2, s.locals[l]);
            }
        },
        Instr::Invoke { clo, args, ret, once } => {
            let qs = invoke_ptrs(s, clo, args);
            let s1 = consume(s, clo, once);
            let (h2, n2) = choose|h2: Heap, n2: Stamp|
                #[trigger] callee_effect(s1, qs, h2, n2) && call_result(s1, qs, ret, h2, n2, s2);
            assert(s2.heap == h2 && s2.locals == s.locals);
            assert(s1.heap == s.heap && s1.locals == s.locals);
            assert(po.own == o.own);
            assert forall|l: Local| #[trigger] o2.own.contains(l) implies {
                &&& s2.locals.contains_key(l)
                &&& !s0.locals.contains_key(l)
                &&& s2.heap.contains_key(s2.locals[l])
                &&& s2.heap[s2.locals[l]].stamp >= s0.next_stamp
            } by {
                assert(o.own.contains(l));
                lemma_unowned_kept(s1, qs, h2, n2, s.locals[l]);
            }
        },
        Instr::CallClo { args, clos, ret } => {
            let qs = hcall_ptrs(s, args, clos);
            let (h2, n2) = choose|h2: Heap, n2: Stamp|
                #[trigger] callee_effect(s, qs, h2, n2) && call_result(s, qs, ret, h2, n2, s2);
            assert(s2.heap == h2 && s2.locals == s.locals);
            assert(po.own == o.own);
            assert forall|l: Local| #[trigger] o2.own.contains(l) implies {
                &&& s2.locals.contains_key(l)
                &&& !s0.locals.contains_key(l)
                &&& s2.heap.contains_key(s2.locals[l])
                &&& s2.heap[s2.locals[l]].stamp >= s0.next_stamp
            } by {
                assert(o.own.contains(l));
                lemma_unowned_kept(s, qs, h2, n2, s.locals[l]);
            }
        },
        Instr::Alloc { x } => {
            let (a, ob) = choose|a: Addr, ob: Obj| #[trigger] fresh_obj(s, a, ob) && s2 == DState {
                heap: s.heap.insert(a, ob),
                locals: s.locals.insert(x, a),
                next_stamp: s.next_stamp + 1,
                ..s
            };
            assert(po.own == o.own.insert(x));
            assert forall|l: Local| #[trigger] o2.own.contains(l) implies {
                &&& s2.locals.contains_key(l)
                &&& !s0.locals.contains_key(l)
                &&& s2.heap.contains_key(s2.locals[l])
                &&& s2.heap[s2.locals[l]].stamp >= s0.next_stamp
            } by {
                if l != x {
                    assert(o.own.contains(l));
                    assert(s.heap.contains_key(s.locals[l]));
                }
            }
        },
        Instr::Free { x } => {
            let qs = free_ptrs(s, x);
            let sm = choose|sm: DState| #[trigger] call_step(s, qs, None, sm) && s2 == drop_local(sm, x);
            let (h2, n2) = choose|h2: Heap, n2: Stamp|
                #[trigger] callee_effect(s, qs, h2, n2) && call_result(s, qs, None, h2, n2, sm);
            assert(sm.heap == h2 && sm.locals == s.locals);
            assert(po.own == o.own.remove(x));
            assert forall|l: Local| #[trigger] o2.own.contains(l) implies {
                &&& s2.locals.contains_key(l)
                &&& !s0.locals.contains_key(l)
                &&& s2.heap.contains_key(s2.locals[l])
                &&& s2.heap[s2.locals[l]].stamp >= s0.next_stamp
            } by {
                assert(o.own.contains(l) && l != x);
                lemma_unowned_kept(s, qs, h2, n2, s.locals[l]);
                assert(s.locals[l] != s.locals[x]);
            }
        },
        _ => {
            assert(s2.heap == s.heap && s2.locals == s.locals);
            assert(po.own == o.own);
            assert forall|l: Local| #[trigger] o2.own.contains(l) implies {
                &&& s2.locals.contains_key(l)
                &&& !s0.locals.contains_key(l)
                &&& s2.heap.contains_key(s2.locals[l])
                &&& s2.heap[s2.locals[l]].stamp >= s0.next_stamp
            } by {
                assert(o.own.contains(l));
            }
        },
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

/// The origins after a call. A variable of the new origins is the result
/// of the call (below the argument it comes from), or a variable whose group
/// the call does not kill (its route from its origin survives). A closure
/// value of the new origins is one that the call does not kill.
proof fn lemma_call_orgs(
    s: DState,
    ss: SState,
    ps: Seq<(Ptr, bool)>,
    o: Org,
    gs: Seq<(Group, bool)>,
    xs: Seq<Option<Src>>,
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
        org_ptrs_ok(s, ps, xs, qs),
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
    assert(s2.locals == s.locals);
    assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
        s2,
        ps,
        Some(o2.vars[v]),
        s2.vars[v],
    ) by {
        if ret is Some && v == ret->0.dst && ret_org(xs, ret->0) == Some(o2.vars[v]) {
            let r = ret->0;
            let k = r.arg as int;
            assert(r.arg < xs.len() && r.up == 0);
            assert(org_ptr_ok(s, ps, xs[k], qs[k].0));
            assert(ptr_ok(s, gs[k].0, qs[k].0));
            let g = gs[k].0;
            assert(anchor_group(g, 0) == g) by {
                assert(g.path.subrange(0, g.path.len() as int) =~= g.path);
            }
            let pj = anchor(s, ps, o2.vars[v]);
            lemma_ptr_not_below(s, gs, qs, g, qs[k].0);
            lemma_under_survives(s1, qs, h2, n2, pj, qs[k].0.addr);
            let (anc, down, route) = choose|anc: Addr, down: Route, route: Route|
                #![trigger anchored(s1.heap, anc, down, qs[r.arg as int].0.addr, r.up), resolve(h2, anc, route)]
                {
                    let res = resolve(h2, anc, route);
                    &&& anchored(s1.heap, anc, down, qs[r.arg as int].0.addr, r.up)
                    &&& labels(route) == labels(down) + r.path
                    &&& res is Some
                    &&& h2.contains_key(res->0)
                    &&& s2 == DState { heap: h2, vars: s1.vars.insert(r.dst, ptr_to(h2, res->0)), next_stamp: n2, ..s1 }
                };
            assert(down.len() == 0);
            assert(down =~= Seq::<Step>::empty());
            assert(anc == qs[k].0.addr);
            let res = resolve(h2, anc, route)->0;
            let t = choose|t: Route| #[trigger] resolve(h2, pj, t) == Some(qs[k].0.addr);
            lemma_resolve_concat(h2, pj, t, route, qs[k].0.addr);
            assert(resolve(h2, pj, t + route) == Some(res));
            assert(s2.vars[v].addr == res);
            assert(anchor(s2, ps, o2.vars[v]) == pj);
        } else {
            assert(ref_ok(s, ss.vars[v], v));
            assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
            lemma_ptr_not_below(s, gs, qs, ss.vars[v], s.vars[v]);
            lemma_under_survives(s1, qs, h2, n2, anchor(s, ps, o.vars[v]), s.vars[v].addr);
            assert(s2.vars.contains_key(v) && s2.vars[v] == s.vars[v]);
            assert(anchor(s2, ps, o2.vars[v]) == anchor(s, ps, o.vars[v]));
        }
    }
    assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
        s2,
        ps,
        o2.clos[c],
        s2.clos[c],
    ) by {
        let cg = ss.clos[c];
        let cp = s.clos[c];
        assert(args_ok(s, cg, cp));
        assert(org_ptrs_ok(s, ps, o.clos[c], cp));
        assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
            assert(org_ptr_ok(s, ps, o.clos[c][j], cp[j].0));
            assert(ptr_ok(s, cg[j].0, cp[j].0));
            if !killed(gs, cg[j].0) {
                if o.clos[c][j] is Some {
                    lemma_ptr_not_below(s, gs, qs, cg[j].0, cp[j].0);
                    lemma_under_survives(s1, qs, h2, n2, anchor(s, ps, o.clos[c][j]->0), cp[j].0.addr);
                    assert(anchor(s2, ps, o.clos[c][j]->0) == anchor(s, ps, o.clos[c][j]->0));
                }
            } else {
                assert(caps_killed(gs, cg));
            }
        }
    }
}

/// A pointer of a group whose root is not `x`, with an origin that is not
/// `x`, keeps its origin when `x` goes away.
proof fn lemma_free_keeps(
    s: DState,
    ps: Seq<(Ptr, bool)>,
    x: Local,
    gp: Group,
    p: Ptr,
    y: Src,
    h2: Heap,
    n2: Stamp,
    s2: DState,
)
    requires
        wf(s),
        s.locals.contains_key(x),
        callee_effect(s, free_ptrs(s, x), h2, n2),
        s2 == drop_local((DState { heap: h2, next_stamp: n2, ..s }), x),
        ptr_ok(s, gp, p),
        gp.root != x,
        org_ptr_ok(s, ps, Some(y), p),
        y != Src::Own(x),
    ensures
        org_ptr_ok(s2, ps, Some(y), p),
{
    let r = s.locals[x];
    let qs = free_ptrs(s, x);
    let gs = seq![(root_group(x), true)];
    let sm = DState { heap: h2, next_stamp: n2, ..s };
    lemma_free_args(s, x);
    assert(!killed(gs, gp)) by {
        if killed(gs, gp) {
            let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] strict_child(gp, gs[k].0);
            assert(k == 0);
        }
    }
    lemma_ptr_not_below(s, gs, qs, gp, p);
    assert(is_mut_root(qs, r)) by {
        assert(qs[0].1 && qs[0].0.addr == r);
    }
    let a = anchor(s, ps, y);
    let t = choose|t: Route| #[trigger] resolve(s.heap, a, t) == Some(p.addr);
    if p.addr == r {
        let rr = choose|rr: Route| labels(rr) == gp.path && #[trigger] resolve(s.heap, s.locals[gp.root], rr) == Some(p.addr);
        assert(resolve(s.heap, r, Seq::<Step>::empty()) == Some(r));
        lemma_resolve_unique(s.heap, s.locals[gp.root], r, rr, Seq::<Step>::empty(), r);
        assert(s.locals[gp.root] == s.locals[x]);
    }
    if a == r {
        assert(t.len() > 0);
        assert(below(s.heap, r, p.addr));
    }
    lemma_route_preserved(s, qs, h2, n2, a, t, p.addr);
    assert(wf(sm));
    assert(unowned(h2, r)) by {
        assert(sm.locals.contains_key(x) && sm.locals[x] == r);
    }
    lemma_resolve_remove(h2, r, a, t);
    assert(s2.heap == h2.remove(r));
    assert(resolve(s2.heap, a, t) == Some(p.addr));
    match y {
        Src::Param(j) => {},
        Src::Own(l) => {
            assert(l != x);
            assert(s2.locals.contains_key(l) && s2.locals[l] == s.locals[l]);
        },
    }
    assert(anchor(s2, ps, y) == a);
}

/// The origins after a free of `x`.
proof fn lemma_free_orgs(s: DState, ss: SState, ps: Seq<(Ptr, bool)>, o: Org, x: Local, s2: DState, o2: Org)
    requires
        inv(s, ss),
        step(s, Instr::Free { x }, s2),
        org_ok(s, ps, o),
        org_sub(o2, free_org(o, x)),
        org_in(o2, post_free(ss, x)),
    ensures
        org_ok(s2, ps, o2),
{
    let qs = free_ptrs(s, x);
    let sm = choose|sm: DState| #[trigger] call_step(s, qs, None, sm) && s2 == drop_local(sm, x);
    let (h2, n2) = choose|h2: Heap, n2: Stamp| #[trigger] callee_effect(s, qs, h2, n2) && call_result(s, qs, None, h2, n2, sm);
    assert(sm == DState { heap: h2, next_stamp: n2, ..s });
    let fo = free_org(o, x);
    let ssf = post_free(ss, x);
    assert(s2.vars == s.vars && s2.clos == s.clos);
    assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
        s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
        assert(fo.vars.dom().contains(v));
        assert(o.vars.contains_key(v) && o.vars[v] != Src::Own(x) && o2.vars[v] == o.vars[v]);
        assert(ssf.vars.dom().contains(v));
        assert(ss.vars.contains_key(v) && ss.vars[v].root != x);
        assert(ref_ok(s, ss.vars[v], v));
        assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
        lemma_free_keeps(s, ps, x, ss.vars[v], s.vars[v], o.vars[v], h2, n2, s2);
    }
    assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
        s2, ps, o2.clos[c], s2.clos[c]) by {
        assert(fo.clos.dom().contains(c));
        assert(o.clos.contains_key(c) && o2.clos[c] == o.clos[c]);
        assert(ssf.clos.dom().contains(c));
        let cg = ss.clos[c];
        let cp = s.clos[c];
        assert(ss.clos.contains_key(c));
        assert(args_ok(s, cg, cp));
        assert(org_ptrs_ok(s, ps, o.clos[c], cp));
        assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
            assert(org_ptr_ok(s, ps, o.clos[c][j], cp[j].0));
            assert(ptr_ok(s, cg[j].0, cp[j].0));
            assert(cg[j].0.root != x);
            if o.clos[c][j] is Some {
                assert(o.clos[c][j] != Some(Src::Own(x)));
                lemma_free_keeps(s, ps, x, cg[j].0, cp[j].0, o.clos[c][j]->0, h2, n2, s2);
            }
        }
    }
}

/// The origins after a new local.
proof fn lemma_alloc_orgs(s: DState, ss: SState, ps: Seq<(Ptr, bool)>, o: Org, x: Local, s2: DState, o2: Org)
    requires
        inv(s, ss),
        step(s, Instr::Alloc { x }, s2),
        org_ok(s, ps, o),
        org_sub(o2, post_org(o, Instr::Alloc { x })),
    ensures
        org_ok(s2, ps, o2),
{
    let (a, ob) = choose|a: Addr, ob: Obj| #[trigger] fresh_obj(s, a, ob) && s2 == DState {
        heap: s.heap.insert(a, ob),
        locals: s.locals.insert(x, a),
        next_stamp: s.next_stamp + 1,
        ..s
    };
    // A pointer at or below an origin of `s` stays there.
    assert forall|y: Src, p: Ptr| #[trigger] org_ptr_ok(s, ps, Some(y), p) implies org_ptr_ok(s2, ps, Some(y), p) by {
        let b = anchor(s, ps, y);
        let t = choose|t: Route| #[trigger] resolve(s.heap, b, t) == Some(p.addr);
        if t.len() > 0 {
            lemma_resolve_start(s.heap, b, t, p.addr);
            lemma_resolve_insert(s, a, ob, b, t);
        }
        assert(resolve(s2.heap, b, t) == Some(p.addr));
        match y {
            Src::Param(j) => {},
            Src::Own(l) => {
                assert(l != x);
            },
        }
        assert(anchor(s2, ps, y) == b);
    }
    assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
        s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
        assert(o.vars.contains_key(v));
        assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
    }
    assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
        s2, ps, o2.clos[c], s2.clos[c]) by {
        assert(o.clos.contains_key(c));
        assert(org_ptrs_ok(s, ps, o.clos[c], s.clos[c]));
        assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
            assert(org_ptr_ok(s, ps, o.clos[c][j], s.clos[c][j].0));
        }
    }
}

/// The origins after a step that changes no heap, no local and no closure
/// value, and only gives `dst` a new pointer `q` with origin `x`.
proof fn lemma_ref_orgs(s: DState, ps: Seq<(Ptr, bool)>, o: Org, dst: Var, x: Option<Src>, q: Ptr, s2: DState, o2: Org)
    requires
        org_ok(s, ps, o),
        s2 == (DState { vars: s.vars.insert(dst, q), ..s }),
        org_ptr_ok(s, ps, x, q),
        org_sub(o2, set_org(o, dst, x)),
    ensures
        org_ok(s2, ps, o2),
{
    let po = set_org(o, dst, x);
    assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
        s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
        assert(po.vars.dom().contains(v));
        if v == dst {
            assert(x == Some(o2.vars[v]));
        } else {
            assert(o.vars.contains_key(v) && o2.vars[v] == o.vars[v]);
            assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
        }
    }
    assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
        s2, ps, o2.clos[c], s2.clos[c]) by {
        assert(po.clos.contains_key(c));
        assert(org_ptrs_ok(s, ps, o.clos[c], s.clos[c]));
        assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
            assert(org_ptr_ok(s, ps, o.clos[c][j], s.clos[c][j].0));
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
        mut_ok(ps, ss, o, i),
        org_sub(o2, post_org(o, i)),
        org_in(o2, post(ss, i)),
    ensures
        org_ok(s2, ps, o2),
{
    let po = post_org(o, i);
    let ss2 = post(ss, i);
    match i {
        Instr::Borrow { dst, x } => {
            let q = ptr_to(s.heap, s.locals[x]);
            assert(resolve(s.heap, s.locals[x], Seq::<Step>::empty()) == Some(s.locals[x]));
            lemma_ref_orgs(s, ps, o, dst, borrow_org(o, x), q, s2, o2);
        },
        Instr::BorrowPath { dst, x, path } => {
            let r = choose|r: Route|
                {
                    let res = #[trigger] resolve(s.heap, s.locals[x], r);
                    labels(r) == path && res is Some && s2 == DState { vars: s.vars.insert(dst, ptr_to(s.heap, res->0)), ..s }
                };
            let q = ptr_to(s.heap, resolve(s.heap, s.locals[x], r)->0);
            lemma_ref_orgs(s, ps, o, dst, borrow_org(o, x), q, s2, o2);
        },
        Instr::Child { dst, src, label } => {
            let idx = choose|idx: nat|
                {
                    let res = #[trigger] kid_at(s.heap, s.vars[src].addr, (label, idx));
                    res is Some && s2 == DState { vars: s.vars.insert(dst, ptr_to(s.heap, res->0)), ..s }
                };
            let st: Step = (label, idx);
            let q = ptr_to(s.heap, kid_at(s.heap, s.vars[src].addr, st)->0);
            let x = org_of(o, src);
            if o.vars.contains_key(src) {
                assert(org_ptr_ok(s, ps, Some(o.vars[src]), s.vars[src]));
                let b = anchor(s, ps, o.vars[src]);
                let t = choose|t: Route| #[trigger] resolve(s.heap, b, t) == Some(s.vars[src].addr);
                lemma_resolve_push(s.heap, b, t, st);
                assert(resolve(s.heap, b, t.push(st)) == Some(q.addr));
            }
            lemma_ref_orgs(s, ps, o, dst, x, q, s2, o2);
        },
        Instr::Copy { dst, src } => {
            let po2 = set_org(o, dst, org_of(o, src));
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                if v == dst {
                    assert(o.vars.contains_key(src) && o2.vars[v] == o.vars[src]);
                    assert(org_ptr_ok(s, ps, Some(o.vars[src]), s.vars[src]));
                } else {
                    assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
                }
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
                assert(org_ptrs_ok(s, ps, o.clos[c], s.clos[c]));
                assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
                    assert(org_ptr_ok(s, ps, o.clos[c][j], s.clos[c][j].0));
                }
            }
        },
        Instr::Load { dst, held, .. } => {
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                if v == dst {
                    assert(o.vars.contains_key(held) && o2.vars[v] == o.vars[held]);
                    assert(org_ptr_ok(s, ps, Some(o.vars[held]), s.vars[held]));
                } else {
                    assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
                }
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
                assert(org_ptrs_ok(s, ps, o.clos[c], s.clos[c]));
                assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
                    assert(org_ptr_ok(s, ps, o.clos[c][j], s.clos[c][j].0));
                }
            }
        },
        Instr::Read { .. } => {
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
            }
        },
        Instr::Write { .. } => {
            let h = s.heap;
            let h2 = s2.heap;
            assert(h2.dom() =~= h.dom());
            assert forall|b: Addr| #[trigger] h.contains_key(b) implies h2[b].kids == h[b].kids by {}
            assert forall|y: Src, p: Ptr| #[trigger] org_ptr_ok(s, ps, Some(y), p) implies org_ptr_ok(s2, ps, Some(y), p) by {
                let b = anchor(s, ps, y);
                let t = choose|t: Route| #[trigger] resolve(h, b, t) == Some(p.addr);
                lemma_resolve_same_kids(h, h2, b, t);
                assert(anchor(s2, ps, y) == b);
            }
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
                assert(org_ptrs_ok(s, ps, o.clos[c], s.clos[c]));
                assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
                    assert(org_ptr_ok(s, ps, o.clos[c][j], s.clos[c][j].0));
                    if o.clos[c][j] is Some {
                        assert(org_ptr_ok(s, ps, Some(o.clos[c][j]->0), s.clos[c][j].0));
                    }
                }
            }
        },
        Instr::MkClosure { clo, caps } => {
            lemma_arg_orgs(s, ps, o, caps);
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
                if c != clo {
                    assert(org_ptrs_ok(s, ps, o.clos[c], s.clos[c]));
                    assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
                        assert(org_ptr_ok(s, ps, o.clos[c][j], s.clos[c][j].0));
                    }
                } else {
                    let xs = arg_orgs(o, caps);
                    let qs = arg_ptrs(s, caps);
                    assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
                        assert(org_ptr_ok(s, ps, xs[j], qs[j].0));
                    }
                }
            }
        },
        Instr::CopyClo { cdst, csrc } => {
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
                let c0 = if c == cdst { csrc } else { c };
                assert(o.clos.contains_key(c0) && o2.clos[c] == o.clos[c0]);
                assert(org_ptrs_ok(s, ps, o.clos[c0], s.clos[c0]));
                assert(s2.clos.contains_key(c) && s2.clos[c] == s.clos[c0]);
                assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
                    assert(org_ptr_ok(s, ps, o.clos[c0][j], s.clos[c0][j].0));
                }
            }
        },
        Instr::JoinClo { cdst, cs } => {
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies s2.vars.contains_key(v) && org_ptr_ok(
                s2, ps, Some(o2.vars[v]), s2.vars[v]) by {
                assert(po.vars.contains_key(v));
                assert(org_ptr_ok(s, ps, Some(o.vars[v]), s.vars[v]));
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies s2.clos.contains_key(c) && org_ptrs_ok(
                s2, ps, o2.clos[c], s2.clos[c]) by {
                assert(po.clos.contains_key(c));
                if c == cdst {
                    assert(has_clos(o.clos, cs));
                    assert forall|j: int| 0 <= j < cs.len() implies s.clos.contains_key(#[trigger] cs[j]) by {
                        assert(o.clos.contains_key(cs[j]));
                    }
                    lemma_cat_orgs(s, ps, o, cs);
                    let xs = cat_clos(o.clos, cs);
                    let qs = cat_clos(s.clos, cs);
                    assert(o2.clos[c] == xs && s2.clos[c] == qs);
                    assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
                        assert(org_ptr_ok(s, ps, xs[j], qs[j].0));
                    }
                } else {
                    assert(org_ptrs_ok(s, ps, o.clos[c], s.clos[c]));
                    assert forall|j: int| 0 <= j < o2.clos[c].len() implies #[trigger] org_ptr_ok(s2, ps, o2.clos[c][j], s2.clos[c][j].0) by {
                        assert(org_ptr_ok(s, ps, o.clos[c][j], s.clos[c][j].0));
                    }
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
                assert(org_ptrs_ok(s, ps, o.clos[c], s.clos[c]));
            }
            lemma_call_orgs(s, ss, ps, o, gs, xs, qs, s, ret, s2, o2);
        },
        Instr::CallClo { args, clos, ret } => {
            let gs = hcall_groups(ss, args, clos);
            let qs = hcall_ptrs(s, args, clos);
            let xs = hcall_orgs(o, args, clos);
            let xa = arg_orgs(o, args);
            lemma_args_ok_vars(s, ss, args);
            lemma_args_ok_clos(s, ss, clos);
            lemma_args_ok_concat(s, arg_groups(ss, args), arg_ptrs(s, args), cat_clos(ss.clos, clos), cat_clos(s.clos, clos));
            lemma_hcall_orgs(s, ps, o, args, clos);
            assert forall|v: Var| #[trigger] o2.vars.contains_key(v) implies (ret is Some && v == ret->0.dst && ret_org(
                xs, ret->0) == Some(o2.vars[v])) || (o.vars.contains_key(v) && o2.vars[v] == o.vars[v]
                && ss.vars.contains_key(v) && !killed(gs, ss.vars[v]) && (ret is Some ==> v != ret->0.dst)) by {
                assert(po.vars.contains_key(v));
                assert(ss2.vars.contains_key(v));
                if !(ret is Some && v == ret->0.dst) {
                    assert(o.vars.contains_key(v));
                    assert(ss.vars.contains_key(v));
                    assert(survivors(ss, gs).dom().contains(v));
                } else {
                    assert(ret_org(xa, ret->0) == Some(o2.vars[v]));
                    assert(ret->0.arg < xa.len());
                    assert(xs[ret->0.arg as int] == xa[ret->0.arg as int]);
                }
            }
            assert forall|c: CVar| #[trigger] o2.clos.contains_key(c) implies o.clos.contains_key(c) && o2.clos[c] == o.clos[c]
                && s.clos.contains_key(c) && s.clos[c] == s.clos[c] && ss.clos.contains_key(c) && !caps_killed(gs, ss.clos[c]) by {
                assert(po.clos.contains_key(c));
                assert(ss2.clos.contains_key(c));
                assert(clos_survivors(ss, gs).dom().contains(c));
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
                arg_orgs(o, args) + Seq::new(s.clos[clo].len(), |j: int| None::<Src>)
            };
            if o.clos.contains_key(clo) {
                lemma_invoke_orgs(s, ps, o, clo, args);
            } else {
                let x1 = arg_orgs(o, args);
                let q1 = arg_ptrs(s, args);
                assert forall|k: int| 0 <= k < xs.len() implies #[trigger] org_ptr_ok(s, ps, xs[k], qs[k].0) by {
                    if k < x1.len() {
                        assert(xs[k] == x1[k] && qs[k] == q1[k]);
                    }
                }
            }
            let s1 = consume(s, clo, once);
            let o1 = if once { (Org { clos: o.clos.remove(clo), ..o }) } else { o };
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
                if once {
                    assert(c != clo);
                }
            }
            lemma_call_orgs(s, ss, ps, o, gs, xs, qs, s1, ret, s2, o2);
        },
        Instr::Alloc { x } => {
            lemma_alloc_orgs(s, ss, ps, o, x, s2, o2);
        },
        Instr::Free { x } => {
            assert(ss2 == post_free(ss, x));
            lemma_free_orgs(s, ss, ps, o, x, s2, o2);
        },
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

/// The frame, the origins and the own locals hold at each point of the run.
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
        own_ok(trace[0], trace[k as int], org[path[k as int] as int].own),
    decreases k,
{
    let s0 = trace[0];
    if k == 0 {
        assert forall|m: Addr| #[trigger] is_mut_root(ps, m) && !below_mut(s0.heap, ps, m) implies s0.heap.contains_key(m)
            && s0.heap.contains_key(m) && s0.heap[m].stamp == s0.heap[m].stamp && s0.heap[m].ty == s0.heap[m].ty by {
            let j = choose|j: int| 0 <= j < ps.len() && ps[j].1 && #[trigger] ps[j].0.addr == m;
            assert(live(s0, ps[j].0));
        }
        assert(s0.locals.submap_of(s0.locals));
        assert(org[0].own == Set::<Local>::empty());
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
        assert(wf(s0));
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
        lemma_step_own(s0, ps, trace[km], ann[n], org[n], i, trace[km + 1], org[m]);
        lemma_step_orgs(trace[km], ann[n], ps, org[n], i, trace[km + 1], org[m]);
    }
}

/// The heap of `sk` with the locals of `s0` is well-formed, if `sk` has the
/// locals of `s0` and more.
proof fn lemma_wf_fewer_locals(s0: DState, sk: DState)
    requires
        wf(sk),
        s0.locals.submap_of(sk.locals),
    ensures
        wf(DState { heap: sk.heap, next_stamp: sk.next_stamp, ..s0 }),
{
    let s2 = DState { heap: sk.heap, next_stamp: sk.next_stamp, ..s0 };
    assert forall|x: Local| #[trigger] s2.locals.contains_key(x) implies s2.heap.contains_key(s2.locals[x])
        && unowned(s2.heap, s2.locals[x]) by {
        assert(s0.locals.dom().contains(x));
        assert(sk.locals.dom().contains(x));
        assert(sk.locals[x] == s0.locals[x]);
        assert(sk.locals[x] == s2.locals[x]);
    }
    assert forall|x: Local, y: Local|
        s2.locals.contains_key(x) && s2.locals.contains_key(y) && #[trigger] s2.locals[x]
            == #[trigger] s2.locals[y] implies x == y by {
        assert(s0.locals.dom().contains(x));
        assert(s0.locals.dom().contains(y));
        assert(sk.locals.dom().contains(x));
        assert(sk.locals.dom().contains(y));
        assert(sk.locals[x] == s0.locals[x]);
        assert(sk.locals[y] == s0.locals[y]);
    }
}

/// **Gap 4: modular soundness.** A body that `cfg_check` accepts, and whose
/// mutable targets come from the parameters that `ps` flags `is_mut` or
/// from its own locals (`body_ok`), changes the heap of the caller only as
/// `callee_effect` allows, at each point of each run. So each B-theorem that
/// models this call as `callee_effect` covers the body too.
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
        lemma_wf_fewer_locals(trace[0], trace[k]);
    }
}

} // verus!
