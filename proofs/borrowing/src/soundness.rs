//! # Soundness of group borrowing
//!
//! Main theorem (`soundness`): if a program passes the group-borrowing
//! checker, then no execution of it — for any choice of indices and any
//! well-behaved callees — ever dereferences a dangling reference.
//!
//! The proof is preservation of the invariant `inv` plus a no-UB lemma
//! (`lemma_no_ub`). Progress is in `progress.rs`. The invariant: every
//! reference and every captured pointer that the checker considers valid is
//! live, *and* is reachable from its group's root local along a route whose
//! labels are exactly the group's path.
//! The key facts are
//!   * ownership is a forest, so every allocation has exactly one route from
//!     a root (`lemma_resolve_unique`); hence an allocation a callee could
//!     free (a strict descendant of a mutable argument) sits in a strict child
//!     group of that argument's group, which is exactly what the checker kills
//!     (`lemma_ptr_not_below`);
//!   * everything else lies outside the callee's footprint, so its route and
//!     its allocation are untouched (`lemma_route_preserved`).

use vstd::prelude::*;
use crate::model::*;

verus! {

// ---------------------------------------------------------------------------
// The invariant
// ---------------------------------------------------------------------------

/// A route with the labels of group `g` leads from its root to `a`.
pub open spec fn reaches(s: DState, g: Group, a: Addr) -> bool {
    exists|r: Route| labels(r) == g.path && #[trigger] resolve(s.heap, s.locals[g.root], r) == Some(a)
}

/// Pointer `p`, which the checker believes is valid in group `g`, really is.
pub open spec fn ptr_ok(s: DState, g: Group, p: Ptr) -> bool {
    &&& s.locals.contains_key(g.root)
    &&& live(s, p)
    &&& reaches(s, g, p.addr)
}

/// Reference variable `v`, which the checker believes is valid in group `g`, really is.
pub open spec fn ref_ok(s: DState, g: Group, v: Var) -> bool {
    &&& s.vars.contains_key(v)
    &&& ptr_ok(s, g, s.vars[v])
}

/// Each pointer in `ps` is valid in the group of `gs` at the same index, with the same mode.
pub open spec fn args_ok(s: DState, gs: Seq<(Group, bool)>, ps: Seq<(Ptr, bool)>) -> bool {
    &&& gs.len() == ps.len()
    &&& forall|k: int|
        #![trigger gs[k]]
        #![trigger ps[k]]
        0 <= k < gs.len() ==> gs[k].1 == ps[k].1 && ptr_ok(s, gs[k].0, ps[k].0)
}

/// The invariant: the heap is well-formed, and each reference and each
/// closure value that the checker considers valid really is.
pub open spec fn inv(s: DState, ss: SState) -> bool {
    &&& wf(s)
    &&& ss.locals == s.locals.dom()
    &&& forall|v: Var| #[trigger] ss.vars.contains_key(v) ==> ref_ok(s, ss.vars[v], v)
    &&& forall|c: CVar| #[trigger] ss.clos.contains_key(c) ==> s.clos.contains_key(c) && args_ok(s, ss.clos[c], s.clos[c])
}

// ---------------------------------------------------------------------------
// Routes
// ---------------------------------------------------------------------------

/// Resolving a route plus one step.
pub proof fn lemma_resolve_push(h: Heap, a: Addr, r: Route, st: Step)
    ensures
        resolve(h, a, r.push(st)) == match resolve(h, a, r) {
            Some(b) => kid_at(h, b, st),
            None => None,
        },
{
    assert(r.push(st).drop_last() =~= r);
}

/// Resolving a concatenation of routes.
pub proof fn lemma_resolve_concat(h: Heap, a: Addr, r1: Route, r2: Route, b: Addr)
    requires
        resolve(h, a, r1) == Some(b),
    ensures
        resolve(h, a, r1 + r2) == resolve(h, b, r2),
    decreases r2.len(),
{
    if r2.len() == 0 {
        assert(r1 + r2 =~= r1);
    } else {
        let r2p = r2.drop_last();
        let st = r2.last();
        lemma_resolve_concat(h, a, r1, r2p, b);
        assert(r1 + r2 =~= (r1 + r2p).push(st));
        assert(r2 =~= r2p.push(st));
        lemma_resolve_push(h, a, r1 + r2p, st);
        lemma_resolve_push(h, b, r2p, st);
    }
}

/// The labels of a route plus one step.
pub proof fn lemma_labels_push(r: Route, st: Step)
    ensures
        labels(r.push(st)) == labels(r).push(st.0),
{
    assert(labels(r.push(st)) =~= labels(r).push(st.0));
}

/// The labels of a concatenation of routes.
pub proof fn lemma_labels_concat(r1: Route, r2: Route)
    ensures
        labels(r1 + r2) == labels(r1) + labels(r2),
{
    assert(labels(r1 + r2) =~= labels(r1) + labels(r2));
}

/// The last step of a route comes from an owner.
pub proof fn lemma_resolve_owner(h: Heap, a: Addr, r: Route, c: Addr) -> (b: Addr)
    requires
        r.len() > 0,
        resolve(h, a, r) == Some(c),
    ensures
        resolve(h, a, r.drop_last()) == Some(b),
        kid_at(h, b, r.last()) == Some(c),
        owns(h, b, r.last().1 as int, c),
        h[b].kids[r.last().1 as int].0 == r.last().0,
{
    resolve(h, a, r.drop_last())->0
}

/// Ownership is a forest: an allocation has at most one route from the roots.
pub proof fn lemma_resolve_unique(h: Heap, ra: Addr, rb: Addr, r1: Route, r2: Route, c: Addr)
    requires
        unique_owners(h),
        unowned(h, ra),
        unowned(h, rb),
        resolve(h, ra, r1) == Some(c),
        resolve(h, rb, r2) == Some(c),
    ensures
        ra == rb,
        r1 == r2,
    decreases r1.len(),
{
    if r1.len() == 0 {
        if r2.len() > 0 {
            let b2 = lemma_resolve_owner(h, rb, r2, c);
            assert(owns(h, b2, r2.last().1 as int, ra));
        }
    } else if r2.len() == 0 {
        let b1 = lemma_resolve_owner(h, ra, r1, c);
        assert(owns(h, b1, r1.last().1 as int, rb));
    } else {
        let b1 = lemma_resolve_owner(h, ra, r1, c);
        let b2 = lemma_resolve_owner(h, rb, r2, c);
        assert(b1 == b2 && r1.last().1 == r2.last().1);
        lemma_resolve_unique(h, ra, rb, r1.drop_last(), r2.drop_last(), b1);
        assert(r1 =~= r1.drop_last().push(r1.last()));
        assert(r2 =~= r2.drop_last().push(r2.last()));
    }
}

/// Resolution only depends on the heap's domain and kid edges.
pub proof fn lemma_resolve_same_kids(h: Heap, h2: Heap, a: Addr, r: Route)
    requires
        h2.dom() == h.dom(),
        forall|b: Addr| #[trigger] h.contains_key(b) ==> h2[b].kids == h[b].kids,
    ensures
        resolve(h2, a, r) == resolve(h, a, r),
    decreases r.len(),
{
    if r.len() > 0 {
        lemma_resolve_same_kids(h, h2, a, r.drop_last());
    }
}

// ---------------------------------------------------------------------------
// Helpers for transporting facts between states
// ---------------------------------------------------------------------------

/// `ptr_ok` only depends on the heap and the locals.
pub proof fn lemma_ptr_ok_transfer(s: DState, s2: DState, g: Group, p: Ptr)
    requires
        ptr_ok(s, g, p),
        s2.heap == s.heap,
        s2.locals == s.locals,
    ensures
        ptr_ok(s2, g, p),
{
    let r = choose|r: Route| labels(r) == g.path && #[trigger] resolve(s.heap, s.locals[g.root], r) == Some(p.addr);
    assert(resolve(s2.heap, s2.locals[g.root], r) == Some(p.addr));
}

proof fn lemma_args_ok_transfer(s: DState, s2: DState, gs: Seq<(Group, bool)>, ps: Seq<(Ptr, bool)>)
    requires
        args_ok(s, gs, ps),
        s2.heap == s.heap,
        s2.locals == s.locals,
    ensures
        args_ok(s2, gs, ps),
{
    assert forall|k: int| 0 <= k < gs.len() implies gs[k].1 == ps[k].1 && ptr_ok(s2, #[trigger] gs[k].0, ps[k].0) by {
        lemma_ptr_ok_transfer(s, s2, gs[k].0, ps[k].0);
    }
}

proof fn lemma_ref_ok_transfer(s: DState, s2: DState, g: Group, v: Var, v2: Var)
    requires
        ref_ok(s, g, v),
        s2.heap == s.heap,
        s2.locals == s.locals,
        s2.vars.contains_key(v2),
        s2.vars[v2] == s.vars[v],
    ensures
        ref_ok(s2, g, v2),
{
    lemma_ptr_ok_transfer(s, s2, g, s.vars[v]);
}

proof fn lemma_wf_transfer(s: DState, s2: DState)
    requires
        wf(s),
        s2.heap == s.heap,
        s2.locals == s.locals,
        s2.next_stamp == s.next_stamp,
    ensures
        wf(s2),
{
}

/// The closure part of the invariant only depends on the heap, the locals and the closure values.
proof fn lemma_clos_transfer(s: DState, ss: SState, s2: DState)
    requires
        inv(s, ss),
        s2.heap == s.heap,
        s2.locals == s.locals,
        s2.clos == s.clos,
    ensures
        forall|c: CVar| #[trigger] ss.clos.contains_key(c) ==> s2.clos.contains_key(c) && args_ok(s2, ss.clos[c], s2.clos[c]),
{
    assert forall|c: CVar| #[trigger] ss.clos.contains_key(c) implies s2.clos.contains_key(c) && args_ok(s2, ss.clos[c], s2.clos[c]) by {
        lemma_args_ok_transfer(s, s2, ss.clos[c], s.clos[c]);
    }
}

/// The argument variables of a checked call give pointers that match their groups.
pub proof fn lemma_args_ok_vars(s: DState, ss: SState, args: Seq<(Var, bool)>)
    requires
        inv(s, ss),
        forall|k: int| 0 <= k < args.len() ==> ss.vars.contains_key(#[trigger] args[k].0),
    ensures
        args_ok(s, arg_groups(ss, args), arg_ptrs(s, args)),
{
    let gs = arg_groups(ss, args);
    let ps = arg_ptrs(s, args);
    assert forall|k: int| 0 <= k < gs.len() implies gs[k].1 == ps[k].1 && ptr_ok(s, #[trigger] gs[k].0, ps[k].0) by {
        assert(ss.vars.contains_key(args[k].0));
        assert(ref_ok(s, ss.vars[args[k].0], args[k].0));
    }
}

/// `args_ok` holds for a concatenation of argument lists.
pub proof fn lemma_args_ok_concat(
    s: DState,
    gs1: Seq<(Group, bool)>,
    ps1: Seq<(Ptr, bool)>,
    gs2: Seq<(Group, bool)>,
    ps2: Seq<(Ptr, bool)>,
)
    requires
        args_ok(s, gs1, ps1),
        args_ok(s, gs2, ps2),
    ensures
        args_ok(s, gs1 + gs2, ps1 + ps2),
{
    let gs = gs1 + gs2;
    let ps = ps1 + ps2;
    assert forall|k: int| 0 <= k < gs.len() implies gs[k].1 == ps[k].1 && ptr_ok(s, #[trigger] gs[k].0, ps[k].0) by {
        if k < gs1.len() {
            assert(gs[k] == gs1[k] && ps[k] == ps1[k]);
        } else {
            assert(gs[k] == gs2[k - gs1.len()] && ps[k] == ps2[k - ps1.len()]);
        }
    }
}

/// B2+: the captured pointers of checked closure values match their
/// captured groups, one closure value after the other.
pub proof fn lemma_args_ok_clos(s: DState, ss: SState, cs: Seq<CVar>)
    requires
        inv(s, ss),
        forall|j: int| 0 <= j < cs.len() ==> ss.clos.contains_key(#[trigger] cs[j]),
    ensures
        args_ok(s, cat_clos(ss.clos, cs), cat_clos(s.clos, cs)),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let init = cs.drop_last();
        assert forall|j: int| 0 <= j < init.len() implies ss.clos.contains_key(#[trigger] init[j]) by {
            assert(init[j] == cs[j]);
        }
        lemma_args_ok_clos(s, ss, init);
        assert(ss.clos.contains_key(cs[cs.len() - 1]));
        lemma_args_ok_concat(s, cat_clos(ss.clos, init), cat_clos(s.clos, init), ss.clos[cs.last()], s.clos[cs.last()]);
    } else {
        assert(args_ok(s, cat_clos(ss.clos, cs), cat_clos(s.clos, cs)));
    }
}

/// B2+: the closure values of a checked call with closure arguments
/// exist and have live captured pointers.
pub proof fn lemma_clos_live(s: DState, ss: SState, cs: Seq<CVar>)
    requires
        inv(s, ss),
        forall|j: int| 0 <= j < cs.len() ==> ss.clos.contains_key(#[trigger] cs[j]),
    ensures
        clos_live(s, cs),
{
    assert forall|j: int| 0 <= j < cs.len() implies s.clos.contains_key(#[trigger] cs[j]) && caps_live(s, cs[j]) by {
        assert(ss.clos.contains_key(cs[j]));
        assert(args_ok(s, ss.clos[cs[j]], s.clos[cs[j]]));
        assert forall|i: int| 0 <= i < s.clos[cs[j]].len() implies live(s, #[trigger] s.clos[cs[j]][i].0) by {
            assert(ptr_ok(s, ss.clos[cs[j]][i].0, s.clos[cs[j]][i].0));
        }
    }
}

// ---------------------------------------------------------------------------
// Calls
// ---------------------------------------------------------------------------

/// A pointer that the checker keeps alive across a call is not inside the
/// callee's reach: otherwise, by uniqueness of routes, its group would be a
/// strict child group of a mutable argument's group.
pub proof fn lemma_ptr_not_below(s: DState, gs: Seq<(Group, bool)>, ps: Seq<(Ptr, bool)>, g: Group, p: Ptr)
    requires
        wf(s),
        args_ok(s, gs, ps),
        ptr_ok(s, g, p),
        !killed(gs, g),
    ensures
        !below_mut(s.heap, ps, p.addr),
{
    let c = p.addr;
    if below_mut(s.heap, ps, c) {
        let m = choose|m: Addr| is_mut_root(ps, m) && #[trigger] below(s.heap, m, c);
        let tau = choose|r: Route| r.len() > 0 && #[trigger] resolve(s.heap, m, r) == Some(c);
        let k = choose|k: int| 0 <= k < ps.len() && ps[k].1 && #[trigger] ps[k].0.addr == m;
        let gw = gs[k].0;
        assert(ptr_ok(s, gw, ps[k].0));
        let rw = choose|r: Route|
            labels(r) == gw.path && #[trigger] resolve(s.heap, s.locals[gw.root], r) == Some(m);
        let rv = choose|r: Route|
            labels(r) == g.path && #[trigger] resolve(s.heap, s.locals[g.root], r) == Some(c);
        lemma_resolve_concat(s.heap, s.locals[gw.root], rw, tau, m);
        lemma_resolve_unique(s.heap, s.locals[gw.root], s.locals[g.root], rw + tau, rv, c);
        assert(gw.root == g.root);
        lemma_labels_concat(rw, tau);
        assert(g.path == gw.path + labels(tau));
        assert(g.path.subrange(0, gw.path.len() as int) =~= gw.path);
        assert(strict_child(g, gw));
        assert(killed(gs, g));
    }
}

/// Routes that avoid the callee's footprint survive the call.
pub proof fn lemma_route_preserved(
    s: DState,
    ps: Seq<(Ptr, bool)>,
    h2: Heap,
    n2: Stamp,
    a: Addr,
    r: Route,
    c: Addr,
)
    requires
        callee_effect(s, ps, h2, n2),
        resolve(s.heap, a, r) == Some(c),
        !below_mut(s.heap, ps, c),
    ensures
        resolve(h2, a, r) == Some(c),
    decreases r.len(),
{
    if r.len() > 0 {
        let rp = r.drop_last();
        let st = r.last();
        let b = lemma_resolve_owner(s.heap, a, r, c);
        if is_mut_root(ps, b) {
            let w = Seq::<Step>::empty().push(st);
            lemma_resolve_push(s.heap, b, Seq::empty(), st);
            assert(resolve(s.heap, b, w) == Some(c));
            assert(below(s.heap, b, c));
        }
        if below_mut(s.heap, ps, b) {
            let m = choose|m: Addr| is_mut_root(ps, m) && #[trigger] below(s.heap, m, b);
            let q = choose|q: Route| q.len() > 0 && #[trigger] resolve(s.heap, m, q) == Some(b);
            lemma_resolve_push(s.heap, m, q, st);
            assert(resolve(s.heap, m, q.push(st)) == Some(c));
            assert(below(s.heap, m, c));
        }
        assert(!footprint(s.heap, ps, b));
        assert(s.heap.contains_key(b));
        assert(h2.contains_key(b) && h2[b] == s.heap[b]);
        lemma_route_preserved(s, ps, h2, n2, a, rp, b);
        assert(kid_at(h2, b, st) == kid_at(s.heap, b, st));
    }
}

/// **Frame lemma.** A pointer whose group the call does not kill stays valid across the call.
pub proof fn lemma_ptr_survives(
    s: DState,
    gs: Seq<(Group, bool)>,
    ps: Seq<(Ptr, bool)>,
    h2: Heap,
    n2: Stamp,
    g: Group,
    p: Ptr,
)
    requires
        wf(s),
        args_ok(s, gs, ps),
        callee_effect(s, ps, h2, n2),
        ptr_ok(s, g, p),
        !killed(gs, g),
    ensures
        ptr_ok(DState { heap: h2, next_stamp: n2, ..s }, g, p),
{
    let sm = DState { heap: h2, next_stamp: n2, ..s };
    let c = p.addr;
    let r = choose|r: Route| labels(r) == g.path && #[trigger] resolve(s.heap, s.locals[g.root], r) == Some(c);
    lemma_ptr_not_below(s, gs, ps, g, p);
    lemma_route_preserved(s, ps, h2, n2, s.locals[g.root], r, c);
    assert(resolve(sm.heap, sm.locals[g.root], r) == Some(c));
    assert(s.heap.contains_key(c));
    if !footprint(s.heap, ps, c) {
        assert(h2.contains_key(c) && h2[c] == s.heap[c]);
    } else {
        assert(is_mut_root(ps, c));
        assert(h2.contains_key(c));
    }
    assert(live(sm, p));
}

/// A route that resolves splits at each point: the first part resolves too.
pub proof fn lemma_resolve_split(h: Heap, a: Addr, r1: Route, r2: Route, c: Addr) -> (b: Addr)
    requires
        resolve(h, a, r1 + r2) == Some(c),
    ensures
        resolve(h, a, r1) == Some(b),
        resolve(h, b, r2) == Some(c),
    decreases r2.len(),
{
    if r2.len() == 0 {
        assert(r1 + r2 =~= r1);
        c
    } else {
        let r2p = r2.drop_last();
        let st = r2.last();
        assert(r1 + r2 =~= (r1 + r2p).push(st));
        assert(r2 =~= r2p.push(st));
        lemma_resolve_push(h, a, r1 + r2p, st);
        let m = resolve(h, a, r1 + r2p)->0;
        let b = lemma_resolve_split(h, a, r1, r2p, m);
        lemma_resolve_push(h, b, r2p, st);
        b
    }
}

/// Two routes of the same length that end at one allocation are the same
/// route from the same start (each allocation has at most one owner).
pub proof fn lemma_resolve_same_end(h: Heap, a: Addr, b: Addr, r1: Route, r2: Route, c: Addr)
    requires
        unique_owners(h),
        r1.len() == r2.len(),
        resolve(h, a, r1) == Some(c),
        resolve(h, b, r2) == Some(c),
    ensures
        a == b,
        r1 == r2,
    decreases r1.len(),
{
    if r1.len() > 0 {
        let b1 = lemma_resolve_owner(h, a, r1, c);
        let b2 = lemma_resolve_owner(h, b, r2, c);
        assert(b1 == b2 && r1.last().1 == r2.last().1);
        lemma_resolve_same_end(h, a, b, r1.drop_last(), r2.drop_last(), b1);
        assert(r1 =~= r1.drop_last().push(r1.last()));
        assert(r2 =~= r2.drop_last().push(r2.last()));
    }
}

/// **The `in` form.** The anchor of a returned reference (`up` steps above
/// the argument) is in the anchor group, and the call does not kill that
/// group (`ret_ok`). So the route from the root to the anchor survives the
/// effect of the callee, also when the callee frees the argument below the
/// anchor. The result is the route `r1` from the root of the argument group
/// to the anchor, with the labels of the anchor group. (A separate prover
/// instance: the heap facts of `wf` make the query large.)
#[verifier::spinoff_prover]
pub proof fn lemma_anchor_survives(
    s: DState,
    gs: Seq<(Group, bool)>,
    ps: Seq<(Ptr, bool)>,
    rt: Ret,
    h2: Heap,
    n2: Stamp,
    anc: Addr,
    down: Route,
) -> (r1: Route)
    requires
        wf(s),
        args_ok(s, gs, ps),
        ret_ok(gs, Some(rt)),
        callee_effect(s, ps, h2, n2),
        anchored(s.heap, anc, down, ps[rt.arg as int].0.addr, rt.up),
    ensures
        resolve(h2, s.locals[gs[rt.arg as int].0.root], r1) == Some(anc),
        labels(r1) + labels(down) == gs[rt.arg as int].0.path,
{
    let pw = ps[rt.arg as int].0;
    let aw = pw.addr;
    let gw = gs[rt.arg as int].0;
    let ga = anchor_group(gw, rt.up);
    assert(ptr_ok(s, gw, pw));
    let root = s.locals[gw.root];
    let rw = choose|r: Route| labels(r) == gw.path && #[trigger] resolve(s.heap, root, r) == Some(aw);
    assert(rw.len() == labels(rw).len());
    let cut = rw.len() - rt.up;
    let r1 = rw.subrange(0, cut);
    let r2 = rw.subrange(cut, rw.len() as int);
    assert(rw =~= r1 + r2);
    let b = lemma_resolve_split(s.heap, root, r1, r2, aw);
    lemma_resolve_same_end(s.heap, b, anc, r2, down, aw);
    lemma_labels_concat(r1, r2);
    assert(labels(r1) =~= ga.path);
    lemma_resolve_in_heap_s(s, root, r1, anc);
    let pa = ptr_to(s.heap, anc);
    assert(resolve(s.heap, s.locals[ga.root], r1) == Some(pa.addr));
    assert(ptr_ok(s, ga, pa));
    lemma_ptr_not_below(s, gs, ps, ga, pa);
    lemma_route_preserved(s, ps, h2, n2, root, r1, anc);
    r1
}

/// Preservation for a call with any argument pointers `ps` that match the
/// groups `gs`. Plain calls and invokes are both instances.
pub proof fn lemma_preserve_call_ptrs(
    s: DState,
    ss: SState,
    gs: Seq<(Group, bool)>,
    ps: Seq<(Ptr, bool)>,
    ret: Option<Ret>,
    s2: DState,
)
    requires
        inv(s, ss),
        args_ok(s, gs, ps),
        ret_ok(gs, ret),
        call_step(s, ps, ret, s2),
    ensures
        inv(s2, post_call(ss, gs, ret)),
{
    let (h2, n2) = choose|h2: Heap, n2: Stamp|
        #[trigger] callee_effect(s, ps, h2, n2) && call_result(s, ps, ret, h2, n2, s2);
    let sm = DState { heap: h2, next_stamp: n2, ..s };
    let sv = survivors(ss, gs);
    let cv = clos_survivors(ss, gs);
    let ss2 = post_call(ss, gs, ret);
    assert forall|v: Var| #[trigger] sv.contains_key(v) implies ref_ok(sm, sv[v], v) by {
        lemma_ptr_survives(s, gs, ps, h2, n2, ss.vars[v], s.vars[v]);
    }
    assert forall|c: CVar| #[trigger] cv.contains_key(c) implies sm.clos.contains_key(c) && args_ok(sm, cv[c], sm.clos[c]) by {
        let cg = ss.clos[c];
        let cp = s.clos[c];
        assert forall|j: int| 0 <= j < cg.len() implies cg[j].1 == cp[j].1 && ptr_ok(sm, #[trigger] cg[j].0, cp[j].0) by {
            assert(!killed(gs, cg[j].0));
            lemma_ptr_survives(s, gs, ps, h2, n2, cg[j].0, cp[j].0);
        }
    }
    assert(wf(sm));
    match ret {
        None => {
            assert(s2 == sm);
            assert(ss2.vars == sv);
        },
        Some(rt) => {
            let (anc, down, route) = choose|anc: Addr, down: Route, route: Route|
                #![trigger anchored(s.heap, anc, down, ps[rt.arg as int].0.addr, rt.up), resolve(h2, anc, route)]
                {
                    let res = resolve(h2, anc, route);
                    &&& anchored(s.heap, anc, down, ps[rt.arg as int].0.addr, rt.up)
                    &&& labels(route) == labels(down) + rt.path
                    &&& res is Some
                    &&& h2.contains_key(res->0)
                    &&& s2 == DState { heap: h2, vars: s.vars.insert(rt.dst, ptr_to(h2, res->0)), next_stamp: n2, ..s }
                };
            let c = resolve(h2, anc, route)->0;
            let gw = gs[rt.arg as int].0;
            // the anchor of the result survives the call
            let r1 = lemma_anchor_survives(s, gs, ps, rt, h2, n2, anc, down);
            let root = s.locals[gw.root];
            lemma_resolve_concat(h2, root, r1, route, anc);
            lemma_labels_concat(r1, route);
            let gd = Group { root: gw.root, path: gw.path + rt.path };
            assert(labels(r1 + route) =~= gd.path);
            assert(ss2.vars == sv.insert(rt.dst, gd));
            assert(resolve(s2.heap, s2.locals[gd.root], r1 + route) == Some(s2.vars[rt.dst].addr));
            assert(ref_ok(s2, gd, rt.dst));
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                if v != rt.dst {
                    lemma_ref_ok_transfer(sm, s2, sv[v], v, v);
                }
            }
            assert forall|c: CVar| #[trigger] ss2.clos.contains_key(c) implies s2.clos.contains_key(c) && args_ok(s2, ss2.clos[c], s2.clos[c]) by {
                lemma_args_ok_transfer(sm, s2, cv[c], sm.clos[c]);
            }
            lemma_wf_transfer(sm, s2);
        },
    }
}

// ---------------------------------------------------------------------------
// B1+: Alloc and Free
// ---------------------------------------------------------------------------

/// Removing an allocation that no allocation owns keeps each route from
/// another start.
pub proof fn lemma_resolve_remove(h: Heap, a: Addr, start: Addr, r: Route)
    requires
        unowned(h, a),
        start != a,
    ensures
        resolve(h.remove(a), start, r) == resolve(h, start, r),
    decreases r.len(),
{
    if r.len() > 0 {
        let rp = r.drop_last();
        lemma_resolve_remove(h, a, start, rp);
        if let Some(b) = resolve(h, start, rp) {
            if b == a && rp.len() > 0 {
                let o = lemma_resolve_owner(h, start, rp, b);
                assert(owns(h, o, rp.last().1 as int, a));
            }
        }
    }
}

/// Adding an allocation at a free address keeps each route from an
/// allocation of a well-formed heap.
pub proof fn lemma_resolve_insert(s: DState, a: Addr, o: Obj, start: Addr, r: Route)
    requires
        wf(s),
        !s.heap.contains_key(a),
        s.heap.contains_key(start),
    ensures
        resolve(s.heap.insert(a, o), start, r) == resolve(s.heap, start, r),
    decreases r.len(),
{
    if r.len() > 0 {
        let rp = r.drop_last();
        lemma_resolve_insert(s, a, o, start, rp);
        if let Some(b) = resolve(s.heap, start, rp) {
            lemma_resolve_in_heap_s(s, start, rp, b);
        }
    }
}

/// A route from an allocation in a well-formed heap ends at an allocation.
pub proof fn lemma_resolve_in_heap_s(s: DState, a: Addr, r: Route, c: Addr)
    requires
        wf(s),
        s.heap.contains_key(a),
        resolve(s.heap, a, r) == Some(c),
    ensures
        s.heap.contains_key(c),
{
    if r.len() > 0 {
        let b = lemma_resolve_owner(s.heap, a, r, c);
        assert(s.heap.contains_key(s.heap[b].kids[r.last().1 as int].1));
    }
}

/// A pointer of a group whose root is not `x` stays valid when `x` and its
/// root allocation go away.
pub proof fn lemma_ptr_ok_drop(s: DState, x: Local, g: Group, p: Ptr)
    requires
        wf(s),
        s.locals.contains_key(x),
        ptr_ok(s, g, p),
        g.root != x,
    ensures
        ptr_ok(drop_local(s, x), g, p),
{
    let a = s.locals[x];
    let s2 = drop_local(s, x);
    let start = s.locals[g.root];
    let r = choose|r: Route| labels(r) == g.path && #[trigger] resolve(s.heap, start, r) == Some(p.addr);
    assert(start != a);
    lemma_resolve_remove(s.heap, a, start, r);
    assert(s2.locals[g.root] == start);
    assert(resolve(s2.heap, s2.locals[g.root], r) == Some(p.addr));
    if p.addr == a {
        if r.len() == 0 {
            assert(start == a);
        } else {
            let o = lemma_resolve_owner(s.heap, start, r, p.addr);
            assert(owns(s.heap, o, r.last().1 as int, a));
        }
    }
}

/// Preservation for `Free { x }`.
pub proof fn lemma_preserve_free(s: DState, ss: SState, x: Local, s2: DState)
    requires
        inv(s, ss),
        ss.locals.contains(x),
        step(s, Instr::Free { x }, s2),
    ensures
        inv(s2, post(ss, Instr::Free { x })),
{
    let a = s.locals[x];
    let ps = free_ptrs(s, x);
    let g = root_group(x);
    let gs = seq![(g, true)];
    assert(resolve(s.heap, s.locals[g.root], Seq::<Step>::empty()) == Some(a));
    assert(labels(Seq::<Step>::empty()) =~= g.path);
    assert(ptr_ok(s, g, ps[0].0));
    assert(args_ok(s, gs, ps));
    assert(ret_ok(gs, None));
    let sm = choose|sm: DState| #[trigger] call_step(s, ps, None, sm) && s2 == drop_local(sm, x);
    lemma_preserve_call_ptrs(s, ss, gs, ps, None, sm);
    let ss1 = post_call(ss, gs, None);
    assert(inv(sm, ss1));
    assert(sm.locals == s.locals);
    let ssf = post_free(ss, x);
    assert(post(ss, Instr::Free { x }) == ssf);
    // wf after the root goes away
    let h = sm.heap;
    let h2 = s2.heap;
    assert(unowned(h, a));
    assert forall|b: Addr, i: int, c: Addr| #[trigger] owns(h2, b, i, c) implies owns(h, b, i, c) by {}
    assert forall|b: Addr, i: int| h2.contains_key(b) && 0 <= i < h2[b].kids.len() implies h2.contains_key(
        #[trigger] h2[b].kids[i].1) by {
        assert(owns(h, b, i, h[b].kids[i].1));
    }
    assert(wf(s2));
    assert(ssf.locals == s2.locals.dom());
    assert forall|v: Var| #[trigger] ssf.vars.contains_key(v) implies ref_ok(s2, ssf.vars[v], v) by {
        assert(ss.vars.contains_key(v));
        assert(ss.vars[v].root != x);
        assert(!killed(gs, ss.vars[v]));
        assert(ss1.vars.contains_key(v));
        lemma_ptr_ok_drop(sm, x, ss.vars[v], sm.vars[v]);
    }
    assert forall|c: CVar| #[trigger] ssf.clos.contains_key(c) implies s2.clos.contains_key(c) && args_ok(
        s2, ssf.clos[c], s2.clos[c]) by {
        let cg = ss.clos[c];
        assert(ss.clos.contains_key(c));
        assert forall|j: int| 0 <= j < cg.len() implies !killed(gs, #[trigger] cg[j].0) by {
            assert(cg[j].0.root != x);
        }
        assert(!caps_killed(gs, cg));
        assert(ss1.clos.contains_key(c));
        assert forall|j: int| 0 <= j < cg.len() implies cg[j].1 == s2.clos[c][j].1 && ptr_ok(s2, #[trigger] cg[j].0, s2.clos[c][j].0) by {
            assert(ptr_ok(sm, cg[j].0, sm.clos[c][j].0));
            assert(cg[j].0.root != x);
            lemma_ptr_ok_drop(sm, x, cg[j].0, sm.clos[c][j].0);
        }
    }
}

/// Preservation for `Alloc { x }`.
pub proof fn lemma_preserve_alloc(s: DState, ss: SState, x: Local, s2: DState)
    requires
        inv(s, ss),
        !ss.locals.contains(x),
        step(s, Instr::Alloc { x }, s2),
    ensures
        inv(s2, post(ss, Instr::Alloc { x })),
{
    let (a, o) = choose|a: Addr, o: Obj| #[trigger] fresh_obj(s, a, o) && s2 == DState {
        heap: s.heap.insert(a, o),
        locals: s.locals.insert(x, a),
        next_stamp: s.next_stamp + 1,
        ..s
    };
    let h = s.heap;
    let h2 = s2.heap;
    let ss2 = post(ss, Instr::Alloc { x });
    assert forall|b: Addr, i: int, c: Addr| #[trigger] owns(h2, b, i, c) implies b != a && owns(h, b, i, c) by {}
    assert forall|b: Addr, i: int| h2.contains_key(b) && 0 <= i < h2[b].kids.len() implies h2.contains_key(
        #[trigger] h2[b].kids[i].1) by {
        assert(b != a);
        assert(h.contains_key(h[b].kids[i].1));
    }
    assert forall|b: Addr, i: int| !#[trigger] owns(h2, b, i, a) by {
        if owns(h2, b, i, a) {
            assert(owns(h, b, i, a));
            assert(h.contains_key(h[b].kids[i].1));
        }
    }
    assert(wf(s2));
    assert(ss2.locals == s2.locals.dom());
    assert forall|g: Group, p: Ptr| ptr_ok(s, g, p) implies #[trigger] ptr_ok(s2, g, p) by {
        let start = s.locals[g.root];
        let r = choose|r: Route| labels(r) == g.path && #[trigger] resolve(s.heap, start, r) == Some(p.addr);
        assert(g.root != x);
        lemma_resolve_insert(s, a, o, start, r);
        assert(resolve(s2.heap, s2.locals[g.root], r) == Some(p.addr));
        lemma_resolve_in_heap_s(s, start, r, p.addr);
    }
    assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
        assert(ref_ok(s, ss.vars[v], v));
    }
    assert forall|c: CVar| #[trigger] ss2.clos.contains_key(c) implies s2.clos.contains_key(c) && args_ok(
        s2, ss2.clos[c], s2.clos[c]) by {
        let cg = ss.clos[c];
        assert forall|j: int| 0 <= j < cg.len() implies cg[j].1 == s2.clos[c][j].1 && ptr_ok(s2, #[trigger] cg[j].0, s2.clos[c][j].0) by {
            assert(ptr_ok(s, cg[j].0, s.clos[c][j].0));
        }
    }
}

/// A one-shot invoke removes the same closure value from both states.
proof fn lemma_inv_consume(s: DState, ss: SState, clo: CVar, once: bool)
    requires
        inv(s, ss),
    ensures
        inv(consume(s, clo, once), consume_s(ss, clo, once)),
{
    let s1 = consume(s, clo, once);
    let ss1 = consume_s(ss, clo, once);
    assert forall|v: Var| #[trigger] ss1.vars.contains_key(v) implies ref_ok(s1, ss1.vars[v], v) by {
        lemma_ref_ok_transfer(s, s1, ss.vars[v], v, v);
    }
    assert forall|c: CVar| #[trigger] ss1.clos.contains_key(c) implies s1.clos.contains_key(c) && args_ok(s1, ss1.clos[c], s1.clos[c]) by {
        lemma_args_ok_transfer(s, s1, ss.clos[c], s.clos[c]);
    }
}

// ---------------------------------------------------------------------------
// Preservation and progress
// ---------------------------------------------------------------------------

/// **Preservation.** A step of an accepted instruction keeps the invariant.
pub proof fn lemma_preserve(s: DState, ss: SState, i: Instr, s2: DState)
    requires
        inv(s, ss),
        instr_ok(ss, i),
        step(s, i, s2),
    ensures
        inv(s2, post(ss, i)),
{
    let ss2 = post(ss, i);
    match i {
        Instr::Borrow { dst, x } => {
            lemma_wf_transfer(s, s2);
            let a = s.locals[x];
            let g = Group { root: x, path: Seq::empty() };
            assert(labels(Seq::<Step>::empty()) =~= Seq::<Label>::empty());
            assert(resolve(s2.heap, s2.locals[x], Seq::<Step>::empty()) == Some(a));
            assert(ref_ok(s2, g, dst));
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                if v != dst {
                    lemma_ref_ok_transfer(s, s2, ss.vars[v], v, v);
                }
            }
            lemma_clos_transfer(s, ss, s2);
        },
        Instr::Child { dst, src, label } => {
            lemma_wf_transfer(s, s2);
            let idx = choose|idx: nat|
                {
                    let res = #[trigger] kid_at(s.heap, s.vars[src].addr, (label, idx));
                    res is Some && s2 == DState { vars: s.vars.insert(dst, ptr_to(s.heap, res->0)), ..s }
                };
            let st: Step = (label, idx);
            let gs = ss.vars[src];
            let a = s.vars[src].addr;
            let c = kid_at(s.heap, a, st)->0;
            assert(ref_ok(s, gs, src));
            let rs = choose|r: Route|
                labels(r) == gs.path && #[trigger] resolve(s.heap, s.locals[gs.root], r) == Some(a);
            lemma_resolve_push(s.heap, s.locals[gs.root], rs, st);
            lemma_labels_push(rs, st);
            assert(s.heap.contains_key(c));
            let g = Group { root: gs.root, path: gs.path.push(label) };
            assert(resolve(s2.heap, s2.locals[g.root], rs.push(st)) == Some(s2.vars[dst].addr));
            assert(ref_ok(s2, g, dst));
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                if v != dst {
                    lemma_ref_ok_transfer(s, s2, ss.vars[v], v, v);
                }
            }
            lemma_clos_transfer(s, ss, s2);
        },
        Instr::Copy { dst, src } => {
            lemma_wf_transfer(s, s2);
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                if v == dst {
                    lemma_ref_ok_transfer(s, s2, ss.vars[src], src, dst);
                } else {
                    lemma_ref_ok_transfer(s, s2, ss.vars[v], v, v);
                }
            }
            lemma_clos_transfer(s, ss, s2);
        },
        // A load changes the variables as a copy of `held`: the read through
        // `src` changes nothing.
        Instr::Load { dst, held, .. } => {
            lemma_wf_transfer(s, s2);
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                if v == dst {
                    lemma_ref_ok_transfer(s, s2, ss.vars[held], held, dst);
                } else {
                    lemma_ref_ok_transfer(s, s2, ss.vars[v], v, v);
                }
            }
            lemma_clos_transfer(s, ss, s2);
        },
        Instr::Read { .. } => {},
        Instr::Write { src, field, val } => {
            let a = s.vars[src].addr;
            let h = s.heap;
            let h2 = s2.heap;
            assert(h2.dom() =~= h.dom());
            assert forall|b: Addr| #[trigger] h.contains_key(b) implies h2[b].kids == h[b].kids
                && h2[b].stamp == h[b].stamp && h2[b].ty == h[b].ty by {}
            assert forall|b: Addr, j: int, c: Addr| #[trigger] owns(h2, b, j, c) == owns(h, b, j, c) by {}
            assert forall|r: Route, a0: Addr| #[trigger] resolve(h2, a0, r) == resolve(h, a0, r) by {
                lemma_resolve_same_kids(h, h2, a0, r);
            }
            assert(wf(s2));
            assert forall|g: Group, p: Ptr| #[trigger] ptr_ok(s, g, p) implies ptr_ok(s2, g, p) by {
                let r = choose|r: Route|
                    labels(r) == g.path && #[trigger] resolve(s.heap, s.locals[g.root], r) == Some(p.addr);
                assert(resolve(s2.heap, s2.locals[g.root], r) == Some(p.addr));
            }
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                assert(ref_ok(s, ss.vars[v], v));
            }
            assert forall|c: CVar| #[trigger] ss2.clos.contains_key(c) implies s2.clos.contains_key(c) && args_ok(s2, ss2.clos[c], s2.clos[c]) by {
                let cg = ss.clos[c];
                let cp = s.clos[c];
                assert forall|j: int| 0 <= j < cg.len() implies cg[j].1 == cp[j].1 && ptr_ok(s2, #[trigger] cg[j].0, cp[j].0) by {
                    assert(ptr_ok(s, cg[j].0, cp[j].0));
                }
            }
        },
        Instr::Call { args, ret } => {
            lemma_args_ok_vars(s, ss, args);
            lemma_preserve_call_ptrs(s, ss, arg_groups(ss, args), arg_ptrs(s, args), ret, s2);
        },
        Instr::MkClosure { clo, caps } => {
            lemma_wf_transfer(s, s2);
            lemma_args_ok_vars(s, ss, caps);
            lemma_args_ok_transfer(s, s2, arg_groups(ss, caps), arg_ptrs(s, caps));
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                lemma_ref_ok_transfer(s, s2, ss.vars[v], v, v);
            }
            assert forall|c: CVar| #[trigger] ss2.clos.contains_key(c) implies s2.clos.contains_key(c) && args_ok(s2, ss2.clos[c], s2.clos[c]) by {
                if c != clo {
                    lemma_args_ok_transfer(s, s2, ss.clos[c], s.clos[c]);
                }
            }
        },
        Instr::Invoke { clo, args, ret, once } => {
            let gs = invoke_groups(ss, clo, args);
            let ps = invoke_ptrs(s, clo, args);
            lemma_args_ok_vars(s, ss, args);
            lemma_args_ok_concat(s, arg_groups(ss, args), arg_ptrs(s, args), ss.clos[clo], s.clos[clo]);
            lemma_inv_consume(s, ss, clo, once);
            let s1 = consume(s, clo, once);
            lemma_args_ok_transfer(s, s1, gs, ps);
            lemma_preserve_call_ptrs(s1, consume_s(ss, clo, once), gs, ps, ret, s2);
        },
        Instr::Alloc { x } => lemma_preserve_alloc(s, ss, x, s2),
        Instr::Free { x } => lemma_preserve_free(s, ss, x, s2),
        Instr::CopyClo { cdst, csrc } => {
            lemma_wf_transfer(s, s2);
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                lemma_ref_ok_transfer(s, s2, ss.vars[v], v, v);
            }
            assert forall|c: CVar| #[trigger] ss2.clos.contains_key(c) implies s2.clos.contains_key(c) && args_ok(s2, ss2.clos[c], s2.clos[c]) by {
                if c == cdst {
                    lemma_args_ok_transfer(s, s2, ss.clos[csrc], s.clos[csrc]);
                } else {
                    lemma_args_ok_transfer(s, s2, ss.clos[c], s.clos[c]);
                }
            }
        },
        Instr::JoinClo { cdst, cs } => {
            lemma_wf_transfer(s, s2);
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                lemma_ref_ok_transfer(s, s2, ss.vars[v], v, v);
            }
            assert forall|c: CVar| #[trigger] ss2.clos.contains_key(c) implies s2.clos.contains_key(c) && args_ok(s2, ss2.clos[c], s2.clos[c]) by {
                if c == cdst {
                    assert(has_clos(ss.clos, cs));
                    assert forall|j: int| 0 <= j < cs.len() implies s.clos.contains_key(#[trigger] cs[j]) by {
                        assert(ss.clos.contains_key(cs[j]));
                    }
                    lemma_args_ok_clos(s, ss, cs);
                    lemma_args_ok_transfer(s, s2, cat_clos(ss.clos, cs), cat_clos(s.clos, cs));
                } else {
                    lemma_args_ok_transfer(s, s2, ss.clos[c], s.clos[c]);
                }
            }
        },
        Instr::CallClo { args, clos, ret } => {
            lemma_args_ok_vars(s, ss, args);
            lemma_args_ok_clos(s, ss, clos);
            lemma_args_ok_concat(s, arg_groups(ss, args), arg_ptrs(s, args), cat_clos(ss.clos, clos), cat_clos(s.clos, clos));
            lemma_preserve_call_ptrs(s, ss, hcall_groups(ss, args, clos), hcall_ptrs(s, args, clos), ret, s2);
        },
        Instr::BorrowPath { dst, x, path } => {
            lemma_wf_transfer(s, s2);
            let r = choose|r: Route|
                {
                    let res = #[trigger] resolve(s.heap, s.locals[x], r);
                    labels(r) == path && res is Some && s2 == DState { vars: s.vars.insert(dst, ptr_to(s.heap, res->0)), ..s }
                };
            let c = resolve(s.heap, s.locals[x], r)->0;
            lemma_resolve_in_heap_s(s, s.locals[x], r, c);
            let g = Group { root: x, path };
            assert(resolve(s2.heap, s2.locals[g.root], r) == Some(s2.vars[dst].addr));
            assert(ref_ok(s2, g, dst));
            assert forall|v: Var| #[trigger] ss2.vars.contains_key(v) implies ref_ok(s2, ss2.vars[v], v) by {
                if v != dst {
                    lemma_ref_ok_transfer(s, s2, ss.vars[v], v, v);
                }
            }
            lemma_clos_transfer(s, ss, s2);
        },
    }
}

/// **No UB.** An accepted instruction in a state that satisfies the invariant has no UB.
pub proof fn lemma_no_ub(s: DState, ss: SState, i: Instr)
    requires
        inv(s, ss),
        instr_ok(ss, i),
    ensures
        !ub(s, i),
{
    match i {
        Instr::Call { args, .. } => {
            assert forall|k: int| 0 <= k < args.len() implies !#[trigger] dangling(s, args[k].0) by {
                assert(ss.vars.contains_key(args[k].0));
            }
        },
        Instr::Invoke { clo, args, .. } => {
            assert forall|k: int| 0 <= k < args.len() implies !#[trigger] dangling(s, args[k].0) by {
                assert(ss.vars.contains_key(args[k].0));
            }
            assert(args_ok(s, ss.clos[clo], s.clos[clo]));
            assert forall|j: int| 0 <= j < s.clos[clo].len() implies live(s, #[trigger] s.clos[clo][j].0) by {
                assert(ptr_ok(s, ss.clos[clo][j].0, s.clos[clo][j].0));
            }
        },
        Instr::CallClo { args, clos, .. } => {
            assert forall|k: int| 0 <= k < args.len() implies !#[trigger] dangling(s, args[k].0) by {
                assert(ss.vars.contains_key(args[k].0));
            }
            lemma_clos_live(s, ss, clos);
        },
        _ => {},
    }
}

// ---------------------------------------------------------------------------
// Main theorem
// ---------------------------------------------------------------------------

/// The invariant holds at each point of an accepted straight-line run.
pub proof fn lemma_inv_along(ss0: SState, prog: Seq<Instr>, trace: Seq<DState>, k: nat)
    requires
        inv(trace[0], ss0),
        check(ss0, prog),
        is_trace(prog, trace),
        k < trace.len(),
    ensures
        inv(trace[k as int], ss_at(ss0, prog, k)),
    decreases k,
{
    if k > 0 {
        let km = (k - 1) as nat;
        lemma_inv_along(ss0, prog, trace, km);
        assert(instr_ok(ss_at(ss0, prog, km), prog[km as int]));
        assert(step(trace[km as int], prog[km as int], trace[k as int]));
        lemma_preserve(trace[km as int], ss_at(ss0, prog, km), prog[km as int], trace[k as int]);
    }
}

/// **Soundness of group borrowing.** Every execution of a checked program is
/// free of dangling-reference dereferences (use-after-free, and use of a
/// reused address holding a different allocation or type).
pub proof fn soundness(ss0: SState, prog: Seq<Instr>, trace: Seq<DState>)
    requires
        inv(trace[0], ss0),
        check(ss0, prog),
        is_trace(prog, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() && k < prog.len() ==> !#[trigger] ub(trace[k], prog[k]),
{
    assert forall|k: int| 0 <= k < trace.len() && k < prog.len() implies !#[trigger] ub(trace[k], prog[k]) by {
        lemma_inv_along(ss0, prog, trace, k as nat);
        assert(instr_ok(ss_at(ss0, prog, k as nat), prog[k]));
        lemma_no_ub(trace[k], ss_at(ss0, prog, k as nat), prog[k]);
    }
}

/// The checker state at the start: the locals, and no references or closures yet.
pub open spec fn initial_sstate(s0: DState) -> SState {
    SState { locals: s0.locals.dom(), vars: Map::empty(), clos: Map::empty() }
}

/// Soundness from a fresh start: any well-formed initial heap, no references yet.
pub proof fn soundness_from_start(prog: Seq<Instr>, trace: Seq<DState>)
    requires
        is_trace(prog, trace),
        wf(trace[0]),
        check(initial_sstate(trace[0]), prog),
    ensures
        forall|k: int| 0 <= k < trace.len() && k < prog.len() ==> !#[trigger] ub(trace[k], prog[k]),
{
    assert(inv(trace[0], initial_sstate(trace[0])));
    soundness(initial_sstate(trace[0]), prog, trace);
}

} // verus!
