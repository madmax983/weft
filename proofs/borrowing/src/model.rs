//! # Group Borrowing: a formal model
//!
//! This file defines
//!   * a *dynamic* semantics: a heap of allocations whose ownership edges form
//!     a forest rooted at local variables, plus reference variables that are
//!     raw pointers (address + allocation stamp), and
//!   * a *static* checker implementing the group-borrowing rules from
//!     Nick Smith's proposal (as written up at verdagon.dev/blog/group-borrowing):
//!       - every reference has a *group*: a local plus a path of child-group
//!         labels (`d`, `d.rings*`, `d.rings*.gems*`, ...);
//!       - any number of references, mutable or not, may alias within a group;
//!       - a possibly-mutating use of a reference in group `G` invalidates
//!         references into *strict child groups* of `G`, and nothing else.
//!
//! Weft adds captured references (B2): a closure, an effect handler or a
//! continuation is a value that holds copies of captured pointers. An invoke
//! of such a value is a call whose arguments are the explicit arguments plus
//! the captured pointers. A closure value points into all groups of its
//! captured references, so the checker kills it when it kills one of them.
//!
//! B2+ lets a program copy a closure value (`CopyClo`) and give closure
//! values to a call (`CallClo`): the call passes their captured pointers too.
//! A value that holds more closure values (a vector or a tuple of closures)
//! is one closure value with the captured pointers of each (`JoinClo`).
//!
//! A load (`Load`) copies a reference that a referent holds: it reads
//! through a reference, and a reference variable stands for the stored
//! reference (the heap of the model holds no references).
//!
//! `soundness.rs` proves that checked programs never dereference a dangling
//! pointer.

use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// Basic names
// ---------------------------------------------------------------------------

pub type Addr = nat;
/// A child-group label: a field holding independently destroyable contents
/// (a `Box`, a `List`'s elements, a variant payload, ...).
pub type Label = nat;
pub type Local = nat;
/// A reference variable.
pub type Var = nat;
/// A closure variable. It holds a closure, an effect handler or a continuation.
pub type CVar = nat;
/// Allocation identity ("provenance"). Fresh allocations get fresh stamps, so a
/// pointer whose stamp matches the object at its address points at the very
/// allocation it was created from.
pub type Stamp = nat;
pub type Ty = nat;

// ---------------------------------------------------------------------------
// Heap
// ---------------------------------------------------------------------------

/// One allocation. `data` is inline (stable) content: primitive fields, the
/// header of an inline `List`, ... Everything that can be destroyed
/// independently of this allocation is a separate allocation owned through
/// `kids`, each edge tagged with the child-group label it lives in.
pub struct Obj {
    pub stamp: Stamp,
    pub ty: Ty,
    pub data: Seq<int>,
    pub kids: Seq<(Label, Addr)>,
}

pub type Heap = Map<Addr, Obj>;

/// A raw pointer, as held by a reference variable at runtime.
pub struct Ptr {
    pub addr: Addr,
    pub stamp: Stamp,
    pub ty: Ty,
}

/// The run-time state: the heap, the locals, the reference variables and the closure values.
pub struct DState {
    pub heap: Heap,
    /// Each local owns one root allocation.
    pub locals: Map<Local, Addr>,
    pub vars: Map<Var, Ptr>,
    /// Each closure value holds copies of its captured pointers, with their modes.
    pub clos: Map<CVar, Seq<(Ptr, bool)>>,
    pub next_stamp: Stamp,
}

/// One step down the ownership tree: follow the `idx`-th kid, which must carry `label`.
pub type Step = (Label, nat);

pub type Route = Seq<Step>;

/// The kid that step `st` selects from allocation `b`, if any.
pub open spec fn kid_at(h: Heap, b: Addr, st: Step) -> Option<Addr> {
    if h.contains_key(b) && st.1 < h[b].kids.len() && h[b].kids[st.1 as int].0 == st.0 {
        Some(h[b].kids[st.1 as int].1)
    } else {
        None
    }
}

/// Follow a route from `a`.
pub open spec fn resolve(h: Heap, a: Addr, r: Route) -> Option<Addr>
    decreases r.len(),
{
    if r.len() == 0 {
        Some(a)
    } else {
        match resolve(h, a, r.drop_last()) {
            Some(b) => kid_at(h, b, r.last()),
            None => None,
        }
    }
}

/// The labels of a route.
pub open spec fn labels(r: Route) -> Seq<Label> {
    Seq::new(r.len(), |j: int| r[j].0)
}

/// Allocation `b` owns `c` through its `i`-th kid edge.
pub open spec fn owns(h: Heap, b: Addr, i: int, c: Addr) -> bool {
    h.contains_key(b) && 0 <= i < h[b].kids.len() && h[b].kids[i].1 == c
}

/// Each allocation has at most one owner edge.
pub open spec fn unique_owners(h: Heap) -> bool {
    forall|b1: Addr, i1: int, b2: Addr, i2: int, c: Addr|
        #[trigger] owns(h, b1, i1, c) && #[trigger] owns(h, b2, i2, c) ==> b1 == b2 && i1 == i2
}

/// No allocation owns `a`.
pub open spec fn unowned(h: Heap, a: Addr) -> bool {
    forall|b: Addr, i: int| !#[trigger] owns(h, b, i, a)
}

/// Heap well-formedness: ownership is a forest whose roots are exactly the
/// locals, and stamps identify allocations.
pub open spec fn wf(s: DState) -> bool {
    let h = s.heap;
    &&& forall|x: Local| #[trigger] s.locals.contains_key(x) ==> h.contains_key(s.locals[x])
    &&& forall|x: Local, y: Local|
        s.locals.contains_key(x) && s.locals.contains_key(y) && #[trigger] s.locals[x]
            == #[trigger] s.locals[y] ==> x == y
    &&& forall|x: Local| #[trigger] s.locals.contains_key(x) ==> unowned(h, s.locals[x])
    &&& forall|b: Addr, i: int|
        h.contains_key(b) && 0 <= i < h[b].kids.len() ==> h.contains_key(#[trigger] h[b].kids[i].1)
    &&& unique_owners(h)
    &&& forall|a: Addr| #[trigger] h.contains_key(a) ==> h[a].stamp < s.next_stamp
    &&& forall|a: Addr, b: Addr|
        h.contains_key(a) && h.contains_key(b) && #[trigger] h[a].stamp == #[trigger] h[b].stamp
            ==> a == b
}

// ---------------------------------------------------------------------------
// Programs
// ---------------------------------------------------------------------------

/// A returned reference: it goes to `dst`, and lives in the group of
/// argument `arg`, then `path`.
///
/// `up` is the `in` form of ADR 0005. The callee finds the result from the
/// allocation `up` steps above the argument (the anchor), along the labels
/// from the anchor to the argument, then `path`. It walks in the heap after
/// its effect. So the result can be valid when the call frees the argument
/// itself: for example `pick(w: &World, e: &Entity in w.entities[]) ->
/// &Entity in w.entities[] / mut(w.entities)` with `up` 1. With `up` 0 the
/// anchor is the argument.
pub struct Ret {
    pub dst: Var,
    /// Index into the call's argument list. For an invoke, the list is the
    /// explicit arguments, then the captured references.
    pub arg: nat,
    /// The returned reference lives in child group `args[arg].group ++ path`.
    pub path: Seq<Label>,
    /// The number of steps from the anchor down to the argument.
    pub up: nat,
}

/// The instructions.
pub enum Instr {
    /// `dst = &x`
    Borrow { dst: Var, x: Local },
    /// `dst = &src.label[i]` for a runtime-chosen `i` (bounds failure aborts safely)
    Child { dst: Var, src: Var, label: Label },
    /// `dst = src`
    Copy { dst: Var, src: Var },
    /// read an inline field
    Read { src: Var, field: nat },
    /// write an inline (primitive) field: cannot destroy anything
    Write { src: Var, field: nat, val: int },
    /// Call an arbitrary function. `args[k] = (var, is_mut)`. Mutable arguments
    /// may share groups (mutable aliasing). The callee is any code that only
    /// touches what it can reach from its mutable arguments.
    Call { args: Seq<(Var, bool)>, ret: Option<Ret> },
    /// `clo = closure capturing caps`, with `caps[k] = (var, is_mut)`. The
    /// value keeps a copy of each captured pointer. This also makes an effect
    /// handler or a continuation.
    MkClosure { clo: CVar, caps: Seq<(Var, bool)> },
    /// Invoke the value `clo` with explicit `args`. This is a call of a
    /// closure, a perform of an effect that the handler `clo` handles, or a
    /// resume of the continuation `clo`. It is a `Call` whose argument list is
    /// `args` plus the captured references of `clo`. If `once` is true, the
    /// invoke consumes `clo` (a one-shot resume).
    Invoke { clo: CVar, args: Seq<(Var, bool)>, ret: Option<Ret>, once: bool },
    /// B1+: local `x` gets a new allocation (a `Live` of a local, a local of
    /// a loop body that starts again). `x` must not exist.
    Alloc { x: Local },
    /// B1+: local `x` ends (a `Dead`, a move of the owner). Its root
    /// allocation goes away, and so can anything below it.
    Free { x: Local },
    /// B2+: `dst = src` for closure values. `dst` gets a copy of the
    /// captured pointers of `src`.
    CopyClo { cdst: CVar, csrc: CVar },
    /// B2+: a call that also gets the closure values `clos` as arguments.
    /// The callee can invoke them, so the call passes their captured
    /// pointers too, with their modes: the argument list is `args`, then
    /// the captured pointers of each closure value in the order of `clos`.
    /// The closure values stay in the caller.
    CallClo { args: Seq<(Var, bool)>, clos: Seq<CVar>, ret: Option<Ret> },
    /// `dst = &x.p`: a borrow of a place below local `x`, through the child
    /// groups `path`, with runtime-chosen indices (a bounds failure aborts
    /// safely). The inline steps of the place add no group (`erase.rs`). A
    /// `Borrow` is the case with no path.
    BorrowPath { dst: Var, x: Local, path: Seq<Label> },
    /// B2+: `cdst` holds the closure values `cs` (a vector or a tuple of
    /// closures). It gets a copy of the captured pointers of each closure
    /// value of `cs`, one list after the other. A run of `cdst` can run any
    /// of them, so it passes all of these pointers.
    JoinClo { cdst: CVar, cs: Seq<CVar> },
    /// `dst = *src.p`: a load of a reference that the referent of `src`
    /// holds, at an inline place `p` of the referent or at a place that the
    /// referent owns (`copy (*r).V.0`, `copy (*r)[i]`). The heap of this
    /// model holds no references. So the reference variable `held` stands
    /// for the reference in that slot (the variable of the slot or of the
    /// value of the referent: `docs/ir.md` 6.6). The load reads through
    /// `src`, so `src` must point to a live allocation. Then `dst` gets a
    /// copy of `held`.
    Load { dst: Var, src: Var, held: Var },
}

/// A perform of an effect that the handler `h` handles.
pub open spec fn perform(h: CVar, args: Seq<(Var, bool)>, ret: Option<Ret>) -> Instr {
    Instr::Invoke { clo: h, args, ret, once: false }
}

/// A resume of the one-shot continuation `k`.
pub open spec fn resume(k: CVar, args: Seq<(Var, bool)>, ret: Option<Ret>) -> Instr {
    Instr::Invoke { clo: k, args, ret, once: true }
}

// ---------------------------------------------------------------------------
// Dynamic semantics
// ---------------------------------------------------------------------------

/// A pointer to the allocation at `a`.
pub open spec fn ptr_to(h: Heap, a: Addr) -> Ptr {
    Ptr { addr: a, stamp: h[a].stamp, ty: h[a].ty }
}

/// The pointer still designates the live allocation (and type) it was created for.
pub open spec fn live(s: DState, p: Ptr) -> bool {
    s.heap.contains_key(p.addr) && s.heap[p.addr].stamp == p.stamp && s.heap[p.addr].ty == p.ty
}

/// Variable `v` holds no live pointer.
pub open spec fn dangling(s: DState, v: Var) -> bool {
    !s.vars.contains_key(v) || !live(s, s.vars[v])
}

/// The captured pointers of the closure value `clo` are live.
pub open spec fn caps_live(s: DState, clo: CVar) -> bool {
    forall|j: int| 0 <= j < s.clos[clo].len() ==> live(s, #[trigger] s.clos[clo][j].0)
}

/// Undefined behaviour: dereferencing a dangling reference.
pub open spec fn ub(s: DState, i: Instr) -> bool {
    match i {
        Instr::Borrow { .. } => false,
        Instr::Copy { .. } => false,
        Instr::Child { src, .. } => dangling(s, src),
        Instr::Read { src, .. } => dangling(s, src),
        Instr::Write { src, .. } => dangling(s, src),
        Instr::Call { args, .. } => exists|k: int| 0 <= k < args.len() && #[trigger] dangling(s, args[k].0),
        Instr::MkClosure { .. } => false,
        Instr::Invoke { clo, args, .. } => {
            ||| !s.clos.contains_key(clo)
            ||| (exists|k: int| 0 <= k < args.len() && #[trigger] dangling(s, args[k].0))
            ||| !caps_live(s, clo)
        },
        Instr::Alloc { .. } => false,
        Instr::Free { .. } => false,
        Instr::CopyClo { .. } => false,
        Instr::CallClo { args, clos, .. } => {
            ||| (exists|k: int| 0 <= k < args.len() && #[trigger] dangling(s, args[k].0))
            ||| !clos_live(s, clos)
        },
        Instr::BorrowPath { .. } => false,
        Instr::JoinClo { .. } => false,
        Instr::Load { src, .. } => dangling(s, src),
    }
}

/// B2+: each closure value of `cs` exists, and its captured pointers are live.
pub open spec fn clos_live(s: DState, cs: Seq<CVar>) -> bool {
    forall|j: int| 0 <= j < cs.len() ==> s.clos.contains_key(#[trigger] cs[j]) && caps_live(s, cs[j])
}

/// B2+: the captured items of the closure values `cs`, one list after the
/// other, from the map `m` (the pointers of a run state or the groups of a
/// checker state).
pub open spec fn cat_clos<A>(m: Map<CVar, Seq<A>>, cs: Seq<CVar>) -> Seq<A>
    decreases cs.len(),
{
    if cs.len() == 0 {
        Seq::empty()
    } else {
        cat_clos(m, cs.drop_last()) + m[cs.last()]
    }
}

/// B2+: each closure value of `cs` is in the map `m`.
pub open spec fn has_clos<A>(m: Map<CVar, Seq<A>>, cs: Seq<CVar>) -> bool {
    forall|j: int| 0 <= j < cs.len() ==> m.contains_key(#[trigger] cs[j])
}

/// B2+: the map `m` after `JoinClo`: `cdst` gets the captured items of
/// each closure value of `cs`, one list after the other, if each one is
/// in `m`. Else `cdst` is gone.
pub open spec fn join_clos<A>(m: Map<CVar, Seq<A>>, cdst: CVar, cs: Seq<CVar>) -> Map<CVar, Seq<A>> {
    if has_clos(m, cs) {
        m.insert(cdst, cat_clos(m, cs))
    } else {
        m.remove(cdst)
    }
}

/// B2+: the pointers that a call with closure arguments passes: the
/// explicit arguments, then the captured pointers of each closure value.
pub open spec fn hcall_ptrs(s: DState, args: Seq<(Var, bool)>, cs: Seq<CVar>) -> Seq<(Ptr, bool)> {
    arg_ptrs(s, args) + cat_clos(s.clos, cs)
}

/// The pointers that a call passes: the pointer of each argument variable, with its mode.
pub open spec fn arg_ptrs(s: DState, args: Seq<(Var, bool)>) -> Seq<(Ptr, bool)> {
    Seq::new(args.len(), |k: int| (s.vars[args[k].0], args[k].1))
}

/// The pointers that an invoke passes: the explicit arguments, then the captured pointers.
pub open spec fn invoke_ptrs(s: DState, clo: CVar, args: Seq<(Var, bool)>) -> Seq<(Ptr, bool)> {
    arg_ptrs(s, args) + s.clos[clo]
}

/// `a` is the target of some mutable argument pointer.
pub open spec fn is_mut_root(ps: Seq<(Ptr, bool)>, a: Addr) -> bool {
    exists|k: int| 0 <= k < ps.len() && ps[k].1 && #[trigger] ps[k].0.addr == a
}

/// `c` is a strict descendant of `m` in the ownership tree.
pub open spec fn below(h: Heap, m: Addr, c: Addr) -> bool {
    exists|r: Route| r.len() > 0 && #[trigger] resolve(h, m, r) == Some(c)
}

/// `c` is a strict descendant of some mutable argument.
pub open spec fn below_mut(h: Heap, ps: Seq<(Ptr, bool)>, c: Addr) -> bool {
    exists|m: Addr| is_mut_root(ps, m) && #[trigger] below(h, m, c)
}

/// Everything a callee could possibly modify or free.
pub open spec fn footprint(h: Heap, ps: Seq<(Ptr, bool)>, a: Addr) -> bool {
    is_mut_root(ps, a) || below_mut(h, ps, a)
}

/// What an arbitrary callee may do to the heap. It is the most general effect
/// of code that (a) only reaches memory through its mutable arguments — there
/// are no globals and references are not stored in the heap — and (b) keeps
/// the ownership discipline. Inside its footprint it may mutate, move, free
/// and allocate at will.
pub open spec fn callee_effect(s: DState, ps: Seq<(Ptr, bool)>, h2: Heap, n2: Stamp) -> bool {
    let s2 = DState { heap: h2, next_stamp: n2, ..s };
    &&& wf(s2)
    &&& n2 >= s.next_stamp
    // frame: outside the footprint nothing changes
    &&& forall|a: Addr|
        #[trigger] s.heap.contains_key(a) && !footprint(s.heap, ps, a) ==> h2.contains_key(a) && h2[a]
            == s.heap[a]
    // the borrowed argument objects themselves cannot be destroyed (only their contents)
    &&& forall|m: Addr|
        is_mut_root(ps, m) && !below_mut(s.heap, ps, m) ==> #[trigger] h2.contains_key(m)
            && h2[m].stamp == s.heap[m].stamp && h2[m].ty == s.heap[m].ty
    // stamp honesty: an object is either the same allocation as before, or fresh
    &&& forall|a: Addr|
        #[trigger] h2.contains_key(a) ==> h2[a].stamp >= s.next_stamp || (s.heap.contains_key(a)
            && s.heap[a].stamp == h2[a].stamp && s.heap[a].ty == h2[a].ty)
}

/// The state after the callee effect, with the returned reference, if any.
pub open spec fn call_result(
    s: DState,
    ps: Seq<(Ptr, bool)>,
    ret: Option<Ret>,
    h2: Heap,
    n2: Stamp,
    s2: DState,
) -> bool {
    match ret {
        None => s2 == DState { heap: h2, next_stamp: n2, ..s },
        Some(r) => r.arg < ps.len() && exists|anc: Addr, down: Route, route: Route|
            #![trigger anchored(s.heap, anc, down, ps[r.arg as int].0.addr, r.up), resolve(h2, anc, route)]
            {
                let res = resolve(h2, anc, route);
                &&& anchored(s.heap, anc, down, ps[r.arg as int].0.addr, r.up)
                &&& labels(route) == labels(down) + r.path
                &&& res is Some
                &&& h2.contains_key(res->0)
                &&& s2 == DState { heap: h2, vars: s.vars.insert(r.dst, ptr_to(h2, res->0)), next_stamp: n2, ..s }
            },
    }
}

/// `anc` is the allocation `up` steps above `a` in heap `h`, and `down` is
/// the route from `anc` to `a` (the `in` form of a returned reference).
pub open spec fn anchored(h: Heap, anc: Addr, down: Route, a: Addr, up: nat) -> bool {
    &&& down.len() == up
    &&& resolve(h, anc, down) == Some(a)
}

/// A call that passes the pointers `ps`: some callee effect, then the result.
pub open spec fn call_step(s: DState, ps: Seq<(Ptr, bool)>, ret: Option<Ret>, s2: DState) -> bool {
    exists|h2: Heap, n2: Stamp| #[trigger] callee_effect(s, ps, h2, n2) && call_result(s, ps, ret, h2, n2, s2)
}

/// A one-shot invoke removes the closure value.
pub open spec fn consume(s: DState, clo: CVar, once: bool) -> DState {
    if once {
        DState { clos: s.clos.remove(clo), ..s }
    } else {
        s
    }
}

/// The pointer to the root allocation of local `x`, as a mutable argument:
/// the most general effect of a free of `x` on the allocations below it.
pub open spec fn free_ptrs(s: DState, x: Local) -> Seq<(Ptr, bool)> {
    seq![(ptr_to(s.heap, s.locals[x]), true)]
}

/// The state without local `x` and its root allocation.
pub open spec fn drop_local(s: DState, x: Local) -> DState {
    DState { heap: s.heap.remove(s.locals[x]), locals: s.locals.remove(x), ..s }
}

/// A new allocation `o` at the free address `a`, with the next stamp and no kids.
pub open spec fn fresh_obj(s: DState, a: Addr, o: Obj) -> bool {
    &&& !s.heap.contains_key(a)
    &&& o.stamp == s.next_stamp
    &&& o.kids.len() == 0
}

/// One (non-UB) execution step. Nondeterminism models unknown indices and
/// unknown callees.
pub open spec fn step(s: DState, i: Instr, s2: DState) -> bool {
    match i {
        Instr::Borrow { dst, x } => s.locals.contains_key(x) && s2 == DState {
            vars: s.vars.insert(dst, ptr_to(s.heap, s.locals[x])),
            ..s
        },
        Instr::Child { dst, src, label } => !dangling(s, src) && exists|idx: nat|
            {
                let res = #[trigger] kid_at(s.heap, s.vars[src].addr, (label, idx));
                res is Some && s2 == DState { vars: s.vars.insert(dst, ptr_to(s.heap, res->0)), ..s }
            },
        Instr::Copy { dst, src } => s2 == DState {
            vars: if s.vars.contains_key(src) {
                s.vars.insert(dst, s.vars[src])
            } else {
                s.vars.remove(dst)
            },
            ..s
        },
        Instr::Read { src, field } => !dangling(s, src) && field < s.heap[s.vars[src].addr].data.len()
            && s2 == s,
        Instr::Write { src, field, val } => {
            let a = s.vars[src].addr;
            let o = s.heap[a];
            !dangling(s, src) && field < o.data.len() && s2 == DState {
                heap: s.heap.insert(a, Obj { data: o.data.update(field as int, val), ..o }),
                ..s
            }
        },
        Instr::Call { args, ret } => (forall|k: int| 0 <= k < args.len() ==> !#[trigger] dangling(s, args[k].0))
            && call_step(s, arg_ptrs(s, args), ret, s2),
        Instr::MkClosure { clo, caps } => (forall|k: int|
            0 <= k < caps.len() ==> #[trigger] s.vars.contains_key(caps[k].0)) && s2 == DState {
            clos: s.clos.insert(clo, arg_ptrs(s, caps)),
            ..s
        },
        Instr::Invoke { clo, args, ret, once } => {
            &&& s.clos.contains_key(clo)
            &&& forall|k: int| 0 <= k < args.len() ==> !#[trigger] dangling(s, args[k].0)
            &&& caps_live(s, clo)
            &&& call_step(consume(s, clo, once), invoke_ptrs(s, clo, args), ret, s2)
        },
        Instr::Alloc { x } => !s.locals.contains_key(x) && exists|a: Addr, o: Obj|
            #[trigger] fresh_obj(s, a, o) && s2 == DState {
                heap: s.heap.insert(a, o),
                locals: s.locals.insert(x, a),
                next_stamp: s.next_stamp + 1,
                ..s
            },
        // A free of `x`: first the effect of a callee that gets `x` as a
        // mutable argument (it can free anything below the root), then the
        // root goes away. The real free is one of these runs.
        Instr::Free { x } => s.locals.contains_key(x) && exists|sm: DState|
            #[trigger] call_step(s, free_ptrs(s, x), None, sm) && s2 == drop_local(sm, x),
        Instr::CopyClo { cdst, csrc } => s2 == DState {
            clos: if s.clos.contains_key(csrc) {
                s.clos.insert(cdst, s.clos[csrc])
            } else {
                s.clos.remove(cdst)
            },
            ..s
        },
        Instr::CallClo { args, clos, ret } => {
            &&& forall|k: int| 0 <= k < args.len() ==> !#[trigger] dangling(s, args[k].0)
            &&& clos_live(s, clos)
            &&& call_step(s, hcall_ptrs(s, args, clos), ret, s2)
        },
        Instr::BorrowPath { dst, x, path } => s.locals.contains_key(x) && exists|r: Route|
            {
                let res = #[trigger] resolve(s.heap, s.locals[x], r);
                labels(r) == path && res is Some && s2 == DState { vars: s.vars.insert(dst, ptr_to(s.heap, res->0)), ..s }
            },
        Instr::JoinClo { cdst, cs } => s2 == DState { clos: join_clos(s.clos, cdst, cs), ..s },
        Instr::Load { dst, src, held } => !dangling(s, src) && s2 == DState {
            vars: if s.vars.contains_key(held) {
                s.vars.insert(dst, s.vars[held])
            } else {
                s.vars.remove(dst)
            },
            ..s
        },
    }
}

// ---------------------------------------------------------------------------
// Static checker (group borrowing)
// ---------------------------------------------------------------------------

/// `local` followed by child-group labels, e.g. `d.rings*.gems*`.
pub struct Group {
    pub root: Local,
    pub path: Seq<Label>,
}

/// The checker's state: which locals exist, which reference variables are
/// currently valid (with their groups), and which closure values are valid
/// (with the groups and modes of their captured references).
pub struct SState {
    pub locals: Set<Local>,
    pub vars: Map<Var, Group>,
    pub clos: Map<CVar, Seq<(Group, bool)>>,
}

/// `g` is a strict child group of `p`.
pub open spec fn strict_child(g: Group, p: Group) -> bool {
    g.root == p.root && p.path.len() < g.path.len() && g.path.subrange(0, p.path.len() as int)
        == p.path
}

/// The groups and modes of a call's arguments.
pub open spec fn arg_groups(ss: SState, args: Seq<(Var, bool)>) -> Seq<(Group, bool)> {
    Seq::new(args.len(), |k: int| (ss.vars[args[k].0], args[k].1))
}

/// The groups and modes of an invoke's arguments: explicit, then captured.
pub open spec fn invoke_groups(ss: SState, clo: CVar, args: Seq<(Var, bool)>) -> Seq<(Group, bool)> {
    arg_groups(ss, args) + ss.clos[clo]
}

/// The group-borrowing invalidation rule: a call with argument groups `gs`
/// kills group `g` iff `g` is a strict child group of a mutable argument's group.
pub open spec fn killed(gs: Seq<(Group, bool)>, g: Group) -> bool {
    exists|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] strict_child(g, gs[k].0)
}

/// The reference variables that survive a call with argument groups `gs`.
pub open spec fn survivors(ss: SState, gs: Seq<(Group, bool)>) -> Map<Var, Group> {
    Map::new(ss.vars.dom().filter(|v: Var| !killed(gs, ss.vars[v])), |v: Var| ss.vars[v])
}

/// The call kills one of the captured groups `cg`.
pub open spec fn caps_killed(gs: Seq<(Group, bool)>, cg: Seq<(Group, bool)>) -> bool {
    exists|j: int| 0 <= j < cg.len() && killed(gs, #[trigger] cg[j].0)
}

/// The closure values that survive a call: a closure value points into the
/// groups of all its captured references, so the call kills it if it kills
/// one of them.
pub open spec fn clos_survivors(ss: SState, gs: Seq<(Group, bool)>) -> Map<CVar, Seq<(Group, bool)>> {
    Map::new(ss.clos.dom().filter(|c: CVar| !caps_killed(gs, ss.clos[c])), |c: CVar| ss.clos[c])
}

/// B2+: the groups and modes of the arguments of a call with closure
/// arguments: explicit, then the captured groups of each closure value.
pub open spec fn hcall_groups(ss: SState, args: Seq<(Var, bool)>, cs: Seq<CVar>) -> Seq<(Group, bool)> {
    arg_groups(ss, args) + cat_clos(ss.clos, cs)
}

/// The group `up` labels above group `g`.
pub open spec fn anchor_group(g: Group, up: nat) -> Group {
    Group { root: g.root, path: g.path.subrange(0, g.path.len() - up as int) }
}

/// A returned reference must come from an anchor that survives the call: the
/// group `up` labels above the group of the argument. With `up` 0, the
/// argument itself must survive. The argument can die when `up` is not 0
/// (the `in` form).
pub open spec fn ret_ok(gs: Seq<(Group, bool)>, ret: Option<Ret>) -> bool {
    match ret {
        None => true,
        Some(r) => {
            &&& r.arg < gs.len()
            &&& r.up <= gs[r.arg as int].0.path.len()
            &&& !killed(gs, anchor_group(gs[r.arg as int].0, r.up))
        },
    }
}

/// The checker state after a call with argument groups `gs`.
pub open spec fn post_call(ss: SState, gs: Seq<(Group, bool)>, ret: Option<Ret>) -> SState {
    let ss1 = SState { vars: survivors(ss, gs), clos: clos_survivors(ss, gs), ..ss };
    match ret {
        None => ss1,
        Some(r) => {
            let g = gs[r.arg as int].0;
            SState { vars: ss1.vars.insert(r.dst, Group { root: g.root, path: g.path + r.path }), ..ss1 }
        },
    }
}

/// A one-shot invoke removes the closure value from the checker state too.
pub open spec fn consume_s(ss: SState, clo: CVar, once: bool) -> SState {
    if once {
        SState { clos: ss.clos.remove(clo), ..ss }
    } else {
        ss
    }
}

/// The group of the root of local `x`.
pub open spec fn root_group(x: Local) -> Group {
    Group { root: x, path: Seq::empty() }
}

/// The checker state after a free of `x`: `x` is gone, and so is each
/// reference and each closure value with a group of root `x`.
pub open spec fn post_free(ss: SState, x: Local) -> SState {
    SState {
        locals: ss.locals.remove(x),
        vars: Map::new(ss.vars.dom().filter(|v: Var| ss.vars[v].root != x), |v: Var| ss.vars[v]),
        clos: Map::new(
            ss.clos.dom().filter(|c: CVar| forall|j: int| 0 <= j < ss.clos[c].len() ==> (#[trigger] ss.clos[c][j]).0.root != x),
            |c: CVar| ss.clos[c],
        ),
    }
}

/// The checker accepts instruction `i` in state `ss`.
pub open spec fn instr_ok(ss: SState, i: Instr) -> bool {
    match i {
        Instr::Borrow { x, .. } => ss.locals.contains(x),
        Instr::Child { src, .. } => ss.vars.contains_key(src),
        Instr::Copy { .. } => true,
        Instr::Read { src, .. } => ss.vars.contains_key(src),
        Instr::Write { src, .. } => ss.vars.contains_key(src),
        Instr::Call { args, ret } => {
            &&& forall|k: int| 0 <= k < args.len() ==> ss.vars.contains_key(#[trigger] args[k].0)
            &&& ret_ok(arg_groups(ss, args), ret)
        },
        Instr::MkClosure { caps, .. } => forall|k: int|
            0 <= k < caps.len() ==> ss.vars.contains_key(#[trigger] caps[k].0),
        Instr::Invoke { clo, args, ret, .. } => {
            &&& ss.clos.contains_key(clo)
            &&& forall|k: int| 0 <= k < args.len() ==> ss.vars.contains_key(#[trigger] args[k].0)
            &&& ret_ok(invoke_groups(ss, clo, args), ret)
        },
        Instr::Alloc { x } => !ss.locals.contains(x),
        Instr::Free { x } => ss.locals.contains(x),
        Instr::CopyClo { .. } => true,
        Instr::CallClo { args, clos, ret } => {
            &&& forall|k: int| 0 <= k < args.len() ==> ss.vars.contains_key(#[trigger] args[k].0)
            &&& forall|j: int| 0 <= j < clos.len() ==> ss.clos.contains_key(#[trigger] clos[j])
            &&& ret_ok(hcall_groups(ss, args, clos), ret)
        },
        Instr::BorrowPath { x, .. } => ss.locals.contains(x),
        Instr::JoinClo { .. } => true,
        Instr::Load { src, .. } => ss.vars.contains_key(src),
    }
}

/// The checker state after instruction `i`.
pub open spec fn post(ss: SState, i: Instr) -> SState {
    match i {
        Instr::Borrow { dst, x } => SState {
            vars: ss.vars.insert(dst, Group { root: x, path: Seq::empty() }),
            ..ss
        },
        Instr::Child { dst, src, label } => SState {
            vars: ss.vars.insert(
                dst,
                Group { root: ss.vars[src].root, path: ss.vars[src].path.push(label) },
            ),
            ..ss
        },
        Instr::Copy { dst, src } => SState {
            vars: if ss.vars.contains_key(src) {
                ss.vars.insert(dst, ss.vars[src])
            } else {
                ss.vars.remove(dst)
            },
            ..ss
        },
        Instr::Read { .. } => ss,
        Instr::Write { .. } => ss,
        Instr::Call { args, ret } => post_call(ss, arg_groups(ss, args), ret),
        Instr::MkClosure { clo, caps } => SState { clos: ss.clos.insert(clo, arg_groups(ss, caps)), ..ss },
        Instr::Invoke { clo, args, ret, once } => post_call(
            consume_s(ss, clo, once),
            invoke_groups(ss, clo, args),
            ret,
        ),
        Instr::Alloc { x } => SState { locals: ss.locals.insert(x), ..ss },
        Instr::Free { x } => post_free(ss, x),
        Instr::CopyClo { cdst, csrc } => SState {
            clos: if ss.clos.contains_key(csrc) {
                ss.clos.insert(cdst, ss.clos[csrc])
            } else {
                ss.clos.remove(cdst)
            },
            ..ss
        },
        Instr::CallClo { args, clos, ret } => post_call(ss, hcall_groups(ss, args, clos), ret),
        Instr::BorrowPath { dst, x, path } => SState { vars: ss.vars.insert(dst, Group { root: x, path }), ..ss },
        Instr::JoinClo { cdst, cs } => SState { clos: join_clos(ss.clos, cdst, cs), ..ss },
        Instr::Load { dst, held, .. } => SState {
            vars: if ss.vars.contains_key(held) {
                ss.vars.insert(dst, ss.vars[held])
            } else {
                ss.vars.remove(dst)
            },
            ..ss
        },
    }
}

/// Checker state before instruction `k`.
pub open spec fn ss_at(ss0: SState, prog: Seq<Instr>, k: nat) -> SState
    decreases k,
{
    if k == 0 {
        ss0
    } else {
        post(ss_at(ss0, prog, (k - 1) as nat), prog[k - 1])
    }
}

/// The checker accepts each instruction of `prog`.
pub open spec fn check(ss0: SState, prog: Seq<Instr>) -> bool {
    forall|k: nat| k < prog.len() ==> #[trigger] instr_ok(ss_at(ss0, prog, k), prog[k as int])
}

/// A trace of `prog` from `trace[0]` (possibly stopped early, e.g. by a safe abort).
pub open spec fn is_trace(prog: Seq<Instr>, trace: Seq<DState>) -> bool {
    &&& 1 <= trace.len() <= prog.len() + 1
    &&& forall|k: int| 0 <= k < trace.len() - 1 ==> step(#[trigger] trace[k], prog[k], trace[k + 1])
}

} // verus!
