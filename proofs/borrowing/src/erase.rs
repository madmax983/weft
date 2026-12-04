//! # B3 to B1: inline steps add no group
//!
//! B1 (`model.rs`, `cfg.rs`) has groups of a root and a path of child-group
//! labels. B3 (`layout.rs`) has places with inline steps: a `Field` (stable),
//! a `Variant` payload (inline, unstable), and the kid hops. This file lifts
//! the B1 CFG theorem to B3 programs: the B1 view of a B3 program erases the
//! inline path of each pointer. An interior pointer becomes a pointer to its
//! allocation, and a place becomes the group of its root and its hop labels.
//!
//! * `erase_ptr`, `erase_state`: the B1 view of a pointer and of a state.
//! * `erase_instr`: the B1 view of an instruction. `Field` and `Variant` are a
//!   `Copy` (the pointer keeps its allocation). `Read` is a `Call` with an
//!   immutable argument, `Write` a `Call` with a mutable argument (B1 data
//!   has no types, and a call can change the data of a mutable argument).
//!   The other instructions stay.
//! * `lemma_erase_step`: each B3 step is a B1 step of the erased
//!   instruction, from the erased state to the erased state.
//! * `layout_cfg_no_uaf`: if the B1 checker accepts the erased CFG (with an
//!   annotation in which the source of each `Field` and `Variant` is valid),
//!   then no run of the B3 CFG goes through a pointer to an allocation that
//!   is gone (no use after free).
//!
//! So a checker that gives a reference the group of the steps into child
//! groups of its place, and treats each inline step as a copy, is sound for
//! the use after free of the layout model. Type confusion through a variant
//! that is not active is outside the B1 view: the B3 rule (`lkills`, a
//! `Variant` step is unstable) excludes it, and `layout_soundness` proves it
//! for straight-line programs.

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;
use crate::progress::*;
use crate::layout::*;
use crate::layout_proof::*;

verus! {

// ---------------------------------------------------------------------------
// The B1 view
// ---------------------------------------------------------------------------

/// The B1 pointer of an interior pointer: its allocation.
pub open spec fn erase_ptr(p: IPtr) -> Ptr {
    Ptr { addr: p.addr, stamp: p.stamp, ty: p.ty }
}

/// The B1 state of a B3 state: the same heap and locals, the allocation of
/// each pointer, and no closure values.
pub open spec fn erase_state(s: LState) -> DState {
    DState {
        heap: s.heap,
        locals: s.locals,
        vars: Map::new(s.vars.dom(), |v: Var| erase_ptr(s.vars[v])),
        clos: Map::empty(),
        next_stamp: s.next_stamp,
    }
}

/// The B1 instruction of a B3 instruction.
pub open spec fn erase_instr(i: LInstr) -> Instr {
    match i {
        LInstr::Borrow { dst, x } => Instr::Borrow { dst, x },
        LInstr::Field { dst, src, .. } => Instr::Copy { dst, src },
        LInstr::Variant { dst, src, .. } => Instr::Copy { dst, src },
        LInstr::Child { dst, src, label } => Instr::Child { dst, src, label },
        LInstr::Copy { dst, src } => Instr::Copy { dst, src },
        LInstr::Read { src, .. } => Instr::Call { args: seq![(src, false)], ret: None },
        LInstr::Write { src, .. } => Instr::Call { args: seq![(src, true)], ret: None },
        LInstr::Call { args } => Instr::Call { args, ret: None },
    }
}

/// A CFG of the layout model. Node 0 is the entry.
pub struct LNode {
    pub instr: LInstr,
    pub succs: Seq<nat>,
}

/// A CFG of B3 instructions.
pub type LCfg = Seq<LNode>;

/// The B1 CFG of a B3 CFG: the same edges, the erased instructions.
pub open spec fn erase_cfg(c: LCfg) -> Cfg {
    Seq::new(c.len(), |n: int| Node { instr: erase_instr(c[n].instr), succs: c[n].succs })
}

/// A run of a B3 CFG that follows its edges. Node `path[k]` runs in state `trace[k]`.
pub open spec fn is_lcfg_trace(sc: Schema, c: LCfg, path: Seq<nat>, trace: Seq<LState>) -> bool {
    &&& 1 <= trace.len()
    &&& path.len() == trace.len()
    &&& path[0] == 0
    &&& forall|k: int| 0 <= k < path.len() ==> #[trigger] path[k] < c.len()
    &&& forall|k: int|
        0 <= k < trace.len() - 1 ==> lstep(sc, #[trigger] trace[k], c[path[k] as int].instr, trace[k + 1])
            && c[path[k] as int].succs.contains(path[k + 1])
}

/// The B1 run of a B3 run.
pub open spec fn erase_trace(t: Seq<LState>) -> Seq<DState> {
    Seq::new(t.len(), |k: int| erase_state(t[k]))
}

/// The pointer of `v` does not point to the allocation that it was made
/// for: that allocation is gone (or `v` holds no pointer).
pub open spec fn ldead(s: LState, v: Var) -> bool {
    ||| !s.vars.contains_key(v)
    ||| !s.heap.contains_key(s.vars[v].addr)
    ||| s.heap[s.vars[v].addr].stamp != s.vars[v].stamp
    ||| s.heap[s.vars[v].addr].ty != s.vars[v].ty
}

/// A use after free: the instruction goes through a dead pointer.
pub open spec fn luaf(s: LState, i: LInstr) -> bool {
    match i {
        LInstr::Borrow { .. } => false,
        LInstr::Copy { .. } => false,
        LInstr::Field { src, .. } => ldead(s, src),
        LInstr::Variant { src, .. } => ldead(s, src),
        LInstr::Child { src, .. } => ldead(s, src),
        LInstr::Read { src, .. } => ldead(s, src),
        LInstr::Write { src, .. } => ldead(s, src),
        LInstr::Call { args } => exists|k: int| 0 <= k < args.len() && #[trigger] ldead(s, args[k].0),
    }
}

/// The source of each `Field` and `Variant` is valid in the checker state
/// of its node. B1 has no instruction that goes through a pointer and copies
/// it, so the erased `Copy` does not ask for it. The Weft facts have it: the
/// source is a use of the node (`uses`), and W0301 accepts only valid uses.
pub open spec fn inline_srcs_ok(c: LCfg, ann: Seq<SState>) -> bool {
    forall|n: int|
        0 <= n < c.len() ==> match #[trigger] c[n].instr {
            LInstr::Field { src, .. } => ann[n].vars.contains_key(src),
            LInstr::Variant { src, .. } => ann[n].vars.contains_key(src),
            _ => true,
        }
}

// ---------------------------------------------------------------------------
// Lemmas
// ---------------------------------------------------------------------------

/// The heap of a B3 state is a forest, so its B1 state is well formed.
pub proof fn lemma_erase_wf(s: LState)
    requires
        heap_wf(s.heap, s.locals, s.next_stamp),
    ensures
        wf(erase_state(s)),
{
    let d = DState { heap: s.heap, locals: s.locals, vars: Map::empty(), clos: Map::empty(), next_stamp: s.next_stamp };
    assert(wf(d));
    let e = erase_state(s);
    assert(e.heap == d.heap && e.locals == d.locals && e.next_stamp == d.next_stamp);
}

/// A dead pointer in B3 is a dangling variable in B1.
pub proof fn lemma_erase_dead(s: LState, v: Var)
    ensures
        ldead(s, v) == dangling(erase_state(s), v),
{
    let e = erase_state(s);
    if s.vars.contains_key(v) {
        assert(e.vars.contains_key(v));
        assert(e.vars[v] == erase_ptr(s.vars[v]));
    } else {
        assert(!e.vars.contains_key(v));
    }
}

/// A B3 step keeps the forest and the layout.
pub proof fn lemma_lwf_step(sc: Schema, s: LState, i: LInstr, s2: LState)
    requires
        lwf(sc, s),
        lstep(sc, s, i, s2),
    ensures
        lwf(sc, s2),
{
    match i {
        LInstr::Write { src, path, val } => {
            let p = s.vars[src];
            let a = p.addr;
            let h = s.heap;
            let h2 = s2.heap;
            lemma_heap_wf_facts(s.heap, s.locals, s.next_stamp);
            assert(h2.dom() =~= h.dom());
            assert forall|b: Addr| #[trigger] h.contains_key(b) implies h2[b].kids == h[b].kids
                && h2[b].stamp == h[b].stamp && h2[b].ty == h[b].ty by {}
            assert forall|b: Addr, k: int, c: Addr| #[trigger] owns(h2, b, k, c) == owns(h, b, k, c) by {}
            assert(heap_wf(h2, s2.locals, s2.next_stamp));
            assert(layout_wf(sc, h2)) by {
                assert forall|b: Addr| #[trigger] h2.contains_key(b) implies {
                    &&& sc.contains_key(h2[b].ty)
                    &&& h2[b].data.len() == sc[h2[b].ty].size
                    &&& forall|k: int|
                        0 <= k < h2[b].kids.len() ==> sc[h2[b].ty].kids.contains_key(#[trigger] h2[b].kids[k].0)
                            && h2[h2[b].kids[k].1].ty == sc[h2[b].ty].kids[h2[b].kids[k].0].1
                } by {
                    assert forall|k: int| 0 <= k < h2[b].kids.len() implies sc[h2[b].ty].kids.contains_key(#[trigger] h2[b].kids[k].0)
                        && h2[h2[b].kids[k].1].ty == sc[h2[b].ty].kids[h2[b].kids[k].0].1 by {
                        assert(h.contains_key(h[b].kids[k].1));
                    }
                }
            }
        },
        LInstr::Call { args } => {},
        _ => {},
    }
}

/// The pointers of a call: the B1 pointers are the erased B3 pointers.
proof fn lemma_erase_ptrs(s: LState, args: Seq<(Var, bool)>)
    requires
        forall|k: int| 0 <= k < args.len() ==> s.vars.contains_key(#[trigger] args[k].0),
    ensures
        arg_ptrs(erase_state(s), args).len() == lptrs(s, args).len(),
        forall|k: int|
            #![trigger arg_ptrs(erase_state(s), args)[k]]
            0 <= k < args.len() ==> arg_ptrs(erase_state(s), args)[k] == (
                erase_ptr(lptrs(s, args)[k].0),
                lptrs(s, args)[k].1,
            ),
{
    let e = erase_state(s);
    assert forall|k: int| 0 <= k < args.len() implies arg_ptrs(e, args)[k] == (
        erase_ptr(lptrs(s, args)[k].0),
        lptrs(s, args)[k].1,
    ) by {
        assert(s.vars.contains_key(args[k].0));
        assert(e.vars[args[k].0] == erase_ptr(s.vars[args[k].0]));
    }
}

/// What a B3 callee can free, a B1 callee can free too: the B3 footprint is
/// inside the B1 footprint.
proof fn lemma_erase_fp(sc: Schema, h: Heap, ps3: Seq<(IPtr, bool)>, ps1: Seq<(Ptr, bool)>, a: Addr)
    requires
        ps1.len() == ps3.len(),
        forall|k: int| #![trigger ps1[k]] 0 <= k < ps1.len() ==> ps1[k] == (erase_ptr(ps3[k].0), ps3[k].1),
    ensures
        mut_target(ps3, a) ==> is_mut_root(ps1, a),
        full_fp(sc, h, ps3, a) ==> below_mut(h, ps1, a),
{
    if mut_target(ps3, a) {
        let k = choose|k: int| 0 <= k < ps3.len() && ps3[k].1 && #[trigger] ps3[k].0.addr == a;
        assert(ps1[k] == (erase_ptr(ps3[k].0), ps3[k].1));
        assert(ps1[k].0.addr == a);
    }
    if full_fp(sc, h, ps3, a) {
        let k = choose|k: int| 0 <= k < ps3.len() && ps3[k].1 && #[trigger] fbelow(sc, h, ps3[k].0.addr, ps3[k].0.fp, a);
        let m = ps3[k].0.addr;
        let r = choose|r: Route| r.len() > 0 && #[trigger] resolve(h, m, r) == Some(a) && owned_under(sc, h[m].ty, r[0].0, ps3[k].0.fp);
        assert(below(h, m, a));
        assert(ps1[k] == (erase_ptr(ps3[k].0), ps3[k].1));
        assert(ps1[k].0.addr == m);
        assert(is_mut_root(ps1, m));
    }
}

/// A B3 call is a B1 call with the erased pointers.
proof fn lemma_erase_call(sc: Schema, s: LState, args: Seq<(Var, bool)>, s2: LState)
    requires
        lwf(sc, s),
        lstep(sc, s, LInstr::Call { args }, s2),
    ensures
        step(erase_state(s), Instr::Call { args, ret: None }, erase_state(s2)),
{
    let e = erase_state(s);
    let e2 = erase_state(s2);
    let h = s.heap;
    let ps3 = lptrs(s, args);
    let ps1 = arg_ptrs(e, args);
    assert forall|k: int| 0 <= k < args.len() implies s.vars.contains_key(#[trigger] args[k].0) by {
        assert(!ldangling(sc, s, args[k].0));
    }
    lemma_erase_ptrs(s, args);
    let (h2, n2) = choose|h2: Heap, n2: Stamp|
        #[trigger] lcallee_effect(sc, s, lptrs(s, args), h2, n2) && s2 == LState { heap: h2, next_stamp: n2, ..s };
    lemma_lwf_step(sc, s, LInstr::Call { args }, s2);
    lemma_erase_wf(s2);
    assert(DState { heap: h2, next_stamp: n2, ..e } == e2) by {
        assert(e2.vars =~= e.vars);
    }
    assert forall|k: int| 0 <= k < args.len() implies !#[trigger] dangling(e, args[k].0) by {
        assert(!ldangling(sc, s, args[k].0));
        lemma_erase_dead(s, args[k].0);
    }
    // The frame of B1.
    assert forall|a: Addr| #[trigger] h.contains_key(a) && !footprint(h, ps1, a) implies h2.contains_key(a) && h2[a]
        == h[a] by {
        lemma_erase_fp(sc, h, ps3, ps1, a);
    }
    // The argument objects of B1.
    assert forall|m: Addr| is_mut_root(ps1, m) && !below_mut(h, ps1, m) implies #[trigger] h2.contains_key(m)
        && h2[m].stamp == h[m].stamp && h2[m].ty == h[m].ty by {
        lemma_erase_fp(sc, h, ps3, ps1, m);
        let k = choose|k: int| 0 <= k < ps1.len() && ps1[k].1 && #[trigger] ps1[k].0.addr == m;
        assert(ps1[k] == (erase_ptr(ps3[k].0), ps3[k].1));
        assert(mut_target(ps3, m));
        assert(!ldangling(sc, s, args[k].0));
        assert(h.contains_key(m));
    }
    assert(callee_effect(e, ps1, h2, n2));
    assert(call_result(e, ps1, None, h2, n2, e2));
}

/// **The B1 view of a step.** Each B3 step is a B1 step of the erased
/// instruction, from the erased state to the erased state.
pub proof fn lemma_erase_step(sc: Schema, s: LState, i: LInstr, s2: LState)
    requires
        lwf(sc, s),
        lstep(sc, s, i, s2),
    ensures
        step(erase_state(s), erase_instr(i), erase_state(s2)),
{
    let e = erase_state(s);
    let e2 = erase_state(s2);
    lemma_erase_wf(s);
    match i {
        LInstr::Borrow { dst, x } => {
            assert(e2.vars =~= e.vars.insert(dst, ptr_to(e.heap, e.locals[x])));
        },
        LInstr::Field { dst, src, f } => {
            assert(s.vars.contains_key(src));
            assert(e.vars.contains_key(src));
            assert(e2.vars =~= e.vars.insert(dst, e.vars[src]));
        },
        LInstr::Variant { dst, src, v } => {
            assert(s.vars.contains_key(src));
            assert(e.vars.contains_key(src));
            assert(e2.vars =~= e.vars.insert(dst, e.vars[src]));
        },
        LInstr::Child { dst, src, label } => {
            let idx = choose|idx: nat|
                {
                    let res = #[trigger] kid_at(s.heap, s.vars[src].addr, (label, idx));
                    res is Some && s2 == LState { vars: s.vars.insert(dst, lptr_to(s.heap, res->0)), ..s }
                };
            let res = kid_at(s.heap, s.vars[src].addr, (label, idx));
            assert(s.vars.contains_key(src));
            assert(e.vars[src].addr == s.vars[src].addr);
            lemma_erase_dead(s, src);
            assert(e2.vars =~= e.vars.insert(dst, ptr_to(e.heap, res->0)));
            assert(kid_at(e.heap, e.vars[src].addr, (label, idx)) == res);
        },
        LInstr::Copy { dst, src } => {
            if s.vars.contains_key(src) {
                assert(e2.vars =~= e.vars.insert(dst, e.vars[src]));
            } else {
                assert(e2.vars =~= e.vars.remove(dst));
            }
        },
        LInstr::Read { src, path } => {
            let args = seq![(src, false)];
            let ps = arg_ptrs(e, args);
            assert(s.vars.contains_key(src));
            lemma_erase_dead(s, src);
            assert(!dangling(e, args[0].0));
            assert(ps[0].0 == e.vars[src]);
            assert forall|k: int| 0 <= k < ps.len() implies e.heap.contains_key(#[trigger] ps[k].0.addr) by {
                assert(k == 0);
            }
            lemma_identity_effect(e, ps);
            assert(e2 == e) by {
                assert(e2.vars =~= e.vars);
            }
            assert(DState { heap: e.heap, next_stamp: e.next_stamp, ..e } == e);
            assert(call_result(e, ps, None, e.heap, e.next_stamp, e2));
        },
        LInstr::Write { src, path, val } => {
            let args = seq![(src, true)];
            let ps = arg_ptrs(e, args);
            let p = s.vars[src];
            let a = p.addr;
            let h = s.heap;
            let h2 = s2.heap;
            assert(s.vars.contains_key(src));
            lemma_erase_dead(s, src);
            assert(!dangling(e, args[0].0));
            assert(ps[0].0 == e.vars[src]);
            assert(ps[0].0.addr == a && ps[0].1);
            assert(is_mut_root(ps, a));
            lemma_lwf_step(sc, s, i, s2);
            lemma_erase_wf(s2);
            assert(DState { heap: h2, next_stamp: e.next_stamp, ..e } == e2) by {
                assert(e2.vars =~= e.vars);
            }
            assert forall|b: Addr| #[trigger] h.contains_key(b) && !footprint(h, ps, b) implies h2.contains_key(b)
                && h2[b] == h[b] by {
                assert(b != a);
            }
            assert forall|m: Addr| is_mut_root(ps, m) && !below_mut(h, ps, m) implies #[trigger] h2.contains_key(m)
                && h2[m].stamp == h[m].stamp && h2[m].ty == h[m].ty by {
                let k = choose|k: int| 0 <= k < ps.len() && ps[k].1 && #[trigger] ps[k].0.addr == m;
                assert(k == 0);
            }
            assert(callee_effect(e, ps, h2, e.next_stamp));
            assert(call_result(e, ps, None, h2, e.next_stamp, e2));
        },
        LInstr::Call { args } => {
            lemma_erase_call(sc, s, args, s2);
        },
    }
}

/// The forest and the layout hold at each state of a B3 run.
proof fn lemma_lwf_along(sc: Schema, c: LCfg, path: Seq<nat>, trace: Seq<LState>, k: nat)
    requires
        lwf(sc, trace[0]),
        is_lcfg_trace(sc, c, path, trace),
        k < trace.len(),
    ensures
        lwf(sc, trace[k as int]),
    decreases k,
{
    if k > 0 {
        let km = (k - 1) as int;
        lemma_lwf_along(sc, c, path, trace, km as nat);
        lemma_lwf_step(sc, trace[km], c[path[km] as int].instr, trace[km + 1]);
    }
}

/// The erased run of a B3 run is a run of the erased CFG.
pub proof fn lemma_erase_trace(sc: Schema, c: LCfg, path: Seq<nat>, trace: Seq<LState>)
    requires
        lwf(sc, trace[0]),
        is_lcfg_trace(sc, c, path, trace),
    ensures
        is_cfg_trace(erase_cfg(c), path, erase_trace(trace)),
{
    let ec = erase_cfg(c);
    let et = erase_trace(trace);
    assert forall|k: int| 0 <= k < path.len() implies #[trigger] path[k] < ec.len() by {
        assert(path[k] < c.len());
    }
    assert forall|k: int| 0 <= k < et.len() - 1 implies step(#[trigger] et[k], ec[path[k] as int].instr, et[k + 1])
        && ec[path[k] as int].succs.contains(path[k + 1]) by {
        assert(path[k] < c.len());
        lemma_lwf_along(sc, c, path, trace, k as nat);
        assert(lstep(sc, trace[k], c[path[k] as int].instr, trace[k + 1]));
        lemma_erase_step(sc, trace[k], c[path[k] as int].instr, trace[k + 1]);
    }
}

// ---------------------------------------------------------------------------
// Main theorem
// ---------------------------------------------------------------------------

/// **B1 soundness for B3 places.** If the B1 checker accepts the erased CFG
/// (the group of each reference is its root and its hop labels; each inline
/// step is a copy), then no run of the B3 CFG goes through a pointer whose
/// allocation is gone.
pub proof fn layout_cfg_no_uaf(
    sc: Schema,
    c: LCfg,
    ss0: SState,
    ann: Seq<SState>,
    path: Seq<nat>,
    trace: Seq<LState>,
)
    requires
        lwf(sc, trace[0]),
        inv(erase_state(trace[0]), ss0),
        cfg_check(erase_cfg(c), ss0, ann),
        inline_srcs_ok(c, ann),
        is_lcfg_trace(sc, c, path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] luaf(trace[k], c[path[k] as int].instr),
{
    let ec = erase_cfg(c);
    let et = erase_trace(trace);
    lemma_erase_trace(sc, c, path, trace);
    assert(et[0] == erase_state(trace[0]));
    cfg_soundness(ec, ss0, ann, path, et);
    assert forall|k: int| 0 <= k < trace.len() implies !#[trigger] luaf(trace[k], c[path[k] as int].instr) by {
        let n = path[k] as int;
        assert(path[k] < c.len());
        let s = trace[k];
        assert(et[k] == erase_state(s));
        assert(!ub(et[k], ec[n].instr));
        assert(ec[n].instr == erase_instr(c[n].instr));
        match c[n].instr {
            LInstr::Field { src, .. } => {
                lemma_cfg_inv_along(ec, ss0, ann, path, et, k as nat);
                assert(ann[n].vars.contains_key(src));
                assert(ref_ok(et[k], ann[n].vars[src], src));
                lemma_erase_dead(s, src);
                assert(!dangling(et[k], src));
            },
            LInstr::Variant { src, .. } => {
                lemma_cfg_inv_along(ec, ss0, ann, path, et, k as nat);
                assert(ann[n].vars.contains_key(src));
                assert(ref_ok(et[k], ann[n].vars[src], src));
                lemma_erase_dead(s, src);
                assert(!dangling(et[k], src));
            },
            LInstr::Child { src, .. } => {
                lemma_erase_dead(s, src);
            },
            LInstr::Read { src, .. } => {
                lemma_erase_dead(s, src);
                let args = seq![(src, false)];
                if dangling(et[k], src) {
                    assert(dangling(et[k], args[0].0));
                }
            },
            LInstr::Write { src, .. } => {
                lemma_erase_dead(s, src);
                let args = seq![(src, true)];
                if dangling(et[k], src) {
                    assert(dangling(et[k], args[0].0));
                }
            },
            LInstr::Call { args } => {
                assert forall|j: int| 0 <= j < args.len() implies !#[trigger] ldead(s, args[j].0) by {
                    lemma_erase_dead(s, args[j].0);
                    if ldead(s, args[j].0) {
                        assert(dangling(et[k], args[j].0));
                        assert(ub(et[k], erase_instr(c[n].instr)));
                    }
                }
            },
            _ => {},
        }
        assert(!luaf(trace[k], c[path[k] as int].instr));
    }
}

} // verus!
