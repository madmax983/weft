//! # B4+. Task separation by accesses, on CFGs, with spawn and join
//!
//! B4 (`tasks.rs`) compares the mutable footprint of one task with the groups
//! that the other task *holds*. W0405 compares *accesses*: the writes of one
//! task against the reads and writes of the other task. This file proves the
//! access-based rule.
//!
//! * `separated_acc`: no group that one task writes (a `mut` argument of a
//!   call, of an invoke or of a `CallClo`, the target of a `Write`) overlaps
//!   a group that the other task accesses (a source of `Child`, `Read` or
//!   `Write`, an argument of a call, a capture of a closure value, an
//!   argument or a capture of an invoke, an argument or a closure capture of
//!   a `CallClo`). A `CopyClo` accesses nothing. A task can hold a reference
//!   into a group that the other task writes. It must not use the reference.
//! * `task_soundness`: two tasks run interleaved, each one on its own CFG with
//!   an annotation that `cfg_check` accepts. If `separated_acc` holds in the
//!   two directions, then no pending instruction has UB, and the pending
//!   instructions of the two tasks do not race (`acc_race_free`).
//! * `task_soundness_spawn`: a parent CFG starts a child task at its `spawn`
//!   nodes and waits for it at its `join` nodes. `act` is a set of parent
//!   nodes that is closed under the rules of `active` in `spec/weft.dl`. The
//!   rule `w0405` checks the parent accesses at each node of `act` against
//!   the writes of the child, and the parent writes against the accesses of
//!   the child. The spawn is a mutation of the child writes for the parent
//!   checker (`spawn_kill`). Then no pending instruction of the parent or of
//!   the child has UB, and they do not race.
//!
//! The proof idea. The other task can write a group `g`. A reference into a
//! strict child group of `g` can then become dangling. The invariant of each
//! task drops these references (`filt`). The task does not use them: a use
//! is an access, and its group overlaps `g`. The frame lemma keeps all other
//! references valid, also a reference into `g` or into a group above `g`.
//!
//! `Alloc` and `Free` (B1+) change the locals. The tasks share the locals,
//! and the invariant `inv` compares the locals of the checker with the run
//! time locals. So the code that runs at the same time as another task has no
//! `Alloc` and no `Free` (`cfg_no_frees`, `pno_frees`). The parent can
//! allocate and free outside the window of the child. A callee frees only
//! below its mutable arguments, so the write groups cover each such free.

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;
use crate::tasks::{
    Task,
    TState,
    task,
    tview,
    other,
    overlap,
    eff_groups,
    mut_group,
    held,
    writes,
    reaches_from,
    lemma_step_locals,
    lemma_shared_overlap,
    lemma_eff_ok,
    lemma_args_ok_transfer_pub,
};

verus! {

// ---------------------------------------------------------------------------
// Accesses
// ---------------------------------------------------------------------------

/// Instruction `i` accesses group `h`: it reads or writes through a
/// reference in `h`, passes a reference in `h` to a callee, or captures it.
pub open spec fn acc_group(ss: SState, i: Instr, h: Group) -> bool {
    match i {
        Instr::Child { src, .. } => h == ss.vars[src],
        Instr::Read { src, .. } => h == ss.vars[src],
        Instr::Load { src, .. } => h == ss.vars[src],
        Instr::Write { src, .. } => h == ss.vars[src],
        Instr::BorrowPath { x, path, .. } => h == (Group { root: x, path }),
        Instr::Call { args, .. } => exists|k: int|
            0 <= k < args.len() && h == #[trigger] arg_groups(ss, args)[k].0,
        Instr::MkClosure { caps, .. } => exists|k: int|
            0 <= k < caps.len() && h == #[trigger] arg_groups(ss, caps)[k].0,
        Instr::Invoke { clo, args, .. } => exists|k: int|
            0 <= k < invoke_groups(ss, clo, args).len() && h == #[trigger] invoke_groups(ss, clo, args)[k].0,
        Instr::CallClo { args, clos, .. } => exists|k: int|
            0 <= k < hcall_groups(ss, args, clos).len() && h == #[trigger] hcall_groups(ss, args, clos)[k].0,
        _ => false,
    }
}

/// `i` is not an `Alloc` and not a `Free`.
pub open spec fn no_free(i: Instr) -> bool {
    !(i is Alloc) && !(i is Free)
}

/// No node of the CFG is an `Alloc` or a `Free`.
pub open spec fn cfg_no_frees(c: Cfg) -> bool {
    forall|n: int| 0 <= n < c.len() ==> no_free(#[trigger] c[n].instr)
}

/// Some node of the CFG writes group `g`.
pub open spec fn cwrites(c: Cfg, ann: Seq<SState>, g: Group) -> bool {
    exists|n: int| 0 <= n < c.len() && #[trigger] mut_group(ann[n], c[n].instr, g)
}

/// Some node of the CFG accesses group `h`.
pub open spec fn caccs(c: Cfg, ann: Seq<SState>, h: Group) -> bool {
    exists|n: int| 0 <= n < c.len() && #[trigger] acc_group(ann[n], c[n].instr, h)
}

/// **The access-based separation rule.** No group that task `a` writes
/// overlaps a group that task `b` accesses.
pub open spec fn separated_acc(ca: Cfg, anna: Seq<SState>, cb: Cfg, annb: Seq<SState>) -> bool {
    forall|g: Group, h: Group| #[trigger] cwrites(ca, anna, g) && #[trigger] caccs(cb, annb, h) ==> !overlap(g, h)
}

/// The write groups of a CFG, as a predicate.
pub open spec fn wr(c: Cfg, ann: Seq<SState>) -> spec_fn(Group) -> bool {
    |g: Group| cwrites(c, ann, g)
}

// ---------------------------------------------------------------------------
// The references that another task can make dangling
// ---------------------------------------------------------------------------

/// `h` is a strict child group of a group in `w`.
pub open spec fn hit(w: spec_fn(Group) -> bool, h: Group) -> bool {
    exists|g: Group| #[trigger] w(g) && strict_child(h, g)
}

/// A capture of a closure value is a strict child group of a group in `w`.
pub open spec fn caps_hit(w: spec_fn(Group) -> bool, cg: Seq<(Group, bool)>) -> bool {
    exists|j: int| 0 <= j < cg.len() && hit(w, #[trigger] cg[j].0)
}

/// The checker state without the references and the closure values that a
/// write of a group in `w` can make dangling.
pub open spec fn filt(ss: SState, w: spec_fn(Group) -> bool) -> SState {
    SState {
        vars: Map::new(ss.vars.dom().filter(|v: Var| !hit(w, ss.vars[v])), |v: Var| ss.vars[v]),
        clos: Map::new(ss.clos.dom().filter(|c: CVar| !caps_hit(w, ss.clos[c])), |c: CVar| ss.clos[c]),
        ..ss
    }
}

/// No reference and no closure value of `ss` is in a strict child group of a group in `w`.
pub open spec fn clean(ss: SState, w: spec_fn(Group) -> bool) -> bool {
    &&& forall|v: Var| #[trigger] ss.vars.contains_key(v) ==> !hit(w, ss.vars[v])
    &&& forall|c: CVar| #[trigger] ss.clos.contains_key(c) ==> !caps_hit(w, ss.clos[c])
}

/// No group that `i` accesses is a strict child group of a group in `w`.
pub open spec fn acc_free(ss: SState, i: Instr, w: spec_fn(Group) -> bool) -> bool {
    forall|h: Group| #[trigger] acc_group(ss, i, h) ==> !hit(w, h)
}

/// The step of `i` kills no group that the other task holds.
pub open spec fn no_kill(ss: SState, i: Instr, sso: SState) -> bool {
    forall|h: Group| #[trigger] held(sso, h) ==> !killed(eff_groups(ss, i), h)
}

// ---------------------------------------------------------------------------
// Data races
// ---------------------------------------------------------------------------

/// The step of `i` reads or writes allocation `a`, or passes a pointer to a
/// callee that can reach `a`.
pub open spec fn touches(s: DState, i: Instr, a: Addr) -> bool {
    match i {
        Instr::Child { src, .. } => reaches_from(s.heap, s.vars[src].addr, a),
        Instr::Read { src, .. } => reaches_from(s.heap, s.vars[src].addr, a),
        Instr::Write { src, .. } => reaches_from(s.heap, s.vars[src].addr, a),
        Instr::Call { args, .. } => exists|k: int|
            0 <= k < args.len() && #[trigger] reaches_from(s.heap, arg_ptrs(s, args)[k].0.addr, a),
        Instr::Invoke { clo, args, .. } => exists|k: int|
            0 <= k < invoke_ptrs(s, clo, args).len() && #[trigger] reaches_from(
                s.heap,
                invoke_ptrs(s, clo, args)[k].0.addr,
                a,
            ),
        Instr::CallClo { args, clos, .. } => exists|k: int|
            0 <= k < hcall_ptrs(s, args, clos).len() && #[trigger] reaches_from(
                s.heap,
                hcall_ptrs(s, args, clos)[k].0.addr,
                a,
            ),
        _ => false,
    }
}

/// No data race between two pending steps: the step of `i` writes or frees
/// nothing that the step of `j` of the other task touches.
pub open spec fn acc_race_free(s: DState, i: Instr, so: DState, j: Instr) -> bool {
    forall|a: Addr| #[trigger] writes(s, i, a) ==> !touches(so, j, a)
}

// ---------------------------------------------------------------------------
// Lemmas on groups
// ---------------------------------------------------------------------------

/// A write is an access.
pub proof fn lemma_mut_is_acc(ss: SState, i: Instr, g: Group)
    requires
        mut_group(ss, i, g),
    ensures
        acc_group(ss, i, g),
{
    let k = choose|k: int|
        0 <= k < eff_groups(ss, i).len() && eff_groups(ss, i)[k].1 && #[trigger] eff_groups(ss, i)[k].0 == g;
    match i {
        Instr::Call { args, .. } => {
            assert(g == arg_groups(ss, args)[k].0);
        },
        Instr::Invoke { clo, args, .. } => {
            assert(g == invoke_groups(ss, clo, args)[k].0);
        },
        Instr::CallClo { args, clos, .. } => {
            assert(g == hcall_groups(ss, args, clos)[k].0);
        },
        Instr::Write { src, .. } => {
            assert(eff_groups(ss, i)[0].0 == ss.vars[src]);
        },
        _ => {},
    }
}

/// A strict child group overlaps its parent group.
pub proof fn lemma_strict_child_overlap(h: Group, g: Group)
    requires
        strict_child(h, g),
    ensures
        overlap(g, h),
{
    assert(g.path.is_prefix_of(h.path));
}

/// A group below `p` that is a strict child group of `g` gives an overlap of `g` and `p`.
pub proof fn lemma_ext_overlap(p: Group, ext: Seq<Label>, g: Group)
    requires
        strict_child(Group { root: p.root, path: p.path + ext }, g),
    ensures
        overlap(g, p),
{
    let q = p.path + ext;
    if g.path.len() <= p.path.len() {
        assert(g.path =~= p.path.subrange(0, g.path.len() as int)) by {
            assert forall|j: int| 0 <= j < g.path.len() implies g.path[j] == p.path[j] by {
                assert(q.subrange(0, g.path.len() as int)[j] == q[j]);
            }
        }
    } else {
        assert(p.path =~= g.path.subrange(0, p.path.len() as int)) by {
            assert forall|j: int| 0 <= j < p.path.len() implies g.path[j] == p.path[j] by {
                assert(q.subrange(0, g.path.len() as int)[j] == q[j]);
            }
        }
    }
}

/// A sub-state of a clean state is clean.
pub proof fn lemma_clean_sub(a: SState, b: SState, w: spec_fn(Group) -> bool)
    requires
        sub_state(a, b),
        clean(b, w),
    ensures
        clean(a, w),
{
    assert forall|v: Var| #[trigger] a.vars.contains_key(v) implies !hit(w, a.vars[v]) by {
        assert(a.vars.dom().contains(v));
        assert(b.vars.contains_key(v));
    }
    assert forall|c: CVar| #[trigger] a.clos.contains_key(c) implies !caps_hit(w, a.clos[c]) by {
        assert(a.clos.dom().contains(c));
        assert(b.clos.contains_key(c));
    }
}

/// A variable of a sub-state is a variable of the larger state, with the same group.
proof fn lemma_sub_var(a: SState, b: SState, v: Var)
    requires
        sub_state(a, b),
        a.vars.dom().contains(v),
    ensures
        b.vars.dom().contains(v),
        b.vars[v] == a.vars[v],
{
    assert(a.vars.submap_of(b.vars));
    assert(b.vars.contains_key(v));
}

/// A closure value of a sub-state is a closure value of the larger state.
proof fn lemma_sub_clo(a: SState, b: SState, c: CVar)
    requires
        sub_state(a, b),
        a.clos.dom().contains(c),
    ensures
        b.clos.dom().contains(c),
        b.clos[c] == a.clos[c],
{
    assert(a.clos.submap_of(b.clos));
    assert(b.clos.contains_key(c));
}

/// The filter gives a clean sub-state.
pub proof fn lemma_filt_sub(ss: SState, w: spec_fn(Group) -> bool)
    ensures
        sub_state(filt(ss, w), ss),
        clean(filt(ss, w), w),
{
    let f = filt(ss, w);
    assert forall|v: Var| #[trigger] f.vars.contains_key(v) implies !hit(w, f.vars[v]) by {
        assert(f.vars.dom().contains(v));
    }
    assert forall|c: CVar| #[trigger] f.clos.contains_key(c) implies !caps_hit(w, f.clos[c]) by {
        assert(f.clos.dom().contains(c));
    }
}

/// A variable whose group is not hit stays in the filter.
proof fn lemma_filt_var(ss: SState, w: spec_fn(Group) -> bool, v: Var)
    requires
        ss.vars.contains_key(v),
        !hit(w, ss.vars[v]),
    ensures
        filt(ss, w).vars.contains_key(v),
        filt(ss, w).vars[v] == ss.vars[v],
{
    assert(ss.vars.dom().filter(|x: Var| !hit(w, ss.vars[x])).contains(v));
}

/// A closure value whose captures are not hit stays in the filter.
proof fn lemma_filt_clo(ss: SState, w: spec_fn(Group) -> bool, c: CVar)
    requires
        ss.clos.contains_key(c),
        !caps_hit(w, ss.clos[c]),
    ensures
        filt(ss, w).clos.contains_key(c),
        filt(ss, w).clos[c] == ss.clos[c],
{
    assert(ss.clos.dom().filter(|x: CVar| !caps_hit(w, ss.clos[x])).contains(c));
}

/// The variables in `args` stay in the filter if their groups are not hit.
proof fn lemma_filt_args(ss: SState, w: spec_fn(Group) -> bool, args: Seq<(Var, bool)>)
    requires
        forall|k: int| 0 <= k < args.len() ==> ss.vars.contains_key(#[trigger] args[k].0),
        forall|k: int| 0 <= k < args.len() ==> !hit(w, #[trigger] arg_groups(ss, args)[k].0),
    ensures
        forall|k: int| 0 <= k < args.len() ==> filt(ss, w).vars.contains_key(#[trigger] args[k].0),
        arg_groups(filt(ss, w), args) == arg_groups(ss, args),
{
    assert forall|k: int| 0 <= k < args.len() implies filt(ss, w).vars.contains_key(#[trigger] args[k].0)
        && filt(ss, w).vars[args[k].0] == ss.vars[args[k].0] by {
        assert(!hit(w, arg_groups(ss, args)[k].0));
        lemma_filt_var(ss, w, args[k].0);
    }
    assert(arg_groups(filt(ss, w), args) =~= arg_groups(ss, args));
}

/// An item of closure value `cs[j]` is an item of the list of all the
/// captures of `cs`.
proof fn lemma_cat_clos_idx<A>(m: Map<CVar, Seq<A>>, cs: Seq<CVar>, j: int, x: int) -> (r: int)
    requires
        0 <= j < cs.len(),
        0 <= x < m[cs[j]].len(),
    ensures
        0 <= r < cat_clos(m, cs).len(),
        cat_clos(m, cs)[r] == m[cs[j]][x],
    decreases cs.len(),
{
    let init = cs.drop_last();
    let pre = cat_clos(m, init);
    assert(cat_clos(m, cs) == pre + m[cs.last()]);
    if j == cs.len() - 1 {
        pre.len() + x
    } else {
        assert(init[j] == cs[j]);
        lemma_cat_clos_idx(m, init, j, x)
    }
}

/// Two maps that agree on the closure values `cs` give the same list of captures.
/// B2+: each item of `cat_clos(m, cs)` is an item of the list of one
/// closure value of `cs`.
proof fn lemma_cat_clos_from<A>(m: Map<CVar, Seq<A>>, cs: Seq<CVar>, r: int) -> (jx: (int, int))
    requires
        0 <= r < cat_clos(m, cs).len(),
    ensures
        0 <= jx.0 < cs.len(),
        0 <= jx.1 < m[cs[jx.0]].len(),
        cat_clos(m, cs)[r] == m[cs[jx.0]][jx.1],
    decreases cs.len(),
{
    let init = cs.drop_last();
    let pre = cat_clos(m, init);
    assert(cat_clos(m, cs) == pre + m[cs.last()]);
    if r < pre.len() {
        let (j, x) = lemma_cat_clos_from(m, init, r);
        assert(init[j] == cs[j]);
        (j, x)
    } else {
        (cs.len() - 1, r - pre.len())
    }
}

proof fn lemma_cat_clos_same<A>(m1: Map<CVar, Seq<A>>, m2: Map<CVar, Seq<A>>, cs: Seq<CVar>)
    requires
        forall|j: int| 0 <= j < cs.len() ==> m1[#[trigger] cs[j]] == m2[cs[j]],
    ensures
        cat_clos(m1, cs) == cat_clos(m2, cs),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let init = cs.drop_last();
        assert forall|j: int| 0 <= j < init.len() implies m1[#[trigger] init[j]] == m2[init[j]] by {
            assert(init[j] == cs[j]);
        }
        lemma_cat_clos_same(m1, m2, init);
        assert(m1[cs[cs.len() - 1]] == m2[cs[cs.len() - 1]]);
    }
}

/// The groups of an accepted instruction are the same in the filter, if
/// the filter keeps each group that the instruction accesses.
pub proof fn lemma_filt_instr(b: SState, i: Instr, w: spec_fn(Group) -> bool)
    requires
        instr_ok(b, i),
        acc_free(b, i, w),
        no_free(i),
    ensures
        instr_ok(filt(b, w), i),
        eff_groups(filt(b, w), i) == eff_groups(b, i),
        forall|h: Group| #[trigger] acc_group(filt(b, w), i, h) == acc_group(b, i, h),
        forall|g: Group| #[trigger] mut_group(filt(b, w), i, g) == mut_group(b, i, g),
{
    let f = filt(b, w);
    match i {
        Instr::Child { src, .. } => {
            assert(acc_group(b, i, b.vars[src]));
            lemma_filt_var(b, w, src);
        },
        Instr::Read { src, .. } => {
            assert(acc_group(b, i, b.vars[src]));
            lemma_filt_var(b, w, src);
        },
        Instr::Load { src, .. } => {
            assert(acc_group(b, i, b.vars[src]));
            lemma_filt_var(b, w, src);
        },
        Instr::Write { src, .. } => {
            assert(acc_group(b, i, b.vars[src]));
            lemma_filt_var(b, w, src);
            assert(eff_groups(f, i) =~= eff_groups(b, i));
        },
        Instr::Call { args, ret } => {
            assert forall|k: int| 0 <= k < args.len() implies !hit(w, #[trigger] arg_groups(b, args)[k].0) by {
                assert(acc_group(b, i, arg_groups(b, args)[k].0));
            }
            lemma_filt_args(b, w, args);
        },
        Instr::MkClosure { caps, .. } => {
            assert forall|k: int| 0 <= k < caps.len() implies !hit(w, #[trigger] arg_groups(b, caps)[k].0) by {
                assert(acc_group(b, i, arg_groups(b, caps)[k].0));
            }
            lemma_filt_args(b, w, caps);
        },
        Instr::Invoke { clo, args, ret, once } => {
            let ig = invoke_groups(b, clo, args);
            let ag = arg_groups(b, args);
            assert forall|k: int| 0 <= k < args.len() implies !hit(w, #[trigger] arg_groups(b, args)[k].0) by {
                assert(ig[k] == ag[k]);
                assert(acc_group(b, i, ig[k].0));
            }
            lemma_filt_args(b, w, args);
            assert(!caps_hit(w, b.clos[clo])) by {
                if caps_hit(w, b.clos[clo]) {
                    let j = choose|j: int| 0 <= j < b.clos[clo].len() && hit(w, #[trigger] b.clos[clo][j].0);
                    assert(ig[ag.len() + j] == b.clos[clo][j]);
                    assert(acc_group(b, i, ig[ag.len() + j].0));
                }
            }
            lemma_filt_clo(b, w, clo);
            assert(invoke_groups(f, clo, args) == ig);
        },
        Instr::CallClo { args, clos, ret } => {
            let hg = hcall_groups(b, args, clos);
            let ag = arg_groups(b, args);
            assert forall|k: int| 0 <= k < args.len() implies !hit(w, #[trigger] arg_groups(b, args)[k].0) by {
                assert(hg[k] == ag[k]);
                assert(acc_group(b, i, hg[k].0));
            }
            lemma_filt_args(b, w, args);
            assert forall|j: int| 0 <= j < clos.len() implies f.clos.contains_key(#[trigger] clos[j]) && f.clos[clos[j]]
                == b.clos[clos[j]] by {
                assert(b.clos.contains_key(clos[j]));
                assert(!caps_hit(w, b.clos[clos[j]])) by {
                    if caps_hit(w, b.clos[clos[j]]) {
                        let x = choose|x: int| 0 <= x < b.clos[clos[j]].len() && hit(w, #[trigger] b.clos[clos[j]][x].0);
                        let m = lemma_cat_clos_idx(b.clos, clos, j, x);
                        assert(hg[ag.len() + m] == cat_clos(b.clos, clos)[m]);
                        assert(acc_group(b, i, hg[ag.len() + m].0));
                    }
                }
                lemma_filt_clo(b, w, clos[j]);
            }
            lemma_cat_clos_same(f.clos, b.clos, clos);
            assert(hcall_groups(f, args, clos) == hg);
        },
        _ => {},
    }
}

/// **The filter and one step.** If `a` is accepted after `b` and `i`, and
/// `i` accesses no group that `w` can kill, then the filter of `a` is
/// accepted after the filter of `b` and `i`.
pub proof fn lemma_filt_step(a: SState, b: SState, i: Instr, w: spec_fn(Group) -> bool)
    requires
        sub_state(a, post(b, i)),
        instr_ok(b, i),
        acc_free(b, i, w),
        no_free(i),
    ensures
        sub_state(filt(a, w), post(filt(b, w), i)),
{
    let fa = filt(a, w);
    let fb = filt(b, w);
    let pb = post(b, i);
    let pf = post(fb, i);
    lemma_filt_instr(b, i, w);
    assert forall|v: Var| #[trigger] fa.vars.dom().contains(v) implies pf.vars.dom().contains(v) && fa.vars[v]
        == pf.vars[v] by {
        assert(a.vars.dom().contains(v) && !hit(w, a.vars[v]));
        lemma_sub_var(a, pb, v);
        match i {
            Instr::Borrow { dst, .. } => {
                if v != dst {
                    lemma_filt_var(b, w, v);
                }
            },
            Instr::Child { dst, src, .. } => {
                if v != dst {
                    lemma_filt_var(b, w, v);
                }
            },
            Instr::BorrowPath { dst, .. } => {
                if v != dst {
                    lemma_filt_var(b, w, v);
                }
            },
            Instr::Copy { dst, src } => {
                if v != dst {
                    if b.vars.contains_key(src) {
                        assert(pb.vars == b.vars.insert(dst, b.vars[src]));
                    } else {
                        assert(pb.vars == b.vars.remove(dst));
                    }
                    lemma_filt_var(b, w, v);
                    if fb.vars.contains_key(src) {
                        assert(pf.vars == fb.vars.insert(dst, fb.vars[src]));
                    } else {
                        assert(pf.vars == fb.vars.remove(dst));
                    }
                } else {
                    assert(b.vars.contains_key(src));
                    assert(pb.vars[dst] == b.vars[src]);
                    lemma_filt_var(b, w, src);
                }
            },
            Instr::Load { dst, held, .. } => {
                if v != dst {
                    if b.vars.contains_key(held) {
                        assert(pb.vars == b.vars.insert(dst, b.vars[held]));
                    } else {
                        assert(pb.vars == b.vars.remove(dst));
                    }
                    lemma_filt_var(b, w, v);
                    if fb.vars.contains_key(held) {
                        assert(pf.vars == fb.vars.insert(dst, fb.vars[held]));
                    } else {
                        assert(pf.vars == fb.vars.remove(dst));
                    }
                } else {
                    assert(b.vars.contains_key(held));
                    assert(pb.vars[dst] == b.vars[held]);
                    lemma_filt_var(b, w, held);
                }
            },
            Instr::Read { .. } => {
                lemma_filt_var(b, w, v);
            },
            Instr::Write { .. } => {
                lemma_filt_var(b, w, v);
            },
            Instr::MkClosure { .. } => {
                lemma_filt_var(b, w, v);
            },
            Instr::Call { args, ret } => {
                let gs = arg_groups(b, args);
                let is_ret = match ret {
                    Some(r) => v == r.dst,
                    None => false,
                };
                if !is_ret {
                    assert(survivors(b, gs).dom().contains(v));
                    assert(b.vars.contains_key(v) && !killed(gs, b.vars[v]));
                    lemma_filt_var(b, w, v);
                    assert(survivors(fb, gs).dom().contains(v));
                }
            },
            Instr::Invoke { clo, args, ret, once } => {
                let gs = invoke_groups(b, clo, args);
                let cb = consume_s(b, clo, once);
                let cf = consume_s(fb, clo, once);
                assert(cb.vars == b.vars);
                assert(cf.vars == fb.vars);
                let is_ret = match ret {
                    Some(r) => v == r.dst,
                    None => false,
                };
                if !is_ret {
                    assert(survivors(cb, gs).dom().contains(v));
                    assert(b.vars.contains_key(v) && !killed(gs, b.vars[v]));
                    lemma_filt_var(b, w, v);
                    assert(survivors(cf, gs).dom().contains(v));
                }
            },
            Instr::CallClo { args, clos, ret } => {
                let gs = hcall_groups(b, args, clos);
                let is_ret = match ret {
                    Some(r) => v == r.dst,
                    None => false,
                };
                if !is_ret {
                    assert(survivors(b, gs).dom().contains(v));
                    assert(b.vars.contains_key(v) && !killed(gs, b.vars[v]));
                    lemma_filt_var(b, w, v);
                    assert(survivors(fb, gs).dom().contains(v));
                }
            },
            Instr::CopyClo { .. } => {
                lemma_filt_var(b, w, v);
            },
            Instr::JoinClo { .. } => {
                lemma_filt_var(b, w, v);
            },
            Instr::Alloc { .. } => {},
            Instr::Free { .. } => {},
        }
    }
    assert forall|c: CVar| #[trigger] fa.clos.dom().contains(c) implies pf.clos.dom().contains(c) && fa.clos[c]
        == pf.clos[c] by {
        assert(a.clos.dom().contains(c) && !caps_hit(w, a.clos[c]));
        lemma_sub_clo(a, pb, c);
        match i {
            Instr::MkClosure { clo, caps } => {
                if c != clo {
                    lemma_filt_clo(b, w, c);
                }
            },
            Instr::Call { args, ret } => {
                let gs = arg_groups(b, args);
                assert(clos_survivors(b, gs).dom().contains(c));
                assert(b.clos.contains_key(c) && !caps_killed(gs, b.clos[c]));
                lemma_filt_clo(b, w, c);
                assert(clos_survivors(fb, gs).dom().contains(c));
            },
            Instr::Invoke { clo, args, ret, once } => {
                let gs = invoke_groups(b, clo, args);
                let cb = consume_s(b, clo, once);
                let cf = consume_s(fb, clo, once);
                assert(clos_survivors(cb, gs).dom().contains(c));
                assert(cb.clos.contains_key(c) && !caps_killed(gs, cb.clos[c]));
                assert(b.clos.contains_key(c));
                lemma_filt_clo(b, w, c);
                assert(cf.clos.contains_key(c) && cf.clos[c] == cb.clos[c]);
                assert(clos_survivors(cf, gs).dom().contains(c));
            },
            Instr::CallClo { args, clos, ret } => {
                let gs = hcall_groups(b, args, clos);
                assert(clos_survivors(b, gs).dom().contains(c));
                assert(b.clos.contains_key(c) && !caps_killed(gs, b.clos[c]));
                lemma_filt_clo(b, w, c);
                assert(clos_survivors(fb, gs).dom().contains(c));
            },
            Instr::CopyClo { cdst, csrc } => {
                if c != cdst {
                    if b.clos.contains_key(csrc) {
                        assert(pb.clos == b.clos.insert(cdst, b.clos[csrc]));
                    } else {
                        assert(pb.clos == b.clos.remove(cdst));
                    }
                    lemma_filt_clo(b, w, c);
                    if fb.clos.contains_key(csrc) {
                        assert(pf.clos == fb.clos.insert(cdst, fb.clos[csrc]));
                    } else {
                        assert(pf.clos == fb.clos.remove(cdst));
                    }
                } else {
                    assert(b.clos.contains_key(csrc));
                    assert(pb.clos[cdst] == b.clos[csrc]);
                    lemma_filt_clo(b, w, csrc);
                }
            },
            Instr::JoinClo { cdst, cs } => {
                if c != cdst {
                    lemma_filt_clo(b, w, c);
                } else {
                    assert(has_clos(b.clos, cs));
                    assert(pb.clos[cdst] == cat_clos(b.clos, cs));
                    assert forall|j: int| 0 <= j < cs.len() implies fb.clos.contains_key(#[trigger] cs[j])
                        && fb.clos[cs[j]] == b.clos[cs[j]] by {
                        assert(b.clos.contains_key(cs[j]));
                        assert(!caps_hit(w, b.clos[cs[j]])) by {
                            if caps_hit(w, b.clos[cs[j]]) {
                                let x = choose|x: int| 0 <= x < b.clos[cs[j]].len() && hit(w, #[trigger] b.clos[cs[j]][x].0);
                                let m = lemma_cat_clos_idx(b.clos, cs, j, x);
                                assert(hit(w, a.clos[c][m].0));
                            }
                        }
                        lemma_filt_clo(b, w, cs[j]);
                    }
                    assert(has_clos(fb.clos, cs));
                    lemma_cat_clos_same(fb.clos, b.clos, cs);
                }
            },
            _ => {
                lemma_filt_clo(b, w, c);
            },
        }
    }
}

/// **A clean state stays clean.** If `i` accesses no group that overlaps a
/// group in `w`, then the references that `i` makes are clean too.
pub proof fn lemma_clean_step(a: SState, b: SState, i: Instr, w: spec_fn(Group) -> bool)
    requires
        sub_state(a, post(b, i)),
        instr_ok(b, i),
        clean(b, w),
        no_free(i),
        forall|g: Group, h: Group| #[trigger] w(g) && #[trigger] acc_group(b, i, h) ==> !overlap(g, h),
    ensures
        clean(a, w),
{
    let pb = post(b, i);
    assert forall|v: Var| #[trigger] pb.vars.contains_key(v) implies !hit(w, pb.vars[v]) by {
        if hit(w, pb.vars[v]) {
            let g = choose|g: Group| #[trigger] w(g) && strict_child(pb.vars[v], g);
            match i {
                Instr::Borrow { dst, .. } => {
                    if v != dst {
                        assert(b.vars.contains_key(v));
                    }
                },
                Instr::BorrowPath { dst, x, path } => {
                    if v == dst {
                        assert(acc_group(b, i, Group { root: x, path }));
                        assert(overlap(g, Group { root: x, path }));
                    } else {
                        assert(b.vars.contains_key(v));
                    }
                },
                Instr::Child { dst, src, label } => {
                    if v == dst {
                        let p = b.vars[src];
                        assert(p.path.push(label) =~= p.path + seq![label]);
                        lemma_ext_overlap(p, seq![label], g);
                        assert(acc_group(b, i, p));
                    } else {
                        assert(b.vars.contains_key(v));
                    }
                },
                Instr::Copy { dst, src } => {
                    if v == dst {
                        assert(b.vars.contains_key(src));
                    } else if b.vars.contains_key(src) {
                        assert(pb.vars == b.vars.insert(dst, b.vars[src]));
                        assert(b.vars.contains_key(v));
                    } else {
                        assert(pb.vars == b.vars.remove(dst));
                        assert(b.vars.contains_key(v));
                    }
                },
                Instr::Load { dst, held, .. } => {
                    if v == dst {
                        assert(b.vars.contains_key(held));
                    } else if b.vars.contains_key(held) {
                        assert(pb.vars == b.vars.insert(dst, b.vars[held]));
                        assert(b.vars.contains_key(v));
                    } else {
                        assert(pb.vars == b.vars.remove(dst));
                        assert(b.vars.contains_key(v));
                    }
                },
                Instr::Read { .. } => {
                    assert(b.vars.contains_key(v));
                },
                Instr::Write { .. } => {
                    assert(b.vars.contains_key(v));
                },
                Instr::MkClosure { .. } => {
                    assert(b.vars.contains_key(v));
                },
                Instr::Call { args, ret } => {
                    let gs = arg_groups(b, args);
                    match ret {
                        Some(r) => {
                            if v == r.dst {
                                let p = gs[r.arg as int].0;
                                lemma_ext_overlap(p, r.path, g);
                                assert(acc_group(b, i, p));
                            } else {
                                assert(survivors(b, gs).dom().contains(v));
                            }
                        },
                        None => {
                            assert(survivors(b, gs).dom().contains(v));
                        },
                    }
                },
                Instr::Invoke { clo, args, ret, once } => {
                    let gs = invoke_groups(b, clo, args);
                    let cb = consume_s(b, clo, once);
                    assert(cb.vars == b.vars);
                    match ret {
                        Some(r) => {
                            if v == r.dst {
                                let p = gs[r.arg as int].0;
                                lemma_ext_overlap(p, r.path, g);
                                assert(acc_group(b, i, p));
                            } else {
                                assert(survivors(cb, gs).dom().contains(v));
                            }
                        },
                        None => {
                            assert(survivors(cb, gs).dom().contains(v));
                        },
                    }
                },
                Instr::CallClo { args, clos, ret } => {
                    let gs = hcall_groups(b, args, clos);
                    match ret {
                        Some(r) => {
                            if v == r.dst {
                                let p = gs[r.arg as int].0;
                                lemma_ext_overlap(p, r.path, g);
                                assert(acc_group(b, i, p));
                            } else {
                                assert(survivors(b, gs).dom().contains(v));
                            }
                        },
                        None => {
                            assert(survivors(b, gs).dom().contains(v));
                        },
                    }
                },
                Instr::CopyClo { .. } => {
                    assert(b.vars.contains_key(v));
                },
                Instr::JoinClo { .. } => {
                    assert(b.vars.contains_key(v));
                },
                Instr::Alloc { .. } => {},
                Instr::Free { .. } => {},
            }
        }
    }
    assert forall|c: CVar| #[trigger] pb.clos.contains_key(c) implies !caps_hit(w, pb.clos[c]) by {
        match i {
            Instr::MkClosure { clo, caps } => {
                if c == clo {
                    if caps_hit(w, pb.clos[c]) {
                        let j = choose|j: int| 0 <= j < pb.clos[c].len() && hit(w, #[trigger] pb.clos[c][j].0);
                        assert(pb.clos[c][j].0 == b.vars[caps[j].0]);
                        assert(b.vars.contains_key(caps[j].0));
                    }
                } else {
                    assert(b.clos.contains_key(c));
                }
            },
            Instr::Call { args, ret } => {
                assert(clos_survivors(b, arg_groups(b, args)).dom().contains(c));
            },
            Instr::Invoke { clo, args, ret, once } => {
                let cb = consume_s(b, clo, once);
                assert(clos_survivors(cb, invoke_groups(b, clo, args)).dom().contains(c));
                assert(cb.clos.contains_key(c));
                assert(b.clos.contains_key(c));
            },
            Instr::CallClo { args, clos, ret } => {
                assert(clos_survivors(b, hcall_groups(b, args, clos)).dom().contains(c));
            },
            Instr::CopyClo { cdst, csrc } => {
                if c == cdst {
                    assert(b.clos.contains_key(csrc));
                    assert(pb.clos[c] == b.clos[csrc]);
                } else if b.clos.contains_key(csrc) {
                    assert(pb.clos == b.clos.insert(cdst, b.clos[csrc]));
                    assert(b.clos.contains_key(c));
                } else {
                    assert(pb.clos == b.clos.remove(cdst));
                    assert(b.clos.contains_key(c));
                }
            },
            Instr::JoinClo { cdst, cs } => {
                if c == cdst {
                    assert(has_clos(b.clos, cs));
                    assert(pb.clos[c] == cat_clos(b.clos, cs));
                    if caps_hit(w, pb.clos[c]) {
                        let m = choose|m: int| 0 <= m < pb.clos[c].len() && hit(w, #[trigger] pb.clos[c][m].0);
                        let (j, x) = lemma_cat_clos_from(b.clos, cs, m);
                        assert(b.clos.contains_key(cs[j]));
                        assert(hit(w, b.clos[cs[j]][x].0));
                    }
                } else {
                    assert(b.clos.contains_key(c));
                }
            },
            _ => {
                assert(b.clos.contains_key(c));
            },
        }
    }
    lemma_clean_sub(a, pb, w);
}

// ---------------------------------------------------------------------------
// The other task
// ---------------------------------------------------------------------------

proof fn lemma_args_ok_moved(s: DState, s2: DState, gs: Seq<(Group, bool)>, ps: Seq<(Ptr, bool)>)
    requires
        args_ok(s, gs, ps),
        s2.heap == s.heap,
        s2.locals == s.locals,
    ensures
        args_ok(s2, gs, ps),
{
    lemma_args_ok_transfer_pub(s, s2, gs, ps);
}

/// One pointer of the other task stays valid across a call or an invoke
/// that does not kill its group.
proof fn lemma_keep_ptr_call(s: DState, ss: SState, i: Instr, s2: DState, so: DState, g: Group, p: Ptr)
    requires
        inv(s, ss),
        instr_ok(ss, i),
        step(s, i, s2),
        i is Call || i is Invoke || i is CallClo,
        s.heap == so.heap,
        s.locals == so.locals,
        !killed(eff_groups(ss, i), g),
        ptr_ok(s, g, p),
    ensures
        ptr_ok(DState { heap: s2.heap, next_stamp: s2.next_stamp, ..so }, g, p),
{
    let so2 = DState { heap: s2.heap, next_stamp: s2.next_stamp, ..so };
    lemma_eff_ok(s, ss, i);
    match i {
        Instr::Call { args, ret } => {
            let gs = arg_groups(ss, args);
            let ps = arg_ptrs(s, args);
            let (h2, n2) = choose|h2: Heap, n2: Stamp|
                #[trigger] callee_effect(s, ps, h2, n2) && call_result(s, ps, ret, h2, n2, s2);
            lemma_ptr_survives(s, gs, ps, h2, n2, g, p);
            lemma_ptr_ok_transfer(DState { heap: h2, next_stamp: n2, ..s }, so2, g, p);
        },
        Instr::Invoke { clo, args, ret, once } => {
            let gs = invoke_groups(ss, clo, args);
            let ps = invoke_ptrs(s, clo, args);
            let s1 = consume(s, clo, once);
            lemma_args_ok_moved(s, s1, gs, ps);
            lemma_ptr_ok_transfer(s, s1, g, p);
            let (h2, n2) = choose|h2: Heap, n2: Stamp|
                #[trigger] callee_effect(s1, ps, h2, n2) && call_result(s1, ps, ret, h2, n2, s2);
            lemma_ptr_survives(s1, gs, ps, h2, n2, g, p);
            lemma_ptr_ok_transfer(DState { heap: h2, next_stamp: n2, ..s1 }, so2, g, p);
        },
        Instr::CallClo { args, clos, ret } => {
            let gs = hcall_groups(ss, args, clos);
            let ps = hcall_ptrs(s, args, clos);
            let (h2, n2) = choose|h2: Heap, n2: Stamp|
                #[trigger] callee_effect(s, ps, h2, n2) && call_result(s, ps, ret, h2, n2, s2);
            lemma_ptr_survives(s, gs, ps, h2, n2, g, p);
            lemma_ptr_ok_transfer(DState { heap: h2, next_stamp: n2, ..s }, so2, g, p);
        },
        _ => {},
    }
}

/// One pointer of the other task stays valid across a step that does not kill its group.
proof fn lemma_keep_ptr(s: DState, ss: SState, i: Instr, s2: DState, so: DState, g: Group, p: Ptr)
    requires
        inv(s, ss),
        instr_ok(ss, i),
        step(s, i, s2),
        no_free(i),
        s.heap == so.heap,
        s.locals == so.locals,
        !killed(eff_groups(ss, i), g),
        ptr_ok(so, g, p),
    ensures
        ptr_ok(DState { heap: s2.heap, next_stamp: s2.next_stamp, ..so }, g, p),
{
    let so2 = DState { heap: s2.heap, next_stamp: s2.next_stamp, ..so };
    lemma_ptr_ok_transfer(so, s, g, p);
    lemma_step_locals(s, i, s2);
    match i {
        Instr::Write { src, field, val } => {
            let h = s.heap;
            let h2 = s2.heap;
            assert(h2.dom() =~= h.dom());
            assert forall|r: Route, a0: Addr| #[trigger] resolve(h2, a0, r) == resolve(h, a0, r) by {
                lemma_resolve_same_kids(h, h2, a0, r);
            }
            let r = choose|r: Route| labels(r) == g.path && #[trigger] resolve(h, s.locals[g.root], r) == Some(p.addr);
            assert(resolve(so2.heap, so2.locals[g.root], r) == Some(p.addr));
        },
        Instr::Call { .. } => {
            lemma_keep_ptr_call(s, ss, i, s2, so, g, p);
        },
        Instr::Invoke { .. } => {
            lemma_keep_ptr_call(s, ss, i, s2, so, g, p);
        },
        Instr::CallClo { .. } => {
            lemma_keep_ptr_call(s, ss, i, s2, so, g, p);
        },
        _ => {
            lemma_ptr_ok_transfer(s, so2, g, p);
        },
    }
}

/// **The other task keeps its invariant** when the step kills none of its groups.
pub proof fn lemma_other_keeps(s: DState, ss: SState, i: Instr, s2: DState, so: DState, sso: SState)
    requires
        inv(s, ss),
        inv(so, sso),
        instr_ok(ss, i),
        step(s, i, s2),
        no_free(i),
        s.heap == so.heap,
        s.locals == so.locals,
        s.next_stamp == so.next_stamp,
        no_kill(ss, i, sso),
    ensures
        inv(DState { heap: s2.heap, next_stamp: s2.next_stamp, ..so }, sso),
{
    let so2 = DState { heap: s2.heap, next_stamp: s2.next_stamp, ..so };
    lemma_preserve(s, ss, i, s2);
    lemma_step_locals(s, i, s2);
    assert(wf(so2));
    assert forall|v: Var| #[trigger] sso.vars.contains_key(v) implies ref_ok(so2, sso.vars[v], v) by {
        assert(ref_ok(so, sso.vars[v], v));
        assert(held(sso, sso.vars[v]));
        lemma_keep_ptr(s, ss, i, s2, so, sso.vars[v], so.vars[v]);
    }
    assert forall|c: CVar| #[trigger] sso.clos.contains_key(c) implies so2.clos.contains_key(c) && args_ok(
        so2,
        sso.clos[c],
        so2.clos[c],
    ) by {
        assert(args_ok(so, sso.clos[c], so.clos[c]));
        assert forall|j: int| 0 <= j < sso.clos[c].len() implies sso.clos[c][j].1 == so2.clos[c][j].1 && ptr_ok(
            so2,
            #[trigger] sso.clos[c][j].0,
            so2.clos[c][j].0,
        ) by {
            assert(ptr_ok(so, sso.clos[c][j].0, so.clos[c][j].0));
            assert(held(sso, sso.clos[c][j].0));
            lemma_keep_ptr(s, ss, i, s2, so, sso.clos[c][j].0, so.clos[c][j].0);
        }
    }
}

/// A write of a group in `w` kills no group that a clean state holds.
pub proof fn lemma_no_kill_clean(ss: SState, i: Instr, sso: SState, w: spec_fn(Group) -> bool)
    requires
        clean(sso, w),
        forall|g: Group| #[trigger] mut_group(ss, i, g) ==> w(g),
    ensures
        no_kill(ss, i, sso),
{
    assert forall|h: Group| #[trigger] held(sso, h) implies !killed(eff_groups(ss, i), h) by {
        let gs = eff_groups(ss, i);
        if killed(gs, h) {
            let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] strict_child(h, gs[k].0);
            assert(mut_group(ss, i, gs[k].0));
            assert(w(gs[k].0));
            assert(hit(w, h));
            if exists|v: Var| sso.vars.contains_key(v) && #[trigger] sso.vars[v] == h {
                let v = choose|v: Var| sso.vars.contains_key(v) && #[trigger] sso.vars[v] == h;
                assert(!hit(w, sso.vars[v]));
            } else {
                let (c, j) = choose|c: CVar, j: int|
                    sso.clos.contains_key(c) && 0 <= j < sso.clos[c].len() && #[trigger] sso.clos[c][j].0 == h;
                assert(!caps_hit(w, sso.clos[c]));
                assert(hit(w, sso.clos[c][j].0));
            }
        }
    }
}

// ---------------------------------------------------------------------------
// No data race
// ---------------------------------------------------------------------------

/// A pointer that the write of `i` uses, and that reaches `a`.
proof fn lemma_write_ptr(s: DState, ss: SState, i: Instr, a: Addr) -> (r: (Group, Ptr))
    requires
        inv(s, ss),
        instr_ok(ss, i),
        writes(s, i, a),
    ensures
        mut_group(ss, i, r.0),
        ptr_ok(s, r.0, r.1),
        reaches_from(s.heap, r.1.addr, a),
{
    let gs = eff_groups(ss, i);
    lemma_eff_ok(s, ss, i);
    let ps = match i {
        Instr::Call { args, .. } => arg_ptrs(s, args),
        Instr::Invoke { clo, args, .. } => invoke_ptrs(s, clo, args),
        Instr::CallClo { args, clos, .. } => hcall_ptrs(s, args, clos),
        Instr::Write { src, .. } => seq![(s.vars[src], true)],
        _ => seq![],
    };
    let k = if i is Write {
        0int
    } else {
        if is_mut_root(ps, a) {
            choose|k: int| 0 <= k < ps.len() && ps[k].1 && #[trigger] ps[k].0.addr == a
        } else {
            let m = choose|m: Addr| is_mut_root(ps, m) && #[trigger] below(s.heap, m, a);
            choose|k: int| 0 <= k < ps.len() && ps[k].1 && #[trigger] ps[k].0.addr == m
        }
    };
    assert(0 <= k < ps.len() && ps[k].1);
    assert(reaches_from(s.heap, ps[k].0.addr, a)) by {
        if ps[k].0.addr == a {
            assert(resolve(s.heap, a, Seq::<Step>::empty()) == Some(a));
        } else {
            let m = ps[k].0.addr;
            assert(below(s.heap, m, a));
        }
    }
    assert(ptr_ok(s, gs[k].0, ps[k].0));
    assert(mut_group(ss, i, gs[k].0));
    (gs[k].0, ps[k].0)
}

/// A pointer that the step of `j` passes, and that reaches `a`.
proof fn lemma_touch_ptr(s: DState, ss: SState, j: Instr, a: Addr) -> (r: (Group, Ptr))
    requires
        inv(s, ss),
        instr_ok(ss, j),
        touches(s, j, a),
    ensures
        acc_group(ss, j, r.0),
        ptr_ok(s, r.0, r.1),
        reaches_from(s.heap, r.1.addr, a),
{
    match j {
        Instr::Child { src, .. } => {
            assert(ref_ok(s, ss.vars[src], src));
            (ss.vars[src], s.vars[src])
        },
        Instr::Read { src, .. } => {
            assert(ref_ok(s, ss.vars[src], src));
            (ss.vars[src], s.vars[src])
        },
        Instr::Write { src, .. } => {
            assert(ref_ok(s, ss.vars[src], src));
            (ss.vars[src], s.vars[src])
        },
        Instr::Call { args, .. } => {
            let k = choose|k: int| 0 <= k < args.len() && #[trigger] reaches_from(s.heap, arg_ptrs(s, args)[k].0.addr, a);
            lemma_args_ok_vars(s, ss, args);
            assert(ptr_ok(s, arg_groups(ss, args)[k].0, arg_ptrs(s, args)[k].0));
            (arg_groups(ss, args)[k].0, arg_ptrs(s, args)[k].0)
        },
        Instr::Invoke { clo, args, .. } => {
            let ps = invoke_ptrs(s, clo, args);
            let k = choose|k: int| 0 <= k < ps.len() && #[trigger] reaches_from(s.heap, ps[k].0.addr, a);
            lemma_args_ok_vars(s, ss, args);
            lemma_args_ok_concat(s, arg_groups(ss, args), arg_ptrs(s, args), ss.clos[clo], s.clos[clo]);
            let gs = invoke_groups(ss, clo, args);
            assert(ptr_ok(s, gs[k].0, ps[k].0));
            (gs[k].0, ps[k].0)
        },
        Instr::CallClo { args, clos, .. } => {
            let ps = hcall_ptrs(s, args, clos);
            let k = choose|k: int| 0 <= k < ps.len() && #[trigger] reaches_from(s.heap, ps[k].0.addr, a);
            lemma_args_ok_vars(s, ss, args);
            lemma_args_ok_clos(s, ss, clos);
            lemma_args_ok_concat(s, arg_groups(ss, args), arg_ptrs(s, args), cat_clos(ss.clos, clos), cat_clos(s.clos, clos));
            let gs = hcall_groups(ss, args, clos);
            assert(ptr_ok(s, gs[k].0, ps[k].0));
            (gs[k].0, ps[k].0)
        },
        _ => {
            (ss.vars[0], s.vars[0])
        },
    }
}

/// **No data race between two pending steps.** If no group that `i`
/// writes overlaps a group that `j` accesses, the step of `i` writes nothing
/// that the step of `j` touches.
pub proof fn lemma_acc_race_free(s: DState, ss: SState, i: Instr, so: DState, sso: SState, j: Instr)
    requires
        inv(s, ss),
        instr_ok(ss, i),
        inv(so, sso),
        instr_ok(sso, j),
        s.heap == so.heap,
        s.locals == so.locals,
        forall|g: Group, h: Group| #[trigger] mut_group(ss, i, g) && #[trigger] acc_group(sso, j, h) ==> !overlap(g, h),
    ensures
        acc_race_free(s, i, so, j),
{
    assert forall|a: Addr| #[trigger] writes(s, i, a) implies !touches(so, j, a) by {
        if touches(so, j, a) {
            let (g, p) = lemma_write_ptr(s, ss, i, a);
            let (h, q) = lemma_touch_ptr(so, sso, j, a);
            lemma_ptr_ok_transfer(so, s, h, q);
            lemma_shared_overlap(s, g, p, h, q, a);
        }
    }
}

// ---------------------------------------------------------------------------
// Two tasks on two CFGs
// ---------------------------------------------------------------------------

/// The CFG of task `t`.
pub open spec fn cfg_of(c0: Cfg, c1: Cfg, t: nat) -> Cfg {
    if t == 0 {
        c0
    } else {
        c1
    }
}

/// The annotation of task `t`.
pub open spec fn ann_of(a0: Seq<SState>, a1: Seq<SState>, t: nat) -> Seq<SState> {
    if t == 0 {
        a0
    } else {
        a1
    }
}

/// The task can go from node `n` to `m`: `m` is a successor, or `n` is an
/// exit and `m` is `c.len()` (the task is finished).
pub open spec fn next_pc(c: Cfg, n: nat, m: nat) -> bool {
    c[n as int].succs.contains(m) || (c[n as int].succs.len() == 0 && m == c.len())
}

/// Task `t` made the step to `d2` and goes to node `pc2`.
pub open spec fn cmerge(ts: TState, t: nat, d2: DState, pc2: nat) -> TState {
    let tk = Task { vars: d2.vars, clos: d2.clos, pc: pc2 };
    if t == 0 {
        TState { heap: d2.heap, locals: d2.locals, next_stamp: d2.next_stamp, t0: tk, ..ts }
    } else {
        TState { heap: d2.heap, locals: d2.locals, next_stamp: d2.next_stamp, t1: tk, ..ts }
    }
}

/// One step of task `t` on its CFG.
pub open spec fn ctstep(c0: Cfg, c1: Cfg, ts: TState, t: nat, ts2: TState) -> bool {
    let c = cfg_of(c0, c1, t);
    let pc = task(ts, t).pc;
    &&& t < 2
    &&& pc < c.len()
    &&& exists|d2: DState, pc2: nat|
        #![trigger step(tview(ts, t), c[pc as int].instr, d2), next_pc(c, pc, pc2)]
        step(tview(ts, t), c[pc as int].instr, d2) && next_pc(c, pc, pc2) && ts2 == cmerge(ts, t, d2, pc2)
}

/// An interleaving of two tasks on their CFGs. Each task starts at node 0.
pub open spec fn is_ctrace(c0: Cfg, c1: Cfg, sched: Seq<nat>, trace: Seq<TState>) -> bool {
    &&& trace.len() == sched.len() + 1
    &&& trace[0].t0.pc == 0
    &&& trace[0].t1.pc == 0
    &&& forall|k: int| 0 <= k < sched.len() ==> ctstep(c0, c1, #[trigger] trace[k], sched[k], trace[k + 1])
}

/// The checker state of task `t` in the invariant: its annotation at its
/// node, without the references that the other task can make dangling.
pub open spec fn tfs(c0: Cfg, c1: Cfg, a0: Seq<SState>, a1: Seq<SState>, ts: TState, t: nat) -> SState {
    filt(
        ann_of(a0, a1, t)[task(ts, t).pc as int],
        wr(cfg_of(c0, c1, other(t)), ann_of(a0, a1, other(t))),
    )
}

/// The invariant of one task.
pub open spec fn ctinv1(c0: Cfg, c1: Cfg, a0: Seq<SState>, a1: Seq<SState>, ts: TState, t: nat) -> bool {
    &&& task(ts, t).pc <= cfg_of(c0, c1, t).len()
    &&& task(ts, t).pc < cfg_of(c0, c1, t).len() ==> inv(tview(ts, t), tfs(c0, c1, a0, a1, ts, t))
}

/// The invariant of an interleaved state.
pub open spec fn ctinv(c0: Cfg, c1: Cfg, a0: Seq<SState>, a1: Seq<SState>, ts: TState) -> bool {
    ctinv1(c0, c1, a0, a1, ts, 0) && ctinv1(c0, c1, a0, a1, ts, 1)
}

/// The premises of the two-task theorem on the static side.
pub open spec fn tasks_ok(c0: Cfg, c1: Cfg, ss0: SState, ss1: SState, a0: Seq<SState>, a1: Seq<SState>) -> bool {
    &&& cfg_check(c0, ss0, a0)
    &&& cfg_check(c1, ss1, a1)
    &&& separated_acc(c0, a0, c1, a1)
    &&& separated_acc(c1, a1, c0, a0)
    &&& cfg_no_frees(c0)
    &&& cfg_no_frees(c1)
}

/// The facts of task `t` at node `n`: accepted, with the same groups in the
/// filter, and no access in a group that the other task can kill.
proof fn lemma_node_facts(
    c0: Cfg,
    c1: Cfg,
    ss0: SState,
    ss1: SState,
    a0: Seq<SState>,
    a1: Seq<SState>,
    t: nat,
    n: int,
)
    requires
        tasks_ok(c0, c1, ss0, ss1, a0, a1),
        t < 2,
        0 <= n < cfg_of(c0, c1, t).len(),
    ensures
        ({
            let c = cfg_of(c0, c1, t);
            let ann = ann_of(a0, a1, t);
            let w = wr(cfg_of(c0, c1, other(t)), ann_of(a0, a1, other(t)));
            &&& instr_ok(ann[n], c[n].instr)
            &&& no_free(c[n].instr)
            &&& acc_free(ann[n], c[n].instr, w)
            &&& instr_ok(filt(ann[n], w), c[n].instr)
            &&& eff_groups(filt(ann[n], w), c[n].instr) == eff_groups(ann[n], c[n].instr)
            &&& forall|h: Group| #[trigger] acc_group(filt(ann[n], w), c[n].instr, h) == acc_group(ann[n], c[n].instr, h)
            &&& forall|g: Group| #[trigger] mut_group(filt(ann[n], w), c[n].instr, g) == mut_group(ann[n], c[n].instr, g)
        }),
{
    let c = cfg_of(c0, c1, t);
    let ann = ann_of(a0, a1, t);
    let co = cfg_of(c0, c1, other(t));
    let anno = ann_of(a0, a1, other(t));
    let w = wr(co, anno);
    let i = c[n].instr;
    assert(instr_ok(ann[n], i));
    assert(no_free(c[n].instr));
    assert forall|h: Group| #[trigger] acc_group(ann[n], i, h) implies !hit(w, h) by {
        if hit(w, h) {
            let g = choose|g: Group| #[trigger] w(g) && strict_child(h, g);
            lemma_strict_child_overlap(h, g);
            assert(cwrites(co, anno, g));
            assert(caccs(c, ann, h));
        }
    }
    lemma_filt_instr(ann[n], i, w);
}

/// A step of either task keeps the invariant.
proof fn lemma_ctinv_step(
    c0: Cfg,
    c1: Cfg,
    ss0: SState,
    ss1: SState,
    a0: Seq<SState>,
    a1: Seq<SState>,
    ts: TState,
    t: nat,
    ts2: TState,
)
    requires
        tasks_ok(c0, c1, ss0, ss1, a0, a1),
        ctinv(c0, c1, a0, a1, ts),
        ctstep(c0, c1, ts, t, ts2),
    ensures
        ctinv(c0, c1, a0, a1, ts2),
{
    let c = cfg_of(c0, c1, t);
    let ann = ann_of(a0, a1, t);
    let o = other(t);
    let co = cfg_of(c0, c1, o);
    let anno = ann_of(a0, a1, o);
    let w = wr(co, anno);
    let wo = wr(c, ann);
    let n = task(ts, t).pc;
    let i = c[n as int].instr;
    let d = tview(ts, t);
    let (d2, pc2) = choose|d2: DState, pc2: nat|
        #![trigger step(tview(ts, t), c[n as int].instr, d2), next_pc(c, n, pc2)]
        step(tview(ts, t), c[n as int].instr, d2) && next_pc(c, n, pc2) && ts2 == cmerge(ts, t, d2, pc2);
    lemma_node_facts(c0, c1, ss0, ss1, a0, a1, t, n as int);
    let fb = filt(ann[n as int], w);
    assert(fb == tfs(c0, c1, a0, a1, ts, t));
    assert(inv(d, fb));
    lemma_step_locals(d, i, d2);
    lemma_preserve(d, fb, i, d2);
    assert(tview(ts2, t) == d2);
    // the task itself
    if pc2 < c.len() {
        assert(c[n as int].succs.contains(pc2));
        let j = choose|j: int| 0 <= j < c[n as int].succs.len() && c[n as int].succs[j] == pc2;
        assert(sub_state(ann[c[n as int].succs[j] as int], post(ann[n as int], c[n as int].instr)));
        lemma_filt_step(ann[pc2 as int], ann[n as int], i, w);
        lemma_inv_sub(d2, post(fb, i), filt(ann[pc2 as int], w));
        assert(tfs(c0, c1, a0, a1, ts2, t) == filt(ann[pc2 as int], w));
    } else {
        assert(pc2 == c.len());
    }
    // the other task
    assert(other(o) == t);
    if task(ts, o).pc < co.len() {
        let so = tview(ts, o);
        let sso = tfs(c0, c1, a0, a1, ts, o);
        assert(sso == filt(anno[task(ts, o).pc as int], wo));
        lemma_filt_sub(anno[task(ts, o).pc as int], wo);
        assert forall|g: Group| #[trigger] mut_group(fb, i, g) implies wo(g) by {
            assert(mut_group(ann[n as int], c[n as int].instr, g));
            assert(cwrites(c, ann, g));
        }
        lemma_no_kill_clean(fb, i, sso, wo);
        lemma_other_keeps(d, fb, i, d2, so, sso);
        assert(tview(ts2, o) == DState { heap: d2.heap, next_stamp: d2.next_stamp, ..so });
        assert(tfs(c0, c1, a0, a1, ts2, o) == sso);
    }
    assert(task(ts2, o) == task(ts, o));
}

/// The invariant holds at each point of an interleaving.
proof fn lemma_ctinv_along(
    c0: Cfg,
    c1: Cfg,
    ss0: SState,
    ss1: SState,
    a0: Seq<SState>,
    a1: Seq<SState>,
    sched: Seq<nat>,
    trace: Seq<TState>,
    k: nat,
)
    requires
        inv(tview(trace[0], 0), ss0),
        inv(tview(trace[0], 1), ss1),
        tasks_ok(c0, c1, ss0, ss1, a0, a1),
        is_ctrace(c0, c1, sched, trace),
        k < trace.len(),
    ensures
        ctinv(c0, c1, a0, a1, trace[k as int]),
    decreases k,
{
    if k == 0 {
        let ts = trace[0];
        lemma_inv_sub(tview(ts, 0), ss0, a0[0]);
        lemma_filt_sub(a0[0], wr(c1, a1));
        lemma_inv_sub(tview(ts, 0), a0[0], tfs(c0, c1, a0, a1, ts, 0));
        lemma_inv_sub(tview(ts, 1), ss1, a1[0]);
        lemma_filt_sub(a1[0], wr(c0, a0));
        lemma_inv_sub(tview(ts, 1), a1[0], tfs(c0, c1, a0, a1, ts, 1));
    } else {
        let km = (k - 1) as int;
        lemma_ctinv_along(c0, c1, ss0, ss1, a0, a1, sched, trace, km as nat);
        assert(ctstep(c0, c1, trace[km], sched[km], trace[km + 1]));
        lemma_ctinv_step(c0, c1, ss0, ss1, a0, a1, trace[km], sched[km], trace[km + 1]);
    }
}

/// **Task separation by accesses, on CFGs.** Two tasks run interleaved,
/// each one on a CFG that `cfg_check` accepts. If no group that one task
/// writes overlaps a group that the other task accesses (in both
/// directions), then in each interleaving no pending instruction has UB, and
/// the pending instructions of the two tasks do not race.
pub proof fn task_soundness(
    c0: Cfg,
    c1: Cfg,
    ss0: SState,
    ss1: SState,
    a0: Seq<SState>,
    a1: Seq<SState>,
    sched: Seq<nat>,
    trace: Seq<TState>,
)
    requires
        inv(tview(trace[0], 0), ss0),
        inv(tview(trace[0], 1), ss1),
        cfg_check(c0, ss0, a0),
        cfg_check(c1, ss1, a1),
        separated_acc(c0, a0, c1, a1),
        separated_acc(c1, a1, c0, a0),
        cfg_no_frees(c0),
        cfg_no_frees(c1),
        is_ctrace(c0, c1, sched, trace),
    ensures
        forall|k: int, t: nat|
            0 <= k < trace.len() && t < 2 && #[trigger] task(trace[k], t).pc < cfg_of(c0, c1, t).len() ==> {
                let i = cfg_of(c0, c1, t)[task(trace[k], t).pc as int].instr;
                let o = other(t);
                &&& !ub(tview(trace[k], t), i)
                &&& task(trace[k], o).pc < cfg_of(c0, c1, o).len() ==> acc_race_free(
                    tview(trace[k], t),
                    i,
                    tview(trace[k], o),
                    cfg_of(c0, c1, o)[task(trace[k], o).pc as int].instr,
                )
            },
{
    assert forall|k: int, t: nat|
        0 <= k < trace.len() && t < 2 && #[trigger] task(trace[k], t).pc < cfg_of(c0, c1, t).len() implies {
            let i = cfg_of(c0, c1, t)[task(trace[k], t).pc as int].instr;
            let o = other(t);
            &&& !ub(tview(trace[k], t), i)
            &&& task(trace[k], o).pc < cfg_of(c0, c1, o).len() ==> acc_race_free(
                tview(trace[k], t),
                i,
                tview(trace[k], o),
                cfg_of(c0, c1, o)[task(trace[k], o).pc as int].instr,
            )
        } by {
        let ts = trace[k];
        lemma_ctinv_along(c0, c1, ss0, ss1, a0, a1, sched, trace, k as nat);
        let o = other(t);
        assert(other(o) == t);
        let c = cfg_of(c0, c1, t);
        let ann = ann_of(a0, a1, t);
        let n = task(ts, t).pc as int;
        let i = c[n].instr;
        lemma_node_facts(c0, c1, ss0, ss1, a0, a1, t, n);
        let fs = tfs(c0, c1, a0, a1, ts, t);
        lemma_no_ub(tview(ts, t), fs, i);
        if task(ts, o).pc < cfg_of(c0, c1, o).len() {
            let co = cfg_of(c0, c1, o);
            let anno = ann_of(a0, a1, o);
            let m = task(ts, o).pc as int;
            let j = co[m].instr;
            lemma_node_facts(c0, c1, ss0, ss1, a0, a1, o, m);
            let fso = tfs(c0, c1, a0, a1, ts, o);
            assert forall|g: Group, h: Group| #[trigger] mut_group(fs, i, g) && #[trigger] acc_group(fso, j, h) implies !overlap(g, h) by {
                assert(cwrites(c, ann, g));
                assert(caccs(co, anno, h));
            }
            lemma_acc_race_free(tview(ts, t), fs, i, tview(ts, o), fso, j);
        }
    }
}

// ---------------------------------------------------------------------------
// A parent and a child task: spawn and join
// ---------------------------------------------------------------------------

/// The child task runs.
pub open spec fn running(cc: Cfg, ts: TState) -> bool {
    ts.t1.pc < cc.len()
}

/// The parent made the step to `d2` and goes to node `pc2`. At a spawn
/// node, the child starts at node 0 with copies of the references and the
/// closure values of the parent.
pub open spec fn pmerge(spawn: bool, ts: TState, d2: DState, pc2: nat) -> TState {
    let ts1 = cmerge(ts, 0, d2, pc2);
    if spawn {
        TState { t1: Task { vars: d2.vars, clos: d2.clos, pc: 0 }, ..ts1 }
    } else {
        ts1
    }
}

/// One step of the parent. A spawn node starts the child after its
/// instruction. A join node waits until the child is finished. The model has
/// one instance of the child: a spawn node waits until the child is not
/// running.
pub open spec fn pstep(cp: Cfg, cc: Cfg, sp: Seq<bool>, jn: Seq<bool>, ts: TState, ts2: TState) -> bool {
    let n = ts.t0.pc;
    &&& n < cp.len()
    &&& jn[n as int] ==> !running(cc, ts)
    &&& sp[n as int] ==> !running(cc, ts)
    &&& exists|d2: DState, pc2: nat|
        #![trigger step(tview(ts, 0), cp[n as int].instr, d2), next_pc(cp, n, pc2)]
        step(tview(ts, 0), cp[n as int].instr, d2) && next_pc(cp, n, pc2) && ts2 == pmerge(sp[n as int], ts, d2, pc2)
}

/// One step of the child.
pub open spec fn kstep(cc: Cfg, ts: TState, ts2: TState) -> bool {
    let n = ts.t1.pc;
    &&& n < cc.len()
    &&& exists|d2: DState, pc2: nat|
        #![trigger step(tview(ts, 1), cc[n as int].instr, d2), next_pc(cc, n, pc2)]
        step(tview(ts, 1), cc[n as int].instr, d2) && next_pc(cc, n, pc2) && ts2 == cmerge(ts, 1, d2, pc2)
}

/// A run of the parent and the child: `sched[k] == 0` is a step of the
/// parent, else a step of the child. The parent starts at node 0, and the
/// child does not run.
pub open spec fn is_strace(cp: Cfg, cc: Cfg, sp: Seq<bool>, jn: Seq<bool>, sched: Seq<nat>, trace: Seq<TState>) -> bool {
    &&& trace.len() == sched.len() + 1
    &&& trace[0].t0.pc == 0
    &&& trace[0].t1.pc == cc.len()
    &&& forall|k: int|
        0 <= k < sched.len() ==> if sched[k] == 0 {
            pstep(cp, cc, sp, jn, #[trigger] trace[k], trace[k + 1])
        } else {
            kstep(cc, trace[k], trace[k + 1])
        }
}

/// `act` is closed under the rules of `active` in `spec/weft.dl`:
/// `active(T, Q) :- spawned_at(T, P), cfg_edge(P, Q).` and
/// `active(T, Q) :- active(T, P), cfg_edge(P, Q), !joined_at(T, P).`
pub open spec fn act_closed(cp: Cfg, sp: Seq<bool>, jn: Seq<bool>, act: spec_fn(int) -> bool) -> bool {
    forall|n: int, j: int|
        0 <= n < cp.len() && 0 <= j < cp[n].succs.len() && (sp[n] || (act(n) && !jn[n])) ==> act(
            #[trigger] cp[n].succs[j] as int,
        )
}

/// The parent writes group `g` at a node of `act`.
pub open spec fn pwrites(cp: Cfg, annp: Seq<SState>, act: spec_fn(int) -> bool, g: Group) -> bool {
    exists|n: int| 0 <= n < cp.len() && act(n) && #[trigger] mut_group(annp[n], cp[n].instr, g)
}

/// The parent write groups at the nodes of `act`, as a predicate.
pub open spec fn wp(cp: Cfg, annp: Seq<SState>, act: spec_fn(int) -> bool) -> spec_fn(Group) -> bool {
    |g: Group| pwrites(cp, annp, act, g)
}

/// **W0405** at the nodes of `act`: no parent write overlaps an access of
/// the child (`task_reads`, `task_writes` against `mutates_at`), and no
/// parent access overlaps a write of the child (`task_writes` against
/// `accesses`).
pub open spec fn w0405(cp: Cfg, annp: Seq<SState>, act: spec_fn(int) -> bool, cc: Cfg, annc: Seq<SState>) -> bool {
    &&& forall|n: int, g: Group, h: Group|
        0 <= n < cp.len() && act(n) && #[trigger] mut_group(annp[n], cp[n].instr, g) && #[trigger] caccs(cc, annc, h)
            ==> !overlap(g, h)
    &&& forall|n: int, g: Group, h: Group|
        0 <= n < cp.len() && act(n) && #[trigger] acc_group(annp[n], cp[n].instr, h) && #[trigger] cwrites(cc, annc, g)
            ==> !overlap(g, h)
}

/// The child starts with an annotation that the parent state after each
/// spawn node gives.
pub open spec fn spawn_start(cp: Cfg, annp: Seq<SState>, sp: Seq<bool>, annc: Seq<SState>) -> bool {
    forall|n: int| 0 <= n < cp.len() && #[trigger] sp[n] ==> sub_state(annc[0], post(annp[n], cp[n].instr))
}

/// The spawn is a mutation of each group that the child writes: after a
/// spawn node, the parent annotation has no reference into a strict child
/// group of a child write.
pub open spec fn spawn_kill(cp: Cfg, annp: Seq<SState>, sp: Seq<bool>, wc: spec_fn(Group) -> bool) -> bool {
    forall|n: int, j: int|
        0 <= n < cp.len() && sp[n] && 0 <= j < cp[n].succs.len() ==> sub_state(
            annp[#[trigger] cp[n].succs[j] as int],
            filt(post(annp[n], cp[n].instr), wc),
        )
}

/// No spawn node and no node of `act` is an `Alloc` or a `Free`.
pub open spec fn pno_frees(cp: Cfg, sp: Seq<bool>, act: spec_fn(int) -> bool) -> bool {
    forall|n: int| 0 <= n < cp.len() && (sp[n] || act(n)) ==> no_free(#[trigger] cp[n].instr)
}

/// The static premises of the spawn theorem.
pub open spec fn spawn_ok(
    cp: Cfg,
    ssp: SState,
    annp: Seq<SState>,
    sp: Seq<bool>,
    jn: Seq<bool>,
    act: spec_fn(int) -> bool,
    cc: Cfg,
    annc: Seq<SState>,
) -> bool {
    &&& cfg_check(cp, ssp, annp)
    &&& cfg_check(cc, annc[0], annc)
    &&& sp.len() == cp.len()
    &&& jn.len() == cp.len()
    &&& spawn_start(cp, annp, sp, annc)
    &&& spawn_kill(cp, annp, sp, wr(cc, annc))
    &&& act_closed(cp, sp, jn, act)
    &&& w0405(cp, annp, act, cc, annc)
    &&& cfg_no_frees(cc)
    &&& pno_frees(cp, sp, act)
}

/// The checker state of the child in the invariant.
pub open spec fn kfs(cp: Cfg, annp: Seq<SState>, act: spec_fn(int) -> bool, annc: Seq<SState>, ts: TState) -> SState {
    filt(annc[ts.t1.pc as int], wp(cp, annp, act))
}

/// The invariant of a run of the parent and the child. While the child runs,
/// the parent is at a node of `act`, and its annotation there is clean.
pub open spec fn sinv(cp: Cfg, annp: Seq<SState>, act: spec_fn(int) -> bool, cc: Cfg, annc: Seq<SState>, ts: TState) -> bool {
    &&& ts.t0.pc <= cp.len()
    &&& ts.t1.pc <= cc.len()
    &&& ts.t0.pc < cp.len() ==> inv(tview(ts, 0), annp[ts.t0.pc as int])
    &&& running(cc, ts) ==> {
        &&& ts.t0.pc < cp.len() ==> act(ts.t0.pc as int) && clean(annp[ts.t0.pc as int], wr(cc, annc))
        &&& inv(tview(ts, 1), kfs(cp, annp, act, annc, ts))
    }
}

/// The facts of the child at node `m`.
proof fn lemma_kid_facts(
    cp: Cfg,
    ssp: SState,
    annp: Seq<SState>,
    sp: Seq<bool>,
    jn: Seq<bool>,
    act: spec_fn(int) -> bool,
    cc: Cfg,
    annc: Seq<SState>,
    m: int,
)
    requires
        spawn_ok(cp, ssp, annp, sp, jn, act, cc, annc),
        0 <= m < cc.len(),
    ensures
        ({
            let w = wp(cp, annp, act);
            let j = cc[m].instr;
            &&& instr_ok(annc[m], j)
            &&& no_free(j)
            &&& acc_free(annc[m], j, w)
            &&& instr_ok(filt(annc[m], w), j)
            &&& eff_groups(filt(annc[m], w), j) == eff_groups(annc[m], j)
            &&& forall|h: Group| #[trigger] acc_group(filt(annc[m], w), j, h) == acc_group(annc[m], j, h)
            &&& forall|g: Group| #[trigger] mut_group(filt(annc[m], w), j, g) == mut_group(annc[m], j, g)
        }),
{
    let w = wp(cp, annp, act);
    let j = cc[m].instr;
    assert(instr_ok(annc[m], j));
    assert(no_free(cc[m].instr));
    assert forall|h: Group| #[trigger] acc_group(annc[m], j, h) implies !hit(w, h) by {
        if hit(w, h) {
            let g = choose|g: Group| #[trigger] w(g) && strict_child(h, g);
            lemma_strict_child_overlap(h, g);
            let n = choose|n: int| 0 <= n < cp.len() && act(n) && #[trigger] mut_group(annp[n], cp[n].instr, g);
            assert(caccs(cc, annc, h));
        }
    }
    lemma_filt_instr(annc[m], j, w);
}

/// A step of the parent keeps the invariant.
proof fn lemma_sinv_pstep(
    cp: Cfg,
    ssp: SState,
    annp: Seq<SState>,
    sp: Seq<bool>,
    jn: Seq<bool>,
    act: spec_fn(int) -> bool,
    cc: Cfg,
    annc: Seq<SState>,
    ts: TState,
    ts2: TState,
)
    requires
        spawn_ok(cp, ssp, annp, sp, jn, act, cc, annc),
        sinv(cp, annp, act, cc, annc, ts),
        pstep(cp, cc, sp, jn, ts, ts2),
    ensures
        sinv(cp, annp, act, cc, annc, ts2),
{
    let n = ts.t0.pc;
    let ni = n as int;
    let i = cp[ni].instr;
    let b = annp[ni];
    let d = tview(ts, 0);
    let wc = wr(cc, annc);
    let w = wp(cp, annp, act);
    let (d2, pc2) = choose|d2: DState, pc2: nat|
        #![trigger step(tview(ts, 0), cp[n as int].instr, d2), next_pc(cp, n, pc2)]
        step(tview(ts, 0), cp[n as int].instr, d2) && next_pc(cp, n, pc2) && ts2 == pmerge(sp[n as int], ts, d2, pc2);
    assert(instr_ok(b, i));
    lemma_preserve(d, b, i, d2);
    assert(tview(ts2, 0) == d2);
    let mut jj: int = 0;
    if pc2 < cp.len() {
        assert(cp[ni].succs.contains(pc2));
        jj = choose|j: int| 0 <= j < cp[ni].succs.len() && cp[ni].succs[j] == pc2;
        assert(sub_state(annp[cp[ni].succs[jj] as int], post(annp[ni], cp[ni].instr)));
        lemma_inv_sub(d2, post(b, i), annp[pc2 as int]);
    } else {
        assert(pc2 == cp.len());
    }
    if sp[ni] {
        // the child starts
        let dk = tview(ts2, 1);
        assert(dk == d2);
        assert(sub_state(annc[0], post(annp[ni], cp[ni].instr)));
        lemma_inv_sub(d2, post(b, i), annc[0]);
        lemma_filt_sub(annc[0], w);
        assert(kfs(cp, annp, act, annc, ts2) == filt(annc[0], w));
        lemma_inv_sub(d2, annc[0], filt(annc[0], w));
        if pc2 < cp.len() {
            assert(act(cp[ni].succs[jj] as int));
            assert(sub_state(annp[cp[ni].succs[jj] as int], filt(post(annp[ni], cp[ni].instr), wc)));
            lemma_filt_sub(post(b, i), wc);
            lemma_clean_sub(annp[pc2 as int], filt(post(b, i), wc), wc);
        }
    } else if running(cc, ts) {
        // the child runs on
        assert(act(ni) && clean(b, wc));
        assert(!jn[ni]);
        assert(no_free(cp[ni].instr));
        lemma_step_locals(d, i, d2);
        let so = tview(ts, 1);
        let sso = kfs(cp, annp, act, annc, ts);
        assert forall|g: Group| #[trigger] mut_group(b, i, g) implies w(g) by {
            assert(pwrites(cp, annp, act, g));
        }
        lemma_filt_sub(annc[ts.t1.pc as int], w);
        lemma_no_kill_clean(b, i, sso, w);
        lemma_other_keeps(d, b, i, d2, so, sso);
        assert(tview(ts2, 1) == DState { heap: d2.heap, next_stamp: d2.next_stamp, ..so });
        assert(kfs(cp, annp, act, annc, ts2) == sso);
        if pc2 < cp.len() {
            assert(act(cp[ni].succs[jj] as int));
            assert forall|g: Group, h: Group| #[trigger] wc(g) && #[trigger] acc_group(b, i, h) implies !overlap(g, h) by {
                assert(cwrites(cc, annc, g));
            }
            lemma_clean_step(annp[pc2 as int], b, i, wc);
        }
    }
}

/// A step of the child keeps the invariant.
proof fn lemma_sinv_kstep(
    cp: Cfg,
    ssp: SState,
    annp: Seq<SState>,
    sp: Seq<bool>,
    jn: Seq<bool>,
    act: spec_fn(int) -> bool,
    cc: Cfg,
    annc: Seq<SState>,
    ts: TState,
    ts2: TState,
)
    requires
        spawn_ok(cp, ssp, annp, sp, jn, act, cc, annc),
        sinv(cp, annp, act, cc, annc, ts),
        kstep(cc, ts, ts2),
    ensures
        sinv(cp, annp, act, cc, annc, ts2),
{
    let m = ts.t1.pc;
    let mi = m as int;
    let j = cc[mi].instr;
    let d = tview(ts, 1);
    let wc = wr(cc, annc);
    let w = wp(cp, annp, act);
    let (d2, pc2) = choose|d2: DState, pc2: nat|
        #![trigger step(tview(ts, 1), cc[m as int].instr, d2), next_pc(cc, m, pc2)]
        step(tview(ts, 1), cc[m as int].instr, d2) && next_pc(cc, m, pc2) && ts2 == cmerge(ts, 1, d2, pc2);
    lemma_kid_facts(cp, ssp, annp, sp, jn, act, cc, annc, mi);
    let fb = filt(annc[mi], w);
    assert(fb == kfs(cp, annp, act, annc, ts));
    lemma_step_locals(d, j, d2);
    lemma_preserve(d, fb, j, d2);
    assert(tview(ts2, 1) == d2);
    if pc2 < cc.len() {
        assert(cc[mi].succs.contains(pc2));
        let jj = choose|x: int| 0 <= x < cc[mi].succs.len() && cc[mi].succs[x] == pc2;
        assert(sub_state(annc[cc[mi].succs[jj] as int], post(annc[mi], cc[mi].instr)));
        lemma_filt_step(annc[pc2 as int], annc[mi], j, w);
        lemma_inv_sub(d2, post(fb, j), filt(annc[pc2 as int], w));
        assert(kfs(cp, annp, act, annc, ts2) == filt(annc[pc2 as int], w));
    }
    if ts.t0.pc < cp.len() {
        let so = tview(ts, 0);
        let sso = annp[ts.t0.pc as int];
        assert forall|g: Group| #[trigger] mut_group(fb, j, g) implies wc(g) by {
            assert(mut_group(annc[mi], cc[mi].instr, g));
            assert(cwrites(cc, annc, g));
        }
        lemma_no_kill_clean(fb, j, sso, wc);
        lemma_other_keeps(d, fb, j, d2, so, sso);
        assert(tview(ts2, 0) == DState { heap: d2.heap, next_stamp: d2.next_stamp, ..so });
    }
    assert(ts2.t0 == ts.t0);
}

/// The invariant holds at each point of a run.
proof fn lemma_sinv_along(
    cp: Cfg,
    ssp: SState,
    annp: Seq<SState>,
    sp: Seq<bool>,
    jn: Seq<bool>,
    act: spec_fn(int) -> bool,
    cc: Cfg,
    annc: Seq<SState>,
    sched: Seq<nat>,
    trace: Seq<TState>,
    k: nat,
)
    requires
        inv(tview(trace[0], 0), ssp),
        spawn_ok(cp, ssp, annp, sp, jn, act, cc, annc),
        is_strace(cp, cc, sp, jn, sched, trace),
        k < trace.len(),
    ensures
        sinv(cp, annp, act, cc, annc, trace[k as int]),
    decreases k,
{
    if k == 0 {
        lemma_inv_sub(tview(trace[0], 0), ssp, annp[0]);
    } else {
        let km = (k - 1) as int;
        lemma_sinv_along(cp, ssp, annp, sp, jn, act, cc, annc, sched, trace, km as nat);
        if sched[km] == 0 {
            assert(pstep(cp, cc, sp, jn, trace[km], trace[km + 1]));
            lemma_sinv_pstep(cp, ssp, annp, sp, jn, act, cc, annc, trace[km], trace[km + 1]);
        } else {
            assert(kstep(cc, trace[km], trace[km + 1]));
            lemma_sinv_kstep(cp, ssp, annp, sp, jn, act, cc, annc, trace[km], trace[km + 1]);
        }
    }
}

/// **W0405 with spawn and join.** A parent CFG starts a child task at its
/// spawn nodes (`sp`) and waits for it at its join nodes (`jn`). Let `act`
/// be closed under the rules of `active`, let the checker accept the parent
/// (with the spawn as a mutation of the child writes) and the child, and let
/// `w0405` hold at the nodes of `act`. Then in each run no pending
/// instruction of the parent or of the child has UB, and the pending
/// instructions of the two do not race.
pub proof fn task_soundness_spawn(
    cp: Cfg,
    ssp: SState,
    annp: Seq<SState>,
    sp: Seq<bool>,
    jn: Seq<bool>,
    act: spec_fn(int) -> bool,
    cc: Cfg,
    annc: Seq<SState>,
    sched: Seq<nat>,
    trace: Seq<TState>,
)
    requires
        inv(tview(trace[0], 0), ssp),
        cfg_check(cp, ssp, annp),
        cfg_check(cc, annc[0], annc),
        sp.len() == cp.len(),
        jn.len() == cp.len(),
        spawn_start(cp, annp, sp, annc),
        spawn_kill(cp, annp, sp, wr(cc, annc)),
        act_closed(cp, sp, jn, act),
        w0405(cp, annp, act, cc, annc),
        cfg_no_frees(cc),
        pno_frees(cp, sp, act),
        is_strace(cp, cc, sp, jn, sched, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() && #[trigger] trace[k].t0.pc < cp.len() ==> !ub(
            tview(trace[k], 0),
            cp[trace[k].t0.pc as int].instr,
        ),
        forall|k: int| 0 <= k < trace.len() && #[trigger] running(cc, trace[k]) ==> !ub(
            tview(trace[k], 1),
            cc[trace[k].t1.pc as int].instr,
        ),
        forall|k: int|
            0 <= k < trace.len() && #[trigger] running(cc, trace[k]) && trace[k].t0.pc < cp.len() ==> {
                let i = cp[trace[k].t0.pc as int].instr;
                let j = cc[trace[k].t1.pc as int].instr;
                &&& acc_race_free(tview(trace[k], 0), i, tview(trace[k], 1), j)
                &&& acc_race_free(tview(trace[k], 1), j, tview(trace[k], 0), i)
            },
{
    assert(spawn_ok(cp, ssp, annp, sp, jn, act, cc, annc));
    let wc = wr(cc, annc);
    let w = wp(cp, annp, act);
    assert forall|k: int| 0 <= k < trace.len() && #[trigger] trace[k].t0.pc < cp.len() implies !ub(
        tview(trace[k], 0),
        cp[trace[k].t0.pc as int].instr,
    ) by {
        lemma_sinv_along(cp, ssp, annp, sp, jn, act, cc, annc, sched, trace, k as nat);
        let n = trace[k].t0.pc as int;
        assert(instr_ok(annp[n], cp[n].instr));
        lemma_no_ub(tview(trace[k], 0), annp[n], cp[n].instr);
    }
    assert forall|k: int| 0 <= k < trace.len() && #[trigger] running(cc, trace[k]) implies !ub(
        tview(trace[k], 1),
        cc[trace[k].t1.pc as int].instr,
    ) by {
        lemma_sinv_along(cp, ssp, annp, sp, jn, act, cc, annc, sched, trace, k as nat);
        let m = trace[k].t1.pc as int;
        lemma_kid_facts(cp, ssp, annp, sp, jn, act, cc, annc, m);
        lemma_no_ub(tview(trace[k], 1), filt(annc[m], w), cc[m].instr);
    }
    assert forall|k: int| 0 <= k < trace.len() && #[trigger] running(cc, trace[k]) && trace[k].t0.pc < cp.len() implies {
        let i = cp[trace[k].t0.pc as int].instr;
        let j = cc[trace[k].t1.pc as int].instr;
        &&& acc_race_free(tview(trace[k], 0), i, tview(trace[k], 1), j)
        &&& acc_race_free(tview(trace[k], 1), j, tview(trace[k], 0), i)
    } by {
        let ts = trace[k];
        lemma_sinv_along(cp, ssp, annp, sp, jn, act, cc, annc, sched, trace, k as nat);
        let n = ts.t0.pc as int;
        let m = ts.t1.pc as int;
        let i = cp[n].instr;
        let j = cc[m].instr;
        let b = annp[n];
        let fk = filt(annc[m], w);
        assert(instr_ok(b, i));
        lemma_kid_facts(cp, ssp, annp, sp, jn, act, cc, annc, m);
        assert(act(n));
        assert forall|g: Group, h: Group| #[trigger] mut_group(b, i, g) && #[trigger] acc_group(fk, j, h) implies !overlap(g, h) by {
            assert(caccs(cc, annc, h));
        }
        lemma_acc_race_free(tview(ts, 0), b, i, tview(ts, 1), fk, j);
        assert forall|g: Group, h: Group| #[trigger] mut_group(fk, j, g) && #[trigger] acc_group(b, i, h) implies !overlap(g, h) by {
            assert(cwrites(cc, annc, g));
        }
        lemma_acc_race_free(tview(ts, 1), fk, j, tview(ts, 0), b, i);
    }
}

} // verus!
