//! # L1b. Footprints: a model meaning for `within` and `overlaps`
//!
//! The exec core (`crates/weft-verified/src/places.rs`) has `within`,
//! `overlaps` and `inside_stated`, and `W0301::overlaps`
//! (`crates/weft-verified/src/w0301.rs`) is `overlaps(P, Q)` of
//! `spec/weft.dl` with the wildcard rules. The checker uses them for the
//! signature cover (W0703, W0312), the overlap of arguments and of task
//! places (W0405), the stated places of a result (W0203, W0204) and the task
//! rules (W0605). `Ctx::overlaps` calls `W0301::overlaps`, and
//! `Ctx::inside_stated` calls `places::inside_stated`. This file gives them a
//! meaning in the B3 layout model (`proofs/borrowing/src/layout.rs`).
//!
//! The footprint of a place is a set of concrete locations. A concrete
//! location is a root and a concrete path: model steps, each with an index
//! that selects one kid of a `Kid` step. The B3 footprint of a model place
//! (`lfoot`) is the set of concrete paths that extend its flat path. These
//! are the inline part of the place and the kids that are owned under it,
//! with everything below them (`lemma_lfoot_parts`). This is the footprint of
//! a mutable argument in `lcallee_effect`.
//!
//! An exec place is read as the model place of its coarse path (each split
//! side read as the elements step, as in `thm_split_sound`). A split side
//! `[..k]` or `[k..]` also limits the index of its kid: the index is below or
//! at or above the split point. The split points are free (`cut`): each
//! theorem holds for all split points.
//!
//! A place of the facts can be a wildcard place. Its footprint (`wfoot`) is
//! the footprint of a place `istep`: inside a one-place wildcard place `W`,
//! the one unknown place `at(W)` and then the steps below `W`; else the
//! outermost wildcard base. The places `at` are free inside their bases
//! (`at_ok`): each theorem holds for all of them.
//!
//! The theorems:
//!
//! * `thm_overlaps_sound`: if two footprints have a common location, then the
//!   roots are equal and `spec_overlaps` holds.
//! * `thm_w0301_overlaps_sound`: if the footprints of two places of the facts
//!   have a common location, then `s_overlaps` (the spec of
//!   `W0301::overlaps`, with the wildcard rules) holds.
//! * `thm_within_footprint`: if `spec_within(m, d)` and the steps of `m` and
//!   `d` have the same stability (`same_stab`), then the footprint of `m` is
//!   inside the footprint of `d`. Typed places have the same stability
//!   (`lemma_typed_same_stab`).
//! * `thm_inside_stated_sound`: the same for the stated place of a result.
//! * `lemma_w0301_ov_sound`: the hypothesis `ov_sound` of `tasks_link.rs`
//!   holds for an overlap function that covers `W0301::overlaps`, if the
//!   model groups are inside the places (`groups_ok`).
//!   `w0405_check_w0301` and `thm_w0405_no_race_w0301` are the W0405
//!   theorems with this discharge.
//! * `within_in_model`, `overlaps_in_model`, `w0301_overlaps_in_model` and
//!   `inside_stated_in_model`: the exec functions that the checker calls,
//!   through their postconditions only.

use vstd::prelude::*;
use crate::places::{
    Step, StepKind, spec_within, spec_overlaps, spec_may_prefix, spec_step_alias, spec_step_within,
    spec_invalidates, spec_crosses_unstable, spec_inside_stated, opt_steps, within, overlaps,
    inside_stated,
};
use crate::places_link::{
    emb_step, emb_path, to_lplace, lplace, coarse, coarse_step, opposite_sides, typed_by, lemma_flat_lplace,
    lemma_flat_to_lplace, lemma_coarse, lemma_coarse_step_alias, lemma_emb_step_injective,
    thm_lkills_implies_invalidates,
};
use crate::layout::{PStep, LPlace, flat, flat_hops, lkills};
use crate::model::{Label, Local, Group, SState, ub};
use crate::w0301::{
    W0301, WFacts, s_wf, s_overlaps, s_one, s_outer, s_base, s_in_one, s_same_one, s_one_place, s_wildcard,
    s_place_wf, is_place, st, rt, par, lemma_par, lemma_outer, lemma_one_in, lemma_in_one, lemma_same_one,
    lemma_overlaps, lemma_ovl0, lemma_ovl_prefixes, lemma_step_alias_refl,
};
use crate::places::lemma_step_alias_symmetric;
use crate::dataflow_link::{cfg_wf, cfg_succ, gsteps};
use crate::cfg::{Cfg, cfg_check};
use crate::soundness::inv;
use crate::tasks::{TState, tview, overlap};
use crate::tasks_cfg::*;
use crate::tasks_link::{
    ov_sound, tfacts_ok, no_conflict, act_lfp, views, lemma_overlap_gsteps, thm_w0405_no_race, w0405_check,
};
use crate::dataflow::spec_view;
use crate::factgen::{spec_det, spec_rel};
use crate::task_conflict::{TaskHit, spec_det1};

verus! {

// ---------------------------------------------------------------------------
// The B3 footprint of a model place
// ---------------------------------------------------------------------------

/// The model steps of a concrete path, without the indices.
pub open spec fn erase(c: Seq<(PStep, nat)>) -> Seq<PStep> {
    c.map_values(|x: (PStep, nat)| x.0)
}

/// The B3 footprint of the model place `lp`: the concrete location `(r, c)`
/// is at or below `lp`.
pub open spec fn lfoot(lp: LPlace, r: Local, c: Seq<(PStep, nat)>) -> bool {
    r == lp.root && flat(lp).is_prefix_of(erase(c))
}

/// The structured place `cp` is in the inline part of `lp`: the same hops,
/// and a tail that extends the tail of `lp`.
pub open spec fn in_inline(lp: LPlace, cp: LPlace) -> bool {
    &&& cp.root == lp.root
    &&& cp.hops == lp.hops
    &&& lp.tail.is_prefix_of(cp.tail)
}

/// The structured place `cp` is in a kid that `lp` owns, or below it: `cp`
/// has the hops of `lp` and more. The first new hop goes through an inline
/// path that extends the tail of `lp`. This is `owned_under` of `layout.rs`
/// on the static owner path.
pub open spec fn in_owned_kid(lp: LPlace, cp: LPlace) -> bool {
    &&& cp.root == lp.root
    &&& lp.hops.len() < cp.hops.len()
    &&& cp.hops.subrange(0, lp.hops.len() as int) == lp.hops
    &&& lp.tail.is_prefix_of(cp.hops[lp.hops.len() as int].0)
}

/// The path has a `Kid` step.
pub open spec fn has_kid(b: Seq<PStep>) -> bool {
    exists|j: int| 0 <= j < b.len() && #[trigger] b[j] is Kid
}

/// The structured place of `a + b` from the structured place of `a`. If `b`
/// has no `Kid` step, the hops stay and `b` extends the tail. Else the hops
/// get longer, and the first new hop goes through the tail of `a` and more.
pub proof fn lemma_to_lplace_append(root: Local, a: Seq<PStep>, b: Seq<PStep>)
    ensures
        ({
            let pa = to_lplace(root, a);
            let pc = to_lplace(root, a + b);
            &&& !has_kid(b) ==> pc.hops == pa.hops && pc.tail == pa.tail + b
            &&& has_kid(b) ==> in_owned_kid(pa, pc)
        }),
    decreases b.len(),
{
    let pa = to_lplace(root, a);
    let pc = to_lplace(root, a + b);
    if b.len() == 0 {
        assert(a + b =~= a);
        assert(pa.tail + b =~= pa.tail);
    } else {
        let b0 = b.drop_last();
        lemma_to_lplace_append(root, a, b0);
        let p0 = to_lplace(root, a + b0);
        assert((a + b).drop_last() =~= a + b0);
        assert((a + b).last() == b.last());
        assert(has_kid(b) == (has_kid(b0) || b.last() is Kid)) by {
            if has_kid(b0) {
                let j = choose|j: int| 0 <= j < b0.len() && #[trigger] b0[j] is Kid;
                assert(b[j] == b0[j]);
            }
            if b.last() is Kid {
                assert(b[b.len() - 1] is Kid);
            }
            if has_kid(b) {
                let j = choose|j: int| 0 <= j < b.len() && #[trigger] b[j] is Kid;
                if j < b.len() - 1 {
                    assert(b0[j] == b[j]);
                }
            }
        }
        match b.last() {
            PStep::Kid(l) => {
                assert(pc.hops == p0.hops.push((p0.tail, l)));
                if !has_kid(b0) {
                    assert(pc.hops.subrange(0, pa.hops.len() as int) =~= pa.hops);
                    assert(pc.hops[pa.hops.len() as int].0 == pa.tail + b0);
                    assert(pa.tail.is_prefix_of(pa.tail + b0)) by {
                        assert(pa.tail =~= (pa.tail + b0).subrange(0, pa.tail.len() as int));
                    }
                } else {
                    assert(pc.hops.subrange(0, pa.hops.len() as int) =~= p0.hops.subrange(
                        0,
                        pa.hops.len() as int,
                    ));
                    assert(pc.hops[pa.hops.len() as int] == p0.hops[pa.hops.len() as int]);
                }
            },
            st => {
                assert(pc.hops == p0.hops);
                assert(pc.tail == p0.tail.push(st));
                if !has_kid(b0) {
                    assert(pa.tail + b0.push(st) =~= (pa.tail + b0).push(st));
                    assert(b0.push(st) =~= b);
                }
            },
        }
    }
}

/// A hop and its inline owner path come before the steps of the later hops.
pub proof fn lemma_flat_hops_prefix(h: Seq<(Seq<PStep>, Label)>, n: int)
    requires
        0 <= n < h.len(),
    ensures
        (flat_hops(h.subrange(0, n)) + h[n].0).is_prefix_of(flat_hops(h)),
    decreases h.len(),
{
    let x = flat_hops(h.subrange(0, n)) + h[n].0;
    let h0 = h.drop_last();
    if n == h.len() - 1 {
        assert(h.subrange(0, n) =~= h0);
        assert(flat_hops(h) == flat_hops(h0) + h.last().0 + seq![PStep::Kid(h.last().1)]);
        assert(x =~= flat_hops(h).subrange(0, x.len() as int));
    } else {
        lemma_flat_hops_prefix(h0, n);
        assert(h0.subrange(0, n) =~= h.subrange(0, n));
        assert(h0[n] == h[n]);
        let y = flat_hops(h0);
        assert(flat_hops(h) == y + h.last().0 + seq![PStep::Kid(h.last().1)]);
        assert(x =~= flat_hops(h).subrange(0, x.len() as int)) by {
            assert forall|i: int| 0 <= i < x.len() implies #[trigger] x[i] == flat_hops(h)[i] by {
                assert(x[i] == y[i]);
            }
        }
    }
}

/// **The B3 footprint is the inline part plus the owned kids.** Let `lp` be
/// the structured place of a flat path, as the B3 checker builds it. A
/// concrete location is in `lfoot(lp)` exactly when its structured place is
/// in the inline part of `lp` or in a kid that `lp` owns. These are the parts
/// that `lcallee_effect` lets a callee change for a mutable argument at `lp`
/// (`in_mut_region`, `kid_mut` and `full_fp`).
pub proof fn lemma_lfoot_parts(root: Local, ps: Seq<PStep>, r: Local, c: Seq<(PStep, nat)>)
    ensures
        lfoot(to_lplace(root, ps), r, c) == (in_inline(to_lplace(root, ps), to_lplace(r, erase(c)))
            || in_owned_kid(to_lplace(root, ps), to_lplace(r, erase(c)))),
{
    let lp = to_lplace(root, ps);
    let e = erase(c);
    let cp = to_lplace(r, e);
    lemma_flat_to_lplace(root, ps);
    lemma_flat_to_lplace(r, e);
    if lfoot(lp, r, c) {
        let b = e.subrange(ps.len() as int, e.len() as int);
        assert(ps + b =~= e);
        lemma_to_lplace_append(root, ps, b);
        if !has_kid(b) {
            assert(lp.tail.is_prefix_of(lp.tail + b)) by {
                assert(lp.tail =~= (lp.tail + b).subrange(0, lp.tail.len() as int));
            }
        }
    }
    if in_inline(lp, cp) {
        assert(flat(cp) == flat_hops(lp.hops) + cp.tail);
        assert(flat(lp) =~= flat(cp).subrange(0, flat(lp).len() as int)) by {
            assert forall|i: int| 0 <= i < flat(lp).len() implies #[trigger] flat(lp)[i] == flat(cp)[i] by {
                if i >= flat_hops(lp.hops).len() {
                    let t = i - flat_hops(lp.hops).len();
                    assert(lp.tail[t] == cp.tail.subrange(0, lp.tail.len() as int)[t]);
                }
            }
        }
    }
    if in_owned_kid(lp, cp) {
        let n = lp.hops.len() as int;
        lemma_flat_hops_prefix(cp.hops, n);
        let x = flat_hops(cp.hops.subrange(0, n)) + cp.hops[n].0;
        assert(flat(lp) =~= flat(cp).subrange(0, flat(lp).len() as int)) by {
            assert forall|i: int| 0 <= i < flat(lp).len() implies #[trigger] flat(lp)[i] == flat(cp)[i] by {
                if i >= flat_hops(lp.hops).len() {
                    let t = i - flat_hops(lp.hops).len();
                    assert(lp.tail[t] == cp.hops[n].0.subrange(0, lp.tail.len() as int)[t]);
                }
                assert(flat(lp)[i] == x[i]);
                assert(x[i] == flat_hops(cp.hops).subrange(0, x.len() as int)[i]);
            }
        }
    }
}

// ---------------------------------------------------------------------------
// The footprint of an exec place
// ---------------------------------------------------------------------------

/// The kid index `i` is on the side of the split that the step `s` names.
/// The split point of split `k` is `cut(k)`. A step that is not a split side
/// does not limit the index.
pub open spec fn side_ok(cut: spec_fn(u32) -> nat, s: Step, i: nat) -> bool {
    match s.kind {
        StepKind::Seg { split, hi } => if hi {
            i >= cut(split)
        } else {
            i < cut(split)
        },
        _ => true,
    }
}

/// **The footprint of the exec place `(root, p)`** for the split points
/// `cut`: the B3 footprint of the coarse model place, where each split side
/// keeps only the kids on its side.
pub open spec fn foot(cut: spec_fn(u32) -> nat, root: Local, p: Seq<Step>, r: Local, c: Seq<(PStep, nat)>) -> bool {
    &&& lfoot(lplace(root, coarse(p)), r, c)
    &&& forall|i: int| 0 <= i < p.len() ==> #[trigger] side_ok(cut, p[i], c[i].1)
}

/// The model step of position `i` of a footprint location is the embedded
/// coarse step.
pub proof fn lemma_foot_step(cut: spec_fn(u32) -> nat, root: Local, p: Seq<Step>, r: Local, c: Seq<(PStep, nat)>)
    requires
        foot(cut, root, p, r, c),
    ensures
        r == root,
        p.len() <= c.len(),
        forall|i: int| 0 <= i < p.len() ==> #[trigger] c[i].0 == emb_step(coarse_step(p[i])),
{
    lemma_coarse(p);
    lemma_flat_lplace(root, coarse(p));
    let f = emb_path(coarse(p));
    assert forall|i: int| 0 <= i < p.len() implies #[trigger] c[i].0 == emb_step(coarse_step(p[i])) by {
        assert(f[i] == erase(c).subrange(0, f.len() as int)[i]);
        assert(erase(c)[i] == c[i].0);
        assert(f[i] == emb_step(coarse(p)[i]));
    }
}

/// **Overlap soundness.** If the footprints of two exec places have a common
/// location, then the roots are equal and `spec_overlaps` holds. This holds
/// for all places and all split points.
pub proof fn thm_overlaps_sound(
    cut: spec_fn(u32) -> nat,
    ra: Local,
    a: Seq<Step>,
    rb: Local,
    b: Seq<Step>,
    r: Local,
    c: Seq<(PStep, nat)>,
)
    ensures
        foot(cut, ra, a, r, c) && foot(cut, rb, b, r, c) ==> ra == rb && spec_overlaps(a, b),
{
    if foot(cut, ra, a, r, c) && foot(cut, rb, b, r, c) {
        lemma_foot_step(cut, ra, a, r, c);
        lemma_foot_step(cut, rb, b, r, c);
        assert forall|i: int|
            #![trigger a[i]]
            #![trigger b[i]]
            0 <= i < a.len() && i < b.len() implies spec_step_alias(a[i], b[i])
            && spec_step_alias(b[i], a[i]) by {
            assert(c[i].0 == emb_step(coarse_step(a[i])));
            assert(c[i].0 == emb_step(coarse_step(b[i])));
            lemma_emb_step_injective(coarse_step(a[i]), coarse_step(b[i]));
            assert(coarse_step(a[i]) == coarse_step(b[i]));
            assert(side_ok(cut, a[i], c[i].1));
            assert(side_ok(cut, b[i], c[i].1));
            assert(!opposite_sides(a[i], b[i]));
            assert(!opposite_sides(b[i], a[i]));
            lemma_coarse_step_alias(a[i], b[i]);
            lemma_coarse_step_alias(b[i], a[i]);
        }
        if a.len() <= b.len() {
            assert(spec_may_prefix(a, b));
        } else {
            assert(spec_may_prefix(b, a));
        }
    }
}

/// The steps of `m` and `d` have the same stability at each position of `d`.
pub open spec fn same_stab(m: Seq<Step>, d: Seq<Step>) -> bool {
    forall|i: int| 0 <= i < d.len() && i < m.len() ==> #[trigger] m[i].unstable == d[i].unstable
}

/// **Inclusion soundness.** If `spec_within(m, d)` and the steps have the
/// same stability, then the footprint of `m` is inside the footprint of `d`.
/// This holds for all places and all split points.
pub proof fn thm_within_footprint(
    cut: spec_fn(u32) -> nat,
    root: Local,
    m: Seq<Step>,
    d: Seq<Step>,
    r: Local,
    c: Seq<(PStep, nat)>,
)
    ensures
        spec_within(m, d) && same_stab(m, d) && foot(cut, root, m, r, c) ==> foot(cut, root, d, r, c),
{
    if spec_within(m, d) && same_stab(m, d) && foot(cut, root, m, r, c) {
        lemma_foot_step(cut, root, m, r, c);
        lemma_coarse(d);
        lemma_flat_lplace(root, coarse(d));
        let f = emb_path(coarse(d));
        assert forall|i: int| 0 <= i < d.len() implies #[trigger] coarse_step(d[i]) == coarse_step(m[i])
            && side_ok(cut, d[i], c[i].1) by {
            assert(spec_step_within(m[i], d[i]));
            assert(m[i].unstable == d[i].unstable);
            assert(side_ok(cut, m[i], c[i].1));
        }
        assert(f =~= erase(c).subrange(0, f.len() as int)) by {
            assert forall|i: int| 0 <= i < f.len() implies #[trigger] f[i] == erase(c)[i] by {
                assert(f[i] == emb_step(coarse(d)[i]));
                assert(coarse(d)[i] == coarse_step(d[i]));
                assert(erase(c)[i] == c[i].0);
            }
        }
    }
}

/// Typed places have the same stability: if the stability of each coarse
/// step is a function of the coarse steps before it and of its kind, then
/// `spec_within(m, d)` gives `same_stab(m, d)`.
pub proof fn lemma_typed_same_stab(stab: spec_fn(Seq<Step>, StepKind) -> bool, m: Seq<Step>, d: Seq<Step>)
    requires
        typed_by(stab, coarse(m)),
        typed_by(stab, coarse(d)),
        spec_within(m, d),
    ensures
        same_stab(m, d),
{
    lemma_coarse(m);
    lemma_coarse(d);
    lemma_typed_prefix(stab, m, d, d.len() as int);
    assert forall|i: int| 0 <= i < d.len() && i < m.len() implies #[trigger] m[i].unstable == d[i].unstable by {
        lemma_typed_prefix(stab, m, d, i + 1);
        assert(coarse(m).subrange(0, i + 1)[i] == coarse(d).subrange(0, i + 1)[i]);
        lemma_coarse_step_alias(m[i], m[i]);
        lemma_coarse_step_alias(d[i], d[i]);
    }
}

/// The coarse paths of typed places `m` and `d` with `spec_within(m, d)` are
/// equal up to position `n`.
pub proof fn lemma_typed_prefix(stab: spec_fn(Seq<Step>, StepKind) -> bool, m: Seq<Step>, d: Seq<Step>, n: int)
    requires
        typed_by(stab, coarse(m)),
        typed_by(stab, coarse(d)),
        spec_within(m, d),
        0 <= n <= d.len(),
    ensures
        coarse(m).subrange(0, n) == coarse(d).subrange(0, n),
    decreases n,
{
    lemma_coarse(m);
    lemma_coarse(d);
    if n > 0 {
        let i = n - 1;
        lemma_typed_prefix(stab, m, d, i);
        assert(spec_step_within(m[i], d[i]));
        let cm = coarse(m);
        let cd = coarse(d);
        assert(cm[i].kind == cd[i].kind);
        assert(cm[i].unstable == stab(cm.subrange(0, i), cm[i].kind));
        assert(cd[i].unstable == stab(cd.subrange(0, i), cd[i].kind));
        assert(cm[i] == cd[i]);
        assert(cm.subrange(0, n) =~= cm.subrange(0, i).push(cm[i]));
        assert(cd.subrange(0, n) =~= cd.subrange(0, i).push(cd[i]));
    }
}

/// **Inclusion soundness, typed.** The corollary for typed places.
pub proof fn thm_within_footprint_typed(
    stab: spec_fn(Seq<Step>, StepKind) -> bool,
    cut: spec_fn(u32) -> nat,
    root: Local,
    m: Seq<Step>,
    d: Seq<Step>,
    r: Local,
    c: Seq<(PStep, nat)>,
)
    requires
        typed_by(stab, coarse(m)),
        typed_by(stab, coarse(d)),
        spec_within(m, d),
        foot(cut, root, m, r, c),
    ensures
        foot(cut, root, d, r, c),
{
    lemma_typed_same_stab(stab, m, d);
    thm_within_footprint(cut, root, m, d, r, c);
}

/// A place is inside each prefix of it. Thus the footprint of a place is
/// inside the footprint of its wildcard base.
pub proof fn lemma_prefix_within(p: Seq<Step>, b: Seq<Step>)
    requires
        b.is_prefix_of(p),
    ensures
        spec_within(p, b),
        same_stab(p, b),
{
    assert forall|i: int| 0 <= i < b.len() implies #[trigger] spec_step_within(p[i], b[i]) by {
        assert(b[i] == p.subrange(0, b.len() as int)[i]);
    }
    assert forall|i: int| 0 <= i < b.len() && i < p.len() implies #[trigger] p[i].unstable == b[i].unstable by {
        assert(b[i] == p.subrange(0, b.len() as int)[i]);
    }
}

// ---------------------------------------------------------------------------
// The stated place of a result
// ---------------------------------------------------------------------------

/// **The stated place.** If `spec_inside_stated(a, d, wild, base)`:
///
/// * For a wildcard place `d`, the base exists, and the footprint of `a` is
///   inside the footprint of the base (with the same stability).
/// * Else the footprint of `a` is inside the footprint of `d` (with the same
///   stability), and a mutation of `d` does not kill a reference into `a`:
///   not by rule 3, not by `lkills` on the embedded places, and not by
///   `lkills` on the coarse places.
pub proof fn thm_inside_stated_sound(
    cut: spec_fn(u32) -> nat,
    root: Local,
    a: Seq<Step>,
    d: Seq<Step>,
    wild: bool,
    base: Option<Seq<Step>>,
    r: Local,
    c: Seq<(PStep, nat)>,
)
    requires
        spec_inside_stated(a, d, wild, base),
    ensures
        wild ==> base is Some && (same_stab(a, base->0) && foot(cut, root, a, r, c) ==> foot(
            cut,
            root,
            base->0,
            r,
            c,
        )),
        !wild ==> (same_stab(a, d) && foot(cut, root, a, r, c) ==> foot(cut, root, d, r, c)),
        !wild ==> !spec_invalidates(d, a),
        !wild ==> !lkills(lplace(root, d), lplace(root, a)),
        !wild ==> !lkills(lplace(root, coarse(d)), lplace(root, coarse(a))),
{
    if wild {
        thm_within_footprint(cut, root, a, base->0, r, c);
    } else {
        thm_within_footprint(cut, root, a, d, r, c);
        thm_lkills_implies_invalidates(root, d, root, a);
        thm_lkills_implies_invalidates(root, coarse(d), root, coarse(a));
        lemma_coarse(a);
        if spec_crosses_unstable(d.len() as int, coarse(a)) {
            let k = choose|k: int| d.len() <= k < coarse(a).len() && #[trigger] coarse(a)[k].unstable;
            lemma_coarse_step_alias(a[k], a[k]);
            assert(a[k].unstable);
        }
    }
}

// ---------------------------------------------------------------------------
// The exec functions
// ---------------------------------------------------------------------------

/// The cover test of the checker (`Ctx::within` in
/// `crates/weft-check/src/rules.rs`): the same root, then the verified
/// `within`. If it is true, the footprint of `p` is inside the footprint of
/// `d` for all split points (with the same stability). The proof uses only
/// the postcondition of `within`.
pub fn within_in_model(rp: u32, p: &[Step], rd: u32, d: &[Step]) -> (res: bool)
    ensures
        res == (rp == rd && spec_within(p@, d@)),
        forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            res && same_stab(p@, d@) && #[trigger] foot(cut, rp as nat, p@, r, c) ==> foot(cut, rd as nat, d@, r, c),
{
    let res = rp == rd && within(p, d);
    proof {
        assert forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            res && same_stab(p@, d@) && #[trigger] foot(cut, rp as nat, p@, r, c) implies foot(
            cut,
            rd as nat,
            d@,
            r,
            c,
        ) by {
            thm_within_footprint(cut, rp as nat, p@, d@, r, c);
        }
    }
    res
}

/// The overlap test on two places: the same root, then the verified
/// `overlaps`. If the footprints have a common location for some split
/// points, the result is true. The proof uses only the postcondition of
/// `overlaps`.
pub fn overlaps_in_model(ra: u32, a: &[Step], rb: u32, b: &[Step]) -> (res: bool)
    ensures
        res == (ra == rb && spec_overlaps(a@, b@)),
        forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            #[trigger] foot(cut, ra as nat, a@, r, c) && foot(cut, rb as nat, b@, r, c) ==> res,
{
    let res = ra == rb && overlaps(a, b);
    proof {
        assert forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            #[trigger] foot(cut, ra as nat, a@, r, c) && foot(cut, rb as nat, b@, r, c) implies res by {
            thm_overlaps_sound(cut, ra as nat, a@, rb as nat, b@, r, c);
        }
    }
    res
}

/// The stated-place test of the checker (`Ctx::inside_stated`): the root of
/// the stated region (the base for a wildcard place, else `d`), then the
/// verified `inside_stated`. The proof uses only the postcondition of
/// `inside_stated`.
pub fn inside_stated_in_model(ra: u32, a: &[Step], rd: u32, d: &[Step], wild: bool, base: Option<&[Step]>) -> (res:
    bool)
    ensures
        res == (ra == rd && spec_inside_stated(a@, d@, wild, opt_steps(base))),
        res && wild ==> opt_steps(base) is Some && forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            same_stab(a@, opt_steps(base)->0) && #[trigger] foot(cut, ra as nat, a@, r, c) ==> foot(
                cut,
                rd as nat,
                opt_steps(base)->0,
                r,
                c,
            ),
        res && !wild ==> forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            same_stab(a@, d@) && #[trigger] foot(cut, ra as nat, a@, r, c) ==> foot(cut, rd as nat, d@, r, c),
        res && !wild ==> !spec_invalidates(d@, a@) && !lkills(lplace(rd as nat, d@), lplace(ra as nat, a@))
            && !lkills(lplace(rd as nat, coarse(d@)), lplace(ra as nat, coarse(a@))),
{
    let res = ra == rd && inside_stated(a, d, wild, base);
    proof {
        if res {
            let b = opt_steps(base);
            assert forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
                #[trigger] foot(cut, ra as nat, a@, r, c) implies (wild && same_stab(a@, b->0) ==> foot(
                cut,
                rd as nat,
                b->0,
                r,
                c,
            )) && (!wild && same_stab(a@, d@) ==> foot(cut, rd as nat, d@, r, c)) by {
                thm_inside_stated_sound(cut, ra as nat, a@, d@, wild, b, r, c);
            }
            if !wild {
                thm_inside_stated_sound(|k: u32| 0nat, ra as nat, a@, d@, wild, b, 0nat, Seq::empty());
            }
        }
    }
    res
}

// ---------------------------------------------------------------------------
// The overlap of the checker: `W0301::overlaps` with the wildcard rules
// ---------------------------------------------------------------------------

/// The places `x` and `p` of `w`: `x` is an ancestor of `p` (or `p` itself),
/// with the root of `p`, and the steps of `x` are a prefix of the steps of `p`.
pub open spec fn anc(w: WFacts, x: int, p: int) -> bool {
    &&& is_place(w, x)
    &&& rt(w, x) == rt(w, p)
    &&& st(w, x).is_prefix_of(st(w, p))
}

/// The place `p` is in the one-place wildcard place `x`. Then `x` is an
/// ancestor of `p`, and `p` and `x` have the same outermost wildcard base.
pub proof fn lemma_in_one_anc(w: WFacts, p: int, x: int)
    requires
        s_wf(w),
        is_place(w, p),
        s_in_one(w, p, x),
    ensures
        anc(w, x, p),
        s_outer(w, x) is Some,
        s_outer(w, p) == s_outer(w, x),
    decreases p,
{
    if p == x && s_one_place(w, x) && s_wildcard(w, x) {
        assert(s_place_wf(w, x));
        lemma_par(w, x);
        assert(st(w, x) =~= st(w, p).subrange(0, st(w, x).len() as int));
    } else {
        lemma_par(w, p);
        let q = par(w, p);
        lemma_in_one_anc(w, q, x);
        assert(st(w, x) =~= st(w, p).subrange(0, st(w, x).len() as int)) by {
            assert forall|i: int| 0 <= i < st(w, x).len() implies #[trigger] st(w, x)[i] == st(w, p)[i] by {
                assert(st(w, x)[i] == st(w, q).subrange(0, st(w, x).len() as int)[i]);
            }
        }
    }
}

/// The outermost wildcard base of a place is an ancestor of it.
pub proof fn lemma_base_anc(w: WFacts, p: int)
    requires
        s_wf(w),
        is_place(w, p),
    ensures
        anc(w, s_base(w, p), p),
{
    lemma_outer(w, p);
    let b = s_base(w, p);
    if s_outer(w, p) is Some {
        assert(st(w, b) =~= st(w, p).subrange(0, st(w, b).len() as int));
    } else {
        assert(st(w, p) =~= st(w, p).subrange(0, st(w, p).len() as int));
    }
}

/// The steps of `p` below its ancestor `x`.
pub open spec fn tail_below(w: WFacts, x: int, p: int) -> Seq<Step> {
    st(w, p).subrange(st(w, x).len() as int, st(w, p).len() as int)
}

/// **The place that the footprint of a place of the facts comes from.** The
/// checker reads a wildcard place as any place inside its base, with two
/// rules (`spec/weft.dl`, `overlaps`):
///
/// * A one-place wildcard place `W` names one unknown place: `at(W)`. Each
///   place `p` inside `W` is that place, then the steps of `p` below `W`.
/// * Each other place inside a wildcard place can be anywhere inside its
///   outermost wildcard base. Its footprint is the footprint of that base.
///
/// A place with no wildcard place on its path is its own base.
pub open spec fn istep(w: WFacts, at: spec_fn(int) -> Seq<Step>, p: int) -> Seq<Step> {
    match s_one(w, p) {
        Some(x) => at(x as int) + tail_below(w, x as int, p),
        None => st(w, s_base(w, p)),
    }
}

/// The place `at(W)` of each one-place wildcard place `W` is inside the
/// outermost wildcard base of `W`: the steps of the base are a prefix.
pub open spec fn at_ok(w: WFacts, at: spec_fn(int) -> Seq<Step>) -> bool {
    forall|x: int|
        is_place(w, x) && #[trigger] s_one(w, x) == Some(x as usize) ==> st(w, s_base(w, x)).is_prefix_of(at(x))
}

/// **The footprint of a place of the facts** for the split points `cut` and
/// the places `at` of the one-place wildcard places: the footprint of
/// `istep` at the root of the place.
pub open spec fn wfoot(
    w: WFacts,
    at: spec_fn(int) -> Seq<Step>,
    cut: spec_fn(u32) -> nat,
    p: int,
    r: Local,
    c: Seq<(PStep, nat)>,
) -> bool {
    foot(cut, rt(w, p) as nat, istep(w, at, p), r, c)
}

/// The one-place wildcard place of `p`: it is an ancestor of `p`, the place
/// of its own `s_one`, and it has the outermost base of `p`.
pub proof fn lemma_one_facts(w: WFacts, p: int)
    requires
        s_wf(w),
        is_place(w, p),
        s_one(w, p) is Some,
    ensures
        ({
            let x = s_one(w, p)->0 as int;
            &&& anc(w, x, p)
            &&& s_one(w, x) == Some(x as usize)
            &&& s_base(w, x) == s_base(w, p)
        }),
{
    let x = s_one(w, p)->0 as int;
    lemma_one_in(w, p);
    lemma_in_one_anc(w, p, x);
    lemma_in_one(w, p, x);
}

/// The steps of the base of `p` are a prefix of `istep` of `p`.
pub proof fn lemma_istep_base(w: WFacts, at: spec_fn(int) -> Seq<Step>, p: int)
    requires
        s_wf(w),
        is_place(w, p),
        at_ok(w, at),
    ensures
        st(w, s_base(w, p)).is_prefix_of(istep(w, at, p)),
        anc(w, s_base(w, p), p),
{
    lemma_base_anc(w, p);
    let b = s_base(w, p);
    match s_one(w, p) {
        Some(x) => {
            let x = x as int;
            lemma_one_facts(w, p);
            let a = at(x);
            assert(st(w, b).is_prefix_of(a));
            assert(st(w, b) =~= (a + tail_below(w, x, p)).subrange(0, st(w, b).len() as int)) by {
                assert forall|i: int| 0 <= i < st(w, b).len() implies #[trigger] st(w, b)[i] == (a + tail_below(
                    w,
                    x,
                    p,
                ))[i] by {
                    assert(st(w, b)[i] == a.subrange(0, st(w, b).len() as int)[i]);
                }
            }
        },
        None => {
            assert(st(w, b) =~= st(w, b).subrange(0, st(w, b).len() as int));
        },
    }
}

/// A common head `u` or `v` before the steps `ta` and `tb` does not change
/// the overlap.
pub proof fn lemma_rebase(u: Seq<Step>, v: Seq<Step>, ta: Seq<Step>, tb: Seq<Step>)
    requires
        spec_overlaps(u + ta, u + tb),
    ensures
        spec_overlaps(v + ta, v + tb),
{
    let (x, y) = (u + ta, u + tb);
    let (p, q) = (v + ta, v + tb);
    assert forall|i: int|
        #![trigger p[i]]
        #![trigger q[i]]
        0 <= i < p.len() && i < q.len() implies spec_step_alias(p[i], q[i]) && spec_step_alias(q[i], p[i]) by {
        if i < v.len() {
            lemma_step_alias_refl(v[i]);
        } else {
            let j = i - v.len() + u.len();
            assert(p[i] == x[j]);
            assert(q[i] == y[j]);
            if spec_may_prefix(x, y) {
                assert(spec_step_alias(x[j], y[j]));
            } else {
                assert(spec_step_alias(y[j], x[j]));
            }
            lemma_step_alias_symmetric(x[j], y[j]);
        }
    }
    if p.len() <= q.len() {
        assert(spec_may_prefix(p, q));
    } else {
        assert(spec_may_prefix(q, p));
    }
}

/// **The overlap rule of the checker on the `istep` places.** If the
/// `istep` places of `a` and `b` overlap and the places have the same root,
/// then `overlaps(a, b)` of `spec/weft.dl` holds (`s_overlaps`, all four
/// rules). Inside one one-place wildcard place the places share `at(W)`.
/// Else the bases decide.
pub proof fn lemma_istep_overlaps(w: WFacts, at: spec_fn(int) -> Seq<Step>, a: int, b: int)
    requires
        s_wf(w),
        is_place(w, a),
        is_place(w, b),
        at_ok(w, at),
        rt(w, a) == rt(w, b),
        spec_overlaps(istep(w, at, a), istep(w, at, b)),
    ensures
        s_overlaps(w, a, b),
{
    lemma_overlaps(w, a, b);
    lemma_same_one(w, a, b);
    if s_same_one(w, a, b) {
        let x = s_one(w, a)->0 as int;
        lemma_one_facts(w, a);
        lemma_one_facts(w, b);
        let (ta, tb) = (tail_below(w, x, a), tail_below(w, x, b));
        lemma_rebase(at(x), st(w, x), ta, tb);
        assert(st(w, x) + ta =~= st(w, a)) by {
            assert forall|i: int| 0 <= i < st(w, x).len() implies #[trigger] st(w, x)[i] == st(w, a)[i] by {
                assert(st(w, x)[i] == st(w, a).subrange(0, st(w, x).len() as int)[i]);
            }
        }
        assert(st(w, x) + tb =~= st(w, b)) by {
            assert forall|i: int| 0 <= i < st(w, x).len() implies #[trigger] st(w, x)[i] == st(w, b)[i] by {
                assert(st(w, x)[i] == st(w, b).subrange(0, st(w, x).len() as int)[i]);
            }
        }
        lemma_ovl0(w, a, b);
    } else {
        let (ba, bb) = (s_base(w, a), s_base(w, b));
        lemma_istep_base(w, at, a);
        lemma_istep_base(w, at, b);
        let (ia, ib) = (istep(w, at, a), istep(w, at, b));
        lemma_ovl_prefixes(ia, ib, st(w, ba).len() as int, st(w, bb).len() as int);
        assert(ia.subrange(0, st(w, ba).len() as int) == st(w, ba));
        assert(ib.subrange(0, st(w, bb).len() as int) == st(w, bb));
        lemma_ovl0(w, ba, bb);
    }
}

/// **Overlap soundness of the checker (`thm_w0301_overlaps_sound`).** For
/// all split points and all places `at` of the one-place wildcard places
/// inside their bases: if the footprints of two places of the facts have a
/// common location, then `overlaps(a, b)` of `spec/weft.dl` holds. Thus
/// `W0301::overlaps`, which `Ctx::overlaps` calls, is never false for two
/// places whose footprints meet.
pub proof fn thm_w0301_overlaps_sound(
    w: WFacts,
    at: spec_fn(int) -> Seq<Step>,
    cut: spec_fn(u32) -> nat,
    a: int,
    b: int,
    r: Local,
    c: Seq<(PStep, nat)>,
)
    requires
        s_wf(w),
        is_place(w, a),
        is_place(w, b),
        at_ok(w, at),
        wfoot(w, at, cut, a, r, c),
        wfoot(w, at, cut, b, r, c),
    ensures
        s_overlaps(w, a, b),
{
    thm_overlaps_sound(cut, rt(w, a) as nat, istep(w, at, a), rt(w, b) as nat, istep(w, at, b), r, c);
    lemma_istep_overlaps(w, at, a, b);
}

/// The footprint of a place of the facts is inside the footprint of its
/// outermost wildcard base. For a place with no wildcard place on its path,
/// the two are the same.
pub proof fn lemma_wfoot_in_base(
    w: WFacts,
    at: spec_fn(int) -> Seq<Step>,
    cut: spec_fn(u32) -> nat,
    p: int,
    r: Local,
    c: Seq<(PStep, nat)>,
)
    requires
        s_wf(w),
        is_place(w, p),
        at_ok(w, at),
        wfoot(w, at, cut, p, r, c),
    ensures
        foot(cut, rt(w, s_base(w, p)) as nat, st(w, s_base(w, p)), r, c),
{
    lemma_istep_base(w, at, p);
    lemma_prefix_within(istep(w, at, p), st(w, s_base(w, p)));
    thm_within_footprint(cut, rt(w, p) as nat, istep(w, at, p), st(w, s_base(w, p)), r, c);
}

/// Vacuity guard: the base itself is a place `at(W)` for each one-place
/// wildcard place, so `at_ok` can hold for all facts.
pub proof fn lemma_at_ok_base(w: WFacts)
    ensures
        at_ok(w, |x: int| st(w, s_base(w, x))),
{
    let at = |x: int| st(w, s_base(w, x));
    assert forall|x: int| is_place(w, x) && #[trigger] s_one(w, x) == Some(x as usize) implies st(
        w,
        s_base(w, x),
    ).is_prefix_of(at(x)) by {
        assert(st(w, s_base(w, x)) =~= at(x).subrange(0, st(w, s_base(w, x)).len() as int));
    }
}

/// A place with no wildcard place on its path has the footprint of its own
/// steps (`wfoot` is `foot`).
pub proof fn lemma_wfoot_plain(w: WFacts, at: spec_fn(int) -> Seq<Step>, p: int)
    requires
        s_wf(w),
        is_place(w, p),
        s_outer(w, p) is None,
    ensures
        istep(w, at, p) == st(w, p),
{
    if s_one(w, p) is Some {
        lemma_one_in(w, p);
    }
}

/// The overlap test of the checker: `Ctx::overlaps` in
/// `crates/weft-check/src/rules.rs` calls `W0301::overlaps`. If the
/// footprints of the two places have a common location, for some split
/// points and some places of the one-place wildcard places, the result is
/// true. The proof uses only the postcondition of `W0301::overlaps`.
pub fn w0301_overlaps_in_model(x: &W0301, a: usize, b: usize) -> (res: bool)
    requires
        x.inv(),
        a < x.facts.places@.len(),
        b < x.facts.places@.len(),
    ensures
        res == s_overlaps(x.facts, a as int, b as int),
        forall|at: spec_fn(int) -> Seq<Step>, cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            at_ok(x.facts, at) && #[trigger] wfoot(x.facts, at, cut, a as int, r, c) && #[trigger] wfoot(
                x.facts,
                at,
                cut,
                b as int,
                r,
                c,
            ) ==> res,
{
    let res = x.overlaps(a, b);
    proof {
        assert forall|at: spec_fn(int) -> Seq<Step>, cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            at_ok(x.facts, at) && #[trigger] wfoot(x.facts, at, cut, a as int, r, c) && #[trigger] wfoot(
                x.facts,
                at,
                cut,
                b as int,
                r,
                c,
            ) implies res by {
            thm_w0301_overlaps_sound(x.facts, at, cut, a as int, b as int, r, c);
        }
    }
    res
}

// ---------------------------------------------------------------------------
// W0405: the hypothesis `ov_sound` of the task link
// ---------------------------------------------------------------------------

/// The model group `pl(p)` of each place `p` of the facts is inside the
/// `istep` place of `p` (its weft steps extend `istep`), and places with
/// one group root have one root.
pub open spec fn groups_ok(w: WFacts, at: spec_fn(int) -> Seq<Step>, pl: spec_fn(usize) -> Group) -> bool {
    &&& forall|p: usize|
        is_place(w, p as int) ==> istep(w, at, p as int).is_prefix_of(gsteps(#[trigger] pl(p).path))
    &&& forall|a: usize, b: usize|
        is_place(w, a as int) && is_place(w, b as int) && #[trigger] pl(a).root == #[trigger] pl(b).root ==> rt(
            w,
            a as int,
        ) == rt(w, b as int)
}

/// The overlap function `ov` of the checker covers `W0301::overlaps`: it is
/// true on each pair of places with `s_overlaps`. A place out of the facts
/// is not a place of the checker; `ov` is true on it.
pub open spec fn ov_covers(w: WFacts, ov: spec_fn(usize, usize) -> bool) -> bool {
    forall|a: usize, b: usize|
        (!is_place(w, a as int) || !is_place(w, b as int) || s_overlaps(w, a as int, b as int)) ==> #[trigger] ov(
            a,
            b,
        )
}

/// **The hypothesis `ov_sound` of `tasks_link.rs` for the overlap of the
/// checker.** If the overlap function covers `W0301::overlaps` and the model
/// groups are inside the places (`groups_ok`), then `ov_sound` holds, with
/// the wildcard rules of `Ctx::overlaps`.
pub proof fn lemma_w0301_ov_sound(
    w: WFacts,
    at: spec_fn(int) -> Seq<Step>,
    ov: spec_fn(usize, usize) -> bool,
    pl: spec_fn(usize) -> Group,
)
    requires
        s_wf(w),
        at_ok(w, at),
        groups_ok(w, at, pl),
        ov_covers(w, ov),
    ensures
        ov_sound(ov, pl),
{
    assert forall|a: usize, b: usize| #[trigger] overlap(pl(a), pl(b)) implies ov(a, b) by {
        if is_place(w, a as int) && is_place(w, b as int) {
            lemma_overlap_gsteps(pl(a), pl(b));
            let (ga, gb) = (gsteps(pl(a).path), gsteps(pl(b).path));
            let (ia, ib) = (istep(w, at, a as int), istep(w, at, b as int));
            assert(ia.is_prefix_of(ga));
            assert(ib.is_prefix_of(gb));
            lemma_ovl_prefixes(ga, gb, ia.len() as int, ib.len() as int);
            assert(ga.subrange(0, ia.len() as int) == ia);
            assert(gb.subrange(0, ib.len() as int) == ib);
            lemma_istep_overlaps(w, at, a as int, b as int);
        }
    }
}

/// The W0405 analysis of the checker for one task (`w0405_check`), with
/// places of the facts and an overlap function that covers
/// `W0301::overlaps` (the closure of `rules.rs::tasks` calls `Ctx::overlaps`,
/// which calls it). If the result has no conflict, the model rule `w0405`
/// holds on the least fixpoint of `active`. `ov_sound` is not a hypothesis.
#[allow(clippy::too_many_arguments)]
pub fn w0405_check_w0301<C: Copy, F: Fn(usize, usize) -> bool, K: Fn(usize) -> bool>(
    succ: &[Vec<usize>],
    gen: &[bool],
    kill: &[bool],
    reads: &[Vec<usize>],
    muts: &[Vec<usize>],
    lends: &[Vec<usize>],
    frees: &[Vec<(usize, C)>],
    tw: &[usize],
    tr: &[usize],
    ov: &F,
    kept: &K,
    Ghost(w): Ghost<WFacts>,
    Ghost(at): Ghost<spec_fn(int) -> Seq<Step>>,
    Ghost(cp): Ghost<Cfg>,
    Ghost(annp): Ghost<Seq<SState>>,
    Ghost(cc): Ghost<Cfg>,
    Ghost(annc): Ghost<Seq<SState>>,
    Ghost(pl): Ghost<spec_fn(usize) -> Group>,
) -> (out: Vec<Option<TaskHit<usize, C>>>)
    requires
        s_wf(w),
        at_ok(w, at),
        groups_ok(w, at, pl),
        ov_covers(w, spec_rel(*ov)),
        cfg_wf(cp),
        spec_view(succ) == cfg_succ(cp),
        gen@.len() == cp.len(),
        kill@.len() == cp.len(),
        lends@.len() == cp.len(),
        frees@.len() == cp.len(),
        spec_det(*ov),
        spec_det1(*kept),
        tfacts_ok(cp, annp, cc, annc, views(reads), views(muts), tw@, tr@, pl),
    ensures
        out.len() == cp.len(),
        (forall|i: int| 0 <= i < out.len() ==> #[trigger] out[i] is None) ==> act_closed(
            cp,
            gen@,
            kill@,
            act_lfp(cp, gen@, kill@),
        ) && w0405(cp, annp, act_lfp(cp, gen@, kill@), cc, annc),
{
    proof {
        lemma_w0301_ov_sound(w, at, spec_rel(*ov), pl);
    }
    w0405_check(succ, gen, kill, reads, muts, lends, frees, tw, tr, ov, kept, Ghost(cp), Ghost(annp), Ghost(cc), Ghost(annc), Ghost(pl))
}

/// **No UB and no data race from W0405 with the overlap of the checker.**
/// `thm_w0405_no_race` with `ov_sound` discharged: the overlap function
/// covers `W0301::overlaps` and the model groups are inside the places.
pub proof fn thm_w0405_no_race_w0301<C>(
    w: WFacts,
    at: spec_fn(int) -> Seq<Step>,
    cp: Cfg,
    ssp: SState,
    annp: Seq<SState>,
    sp: Seq<bool>,
    jn: Seq<bool>,
    cc: Cfg,
    annc: Seq<SState>,
    ov: spec_fn(usize, usize) -> bool,
    kept: spec_fn(usize) -> bool,
    reads: Seq<Seq<usize>>,
    muts: Seq<Seq<usize>>,
    lends: Seq<Seq<usize>>,
    frees: Seq<Seq<(usize, C)>>,
    tw: Seq<usize>,
    tr: Seq<usize>,
    pl: spec_fn(usize) -> Group,
    sched: Seq<nat>,
    trace: Seq<TState>,
)
    requires
        s_wf(w),
        at_ok(w, at),
        groups_ok(w, at, pl),
        ov_covers(w, ov),
        cfg_wf(cp),
        sp.len() == cp.len(),
        jn.len() == cp.len(),
        tfacts_ok(cp, annp, cc, annc, reads, muts, tw, tr, pl),
        no_conflict(cp, sp, jn, ov, kept, reads, muts, lends, frees, tw, tr),
        inv(tview(trace[0], 0), ssp),
        cfg_check(cp, ssp, annp),
        cfg_check(cc, annc[0], annc),
        spawn_start(cp, annp, sp, annc),
        spawn_kill(cp, annp, sp, wr(cc, annc)),
        cfg_no_frees(cc),
        pno_frees(cp, sp, act_lfp(cp, sp, jn)),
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
    lemma_w0301_ov_sound(w, at, ov, pl);
    thm_w0405_no_race(cp, ssp, annp, sp, jn, cc, annc, ov, kept, reads, muts, lends, frees, tw, tr, pl, sched, trace);
}

// ---------------------------------------------------------------------------
// Examples
// ---------------------------------------------------------------------------

/// A stable field step.
pub open spec fn fx(id: u32) -> Step {
    Step { kind: StepKind::Field { id }, unstable: false }
}

/// An unstable split side.
pub open spec fn sx(split: u32, hi: bool) -> Step {
    Step { kind: StepKind::Seg { split, hi }, unstable: true }
}

/// An unstable elements step.
pub open spec fn ex() -> Step {
    Step { kind: StepKind::Elem, unstable: true }
}

/// Vacuity guard: with the split point 2, kid 1 of `v.f[..k]` is in the
/// footprint of `v.f[..k]` and of `v.f[]`. Kid 2 is not in the footprint of
/// `v.f[..k]`, but it is in the footprint of `v.f[k..]`.
pub proof fn ex_footprint_not_vacuous() {
    let cut = |k: u32| 2nat;
    let lo = seq![fx(0), sx(7, false)];
    let hi = seq![fx(0), sx(7, true)];
    let all = seq![fx(0), ex()];
    let c1 = seq![(emb_step(fx(0)), 0nat), (emb_step(ex()), 1nat)];
    let c2 = seq![(emb_step(fx(0)), 0nat), (emb_step(ex()), 2nat)];
    lemma_coarse(lo);
    lemma_coarse(hi);
    lemma_coarse(all);
    assert(coarse(lo) =~= all);
    assert(coarse(hi) =~= all);
    assert(coarse(all) =~= all);
    lemma_flat_lplace(0, all);
    assert(emb_path(all) =~= erase(c1));
    assert(emb_path(all) =~= erase(c2));
    assert(emb_path(all) =~= erase(c1).subrange(0, 2));
    assert(emb_path(all) =~= erase(c2).subrange(0, 2));
    assert(side_ok(cut, lo[1], c1[1].1));
    assert(side_ok(cut, lo[0], c1[0].1));
    assert(foot(cut, 0, lo, 0, c1));
    assert(foot(cut, 0, all, 0, c1));
    assert(!side_ok(cut, lo[1], c2[1].1));
    assert(!foot(cut, 0, lo, 0, c2));
    assert(side_ok(cut, hi[1], c2[1].1));
    assert(side_ok(cut, hi[0], c2[0].1));
    assert(foot(cut, 0, hi, 0, c2));
}

/// Gap witness for `same_stab`: `spec_within` does not compare the
/// stability. A stable field 0 is within an unstable field 0, but their
/// footprints are disjoint: the embedding makes one a `Field` step and the
/// other a `Kid` step. Typed places do not have this shape.
pub proof fn ex_within_needs_same_stab() {
    let cut = |k: u32| 0nat;
    let u = Step { kind: StepKind::Field { id: 0 }, unstable: true };
    let m = seq![fx(0)];
    let d = seq![u];
    let c = seq![(emb_step(fx(0)), 0nat)];
    assert(spec_step_within(m[0], d[0]));
    assert(spec_within(m, d));
    assert(!same_stab(m, d)) by {
        assert(m[0].unstable != d[0].unstable);
    }
    lemma_coarse(m);
    lemma_coarse(d);
    assert(coarse(m) =~= m);
    assert(coarse(d) =~= d);
    lemma_flat_lplace(0, m);
    lemma_flat_lplace(0, d);
    assert(emb_path(m) =~= erase(c));
    assert(emb_path(m) =~= erase(c).subrange(0, 1));
    assert(foot(cut, 0, m, 0, c));
    assert(emb_path(d)[0] != erase(c)[0]);
    assert(!foot(cut, 0, d, 0, c));
}

} // verus!
