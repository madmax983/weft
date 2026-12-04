//! # L1b. Footprints: a model meaning for `within` and `overlaps`
//!
//! The exec core (`crates/weft-verified/src/places.rs`) has `within`,
//! `overlaps`, `overlaps_wild` and `inside_stated`. The checker uses them for
//! the signature cover (W0703, W0312), the overlap of arguments (W0405), the
//! stated places of a result (W0203, W0204) and the task rules (W0605). This
//! file gives them a meaning in the B3 layout model
//! (`proofs/borrowing/src/layout.rs`).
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
//! The theorems:
//!
//! * `thm_overlaps_sound`: if two footprints have a common location, then the
//!   roots are equal and `spec_overlaps` holds.
//! * `thm_within_footprint`: if `spec_within(m, d)` and the steps of `m` and
//!   `d` have the same stability (`same_stab`), then the footprint of `m` is
//!   inside the footprint of `d`. Typed places have the same stability
//!   (`lemma_typed_same_stab`).
//! * `thm_overlaps_wild_sound` and `thm_inside_stated_sound`: the same for
//!   the wildcard rule of the checker.
//! * `within_in_model`, `overlaps_in_model`, `overlaps_wild_in_model` and
//!   `inside_stated_in_model`: the exec functions that the checker calls,
//!   through their postconditions only.

use vstd::prelude::*;
use crate::places::{
    Step, StepKind, spec_within, spec_overlaps, spec_may_prefix, spec_step_alias, spec_step_within,
    spec_invalidates, spec_crosses_unstable, spec_overlaps_wild, spec_inside_stated, opt_steps, within,
    overlaps, overlaps_wild, inside_stated,
};
use crate::places_link::{
    emb_step, emb_path, to_lplace, lplace, coarse, coarse_step, opposite_sides, typed_by, lemma_flat_lplace,
    lemma_flat_to_lplace, lemma_coarse, lemma_coarse_step_alias, lemma_emb_step_injective,
    thm_lkills_implies_invalidates,
};
use crate::layout::{PStep, LPlace, flat, flat_hops, lkills};
use crate::model::{Label, Local};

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
// The wildcard rule of the checker
// ---------------------------------------------------------------------------

/// **Overlap soundness with the wildcard rule.** Let `oa` and `ob` be the
/// outermost wildcard bases of `a` and `b`. A wildcard place can be anywhere
/// in its base, so its footprint is the footprint of the base.
///
/// * Inside one one-place wildcard place (`one`): a common location of the
///   footprints of `a` and `b` gives `spec_overlaps_wild`.
/// * Else: a common location of the footprints of `oa` and `ob` gives it. If
///   the bases are prefixes of the places, a common location of the
///   footprints of `a` and `b` also gives it.
pub proof fn thm_overlaps_wild_sound(
    cut: spec_fn(u32) -> nat,
    one: bool,
    ra: Local,
    a: Seq<Step>,
    oa: Seq<Step>,
    rb: Local,
    b: Seq<Step>,
    ob: Seq<Step>,
    r: Local,
    c: Seq<(PStep, nat)>,
)
    ensures
        one && foot(cut, ra, a, r, c) && foot(cut, rb, b, r, c) ==> ra == rb && spec_overlaps_wild(
            one,
            a,
            oa,
            b,
            ob,
        ),
        !one && foot(cut, ra, oa, r, c) && foot(cut, rb, ob, r, c) ==> ra == rb && spec_overlaps_wild(
            one,
            a,
            oa,
            b,
            ob,
        ),
        oa.is_prefix_of(a) && ob.is_prefix_of(b) && foot(cut, ra, a, r, c) && foot(cut, rb, b, r, c) ==> ra
            == rb && spec_overlaps_wild(one, a, oa, b, ob),
{
    thm_overlaps_sound(cut, ra, a, rb, b, r, c);
    thm_overlaps_sound(cut, ra, oa, rb, ob, r, c);
    if oa.is_prefix_of(a) && ob.is_prefix_of(b) {
        lemma_prefix_within(a, oa);
        lemma_prefix_within(b, ob);
        thm_within_footprint(cut, ra, a, oa, r, c);
        thm_within_footprint(cut, rb, b, ob, r, c);
    }
}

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

/// The overlap test of the checker (`Ctx::overlaps`): the roots of the
/// compared pair (`ra`, `rb`: the places inside one one-place wildcard
/// place, else the outermost bases, which have the roots of the places),
/// then the verified `overlaps_wild`. The proof uses only the postcondition
/// of `overlaps_wild`.
pub fn overlaps_wild_in_model(
    one: bool,
    ra: u32,
    a: &[Step],
    oa: &[Step],
    rb: u32,
    b: &[Step],
    ob: &[Step],
) -> (res: bool)
    ensures
        res == (ra == rb && spec_overlaps_wild(one, a@, oa@, b@, ob@)),
        forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            one && #[trigger] foot(cut, ra as nat, a@, r, c) && foot(cut, rb as nat, b@, r, c) ==> res,
        forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            !one && #[trigger] foot(cut, ra as nat, oa@, r, c) && foot(cut, rb as nat, ob@, r, c) ==> res,
        oa@.is_prefix_of(a@) && ob@.is_prefix_of(b@) ==> forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            #[trigger] foot(cut, ra as nat, a@, r, c) && foot(cut, rb as nat, b@, r, c) ==> res,
{
    let res = ra == rb && overlaps_wild(one, a, oa, b, ob);
    proof {
        assert forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            one && #[trigger] foot(cut, ra as nat, a@, r, c) && foot(cut, rb as nat, b@, r, c) implies res by {
            thm_overlaps_wild_sound(cut, one, ra as nat, a@, oa@, rb as nat, b@, ob@, r, c);
        }
        assert forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
            !one && #[trigger] foot(cut, ra as nat, oa@, r, c) && foot(cut, rb as nat, ob@, r, c) implies res by {
            thm_overlaps_wild_sound(cut, one, ra as nat, a@, oa@, rb as nat, b@, ob@, r, c);
        }
        if oa@.is_prefix_of(a@) && ob@.is_prefix_of(b@) {
            assert forall|cut: spec_fn(u32) -> nat, r: Local, c: Seq<(PStep, nat)>|
                #[trigger] foot(cut, ra as nat, a@, r, c) && foot(cut, rb as nat, b@, r, c) implies res by {
                thm_overlaps_wild_sound(cut, one, ra as nat, a@, oa@, rb as nat, b@, ob@, r, c);
            }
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
