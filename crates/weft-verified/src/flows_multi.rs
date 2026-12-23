//! W0503: the values that are live across a `multi` operation, as verified
//! code.
//!
//! The spec rules:
//!
//! ```text
//! live_in(V, P)        :- uses(V, P).
//! live_in(V, P)        :- live_out(V, P), !rebound_at(V, P).
//! live_out(V, P)       :- cfg_edge(P, Q), live_in(V, Q).
//! multi_at(P)          :- performs_at(P, Cap), clause_multi(Cap), !performs_once_at(P, Cap).
//! multi_at(P)          :- resumes_at(P, Cap), body_multi(Cap).
//! multi_at(P)          :- resumes_at(P, Cap), clause_multi(Cap).
//! once_var(V)          :- immovable(V).
//! live_across_multi(V, P) :- multi_at(P), live_out(V, P), once_var(V), !spared_at(V, P).
//! live_across_multi(V, P) :- multi_at(P), live_out(R, P), points_into(R, Path), owner(Rt, V),
//!                            prefix(Rt, Path), immovable(V), !spared_at(V, P).
//! live_across_multi(V, P) :- multi_at(P), call_arg(P, Path, I), owner(Rt, V), prefix(Rt, Path),
//!                            immovable(V), !spared_at(V, P).
//! ```
//!
//! `spec_live_in` and `spec_live_out` are the least pair of sets that is
//! closed under the three rules of `live_in` and `live_out` for one
//! variable. [`multi_violations`] gives exactly the pairs of
//! `spec_live_across_multi`. It runs one verified backward propagation
//! (`propagate` on the reverse graph) for each variable that can make a
//! pair, and nothing if no node is a `multi` node.
//!
//! `proofs/link` includes this file. `cargo xtask verify` verifies it.

use crate::dataflow::propagate;
use crate::flows::{adjacency, falses, group, mark, mask_of, push_hits, FlowFacts};
use crate::flows_linear::rows_of;
use crate::places::may_prefix;
use vstd::prelude::*;

verus! {

/// A perform at node `p` through capability `c` can resume more than once:
/// `clause_multi(c)` and not `performs_once_at(p, c)`.
pub open spec fn spec_multi_perform(f: &FlowFacts, p: int, c: int) -> bool {
    crate::flows::spec_flag(f.clause_multi@, c) && !crate::flows::spec_has(f.performs_once_at@, p, c)
}

/// `multi_at(P)`: the input facts and the three rules.
pub open spec fn spec_multi_at(f: &FlowFacts, p: int) -> bool {
    ||| crate::flows::spec_flag(f.multi_at@, p)
    ||| exists|c: int| #[trigger]
        crate::flows::spec_has(f.performs_at@, p, c) && spec_multi_perform(f, p, c)
    ||| exists|c: int| #[trigger] crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.body_multi@, c)
    ||| exists|c: int| #[trigger] crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c)
}

/// The sets `si` and `so` are closed under the rules of `live_in(V, _)` and
/// `live_out(V, _)`.
pub open spec fn spec_live_closed(f: &FlowFacts, v: int, si: Set<int>, so: Set<int>) -> bool {
    &&& forall|p: int| #[trigger] crate::flows::spec_uses(f, v, p) ==> si.contains(p)
    &&& forall|p: int| #[trigger] so.contains(p) && !crate::flows::spec_rebound_at(f, v, p) ==> si.contains(p)
    &&& forall|p: int, q: int| #[trigger] crate::flows::spec_cfg_edge(f, p, q) && si.contains(q) ==> so.contains(p)
}

/// `live_in(V, P)`.
pub open spec fn spec_live_in(f: &FlowFacts, v: int, p: int) -> bool {
    forall|si: Set<int>, so: Set<int>| #[trigger] spec_live_closed(f, v, si, so) ==> si.contains(p)
}

/// `live_out(V, P)`.
pub open spec fn spec_live_out(f: &FlowFacts, v: int, p: int) -> bool {
    forall|si: Set<int>, so: Set<int>| #[trigger] spec_live_closed(f, v, si, so) ==> so.contains(p)
}

/// `once_var(V)`: the input facts and `once_var(V) :- immovable(V)`.
pub open spec fn spec_once_var(f: &FlowFacts, v: int) -> bool {
    crate::flows::spec_flag(f.once@, v) || crate::flows::spec_immovable(f, v)
}

/// The place `a` is inside the `!Move` variable `w`: `owner(Rt, W)`,
/// `prefix(Rt, A)` and `immovable(W)`, for some `Rt`.
pub open spec fn spec_inside(f: &FlowFacts, a: int, w: int) -> bool {
    exists|rt: int|
        #[trigger] crate::flows::spec_has(f.owner@, rt, w) && crate::flows::spec_prefix(f, rt, a) && crate::flows::spec_immovable(f, w)
}

/// The first rule of `live_across_multi(V, P)`.
pub open spec fn spec_lam_once(f: &FlowFacts, v: int, p: int) -> bool {
    spec_multi_at(f, p) && spec_live_out(f, v, p) && spec_once_var(f, v) && !crate::flows::spec_spared_at(
        f,
        v,
        p,
    )
}

/// The second rule of `live_across_multi(V, P)`: a live reference `R` into
/// `V`.
pub open spec fn spec_lam_ref(f: &FlowFacts, v: int, p: int) -> bool {
    exists|r: int, a: int|
        #[trigger] crate::flows::spec_has(f.points_into@, r, a) && spec_multi_at(f, p) && spec_live_out(f, r, p)
            && spec_inside(f, a, v) && !crate::flows::spec_spared_at(f, v, p)
}

/// The third rule of `live_across_multi(V, P)`: a reference argument into
/// `V`.
pub open spec fn spec_lam_arg(f: &FlowFacts, v: int, p: int) -> bool {
    exists|a: int|
        #[trigger] crate::flows::spec_has(f.call_arg@, p, a) && spec_multi_at(f, p) && spec_inside(f, a, v)
            && !crate::flows::spec_spared_at(f, v, p)
}

/// `live_across_multi(V, P)` (W0503).
pub open spec fn spec_live_across_multi(f: &FlowFacts, v: int, p: int) -> bool {
    spec_lam_once(f, v, p) || spec_lam_ref(f, v, p) || spec_lam_arg(f, v, p)
}

/// With no use, `live_out(V, _)` is empty: the empty sets are closed.
pub proof fn lemma_no_live_out(f: &FlowFacts, v: int)
    requires
        forall|p: int| !crate::flows::spec_uses(f, v, p),
    ensures
        forall|p: int| !spec_live_out(f, v, p),
{
    let e = Set::<int>::empty();
    assert(spec_live_closed(f, v, e, e));
}

/// The backward propagation from the uses, stopped at the rebinding nodes,
/// gives `live_out(V, _)`.
pub proof fn lemma_live_out(f: &FlowFacts, pv: Seq<Seq<usize>>, gen: Seq<bool>, kill: Seq<bool>, v: int)
    requires
        crate::flows::spec_flow_wf(f),
        pv.len() == f.nodes,
        gen.len() == f.nodes,
        kill.len() == f.nodes,
        forall|q: int, p: int| #[trigger]
            crate::dataflow::spec_edge(pv, q, p) == (0 <= q < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
        forall|p: int| 0 <= p < f.nodes ==> #[trigger] gen[p] == crate::flows::spec_uses(f, v, p),
        forall|p: int| 0 <= p < f.nodes ==> #[trigger] kill[p] == crate::flows::spec_rebound_at(f, v, p),
    ensures
        forall|p: int| #[trigger] crate::dataflow::spec_in_lfp(pv, gen, kill, p) == spec_live_out(f, v, p),
{
    let n = f.nodes as int;
    // Each closed pair gives a closed set of the propagation.
    assert forall|si: Set<int>, so: Set<int>| #[trigger]
        spec_live_closed(f, v, si, so) implies crate::dataflow::spec_closed(pv, gen, kill, so) by {
        assert forall|q: int, p: int|
            0 <= q < gen.len() && gen[q] && #[trigger] crate::dataflow::spec_edge(pv, q, p) implies so.contains(p) by {
            assert(crate::flows::spec_uses(f, v, q));
            assert(crate::flows::spec_cfg_edge(f, p, q));
        }
        assert forall|q: int, p: int|
            0 <= q < kill.len() && so.contains(q) && !kill[q] && #[trigger] crate::dataflow::spec_edge(pv, q, p)
                implies so.contains(p) by {
            assert(!crate::flows::spec_rebound_at(f, v, q));
            assert(crate::flows::spec_cfg_edge(f, p, q));
        }
    }
    // Each closed set of the propagation gives a closed pair.
    assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(pv, gen, kill, s) implies spec_live_closed(
        f,
        v,
        s.filter(|q: int| !crate::flows::spec_rebound_at(f, v, q)).union(
            vstd::set_lib::set_int_range(0, n).filter(|q: int| crate::flows::spec_uses(f, v, q)),
        ),
        s,
    ) by {
        let u = vstd::set_lib::set_int_range(0, n).filter(|q: int| crate::flows::spec_uses(f, v, q));
        let si = s.filter(|q: int| !crate::flows::spec_rebound_at(f, v, q)).union(u);
        vstd::set_lib::lemma_int_range(0, n);
        assert forall|p: int| #[trigger] crate::flows::spec_uses(f, v, p) implies si.contains(p) by {
            let i = choose|i: int|
                0 <= i < f.uses@.len() && (#[trigger] f.uses@[i]).0 as int == v && f.uses@[i].1
                    as int == p;
            assert(u.contains(p));
        }
        assert forall|p: int| #[trigger] s.contains(p) && !crate::flows::spec_rebound_at(f, v, p) implies si.contains(
            p,
        ) by {}
        assert forall|p: int, q: int| #[trigger]
            crate::flows::spec_cfg_edge(f, p, q) && si.contains(q) implies s.contains(p) by {
            let i = choose|i: int|
                0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                    && f.cfg_edge@[i].1 as int == q;
            assert(crate::dataflow::spec_edge(pv, q, p));
            if u.contains(q) {
                assert(gen[q]);
            } else {
                assert(!kill[q]);
            }
        }
    }
    assert forall|p: int| #[trigger] crate::dataflow::spec_in_lfp(pv, gen, kill, p) == spec_live_out(f, v, p) by {
        if crate::dataflow::spec_in_lfp(pv, gen, kill, p) {
            assert forall|si: Set<int>, so: Set<int>| #[trigger]
                spec_live_closed(f, v, si, so) implies so.contains(p) by {
                assert(crate::dataflow::spec_closed(pv, gen, kill, so));
            }
        }
        if spec_live_out(f, v, p) {
            assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(pv, gen, kill, s) implies s.contains(
                p,
            ) by {
                let u = vstd::set_lib::set_int_range(0, n).filter(|q: int| crate::flows::spec_uses(f, v, q));
                let si = s.filter(|q: int| !crate::flows::spec_rebound_at(f, v, q)).union(u);
                assert(spec_live_closed(f, v, si, s));
            }
        }
    }
}

/// The flags of the `multi` nodes: `spec_multi_at`.
pub fn multi_nodes(f: &FlowFacts) -> (mm: Vec<bool>)
    requires
        crate::flows::spec_flow_wf(f),
    ensures
        mm@.len() == f.nodes,
        forall|p: int| 0 <= p < f.nodes ==> #[trigger] mm@[p] == spec_multi_at(f, p),
{
    let n = f.nodes;
    let mut mm = falses(n);
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == f.nodes,
            mm@.len() == n,
            crate::flows::spec_flow_wf(f),
            forall|p: int| 0 <= p < i ==> #[trigger] mm@[p] == f.multi_at@[p],
            forall|p: int| i <= p < n ==> !(#[trigger] mm@[p]),
        decreases n - i,
    {
        mm.set(i, f.multi_at[i]);
        i += 1;
    }
    let mut i: usize = 0;
    while i < f.performs_at.len()
        invariant
            i <= f.performs_at.len(),
            n == f.nodes,
            mm@.len() == n,
            crate::flows::spec_flow_wf(f),
            forall|p: int|
                0 <= p < n ==> #[trigger] mm@[p] == (f.multi_at@[p] || exists|i2: int|
                    0 <= i2 < i && (#[trigger] f.performs_at@[i2]).0 as int == p && spec_multi_perform(
                        f,
                        p,
                        f.performs_at@[i2].1 as int,
                    )),
        decreases f.performs_at.len() - i,
    {
        let (p, c) = f.performs_at[i];
        if f.clause_multi[c] && !crate::eff_refine::has_pair(&f.performs_once_at, p, c) {
            mm.set(p, true);
        }
        proof {
            assert forall|p2: int| 0 <= p2 < n implies #[trigger] mm@[p2] == (f.multi_at@[p2]
                || exists|i2: int|
                0 <= i2 < i + 1 && (#[trigger] f.performs_at@[i2]).0 as int == p2 && spec_multi_perform(
                    f,
                    p2,
                    f.performs_at@[i2].1 as int,
                )) by {
                if exists|i2: int|
                    0 <= i2 < i + 1 && (#[trigger] f.performs_at@[i2]).0 as int == p2 && spec_multi_perform(
                        f,
                        p2,
                        f.performs_at@[i2].1 as int,
                    ) {
                    let i2 = choose|i2: int|
                        0 <= i2 < i + 1 && (#[trigger] f.performs_at@[i2]).0 as int == p2
                            && spec_multi_perform(f, p2, f.performs_at@[i2].1 as int);
                    if i2 == i {
                        assert(p2 == p as int);
                    }
                }
                if p2 == p as int && spec_multi_perform(f, p2, c as int) {
                    assert(f.performs_at@[i as int].0 as int == p2);
                }
            }
        }
        i += 1;
    }
    let ghost mm1 = mm@;
    let mut i: usize = 0;
    while i < f.resumes_at.len()
        invariant
            i <= f.resumes_at.len(),
            n == f.nodes,
            mm@.len() == n,
            mm1.len() == n,
            crate::flows::spec_flow_wf(f),
            forall|p: int|
                0 <= p < n ==> #[trigger] mm@[p] == (mm1[p] || exists|i2: int|
                    0 <= i2 < i && (#[trigger] f.resumes_at@[i2]).0 as int == p && (crate::flows::spec_flag(
                        f.clause_multi@,
                        f.resumes_at@[i2].1 as int,
                    ) || crate::flows::spec_flag(f.body_multi@, f.resumes_at@[i2].1 as int))),
        decreases f.resumes_at.len() - i,
    {
        let (p, c) = f.resumes_at[i];
        if f.clause_multi[c] || f.body_multi[c] {
            mm.set(p, true);
        }
        proof {
            assert forall|p2: int| 0 <= p2 < n implies #[trigger] mm@[p2] == (mm1[p2] || exists|
                i2: int,
            |
                0 <= i2 < i + 1 && (#[trigger] f.resumes_at@[i2]).0 as int == p2 && (crate::flows::spec_flag(
                    f.clause_multi@,
                    f.resumes_at@[i2].1 as int,
                ) || crate::flows::spec_flag(f.body_multi@, f.resumes_at@[i2].1 as int))) by {
                if exists|i2: int|
                    0 <= i2 < i + 1 && (#[trigger] f.resumes_at@[i2]).0 as int == p2 && (crate::flows::spec_flag(
                        f.clause_multi@,
                        f.resumes_at@[i2].1 as int,
                    ) || crate::flows::spec_flag(f.body_multi@, f.resumes_at@[i2].1 as int)) {
                    let i2 = choose|i2: int|
                        0 <= i2 < i + 1 && (#[trigger] f.resumes_at@[i2]).0 as int == p2 && (
                        crate::flows::spec_flag(f.clause_multi@, f.resumes_at@[i2].1 as int) || crate::flows::spec_flag(
                            f.body_multi@,
                            f.resumes_at@[i2].1 as int,
                        ));
                    if i2 == i {
                        assert(p2 == p as int);
                    }
                }
                if p2 == p as int && (f.clause_multi@[c as int] || f.body_multi@[c as int]) {
                    assert(f.resumes_at@[i as int].0 as int == p2);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|p: int| 0 <= p < f.nodes implies #[trigger] mm@[p] == spec_multi_at(f, p) by {
            if exists|i2: int|
                0 <= i2 < f.performs_at@.len() && (#[trigger] f.performs_at@[i2]).0 as int == p
                    && spec_multi_perform(f, p, f.performs_at@[i2].1 as int) {
                let i2 = choose|i2: int|
                    0 <= i2 < f.performs_at@.len() && (#[trigger] f.performs_at@[i2]).0 as int == p
                        && spec_multi_perform(f, p, f.performs_at@[i2].1 as int);
                assert(crate::flows::spec_has(f.performs_at@, p, f.performs_at@[i2].1 as int));
            }
            if exists|i2: int|
                0 <= i2 < f.resumes_at@.len() && (#[trigger] f.resumes_at@[i2]).0 as int == p && (
                crate::flows::spec_flag(f.clause_multi@, f.resumes_at@[i2].1 as int) || crate::flows::spec_flag(
                    f.body_multi@,
                    f.resumes_at@[i2].1 as int,
                )) {
                let i2 = choose|i2: int|
                    0 <= i2 < f.resumes_at@.len() && (#[trigger] f.resumes_at@[i2]).0 as int == p
                        && (crate::flows::spec_flag(f.clause_multi@, f.resumes_at@[i2].1 as int) || crate::flows::spec_flag(
                        f.body_multi@,
                        f.resumes_at@[i2].1 as int,
                    ));
                assert(crate::flows::spec_has(f.resumes_at@, p, f.resumes_at@[i2].1 as int));
            }
            if exists|c: int| #[trigger]
                crate::flows::spec_has(f.performs_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c) {
                let c = choose|c: int| #[trigger]
                    crate::flows::spec_has(f.performs_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c);
                let i2 = choose|i2: int|
                    0 <= i2 < f.performs_at@.len() && (#[trigger] f.performs_at@[i2]).0 as int == p
                        && f.performs_at@[i2].1 as int == c;
                assert(0 <= i2 < f.performs_at@.len() && f.performs_at@[i2].0 as int == p
                    && crate::flows::spec_flag(f.clause_multi@, f.performs_at@[i2].1 as int));
            }
            if exists|c: int| #[trigger]
                crate::flows::spec_has(f.resumes_at@, p, c) && (crate::flows::spec_flag(f.body_multi@, c) || crate::flows::spec_flag(
                    f.clause_multi@,
                    c,
                )) {
                let c = choose|c: int| #[trigger]
                    crate::flows::spec_has(f.resumes_at@, p, c) && (crate::flows::spec_flag(f.body_multi@, c) || crate::flows::spec_flag(
                        f.clause_multi@,
                        c,
                    ));
                let i2 = choose|i2: int|
                    0 <= i2 < f.resumes_at@.len() && (#[trigger] f.resumes_at@[i2]).0 as int == p
                        && f.resumes_at@[i2].1 as int == c;
                assert(0 <= i2 < f.resumes_at@.len() && f.resumes_at@[i2].0 as int == p && (
                crate::flows::spec_flag(f.clause_multi@, f.resumes_at@[i2].1 as int) || crate::flows::spec_flag(
                    f.body_multi@,
                    f.resumes_at@[i2].1 as int,
                )));
            }
        }
    }
    mm
}

/// The pairs `(Rt, W)` of `owner` with `immovable(W)`.
pub fn immovable_owners(f: &FlowFacts) -> (immo: Vec<(usize, usize)>)
    requires
        crate::flows::spec_flow_wf(f),
    ensures
        forall|rt: int, w: int| #[trigger]
            crate::flows::spec_has(immo@, rt, w) == (crate::flows::spec_has(f.owner@, rt, w) && crate::flows::spec_immovable(f, w)),
        crate::flows::spec_pairs_in(immo@, f.places.len() as int, f.vars as int),
{
    let mut immo: Vec<(usize, usize)> = Vec::new();
    let mut i: usize = 0;
    while i < f.owner.len()
        invariant
            i <= f.owner.len(),
            crate::flows::spec_flow_wf(f),
            crate::flows::spec_pairs_in(immo@, f.places.len() as int, f.vars as int),
            forall|rt: int, w: int| #[trigger]
                crate::flows::spec_has(immo@, rt, w) == ((exists|i2: int|
                    0 <= i2 < i && (#[trigger] f.owner@[i2]).0 as int == rt && f.owner@[i2].1 as int
                        == w) && crate::flows::spec_immovable(f, w)),
        decreases f.owner.len() - i,
    {
        let (rt, w) = f.owner[i];
        let ghost before = immo@;
        if f.immovable[w] {
            immo.push((rt, w));
            proof {
                crate::flows::lemma_has_push(before, rt, w);
                assert forall|k: int| 0 <= k < immo@.len() implies (#[trigger] immo@[k]).0
                    < f.places.len() && immo@[k].1 < f.vars by {
                    if k < before.len() {
                        assert(immo@[k] == before[k]);
                    }
                }
            };
        }
        proof {
            assert forall|rt2: int, w2: int| #[trigger] crate::flows::spec_has(immo@, rt2, w2) == ((exists|i2: int|
                0 <= i2 < i + 1 && (#[trigger] f.owner@[i2]).0 as int == rt2 && f.owner@[i2].1
                    as int == w2) && crate::flows::spec_immovable(f, w2)) by {
                if exists|i2: int|
                    0 <= i2 < i + 1 && (#[trigger] f.owner@[i2]).0 as int == rt2 && f.owner@[i2].1
                        as int == w2 {
                    let i2 = choose|i2: int|
                        0 <= i2 < i + 1 && (#[trigger] f.owner@[i2]).0 as int == rt2
                            && f.owner@[i2].1 as int == w2;
                    if i2 < i {
                        assert(exists|i3: int|
                            0 <= i3 < i && (#[trigger] f.owner@[i3]).0 as int == rt2
                                && f.owner@[i3].1 as int == w2);
                    }
                }
                if rt2 == rt as int && w2 == w as int {
                    assert(f.owner@[i as int].0 as int == rt2);
                }
                if exists|i3: int|
                    0 <= i3 < i && (#[trigger] f.owner@[i3]).0 as int == rt2 && f.owner@[i3].1
                        as int == w2 {
                    let i3 = choose|i3: int|
                        0 <= i3 < i && (#[trigger] f.owner@[i3]).0 as int == rt2
                            && f.owner@[i3].1 as int == w2;
                    assert(0 <= i3 < i + 1 && f.owner@[i3].0 as int == rt2);
                }
            }
        }
        i += 1;
    }
    immo
}

/// The `!Move` variables that place `a` is inside: `spec_inside`.
pub fn inside(f: &FlowFacts, immo: &[(usize, usize)], a: usize) -> (ws: Vec<usize>)
    requires
        crate::flows::spec_flow_wf(f),
        a < f.places.len(),
        forall|rt: int, w: int| #[trigger]
            crate::flows::spec_has(immo@, rt, w) == (crate::flows::spec_has(f.owner@, rt, w) && crate::flows::spec_immovable(f, w)),
        crate::flows::spec_pairs_in(immo@, f.places.len() as int, f.vars as int),
    ensures
        forall|w: int| #[trigger] crate::flows::spec_row_has(ws@, w) == spec_inside(f, a as int, w),
        forall|j: int| 0 <= j < ws@.len() ==> #[trigger] ws@[j] < f.vars,
{
    let mut ws: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < immo.len()
        invariant
            i <= immo.len(),
            crate::flows::spec_flow_wf(f),
            a < f.places.len(),
            crate::flows::spec_pairs_in(immo@, f.places.len() as int, f.vars as int),
            forall|j: int| 0 <= j < ws@.len() ==> #[trigger] ws@[j] < f.vars,
            forall|w: int| #[trigger]
                crate::flows::spec_row_has(ws@, w) == exists|i2: int|
                    0 <= i2 < i && (#[trigger] immo@[i2]).1 as int == w && crate::flows::spec_prefix(
                        f,
                        immo@[i2].0 as int,
                        a as int,
                    ),
        decreases immo.len() - i,
    {
        let (rt, w) = immo[i];
        let ghost before = ws@;
        let hit = f.places[rt].root == f.places[a].root && may_prefix(
            f.places[rt].steps.as_slice(),
            f.places[a].steps.as_slice(),
        );
        if hit {
            ws.push(w);
        }
        proof {
            assert(hit == crate::flows::spec_prefix(f, rt as int, a as int));
            assert forall|w2: int| #[trigger] crate::flows::spec_row_has(ws@, w2) == exists|i2: int|
                0 <= i2 < i + 1 && (#[trigger] immo@[i2]).1 as int == w2 && crate::flows::spec_prefix(
                    f,
                    immo@[i2].0 as int,
                    a as int,
                ) by {
                if crate::flows::spec_row_has(ws@, w2) {
                    let j = choose|j: int| 0 <= j < ws@.len() && ws@[j] as int == w2;
                    if j < before.len() {
                        assert(before[j] == ws@[j]);
                        assert(crate::flows::spec_row_has(before, w2));
                    } else {
                        assert(immo@[i as int].1 as int == w2);
                    }
                }
                if exists|i2: int|
                    0 <= i2 < i + 1 && (#[trigger] immo@[i2]).1 as int == w2 && crate::flows::spec_prefix(
                        f,
                        immo@[i2].0 as int,
                        a as int,
                    ) {
                    let i2 = choose|i2: int|
                        0 <= i2 < i + 1 && (#[trigger] immo@[i2]).1 as int == w2 && crate::flows::spec_prefix(
                            f,
                            immo@[i2].0 as int,
                            a as int,
                        );
                    if i2 < i {
                        assert(crate::flows::spec_row_has(before, w2));
                        let j = choose|j: int| 0 <= j < before.len() && before[j] as int == w2;
                        assert(ws@[j] == before[j]);
                    } else {
                        assert(ws@[before.len() as int] == w);
                    }
                }
            }
            assert forall|j: int| 0 <= j < ws@.len() implies #[trigger] ws@[j] < f.vars by {
                if j < before.len() {
                    assert(ws@[j] == before[j]);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|w: int| #[trigger] crate::flows::spec_row_has(ws@, w) == spec_inside(f, a as int, w) by {
            if crate::flows::spec_row_has(ws@, w) {
                let i2 = choose|i2: int|
                    0 <= i2 < immo@.len() && (#[trigger] immo@[i2]).1 as int == w && crate::flows::spec_prefix(
                        f,
                        immo@[i2].0 as int,
                        a as int,
                    );
                assert(crate::flows::spec_has(immo@, immo@[i2].0 as int, w));
            }
            if spec_inside(f, a as int, w) {
                let rt = choose|rt: int|
                    #[trigger] crate::flows::spec_has(f.owner@, rt, w) && crate::flows::spec_prefix(f, rt, a as int)
                        && crate::flows::spec_immovable(f, w);
                assert(crate::flows::spec_has(immo@, rt, w));
                let i2 = choose|i2: int|
                    0 <= i2 < immo@.len() && (#[trigger] immo@[i2]).0 as int == rt && immo@[i2].1
                        as int == w;
                assert(0 <= i2 < immo@.len() && immo@[i2].1 as int == w && crate::flows::spec_prefix(
                    f,
                    immo@[i2].0 as int,
                    a as int,
                ));
            }
        }
    }
    ws
}

/// Adds the pair `(w, p)` for each `w` in `ws`.
pub fn push_all(out: &mut Vec<(usize, usize)>, ws: &[usize], p: usize)
    ensures
        forall|w: int, q: int|
            #[trigger] crate::flows::spec_has(final(out)@, w, q) <==> (crate::flows::spec_has(old(out)@, w, q) || (q == p
                && crate::flows::spec_row_has(ws@, w))),
        final(out)@.len() >= old(out)@.len(),
        forall|k: int|
            old(out)@.len() <= k < final(out)@.len() ==> (#[trigger] final(out)@[k]).1 == p
                && crate::flows::spec_row_has(ws@, final(out)@[k].0 as int),
        forall|k: int| 0 <= k < old(out)@.len() ==> #[trigger] final(out)@[k] == old(out)@[k],
{
    let ghost start = out@;
    let mut j: usize = 0;
    while j < ws.len()
        invariant
            j <= ws.len(),
            out@.len() >= start.len(),
            forall|k: int|
                start.len() <= k < out@.len() ==> (#[trigger] out@[k]).1 == p && crate::flows::spec_row_has(
                    ws@,
                    out@[k].0 as int,
                ),
            forall|k: int| 0 <= k < start.len() ==> #[trigger] out@[k] == start[k],
            forall|w: int, q: int|
                #[trigger] crate::flows::spec_has(out@, w, q) <==> (crate::flows::spec_has(start, w, q) || (q == p && exists|
                    j2: int,
                |
                    0 <= j2 < j && ws@[j2] as int == w)),
        decreases ws.len() - j,
    {
        let w = ws[j];
        let ghost before = out@;
        out.push((w, p));
        proof {
            crate::flows::lemma_has_push(before, w, p);
            assert(crate::flows::spec_row_has(ws@, w as int)) by {
                assert(ws@[j as int] == w);
            }
            assert forall|w2: int, q: int| #[trigger] crate::flows::spec_has(out@, w2, q) <==> (crate::flows::spec_has(
                start,
                w2,
                q,
            ) || (q == p && exists|j2: int| 0 <= j2 < j + 1 && ws@[j2] as int == w2)) by {
                if exists|j2: int| 0 <= j2 < j + 1 && ws@[j2] as int == w2 {
                    let j2 = choose|j2: int| 0 <= j2 < j + 1 && ws@[j2] as int == w2;
                    if j2 < j {
                        assert(exists|j3: int| 0 <= j3 < j && ws@[j3] as int == w2);
                    }
                }
                if q == p && w2 == w as int {
                    assert(ws@[j as int] as int == w2);
                }
                if exists|j3: int| 0 <= j3 < j && ws@[j3] as int == w2 {
                    let j3 = choose|j3: int| 0 <= j3 < j && ws@[j3] as int == w2;
                    assert(0 <= j3 < j + 1 && ws@[j3] as int == w2);
                }
            }
            assert forall|k: int|
                start.len() <= k < out@.len() implies (#[trigger] out@[k]).1 == p && crate::flows::spec_row_has(
                ws@,
                out@[k].0 as int,
            ) by {
                if k < before.len() {
                    assert(out@[k] == before[k]);
                }
            }
            assert forall|k: int| 0 <= k < start.len() implies #[trigger] out@[k] == start[k] by {
                assert(out@[k] == before[k]);
            }
        }
        j += 1;
    }
}

/// The candidates of the three rules, before the test of `spared_at`, for
/// the variables below `v`, and for the call arguments below `i`.
pub open spec fn spec_cand(f: &FlowFacts, v: int, i: int, w: int, p: int) -> bool {
    ||| (0 <= w < v && spec_multi_at(f, p) && spec_live_out(f, w, p) && spec_once_var(f, w))
    ||| exists|r: int, a: int|
        0 <= r < v && #[trigger] crate::flows::spec_has(f.points_into@, r, a) && spec_multi_at(f, p)
            && spec_live_out(f, r, p) && spec_inside(f, a, w)
    ||| exists|i2: int|
        0 <= i2 < i && (#[trigger] f.call_arg@[i2]).0 as int == p && spec_multi_at(f, p)
            && spec_inside(f, f.call_arg@[i2].1 as int, w)
}

/// The violations of W0503: exactly the pairs of `spec_live_across_multi`.
// Verus removes the proof blocks, so the branches can end the same.
#[allow(clippy::branches_sharing_code)]
pub fn multi_violations(f: &FlowFacts) -> (r: Vec<(usize, usize)>)
    requires
        crate::flows::spec_flow_wf(f),
    ensures
        forall|v: int, p: int| #[trigger] crate::flows::spec_has(r@, v, p) == spec_live_across_multi(f, v, p),
{
    let n = f.nodes;
    let nv = f.vars;
    let mm = multi_nodes(f);
    // The list of the `multi` nodes.
    let mut ml: Vec<usize> = Vec::new();
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == f.nodes,
            mm@.len() == n,
            forall|j: int| 0 <= j < ml@.len() ==> #[trigger] ml@[j] < n,
            forall|p: int| #[trigger] crate::flows::spec_row_has(ml@, p) == (0 <= p < i && mm@[p]),
        decreases n - i,
    {
        let ghost before = ml@;
        if mm[i] {
            ml.push(i);
        }
        proof {
            assert forall|p: int| #[trigger] crate::flows::spec_row_has(ml@, p) == (0 <= p < i + 1 && mm@[p]) by {
                if crate::flows::spec_row_has(ml@, p) {
                    let j = choose|j: int| 0 <= j < ml@.len() && ml@[j] as int == p;
                    if j < before.len() {
                        assert(before[j] == ml@[j]);
                        assert(crate::flows::spec_row_has(before, p));
                    }
                }
                if 0 <= p < i && mm@[p] {
                    assert(crate::flows::spec_row_has(before, p));
                    let j = choose|j: int| 0 <= j < before.len() && before[j] as int == p;
                    assert(ml@[j] == before[j]);
                }
                if p == i && mm@[p] {
                    assert(ml@[before.len() as int] as int == p);
                }
            }
            assert forall|j: int| 0 <= j < ml@.len() implies #[trigger] ml@[j] < n by {
                if j < before.len() {
                    assert(ml@[j] == before[j]);
                }
            }
        }
        i += 1;
    }
    if ml.is_empty() {
        let out: Vec<(usize, usize)> = Vec::new();
        proof {
            assert forall|p: int| !spec_multi_at(f, p) by {
                if spec_multi_at(f, p) {
                    if exists|c: int| #[trigger]
                        crate::flows::spec_has(f.performs_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c) {
                        let c = choose|c: int| #[trigger]
                            crate::flows::spec_has(f.performs_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c);
                        let k = choose|k: int|
                            0 <= k < f.performs_at@.len() && (#[trigger] f.performs_at@[k]).0
                                as int == p && f.performs_at@[k].1 as int == c;
                    }
                    if exists|c: int| #[trigger]
                        crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.body_multi@, c) {
                        let c = choose|c: int| #[trigger]
                            crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.body_multi@, c);
                        let k = choose|k: int|
                            0 <= k < f.resumes_at@.len() && (#[trigger] f.resumes_at@[k]).0 as int
                                == p && f.resumes_at@[k].1 as int == c;
                    }
                    if exists|c: int| #[trigger]
                        crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c) {
                        let c = choose|c: int| #[trigger]
                            crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c);
                        let k = choose|k: int|
                            0 <= k < f.resumes_at@.len() && (#[trigger] f.resumes_at@[k]).0 as int
                                == p && f.resumes_at@[k].1 as int == c;
                    }
                    assert(0 <= p < n);
                    assert(mm@[p]);
                    assert(crate::flows::spec_row_has(ml@, p));
                }
            }
        }
        return out;
    }
    let (_succ, pred) = adjacency(f);
    let pl = pred.as_slice();
    let ghost pv = crate::dataflow::spec_view(pl);
    proof {
        assert(pv =~= Seq::new(pred@.len(), |i: int| pred@[i]@));
    }
    let immo = immovable_owners(f);
    let ub = rows_of(f, &f.uses);
    let rb = rows_of(f, &f.rebound_at);
    let sp = rows_of(f, &f.spared_at);
    let pb = group(nv, f.places.len(), f.points_into.as_slice(), false);
    let mut cand: Vec<(usize, usize)> = Vec::new();
    let mut v: usize = 0;
    while v < nv
        invariant
            v <= nv,
            n == f.nodes,
            nv == f.vars,
            crate::flows::spec_flow_wf(f),
            mm@.len() == n,
            forall|p: int| 0 <= p < n ==> #[trigger] mm@[p] == spec_multi_at(f, p),
            forall|j: int| 0 <= j < ml@.len() ==> #[trigger] ml@[j] < n,
            forall|p: int| #[trigger] crate::flows::spec_row_has(ml@, p) == (0 <= p < n && mm@[p]),
            pl@ == pred@,
            pv == crate::dataflow::spec_view(pl),
            pred@.len() == n,
            forall|q: int, p: int| #[trigger]
                crate::dataflow::spec_edge(pv, q, p) == (0 <= q < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
            forall|p: int, j: int|
                0 <= p < pv.len() && 0 <= j < pv[p].len() ==> (#[trigger] pv[p][j]) < pv.len(),
            forall|rt: int, w: int| #[trigger]
                crate::flows::spec_has(immo@, rt, w) == (crate::flows::spec_has(f.owner@, rt, w) && crate::flows::spec_immovable(f, w)),
            crate::flows::spec_pairs_in(immo@, f.places.len() as int, f.vars as int),
            crate::flows_linear::spec_rows_of(f, ub@, f.uses@),
            crate::flows_linear::spec_rows_of(f, rb@, f.rebound_at@),
            pb@.len() == nv,
            forall|a: int, b: int|
                0 <= a < nv ==> (#[trigger] crate::flows::spec_row_has(pb@[a]@, b) <==> crate::flows::spec_has_kv(
                    f.points_into@,
                    false,
                    a,
                    b,
                )),
            forall|a: int, j: int|
                0 <= a < nv && 0 <= j < pb@[a]@.len() ==> #[trigger] pb@[a]@[j] < f.places.len(),
            crate::flows::spec_pairs_in(cand@, nv as int, n as int),
            forall|w: int, p: int| #[trigger] crate::flows::spec_has(cand@, w, p) == spec_cand(f, v as int, 0, w, p),
        decreases nv - v,
    {
        let ghost vi = v as int;
        if ub[v].is_empty() {
            proof {
                assert forall|p: int| !crate::flows::spec_uses(f, vi, p) by {
                    assert(crate::flows::spec_row_has(ub@[vi]@, p) == crate::flows::spec_uses(f, vi, p));
                }
                lemma_no_live_out(f, vi);
                assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(cand@, w, p) == spec_cand(
                    f,
                    vi + 1,
                    0,
                    w,
                    p,
                ) by {
                    if spec_cand(f, vi + 1, 0, w, p) && !spec_cand(f, vi, 0, w, p) {
                        if !(0 <= w < vi + 1 && spec_multi_at(f, p) && spec_live_out(f, w, p)
                            && spec_once_var(f, w)) {
                            let (r, a) = choose|r: int, a: int|
                                0 <= r < vi + 1 && #[trigger] crate::flows::spec_has(f.points_into@, r, a)
                                    && spec_multi_at(f, p) && spec_live_out(f, r, p)
                                    && spec_inside(f, a, w);
                            assert(r == vi);
                        }
                    }
                }
            };
        } else {
            let once = f.once[v] || f.immovable[v];
            // The `!Move` variables that a reference in `v` can point into.
            let row = &pb[v];
            let mut into: Vec<usize> = Vec::new();
            let mut j: usize = 0;
            while j < row.len()
                invariant
                    j <= row.len(),
                    crate::flows::spec_flow_wf(f),
                    nv == f.vars,
                    v < nv,
                    pb@.len() == nv,
                    vi == v as int,
                    row@ == pb@[vi]@,
                    forall|jj: int| 0 <= jj < row@.len() ==> #[trigger] row@[jj] < f.places.len(),
                    forall|rt: int, w: int| #[trigger]
                        crate::flows::spec_has(immo@, rt, w) == (crate::flows::spec_has(f.owner@, rt, w) && crate::flows::spec_immovable(
                            f,
                            w,
                        )),
                    crate::flows::spec_pairs_in(immo@, f.places.len() as int, f.vars as int),
                    forall|k: int| 0 <= k < into@.len() ==> #[trigger] into@[k] < nv,
                    forall|w: int| #[trigger]
                        crate::flows::spec_row_has(into@, w) == exists|j2: int|
                            0 <= j2 < j && spec_inside(f, #[trigger] row@[j2] as int, w),
                decreases row.len() - j,
            {
                let mut ws = inside(f, &immo, row[j]);
                let ghost before = into@;
                let ghost wsv = ws@;
                into.append(&mut ws);
                proof {
                    assert(into@ == before + wsv);
                    assert forall|w: int| #[trigger] crate::flows::spec_row_has(into@, w) == exists|j2: int|
                        0 <= j2 < j + 1 && spec_inside(f, #[trigger] row@[j2] as int, w) by {
                        if crate::flows::spec_row_has(into@, w) {
                            let k = choose|k: int| 0 <= k < into@.len() && into@[k] as int == w;
                            if k < before.len() {
                                assert(before[k] == into@[k]);
                                assert(crate::flows::spec_row_has(before, w));
                            } else {
                                assert(wsv[k - before.len()] == into@[k]);
                                assert(crate::flows::spec_row_has(wsv, w));
                                assert(spec_inside(f, row@[j as int] as int, w));
                            }
                        }
                        if exists|j2: int|
                            0 <= j2 < j + 1 && spec_inside(f, #[trigger] row@[j2] as int, w) {
                            let j2 = choose|j2: int|
                                0 <= j2 < j + 1 && spec_inside(f, #[trigger] row@[j2] as int, w);
                            if j2 < j {
                                assert(crate::flows::spec_row_has(before, w));
                                let k = choose|k: int|
                                    0 <= k < before.len() && before[k] as int == w;
                                assert(into@[k] == before[k]);
                            } else {
                                assert(crate::flows::spec_row_has(wsv, w));
                                let k = choose|k: int| 0 <= k < wsv.len() && wsv[k] as int == w;
                                assert(into@[before.len() + k] == wsv[k]);
                            }
                        }
                    }
                    assert forall|k: int| 0 <= k < into@.len() implies #[trigger] into@[k] < nv by {
                        if k < before.len() {
                            assert(into@[k] == before[k]);
                        } else {
                            assert(into@[k] == wsv[k - before.len()]);
                        }
                    }
                }
                j += 1;
            }
            proof {
                assert forall|w: int| #[trigger] crate::flows::spec_row_has(into@, w) == exists|a: int|
                    #[trigger] crate::flows::spec_has(f.points_into@, vi, a) && spec_inside(f, a, w) by {
                    if crate::flows::spec_row_has(into@, w) {
                        let j2 = choose|j2: int|
                            0 <= j2 < row@.len() && spec_inside(f, #[trigger] row@[j2] as int, w);
                        assert(crate::flows::spec_row_has(pb@[vi]@, row@[j2] as int));
                    }
                    if exists|a: int|
                        #[trigger] crate::flows::spec_has(f.points_into@, vi, a) && spec_inside(f, a, w) {
                        let a = choose|a: int|
                            #[trigger] crate::flows::spec_has(f.points_into@, vi, a) && spec_inside(f, a, w);
                        assert(crate::flows::spec_has_kv(f.points_into@, false, vi, a));
                        assert(crate::flows::spec_row_has(pb@[vi]@, a));
                        let j2 = choose|j2: int| 0 <= j2 < row@.len() && row@[j2] as int == a;
                        assert(0 <= j2 < row@.len() && spec_inside(f, row@[j2] as int, w));
                    }
                }
            }
            if once || !into.is_empty() {
                let gen = mask_of(n, ub[v].as_slice());
                let kill = mask_of(n, rb[v].as_slice());
                proof {
                    assert forall|p: int| 0 <= p < f.nodes implies #[trigger] gen@[p] == crate::flows::spec_uses(
                        f,
                        vi,
                        p,
                    ) by {
                        assert(crate::flows::spec_row_has(ub@[vi]@, p) == crate::flows::spec_uses(f, vi, p));
                    }
                    assert forall|p: int| 0 <= p < f.nodes implies #[trigger] kill@[p]
                        == crate::flows::spec_rebound_at(f, vi, p) by {
                        assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                    }
                    lemma_live_out(f, pv, gen@, kill@, vi);
                }
                let lo = propagate(pl, &gen, &kill);
                let ghost c0 = cand@;
                let mut k: usize = 0;
                while k < ml.len()
                    invariant
                        k <= ml.len(),
                        vi == v as int,
                        n == f.nodes,
                        nv == f.vars,
                        v < nv,
                        lo@.len() == n,
                        forall|j: int| 0 <= j < ml@.len() ==> #[trigger] ml@[j] < n,
                        forall|k2: int| 0 <= k2 < into@.len() ==> #[trigger] into@[k2] < nv,
                        crate::flows::spec_pairs_in(cand@, nv as int, n as int),
                        forall|w: int, p: int| #[trigger]
                            crate::flows::spec_has(cand@, w, p) == (crate::flows::spec_has(c0, w, p) || exists|k2: int|
                                0 <= k2 < k && ml@[k2] as int == p && lo@[p] && ((once && w == vi)
                                    || crate::flows::spec_row_has(into@, w))),
                    decreases ml.len() - k,
                {
                    let p = ml[k];
                    let ghost before = cand@;
                    if lo[p] {
                        if once {
                            cand.push((v, p));
                            proof {
                                crate::flows::lemma_has_push(before, v, p);
                            };
                        }
                        let ghost mid = cand@;
                        proof {
                            if !once {
                                assert(mid == before);
                            }
                        }
                        assert(forall|w: int, p2: int| #[trigger] crate::flows::spec_has(mid, w, p2) == (crate::flows::spec_has(
                            before, w, p2) || (once && w == vi && p2 == p as int)));
                        push_all(&mut cand, &into, p);
                        proof {
                            assert forall|kk: int| 0 <= kk < cand@.len() implies (#[trigger] cand@[kk]).0
                                < nv && cand@[kk].1 < n by {
                                if kk < before.len() {
                                    assert(cand@[kk] == mid[kk]);
                                    assert(mid[kk] == before[kk]);
                                } else if kk < mid.len() {
                                    assert(cand@[kk] == mid[kk]);
                                } else {
                                    let w = cand@[kk].0 as int;
                                    assert(crate::flows::spec_row_has(into@, w));
                                    let x = choose|x: int| 0 <= x < into@.len() && into@[x] as int == w;
                                }
                            }
                        };
                    }
                    assert(forall|w: int, p2: int| #[trigger] crate::flows::spec_has(cand@, w, p2) == (crate::flows::spec_has(
                        before, w, p2) || (p2 == p as int && lo@[p2] && ((once && w == vi)
                        || crate::flows::spec_row_has(into@, w)))));
                    proof {
                        assert forall|w: int, p2: int| #[trigger] crate::flows::spec_has(cand@, w, p2) == (crate::flows::spec_has(
                            c0,
                            w,
                            p2,
                        ) || exists|k2: int|
                            0 <= k2 < k + 1 && ml@[k2] as int == p2 && lo@[p2] && ((once && w
                                == vi) || crate::flows::spec_row_has(into@, w))) by {
                            if exists|k2: int|
                                0 <= k2 < k + 1 && ml@[k2] as int == p2 && lo@[p2] && ((once && w
                                    == vi) || crate::flows::spec_row_has(into@, w)) {
                                let k2 = choose|k2: int|
                                    0 <= k2 < k + 1 && ml@[k2] as int == p2 && lo@[p2] && ((once
                                        && w == vi) || crate::flows::spec_row_has(into@, w));
                                if k2 < k {
                                    assert(exists|k3: int|
                                        0 <= k3 < k && ml@[k3] as int == p2 && lo@[p2] && ((once
                                            && w == vi) || crate::flows::spec_row_has(into@, w)));
                                }
                            }
                            if p2 == p as int && lo@[p2] && ((once && w == vi) || crate::flows::spec_row_has(
                                into@,
                                w,
                            )) {
                                assert(ml@[k as int] as int == p2);
                            }
                            if exists|k3: int|
                                0 <= k3 < k && ml@[k3] as int == p2 && lo@[p2] && ((once && w
                                    == vi) || crate::flows::spec_row_has(into@, w)) {
                                let k3 = choose|k3: int|
                                    0 <= k3 < k && ml@[k3] as int == p2 && lo@[p2] && ((once && w
                                        == vi) || crate::flows::spec_row_has(into@, w));
                                assert(0 <= k3 < k + 1);
                            }
                        }
                    }
                    k += 1;
                }
                proof {
                    assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(cand@, w, p) == spec_cand(
                        f,
                        vi + 1,
                        0,
                        w,
                        p,
                    ) by {
                        assert(crate::flows::spec_has(c0, w, p) == spec_cand(f, vi, 0, w, p));
                        let in_ml = exists|k2: int|
                            0 <= k2 < ml@.len() && ml@[k2] as int == p && lo@[p] && ((once && w
                                == vi) || crate::flows::spec_row_has(into@, w));
                        if in_ml {
                            let k2 = choose|k2: int|
                                0 <= k2 < ml@.len() && ml@[k2] as int == p && lo@[p] && ((once
                                    && w == vi) || crate::flows::spec_row_has(into@, w));
                            assert(crate::flows::spec_row_has(ml@, p));
                            assert(spec_multi_at(f, p));
                            assert(spec_live_out(f, vi, p));
                            if !(once && w == vi) {
                                let a = choose|a: int|
                                    #[trigger] crate::flows::spec_has(f.points_into@, vi, a) && spec_inside(
                                        f,
                                        a,
                                        w,
                                    );
                                assert(0 <= vi < vi + 1 && crate::flows::spec_has(f.points_into@, vi, a)
                                    && spec_multi_at(f, p) && spec_live_out(f, vi, p)
                                    && spec_inside(f, a, w));
                            }
                        }
                        if spec_cand(f, vi + 1, 0, w, p) && !spec_cand(f, vi, 0, w, p) {
                            if 0 <= w < vi + 1 && spec_multi_at(f, p) && spec_live_out(f, w, p)
                                && spec_once_var(f, w) && w == vi {
                                lemma_multi_in_range(f, p);
                                assert(crate::flows::spec_row_has(ml@, p));
                                let k2 = choose|k2: int| 0 <= k2 < ml@.len() && ml@[k2] as int == p;
                                assert(lo@[p]);
                            } else {
                                let (r, a) = choose|r: int, a: int|
                                    0 <= r < vi + 1 && #[trigger] crate::flows::spec_has(f.points_into@, r, a)
                                        && spec_multi_at(f, p) && spec_live_out(f, r, p)
                                        && spec_inside(f, a, w);
                                assert(r == vi);
                                lemma_multi_in_range(f, p);
                                assert(crate::flows::spec_row_has(ml@, p));
                                let k2 = choose|k2: int| 0 <= k2 < ml@.len() && ml@[k2] as int == p;
                                assert(lo@[p]);
                                assert(crate::flows::spec_row_has(into@, w));
                                assert(0 <= k2 < ml@.len() && ml@[k2] as int == p && lo@[p] && ((
                                once && w == vi) || crate::flows::spec_row_has(into@, w)));
                            }
                        }
                    }
                };
            } else {
                proof {
                    assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(cand@, w, p) == spec_cand(
                        f,
                        vi + 1,
                        0,
                        w,
                        p,
                    ) by {
                        if spec_cand(f, vi + 1, 0, w, p) && !spec_cand(f, vi, 0, w, p) {
                            if 0 <= w < vi + 1 && spec_multi_at(f, p) && spec_live_out(f, w, p)
                                && spec_once_var(f, w) {
                                assert(w == vi);
                                assert(!once);
                            } else {
                                let (r, a) = choose|r: int, a: int|
                                    0 <= r < vi + 1 && #[trigger] crate::flows::spec_has(f.points_into@, r, a)
                                        && spec_multi_at(f, p) && spec_live_out(f, r, p)
                                        && spec_inside(f, a, w);
                                assert(r == vi);
                                assert(crate::flows::spec_row_has(into@, w));
                                let x = choose|x: int| 0 <= x < into@.len() && into@[x] as int == w;
                            }
                        }
                    }
                };
            }
        }
        v += 1;
    }
    // A reference argument into a `!Move` value uses the value at the node.
    let mut i: usize = 0;
    while i < f.call_arg.len()
        invariant
            i <= f.call_arg.len(),
            n == f.nodes,
            nv == f.vars,
            crate::flows::spec_flow_wf(f),
            mm@.len() == n,
            forall|p: int| 0 <= p < n ==> #[trigger] mm@[p] == spec_multi_at(f, p),
            forall|rt: int, w: int| #[trigger]
                crate::flows::spec_has(immo@, rt, w) == (crate::flows::spec_has(f.owner@, rt, w) && crate::flows::spec_immovable(f, w)),
            crate::flows::spec_pairs_in(immo@, f.places.len() as int, f.vars as int),
            crate::flows::spec_pairs_in(cand@, nv as int, n as int),
            forall|w: int, p: int| #[trigger]
                crate::flows::spec_has(cand@, w, p) == spec_cand(f, nv as int, i as int, w, p),
        decreases f.call_arg.len() - i,
    {
        let (p, a) = f.call_arg[i];
        let ghost before = cand@;
        if mm[p] {
            let ws = inside(f, &immo, a);
            push_all(&mut cand, &ws, p);
            proof {
                assert forall|kk: int| 0 <= kk < cand@.len() implies (#[trigger] cand@[kk]).0 < nv
                    && cand@[kk].1 < n by {
                    if kk < before.len() {
                        assert(cand@[kk] == before[kk]);
                    } else {
                        let w = cand@[kk].0 as int;
                        assert(crate::flows::spec_row_has(ws@, w));
                        let x = choose|x: int| 0 <= x < ws@.len() && ws@[x] as int == w;
                    }
                }
            };
        }
        proof {
            assert forall|w: int, p2: int| #[trigger] crate::flows::spec_has(cand@, w, p2) == spec_cand(
                f,
                nv as int,
                i + 1,
                w,
                p2,
            ) by {
                assert(crate::flows::spec_has(before, w, p2) == spec_cand(f, nv as int, i as int, w, p2));
                if exists|i2: int|
                    0 <= i2 < i + 1 && (#[trigger] f.call_arg@[i2]).0 as int == p2
                        && spec_multi_at(f, p2) && spec_inside(f, f.call_arg@[i2].1 as int, w) {
                    let i2 = choose|i2: int|
                        0 <= i2 < i + 1 && (#[trigger] f.call_arg@[i2]).0 as int == p2
                            && spec_multi_at(f, p2) && spec_inside(f, f.call_arg@[i2].1 as int, w);
                    if i2 < i {
                        assert(spec_cand(f, nv as int, i as int, w, p2));
                    } else {
                        assert(mm@[p as int]);
                    }
                }
                if spec_cand(f, nv as int, i as int, w, p2) {
                    if exists|i2: int|
                        0 <= i2 < i && (#[trigger] f.call_arg@[i2]).0 as int == p2
                            && spec_multi_at(f, p2) && spec_inside(
                            f,
                            f.call_arg@[i2].1 as int,
                            w,
                        ) {
                        let i2 = choose|i2: int|
                            0 <= i2 < i && (#[trigger] f.call_arg@[i2]).0 as int == p2
                                && spec_multi_at(f, p2) && spec_inside(
                                f,
                                f.call_arg@[i2].1 as int,
                                w,
                            );
                        assert(0 <= i2 < i + 1);
                    }
                }
                if p2 == p as int && mm@[p as int] && spec_inside(f, a as int, w) {
                    assert(f.call_arg@[i as int].0 as int == p2);
                }
            }
        }
        i += 1;
    }
    // An operation of a local handler copies only the values of the handled
    // body.
    let gc = group(nv, n, cand.as_slice(), false);
    let mut notsp = falses(n);
    let mut k: usize = 0;
    while k < n
        invariant
            k <= n,
            notsp@.len() == n,
            forall|p: int| 0 <= p < k ==> #[trigger] notsp@[p],
        decreases n - k,
    {
        notsp.set(k, true);
        k += 1;
    }
    let mut out: Vec<(usize, usize)> = Vec::new();
    let mut w: usize = 0;
    while w < nv
        invariant
            w <= nv,
            n == f.nodes,
            nv == f.vars,
            crate::flows::spec_flow_wf(f),
            notsp@.len() == n,
            forall|p: int| 0 <= p < n ==> #[trigger] notsp@[p],
            crate::flows_linear::spec_rows_of(f, sp@, f.spared_at@),
            gc@.len() == nv,
            forall|a: int, b: int|
                0 <= a < nv ==> (#[trigger] crate::flows::spec_row_has(gc@[a]@, b) <==> crate::flows::spec_has_kv(
                    cand@,
                    false,
                    a,
                    b,
                )),
            forall|a: int, j: int| 0 <= a < nv && 0 <= j < gc@[a]@.len() ==> #[trigger] gc@[a]@[j] < n,
            forall|w2: int, p: int| #[trigger]
                crate::flows::spec_has(out@, w2, p) == (0 <= w2 < w && crate::flows::spec_has(cand@, w2, p) && !crate::flows::spec_spared_at(
                    f,
                    w2,
                    p,
                )),
        decreases nv - w,
    {
        let ghost wi = w as int;
        let ghost before = out@;
        if gc[w].is_empty() {
            proof {
                assert forall|w2: int, p: int| #[trigger] crate::flows::spec_has(out@, w2, p) == (0 <= w2 < wi + 1
                    && crate::flows::spec_has(cand@, w2, p) && !crate::flows::spec_spared_at(f, w2, p)) by {
                    if w2 == wi && crate::flows::spec_has(cand@, wi, p) {
                        assert(crate::flows::spec_row_has(gc@[wi]@, p));
                        let x = choose|x: int| 0 <= x < gc@[wi]@.len() && gc@[wi]@[x] as int == p;
                    }
                }
            };
        } else {
            mark(&mut notsp, sp[w].as_slice(), false);
            push_hits(&mut out, w, gc[w].as_slice(), &notsp);
            let ghost hit = notsp@;
            mark(&mut notsp, sp[w].as_slice(), true);
            proof {
                assert forall|p: int| 0 <= p < n implies #[trigger] notsp@[p] by {}
                assert forall|w2: int, p: int| #[trigger] crate::flows::spec_has(out@, w2, p) == (0 <= w2 < wi + 1
                    && crate::flows::spec_has(cand@, w2, p) && !crate::flows::spec_spared_at(f, w2, p)) by {
                    if w2 == wi {
                        assert(crate::flows::spec_row_has(gc@[wi]@, p) == crate::flows::spec_has(cand@, wi, p));
                        assert(crate::flows::spec_row_has(sp@[wi]@, p) == crate::flows::spec_spared_at(f, wi, p));
                        if crate::flows::spec_has(cand@, wi, p) {
                            let x = choose|x: int|
                                0 <= x < cand@.len() && (#[trigger] cand@[x]).0 as int == wi
                                    && cand@[x].1 as int == p;
                            assert(0 <= p < n);
                        }
                    }
                }
            };
        }
        w += 1;
    }
    proof {
        assert forall|v: int, p: int| #[trigger] crate::flows::spec_has(out@, v, p) == spec_live_across_multi(
            f,
            v,
            p,
        ) by {
            if crate::flows::spec_has(cand@, v, p) {
                let x = choose|x: int|
                    0 <= x < cand@.len() && (#[trigger] cand@[x]).0 as int == v && cand@[x].1 as int
                        == p;
                assert(0 <= v < nv);
            }
            if spec_lam_once(f, v, p) {
                if !(0 <= v < nv) {
                    assert forall|q: int| !crate::flows::spec_uses(f, v, q) by {
                        if crate::flows::spec_uses(f, v, q) {
                            let x = choose|x: int|
                                0 <= x < f.uses@.len() && (#[trigger] f.uses@[x]).0 as int == v
                                    && f.uses@[x].1 as int == q;
                        }
                    }
                    lemma_no_live_out(f, v);
                }
                assert(spec_cand(f, nv as int, f.call_arg@.len() as int, v, p));
            }
            if spec_lam_ref(f, v, p) {
                let (r, a) = choose|r: int, a: int|
                    #[trigger] crate::flows::spec_has(f.points_into@, r, a) && spec_multi_at(f, p)
                        && spec_live_out(f, r, p) && spec_inside(f, a, v) && !crate::flows::spec_spared_at(f, v, p);
                let x = choose|x: int|
                    0 <= x < f.points_into@.len() && (#[trigger] f.points_into@[x]).0 as int == r
                        && f.points_into@[x].1 as int == a;
                assert(0 <= r < nv);
                assert(spec_cand(f, nv as int, f.call_arg@.len() as int, v, p));
            }
            if spec_lam_arg(f, v, p) {
                let a = choose|a: int|
                    #[trigger] crate::flows::spec_has(f.call_arg@, p, a) && spec_multi_at(f, p) && spec_inside(
                        f,
                        a,
                        v,
                    ) && !crate::flows::spec_spared_at(f, v, p);
                let x = choose|x: int|
                    0 <= x < f.call_arg@.len() && (#[trigger] f.call_arg@[x]).0 as int == p
                        && f.call_arg@[x].1 as int == a;
                assert(spec_cand(f, nv as int, f.call_arg@.len() as int, v, p));
            }
            if crate::flows::spec_has(out@, v, p) {
                let c = spec_cand(f, nv as int, f.call_arg@.len() as int, v, p);
                assert(c);
                if exists|r: int, a: int|
                    0 <= r < nv && #[trigger] crate::flows::spec_has(f.points_into@, r, a) && spec_multi_at(f, p)
                        && spec_live_out(f, r, p) && spec_inside(f, a, v) {
                    let (r, a) = choose|r: int, a: int|
                        0 <= r < nv && #[trigger] crate::flows::spec_has(f.points_into@, r, a) && spec_multi_at(
                            f,
                            p,
                        ) && spec_live_out(f, r, p) && spec_inside(f, a, v);
                    assert(spec_lam_ref(f, v, p));
                }
                if exists|i2: int|
                    0 <= i2 < f.call_arg@.len() && (#[trigger] f.call_arg@[i2]).0 as int == p
                        && spec_multi_at(f, p) && spec_inside(f, f.call_arg@[i2].1 as int, v) {
                    let i2 = choose|i2: int|
                        0 <= i2 < f.call_arg@.len() && (#[trigger] f.call_arg@[i2]).0 as int == p
                            && spec_multi_at(f, p) && spec_inside(f, f.call_arg@[i2].1 as int, v);
                    assert(crate::flows::spec_has(f.call_arg@, p, f.call_arg@[i2].1 as int));
                    assert(spec_lam_arg(f, v, p));
                }
            }
        }
    }
    out
}

/// A `multi` node is a node of the graph.
pub proof fn lemma_multi_in_range(f: &FlowFacts, p: int)
    requires
        crate::flows::spec_flow_wf(f),
        spec_multi_at(f, p),
    ensures
        0 <= p < f.nodes,
{
    if exists|c: int| #[trigger] crate::flows::spec_has(f.performs_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c) {
        let c = choose|c: int| #[trigger]
            crate::flows::spec_has(f.performs_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c);
        let k = choose|k: int|
            0 <= k < f.performs_at@.len() && (#[trigger] f.performs_at@[k]).0 as int == p
                && f.performs_at@[k].1 as int == c;
    }
    if exists|c: int| #[trigger] crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.body_multi@, c) {
        let c = choose|c: int| #[trigger]
            crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.body_multi@, c);
        let k = choose|k: int|
            0 <= k < f.resumes_at@.len() && (#[trigger] f.resumes_at@[k]).0 as int == p
                && f.resumes_at@[k].1 as int == c;
    }
    if exists|c: int| #[trigger] crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c) {
        let c = choose|c: int| #[trigger]
            crate::flows::spec_has(f.resumes_at@, p, c) && crate::flows::spec_flag(f.clause_multi@, c);
        let k = choose|k: int|
            0 <= k < f.resumes_at@.len() && (#[trigger] f.resumes_at@[k]).0 as int == p
                && f.resumes_at@[k].1 as int == c;
    }
}

} // verus!
