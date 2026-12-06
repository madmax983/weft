//! The checks of the glue inputs of the certificates (track P, "Glue inputs
//! as built" in `docs/plan/core-ir.md` 6).
//!
//! The translation validators (`ir_refine::refines`, `ir_refine::ir_rest`,
//! `eff_refine::eff_refines`, `eff_refine::eff_rest`) take some inputs from
//! glue code that is not verified. This module checks three of these inputs
//! on each component, each time:
//!
//! - **The gen sets.** The W0301 facts of a component ([`FactGraph`]) have
//!   the gen sets of the checker. [`gens_exact`] computes the relation
//!   `invalidated_at` of `spec/weft.dl` from the input relations
//!   (`points_into`, `mutates_at`, `performs_at`, `footprint`, `lends_mut`,
//!   `writes_via`, `owner`, `moved_at`, `scope_end`, `unwound_at`,
//!   `releases_at`, `moved_part` and the places) with the verified
//!   [`W0301`] indexes ([`gen_rows`], `w0301::thm_gen_set`). It gives true
//!   only when each gen set of the facts is that relation
//!   (`spec_gens_exact`). Then the W0301 error of the facts is the error
//!   of the spec on the input relations (`lemma_raw_error`).
//! - **The cover.** The nodes in a body. [`ir_cover`] and [`eff_cover`]
//!   compute them from the maps of the bodies: a node is in a body when the
//!   map of a body has a mirror node for it (`spec_ir_cover`,
//!   `spec_eff_cover`). So each node of the facts is in the map of a body
//!   or is checked by `ir_rest` (or `eff_rest`).
//! - **The prune step.** The checker reports on the facts after the prune
//!   step. The validators run on the facts before it. [`ir_same_verdict`]
//!   and [`eff_same_verdict`] compute, for each variable, if the facts have
//!   an error of the spec, on the two sets of facts, and give true only
//!   when the results are the same (`spec_ir_same`, `spec_eff_same`).
//!
//! `proofs/link` includes this file (`proofs/link/src/glue_link.rs`). The
//! theorems there join these checks to the theorems of the validators.

// The Verus code compares lengths in the form that the specs use, and
// returns early in the form that Verus reads.
#![allow(clippy::len_zero, clippy::needless_range_loop, clippy::question_mark)]

use crate::dataflow::propagate;
use crate::eff_refine::EffRefinement;
use crate::flows::{falses, group, FlowFacts};
use crate::flows_linear::linear_violations;
use crate::flows_moves::moves_violations;
use crate::ir_refine::{flags_of, holds_item, succ_rows, FactGraph, Refinement};
use crate::w0301::W0301;
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The gen sets
// ---------------------------------------------------------------------------

/// Each gen set of the facts `f` is the relation `invalidated_at` of the
/// spec on the input relations `w`: node `n` of `f` has `v` in its gen set
/// if and only if `invalidated_at(v, n)`.
pub open spec fn spec_gens_exact(w: crate::w0301::WFacts, f: FactGraph) -> bool {
    &&& f.nodes@.len() == w.nodes
    &&& forall|v: usize, n: int|
        0 <= n < f.nodes@.len() ==> (#[trigger] f.nodes@[n].gen@.contains(v) <==> crate::w0301::s_invalidated_at(
            w,
            v as int,
            n,
        ))
}

/// The flags of `invalidated_at(v, n)` of the spec, for the nodes below `len`.
pub open spec fn spec_wgen_of(w: crate::w0301::WFacts, len: nat, v: usize) -> Seq<bool> {
    Seq::new(len, |n: int| crate::w0301::s_invalidated_at(w, v as int, n))
}

/// The W0301 error of `spec/weft.dl` at node `n`, with `invalidated_at`
/// from the input relations `w`: `uses(v, n)` and `invalid(v, n)`, where
/// `invalid` is the least fixpoint over `cfg_edge` and `rebound_at` of `f`.
pub open spec fn spec_raw_error(w: crate::w0301::WFacts, f: FactGraph, v: usize, n: int) -> bool {
    &&& 0 <= n < f.nodes@.len()
    &&& f.nodes@[n].uses@.contains(v)
    &&& crate::dataflow::spec_in_lfp(crate::ir_refine::spec_fsucc(f), spec_wgen_of(w, f.nodes@.len(), v), crate::ir_refine::spec_fkill_of(f, v), n)
}

/// When the gen sets are exact, the W0301 error of the facts is the W0301
/// error of the spec on the input relations.
pub proof fn lemma_raw_error(w: crate::w0301::WFacts, f: FactGraph, v: usize, n: int)
    requires
        spec_gens_exact(w, f),
    ensures
        spec_raw_error(w, f, v, n) == crate::ir_refine::spec_f_error(f, v, n),
{
    assert forall|m: int| 0 <= m < f.nodes@.len() implies #[trigger] crate::ir_refine::spec_fgen_of(f, v)[m] == spec_wgen_of(
        w,
        f.nodes@.len(),
        v,
    )[m] by {
        assert(f.nodes@[m].gen@.contains(v) == crate::w0301::s_invalidated_at(w, v as int, m));
    }
    assert(crate::ir_refine::spec_fgen_of(f, v) =~= spec_wgen_of(w, f.nodes@.len(), v));
}

/// No rule of `invalidated_at` applies to a variable with no `points_into`.
proof fn lemma_no_points(w: crate::w0301::WFacts, u: int, n: int)
    requires
        forall|x: int| !#[trigger] crate::w0301::s_points_into(w, u, x),
    ensures
        !crate::w0301::s_invalidated_at(w, u, n),
{
}

/// `row` has `x`.
fn row_holds(row: &[usize], x: usize) -> (r: bool)
    ensures
        r == crate::flows::spec_row_has(row@, x as int),
{
    let mut i: usize = 0;
    while i < row.len()
        invariant
            i <= row@.len(),
            forall|j: int| 0 <= j < i ==> row@[j] != x,
        decreases row@.len() - i,
    {
        if row[i] == x {
            return true;
        }
        i += 1;
    }
    false
}

/// The witness `x` of node `n` counts for the reference `v`: by a mutation
/// at a node with no `writes_via(n, v)`, or by a lend or a free.
pub open spec fn spec_counts(w: crate::w0301::WFacts, x: crate::w0301::Witness, n: int, v: int) -> bool {
    (x.mutation is Some && !crate::w0301::s_writes_via(w, n, v)) || x.other is Some
}

/// The gen sets of the spec: row `n` holds each variable `v` with
/// `invalidated_at(v, n)` of `spec/weft.dl` on the facts of `s`.
pub fn gen_rows(s: &W0301) -> (out: Vec<Vec<usize>>)
    requires
        s.inv(),
    ensures
        out@.len() == s.facts.nodes,
        forall|n: int, v: usize|
            0 <= n < s.facts.nodes ==> (#[trigger] out@[n]@.contains(v) <==> crate::w0301::s_invalidated_at(
                s.facts,
                v as int,
                n,
            )),
{
    let ghost w = s.facts;
    let nv = s.facts.vars;
    let nn = s.facts.nodes;
    let np = s.facts.places.len();
    proof {
        assert forall|i: int| 0 <= i < w.points_into@.len() implies crate::flows::spec_key(
            #[trigger] w.points_into@[i],
            false,
        ) < nv && crate::flows::spec_val(w.points_into@[i], false) < np by {
            assert(w.points_into@[i].0 < w.vars && w.points_into@[i].1 < w.places@.len());
        }
        assert forall|i: int| 0 <= i < w.writes_via@.len() implies crate::flows::spec_key(
            #[trigger] w.writes_via@[i],
            true,
        ) < nv && crate::flows::spec_val(w.writes_via@[i], true) < nn by {
            assert(w.writes_via@[i].0 < w.nodes && w.writes_via@[i].1 < w.vars);
        }
    }
    let paths = group(nv, np, s.facts.points_into.as_slice(), false);
    let wvia = group(nv, nn, s.facts.writes_via.as_slice(), true);
    proof {
        assert forall|a: int, x: int| 0 <= a < nv implies (#[trigger] crate::w0301::in_ps(paths@[a]@, x) == crate::w0301::s_points_into(w, a, x)) by {
            assert(crate::flows::spec_row_has(paths@[a]@, x) == crate::flows::spec_has_kv(w.points_into@, false, a, x));
            if crate::w0301::in_ps(paths@[a]@, x) {
                let i = choose|i: int| 0 <= i < paths@[a]@.len() && #[trigger] paths@[a]@[i] as int == x;
                assert(crate::flows::spec_row_has(paths@[a]@, x));
                let k = choose|k: int| 0 <= k < w.points_into@.len() && (#[trigger] w.points_into@[k]).0 as int == a && w.points_into@[k].1 as int == x;
                assert(crate::w0301::rel(w.points_into@, a, x));
            }
            if crate::w0301::s_points_into(w, a, x) {
                let k = choose|k: int| 0 <= k < w.points_into@.len() && (#[trigger] w.points_into@[k]).0 as int == a && w.points_into@[k].1 as int == x;
                assert(crate::flows::spec_has(w.points_into@, a, x));
                assert(crate::flows::spec_row_has(paths@[a]@, x));
                let i = choose|i: int| 0 <= i < paths@[a]@.len() && paths@[a]@[i] as int == x;
                assert(paths@[a]@[i] as int == x);
            }
        }
        assert forall|a: int, b: int| 0 <= a < nv implies (#[trigger] crate::flows::spec_row_has(wvia@[a]@, b) <==> crate::w0301::s_writes_via(w, b, a)) by {
            assert(crate::flows::spec_row_has(wvia@[a]@, b) == crate::flows::spec_has_kv(w.writes_via@, true, a, b));
            if crate::flows::spec_has(w.writes_via@, b, a) {
                let k = choose|k: int| 0 <= k < w.writes_via@.len() && (#[trigger] w.writes_via@[k]).0 as int == b && w.writes_via@[k].1 as int == a;
                assert(crate::w0301::rel(w.writes_via@, b, a));
            }
            if crate::w0301::s_writes_via(w, b, a) {
                let k = choose|k: int| 0 <= k < w.writes_via@.len() && (#[trigger] w.writes_via@[k]).0 as int == b && w.writes_via@[k].1 as int == a;
                assert(crate::flows::spec_has(w.writes_via@, b, a));
            }
        }
    }
    let mut out: Vec<Vec<usize>> = Vec::new();
    let mut i: usize = 0;
    while i < nn
        invariant
            i <= nn,
            out@.len() == i,
            forall|q: int| 0 <= q < i ==> (#[trigger] out@[q]@).len() == 0,
        decreases nn - i,
    {
        out.push(Vec::new());
        i += 1;
    }
    proof {
        assert forall|n: int, u: usize| 0 <= n < nn implies !(#[trigger] out@[n]@.contains(u)) by {
            assert(out@[n]@.len() == 0);
        }
    }
    let mut v: usize = 0;
    while v < nv
        invariant
            s.inv(),
            w == s.facts,
            nv == w.vars,
            nn == w.nodes,
            np == w.places@.len(),
            v <= nv,
            out@.len() == nn,
            paths@.len() == nv,
            wvia@.len() == nv,
            forall|a: int, x: int| 0 <= a < nv ==> (#[trigger] crate::w0301::in_ps(paths@[a]@, x) == crate::w0301::s_points_into(w, a, x)),
            forall|a: int, j: int| 0 <= a < nv && 0 <= j < paths@[a]@.len() ==> #[trigger] paths@[a]@[j] < np,
            forall|a: int, b: int| 0 <= a < nv ==> (#[trigger] crate::flows::spec_row_has(wvia@[a]@, b) <==> crate::w0301::s_writes_via(w, b, a)),
            forall|n: int, u: usize|
                0 <= n < nn ==> (#[trigger] out@[n]@.contains(u) <==> (u < v && crate::w0301::s_invalidated_at(w, u as int, n))),
        decreases nv - v,
    {
        let ps = &paths[v];
        proof {
            assert forall|j: int| 0 <= j < ps@.len() implies #[trigger] ps@[j] < s.facts.places@.len() by {
                assert(paths@[v as int]@[j] < np);
            }
        }
        let mut calls: u64 = 0;
        let ws = s.witnesses(ps.as_slice(), &mut calls);
        let row = &wvia[v];
        let mut k: usize = 0;
        while k < ws.len()
            invariant
                s.inv(),
                w == s.facts,
                nv == w.vars,
                nn == w.nodes,
                v < nv,
                k <= ws@.len(),
                out@.len() == nn,
                row@ == wvia@[v as int]@,
                forall|b: int| (#[trigger] crate::flows::spec_row_has(row@, b) <==> crate::w0301::s_writes_via(w, b, v as int)),
                forall|k2: int| 0 <= k2 < ws@.len() ==> crate::w0301::witness_ok(w, ps@, #[trigger] ws@[k2]),
                forall|n: int, u: usize|
                    0 <= n < nn ==> (#[trigger] out@[n]@.contains(u) <==> ((u < v && crate::w0301::s_invalidated_at(w, u as int, n)) || (u == v
                        && exists|k2: int|
                        0 <= k2 < k && (#[trigger] ws@[k2]).node == n && ((ws@[k2].mutation is Some && !crate::w0301::s_writes_via(
                            w,
                            n,
                            v as int,
                        )) || ws@[k2].other is Some)))),
            decreases ws@.len() - k,
        {
            let x = ws[k];
            proof {
                assert(crate::w0301::witness_ok(w, ps@, ws@[k as int]));
            }
            let here = row_holds(row.as_slice(), x.node);
            let counts = (x.mutation.is_some() && !here) || x.other.is_some();
            let ghost old = out@;
            if counts {
                out[x.node].push(v);
            }
            proof {
                assert forall|n: int, u: usize| 0 <= n < nn implies (#[trigger] out@[n]@.contains(u) <==> ((u < v && crate::w0301::s_invalidated_at(w, u as int, n))
                    || (u == v && exists|k2: int|
                    0 <= k2 < k + 1 && (#[trigger] ws@[k2]).node == n && ((ws@[k2].mutation is Some && !crate::w0301::s_writes_via(
                        w,
                        n,
                        v as int,
                    )) || ws@[k2].other is Some)))) by {
                    let ex_old = exists|k2: int|
                        0 <= k2 < k && (#[trigger] ws@[k2]).node == n && ((ws@[k2].mutation is Some && !crate::w0301::s_writes_via(
                            w,
                            n,
                            v as int,
                        )) || ws@[k2].other is Some);
                    let ex_new = exists|k2: int|
                        0 <= k2 < k + 1 && (#[trigger] ws@[k2]).node == n && ((ws@[k2].mutation is Some && !crate::w0301::s_writes_via(
                            w,
                            n,
                            v as int,
                        )) || ws@[k2].other is Some);
                    let at_k = x.node as int == n && counts;
                    assert(ex_new == (ex_old || at_k)) by {
                        if ex_new {
                            let k2 = choose|k2: int|
                                0 <= k2 < k + 1 && (#[trigger] ws@[k2]).node == n && ((ws@[k2].mutation is Some && !crate::w0301::s_writes_via(
                                    w,
                                    n,
                                    v as int,
                                )) || ws@[k2].other is Some);
                            if k2 < k {
                                assert(ex_old);
                            } else {
                                assert(k2 == k);
                                assert(here == crate::w0301::s_writes_via(w, x.node as int, v as int));
                            }
                        }
                        if ex_old {
                            let k2 = choose|k2: int|
                                0 <= k2 < k && (#[trigger] ws@[k2]).node == n && ((ws@[k2].mutation is Some && !crate::w0301::s_writes_via(
                                    w,
                                    n,
                                    v as int,
                                )) || ws@[k2].other is Some);
                            assert(0 <= k2 < k + 1);
                        }
                        if at_k {
                            assert(here == crate::w0301::s_writes_via(w, x.node as int, v as int));
                            assert(ws@[k as int].node == n);
                        }
                    }
                    if counts && n == x.node as int {
                        assert(out@[n]@ == old[n]@.push(v));
                        if out@[n]@.contains(u) && u != v {
                            let j = choose|j: int| 0 <= j < out@[n]@.len() && out@[n]@[j] == u;
                            assert(j < old[n]@.len());
                            assert(old[n]@[j] == u);
                        }
                        if old[n]@.contains(u) {
                            let j = choose|j: int| 0 <= j < old[n]@.len() && old[n]@[j] == u;
                            assert(out@[n]@[j] == u);
                        }
                        if u == v {
                            assert(out@[n]@[old[n]@.len() as int] == v);
                        }
                    } else {
                        assert(out@[n]@ == old[n]@);
                    }
                }
            }
            k += 1;
        }
        proof {
            assert forall|n: int, u: usize| 0 <= n < nn implies (#[trigger] out@[n]@.contains(u) <==> (u < v + 1 && crate::w0301::s_invalidated_at(w, u as int, n))) by {
                if u == v {
                    crate::w0301::thm_gen_set(*s, v as int, ps@, ws@, n);
                }
            }
        }
        v += 1;
    }
    proof {
        assert forall|n: int, u: usize| 0 <= n < nn implies (#[trigger] out@[n]@.contains(u) <==> crate::w0301::s_invalidated_at(w, u as int, n)) by {
            if u >= nv {
                assert forall|x: int| !#[trigger] crate::w0301::s_points_into(w, u as int, x) by {
                    if crate::w0301::s_points_into(w, u as int, x) {
                        let k = choose|k: int| 0 <= k < w.points_into@.len() && (#[trigger] w.points_into@[k]).0 as int == u as int && w.points_into@[k].1 as int == x;
                        assert(w.points_into@[k].0 < w.vars);
                    }
                }
                lemma_no_points(w, u as int, n);
            }
        }
    }
    out
}

/// The two lists have the same items.
fn same_items(a: &[usize], b: &[usize]) -> (ok: bool)
    ensures
        ok ==> forall|x: usize| a@.contains(x) <==> b@.contains(x),
{
    let mut i: usize = 0;
    while i < a.len()
        invariant
            i <= a@.len(),
            forall|j: int| 0 <= j < i ==> b@.contains(#[trigger] a@[j]),
        decreases a@.len() - i,
    {
        if !holds_item(b, a[i]) {
            return false;
        }
        i += 1;
    }
    let mut j: usize = 0;
    while j < b.len()
        invariant
            j <= b@.len(),
            forall|i2: int| 0 <= i2 < a@.len() ==> b@.contains(#[trigger] a@[i2]),
            forall|k: int| 0 <= k < j ==> a@.contains(#[trigger] b@[k]),
        decreases b@.len() - j,
    {
        if !holds_item(a, b[j]) {
            return false;
        }
        j += 1;
    }
    proof {
        assert forall|x: usize| a@.contains(x) <==> b@.contains(x) by {
            if a@.contains(x) {
                let i2 = choose|i2: int| 0 <= i2 < a@.len() && a@[i2] == x;
                assert(b@.contains(a@[i2]));
            }
            if b@.contains(x) {
                let k = choose|k: int| 0 <= k < b@.len() && b@[k] == x;
                assert(a@.contains(b@[k]));
            }
        }
    }
    true
}

/// The check of the gen sets: true only when each gen set of `f` is the
/// relation `invalidated_at` of the spec on the facts of `s`.
pub fn gens_exact(s: &W0301, f: &FactGraph) -> (ok: bool)
    requires
        s.inv(),
    ensures
        ok ==> spec_gens_exact(s.facts, *f),
{
    let rows = gen_rows(s);
    if f.nodes.len() != rows.len() {
        return false;
    }
    let mut n: usize = 0;
    while n < f.nodes.len()
        invariant
            n <= f.nodes@.len(),
            rows@.len() == f.nodes@.len(),
            rows@.len() == s.facts.nodes,
            forall|m: int, v: usize|
                0 <= m < s.facts.nodes ==> (#[trigger] rows@[m]@.contains(v) <==> crate::w0301::s_invalidated_at(
                    s.facts,
                    v as int,
                    m,
                )),
            forall|m: int, v: usize|
                0 <= m < n ==> (#[trigger] f.nodes@[m].gen@.contains(v) <==> crate::w0301::s_invalidated_at(
                    s.facts,
                    v as int,
                    m,
                )),
        decreases f.nodes@.len() - n,
    {
        if !same_items(f.nodes[n].gen.as_slice(), rows[n].as_slice()) {
            return false;
        }
        proof {
            assert forall|m: int, v: usize| 0 <= m < n + 1 implies (#[trigger] f.nodes@[m].gen@.contains(v) <==> crate::w0301::s_invalidated_at(
                s.facts,
                v as int,
                m,
            )) by {
                if m == n {
                    assert(f.nodes@[m].gen@.contains(v) == rows@[m]@.contains(v));
                }
            }
        }
        n += 1;
    }
    true
}

// ---------------------------------------------------------------------------
// The cover
// ---------------------------------------------------------------------------

/// The map of a body of `rs` has a mirror node for node `n` (borrowing).
pub open spec fn spec_some_maps(rs: Seq<Refinement>, n: int) -> bool {
    exists|k: int| 0 <= k < rs.len() && #[trigger] crate::ir_refine::spec_mapped(rs[k], n)
}

/// `cover` has a flag for each of the `len` nodes, and a node is covered
/// if and only if the map of a body has a mirror node for it (borrowing).
pub open spec fn spec_ir_cover(rs: Seq<Refinement>, len: int, cover: Seq<bool>) -> bool {
    &&& cover.len() == len
    &&& forall|n: int| 0 <= n < len ==> (#[trigger] cover[n] <==> spec_some_maps(rs, n))
}

/// The cover of the maps `rs` of the bodies of a component with `len`
/// nodes (borrowing).
pub fn ir_cover(len: usize, rs: &[Refinement]) -> (cover: Vec<bool>)
    ensures
        spec_ir_cover(rs@, len as int, cover@),
{
    let mut cover = falses(len);
    let mut k: usize = 0;
    while k < rs.len()
        invariant
            k <= rs@.len(),
            cover@.len() == len,
            forall|n: int|
                0 <= n < len ==> (#[trigger] cover@[n] <==> exists|k2: int| 0 <= k2 < k && #[trigger] crate::ir_refine::spec_mapped(rs@[k2], n)),
        decreases rs@.len() - k,
    {
        let r = &rs[k];
        let m = if r.node_of.len() < len {
            r.node_of.len()
        } else {
            len
        };
        let mut x: usize = 0;
        while x < m
            invariant
                k < rs@.len(),
                r == rs@[k as int],
                x <= m,
                m <= len,
                m <= r.node_of@.len(),
                m == len || m == r.node_of@.len(),
                cover@.len() == len,
                forall|n: int|
                    0 <= n < len ==> (#[trigger] cover@[n] <==> ((exists|k2: int| 0 <= k2 < k && #[trigger] crate::ir_refine::spec_mapped(rs@[k2], n))
                        || (n < x && crate::ir_refine::spec_mapped(rs@[k as int], n)))),
            decreases m - x,
        {
            if r.node_of[x].is_some() {
                cover.set(x, true);
            }
            x += 1;
        }
        proof {
            assert forall|n: int| 0 <= n < len implies (#[trigger] cover@[n] <==> exists|k2: int| 0 <= k2 < k + 1 && #[trigger] crate::ir_refine::spec_mapped(rs@[k2], n)) by {
                if exists|k2: int| 0 <= k2 < k + 1 && #[trigger] crate::ir_refine::spec_mapped(rs@[k2], n) {
                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && #[trigger] crate::ir_refine::spec_mapped(rs@[k2], n);
                    if k2 < k {
                        assert(exists|k3: int| 0 <= k3 < k && #[trigger] crate::ir_refine::spec_mapped(rs@[k3], n));
                    }
                }
                if crate::ir_refine::spec_mapped(rs@[k as int], n) {
                    assert(0 <= k < k + 1);
                }
                if exists|k3: int| 0 <= k3 < k && #[trigger] crate::ir_refine::spec_mapped(rs@[k3], n) {
                    let k3 = choose|k3: int| 0 <= k3 < k && #[trigger] crate::ir_refine::spec_mapped(rs@[k3], n);
                    assert(0 <= k3 < k + 1);
                }
            }
        }
        k += 1;
    }
    cover
}

/// The map of a body of `rs` has a chain for node `n` (effects).
pub open spec fn spec_some_eff_maps(rs: Seq<EffRefinement>, n: int) -> bool {
    exists|k: int| 0 <= k < rs.len() && #[trigger] crate::eff_refine::spec_eff_mapped(rs[k], n)
}

/// `cover` has a flag for each of the `len` nodes, and a node is covered
/// if and only if the map of a body has a chain for it (effects).
pub open spec fn spec_eff_cover(rs: Seq<EffRefinement>, len: int, cover: Seq<bool>) -> bool {
    &&& cover.len() == len
    &&& forall|n: int| 0 <= n < len ==> (#[trigger] cover[n] <==> spec_some_eff_maps(rs, n))
}

/// The cover of the maps `rs` of the bodies of a component with `len`
/// nodes (effects).
pub fn eff_cover(len: usize, rs: &[EffRefinement]) -> (cover: Vec<bool>)
    ensures
        spec_eff_cover(rs@, len as int, cover@),
{
    let mut cover = falses(len);
    let mut k: usize = 0;
    while k < rs.len()
        invariant
            k <= rs@.len(),
            cover@.len() == len,
            forall|n: int|
                0 <= n < len ==> (#[trigger] cover@[n] <==> exists|k2: int| 0 <= k2 < k && #[trigger] crate::eff_refine::spec_eff_mapped(rs@[k2], n)),
        decreases rs@.len() - k,
    {
        let r = &rs[k];
        let m = if r.node_of.len() < len {
            r.node_of.len()
        } else {
            len
        };
        let mut x: usize = 0;
        while x < m
            invariant
                k < rs@.len(),
                r == rs@[k as int],
                x <= m,
                m <= len,
                m <= r.node_of@.len(),
                m == len || m == r.node_of@.len(),
                cover@.len() == len,
                forall|n: int|
                    0 <= n < len ==> (#[trigger] cover@[n] <==> ((exists|k2: int| 0 <= k2 < k && #[trigger] crate::eff_refine::spec_eff_mapped(rs@[k2], n))
                        || (n < x && crate::eff_refine::spec_eff_mapped(rs@[k as int], n)))),
            decreases m - x,
        {
            if r.node_of[x].is_some() {
                cover.set(x, true);
            }
            x += 1;
        }
        proof {
            assert forall|n: int| 0 <= n < len implies (#[trigger] cover@[n] <==> exists|k2: int| 0 <= k2 < k + 1 && #[trigger] crate::eff_refine::spec_eff_mapped(rs@[k2], n)) by {
                if exists|k2: int| 0 <= k2 < k + 1 && #[trigger] crate::eff_refine::spec_eff_mapped(rs@[k2], n) {
                    let k2 = choose|k2: int| 0 <= k2 < k + 1 && #[trigger] crate::eff_refine::spec_eff_mapped(rs@[k2], n);
                    if k2 < k {
                        assert(exists|k3: int| 0 <= k3 < k && #[trigger] crate::eff_refine::spec_eff_mapped(rs@[k3], n));
                    }
                }
                if crate::eff_refine::spec_eff_mapped(rs@[k as int], n) {
                    assert(0 <= k < k + 1);
                }
                if exists|k3: int| 0 <= k3 < k && #[trigger] crate::eff_refine::spec_eff_mapped(rs@[k3], n) {
                    let k3 = choose|k3: int| 0 <= k3 < k && #[trigger] crate::eff_refine::spec_eff_mapped(rs@[k3], n);
                    assert(0 <= k3 < k + 1);
                }
            }
        }
        k += 1;
    }
    cover
}

// ---------------------------------------------------------------------------
// The verdicts before and after the prune step
// ---------------------------------------------------------------------------

/// Index `v` has a set flag in `m`.
pub open spec fn spec_marks(m: Seq<bool>, v: int) -> bool {
    0 <= v < m.len() && m[v]
}

/// The two lists of flags set the same indexes.
pub open spec fn spec_same_marks(a: Seq<bool>, b: Seq<bool>) -> bool {
    forall|v: int| #![trigger spec_marks(a, v)] #![trigger spec_marks(b, v)] spec_marks(a, v) == spec_marks(b, v)
}

/// True when the two lists of flags set the same indexes.
pub fn same_marks(a: &[bool], b: &[bool]) -> (ok: bool)
    ensures
        ok == spec_same_marks(a@, b@),
{
    let n = if a.len() < b.len() {
        b.len()
    } else {
        a.len()
    };
    let mut i: usize = 0;
    while i < n
        invariant
            i <= n,
            n == a@.len() || n == b@.len(),
            a@.len() <= n,
            b@.len() <= n,
            forall|v: int| 0 <= v < i ==> #[trigger] spec_marks(a@, v) == spec_marks(b@, v),
        decreases n - i,
    {
        let x = i < a.len() && a[i];
        let y = i < b.len() && b[i];
        if x != y {
            proof {
                assert(spec_marks(a@, i as int) != spec_marks(b@, i as int));
            }
            return false;
        }
        i += 1;
    }
    proof {
        assert forall|v: int| #[trigger] spec_marks(a@, v) == spec_marks(b@, v) by {
            if v >= n as int {
                assert(!spec_marks(a@, v) && !spec_marks(b@, v));
            }
        }
    }
    true
}

/// The facts `f` have a W0301 error of variable `v` at some node.
pub open spec fn spec_ir_any(f: FactGraph, v: usize) -> bool {
    exists|n: int| #[trigger] crate::ir_refine::spec_f_error(f, v, n)
}

/// The facts `a` and `b` have a W0301 error of the same variables.
pub open spec fn spec_ir_same(a: FactGraph, b: FactGraph) -> bool {
    forall|v: usize| #![trigger spec_ir_any(a, v)] #![trigger spec_ir_any(b, v)] spec_ir_any(a, v) == spec_ir_any(b, v)
}

/// With no gen node, no node is in the least fixpoint.
proof fn lemma_no_gen(succ: Seq<Seq<usize>>, gen: Seq<bool>, kill: Seq<bool>, i: int)
    requires
        forall|p: int| 0 <= p < gen.len() ==> !#[trigger] gen[p],
    ensures
        !crate::dataflow::spec_in_lfp(succ, gen, kill, i),
{
    assert(crate::dataflow::spec_closed(succ, gen, kill, Set::<int>::empty()));
    assert(!Set::<int>::empty().contains(i));
}

/// For each variable of the facts `f`, if `f` has a W0301 error of it.
/// `None` when an edge of `f` goes out of the nodes, or a variable has the
/// largest index.
pub fn ir_marks(f: &FactGraph) -> (res: Option<Vec<bool>>)
    ensures
        res matches Some(m) ==> forall|v: usize| #[trigger] spec_marks(m@, v as int) == spec_ir_any(*f, v),
{
    let Some(succ) = succ_rows(f) else {
        return None;
    };
    let n = f.nodes.len();
    // The count of variables: one more than each variable with a use.
    let mut nv: usize = 0;
    let mut x: usize = 0;
    while x < n
        invariant
            n == f.nodes@.len(),
            x <= n,
            forall|x2: int, j: int| 0 <= x2 < x && 0 <= j < f.nodes@[x2].uses@.len() ==> #[trigger] f.nodes@[x2].uses@[j] < nv,
        decreases n - x,
    {
        let uses = &f.nodes[x].uses;
        let mut j: usize = 0;
        while j < uses.len()
            invariant
                n == f.nodes@.len(),
                x < n,
                uses@ == f.nodes@[x as int].uses@,
                j <= uses@.len(),
                forall|x2: int, j2: int| 0 <= x2 < x && 0 <= j2 < f.nodes@[x2].uses@.len() ==> #[trigger] f.nodes@[x2].uses@[j2] < nv,
                forall|j2: int| 0 <= j2 < j ==> #[trigger] uses@[j2] < nv,
            decreases uses@.len() - j,
        {
            if uses[j] >= nv {
                if uses[j] == usize::MAX {
                    return None;
                }
                nv = uses[j] + 1;
            }
            j += 1;
        }
        x += 1;
    }
    // The variables below `nv` with a gen node.
    let mut has_gen = falses(nv);
    let mut x: usize = 0;
    while x < n
        invariant
            n == f.nodes@.len(),
            x <= n,
            has_gen@.len() == nv,
            forall|x2: int, v: usize| 0 <= x2 < x && v < nv && #[trigger] f.nodes@[x2].gen@.contains(v) ==> has_gen@[v as int],
        decreases n - x,
    {
        let gen = &f.nodes[x].gen;
        let mut j: usize = 0;
        while j < gen.len()
            invariant
                n == f.nodes@.len(),
                x < n,
                gen@ == f.nodes@[x as int].gen@,
                j <= gen@.len(),
                has_gen@.len() == nv,
                forall|x2: int, v: usize| 0 <= x2 < x && v < nv && #[trigger] f.nodes@[x2].gen@.contains(v) ==> has_gen@[v as int],
                forall|j2: int| 0 <= j2 < j && #[trigger] gen@[j2] < nv ==> has_gen@[gen@[j2] as int],
            decreases gen@.len() - j,
        {
            if gen[j] < nv {
                has_gen.set(gen[j], true);
            }
            j += 1;
        }
        proof {
            assert forall|x2: int, v: usize| 0 <= x2 < x + 1 && v < nv && #[trigger] f.nodes@[x2].gen@.contains(v) implies has_gen@[v as int] by {
                if x2 == x {
                    let j2 = choose|j2: int| 0 <= j2 < gen@.len() && gen@[j2] == v;
                    assert(gen@[j2] < nv);
                }
            }
        }
        x += 1;
    }
    let mut out: Vec<bool> = Vec::new();
    let mut v: usize = 0;
    while v < nv
        invariant
            n == f.nodes@.len(),
            v <= nv,
            out@.len() == v,
            has_gen@.len() == nv,
            succ@.len() == n,
            Seq::new(succ@.len() as nat, |i: int| succ@[i]@) == crate::ir_refine::spec_fsucc(*f),
            forall|p: int, j: int| 0 <= p < succ@.len() && 0 <= j < succ@[p]@.len() ==> (#[trigger] succ@[p]@[j]) < succ@.len(),
            forall|x2: int, v2: usize| 0 <= x2 < n && v2 < nv && #[trigger] f.nodes@[x2].gen@.contains(v2) ==> has_gen@[v2 as int],
            forall|v2: int| 0 <= v2 < v ==> #[trigger] out@[v2] == spec_ir_any(*f, v2 as usize),
        decreases nv - v,
    {
        let bad = if has_gen[v] {
            let gen = flags_of(f, v, false);
            let kill = flags_of(f, v, true);
            let sl = succ.as_slice();
            let ghost sv = crate::dataflow::spec_view(sl);
            proof {
                assert(sv =~= crate::ir_refine::spec_fsucc(*f));
            }
            let o = propagate(sl, gen.as_slice(), kill.as_slice());
            let mut b = false;
            let mut y: usize = 0;
            while y < n
                invariant
                    n == f.nodes@.len(),
                    y <= n,
                    o@.len() == n,
                    gen@ == crate::ir_refine::spec_fgen_of(*f, v),
                    kill@ == crate::ir_refine::spec_fkill_of(*f, v),
                    Seq::new(succ@.len() as nat, |i: int| succ@[i]@) == crate::ir_refine::spec_fsucc(*f),
                    sv == crate::ir_refine::spec_fsucc(*f),
                    forall|i: int| 0 <= i < n ==> #[trigger] o@[i] == crate::dataflow::spec_in_lfp(sv, gen@, kill@, i),
                    b == exists|y2: int| 0 <= y2 < y && #[trigger] crate::ir_refine::spec_f_error(*f, v, y2),
                decreases n - y,
            {
                if !b && o[y] && holds_item(f.nodes[y].uses.as_slice(), v) {
                    b = true;
                }
                proof {
                    if exists|y2: int| 0 <= y2 < y + 1 && #[trigger] crate::ir_refine::spec_f_error(*f, v, y2) {
                        let y2 = choose|y2: int| 0 <= y2 < y + 1 && #[trigger] crate::ir_refine::spec_f_error(*f, v, y2);
                        if y2 < y {
                            assert(exists|y3: int| 0 <= y3 < y && #[trigger] crate::ir_refine::spec_f_error(*f, v, y3));
                        }
                    }
                    if crate::ir_refine::spec_f_error(*f, v, y as int) {
                        assert(0 <= y < y + 1);
                    }
                    if exists|y3: int| 0 <= y3 < y && #[trigger] crate::ir_refine::spec_f_error(*f, v, y3) {
                        let y3 = choose|y3: int| 0 <= y3 < y && #[trigger] crate::ir_refine::spec_f_error(*f, v, y3);
                        assert(0 <= y3 < y + 1);
                    }
                }
                y += 1;
            }
            proof {
                if spec_ir_any(*f, v) {
                    let y2 = choose|y2: int| #[trigger] crate::ir_refine::spec_f_error(*f, v, y2);
                    assert(0 <= y2 < n);
                }
            }
            b
        } else {
            proof {
                assert forall|p: int| 0 <= p < crate::ir_refine::spec_fgen_of(*f, v).len() implies !#[trigger] crate::ir_refine::spec_fgen_of(*f, v)[p] by {
                    if f.nodes@[p].gen@.contains(v) {
                        assert(has_gen@[v as int]);
                    }
                }
                assert forall|y2: int| !#[trigger] crate::ir_refine::spec_f_error(*f, v, y2) by {
                    lemma_no_gen(crate::ir_refine::spec_fsucc(*f), crate::ir_refine::spec_fgen_of(*f, v), crate::ir_refine::spec_fkill_of(*f, v), y2);
                }
            }
            false
        };
        out.push(bad);
        v += 1;
    }
    proof {
        assert forall|v2: usize| #[trigger] spec_marks(out@, v2 as int) == spec_ir_any(*f, v2) by {
            if v2 >= nv {
                assert forall|y2: int| !#[trigger] crate::ir_refine::spec_f_error(*f, v2, y2) by {
                    if crate::ir_refine::spec_f_error(*f, v2, y2) {
                        let j = choose|j: int| 0 <= j < f.nodes@[y2].uses@.len() && f.nodes@[y2].uses@[j] == v2;
                        assert(f.nodes@[y2].uses@[j] < nv);
                    }
                }
            } else {
                assert(out@[v2 as int] == spec_ir_any(*f, v2));
            }
        }
    }
    Some(out)
}

/// The check of the prune step for W0301: true only when the facts `a`
/// (before the prune step) and `b` (after it) have a W0301 error of the
/// same variables.
pub fn ir_same_verdict(a: &FactGraph, b: &FactGraph) -> (ok: bool)
    ensures
        ok ==> spec_ir_same(*a, *b),
{
    let (Some(x), Some(y)) = (ir_marks(a), ir_marks(b)) else {
        return false;
    };
    let ok = same_marks(x.as_slice(), y.as_slice());
    proof {
        if ok {
            assert forall|v: usize| #![trigger spec_ir_any(*a, v)] #![trigger spec_ir_any(*b, v)] spec_ir_any(*a, v) == spec_ir_any(*b, v) by {
                assert(spec_marks(x@, v as int) == spec_ir_any(*a, v));
                assert(spec_marks(y@, v as int) == spec_ir_any(*b, v));
                assert(spec_marks(x@, v as int) == spec_marks(y@, v as int));
            }
        }
    }
    ok
}

/// The flags of the first values of the pairs of `r`: index `v` is set if
/// and only if `r` has a pair `(v, _)`. `None` if a value is the largest
/// index.
pub fn firsts(r: &[(usize, usize)]) -> (res: Option<Vec<bool>>)
    ensures
        res matches Some(m) ==> forall|v: int| #[trigger] spec_marks(m@, v) == exists|p: int| #[trigger] crate::flows::spec_has(r@, v, p),
{
    let mut nv: usize = 0;
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            forall|j: int| 0 <= j < i ==> (#[trigger] r@[j]).0 < nv,
        decreases r@.len() - i,
    {
        if r[i].0 >= nv {
            if r[i].0 == usize::MAX {
                return None;
            }
            nv = r[i].0 + 1;
        }
        i += 1;
    }
    let mut m = falses(nv);
    let mut i: usize = 0;
    while i < r.len()
        invariant
            i <= r@.len(),
            m@.len() == nv,
            forall|j: int| 0 <= j < r@.len() ==> (#[trigger] r@[j]).0 < nv,
            forall|v: int| 0 <= v < nv ==> (#[trigger] m@[v] <==> exists|j: int| 0 <= j < i && (#[trigger] r@[j]).0 as int == v),
        decreases r@.len() - i,
    {
        let ghost old = m@;
        m.set(r[i].0, true);
        proof {
            assert forall|v: int| 0 <= v < nv implies (#[trigger] m@[v] <==> exists|j: int| 0 <= j < i + 1 && (#[trigger] r@[j]).0 as int == v) by {
                if v == r@[i as int].0 as int {
                    assert(m@[v]);
                    assert(r@[i as int].0 as int == v);
                } else {
                    assert(m@[v] == old[v]);
                    if exists|j: int| 0 <= j < i + 1 && (#[trigger] r@[j]).0 as int == v {
                        let j = choose|j: int| 0 <= j < i + 1 && (#[trigger] r@[j]).0 as int == v;
                        assert(j < i);
                    }
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|v: int| #[trigger] spec_marks(m@, v) == exists|p: int| #[trigger] crate::flows::spec_has(r@, v, p) by {
            if exists|p: int| #[trigger] crate::flows::spec_has(r@, v, p) {
                let p = choose|p: int| #[trigger] crate::flows::spec_has(r@, v, p);
                let j = choose|j: int| 0 <= j < r@.len() && (#[trigger] r@[j]).0 as int == v && r@[j].1 as int == p;
                assert(r@[j].0 < nv);
                assert(m@[v]);
            }
            if spec_marks(m@, v) {
                let j = choose|j: int| 0 <= j < r@.len() && (#[trigger] r@[j]).0 as int == v;
                assert(crate::flows::spec_has(r@, v, r@[j].1 as int));
            }
        }
    }
    Some(m)
}

/// The facts `f` have an `unconsumed` fact of `v` at some node.
pub open spec fn spec_unc_any(f: &FlowFacts, v: int) -> bool {
    exists|n: int| #[trigger] crate::flows_linear::spec_unconsumed(f, v, n)
}

/// The facts `f` have an `overwritten` fact of `v` at some node.
pub open spec fn spec_ovw_any(f: &FlowFacts, v: int) -> bool {
    exists|n: int| #[trigger] crate::flows_linear::spec_overwritten(f, v, n)
}

/// The facts `f` have an `abort_unhandled` fact of `v` at some node.
pub open spec fn spec_abt_any(f: &FlowFacts, v: int) -> bool {
    exists|n: int| #[trigger] crate::flows_linear::spec_abort_unhandled(f, v, n)
}

/// The facts `f` have a `use_after_move` fact of `v` at some node.
pub open spec fn spec_uam_any(f: &FlowFacts, v: int) -> bool {
    exists|n: int| #[trigger] crate::flows_moves::spec_use_after_move(f, v, n)
}

/// The facts `f` have a `live_across_multi` fact of `v` at some node.
pub open spec fn spec_lam_any(f: &FlowFacts, v: int) -> bool {
    exists|n: int| #[trigger] crate::flows_multi::spec_live_across_multi(f, v, n)
}

/// The facts `a` and `b` have an `unconsumed`, `overwritten`,
/// `abort_unhandled`, `use_after_move` and `live_across_multi` fact of the
/// same variables.
pub open spec fn spec_eff_same(a: &FlowFacts, b: &FlowFacts) -> bool {
    &&& forall|v: int| #![trigger spec_unc_any(a, v)] #![trigger spec_unc_any(b, v)] spec_unc_any(a, v) == spec_unc_any(b, v)
    &&& forall|v: int| #![trigger spec_ovw_any(a, v)] #![trigger spec_ovw_any(b, v)] spec_ovw_any(a, v) == spec_ovw_any(b, v)
    &&& forall|v: int| #![trigger spec_abt_any(a, v)] #![trigger spec_abt_any(b, v)] spec_abt_any(a, v) == spec_abt_any(b, v)
    &&& forall|v: int| #![trigger spec_uam_any(a, v)] #![trigger spec_uam_any(b, v)] spec_uam_any(a, v) == spec_uam_any(b, v)
    &&& forall|v: int| #![trigger spec_lam_any(a, v)] #![trigger spec_lam_any(b, v)] spec_lam_any(a, v) == spec_lam_any(b, v)
}

/// The list `r` has a pair `(v, _)`.
pub open spec fn spec_first_in(r: Seq<(usize, usize)>, v: int) -> bool {
    exists|p: int| #[trigger] crate::flows::spec_has(r, v, p)
}

/// True when the lists `x` and `y` have pairs of the same first values.
fn same_firsts(x: &[(usize, usize)], y: &[(usize, usize)]) -> (ok: bool)
    ensures
        ok ==> forall|v: int| #![trigger spec_first_in(x@, v)] #![trigger spec_first_in(y@, v)] spec_first_in(x@, v) == spec_first_in(y@, v),
{
    let (Some(a), Some(b)) = (firsts(x), firsts(y)) else {
        return false;
    };
    let ok = same_marks(a.as_slice(), b.as_slice());
    proof {
        if ok {
            assert forall|v: int| #![trigger spec_first_in(x@, v)] #![trigger spec_first_in(y@, v)] spec_first_in(x@, v) == spec_first_in(y@, v) by {
                assert(spec_marks(a@, v) == spec_marks(b@, v));
            }
        }
    }
    ok
}

/// The check of the prune step for the effects rules.
///
/// True only when the facts mirrors `a` (before the prune step) and `b`
/// (after it) have an `unconsumed`, `overwritten`, `abort_unhandled`,
/// `use_after_move` and `live_across_multi` fact of the same variables.
pub fn eff_same_verdict(a: &FlowFacts, b: &FlowFacts) -> (ok: bool)
    requires
        crate::flows::spec_flow_wf(a),
        crate::flows::spec_flow_wf(b),
    ensures
        ok ==> spec_eff_same(a, b),
{
    let la = linear_violations(a);
    let lb = linear_violations(b);
    let ma = moves_violations(a, &[]);
    let mb = moves_violations(b, &[]);
    let unc = same_firsts(la.unconsumed.as_slice(), lb.unconsumed.as_slice());
    let ovw = same_firsts(la.overwritten.as_slice(), lb.overwritten.as_slice());
    let abt = same_firsts(la.abort_unhandled.as_slice(), lb.abort_unhandled.as_slice());
    let uam = same_firsts(ma.use_after_move.as_slice(), mb.use_after_move.as_slice());
    let xa = crate::flows_multi::multi_violations(a);
    let xb = crate::flows_multi::multi_violations(b);
    let lam = same_firsts(xa.as_slice(), xb.as_slice());
    let ok = unc && ovw && abt && uam && lam;
    proof {
        if ok {
            assert forall|v: int| #![trigger spec_unc_any(a, v)] #![trigger spec_unc_any(b, v)] spec_unc_any(a, v) == spec_unc_any(b, v) by {
                if spec_unc_any(a, v) {
                    let n = choose|n: int| #[trigger] crate::flows_linear::spec_unconsumed(a, v, n);
                    assert(crate::flows::spec_has(la.unconsumed@, v, n));
                    assert(spec_first_in(la.unconsumed@, v));
                    assert(spec_first_in(lb.unconsumed@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(lb.unconsumed@, v, p);
                    assert(crate::flows_linear::spec_unconsumed(b, v, p));
                }
                if spec_unc_any(b, v) {
                    let n = choose|n: int| #[trigger] crate::flows_linear::spec_unconsumed(b, v, n);
                    assert(crate::flows::spec_has(lb.unconsumed@, v, n));
                    assert(spec_first_in(lb.unconsumed@, v));
                    assert(spec_first_in(la.unconsumed@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(la.unconsumed@, v, p);
                    assert(crate::flows_linear::spec_unconsumed(a, v, p));
                }
            }
            assert forall|v: int| #![trigger spec_ovw_any(a, v)] #![trigger spec_ovw_any(b, v)] spec_ovw_any(a, v) == spec_ovw_any(b, v) by {
                if spec_ovw_any(a, v) {
                    let n = choose|n: int| #[trigger] crate::flows_linear::spec_overwritten(a, v, n);
                    assert(crate::flows::spec_has(la.overwritten@, v, n));
                    assert(spec_first_in(la.overwritten@, v));
                    assert(spec_first_in(lb.overwritten@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(lb.overwritten@, v, p);
                    assert(crate::flows_linear::spec_overwritten(b, v, p));
                }
                if spec_ovw_any(b, v) {
                    let n = choose|n: int| #[trigger] crate::flows_linear::spec_overwritten(b, v, n);
                    assert(crate::flows::spec_has(lb.overwritten@, v, n));
                    assert(spec_first_in(lb.overwritten@, v));
                    assert(spec_first_in(la.overwritten@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(la.overwritten@, v, p);
                    assert(crate::flows_linear::spec_overwritten(a, v, p));
                }
            }
            assert forall|v: int| #![trigger spec_abt_any(a, v)] #![trigger spec_abt_any(b, v)] spec_abt_any(a, v) == spec_abt_any(b, v) by {
                if spec_abt_any(a, v) {
                    let n = choose|n: int| #[trigger] crate::flows_linear::spec_abort_unhandled(a, v, n);
                    assert(crate::flows::spec_has(la.abort_unhandled@, v, n));
                    assert(spec_first_in(la.abort_unhandled@, v));
                    assert(spec_first_in(lb.abort_unhandled@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(lb.abort_unhandled@, v, p);
                    assert(crate::flows_linear::spec_abort_unhandled(b, v, p));
                }
                if spec_abt_any(b, v) {
                    let n = choose|n: int| #[trigger] crate::flows_linear::spec_abort_unhandled(b, v, n);
                    assert(crate::flows::spec_has(lb.abort_unhandled@, v, n));
                    assert(spec_first_in(lb.abort_unhandled@, v));
                    assert(spec_first_in(la.abort_unhandled@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(la.abort_unhandled@, v, p);
                    assert(crate::flows_linear::spec_abort_unhandled(a, v, p));
                }
            }
            assert forall|v: int| #![trigger spec_uam_any(a, v)] #![trigger spec_uam_any(b, v)] spec_uam_any(a, v) == spec_uam_any(b, v) by {
                if spec_uam_any(a, v) {
                    let n = choose|n: int| #[trigger] crate::flows_moves::spec_use_after_move(a, v, n);
                    assert(crate::flows::spec_has(ma.use_after_move@, v, n));
                    assert(spec_first_in(ma.use_after_move@, v));
                    assert(spec_first_in(mb.use_after_move@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(mb.use_after_move@, v, p);
                    assert(crate::flows_moves::spec_use_after_move(b, v, p));
                }
                if spec_uam_any(b, v) {
                    let n = choose|n: int| #[trigger] crate::flows_moves::spec_use_after_move(b, v, n);
                    assert(crate::flows::spec_has(mb.use_after_move@, v, n));
                    assert(spec_first_in(mb.use_after_move@, v));
                    assert(spec_first_in(ma.use_after_move@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(ma.use_after_move@, v, p);
                    assert(crate::flows_moves::spec_use_after_move(a, v, p));
                }
            }
            assert forall|v: int| #![trigger spec_lam_any(a, v)] #![trigger spec_lam_any(b, v)] spec_lam_any(a, v) == spec_lam_any(b, v) by {
                if spec_lam_any(a, v) {
                    let n = choose|n: int| #[trigger] crate::flows_multi::spec_live_across_multi(a, v, n);
                    assert(crate::flows::spec_has(xa@, v, n));
                    assert(spec_first_in(xa@, v));
                    assert(spec_first_in(xb@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(xb@, v, p);
                    assert(crate::flows_multi::spec_live_across_multi(b, v, p));
                }
                if spec_lam_any(b, v) {
                    let n = choose|n: int| #[trigger] crate::flows_multi::spec_live_across_multi(b, v, n);
                    assert(crate::flows::spec_has(xb@, v, n));
                    assert(spec_first_in(xb@, v));
                    assert(spec_first_in(xa@, v));
                    let p = choose|p: int| #[trigger] crate::flows::spec_has(xa@, v, p);
                    assert(crate::flows_multi::spec_live_across_multi(a, v, p));
                }
            }
        }
    }
    ok
}

} // verus!
