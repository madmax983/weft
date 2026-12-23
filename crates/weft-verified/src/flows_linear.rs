//! W0601 and W0602: the linear values of `spec/weft.dl`, as verified code.
//!
//! The spec rules:
//!
//! ```text
//! ends_linear(V, P)     :- moved_at(V, P), !rest_linear(V, P).
//! live_linear(V, Q)     :- linear(V), rebound_at(V, P), !empty_at(V, P), cfg_edge(P, Q).
//! live_linear(V, Q)     :- linear(V), overwrites(V, P), cfg_edge(P, Q).
//! live_linear(V, Q)     :- live_linear(V, P), cfg_edge(P, Q), !ends_linear(V, P), !unwound_at(V, P).
//! unconsumed(V, P)      :- live_linear(V, P), scope_end(V, P).
//! overwritten(V, P)     :- live_linear(V, P), rebound_at(V, P).
//! overwritten(V, P)     :- live_linear(V, P), overwrites(V, P), !renews_at(V, P).
//! abort_unhandled(V, P) :- live_linear(V, P), may_abort(P), !ends_linear(V, P), !unwound_at(V, P),
//!                          !has_on_abort(V), !spared_at(V, P).
//! abort_unhandled(V, P) :- spawned_at(T, P), moved_at(V, P), linear(V), !has_on_abort(V),
//!                          captures(T, X), linear(X), !has_on_abort(X).
//! ```
//!
//! `spec_live_linear` is the least set of nodes that is closed under the
//! three rules of `live_linear` for one variable. [`linear_violations`]
//! gives exactly the pairs of `spec_unconsumed`, `spec_overwritten` and
//! `spec_abort_unhandled`. It runs one verified propagation (`propagate`)
//! for each linear variable that gets a value.
//!
//! `proofs/link` includes this file. `cargo xtask verify` verifies it.

use crate::dataflow::propagate;
use crate::flows::{
    adjacency, falses, group, mark, mask_of, minus, push_hits, push_mask, FlowFacts,
};
use vstd::prelude::*;

verus! {

/// `linear(V)`.
pub open spec fn spec_linear(f: &FlowFacts, v: int) -> bool {
    crate::flows::spec_flag(f.linear@, v)
}

/// `has_on_abort(V)`.
pub open spec fn spec_has_on_abort(f: &FlowFacts, v: int) -> bool {
    crate::flows::spec_flag(f.has_on_abort@, v)
}

/// `ends_linear(V, P)`.
pub open spec fn spec_ends_linear(f: &FlowFacts, v: int, p: int) -> bool {
    crate::flows::spec_moved_at(f, v, p) && !crate::flows::spec_has(f.rest_linear@, v, p)
}

/// The set `s` is closed under the three rules of `live_linear(V, _)`.
pub open spec fn spec_live_linear_closed(f: &FlowFacts, v: int, s: Set<int>) -> bool {
    &&& forall|p: int, q: int|
        spec_linear(f, v) && crate::flows::spec_rebound_at(f, v, p) && !crate::flows::spec_has(f.empty_at@, v, p)
            && #[trigger] crate::flows::spec_cfg_edge(f, p, q) ==> s.contains(q)
    &&& forall|p: int, q: int|
        spec_linear(f, v) && crate::flows::spec_has(f.overwrites@, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)
            ==> s.contains(q)
    &&& forall|p: int, q: int|
        s.contains(p) && !spec_ends_linear(f, v, p) && !crate::flows::spec_has(f.unwound_at@, v, p)
            && #[trigger] crate::flows::spec_cfg_edge(f, p, q) ==> s.contains(q)
}

/// `live_linear(V, Q)`: `q` is in each set that is closed under the rules.
pub open spec fn spec_live_linear(f: &FlowFacts, v: int, q: int) -> bool {
    forall|s: Set<int>| #[trigger] spec_live_linear_closed(f, v, s) ==> s.contains(q)
}

/// `unconsumed(V, P)` (W0601).
pub open spec fn spec_unconsumed(f: &FlowFacts, v: int, p: int) -> bool {
    spec_live_linear(f, v, p) && crate::flows::spec_has(f.scope_end@, v, p)
}

/// The second rule of `overwritten(V, P)`: an overwrite that is not a
/// node of `renews_at`. Such a node consumes the value that it finds first
/// (ADR 0026).
pub open spec fn spec_overwrite_at(f: &FlowFacts, v: int, p: int) -> bool {
    crate::flows::spec_has(f.overwrites@, v, p) && !crate::flows::spec_has(f.renews_at@, v, p)
}

/// `overwritten(V, P)` (W0601).
pub open spec fn spec_overwritten(f: &FlowFacts, v: int, p: int) -> bool {
    spec_live_linear(f, v, p) && (crate::flows::spec_rebound_at(f, v, p) || spec_overwrite_at(f, v, p))
}

/// The first rule of `abort_unhandled(V, P)`: a live value at an abort.
pub open spec fn spec_abort_live(f: &FlowFacts, v: int, p: int) -> bool {
    &&& spec_live_linear(f, v, p)
    &&& crate::flows::spec_flag(f.may_abort@, p)
    &&& !spec_ends_linear(f, v, p)
    &&& !crate::flows::spec_has(f.unwound_at@, v, p)
    &&& !spec_has_on_abort(f, v)
    &&& !crate::flows::spec_spared_at(f, v, p)
}

/// Task `t` captures a linear variable with no `on abort`.
pub open spec fn spec_linear_task(f: &FlowFacts, t: int) -> bool {
    exists|x: int|
        #[trigger] crate::flows::spec_has(f.captures@, t, x) && spec_linear(f, x) && !spec_has_on_abort(f, x)
}

/// Node `p` starts a task of `spec_linear_task`.
pub open spec fn spec_starts_linear_task(f: &FlowFacts, p: int) -> bool {
    exists|t: int| #[trigger] crate::flows::spec_has(f.spawned_at@, t, p) && spec_linear_task(f, t)
}

/// The second rule of `abort_unhandled(V, P)`: a linear value moves into a
/// task where it starts. The existentials `T` and `X` are in
/// `spec_starts_linear_task`.
pub open spec fn spec_abort_task(f: &FlowFacts, v: int, p: int) -> bool {
    &&& spec_starts_linear_task(f, p)
    &&& crate::flows::spec_moved_at(f, v, p)
    &&& spec_linear(f, v)
    &&& !spec_has_on_abort(f, v)
}

/// `abort_unhandled(V, P)` (W0602).
pub open spec fn spec_abort_unhandled(f: &FlowFacts, v: int, p: int) -> bool {
    spec_abort_live(f, v, p) || spec_abort_task(f, v, p)
}

/// The violations of W0601 and W0602, as `(V, P)` pairs. A pair can come
/// more than once.
#[derive(Debug)]
pub struct LinearOut {
    /// `unconsumed(V, P)`.
    pub unconsumed: Vec<(usize, usize)>,
    /// `overwritten(V, P)`.
    pub overwritten: Vec<(usize, usize)>,
    /// `abort_unhandled(V, P)`.
    pub abort_unhandled: Vec<(usize, usize)>,
}

/// With no gen node, `live_linear(V, _)` is empty: the empty set is closed.
pub proof fn lemma_no_live(f: &FlowFacts, v: int)
    requires
        !spec_linear(f, v) || (forall|p: int|
            !#[trigger] crate::flows::spec_rebound_at(f, v, p) && !crate::flows::spec_has(f.overwrites@, v, p)),
    ensures
        forall|q: int| !spec_live_linear(f, v, q),
{
    let e = Set::<int>::empty();
    assert forall|p: int, q: int|
        spec_linear(f, v) && crate::flows::spec_rebound_at(f, v, p) && !crate::flows::spec_has(f.empty_at@, v, p)
            && #[trigger] crate::flows::spec_cfg_edge(f, p, q) implies e.contains(q) by {
        assert(!crate::flows::spec_rebound_at(f, v, p));
    }
    assert forall|p: int, q: int|
        spec_linear(f, v) && crate::flows::spec_has(f.overwrites@, v, p) && #[trigger] crate::flows::spec_cfg_edge(f, p, q)
            implies e.contains(q) by {
        assert(!crate::flows::spec_has(f.overwrites@, v, p));
    }
    assert(spec_live_linear_closed(f, v, e));
}

/// The propagation with these gen and kill nodes gives `live_linear(V, _)`:
/// the closed sets of the two are the same.
pub proof fn lemma_live_linear(
    f: &FlowFacts,
    sv: Seq<Seq<usize>>,
    gen: Seq<bool>,
    kill: Seq<bool>,
    v: int,
)
    requires
        crate::flows::spec_flow_wf(f),
        sv.len() == f.nodes,
        gen.len() == f.nodes,
        kill.len() == f.nodes,
        forall|p: int, q: int| #[trigger]
            crate::dataflow::spec_edge(sv, p, q) == (0 <= p < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
        forall|p: int|
            0 <= p < f.nodes ==> #[trigger] gen[p] == (spec_linear(f, v) && ((crate::flows::spec_rebound_at(
                f,
                v,
                p,
            ) && !crate::flows::spec_has(f.empty_at@, v, p)) || crate::flows::spec_has(f.overwrites@, v, p))),
        forall|p: int|
            0 <= p < f.nodes ==> #[trigger] kill[p] == (spec_ends_linear(f, v, p) || crate::flows::spec_has(
                f.unwound_at@,
                v,
                p,
            )),
    ensures
        forall|q: int| #[trigger] crate::dataflow::spec_in_lfp(sv, gen, kill, q) == spec_live_linear(f, v, q),
{
    assert forall|s: Set<int>| #[trigger]
        crate::dataflow::spec_closed(sv, gen, kill, s) == spec_live_linear_closed(f, v, s) by {
        if crate::dataflow::spec_closed(sv, gen, kill, s) {
            assert forall|p: int, q: int|
                spec_linear(f, v) && crate::flows::spec_rebound_at(f, v, p) && !crate::flows::spec_has(f.empty_at@, v, p)
                    && #[trigger] crate::flows::spec_cfg_edge(f, p, q) implies s.contains(q) by {
                let i = choose|i: int|
                    0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                        && f.cfg_edge@[i].1 as int == q;
                assert(crate::dataflow::spec_edge(sv, p, q));
                assert(gen[p]);
            }
            assert forall|p: int, q: int|
                spec_linear(f, v) && crate::flows::spec_has(f.overwrites@, v, p) && #[trigger] crate::flows::spec_cfg_edge(
                    f,
                    p,
                    q,
                ) implies s.contains(q) by {
                let i = choose|i: int|
                    0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                        && f.cfg_edge@[i].1 as int == q;
                assert(crate::dataflow::spec_edge(sv, p, q));
                assert(gen[p]);
            }
            assert forall|p: int, q: int|
                s.contains(p) && !spec_ends_linear(f, v, p) && !crate::flows::spec_has(f.unwound_at@, v, p)
                    && #[trigger] crate::flows::spec_cfg_edge(f, p, q) implies s.contains(q) by {
                let i = choose|i: int|
                    0 <= i < f.cfg_edge@.len() && (#[trigger] f.cfg_edge@[i]).0 as int == p
                        && f.cfg_edge@[i].1 as int == q;
                assert(crate::dataflow::spec_edge(sv, p, q));
                assert(!kill[p]);
            }
        }
        if spec_live_linear_closed(f, v, s) {
            assert forall|p: int, q: int|
                0 <= p < gen.len() && gen[p] && #[trigger] crate::dataflow::spec_edge(sv, p, q) implies s.contains(
                q,
            ) by {
                assert(crate::flows::spec_cfg_edge(f, p, q));
            }
            assert forall|p: int, q: int|
                0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(sv, p, q)
                    implies s.contains(q) by {
                assert(crate::flows::spec_cfg_edge(f, p, q));
            }
        }
    }
    assert forall|q: int| #[trigger] crate::dataflow::spec_in_lfp(sv, gen, kill, q) == spec_live_linear(f, v, q) by {
        if crate::dataflow::spec_in_lfp(sv, gen, kill, q) {
            assert forall|s: Set<int>| #[trigger] spec_live_linear_closed(f, v, s) implies s.contains(
                q,
            ) by {
                assert(crate::dataflow::spec_closed(sv, gen, kill, s));
            }
        }
        if spec_live_linear(f, v, q) {
            assert forall|s: Set<int>| #[trigger] crate::dataflow::spec_closed(sv, gen, kill, s) implies s.contains(
                q,
            ) by {
                assert(spec_live_linear_closed(f, v, s));
            }
        }
    }
}

/// The rows of a relation, grouped by variable.
pub open spec fn spec_rows_of(
    f: &FlowFacts,
    rows: Seq<Vec<usize>>,
    r: Seq<(usize, usize)>,
) -> bool {
    &&& rows.len() == f.vars
    &&& forall|a: int, b: int|
        0 <= a < f.vars ==> (#[trigger] crate::flows::spec_row_has(rows[a]@, b) <==> crate::flows::spec_has(r, a, b))
    &&& forall|a: int, j: int|
        0 <= a < f.vars && 0 <= j < rows[a]@.len() ==> #[trigger] rows[a]@[j] < f.nodes
}

/// Groups a `(V, P)` relation by variable.
pub fn rows_of(f: &FlowFacts, r: &Vec<(usize, usize)>) -> (rows: Vec<Vec<usize>>)
    requires
        crate::flows::spec_pairs_in(r@, f.vars as int, f.nodes as int),
    ensures
        spec_rows_of(f, rows@, r@),
{
    let rows = group(f.vars, f.nodes, r.as_slice(), false);
    assert forall|a: int, b: int| 0 <= a < f.vars implies (#[trigger] crate::flows::spec_row_has(rows@[a]@, b)
        <==> crate::flows::spec_has(r@, a, b)) by {
        assert(crate::flows::spec_has_kv(r@, false, a, b) == crate::flows::spec_has(r@, a, b));
    }
    rows
}

/// The violations of W0601 and W0602: exactly the pairs of
/// `spec_unconsumed`, `spec_overwritten` and `spec_abort_unhandled`.
// Verus removes the proof blocks, so the branches can end the same.
#[allow(clippy::branches_sharing_code)]
pub fn linear_violations(f: &FlowFacts) -> (r: LinearOut)
    requires
        crate::flows::spec_flow_wf(f),
    ensures
        forall|v: int, p: int| #[trigger]
            crate::flows::spec_has(r.unconsumed@, v, p) == spec_unconsumed(f, v, p),
        forall|v: int, p: int| #[trigger]
            crate::flows::spec_has(r.overwritten@, v, p) == spec_overwritten(f, v, p),
        forall|v: int, p: int| #[trigger]
            crate::flows::spec_has(r.abort_unhandled@, v, p) == spec_abort_unhandled(f, v, p),
{
    let n = f.nodes;
    let nv = f.vars;
    let (succ, _pred) = adjacency(f);
    let sl = succ.as_slice();
    let ghost sv = crate::dataflow::spec_view(sl);
    proof {
        assert(sv =~= Seq::new(succ@.len(), |i: int| succ@[i]@));
    }
    let rb = rows_of(f, &f.rebound_at);
    let ow = rows_of(f, &f.overwrites);
    let em = rows_of(f, &f.empty_at);
    let mv = rows_of(f, &f.moved_at);
    let rs = rows_of(f, &f.rest_linear);
    let uw = rows_of(f, &f.unwound_at);
    let se = rows_of(f, &f.scope_end);
    let sp = rows_of(f, &f.spared_at);
    // The overwrites of the second rule of `overwritten`.
    let og = minus(&f.overwrites, &f.renews_at);
    let oh = rows_of(f, &og);
    let mut unc: Vec<(usize, usize)> = Vec::new();
    let mut ovw: Vec<(usize, usize)> = Vec::new();
    let mut abt: Vec<(usize, usize)> = Vec::new();
    let mut v: usize = 0;
    while v < nv
        invariant
            v <= nv,
            n == f.nodes,
            nv == f.vars,
            crate::flows::spec_flow_wf(f),
            succ@.len() == n,
            sl@ == succ@,
            sv == crate::dataflow::spec_view(sl),
            forall|p: int, q: int| #[trigger]
                crate::dataflow::spec_edge(sv, p, q) == (0 <= p < f.nodes && crate::flows::spec_cfg_edge(f, p, q)),
            forall|p: int, j: int|
                0 <= p < sv.len() && 0 <= j < sv[p].len() ==> (#[trigger] sv[p][j]) < sv.len(),
            spec_rows_of(f, rb@, f.rebound_at@),
            spec_rows_of(f, ow@, f.overwrites@),
            spec_rows_of(f, em@, f.empty_at@),
            spec_rows_of(f, mv@, f.moved_at@),
            spec_rows_of(f, rs@, f.rest_linear@),
            spec_rows_of(f, uw@, f.unwound_at@),
            spec_rows_of(f, se@, f.scope_end@),
            spec_rows_of(f, sp@, f.spared_at@),
            spec_rows_of(f, oh@, og@),
            forall|w: int, p: int| #[trigger] crate::flows::spec_has(og@, w, p) == spec_overwrite_at(f, w, p),
            crate::flows::spec_pairs_in(og@, f.vars as int, f.nodes as int),
            forall|w: int, p: int| #[trigger]
                crate::flows::spec_has(unc@, w, p) == (0 <= w < v && spec_unconsumed(f, w, p)),
            forall|w: int, p: int| #[trigger]
                crate::flows::spec_has(ovw@, w, p) == (0 <= w < v && spec_overwritten(f, w, p)),
            forall|w: int, p: int| #[trigger]
                crate::flows::spec_has(abt@, w, p) == (0 <= w < v && spec_abort_live(f, w, p)),
        decreases nv - v,
    {
        let ghost vi = v as int;
        if f.linear[v] && (!rb[v].is_empty() || !ow[v].is_empty()) {
            // A new value with no linear part has nothing to consume. A new
            // value of a part can give the variable a linear value.
            let mut gen = falses(n);
            mark(&mut gen, rb[v].as_slice(), true);
            mark(&mut gen, em[v].as_slice(), false);
            mark(&mut gen, ow[v].as_slice(), true);
            // A move ends the value, but not a move of a part that leaves a
            // linear part.
            let mut ends = falses(n);
            mark(&mut ends, mv[v].as_slice(), true);
            mark(&mut ends, rs[v].as_slice(), false);
            // On an abort path the unwinder finishes the value.
            let mut kill = falses(n);
            mark(&mut kill, mv[v].as_slice(), true);
            mark(&mut kill, rs[v].as_slice(), false);
            mark(&mut kill, uw[v].as_slice(), true);
            proof {
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] gen@[p] == (spec_linear(f, vi) && ((crate::flows::spec_rebound_at(f, vi, p) && !crate::flows::spec_has(f.empty_at@, vi, p)) || crate::flows::spec_has(
                    f.overwrites@,
                    vi,
                    p,
                ))) by {
                    assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                    assert(crate::flows::spec_row_has(em@[vi]@, p) == crate::flows::spec_has(f.empty_at@, vi, p));
                    assert(crate::flows::spec_row_has(ow@[vi]@, p) == crate::flows::spec_has(f.overwrites@, vi, p));
                }
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] ends@[p]
                    == spec_ends_linear(f, vi, p) by {
                    assert(crate::flows::spec_row_has(mv@[vi]@, p) == crate::flows::spec_moved_at(f, vi, p));
                    assert(crate::flows::spec_row_has(rs@[vi]@, p) == crate::flows::spec_has(f.rest_linear@, vi, p));
                }
                assert forall|p: int| 0 <= p < f.nodes implies #[trigger] kill@[p] == (
                spec_ends_linear(f, vi, p) || crate::flows::spec_has(f.unwound_at@, vi, p)) by {
                    assert(crate::flows::spec_row_has(mv@[vi]@, p) == crate::flows::spec_moved_at(f, vi, p));
                    assert(crate::flows::spec_row_has(rs@[vi]@, p) == crate::flows::spec_has(f.rest_linear@, vi, p));
                    assert(crate::flows::spec_row_has(uw@[vi]@, p) == crate::flows::spec_has(f.unwound_at@, vi, p));
                }
                lemma_live_linear(f, sv, gen@, kill@, vi);
            }
            let live = propagate(sl, &gen, &kill);
            let ghost unc0 = unc@;
            let ghost ovw0 = ovw@;
            let ghost abt0 = abt@;
            push_hits(&mut unc, v, se[v].as_slice(), &live);
            let ghost ovw1 = ovw@;
            push_hits(&mut ovw, v, rb[v].as_slice(), &live);
            let ghost ovw2 = ovw@;
            push_hits(&mut ovw, v, oh[v].as_slice(), &live);
            if f.has_on_abort[v] {
                proof {
                    assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(abt@, w, p) == (0 <= w < vi
                        + 1 && spec_abort_live(f, w, p)) by {
                        assert(abt@ == abt0);
                    }
                };
            } else {
                let spared = mask_of(n, sp[v].as_slice());
                let mut hit = falses(n);
                let mut i: usize = 0;
                while i < n
                    invariant
                        i <= n,
                        hit@.len() == n,
                        live@.len() == n,
                        kill@.len() == n,
                        spared@.len() == n,
                        n == f.nodes,
                        f.may_abort@.len() == n,
                        forall|k: int|
                            0 <= k < i ==> #[trigger] hit@[k] == (live@[k] && f.may_abort@[k]
                                && !kill@[k] && !spared@[k]),
                    decreases n - i,
                {
                    // A value that the node ends with no move is not live
                    // across its abort (`unwound_at`).
                    hit.set(i, live[i] && f.may_abort[i] && !kill[i] && !spared[i]);
                    i += 1;
                }
                push_mask(&mut abt, v, &hit);
                proof {
                    assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(abt@, w, p) == (0 <= w < vi
                        + 1 && spec_abort_live(f, w, p)) by {
                        if w == vi && 0 <= p < n {
                            assert(spared@[p] == crate::flows::spec_row_has(sp@[vi]@, p));
                            assert(crate::flows::spec_row_has(sp@[vi]@, p) == crate::flows::spec_spared_at(f, vi, p));
                        }
                    }
                };
            }
            proof {
                assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(unc@, w, p) == (0 <= w < vi + 1
                    && spec_unconsumed(f, w, p)) by {
                    if w == vi {
                        assert(crate::flows::spec_row_has(se@[vi]@, p) == crate::flows::spec_has(f.scope_end@, vi, p));
                        if crate::flows::spec_has(f.scope_end@, vi, p) {
                            let k = choose|k: int|
                                0 <= k < f.scope_end@.len() && (#[trigger] f.scope_end@[k]).0 as int
                                    == vi && f.scope_end@[k].1 as int == p;
                            assert(0 <= p < n);
                        }
                    }
                }
                assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(ovw@, w, p) == (0 <= w < vi + 1
                    && spec_overwritten(f, w, p)) by {
                    assert(crate::flows::spec_has(ovw1, w, p) == crate::flows::spec_has(ovw0, w, p));
                    if w == vi {
                        assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                        assert(crate::flows::spec_row_has(oh@[vi]@, p) == spec_overwrite_at(f, vi, p));
                        if crate::flows::spec_rebound_at(f, vi, p) {
                            let k = choose|k: int|
                                0 <= k < f.rebound_at@.len() && (#[trigger] f.rebound_at@[k]).0
                                    as int == vi && f.rebound_at@[k].1 as int == p;
                            assert(0 <= p < n);
                        }
                        if spec_overwrite_at(f, vi, p) {
                            let k = choose|k: int|
                                0 <= k < f.overwrites@.len() && (#[trigger] f.overwrites@[k]).0
                                    as int == vi && f.overwrites@[k].1 as int == p;
                            assert(0 <= p < n);
                        }
                    }
                }
            };
        } else {
            proof {
                assert(spec_linear(f, vi) == f.linear@[vi]);
                if f.linear@[vi] {
                    assert(rb@[vi]@.len() == 0 && ow@[vi]@.len() == 0);
                    assert forall|p: int|
                        !#[trigger] crate::flows::spec_rebound_at(f, vi, p) && !crate::flows::spec_has(f.overwrites@, vi, p) by {
                        assert(crate::flows::spec_row_has(rb@[vi]@, p) == crate::flows::spec_rebound_at(f, vi, p));
                        assert(crate::flows::spec_row_has(ow@[vi]@, p) == crate::flows::spec_has(f.overwrites@, vi, p));
                        assert(!crate::flows::spec_row_has(rb@[vi]@, p));
                        assert(!crate::flows::spec_row_has(ow@[vi]@, p));
                    }
                }
                lemma_no_live(f, vi);
            };
        }
        v += 1;
    }
    // A scope can cancel a task before it runs. Then the closure goes away
    // with the values that it moved.
    let mut lt = falses(f.tasks);
    let mut i: usize = 0;
    while i < f.captures.len()
        invariant
            i <= f.captures.len(),
            crate::flows::spec_flow_wf(f),
            lt@.len() == f.tasks,
            forall|t: int|
                0 <= t < f.tasks ==> #[trigger] lt@[t] == exists|i2: int|
                    0 <= i2 < i && (#[trigger] f.captures@[i2]).0 as int == t && spec_linear(
                        f,
                        f.captures@[i2].1 as int,
                    ) && !spec_has_on_abort(f, f.captures@[i2].1 as int),
        decreases f.captures.len() - i,
    {
        let (t, x) = f.captures[i];
        if f.linear[x] && !f.has_on_abort[x] {
            lt.set(t, true);
        }
        proof {
            assert forall|t2: int| 0 <= t2 < f.tasks implies #[trigger] lt@[t2] == exists|i2: int|
                0 <= i2 < i + 1 && (#[trigger] f.captures@[i2]).0 as int == t2 && spec_linear(
                    f,
                    f.captures@[i2].1 as int,
                ) && !spec_has_on_abort(f, f.captures@[i2].1 as int) by {
                if exists|i2: int|
                    0 <= i2 < i + 1 && (#[trigger] f.captures@[i2]).0 as int == t2 && spec_linear(
                        f,
                        f.captures@[i2].1 as int,
                    ) && !spec_has_on_abort(f, f.captures@[i2].1 as int) {
                    let i2 = choose|i2: int|
                        0 <= i2 < i + 1 && (#[trigger] f.captures@[i2]).0 as int == t2
                            && spec_linear(f, f.captures@[i2].1 as int) && !spec_has_on_abort(
                            f,
                            f.captures@[i2].1 as int,
                        );
                    if i2 == i {
                        assert(t2 == t as int);
                    }
                }
                if t2 == t as int && f.linear@[x as int] && !f.has_on_abort@[x as int] {
                    assert(f.captures@[i as int].0 as int == t2);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|t: int| 0 <= t < f.tasks implies #[trigger] lt@[t] == spec_linear_task(
            f,
            t,
        ) by {
            if lt@[t] {
                let i2 = choose|i2: int|
                    0 <= i2 < f.captures@.len() && (#[trigger] f.captures@[i2]).0 as int == t
                        && spec_linear(f, f.captures@[i2].1 as int) && !spec_has_on_abort(
                        f,
                        f.captures@[i2].1 as int,
                    );
                assert(crate::flows::spec_has(f.captures@, t, f.captures@[i2].1 as int));
            }
            if spec_linear_task(f, t) {
                let x = choose|x: int|
                    #[trigger] crate::flows::spec_has(f.captures@, t, x) && spec_linear(f, x)
                        && !spec_has_on_abort(f, x);
                let i2 = choose|i2: int|
                    0 <= i2 < f.captures@.len() && (#[trigger] f.captures@[i2]).0 as int == t
                        && f.captures@[i2].1 as int == x;
                assert(0 <= i2 < f.captures@.len() && f.captures@[i2].0 as int == t && spec_linear(
                    f,
                    f.captures@[i2].1 as int,
                ) && !spec_has_on_abort(f, f.captures@[i2].1 as int));
            }
        }
    }
    let mut starts = falses(n);
    let mut i: usize = 0;
    while i < f.spawned_at.len()
        invariant
            i <= f.spawned_at.len(),
            crate::flows::spec_flow_wf(f),
            n == f.nodes,
            lt@.len() == f.tasks,
            starts@.len() == n,
            forall|t: int| 0 <= t < f.tasks ==> #[trigger] lt@[t] == spec_linear_task(f, t),
            forall|p: int|
                0 <= p < n ==> #[trigger] starts@[p] == exists|i2: int|
                    0 <= i2 < i && (#[trigger] f.spawned_at@[i2]).1 as int == p && spec_linear_task(
                        f,
                        f.spawned_at@[i2].0 as int,
                    ),
        decreases f.spawned_at.len() - i,
    {
        let (t, p) = f.spawned_at[i];
        if lt[t] {
            starts.set(p, true);
        }
        proof {
            assert forall|p2: int| 0 <= p2 < n implies #[trigger] starts@[p2] == exists|i2: int|
                0 <= i2 < i + 1 && (#[trigger] f.spawned_at@[i2]).1 as int == p2
                    && spec_linear_task(f, f.spawned_at@[i2].0 as int) by {
                if exists|i2: int|
                    0 <= i2 < i + 1 && (#[trigger] f.spawned_at@[i2]).1 as int == p2
                        && spec_linear_task(f, f.spawned_at@[i2].0 as int) {
                    let i2 = choose|i2: int|
                        0 <= i2 < i + 1 && (#[trigger] f.spawned_at@[i2]).1 as int == p2
                            && spec_linear_task(f, f.spawned_at@[i2].0 as int);
                    if i2 == i {
                        assert(p2 == p as int);
                    }
                }
                if p2 == p as int && lt@[t as int] {
                    assert(f.spawned_at@[i as int].1 as int == p2);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|p: int| 0 <= p < n implies #[trigger] starts@[p] == spec_starts_linear_task(
            f,
            p,
        ) by {
            if starts@[p] {
                let i2 = choose|i2: int|
                    0 <= i2 < f.spawned_at@.len() && (#[trigger] f.spawned_at@[i2]).1 as int == p
                        && spec_linear_task(f, f.spawned_at@[i2].0 as int);
                assert(crate::flows::spec_has(f.spawned_at@, f.spawned_at@[i2].0 as int, p));
            }
            if spec_starts_linear_task(f, p) {
                let t = choose|t: int| #[trigger]
                    crate::flows::spec_has(f.spawned_at@, t, p) && spec_linear_task(f, t);
                let i2 = choose|i2: int|
                    0 <= i2 < f.spawned_at@.len() && (#[trigger] f.spawned_at@[i2]).0 as int == t
                        && f.spawned_at@[i2].1 as int == p;
                assert(0 <= i2 < f.spawned_at@.len() && f.spawned_at@[i2].1 as int == p
                    && spec_linear_task(f, f.spawned_at@[i2].0 as int));
            }
        }
    }
    let ghost abt_live = abt@;
    let mut i: usize = 0;
    while i < f.moved_at.len()
        invariant
            i <= f.moved_at.len(),
            crate::flows::spec_flow_wf(f),
            n == f.nodes,
            starts@.len() == n,
            forall|p: int| 0 <= p < n ==> #[trigger] starts@[p] == spec_starts_linear_task(f, p),
            forall|w: int, p: int| #[trigger]
                crate::flows::spec_has(abt@, w, p) == (crate::flows::spec_has(abt_live, w, p) || exists|i2: int|
                    0 <= i2 < i && (#[trigger] f.moved_at@[i2]).0 as int == w
                        && f.moved_at@[i2].1 as int == p && spec_abort_task(f, w, p)),
        decreases f.moved_at.len() - i,
    {
        let (w, p) = f.moved_at[i];
        let ghost before = abt@;
        if starts[p] && f.linear[w] && !f.has_on_abort[w] {
            abt.push((w, p));
            proof {
                crate::flows::lemma_has_push(before, w, p);
                assert(crate::flows::spec_moved_at(f, w as int, p as int));
            };
        }
        proof {
            assert forall|w2: int, p2: int| #[trigger] crate::flows::spec_has(abt@, w2, p2) == (crate::flows::spec_has(
                abt_live,
                w2,
                p2,
            ) || exists|i2: int|
                0 <= i2 < i + 1 && (#[trigger] f.moved_at@[i2]).0 as int == w2
                    && f.moved_at@[i2].1 as int == p2 && spec_abort_task(f, w2, p2)) by {
                if exists|i2: int|
                    0 <= i2 < i + 1 && (#[trigger] f.moved_at@[i2]).0 as int == w2
                        && f.moved_at@[i2].1 as int == p2 && spec_abort_task(f, w2, p2) {
                    let i2 = choose|i2: int|
                        0 <= i2 < i + 1 && (#[trigger] f.moved_at@[i2]).0 as int == w2
                            && f.moved_at@[i2].1 as int == p2 && spec_abort_task(f, w2, p2);
                    if i2 == i {
                        assert(w2 == w as int && p2 == p as int);
                    }
                }
                if w2 == w as int && p2 == p as int && spec_abort_task(f, w2, p2) {
                    assert(f.moved_at@[i as int].0 as int == w2);
                }
            }
        }
        i += 1;
    }
    proof {
        assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(abt@, w, p) == spec_abort_unhandled(
            f,
            w,
            p,
        ) by {
            if !(0 <= w < nv) {
                lemma_no_live(f, w);
            }
            if spec_abort_task(f, w, p) {
                let i2 = choose|i2: int|
                    0 <= i2 < f.moved_at@.len() && (#[trigger] f.moved_at@[i2]).0 as int == w
                        && f.moved_at@[i2].1 as int == p;
                assert(0 <= i2 < f.moved_at@.len() && f.moved_at@[i2].0 as int == w
                    && f.moved_at@[i2].1 as int == p && spec_abort_task(f, w, p));
            }
        }
        assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(unc@, w, p) == spec_unconsumed(
            f,
            w,
            p,
        ) by {
            if !(0 <= w < nv) {
                lemma_no_live(f, w);
            }
        }
        assert forall|w: int, p: int| #[trigger] crate::flows::spec_has(ovw@, w, p) == spec_overwritten(
            f,
            w,
            p,
        ) by {
            if !(0 <= w < nv) {
                lemma_no_live(f, w);
            }
        }
    }
    LinearOut { unconsumed: unc, overwritten: ovw, abort_unhandled: abt }
}

} // verus!
