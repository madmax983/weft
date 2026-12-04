//! # L2-gen. The verified gen sets of W0301 and the B1 facts
//!
//! The checker takes the gen nodes of W0301 from the verified module
//! `crates/weft-verified/src/w0301.rs`. Its theorem `thm_gen_set` says: the
//! gen nodes are exactly the nodes with `invalidated_at(R, P)` of
//! `spec/weft.dl` (the spec function `s_invalidated_at`, all nine rules).
//!
//! The L2 link (`dataflow_link.rs`) assumes its own `invalidated_at` on a B1
//! CFG: a mutable argument of a call invalidates the group of `v` (rule 3).
//! This file proves that the two are equal on the facts of a B1 CFG
//! (`b1_mirror`): no wildcard place, no lend, no free, no `writes_via`, and
//! the mutations of a call are the places of its mutable arguments.
//!
//! * `thm_b1_invalidated_at`: on such facts, `s_invalidated_at` of a
//!   variable at a node is `invalidated_at` of the L2 link.
//! * `thm_b1_gen_seq`: thus the gen vector of the spec is `gen_seq`, and the
//!   fixpoint of the spec gen vector is `lfp` of L2.
//! * `thm_b1_witnesses`: the chain. The witnesses that the checker computes
//!   (`W0301::witnesses`) and the verified `counts` give exactly `gen_seq`.
//!
//! The chain: the gen set of `rules.rs` is the spec `invalidated_at`
//! (verified, `thm_gen_set`), and on B1 facts that is the `invalidated_at`
//! that the L2 theorems assume (this file).

use vstd::prelude::*;
use crate::w0301::{
    WFacts, Witness, W0301, s_invalidated_at, s_points_into, s_mutates_at, s_lends_mut, s_frees_at,
    s_writes_via, s_wild_at, s_wf, s_rule1, s_rule2, s_rule3, s_rule4, s_rule5, s_rule6, s_rule7,
    s_rule8, s_rule9, is_place, st, rt, rel, has_par, par, s_wildcard, lemma_rule3, lemma_par,
    in_ps, witness_ok, s_any, nodes_of, thm_gen_set, s_owner, s_moved_part,
};
use crate::places::spec_invalidates;
use crate::dataflow::spec_in_lfp;
use crate::model::{Instr, Group, Var, SState};
use crate::cfg::Cfg;
use crate::dataflow_link::{
    facts_ok, invalidated_at, call_invalidates, grp_invalidates, gen_seq, kill_seq, cfg_succ, lfp,
    instr_groups_ok, gsteps,
};

verus! {

/// The facts `w` are the facts of the B1 CFG `cfg` with the static groups
/// `g`. The place of the group of a variable `v` is `pl(v)`.
pub open spec fn b1_mirror(w: WFacts, cfg: Cfg, g: Map<Var, Group>, pl: spec_fn(Var) -> int) -> bool {
    &&& w.nodes == cfg.len()
    &&& forall|v: Var| #[trigger] g.contains_key(v) ==> is_place(w, pl(v)) && st(w, pl(v)) == gsteps(g[v].path)
    &&& forall|a: Var, b: Var|
        #[trigger] g.contains_key(a) && #[trigger] g.contains_key(b) ==> ((rt(w, pl(a)) == rt(w, pl(b)))
            == (g[a].root == g[b].root))
    &&& forall|p: int| 0 <= p < w.places@.len() ==> !(#[trigger] w.places@[p]).wildcard
    &&& forall|v: Var, x: int| #[trigger] s_points_into(w, v as int, x) == (g.contains_key(v) && x == pl(v))
    &&& forall|n: int, m: int|
        0 <= n < cfg.len() ==> (#[trigger] s_mutates_at(w, n, m) == (cfg[n].instr is Call && exists|k: int|
            0 <= k < cfg[n].instr->Call_args.len() && cfg[n].instr->Call_args[k].1 && m == pl(
                #[trigger] cfg[n].instr->Call_args[k].0,
            )))
    &&& w.lends_mut@.len() == 0
    &&& w.writes_via@.len() == 0
    &&& w.owner@.len() == 0
    &&& w.releases_at@.len() == 0
    &&& w.moved_part@.len() == 0
}

/// With no wildcard place, no place has a wildcard base.
pub proof fn lemma_no_wild(w: WFacts, p: int, b: int)
    requires
        s_wf(w),
        is_place(w, p),
        forall|q: int| 0 <= q < w.places@.len() ==> !(#[trigger] w.places@[q]).wildcard,
    ensures
        !s_wild_at(w, p, b),
    decreases p,
{
    if has_par(w, p) {
        lemma_par(w, p);
        lemma_no_wild(w, par(w, p), b);
    }
}

/// **The spec `invalidated_at` is the L2 `invalidated_at` on B1 facts.**
pub proof fn thm_b1_invalidated_at(
    w: WFacts,
    cfg: Cfg,
    ss0: SState,
    g: Map<Var, Group>,
    pl: spec_fn(Var) -> int,
    v: Var,
    n: int,
)
    requires
        s_wf(w),
        facts_ok(cfg, ss0, g),
        b1_mirror(w, cfg, g, pl),
        g.contains_key(v),
        0 <= n < cfg.len(),
    ensures
        s_invalidated_at(w, v as int, n) == invalidated_at(cfg[n].instr, g, v),
{
    let r = v as int;
    let x = pl(v);
    assert(s_points_into(w, r, x));
    assert(instr_groups_ok(cfg[n].instr, g));
    // No free, no lend and no `writes_via`.
    assert forall|m: int| !(#[trigger] s_frees_at(w, n, m)) by {
        assert(!s_moved_part(w, m, n));
        assert(!rel(w.releases_at@, n, m));
        assert forall|v2: int| !(#[trigger] s_owner(w, m, v2)) by {}
    }
    assert forall|m: int| !(#[trigger] s_lends_mut(w, n, m)) by {}
    assert(!s_writes_via(w, n, r));
    assert forall|p: int, b: int| is_place(w, p) implies !(#[trigger] s_wild_at(w, p, b)) by {
        lemma_no_wild(w, p, b);
    }
    if s_invalidated_at(w, r, n) {
        let y = choose|y: int|
            #![trigger s_points_into(w, r, y)]
            s_rule1(w, r, n, y) || s_rule2(w, r, n, y) || s_rule3(w, r, n, y) || s_rule4(w, r, n, y)
                || s_rule5(w, r, n, y) || s_rule6(w, r, n, y) || s_rule7(w, r, n, y) || s_rule8(
                w,
                r,
                n,
                y,
            ) || s_rule9(w, r, n, y);
        assert(y == x);
        if s_rule4(w, r, n, y) {
            let (b, m) = choose|b: int, m: int|
                #[trigger] s_wild_at(w, y, b) && #[trigger] s_mutates_at(w, n, m) && crate::w0301::s_overlaps(
                    w,
                    m,
                    b,
                ) && !crate::w0301::s_same_one(w, m, y) && !s_writes_via(w, n, r);
            assert(false);
        }
        if s_rule6(w, r, n, y) {
            let (m, b) = choose|m: int, b: int|
                #[trigger] s_mutates_at(w, n, m) && #[trigger] s_wild_at(w, m, b)
                    && crate::w0301::s_strict_prefix(w, b, y) && !crate::w0301::s_same_one(w, m, y)
                    && !s_writes_via(w, n, r);
            let args = cfg[n].instr->Call_args;
            let k = choose|k: int| 0 <= k < args.len() && args[k].1 && m == pl(#[trigger] args[k].0);
            assert(g.contains_key(args[k].0));
            assert(false);
        }
        assert(s_rule1(w, r, n, y));
        let m = choose|m: int|
            #[trigger] s_mutates_at(w, n, m) && crate::w0301::s_strict_prefix(w, m, y)
                && crate::w0301::s_crosses_unstable(w, m, y) && !s_writes_via(w, n, r);
        let args = cfg[n].instr->Call_args;
        let k = choose|k: int| 0 <= k < args.len() && args[k].1 && m == pl(#[trigger] args[k].0);
        let a = args[k].0;
        assert(g.contains_key(a));
        lemma_rule3(w, m, x);
        assert(grp_invalidates(g[a], g[v]));
        assert(call_invalidates(args, g, v));
    }
    if invalidated_at(cfg[n].instr, g, v) {
        let args = cfg[n].instr->Call_args;
        let k = choose|k: int| 0 <= k < args.len() && args[k].1 && #[trigger] grp_invalidates(g[args[k].0], g[v]);
        let a = args[k].0;
        assert(g.contains_key(a));
        let m = pl(a);
        assert(s_mutates_at(w, n, m));
        lemma_rule3(w, m, x);
        assert(s_rule1(w, r, n, x));
    }
}

/// The gen vector of the spec for `v`.
pub open spec fn spec_gen_seq(w: WFacts, cfg: Cfg, v: Var) -> Seq<bool> {
    Seq::new(cfg.len(), |n: int| s_invalidated_at(w, v as int, n))
}

/// **The gen vector of the spec is `gen_seq` of L2**, and its fixpoint is `lfp`.
pub proof fn thm_b1_gen_seq(w: WFacts, cfg: Cfg, ss0: SState, g: Map<Var, Group>, pl: spec_fn(Var) -> int, v: Var)
    requires
        s_wf(w),
        facts_ok(cfg, ss0, g),
        b1_mirror(w, cfg, g, pl),
        g.contains_key(v),
    ensures
        spec_gen_seq(w, cfg, v) == gen_seq(cfg, g, v),
        forall|n: int| lfp(cfg, g, v, n) == spec_in_lfp(cfg_succ(cfg), spec_gen_seq(w, cfg, v), kill_seq(cfg, v), n),
{
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] spec_gen_seq(w, cfg, v)[n] == gen_seq(cfg, g, v)[n] by {
        thm_b1_invalidated_at(w, cfg, ss0, g, pl, v, n);
    }
    assert(spec_gen_seq(w, cfg, v) =~= gen_seq(cfg, g, v));
}

/// **The chain.** Let `s` be the verified indexes of the B1 facts, and let
/// `out` be the witnesses of `W0301::witnesses` for the place of `v`. A node
/// `n` is in `gen_seq` of L2 if and only if `out` has a witness of `n` that
/// `counts` (with no `writes_via`).
pub proof fn thm_b1_witnesses(
    s: W0301,
    cfg: Cfg,
    ss0: SState,
    g: Map<Var, Group>,
    pl: spec_fn(Var) -> int,
    v: Var,
    out: Seq<Witness>,
    n: int,
)
    requires
        s.inv(),
        facts_ok(cfg, ss0, g),
        b1_mirror(s.facts, cfg, g, pl),
        g.contains_key(v),
        0 <= n < cfg.len(),
        forall|k: int| 0 <= k < out.len() ==> witness_ok(s.facts, seq![pl(v) as usize], #[trigger] out[k]),
        forall|k: int| 0 <= k < out.len() ==> s_any(s.facts, seq![pl(v) as usize], (#[trigger] out[k]).node as int),
        forall|n2: int|
            0 <= n2 < s.facts.nodes && #[trigger] s_any(s.facts, seq![pl(v) as usize], n2) ==> nodes_of(out).contains(
                n2 as usize,
            ),
    ensures
        gen_seq(cfg, g, v)[n] == exists|k: int|
            0 <= k < out.len() && (#[trigger] out[k]).node == n && (out[k].mutation is Some || out[k].other is Some),
{
    let w = s.facts;
    let ps = seq![pl(v) as usize];
    assert(is_place(w, pl(v)));
    assert forall|x: int| #[trigger] in_ps(ps, x) == s_points_into(w, v as int, x) by {
        if x == pl(v) {
            assert(ps[0] as int == x);
        }
    }
    thm_gen_set(s, v as int, ps, out, n);
    assert(!s_writes_via(w, n, v as int));
    thm_b1_invalidated_at(w, cfg, ss0, g, pl, v, n);
}

} // verus!

verus! {

/// Vacuity guard for the gen sets: the facts of `let r = &w.f[]` and
/// `mut(w.f)` at node 0 are well formed, `invalidated_at(r, 0)` holds
/// (rule 1), and the witnesses of the checker have node 0 with a mutation.
pub fn ex_w0301_gen_not_vacuous() {
    let f0 = crate::places::Step { kind: crate::places::StepKind::Field { id: 0 }, unstable: false };
    let el = crate::places::Step { kind: crate::places::StepKind::Elem, unstable: true };
    let mut places: Vec<crate::w0301::WPlace> = Vec::new();
    places.push(crate::w0301::WPlace { root: 0, parent: None, steps: Vec::new(), wildcard: false, one_place: false });
    let mut s1: Vec<crate::places::Step> = Vec::new();
    s1.push(f0);
    places.push(crate::w0301::WPlace { root: 0, parent: Some(0), steps: s1, wildcard: false, one_place: false });
    let mut s2: Vec<crate::places::Step> = Vec::new();
    s2.push(f0);
    s2.push(el);
    places.push(crate::w0301::WPlace { root: 0, parent: Some(1), steps: s2, wildcard: false, one_place: false });
    let mut mutates_at: Vec<(usize, usize)> = Vec::new();
    mutates_at.push((0, 1));
    let mut points_into: Vec<(usize, usize)> = Vec::new();
    points_into.push((0, 2));
    let facts = WFacts {
        places,
        nodes: 1,
        vars: 1,
        roots: 1,
        caps: 0,
        points_into,
        mutates_at,
        performs_at: Vec::new(),
        footprint: Vec::new(),
        lends_mut: Vec::new(),
        writes_via: Vec::new(),
        owner: Vec::new(),
        moved_at: Vec::new(),
        scope_end: Vec::new(),
        unwound_at: Vec::new(),
        releases_at: Vec::new(),
        moved_part: Vec::new(),
    };
    proof {
        let w = facts;
        assert(st(w, 1).drop_last() =~= st(w, 0));
        assert(st(w, 2).drop_last() =~= st(w, 1));
        assert(crate::w0301::s_place_wf(w, 0));
        assert(crate::w0301::s_place_wf(w, 1));
        assert(crate::w0301::s_place_wf(w, 2));
        assert(s_wf(w));
        // Rule 1 holds for `r` at node 0.
        assert(w.mutates_at@[0] == (0usize, 1usize));
        assert(rel(w.mutates_at@, 0, 1));
        assert(s_mutates_at(w, 0, 1));
        lemma_rule3(w, 1, 2);
        assert(spec_invalidates(st(w, 1), st(w, 2)));
        assert(w.points_into@[0] == (0usize, 2usize));
        assert(rel(w.points_into@, 0, 2));
        assert(s_rule1(w, 0, 0, 2));
        assert(s_invalidated_at(w, 0, 0));
    }
    let ghost w = facts;
    match W0301::new(facts) {
        Some(s) => {
            let mut ps: Vec<usize> = Vec::new();
            ps.push(2);
            let mut calls: u64 = 0;
            let out = s.witnesses(ps.as_slice(), &mut calls);
            proof {
                assert forall|x: int| #[trigger] in_ps(ps@, x) == s_points_into(w, 0, x) by {
                    if s_points_into(w, 0, x) {
                        let k = choose|k: int| 0 <= k < w.points_into@.len() && (#[trigger] w.points_into@[k]).0 as int == 0
                            && w.points_into@[k].1 as int == x;
                        assert(ps@[0] as int == x);
                    }
                    if in_ps(ps@, x) {
                        assert(w.points_into@[0] == (0usize, 2usize));
                        assert(rel(w.points_into@, 0, 2));
                    }
                }
                thm_gen_set(s, 0, ps@, out@, 0);
                assert(exists|k: int| 0 <= k < out@.len() && (#[trigger] out@[k]).node == 0);
            }
        },
        None => {
            proof {
                assert(false);
            }
        },
    }
}

} // verus!
