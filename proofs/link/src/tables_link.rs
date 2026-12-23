//! # L-rows. The row form, the typed errors and the cover of the verdict
//!
//! Track P, "The row form as built" (`docs/plan/core-ir.md` 6). The facts
//! of the checker are `weft_facts::FnFacts`, with typed ids. The verified
//! checks read the row form `FactRows`. The checker reports the typed facts
//! of `Violations`, and the driver accepts a program only when it has no
//! error diagnostic. This file joins these steps to the theorems of the
//! copies and of the search:
//!
//! * `thm_rows_are_the_tables`: on the row form of the tables
//!   (`tables::spec_rows_of`), a row of a relation is the row of a typed
//!   fact of the relation with the same name, and the rows have nothing
//!   else.
//! * `thm_error_ids_exact`: the typed W0301 errors of the checker
//!   (`verdict::error_ids` of the hits of `w0301_search::errors`) are
//!   exactly the W0301 errors of the spec on the rows.
//! * `thm_checker_errors`: the steps of `rules::invalidation`, from the
//!   tables to the typed errors, as one exec function: the typed errors are
//!   exactly the W0301 errors of the spec on the row form of the tables.
//! * `thm_flow_ids_exact`: the typed facts of a list of pairs of the flow
//!   analyses are exactly the pairs.
//! * `thm_cover`: after the driver adds a diagnostic for each key that
//!   `verdict::uncovered` gives, each violation has an error diagnostic.
//! * The vacuity guards `ex_tables_not_vacuous`, `ex_error_ids_not_vacuous`
//!   and `ex_cover_not_vacuous`.

use vstd::prelude::*;
use crate::copies::*;
use crate::copies_link::ex_rows;
use crate::glue::*;
use crate::glue_link::lemma_ex_invalidated;
use crate::ids::*;
use crate::search_link::spec_decides;
use crate::tables::*;
use crate::verdict::*;
use crate::w0301::{WFacts, W0301};
use crate::w0301_search::*;

verus! {

/// **The row form is the tables.** On the row form `r` of the tables `t`,
/// a row of `uses`, `rebound_at` or `cfg_edge` is the row of a typed fact
/// of the same relation of the tables, and each typed fact has its row.
/// `ids::lemma_rows_are_facts` gives the same for each other relation.
pub proof fn thm_rows_are_the_tables(t: Tables, r: FactRows)
    requires
        spec_rows_of(t, r),
    ensures
        forall|v: VarId, n: NodeId|
            #[trigger] spec_fact2(t.uses@, v, n) == crate::flows::spec_has(r.uses@, v.spec_ix() as int, n.spec_ix() as int),
        forall|v: VarId, n: NodeId|
            #[trigger] spec_fact2(t.rebound_at@, v, n) == crate::flows::spec_has(r.rebound_at@, v.spec_ix() as int, n.spec_ix() as int),
        forall|p: NodeId, q: NodeId|
            #[trigger] spec_fact2(t.cfg_edge@, p, q) == crate::flows::spec_has(r.cfg_edge@, p.spec_ix() as int, q.spec_ix() as int),
        r.nodes == t.nodes,
        r.vars == t.vars.len(),
{
    assert forall|v: VarId, n: NodeId|
        #[trigger] spec_fact2(t.uses@, v, n) == crate::flows::spec_has(r.uses@, v.spec_ix() as int, n.spec_ix() as int) by {
        lemma_rows_are_facts(t.uses@, v, n);
    }
    assert forall|v: VarId, n: NodeId|
        #[trigger] spec_fact2(t.rebound_at@, v, n) == crate::flows::spec_has(r.rebound_at@, v.spec_ix() as int, n.spec_ix() as int) by {
        lemma_rows_are_facts(t.rebound_at@, v, n);
    }
    assert forall|p: NodeId, q: NodeId|
        #[trigger] spec_fact2(t.cfg_edge@, p, q) == crate::flows::spec_has(r.cfg_edge@, p.spec_ix() as int, q.spec_ix() as int) by {
        lemma_rows_are_facts(t.cfg_edge@, p, q);
    }
}

/// The typed facts `ids` have a fact with the indices `(v, n)`.
pub open spec fn spec_has_ix(ids: Seq<(VarId, NodeId)>, v: int, n: int) -> bool {
    exists|k: int| 0 <= k < ids.len() && (#[trigger] ids[k]).0.spec_ix() as int == v && ids[k].1.spec_ix() as int == n
}

/// **The typed errors are exact.** If the hits decide W0301 on the rows,
/// the typed facts of the hits (`error_ids`) have a fact `(v, n)` exactly
/// when the spec has `error(v, n)` on the rows. Each error of the spec on
/// the rows is a typed fact.
pub proof fn thm_error_ids_exact(r: FactRows, w: WFacts, hits: Seq<WHit>, ids: Seq<(VarId, NodeId)>)
    requires
        spec_decides(r, w, hits),
        spec_ix2(ids) == spec_hit_rows(hits),
    ensures
        forall|v: VarId, n: NodeId|
            #[trigger] spec_fact2(ids, v, n) == spec_rows_error(r, w, v.spec_ix(), n.spec_ix() as int),
        forall|v: usize, n: int|
            #[trigger] spec_rows_error(r, w, v, n) ==> spec_has_ix(ids, v as int, n),
{
    assert forall|v: VarId, n: NodeId|
        #[trigger] spec_fact2(ids, v, n) == spec_rows_error(r, w, v.spec_ix(), n.spec_ix() as int) by {
        lemma_rows_are_facts(ids, v, n);
        let rows = spec_hit_rows(hits);
        if spec_hit(hits, v.spec_ix() as int, n.spec_ix() as int) {
            let k = choose|k: int| 0 <= k < hits.len() && (#[trigger] hits[k]).var as int == v.spec_ix() as int
                && hits[k].node as int == n.spec_ix() as int;
            assert(rows[k] == (hits[k].var, hits[k].node));
            assert(crate::flows::spec_has(rows, v.spec_ix() as int, n.spec_ix() as int));
        }
        if crate::flows::spec_has(rows, v.spec_ix() as int, n.spec_ix() as int) {
            let k = choose|k: int| 0 <= k < rows.len() && (#[trigger] rows[k]).0 as int == v.spec_ix() as int
                && rows[k].1 as int == n.spec_ix() as int;
            assert(rows[k] == (hits[k].var, hits[k].node));
            assert(spec_hit(hits, v.spec_ix() as int, n.spec_ix() as int));
        }
    }
    assert forall|v: usize, n: int| #[trigger] spec_rows_error(r, w, v, n) implies spec_has_ix(ids, v as int, n) by {
        assert(spec_hit(hits, v as int, n));
        let k = choose|k: int| 0 <= k < hits.len() && (#[trigger] hits[k]).var as int == v as int && hits[k].node as int == n;
        assert(spec_ix2(ids)[k] == spec_hit_rows(hits)[k]);
        assert(ids[k].0.spec_ix() as int == v as int && ids[k].1.spec_ix() as int == n);
    }
}

/// **The W0301 steps of the checker.** The steps of `rules::invalidation`
/// from the tables of `FnFacts`: the row form (`fact_rows`), the search
/// (`errors`) and the typed errors (`error_ids`). The result has the row
/// form of the tables, and the typed errors are exactly the W0301 errors
/// of the spec on it. `None` makes the checker stop: the facts are not well
/// formed.
pub fn thm_checker_errors<F: Fn(usize) -> Option<Vec<usize>>>(
    s: &W0301,
    t: &Tables,
    rank: &[usize],
    region: &F,
) -> (res: (FactRows, Option<Vec<(VarId, NodeId)>>))
    requires
        s.inv(),
        forall|v: usize| region.requires((v,)),
    ensures
        spec_rows_of(*t, res.0),
        res.1 matches Some(ids) ==> (forall|v: VarId, n: NodeId|
            #[trigger] spec_fact2(ids@, v, n) == spec_rows_error(res.0, s.facts, v.spec_ix(), n.spec_ix() as int)),
        res.1 matches Some(ids) ==> (forall|v: usize, n: int|
            #[trigger] spec_rows_error(res.0, s.facts, v, n) ==> spec_has_ix(ids@, v as int, n)),
{
    let r = fact_rows(t);
    let o = errors(s, &r, rank, region);
    match o {
        Some(x) => {
            let ids = error_ids(&x.hits);
            match ids {
                Some(e) => {
                    proof {
                        thm_error_ids_exact(r, s.facts, x.hits@, e@);
                    }
                    (r, Some(e))
                },
                None => (r, None),
            }
        },
        None => (r, None),
    }
}

/// **The typed facts of the flow analyses are exact.** The typed facts of a
/// list of pairs (`ids2`) have a fact `(v, n)` exactly when the list has
/// the pair of its indices.
pub proof fn thm_flow_ids_exact(p: Seq<(usize, usize)>, ids: Seq<(VarId, NodeId)>)
    requires
        spec_ix2(ids) == p,
    ensures
        forall|v: VarId, n: NodeId|
            #[trigger] spec_fact2(ids, v, n) == crate::flows::spec_has(p, v.spec_ix() as int, n.spec_ix() as int),
{
    assert forall|v: VarId, n: NodeId|
        #[trigger] spec_fact2(ids, v, n) == crate::flows::spec_has(p, v.spec_ix() as int, n.spec_ix() as int) by {
        lemma_rows_are_facts(ids, v, n);
    }
}

/// The keys of the diagnostics after the driver adds one for each index of
/// `out`: the keys `have`, then the key of each index of `out`.
pub open spec fn spec_added(want: Seq<Vec<u8>>, have: Seq<Vec<u8>>, out: Seq<usize>) -> Seq<Vec<u8>> {
    have + Seq::new(out.len(), |k: int| want[out[k] as int])
}

/// **The cover.** After the driver adds an error diagnostic with the key of
/// each index that `uncovered` gives, an error diagnostic holds each key of
/// `want`. So a body with a violation has an error, and the driver does not
/// accept it.
pub proof fn thm_cover(want: Seq<Vec<u8>>, have: Seq<Vec<u8>>, out: Seq<usize>)
    requires
        spec_uncovered(want, have, out),
    ensures
        forall|i: int| 0 <= i < want.len() ==> spec_has_key(spec_added(want, have, out), #[trigger] want[i]@),
{
    let a = spec_added(want, have, out);
    assert forall|i: int| 0 <= i < want.len() implies spec_has_key(a, #[trigger] want[i]@) by {
        if spec_has_key(have, want[i]@) {
            let j = choose|j: int| 0 <= j < have.len() && (#[trigger] have[j])@ == want[i]@;
            assert(a[j] == have[j]);
        } else {
            assert(spec_listed(out, i));
            let k = choose|k: int| 0 <= k < out.len() && out[k] as int == i;
            assert(a[have.len() + k] == want[i]);
        }
    }
}

// ---------------------------------------------------------------------------
// Vacuity guards
// ---------------------------------------------------------------------------

/// Vacuity guard of the row form: the tables with the one fact
/// `uses(v0, n1)` give the row `(0, 1)` and no other row of `uses`; the
/// typed fact is in the tables and `uses(v1, n0)` is not. A row form with
/// the fact dropped is not the row form of the tables.
pub fn ex_tables_not_vacuous() {
    let mut uses: Vec<(VarId, NodeId)> = Vec::new();
    uses.push((VarId(0), NodeId(1)));
    let e0: Vec<(NodeId, NodeId)> = Vec::new();
    let e1: Vec<(VarId, PlaceId)> = Vec::new();
    let e2: Vec<(NodeId, PlaceId)> = Vec::new();
    let e3: Vec<(NodeId, CapId)> = Vec::new();
    let e4: Vec<(CapId, PlaceId)> = Vec::new();
    let e5: Vec<(VarId, NodeId)> = Vec::new();
    let e6: Vec<(PlaceId, VarId)> = Vec::new();
    let e7: Vec<(PlaceId, NodeId)> = Vec::new();
    let e8: Vec<(TaskId, NodeId)> = Vec::new();
    let e9: Vec<(TaskId, VarId)> = Vec::new();
    let e10: Vec<(NodeId, VarId)> = Vec::new();
    let e11: Vec<(NodeId, PlaceId, u32)> = Vec::new();
    let e12: Vec<NodeId> = Vec::new();
    let e13: Vec<CapId> = Vec::new();
    let e14: Vec<(TaskId, PlaceId)> = Vec::new();
    let e15: Vec<(TaskId, TaskId)> = Vec::new();
    let e16: Vec<TaskId> = Vec::new();
    let e17: Vec<PlaceId> = Vec::new();
    let e18: Vec<(NodeId, u32, PlaceId)> = Vec::new();
    let e19: Vec<(NodeId, u32)> = Vec::new();
    let e20: Vec<TPlace> = Vec::new();
    let t = Tables {
        nodes: 2,
        roots: 0,
        tasks: 0,
        caps: 0,
        places: e20.as_slice(),
        vars: Vec::new(),
        root_kinds: Vec::new(),
        task_kinds: Vec::new(),
        cfg_edge: e0.as_slice(),
        points_into: e1.as_slice(),
        mutates_at: e2.as_slice(),
        releases_at: e2.as_slice(),
        lends_mut: e2.as_slice(),
        performs_at: e3.as_slice(),
        performs_once_at: e3.as_slice(),
        resumes_at: e3.as_slice(),
        footprint: e4.as_slice(),
        rebound_at: e5.as_slice(),
        uses: uses.as_slice(),
        moved_at: e5.as_slice(),
        scope_end: e5.as_slice(),
        overwrites: e5.as_slice(),
        unset_at: e5.as_slice(),
        empty_at: e5.as_slice(),
        unwound_at: e5.as_slice(),
        rest_linear: e5.as_slice(),
        renews_at: e5.as_slice(),
        spared_at: e5.as_slice(),
        owner: e6.as_slice(),
        moved_part: e7.as_slice(),
        spawned_at: e8.as_slice(),
        captures: e9.as_slice(),
        writes_via: e10.as_slice(),
        call_arg: e11.as_slice(),
        may_abort: e12.as_slice(),
        multi_at: e12.as_slice(),
        clause_multi: e13.as_slice(),
        body_multi: e13.as_slice(),
        reads_at: e2.as_slice(),
        joined_at: e8.as_slice(),
        task_reads: e14.as_slice(),
        task_writes: e14.as_slice(),
        mut_through: e9.as_slice(),
        kept: e14.as_slice(),
        spawns_in: e15.as_slice(),
        opaque: e16.as_slice(),
        declared_mut: e17.as_slice(),
        shared_root: e17.as_slice(),
        call_mut: e11.as_slice(),
        arg_at: e18.as_slice(),
        param_in: e18.as_slice(),
        uniq_param: e19.as_slice(),
        arg_aliased: e19.as_slice(),
        ref_at: e2.as_slice(),
        ref_in: e2.as_slice(),
    };
    let r = fact_rows(&t);
    proof {
        assert(t.uses@ =~= seq![(VarId(0), NodeId(1))]);
        assert(r.uses@ =~= seq![(0usize, 1usize)]);
        thm_rows_are_the_tables(t, r);
        assert(spec_fact2(t.uses@, VarId(0), NodeId(1))) by {
            assert(t.uses@[0] == (VarId(0), NodeId(1)));
        }
        assert(!spec_fact2(t.uses@, VarId(1), NodeId(0)));
        assert(crate::flows::spec_has(r.uses@, 0, 1));
        assert(!crate::flows::spec_has(r.uses@, 1, 0));
        // A row form with no row of `uses` is not the row form of the tables.
        assert(spec_ix2(t.uses@) != Seq::<(usize, usize)>::empty()) by {
            assert(spec_ix2(t.uses@).len() == 1);
        }
    }
}

/// Vacuity guard of the typed errors: on the rows of
/// `let a; let r = &a; end a; read r` (`copies_link::ex_rows`), the typed
/// errors of the checker have the fact `error(v0, n1)`.
pub fn ex_error_ids_not_vacuous() {
    let r = ex_rows(true);
    let w = w_facts(&r);
    proof {
        lemma_ex_invalidated(w);
        let gw = spec_wgen_of(w, 2, 0);
        assert(gw[0]);
        assert(crate::flows::spec_has(r.cfg_edge@, 0, 1)) by {
            assert(r.cfg_edge@[0] == (0usize, 1usize));
        }
        assert(crate::flows::spec_has(r.uses@, 0, 1)) by {
            assert(r.uses@[0] == (0usize, 1usize));
        }
        assert forall|s: Set<int>| #[trigger] spec_rows_closed(r, gw, 0, s) implies s.contains(1) by {
            assert(0 <= 0 < gw.len() && gw[0] && crate::flows::spec_has(r.cfg_edge@, 0, 1));
        }
        assert(spec_rows_error(r, w, 0, 1));
    }
    let rank: Vec<usize> = Vec::new();
    let no_region = |v: usize| -> (o: Option<Vec<usize>>) { None };
    match W0301::new(w) {
        Some(s) => {
            let o = errors(&s, &r, rank.as_slice(), &no_region);
            proof {
                assert(crate::flows::spec_pairs_in(r.cfg_edge@, 2, 2)) by {
                    assert(r.cfg_edge@[0] == (0usize, 1usize));
                }
                assert(crate::flows::spec_pairs_in(r.uses@, 2, 2)) by {
                    assert(r.uses@[0] == (0usize, 1usize));
                }
                assert(spec_search_in(r));
            }
            match o {
                Some(x) => {
                    match error_ids(&x.hits) {
                        Some(e) => {
                            proof {
                                thm_error_ids_exact(r, w, x.hits@, e@);
                                assert(VarId(0).spec_ix() == 0usize && NodeId(1).spec_ix() == 1usize);
                                assert(spec_fact2(e@, VarId(0), NodeId(1)));
                            }
                        },
                        None => {
                            proof {
                                // Each hit has an index below 2.
                                assert(spec_fit2(spec_hit_rows(x.hits@))) by {
                                    assert forall|k: int| 0 <= k < spec_hit_rows(x.hits@).len() implies
                                        (#[trigger] spec_hit_rows(x.hits@)[k]).0 <= u32::MAX
                                        && spec_hit_rows(x.hits@)[k].1 <= u32::MAX by {
                                        let h = x.hits@[k];
                                        if !(h.var <= u32::MAX && h.node <= u32::MAX) {
                                            assert(spec_hit(x.hits@, h.var as int, h.node as int));
                                            assert(spec_rows_error(r, w, h.var, h.node as int));
                                            assert(crate::flows::spec_has(r.uses@, h.var as int, h.node as int));
                                            assert(r.uses@[0] == (0usize, 1usize));
                                        }
                                    }
                                }
                                assert(false);
                            }
                        },
                    }
                },
                None => {
                    proof {
                        assert(false);
                    }
                },
            }
        },
        None => {},
    }
}

/// Vacuity guard of the cover: with the keys `a` and `b` of violations and
/// only `a` in the diagnostics, `uncovered` gives exactly the index of `b`.
pub fn ex_cover_not_vacuous() {
    let mut ka: Vec<u8> = Vec::new();
    ka.push(97u8);
    let mut kb: Vec<u8> = Vec::new();
    kb.push(98u8);
    let mut ka2: Vec<u8> = Vec::new();
    ka2.push(97u8);
    let mut want: Vec<Vec<u8>> = Vec::new();
    want.push(ka);
    want.push(kb);
    let mut have: Vec<Vec<u8>> = Vec::new();
    have.push(ka2);
    let out = uncovered(&want, &have);
    proof {
        assert(spec_has_key(have@, want@[0]@)) by {
            assert(have@[0]@ =~= want@[0]@);
        }
        assert(!spec_has_key(have@, want@[1]@)) by {
            if spec_has_key(have@, want@[1]@) {
                let j = choose|j: int| 0 <= j < have@.len() && (#[trigger] have@[j])@ == want@[1]@;
                assert(have@[j]@[0] == 97u8);
            }
        }
        assert(spec_listed(out@, 1));
        assert(!spec_listed(out@, 0));
        thm_cover(want@, have@, out@);
    }
}

} // verus!
