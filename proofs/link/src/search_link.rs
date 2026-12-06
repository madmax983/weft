//! # L-search. The W0301 decision of the checker
//!
//! Track P, "The W0301 search as built" (`docs/plan/core-ir.md` 6). The
//! checker decides W0301 with the verified `w0301_search::errors`. Its
//! postcondition is the relation of the spec on the rows
//! (`spec_rows_error`). This file joins that postcondition to the theorems of
//! the certificates:
//!
//! * `thm_search_accepts`: when the checker reports no W0301 hit for a
//!   reference, the rows have no W0301 error of the spec for it. So a body
//!   that the checker accepts is safe for W0301 also where no certificate
//!   ran.
//! * `thm_search_is_the_facts_relation`: on the copies of the rows, the hits
//!   are the W0301 error of the facts that the borrowing mirror is checked
//!   against (`spec_f_error`, the relation of `thm_refines_sound`).
//! * `thm_search_agrees_all` and `thm_search_agrees_pruned`: where the
//!   checks of the certificate pass, the checker reports no W0301 hit. The
//!   checker and the certificate do not disagree.
//! * The vacuity guard `ex_search_not_vacuous`: on the rows of
//!   `let a; let r = &a; end a; read r`, a result of `errors` has the hit at
//!   the read, and on the rows without the edge, no hit.

use vstd::prelude::*;
use crate::copies::*;
use crate::copies_link::{ex_rows, thm_copies_w0301_all, thm_copies_w0301_pruned};
use crate::glue::*;
use crate::glue_link::lemma_ex_invalidated;
use crate::ir_embed::{spec_accepts, EmbedBody};
use crate::ir_refine::{spec_f_error, spec_ir_rest, spec_refines, FactGraph, Refinement};
use crate::w0301::{WFacts, W0301};
use crate::w0301_search::*;

verus! {

/// The hits `hits` are exactly the W0301 errors of the spec on the rows
/// `r`: the postcondition of `errors`.
pub open spec fn spec_decides(r: FactRows, w: WFacts, hits: Seq<WHit>) -> bool {
    forall|v: usize, n: int|
        #![trigger spec_hit(hits, v as int, n)]
        #![trigger spec_rows_error(r, w, v, n)]
        spec_hit(hits, v as int, n) == spec_rows_error(r, w, v, n)
}

/// The result of `errors` decides W0301 on the rows. This is the
/// postcondition, as a statement about the exec function.
pub fn thm_search_decides<F: Fn(usize) -> Option<Vec<usize>>>(s: &W0301, r: &FactRows, rank: &[usize], region: &F) -> (res: Option<WSearch>)
    requires
        s.inv(),
        forall|v: usize| region.requires((v,)),
    ensures
        res matches Some(o) ==> spec_decides(*r, s.facts, o.hits@),
{
    errors(s, r, rank, region)
}

/// **The checker accepts.** If the hits decide W0301 on the rows and have
/// no hit of the reference `v`, the rows have no W0301 error of the spec of
/// `v`.
pub proof fn thm_search_accepts(r: FactRows, w: WFacts, hits: Seq<WHit>, v: usize)
    requires
        spec_decides(r, w, hits),
        forall|i: int| 0 <= i < hits.len() ==> (#[trigger] hits[i]).var != v,
    ensures
        forall|n: int| !#[trigger] spec_rows_error(r, w, v, n),
{
    assert forall|n: int| !#[trigger] spec_rows_error(r, w, v, n) by {
        if spec_rows_error(r, w, v, n) {
            assert(spec_hit(hits, v as int, n));
        }
    }
}

/// **The relation of the facts.** On the copies of the rows (`w_facts`,
/// `fact_graph`) with the gen sets of the spec, the hits are the W0301
/// error of the facts that `refines` and the model theorems are about.
pub proof fn thm_search_is_the_facts_relation(
    r: FactRows,
    gen: Seq<(usize, usize)>,
    w: WFacts,
    g: FactGraph,
    hits: Seq<WHit>,
    v: usize,
    n: int,
)
    requires
        spec_decides(r, w, hits),
        spec_graph_of(r, gen, g),
        spec_gens_exact(w, g),
    ensures
        spec_hit(hits, v as int, n) == spec_f_error(g, v, n),
{
    lemma_rows_error(r, gen, g, w, v, n);
    lemma_raw_error(w, g, v, n);
}

/// **All bodies of a component.** With the checks of
/// `thm_copies_w0301_all`, the checker reports no W0301 hit on the rows.
pub proof fn thm_search_agrees_all(
    r: FactRows,
    gen: Seq<(usize, usize)>,
    w: WFacts,
    f: FactGraph,
    bs: Seq<EmbedBody>,
    rs: Seq<Refinement>,
    cover: Seq<bool>,
    hits: Seq<WHit>,
)
    requires
        spec_decides(r, w, hits),
        spec_w_of(r, w),
        spec_graph_of(r, gen, f),
        bs.len() == rs.len(),
        forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_refines(f, bs[k], rs[k]),
        forall|k: int| 0 <= k < bs.len() ==> #[trigger] spec_accepts(bs[k]),
        spec_ir_cover(rs, f.nodes@.len() as int, cover),
        spec_ir_rest(f, cover),
        spec_gens_exact(w, f),
    ensures
        forall|v: usize, n: int| !#[trigger] spec_hit(hits, v as int, n),
{
    thm_copies_w0301_all(r, gen, w, f, bs, rs, cover);
    assert forall|v: usize, n: int| !#[trigger] spec_hit(hits, v as int, n) by {
        assert(!spec_rows_error(r, w, v, n));
    }
}

/// **The rows that the checker reports on.** With the checks of
/// `thm_copies_w0301_pruned`, the checker reports no W0301 hit on the rows
/// after the prune step.
pub proof fn thm_search_agrees_pruned(
    wc: WFacts,
    fc: FactGraph,
    rp: FactRows,
    gp: Seq<(usize, usize)>,
    wp: WFacts,
    fp: FactGraph,
    bs: Seq<EmbedBody>,
    rs: Seq<Refinement>,
    cover: Seq<bool>,
    hits: Seq<WHit>,
)
    requires
        spec_decides(rp, wp, hits),
        spec_w_of(rp, wp),
        spec_graph_of(rp, gp, fp),
        bs.len() == rs.len(),
        forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_refines(fc, bs[k], rs[k]),
        forall|k: int| 0 <= k < bs.len() ==> #[trigger] spec_accepts(bs[k]),
        spec_ir_cover(rs, fc.nodes@.len() as int, cover),
        spec_ir_rest(fc, cover),
        spec_gens_exact(wc, fc),
        spec_gens_exact(wp, fp),
        spec_ir_same(fc, fp),
    ensures
        forall|v: usize, n: int| !#[trigger] spec_hit(hits, v as int, n),
{
    thm_copies_w0301_pruned(wc, fc, rp, gp, wp, fp, bs, rs, cover);
    assert forall|v: usize, n: int| !#[trigger] spec_hit(hits, v as int, n) by {
        assert(!spec_rows_error(rp, wp, v, n));
    }
}

/// Vacuity guard of the decision. On the rows of the example (the end of
/// the scope of `a` at node 0 invalidates `r`, and node 1 uses `r`), each
/// result that decides W0301 has the hit `(0, 1)`, and so has the result of
/// `errors` when the facts are well formed. On the rows without the edge
/// `0 -> 1`, no result that decides W0301 has a hit at node 1.
pub fn ex_search_not_vacuous() {
    let r = ex_rows(true);
    let w = w_facts(&r);
    let lost = ex_rows(false);
    let wl = w_facts(&lost);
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
        assert forall|hits: Seq<WHit>| spec_decides(r, w, hits) implies #[trigger] spec_hit(hits, 0, 1) by {}
        // With no edge, the empty set is closed: no error at node 1.
        let gl = spec_wgen_of(wl, 2, 0);
        assert(spec_rows_closed(lost, gl, 0, Set::<int>::empty()));
        assert(!spec_rows_error(lost, wl, 0, 1));
        assert forall|hits: Seq<WHit>| spec_decides(lost, wl, hits) implies !#[trigger] spec_hit(hits, 0, 1) by {}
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
                    proof {
                        assert(spec_hit(x.hits@, 0, 1));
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

} // verus!
