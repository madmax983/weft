//! # L-copies. The copies of the facts
//!
//! Track P, "Fact copies as built" (`docs/plan/core-ir.md` 6). The theorems
//! of `glue_link.rs` are about the flat forms of the facts: the input
//! relations of `invalidated_at` ([`WFacts`]), the W0301 facts of a
//! component ([`FactGraph`]) and the facts of the flow analyses
//! ([`FlowFacts`]). The checker makes these forms with the verified copies
//! of `crates/weft-verified/src/copies.rs` from one row form of its facts
//! ([`FactRows`]). This file joins the postconditions of the copies to the
//! theorems, so that the theorems are about the rows of the checker:
//!
//! * `thm_copies_w0301_all`: when each body of a component passes its
//!   checks, the rows of the component have no W0301 error of the spec
//!   (`spec_rows_error`, on `cfg_edge`, `uses`, `rebound_at` and the input
//!   relations of `invalidated_at` of the rows).
//! * `thm_copies_w0301_pruned`: the same for the rows after the prune step,
//!   the rows that the checker reports on.
//! * `thm_copies_effects_pruned`: the facts of the flow analyses of the
//!   rows after the prune step have no `unconsumed`, `overwritten`,
//!   `abort_unhandled`, `use_after_move` or `live_across_multi`.
//! * `lemma_island_mapped`: each node of the island of a body is in the map
//!   of the body (`body_map`), so the cover holds it.
//! * The vacuity guards `ex_copies_not_vacuous` and
//!   `ex_flow_copy_not_vacuous`.

use vstd::prelude::*;
use crate::copies::*;
use crate::eff_embed::{spec_eff_ok, VProg};
use crate::eff_refine::{spec_eff_moves_rest, spec_eff_refines, spec_eff_rest, EffRefinement};
use crate::flows::FlowFacts;
use crate::flows_linear::{spec_abort_unhandled, spec_overwritten, spec_unconsumed};
use crate::flows_moves::spec_use_after_move;
use crate::flows_multi::spec_live_across_multi;
use crate::glue::*;
use crate::glue_link::{lemma_ex_invalidated, thm_glue_effects_pruned, thm_glue_w0301_all, thm_glue_w0301_pruned};
use crate::ir_embed::{spec_accepts, EmbedBody};
use crate::ir_refine::{spec_ir_rest, spec_mapped, spec_refines, FactGraph, Refinement};
use crate::w0301::WFacts;

verus! {

// ---------------------------------------------------------------------------
// W0301
// ---------------------------------------------------------------------------

/// **All bodies of a component, on the rows.** If the input relations `w`
/// and the W0301 facts `f` are the copies of the rows `r` (`w_facts`,
/// `fact_graph`), and the checks of `thm_glue_w0301_all` pass, then no node
/// has the W0301 error of the spec on the rows.
pub proof fn thm_copies_w0301_all(
    r: FactRows,
    gen: Seq<(usize, usize)>,
    w: WFacts,
    f: FactGraph,
    bs: Seq<EmbedBody>,
    rs: Seq<Refinement>,
    cover: Seq<bool>,
)
    requires
        spec_w_of(r, w),
        spec_graph_of(r, gen, f),
        bs.len() == rs.len(),
        forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_refines(f, bs[k], rs[k]),
        forall|k: int| 0 <= k < bs.len() ==> #[trigger] spec_accepts(bs[k]),
        spec_ir_cover(rs, f.nodes@.len() as int, cover),
        spec_ir_rest(f, cover),
        spec_gens_exact(w, f),
    ensures
        forall|v: usize, n: int| !#[trigger] spec_rows_error(r, w, v, n),
{
    thm_glue_w0301_all(w, f, bs, rs, cover);
    assert forall|v: usize, n: int| !#[trigger] spec_rows_error(r, w, v, n) by {
        lemma_rows_error(r, gen, f, w, v, n);
    }
}

/// **The rows that the checker reports on.** With `thm_glue_w0301_pruned`,
/// and the input relations `wp` and the W0301 facts `fp` after the prune
/// step as the copies of the rows `rp` after the prune step, no node has the
/// W0301 error of the spec on the rows `rp`.
pub proof fn thm_copies_w0301_pruned(
    wc: WFacts,
    fc: FactGraph,
    rp: FactRows,
    gp: Seq<(usize, usize)>,
    wp: WFacts,
    fp: FactGraph,
    bs: Seq<EmbedBody>,
    rs: Seq<Refinement>,
    cover: Seq<bool>,
)
    requires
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
        forall|v: usize, n: int| !#[trigger] spec_rows_error(rp, wp, v, n),
{
    thm_glue_w0301_pruned(wc, fc, wp, fp, bs, rs, cover);
    assert forall|v: usize, n: int| !#[trigger] spec_rows_error(rp, wp, v, n) by {
        lemma_rows_error(rp, gp, fp, wp, v, n);
    }
}

// ---------------------------------------------------------------------------
// W0601, W0602, W0302, W0501, W0502, W0503
// ---------------------------------------------------------------------------

/// **The rows that the checker reports on (effects).** If the facts of the
/// flow analyses `fp` are the copy of the rows `rp` after the prune step
/// (`flow_facts`: each relation is the list of rows, and each flag list has
/// a flag exactly at the indices of its rows), and the checks of
/// `thm_glue_effects_pruned` pass, then the copy of the rows has no
/// `unconsumed`, `overwritten`, `abort_unhandled`, `use_after_move` or
/// `live_across_multi`.
pub proof fn thm_copies_effects_pruned(
    rp: FactRows,
    fc: &FlowFacts,
    fp: &FlowFacts,
    ps: Seq<VProg>,
    rs: Seq<EffRefinement>,
    cover: Seq<bool>,
)
    requires
        spec_flow_of(rp, *fp),
        ps.len() == rs.len(),
        forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_eff_refines(fc, ps[k], rs[k]) && spec_eff_ok(ps[k]),
        forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_eff_moves_rest(fc, rs[k]),
        spec_eff_cover(rs, fc.nodes as int, cover),
        spec_eff_rest(fc, cover),
        spec_eff_same(fc, fp),
    ensures
        forall|v: int, n: int| !#[trigger] spec_unconsumed(fp, v, n),
        forall|v: int, n: int| !#[trigger] spec_overwritten(fp, v, n),
        forall|v: int, n: int| !#[trigger] spec_abort_unhandled(fp, v, n),
        forall|v: int, n: int| !#[trigger] spec_use_after_move(fp, v, n),
        forall|v: int, n: int| !#[trigger] spec_live_across_multi(fp, v, n),
{
    thm_glue_effects_pruned(fc, fp, ps, rs, cover);
}

// ---------------------------------------------------------------------------
// The map of a body
// ---------------------------------------------------------------------------

/// Each node of the island of a body is in the map of the body
/// (`body_map`).
pub proof fn lemma_island_mapped(
    len: nat,
    nodes: Seq<usize>,
    landings: Seq<(usize, usize)>,
    vars: Seq<(usize, usize)>,
    inert: Seq<bool>,
    r: Refinement,
    i: int,
)
    requires
        spec_map_of(len, nodes, landings, vars, inert, r),
        0 <= i < nodes.len(),
        nodes.len() <= usize::MAX,
    ensures
        nodes[i] < len,
        spec_mapped(r, nodes[i] as int),
{
    let rows = spec_pos(nodes) + landings;
    assert(rows[i] == (nodes[i], i as usize));
    assert(rows[i].1 as int == i);
    assert(rows[i].0 < r.node_of@.len());
    assert(crate::flows::spec_has(rows, nodes[i] as int, i));
}

// ---------------------------------------------------------------------------
// Vacuity guards
// ---------------------------------------------------------------------------

/// The rows of the example: two nodes, a reference `0` into the place of
/// the local `1`, the end of the local at node 0, and a use of the
/// reference at node 1. With `edge`, the edge `0 -> 1`.
pub fn ex_rows(edge: bool) -> (r: FactRows)
    ensures
        r.nodes == 2,
        r.vars == 2,
        r.places@.len() == 1,
        r.points_into@ == seq![(0usize, 0usize)],
        r.owner@ == seq![(0usize, 1usize)],
        r.scope_end@ == seq![(1usize, 0usize)],
        r.uses@ == seq![(0usize, 1usize)],
        r.rebound_at@.len() == 0,
        edge ==> r.cfg_edge@ == seq![(0usize, 1usize)],
        !edge ==> r.cfg_edge@.len() == 0,
        r.may_abort@ == seq![1usize],
        r.multi_at@.len() == 0,
        r.clause_multi@.len() == 0,
        r.body_multi@.len() == 0,
{
    let mut places: Vec<RowPlace> = Vec::new();
    places.push(RowPlace { root: 0, parent: None, steps: Vec::new(), wildcard: false, one_place: false });
    let mut points_into: Vec<(usize, usize)> = Vec::new();
    points_into.push((0, 0));
    let mut owner: Vec<(usize, usize)> = Vec::new();
    owner.push((0, 1));
    let mut scope_end: Vec<(usize, usize)> = Vec::new();
    scope_end.push((1, 0));
    let mut uses: Vec<(usize, usize)> = Vec::new();
    uses.push((0, 1));
    let mut cfg_edge: Vec<(usize, usize)> = Vec::new();
    if edge {
        cfg_edge.push((0, 1));
    }
    let mut may_abort: Vec<usize> = Vec::new();
    may_abort.push(1);
    let mut linear: Vec<bool> = Vec::new();
    linear.push(false);
    linear.push(false);
    let r = FactRows {
        nodes: 2,
        vars: 2,
        roots: 1,
        tasks: 0,
        caps: 0,
        places,
        linear,
        has_on_abort: Vec::new(),
        once: Vec::new(),
        immovable: Vec::new(),
        cfg_edge,
        points_into,
        mutates_at: Vec::new(),
        performs_at: Vec::new(),
        performs_once_at: Vec::new(),
        footprint: Vec::new(),
        rebound_at: Vec::new(),
        uses,
        moved_at: Vec::new(),
        scope_end,
        overwrites: Vec::new(),
        unset_at: Vec::new(),
        empty_at: Vec::new(),
        unwound_at: Vec::new(),
        owner,
        moved_part: Vec::new(),
        rest_linear: Vec::new(),
        renews_at: Vec::new(),
        releases_at: Vec::new(),
        spared_at: Vec::new(),
        resumes_at: Vec::new(),
        spawned_at: Vec::new(),
        captures: Vec::new(),
        lends_mut: Vec::new(),
        writes_via: Vec::new(),
        call_arg: Vec::new(),
        may_abort,
        multi_at: Vec::new(),
        clause_multi: Vec::new(),
        body_multi: Vec::new(),
    };
    proof {
        assert(r.points_into@ =~= seq![(0usize, 0usize)]);
        assert(r.owner@ =~= seq![(0usize, 1usize)]);
        assert(r.scope_end@ =~= seq![(1usize, 0usize)]);
        assert(r.uses@ =~= seq![(0usize, 1usize)]);
        assert(r.may_abort@ =~= seq![1usize]);
        if edge {
            assert(r.cfg_edge@ =~= seq![(0usize, 1usize)]);
        }
    }
    r
}

/// Vacuity guard of the W0301 copies: on the rows of the example, the
/// copies exist, and the W0301 error of the spec on the rows holds at node
/// 1 (so the conclusions of the theorems above are not empty). The copy of
/// the rows without the edge is not a copy of the rows with the edge: a
/// dropped row breaks `spec_graph_of`.
pub fn ex_copies_not_vacuous() {
    let r = ex_rows(true);
    let gen: Vec<(usize, usize)> = Vec::new();
    let w = w_facts(&r);
    let g = fact_graph(&r, &gen);
    let lost_rows = ex_rows(false);
    let lost = fact_graph(&lost_rows, &gen);
    proof {
        assert(crate::flows::spec_pairs_in(r.cfg_edge@, 2, 2)) by {
            assert(r.cfg_edge@[0] == (0usize, 1usize));
        }
        assert(crate::flows::spec_pairs_in(r.uses@, 2, 2)) by {
            assert(r.uses@[0] == (0usize, 1usize));
        }
        assert(spec_graph_in(r, gen@));
        assert(g is Some);
        assert(crate::flows::spec_pairs_in(lost_rows.uses@, 2, 2)) by {
            assert(lost_rows.uses@[0] == (0usize, 1usize));
        }
        assert(spec_graph_in(lost_rows, gen@));
        assert(lost is Some);
        // The error of the spec on the rows holds at node 1.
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
        // A dropped edge: the copy of the rows without it is no copy of r.
        let lg = lost->Some_0;
        assert(!lg.nodes@[0].succs@.contains(1usize));
        assert(!spec_graph_of(r, gen@, lg));
    }
}

/// Vacuity guard of the flow copy: the copy of the rows of the example has
/// the flag `may_abort` at node 1 only, and rows with a node out of range
/// have no copy.
pub fn ex_flow_copy_not_vacuous() {
    let r = ex_rows(true);
    let f = flow_facts(&r);
    let mut bad: Vec<usize> = Vec::new();
    bad.push(5);
    let flags = flags_of(2, &bad);
    proof {
        assert(spec_lists_in(r));
        assert(f is Some);
        let ff = f->Some_0;
        assert(spec_item(r.may_abort@, 1)) by {
            assert(r.may_abort@[0] == 1usize);
        }
        assert(crate::flows::spec_flag(ff.may_abort@, 1));
        assert(!spec_item(r.may_abort@, 0));
        assert(!crate::flows::spec_flag(ff.may_abort@, 0));
        if flags is Some {
            let m = flags->Some_0;
            assert(spec_item(bad@, 5)) by {
                assert(bad@[0] == 5usize);
            }
            assert(crate::flows::spec_flag(m@, 5));
            assert(false);
        }
    }
}

} // verus!
