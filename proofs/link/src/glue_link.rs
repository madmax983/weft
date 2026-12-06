//! # L-glue-in. The glue inputs of the certificates
//!
//! Track P, "Glue inputs as built" (`docs/plan/core-ir.md` 6). The
//! theorems of `refine_link.rs` and `eff_refine_link.rs` are about the
//! facts of a component before the prune step, with three inputs from glue
//! code: the gen sets of the checker, the cover (the nodes in a body) and
//! the facts themselves (the checker reports on the facts after the prune
//! step). The verified checks of `crates/weft-verified/src/glue.rs` check
//! these inputs on each component. This file joins the checks to the
//! theorems:
//!
//! * `thm_glue_w0301_raw`: the theorem of one body (`thm_refines_body_sound`)
//!   with `gens_exact`: the error is the W0301 error of `spec/weft.dl` with
//!   `invalidated_at` from the input relations (`points_into`, `mutates_at`,
//!   `frees_at` and the other relations of the nine rules), not from the
//!   gen sets of the checker.
//! * `thm_glue_w0301_all`: when each body of the component passes `refines`
//!   and `accepts`, the cover is that of the maps of the bodies (`ir_cover`)
//!   and the component passes `ir_rest` and `gens_exact`, no node of the
//!   component has a W0301 error of the spec.
//! * `thm_glue_w0301_pruned`: with `ir_same_verdict` and `gens_exact` on the
//!   facts after the prune step, the facts that the checker reports on have
//!   no W0301 error of the spec.
//! * `thm_glue_effects_all` and `thm_glue_effects_pruned`: the same for
//!   W0601, W0602, W0302, W0501, W0502 and W0503, with `eff_moves_rest`
//!   (`affine_link::thm_eff_moves_model`), `eff_cover`, `eff_rest` and
//!   `eff_same_verdict`.
//! * The vacuity guards `ex_gens_exact_not_vacuous`, `ex_cover_not_vacuous`
//!   and `ex_same_not_vacuous`.

use vstd::prelude::*;
use crate::dataflow::{spec_closed, spec_edge, spec_in_lfp};
use crate::eff_embed::{spec_eff_ok, VProg};
use crate::eff_refine::{
    spec_covered as spec_eff_covered, spec_eff_mapped, spec_eff_moves, spec_eff_moves_rest, spec_eff_refines, spec_eff_rest,
    spec_moves_ok, spec_rest_ok, EffRefinement,
};
use crate::eff_refine_link::thm_eff_refines_sound;
use crate::flows::FlowFacts;
use crate::flows_linear::{spec_abort_unhandled, spec_overwritten, spec_unconsumed};
use crate::flows_moves::spec_use_after_move;
use crate::flows_multi::spec_live_across_multi;
use crate::glue::*;
use crate::ir_embed::{spec_accepts, EmbedBody};
use crate::ir_refine::{
    spec_covered, spec_f_error, spec_fkill_of, spec_fsucc, spec_ir_rest, spec_mapped, spec_refines,
    FactGraph, FactNode, Refinement,
};
use crate::refine_link::thm_refines_sound;
use crate::w0301::{s_invalidated_at, s_rule2, WFacts, WPlace};

verus! {

// ---------------------------------------------------------------------------
// W0301
// ---------------------------------------------------------------------------

/// **One body, with the gen sets of the spec.** If the mirror passes
/// `refines` and `accepts`, the component passes `ir_rest`, and the gen sets
/// of the facts are `invalidated_at` of the spec on the input relations `w`
/// (`gens_exact`), then no node of the body and no node in no body has the
/// W0301 error of `spec/weft.dl` on the input relations.
pub proof fn thm_glue_w0301_raw(w: WFacts, f: FactGraph, b: EmbedBody, r: Refinement, cover: Seq<bool>)
    requires
        spec_refines(f, b, r),
        spec_accepts(b),
        spec_ir_rest(f, cover),
        spec_gens_exact(w, f),
    ensures
        forall|v: usize, n: int| spec_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_raw_error(w, f, v, n),
{
    thm_refines_sound(f, b, r);
    assert forall|v: usize, n: int| spec_mapped(r, n) || !spec_covered(cover, n) implies !#[trigger] spec_raw_error(w, f, v, n) by {
        lemma_raw_error(w, f, v, n);
    }
}

/// **All bodies of a component.** If the mirror of each body passes
/// `refines` and `accepts`, the cover is that of the maps of the bodies
/// (`ir_cover`), and the component passes `ir_rest` and `gens_exact`, then
/// no node has the W0301 error of the spec on the input relations.
pub proof fn thm_glue_w0301_all(w: WFacts, f: FactGraph, bs: Seq<EmbedBody>, rs: Seq<Refinement>, cover: Seq<bool>)
    requires
        bs.len() == rs.len(),
        forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_refines(f, bs[k], rs[k]),
        forall|k: int| 0 <= k < bs.len() ==> #[trigger] spec_accepts(bs[k]),
        spec_ir_cover(rs, f.nodes@.len() as int, cover),
        spec_ir_rest(f, cover),
        spec_gens_exact(w, f),
    ensures
        forall|v: usize, n: int| !#[trigger] spec_raw_error(w, f, v, n),
{
    assert forall|v: usize, n: int| !#[trigger] spec_raw_error(w, f, v, n) by {
        lemma_raw_error(w, f, v, n);
        if spec_f_error(f, v, n) {
            if spec_covered(cover, n) {
                assert(cover[n]);
                assert(spec_some_maps(rs, n));
                let k = choose|k: int| 0 <= k < rs.len() && #[trigger] spec_mapped(rs[k], n);
                assert(spec_refines(f, bs[k], rs[k]));
                assert(spec_accepts(bs[k]));
                thm_refines_sound(f, bs[k], rs[k]);
            }
        }
    }
}

/// **The facts that the checker reports on.** With `thm_glue_w0301_all` on
/// the facts `fc` before the prune step, `gens_exact` on the facts `fp`
/// after it, and `ir_same_verdict`, the facts after the prune step have no
/// W0301 error of the spec on their input relations `wp`.
pub proof fn thm_glue_w0301_pruned(
    wc: WFacts,
    fc: FactGraph,
    wp: WFacts,
    fp: FactGraph,
    bs: Seq<EmbedBody>,
    rs: Seq<Refinement>,
    cover: Seq<bool>,
)
    requires
        bs.len() == rs.len(),
        forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_refines(fc, bs[k], rs[k]),
        forall|k: int| 0 <= k < bs.len() ==> #[trigger] spec_accepts(bs[k]),
        spec_ir_cover(rs, fc.nodes@.len() as int, cover),
        spec_ir_rest(fc, cover),
        spec_gens_exact(wc, fc),
        spec_gens_exact(wp, fp),
        spec_ir_same(fc, fp),
    ensures
        forall|v: usize, n: int| !#[trigger] spec_raw_error(wp, fp, v, n),
{
    thm_glue_w0301_all(wc, fc, bs, rs, cover);
    assert forall|v: usize, n: int| !#[trigger] spec_raw_error(wp, fp, v, n) by {
        lemma_raw_error(wp, fp, v, n);
        if spec_f_error(fp, v, n) {
            assert(spec_ir_any(fp, v));
            assert(spec_ir_any(fc, v));
            let m = choose|m: int| #[trigger] spec_f_error(fc, v, m);
            lemma_raw_error(wc, fc, v, m);
            assert(!spec_raw_error(wc, fc, v, m));
        }
    }
}

// ---------------------------------------------------------------------------
// W0601, W0602, W0501
// ---------------------------------------------------------------------------

/// **All bodies of a component (effects).** If the mirror of each body
/// passes `eff_check`, `eff_refines` and `eff_moves_rest`, the cover is that of
/// the maps of the bodies (`eff_cover`), and the component passes
/// `eff_rest`, then no node has `unconsumed`, `overwritten`,
/// `abort_unhandled`, `use_after_move` or `live_across_multi`.
pub proof fn thm_glue_effects_all(f: &FlowFacts, ps: Seq<VProg>, rs: Seq<EffRefinement>, cover: Seq<bool>)
    requires
        ps.len() == rs.len(),
        forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_eff_refines(f, ps[k], rs[k]) && spec_eff_ok(ps[k]),
        forall|k: int| 0 <= k < rs.len() ==> #[trigger] spec_eff_moves_rest(f, rs[k]),
        spec_eff_cover(rs, f.nodes as int, cover),
        spec_eff_rest(f, cover),
    ensures
        forall|v: int, n: int| !#[trigger] spec_unconsumed(f, v, n),
        forall|v: int, n: int| !#[trigger] spec_overwritten(f, v, n),
        forall|v: int, n: int| !#[trigger] spec_abort_unhandled(f, v, n),
        forall|v: int, n: int| !#[trigger] spec_use_after_move(f, v, n),
        forall|v: int, n: int| !#[trigger] spec_live_across_multi(f, v, n),
{
    assert forall|v: int, n: int|
        !spec_unconsumed(f, v, n) && !spec_overwritten(f, v, n) && !spec_abort_unhandled(f, v, n)
            && !spec_use_after_move(f, v, n) && !spec_live_across_multi(f, v, n) by {
        if spec_eff_covered(cover, n) {
            assert(cover[n]);
            assert(spec_some_eff_maps(rs, n));
            let k = choose|k: int| 0 <= k < rs.len() && #[trigger] spec_eff_mapped(rs[k], n);
            assert(spec_eff_refines(f, ps[k], rs[k]) && spec_eff_ok(ps[k]));
            thm_eff_refines_sound(f, ps[k], rs[k]);
            assert(spec_eff_moves_rest(f, rs[k]));
            crate::affine_link::thm_eff_moves_model(f, ps[k], rs[k]);
            assert(spec_eff_moves(f, rs[k]));
            assert(spec_moves_ok(f, v, n));
        } else {
            assert(spec_rest_ok(f, v, n));
        }
    }
}

/// **The facts that the checker reports on (effects).** With
/// `thm_glue_effects_all` on the facts mirror `fc` before the prune step
/// and `eff_same_verdict`, the facts mirror `fp` after it has no
/// `unconsumed`, `overwritten`, `abort_unhandled`, `use_after_move` or
/// `live_across_multi`.
pub proof fn thm_glue_effects_pruned(
    fc: &FlowFacts,
    fp: &FlowFacts,
    ps: Seq<VProg>,
    rs: Seq<EffRefinement>,
    cover: Seq<bool>,
)
    requires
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
    thm_glue_effects_all(fc, ps, rs, cover);
    assert forall|v: int, n: int|
        !spec_unconsumed(fp, v, n) && !spec_overwritten(fp, v, n) && !spec_abort_unhandled(fp, v, n)
            && !spec_use_after_move(fp, v, n) && !spec_live_across_multi(fp, v, n) by {
        if spec_unconsumed(fp, v, n) {
            assert(spec_unc_any(fp, v));
            assert(spec_unc_any(fc, v));
        }
        if spec_overwritten(fp, v, n) {
            assert(spec_ovw_any(fp, v));
            assert(spec_ovw_any(fc, v));
        }
        if spec_abort_unhandled(fp, v, n) {
            assert(spec_abt_any(fp, v));
            assert(spec_abt_any(fc, v));
        }
        if spec_use_after_move(fp, v, n) {
            assert(spec_uam_any(fp, v));
            assert(spec_uam_any(fc, v));
        }
        if spec_live_across_multi(fp, v, n) {
            assert(spec_lam_any(fp, v));
            assert(spec_lam_any(fc, v));
        }
    }
}

// ---------------------------------------------------------------------------
// Vacuity guards
// ---------------------------------------------------------------------------

/// The facts of `let a = ..; let r = &a; end a; read r`: place 0 is the
/// root of `a` (variable 1), `r` (variable 0) points into it, and the
/// scope of `a` ends at node 0.
pub fn ex_wfacts() -> (w: WFacts)
    ensures
        w.places@.len() == 1,
        w.nodes == 2,
        w.vars == 2,
        w.points_into@ == seq![(0usize, 0usize)],
        w.owner@ == seq![(0usize, 1usize)],
        w.scope_end@ == seq![(1usize, 0usize)],
{
    let mut places: Vec<WPlace> = Vec::new();
    places.push(WPlace { root: 0, parent: None, steps: Vec::new(), wildcard: false, one_place: false });
    let mut points_into: Vec<(usize, usize)> = Vec::new();
    points_into.push((0, 0));
    let mut owner: Vec<(usize, usize)> = Vec::new();
    owner.push((0, 1));
    let mut scope_end: Vec<(usize, usize)> = Vec::new();
    scope_end.push((1, 0));
    let w = WFacts {
        places,
        nodes: 2,
        vars: 2,
        roots: 1,
        caps: 0,
        points_into,
        mutates_at: Vec::new(),
        performs_at: Vec::new(),
        footprint: Vec::new(),
        lends_mut: Vec::new(),
        writes_via: Vec::new(),
        owner,
        moved_at: Vec::new(),
        scope_end,
        unwound_at: Vec::new(),
        releases_at: Vec::new(),
        moved_part: Vec::new(),
    };
    proof {
        assert(w.points_into@ =~= seq![(0usize, 0usize)]);
        assert(w.owner@ =~= seq![(0usize, 1usize)]);
        assert(w.scope_end@ =~= seq![(1usize, 0usize)]);
    }
    w
}

/// The W0301 facts of the example: node 0 goes to node 1, and node 1 uses
/// `r`. With `gen`, node 0 invalidates `r`.
pub fn ex_graph(gen: bool, used: bool) -> (f: FactGraph)
    ensures
        f.nodes@.len() == 2,
        f.nodes@[0].succs@ == seq![1usize],
        f.nodes@[0].gen@.contains(0) == gen,
        f.nodes@[1].uses@.contains(0) == used,
        f.nodes@[0].uses@.len() == 0,
{
    let mut n0 = FactNode { succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() };
    n0.succs.push(1);
    if gen {
        n0.gen.push(0);
    }
    let mut n1 = FactNode { succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() };
    if used {
        n1.uses.push(0);
    }
    let mut nodes: Vec<FactNode> = Vec::new();
    nodes.push(n0);
    nodes.push(n1);
    let f = FactGraph { nodes };
    proof {
        assert(f.nodes@[0].succs@ =~= seq![1usize]);
        if gen {
            assert(f.nodes@[0].gen@[0] == 0);
        } else {
            assert(f.nodes@[0].gen@.len() == 0);
        }
        if used {
            assert(f.nodes@[1].uses@[0] == 0);
        } else {
            assert(f.nodes@[1].uses@.len() == 0);
        }
        assert(f.nodes@[0].uses@.len() == 0);
    }
    f
}

/// The end of the scope of `a` at node 0 invalidates `r` by the free rule
/// of the spec.
pub proof fn lemma_ex_invalidated(w: WFacts)
    requires
        w.places@.len() == 1,
        w.points_into@ == seq![(0usize, 0usize)],
        w.owner@ == seq![(0usize, 1usize)],
        w.scope_end@ == seq![(1usize, 0usize)],
    ensures
        s_invalidated_at(w, 0, 0),
{
    assert(w.points_into@[0] == (0usize, 0usize));
    assert(crate::w0301::s_points_into(w, 0, 0));
    assert(w.owner@[0] == (0usize, 1usize));
    assert(crate::w0301::s_owner(w, 0, 1));
    assert(w.scope_end@[0] == (1usize, 0usize));
    assert(crate::w0301::rel(w.scope_end@, 1, 0));
    assert(crate::w0301::s_frees_at(w, 0, 0));
    assert(crate::w0301::s_alias(w, 0, 0));
    assert(crate::w0301::s_prefix(w, 0, 0));
    assert(s_rule2(w, 0, 0, 0));
}

/// Vacuity guard of the gen sets: on the example, the W0301 error of the
/// spec on the input relations holds at node 1 (so the conclusions of the
/// theorems above are not empty), and `spec_gens_exact` fails for facts
/// that leave out the gen fact of node 0.
pub fn ex_gens_exact_not_vacuous() {
    let w = ex_wfacts();
    let f = ex_graph(true, true);
    let lost = ex_graph(false, true);
    proof {
        lemma_ex_invalidated(w);
        let g = spec_wgen_of(w, 2, 0);
        assert(g[0]);
        assert(spec_edge(spec_fsucc(f), 0, 1)) by {
            assert(spec_fsucc(f)[0] == f.nodes@[0].succs@);
            assert(spec_fsucc(f)[0][0] == 1);
        }
        assert forall|s: Set<int>| #[trigger] spec_closed(spec_fsucc(f), g, spec_fkill_of(f, 0), s) implies s.contains(1) by {
            assert(0 < g.len() && g[0] && spec_edge(spec_fsucc(f), 0, 1));
        }
        assert(spec_in_lfp(spec_fsucc(f), g, spec_fkill_of(f, 0), 1));
        assert(spec_raw_error(w, f, 0, 1));
        assert(!lost.nodes@[0].gen@.contains(0));
        assert(!spec_gens_exact(w, lost));
    }
}

/// Vacuity guard of the cover: a map with a mirror node for node 0 only
/// covers node 0, and not node 1.
pub fn ex_cover_not_vacuous() {
    let mut node_of: Vec<Option<usize>> = Vec::new();
    node_of.push(Some(0));
    node_of.push(None);
    let r = Refinement { node_of, var_of: Vec::new(), inert: Vec::new() };
    proof {
        let rs = seq![r];
        let good = seq![true, false];
        let bad = seq![true, true];
        assert(spec_mapped(rs[0], 0));
        assert forall|n: int| 0 <= n < 2 implies (#[trigger] good[n] <==> spec_some_maps(rs, n)) by {
            if n == 0 {
                assert(spec_mapped(rs[0], 0));
            } else {
                assert(!spec_mapped(rs[0], 1));
            }
        }
        assert(spec_ir_cover(rs, 2, good));
        assert(!spec_mapped(rs[0], 1));
        assert(!spec_some_maps(rs, 1));
        assert(!spec_ir_cover(rs, 2, bad));
    }
}

/// Vacuity guard of the prune check: facts with a W0301 error of `r` and
/// facts without the use do not have the same verdict.
pub fn ex_same_not_vacuous() {
    let a = ex_graph(true, true);
    let b = ex_graph(true, false);
    proof {
        let g = crate::ir_refine::spec_fgen_of(a, 0);
        assert(g[0]);
        assert(spec_edge(spec_fsucc(a), 0, 1)) by {
            assert(spec_fsucc(a)[0] == a.nodes@[0].succs@);
            assert(spec_fsucc(a)[0][0] == 1);
        }
        assert forall|s: Set<int>| #[trigger] spec_closed(spec_fsucc(a), g, spec_fkill_of(a, 0), s) implies s.contains(1) by {
            assert(0 < g.len() && g[0] && spec_edge(spec_fsucc(a), 0, 1));
        }
        assert(spec_f_error(a, 0, 1));
        assert(spec_ir_any(a, 0));
        assert forall|n: int| !#[trigger] spec_f_error(b, 0, n) by {
            if 0 <= n < 2 && b.nodes@[n].uses@.contains(0) {
                assert(n == 1 || n == 0);
                if n == 0 {
                    assert(b.nodes@[0].uses@.len() == 0);
                }
            }
        }
        assert(!spec_ir_any(b, 0));
        assert(!spec_ir_same(a, b));
    }
}

} // verus!
