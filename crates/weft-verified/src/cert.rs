//! The composition of the certificates (track P, item T12 of
//! `docs/plan/trusted-base.md`).
//!
//! `weft check --proof-coverage` gives a status to each body of a component
//! for two certificates: the borrowing certificate (W0301) and the effects
//! certificate (W0302, W0501, W0502, W0503, W0601, W0602). Each status is the
//! result of a sequence of verified checks. Before this module, the glue of
//! `weft-check` (`proof.rs`) ran the sequence. A wrong branch there could
//! give a "proved" status with a check left out, or with a check on other
//! inputs than those that the theorems name.
//!
//! This module has one verified function for each certificate:
//!
//! - [`borrowing_cert`] makes the copies of the rows (`copies::w_facts`,
//!   `copies::fact_graph`), runs `glue::gens_exact` before and after the
//!   prune step, `glue::ir_same_verdict`, `glue::ir_cover` and
//!   `ir_refine::ir_rest` on the component, and on each body
//!   `ir_embed::embed_errors`, `ir_embed::accepts`, `ir_rc::rc_ok`,
//!   `ir_rc::rc_moves_ok`, `ir_refine::refines`, `ir_held::homes_owned`,
//!   `ir_held::named_pairs`, `ir_held::mirror_homes`,
//!   `ir_held::held_ok`, `ir_stores::stores_ok` and `ir_stores::via_ok`.
//! - [`effects_cert`] makes the copies of the rows (`copies::flow_facts`),
//!   runs `eff_refine::flow_wf` and `glue::eff_same_verdict`,
//!   `glue::eff_cover` and `eff_refine::eff_rest` on the component, and on
//!   each body `eff_embed::eff_check`, `eff_refine::eff_refines` and
//!   `eff_refine::eff_moves_rest`.
//!
//! The postcondition of each function gives the hypotheses of the
//! theorems of `proofs/link` for each body with the verdict `Proved`
//! (`spec_borrow_body`, `spec_eff_body`), and for the component when each
//! body has it (`spec_borrow_comp`, `spec_eff_comp`).
//! `proofs/link/src/cert_link.rs` joins them to the theorems. The glue
//! gives only the inputs: the rows of the facts, the gen sets of the
//! checker, the mirrors and the maps (the witnesses).

// The Verus code compares lengths in the form that the specs use.
#![allow(clippy::len_zero, clippy::ptr_arg, clippy::single_match_else)]

use crate::copies::{fact_graph, flow_facts, w_facts, FactRows};
use crate::eff_embed::{eff_check, EffError, EffProg};
use crate::eff_refine::{
    eff_moves_rest, eff_refines, eff_rest, flow_wf, moves_multi, EffRefinement,
};
use crate::flows::FlowFacts;
use crate::glue::{eff_cover, eff_same_verdict, gens_exact, ir_cover, ir_same_verdict};
use crate::ir_embed::{accepts, embed_errors, EmbedBody, EmbedError};
use crate::ir_held::{held_ok, homes_owned, mirror_homes, named_pairs};
use crate::ir_rc::{rc_moves_ok, rc_ok, EmbedRc};
use crate::ir_refine::{ir_rest, refines, FactGraph, Refinement};
use crate::ir_stores::{stores_ok, via_ok, IrStore};
use crate::w0301::{WFacts, W0301};
use vstd::prelude::*;

verus! {

// ---------------------------------------------------------------------------
// The borrowing certificate
// ---------------------------------------------------------------------------

/// Pairs of a mirror variable and a home (`ir_held::mirror_homes`).
pub type HomePairs = Vec<(usize, Option<usize>)>;

/// The inputs of one body of the borrowing certificate, from the glue.
pub struct BorrowBody {
    /// The mirror, or `None` if the body is not in the fragment.
    pub mirror: Option<EmbedBody>,
    /// The `rc` table of the mirror (B1rc).
    pub rc: EmbedRc,
    /// The mirror variable and the home of each variable of the facts with
    /// a mirror variable (the input of `ir_held::homes_owned` and
    /// `ir_held::named_pairs`).
    pub pairs: Vec<(usize, Option<usize>)>,
    /// The variable of the facts of each pair (the input of
    /// `ir_held::homes_owned`).
    pub vars: Vec<usize>,
    /// The stores of the IR at the nodes of the mirror.
    pub stores: Vec<IrStore>,
}

/// The verdict of the borrowing certificate on one body.
#[derive(Debug, PartialEq, Eq)]
pub enum BorrowVerdict {
    /// Each check holds.
    Proved,
    /// The body has no mirror.
    NoMirror,
    /// `embed_errors` gives these errors.
    Embed(Vec<EmbedError>),
    /// `accepts` fails: a node uses a variable in the fixpoint.
    Accepts,
    /// `rc_ok` fails.
    Rc,
    /// `rc_moves_ok` fails.
    RcMoved,
    /// `refines` fails.
    Refine,
    /// `homes_owned` fails: a home is not the root of the owner of its
    /// variable of the facts.
    Owners,
    /// `mirror_homes` fails: the pairs with a home do not agree.
    Homes,
    /// `held_ok` fails.
    Held,
    /// `stores_ok` fails.
    Stores,
    /// `via_ok` fails.
    Via,
    /// `ir_rest` fails: an error at a node in no body.
    Rest,
}

/// Why the borrowing certificate fails for each body of a component.
#[derive(Debug, PartialEq, Eq)]
pub enum BorrowFail {
    /// A copy of the rows fails (an index out of range), or the input
    /// relations are not well formed.
    Rows,
    /// The component has no body, or the glue gives a different count of
    /// maps than of bodies.
    Maps,
    /// `gens_exact` fails before or after the prune step.
    Gens,
    /// `ir_same_verdict` fails.
    Prune,
}

/// The result of the borrowing certificate on a component.
pub struct BorrowCert {
    /// The input relations of the rows before the prune step.
    pub wc: WFacts,
    /// The W0301 facts of the rows before the prune step.
    pub fc: FactGraph,
    /// The input relations of the rows after the prune step.
    pub wp: WFacts,
    /// The W0301 facts of the rows after the prune step.
    pub fp: FactGraph,
    /// The nodes in a body (`ir_cover`).
    pub cover: Vec<bool>,
    /// The homes of the mirror of each body (empty if the body is not
    /// proved).
    pub homes: Vec<Vec<Option<usize>>>,
    /// The pairs with a home of each body (`ir_held::named_pairs`; empty if
    /// the body is not proved).
    pub named: Vec<Vec<(usize, Option<usize>)>>,
    /// The verdict of each body.
    pub verdicts: Vec<BorrowVerdict>,
}

/// The hypotheses of `thm_glue_w0301_via` and `thm_ir_rc_no_ub_checked` of
/// `proofs/link` on body `b` with the map `map`, the `rc` table `rc`, the
/// pairs `pairs` with the variables of the facts `vars`, the pairs with a
/// home `named`, the homes `homes` and the stores `st`, and the rows `rows`
/// before the prune step (`thm_glue_w0301_owned` of `homes_link`).
pub open spec fn spec_borrow_body(
    fc: FactGraph,
    cover: Seq<bool>,
    rows: FactRows,
    b: EmbedBody,
    map: Refinement,
    rc: EmbedRc,
    vars: Seq<usize>,
    pairs: Seq<(usize, Option<usize>)>,
    named: Seq<(usize, Option<usize>)>,
    homes: Seq<Option<usize>>,
    st: Seq<IrStore>,
) -> bool {
    &&& crate::ir_refine::spec_refines(fc, b, map)
    &&& crate::ir_refine::spec_ir_rest(fc, cover)
    &&& crate::ir_embed::spec_embed_ok(b)
    &&& exists|unb: spec_fn(int, int) -> bool| crate::ir_embed::spec_bound_ok(b, unb)
    &&& crate::ir_embed::spec_accepts(b)
    &&& crate::ir_rc::spec_rc_ok(b, rc)
    &&& crate::ir_rc::spec_rc_moves_ok(b, rows, map, rc)
    &&& crate::ir_held::spec_homes_owned(rows, vars, pairs)
    &&& crate::ir_held::spec_named_of(pairs, named)
    &&& crate::ir_held::spec_homes_of(b, named, homes)
    &&& crate::ir_held::spec_held_ok(b, homes)
    &&& crate::ir_stores::spec_stores_ok(b, homes, st)
    &&& crate::ir_stores::spec_via_ok(b, rows, map, st)
}

/// The hypotheses of `thm_copies_w0301_pruned` of `proofs/link` on the
/// component, except those of each body: the copies of the rows `rc` before
/// and the rows `rp` after the prune step with the gen rows `gc` and `gp`,
/// the gen sets, the prune step and the cover of the maps `maps`.
pub open spec fn spec_borrow_comp(
    c: BorrowCert,
    rc: FactRows,
    gc: Seq<(usize, usize)>,
    rp: FactRows,
    gp: Seq<(usize, usize)>,
    maps: Seq<Refinement>,
) -> bool {
    &&& crate::copies::spec_w_of(rc, c.wc)
    &&& crate::copies::spec_graph_of(rc, gc, c.fc)
    &&& crate::copies::spec_w_of(rp, c.wp)
    &&& crate::copies::spec_graph_of(rp, gp, c.fp)
    &&& crate::glue::spec_gens_exact(c.wc, c.fc)
    &&& crate::glue::spec_gens_exact(c.wp, c.fp)
    &&& crate::glue::spec_ir_same(c.fc, c.fp)
    &&& crate::glue::spec_ir_cover(maps, c.fc.nodes@.len() as int, c.cover@)
}

/// The postcondition of [`borrowing_cert`] on the result `c`.
pub open spec fn spec_borrowing_cert_ok(
    rc: FactRows,
    gc: Seq<(usize, usize)>,
    rp: FactRows,
    gp: Seq<(usize, usize)>,
    bodies: Seq<BorrowBody>,
    maps: Seq<Refinement>,
    c: BorrowCert,
) -> bool {
    &&& spec_borrow_comp(c, rc, gc, rp, gp, maps)
    &&& bodies.len() > 0
    &&& maps.len() == bodies.len()
    &&& c.verdicts@.len() == bodies.len()
    &&& c.homes@.len() == bodies.len()
    &&& c.named@.len() == bodies.len()
    &&& forall|k: int|
        0 <= k < bodies.len() && #[trigger] c.verdicts@[k] is Proved ==> bodies[k].mirror is Some
            && spec_borrow_body(
            c.fc,
            c.cover@,
            rc,
            bodies[k].mirror->0,
            maps[k],
            bodies[k].rc,
            bodies[k].vars@,
            bodies[k].pairs@,
            c.named@[k]@,
            c.homes@[k]@,
            bodies[k].stores@,
        )
}

/// The verdict of the checks of one body with a mirror, the homes of the
/// mirror, and the pairs with a home.
fn borrow_one(
    fc: &FactGraph,
    Ghost(cover): Ghost<Seq<bool>>,
    rest: bool,
    rows: &FactRows,
    b: &EmbedBody,
    map: &Refinement,
    one: &BorrowBody,
) -> (r: (BorrowVerdict, Vec<Option<usize>>, HomePairs))
    requires
        rest ==> crate::ir_refine::spec_ir_rest(*fc, cover),
    ensures
        r.0 is Proved ==> spec_borrow_body(
            *fc,
            cover,
            *rows,
            *b,
            *map,
            one.rc,
            one.vars@,
            one.pairs@,
            r.2@,
            r.1@,
            one.stores@,
        ),
{
    let errs = embed_errors(b);
    if errs.len() != 0 {
        return (BorrowVerdict::Embed(errs), Vec::new(), Vec::new());
    }
    if !accepts(b) {
        return (BorrowVerdict::Accepts, Vec::new(), Vec::new());
    }
    if !rc_ok(b, &one.rc) {
        return (BorrowVerdict::Rc, Vec::new(), Vec::new());
    }
    if !rc_moves_ok(b, rows, map, &one.rc) {
        return (BorrowVerdict::RcMoved, Vec::new(), Vec::new());
    }
    if !refines(fc, b, map) {
        return (BorrowVerdict::Refine, Vec::new(), Vec::new());
    }
    if !homes_owned(rows, one.vars.as_slice(), one.pairs.as_slice()) {
        return (BorrowVerdict::Owners, Vec::new(), Vec::new());
    }
    let named = named_pairs(one.pairs.as_slice());
    let Some(homes) = mirror_homes(b, named.as_slice()) else {
        return (BorrowVerdict::Homes, Vec::new(), Vec::new());
    };
    if !held_ok(b, homes.as_slice()) {
        return (BorrowVerdict::Held, Vec::new(), Vec::new());
    }
    if !stores_ok(b, homes.as_slice(), one.stores.as_slice()) {
        return (BorrowVerdict::Stores, Vec::new(), Vec::new());
    }
    if !via_ok(b, rows, map, one.stores.as_slice()) {
        return (BorrowVerdict::Via, Vec::new(), Vec::new());
    }
    if !rest {
        return (BorrowVerdict::Rest, Vec::new(), Vec::new());
    }
    (BorrowVerdict::Proved, homes, named)
}

/// **The borrowing certificate of a component.**
///
/// `rc` and `gc` are the rows and the gen rows of the checker before the prune step, `rp` and
/// `gp` after it. `bodies` has the inputs of each body, and `maps` the map
/// of each body (`factgen::embed::refinement`).
///
/// On `Ok`, the component has the hypotheses `spec_borrow_comp`, and each
/// body with the verdict `Proved` has the hypotheses `spec_borrow_body`.
pub fn borrowing_cert(
    rc: &FactRows,
    gc: &Vec<(usize, usize)>,
    rp: &FactRows,
    gp: &Vec<(usize, usize)>,
    bodies: &Vec<BorrowBody>,
    maps: &Vec<Refinement>,
) -> (r: Result<BorrowCert, BorrowFail>)
    ensures
        r matches Ok(c) ==> spec_borrowing_cert_ok(*rc, gc@, *rp, gp@, bodies@, maps@, c),
{
    if bodies.len() == 0 || maps.len() != bodies.len() {
        return Err(BorrowFail::Maps);
    }
    let Some(fc) = fact_graph(rc, gc) else {
        return Err(BorrowFail::Rows);
    };
    let Some(fp) = fact_graph(rp, gp) else {
        return Err(BorrowFail::Rows);
    };
    let Some(sc) = W0301::new(w_facts(rc)) else {
        return Err(BorrowFail::Rows);
    };
    let Some(sp) = W0301::new(w_facts(rp)) else {
        return Err(BorrowFail::Rows);
    };
    if !gens_exact(&sc, &fc) || !gens_exact(&sp, &fp) {
        return Err(BorrowFail::Gens);
    }
    if !ir_same_verdict(&fc, &fp) {
        return Err(BorrowFail::Prune);
    }
    let cover = ir_cover(fc.nodes.len(), maps.as_slice());
    let rest = ir_rest(&fc, cover.as_slice());
    let mut verdicts: Vec<BorrowVerdict> = Vec::new();
    let mut homes: Vec<Vec<Option<usize>>> = Vec::new();
    let mut named: Vec<Vec<(usize, Option<usize>)>> = Vec::new();
    let mut k: usize = 0;
    while k < bodies.len()
        invariant
            k <= bodies@.len(),
            maps@.len() == bodies@.len(),
            verdicts@.len() == k,
            homes@.len() == k,
            named@.len() == k,
            rest ==> crate::ir_refine::spec_ir_rest(fc, cover@),
            forall|j: int|
                0 <= j < k && #[trigger] verdicts@[j] is Proved ==> bodies@[j].mirror is Some
                    && spec_borrow_body(
                    fc,
                    cover@,
                    *rc,
                    bodies@[j].mirror->0,
                    maps@[j],
                    bodies@[j].rc,
                    bodies@[j].vars@,
                    bodies@[j].pairs@,
                    named@[j]@,
                    homes@[j]@,
                    bodies@[j].stores@,
                ),
        decreases bodies@.len() - k,
    {
        let one = &bodies[k];
        let (v, h, p) = match &one.mirror {
            Some(b) => borrow_one(&fc, Ghost(cover@), rest, rc, b, &maps[k], one),
            None => (BorrowVerdict::NoMirror, Vec::new(), Vec::new()),
        };
        verdicts.push(v);
        homes.push(h);
        named.push(p);
        k += 1;
    }
    Ok(BorrowCert { wc: sc.facts, fc, wp: sp.facts, fp, cover, homes, named, verdicts })
}

// ---------------------------------------------------------------------------
// The effects certificate
// ---------------------------------------------------------------------------

/// The inputs of one body of the effects certificate, from the glue.
pub struct EffBody {
    /// The mirror program, or `None` if the body is not in the fragment.
    pub prog: Option<EffProg>,
    /// The index of the map of the body in the maps, or `None` if the glue
    /// gives no map.
    pub map: Option<usize>,
    /// The fact nodes of the body.
    pub nodes: Vec<usize>,
}

/// The verdict of the effects certificate on one body.
#[derive(Debug, PartialEq, Eq)]
pub enum EffVerdict {
    /// Each check holds.
    Proved,
    /// The body has no mirror.
    NoMirror,
    /// `eff_check` fails.
    Check(EffError),
    /// The body has no map, or `eff_refines` fails.
    Refine,
    /// `eff_rest` fails: an error at a node in no body.
    Rest,
    /// `eff_moves_rest` fails.
    Moves,
}

/// Why the effects certificate fails for each body of a component.
#[derive(Debug, PartialEq, Eq)]
pub enum EffFail {
    /// A copy of the rows fails (an index out of range).
    Rows,
    /// `flow_wf` fails.
    FlowWf,
    /// The component has no body, the map of a body is out of range, or
    /// each body has a map but body `k` does not have map `k`.
    Maps,
    /// `eff_same_verdict` fails.
    Prune,
}

/// The result of the effects certificate on a component.
pub struct EffCert {
    /// The facts of the flow analyses of the rows before the prune step.
    pub fc: FlowFacts,
    /// The facts of the flow analyses of the rows after the prune step.
    pub fp: FlowFacts,
    /// The nodes in a body: the cover of the maps, and the nodes of each
    /// body with no map.
    pub cover: Vec<bool>,
    /// The verdict of each body.
    pub verdicts: Vec<EffVerdict>,
}

/// The hypotheses of `thm_glue_tokens` of `proofs/link` on the program `p`
/// of a body with the map `r`.
pub open spec fn spec_eff_body(f: &FlowFacts, cover: Seq<bool>, p: crate::eff_embed::VProg, r: EffRefinement) -> bool {
    &&& crate::eff_refine::spec_eff_refines(f, p, r)
    &&& crate::eff_embed::spec_eff_ok(p)
    &&& crate::eff_refine::spec_eff_rest(f, cover)
    &&& crate::eff_refine::spec_eff_moves_rest(f, r)
}

/// The hypotheses of `thm_copies_effects_pruned` of `proofs/link` on the
/// component, except those of each body: the copies of the rows `rc`
/// before and the rows `rp` after the prune step, and the prune step.
pub open spec fn spec_eff_comp(c: EffCert, rc: FactRows, rp: FactRows) -> bool {
    &&& crate::copies::spec_flow_of(rc, c.fc)
    &&& crate::copies::spec_flow_of(rp, c.fp)
    &&& crate::flows::spec_flow_wf(&c.fc)
    &&& crate::flows::spec_flow_wf(&c.fp)
    &&& crate::glue::spec_eff_same(&c.fc, &c.fp)
}

/// The postcondition of [`effects_cert`] on the result `c`.
pub open spec fn spec_effects_cert_ok(
    rc: FactRows,
    rp: FactRows,
    bodies: Seq<EffBody>,
    maps: Seq<EffRefinement>,
    c: EffCert,
) -> bool {
    &&& spec_eff_comp(c, rc, rp)
    &&& bodies.len() > 0
    &&& c.verdicts@.len() == bodies.len()
    &&& forall|k: int|
        0 <= k < bodies.len() && #[trigger] c.verdicts@[k] is Proved ==> bodies[k].prog is Some
            && bodies[k].map is Some && bodies[k].map->0 < maps.len() && spec_eff_body(
            &c.fc,
            c.cover@,
            bodies[k].prog->0@,
            maps[bodies[k].map->0 as int],
        )
    &&& (forall|k: int| 0 <= k < bodies.len() ==> #[trigger] c.verdicts@[k] is Proved) ==> maps.len()
        == bodies.len() && (forall|k: int| 0 <= k < bodies.len() ==> ((#[trigger] bodies[k]).map is Some && bodies[k].map->0 == k))
        && crate::glue::spec_eff_cover(maps, c.fc.nodes as int, c.cover@)
}

/// Each body of `bodies` has a map.
pub open spec fn spec_all_mapped(bodies: Seq<EffBody>) -> bool {
    forall|k: int| 0 <= k < bodies.len() ==> (#[trigger] bodies[k]).map is Some
}

/// Checks the maps of the bodies: each map index is below `n`, and if each
/// body has a map, body `k` has map `k` and `n` is the count of bodies.
fn maps_fit(bodies: &Vec<EffBody>, n: usize) -> (ok: bool)
    ensures
        ok ==> forall|k: int| 0 <= k < bodies@.len() ==> ((#[trigger] bodies@[k]).map is Some ==> bodies@[k].map->0 < n),
        ok && spec_all_mapped(bodies@) ==> n == bodies@.len() && forall|k: int|
            0 <= k < bodies@.len() ==> ((#[trigger] bodies@[k]).map is Some && bodies@[k].map->0 == k),
{
    let mut all = true;
    let mut ordered = true;
    let mut k: usize = 0;
    while k < bodies.len()
        invariant
            k <= bodies@.len(),
            forall|j: int| 0 <= j < k ==> ((#[trigger] bodies@[j]).map is Some ==> bodies@[j].map->0 < n),
            all <==> forall|j: int| 0 <= j < k ==> (#[trigger] bodies@[j]).map is Some,
            ordered ==> forall|j: int| 0 <= j < k ==> ((#[trigger] bodies@[j]).map is Some && bodies@[j].map->0 == j),
        decreases bodies@.len() - k,
    {
        match bodies[k].map {
            Some(i) => {
                if i >= n {
                    return false;
                }
                if i != k {
                    ordered = false;
                }
            },
            None => {
                all = false;
                ordered = false;
            },
        }
        k += 1;
    }
    if all && (!ordered || n != bodies.len()) {
        return false;
    }
    true
}

/// The cover of the maps `maps`, with the nodes of each body with no map.
fn eff_cover_of(len: usize, maps: &Vec<EffRefinement>, bodies: &Vec<EffBody>) -> (cover: Vec<bool>)
    ensures
        cover@.len() == len,
        spec_all_mapped(bodies@) ==> crate::glue::spec_eff_cover(maps@, len as int, cover@),
{
    let mut cover = eff_cover(len, maps.as_slice());
    let ghost first = cover@;
    let mut k: usize = 0;
    while k < bodies.len()
        invariant
            k <= bodies@.len(),
            cover@.len() == len,
            crate::glue::spec_eff_cover(maps@, len as int, first),
            (forall|j: int| 0 <= j < k ==> (#[trigger] bodies@[j]).map is Some) ==> cover@ == first,
        decreases bodies@.len() - k,
    {
        let one = &bodies[k];
        if one.map.is_none() {
            let mut x: usize = 0;
            while x < one.nodes.len()
                invariant
                    x <= one.nodes@.len(),
                    cover@.len() == len,
                decreases one.nodes@.len() - x,
            {
                let p = one.nodes[x];
                if p < len {
                    cover.set(p, true);
                }
                x += 1;
            }
        }
        k += 1;
    }
    cover
}

/// **The effects certificate of a component.**
///
/// `rc` and `rp` are the rows
/// of the checker before and after the prune step. `bodies` has the inputs
/// of each body, and `maps` the maps of the bodies with a map
/// (`factgen::eff_embed::eff_refinement`).
///
/// On `Ok`, the component has the hypotheses `spec_eff_comp`, and each body
/// with the verdict `Proved` has a map and the hypotheses `spec_eff_body`.
/// If each body has the verdict `Proved`, body `k` has map `k`, and the
/// cover is the cover of the maps (`spec_eff_cover`).
pub fn effects_cert(rc: &FactRows, rp: &FactRows, bodies: &Vec<EffBody>, maps: &Vec<EffRefinement>) -> (r: Result<
    EffCert,
    EffFail,
>)
    ensures
        r matches Ok(c) ==> spec_effects_cert_ok(*rc, *rp, bodies@, maps@, c),
{
    let Some(fc) = flow_facts(rc) else {
        return Err(EffFail::Rows);
    };
    if !flow_wf(&fc) {
        return Err(EffFail::FlowWf);
    }
    let Some(fp) = flow_facts(rp) else {
        return Err(EffFail::Rows);
    };
    if !flow_wf(&fp) {
        return Err(EffFail::FlowWf);
    }
    if !eff_same_verdict(&fc, &fp) {
        return Err(EffFail::Prune);
    }
    if bodies.len() == 0 || !maps_fit(bodies, maps.len()) {
        return Err(EffFail::Maps);
    }
    let mm = moves_multi(&fc);
    let cover = eff_cover_of(fc.nodes, maps, bodies);
    let rest = eff_rest(&fc, &mm, cover.as_slice());
    let mut verdicts: Vec<EffVerdict> = Vec::new();
    let mut k: usize = 0;
    while k < bodies.len()
        invariant
            k <= bodies@.len(),
            verdicts@.len() == k,
            crate::flows::spec_flow_wf(&fc),
            crate::eff_refine::spec_moves_multi(&fc, &mm),
            rest ==> crate::eff_refine::spec_eff_rest(&fc, cover@),
            forall|j: int| 0 <= j < bodies@.len() ==> ((#[trigger] bodies@[j]).map is Some ==> bodies@[j].map->0 < maps@.len()),
            forall|j: int|
                0 <= j < k && #[trigger] verdicts@[j] is Proved ==> bodies@[j].prog is Some && bodies@[j].map is Some
                    && bodies@[j].map->0 < maps@.len() && spec_eff_body(
                    &fc,
                    cover@,
                    bodies@[j].prog->0@,
                    maps@[bodies@[j].map->0 as int],
                ),
            forall|j: int| 0 <= j < k && #[trigger] verdicts@[j] is Proved ==> bodies@[j].map is Some,
        decreases bodies@.len() - k,
    {
        let one = &bodies[k];
        let v = match &one.prog {
            None => EffVerdict::NoMirror,
            Some(p) => match eff_check(p) {
                Err(e) => EffVerdict::Check(e),
                Ok(()) => match one.map {
                    None => EffVerdict::Refine,
                    Some(i) => {
                        let map = &maps[i];
                        if !eff_refines(&fc, &mm, p, map) {
                            EffVerdict::Refine
                        } else if !rest {
                            EffVerdict::Rest
                        } else if !eff_moves_rest(&fc, &mm, map) {
                            EffVerdict::Moves
                        } else {
                            EffVerdict::Proved
                        }
                    },
                },
            },
        };
        verdicts.push(v);
        k += 1;
    }
    proof {
        if forall|j: int| 0 <= j < bodies@.len() ==> #[trigger] verdicts@[j] is Proved {
            assert(spec_all_mapped(bodies@)) by {
                assert forall|j: int| 0 <= j < bodies@.len() implies (#[trigger] bodies@[j]).map is Some by {
                    assert(verdicts@[j] is Proved);
                }
            }
        }
    }
    Ok(EffCert { fc, fp, cover, verdicts })
}

} // verus!
