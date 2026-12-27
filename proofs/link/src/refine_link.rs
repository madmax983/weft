//! # L2-glue. Translation validation of the borrowing mirror
//!
//! Track P, "Glue validation as built" (`docs/plan/core-ir.md` 6). The glue
//! `weft_sema::factgen::embed` builds the mirror of a body from the IR and
//! from the facts. No proof shows that the glue is correct. So the checker
//! runs the verified check `ir_refine::refines` on each mirror against the
//! W0301 facts of the component (`FactGraph`): the successors, `rebound_at`,
//! `uses` and the gen sets (`invalidated_at`) of the checker.
//!
//! This file proves what the check gives:
//!
//! * `thm_refines_sound`: if `spec_refines` holds and the facts of the
//!   mirror have no use of an invalid reference (`spec_accepts`, which
//!   `ir_embed::accepts` decides), then the facts of the checker have no
//!   W0301 error (`spec_f_error`, the rule `error(R, P)` of `spec/weft.dl`)
//!   at a node of the body.
//! * `thm_refines_body_sound`: the glue puts some nodes in no island, so
//!   no mirror has them. The check `ir_refine::ir_rest` computes the W0301
//!   errors at these nodes directly on the facts. With it, no node in no
//!   body has a W0301 error either.
//! * `thm_glue_w0301`: with `thm_ir_w0301_no_ub_checked`, if a mirror passes
//!   `embed_errors`, `accepts` and `refines`, and the component passes
//!   `ir_rest`, then (1) the facts of the checker have no W0301 error in
//!   the body or at a node in no body, and (2) no run of the B1 CFG
//!   of the mirror has UB. So the mirror whose runs the model proves safe
//!   has at least each edge, use and invalidation of the facts that the
//!   checker decides on: the glue did not drop one.
//! * `ex_refines_not_vacuous`: a vacuity guard. A body with a use passes the
//!   rules, and the mirror without the use does not.
//!
//! The proof maps a closed set of the mirror to a closed set of the facts:
//! a node of the body is in the set when its mirror node is, and a node
//! outside the body is in the set when it is not inert. Each edge of the
//! facts is a path of the mirror through nodes that keep the variable, so
//! the set is closed. Then the least fixpoint of the facts is inside the
//! least fixpoint of the mirror on the nodes of the body.

use vstd::prelude::*;
use crate::dataflow::{spec_in_lfp, spec_closed, spec_edge};
use crate::ir_embed::{
    EmbedBody, spec_accepts, spec_succ_view, spec_gen_of, spec_kill_of, spec_embed_ok, spec_bound_ok,
};
use crate::ir_refine::{
    FactGraph, Refinement, spec_fsucc, spec_fgen_of, spec_fkill_of, spec_f_error, spec_mapped, spec_at,
    spec_var, spec_quiet, spec_walk, spec_edge_ok, spec_used_here, spec_node_ok, spec_outside_ok,
    spec_refines, spec_covered, spec_ir_rest, spec_f_valid,
};
use crate::model::{DState, SState, ub};
use crate::cfg::is_cfg_trace;
use crate::soundness::inv;
use crate::multi::sel;
use crate::embed_link::{embed, embed_ms0, thm_ir_w0301_no_ub_checked};

verus! {

/// A finite range of ints that holds each node of the facts and each `usize`.
pub open spec fn nodes_range(f: FactGraph) -> Set<int> {
    vstd::set_lib::set_int_range(0, usize::MAX as int + 1 + f.nodes@.len() as int)
}

/// The nodes outside the body that are not inert.
pub open spec fn set_out(f: FactGraph, r: Refinement) -> Set<int> {
    nodes_range(f).filter(|x: int| !spec_mapped(r, x) && !(0 <= x < r.inert@.len() && r.inert@[x]))
}

/// Node `q` of the facts kills `v` and does not use it: the facts say
/// nothing of `v` at `q` ([`spec_quiet`]).
pub open spec fn spec_kill_no_use(f: FactGraph, v: usize, q: int) -> bool {
    0 <= q < f.nodes@.len() && f.nodes@[q].kill@.contains(v) && !f.nodes@[q].uses@.contains(v)
}

/// The nodes outside the body that are not inert, the nodes of the body
/// whose mirror node is in `s`, and the nodes of the body that kill `v` and
/// do not use it.
pub open spec fn set_mapped_v(f: FactGraph, r: Refinement, s: Set<int>, v: usize) -> Set<int> {
    nodes_range(f).filter(
        |x: int|
            (!spec_mapped(r, x) && !(0 <= x < r.inert@.len() && r.inert@[x])) || (spec_mapped(r, x)
                && s.contains(spec_at(r, x))) || (spec_mapped(r, x) && spec_kill_no_use(f, v, x)),
    )
}

/// The nodes in the least fixpoint of the facts of `v`.
pub open spec fn lfp_set(f: FactGraph, v: usize) -> Set<int> {
    nodes_range(f).filter(|x: int| spec_in_lfp(spec_fsucc(f), spec_fgen_of(f, v), spec_fkill_of(f, v), x))
}

/// The least fixpoint is a closed set: a node in each closed set has its
/// successors in each closed set.
proof fn lemma_lfp_closed(f: FactGraph, v: usize)
    ensures
        spec_closed(spec_fsucc(f), spec_fgen_of(f, v), spec_fkill_of(f, v), lfp_set(f, v)),
{
    let fs = spec_fsucc(f);
    let fg = spec_fgen_of(f, v);
    let fk = spec_fkill_of(f, v);
    let l = lfp_set(f, v);
    assert forall|p: int, q: int| 0 <= p < fg.len() && fg[p] && #[trigger] spec_edge(fs, p, q) implies l.contains(q) by {
        assert forall|s: Set<int>| #[trigger] spec_closed(fs, fg, fk, s) implies s.contains(q) by {}
    }
    assert forall|p: int, q: int|
        0 <= p < fk.len() && l.contains(p) && !fk[p] && #[trigger] spec_edge(fs, p, q) implies l.contains(q) by {
        assert forall|s: Set<int>| #[trigger] spec_closed(fs, fg, fk, s) implies s.contains(q) by {
            assert(spec_in_lfp(fs, fg, fk, p));
            assert(s.contains(p));
        }
    }
}

/// A walk of the mirror keeps a closed set: if the walk starts in the set,
/// it ends in the set, or a node of the walk kills the mirror variable
/// `var_of[w]`, and then the facts kill `w` at `q` and do not use it there,
/// or `w` is valid at `q` in the facts.
proof fn lemma_walk(f: FactGraph, b: EmbedBody, r: Refinement, w: int, s: Set<int>, x: int, q: int, fuel: nat)
    requires
        0 <= w < r.var_of@.len(),
        r.var_of@[w].is_some(),
        spec_closed(
            spec_succ_view(b),
            spec_gen_of(b, r.var_of@[w].unwrap()),
            spec_kill_of(b, r.var_of@[w].unwrap()),
            s,
        ),
        s.contains(x),
        spec_walk(f, b, r, x, q, fuel),
    ensures
        s.contains(spec_at(r, q)) || spec_kill_no_use(f, w as usize, q) || spec_f_valid(f, w as usize, q),
    decreases fuel,
{
    let i = r.var_of@[w].unwrap();
    if x != spec_at(r, q) {
        let y = b.nodes@[x].succs@[0] as int;
        assert(spec_quiet(f, b, r, x, q));
        assert(r.var_of@[w].is_some());
        if b.nodes@[x].kill@.contains(i) {
            assert(spec_kill_no_use(f, w as usize, q) || spec_f_valid(f, w as usize, q));
        } else {
            assert(!spec_kill_of(b, i)[x]);
            assert(spec_succ_view(b)[x] == b.nodes@[x].succs@);
            assert(spec_edge(spec_succ_view(b), x, y));
            lemma_walk(f, b, r, w, s, y, q, (fuel - 1) as nat);
        }
    }
}

/// The step of the proof for a variable with a mirror variable: the set of
/// the nodes of the facts that are outside the body and not inert, or whose
/// mirror node is in the closed set `s` of the mirror, cut to the least
/// fixpoint of the facts of `v`, is closed for the facts of `v`.
proof fn lemma_closed_mapped(f: FactGraph, b: EmbedBody, r: Refinement, v: usize, s: Set<int>)
    requires
        spec_refines(f, b, r),
        spec_used_here(f, r, v),
        spec_var(r, v).is_some(),
        spec_closed(
            spec_succ_view(b),
            spec_gen_of(b, spec_var(r, v).unwrap()),
            spec_kill_of(b, spec_var(r, v).unwrap()),
            s,
        ),
    ensures
        spec_closed(
            spec_fsucc(f),
            spec_fgen_of(f, v),
            spec_fkill_of(f, v),
            set_mapped_v(f, r, s, v).intersect(lfp_set(f, v)),
        ),
{
    let i = spec_var(r, v).unwrap();
    let w = v as int;
    assert(r.var_of@[w] == Some(i));
    let sf = set_mapped_v(f, r, s, v);
    let fs = spec_fsucc(f);
    let fg = spec_fgen_of(f, v);
    let fk = spec_fkill_of(f, v);
    let l = lfp_set(f, v);
    lemma_lfp_closed(f, v);
    // From a node of the body into a node of the body: the walk. A walk that
    // ends with `v` valid at `q` does not reach a node in the fixpoint.
    assert forall|p: int, q: int|
        0 <= p < f.nodes@.len() && spec_mapped(r, p) && spec_edge(fs, p, q) && spec_mapped(r, q)
            && (fg[p] || (s.contains(spec_at(r, p)) && !fk[p])) && l.contains(q) implies s.contains(spec_at(r, q))
            || spec_kill_no_use(f, v, q) by {
        let k = choose|k: int| 0 <= k < fs[p].len() && fs[p][k] as int == q;
        assert(fs[p] == f.nodes@[p].succs@);
        assert(spec_node_ok(f, b, r, p));
        let m = spec_at(r, p);
        assert(spec_mapped(r, f.nodes@[p].succs@[k] as int));
        assert(spec_edge_ok(f, b, r, p, q));
        let j = choose|j: int|
            0 <= j < b.nodes@[m].succs@.len() && #[trigger] spec_walk(
                f,
                b,
                r,
                b.nodes@[m].succs@[j] as int,
                q,
                b.nodes@.len() as nat,
            );
        let y = b.nodes@[m].succs@[j] as int;
        assert(spec_succ_view(b)[m] == b.nodes@[m].succs@);
        assert(spec_edge(spec_succ_view(b), m, y));
        if fg[p] {
            let kg = choose|kg: int| 0 <= kg < f.nodes@[p].gen@.len() && f.nodes@[p].gen@[kg] == v;
            assert(spec_var(r, f.nodes@[p].gen@[kg]) == Some(i));
            assert(b.nodes@[m].gen@.contains(i));
            assert(spec_gen_of(b, i)[m]);
        } else {
            if b.nodes@[m].kill@.contains(i) {
                assert(f.nodes@[p].kill@.contains(w as usize));
            }
            assert(!spec_kill_of(b, i)[m]);
        }
        assert(s.contains(y));
        lemma_walk(f, b, r, w, s, y, q, b.nodes@.len() as nat);
        assert(!spec_f_valid(f, v, q));
    }
    // An edge into an inert node comes from an inert node; an edge into the
    // body from outside comes from an inert node.
    assert forall|p: int, q: int|
        0 <= p < f.nodes@.len() && spec_edge(fs, p, q) && !(spec_mapped(r, p) && spec_mapped(r, q))
            && (fg[p] || sf.contains(p)) implies sf.contains(q) by {
        let k = choose|k: int| 0 <= k < fs[p].len() && fs[p][k] as int == q;
        assert(fs[p] == f.nodes@[p].succs@);
        assert(spec_outside_ok(f, r, p));
        assert(f.nodes@[p].succs@[k] as int == q);
        if fg[p] {
            let kg = choose|kg: int| 0 <= kg < f.nodes@[p].gen@.len() && f.nodes@[p].gen@[kg] == v;
            assert(!r.inert@[p]);
        }
        if spec_mapped(r, q) {
            assert(r.inert@[p]);
            assert(false);
        }
        if 0 <= q < r.inert@.len() && r.inert@[q] {
            assert(r.inert@[p]);
            assert(false);
        }
    }
    let t = sf.intersect(l);
    assert forall|p: int, q: int| 0 <= p < fg.len() && fg[p] && #[trigger] spec_edge(fs, p, q) implies t.contains(q) by {
        assert(l.contains(q));
        if spec_mapped(r, p) && spec_mapped(r, q) {
        } else {
            assert(sf.contains(q));
        }
    }
    assert forall|p: int, q: int|
        0 <= p < fk.len() && t.contains(p) && !fk[p] && #[trigger] spec_edge(fs, p, q) implies t.contains(q) by {
        assert(l.contains(p));
        assert(l.contains(q));
        assert(sf.contains(p));
        if spec_mapped(r, p) && spec_mapped(r, q) {
            if !s.contains(spec_at(r, p)) {
                assert(spec_kill_no_use(f, v, p));
                assert(f.nodes@[p].kill@.contains(v));
                assert(fk[p]);
            }
        } else {
            assert(sf.contains(q));
        }
    }
    assert(spec_closed(fs, fg, fk, t));
}

/// The step of the proof for a variable with no mirror variable: it has no
/// `gen` fact in the body or at an inert node, so the nodes outside the body
/// that are not inert are a closed set.
proof fn lemma_closed_unmapped(f: FactGraph, b: EmbedBody, r: Refinement, v: usize)
    requires
        spec_refines(f, b, r),
        spec_used_here(f, r, v),
        spec_var(r, v).is_none(),
    ensures
        spec_closed(
            spec_fsucc(f),
            spec_fgen_of(f, v),
            spec_fkill_of(f, v),
            set_out(f, r),
        ),
{
    let sf = set_out(f, r);
    let fs = spec_fsucc(f);
    let fg = spec_fgen_of(f, v);
    let fk = spec_fkill_of(f, v);
    assert forall|p: int, q: int|
        0 <= p < f.nodes@.len() && spec_edge(fs, p, q) && (fg[p] || sf.contains(p)) implies sf.contains(q) by {
        let k = choose|k: int| 0 <= k < fs[p].len() && fs[p][k] as int == q;
        assert(fs[p] == f.nodes@[p].succs@);
        assert(spec_outside_ok(f, r, p));
        assert(f.nodes@[p].succs@[k] as int == q);
        if fg[p] {
            let kg = choose|kg: int| 0 <= kg < f.nodes@[p].gen@.len() && f.nodes@[p].gen@[kg] == v;
            assert(!r.inert@[p]);
            if spec_mapped(r, p) {
                assert(spec_node_ok(f, b, r, p));
                assert(spec_var(r, f.nodes@[p].gen@[kg]).is_none());
                assert(!spec_used_here(f, r, f.nodes@[p].gen@[kg]));
                assert(false);
            }
        }
        if spec_mapped(r, q) {
            assert(r.inert@[p]);
            assert(false);
        }
        if 0 <= q < r.inert@.len() && r.inert@[q] {
            assert(r.inert@[p]);
            assert(false);
        }
    }
    assert(spec_closed(fs, fg, fk, sf));
}

/// Translation validation of the borrowing mirror: if the mirror refines
/// the facts and the facts of the mirror have no use of an invalid
/// reference, the facts of the checker have no W0301 error at a node of the
/// body.
pub proof fn thm_refines_sound(f: FactGraph, b: EmbedBody, r: Refinement)
    requires
        spec_refines(f, b, r),
        spec_accepts(b),
    ensures
        forall|v: usize, n: int| spec_mapped(r, n) ==> !#[trigger] spec_f_error(f, v, n),
{
    assert forall|v: usize, n: int| spec_mapped(r, n) implies !#[trigger] spec_f_error(f, v, n) by {
        if spec_f_error(f, v, n) {
            assert(spec_used_here(f, r, v));
            match spec_var(r, v) {
                Some(i) => {
                    assert(spec_node_ok(f, b, r, n));
                    let m = spec_at(r, n);
                    let ku = choose|ku: int| 0 <= ku < f.nodes@[n].uses@.len() && f.nodes@[n].uses@[ku] == v;
                    assert(spec_var(r, f.nodes@[n].uses@[ku]).is_some());
                    assert(b.nodes@[m].uses@.contains(i));
                    assert forall|s: Set<int>|
                        #[trigger] spec_closed(spec_succ_view(b), spec_gen_of(b, i), spec_kill_of(b, i), s)
                            implies s.contains(m) by {
                        lemma_closed_mapped(f, b, r, v, s);
                        let sf = set_mapped_v(f, r, s, v);
                        let t = sf.intersect(lfp_set(f, v));
                        assert(spec_closed(spec_fsucc(f), spec_fgen_of(f, v), spec_fkill_of(f, v), t));
                        assert(t.contains(n));
                        assert(sf.contains(n));
                        assert(f.nodes@[n].uses@.contains(v));
                        assert(!spec_kill_no_use(f, v, n));
                    }
                    assert(spec_in_lfp(spec_succ_view(b), spec_gen_of(b, i), spec_kill_of(b, i), m));
                    assert(!spec_in_lfp(spec_succ_view(b), spec_gen_of(b, i), spec_kill_of(b, i), m));
                },
                None => {
                    lemma_closed_unmapped(f, b, r, v);
                    let sf = set_out(f, r);
                    assert(spec_closed(spec_fsucc(f), spec_fgen_of(f, v), spec_fkill_of(f, v), sf));
                    assert(sf.contains(n));
                },
            }
        }
    }
}

/// **Borrowing glue, all nodes.** The check `ir_rest` covers the nodes in
/// no body (`spec_covered`): the nodes that the glue puts in no island.
/// With [`thm_refines_sound`], the facts of the checker have no W0301 error
/// at a node of the body or at a node in no body.
pub proof fn thm_refines_body_sound(f: FactGraph, b: EmbedBody, r: Refinement, cover: Seq<bool>)
    requires
        spec_refines(f, b, r),
        spec_accepts(b),
        spec_ir_rest(f, cover),
    ensures
        forall|v: usize, n: int| spec_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_f_error(f, v, n),
{
    thm_refines_sound(f, b, r);
}

/// The certificate of W0301 with the glue validated: if the mirror passes
/// `embed_errors`, `accepts` and `refines`, and the component passes
/// `ir_rest`, then the facts of the checker have no W0301 error at a node
/// of the body or at a node in no body, and no run of the B1 CFG of the
/// mirror has UB.
pub proof fn thm_glue_w0301(
    f: FactGraph,
    b: EmbedBody,
    r: Refinement,
    cover: Seq<bool>,
    unb: spec_fn(int, int) -> bool,
    ss0: SState,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        spec_refines(f, b, r),
        spec_ir_rest(f, cover),
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        spec_accepts(b),
        inv(trace[0], ss0),
        sel(ss0, embed_ms0(b)),
        is_cfg_trace(embed(b), path, trace),
    ensures
        forall|v: usize, n: int| spec_mapped(r, n) || !spec_covered(cover, n) ==> !#[trigger] spec_f_error(f, v, n),
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
{
    thm_refines_body_sound(f, b, r, cover);
    thm_ir_w0301_no_ub_checked(b, unb, ss0, path, trace);
}

/// Vacuity guard: the facts of `let r = ..; read r` (node 0 binds `r`,
/// node 1 uses it) and a mirror with the same edge and facts pass the rules
/// of `spec_refines`. A mirror without the use does not.
pub fn ex_refines_not_vacuous() {
    use crate::ir_embed::*;
    use crate::ir_refine::*;
    let mut f0 = FactNode { succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() };
    f0.succs.push(1);
    f0.kill.push(0);
    let mut f1 = FactNode { succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() };
    f1.uses.push(0);
    let mut fnodes: Vec<FactNode> = Vec::new();
    fnodes.push(f0);
    fnodes.push(f1);
    let f = FactGraph { nodes: fnodes };
    let mut m0 = EmbedNode { instr: EmbedInstr::Nop, succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() };
    m0.succs.push(1);
    m0.kill.push(0);
    let mut m1 = EmbedNode { instr: EmbedInstr::Nop, succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() };
    m1.uses.push(0);
    let mut mnodes: Vec<EmbedNode> = Vec::new();
    mnodes.push(m0);
    mnodes.push(m1);
    let mut g0: Vec<EmbedGroup> = Vec::new();
    g0.push(EmbedGroup { root: 0, path: Vec::new(), wild: false });
    let mut groups: Vec<Vec<EmbedGroup>> = Vec::new();
    groups.push(g0);
    let b = EmbedBody { nodes: mnodes, groups, params: Vec::new(), nl: 0, live: Vec::new(), clos: Vec::new(), wide: Vec::new() };
    let mut node_of: Vec<Option<usize>> = Vec::new();
    node_of.push(Some(0));
    node_of.push(Some(1));
    let mut var_of: Vec<Option<usize>> = Vec::new();
    var_of.push(Some(0));
    let mut inert: Vec<bool> = Vec::new();
    inert.push(false);
    inert.push(false);
    let r = Refinement { node_of, var_of, inert };
    proof {
        assert(spec_at(r, 0) == 0 && spec_at(r, 1) == 1);
        assert(b.nodes@[spec_at(r, 0)].succs@[0] == 1);
        assert(spec_walk(f, b, r, b.nodes@[spec_at(r, 0)].succs@[0] as int, 1, b.nodes@.len() as nat));
        assert(spec_edge_ok(f, b, r, 0, 1));
        assert(spec_outside_ok(f, r, 0));
        assert(spec_outside_ok(f, r, 1));
        assert(spec_node_ok(f, b, r, 0));
        assert(spec_node_ok(f, b, r, 1));
        assert(spec_refines(f, b, r));
    }
    let mut m0 = EmbedNode { instr: EmbedInstr::Nop, succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() };
    m0.succs.push(1);
    m0.kill.push(0);
    let m1 = EmbedNode { instr: EmbedInstr::Nop, succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() };
    let mut mnodes: Vec<EmbedNode> = Vec::new();
    mnodes.push(m0);
    mnodes.push(m1);
    let mut g0: Vec<EmbedGroup> = Vec::new();
    g0.push(EmbedGroup { root: 0, path: Vec::new(), wild: false });
    let mut groups: Vec<Vec<EmbedGroup>> = Vec::new();
    groups.push(g0);
    let lost = EmbedBody { nodes: mnodes, groups, params: Vec::new(), nl: 0, live: Vec::new(), clos: Vec::new(), wide: Vec::new() };
    proof {
        assert(f.nodes@[1].uses@[0] == 0);
        assert(spec_var(r, f.nodes@[1].uses@[0]).is_some());
        assert(!lost.nodes@[1].uses@.contains(0));
        assert(!spec_node_ok(f, lost, r, 1));
        assert(spec_mapped(r, 1));
        assert(!spec_refines(f, lost, r));
    }
}

} // verus!
