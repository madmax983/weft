//! # L2-rc. Borrows through `Rc` handles in the borrowing mirror
//!
//! A mirror can borrow through an `Rc` handle (`ir_rc.rs`): the node is a
//! `BorrowPath` of the group root of the object type, and the side table
//! `EmbedRc` names the handle. The B1 runs of `embed(b)` treat the group
//! root as a local that is always there. B1rc (`proofs/borrowing/src/rc.rs`)
//! gives the runs with shared objects: a handle holds an object, the
//! object goes away with its last handle, and a borrow through `h` borrows
//! from the object that `h` holds at that time.
//!
//! This file proves:
//!
//! * `lemma_rc_params`: the table gives the parameters of B1rc (`params_ok`).
//! * `lemma_rc_cfg_ok`: if `rc_ok` passes, the conditions of B1rc hold on
//!   the B1 CFG of the mirror, for each annotation whose sets are the group
//!   sets of the mirror (`rc_cfg_ok`).
//! * `thm_ir_rc_no_ub`: if `embed_errors`, `accepts` and `rc_ok` pass, no
//!   run of the mirror with shared `rc` objects has UB
//!   (`cfg_soundness_rc` on the annotation of the fixpoint of the checker
//!   facts, `multi_link::thm_lfp_annotation_checks_m`).
//! * `thm_ir_rc_no_ub_checked`: the same with `accepts`, and with
//!   `rc_moves_ok` on the mirror and the rows of the facts: each node of the
//!   body that moves a handle that the body borrows through is a `Call` with
//!   a mutable argument that is a reference to the handle itself. B1rc has
//!   no move: a handle loses its object only at a `Free` of it or at a call
//!   that changes its root group (`fp_handle`). The result says that each
//!   step of the run at such a call can take the object away
//!   (`thm_cell_moves_rc`), so the run of B1rc can follow the move. After
//!   another move, the run of B1rc would keep the object while the program
//!   can free it, so the hypothesis is the part of the match of the two runs
//!   that the facts can show.

use vstd::prelude::*;
use crate::copies::{FactRows, RowPlace};
use crate::ir_refine::Refinement;
use crate::ir_embed::{EmbedBody, EmbedNode, EmbedGroup, EmbedInstr, spec_embed_ok, spec_bound_ok, spec_accepts, spec_caps,
    spec_clos_shape, spec_is_clo, spec_kinds_ok};
use crate::ir_rc::{
    EmbedRc, spec_rc_ok, spec_rc_node, spec_is_handle, spec_hroot, spec_cell, spec_plain, spec_no_cell,
    spec_args_no_cell, spec_has_handle, spec_rc_moves_ok, spec_moves_handle, spec_borrowed, spec_in_body,
    spec_held_place, rc_moves_ok, spec_cell_call, spec_cell_arg,
};
use crate::model::{Instr, SState, Group, Var, CVar, Local, Label, ub, root_group};
use crate::cfg::Cfg;
use crate::multi::{MState, cfg_check_w, instr_ok_m, arg_sets};
use crate::multi_link::{lfp_ann_m, thm_lfp_annotation_checks_m, sarg_sets};
use crate::dataflow_link::fits;
use crate::embed_link::{
    embed, embed_instr, embed_args, embed_path, embed_groups, embed_cgroups, embed_gset, embed_ms0, embed_ls,
    embed_unb, embed_cunb, embed_wide, live_set, is_ref, den, den_at, lemma_gset, lemma_doms, lemma_fits_path,
    lemma_embed_facts_ok, lemma_embed_bound, lemma_embed_w0301, lemma_accepts, mirror_accepts,
};
use crate::rc::{
    RState, params_ok, rc_cfg_ok, rc_node_ok, plain_node_ok, plain_instr, has_ret, eff_sets, no_cell_mut,
    rc_inv, is_rc_trace, cfg_soundness_rc, fp_handle, thm_cell_moves_rc,
};

verus! {

// ---------------------------------------------------------------------------
// The parameters of B1rc
// ---------------------------------------------------------------------------

/// The locals below `nl`, as a set.
pub open spec fn below_nl(nl: usize) -> Set<Local> {
    Seq::new(nl as nat, |x: int| x as nat).to_set()
}

/// A local is in the set exactly when it is below `nl`.
pub proof fn lemma_below_nl(nl: usize)
    ensures
        forall|x: Local| #[trigger] below_nl(nl).contains(x) <==> x < nl,
{
    let s = Seq::new(nl as nat, |x: int| x as nat);
    s.to_set_ensures();
    assert forall|x: Local| #[trigger] below_nl(nl).contains(x) <==> x < nl by {
        if x < nl {
            assert(s[x as int] == x);
        }
    }
}

/// The group roots of the table.
pub open spec fn rc_rr(b: EmbedBody, rc: EmbedRc) -> Set<Local> {
    below_nl(b.nl).filter(|x: Local| rc.root@[x as int])
}

/// The handles of the table, each with the group root of its object type.
pub open spec fn rc_hg(b: EmbedBody, rc: EmbedRc) -> Map<Local, Local> {
    Map::new(below_nl(b.nl).filter(|h: Local| rc.handle@[h as int] is Some), |h: Local| rc.handle@[h as int]->0 as nat)
}

/// The handle of each node of the B1 CFG of the mirror.
pub open spec fn embed_rb(b: EmbedBody, rc: EmbedRc) -> Seq<Option<Local>> {
    Seq::new(
        b.nodes@.len(),
        |n: int|
            match rc.through@[n] {
                Some(h) => Some(h as nat),
                None => None,
            },
    )
}

/// The members of `rc_rr` and `rc_hg`.
pub proof fn lemma_rc_sets(b: EmbedBody, rc: EmbedRc)
    requires
        spec_rc_ok(b, rc),
    ensures
        forall|x: Local| #[trigger] rc_rr(b, rc).contains(x) <==> x < b.nl && rc.root@[x as int],
        forall|h: Local| #[trigger] rc_hg(b, rc).contains_key(h) <==> h < b.nl && rc.handle@[h as int] is Some,
        forall|h: Local| #[trigger] rc_hg(b, rc).contains_key(h) ==> rc_hg(b, rc)[h] == rc.handle@[h as int]->0 as nat,
{
    lemma_below_nl(b.nl);
}

/// The table gives the parameters of B1rc.
pub proof fn lemma_rc_params(b: EmbedBody, rc: EmbedRc)
    requires
        spec_rc_ok(b, rc),
    ensures
        params_ok(b.nl as nat, rc_rr(b, rc), rc_hg(b, rc)),
{
    lemma_rc_sets(b, rc);
    let hg = rc_hg(b, rc);
    let rr = rc_rr(b, rc);
    assert forall|h: Local| #[trigger] hg.contains_key(h) implies h < b.nl && !rr.contains(h) && rr.contains(hg[h]) by {
        assert(rc.handle@[h as int] is Some);
    }
}

// ---------------------------------------------------------------------------
// The conditions of B1rc on the mirror
// ---------------------------------------------------------------------------

/// The sets of the annotation are the group sets of the mirror.
pub open spec fn ann_groups(b: EmbedBody, ann: Seq<MState>) -> bool {
    &&& ann.len() == b.nodes@.len()
    &&& forall|n: int, v: Var|
        0 <= n < ann.len() && #[trigger] ann[n].vars.contains_key(v) ==> embed_groups(b).contains_key(v)
            && ann[n].vars[v] == embed_groups(b)[v]
    &&& forall|n: int, c: CVar|
        0 <= n < ann.len() && #[trigger] ann[n].clos.contains_key(c) ==> embed_cgroups(b).contains_key(c)
            && ann[n].clos[c] == embed_cgroups(b)[c]
}

/// The annotation of the fixpoint has the group sets of the mirror.
pub proof fn lemma_lfp_ann_groups(b: EmbedBody, unb: spec_fn(int, int) -> bool)
    ensures
        ann_groups(
            b,
            lfp_ann_m(embed(b), embed_ls(b), embed_groups(b), embed_cgroups(b), embed_unb(b, unb), embed_cunb(b, unb)),
        ),
{
}

/// The set of a reference of the mirror.
proof fn lemma_ref_set(b: EmbedBody, v: usize)
    requires
        embed_groups(b).contains_key(v as nat),
    ensures
        v < b.groups@.len(),
        embed_groups(b)[v as nat] == embed_gset(b.groups@[v as int]@),
{
    lemma_doms(b);
    assert(is_ref(b, v as nat));
}

/// The set of a group with a path that is not empty has the group of the
/// labels of the path.
proof fn lemma_has_handle_set(b: EmbedBody, dst: usize, h: usize)
    requires
        spec_has_handle(b, dst, h),
    ensures
        exists|q: Seq<Label>| q.len() > 0 && #[trigger] embed_gset(b.groups@[dst as int]@).contains(Group { root: h as nat, path: q }),
{
    let gs = b.groups@[dst as int]@;
    let k = choose|k: int| 0 <= k < gs.len() && (#[trigger] gs[k]).root == h && gs[k].path@.len() > 0;
    let gg = gs[k];
    let q = embed_path(gg.path@);
    lemma_fits_path(gg.path@);
    assert(q.is_prefix_of(q)) by {
        assert(q.subrange(0, q.len() as int) =~= q);
    }
    assert(den(gg, Group { root: h as nat, path: q }));
    lemma_gset(gs);
    assert(embed_gset(gs).contains(Group { root: h as nat, path: q }));
}

/// A mirror group that stands for the root group of local `h` has the
/// root `h` and an empty path.
proof fn lemma_den_root(g: EmbedGroup, h: Local)
    requires
        den(g, root_group(h)),
    ensures
        g.root as nat == h,
        g.path@.len() == 0,
{
    if !g.wild {
        assert(embed_path(g.path@).len() == 0);
    }
}

/// If `rc_ok` passes, the conditions of B1rc hold on the B1 CFG of the
/// mirror, for an accepted annotation with the group sets of the mirror.
pub proof fn lemma_rc_cfg_ok(b: EmbedBody, rc: EmbedRc, ms0: MState, ann: Seq<MState>)
    requires
        spec_embed_ok(b),
        spec_rc_ok(b, rc),
        cfg_check_w(embed(b), ms0, ann, embed_wide(b)),
        ann_groups(b, ann),
    ensures
        rc_cfg_ok(b.nl as nat, rc_rr(b, rc), rc_hg(b, rc), embed(b), embed_rb(b, rc), ann),
{
    let k = b.nl as nat;
    let rr = rc_rr(b, rc);
    let hg = rc_hg(b, rc);
    let cfg = embed(b);
    let rb = embed_rb(b, rc);
    lemma_rc_sets(b, rc);
    assert forall|n: int| 0 <= n < cfg.len() implies match #[trigger] rb[n] {
        Some(h) => rc_node_ok(hg, cfg, ann, n, h),
        None => plain_node_ok(k, rr, hg, cfg[n].instr, ann[n]),
    } by {
        assert(spec_rc_node(b, rc, n));
        let ei = b.nodes@[n].instr;
        match rc.through@[n] {
            Some(h) => {
                assert(spec_is_handle(rc, h));
                assert(hg.contains_key(h as nat));
                match ei {
                    EmbedInstr::BorrowPath { dst, x, path } => {
                        assert(cfg[n].instr == embed_instr(ei, n));
                        assert forall|j: int|
                            0 <= j < cfg[n].succs.len() && #[trigger] ann[cfg[n].succs[j] as int].vars.contains_key(dst as nat)
                                implies exists|q: Seq<Label>|
                            q.len() > 0 && #[trigger] ann[cfg[n].succs[j] as int].vars[dst as nat].contains(Group { root: h as nat, path: q }) by {
                            let m = cfg[n].succs[j] as int;
                            assert(0 <= m < cfg.len());
                            lemma_ref_set(b, dst);
                            lemma_has_handle_set(b, dst, h);
                        }
                    },
                    _ => {},
                }
            },
            None => {
                assert(spec_plain(rc, ei, b.nl));
                assert(spec_no_cell(b, rc, ei));
                assert(cfg[n].instr == embed_instr(ei, n));
                match ei {
                    EmbedInstr::CallRet { args, arg, up, path } => {
                        let i = cfg[n].instr;
                        assert(instr_ok_m(ann[n], i));
                        let ea = embed_args(args@);
                        let gs = arg_sets(ann[n], ea);
                        assert(eff_sets(ann[n], i) == gs);
                        assert forall|j: int, h: Local|
                            0 <= j < gs.len() && (#[trigger] gs[j]).1 && #[trigger] hg.contains_key(h) implies !gs[j].0.contains(
                            Group { root: h, path: Seq::empty() }) by {
                            assert(ea[j].0 == args@[j].0 as nat);
                            assert(ann[n].vars.contains_key(ea[j].0));
                            assert(args@[j].1);
                            lemma_ref_set(b, args@[j].0);
                            let gl = b.groups@[args@[j].0 as int]@;
                            if gs[j].0.contains(root_group(h)) {
                                lemma_gset(gl);
                                let kk = choose|kk: int| 0 <= kk < gl.len() && #[trigger] den(gl[kk], root_group(h));
                                lemma_den_root(gl[kk], h);
                                assert(spec_cell(rc, gl[kk]));
                                assert(false);
                            }
                        }
                        assert(no_cell_mut(hg, eff_sets(ann[n], i)));
                    },
                    EmbedInstr::InvokeRet { clo, .. } => {
                        let i = cfg[n].instr;
                        assert(instr_ok_m(ann[n], i));
                        assert(spec_kinds_ok(b.nodes@[n].instr, b.clos@, b.wide@));
                        let caps = spec_caps(b.clos@, clo);
                        let ea = embed_args(caps);
                        lemma_doms(b);
                        assert(clo as nat as usize == clo);
                        assert(ann[n].clos.contains_key(clo as nat));
                        let gs = eff_sets(ann[n], i);
                        assert(gs =~= arg_sets(ann[n], Seq::empty()) + embed_cgroups(b)[clo as nat]);
                        assert(gs =~= sarg_sets(embed_groups(b), ea));
                        assert forall|j: int, h: Local|
                            0 <= j < gs.len() && (#[trigger] gs[j]).1 && #[trigger] hg.contains_key(h) implies !gs[j].0.contains(
                            Group { root: h, path: Seq::empty() }) by {
                            assert(spec_clos_shape(b));
                            assert(spec_is_clo(b.clos@, clo));
                            assert(b.clos@[clo as int]->0@[j].0 < b.clos@.len());
                            assert(ea[j].0 == caps[j].0 as nat);
                            assert(caps[j].1);
                            assert(caps[j].0 as nat as usize == caps[j].0);
                            assert(is_ref(b, caps[j].0 as nat));
                            let gl = b.groups@[caps[j].0 as int]@;
                            assert(gs[j].0 == embed_gset(gl));
                            if gs[j].0.contains(root_group(h)) {
                                lemma_gset(gl);
                                let kk = choose|kk: int| 0 <= kk < gl.len() && #[trigger] den(gl[kk], root_group(h));
                                lemma_den_root(gl[kk], h);
                                assert(spec_cell(rc, gl[kk]));
                                assert(false);
                            }
                        }
                        assert(no_cell_mut(hg, eff_sets(ann[n], i)));
                    },
                    _ => {},
                }
            },
        }
    }
}

// ---------------------------------------------------------------------------
// The theorem
// ---------------------------------------------------------------------------

/// **L2-rc.** If the embedding check passes, the checker accepts the
/// facts of the mirror, and `rc_ok` passes, then no run of the mirror with
/// shared `rc` objects has UB: each handle holds an object of its group,
/// an object goes away with its last handle, and a borrow through a handle
/// borrows from the object that it holds. The run starts in a B1 state
/// that selects the start state of the mirror on the groups of the run.
pub proof fn thm_ir_rc_no_ub(
    b: EmbedBody,
    rc: EmbedRc,
    unb: spec_fn(int, int) -> bool,
    ss0: SState,
    path: Seq<nat>,
    trace: Seq<RState>,
)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        mirror_accepts(b),
        spec_rc_ok(b, rc),
        rc_inv(b.nl as nat, rc_rr(b, rc), rc_hg(b, rc), trace[0], ss0, embed_ms0(b)),
        is_rc_trace(b.nl as nat, rc_rr(b, rc), rc_hg(b, rc), embed(b), embed_rb(b, rc), path, trace),
    ensures
        forall|j: int| 0 <= j < trace.len() ==> !#[trigger] ub(trace[j].v, embed(b)[path[j] as int].instr),
{
    let ssm = SState { locals: live_set(b, 0), vars: Map::empty(), clos: Map::empty() };
    lemma_embed_facts_ok(b, ssm);
    lemma_embed_bound(b, unb);
    lemma_embed_w0301(b, unb);
    let ms0 = embed_ms0(b);
    let ann = lfp_ann_m(embed(b), embed_ls(b), embed_groups(b), embed_cgroups(b), embed_unb(b, unb), embed_cunb(b, unb));
    thm_lfp_annotation_checks_m(
        embed(b),
        ssm,
        ms0,
        embed_ls(b),
        embed_groups(b),
        embed_cgroups(b),
        embed_unb(b, unb),
        embed_cunb(b, unb),
        embed_wide(b),
    );
    lemma_lfp_ann_groups(b, unb);
    lemma_rc_cfg_ok(b, rc, ms0, ann);
    lemma_rc_params(b, rc);
    cfg_soundness_rc(b.nl as nat, rc_rr(b, rc), rc_hg(b, rc), embed(b), embed_rb(b, rc), ss0, ms0, ann, embed_wide(b), path, trace);
}

/// The set of a reference to handle `h` itself (`spec_cell_arg`) has only
/// the root group of `h`.
proof fn lemma_cell_set(b: EmbedBody, w: usize, h: usize)
    requires
        spec_cell_arg(b, w, h),
    ensures
        forall|g: Group| #[trigger] embed_gset(b.groups@[w as int]@).contains(g) ==> g == root_group(h as nat),
{
    let gs = b.groups@[w as int]@;
    lemma_gset(gs);
    assert forall|g: Group| #[trigger] embed_gset(gs).contains(g) implies g == root_group(h as nat) by {
        let k = choose|k: int| 0 <= k < gs.len() && #[trigger] den(gs[k], g);
        assert(k == 0);
        assert(embed_path(gs[0].path@) =~= Seq::<Label>::empty());
    }
}

/// The same with the verified decisions `accepts` (`spec_accepts`) and
/// `rc_moves_ok` (`spec_rc_moves_ok` on the mirror, the rows `rows` of the
/// facts and the map `map` of the body), as `weft check --proof-coverage`
/// runs them. B1rc has no move: a handle loses its object only at a `Free`
/// of it or at a call that can take the object away (`fp_handle`). The
/// result also says that each node of the body that moves a handle that the
/// body borrows through is a `Call` of the mirror with a mutable argument
/// that is a reference to the handle itself, and that each step of the run
/// at that call can take the object away from the handle (`fp_handle`,
/// `thm_cell_moves_rc`). So the run of B1rc can follow the move.
pub proof fn thm_ir_rc_no_ub_checked(
    b: EmbedBody,
    rc: EmbedRc,
    rows: FactRows,
    map: Refinement,
    unb: spec_fn(int, int) -> bool,
    ss0: SState,
    path: Seq<nat>,
    trace: Seq<RState>,
)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        spec_accepts(b),
        spec_rc_ok(b, rc),
        spec_rc_moves_ok(b, rows, map, rc),
        rc_inv(b.nl as nat, rc_rr(b, rc), rc_hg(b, rc), trace[0], ss0, embed_ms0(b)),
        is_rc_trace(b.nl as nat, rc_rr(b, rc), rc_hg(b, rc), embed(b), embed_rb(b, rc), path, trace),
    ensures
        forall|j: int| 0 <= j < trace.len() ==> !#[trigger] ub(trace[j].v, embed(b)[path[j] as int].instr),
        forall|i: int, j: int|
            0 <= i < rows.moved_at@.len() && 0 <= j < rows.owner@.len() && spec_in_body(map, (#[trigger] rows.moved_at@[i]).1)
                && (#[trigger] rows.owner@[j]).1 == rows.moved_at@[i].0 && spec_held_place(rows, rc, rows.owner@[j].0)
                ==> spec_cell_call(b, map, rows.moved_at@[i].1, rows.places@[rows.owner@[j].0 as int].root),
        forall|i: int|
            0 <= i < rows.moved_part@.len() && spec_in_body(map, (#[trigger] rows.moved_part@[i]).1) && spec_held_place(
                rows,
                rc,
                rows.moved_part@[i].0,
            ) ==> spec_cell_call(b, map, rows.moved_part@[i].1, rows.places@[rows.moved_part@[i].0 as int].root),
        forall|n: usize, h: usize, j: int|
            #![trigger spec_cell_call(b, map, n, h), path[j]]
            spec_cell_call(b, map, n, h) && spec_is_handle(rc, h) && 0 <= j < trace.len() && path[j]
                == map.node_of@[n as int]->0 ==> fp_handle(trace[j].v, embed(b)[path[j] as int].instr, h as nat),
{
    lemma_accepts(b);
    thm_ir_rc_no_ub(b, rc, unb, ss0, path, trace);
    let k = b.nl as nat;
    let rr = rc_rr(b, rc);
    let hg = rc_hg(b, rc);
    let ssm = SState { locals: live_set(b, 0), vars: Map::empty(), clos: Map::empty() };
    lemma_embed_facts_ok(b, ssm);
    lemma_embed_bound(b, unb);
    lemma_embed_w0301(b, unb);
    let ms0 = embed_ms0(b);
    let ann = lfp_ann_m(embed(b), embed_ls(b), embed_groups(b), embed_cgroups(b), embed_unb(b, unb), embed_cunb(b, unb));
    thm_lfp_annotation_checks_m(
        embed(b),
        ssm,
        ms0,
        embed_ls(b),
        embed_groups(b),
        embed_cgroups(b),
        embed_unb(b, unb),
        embed_cunb(b, unb),
        embed_wide(b),
    );
    lemma_lfp_ann_groups(b, unb);
    lemma_rc_cfg_ok(b, rc, ms0, ann);
    lemma_rc_params(b, rc);
    lemma_rc_sets(b, rc);
    assert forall|n: usize, h: usize, j: int|
        #![trigger spec_cell_call(b, map, n, h), path[j]]
        spec_cell_call(b, map, n, h) && spec_is_handle(rc, h) && 0 <= j < trace.len() && path[j]
            == map.node_of@[n as int]->0 implies fp_handle(trace[j].v, embed(b)[path[j] as int].instr, h as nat) by {
        let m = map.node_of@[n as int]->0;
        match b.nodes@[m as int].instr {
            EmbedInstr::Call { args } => {
                let a = choose|a: int| 0 <= a < args@.len() && (#[trigger] args@[a]).1 && spec_cell_arg(b, args@[a].0, h);
                let w = args@[a].0;
                lemma_cell_set(b, w, h);
                let i = embed(b)[m as int].instr;
                assert(i == Instr::Call { args: embed_args(args@), ret: None });
                assert(embed_args(args@)[a] == (w as nat, true));
                assert forall|g: Group|
                    ann[m as int].vars.contains_key(w as nat) && #[trigger] ann[m as int].vars[w as nat].contains(g)
                        implies g == root_group(h as nat) by {
                    lemma_ref_set(b, w);
                }
                assert(hg.contains_key(h as nat));
                thm_cell_moves_rc(k, rr, hg, embed(b), embed_rb(b, rc), ss0, ms0, ann, embed_wide(b), path, trace, j, h as nat, a);
            },
            _ => {},
        }
    }
}

/// A mirror of two nodes: a `Nop`, then node 1 with instruction `i`.
/// Variable 0 has one group: the root group of local 0.
fn ex_cell_body(i: EmbedInstr) -> (r: EmbedBody)
    ensures
        r.nodes@.len() == 2,
        r.nodes@[1].instr == i,
        r.groups@.len() == 1,
        r.groups@[0]@.len() == 1,
        r.groups@[0]@[0].root == 0,
        r.groups@[0]@[0].path@.len() == 0,
        !r.groups@[0]@[0].wild,
{
    let mut nodes: Vec<EmbedNode> = Vec::new();
    nodes.push(EmbedNode { instr: EmbedInstr::Nop, succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() });
    nodes.push(EmbedNode { instr: i, succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() });
    let mut g: Vec<EmbedGroup> = Vec::new();
    g.push(EmbedGroup { root: 0, path: Vec::new(), wild: false });
    let mut groups: Vec<Vec<EmbedGroup>> = Vec::new();
    groups.push(g);
    EmbedBody { nodes, groups, params: Vec::new(), nl: 1, live: Vec::new(), clos: Vec::new(), wide: Vec::new() }
}

/// Vacuity guard of `rc_moves_ok`: node 1 of the body moves variable 1,
/// which the root place 0 owns, and node 1 borrows through handle 0. If
/// the mirror node is a `Nop`, the check fails (`spec_rc_moves_ok` does not
/// hold). If it is a `Call` with a mutable argument that is a reference to
/// handle 0 itself, `spec_rc_moves_ok` holds. With no borrow through a
/// handle, it holds for the `Nop` mirror too.
pub fn ex_rc_moves_not_vacuous() {
    let mut r = crate::copies_link::ex_rows(true);
    let mut places: Vec<RowPlace> = Vec::new();
    places.push(RowPlace { root: 0, parent: None, steps: Vec::new(), wildcard: false, one_place: false });
    r.places = places;
    let mut moved: Vec<(usize, usize)> = Vec::new();
    moved.push((1, 1));
    r.moved_at = moved;
    r.moved_part = Vec::new();
    r.roots = 1;
    let mut node_of: Vec<Option<usize>> = Vec::new();
    node_of.push(Some(0));
    node_of.push(Some(1));
    let map = Refinement { node_of, var_of: Vec::new(), inert: Vec::new() };
    let mut through: Vec<Option<usize>> = Vec::new();
    through.push(None);
    through.push(Some(0));
    let rc = EmbedRc { root: Vec::new(), handle: Vec::new(), through };
    let nop = ex_cell_body(EmbedInstr::Nop);
    let ok = rc_moves_ok(&nop, &r, &map, &rc);
    let mut args: Vec<(usize, bool)> = Vec::new();
    args.push((0, true));
    let call = ex_cell_body(EmbedInstr::Call { args });
    let mut none: Vec<Option<usize>> = Vec::new();
    none.push(None);
    none.push(None);
    let rc0 = EmbedRc { root: Vec::new(), handle: Vec::new(), through: none };
    proof {
        assert(rc.through@[1] == Some(0usize));
        assert(spec_borrowed(rc, 0));
        assert(r.moved_at@[0] == (1usize, 1usize));
        assert(r.owner@[0] == (0usize, 1usize));
        assert(spec_in_body(map, 1));
        assert(spec_held_place(r, rc, 0));
        assert(!spec_cell_call(nop, map, 1, 0));
        assert(spec_moves_handle(nop, r, map, rc));
        assert(!ok);
        match call.nodes@[1].instr {
            EmbedInstr::Call { args: a } => {
                assert(a@[0] == (0usize, true));
                assert(spec_cell_arg(call, 0, 0));
            },
            _ => {},
        }
        assert(spec_cell_call(call, map, 1, 0));
        assert(r.moved_part@.len() == 0);
        assert forall|i: int, j: int|
            0 <= i < r.moved_at@.len() && 0 <= j < r.owner@.len() && spec_in_body(map, (#[trigger] r.moved_at@[i]).1)
                && (#[trigger] r.owner@[j]).1 == r.moved_at@[i].0 && spec_held_place(r, rc, r.owner@[j].0)
                implies spec_cell_call(call, map, r.moved_at@[i].1, r.places@[r.owner@[j].0 as int].root) by {
            assert(i == 0);
            assert(r.places@[r.owner@[j].0 as int].root == 0);
        }
        assert(spec_rc_moves_ok(call, r, map, rc));
        assert forall|h: usize| !spec_borrowed(rc0, h) by {
            assert forall|n: int| 0 <= n < rc0.through@.len() implies rc0.through@[n] != Some(h) by {
                assert(rc0.through@[n] is None);
            }
        }
        assert(spec_rc_moves_ok(nop, r, map, rc0));
    }
}

} // verus!
