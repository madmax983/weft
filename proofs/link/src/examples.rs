//! # Examples: the hypotheses hold, and each gap is real
//!
//! * Places: rule 3 and the model agree on a typed place pair. Split steps
//!   break the plain exact link (`ex_split_alias_not_in_model`). The coarse
//!   link of split places holds, and it spares only the other side of the
//!   same split (`ex_split_coarse`). A run of the B3 example `en_ok` meets
//!   each hypothesis of `thm_rule3_layout_sound_from_start`
//!   (`ex_rule3_layout_applies`).
//! * Dataflow: a CFG with a borrow, a child reference, a mutating call and a
//!   read meets the static hypotheses of `thm_w0301_no_ub` (`ex_accepted`),
//!   and a concrete run meets the run hypotheses (`ex_accepted_run`). A loop
//!   with a rebind meets the static hypotheses too (`ex_loop_accepted`).
//!   W0301 and every model annotation reject the variant that reads the
//!   child reference after the call. A B1 call that both invalidates and
//!   rebinds a reference shows why `thm_dataflow_exact` needs `no_gen_kill`.
//! * Lifecycle: a double resume of a `once` continuation fails in exec where
//!   the model reaches `err_resume_used`. A fresh `multi` continuation shows
//!   the abort difference of `drop_now`, and the failed resume after it
//!   (`ex_multi_dropped_resume`). A linear value runs through
//!   acquire, consume and a consume from a duplicated frame
//!   (`err_consumed_twice`). An unwind runs `on abort` once and then finds a
//!   dead value (`err_unwind_dead`).

use vstd::prelude::*;
use crate::places::{Step, StepKind, spec_invalidates, spec_step_alias};
use crate::layout::{lkills, flat, unstable, PStep, LPlace, LState, lpost, lss_at, lkilled, lsurvivors, linitial, is_ltrace, wf_schema, lwf, lub, lstep, lcheck};
use crate::layout_examples::{
    wsc, lss0, en_ok, en_bad, en_prefix, at, Fd, Vr, RW, RS, PA, W, example_en_ok, example_en_rejected,
    example_layout_soundness_applies,
};
use crate::places_link::*;
use crate::dataflow_link::*;
use crate::dataflow::{spec_closed, spec_edge, spec_in_lfp, lemma_step_sound};
use crate::layout::linstr_ok;
use crate::model::{Instr, SState, Group, Var, Ret, DState, post, instr_ok, killed, strict_child, arg_groups, owns, wf, step, kid_at, ptr_to, ub};
use crate::soundness::inv;
use crate::cfg::{Cfg, Node, cfg_check, sub_state, is_cfg_trace};
use crate::lifecycle::{Continuation, ContState, Linear, LinState, LinError, ConsumeFault};
use crate::lifecycle_link::*;
use crate::effects::model as em;

verus! {

// ---------------------------------------------------------------------------
// Places
// ---------------------------------------------------------------------------

pub open spec fn st_fld(id: u32) -> Step {
    Step { kind: StepKind::Field { id }, unstable: false }
}

pub open spec fn st_elem() -> Step {
    Step { kind: StepKind::Elem, unstable: true }
}

pub open spec fn st_var(id: u32) -> Step {
    Step { kind: StepKind::Variant { id }, unstable: true }
}

pub open spec fn st_seg(split: u32, hi: bool) -> Step {
    Step { kind: StepKind::Seg { split, hi }, unstable: true }
}

/// The stability that sema gives a collection with unstable elements.
pub open spec fn canonical_stab() -> spec_fn(Seq<Step>, StepKind) -> bool {
    |pre: Seq<Step>, k: StepKind| !(k is Field)
}

/// `mut(world.entities)` kills `&world.entities[]` in exec and in the model.
/// The places meet the hypotheses of `thm_invalidates_exact_typed`.
pub proof fn ex_push_kills_element_refs()
    ensures
        spec_invalidates(seq![st_fld(0)], seq![st_fld(0), st_elem()]),
        lkills(lplace(7, seq![st_fld(0)]), lplace(7, seq![st_fld(0), st_elem()])),
        !spec_invalidates(seq![st_fld(0), st_elem()], seq![st_fld(0), st_elem()]),
        !lkills(lplace(7, seq![st_fld(0), st_elem()]), lplace(7, seq![st_fld(0), st_elem()])),
{
    let m = seq![st_fld(0)];
    let p = seq![st_fld(0), st_elem()];
    assert(typed_by(canonical_stab(), m));
    assert(typed_by(canonical_stab(), p));
    assert(no_seg(m));
    assert(no_seg(p));
    assert(spec_step_alias(m[0], p[0]));
    assert(p[1].unstable);
    thm_invalidates_exact_typed(canonical_stab(), 7, m, 7, p);
    thm_invalidates_exact_typed(canonical_stab(), 7, p, 7, p);
}

/// **Gap witness.** `mut(v[..i])` can overlap `v[j..]`, so rule 3 kills a
/// reference into a payload in `v[j..]`. The model has no split steps: the
/// embedding gives the two sides different labels, and the model does not
/// kill. Thus split places are outside the exact link.
pub proof fn ex_split_alias_not_in_model()
    ensures
        spec_invalidates(seq![st_fld(0), st_seg(1, false)], seq![st_fld(0), st_seg(2, true), st_var(0)]),
        !lkills(lplace(7, seq![st_fld(0), st_seg(1, false)]), lplace(7, seq![st_fld(0), st_seg(2, true), st_var(0)])),
        !alias_exact(seq![st_fld(0), st_seg(1, false)], seq![st_fld(0), st_seg(2, true), st_var(0)]),
{
    let m = seq![st_fld(0), st_seg(1, false)];
    let p = seq![st_fld(0), st_seg(2, true), st_var(0)];
    assert(spec_step_alias(m[0], p[0]));
    assert(spec_step_alias(m[1], p[1]));
    assert(p[2].unstable);
    lemma_flat_lplace(7, m);
    lemma_flat_lplace(7, p);
    let fm = emb_path(m);
    let fp = emb_path(p);
    assert(fm[1] != fp[1]);
    assert(fp.subrange(0, 2)[1] == fp[1]);
    assert(!(fm =~= fp.subrange(0, fm.len() as int)));
    assert(m.subrange(0, 1) =~= p.subrange(0, 1));
    assert(m[1] != p[1]);
}

/// **Split places in the coarse model.** The model kills both coarse
/// references after the coarse `mut(v[..i])`. Rule 3 kills the reference
/// into `v[j..]` of another split. It spares the reference into the other
/// side `v[i..]` of the same split. The pairs meet the hypotheses of
/// `thm_split_exact_typed`.
pub proof fn ex_split_coarse()
    ensures
        lkills(lplace(7, coarse(seq![st_fld(0), st_seg(1, false)])), lplace(7, coarse(seq![st_fld(0), st_seg(2, true), st_var(0)]))),
        spec_invalidates(seq![st_fld(0), st_seg(1, false)], seq![st_fld(0), st_seg(2, true), st_var(0)]),
        lkills(lplace(7, coarse(seq![st_fld(0), st_seg(1, false)])), lplace(7, coarse(seq![st_fld(0), st_seg(1, true), st_var(0)]))),
        !spec_invalidates(seq![st_fld(0), st_seg(1, false)], seq![st_fld(0), st_seg(1, true), st_var(0)]),
        !no_opposite(seq![st_fld(0), st_seg(1, false)], seq![st_fld(0), st_seg(1, true), st_var(0)]),
{
    let m = seq![st_fld(0), st_seg(1, false)];
    let p2 = seq![st_fld(0), st_seg(2, true), st_var(0)];
    let p1 = seq![st_fld(0), st_seg(1, true), st_var(0)];
    lemma_coarse(m);
    lemma_coarse(p2);
    lemma_coarse(p1);
    assert(coarse(m) =~= seq![st_fld(0), st_elem()]);
    assert(coarse(p2) =~= seq![st_fld(0), st_elem(), st_var(0)]);
    assert(coarse(p1) =~= seq![st_fld(0), st_elem(), st_var(0)]);
    let cm = coarse(m);
    let cp = coarse(p1);
    assert(typed_by(canonical_stab(), cm));
    assert(typed_by(canonical_stab(), cp));
    assert(no_seg(cm));
    assert(no_seg(cp));
    // The coarse model kills: rule 3 holds on the coarse places.
    assert(spec_step_alias(cm[0], cp[0]));
    assert(spec_step_alias(cm[1], cp[1]));
    assert(cp[2].unstable);
    assert(spec_invalidates(cm, cp));
    thm_invalidates_exact_typed(canonical_stab(), 7, cm, 7, cp);
    // Rule 3 on the split places.
    assert(spec_step_alias(m[0], p2[0]));
    assert(spec_step_alias(m[1], p2[1]));
    assert(p2[2].unstable);
    assert(spec_invalidates(m, p2));
    assert(opposite_sides(m[1], p1[1]));
    assert(!spec_step_alias(m[1], p1[1]));
    thm_split_exact_typed(canonical_stab(), 7, m, 7, p1);
}

// ---------------------------------------------------------------------------
// Rule 3 as the kill rule of the B3 checker
// ---------------------------------------------------------------------------

/// The flat path of an inline place is its tail.
pub proof fn lemma_flat_inline(t: Seq<PStep>)
    ensures
        flat(at(t)) == t,
{
    assert(flat(at(t)) =~= t);
}

/// On the B3 example `en_ok` (`rw = &w; rs = &rw.state; pa = &payload of
/// Pair; set_state(mut rs); read rw.score`), rule 3 and `lkills` kill the
/// same references. Thus the two checkers have the same states.
pub proof fn lemma_en_rss(d: spec_fn(PStep) -> Step, ss0: crate::layout::LSState)
    requires
        keeps_stab(d),
        ss0.vars == Map::<Var, LPlace>::empty(),
    ensures
        forall|k: nat| k <= 5 ==> #[trigger] rss_at(d, ss0, en_ok(), k) == lss_at(ss0, en_ok(), k),
{
    let p = en_ok();
    assert(p[0] == crate::layout::LInstr::Borrow { dst: RW(), x: W() });
    assert(p[1] == crate::layout::LInstr::Field { dst: RS(), src: RW(), f: 3 });
    assert(p[2] == crate::layout::LInstr::Variant { dst: PA(), src: RS(), v: 0 });
    assert(p[3] == crate::layout::LInstr::Call { args: seq![(RS(), true)] });
    let s1 = lpost(ss0, p[0]);
    let s2 = lpost(s1, p[1]);
    let s3 = lpost(s2, p[2]);
    let s4 = lpost(s3, p[3]);
    assert(Seq::<PStep>::empty().push(Fd(3)) =~= seq![Fd(3)]);
    assert(seq![Fd(3)].push(Vr(0)) =~= seq![Fd(3), Vr(0)]);
    assert(s1.vars =~= map![RW() => at(seq![])]);
    assert(s2.vars =~= map![RW() => at(seq![]), RS() => at(seq![Fd(3)])]);
    assert(s3.vars =~= map![RW() => at(seq![]), RS() => at(seq![Fd(3)]), PA() => at(seq![Fd(3), Vr(0)])]);
    let args = seq![(RS(), true)];
    let m = at(seq![Fd(3)]);
    assert(s3.vars[args[0].0] == m);
    lemma_flat_inline(seq![]);
    lemma_flat_inline(seq![Fd(3)]);
    lemma_flat_inline(seq![Fd(3), Vr(0)]);
    // The mutation of `w.state` keeps `rw` and `rs`, and kills `pa`.
    assert forall|q: LPlace|
        #![trigger lkilled(s3, args, q)]
        #![trigger rkilled(d, s3, args, q)]
        q == at(seq![]) || q == m implies !lkilled(s3, args, q) && !rkilled(d, s3, args, q) by {
        assert forall|k: int| #![trigger args[k]] 0 <= k < args.len() && args[k].1 implies !lkills(s3.vars[args[k].0], q) && !rkills(
            d,
            s3.vars[args[k].0],
            q,
        ) by {
            assert(k == 0);
            assert(dpath(d, flat(q)).len() == flat(q).len());
            assert(dpath(d, flat(m)).len() == 1);
        }
    }
    let pa = at(seq![Fd(3), Vr(0)]);
    assert(seq![Fd(3)] =~= flat(pa).subrange(0, 1));
    assert(unstable(flat(pa)[1]));
    assert(lkills(m, pa));
    lemma_lkills_rkills(d, m, pa);
    assert(lkilled(s3, args, pa));
    assert(rkilled(d, s3, args, pa));
    assert(rsurvivors(d, s3, args) =~= lsurvivors(s3, args));
    assert(rss_at(d, ss0, p, 0) == ss0);
    assert(lss_at(ss0, p, 0) == ss0);
    assert(rss_at(d, ss0, p, 1) == s1);
    assert(lss_at(ss0, p, 1) == s1);
    assert(rss_at(d, ss0, p, 2) == s2);
    assert(lss_at(ss0, p, 2) == s2);
    assert(rss_at(d, ss0, p, 3) == s3);
    assert(lss_at(ss0, p, 3) == s3);
    assert(rss_at(d, ss0, p, 4) == s4);
    assert(lss_at(ss0, p, 4) == s4);
    assert(rss_at(d, ss0, p, 5) == lpost(s4, p[4]));
    assert(lss_at(ss0, p, 5) == lpost(s4, p[4]));
}

/// **Vacuity guard for the B3 link.** A run of `en_ok` meets every
/// hypothesis of `thm_rule3_layout_sound_from_start`, for each decoding that
/// keeps the stability. The mutable call in `en_ok` kills a reference.
pub proof fn ex_rule3_layout_applies(d: spec_fn(PStep) -> Step)
    requires
        keeps_stab(d),
    ensures
        rcheck(d, wsc(), lss0(), en_ok()),
        exists|trace: Seq<LState>|
            #![trigger is_ltrace(wsc(), en_ok(), trace)]
            {
                &&& is_ltrace(wsc(), en_ok(), trace)
                &&& wf_schema(wsc())
                &&& lwf(wsc(), trace[0])
                &&& rcheck(d, wsc(), linitial(trace[0]), en_ok())
                &&& trace.len() == 6
            },
{
    hide(lstep);
    hide(lub);
    hide(wf_schema);
    hide(lwf);
    example_en_ok();
    example_layout_soundness_applies();
    let trace = choose|trace: Seq<LState>|
        #![trigger is_ltrace(wsc(), en_ok(), trace)]
        {
            &&& is_ltrace(wsc(), en_ok(), trace)
            &&& wf_schema(wsc())
            &&& lwf(wsc(), trace[0])
            &&& lcheck(wsc(), linitial(trace[0]), en_ok())
            &&& trace.len() == 6
            &&& forall|k: int| 0 <= k < 5 ==> !#[trigger] lub(wsc(), trace[k], en_ok()[k])
        };
    let ssi = linitial(trace[0]);
    assert(ssi.vars =~= Map::<Var, LPlace>::empty());
    lemma_en_rss(d, ssi);
    lemma_en_rss(d, lss0());
    assert(lss0().vars =~= Map::<Var, LPlace>::empty());
    assert forall|k: nat| k < en_ok().len() implies #[trigger] linstr_ok(wsc(), rss_at(d, ssi, en_ok(), k), en_ok()[k as int]) by {
        assert(rss_at(d, ssi, en_ok(), k) == lss_at(ssi, en_ok(), k));
    }
    assert forall|k: nat| k < en_ok().len() implies #[trigger] linstr_ok(wsc(), rss_at(d, lss0(), en_ok(), k), en_ok()[k as int]) by {
        assert(rss_at(d, lss0(), en_ok(), k) == lss_at(lss0(), en_ok(), k));
    }
    assert(rcheck(d, wsc(), ssi, en_ok()));
    thm_rule3_layout_sound_from_start(d, wsc(), en_ok(), trace);
}

/// **Rejection agrees on B3.** The B3 checker with rule 3 rejects `en_bad`
/// (a read through `pa` after `set_state(mut rs)`), for each decoding that
/// keeps the stability.
pub proof fn ex_rule3_layout_rejects(d: spec_fn(PStep) -> Step)
    requires
        keeps_stab(d),
    ensures
        !rcheck(d, wsc(), lss0(), en_bad()),
{
    example_en_rejected();
    if rcheck(d, wsc(), lss0(), en_bad()) {
        thm_rcheck_lcheck(d, wsc(), lss0(), en_bad());
    }
}

// ---------------------------------------------------------------------------
// Dataflow
// ---------------------------------------------------------------------------

/// `r = &w; e = &r.items[i]; f(mut r); <last>`, with `w` = local 0, `r` =
/// variable 0, `e` = variable 1, `items` = label 5.
pub open spec fn ex_cfg(last: Instr) -> Cfg {
    seq![
        Node { instr: Instr::Borrow { dst: 0, x: 0 }, succs: seq![1nat] },
        Node { instr: Instr::Child { dst: 1, src: 0, label: 5 }, succs: seq![2nat] },
        Node { instr: Instr::Call { args: seq![(0nat, true)], ret: None }, succs: seq![3nat] },
        Node { instr: last, succs: Seq::<nat>::empty() },
    ]
}

/// The CFG that W0301 accepts: the last node reads `r`.
pub open spec fn ex_ok() -> Cfg {
    ex_cfg(Instr::Read { src: 0, field: 0 })
}

/// The CFG that W0301 rejects: the last node reads `e` after the call.
pub open spec fn ex_bad() -> Cfg {
    ex_cfg(Instr::Read { src: 1, field: 0 })
}

pub open spec fn ex_g() -> Map<Var, Group> {
    Map::empty().insert(0nat, Group { root: 0, path: Seq::empty() }).insert(1nat, Group { root: 0, path: seq![5nat] })
}

pub open spec fn ex_ss0() -> SState {
    SState { locals: Set::empty().insert(0nat), vars: Map::empty(), clos: Map::empty() }
}

/// `r` can be unbound at node 0, `e` at nodes 0 and 1.
pub open spec fn ex_unb() -> spec_fn(Var, int) -> bool {
    |v: Var, n: int| (v == 0 && n == 0) || (v == 1 && (n == 0 || n == 1))
}

/// The call invalidates `e` and not `r`.
pub proof fn lemma_ex_gen(last: Instr)
    requires
        last is Read,
    ensures
        forall|n: int| 0 <= n < 4 && n != 2 ==> !(#[trigger] invalidated_at(ex_cfg(last)[n].instr, ex_g(), 0)),
        !invalidated_at(ex_cfg(last)[2].instr, ex_g(), 0),
        invalidated_at(ex_cfg(last)[2].instr, ex_g(), 1),
        !binds(ex_cfg(last)[2].instr, 1),
{
    let g = ex_g();
    let args = seq![(0nat, true)];
    assert(gsteps(g[0].path).len() == 0);
    assert(!grp_invalidates(g[0], g[0]));
    assert(!call_invalidates(args, g, 0)) by {
        assert forall|k: int| 0 <= k < args.len() implies !(args[k].1 && #[trigger] grp_invalidates(g[args[k].0], g[0])) by {
            assert(k == 0);
        }
    }
    assert(fits(g[0].path));
    assert(fits(g[1].path));
    lemma_grp_invalidates(g[0], g[1]);
    assert(g[1].path.subrange(0, 0) =~= g[0].path);
    assert(strict_child(g[1], g[0]));
    assert(grp_invalidates(g[args[0].0], g[1]));
    assert(call_invalidates(args, g, 1));
}

/// The static facts of the example hold.
pub proof fn lemma_ex_facts(last: Instr)
    requires
        last == (Instr::Read { src: 0, field: 0 }) || last == (Instr::Read { src: 1, field: 0 }),
    ensures
        facts_ok(ex_cfg(last), ex_ss0(), ex_g()),
{
    let cfg = ex_cfg(last);
    let g = ex_g();
    assert(g[0nat].path.push(5nat) =~= seq![5nat]);
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_groups_ok(cfg[n].instr, g) by {
        if n == 2 {
            let args = seq![(0nat, true)];
            assert forall|k: int| 0 <= k < args.len() implies g.contains_key(#[trigger] args[k].0) by {
                assert(k == 0);
            }
        }
    }
    assert forall|v: Var| #[trigger] g.contains_key(v) implies fits(g[v].path) by {
        assert(v == 0 || v == 1);
    }
}

/// `r` is never invalid: the empty set is closed for `r`.
pub proof fn lemma_ex_r_valid(last: Instr, n: int)
    requires
        last is Read,
    ensures
        !lfp(ex_cfg(last), ex_g(), 0, n),
{
    let cfg = ex_cfg(last);
    let s = Set::<int>::empty();
    lemma_ex_gen(last);
    let gen = gen_seq(cfg, ex_g(), 0);
    assert forall|p: int| 0 <= p < gen.len() implies !#[trigger] gen[p] by {
        assert(gen[p] == invalidated_at(cfg[p].instr, ex_g(), 0));
    }
    assert(spec_closed(cfg_succ(cfg), gen, kill_seq(cfg, 0), s));
}

/// The bound-before-use hypothesis of the example holds.
pub proof fn lemma_ex_bound(last: Instr)
    requires
        last == (Instr::Read { src: 0, field: 0 }) || last == (Instr::Read { src: 1, field: 0 }),
    ensures
        last == (Instr::Read { src: 0, field: 0 }) ==> bound_before_use(ex_cfg(last), ex_ss0(), ex_g(), ex_unb()),
{
    let cfg = ex_cfg(last);
    let g = ex_g();
    let unb = ex_unb();
    assert forall|v: Var| g.contains_key(v) && !(ex_ss0().vars.contains_key(v) && ex_ss0().vars[v] == g[v]) implies #[trigger] unb(
        v,
        0,
    ) by {
        assert(v == 0 || v == 1);
    }
    assert forall|v: Var, n: int, j: int|
        #![trigger unb(v, n), cfg[n].succs[j]]
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && unb(v, n) && !binds(cfg[n].instr, v) implies unb(
        v,
        cfg[n].succs[j] as int,
    ) by {
        assert(n == 0 || n == 1);
        assert(j == 0);
    }
    if last == (Instr::Read { src: 0, field: 0 }) {
        assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) implies !unb(v, n) by {
            if n == 2 {
                let args = seq![(0nat, true)];
                let k = choose|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v;
                assert(k == 0);
            }
        }
    }
}

/// **Vacuity guard.** The accepted example meets every hypothesis of
/// `thm_w0301_no_ub`. Its annotation passes `cfg_check`, and `e` is invalid
/// after the call.
pub proof fn ex_accepted()
    ensures
        facts_ok(ex_ok(), ex_ss0(), ex_g()),
        w0301_ok(ex_ok(), ex_g()),
        bound_before_use(ex_ok(), ex_ss0(), ex_g(), ex_unb()),
        cfg_check(ex_ok(), ex_ss0(), lfp_ann(ex_ok(), ex_ss0(), ex_g(), ex_unb())),
        lfp(ex_ok(), ex_g(), 1, 3),
        !lfp_ann(ex_ok(), ex_ss0(), ex_g(), ex_unb())[3].vars.contains_key(1),
{
    let cfg = ex_ok();
    let g = ex_g();
    let last = Instr::Read { src: 0, field: 0 };
    lemma_ex_facts(last);
    lemma_ex_bound(last);
    lemma_ex_gen(last);
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) implies !lfp(cfg, g, v, n) by {
        if n == 2 {
            let args = seq![(0nat, true)];
            let k = choose|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v;
            assert(k == 0);
        }
        assert(v == 0);
        lemma_ex_r_valid(last, n);
    }
    thm_lfp_annotation_checks(cfg, ex_ss0(), g, ex_unb());
    lemma_lfp_step(cfg, g, 1, 2, 0);
    lemma_ann_vars(cfg, g, ex_unb(), 3);
}

/// The heap of the run: local 0 owns allocation 0, and allocation 0 owns
/// allocation 1 through a kid with label 5.
pub open spec fn ex_heap() -> crate::model::Heap {
    Map::empty().insert(
        0nat,
        crate::model::Obj { stamp: 0, ty: 0, data: seq![1int], kids: seq![(5nat, 1nat)] },
    ).insert(1nat, crate::model::Obj { stamp: 1, ty: 0, data: seq![1int], kids: Seq::empty() })
}

/// The start state of the run.
pub open spec fn ex_d0() -> DState {
    DState { heap: ex_heap(), locals: Map::empty().insert(0nat, 0nat), vars: Map::empty(), clos: Map::empty(), next_stamp: 2 }
}

/// The state after `r = &w`.
pub open spec fn ex_d1() -> DState {
    DState { vars: ex_d0().vars.insert(0nat, ptr_to(ex_heap(), 0)), ..ex_d0() }
}

/// The state after `e = &r.items[i]`.
pub open spec fn ex_d2() -> DState {
    DState { vars: ex_d1().vars.insert(1nat, ptr_to(ex_heap(), 1)), ..ex_d1() }
}

/// **Vacuity guard with a run.** A concrete run of the accepted example up
/// to the call meets the run hypotheses of `thm_w0301_no_ub` (`inv` at the
/// start and `is_cfg_trace`). Thus all its hypotheses hold together, and
/// the theorem gives that the call does not get a dangling argument.
pub proof fn ex_accepted_run()
    ensures
        inv(ex_d0(), ex_ss0()),
        is_cfg_trace(ex_ok(), seq![0nat, 1nat, 2nat], seq![ex_d0(), ex_d1(), ex_d2()]),
        !ub(ex_d2(), ex_ok()[2].instr),
{
    let h = ex_heap();
    let d0 = ex_d0();
    let path = seq![0nat, 1nat, 2nat];
    let trace = seq![ex_d0(), ex_d1(), ex_d2()];
    let cfg = ex_ok();
    // The start state is well formed.
    assert forall|b1: crate::model::Addr, i1: int, b2: crate::model::Addr, i2: int, c: crate::model::Addr|
        #[trigger] owns(h, b1, i1, c) && #[trigger] owns(h, b2, i2, c) implies b1 == b2 && i1 == i2 by {
        assert(b1 == 0 || b1 == 1);
        assert(b2 == 0 || b2 == 1);
    }
    assert forall|b: crate::model::Addr, i: int| !#[trigger] owns(h, b, i, 0nat) by {
        if owns(h, b, i, 0nat) {
            assert(b == 0 || b == 1);
        }
    }
    assert forall|a: crate::model::Addr, b: crate::model::Addr|
        h.contains_key(a) && h.contains_key(b) && #[trigger] h[a].stamp == #[trigger] h[b].stamp implies a == b by {
        assert(a == 0 || a == 1);
        assert(b == 0 || b == 1);
    }
    assert forall|b: crate::model::Addr, i: int|
        h.contains_key(b) && 0 <= i < h[b].kids.len() implies h.contains_key(#[trigger] h[b].kids[i].1) by {
        assert(b == 0 || b == 1);
    }
    assert(wf(d0));
    assert(ex_ss0().locals =~= d0.locals.dom());
    assert(inv(d0, ex_ss0()));
    // The run follows the CFG edges.
    assert(step(ex_d0(), cfg[0].instr, ex_d1()));
    assert(kid_at(h, ex_d1().vars[0nat].addr, (5nat, 0nat)) == Some(1nat));
    assert(step(ex_d1(), cfg[1].instr, ex_d2()));
    assert(cfg[0].succs.contains(1nat)) by {
        assert(cfg[0].succs[0] == 1nat);
    }
    assert(cfg[1].succs.contains(2nat)) by {
        assert(cfg[1].succs[0] == 2nat);
    }
    assert(is_cfg_trace(cfg, path, trace));
    // The theorem applies.
    ex_accepted();
    thm_w0301_no_ub(cfg, ex_ss0(), ex_g(), ex_unb(), path, trace);
    assert(trace[2] == ex_d2());
    assert(path[2] == 2);
}

/// **Rejection agrees.** W0301 rejects the bad example, and no model
/// annotation with the static groups passes `cfg_check` for it.
pub proof fn ex_rejected(a: Seq<SState>)
    requires
        agrees(a, ex_g()),
    ensures
        uses(ex_bad()[3].instr, 1) && lfp(ex_bad(), ex_g(), 1, 3),
        !cfg_check(ex_bad(), ex_ss0(), a),
{
    let cfg = ex_bad();
    let g = ex_g();
    let last = Instr::Read { src: 1, field: 0 };
    lemma_ex_facts(last);
    lemma_ex_gen(last);
    lemma_lfp_step(cfg, g, 1, 2, 0);
    let gen = gen_eff_seq(cfg, g, 1);
    let kill = kill_seq(cfg, 1);
    lemma_cfg_succ(cfg, gen, kill);
    assert(gen[2]);
    lemma_step_sound(cfg_succ(cfg), gen, kill, 2, 0);
    assert(cfg_succ(cfg)[2][0] as int == 3);
    if cfg_check(cfg, ex_ss0(), a) {
        thm_model_invalid_contains_lfp(cfg, ex_ss0(), g, a, 1, 3);
        assert(instr_ok(a[3], cfg[3].instr));
    }
}

/// A loop: `0: r = &w; 1: e = &r.items[i]; 2: read e; 3: f(mut r)`, then
/// back to 1 or on to `4: read r`. The call invalidates `e`, and node 1
/// rebinds `e` before the read.
pub open spec fn lp_cfg() -> Cfg {
    seq![
        Node { instr: Instr::Borrow { dst: 0, x: 0 }, succs: seq![1nat] },
        Node { instr: Instr::Child { dst: 1, src: 0, label: 5 }, succs: seq![2nat] },
        Node { instr: Instr::Read { src: 1, field: 0 }, succs: seq![3nat] },
        Node { instr: Instr::Call { args: seq![(0nat, true)], ret: None }, succs: seq![1nat, 4nat] },
        Node { instr: Instr::Read { src: 0, field: 0 }, succs: Seq::<nat>::empty() },
    ]
}

/// A closed set for `e` in the loop: nodes 1 and 4.
pub open spec fn lp_e_set() -> Set<int> {
    Set::empty().insert(1int).insert(4int)
}

/// **Vacuity guard with a back edge and a rebind.** The loop meets the
/// static hypotheses of `thm_w0301_no_ub`. The fixpoint for `e` holds the
/// rebind node 1 and the exit node 4. It does not hold the read at node 2:
/// the rebind at node 1 stops the propagation.
pub proof fn ex_loop_accepted()
    ensures
        facts_ok(lp_cfg(), ex_ss0(), ex_g()),
        w0301_ok(lp_cfg(), ex_g()),
        bound_before_use(lp_cfg(), ex_ss0(), ex_g(), ex_unb()),
        cfg_check(lp_cfg(), ex_ss0(), lfp_ann(lp_cfg(), ex_ss0(), ex_g(), ex_unb())),
        lfp(lp_cfg(), ex_g(), 1, 1),
        lfp(lp_cfg(), ex_g(), 1, 4),
        !lfp(lp_cfg(), ex_g(), 1, 2),
{
    let cfg = lp_cfg();
    let g = ex_g();
    let unb = ex_unb();
    let args = seq![(0nat, true)];
    // facts_ok
    assert(g[0nat].path.push(5nat) =~= seq![5nat]);
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_groups_ok(cfg[n].instr, g) by {
        if n == 3 {
            assert forall|k: int| 0 <= k < args.len() implies g.contains_key(#[trigger] args[k].0) by {
                assert(k == 0);
            }
        }
    }
    assert forall|v: Var| #[trigger] g.contains_key(v) implies fits(g[v].path) by {
        assert(v == 0 || v == 1);
    }
    assert(facts_ok(cfg, ex_ss0(), g));
    // gen and kill
    assert(!grp_invalidates(g[0], g[0]));
    assert(!call_invalidates(args, g, 0)) by {
        assert forall|k: int| 0 <= k < args.len() implies !(args[k].1 && #[trigger] grp_invalidates(g[args[k].0], g[0])) by {
            assert(k == 0);
        }
    }
    lemma_grp_invalidates(g[0], g[1]);
    assert(g[1].path.subrange(0, 0) =~= g[0].path);
    assert(grp_invalidates(g[args[0].0], g[1]));
    assert(call_invalidates(args, g, 1));
    // `r` is never invalid.
    let gen0 = gen_seq(cfg, g, 0);
    assert forall|p: int| 0 <= p < gen0.len() implies !#[trigger] gen0[p] by {
        assert(gen0[p] == invalidated_at(cfg[p].instr, g, 0));
    }
    assert(spec_closed(cfg_succ(cfg), gen0, kill_seq(cfg, 0), Set::<int>::empty()));
    // `e`: the set {1, 4} is closed.
    let gen1 = gen_seq(cfg, g, 1);
    let kill1 = kill_seq(cfg, 1);
    lemma_cfg_succ(cfg, gen1, kill1);
    let s = lp_e_set();
    assert forall|p: int, q: int| 0 <= p < gen1.len() && gen1[p] && #[trigger] spec_edge(cfg_succ(cfg), p, q) implies s.contains(q) by {
        assert(gen1[p] == invalidated_at(cfg[p].instr, g, 1));
        assert(p == 3);
        let j = choose|j: int| 0 <= j < cfg_succ(cfg)[p].len() && cfg_succ(cfg)[p][j] as int == q;
        assert(cfg_succ(cfg)[p][j] as int == cfg[p].succs[j] as int);
    }
    assert forall|p: int, q: int| 0 <= p < kill1.len() && s.contains(p) && !kill1[p] && #[trigger] spec_edge(cfg_succ(cfg), p, q) implies s.contains(q) by {
        assert(p == 1 || p == 4);
        assert(kill1[1]);
        assert(p == 4);
        assert(cfg_succ(cfg)[4].len() == 0);
    }
    assert(spec_closed(cfg_succ(cfg), gen1, kill1, s));
    assert(!s.contains(2));
    // w0301_ok
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) implies !lfp(cfg, g, v, n) by {
        if n == 3 {
            let k = choose|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v;
            assert(k == 0);
        }
        if v == 1 {
            assert(n == 2);
        } else {
            assert(v == 0);
        }
    }
    // bound_before_use
    assert forall|v: Var| g.contains_key(v) && !(ex_ss0().vars.contains_key(v) && ex_ss0().vars[v] == g[v]) implies #[trigger] unb(v, 0) by {
        assert(v == 0 || v == 1);
    }
    assert forall|v: Var, n: int, j: int|
        #![trigger unb(v, n), cfg[n].succs[j]]
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && unb(v, n) && !binds(cfg[n].instr, v) implies unb(v, cfg[n].succs[j] as int) by {
        assert(n == 0 || n == 1);
        assert(j == 0);
    }
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) implies !unb(v, n) by {
        if n == 3 {
            let k = choose|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v;
            assert(k == 0);
        }
    }
    thm_lfp_annotation_checks(cfg, ex_ss0(), g, unb);
    lemma_lfp_step(cfg, g, 1, 3, 0);
    lemma_lfp_step(cfg, g, 1, 3, 1);
}

/// `r = &w; e = f(mut r) returning &r.items[i]; read e`, in B1 form: the call
/// binds `e` in the same node.
pub open spec fn ex_ret() -> Cfg {
    seq![
        Node { instr: Instr::Borrow { dst: 0, x: 0 }, succs: seq![1nat] },
        Node {
            instr: Instr::Call { args: seq![(0nat, true)], ret: Some(Ret { dst: 1, arg: 0, path: seq![5nat], up: 0 }) },
            succs: seq![2nat],
        },
        Node { instr: Instr::Read { src: 1, field: 0 }, succs: Seq::<nat>::empty() },
    ]
}

/// An annotation for `ex_ret` that keeps `e` valid after the call.
pub open spec fn ex_ret_ann() -> Seq<SState> {
    let l = ex_ss0().locals;
    let g = ex_g();
    seq![
        SState { locals: l, vars: Map::empty(), clos: Map::empty() },
        SState { locals: l, vars: Map::empty().insert(0nat, g[0nat]), clos: Map::empty() },
        SState { locals: l, vars: Map::empty().insert(0nat, g[0nat]).insert(1nat, g[1nat]), clos: Map::empty() },
    ]
}

/// **Gap witness.** A B1 call that mutates `r` and returns `e` into `r`
/// both invalidates and rebinds `e`. The checker marks `e` invalid after the
/// node, but a model annotation keeps `e` valid there. Thus the fixpoint is
/// a strict superset of the model must-invalid set on such nodes. Sema
/// binds the result of a call at a separate `let` node, so its CFGs do not
/// have this shape.
pub proof fn ex_gen_and_kill()
    ensures
        invalidated_at(ex_ret()[1].instr, ex_g(), 1) && binds(ex_ret()[1].instr, 1),
        lfp(ex_ret(), ex_g(), 1, 2),
        cfg_check(ex_ret(), ex_ss0(), ex_ret_ann()),
        ex_ret_ann()[2].vars.contains_key(1),
{
    let cfg = ex_ret();
    let g = ex_g();
    let a = ex_ret_ann();
    let args = seq![(0nat, true)];
    let ret = Some(Ret { dst: 1, arg: 0, path: seq![5nat], up: 0 });
    // Rule 3 at node 1.
    assert(fits(g[0].path));
    assert(fits(g[1].path));
    lemma_grp_invalidates(g[0], g[1]);
    assert(g[1].path.subrange(0, 0) =~= g[0].path);
    assert(grp_invalidates(g[args[0].0], g[1]));
    assert(call_invalidates(args, g, 1));
    assert(cfg_wf(cfg));
    lemma_lfp_step(cfg, g, 1, 1, 0);
    // The annotation passes the B1 checker.
    let gs = arg_groups(a[1], args);
    assert(gs[0] == (g[0nat], true));
    assert(!strict_child(g[0nat], g[0nat]));
    assert(!killed(gs, gs[0].0)) by {
        assert forall|k: int| 0 <= k < gs.len() implies !(gs[k].1 && #[trigger] strict_child(gs[0].0, gs[k].0)) by {
            assert(k == 0);
        }
    }
    assert(!killed(gs, g[0nat]));
    assert(instr_ok(a[1], cfg[1].instr));
    assert(sub_state(a[0], ex_ss0()));
    let p0 = post(a[0], cfg[0].instr);
    assert(sub_state(a[1], p0));
    let p1 = post(a[1], cfg[1].instr);
    assert(g[0nat].path + seq![5nat] =~= g[1nat].path);
    assert(p1.vars.contains_key(0nat) && p1.vars[0nat] == g[0nat]);
    assert(p1.vars.contains_key(1nat) && p1.vars[1nat] == g[1nat]);
    assert(a[2].vars.submap_of(p1.vars));
    assert(sub_state(a[2], p1));
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_ok(a[n], cfg[n].instr) by {}
    assert forall|n: int, j: int| 0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() implies #[trigger] cfg[n].succs[j]
        < cfg.len() && sub_state(a[cfg[n].succs[j] as int], post(a[n], cfg[n].instr)) by {
        assert(j == 0);
    }
}

// ---------------------------------------------------------------------------
// Lifecycle
// ---------------------------------------------------------------------------

/// A program whose block 0 is a clause with the code `code`.
pub open spec fn ex_prog(code: Seq<em::Instr>, mode: em::Mode) -> em::Prog {
    em::Prog {
        effs: Map::empty(),
        blocks: Map::empty().insert(
            0nat,
            em::Block { sig: em::Sig { caps: Seq::empty(), rets: Seq::empty(), kmode: Some(mode), lins: Seq::empty(), rups: None, kept: Seq::empty(), stops: Seq::empty(), near: false }, code },
        ),
        main: 0,
    }
}

/// A state that runs the clause frame of continuation 0 at `pc`.
pub open spec fn ex_state(pc: nat, multi: bool) -> em::State {
    em::State {
        stack: seq![
            em::Frame::Code(
                em::CFrame { block: 0, pc, env: Seq::empty(), slots: Map::empty(), k: Some(0nat) },
            ),
        ],
        pending: Seq::empty(),
        res: Map::empty(),
        konts: Map::empty().insert(0nat, em::Kont { frames: Seq::empty(), multi, used: false }),
        hinfo: Map::empty(),
        next_res: 0,
        next_k: 1,
        next_h: 0,
    }
}

/// **Vacuity guard and E2 link.** A clause resumes a `once` continuation
/// twice. The first exec resume is the model step. The second exec resume
/// fails, and the model state is `err_resume_used` there.
pub fn ex_double_resume() {
    let ghost prog = ex_prog(seq![em::Instr::Resume, em::Instr::Resume], em::Mode::Once);
    let ghost s = ex_state(0, false);
    let mut k = Continuation::new(false);
    proof {
        assert(em::tf(s).k == Some(0nat));
        assert(em::at_instr(prog, s));
        assert(em::resume_ok_dyn(s, em::tf(s)));
    }
    let r1 = resume_linked(&mut k, Ghost(prog), Ghost(s));
    assert(r1 is Ok);
    let ghost s2 = em::do_resume(s);
    proof {
        assert(s2.stack =~= seq![em::Frame::Code(em::adv(em::tf(s)))]);
        assert(em::tf(s2) == em::adv(em::tf(s)));
        assert(em::at_instr(prog, s2));
        assert(s2.konts[0nat].used);
        assert(em::err_resume_used(prog, s2));
    }
    let r2 = resume_linked(&mut k, Ghost(prog), Ghost(s2));
    assert(r2 is Err);
}

/// **A `multi` drop is a model step.** A clause returns without a resume of
/// a fresh `multi` continuation. The exec reports an abort, and the model
/// sends the captured frames to the unwinder (since track P stage L4).
pub fn ex_multi_drop() {
    let ghost prog = ex_prog(seq![em::Instr::Return], em::Mode::Multi);
    let ghost s = ex_state(0, true);
    let mut k = Continuation::new(true);
    proof {
        assert(em::at_instr(prog, s));
        assert(!em::nonempty(em::tf(s).slots));
    }
    let aborts = return_linked(&mut k, Ghost(prog), Ghost(s));
    assert(aborts);
    assert(em::holds_fresh(s, em::tf(s)));
}

/// **Gap witness: a resume after the `multi` abort.** A clause returns
/// without a resume of a fresh `multi` continuation: the exec record is
/// `Dropped`, and the model record is used. A frame that holds the same
/// record then resumes. The model allows the resume of a `multi`
/// continuation that is used. The exec resume fails.
pub fn ex_multi_dropped_resume() {
    let ghost prog = ex_prog(seq![em::Instr::Return, em::Instr::Resume], em::Mode::Multi);
    let ghost s = ex_state(0, true);
    let mut k = Continuation::new(true);
    proof {
        assert(em::at_instr(prog, s));
        assert(!em::nonempty(em::tf(s).slots));
    }
    let aborts = return_linked(&mut k, Ghost(prog), Ghost(s));
    assert(aborts);
    assert(k.state == ContState::Dropped);
    let ghost s2 = em::State { konts: em::do_return(s).konts, ..ex_state(1, true) };
    proof {
        assert(em::holds_fresh(s, em::tf(s)));
        assert(s2.konts[0nat].used);
        assert(em::at_instr(prog, s2));
        assert(em::resume_ok_dyn(s2, em::tf(s2)));
        assert(kont_rel(k, s2.konts[0nat]));
    }
    let r = resume_linked(&mut k, Ghost(prog), Ghost(s2));
    assert(r is Err);
    assert(em::resume_ok_dyn(s2, em::tf(s2)));
}

/// A fresh `once` continuation dropped at a return aborts in exec and in the model.
pub fn ex_once_drop() {
    let ghost prog = ex_prog(seq![em::Instr::Return], em::Mode::Once);
    let ghost s = ex_state(0, false);
    let mut k = Continuation::new(false);
    proof {
        assert(em::at_instr(prog, s));
        assert(!em::nonempty(em::tf(s).slots));
        assert(em::holds_fresh(s, em::tf(s)));
    }
    let aborts = return_linked(&mut k, Ghost(prog), Ghost(s));
    assert(aborts);
    assert(k.state == ContState::Dropped);
}

/// A frame of block 0 at `pc` with the slots `slots`.
pub open spec fn ex_frame(pc: nat, slots: Map<em::Slot, em::ResId>) -> em::CFrame {
    em::CFrame { block: 0, pc, env: Seq::empty(), slots, k: None }
}

/// A state that runs the frame `f`, with the resources `res`.
pub open spec fn ex_lin_state(f: em::CFrame, res: Map<em::ResId, em::Res>, next_res: nat) -> em::State {
    em::State {
        stack: seq![em::Frame::Code(f)],
        pending: Seq::empty(),
        res,
        konts: Map::empty(),
        hinfo: Map::empty(),
        next_res,
        next_k: 0,
        next_h: 0,
    }
}

/// **Vacuity guard for the linear link.** The code is `acquire 0; consume 0`.
/// The exec acquire and the first exec consume are the model steps. Then a
/// duplicated frame (for example, a copy that a `multi` continuation makes)
/// holds slot 0 again, with the resource consumed. The model state is
/// `err_consumed_twice` there, and the exec consume fails.
pub fn ex_consume_twice() {
    let ghost prog = ex_prog(
        seq![em::Instr::Acquire { slot: 0, on_abort: true }, em::Instr::Consume { slot: 0 }],
        em::Mode::Once,
    );
    let ghost s0 = ex_lin_state(ex_frame(0, Map::empty()), Map::empty(), 0);
    proof {
        assert(em::at_instr(prog, s0));
    }
    let mut l = acquire_linked(Ghost(prog), Ghost(s0), Ghost(0nat), true);
    assert(em::step_acquire(prog, s0, em::do_acquire(s0, 0, true)));
    let ghost s1 = em::do_acquire(s0, 0, true);
    proof {
        assert(s1.stack =~= seq![em::Frame::Code(ex_frame(1, Map::empty().insert(0nat, 0nat)))]);
        assert(em::tf(s1) == ex_frame(1, Map::empty().insert(0nat, 0nat)));
        assert(em::at_instr(prog, s1));
        assert(em::slot_live(s1, em::tf(s1), 0));
    }
    let r1 = consume_linked(&mut l, Ghost(prog), Ghost(s1), Ghost(0nat));
    assert(r1 is Ok);
    assert(em::step_consume(prog, s1, em::do_consume(s1, 0)));
    assert(l.state == LinState::Consumed);
    // A duplicated frame still holds slot 0. The resource is consumed.
    let ghost s2 = em::State { res: em::do_consume(s1, 0).res, ..s1 };
    proof {
        assert(em::tf(s2) == em::tf(s1));
        assert(em::at_instr(prog, s2));
        assert(s2.res[0nat].st == em::RState::Consumed);
        assert(em::err_consumed_twice(prog, s2));
    }
    let r2 = consume_linked(&mut l, Ghost(prog), Ghost(s2), Ghost(0nat));
    assert(r2 is Err);
    assert(l.state == LinState::Consumed);
}

/// A state whose unwinder has one pending frame that holds slot 0. The
/// resource has the state `st`, and `on_abort` tells if its type has
/// `on abort`.
pub open spec fn ex_unwind_state(st: em::RState, on_abort: bool) -> em::State {
    em::State {
        stack: Seq::empty(),
        pending: seq![em::Frame::Code(ex_frame(0, Map::empty().insert(0nat, 0nat)))],
        res: Map::empty().insert(0nat, em::Res { st, on_abort }),
        konts: Map::empty(),
        hinfo: Map::empty(),
        next_res: 1,
        next_k: 0,
        next_h: 0,
    }
}

/// **Vacuity guard for the unwind link.** The unwinder runs `on abort` for a
/// live value: the exec unwind is the model step `step_unwind_abort`. A
/// duplicated pending frame then finds the aborted value: the model state
/// is `err_unwind_dead`, and the exec unwind does not run `on abort` again.
pub fn ex_unwind_once() {
    let ghost s = ex_unwind_state(em::RState::Live, true);
    let mut l = Linear::new(true);
    proof {
        assert(em::pf(s) == ex_frame(0, Map::empty().insert(0nat, 0nat)));
        assert(em::max_slot(em::pf(s).slots, 0));
    }
    let run1 = unwind_linked(&mut l, Ghost(ex_prog(Seq::empty(), em::Mode::Once)), Ghost(s), Ghost(0nat));
    assert(run1 == Ok::<bool, LinError>(true));
    assert(em::step_unwind_abort(s, em::do_abort(s, 0)));
    assert(l.state == LinState::Aborted);
    let ghost s2 = ex_unwind_state(em::RState::Aborted, true);
    proof {
        assert(em::pf(s2) == ex_frame(0, Map::empty().insert(0nat, 0nat)));
        assert(em::max_slot(em::pf(s2).slots, 0));
        assert(em::err_unwind_dead(s2));
    }
    let run2 = unwind_linked(&mut l, Ghost(ex_prog(Seq::empty(), em::Mode::Once)), Ghost(s2), Ghost(0nat));
    assert(run2 == Ok::<bool, LinError>(false));
    assert(l.state == LinState::Aborted);
}

/// **Vacuity guard for E3.** The unwinder finds a live value whose type has
/// no `on abort`. The model state is `err_no_on_abort`. The exec unwind
/// fails and does not change the record.
pub fn ex_unwind_no_on_abort() {
    let ghost s = ex_unwind_state(em::RState::Live, false);
    let mut l = Linear::new(false);
    proof {
        assert(em::pf(s) == ex_frame(0, Map::empty().insert(0nat, 0nat)));
        assert(em::max_slot(em::pf(s).slots, 0));
    }
    let r = unwind_linked(&mut l, Ghost(ex_prog(Seq::empty(), em::Mode::Once)), Ghost(s), Ghost(0nat));
    assert(r is Err);
    assert(em::err_no_on_abort(ex_prog(Seq::empty(), em::Mode::Once), s));
    assert(l.state == LinState::Live);
}

/// A state whose top frame is the clause frame of continuation `k` at `pc`.
/// Continuation 0 is `multi`. Its record holds one code frame, the clause
/// frame of continuation 1. Continuation 1 is `multi` if `inner_multi`.
pub open spec fn ex_fork_state(pc: nat, k: nat, inner_multi: bool) -> em::State {
    em::State {
        stack: seq![
            em::Frame::Code(
                em::CFrame { block: 0, pc, env: Seq::empty(), slots: Map::empty(), k: Some(k) },
            ),
        ],
        pending: Seq::empty(),
        res: Map::empty(),
        konts: Map::empty().insert(
            0nat,
            em::Kont {
                frames: seq![
                    em::Frame::Code(
                        em::CFrame { block: 0, pc: 1, env: Seq::empty(), slots: Map::empty(), k: Some(1nat) },
                    ),
                ],
                multi: true,
                used: false,
            },
        ).insert(1nat, em::Kont { frames: Seq::empty(), multi: inner_multi, used: false }),
        hinfo: Map::empty(),
        next_res: 0,
        next_k: 2,
        next_h: 0,
    }
}

/// **The fork difference for copies.** A clause of a `multi` continuation 1
/// is in the frames of the `multi` continuation 0. Continuation 0 resumes
/// twice: each copy of the clause frame gets a fork of the record of
/// continuation 1 (`fork_linked`). The first copy returns without a resume:
/// its fork aborts and is `Dropped`, and the shared model record is used.
/// The second copy then resumes its own fork. The model allows that resume
/// (a `multi` record), and the exec resume succeeds. Compare
/// `ex_multi_dropped_resume`: there one record both aborts and resumes.
pub fn ex_multi_fork_resume() {
    let ghost prog = ex_prog(seq![em::Instr::Resume, em::Instr::Return, em::Instr::Resume], em::Mode::Multi);
    let ghost s = ex_fork_state(0, 0, true);
    let t = Continuation::new(true);
    proof {
        assert(em::at_instr(prog, s));
        assert(em::resume_ok_dyn(s, em::tf(s)));
        assert(multi_resume(prog, s));
    }
    let f1 = fork_linked(&t, Ghost(prog), Ghost(s), Ghost(1nat), Ghost(0int));
    let f2 = fork_linked(&t, Ghost(prog), Ghost(s), Ghost(1nat), Ghost(0int));
    let mut k1 = f1;
    let mut k2 = f2;
    // The first copy returns without a resume.
    let ghost sr = ex_fork_state(1, 1, true);
    proof {
        assert(em::at_instr(prog, sr));
        assert(!em::nonempty(em::tf(sr).slots));
        assert(sr.konts == s.konts);
    }
    let aborts = return_linked(&mut k1, Ghost(prog), Ghost(sr));
    assert(aborts);
    assert(k1.state == ContState::Dropped);
    // The model record is used. The second copy resumes its own fork.
    let ghost sq = em::State { konts: em::do_return(sr).konts, ..ex_fork_state(2, 1, true) };
    proof {
        assert(em::holds_fresh(sr, em::tf(sr)));
        assert(sq.konts[1nat].used);
        assert(sq.konts[1nat].multi);
        assert(em::at_instr(prog, sq));
        assert(em::resume_ok_dyn(sq, em::tf(sq)));
    }
    let r = resume_linked(&mut k2, Ghost(prog), Ghost(sq));
    assert(r is Ok);
    assert(k1.state == ContState::Dropped);
    assert(t.state == ContState::Fresh);
}

/// **Vacuity guard for the copy clause of `fork_linked`.** The frames of the
/// `multi` continuation 0 hold a fresh `once` continuation 1. After the
/// resume, the copy and the frame in continuation 0 hold it (shared).
pub fn ex_fork_once_shared() {
    let ghost prog = ex_prog(seq![em::Instr::Resume], em::Mode::Multi);
    let ghost s = ex_fork_state(0, 0, false);
    let t = Continuation::new(false);
    proof {
        assert(em::at_instr(prog, s));
        assert(em::resume_ok_dyn(s, em::tf(s)));
        assert(multi_resume(prog, s));
        assert(copied_holds(s, 0, 1));
    }
    let f = fork_linked(&t, Ghost(prog), Ghost(s), Ghost(1nat), Ghost(0int));
    assert(f.state == ContState::Fresh && !f.multi);
    assert(em::fresh_once(em::do_resume(s), 1));
}

/// **Vacuity guard for `consume_fault_linked`.** The unwinder finished a
/// value with `on abort`. A consume then gives the fault `AfterAbort`, and
/// the model state is `err_consumed_twice`.
pub fn ex_consume_after_abort() {
    let ghost prog = ex_prog(seq![em::Instr::Consume { slot: 0 }], em::Mode::Once);
    let ghost s = ex_lin_state(
        ex_frame(0, Map::empty().insert(0nat, 0nat)),
        Map::empty().insert(0nat, em::Res { st: em::RState::Aborted, on_abort: true }),
        1,
    );
    let mut l = Linear::new(true);
    let u = l.unwind();
    assert(u == Ok::<bool, LinError>(true));
    proof {
        assert(em::at_instr(prog, s));
    }
    let r = consume_fault_linked(&mut l, Ghost(prog), Ghost(s), Ghost(0nat));
    assert(r == Err::<(), ConsumeFault>(ConsumeFault::AfterAbort));
    assert(em::err_consumed_twice(prog, s));
    assert(l.state == LinState::Aborted);
}


// ---------------------------------------------------------------------------
// IR well-formed edges (track P stage P3) and the fact kernel (P2)
// ---------------------------------------------------------------------------

/// A body of three blocks (entry, return, unwind exit) has well-formed
/// edges, and the same body with a normal edge into the cleanup side does
/// not: `spec_edges_wf` is neither always true nor always false.
pub fn ex_edges_wf_not_vacuous() {
    use crate::ir_wf::{WfBlock, WfBody, TermClass, spec_edges_wf, spec_block_ok, edge_errors};
    let mut n0: Vec<usize> = Vec::new();
    n0.push(1);
    let mut blocks: Vec<WfBlock> = Vec::new();
    blocks.push(WfBlock { cleanup: false, normal: n0, unwind: Some(2), term: TermClass::Other });
    blocks.push(WfBlock { cleanup: false, normal: Vec::new(), unwind: None, term: TermClass::Other });
    blocks.push(WfBlock { cleanup: true, normal: Vec::new(), unwind: None, term: TermClass::UnwindExit });
    let good = WfBody { entry: 0, unwind_exit: 2, blocks };
    assert(spec_block_ok(&good, 0));
    assert(spec_block_ok(&good, 1));
    assert(spec_block_ok(&good, 2));
    assert(spec_edges_wf(&good));
    let r = edge_errors(&good);
    assert(r@.len() == 0);

    let mut m0: Vec<usize> = Vec::new();
    m0.push(2);
    let mut bad_blocks: Vec<WfBlock> = Vec::new();
    bad_blocks.push(WfBlock { cleanup: false, normal: m0, unwind: None, term: TermClass::Other });
    bad_blocks.push(WfBlock { cleanup: false, normal: Vec::new(), unwind: None, term: TermClass::Other });
    bad_blocks.push(WfBlock { cleanup: true, normal: Vec::new(), unwind: None, term: TermClass::UnwindExit });
    let bad = WfBody { entry: 0, unwind_exit: 2, blocks: bad_blocks };
    assert(!spec_block_ok(&bad, 0)) by {
        assert(!crate::ir_wf::spec_normal_ok(&bad, 0, bad.blocks@[0].normal@[0]));
    }
    assert(!spec_edges_wf(&bad));
    let r2 = edge_errors(&bad);
    assert(r2@.len() > 0);
}


/// A body of one block with no locals keeps the cell rules, and a body of
/// one block that uses a local with no cell breaks them for each
/// annotation: `spec_cells_ok` is neither always true nor always false.
pub fn ex_cells_ok_not_vacuous() {
    use crate::ir_cells::*;
    let mut blocks: Vec<CellBlock> = Vec::new();
    blocks.push(CellBlock { ops: Vec::new(), succs: Vec::new(), exit: ExitClass::Return });
    let good = CellBody {
        entry: 0,
        locals: 0,
        entry_cells: Vec::new(),
        renew: Vec::new(),
        kept_return: Vec::new(),
        kept_unwind: Vec::new(),
        blocks,
    };
    let ghost ann: Seq<Option<Seq<bool>>> = seq![Some(Seq::<bool>::empty())];
    assert(spec_view(good.entry_cells@, 0) =~= Seq::<bool>::empty());
    assert(spec_run(Seq::<bool>::empty(), good.blocks@[0].ops@) == Seq::<bool>::empty());
    assert(spec_cell_block_ok(&good, ann, 0));
    assert(spec_cells_ok(&good, ann));

    let mut ops: Vec<CellOp> = Vec::new();
    ops.push(CellOp::Use(0));
    let mut bad_blocks: Vec<CellBlock> = Vec::new();
    bad_blocks.push(CellBlock { ops, succs: Vec::new(), exit: ExitClass::Other });
    let mut words: Vec<u64> = Vec::new();
    words.push(0);
    let mut flags: Vec<bool> = Vec::new();
    flags.push(false);
    let bad = CellBody {
        entry: 0,
        locals: 1,
        entry_cells: words,
        renew: flags.clone(),
        kept_return: flags.clone(),
        kept_unwind: flags,
        blocks: bad_blocks,
    };
    assert((0u64 >> 0u64) & 1u64 != 1u64) by (bit_vector);
    assert(!spec_view(bad.entry_cells@, 1)[0]);
    assert forall|a: Seq<Option<Seq<bool>>>| !spec_cells_ok(&bad, a) by {
        if spec_cells_ok(&bad, a) {
            assert(spec_cell_block_ok(&bad, a, 0));
            let st = spec_state(a, 0);
            assert(bad.blocks@[0].ops@.take(0) =~= Seq::<CellOp>::empty());
            assert(spec_op_at(&bad, st, bad.blocks@[0].ops@, 0));
            assert(spec_sub(st, spec_entry(&bad)));
        }
    }
}


/// A body with no temporaries keeps V12, and a body with a temporary that
/// has no `Live` does not: `spec_temps_ok` is neither always true nor
/// always false.
pub fn ex_temps_ok_not_vacuous() {
    use crate::ir_temps::*;
    let mut lives: Vec<Vec<usize>> = Vec::new();
    lives.push(Vec::new());
    let mut ends: Vec<Option<Vec<EndOp>>> = Vec::new();
    ends.push(None);
    let good = TempBody { temp: Vec::new(), lives, ends };
    assert(spec_block_end_ok(&good, 0));
    assert(spec_temps_ok(&good));

    let mut temp: Vec<bool> = Vec::new();
    temp.push(true);
    let mut lives2: Vec<Vec<usize>> = Vec::new();
    lives2.push(Vec::new());
    let bad = TempBody { temp, lives: lives2, ends: Vec::new() };
    assert(bad.lives@.drop_last().len() == 0);
    assert(spec_lives(bad.lives@.drop_last(), 0) == 0);
    assert(bad.lives@.last()@.len() == 0);
    assert(spec_count(bad.lives@.last()@, 0) == 0);
    assert(spec_lives(bad.lives@, 0) == 0);
    assert(bad.temp@[0]);
    assert(!spec_temps_ok(&bad));
}

/// A mirror with one node that touches no reference passes the embedding
/// check, and a mirror whose checker facts miss the use of a `Read` does
/// not: `spec_embed_ok` is neither always true nor always false.
pub fn ex_embed_ok_not_vacuous() {
    use crate::ir_embed::*;
    let mut nodes: Vec<EmbedNode> = Vec::new();
    nodes.push(EmbedNode { instr: EmbedInstr::Nop, succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() });
    let mut live: Vec<Vec<bool>> = Vec::new();
    live.push(Vec::new());
    let good = EmbedBody { nodes, groups: Vec::new(), params: Vec::new(), nl: 0, live, clos: Vec::new(), wide: Vec::new() };
    assert(spec_node_shape(good.nodes@[0], 1, 0));
    assert(spec_facts_ok(good.nodes@[0], good.groups@, good.clos@));
    assert(spec_embed_ok(good));
    assert(spec_bound_ok(good, |v: int, n: int| false));

    let mut nodes2: Vec<EmbedNode> = Vec::new();
    nodes2.push(
        EmbedNode { instr: EmbedInstr::Read { src: 0 }, succs: Vec::new(), kill: Vec::new(), uses: Vec::new(), gen: Vec::new() },
    );
    let mut g0: Vec<EmbedGroup> = Vec::new();
    g0.push(EmbedGroup { root: 0, path: Vec::new(), wild: false });
    let mut groups: Vec<Vec<EmbedGroup>> = Vec::new();
    groups.push(g0);
    let mut live2: Vec<Vec<bool>> = Vec::new();
    live2.push(Vec::new());
    let mut clos2: Vec<Option<Vec<(usize, bool)>>> = Vec::new();
    clos2.push(None);
    let bad = EmbedBody { nodes: nodes2, groups, params: Vec::new(), nl: 0, live: live2, clos: clos2, wide: Vec::new() };
    assert(spec_uses(bad.nodes@[0].instr, 0));
    assert(!bad.nodes@[0].uses@.contains(0));
    assert(!spec_facts_ok(bad.nodes@[0], bad.groups@, bad.clos@));
    assert(!spec_embed_ok(bad));
}

/// `if .. { r = &a } else { r = &b }; read r` as a B1 CFG: after the join,
/// `r` points into `a` or into `b`.
pub open spec fn xm_join() -> Cfg {
    seq![
        Node { instr: Instr::Call { args: Seq::empty(), ret: None }, succs: seq![1nat, 2nat] },
        Node { instr: Instr::Borrow { dst: 0, x: 0 }, succs: seq![3nat] },
        Node { instr: Instr::Borrow { dst: 0, x: 1 }, succs: seq![3nat] },
        Node { instr: Instr::Read { src: 0, field: 0 }, succs: seq![] },
    ]
}

/// The two places of `r`, as a set of groups.
pub open spec fn xm_groups() -> Map<Var, ISet<Group>> {
    map![0nat => iset![Group { root: 0, path: Seq::empty() }, Group { root: 1, path: Seq::empty() }]]
}

/// The start: the locals `a` and `b`, no reference.
pub open spec fn xm_ss0() -> SState {
    SState { locals: set![0nat, 1nat], vars: Map::empty(), clos: Map::empty() }
}

/// The start of the B1m checker.
pub open spec fn xm_ms0() -> crate::multi::MState {
    crate::multi::MState { locals: set![0nat, 1nat], vars: Map::empty(), clos: Map::empty() }
}

/// L2 with one group for each reference cannot state the join: no static
/// group map fits both borrows of `r`.
pub proof fn ex_join_single_facts_fail(g: Map<Var, Group>)
    ensures
        !facts_ok(xm_join(), xm_ss0(), g),
{
    let c = xm_join();
    if facts_ok(c, xm_ss0(), g) {
        assert(instr_groups_ok(c[1].instr, g));
        assert(instr_groups_ok(c[2].instr, g));
        assert(g[0] == Group { root: 0, path: Seq::empty() });
        assert(g[0] == Group { root: 1, path: Seq::empty() });
    }
}

/// Vacuity guard for L2-multi: the join meets each hypothesis of
/// `thm_w0301_no_ub_m` (with the two groups of `r`), so the theorem applies
/// to its runs.
pub proof fn ex_join_multi_hypotheses()
    ensures
        crate::multi_link::facts_ok_m(xm_join(), xm_groups(), Map::empty(), Set::empty()),
        locals_ok(xm_join(), xm_ss0(), const_locals(xm_join(), xm_ss0())),
        crate::multi_link::w0301_ok_m(xm_join(), xm_groups(), Map::empty()),
        crate::multi_link::bound_before_use_m(
            xm_join(),
            xm_ms0(),
            xm_groups(),
            |v: Var, n: int| v == 0 && 0 <= n <= 2,
        ),
        crate::multi_link::cbound_before_use_m(xm_join(), xm_ms0(), Map::empty(), |c: crate::model::CVar, n: int| false),
        crate::multi::sel(xm_ss0(), xm_ms0()),
{
    use crate::multi_link::*;
    let c = xm_join();
    let g = xm_groups();
    let cg: CSets = Map::empty();
    let ga = Group { root: 0, path: Seq::empty() };
    let gb = Group { root: 1, path: Seq::empty() };
    assert(g[0].contains(ga));
    assert(g[0].contains(gb));
    assert forall|n: int, j: int| 0 <= n < c.len() && 0 <= j < c[n].succs.len() implies #[trigger] c[n].succs[j] < c.len() by {
        if n == 0 {
            assert(j == 0 || j == 1);
        }
    }
    assert(cfg_wf(c));
    assert forall|n: int| 0 <= n < c.len() implies #[trigger] instr_groups_ok_m(c[n].instr, g, cg, Set::empty()) by {
        if n == 0 {
            assert(crate::multi::ret_ok_m(sarg_sets(g, Seq::empty()), Seq::empty(), None));
        }
    }
    assert forall|v: Var| #[trigger] g.contains_key(v) implies set_fits(g[v]) by {
        assert(v == 0);
        assert forall|q: Group| #[trigger] g[v].contains(q) implies fits(q.path) by {
            assert(q == ga || q == gb);
        }
    }
    assert(facts_ok_m(c, g, cg, Set::empty()));
    let ls = const_locals(c, xm_ss0());
    assert forall|n: int, j: int|
        0 <= n < c.len() && 0 <= j < c[n].succs.len() && #[trigger] c[n].succs[j] < c.len() implies ls[c[n].succs[j] as int] == next_locals(ls[n], c[n].instr) by {}
    assert(locals_ok(c, xm_ss0(), ls));
    // No node invalidates `r`, so its fixpoint is empty.
    assert forall|n: int, v: Var| 0 <= n < c.len() && #[trigger] crate::clo_link::uses_c(c[n].instr, v) implies !lfp_m(c, g, cg, v, n) by {
        let gen = gen_seq_m(c, g, cg, v);
        let kill = crate::clo_link::kill_seq_c(c, v);
        assert forall|p: int| 0 <= p < gen.len() implies !gen[p] by {
            if p == 0 {
                assert forall|q: Group| #[trigger] g[v].contains(q) implies !grp_invalidated_at_m(c[0].instr, g, cg, Some(v), q) by {
                    assert(call_ssets(c[0].instr, g, cg) =~= Seq::<(ISet<Group>, bool)>::empty());
                }
                assert(!invalidated_at_m(c[0].instr, g, cg, v));
            }
        }
        assert(spec_closed(cfg_succ(c), gen, kill, Set::<int>::empty()));
    }
    assert forall|n: int, cv: crate::model::CVar| 0 <= n < c.len() && #[trigger] crate::clo_link::cuses(c[n].instr, cv) implies !clfp_m(c, g, cg, cv, n) by {}
    let unb = |v: Var, n: int| v == 0 && 0 <= n <= 2;
    assert forall|v: Var, n: int, j: int|
        #![trigger unb(v, n), c[n].succs[j]]
        0 <= n < c.len() && 0 <= j < c[n].succs.len() && unb(v, n) && !binds(c[n].instr, v) implies unb(
        v,
        c[n].succs[j] as int,
    ) by {
        assert(n == 0);
        assert(j == 0 || j == 1);
    }
    assert(crate::multi::sel(xm_ss0(), xm_ms0()));
}

/// The `in` form of ADR 0005 as a mirror (the old gap of `ret_ok`):
/// `a = pick(w, x) / mut(w)` with the parameters `w` (variable 0, group
/// `w`) and `x` (variable 1, group `w.5*`), then a read of `a` (variable 2,
/// group `w.5*`). The call kills its argument `x`, and the result is found
/// from the anchor `w` (`up` 1). The mirror passes the embedding check and
/// the checker accepts its facts, so `thm_ir_w0301_no_ub` covers each run
/// of it.
pub fn ex_ir_in_form() {
    use crate::ir_embed::*;
    use crate::embed_link::*;
    let mut args: Vec<(usize, bool)> = Vec::new();
    args.push((0, true));
    args.push((1, false));
    let mut s0: Vec<usize> = Vec::new();
    s0.push(1);
    let mut u0: Vec<usize> = Vec::new();
    u0.push(0);
    u0.push(1);
    let mut g0: Vec<usize> = Vec::new();
    g0.push(1);
    g0.push(2);
    let mut s1: Vec<usize> = Vec::new();
    s1.push(2);
    let mut k1: Vec<usize> = Vec::new();
    k1.push(2);
    let mut u2: Vec<usize> = Vec::new();
    u2.push(2);
    let mut nodes: Vec<EmbedNode> = Vec::new();
    nodes.push(EmbedNode {
        instr: EmbedInstr::CallRet { args, arg: 1, up: 1, path: Vec::new() },
        succs: s0,
        kill: Vec::new(),
        uses: u0,
        gen: g0,
    });
    nodes.push(EmbedNode { instr: EmbedInstr::Ret { dst: 2, call: 0 }, succs: s1, kill: k1, uses: Vec::new(), gen: Vec::new() });
    nodes.push(EmbedNode { instr: EmbedInstr::Read { src: 2 }, succs: Vec::new(), kill: Vec::new(), uses: u2, gen: Vec::new() });
    let mut p5: Vec<u32> = Vec::new();
    p5.push(5);
    let mut q5: Vec<u32> = Vec::new();
    q5.push(5);
    let mut w: Vec<EmbedGroup> = Vec::new();
    w.push(EmbedGroup { root: 0, path: Vec::new(), wild: false });
    let mut x: Vec<EmbedGroup> = Vec::new();
    x.push(EmbedGroup { root: 0, path: p5, wild: false });
    let mut a: Vec<EmbedGroup> = Vec::new();
    a.push(EmbedGroup { root: 0, path: q5, wild: false });
    let mut groups: Vec<Vec<EmbedGroup>> = Vec::new();
    groups.push(w);
    groups.push(x);
    groups.push(a);
    let mut params: Vec<usize> = Vec::new();
    params.push(0);
    params.push(1);
    let mut live: Vec<Vec<bool>> = Vec::new();
    let mut row0: Vec<bool> = Vec::new();
    row0.push(true);
    let mut row1: Vec<bool> = Vec::new();
    row1.push(true);
    let mut row2: Vec<bool> = Vec::new();
    row2.push(true);
    live.push(row0);
    live.push(row1);
    live.push(row2);
    let mut clos: Vec<Option<Vec<(usize, bool)>>> = Vec::new();
    clos.push(None);
    clos.push(None);
    clos.push(None);
    let b = EmbedBody { nodes, groups, params, nl: 1, live, clos, wide: Vec::new() };
    proof {
        let ns = b.nodes@;
        let gs = b.groups@;
        assert(gs[0]@.len() == 1 && gs[1]@.len() == 1 && gs[2]@.len() == 1);
        let e0 = gs[0]@[0];
        let e1 = gs[1]@[0];
        let e2 = gs[2]@[0];
        assert(e1.path@ =~= e0.path@.push(5u32));
        assert(e2.path@ =~= e1.path@ + Seq::<u32>::empty());
        assert(spec_below(e0, e1) && spec_below(e0, e2)) by {
            assert(e1.path@.subrange(0, 0) =~= e0.path@);
            assert(e2.path@.subrange(0, 0) =~= e0.path@);
        }
        assert forall|n: int| 0 <= n < 3 implies #[trigger] spec_node_shape(ns[n], 3, 3) by {}
        let cl = b.clos@;
        assert forall|x: usize| !#[trigger] spec_is_clo(cl, x) by {}
        assert(spec_eff_args(ns[0].instr, cl) == ns[0].instr->CallRet_args@);
        assert forall|n: int| 0 <= n < 3 implies #[trigger] spec_facts_ok(ns[n], gs, cl) by {
            if n == 0 {
                assert forall|v: usize| v < gs.len() && #[trigger] spec_invalidates(ns[0].instr, gs, cl, v) implies ns[0].gen@.contains(v) by {
                    let sv = gs[v as int]@;
                    let q = choose|q: int| 0 <= q < sv.len() && #[trigger] spec_inv_group(ns[0].instr, gs, cl, Some(v), sv[q]);
                    let k = choose|k: int|
                        0 <= k < 2 && ns[0].instr->CallRet_args@[k].1 && #[trigger] spec_set_below(
                            gs[ns[0].instr->CallRet_args@[k].0 as int]@,
                            sv[q],
                        );
                    assert(k == 0);
                    let a = choose|a: int| 0 <= a < gs[0]@.len() && #[trigger] spec_below(gs[0]@[a], sv[q]);
                    assert(v != 0);
                    assert(ns[0].gen@[(v - 1) as int] == v);
                }
                assert forall|v: usize| #[trigger] spec_uses(ns[0].instr, v) implies ns[0].uses@.contains(v) by {
                    let k = choose|k: int| 0 <= k < 2 && #[trigger] ns[0].instr->CallRet_args@[k].0 == v;
                    assert(ns[0].uses@[k] == v);
                }
            }
            if n == 2 {
                assert forall|v: usize| #[trigger] spec_uses(ns[2].instr, v) implies ns[2].uses@.contains(v) by {
                    assert(ns[2].uses@[0] == v);
                }
            }
        }
        assert(e0.path@.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(e1.path@.subrange(0, 0) =~= Seq::<u32>::empty());
        assert(spec_anchor_ok(ns[0].instr->CallRet_args@, 1, 1, gs)) by {
            assert forall|q: int| 0 <= q < gs[1]@.len() implies #[trigger] spec_anchor_one(
                ns[0].instr->CallRet_args@,
                1,
                gs,
                gs[1]@[q],
                ns[0].instr->CallRet_args@[1].0,
            ) by {
                assert(q == 0);
                assert forall|k: int| 0 <= k < 2 && ns[0].instr->CallRet_args@[k].1 implies !#[trigger] spec_set_below_at(
                    gs[ns[0].instr->CallRet_args@[k].0 as int]@,
                    0,
                    e1.path@.subrange(0, 0),
                    false,
                ) by {
                    assert(k == 0);
                    assert(!spec_below_at(e0, 0, e1.path@.subrange(0, 0), false));
                }
            }
        }
        assert(spec_result_ok(ns[0].instr->CallRet_args@, 1, Seq::empty(), gs, gs[2]@)) by {
            assert(spec_has(gs[2]@, e1.root, e1.path@ + Seq::<u32>::empty(), false));
        }
        assert forall|m: int, j: int|
            0 <= m < 3 && 0 <= j < ns[m].succs@.len() && #[trigger] ns[m].succs@[j] == 1usize implies m == 0 by {}
        assert(ns[0].succs@[0] == 1usize);
        assert(ns[0].succs@.contains(1usize));
        assert forall|n: int| 0 <= n < 3 implies #[trigger] spec_ret_node_ok(b, n) by {}
        assert forall|n: int| 0 <= n < 3 implies #[trigger] spec_kinds_ok(ns[n].instr, cl, b.wide@) by {}
        assert(spec_clos_shape(b));
        assert(spec_locals_ok(b));
        assert(spec_embed_ok(b));
        let unb = |v: int, n: int| v == 2 && (n == 0 || n == 1);
        assert(b.params@.contains(0usize)) by {
            assert(b.params@[0] == 0usize);
        }
        assert(b.params@.contains(1usize)) by {
            assert(b.params@[1] == 1usize);
        }
        assert forall|v: int, n: int|
            0 <= v < 3 && 0 <= n < 3 && #[trigger] spec_ends(ns[n], v as usize) && !(n == 0 && b.params@.contains(
                v as usize,
            )) implies unb(v, n) by {
            if n == 1 {
                assert(ns[1].kill@.contains(v as usize));
                assert(ns[1].kill@[0] == v as usize);
            }
        }
        assert(spec_bound_ok(b, unb));
        // The checker accepts: no use in the fixpoint of its facts.
        let cfg = embed(b);
        let succ = cfg_succ(cfg);
        assert(succ[0] =~= seq![1usize]);
        assert(succ[1] =~= seq![2usize]);
        assert(succ[2] =~= Seq::<usize>::empty());
        assert forall|n: int, v: usize|
            0 <= n < b.nodes@.len() && #[trigger] b.nodes@[n].uses@.contains(v) implies !spec_in_lfp(
            succ,
            mirror_gen(b, v as nat),
            mirror_kill(b, v as nat),
            n,
        ) by {
            let gen = mirror_gen(b, v as nat);
            let kill = mirror_kill(b, v as nat);
            let st: Set<int> = if v == 1 { set![1int, 2int] } else if v == 2 { set![1int] } else { Set::empty() };
            assert forall|p: int, q: int| 0 <= p < gen.len() && gen[p] && #[trigger] spec_edge(succ, p, q) implies st.contains(q) by {
                let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
                assert(p == 0);
                assert(ns[0].gen@.contains(v));
                if v == 0 {
                    let i = choose|i: int| 0 <= i < 2 && ns[0].gen@[i] == v;
                }
            }
            assert forall|p: int, q: int|
                0 <= p < kill.len() && st.contains(p) && !kill[p] && #[trigger] spec_edge(succ, p, q) implies st.contains(q) by {
                let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
                if v == 2 {
                    assert(ns[1].kill@.contains(2usize)) by {
                        assert(ns[1].kill@[0] == 2usize);
                    }
                }
            }
            assert(spec_closed(succ, gen, kill, st));
            if n == 0 {
                assert(ns[0].uses@.contains(v));
            }
            if n == 2 {
                let i = choose|i: int| 0 <= i < ns[2].uses@.len() && ns[2].uses@[i] == v;
                assert(v == 2);
            }
        }
        assert(mirror_accepts(b));
        // The call kills the argument of its result: the `in` form.
        assert(ns[0].gen@.contains(1usize)) by {
            assert(ns[0].gen@[0] == 1usize);
        }
    }
}

} // verus!
