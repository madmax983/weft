//! L-sum: the summary check and the callee effect (gaps 3 and 4).
//!
//! `crates/weft-verified/src/summary_check.rs` checks that the published
//! summary of a body covers each change of the body (`spec_summary_covers`).
//! `proofs/borrowing/src/modular.rs` proves that a body whose mutable
//! targets come from mutable parameters gives a `callee_effect`
//! (`modular_soundness`). This file joins the two.
//!
//! The joint is the mutable flag of an argument: a caller flags argument
//! `j` mutable when the summary has a `muts` place with root `j`
//! (`call_mut`, `sum_flags`). The rows of the check name the parameter of
//! each mutable target of the body by the root of the place
//! (`targets_in_rows`: the fact generator gives a `mutates_at` row for each
//! write and each mutable argument, with the root of its parameter). Then a
//! covered row has a `muts` place with the same root, so its parameter is
//! flagged mutable, and `body_ok` holds.
//!
//! `targets_in_rows` and `sum_flags` stay hypotheses: they are statements
//! about the fact generator and the call template, which are not Verus code.

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;
use crate::modular::*;
use crate::summary_check::*;

verus! {

/// A row of `rows` with no effect, not a lend, has the root `j`.
pub open spec fn has_row(rows: Seq<BodyRow>, j: nat) -> bool {
    exists|k: int| 0 <= k < rows.len() && rows[k].effect is None && !rows[k].lend && #[trigger] rows[k].place.root as nat == j
}

/// A mutable target with origin `x`: an own local of the body, or a
/// parameter with a row that has its root.
pub open spec fn target_ok(rows: Seq<BodyRow>, ps: Seq<(Ptr, bool)>, own: Set<Local>, x: Option<Src>) -> bool {
    match x {
        Some(Src::Own(l)) => own.contains(l),
        Some(Src::Param(j)) => j < ps.len() && has_row(rows, j),
        None => false,
    }
}

/// Each mutable entry of the modes `ms` has a target with a row.
pub open spec fn targets_from(rows: Seq<BodyRow>, ps: Seq<(Ptr, bool)>, own: Set<Local>, ms: Seq<(Group, bool)>, xs: Seq<Option<Src>>) -> bool {
    &&& xs.len() == ms.len()
    &&& forall|k: int| 0 <= k < ms.len() && #[trigger] ms[k].1 ==> target_ok(rows, ps, own, xs[k])
}

/// Each mutable target of instruction `i` is an own local or has a row in
/// `rows` with the root of its parameter, and a free frees an own local.
pub open spec fn targets_in_rows(rows: Seq<BodyRow>, ps: Seq<(Ptr, bool)>, ss: SState, o: Org, i: Instr) -> bool {
    match i {
        Instr::Write { src, .. } => target_ok(rows, ps, o.own, org_of(o, src)),
        Instr::Call { args, .. } => targets_from(rows, ps, o.own, arg_groups(ss, args), arg_orgs(o, args)),
        Instr::Invoke { clo, args, .. } => targets_from(rows, ps, o.own, invoke_groups(ss, clo, args), invoke_orgs(o, clo, args)),
        Instr::CallClo { args, clos, .. } => {
            &&& forall|j: int| 0 <= j < clos.len() ==> o.clos.contains_key(#[trigger] clos[j])
            &&& targets_from(rows, ps, o.own, hcall_groups(ss, args, clos), hcall_orgs(o, args, clos))
        },
        Instr::Free { x } => o.own.contains(x),
        _ => true,
    }
}

/// A caller flags argument `j` mutable when the summary has a `muts` place
/// with root `j` (`call_mut`).
pub open spec fn sum_flags(ps: Seq<(Ptr, bool)>, s: SumMirror) -> bool {
    forall|i: int, j: int| 0 <= i < s.muts@.len() && 0 <= j < ps.len() && #[trigger] s.muts@[i].root as nat == j as nat
        ==> #[trigger] ps[j].1
}

/// A covered row of a mutable target gives a mutable parameter.
proof fn lemma_row_mut(rows: Seq<BodyRow>, ps: Seq<(Ptr, bool)>, own: Set<Local>, s: SumMirror, x: Option<Src>)
    requires
        target_ok(rows, ps, own, x),
        spec_summary_covers(rows, s),
        sum_flags(ps, s),
    ensures
        mut_src(ps, own, x),
{
    match x {
        Some(Src::Param(j)) => {
            let k = choose|k: int| 0 <= k < rows.len() && rows[k].effect is None && !rows[k].lend && #[trigger] rows[k].place.root as nat == j;
            assert(spec_row_covered(rows[k], s));
            let i = choose|i: int| 0 <= i < s.muts@.len() && #[trigger] spec_place_within(rows[k].place, s.muts@[i]);
            assert(s.muts@[i].root as nat == j as nat);
        },
        _ => {},
    }
}

/// The mutable targets of a call give mutable origins.
proof fn lemma_rows_mut(rows: Seq<BodyRow>, ps: Seq<(Ptr, bool)>, own: Set<Local>, s: SumMirror, ms: Seq<(Group, bool)>, xs: Seq<Option<Src>>)
    requires
        targets_from(rows, ps, own, ms, xs),
        spec_summary_covers(rows, s),
        sum_flags(ps, s),
    ensures
        muts_from(ps, own, ms, xs),
{
    assert forall|k: int| 0 <= k < ms.len() && #[trigger] ms[k].1 implies mut_src(ps, own, xs[k]) by {
        lemma_row_mut(rows, ps, own, s, xs[k]);
    }
}

/// **L-sum.** A body that `cfg_check` accepts, whose origins follow the
/// CFG, whose mutable targets have rows, and whose summary covers the rows
/// (the verified summary check passes), changes the heap of the caller only
/// as `callee_effect` allows, with the mutable flags that the summary gives.
pub proof fn thm_summary_callee_effect(
    cfg: Cfg,
    ss0: SState,
    ann: Seq<SState>,
    org: Seq<Org>,
    ps: Seq<(Ptr, bool)>,
    path: Seq<nat>,
    trace: Seq<DState>,
    rows: Seq<BodyRow>,
    s: SumMirror,
)
    requires
        inv(trace[0], ss0),
        no_garbage(trace[0]),
        params_live(trace[0], ps),
        cfg_check(cfg, ss0, ann),
        org_flow(cfg, ann, org),
        org[0].own == Set::<Local>::empty(),
        org_ok(trace[0], ps, org[0]),
        is_cfg_trace(cfg, path, trace),
        forall|n: int| 0 <= n < cfg.len() ==> #[trigger] targets_in_rows(rows, ps, ann[n], org[n], cfg[n].instr),
        spec_summary_covers(rows, s),
        sum_flags(ps, s),
    ensures
        forall|k: int|
            0 <= k < trace.len() ==> #[trigger] callee_effect(trace[0], ps, trace[k].heap, trace[k].next_stamp),
{
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] mut_ok(ps, ann[n], org[n], cfg[n].instr) by {
        let o = org[n];
        assert(targets_in_rows(rows, ps, ann[n], o, cfg[n].instr));
        match cfg[n].instr {
            Instr::Write { src, .. } => {
                lemma_row_mut(rows, ps, o.own, s, org_of(o, src));
            },
            Instr::Call { args, .. } => {
                lemma_rows_mut(rows, ps, o.own, s, arg_groups(ann[n], args), arg_orgs(o, args));
            },
            Instr::Invoke { clo, args, .. } => {
                lemma_rows_mut(rows, ps, o.own, s, invoke_groups(ann[n], clo, args), invoke_orgs(o, clo, args));
            },
            Instr::CallClo { args, clos, .. } => {
                lemma_rows_mut(rows, ps, o.own, s, hcall_groups(ann[n], args, clos), hcall_orgs(o, args, clos));
            },
            _ => {},
        }
    }
    assert(body_ok(cfg, ann, org, ps));
    modular_soundness(cfg, ss0, ann, org, ps, path, trace);
}

/// A row `d.f` of parameter 0 is covered by the `muts` place `d` of root 0,
/// and not by a `muts` place of root 1: `spec_summary_covers` is neither
/// always true nor always false. The covered row gives a mutable parameter
/// 0 under `sum_flags`.
pub fn ex_summary_covers_not_vacuous() {
    use crate::places::*;
    let mut steps: Vec<Step> = Vec::new();
    steps.push(Step { kind: StepKind::Field { id: 1 }, unstable: false });
    let mut rows: Vec<BodyRow> = Vec::new();
    rows.push(BodyRow { place: SumPlace { root: 0, steps }, lend: false, effect: None });
    let mut muts: Vec<SumPlace> = Vec::new();
    muts.push(SumPlace { root: 0, steps: Vec::new() });
    let good = SumMirror { muts, lends: Vec::new(), effects: Vec::new() };
    assert(spec_place_within(rows@[0].place, good.muts@[0]));
    assert(spec_summary_covers(rows@, good));
    let mut muts2: Vec<SumPlace> = Vec::new();
    muts2.push(SumPlace { root: 1, steps: Vec::new() });
    let bad = SumMirror { muts: muts2, lends: Vec::new(), effects: Vec::new() };
    assert(!spec_row_covered(rows@[0], bad));
    assert(!spec_summary_covers(rows@, bad));
    proof {
        let ps: Seq<(Ptr, bool)> = seq![(Ptr { addr: 0, stamp: 0, ty: 0 }, true)];
        assert(sum_flags(ps, good));
        assert(rows@[0].place.root as nat == 0);
        assert(has_row(rows@, 0));
        lemma_row_mut(rows@, ps, Set::empty(), good, Some(Src::Param(0)));
    }
}

} // verus!
