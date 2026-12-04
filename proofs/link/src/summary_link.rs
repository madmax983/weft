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

/// A row of `rows` with no effect names the parameter of origin `x`.
pub open spec fn has_row(rows: Seq<BodyRow>, ps: Seq<(Ptr, bool)>, x: Option<nat>) -> bool {
    &&& x is Some
    &&& x->0 < ps.len()
    &&& exists|k: int| 0 <= k < rows.len() && rows[k].effect is None && !rows[k].lend && #[trigger] rows[k].place.root as nat == x->0
}

/// Each mutable target of instruction `i` has a row in `rows` with the root
/// of its parameter.
pub open spec fn targets_in_rows(rows: Seq<BodyRow>, ps: Seq<(Ptr, bool)>, ss: SState, o: Org, i: Instr) -> bool {
    match i {
        Instr::Write { src, .. } => has_row(rows, ps, org_of(o, src)),
        Instr::Call { args, .. } => {
            let gs = arg_groups(ss, args);
            let xs = arg_orgs(o, args);
            forall|k: int| 0 <= k < gs.len() && #[trigger] gs[k].1 ==> has_row(rows, ps, xs[k])
        },
        Instr::Invoke { clo, args, .. } => {
            let gs = invoke_groups(ss, clo, args);
            let xs = invoke_orgs(o, clo, args);
            &&& xs.len() == gs.len()
            &&& forall|k: int| 0 <= k < gs.len() && #[trigger] gs[k].1 ==> has_row(rows, ps, xs[k])
        },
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
proof fn lemma_row_mut(rows: Seq<BodyRow>, ps: Seq<(Ptr, bool)>, s: SumMirror, x: Option<nat>)
    requires
        has_row(rows, ps, x),
        spec_summary_covers(rows, s),
        sum_flags(ps, s),
    ensures
        mut_org(ps, x),
{
    let k = choose|k: int| 0 <= k < rows.len() && rows[k].effect is None && !rows[k].lend && #[trigger] rows[k].place.root as nat == x->0;
    assert(spec_row_covered(rows[k], s));
    let i = choose|i: int| 0 <= i < s.muts@.len() && #[trigger] spec_place_within(rows[k].place, s.muts@[i]);
    let j = x->0 as int;
    assert(s.muts@[i].root as nat == j as nat);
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
        assert(targets_in_rows(rows, ps, ann[n], org[n], cfg[n].instr));
        match cfg[n].instr {
            Instr::Write { src, .. } => {
                lemma_row_mut(rows, ps, s, org_of(org[n], src));
            },
            Instr::Call { args, .. } => {
                let gs = arg_groups(ann[n], args);
                let xs = arg_orgs(org[n], args);
                assert forall|k: int| 0 <= k < gs.len() && #[trigger] gs[k].1 implies mut_org(ps, xs[k]) by {
                    lemma_row_mut(rows, ps, s, xs[k]);
                }
            },
            Instr::Invoke { clo, args, .. } => {
                let gs = invoke_groups(ann[n], clo, args);
                let xs = invoke_orgs(org[n], clo, args);
                assert forall|k: int| 0 <= k < gs.len() && #[trigger] gs[k].1 implies mut_org(ps, xs[k]) by {
                    lemma_row_mut(rows, ps, s, xs[k]);
                }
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
        assert(has_row(rows@, ps, Some(0nat)));
        lemma_row_mut(rows@, ps, good, Some(0nat));
    }
}

} // verus!
