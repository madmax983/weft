//! # Examples for the B1 view of B3 (`erase.rs`)
//!
//! The run of `en_bad` (`layout_examples.rs`) as a CFG: `rw = &w`,
//! `rs = &rw.state`, `pa = &rs.Pair`, `set_state(mut rs)`, `read pa.1`.
//! The erased CFG gives `pa` the group `w`: the `Variant` step is inline.
//! The B1 checker accepts it, so `layout_cfg_no_uaf` applies: the run has no
//! use after free. But the run has a type confusion at the read (`lub`):
//! the B1 view does not see a variant that is not active. The B3 rule
//! (`Variant` is unstable) rejects `en_bad` (`example_en_rejected`).

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;
use crate::layout::*;
use crate::layout_examples::*;
use crate::erase::*;

verus! {

/// The CFG of `en_bad`: one node for each instruction, in a line.
pub open spec fn en_cfg() -> LCfg {
    seq![
        LNode { instr: en_bad()[0], succs: seq![1nat] },
        LNode { instr: en_bad()[1], succs: seq![2nat] },
        LNode { instr: en_bad()[2], succs: seq![3nat] },
        LNode { instr: en_bad()[3], succs: seq![4nat] },
        LNode { instr: en_bad()[4], succs: seq![] },
    ]
}

/// The B1 checker states of the erased CFG.
pub open spec fn en_ann() -> Seq<SState> {
    let g = root_group(W());
    let l = set![W()];
    seq![
        SState { locals: l, vars: Map::empty(), clos: Map::empty() },
        SState { locals: l, vars: map![RW() => g], clos: Map::empty() },
        SState { locals: l, vars: map![RW() => g, RS() => g], clos: Map::empty() },
        SState { locals: l, vars: map![RW() => g, RS() => g, PA() => g], clos: Map::empty() },
        SState { locals: l, vars: map![RW() => g, RS() => g, PA() => g], clos: Map::empty() },
    ]
}

proof fn lemma_en_cfg_trace()
    ensures
        is_lcfg_trace(wsc(), en_cfg(), seq![0nat, 1, 2, 3, 4], en_trace()),
        lwf(wsc(), en_trace()[0]),
        lub(wsc(), en_trace()[4], en_cfg()[4].instr),
{
    hide(lstep);
    hide(lub);
    hide(lwf);
    let c = en_cfg();
    let t = en_trace();
    let path = seq![0nat, 1, 2, 3, 4];
    lemma_en_steps();
    assert forall|k: int| 0 <= k < t.len() - 1 implies lstep(wsc(), #[trigger] t[k], c[path[k] as int].instr, t[k + 1])
        && c[path[k] as int].succs.contains(path[k + 1]) by {
        assert(path[k] == k);
        assert(c[k].instr == en_bad()[k]);
        assert(c[path[k] as int].succs[0] == path[k + 1]);
    }
    assert(c[4].instr == en_bad()[4]);
}

proof fn lemma_en_inv()
    ensures
        inv(erase_state(en_trace()[0]), en_ann()[0]),
{
    let t = en_trace();
    lemma_wheap_wf(data0(), 1, 1, 100, 3);
    assert(t[0] == lst0());
    lemma_erase_wf(t[0]);
    let e0 = erase_state(t[0]);
    assert(e0.locals.dom() =~= set![W()]);
}

proof fn lemma_en_check()
    ensures
        cfg_check(erase_cfg(en_cfg()), en_ann()[0], en_ann()),
        inline_srcs_ok(en_cfg(), en_ann()),
{
    let c = en_cfg();
    let ec = erase_cfg(c);
    let ann = en_ann();
    let g = root_group(W());
    assert(ec[0].instr == Instr::Borrow { dst: RW(), x: W() });
    assert(ec[1].instr == Instr::Copy { dst: RS(), src: RW() });
    assert(ec[2].instr == Instr::Copy { dst: PA(), src: RS() });
    assert(ec[3].instr == Instr::Call { args: seq![(RS(), true)], ret: None });
    assert(ec[4].instr == Instr::Call { args: seq![(PA(), false)], ret: None });
    assert forall|n: int| 0 <= n < ec.len() implies #[trigger] instr_ok(ann[n], ec[n].instr) by {
        if n == 3 {
            let args = seq![(RS(), true)];
            assert forall|k: int| 0 <= k < args.len() implies ann[n].vars.contains_key(#[trigger] args[k].0) by {
                assert(k == 0);
            }
        } else if n == 4 {
            let args = seq![(PA(), false)];
            assert forall|k: int| 0 <= k < args.len() implies ann[n].vars.contains_key(#[trigger] args[k].0) by {
                assert(k == 0);
            }
        }
    }
    assert forall|n: int, j: int| 0 <= n < ec.len() && 0 <= j < ec[n].succs.len() implies #[trigger] ec[n].succs[j]
        < ec.len() && sub_state(ann[ec[n].succs[j] as int], post(ann[n], ec[n].instr)) by {
        assert(j == 0 && n < 4);
        assert(ec[n].succs[j] == n + 1);
        let p = post(ann[n], ec[n].instr);
        if n == 0 {
            assert(p.vars =~= ann[1].vars);
        } else if n == 1 {
            assert(p.vars =~= ann[2].vars);
        } else if n == 2 {
            assert(p.vars =~= ann[3].vars);
        } else {
            // The call changes `rs` (group `w`): no strict child of `w`
            // is valid, so each reference survives.
            let gs = arg_groups(ann[3], seq![(RS(), true)]);
            assert(gs[0] == (g, true));
            assert forall|v: Var| ann[3].vars.contains_key(v) implies !killed(gs, #[trigger] ann[3].vars[v]) by {
                assert(ann[3].vars[v] == g);
                if killed(gs, g) {
                    let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] strict_child(g, gs[k].0);
                    assert(k == 0);
                }
            }
            assert(p.vars =~= ann[4].vars);
            assert(p.clos =~= ann[4].clos);
        }
    }
    assert forall|n: int| 0 <= n < c.len() implies match #[trigger] c[n].instr {
        LInstr::Field { src, .. } => ann[n].vars.contains_key(src),
        LInstr::Variant { src, .. } => ann[n].vars.contains_key(src),
        _ => true,
    } by {}
}

/// The run of `en_bad` meets each hypothesis of `layout_cfg_no_uaf`, and it
/// has a type confusion at its last node.
pub proof fn example_erase_applies()
    ensures
        lwf(wsc(), en_trace()[0]),
        inv(erase_state(en_trace()[0]), en_ann()[0]),
        cfg_check(erase_cfg(en_cfg()), en_ann()[0], en_ann()),
        inline_srcs_ok(en_cfg(), en_ann()),
        is_lcfg_trace(wsc(), en_cfg(), seq![0nat, 1, 2, 3, 4], en_trace()),
        forall|k: int| 0 <= k < 5 ==> !#[trigger] luaf(en_trace()[k], en_cfg()[k].instr),
        lub(wsc(), en_trace()[4], en_cfg()[4].instr),
{
    hide(lstep);
    hide(lub);
    hide(lwf);
    hide(inv);
    hide(cfg_check);
    hide(inline_srcs_ok);
    hide(is_lcfg_trace);
    lemma_en_cfg_trace();
    lemma_en_inv();
    lemma_en_check();
    let path = seq![0nat, 1, 2, 3, 4];
    layout_cfg_no_uaf(wsc(), en_cfg(), en_ann()[0], en_ann(), path, en_trace());
    assert forall|k: int| 0 <= k < 5 implies !#[trigger] luaf(en_trace()[k], en_cfg()[k].instr) by {
        assert(path[k] == k);
        assert(!luaf(en_trace()[k], en_cfg()[path[k] as int].instr));
    }
}

} // verus!
