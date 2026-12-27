//! # L2-IR. The embedding of the reference facts of an IR body
//!
//! Track P stage P4, part 1 (`docs/plan/p4-l2ir.md`, `docs/ir.md` 9.1),
//! with closure values (stage P8, L2-clo). The verified check
//! `embed_errors` (`crates/weft-verified/src/ir_embed.rs`) works on a mirror
//! of the reference fragment of a body: one instruction for each fact node,
//! and the facts of the checker at the node. This file maps the mirror to a
//! B1 CFG (`embed`) and proves:
//!
//! * `lemma_embed_facts_ok`: if the check passes, `facts_ok_m` holds on the
//!   B1 CFG of the mirror, with the group sets of the mirror (each variable
//!   has a set of possible groups: one for each of its places) and the
//!   captured group sets of its closure values.
//! * `lemma_embed_bound`: the `unb` of the check gives `bound_before_use_m`
//!   for the references and `cbound_before_use_m` for the closure values.
//! * `lemma_embed_no_gen_kill`: no node both invalidates and rebinds a
//!   variable of the mirror. The two-node call gives it: a `Call` binds
//!   nothing, and a `CallRet` binds only a hidden variable.
//! * `lemma_embed_lfp` and `lemma_embed_clfp`: the B1 fixpoint of a
//!   reference or of a closure value is inside the fixpoint of the checker
//!   facts of the mirror, or the variable is unbound there. The checker
//!   facts can have more invalidations and fewer kills than the
//!   instructions, and a kill of an old version (an end) where `unb` holds.
//! * `thm_ir_w0301_no_ub`: if the check passes and the checker accepts the
//!   facts of the mirror (no use in its fixpoint), no run of the B1 CFG of
//!   the mirror has UB.
//!
//! The proof uses L2-multi (`multi_link.rs`, `thm_w0301_no_ub_m`) on the
//! B1m model: a variable with more than one place is valid until a change
//! invalidates one of its places, and a run gives it one of them. Thus the
//! hypotheses of L2-multi are lemmas for each body whose mirror passes the
//! check. A run starts in a B1 state that selects the start state of the
//! mirror (`sel`): each reference parameter points into one of its groups.
//!
//! A call that returns a reference is a `CallRet` (the `Main` node) and a
//! `Ret` node. The B1 call puts its result into a hidden variable `hid(n)`,
//! and the `Ret` node copies it into the destination. `ret_ok` is a lemma
//! (`lemma_anchor_not_killed`): the check needs the anchor group of the
//! result to survive the call. With the `in` form (ADR 0005) the call can
//! kill the argument itself. The call both invalidates and binds its hidden
//! variable, so L2-multi uses the fixpoint of `gen` minus `kill` for the
//! references (`gen_seq_c`). An `Invoke` and a `CallClo` have no result.

use vstd::prelude::*;
use crate::ir_embed::{
    EmbedBody, EmbedGroup, EmbedInstr, spec_embed_ok, spec_bound_ok, spec_node_shape, spec_group_ok,
    spec_facts_ok, spec_below, spec_ends, spec_locals_ok, spec_next_live, spec_instr_live_ok, spec_is_clo,
    spec_caps, spec_cat_caps, spec_eff_args, spec_inv_group, spec_kinds_ok, spec_clos_shape, spec_refs,
    spec_instr_vars_ok, spec_ret_node_ok, spec_result_ok, spec_below_at, spec_anchor_ok, spec_accepts,
    spec_succ_view, spec_gen_of, spec_kill_of, spec_has, spec_set_below, spec_inv_set, spec_set_below_at,
    spec_anchor_one, spec_prefix, spec_covers, spec_grow, spec_all_in, spec_is_own, spec_explicit,
    spec_anchor_caps, spec_anchor_cap_one, spec_is_wide, spec_cap_sub, spec_cap_in,
};
use crate::ir_embed::spec_binds as e_binds;
use crate::ir_embed::spec_uses as e_uses;
use crate::ir_embed::spec_invalidates as e_invalidates;
use crate::dataflow::{spec_in_lfp, spec_closed};
use crate::model::{Instr, SState, Group, Var, CVar, Local, Label, DState, Ret, ub, strict_child, cat_clos, anchor_group};
use crate::cfg::{Cfg, Node, is_cfg_trace};
use crate::soundness::inv;
use crate::multi::{
    MState, sel, sub_seq_m, child_set, ext_set, ret_ok_m, killed_m, killed_mo, is_own, arg_vars, ret_own, anchor_set, clo_sub,
    cov_n, cov_at, has_cov, wide_ok,
};
use crate::dataflow_link::{
    binds, uses, cfg_succ, cfg_wf, fits, arg_uses, lemma_grp_invalidates, grp_invalidates, locals_ok, next_locals,
};
use crate::clo_link::{uses_c, cuses, cbinds, clo_arg, kill_seq_c, ckill_seq};
use crate::multi_link::{
    CSets, sarg_sets, call_ssets, facts_ok_m, instr_groups_ok_m, set_fits, all_fit_m, w0301_ok_m,
    bound_before_use_m, cbound_before_use_m, invalidated_at_m, cinvalidated_at_m, grp_invalidated_at_m,
    set_invalidated_at, gs_invalidates_m, lfp_m, clfp_m, gen_seq_m, cgen_seq_m, thm_w0301_no_ub_m, call_vars,
};

verus! {

// ---------------------------------------------------------------------------
// The embedding
// ---------------------------------------------------------------------------

/// The arguments of a call as B1 arguments.
pub open spec fn embed_args(args: Seq<(usize, bool)>) -> Seq<(Var, bool)> {
    Seq::new(args.len(), |k: int| (args[k].0 as nat, args[k].1))
}

/// The closure arguments of a call as B1 closure variables.
pub open spec fn embed_cs(cs: Seq<usize>) -> Seq<CVar> {
    Seq::new(cs.len(), |k: int| cs[k] as nat)
}

/// The labels of a mirror path as B1 labels.
pub open spec fn embed_path(p: Seq<u32>) -> Seq<Label> {
    Seq::new(p.len(), |k: int| p[k] as nat)
}

/// The hidden B1 variable of the call at node `n`: it holds the result that
/// the callee gives back, from the `Main` node of the call to its `Ret`
/// node. It is above each variable of a mirror.
pub open spec fn hid(n: int) -> Var {
    (usize::MAX + 1 + n) as nat
}

/// The B1 instruction of the mirror instruction at node `n` (`ir §9.1`). A
/// `Call`, an `Invoke` and a `CallClo` have no result. A `CallRet` is a
/// call whose result goes to the hidden variable `hid(n)`, and its `Ret`
/// node copies that variable into the destination (the two-node call). An
/// `InvokeRet` is an `Invoke` with no explicit argument whose result goes
/// to `hid(n)` in the same way. A `Nop` is a call with no arguments. An
/// `Invoke` is not one-shot.
pub open spec fn embed_instr(i: EmbedInstr, n: int) -> Instr {
    match i {
        EmbedInstr::Borrow { dst, x } => Instr::Borrow { dst: dst as nat, x: x as nat },
        EmbedInstr::Child { dst, src, label } => Instr::Child { dst: dst as nat, src: src as nat, label: label as nat },
        EmbedInstr::Copy { dst, src } => Instr::Copy { dst: dst as nat, src: src as nat },
        EmbedInstr::Read { src } => Instr::Read { src: src as nat, field: 0 },
        EmbedInstr::Write { src } => Instr::Write { src: src as nat, field: 0, val: 0 },
        EmbedInstr::Call { args } => Instr::Call { args: embed_args(args@), ret: None },
        EmbedInstr::Nop => Instr::Call { args: Seq::empty(), ret: None },
        EmbedInstr::CallRet { args, arg, up, path } => Instr::Call {
            args: embed_args(args@),
            ret: Some(Ret { dst: hid(n), arg: arg as nat, path: embed_path(path@), up: up as nat }),
        },
        EmbedInstr::Ret { dst, call } => Instr::Copy { dst: dst as nat, src: hid(call as int) },
        EmbedInstr::Alloc { x } => Instr::Alloc { x: x as nat },
        EmbedInstr::Free { x } => Instr::Free { x: x as nat },
        EmbedInstr::MkClosure { clo, caps } => Instr::MkClosure { clo: clo as nat, caps: embed_args(caps@) },
        EmbedInstr::CopyClo { dst, src } => Instr::CopyClo { cdst: dst as nat, csrc: src as nat },
        EmbedInstr::Invoke { clo, args } => Instr::Invoke { clo: clo as nat, args: embed_args(args@), ret: None, once: false },
        EmbedInstr::InvokeRet { clo, arg, up, path } => Instr::Invoke {
            clo: clo as nat,
            args: Seq::empty(),
            ret: Some(Ret { dst: hid(n), arg: arg as nat, path: embed_path(path@), up: up as nat }),
            once: false,
        },
        EmbedInstr::CallClo { args, clos } => Instr::CallClo { args: embed_args(args@), clos: embed_cs(clos@), ret: None },
        EmbedInstr::BorrowPath { dst, x, path } => Instr::BorrowPath {
            dst: dst as nat,
            x: x as nat,
            path: embed_path(path@),
        },
        EmbedInstr::JoinClo { dst, srcs } => Instr::JoinClo { cdst: dst as nat, cs: embed_cs(srcs@) },
        EmbedInstr::Load { dst, src, held } => Instr::Load { dst: dst as nat, src: src as nat, held: held as nat },
    }
}

/// The successors as B1 node numbers.
pub open spec fn embed_succs(s: Seq<usize>) -> Seq<nat> {
    Seq::new(s.len(), |j: int| s[j] as nat)
}

/// The B1 CFG of the mirror.
pub open spec fn embed(b: EmbedBody) -> Cfg {
    Seq::new(
        b.nodes@.len(),
        |n: int| Node { instr: embed_instr(b.nodes@[n].instr, n), succs: embed_succs(b.nodes@[n].succs@) },
    )
}

/// A group of the mirror as a B1 group.
pub open spec fn embed_group(g: EmbedGroup) -> Group {
    Group { root: g.root as nat, path: Seq::new(g.path@.len(), |k: int| g.path@[k] as nat) }
}

/// The variables of the mirror, as a set.
pub open spec fn var_dom(b: EmbedBody) -> Set<Var> {
    Seq::new(b.groups@.len(), |v: int| v as nat).to_set()
}

/// A variable is in the set exactly when the mirror has it.
pub proof fn lemma_var_dom(b: EmbedBody)
    ensures
        forall|v: Var| #[trigger] var_dom(b).contains(v) <==> v < b.groups@.len(),
{
    let s = Seq::new(b.groups@.len(), |v: int| v as nat);
    s.to_set_ensures();
    assert forall|v: Var| #[trigger] var_dom(b).contains(v) <==> v < b.groups@.len() by {
        if v < b.groups@.len() {
            assert(s[v as int] == v);
        }
    }
}

/// The variable `v` of the mirror is a reference.
pub open spec fn is_ref(b: EmbedBody, v: nat) -> bool {
    v < b.groups@.len() && !spec_is_clo(b.clos@, v as usize)
}

/// The variable `c` of the mirror is a closure value.
pub open spec fn is_cv(b: EmbedBody, c: nat) -> bool {
    c < b.groups@.len() && spec_is_clo(b.clos@, c as usize)
}

/// Node `n` is the `Main` node of a call or a run with a result.
pub open spec fn is_call_ret(b: EmbedBody, n: int) -> bool {
    0 <= n < b.nodes@.len() && (b.nodes@[n].instr is CallRet || b.nodes@[n].instr is InvokeRet)
}

/// The B1 groups that the mirror group with the root `root`, the path
/// `path` and the flag `wild` stands for. A group that is not a wildcard
/// group stands for its own B1 group. A wildcard group stands for each
/// group at or below it whose labels fit into a step id: the reference
/// points into one of them, and the checker does not know which.
pub open spec fn den_at(root: usize, path: Seq<u32>, wild: bool, q: Group) -> bool {
    if wild {
        &&& q.root == root as nat
        &&& embed_path(path).is_prefix_of(q.path)
        &&& fits(q.path)
    } else {
        q == Group { root: root as nat, path: embed_path(path) }
    }
}

/// The B1 groups that the mirror group `g` stands for (`den_at`).
pub open spec fn den(g: EmbedGroup, q: Group) -> bool {
    den_at(g.root, g.path@, g.wild, q)
}

/// A set of groups of the mirror as a set of B1 groups: the groups that
/// one of its groups stands for. A set with a wildcard group is infinite.
pub open spec fn embed_gset(s: Seq<EmbedGroup>) -> ISet<Group> {
    ISet::new(|q: Group| exists|k: int| 0 <= k < s.len() && #[trigger] den(s[k], q))
}

/// A B1 group is in the set exactly when one item of `s` stands for it.
pub proof fn lemma_gset(s: Seq<EmbedGroup>)
    ensures
        forall|q: Group| #[trigger] embed_gset(s).contains(q) <==> exists|k: int| 0 <= k < s.len() && #[trigger] den(s[k], q),
{
    broadcast use vstd::iset::lemma_iset_new;
}

/// The B1 group of a mirror group that is not a wildcard group.
pub proof fn lemma_den_group(g: EmbedGroup)
    ensures
        !g.wild ==> den(g, embed_group(g)),
        embed_group(g) == (Group { root: g.root as nat, path: embed_path(g.path@) }),
{
    assert(embed_group(g).path =~= embed_path(g.path@));
}

/// The labels of a mirror path fit into a step id.
pub proof fn lemma_fits_path(p: Seq<u32>)
    ensures
        fits(embed_path(p)),
{
    assert forall|i: int| 0 <= i < embed_path(p).len() implies #[trigger] embed_path(p)[i] <= u32::MAX by {
        assert(embed_path(p)[i] == p[i] as nat);
    }
}

/// Each B1 group that a mirror group stands for fits.
pub proof fn lemma_den_fits(root: usize, path: Seq<u32>, wild: bool, q: Group)
    requires
        den_at(root, path, wild, q),
    ensures
        fits(q.path),
        q.root == root as nat,
        embed_path(path).is_prefix_of(q.path),
        q.path.len() >= path.len(),
        forall|i: int| 0 <= i < path.len() ==> #[trigger] q.path[i] == path[i] as nat,
{
    lemma_fits_path(path);
    if !wild {
        assert(embed_path(path) =~= q.path.subrange(0, embed_path(path).len() as int));
    }
    assert forall|i: int| 0 <= i < path.len() implies #[trigger] q.path[i] == path[i] as nat by {
        assert(q.path.subrange(0, embed_path(path).len() as int)[i] == embed_path(path)[i]);
    }
}

/// The groups of the result of the call at node `n`: each possible group
/// of the argument, then the path.
pub open spec fn ret_gset(b: EmbedBody, n: int) -> ISet<Group> {
    match b.nodes@[n].instr {
        EmbedInstr::CallRet { args, arg, path, .. } => ext_set(
            embed_gset(b.groups@[args@[arg as int].0 as int]@),
            embed_path(path@),
        ),
        EmbedInstr::InvokeRet { clo, arg, path, .. } => ext_set(
            embed_gset(b.groups@[spec_caps(b.clos@, clo)[arg as int].0 as int]@),
            embed_path(path@),
        ),
        _ => ISet::empty(),
    }
}

/// The hidden variables of the calls with a result.
pub open spec fn hid_dom(b: EmbedBody) -> Set<Var> {
    Seq::new(b.nodes@.len(), |n: int| hid(n)).to_set().filter(|v: Var| v > usize::MAX && is_call_ret(b, v - usize::MAX - 1))
}

/// The static group sets of the references of the mirror, and of the
/// hidden variable of each call with a result.
pub open spec fn embed_groups(b: EmbedBody) -> Map<Var, ISet<Group>> {
    Map::new(
        var_dom(b).filter(|v: Var| is_ref(b, v)).union(hid_dom(b)),
        |v: Var| if v < b.groups@.len() { embed_gset(b.groups@[v as int]@) } else { ret_gset(b, v - usize::MAX - 1) },
    )
}

/// The wide closure values of the mirror (`EmbedBody::wide`).
pub open spec fn embed_wide(b: EmbedBody) -> Set<CVar> {
    Seq::new(b.wide@.len(), |c: int| c as nat).to_set().filter(|c: CVar| b.wide@[c as int])
}

/// A closure value of the mirror is wide exactly when the mirror says so.
pub proof fn lemma_wide(b: EmbedBody)
    ensures
        forall|c: usize| #[trigger] embed_wide(b).contains(c as nat) == spec_is_wide(b.wide@, c),
        forall|c: CVar| #[trigger] embed_wide(b).contains(c) ==> c < b.wide@.len(),
{
    let s = Seq::new(b.wide@.len(), |c: int| c as nat);
    s.to_set_ensures();
    assert forall|c: usize| #[trigger] embed_wide(b).contains(c as nat) == spec_is_wide(b.wide@, c) by {
        if spec_is_wide(b.wide@, c) {
            assert(s[c as int] == c as nat);
        }
    }
}

/// The captured list `a` of a closure value of the mirror is the list `l`
/// that an instruction gives it, or covers it if it is wide: then the
/// captured sets of `a` are above the sets of `l` (`clo_sub`).
pub proof fn lemma_cap_sub(b: EmbedBody, a: Seq<(usize, bool)>, l: Seq<(usize, bool)>, wide: bool)
    requires
        spec_cap_sub(a, l, wide),
    ensures
        clo_sub(sarg_sets(embed_groups(b), embed_args(a)), sarg_sets(embed_groups(b), embed_args(l)), wide),
{
    let g = embed_groups(b);
    let sa = sarg_sets(g, embed_args(a));
    let sl = sarg_sets(g, embed_args(l));
    if wide {
        assert forall|k: int| 0 <= k < sl.len() implies #[trigger] has_cov(sa, sl, 0, k) by {
            assert(spec_cap_in(a, l[k]));
            let j = choose|j: int| 0 <= j < a.len() && #[trigger] a[j].0 == l[k].0 && (l[k].1 ==> a[j].1);
            assert(sa[j].0 == sl[k].0);
            assert(cov_at(sa, sl, 0, k, j));
        }
    } else {
        assert(sa == sl);
        assert forall|k: int| #![trigger sa[k]] 0 <= k < sa.len() implies sl[k].0.subset_of(sa[k].0) && sa[k].1 == sl[k].1 by {}
    }
}

/// The static captured group sets of the closure values of the mirror: the
/// group sets of their captured references, with the `is_mut` flags.
pub open spec fn embed_cgroups(b: EmbedBody) -> CSets {
    Map::new(
        var_dom(b).filter(|c: CVar| is_cv(b, c)),
        |c: CVar| sarg_sets(embed_groups(b), embed_args(spec_caps(b.clos@, c as usize))),
    )
}

/// The domains of the two maps.
pub proof fn lemma_doms(b: EmbedBody)
    ensures
        forall|v: Var| #[trigger] embed_groups(b).contains_key(v) <==> is_ref(b, v) || (v > usize::MAX && is_call_ret(
            b,
            v - usize::MAX - 1,
        )),
        forall|v: Var| #[trigger] is_ref(b, v) ==> embed_groups(b).contains_key(v) && embed_groups(b)[v] == embed_gset(
            b.groups@[v as int]@,
        ),
        b.groups@.len() <= usize::MAX ==> forall|n: int| #[trigger] is_call_ret(b, n) ==> embed_groups(b).contains_key(
            hid(n),
        ) && embed_groups(b)[hid(n)] == ret_gset(b, n),
        forall|c: CVar| #[trigger] embed_cgroups(b).contains_key(c) <==> is_cv(b, c),
        forall|c: CVar| #[trigger] embed_cgroups(b).contains_key(c) ==> embed_cgroups(b)[c] == sarg_sets(
            embed_groups(b),
            embed_args(spec_caps(b.clos@, c as usize)),
        ),
{
    lemma_var_dom(b);
    let hs = Seq::new(b.nodes@.len(), |n: int| hid(n));
    hs.to_set_ensures();
    assert forall|v: Var| #[trigger] hid_dom(b).contains(v) <==> (v > usize::MAX && is_call_ret(b, v - usize::MAX - 1)) by {
        if v > usize::MAX && is_call_ret(b, v - usize::MAX - 1) {
            assert(hs[v - usize::MAX - 1] == v);
        }
    }
    if b.groups@.len() <= usize::MAX {
        assert forall|n: int| #[trigger] is_call_ret(b, n) implies embed_groups(b).contains_key(hid(n))
            && embed_groups(b)[hid(n)] == ret_gset(b, n) by {
            assert(hid(n) - usize::MAX - 1 == n);
            assert(hid_dom(b).contains(hid(n)));
        }
    }
}

/// B1+: the locals at node `n` of the mirror.
pub open spec fn live_set(b: EmbedBody, n: int) -> Set<Local> {
    Seq::new(b.nl as nat, |x: int| x as nat).to_set().filter(|x: Local| b.live@[n]@[x as int])
}

/// A local is at node `n` exactly when the mirror has it there.
pub proof fn lemma_live_set(b: EmbedBody, n: int)
    ensures
        forall|x: Local| #[trigger] live_set(b, n).contains(x) <==> x < b.nl && b.live@[n]@[x as int],
{
    let s = Seq::new(b.nl as nat, |x: int| x as nat);
    s.to_set_ensures();
    assert forall|x: Local| #[trigger] live_set(b, n).contains(x) <==> x < b.nl && b.live@[n]@[x as int] by {
        if x < b.nl {
            assert(s[x as int] == x);
        }
    }
}

/// B1+: the locals of each node of the mirror.
pub open spec fn embed_ls(b: EmbedBody) -> Seq<Set<Local>> {
    Seq::new(b.nodes@.len(), |n: int| live_set(b, n))
}

/// The parameters of the mirror.
pub open spec fn embed_params(b: EmbedBody) -> Set<Var> {
    Seq::new(b.params@.len(), |k: int| b.params@[k] as nat).to_set()
}

/// The start state of the checker: the locals of the entry, each reference
/// parameter with its group set (the places of the caller), and each
/// closure value parameter with its captured group sets.
pub open spec fn embed_ms0(b: EmbedBody) -> MState {
    MState {
        locals: live_set(b, 0),
        vars: Map::new(embed_params(b).filter(|v: Var| is_ref(b, v)), |v: Var| embed_gset(b.groups@[v as int]@)),
        clos: Map::new(embed_params(b).filter(|c: CVar| is_cv(b, c)), |c: CVar| embed_cgroups(b)[c]),
    }
}

/// A variable is a parameter of the mirror exactly when the start state
/// holds it.
pub proof fn lemma_params(b: EmbedBody, v: Var)
    requires
        v <= usize::MAX,
    ensures
        embed_ms0(b).vars.contains_key(v) <==> (b.params@.contains(v as usize) && is_ref(b, v)),
        embed_ms0(b).vars.contains_key(v) ==> embed_ms0(b).vars[v] == embed_gset(b.groups@[v as int]@),
        embed_ms0(b).clos.contains_key(v) <==> (b.params@.contains(v as usize) && is_cv(b, v)),
        embed_ms0(b).clos.contains_key(v) ==> embed_ms0(b).clos[v] == embed_cgroups(b)[v],
{
    let ps = Seq::new(b.params@.len(), |k: int| b.params@[k] as nat);
    ps.to_set_ensures();
    if b.params@.contains(v as usize) {
        let k = choose|k: int| 0 <= k < b.params@.len() && b.params@[k] == v as usize;
        assert(ps[k] == v);
    }
    if ps.contains(v) {
        let k = choose|k: int| 0 <= k < ps.len() && ps[k] == v;
        assert(b.params@[k] == v as usize);
    }
}

/// Node `m` is a `Ret` node of the call at node `c`.
pub open spec fn ret_of(b: EmbedBody, m: int, c: int) -> bool {
    0 <= m < b.nodes@.len() && b.nodes@[m].instr is Ret && b.nodes@[m].instr->Ret_call as int == c
}

/// `unb` of the check for the references of the mirror. A hidden variable
/// `hid(c)` can be unbound at each node, but not at a `Ret` node of the
/// call at node `c`: the only edge into it comes from the call, and the
/// call binds `hid(c)`.
pub open spec fn embed_unb(b: EmbedBody, unb: spec_fn(int, int) -> bool) -> spec_fn(Var, int) -> bool {
    |v: Var, n: int|
        if v <= usize::MAX {
            is_ref(b, v) && unb(v as int, n)
        } else {
            !ret_of(b, n, v - usize::MAX - 1)
        }
}

/// `unb` of the check for the closure values of the mirror.
pub open spec fn embed_cunb(b: EmbedBody, unb: spec_fn(int, int) -> bool) -> spec_fn(CVar, int) -> bool {
    |c: CVar, n: int| is_cv(b, c) && unb(c as int, n)
}

/// The `gen` vector of the checker facts of the mirror for `v`.
pub open spec fn mirror_gen(b: EmbedBody, v: Var) -> Seq<bool> {
    Seq::new(b.nodes@.len(), |n: int| v < b.groups@.len() && b.nodes@[n].gen@.contains(v as usize))
}

/// The `kill` vector of the checker facts of the mirror for `v`.
pub open spec fn mirror_kill(b: EmbedBody, v: Var) -> Seq<bool> {
    Seq::new(b.nodes@.len(), |n: int| v < b.groups@.len() && b.nodes@[n].kill@.contains(v as usize))
}

/// The checker accepts the facts of the mirror: no node uses a variable in
/// the fixpoint of the checker facts.
pub open spec fn mirror_accepts(b: EmbedBody) -> bool {
    forall|n: int, v: usize|
        0 <= n < b.nodes@.len() && #[trigger] b.nodes@[n].uses@.contains(v) ==> !spec_in_lfp(
            cfg_succ(embed(b)),
            mirror_gen(b, v as nat),
            mirror_kill(b, v as nat),
            n,
        )
}

/// The verified decision `accepts` of `ir_embed.rs` (track P gap 1: `weft
/// check --proof-coverage` runs it on each mirror): its spec
/// `spec_accepts` is `mirror_accepts`.
pub proof fn lemma_accepts(b: EmbedBody)
    requires
        spec_accepts(b),
    ensures
        mirror_accepts(b),
{
    let sv = spec_succ_view(b);
    let cs = cfg_succ(embed(b));
    assert forall|n: int| 0 <= n < b.nodes@.len() implies #[trigger] cs[n] =~= sv[n] by {
        assert forall|j: int| 0 <= j < cs[n].len() implies cs[n][j] == sv[n][j] by {
            assert(embed(b)[n].succs == embed_succs(b.nodes@[n].succs@));
        }
    }
    assert(cs =~= sv);
    assert forall|n: int, v: usize|
        0 <= n < b.nodes@.len() && #[trigger] b.nodes@[n].uses@.contains(v) implies !spec_in_lfp(
            cfg_succ(embed(b)),
            mirror_gen(b, v as nat),
            mirror_kill(b, v as nat),
            n,
        ) by {
        assert(mirror_gen(b, v as nat) =~= spec_gen_of(b, v));
        assert(mirror_kill(b, v as nat) =~= spec_kill_of(b, v));
    }
}

/// **L2-IR, as `weft check` runs it.** If `embed_errors` gives no error and
/// `accepts` gives true on the mirror, no run of the B1 CFG of the mirror
/// has UB, from each start state with a B1 state that selects the start
/// state of the mirror.
pub proof fn thm_ir_w0301_no_ub_checked(
    b: EmbedBody,
    unb: spec_fn(int, int) -> bool,
    ss0: SState,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        spec_accepts(b),
        inv(trace[0], ss0),
        sel(ss0, embed_ms0(b)),
        is_cfg_trace(embed(b), path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
{
    lemma_accepts(b);
    thm_ir_w0301_no_ub(b, unb, ss0, path, trace);
}

// ---------------------------------------------------------------------------
// The facts of the embedding
// ---------------------------------------------------------------------------

/// The facts of node `n` that the check gives.
pub proof fn lemma_node(b: EmbedBody, n: int)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
    ensures
        spec_node_shape(b.nodes@[n], b.nodes@.len() as nat, b.groups@.len() as nat),
        spec_instr_vars_ok(b.nodes@[n].instr, b.groups@.len() as nat),
        spec_group_ok(b.nodes@[n].instr, b.groups@),
        spec_facts_ok(b.nodes@[n], b.groups@, b.clos@),
        spec_kinds_ok(b.nodes@[n].instr, b.clos@, b.wide@),
        spec_clos_shape(b),
        spec_ret_node_ok(b, n),
        b.groups@.len() <= usize::MAX,
        embed(b)[n].instr == embed_instr(b.nodes@[n].instr, n),
{
}

/// The B1 binding of a reference or of a closure value is the binding of
/// the mirror.
pub proof fn lemma_binds(b: EmbedBody, n: int, v: Var)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        v < b.groups@.len(),
    ensures
        is_ref(b, v) ==> binds(embed(b)[n].instr, v) == e_binds(b.nodes@[n].instr, v as usize),
        is_cv(b, v) ==> cbinds(embed(b)[n].instr, v) == e_binds(b.nodes@[n].instr, v as usize),
{
    lemma_node(b, n);
    assert(v as usize as nat == v);
}

/// Each argument of a list of reference arguments of the mirror is a
/// reference of the mirror.
pub proof fn lemma_args_refs(b: EmbedBody, args: Seq<(usize, bool)>, v: Var)
    requires
        forall|k: int| 0 <= k < args.len() ==> #[trigger] args[k].0 < b.groups@.len(),
        spec_refs(b.clos@, args),
        arg_uses(embed_args(args), v),
    ensures
        is_ref(b, v),
        exists|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v as usize,
{
    let ea = embed_args(args);
    let k = choose|k: int| 0 <= k < ea.len() && #[trigger] ea[k].0 == v;
    assert(args[k].0 < b.groups@.len());
    assert(!spec_is_clo(b.clos@, args[k].0));
    assert(args[k].0 == v as usize);
}

/// A B1 use of a reference is a use of a reference of the mirror.
pub proof fn lemma_uses_c(b: EmbedBody, n: int, v: Var)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        uses_c(embed(b)[n].instr, v),
    ensures
        v <= usize::MAX ==> is_ref(b, v) && e_uses(b.nodes@[n].instr, v as usize),
        v > usize::MAX ==> ret_of(b, n, v - usize::MAX - 1),
{
    lemma_node(b, n);
    let i = b.nodes@[n].instr;
    match i {
        EmbedInstr::Call { args } => {
            lemma_args_refs(b, args@, v);
        },
        EmbedInstr::CallRet { args, .. } => {
            lemma_args_refs(b, args@, v);
        },
        EmbedInstr::Ret { dst, call } => {
            assert(v == hid(call as int));
        },
        EmbedInstr::Invoke { clo, args } => {
            lemma_args_refs(b, args@, v);
        },
        EmbedInstr::CallClo { args, clos } => {
            lemma_args_refs(b, args@, v);
        },
        EmbedInstr::MkClosure { clo, caps } => {
            let ea = embed_args(caps@);
            let k = choose|k: int| 0 <= k < ea.len() && #[trigger] ea[k].0 == v;
            assert(caps@[k].0 < b.groups@.len() && !spec_is_clo(b.clos@, caps@[k].0));
            assert(caps@[k].0 == v as usize);
        },
        _ => {},
    }
}

/// A B1 use of a closure value is a use of a closure value of the mirror.
pub proof fn lemma_cuses(b: EmbedBody, n: int, c: CVar)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        cuses(embed(b)[n].instr, c),
    ensures
        is_cv(b, c),
        e_uses(b.nodes@[n].instr, c as usize),
{
    lemma_node(b, n);
    let i = b.nodes@[n].instr;
    if let EmbedInstr::CallClo { args, clos } = i {
        let ec = embed_cs(clos@);
        let k = choose|k: int| 0 <= k < ec.len() && #[trigger] ec[k] == c;
        assert(clos@[k] < b.groups@.len());
        assert(spec_is_clo(b.clos@, clos@[k]));
        assert(clos@[k] == c as usize);
    }
}

/// Rule 3 of B1 on two groups that two mirror groups stand for gives
/// `spec_below_at` on the mirror groups: the group `m` of `mg` kills the
/// group `q` of the group with the root `root`, the path `p` and the flag
/// `wild`.
pub proof fn lemma_below_den(mg: EmbedGroup, root: usize, p: Seq<u32>, wild: bool, m: Group, q: Group)
    requires
        den(mg, m),
        den_at(root, p, wild, q),
        strict_child(q, m),
    ensures
        spec_below_at(mg, root, p, wild),
{
    lemma_den_fits(mg.root, mg.path@, mg.wild, m);
    lemma_den_fits(root, p, wild, q);
    let a = mg.path@;
    // Each path agrees with the path of `q` on its labels.
    assert forall|i: int| 0 <= i < a.len() implies #[trigger] q.path[i] == a[i] as nat by {
        assert(q.path.subrange(0, m.path.len() as int)[i] == m.path[i]);
    }
    if wild {
        if a.len() <= p.len() {
            assert(p.subrange(0, a.len() as int) =~= a) by {
                assert forall|i: int| 0 <= i < a.len() implies p.subrange(0, a.len() as int)[i] == a[i] by {
                    assert(q.path[i] == p[i] as nat);
                    assert(q.path[i] == a[i] as nat);
                }
            }
            assert(spec_prefix(a, p));
        } else {
            assert(a.subrange(0, p.len() as int) =~= p) by {
                assert forall|i: int| 0 <= i < p.len() implies a.subrange(0, p.len() as int)[i] == p[i] by {
                    assert(q.path[i] == p[i] as nat);
                    assert(q.path[i] == a[i] as nat);
                }
            }
            assert(spec_prefix(p, a));
        }
    } else {
        assert(q.path.len() == p.len());
        assert(p.subrange(0, a.len() as int) =~= a) by {
            assert forall|i: int| 0 <= i < a.len() implies p.subrange(0, a.len() as int)[i] == a[i] by {
                assert(q.path[i] == p[i] as nat);
                assert(q.path[i] == a[i] as nat);
            }
        }
    }
}

/// The anchor group (`up` labels above) of a group that the mirror group
/// `ga` stands for: the mirror group with the path of `ga` without its last
/// `up` labels, and the flag of `ga`, stands for it.
pub proof fn lemma_anchor_den(ga: EmbedGroup, up: usize, h: Group)
    requires
        den(ga, h),
        up <= ga.path@.len(),
    ensures
        up <= h.path.len(),
        den_at(ga.root, ga.path@.subrange(0, ga.path@.len() - up), ga.wild, anchor_group(h, up as nat)),
{
    lemma_den_fits(ga.root, ga.path@, ga.wild, h);
    let a = anchor_group(h, up as nat);
    let p = ga.path@.subrange(0, ga.path@.len() - up);
    if ga.wild {
        assert(embed_path(p).is_prefix_of(a.path)) by {
            assert(embed_path(p) =~= a.path.subrange(0, embed_path(p).len() as int)) by {
                assert forall|i: int| 0 <= i < embed_path(p).len() implies embed_path(p)[i] == a.path.subrange(
                    0,
                    embed_path(p).len() as int,
                )[i] by {
                    assert(h.path[i] == ga.path@[i] as nat);
                }
            }
        }
        assert forall|i: int| 0 <= i < a.path.len() implies #[trigger] a.path[i] <= u32::MAX by {
            assert(a.path[i] == h.path[i]);
        }
    } else {
        assert(a.path =~= embed_path(p)) by {
            assert forall|i: int| 0 <= i < a.path.len() implies a.path[i] == embed_path(p)[i] by {
                assert(h.path[i] == ga.path@[i] as nat);
            }
        }
    }
}

/// A group of the source set `src`, then the labels `tail`, is a group
/// that `d` stands for, if `d` covers the source group with `tail`
/// (`spec_covers`, `spec_grow`).
pub proof fn lemma_ext_den(sg: EmbedGroup, tail: Seq<u32>, h: Group, d: EmbedGroup)
    requires
        den(sg, h),
        d.root == sg.root,
        spec_covers(d, spec_grow(sg, tail), sg.wild),
    ensures
        den(d, Group { root: h.root, path: h.path + embed_path(tail) }),
{
    lemma_den_fits(sg.root, sg.path@, sg.wild, h);
    lemma_fits_path(tail);
    let q = Group { root: h.root, path: h.path + embed_path(tail) };
    assert forall|i: int| 0 <= i < q.path.len() implies #[trigger] q.path[i] <= u32::MAX by {
        if i < h.path.len() {
            assert(q.path[i] == h.path[i]);
        } else {
            assert(q.path[i] == embed_path(tail)[i - h.path.len()]);
        }
    }
    assert(fits(q.path));
    let dp = d.path@;
    if sg.wild {
        assert(d.wild && spec_prefix(dp, sg.path@));
        assert(embed_path(dp) =~= q.path.subrange(0, dp.len() as int)) by {
            assert forall|i: int| 0 <= i < dp.len() implies embed_path(dp)[i] == q.path.subrange(0, dp.len() as int)[i] by {
                assert(sg.path@.subrange(0, dp.len() as int)[i] == dp[i]);
                assert(h.path[i] == sg.path@[i] as nat);
                assert(q.path[i] == h.path[i]);
            }
        }
    } else {
        lemma_den_group(sg);
        let full = sg.path@ + tail;
        assert(q.path =~= embed_path(full)) by {
            assert forall|i: int| 0 <= i < q.path.len() implies q.path[i] == embed_path(full)[i] by {
                if i < sg.path@.len() {
                    assert(full[i] == sg.path@[i]);
                } else {
                    assert(full[i] == tail[i - sg.path@.len()]);
                    assert(q.path[i] == embed_path(tail)[i - h.path.len()]);
                }
            }
        }
        if d.wild {
            assert(spec_prefix(dp, full));
            assert(embed_path(dp) =~= q.path.subrange(0, dp.len() as int)) by {
                assert forall|i: int| 0 <= i < dp.len() implies embed_path(dp)[i] == q.path.subrange(0, dp.len() as int)[i] by {
                    assert(full.subrange(0, dp.len() as int)[i] == dp[i]);
                }
            }
        } else {
            assert(dp == full);
        }
    }
}

/// `embed_args` and `sarg_sets` keep a concatenation.
pub proof fn lemma_sarg_concat(g: Map<Var, ISet<Group>>, a: Seq<(usize, bool)>, c: Seq<(usize, bool)>)
    ensures
        sarg_sets(g, embed_args(a + c)) == sarg_sets(g, embed_args(a)) + sarg_sets(g, embed_args(c)),
{
    let l = sarg_sets(g, embed_args(a + c));
    let r = sarg_sets(g, embed_args(a)) + sarg_sets(g, embed_args(c));
    assert forall|k: int| 0 <= k < l.len() implies l[k] == r[k] by {
        if k < a.len() {
            assert((a + c)[k] == a[k]);
        } else {
            assert((a + c)[k] == c[k - a.len()]);
        }
    }
    assert(l =~= r);
}

/// The captured groups of closure values of the mirror, one list after the
/// other, are the groups of their captured references.
pub proof fn lemma_cat(b: EmbedBody, cs: Seq<usize>)
    requires
        forall|k: int| 0 <= k < cs.len() ==> #[trigger] is_cv(b, cs[k] as nat),
    ensures
        cat_clos(embed_cgroups(b), embed_cs(cs)) == sarg_sets(embed_groups(b), embed_args(spec_cat_caps(b.clos@, cs))),
    decreases cs.len(),
{
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    lemma_doms(b);
    if cs.len() == 0 {
        assert(embed_cs(cs) =~= Seq::<CVar>::empty());
        assert(sarg_sets(g, embed_args(Seq::<(usize, bool)>::empty())) =~= Seq::<(ISet<Group>, bool)>::empty());
    } else {
        let init = cs.drop_last();
        assert forall|k: int| 0 <= k < init.len() implies #[trigger] is_cv(b, init[k] as nat) by {
            assert(init[k] == cs[k]);
        }
        lemma_cat(b, init);
        assert(embed_cs(cs).drop_last() =~= embed_cs(init));
        assert(embed_cs(cs).last() == cs.last() as nat);
        assert(is_cv(b, cs[cs.len() - 1] as nat));
        assert(cs.last() as nat as usize == cs.last());
        lemma_sarg_concat(g, spec_cat_caps(b.clos@, init), spec_caps(b.clos@, cs.last()));
    }
}

/// The groups that a B1 call of the mirror passes are the groups of the
/// arguments of the mirror instruction (`spec_eff_args`).
pub proof fn lemma_sgroups(b: EmbedBody, n: int)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
    ensures
        call_ssets(embed(b)[n].instr, embed_groups(b), embed_cgroups(b)) == sarg_sets(
            embed_groups(b),
            embed_args(spec_eff_args(b.nodes@[n].instr, b.clos@)),
        ),
{
    lemma_node(b, n);
    lemma_doms(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    let i = b.nodes@[n].instr;
    match i {
        EmbedInstr::Call { args } => {},
        EmbedInstr::CallRet { args, .. } => {},
        EmbedInstr::Nop => {
            assert(sarg_sets(g, Seq::<(Var, bool)>::empty()) =~= sarg_sets(g, embed_args(Seq::empty())));
        },
        EmbedInstr::Invoke { clo, args } => {
            assert(clo as nat as usize == clo);
            assert(is_cv(b, clo as nat));
            lemma_sarg_concat(g, args@, spec_caps(b.clos@, clo));
        },
        EmbedInstr::InvokeRet { clo, .. } => {
            assert(clo as nat as usize == clo);
            assert(is_cv(b, clo as nat));
            lemma_sarg_concat(g, Seq::empty(), spec_caps(b.clos@, clo));
            assert(Seq::<(usize, bool)>::empty() + spec_caps(b.clos@, clo) =~= spec_caps(b.clos@, clo));
            assert(embed_args(Seq::<(usize, bool)>::empty()) =~= Seq::<(Var, bool)>::empty());
        },
        EmbedInstr::CallClo { args, clos } => {
            assert forall|k: int| 0 <= k < clos@.len() implies #[trigger] is_cv(b, clos@[k] as nat) by {
                assert(spec_is_clo(b.clos@, clos@[k]));
                assert(clos@[k] < b.groups@.len());
            }
            lemma_cat(b, clos@);
            lemma_sarg_concat(g, args@, spec_cat_caps(b.clos@, clos@));
        },
        _ => {
            assert(sarg_sets(g, embed_args(Seq::<(usize, bool)>::empty())) =~= Seq::<(ISet<Group>, bool)>::empty());
        },
    }
}

/// The captured references of closure values of the mirror are
/// references.
pub proof fn lemma_cat_refs(b: EmbedBody, cs: Seq<usize>)
    requires
        spec_clos_shape(b),
    ensures
        forall|k: int| 0 <= k < spec_cat_caps(b.clos@, cs).len() ==> #[trigger] is_ref(b, spec_cat_caps(b.clos@, cs)[k].0 as nat),
    decreases cs.len(),
{
    if cs.len() > 0 {
        let init = cs.drop_last();
        lemma_cat_refs(b, init);
        let a = spec_cat_caps(b.clos@, init);
        let c = spec_caps(b.clos@, cs.last());
        assert forall|k: int| 0 <= k < (a + c).len() implies #[trigger] is_ref(b, (a + c)[k].0 as nat) by {
            if k < a.len() {
                assert((a + c)[k] == a[k]);
            } else {
                assert((a + c)[k] == c[k - a.len()]);
                assert(b.clos@[cs.last() as int]->0@[k - a.len()].0 < b.clos@.len());
            }
        }
    }
}

/// The arguments that an instruction of the mirror passes are references.
pub proof fn lemma_eff_refs(b: EmbedBody, n: int)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
    ensures
        forall|k: int| 0 <= k < spec_eff_args(b.nodes@[n].instr, b.clos@).len() ==> #[trigger] is_ref(
            b,
            spec_eff_args(b.nodes@[n].instr, b.clos@)[k].0 as nat,
        ),
{
    lemma_node(b, n);
    let i = b.nodes@[n].instr;
    let e = spec_eff_args(i, b.clos@);
    match i {
        EmbedInstr::Call { args } => {
            assert forall|k: int| 0 <= k < e.len() implies #[trigger] is_ref(b, e[k].0 as nat) by {
                assert(args@[k].0 < b.groups@.len());
                assert(!spec_is_clo(b.clos@, args@[k].0));
            }
        },
        EmbedInstr::CallRet { args, .. } => {
            assert forall|k: int| 0 <= k < e.len() implies #[trigger] is_ref(b, e[k].0 as nat) by {
                assert(args@[k].0 < b.groups@.len());
                assert(!spec_is_clo(b.clos@, args@[k].0));
            }
        },
        EmbedInstr::Invoke { clo, args } => {
            let c = spec_caps(b.clos@, clo);
            assert forall|k: int| 0 <= k < e.len() implies #[trigger] is_ref(b, e[k].0 as nat) by {
                if k < args@.len() {
                    assert(e[k] == args@[k]);
                    assert(args@[k].0 < b.groups@.len());
                    assert(!spec_is_clo(b.clos@, args@[k].0));
                } else {
                    assert(e[k] == c[k - args@.len()]);
                    assert(b.clos@[clo as int]->0@[k - args@.len()].0 < b.clos@.len());
                }
            }
        },
        EmbedInstr::InvokeRet { clo, .. } => {
            assert forall|k: int| 0 <= k < e.len() implies #[trigger] is_ref(b, e[k].0 as nat) by {
                assert(b.clos@[clo as int]->0@[k].0 < b.clos@.len());
            }
        },
        EmbedInstr::CallClo { args, clos } => {
            let c = spec_cat_caps(b.clos@, clos@);
            lemma_cat_refs(b, clos@);
            assert forall|k: int| 0 <= k < e.len() implies #[trigger] is_ref(b, e[k].0 as nat) by {
                if k < args@.len() {
                    assert(e[k] == args@[k]);
                    assert(args@[k].0 < b.groups@.len());
                    assert(!spec_is_clo(b.clos@, args@[k].0));
                } else {
                    assert(e[k] == c[k - args@.len()]);
                }
            }
        },
        _ => {},
    }
}

/// The B1 reference of a mirror reference `own`.
pub open spec fn own_nat(own: Option<usize>) -> Option<Var> {
    match own {
        Some(v) => Some(v as nat),
        None => None,
    }
}

/// The explicit argument variables of the B1 instruction at node `n` are
/// the explicit arguments of the mirror instruction.
pub proof fn lemma_call_vars(b: EmbedBody, n: int)
    requires
        0 <= n < b.nodes@.len(),
        !(b.nodes@[n].instr is Free),
    ensures
        call_vars(embed(b)[n].instr).len() == spec_explicit(b.nodes@[n].instr),
        spec_explicit(b.nodes@[n].instr) <= spec_eff_args(b.nodes@[n].instr, b.clos@).len(),
        forall|k: int| 0 <= k < spec_explicit(b.nodes@[n].instr) ==> #[trigger] call_vars(embed(b)[n].instr)[k]
            == spec_eff_args(b.nodes@[n].instr, b.clos@)[k].0 as nat,
{
    let i = b.nodes@[n].instr;
    let e = spec_eff_args(i, b.clos@);
    match i {
        EmbedInstr::Invoke { clo, args } => {
            assert forall|k: int| 0 <= k < args@.len() implies e[k] == args@[k] by {}
        },
        EmbedInstr::CallClo { args, clos } => {
            assert forall|k: int| 0 <= k < args@.len() implies e[k] == args@[k] by {}
        },
        _ => {},
    }
}

/// A B1 invalidation of a group `q` that the mirror group `p` of the
/// reference `own` stands for is an invalidation of the mirror.
pub proof fn lemma_inv_group(b: EmbedBody, n: int, own: Option<usize>, p: EmbedGroup, q: Group)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        den(p, q),
        grp_invalidated_at_m(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), own_nat(own), q),
    ensures
        spec_inv_group(b.nodes@[n].instr, b.groups@, b.clos@, own, p),
{
    lemma_node(b, n);
    lemma_doms(b);
    let i = b.nodes@[n].instr;
    let g = embed_groups(b);
    lemma_den_fits(p.root, p.path@, p.wild, q);
    if let EmbedInstr::Free { x } = i {
        assert(p.root as nat == x as nat);
    } else {
        lemma_sgroups(b, n);
        lemma_eff_refs(b, n);
        lemma_call_vars(b, n);
        let e = spec_eff_args(i, b.clos@);
        let gs = sarg_sets(g, embed_args(e));
        let vs = call_vars(embed(b)[n].instr);
        assert(gs_invalidates_m(gs, vs, own_nat(own), q));
        let (k, m) = choose|k: int, m: Group|
            #![trigger gs[k], grp_invalidates(m, q)]
            0 <= k < gs.len() && gs[k].1 && !is_own(vs, own_nat(own), k) && gs[k].0.contains(m) && grp_invalidates(
                m,
                q,
            );
        assert(is_ref(b, e[k].0 as nat));
        assert(e[k].0 as nat as int == e[k].0 as int);
        let ga = b.groups@[e[k].0 as int]@;
        assert(gs[k].0 == embed_gset(ga));
        lemma_gset(ga);
        let a = choose|a: int| 0 <= a < ga.len() && #[trigger] den(ga[a], m);
        lemma_den_fits(ga[a].root, ga[a].path@, ga[a].wild, m);
        lemma_grp_invalidates(m, q);
        lemma_below_den(ga[a], p.root, p.path@, p.wild, m, q);
        assert(spec_below(ga[a], p));
        assert(spec_set_below(ga, p));
        assert(spec_eff_args(i, b.clos@)[k].1);
        assert(!spec_is_own(i, b.clos@, own, k)) by {
            if spec_is_own(i, b.clos@, own, k) {
                assert(vs[k] == e[k].0 as nat);
                assert(is_own(vs, own_nat(own), k));
            }
        }
    }
}

/// A B1 invalidation of a set of groups of the mirror is an invalidation
/// of the mirror.
pub proof fn lemma_inv_set(b: EmbedBody, n: int, own: Option<usize>, s: Seq<EmbedGroup>)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        set_invalidated_at(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), own_nat(own), embed_gset(s)),
    ensures
        spec_inv_set(b.nodes@[n].instr, b.groups@, b.clos@, own, s),
{
    lemma_gset(s);
    let p = choose|p: Group|
        #[trigger] embed_gset(s).contains(p) && grp_invalidated_at_m(
            embed(b)[n].instr,
            embed_groups(b),
            embed_cgroups(b),
            own_nat(own),
            p,
        );
    let q = choose|q: int| 0 <= q < s.len() && #[trigger] den(s[q], p);
    lemma_inv_group(b, n, own, s[q], p);
}

/// A B1 invalidation of a reference of the mirror is a checker fact.
pub proof fn lemma_gen(b: EmbedBody, n: int, v: Var)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        is_ref(b, v),
        invalidated_at_m(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), v),
    ensures
        b.nodes@[n].gen@.contains(v as usize),
{
    lemma_node(b, n);
    lemma_doms(b);
    assert(own_nat(Some(v as usize)) == Some(v));
    lemma_inv_set(b, n, Some(v as usize), b.groups@[v as int]@);
    assert(v as usize as int == v as int);
    assert(e_invalidates(b.nodes@[n].instr, b.groups@, b.clos@, v as usize));
}

/// A B1 invalidation of a closure value of the mirror is a checker fact.
pub proof fn lemma_cgen(b: EmbedBody, n: int, c: CVar)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        is_cv(b, c),
        cinvalidated_at_m(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), c),
    ensures
        b.nodes@[n].gen@.contains(c as usize),
{
    lemma_node(b, n);
    lemma_doms(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    let caps = spec_caps(b.clos@, c as usize);
    let j = choose|j: int| 0 <= j < cg[c].len() && #[trigger] set_invalidated_at(embed(b)[n].instr, g, cg, None, cg[c][j].0);
    assert(b.clos@[c as int]->0@[j].0 < b.clos@.len() && !spec_is_clo(b.clos@, b.clos@[c as int]->0@[j].0));
    assert(caps[j] == b.clos@[c as int]->0@[j]);
    assert(is_ref(b, caps[j].0 as nat));
    assert(caps[j].0 as nat as int == caps[j].0 as int);
    assert(cg[c][j].0 == embed_gset(b.groups@[caps[j].0 as int]@));
    assert(own_nat(None) == None::<Var>);
    lemma_inv_set(b, n, None, b.groups@[caps[j].0 as int]@);
    assert(spec_inv_set(b.nodes@[n].instr, b.groups@, b.clos@, None, b.groups@[spec_caps(b.clos@, c as usize)[j].0 as int]@));
    assert(e_invalidates(b.nodes@[n].instr, b.groups@, b.clos@, c as usize));
}

/// The fixpoint of a B1 analysis of `v` whose `gen` nodes are checker
/// facts and whose `kill` nodes are the bindings of the mirror is inside
/// the fixpoint of the checker facts of the mirror, or `v` is unbound
/// there. A checker kill of `v` at a node that does not bind it (an end)
/// stops the checker fixpoint, but `unb` holds from that node on.
pub proof fn lemma_embed_lfp_g(
    b: EmbedBody,
    unb: spec_fn(int, int) -> bool,
    v: Var,
    gen: Seq<bool>,
    kill: Seq<bool>,
    n: int,
)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        v < b.groups@.len(),
        gen.len() == b.nodes@.len(),
        kill.len() == b.nodes@.len(),
        forall|p: int| 0 <= p < b.nodes@.len() && #[trigger] gen[p] ==> b.nodes@[p].gen@.contains(v as usize),
        forall|p: int| 0 <= p < b.nodes@.len() ==> #[trigger] kill[p] == e_binds(b.nodes@[p].instr, v as usize),
        spec_in_lfp(cfg_succ(embed(b)), gen, kill, n),
    ensures
        spec_in_lfp(cfg_succ(embed(b)), mirror_gen(b, v), mirror_kill(b, v), n) || unb(v as int, n),
{
    let cfg = embed(b);
    let succ = cfg_succ(cfg);
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    if !unb(v as int, n) {
        assert forall|s: Set<int>| #[trigger] spec_closed(succ, mirror_gen(b, v), mirror_kill(b, v), s) implies s.contains(
            n,
        ) by {
            let all = Seq::new(nn as nat, |q: int| q);
            all.to_set_ensures();
            let s2 = s.remove(0).union(all.to_set().filter(|q: int| unb(v as int, q)));
            assert forall|q: int| 0 <= q < nn && unb(v as int, q) implies #[trigger] s2.contains(q) by {
                assert(all[q] == q);
            }
            assert forall|p: int, q: int|
                0 <= p < gen.len() && gen[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s2.contains(
                q,
            ) by {
                assert(b.nodes@[p].gen@.contains(v as usize));
                assert(mirror_gen(b, v)[p]);
                assert(s.contains(q));
                let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
                assert(spec_node_shape(b.nodes@[p], nn as nat, nv as nat));
                assert(b.nodes@[p].succs@[j] as int == q);
                assert(q != 0);
            }
            assert forall|p: int, q: int|
                0 <= p < kill.len() && s2.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q)
                    implies s2.contains(q) by {
                assert(spec_facts_ok(b.nodes@[p], b.groups@, b.clos@));
                assert(v as usize as nat == v);
                assert((v as usize) as int == v as int);
                let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
                assert(spec_node_shape(b.nodes@[p], nn as nat, nv as nat));
                assert(b.nodes@[p].succs@[j] as int == q);
                assert(q < nn);
                assert(q != 0);
                assert(!e_binds(b.nodes@[p].instr, v as usize));
                if s.contains(p) && p != 0 && !mirror_kill(b, v)[p] {
                    assert(s.contains(q));
                } else {
                    if s.contains(p) && p != 0 {
                        assert(b.nodes@[p].kill@.contains(v as usize));
                        assert(spec_ends(b.nodes@[p], v as usize));
                        assert(unb(v as int, p));
                    } else {
                        assert(unb(v as int, p));
                    }
                    assert(unb(v as int, b.nodes@[p].succs@[j] as int));
                }
            }
            assert(spec_closed(succ, gen, kill, s2));
            assert(s2.contains(n));
            assert(s.contains(n));
        }
    }
}

/// The B1 fixpoint of a reference is inside the fixpoint of the checker
/// facts of the mirror, or the reference is unbound there.
pub proof fn lemma_embed_lfp(b: EmbedBody, unb: spec_fn(int, int) -> bool, v: Var, n: int)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        is_ref(b, v),
        lfp_m(embed(b), embed_groups(b), embed_cgroups(b), v, n),
    ensures
        spec_in_lfp(cfg_succ(embed(b)), mirror_gen(b, v), mirror_kill(b, v), n) || unb(v as int, n),
{
    let cfg = embed(b);
    let gen = gen_seq_m(cfg, embed_groups(b), embed_cgroups(b), v);
    let kill = kill_seq_c(cfg, v);
    assert forall|p: int| 0 <= p < b.nodes@.len() && #[trigger] gen[p] implies b.nodes@[p].gen@.contains(v as usize) by {
        lemma_gen(b, p, v);
    }
    assert forall|p: int| 0 <= p < b.nodes@.len() implies #[trigger] kill[p] == e_binds(b.nodes@[p].instr, v as usize) by {
        lemma_binds(b, p, v);
    }
    lemma_embed_lfp_g(b, unb, v, gen, kill, n);
}

/// The same for a closure value.
pub proof fn lemma_embed_clfp(b: EmbedBody, unb: spec_fn(int, int) -> bool, c: CVar, n: int)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        is_cv(b, c),
        clfp_m(embed(b), embed_groups(b), embed_cgroups(b), c, n),
    ensures
        spec_in_lfp(cfg_succ(embed(b)), mirror_gen(b, c), mirror_kill(b, c), n) || unb(c as int, n),
{
    let cfg = embed(b);
    let gen = cgen_seq_m(cfg, embed_groups(b), embed_cgroups(b), c);
    let kill = ckill_seq(cfg, c);
    assert forall|p: int| 0 <= p < b.nodes@.len() && #[trigger] gen[p] implies b.nodes@[p].gen@.contains(c as usize) by {
        lemma_cgen(b, p, c);
    }
    assert forall|p: int| 0 <= p < b.nodes@.len() implies #[trigger] kill[p] == e_binds(b.nodes@[p].instr, c as usize) by {
        lemma_binds(b, p, c);
    }
    lemma_embed_lfp_g(b, unb, c, gen, kill, n);
}

// ---------------------------------------------------------------------------
// The hypotheses of L2-multi as lemmas
// ---------------------------------------------------------------------------

/// The arguments of a call of the mirror have groups.
proof fn lemma_args_in(b: EmbedBody, args: Seq<(usize, bool)>)
    requires
        forall|k: int| 0 <= k < args.len() ==> #[trigger] args[k].0 < b.groups@.len(),
        spec_refs(b.clos@, args),
    ensures
        forall|k: int| 0 <= k < embed_args(args).len() ==> embed_groups(b).contains_key(
            #[trigger] embed_args(args)[k].0,
        ),
{
    lemma_doms(b);
    assert forall|k: int| 0 <= k < embed_args(args).len() implies embed_groups(b).contains_key(
        #[trigger] embed_args(args)[k].0,
    ) by {
        assert(args[k].0 < b.groups@.len());
        assert(!spec_is_clo(b.clos@, args[k].0));
        assert(args[k].0 as nat as usize == args[k].0);
    }
}

/// The set `gd` of the mirror covers the group with the root `root` and
/// the path `p`: then its B1 set has the B1 group.
proof fn lemma_has(gd: Seq<EmbedGroup>, root: usize, p: Seq<u32>)
    requires
        spec_has(gd, root, p, false),
    ensures
        embed_gset(gd).contains(Group { root: root as nat, path: embed_path(p) }),
{
    lemma_gset(gd);
    lemma_fits_path(p);
    let j = choose|j: int| 0 <= j < gd.len() && #[trigger] gd[j].root == root && spec_covers(gd[j], p, false);
    let q = Group { root: root as nat, path: embed_path(p) };
    if gd[j].wild {
        let dp = gd[j].path@;
        assert(embed_path(dp) =~= q.path.subrange(0, dp.len() as int)) by {
            assert forall|i: int| 0 <= i < dp.len() implies embed_path(dp)[i] == q.path.subrange(0, dp.len() as int)[i] by {
                assert(p.subrange(0, dp.len() as int)[i] == dp[i]);
            }
        }
    }
    assert(den(gd[j], q));
}

/// The B1 groups of the source set `gs`, each with the labels `tail`,
/// are in the B1 set of `gd` if the mirror check covers them
/// (`spec_all_in`).
proof fn lemma_all_in(gd: Seq<EmbedGroup>, gs: Seq<EmbedGroup>, tail: Seq<u32>)
    requires
        spec_all_in(gd, gs, tail),
    ensures
        ext_set(embed_gset(gs), embed_path(tail)).subset_of(embed_gset(gd)),
{
    lemma_gset(gd);
    lemma_gset(gs);
    let f = |h: Group| Group { root: h.root, path: h.path + embed_path(tail) };
    assert forall|q: Group| #[trigger] ext_set(embed_gset(gs), embed_path(tail)).contains(q) implies embed_gset(gd).contains(q) by {
        broadcast use vstd::iset::lemma_iset_new;
        let h = choose|h: Group| embed_gset(gs).contains(h) && q == f(h);
        let k = choose|k: int| 0 <= k < gs.len() && #[trigger] den(gs[k], h);
        assert(spec_has(gd, gs[k].root, spec_grow(gs[k], tail), gs[k].wild));
        let j = choose|j: int|
            0 <= j < gd.len() && #[trigger] gd[j].root == gs[k].root && spec_covers(gd[j], spec_grow(gs[k], tail), gs[k].wild);
        lemma_ext_den(gs[k], tail, h, gd[j]);
        assert(den(gd[j], q));
    }
}

/// `instr_groups_ok_m` at node `n`.
proof fn lemma_node_groups(b: EmbedBody, n: int)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
    ensures
        instr_groups_ok_m(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), embed_wide(b)),
{
    lemma_wide(b);
    lemma_node(b, n);
    lemma_doms(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    let i = b.nodes@[n].instr;
    match i {
        EmbedInstr::Borrow { dst, x } => {
            assert(dst as nat as usize == dst);
            lemma_has(b.groups@[dst as int]@, x, Seq::empty());
            assert(embed_path(Seq::<u32>::empty()) =~= Seq::<nat>::empty());
        },
        EmbedInstr::BorrowPath { dst, x, path } => {
            assert(dst as nat as usize == dst);
            assert(is_ref(b, dst as nat));
            lemma_has(b.groups@[dst as int]@, x, path@);
        },
        EmbedInstr::Child { dst, src, label } => {
            assert(dst as nat as usize == dst);
            assert(src as nat as usize == src);
            let gd = b.groups@[dst as int]@;
            let gs = b.groups@[src as int]@;
            lemma_all_in(gd, gs, seq![label]);
            assert(embed_path(seq![label]) =~= seq![label as nat]);
            assert forall|q: Group| #[trigger] child_set(g[src as nat], label as nat).contains(q) implies g[dst as nat].contains(q) by {
                broadcast use vstd::iset::lemma_iset_new;
                let h = choose|h: Group| g[src as nat].contains(h) && q == Group { root: h.root, path: h.path.push(label as nat) };
                assert(h.path.push(label as nat) =~= h.path + embed_path(seq![label]));
                assert(ext_set(embed_gset(gs), embed_path(seq![label])).contains(q));
            }
        },
        EmbedInstr::Copy { dst, src } => {
            assert(dst as nat as usize == dst);
            assert(src as nat as usize == src);
            let gd = b.groups@[dst as int]@;
            let gs = b.groups@[src as int]@;
            lemma_all_in(gd, gs, Seq::empty());
            assert(embed_path(Seq::<u32>::empty()) =~= Seq::<nat>::empty());
            assert forall|q: Group| #[trigger] g[src as nat].contains(q) implies g[dst as nat].contains(q) by {
                broadcast use vstd::iset::lemma_iset_new;
                assert(q.path + embed_path(Seq::<u32>::empty()) =~= q.path);
                assert(ext_set(embed_gset(gs), embed_path(Seq::<u32>::empty())).contains(q));
            }
        },
        EmbedInstr::Load { dst, src, held } => {
            assert(dst as nat as usize == dst);
            assert(src as nat as usize == src);
            assert(held as nat as usize == held);
            let gd = b.groups@[dst as int]@;
            let gh = b.groups@[held as int]@;
            lemma_all_in(gd, gh, Seq::empty());
            assert(embed_path(Seq::<u32>::empty()) =~= Seq::<nat>::empty());
            assert forall|q: Group| #[trigger] g[held as nat].contains(q) implies g[dst as nat].contains(q) by {
                broadcast use vstd::iset::lemma_iset_new;
                assert(q.path + embed_path(Seq::<u32>::empty()) =~= q.path);
                assert(ext_set(embed_gset(gh), embed_path(Seq::<u32>::empty())).contains(q));
            }
        },
        EmbedInstr::Read { src } => {
            assert(src as nat as usize == src);
        },
        EmbedInstr::Write { src } => {
            assert(src as nat as usize == src);
        },
        EmbedInstr::Call { args } => {
            lemma_args_in(b, args@);
        },
        EmbedInstr::CallRet { args, arg, up, path } => {
            lemma_args_in(b, args@);
            assert(is_call_ret(b, n));
            lemma_anchor_not_killed(b, args@, arg, up);
            let ea = embed_args(args@);
            assert(ea[arg as int].0 == args@[arg as int].0 as nat);
            assert(args@[arg as int].0 < b.groups@.len());
            assert(!spec_is_clo(b.clos@, args@[arg as int].0));
            assert(is_ref(b, args@[arg as int].0 as nat));
            assert(sarg_sets(g, ea)[arg as int].0 == embed_gset(b.groups@[args@[arg as int].0 as int]@));
        },
        EmbedInstr::InvokeRet { clo, arg, up, path } => {
            assert(clo as nat as usize == clo);
            assert(is_cv(b, clo as nat));
            assert(is_call_ret(b, n));
            let caps = spec_caps(b.clos@, clo);
            assert forall|k: int| 0 <= k < caps.len() implies #[trigger] caps[k].0 < b.groups@.len() && !spec_is_clo(
                b.clos@,
                caps[k].0,
            ) by {
                assert(b.clos@[clo as int]->0@[k].0 < b.clos@.len());
            }
            lemma_anchor_caps_not_killed(b, caps, arg, up);
            assert(!embed_wide(b).contains(clo as nat));
            let ea = embed_args(caps);
            assert(embed_args(Seq::<(usize, bool)>::empty()) =~= Seq::<(Var, bool)>::empty());
            assert(sarg_sets(g, Seq::<(Var, bool)>::empty()) + cg[clo as nat] =~= sarg_sets(g, ea));
            assert(arg_vars(Seq::<(Var, bool)>::empty()) =~= Seq::<Var>::empty());
            assert(ea[arg as int].0 == caps[arg as int].0 as nat);
            assert(is_ref(b, caps[arg as int].0 as nat));
            assert(sarg_sets(g, ea)[arg as int].0 == embed_gset(b.groups@[caps[arg as int].0 as int]@));
        },
        EmbedInstr::Ret { dst, call } => {
            assert(dst as nat as usize == dst);
            assert(is_ref(b, dst as nat));
            assert(is_call_ret(b, call as int));
            if let EmbedInstr::CallRet { args, arg, path, .. } = b.nodes@[call as int].instr {
                assert(spec_node_shape(b.nodes@[call as int], b.nodes@.len() as nat, b.groups@.len() as nat));
                let sa = b.groups@[args@[arg as int].0 as int]@;
                let gd = b.groups@[dst as int]@;
                assert(spec_result_ok(args@, arg, path@, b.groups@, gd));
                lemma_all_in(gd, sa, path@);
                assert(g[hid(call as int)] == ext_set(embed_gset(sa), embed_path(path@)));
            }
            if let EmbedInstr::InvokeRet { clo, arg, path, .. } = b.nodes@[call as int].instr {
                let caps = spec_caps(b.clos@, clo);
                let sa = b.groups@[caps[arg as int].0 as int]@;
                let gd = b.groups@[dst as int]@;
                assert(spec_result_ok(caps, arg, path@, b.groups@, gd));
                lemma_all_in(gd, sa, path@);
                assert(g[hid(call as int)] == ext_set(embed_gset(sa), embed_path(path@)));
            }
        },
        EmbedInstr::MkClosure { clo, caps } => {
            assert(clo as nat as usize == clo);
            assert(is_cv(b, clo as nat));
            assert forall|k: int| 0 <= k < caps@.len() implies !spec_is_clo(b.clos@, #[trigger] caps@[k].0) by {}
            lemma_args_in(b, caps@);
            lemma_cap_sub(b, spec_caps(b.clos@, clo), caps@, spec_is_wide(b.wide@, clo));
            assert(embed_wide(b).contains(clo as nat) == spec_is_wide(b.wide@, clo));
        },
        EmbedInstr::CopyClo { dst, src } => {
            assert(dst as nat as usize == dst);
            assert(src as nat as usize == src);
            assert(is_cv(b, dst as nat));
            assert(is_cv(b, src as nat));
            lemma_cap_sub(b, spec_caps(b.clos@, dst), spec_caps(b.clos@, src), spec_is_wide(b.wide@, dst));
            assert(embed_wide(b).contains(dst as nat) == spec_is_wide(b.wide@, dst));
            assert(embed_wide(b).contains(src as nat) == spec_is_wide(b.wide@, src));
        },
        EmbedInstr::JoinClo { dst, srcs } => {
            assert(dst as nat as usize == dst);
            assert(is_cv(b, dst as nat));
            let ecs = embed_cs(srcs@);
            assert forall|k: int| 0 <= k < srcs@.len() implies #[trigger] is_cv(b, srcs@[k] as nat) by {
                assert(srcs@[k] < b.groups@.len());
                assert(spec_is_clo(b.clos@, srcs@[k]));
                assert(srcs@[k] as nat as usize == srcs@[k]);
            }
            assert forall|k: int| 0 <= k < ecs.len() implies cg.contains_key(#[trigger] ecs[k]) by {
                assert(is_cv(b, srcs@[k] as nat));
            }
            lemma_cat(b, srcs@);
            lemma_cap_sub(b, spec_caps(b.clos@, dst), spec_cat_caps(b.clos@, srcs@), spec_is_wide(b.wide@, dst));
            assert(embed_wide(b).contains(dst as nat) == spec_is_wide(b.wide@, dst));
            assert forall|k: int| 0 <= k < ecs.len() implies embed_wide(b).contains(#[trigger] ecs[k]) == spec_is_wide(
                b.wide@,
                srcs@[k],
            ) by {
                assert(srcs@[k] as nat as usize == srcs@[k]);
            }
        },
        EmbedInstr::Invoke { clo, args } => {
            assert(clo as nat as usize == clo);
            lemma_args_in(b, args@);
        },
        EmbedInstr::CallClo { args, clos } => {
            lemma_args_in(b, args@);
            assert forall|k: int| 0 <= k < embed_cs(clos@).len() implies cg.contains_key(#[trigger] embed_cs(clos@)[k]) by {
                assert(clos@[k] < b.groups@.len());
                assert(spec_is_clo(b.clos@, clos@[k]));
                assert(clos@[k] as nat as usize == clos@[k]);
            }
        },
        _ => {},
    }
}

/// Each B1 group of a set of the mirror fits.
proof fn lemma_gset_fits(s: Seq<EmbedGroup>)
    ensures
        set_fits(embed_gset(s)),
{
    lemma_gset(s);
    assert forall|p: Group| #[trigger] embed_gset(s).contains(p) implies fits(p.path) by {
        let k = choose|k: int| 0 <= k < s.len() && #[trigger] den(s[k], p);
        lemma_den_fits(s[k].root, s[k].path@, s[k].wild, p);
    }
}

/// **`facts_ok_m` is a lemma.** If the check passes, the B1 CFG of the
/// mirror has the static group sets of the mirror, and the locals of each
/// node.
pub proof fn lemma_embed_facts_ok(b: EmbedBody, ss0: SState)
    requires
        spec_embed_ok(b),
        ss0.locals == live_set(b, 0),
    ensures
        facts_ok_m(embed(b), embed_groups(b), embed_cgroups(b), embed_wide(b)),
        locals_ok(embed(b), ss0, embed_ls(b)),
{
    lemma_doms(b);
    let cfg = embed(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    assert forall|n: int, j: int| 0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() implies #[trigger] cfg[n].succs[j]
        < cfg.len() by {
        assert(spec_node_shape(b.nodes@[n], nn as nat, nv as nat));
        assert(b.nodes@[n].succs@[j] < nn);
    }
    assert(cfg_wf(cfg));
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_groups_ok_m(cfg[n].instr, g, cg, embed_wide(b)) by {
        lemma_node_groups(b, n);
    }
    assert forall|v: Var| #[trigger] g.contains_key(v) implies set_fits(g[v]) by {
        if v < nv {
            lemma_gset_fits(b.groups@[v as int]@);
        } else {
            let c = v - usize::MAX - 1;
            assert(hid(c) == v);
            assert(is_call_ret(b, c));
            if let EmbedInstr::InvokeRet { clo, arg, path, .. } = b.nodes@[c].instr {
                let sa = b.groups@[spec_caps(b.clos@, clo)[arg as int].0 as int]@;
                lemma_gset_fits(sa);
                let f = |h: Group| Group { root: h.root, path: h.path + embed_path(path@) };
                assert forall|q: Group| #[trigger] g[v].contains(q) implies fits(q.path) by {
                    let h = choose|h: Group| embed_gset(sa).contains(h) && q == f(h);
                    assert(fits(h.path));
                    assert forall|k: int| 0 <= k < q.path.len() implies #[trigger] q.path[k] <= u32::MAX by {
                        if k < h.path.len() {
                            assert(q.path[k] == h.path[k]);
                        } else {
                            assert(q.path[k] == path@[k - h.path.len()] as nat);
                        }
                    }
                }
            }
            if let EmbedInstr::CallRet { args, arg, path, .. } = b.nodes@[c].instr {
                assert(spec_node_shape(b.nodes@[c], nn as nat, nv as nat));
                let sa = b.groups@[args@[arg as int].0 as int]@;
                lemma_gset_fits(sa);
                let f = |h: Group| Group { root: h.root, path: h.path + embed_path(path@) };
                assert forall|q: Group| #[trigger] g[v].contains(q) implies fits(q.path) by {
                    let h = choose|h: Group| embed_gset(sa).contains(h) && q == f(h);
                    assert(fits(h.path));
                    assert forall|k: int| 0 <= k < q.path.len() implies #[trigger] q.path[k] <= u32::MAX by {
                        if k < h.path.len() {
                            assert(q.path[k] == h.path[k]);
                        } else {
                            assert(q.path[k] == path@[k - h.path.len()] as nat);
                        }
                    }
                }
            }
        }
    }
    assert forall|c: CVar| #[trigger] cg.contains_key(c) implies all_fit_m(cg[c]) by {
        let caps = spec_caps(b.clos@, c as usize);
        assert forall|k: int| 0 <= k < cg[c].len() implies set_fits(#[trigger] cg[c][k].0) by {
            let x = caps[k].0;
            assert(b.clos@[c as int]->0@[k].0 < b.clos@.len() && !spec_is_clo(b.clos@, b.clos@[c as int]->0@[k].0));
            assert(x as nat as usize == x);
            assert(is_ref(b, x as nat));
            assert(cg[c][k].0 == g[x as nat]);
            lemma_gset_fits(b.groups@[x as int]@);
        }
    }
    let ls = embed_ls(b);
    assert(spec_locals_ok(b));
    assert(ls[0] == ss0.locals);
    assert forall|n: int, j: int|
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && #[trigger] cfg[n].succs[j] < cfg.len() implies ls[cfg[n].succs[j] as int]
            == next_locals(ls[n], cfg[n].instr) by {
        let m = b.nodes@[n].succs@[j] as int;
        assert(cfg[n].succs[j] as int == m);
        assert(spec_node_shape(b.nodes@[n], nn as nat, nv as nat));
        assert(0 <= m < nn);
        let i = b.nodes@[n].instr;
        lemma_live_set(b, n);
        lemma_live_set(b, m);
        assert(spec_instr_live_ok(i, b.live@[n]@, b.nl as nat));
        assert forall|x: Local| #[trigger] ls[m].contains(x) == next_locals(ls[n], cfg[n].instr).contains(x) by {
            assert(ls[m] == live_set(b, m));
            assert(ls[n] == live_set(b, n));
            if x < b.nl {
                assert(b.live@[m]@[x as int] == spec_next_live(i, b.live@[n]@, x as int));
            }
            match i {
                EmbedInstr::Alloc { x: y } => {
                    assert(cfg[n].instr == Instr::Alloc { x: y as nat });
                },
                EmbedInstr::Free { x: y } => {
                    assert(cfg[n].instr == Instr::Free { x: y as nat });
                },
                _ => {
                    assert(next_locals(ls[n], cfg[n].instr) == ls[n]);
                },
            }
        }
        assert(ls[m] =~= next_locals(ls[n], cfg[n].instr));
    }
    assert forall|n: int| 0 <= n < cfg.len() implies match #[trigger] cfg[n].instr {
        Instr::Borrow { x, .. } => ls[n].contains(x),
        Instr::BorrowPath { x, .. } => ls[n].contains(x),
        Instr::Free { x } => ls[n].contains(x),
        Instr::Alloc { x } => !ls[n].contains(x),
        _ => true,
    } by {
        lemma_live_set(b, n);
        assert(spec_instr_live_ok(b.nodes@[n].instr, b.live@[n]@, b.nl as nat));
    }
}

/// **`bound_before_use_m` and `cbound_before_use_m` are lemmas.** The
/// `unb` of the check gives them.
pub proof fn lemma_embed_bound(b: EmbedBody, unb: spec_fn(int, int) -> bool)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
    ensures
        bound_before_use_m(embed(b), embed_ms0(b), embed_groups(b), embed_unb(b, unb)),
        cbound_before_use_m(embed(b), embed_ms0(b), embed_cgroups(b), embed_cunb(b, unb)),
{
    lemma_doms(b);
    let cfg = embed(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    let u = embed_unb(b, unb);
    let cu = embed_cunb(b, unb);
    let nv = b.groups@.len();
    assert forall|v: Var| g.contains_key(v) && !(embed_ms0(b).vars.contains_key(v) && embed_ms0(b).vars[v].subset_of(g[v]))
        implies #[trigger] u(v, 0) by {
        if v <= usize::MAX {
            lemma_params(b, v);
            assert(v as usize as int == v as int);
            assert(!b.params@.contains(v as usize));
            assert(unb(v as int, 0));
        } else {
            lemma_ret_not_entry(b, 0, v - usize::MAX - 1);
        }
    }
    assert forall|c: CVar| cg.contains_key(c) && !(embed_ms0(b).clos.contains_key(c) && sub_seq_m(cg[c], embed_ms0(b).clos[c]))
        implies #[trigger] cu(c, 0) by {
        lemma_params(b, c);
        assert forall|k: int| #![trigger cg[c][k]] 0 <= k < cg[c].len() implies cg[c][k].0.subset_of(cg[c][k].0) by {}
        assert(c as usize as int == c as int);
        assert(!b.params@.contains(c as usize));
        assert(unb(c as int, 0));
    }
    assert forall|v: Var, n: int, j: int|
        #![trigger u(v, n), cfg[n].succs[j]]
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && u(v, n) && !binds(cfg[n].instr, v) implies u(
        v,
        cfg[n].succs[j] as int,
    ) by {
        let m = b.nodes@[n].succs@[j] as int;
        lemma_node(b, n);
        if v <= usize::MAX {
            assert((v as usize) as int == v as int);
            lemma_binds(b, n, v);
            assert(unb(v as int, n));
            assert(unb(v as int, m));
        } else {
            let c = v - usize::MAX - 1;
            if ret_of(b, m, c) {
                // The only edge into a `Ret` node comes from its call, and
                // the call binds the hidden variable.
                assert(spec_ret_node_ok(b, m));
                assert(n == c);
                assert(hid(c) == v);
                assert(binds(cfg[n].instr, v));
            }
        }
    }
    assert forall|c: CVar, n: int, j: int|
        #![trigger cu(c, n), cfg[n].succs[j]]
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && cu(c, n) && !cbinds(cfg[n].instr, c) implies cu(
        c,
        cfg[n].succs[j] as int,
    ) by {
        assert((c as usize) as int == c as int);
        lemma_binds(b, n, c);
        assert(unb(c as int, n));
        assert(unb(c as int, b.nodes@[n].succs@[j] as int));
    }
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses_c(cfg[n].instr, v) implies !u(v, n) by {
        lemma_uses_c(b, n, v);
        if v <= usize::MAX && unb(v as int, n) {
            assert((v as usize) as int == v as int);
            assert(!e_uses(b.nodes@[n].instr, v as usize));
        }
    }
    assert forall|n: int, c: CVar| 0 <= n < cfg.len() && #[trigger] cuses(cfg[n].instr, c) implies !cu(c, n) by {
        lemma_cuses(b, n, c);
        assert((c as usize) as int == c as int);
        if unb(c as int, n) {
            assert(!e_uses(b.nodes@[n].instr, c as usize));
        }
    }
}

/// A `Ret` node is not the entry: its call has an edge into it.
proof fn lemma_ret_not_entry(b: EmbedBody, n: int, c: int)
    requires
        spec_embed_ok(b),
        n == 0,
    ensures
        !ret_of(b, n, c),
{
    if ret_of(b, n, c) {
        assert(spec_ret_node_ok(b, n));
        let call = b.nodes@[n].instr->Ret_call as int;
        assert(spec_node_shape(b.nodes@[call], b.nodes@.len() as nat, b.groups@.len() as nat));
        let j = choose|j: int| 0 <= j < b.nodes@[call].succs@.len() && b.nodes@[call].succs@[j] == n as usize;
    }
}

/// **`ret_ok` is a lemma.** The check of a `CallRet` (`spec_anchor_ok`)
/// gives `ret_ok_m` of B1m on the static group sets: no possible group of
/// a mutable argument that is not the argument itself kills a possible
/// anchor group.
pub proof fn lemma_anchor_not_killed(b: EmbedBody, args: Seq<(usize, bool)>, arg: usize, up: usize)
    requires
        b.groups@.len() <= usize::MAX,
        arg < args.len(),
        forall|k: int| 0 <= k < args.len() ==> #[trigger] args[k].0 < b.groups@.len(),
        spec_refs(b.clos@, args),
        spec_anchor_ok(args, arg, up, b.groups@),
    ensures
        ret_ok_m(
            sarg_sets(embed_groups(b), embed_args(args)),
            arg_vars(embed_args(args)),
            Some(Ret { dst: 0, arg: arg as nat, path: Seq::empty(), up: up as nat }),
        ),
{
    lemma_doms(b);
    let g = embed_groups(b);
    let ea = embed_args(args);
    let gs = sarg_sets(g, ea);
    let vs = arg_vars(ea);
    let r = Ret { dst: 0, arg: arg as nat, path: Seq::empty(), up: up as nat };
    assert forall|k: int| 0 <= k < args.len() implies #[trigger] gs[k].0 == embed_gset(b.groups@[args[k].0 as int]@) by {
        assert(!spec_is_clo(b.clos@, args[k].0));
        assert(args[k].0 as nat as usize == args[k].0);
        assert(is_ref(b, args[k].0 as nat));
    }
    let sa = b.groups@[args[arg as int].0 as int]@;
    let s = gs[arg as int].0;
    assert(s == embed_gset(sa));
    lemma_gset(sa);
    assert forall|h: Group| #[trigger] s.contains(h) implies up as nat <= h.path.len() by {
        let q = choose|q: int| 0 <= q < sa.len() && #[trigger] den(sa[q], h);
        assert(spec_anchor_one(args, up, b.groups@, sa[q], args[arg as int].0));
        lemma_anchor_den(sa[q], up, h);
    }
    assert(ret_own(vs, r) == Some(args[arg as int].0 as nat));
    if killed_mo(gs, vs, ret_own(vs, r), anchor_set(s, up as nat)) {
        let (k, m, a) = choose|k: int, m: Group, a: Group|
            #![trigger gs[k], strict_child(a, m)]
            0 <= k < gs.len() && gs[k].1 && !is_own(vs, ret_own(vs, r), k) && gs[k].0.contains(m) && anchor_set(
                s,
                up as nat,
            ).contains(a) && strict_child(a, m);
        broadcast use vstd::iset::lemma_iset_new;
        let h = choose|h: Group| s.contains(h) && a == anchor_group(h, up as nat);
        let q = choose|q: int| 0 <= q < sa.len() && #[trigger] den(sa[q], h);
        let sk = b.groups@[args[k].0 as int]@;
        lemma_gset(sk);
        let x = choose|x: int| 0 <= x < sk.len() && #[trigger] den(sk[x], m);
        assert(args[k].1);
        assert(args[k].0 != args[arg as int].0) by {
            assert(vs[k] == args[k].0 as nat);
        }
        assert(spec_anchor_one(args, up, b.groups@, sa[q], args[arg as int].0));
        lemma_anchor_den(sa[q], up, h);
        let sub = sa[q].path@.subrange(0, sa[q].path@.len() - up);
        lemma_below_den(sk[x], sa[q].root, sub, sa[q].wild, m, a);
        assert(spec_set_below_at(sk, sa[q].root, sub, sa[q].wild));
    }
}

/// **`ret_ok` of a run is a lemma.** The check of an `InvokeRet`
/// (`spec_anchor_caps`) gives `ret_ok_m` of B1m on the static captured
/// sets: no possible group of a mutable captured reference kills a
/// possible anchor group. A run has no explicit argument, so no argument is
/// the reference of the result itself.
pub proof fn lemma_anchor_caps_not_killed(b: EmbedBody, caps: Seq<(usize, bool)>, arg: usize, up: usize)
    requires
        b.groups@.len() <= usize::MAX,
        forall|k: int| 0 <= k < caps.len() ==> #[trigger] caps[k].0 < b.groups@.len() && !spec_is_clo(b.clos@, caps[k].0),
        spec_anchor_caps(caps, arg, up, b.groups@),
    ensures
        ret_ok_m(
            sarg_sets(embed_groups(b), embed_args(caps)),
            Seq::<Var>::empty(),
            Some(Ret { dst: 0, arg: arg as nat, path: Seq::empty(), up: up as nat }),
        ),
{
    lemma_doms(b);
    let g = embed_groups(b);
    let ea = embed_args(caps);
    let gs = sarg_sets(g, ea);
    let vs = Seq::<Var>::empty();
    let r = Ret { dst: 0, arg: arg as nat, path: Seq::empty(), up: up as nat };
    assert forall|k: int| 0 <= k < caps.len() implies #[trigger] gs[k].0 == embed_gset(b.groups@[caps[k].0 as int]@) by {
        assert(caps[k].0 as nat as usize == caps[k].0);
        assert(is_ref(b, caps[k].0 as nat));
    }
    let sa = b.groups@[caps[arg as int].0 as int]@;
    let s = gs[arg as int].0;
    assert(s == embed_gset(sa));
    lemma_gset(sa);
    assert forall|h: Group| #[trigger] s.contains(h) implies up as nat <= h.path.len() by {
        let q = choose|q: int| 0 <= q < sa.len() && #[trigger] den(sa[q], h);
        assert(spec_anchor_cap_one(caps, up, b.groups@, sa[q]));
        lemma_anchor_den(sa[q], up, h);
    }
    assert(ret_own(vs, r) == None::<Var>);
    if killed_mo(gs, vs, ret_own(vs, r), anchor_set(s, up as nat)) {
        let (k, m, a) = choose|k: int, m: Group, a: Group|
            #![trigger gs[k], strict_child(a, m)]
            0 <= k < gs.len() && gs[k].1 && !is_own(vs, ret_own(vs, r), k) && gs[k].0.contains(m) && anchor_set(
                s,
                up as nat,
            ).contains(a) && strict_child(a, m);
        broadcast use vstd::iset::lemma_iset_new;
        let h = choose|h: Group| s.contains(h) && a == anchor_group(h, up as nat);
        let q = choose|q: int| 0 <= q < sa.len() && #[trigger] den(sa[q], h);
        let sk = b.groups@[caps[k].0 as int]@;
        lemma_gset(sk);
        let x = choose|x: int| 0 <= x < sk.len() && #[trigger] den(sk[x], m);
        assert(caps[k].1);
        assert(spec_anchor_cap_one(caps, up, b.groups@, sa[q]));
        lemma_anchor_den(sa[q], up, h);
        let sub = sa[q].path@.subrange(0, sa[q].path@.len() - up);
        lemma_below_den(sk[x], sa[q].root, sub, sa[q].wild, m, a);
        assert(spec_set_below_at(sk, sa[q].root, sub, sa[q].wild));
    }
}

/// **`no_gen_kill` is a lemma** for each variable of the mirror. Only a
/// `Call`, a `CallRet`, an `Invoke`, a `CallClo` and a `Free` invalidate,
/// and they bind no variable of the mirror. (A `CallRet` binds its hidden
/// variable and can invalidate it: the fixpoint of `gen` minus `kill`
/// covers that.)
pub proof fn lemma_embed_no_gen_kill(b: EmbedBody, v: Var)
    requires
        v <= usize::MAX,
    ensures
        forall|n: int|
            0 <= n < embed(b).len() ==> !(#[trigger] invalidated_at_m(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), v)
                && binds(embed(b)[n].instr, v)),
{
    assert forall|n: int| 0 <= n < embed(b).len() implies !(#[trigger] invalidated_at_m(
        embed(b)[n].instr,
        embed_groups(b),
        embed_cgroups(b),
        v,
    ) && binds(embed(b)[n].instr, v)) by {
        assert(hid(n) != v);
        if invalidated_at_m(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), v) {
            let p = choose|p: Group| #[trigger] embed_groups(b)[v].contains(p) && grp_invalidated_at_m(
                embed(b)[n].instr,
                embed_groups(b),
                embed_cgroups(b),
                Some(v),
                p,
            );
        }
    }
}

/// The hidden variable of a call is valid at each `Ret` node of the call:
/// no node of the fixpoint of `gen` minus `kill` goes into it.
proof fn lemma_hid_not_in_lfp(b: EmbedBody, c: int, r: int)
    requires
        spec_embed_ok(b),
        ret_of(b, r, c),
    ensures
        !lfp_m(embed(b), embed_groups(b), embed_cgroups(b), hid(c), r),
{
    let cfg = embed(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    let v = hid(c);
    let succ = cfg_succ(cfg);
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    let gen = gen_seq_m(cfg, g, cg, v);
    let kill = kill_seq_c(cfg, v);
    let s = vstd::set_lib::set_int_range(0, nn as int).filter(|q: int| !ret_of(b, q, c));
    vstd::set_lib::lemma_int_range(0, nn as int);
    assert(spec_ret_node_ok(b, r));
    assert(is_call_ret(b, c));
    assert(binds(cfg[c].instr, v));
    assert forall|p: int, q: int| 0 <= p < gen.len() && gen[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s.contains(q) by {
        let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
        assert(spec_node_shape(b.nodes@[p], nn as nat, nv as nat));
        assert(b.nodes@[p].succs@[j] as int == q);
        if ret_of(b, q, c) {
            assert(spec_ret_node_ok(b, q));
            assert(p == c);
        }
    }
    assert forall|p: int, q: int|
        0 <= p < kill.len() && s.contains(p) && !kill[p] && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s.contains(q) by {
        let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
        assert(spec_node_shape(b.nodes@[p], nn as nat, nv as nat));
        assert(b.nodes@[p].succs@[j] as int == q);
        if ret_of(b, q, c) {
            assert(spec_ret_node_ok(b, q));
            assert(p == c);
        }
    }
    assert(spec_closed(succ, gen, kill, s));
    assert(!s.contains(r));
}

/// **W0301 of the checker gives W0301 of B1.** If the checker accepts the
/// facts of the mirror, no node of the B1 CFG uses a reference or a
/// closure value in its B1 fixpoint.
pub proof fn lemma_embed_w0301(b: EmbedBody, unb: spec_fn(int, int) -> bool)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        mirror_accepts(b),
    ensures
        w0301_ok_m(embed(b), embed_groups(b), embed_cgroups(b)),
{
    let cfg = embed(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses_c(cfg[n].instr, v) implies !lfp_m(cfg, g, cg, v, n) by {
        lemma_uses_c(b, n, v);
        lemma_node(b, n);
        if v <= usize::MAX {
            assert(b.nodes@[n].uses@.contains(v as usize));
            if lfp_m(cfg, g, cg, v, n) {
                lemma_embed_lfp(b, unb, v, n);
                assert(v as usize as nat == v);
                assert((v as usize) as int == v as int);
                if unb(v as int, n) {
                    assert(!e_uses(b.nodes@[n].instr, v as usize));
                }
            }
        } else {
            let c = v - usize::MAX - 1;
            assert(hid(c) == v);
            lemma_hid_not_in_lfp(b, c, n);
        }
    }
    assert forall|n: int, c: CVar| 0 <= n < cfg.len() && #[trigger] cuses(cfg[n].instr, c) implies !clfp_m(cfg, g, cg, c, n) by {
        lemma_cuses(b, n, c);
        lemma_node(b, n);
        assert(b.nodes@[n].uses@.contains(c as usize));
        if clfp_m(cfg, g, cg, c, n) {
            lemma_embed_clfp(b, unb, c, n);
            assert(c as usize as nat == c);
            assert((c as usize) as int == c as int);
            if unb(c as int, n) {
                assert(!e_uses(b.nodes@[n].instr, c as usize));
            }
        }
    }
}

/// **L2-IR with closure values and sets of groups.** If the embedding
/// check passes and the checker accepts the facts of the mirror, no run of
/// the B1 CFG of the mirror has UB. The run starts in a state with a B1
/// state `ss0` that selects the start state of the mirror: the locals of
/// the entry, and each parameter in one of its groups (a place of the
/// caller). The mirror can have calls that return a reference, also in the
/// `in` form (the call invalidates the argument, and the anchor of the
/// result survives): `ret_ok_m` is a lemma (`lemma_anchor_not_killed`).
pub proof fn thm_ir_w0301_no_ub(
    b: EmbedBody,
    unb: spec_fn(int, int) -> bool,
    ss0: SState,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        mirror_accepts(b),
        inv(trace[0], ss0),
        sel(ss0, embed_ms0(b)),
        is_cfg_trace(embed(b), path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
{
    lemma_embed_facts_ok(b, ss0);
    lemma_embed_bound(b, unb);
    lemma_embed_w0301(b, unb);
    thm_w0301_no_ub_m(
        embed(b),
        ss0,
        embed_ms0(b),
        embed_ls(b),
        embed_groups(b),
        embed_cgroups(b),
        embed_unb(b, unb),
        embed_cunb(b, unb),
        embed_wide(b),
        path,
        trace,
    );
}

} // verus!
