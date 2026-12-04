//! # L2-IR. The embedding of the reference facts of an IR body
//!
//! Track P stage P4, part 1 (`docs/plan/p4-l2ir.md`, `docs/ir.md` 9.1),
//! with closure values (stage P8, L2-clo). The verified check
//! `embed_errors` (`crates/weft-verified/src/ir_embed.rs`) works on a mirror
//! of the reference fragment of a body: one instruction for each fact node,
//! and the facts of the checker at the node. This file maps the mirror to a
//! B1 CFG (`embed`) and proves:
//!
//! * `lemma_embed_facts_ok`: if the check passes, `facts_ok_c` holds on the
//!   B1 CFG of the mirror, with the groups of the mirror and the captured
//!   groups of its closure values.
//! * `lemma_embed_bound`: the `unb` of the check gives `bound_before_use_c`
//!   for the references and `cbound_before_use` for the closure values.
//! * `lemma_embed_no_gen_kill`: no node both invalidates and rebinds a
//!   reference. The two-node call gives it: a `Call` binds nothing.
//! * `lemma_embed_lfp` and `lemma_embed_clfp`: the B1 fixpoint of a
//!   reference or of a closure value is inside the fixpoint of the checker
//!   facts of the mirror, or the variable is unbound there. The checker
//!   facts can have more invalidations and fewer kills than the
//!   instructions, and a kill of an old version (an end) where `unb` holds.
//! * `thm_ir_w0301_no_ub`: if the check passes and the checker accepts the
//!   facts of the mirror (no use in its fixpoint), no run of the B1 CFG of
//!   the mirror has UB.
//!
//! Thus the hypotheses of L2-clo (`thm_w0301_no_ub_c`) are lemmas for each
//! body whose mirror passes the check. `ret_ok` holds because each call of
//! the mirror has no result (the two-node call).

use vstd::prelude::*;
use crate::ir_embed::{
    EmbedBody, EmbedGroup, EmbedInstr, spec_embed_ok, spec_bound_ok, spec_node_shape, spec_group_ok,
    spec_facts_ok, spec_below, spec_ends, spec_locals_ok, spec_next_live, spec_instr_live_ok, spec_is_clo,
    spec_caps, spec_cat_caps, spec_eff_args, spec_inv_group, spec_kinds_ok, spec_clos_shape, spec_refs,
    spec_instr_vars_ok,
};
use crate::ir_embed::spec_binds as e_binds;
use crate::ir_embed::spec_uses as e_uses;
use crate::ir_embed::spec_invalidates as e_invalidates;
use crate::dataflow::{spec_in_lfp, spec_closed};
use crate::model::{Instr, SState, Group, Var, CVar, Local, DState, ub, strict_child, cat_clos};
use crate::cfg::{Cfg, Node, is_cfg_trace};
use crate::soundness::inv;
use crate::dataflow_link::{
    no_gen_kill, binds, uses, invalidated_at, cfg_succ, cfg_wf, instr_groups_ok, fits, arg_uses,
    lemma_grp_invalidates, grp_invalidates, locals_ok, next_locals, sarg_groups,
};
use crate::clo_link::{
    CGroups, facts_ok_c, instr_groups_ok_c, all_fit, w0301_ok_c, bound_before_use_c, cbound_before_use, uses_c,
    cuses, cbinds, clo_arg, invalidated_at_c, cinvalidated_at, grp_invalidated_at, gs_invalidates, call_sgroups,
    lfp_c, clfp, gen_seq_c, kill_seq_c, cgen_seq, ckill_seq, thm_w0301_no_ub_c,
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

/// The B1 instruction of a mirror instruction (`ir §9.1`). A `Call`, an
/// `Invoke` and a `CallClo` have no result: the `Ret` node of the IR call is
/// a `Copy` or a `Child` of its own (the two-node call). A `Nop` is a call
/// with no arguments. An `Invoke` is not one-shot.
pub open spec fn embed_instr(i: EmbedInstr) -> Instr {
    match i {
        EmbedInstr::Borrow { dst, x } => Instr::Borrow { dst: dst as nat, x: x as nat },
        EmbedInstr::Child { dst, src, label } => Instr::Child { dst: dst as nat, src: src as nat, label: label as nat },
        EmbedInstr::Copy { dst, src } => Instr::Copy { dst: dst as nat, src: src as nat },
        EmbedInstr::Read { src } => Instr::Read { src: src as nat, field: 0 },
        EmbedInstr::Write { src } => Instr::Write { src: src as nat, field: 0, val: 0 },
        EmbedInstr::Call { args } => Instr::Call { args: embed_args(args@), ret: None },
        EmbedInstr::Nop => Instr::Call { args: Seq::empty(), ret: None },
        EmbedInstr::Alloc { x } => Instr::Alloc { x: x as nat },
        EmbedInstr::Free { x } => Instr::Free { x: x as nat },
        EmbedInstr::MkClosure { clo, caps } => Instr::MkClosure { clo: clo as nat, caps: embed_args(caps@) },
        EmbedInstr::CopyClo { dst, src } => Instr::CopyClo { cdst: dst as nat, csrc: src as nat },
        EmbedInstr::Invoke { clo, args } => Instr::Invoke { clo: clo as nat, args: embed_args(args@), ret: None, once: false },
        EmbedInstr::CallClo { args, clos } => Instr::CallClo { args: embed_args(args@), clos: embed_cs(clos@), ret: None },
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
        |n: int| Node { instr: embed_instr(b.nodes@[n].instr), succs: embed_succs(b.nodes@[n].succs@) },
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

/// The static groups of the references of the mirror.
pub open spec fn embed_groups(b: EmbedBody) -> Map<Var, Group> {
    Map::new(var_dom(b).filter(|v: Var| is_ref(b, v)), |v: Var| embed_group(b.groups@[v as int]))
}

/// The static captured groups of the closure values of the mirror: the
/// groups of their captured references, with the `is_mut` flags.
pub open spec fn embed_cgroups(b: EmbedBody) -> CGroups {
    Map::new(
        var_dom(b).filter(|c: CVar| is_cv(b, c)),
        |c: CVar| sarg_groups(embed_groups(b), embed_args(spec_caps(b.clos@, c as usize))),
    )
}

/// The domains of the two maps.
pub proof fn lemma_doms(b: EmbedBody)
    ensures
        forall|v: Var| #[trigger] embed_groups(b).contains_key(v) <==> is_ref(b, v),
        forall|v: Var| #[trigger] embed_groups(b).contains_key(v) ==> embed_groups(b)[v] == embed_group(b.groups@[v as int]),
        forall|c: CVar| #[trigger] embed_cgroups(b).contains_key(c) <==> is_cv(b, c),
        forall|c: CVar| #[trigger] embed_cgroups(b).contains_key(c) ==> embed_cgroups(b)[c] == sarg_groups(
            embed_groups(b),
            embed_args(spec_caps(b.clos@, c as usize)),
        ),
{
    lemma_var_dom(b);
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
/// parameter with its group (a place of the caller), and each closure value
/// parameter with its captured groups.
pub open spec fn embed_ss0(b: EmbedBody) -> SState {
    SState {
        locals: live_set(b, 0),
        vars: Map::new(embed_params(b).filter(|v: Var| is_ref(b, v)), |v: Var| embed_group(b.groups@[v as int])),
        clos: Map::new(embed_params(b).filter(|c: CVar| is_cv(b, c)), |c: CVar| embed_cgroups(b)[c]),
    }
}

/// A variable is a parameter of the mirror exactly when the start state
/// holds it.
pub proof fn lemma_params(b: EmbedBody, v: Var)
    requires
        v <= usize::MAX,
    ensures
        embed_ss0(b).vars.contains_key(v) <==> (b.params@.contains(v as usize) && is_ref(b, v)),
        embed_ss0(b).vars.contains_key(v) ==> embed_ss0(b).vars[v] == embed_group(b.groups@[v as int]),
        embed_ss0(b).clos.contains_key(v) <==> (b.params@.contains(v as usize) && is_cv(b, v)),
        embed_ss0(b).clos.contains_key(v) ==> embed_ss0(b).clos[v] == embed_cgroups(b)[v],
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

/// `unb` of the check for the references of the mirror.
pub open spec fn embed_unb(b: EmbedBody, unb: spec_fn(int, int) -> bool) -> spec_fn(Var, int) -> bool {
    |v: Var, n: int| is_ref(b, v) && unb(v as int, n)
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
        spec_kinds_ok(b.nodes@[n].instr, b.clos@),
        spec_clos_shape(b),
        embed(b)[n].instr == embed_instr(b.nodes@[n].instr),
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
        is_ref(b, v),
        e_uses(b.nodes@[n].instr, v as usize),
{
    lemma_node(b, n);
    let i = b.nodes@[n].instr;
    match i {
        EmbedInstr::Call { args } => {
            lemma_args_refs(b, args@, v);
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
            assert(spec_caps(b.clos@, clo) == caps@);
            assert(b.clos@[clo as int]->0@[k] == caps@[k]);
            assert(caps@[k].0 < b.clos@.len() && !spec_is_clo(b.clos@, caps@[k].0));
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

/// Rule 3 on the embedded groups is `spec_below` on the groups of the
/// mirror.
pub proof fn lemma_below(m: EmbedGroup, p: EmbedGroup)
    ensures
        grp_invalidates(embed_group(m), embed_group(p)) == spec_below(m, p),
{
    let em = embed_group(m);
    let ep = embed_group(p);
    assert(fits(em.path));
    assert(fits(ep.path));
    lemma_grp_invalidates(em, ep);
    if strict_child(ep, em) {
        assert(p.path@.subrange(0, m.path@.len() as int) =~= m.path@) by {
            assert forall|k: int| 0 <= k < m.path@.len() implies p.path@[k] == m.path@[k] by {
                assert(ep.path.subrange(0, em.path.len() as int)[k] == em.path[k]);
            }
        }
    }
    if spec_below(m, p) {
        assert(ep.path.subrange(0, em.path.len() as int) =~= em.path) by {
            assert forall|k: int| 0 <= k < em.path.len() implies ep.path.subrange(0, em.path.len() as int)[k]
                == em.path[k] by {
                assert(p.path@.subrange(0, m.path@.len() as int)[k] == m.path@[k]);
            }
        }
    }
}

/// `embed_args` and `sarg_groups` keep a concatenation.
pub proof fn lemma_sarg_concat(g: Map<Var, Group>, a: Seq<(usize, bool)>, c: Seq<(usize, bool)>)
    ensures
        sarg_groups(g, embed_args(a + c)) == sarg_groups(g, embed_args(a)) + sarg_groups(g, embed_args(c)),
{
    let l = sarg_groups(g, embed_args(a + c));
    let r = sarg_groups(g, embed_args(a)) + sarg_groups(g, embed_args(c));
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
        cat_clos(embed_cgroups(b), embed_cs(cs)) == sarg_groups(embed_groups(b), embed_args(spec_cat_caps(b.clos@, cs))),
    decreases cs.len(),
{
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    lemma_doms(b);
    if cs.len() == 0 {
        assert(embed_cs(cs) =~= Seq::<CVar>::empty());
        assert(sarg_groups(g, embed_args(Seq::<(usize, bool)>::empty())) =~= Seq::<(Group, bool)>::empty());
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
        call_sgroups(embed(b)[n].instr, embed_groups(b), embed_cgroups(b)) == sarg_groups(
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
        EmbedInstr::Nop => {
            assert(sarg_groups(g, Seq::<(Var, bool)>::empty()) =~= sarg_groups(g, embed_args(Seq::empty())));
        },
        EmbedInstr::Invoke { clo, args } => {
            assert(clo as nat as usize == clo);
            assert(is_cv(b, clo as nat));
            lemma_sarg_concat(g, args@, spec_caps(b.clos@, clo));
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
            assert(sarg_groups(g, embed_args(Seq::<(usize, bool)>::empty())) =~= Seq::<(Group, bool)>::empty());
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

/// A B1 invalidation of a group is an invalidation of the mirror.
pub proof fn lemma_inv_group(b: EmbedBody, n: int, p: EmbedGroup)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        grp_invalidated_at(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), embed_group(p)),
    ensures
        spec_inv_group(b.nodes@[n].instr, b.groups@, b.clos@, p),
{
    lemma_node(b, n);
    lemma_doms(b);
    let i = b.nodes@[n].instr;
    let g = embed_groups(b);
    if let EmbedInstr::Free { x } = i {
        assert(p.root as nat == x as nat);
    } else {
        lemma_sgroups(b, n);
        lemma_eff_refs(b, n);
        let e = spec_eff_args(i, b.clos@);
        let gs = sarg_groups(g, embed_args(e));
        assert(gs_invalidates(gs, embed_group(p)));
        let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] grp_invalidates(gs[k].0, embed_group(p));
        assert(is_ref(b, e[k].0 as nat));
        assert(e[k].0 as nat as int == e[k].0 as int);
        assert(gs[k].0 == embed_group(b.groups@[e[k].0 as int]));
        lemma_below(b.groups@[e[k].0 as int], p);
        assert(spec_below(b.groups@[e[k].0 as int], p));
    }
}

/// A B1 invalidation of a reference of the mirror is a checker fact.
pub proof fn lemma_gen(b: EmbedBody, n: int, v: Var)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        is_ref(b, v),
        invalidated_at_c(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), v),
    ensures
        b.nodes@[n].gen@.contains(v as usize),
{
    lemma_node(b, n);
    lemma_doms(b);
    lemma_inv_group(b, n, b.groups@[v as int]);
    assert(v as usize as int == v as int);
    assert(e_invalidates(b.nodes@[n].instr, b.groups@, b.clos@, v as usize));
}

/// A B1 invalidation of a closure value of the mirror is a checker fact.
pub proof fn lemma_cgen(b: EmbedBody, n: int, c: CVar)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        is_cv(b, c),
        cinvalidated_at(embed(b)[n].instr, embed_groups(b), embed_cgroups(b), c),
    ensures
        b.nodes@[n].gen@.contains(c as usize),
{
    lemma_node(b, n);
    lemma_doms(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    let caps = spec_caps(b.clos@, c as usize);
    let j = choose|j: int| 0 <= j < cg[c].len() && #[trigger] grp_invalidated_at(embed(b)[n].instr, g, cg, cg[c][j].0);
    assert(b.clos@[c as int]->0@[j].0 < b.clos@.len() && !spec_is_clo(b.clos@, b.clos@[c as int]->0@[j].0));
    assert(caps[j] == b.clos@[c as int]->0@[j]);
    assert(is_ref(b, caps[j].0 as nat));
    assert(caps[j].0 as nat as int == caps[j].0 as int);
    assert(cg[c][j].0 == embed_group(b.groups@[caps[j].0 as int]));
    lemma_inv_group(b, n, b.groups@[caps[j].0 as int]);
    assert(spec_inv_group(b.nodes@[n].instr, b.groups@, b.clos@, b.groups@[spec_caps(b.clos@, c as usize)[j].0 as int]));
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
        lfp_c(embed(b), embed_groups(b), embed_cgroups(b), v, n),
    ensures
        spec_in_lfp(cfg_succ(embed(b)), mirror_gen(b, v), mirror_kill(b, v), n) || unb(v as int, n),
{
    let cfg = embed(b);
    let gen = gen_seq_c(cfg, embed_groups(b), embed_cgroups(b), v);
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
        clfp(embed(b), embed_groups(b), embed_cgroups(b), c, n),
    ensures
        spec_in_lfp(cfg_succ(embed(b)), mirror_gen(b, c), mirror_kill(b, c), n) || unb(c as int, n),
{
    let cfg = embed(b);
    let gen = cgen_seq(cfg, embed_groups(b), embed_cgroups(b), c);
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
// The hypotheses of L2-clo as lemmas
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

/// `instr_groups_ok_c` at node `n`.
proof fn lemma_node_groups(b: EmbedBody, n: int)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
    ensures
        instr_groups_ok_c(embed(b)[n].instr, embed_groups(b), embed_cgroups(b)),
{
    lemma_node(b, n);
    lemma_doms(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    let i = b.nodes@[n].instr;
    match i {
        EmbedInstr::Borrow { dst, x } => {
            assert(dst as nat as usize == dst);
            assert(embed_group(b.groups@[dst as int]).path =~= Seq::<nat>::empty());
        },
        EmbedInstr::Child { dst, src, label } => {
            assert(dst as nat as usize == dst);
            assert(src as nat as usize == src);
            let gs = embed_group(b.groups@[src as int]);
            assert(embed_group(b.groups@[dst as int]).path =~= gs.path.push(label as nat));
        },
        EmbedInstr::Copy { dst, src } => {
            assert(dst as nat as usize == dst);
            assert(src as nat as usize == src);
            assert(embed_group(b.groups@[dst as int]).path =~= embed_group(b.groups@[src as int]).path);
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
        EmbedInstr::MkClosure { clo, caps } => {
            assert(clo as nat as usize == clo);
            assert(spec_caps(b.clos@, clo) == caps@);
            assert forall|k: int| 0 <= k < caps@.len() implies !spec_is_clo(b.clos@, #[trigger] caps@[k].0) by {
                assert(b.clos@[clo as int]->0@[k] == caps@[k]);
            }
            lemma_args_in(b, caps@);
        },
        EmbedInstr::CopyClo { dst, src } => {
            assert(dst as nat as usize == dst);
            assert(src as nat as usize == src);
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

/// **`facts_ok_c` is a lemma.** If the check passes, the B1 CFG of the
/// mirror has the static groups of the mirror.
pub proof fn lemma_embed_facts_ok(b: EmbedBody)
    requires
        spec_embed_ok(b),
    ensures
        facts_ok_c(embed(b), embed_groups(b), embed_cgroups(b)),
        locals_ok(embed(b), embed_ss0(b), embed_ls(b)),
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
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_groups_ok_c(cfg[n].instr, g, cg) by {
        lemma_node_groups(b, n);
    }
    assert forall|v: Var| #[trigger] g.contains_key(v) implies fits(g[v].path) by {
        let p = b.groups@[v as int].path@;
        assert forall|k: int| 0 <= k < g[v].path.len() implies #[trigger] g[v].path[k] <= u32::MAX by {
            assert(g[v].path[k] == p[k] as nat);
        }
    }
    assert forall|c: CVar| #[trigger] cg.contains_key(c) implies all_fit(cg[c]) by {
        let caps = spec_caps(b.clos@, c as usize);
        assert forall|k: int| 0 <= k < cg[c].len() implies fits(#[trigger] cg[c][k].0.path) by {
            let x = caps[k].0;
            let p = b.groups@[x as int].path@;
            assert(cg[c][k].0 == g[x as nat]);
            assert forall|q: int| 0 <= q < g[x as nat].path.len() implies #[trigger] g[x as nat].path[q] <= u32::MAX by {
                if g.contains_key(x as nat) {
                    assert(g[x as nat].path[q] == p[q] as nat);
                }
            }
            assert(b.clos@[c as int]->0@[k].0 < b.clos@.len() && !spec_is_clo(b.clos@, b.clos@[c as int]->0@[k].0));
            assert(x as nat as usize == x);
            assert(g.contains_key(x as nat));
        }
    }
    let ls = embed_ls(b);
    assert(spec_locals_ok(b));
    assert(ls[0] == embed_ss0(b).locals);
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
        Instr::Free { x } => ls[n].contains(x),
        Instr::Alloc { x } => !ls[n].contains(x),
        _ => true,
    } by {
        lemma_live_set(b, n);
        assert(spec_instr_live_ok(b.nodes@[n].instr, b.live@[n]@, b.nl as nat));
    }
}

/// **`bound_before_use_c` and `cbound_before_use` are lemmas.** The `unb`
/// of the check gives them.
pub proof fn lemma_embed_bound(b: EmbedBody, unb: spec_fn(int, int) -> bool)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
    ensures
        bound_before_use_c(embed(b), embed_ss0(b), embed_groups(b), embed_unb(b, unb)),
        cbound_before_use(embed(b), embed_ss0(b), embed_cgroups(b), embed_cunb(b, unb)),
{
    lemma_doms(b);
    let cfg = embed(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    let u = embed_unb(b, unb);
    let cu = embed_cunb(b, unb);
    let nv = b.groups@.len();
    assert forall|v: Var| g.contains_key(v) && !(embed_ss0(b).vars.contains_key(v) && embed_ss0(b).vars[v] == g[v])
        implies #[trigger] u(v, 0) by {
        lemma_params(b, v);
        assert(v as usize as int == v as int);
        assert(!b.params@.contains(v as usize));
        assert(unb(v as int, 0));
    }
    assert forall|c: CVar| cg.contains_key(c) && !(embed_ss0(b).clos.contains_key(c) && embed_ss0(b).clos[c] == cg[c])
        implies #[trigger] cu(c, 0) by {
        lemma_params(b, c);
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
        assert((v as usize) as int == v as int);
        lemma_binds(b, n, v);
        assert(unb(v as int, n));
        assert(unb(v as int, b.nodes@[n].succs@[j] as int));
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
        assert((v as usize) as int == v as int);
        if unb(v as int, n) {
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

/// **`no_gen_kill` is a lemma.** Only a call invalidates, and a `Call` of
/// the mirror binds nothing.
pub proof fn lemma_embed_no_gen_kill(b: EmbedBody, v: Var)
    ensures
        no_gen_kill(embed(b), embed_groups(b), v),
{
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
        w0301_ok_c(embed(b), embed_groups(b), embed_cgroups(b)),
{
    let cfg = embed(b);
    let g = embed_groups(b);
    let cg = embed_cgroups(b);
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses_c(cfg[n].instr, v) implies !lfp_c(cfg, g, cg, v, n) by {
        lemma_uses_c(b, n, v);
        lemma_node(b, n);
        assert(b.nodes@[n].uses@.contains(v as usize));
        if lfp_c(cfg, g, cg, v, n) {
            lemma_embed_lfp(b, unb, v, n);
            assert(v as usize as nat == v);
            assert((v as usize) as int == v as int);
            if unb(v as int, n) {
                assert(!e_uses(b.nodes@[n].instr, v as usize));
            }
        }
    }
    assert forall|n: int, c: CVar| 0 <= n < cfg.len() && #[trigger] cuses(cfg[n].instr, c) implies !clfp(cfg, g, cg, c, n) by {
        lemma_cuses(b, n, c);
        lemma_node(b, n);
        assert(b.nodes@[n].uses@.contains(c as usize));
        if clfp(cfg, g, cg, c, n) {
            lemma_embed_clfp(b, unb, c, n);
            assert(c as usize as nat == c);
            assert((c as usize) as int == c as int);
            if unb(c as int, n) {
                assert(!e_uses(b.nodes@[n].instr, c as usize));
            }
        }
    }
}

/// **L2-IR with closure values.** If the embedding check passes and the
/// checker accepts the facts of the mirror, no run of the B1 CFG of the
/// mirror has UB.
pub proof fn thm_ir_w0301_no_ub(
    b: EmbedBody,
    unb: spec_fn(int, int) -> bool,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        mirror_accepts(b),
        inv(trace[0], embed_ss0(b)),
        is_cfg_trace(embed(b), path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
{
    lemma_embed_facts_ok(b);
    lemma_embed_bound(b, unb);
    lemma_embed_w0301(b, unb);
    thm_w0301_no_ub_c(
        embed(b),
        embed_ss0(b),
        embed_ls(b),
        embed_groups(b),
        embed_cgroups(b),
        embed_unb(b, unb),
        embed_cunb(b, unb),
        path,
        trace,
    );
}

} // verus!
