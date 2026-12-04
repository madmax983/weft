//! # L2-IR. The embedding of the reference facts of an IR body
//!
//! Track P stage P4, part 1 (`docs/plan/p4-l2ir.md`, `docs/ir.md` 9.1). The
//! verified check `embed_errors` (`crates/weft-verified/src/ir_embed.rs`)
//! works on a mirror of the reference fragment of a body: one instruction
//! for each fact node, and the facts of the checker at the node. This file
//! maps the mirror to a B1 CFG (`embed`) and proves:
//!
//! * `lemma_embed_facts_ok`: if the check passes, `facts_ok` holds on the
//!   B1 CFG of the mirror, with the groups of the mirror.
//! * `lemma_embed_bound`: the `unb` of the check gives `bound_before_use`.
//! * `lemma_embed_no_gen_kill`: no node both invalidates and rebinds a
//!   variable of the mirror. The two-node call gives it: a `Call` binds
//!   nothing, and a `CallRet` binds only a hidden variable.
//! * `lemma_embed_lfp`: the B1 fixpoint of a variable is inside the fixpoint
//!   of the checker facts of the mirror, or the variable is unbound there.
//!   The checker facts can have more invalidations and fewer kills than the
//!   instructions, and a kill of an old version (an end) where `unb` holds.
//! * `thm_ir_w0301_no_ub`: if the check passes and the checker accepts the
//!   facts of the mirror (no use in its fixpoint), no run of the B1 CFG of
//!   the mirror has UB.
//!
//! Thus the hypotheses `facts_ok`, `bound_before_use` and `no_gen_kill` of
//! L2 are lemmas for each body whose mirror passes the check.
//!
//! A call that returns a reference is a `CallRet` (the `Main` node) and a
//! `Ret` node. The B1 call puts its result into a hidden variable `hid(n)`,
//! and the `Ret` node copies it into the destination. `ret_ok` is a lemma
//! (`lemma_anchor_not_killed`): the check needs the anchor group of the
//! result to survive the call. With the `in` form (ADR 0005) the call can
//! kill the argument itself. The call both invalidates and binds its hidden
//! variable, so the theorem uses the fixpoint of `gen` minus `kill`
//! (`lfp_e`, `thm_w0301_no_ub_e`).

use vstd::prelude::*;
use crate::ir_embed::{
    EmbedBody, EmbedGroup, EmbedInstr, spec_embed_ok, spec_bound_ok, spec_node_shape, spec_group_ok,
    spec_facts_ok, spec_below, spec_ends, spec_locals_ok, spec_next_live, spec_instr_live_ok,
    spec_ret_node_ok, spec_result_ok, spec_below_at, spec_anchor_ok, spec_accepts,
    spec_succ_view, spec_gen_of, spec_kill_of,
};
use crate::ir_embed::spec_binds as e_binds;
use crate::ir_embed::spec_uses as e_uses;
use crate::ir_embed::spec_invalidates as e_invalidates;
use crate::dataflow::{spec_in_lfp, spec_closed};
use crate::model::{Instr, SState, Group, Var, Local, Label, DState, Ret, ub, strict_child, killed, anchor_group};
use crate::cfg::{Cfg, Node, is_cfg_trace};
use crate::soundness::inv;
use crate::dataflow_link::{
    facts_ok, bound_before_use, w0301_ok, no_gen_kill, binds, uses, invalidated_at, call_invalidates,
    grp_invalidates, lfp, cfg_succ, gen_seq, kill_seq, cfg_wf, instr_groups_ok, fits, arg_uses,
    lemma_grp_invalidates, thm_w0301_no_ub, facts_ok_l, instr_groups_ok_l, locals_ok, next_locals, thm_w0301_no_ub_l,
    lfp_e, w0301_e_ok, gen_eff_seq, sarg_groups, lemma_lfp_contains_eff, thm_w0301_no_ub_e,
};

verus! {

// ---------------------------------------------------------------------------
// The embedding
// ---------------------------------------------------------------------------

/// The arguments of a call as B1 arguments.
pub open spec fn embed_args(args: Seq<(usize, bool)>) -> Seq<(Var, bool)> {
    Seq::new(args.len(), |k: int| (args[k].0 as nat, args[k].1))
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
/// `Call` has no result. A `CallRet` is a call whose result goes to the
/// hidden variable `hid(n)`, and its `Ret` node copies that variable into
/// the destination (the two-node call). A `Nop` is a call with no
/// arguments.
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
        EmbedInstr::BorrowPath { dst, x, path } => Instr::BorrowPath {
            dst: dst as nat,
            x: x as nat,
            path: embed_path(path@),
        },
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

/// Node `n` is the `Main` node of a call with a result.
pub open spec fn is_call_ret(b: EmbedBody, n: int) -> bool {
    0 <= n < b.nodes@.len() && b.nodes@[n].instr is CallRet
}

/// The group of the result of the call at node `n`: the group of the
/// argument, then the path.
pub open spec fn ret_group(b: EmbedBody, n: int) -> Group {
    match b.nodes@[n].instr {
        EmbedInstr::CallRet { args, arg, path, .. } => {
            let ga = embed_group(b.groups@[args@[arg as int].0 as int]);
            Group { root: ga.root, path: ga.path + embed_path(path@) }
        },
        _ => Group { root: 0, path: Seq::empty() },
    }
}

/// The hidden variables of the calls with a result.
pub open spec fn hid_dom(b: EmbedBody) -> Set<Var> {
    Seq::new(b.nodes@.len(), |n: int| hid(n)).to_set().filter(|v: Var| v > usize::MAX && is_call_ret(b, v - usize::MAX - 1))
}

/// The static groups of the mirror, and of the hidden variable of each call
/// with a result.
pub open spec fn embed_groups(b: EmbedBody) -> Map<Var, Group> {
    Map::new(
        var_dom(b).union(hid_dom(b)),
        |v: Var| if v < b.groups@.len() { embed_group(b.groups@[v as int]) } else { ret_group(b, v - usize::MAX - 1) },
    )
}

/// The domain and the groups of `embed_groups`.
pub proof fn lemma_groups(b: EmbedBody)
    requires
        b.groups@.len() <= usize::MAX,
    ensures
        forall|v: Var| #[trigger] embed_groups(b).contains_key(v) <==> v < b.groups@.len() || (v > usize::MAX
            && is_call_ret(b, v - usize::MAX - 1)),
        forall|v: Var| v < b.groups@.len() ==> #[trigger] embed_groups(b)[v] == embed_group(b.groups@[v as int]),
        forall|n: int| #[trigger] is_call_ret(b, n) ==> embed_groups(b).contains_key(hid(n)) && embed_groups(b)[hid(n)]
            == ret_group(b, n),
{
    lemma_var_dom(b);
    let hs = Seq::new(b.nodes@.len(), |n: int| hid(n));
    hs.to_set_ensures();
    assert forall|v: Var| #[trigger] hid_dom(b).contains(v) <==> (v > usize::MAX && is_call_ret(b, v - usize::MAX - 1)) by {
        if v > usize::MAX && is_call_ret(b, v - usize::MAX - 1) {
            assert(hs[v - usize::MAX - 1] == v);
        }
    }
    assert forall|n: int| #[trigger] is_call_ret(b, n) implies embed_groups(b).contains_key(hid(n)) && embed_groups(b)[hid(n)]
        == ret_group(b, n) by {
        assert(hid(n) - usize::MAX - 1 == n);
        assert(hid_dom(b).contains(hid(n)));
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

/// The reference parameters of the mirror.
pub open spec fn embed_params(b: EmbedBody) -> Set<Var> {
    Seq::new(b.params@.len(), |k: int| b.params@[k] as nat).to_set()
}

/// The start state of the checker: the locals of the entry, and each reference
/// parameter with its group (a place of the caller).
pub open spec fn embed_ss0(b: EmbedBody) -> SState {
    SState {
        locals: live_set(b, 0),
        vars: Map::new(embed_params(b), |v: Var| embed_group(b.groups@[v as int])),
        clos: Map::empty(),
    }
}

/// A variable is a parameter of the mirror exactly when the start state
/// holds it.
pub proof fn lemma_params(b: EmbedBody, v: Var)
    requires
        v <= usize::MAX,
    ensures
        embed_ss0(b).vars.contains_key(v) <==> b.params@.contains(v as usize),
        embed_ss0(b).vars.contains_key(v) ==> embed_ss0(b).vars[v] == embed_group(b.groups@[v as int]),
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

/// `unb` of the check as a B1 predicate: false for a variable that the
/// mirror does not have. A hidden variable `hid(c)` can be unbound at each
/// node, but not at a `Ret` node of the call at node `c`: the only edge
/// into it comes from the call, and the call binds `hid(c)`.
pub open spec fn embed_unb(b: EmbedBody, unb: spec_fn(int, int) -> bool) -> spec_fn(Var, int) -> bool {
    |v: Var, n: int|
        if v <= usize::MAX {
            v < b.groups@.len() && unb(v as int, n)
        } else {
            !ret_of(b, n, v - usize::MAX - 1)
        }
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
/// has UB.
pub proof fn thm_ir_w0301_no_ub_checked(
    b: EmbedBody,
    unb: spec_fn(int, int) -> bool,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        spec_accepts(b),
        inv(trace[0], embed_ss0(b)),
        is_cfg_trace(embed(b), path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], embed(b)[path[k] as int].instr),
{
    lemma_accepts(b);
    thm_ir_w0301_no_ub(b, unb, path, trace);
}

// ---------------------------------------------------------------------------
// The facts of the embedding
// ---------------------------------------------------------------------------

/// The B1 binding of a variable of the mirror is the binding of the
/// mirror. A `CallRet` binds only its hidden variable.
pub proof fn lemma_binds(i: EmbedInstr, n: int, v: usize)
    requires
        0 <= n,
    ensures
        binds(embed_instr(i, n), v as nat) == e_binds(i, v),
{
}

/// The arguments of a call use the same variables in B1.
proof fn lemma_arg_uses(args: Seq<(usize, bool)>, v: usize)
    ensures
        arg_uses(embed_args(args), v as nat) == exists|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v,
{
    let ea = embed_args(args);
    if exists|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v {
        let k = choose|k: int| 0 <= k < args.len() && #[trigger] args[k].0 == v;
        assert(ea[k].0 == v as nat);
    }
    if arg_uses(ea, v as nat) {
        let k = choose|k: int| 0 <= k < ea.len() && #[trigger] ea[k].0 == v as nat;
        assert(args[k].0 == v);
    }
}

/// The B1 use of a variable of the mirror is the use of the mirror. A `Ret`
/// uses only a hidden variable.
pub proof fn lemma_uses(i: EmbedInstr, n: int, v: usize)
    requires
        0 <= n,
    ensures
        uses(embed_instr(i, n), v as nat) == e_uses(i, v),
{
    match i {
        EmbedInstr::Call { args } => {
            lemma_arg_uses(args@, v);
        },
        EmbedInstr::CallRet { args, .. } => {
            lemma_arg_uses(args@, v);
        },
        EmbedInstr::Ret { call, .. } => {
            assert(hid(call as int) != v as nat);
        },
        _ => {},
    }
}

/// A use of a variable of the B1 CFG is a use of a variable of the mirror,
/// or the use of the hidden variable of the call at a `Ret` node.
pub proof fn lemma_uses_in_range(b: EmbedBody, n: int, v: Var)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        uses(embed(b)[n].instr, v),
    ensures
        v <= usize::MAX ==> v < b.groups@.len() && e_uses(b.nodes@[n].instr, v as usize),
        v > usize::MAX ==> ret_of(b, n, v - usize::MAX - 1),
{
    let i = b.nodes@[n].instr;
    assert(spec_node_shape(b.nodes@[n], b.nodes@.len() as nat, b.groups@.len() as nat));
    match i {
        EmbedInstr::Call { args } => {
            let ea = embed_args(args@);
            let k = choose|k: int| 0 <= k < ea.len() && #[trigger] ea[k].0 == v;
            assert(args@[k].0 < b.groups@.len());
        },
        EmbedInstr::CallRet { args, .. } => {
            let ea = embed_args(args@);
            let k = choose|k: int| 0 <= k < ea.len() && #[trigger] ea[k].0 == v;
            assert(args@[k].0 < b.groups@.len());
        },
        _ => {},
    }
    if v <= usize::MAX {
        lemma_uses(i, n, v as usize);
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

/// A B1 invalidation of a variable of the mirror is a checker fact.
pub proof fn lemma_gen(b: EmbedBody, n: int, v: Var)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        v < b.groups@.len(),
        invalidated_at(embed(b)[n].instr, embed_groups(b), v),
    ensures
        b.nodes@[n].gen@.contains(v as usize),
{
    lemma_groups(b);
    let i = b.nodes@[n].instr;
    let g = embed_groups(b);
    assert(spec_node_shape(b.nodes@[n], b.nodes@.len() as nat, b.groups@.len() as nat));
    assert(spec_facts_ok(b.nodes@[n], b.groups@));
    if let EmbedInstr::CallRet { args, .. } = i {
        let ea = embed_args(args@);
        let k = choose|k: int| 0 <= k < ea.len() && ea[k].1 && #[trigger] grp_invalidates(g[ea[k].0], g[v]);
        assert(args@[k].0 < b.groups@.len());
        lemma_below(b.groups@[args@[k].0 as int], b.groups@[v as int]);
        assert(spec_below(b.groups@[args@[k].0 as int], b.groups@[v as int]));
        assert(v as usize as int == v as int);
        assert(args@[k].1 == ea[k].1);
        assert(spec_below(b.groups@[args@[k].0 as int], b.groups@[(v as usize) as int]));
        assert(e_invalidates(i, b.groups@, v as usize));
    }
    if let EmbedInstr::Call { args } = i {
        let ea = embed_args(args@);
        let k = choose|k: int| 0 <= k < ea.len() && ea[k].1 && #[trigger] grp_invalidates(g[ea[k].0], g[v]);
        assert(args@[k].0 < b.groups@.len());
        lemma_below(b.groups@[args@[k].0 as int], b.groups@[v as int]);
        assert(spec_below(b.groups@[args@[k].0 as int], b.groups@[v as int]));
        assert(v as usize as int == v as int);
        assert(args@[k].1 == ea[k].1);
        assert(spec_below(b.groups@[args@[k].0 as int], b.groups@[(v as usize) as int]));
        assert(e_invalidates(i, b.groups@, v as usize));
    }
    if let EmbedInstr::Free { x } = i {
        assert(g[v].root == x as nat);
        assert(b.groups@[v as int].root == x);
        assert(v as usize as int == v as int);
        assert(e_invalidates(i, b.groups@, v as usize));
    }
}

/// The B1 fixpoint of `v` is inside the fixpoint of the checker facts of
/// the mirror, or `v` is unbound there. A checker kill of `v` at a node that
/// does not bind it (an end) stops the checker fixpoint, but `unb` holds
/// from that node on.
pub proof fn lemma_embed_lfp(b: EmbedBody, unb: spec_fn(int, int) -> bool, v: Var, n: int)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        v < b.groups@.len(),
        lfp(embed(b), embed_groups(b), v, n),
    ensures
        spec_in_lfp(cfg_succ(embed(b)), mirror_gen(b, v), mirror_kill(b, v), n) || unb(v as int, n),
{
    lemma_groups(b);
    let cfg = embed(b);
    let g = embed_groups(b);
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
                0 <= p < gen_seq(cfg, g, v).len() && gen_seq(cfg, g, v)[p] && #[trigger] crate::dataflow::spec_edge(
                    succ,
                    p,
                    q,
                ) implies s2.contains(q) by {
                lemma_gen(b, p, v);
                assert(mirror_gen(b, v)[p]);
                assert(s.contains(q));
                let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
                assert(spec_node_shape(b.nodes@[p], nn as nat, nv as nat));
                assert(b.nodes@[p].succs@[j] as int == q);
                assert(q != 0);
            }
            assert forall|p: int, q: int|
                0 <= p < kill_seq(cfg, v).len() && s2.contains(p) && !kill_seq(cfg, v)[p]
                    && #[trigger] crate::dataflow::spec_edge(succ, p, q) implies s2.contains(q) by {
                assert(spec_facts_ok(b.nodes@[p], b.groups@));
                assert(v as usize as nat == v);
                assert((v as usize) as int == v as int);
                lemma_binds(b.nodes@[p].instr, p, v as usize);
                let j = choose|j: int| 0 <= j < succ[p].len() && succ[p][j] as int == q;
                assert(spec_node_shape(b.nodes@[p], nn as nat, nv as nat));
                assert(b.nodes@[p].succs@[j] as int == q);
                assert(q < nn);
                assert(q != 0);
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
            assert(spec_closed(succ, gen_seq(cfg, g, v), kill_seq(cfg, v), s2));
            assert(s2.contains(n));
            assert(s.contains(n));
        }
    }
}

// ---------------------------------------------------------------------------
// The hypotheses of L2 as lemmas
// ---------------------------------------------------------------------------

/// The arguments of a call of the mirror have groups.
proof fn lemma_args_ok(b: EmbedBody, args: Seq<(usize, bool)>)
    requires
        b.groups@.len() <= usize::MAX,
        forall|k: int| 0 <= k < args.len() ==> #[trigger] args[k].0 < b.groups@.len(),
    ensures
        forall|k: int| 0 <= k < embed_args(args).len() ==> embed_groups(b).contains_key(
            #[trigger] embed_args(args)[k].0,
        ),
{
    lemma_groups(b);
    assert forall|k: int| 0 <= k < embed_args(args).len() implies embed_groups(b).contains_key(
        #[trigger] embed_args(args)[k].0,
    ) by {
        assert(args[k].0 < b.groups@.len());
    }
}

/// **`ret_ok` is a lemma.** The check of a `CallRet` (`spec_anchor_ok`)
/// gives `ret_ok` of B1 on the static groups: no mutable argument kills the
/// anchor group.
pub proof fn lemma_anchor_not_killed(b: EmbedBody, args: Seq<(usize, bool)>, arg: usize, up: usize)
    requires
        b.groups@.len() <= usize::MAX,
        arg < args.len(),
        forall|k: int| 0 <= k < args.len() ==> #[trigger] args[k].0 < b.groups@.len(),
        spec_anchor_ok(args, arg, up, b.groups@),
    ensures
        crate::model::ret_ok(
            sarg_groups(embed_groups(b), embed_args(args)),
            Some(Ret { dst: 0, arg: arg as nat, path: Seq::empty(), up: up as nat }),
        ),
{
    lemma_groups(b);
    let g = embed_groups(b);
    let ea = embed_args(args);
    let gs = sarg_groups(g, ea);
    let ga = b.groups@[args[arg as int].0 as int];
    assert(gs[arg as int].0 == embed_group(ga));
    let an = anchor_group(gs[arg as int].0, up as nat);
    let len = ga.path@.len() - up;
    if killed(gs, an) {
        let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] strict_child(an, gs[k].0);
        let m = b.groups@[args[k].0 as int];
        assert(gs[k].0 == embed_group(m));
        assert(args[k].1);
        let q = ga.path@.subrange(0, len);
        assert(q.subrange(0, m.path@.len() as int) =~= m.path@) by {
            assert forall|i: int| 0 <= i < m.path@.len() implies q.subrange(0, m.path@.len() as int)[i] == m.path@[i] by {
                assert(an.path.subrange(0, embed_group(m).path.len() as int)[i] == embed_group(m).path[i]);
            }
        }
        assert(spec_below_at(m, ga.root, q));
    }
}

/// **`facts_ok` is a lemma.** If the check passes, the B1 CFG of the mirror
/// has the static groups of the mirror.
pub proof fn lemma_embed_facts_ok(b: EmbedBody)
    requires
        spec_embed_ok(b),
    ensures
        facts_ok_l(embed(b), embed_groups(b)),
        locals_ok(embed(b), embed_ss0(b), embed_ls(b)),
{
    lemma_groups(b);
    let cfg = embed(b);
    let g = embed_groups(b);
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    assert forall|n: int, j: int| 0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() implies #[trigger] cfg[n].succs[j]
        < cfg.len() by {
        assert(spec_node_shape(b.nodes@[n], nn as nat, nv as nat));
        assert(b.nodes@[n].succs@[j] < nn);
    }
    assert(cfg_wf(cfg));
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_groups_ok_l(cfg[n].instr, g) by {
        let i = b.nodes@[n].instr;
        assert(spec_node_shape(b.nodes@[n], nn as nat, nv as nat));
        assert(spec_group_ok(i, b.groups@));
        match i {
            EmbedInstr::Borrow { dst, x } => {
                assert(embed_group(b.groups@[dst as int]).path =~= Seq::<nat>::empty());
            },
            EmbedInstr::BorrowPath { dst, x, path } => {
                assert(embed_group(b.groups@[dst as int]).path =~= embed_path(path@));
            },
            EmbedInstr::Child { dst, src, label } => {
                let gs = embed_group(b.groups@[src as int]);
                assert(embed_group(b.groups@[dst as int]).path =~= gs.path.push(label as nat));
            },
            EmbedInstr::Copy { dst, src } => {
                assert(embed_group(b.groups@[dst as int]).path =~= embed_group(b.groups@[src as int]).path);
            },
            EmbedInstr::Call { args } => {
                lemma_args_ok(b, args@);
            },
            EmbedInstr::CallRet { args, arg, up, path } => {
                lemma_args_ok(b, args@);
                assert(spec_ret_node_ok(b, n));
                assert(is_call_ret(b, n));
                lemma_anchor_not_killed(b, args@, arg, up);
                let ea = embed_args(args@);
                assert(ea[arg as int].0 == args@[arg as int].0 as nat);
                assert(sarg_groups(g, ea)[arg as int].0 == embed_group(b.groups@[args@[arg as int].0 as int]));
            },
            EmbedInstr::Ret { dst, call } => {
                assert(spec_ret_node_ok(b, n));
                assert(is_call_ret(b, call as int));
                if let EmbedInstr::CallRet { args, arg, path, .. } = b.nodes@[call as int].instr {
                    assert(spec_node_shape(b.nodes@[call as int], nn as nat, nv as nat));
                    let ga = b.groups@[args@[arg as int].0 as int];
                    assert(spec_result_ok(args@, arg, path@, b.groups@, b.groups@[dst as int]));
                    assert(embed_group(b.groups@[dst as int]).path =~= embed_group(ga).path + embed_path(path@));
                }
            },
            _ => {},
        }
    }
    assert forall|v: Var| #[trigger] g.contains_key(v) implies fits(g[v].path) by {
        if v < nv {
            let p = b.groups@[v as int].path@;
            assert forall|k: int| 0 <= k < g[v].path.len() implies #[trigger] g[v].path[k] <= u32::MAX by {
                assert(g[v].path[k] == p[k] as nat);
            }
        } else {
            let c = v - usize::MAX - 1;
            assert(hid(c) == v);
            assert(is_call_ret(b, c));
            if let EmbedInstr::CallRet { args, arg, path, .. } = b.nodes@[c].instr {
                assert(spec_node_shape(b.nodes@[c], nn as nat, nv as nat));
                let ga = b.groups@[args@[arg as int].0 as int];
                assert forall|k: int| 0 <= k < g[v].path.len() implies #[trigger] g[v].path[k] <= u32::MAX by {
                    if k < ga.path@.len() {
                        assert(g[v].path[k] == ga.path@[k] as nat);
                    } else {
                        assert(g[v].path[k] == path@[k - ga.path@.len()] as nat);
                    }
                }
            }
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
        Instr::BorrowPath { x, .. } => ls[n].contains(x),
        Instr::Free { x } => ls[n].contains(x),
        Instr::Alloc { x } => !ls[n].contains(x),
        _ => true,
    } by {
        lemma_live_set(b, n);
        assert(spec_instr_live_ok(b.nodes@[n].instr, b.live@[n]@, b.nl as nat));
    }
}

/// **`bound_before_use` is a lemma.** The `unb` of the check gives it.
pub proof fn lemma_embed_bound(b: EmbedBody, unb: spec_fn(int, int) -> bool)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
    ensures
        bound_before_use(embed(b), embed_ss0(b), embed_groups(b), embed_unb(b, unb)),
{
    lemma_groups(b);
    let cfg = embed(b);
    let g = embed_groups(b);
    let u = embed_unb(b, unb);
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    assert forall|v: Var| g.contains_key(v) && !(embed_ss0(b).vars.contains_key(v) && embed_ss0(b).vars[v] == g[v])
        implies #[trigger] u(v, 0) by {
        if v < nv {
            lemma_params(b, v);
            assert(v as usize as int == v as int);
            assert(!b.params@.contains(v as usize));
            assert(unb(v as int, 0));
        } else {
            lemma_ret_not_entry(b, 0, v - usize::MAX - 1);
        }
    }
    assert forall|v: Var, n: int, j: int|
        #![trigger u(v, n), cfg[n].succs[j]]
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && u(v, n) && !binds(cfg[n].instr, v) implies u(
        v,
        cfg[n].succs[j] as int,
    ) by {
        let m = b.nodes@[n].succs@[j] as int;
        assert(spec_node_shape(b.nodes@[n], nn as nat, nv as nat));
        if v <= usize::MAX {
            assert(v as usize as nat == v);
            assert((v as usize) as int == v as int);
            lemma_binds(b.nodes@[n].instr, n, v as usize);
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
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) implies !u(v, n) by {
        lemma_uses_in_range(b, n, v);
        if v <= usize::MAX && unb(v as int, n) {
            assert(!e_uses(b.nodes@[n].instr, v as usize));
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

/// **`no_gen_kill` is a lemma** for each variable of the mirror. Only a
/// `Call` and a `CallRet` invalidate, and they bind no variable of the
/// mirror. (A `CallRet` binds its hidden variable and can invalidate it:
/// `lfp_e` covers that.)
pub proof fn lemma_embed_no_gen_kill(b: EmbedBody, v: Var)
    requires
        v <= usize::MAX,
    ensures
        no_gen_kill(embed(b), embed_groups(b), v),
{
    assert forall|n: int| 0 <= n < embed(b).len() implies !(#[trigger] invalidated_at(embed(b)[n].instr, embed_groups(b), v)
        && binds(embed(b)[n].instr, v)) by {
        lemma_binds(b.nodes@[n].instr, n, v as usize);
    }
}

/// The hidden variable of a call is valid at each `Ret` node of the call:
/// no node of the fixpoint of `gen` minus `kill` goes into it.
proof fn lemma_hid_not_in_lfp(b: EmbedBody, c: int, r: int)
    requires
        spec_embed_ok(b),
        ret_of(b, r, c),
    ensures
        !lfp_e(embed(b), embed_groups(b), hid(c), r),
{
    let cfg = embed(b);
    let g = embed_groups(b);
    let v = hid(c);
    let succ = cfg_succ(cfg);
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    let gen = gen_eff_seq(cfg, g, v);
    let kill = kill_seq(cfg, v);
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
/// facts of the mirror, no node of the B1 CFG uses a reference in the B1
/// fixpoint of `gen` minus `kill`. For a variable of the mirror this is the
/// checker fixpoint (`lemma_embed_lfp`); for the hidden variable of a call it
/// is `lemma_hid_not_in_lfp`.
pub proof fn lemma_embed_w0301(b: EmbedBody, unb: spec_fn(int, int) -> bool)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        mirror_accepts(b),
    ensures
        w0301_e_ok(embed(b), embed_groups(b)),
{
    lemma_groups(b);
    let cfg = embed(b);
    let g = embed_groups(b);
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) implies !lfp_e(cfg, g, v, n) by {
        lemma_uses_in_range(b, n, v);
        if v <= usize::MAX {
            assert(spec_facts_ok(b.nodes@[n], b.groups@));
            assert(b.nodes@[n].uses@.contains(v as usize));
            if lfp_e(cfg, g, v, n) {
                lemma_lfp_contains_eff(cfg, g, v, n);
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
}

/// **L2-IR.** If the embedding check passes and the checker accepts the
/// facts of the mirror, no run of the B1 CFG of the mirror has UB. The
/// mirror can have calls that return a reference, also in the `in` form
/// (the call invalidates the argument, and the anchor of the result
/// survives): `ret_ok` is a lemma (`lemma_anchor_not_killed`).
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
    thm_w0301_no_ub_e(embed(b), embed_ss0(b), embed_ls(b), embed_groups(b), embed_unb(b, unb), path, trace);
}

} // verus!
