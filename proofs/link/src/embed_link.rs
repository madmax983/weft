//! # L2-IR. The embedding of the reference facts of an IR body
//!
//! Track P stage P4, part 1 (`docs/plan/p4-l2ir.md`, `docs/ir.md` 9.1). The
//! verified check `embed_errors` (`crates/weft-verified/src/ir_embed.rs`)
//! works on a mirror of the reference fragment of a body: one instruction
//! for each fact node, and the facts of the checker at the node. This file
//! maps the mirror to a B1 CFG (`embed`) and proves:
//!
//! * `lemma_embed_facts_ok`: if the check passes, `facts_ok_m` holds on the
//!   B1 CFG of the mirror, with the group sets of the mirror (each variable
//!   has a set of possible groups: one for each of its places).
//! * `lemma_embed_bound`: the `unb` of the check gives `bound_before_use`.
//! * `lemma_embed_no_gen_kill`: no node both invalidates and rebinds a
//!   variable. The two-node call gives it: a `Call` binds nothing.
//! * `lemma_embed_lfp`: the B1 fixpoint of a variable is inside the fixpoint
//!   of the checker facts of the mirror, or the variable is unbound there.
//!   The checker facts can have more invalidations and fewer kills than the
//!   instructions, and a kill of an old version (an end) where `unb` holds.
//! * `thm_ir_w0301_no_ub`: if the check passes and the checker accepts the
//!   facts of the mirror (no use in its fixpoint), no run of the B1 CFG of
//!   the mirror has UB.
//!
//! The proof uses L2-multi (`multi_link.rs`) on the B1m model: a variable
//! with more than one place is valid until a change invalidates one of its
//! places, and a run gives it one of them. Thus the hypotheses
//! `facts_ok_m`, `bound_before_use_m` and `no_gen_kill_m` of L2-multi are
//! lemmas for each body whose mirror passes the check. `ret_ok` holds
//! because each `Call` of the mirror has no result (the two-node call).

use vstd::prelude::*;
use crate::ir_embed::{
    EmbedBody, EmbedGroup, EmbedInstr, spec_embed_ok, spec_bound_ok, spec_node_shape, spec_group_ok,
    spec_facts_ok, spec_below, spec_ends, spec_locals_ok, spec_next_live, spec_instr_live_ok, spec_sets_below,
    spec_root_in, spec_has,
};
use crate::ir_embed::spec_binds as e_binds;
use crate::ir_embed::spec_uses as e_uses;
use crate::ir_embed::spec_invalidates as e_invalidates;
use crate::dataflow::{spec_in_lfp, spec_closed};
use crate::model::{Instr, SState, Group, Var, Local, DState, ub, strict_child};
use crate::cfg::{Cfg, Node, is_cfg_trace};
use crate::soundness::inv;
use crate::multi::{MState, sel, child_set};
use crate::dataflow_link::{
    binds, uses, grp_invalidates, cfg_succ, kill_seq, cfg_wf, fits, arg_uses, lemma_grp_invalidates, locals_ok,
    next_locals,
};
use crate::multi_link::{
    facts_ok_m, bound_before_use_m, w0301_ok_m, no_gen_kill_m, invalidated_at_m, lfp_m, gen_seq_m,
    instr_groups_ok_m, thm_w0301_no_ub_m,
};

verus! {

// ---------------------------------------------------------------------------
// The embedding
// ---------------------------------------------------------------------------

/// The arguments of a call as B1 arguments.
pub open spec fn embed_args(args: Seq<(usize, bool)>) -> Seq<(Var, bool)> {
    Seq::new(args.len(), |k: int| (args[k].0 as nat, args[k].1))
}

/// The B1 instruction of a mirror instruction (`ir §9.1`). A `Call` has no
/// result: the `Ret` node of the IR call is a `Copy` or a `Child` of its
/// own (the two-node call). A `Nop` is a call with no arguments.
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

/// A set of groups of the mirror as a set of B1 groups.
pub open spec fn embed_gset(s: Seq<EmbedGroup>) -> Set<Group> {
    Seq::new(s.len(), |k: int| embed_group(s[k])).to_set()
}

/// A B1 group is in the set exactly when it is the group of one item of `s`.
pub proof fn lemma_gset(s: Seq<EmbedGroup>)
    ensures
        forall|q: Group| #[trigger] embed_gset(s).contains(q) <==> exists|k: int| 0 <= k < s.len() && #[trigger] embed_group(s[k]) == q,
{
    let t = Seq::new(s.len(), |k: int| embed_group(s[k]));
    t.to_set_ensures();
    assert forall|q: Group| #[trigger] embed_gset(s).contains(q) <==> exists|k: int| 0 <= k < s.len() && #[trigger] embed_group(s[k]) == q by {
        if embed_gset(s).contains(q) {
            let k = choose|k: int| 0 <= k < t.len() && t[k] == q;
            assert(embed_group(s[k]) == q);
        }
        if exists|k: int| 0 <= k < s.len() && #[trigger] embed_group(s[k]) == q {
            let k = choose|k: int| 0 <= k < s.len() && #[trigger] embed_group(s[k]) == q;
            assert(t[k] == q);
        }
    }
}

/// The static group sets of the mirror.
pub open spec fn embed_groups(b: EmbedBody) -> Map<Var, Set<Group>> {
    Map::new(var_dom(b), |v: Var| embed_gset(b.groups@[v as int]@))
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
/// parameter with its group set (the places of the caller).
pub open spec fn embed_ms0(b: EmbedBody) -> MState {
    MState {
        locals: live_set(b, 0),
        vars: Map::new(embed_params(b), |v: Var| embed_gset(b.groups@[v as int]@)),
        clos: Map::empty(),
    }
}

/// A variable is a parameter of the mirror exactly when the start state
/// holds it.
pub proof fn lemma_params(b: EmbedBody, v: Var)
    requires
        v <= usize::MAX,
    ensures
        embed_ms0(b).vars.contains_key(v) <==> b.params@.contains(v as usize),
        embed_ms0(b).vars.contains_key(v) ==> embed_ms0(b).vars[v] == embed_gset(b.groups@[v as int]@),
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

/// `unb` of the check as a B1 predicate: false for a variable that the
/// mirror does not have.
pub open spec fn embed_unb(b: EmbedBody, unb: spec_fn(int, int) -> bool) -> spec_fn(Var, int) -> bool {
    |v: Var, n: int| v < b.groups@.len() && unb(v as int, n)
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

/// The B1 binding is the binding of the mirror.
pub proof fn lemma_binds(i: EmbedInstr, v: usize)
    ensures
        binds(embed_instr(i), v as nat) == e_binds(i, v),
{
}

/// The B1 use is the use of the mirror.
pub proof fn lemma_uses(i: EmbedInstr, v: usize)
    ensures
        uses(embed_instr(i), v as nat) == e_uses(i, v),
{
    if let EmbedInstr::Call { args } = i {
        let ea = embed_args(args@);
        if e_uses(i, v) {
            let k = choose|k: int| 0 <= k < args@.len() && #[trigger] args@[k].0 == v;
            assert(ea[k].0 == v as nat);
        }
        if arg_uses(ea, v as nat) {
            let k = choose|k: int| 0 <= k < ea.len() && #[trigger] ea[k].0 == v as nat;
            assert(args@[k].0 == v);
        }
    }
}

/// A use of a variable of the B1 CFG is a use of a variable of the mirror.
pub proof fn lemma_uses_in_range(b: EmbedBody, n: int, v: Var)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
        uses(embed(b)[n].instr, v),
    ensures
        v < b.groups@.len(),
        e_uses(b.nodes@[n].instr, v as usize),
{
    let i = b.nodes@[n].instr;
    assert(spec_node_shape(b.nodes@[n], b.nodes@.len() as nat, b.groups@.len() as nat));
    if let EmbedInstr::Call { args } = i {
        let ea = embed_args(args@);
        let k = choose|k: int| 0 <= k < ea.len() && #[trigger] ea[k].0 == v;
        assert(args@[k].0 < b.groups@.len());
    }
    lemma_uses(i, v as usize);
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
        invalidated_at_m(embed(b)[n].instr, embed_groups(b), v),
    ensures
        b.nodes@[n].gen@.contains(v as usize),
{
    lemma_var_dom(b);
    let i = b.nodes@[n].instr;
    let g = embed_groups(b);
    let gv = b.groups@[v as int]@;
    lemma_gset(gv);
    assert(spec_node_shape(b.nodes@[n], b.nodes@.len() as nat, b.groups@.len() as nat));
    assert(spec_facts_ok(b.nodes@[n], b.groups@));
    assert(v as usize as int == v as int);
    if let EmbedInstr::Call { args } = i {
        let ea = embed_args(args@);
        let (k, m, p) = choose|k: int, m: Group, p: Group|
            #![trigger ea[k], grp_invalidates(m, p)]
            0 <= k < ea.len() && ea[k].1 && g[ea[k].0].contains(m) && g[v].contains(p) && grp_invalidates(m, p);
        assert(args@[k].0 < b.groups@.len());
        let ga = b.groups@[args@[k].0 as int]@;
        lemma_gset(ga);
        assert(g[ea[k].0] == embed_gset(ga));
        let x = choose|x: int| 0 <= x < ga.len() && #[trigger] embed_group(ga[x]) == m;
        let y = choose|y: int| 0 <= y < gv.len() && #[trigger] embed_group(gv[y]) == p;
        lemma_below(ga[x], gv[y]);
        assert(spec_below(ga[x], gv[y]));
        assert(spec_sets_below(ga, gv));
        assert(args@[k].1 == ea[k].1);
        assert(spec_sets_below(b.groups@[args@[k].0 as int]@, b.groups@[(v as usize) as int]@));
        assert(e_invalidates(i, b.groups@, v as usize));
    }
    if let EmbedInstr::Free { x } = i {
        let p = choose|p: Group| #[trigger] g[v].contains(p) && p.root == x as nat;
        let y = choose|y: int| 0 <= y < gv.len() && #[trigger] embed_group(gv[y]) == p;
        assert(gv[y].root == x);
        assert(spec_root_in(gv, x));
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
        lfp_m(embed(b), embed_groups(b), v, n),
    ensures
        spec_in_lfp(cfg_succ(embed(b)), mirror_gen(b, v), mirror_kill(b, v), n) || unb(v as int, n),
{
    lemma_var_dom(b);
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
                0 <= p < gen_seq_m(cfg, g, v).len() && gen_seq_m(cfg, g, v)[p] && #[trigger] crate::dataflow::spec_edge(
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
                lemma_binds(b.nodes@[p].instr, v as usize);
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
            assert(spec_closed(succ, gen_seq_m(cfg, g, v), kill_seq(cfg, v), s2));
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
        forall|k: int| 0 <= k < args.len() ==> #[trigger] args[k].0 < b.groups@.len(),
    ensures
        forall|k: int| 0 <= k < embed_args(args).len() ==> embed_groups(b).contains_key(
            #[trigger] embed_args(args)[k].0,
        ),
{
    lemma_var_dom(b);
    assert forall|k: int| 0 <= k < embed_args(args).len() implies embed_groups(b).contains_key(
        #[trigger] embed_args(args)[k].0,
    ) by {
        assert(args[k].0 < b.groups@.len());
    }
}

/// The B1 group of a group with one more label.
proof fn lemma_embed_group_push(d: EmbedGroup, s: EmbedGroup, label: u32)
    requires
        d.root == s.root,
        d.path@ == s.path@.push(label),
    ensures
        embed_group(d) == (Group { root: embed_group(s).root, path: embed_group(s).path.push(label as nat) }),
{
    assert(embed_group(d).path =~= embed_group(s).path.push(label as nat)) by {
        assert forall|k: int| 0 <= k < embed_group(d).path.len() implies embed_group(d).path[k] == embed_group(s).path.push(label as nat)[k] by {
            assert(d.path@[k] == s.path@.push(label)[k]);
        }
    }
}

/// The B1 group of a group with the same root and path.
proof fn lemma_embed_group_same(d: EmbedGroup, s: EmbedGroup)
    requires
        d.root == s.root,
        d.path@ == s.path@,
    ensures
        embed_group(d) == embed_group(s),
{
    assert(embed_group(d).path =~= embed_group(s).path);
}

/// The static group sets of the mirror fit the binding of node `n`.
proof fn lemma_embed_instr_groups(b: EmbedBody, n: int)
    requires
        spec_embed_ok(b),
        0 <= n < b.nodes@.len(),
    ensures
        instr_groups_ok_m(embed(b)[n].instr, embed_groups(b)),
{
    lemma_var_dom(b);
    let g = embed_groups(b);
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    let i = b.nodes@[n].instr;
    assert(spec_node_shape(b.nodes@[n], nn as nat, nv as nat));
    assert(spec_group_ok(i, b.groups@));
    match i {
        EmbedInstr::Borrow { dst, x } => {
            let gd = b.groups@[dst as int]@;
            lemma_gset(gd);
            let j = choose|j: int| 0 <= j < gd.len() && #[trigger] gd[j].root == x && gd[j].path@ == Seq::<u32>::empty();
            assert(embed_group(gd[j]).path =~= Seq::<nat>::empty());
            assert(embed_group(gd[j]) == Group { root: x as nat, path: Seq::empty() });
            assert(g[dst as nat].contains(Group { root: x as nat, path: Seq::empty() }));
        },
        EmbedInstr::Child { dst, src, label } => {
            let gd = b.groups@[dst as int]@;
            let gs = b.groups@[src as int]@;
            lemma_gset(gd);
            lemma_gset(gs);
            let f = |h: Group| Group { root: h.root, path: h.path.push(label as nat) };
            assert forall|q: Group| #[trigger] child_set(g[src as nat], label as nat).contains(q) implies g[dst as nat].contains(q) by {
                g[src as nat].lemma_map_contains(f, q);
                let h = choose|h: Group| g[src as nat].contains(h) && q == f(h);
                let k = choose|k: int| 0 <= k < gs.len() && #[trigger] embed_group(gs[k]) == h;
                assert(spec_has(gd, gs[k].root, gs[k].path@.push(label)));
                let j = choose|j: int| 0 <= j < gd.len() && #[trigger] gd[j].root == gs[k].root && gd[j].path@ == gs[k].path@.push(label);
                lemma_embed_group_push(gd[j], gs[k], label);
                assert(embed_group(gd[j]) == q);
            }
        },
        EmbedInstr::Copy { dst, src } => {
            let gd = b.groups@[dst as int]@;
            let gs = b.groups@[src as int]@;
            lemma_gset(gd);
            lemma_gset(gs);
            assert forall|q: Group| #[trigger] g[src as nat].contains(q) implies g[dst as nat].contains(q) by {
                let k = choose|k: int| 0 <= k < gs.len() && #[trigger] embed_group(gs[k]) == q;
                assert(spec_has(gd, gs[k].root, gs[k].path@));
                let j = choose|j: int| 0 <= j < gd.len() && #[trigger] gd[j].root == gs[k].root && gd[j].path@ == gs[k].path@;
                lemma_embed_group_same(gd[j], gs[k]);
            }
        },
        EmbedInstr::Call { args } => {
            lemma_args_ok(b, args@);
        },
        _ => {},
    }
}

/// **`facts_ok` is a lemma.** If the check passes, the B1 CFG of the mirror
/// has the static group sets of the mirror, and the locals of each node.
pub proof fn lemma_embed_facts_ok(b: EmbedBody, ss0: SState)
    requires
        spec_embed_ok(b),
        ss0.locals == live_set(b, 0),
    ensures
        facts_ok_m(embed(b), embed_groups(b)),
        locals_ok(embed(b), ss0, embed_ls(b)),
{
    lemma_var_dom(b);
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
    assert forall|n: int| 0 <= n < cfg.len() implies #[trigger] instr_groups_ok_m(cfg[n].instr, g) by {
        lemma_embed_instr_groups(b, n);
    }
    assert forall|v: Var, p: Group| #[trigger] g.contains_key(v) && #[trigger] g[v].contains(p) implies fits(p.path) by {
        let s = b.groups@[v as int]@;
        lemma_gset(s);
        let k = choose|k: int| 0 <= k < s.len() && #[trigger] embed_group(s[k]) == p;
        assert forall|i: int| 0 <= i < p.path.len() implies #[trigger] p.path[i] <= u32::MAX by {
            assert(p.path[i] == s[k].path@[i] as nat);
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
        bound_before_use_m(embed(b), embed_ms0(b), embed_groups(b), embed_unb(b, unb)),
{
    lemma_var_dom(b);
    let cfg = embed(b);
    let g = embed_groups(b);
    let u = embed_unb(b, unb);
    let nn = b.nodes@.len();
    let nv = b.groups@.len();
    assert forall|v: Var| g.contains_key(v) && !(embed_ms0(b).vars.contains_key(v) && embed_ms0(b).vars[v].subset_of(g[v]))
        implies #[trigger] u(v, 0) by {
        assert(v < nv);
        lemma_params(b, v);
        assert(v as usize as int == v as int);
        assert(!b.params@.contains(v as usize));
        assert(unb(v as int, 0));
    }
    assert forall|v: Var, n: int, j: int|
        #![trigger u(v, n), cfg[n].succs[j]]
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() && u(v, n) && !binds(cfg[n].instr, v) implies u(
        v,
        cfg[n].succs[j] as int,
    ) by {
        assert(v as usize as nat == v);
        assert((v as usize) as int == v as int);
        lemma_binds(b.nodes@[n].instr, v as usize);
        assert(unb(v as int, n));
        assert(unb(v as int, b.nodes@[n].succs@[j] as int));
    }
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) implies !u(v, n) by {
        lemma_uses_in_range(b, n, v);
        if unb(v as int, n) {
            assert(!e_uses(b.nodes@[n].instr, v as usize));
        }
    }
}

/// **`no_gen_kill` is a lemma.** Only a `Call` and a `Free` invalidate,
/// and they bind nothing.
pub proof fn lemma_embed_no_gen_kill(b: EmbedBody, v: Var)
    ensures
        no_gen_kill_m(embed(b), embed_groups(b), v),
{
}

/// **W0301 of the checker gives W0301 of B1m.** If the checker accepts the
/// facts of the mirror, no node of the B1 CFG uses a reference in the
/// fixpoint of the static group sets.
pub proof fn lemma_embed_w0301(b: EmbedBody, unb: spec_fn(int, int) -> bool)
    requires
        spec_embed_ok(b),
        spec_bound_ok(b, unb),
        mirror_accepts(b),
    ensures
        w0301_ok_m(embed(b), embed_groups(b)),
{
    lemma_var_dom(b);
    let cfg = embed(b);
    let g = embed_groups(b);
    assert forall|n: int, v: Var| 0 <= n < cfg.len() && #[trigger] uses(cfg[n].instr, v) implies !lfp_m(cfg, g, v, n) by {
        lemma_uses_in_range(b, n, v);
        assert(spec_facts_ok(b.nodes@[n], b.groups@));
        assert(b.nodes@[n].uses@.contains(v as usize));
        if lfp_m(cfg, g, v, n) {
            lemma_embed_lfp(b, unb, v, n);
            assert(v as usize as nat == v);
            assert((v as usize) as int == v as int);
            if unb(v as int, n) {
                assert(!e_uses(b.nodes@[n].instr, v as usize));
            }
        }
    }
}

/// **L2-IR.** If the embedding check passes and the checker accepts the
/// facts of the mirror, no run of the B1 CFG of the mirror has UB. The run
/// starts in a state with a B1 state `ss0` that selects the start state of
/// the mirror: the locals of the entry, and each reference parameter in one
/// of its groups (a place of the caller).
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
    thm_w0301_no_ub_m(embed(b), ss0, embed_ms0(b), embed_ls(b), embed_groups(b), embed_unb(b, unb), path, trace);
}

} // verus!
