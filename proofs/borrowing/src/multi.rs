//! # B1m. References with a set of possible groups
//!
//! In B1 the checker gives each valid reference one group at each node, and
//! a join keeps a reference only if both sides give it the same group
//! (`join`, the intersection). The Weft checker is less strict: a reference
//! can point into one of several places (`points_into` with more than one
//! place), for example after a join of two borrows of different locals.
//! The checker then treats the reference as valid until a change
//! invalidates one of its places.
//!
//! B1m is this checker. Its state (`MState`) gives each valid reference a
//! set of possible groups (a may-point-to set). A run picks one group of
//! the set: the group of the binding that the run did. Thus:
//!
//! * a call kills a reference if a mutable argument, with one of its
//!   possible groups, kills one of the possible groups of the reference
//!   (`killed_mo`). An explicit argument that is the reference itself does
//!   not count: in a run it has the group of the reference, and a call
//!   does not kill the group of its own mutable argument (rule 4 of W0301:
//!   a change through a reference leaves it valid);
//! * a free of `x` kills a reference if one of its possible groups has the
//!   root `x`;
//! * a binding gives the set of the source (each group with the new label
//!   for a `Child`).
//!
//! The proof does not repeat the B1 proof. A B1 state `ss` selects an
//! `MState` `ms` (`sel`) if it gives each reference of `ms` one group of its
//! set. Lemma `lemma_sel_post` is static: if `ss` selects `ms` and B1m
//! accepts an instruction in `ms`, then B1 accepts it in `ss`, and the B1
//! state after it selects the B1m state after it. Along a run the B1 states
//! of the run follow the bindings that the run did, so the B1 invariant and
//! `lemma_preserve` of the base proof give the result.
//!
//! A set can be infinite. The wildcard set `down_set(g)` holds each group
//! at or below `g`: a reference into a place that the checker does not
//! know, below a known place (a wildcard place of the facts, a side of a
//! split). Rule 3 on such a set is a kill by overlap (`lemma_killed_down`):
//! a mutable argument kills it exactly when one of the two groups is at or
//! below the other, as the wildcard rules of W0301 (`wild_at`, `overlaps`).
//!
//! Main theorem: `cfg_soundness_m`.

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;

verus! {

// ---------------------------------------------------------------------------
// The checker state with sets of groups
// ---------------------------------------------------------------------------

/// The B1m checker state: the locals, the valid references with their
/// possible groups, and the valid closure values with the possible groups
/// and the modes of their captured references.
pub struct MState {
    pub locals: Set<Local>,
    pub vars: Map<Var, ISet<Group>>,
    pub clos: Map<CVar, Seq<(ISet<Group>, bool)>>,
}

/// The groups `gs` pick one group of each set of `ms`, with the same modes.
pub open spec fn sel_seq(gs: Seq<(Group, bool)>, ms: Seq<(ISet<Group>, bool)>) -> bool {
    &&& gs.len() == ms.len()
    &&& forall|k: int| #![trigger gs[k]] 0 <= k < gs.len() ==> ms[k].0.contains(gs[k].0) && ms[k].1 == gs[k].1
}

/// The B1 state `ss` selects the B1m state `ms`: the same locals, and each
/// reference and closure value of `ms` is valid in `ss` with one group of
/// each of its sets.
pub open spec fn sel(ss: SState, ms: MState) -> bool {
    &&& ss.locals == ms.locals
    &&& forall|v: Var| #[trigger] ms.vars.contains_key(v) ==> ss.vars.contains_key(v) && ms.vars[v].contains(ss.vars[v])
    &&& forall|c: CVar| #[trigger] ms.clos.contains_key(c) ==> ss.clos.contains_key(c) && sel_seq(ss.clos[c], ms.clos[c])
}

/// Each set of `b` is in the set of `a` at the same index, with the same modes.
pub open spec fn sub_seq_m(a: Seq<(ISet<Group>, bool)>, b: Seq<(ISet<Group>, bool)>) -> bool {
    &&& a.len() == b.len()
    &&& forall|k: int| #![trigger a[k]] 0 <= k < a.len() ==> b[k].0.subset_of(a[k].0) && a[k].1 == b[k].1
}

/// State `a` keeps some of the valid references and closure values of `b`,
/// each with the same or more possible groups, and the same locals.
pub open spec fn sub_m(a: MState, b: MState) -> bool {
    &&& a.locals == b.locals
    &&& forall|v: Var| #[trigger] a.vars.contains_key(v) ==> b.vars.contains_key(v) && b.vars[v].subset_of(a.vars[v])
    &&& forall|c: CVar| #[trigger] a.clos.contains_key(c) ==> b.clos.contains_key(c) && sub_seq_m(a.clos[c], b.clos[c])
}

/// The groups of `s`, each with the label `label` added.
pub open spec fn child_set(s: ISet<Group>, label: Label) -> ISet<Group> {
    s.map(|h: Group| Group { root: h.root, path: h.path.push(label) })
}

/// The groups of `s`, each with the labels `path` added.
pub open spec fn ext_set(s: ISet<Group>, path: Seq<Label>) -> ISet<Group> {
    s.map(|h: Group| Group { root: h.root, path: h.path + path })
}

/// The possible groups and the modes of the arguments of a call.
pub open spec fn arg_sets(ms: MState, args: Seq<(Var, bool)>) -> Seq<(ISet<Group>, bool)> {
    Seq::new(args.len(), |k: int| (ms.vars[args[k].0], args[k].1))
}

/// The possible groups and the modes of the arguments of an invoke:
/// explicit, then captured.
pub open spec fn invoke_sets(ms: MState, clo: CVar, args: Seq<(Var, bool)>) -> Seq<(ISet<Group>, bool)> {
    arg_sets(ms, args) + ms.clos[clo]
}

/// Rule 3 on sets: a mutable argument, with one of its possible groups,
/// kills one of the groups of `gset`.
pub open spec fn killed_m(gs: Seq<(ISet<Group>, bool)>, gset: ISet<Group>) -> bool {
    exists|k: int, m: Group, g: Group|
        #![trigger gs[k], strict_child(g, m)]
        0 <= k < gs.len() && gs[k].1 && gs[k].0.contains(m) && gset.contains(g) && strict_child(g, m)
}

/// The variables of the explicit arguments of a call: the first items of
/// its argument list.
pub open spec fn arg_vars(args: Seq<(Var, bool)>) -> Seq<Var> {
    Seq::new(args.len(), |k: int| args[k].0)
}

/// Item `k` of the argument list is the explicit argument `own` itself.
pub open spec fn is_own(vs: Seq<Var>, own: Option<Var>, k: int) -> bool {
    k < vs.len() && own == Some(vs[k])
}

/// Rule 3 on sets for the reference `own` (`None`: no reference, such as a
/// captured group of a closure value): a mutable argument that is not
/// `own` itself, with one of its possible groups, kills one of the groups
/// of `gset`. `vs` are the variables of the explicit arguments. In a run
/// an argument `own` has the group of `own`, and no group is a strict
/// child group of itself, so it does not count (rule 4 of W0301).
pub open spec fn killed_mo(gs: Seq<(ISet<Group>, bool)>, vs: Seq<Var>, own: Option<Var>, gset: ISet<Group>) -> bool {
    exists|k: int, m: Group, g: Group|
        #![trigger gs[k], strict_child(g, m)]
        0 <= k < gs.len() && gs[k].1 && !is_own(vs, own, k) && gs[k].0.contains(m) && gset.contains(g)
            && strict_child(g, m)
}

/// A group is in the image of a set exactly when some group of the set
/// gives it.
pub proof fn lemma_imap_contains(s: ISet<Group>, f: spec_fn(Group) -> Group, b: Group)
    ensures
        s.map(f).contains(b) <==> exists|a: Group| s.contains(a) && b == f(a),
{
    broadcast use vstd::iset::lemma_iset_new;
}

/// The groups at or below `g`: a wildcard set.
pub open spec fn down_set(g: Group) -> ISet<Group> {
    ISet::new(|h: Group| h.root == g.root && g.path.is_prefix_of(h.path))
}

/// The call kills one of the captured references of a closure value.
pub open spec fn caps_killed_m(gs: Seq<(ISet<Group>, bool)>, cg: Seq<(ISet<Group>, bool)>) -> bool {
    exists|j: int| 0 <= j < cg.len() && killed_m(gs, #[trigger] cg[j].0)
}

/// The reference variables that survive a call with the argument sets `gs`
/// and the explicit argument variables `vs`.
pub open spec fn survivors_m(ms: MState, gs: Seq<(ISet<Group>, bool)>, vs: Seq<Var>) -> Map<Var, ISet<Group>> {
    Map::new(ms.vars.dom().filter(|v: Var| !killed_mo(gs, vs, Some(v), ms.vars[v])), |v: Var| ms.vars[v])
}

/// The closure values that survive a call with the argument sets `gs`.
pub open spec fn clos_survivors_m(ms: MState, gs: Seq<(ISet<Group>, bool)>) -> Map<CVar, Seq<(ISet<Group>, bool)>> {
    Map::new(ms.clos.dom().filter(|c: CVar| !caps_killed_m(gs, ms.clos[c])), |c: CVar| ms.clos[c])
}

/// The anchor groups (`up` labels above) of the groups of `s`.
pub open spec fn anchor_set(s: ISet<Group>, up: nat) -> ISet<Group> {
    s.map(|h: Group| anchor_group(h, up))
}

/// The possible groups and the modes of the arguments of a call with
/// closure arguments: explicit, then the captured sets of each closure value.
pub open spec fn hcall_sets(ms: MState, args: Seq<(Var, bool)>, cs: Seq<CVar>) -> Seq<(ISet<Group>, bool)> {
    arg_sets(ms, args) + cat_clos(ms.clos, cs)
}

/// The reference of the argument of a returned reference, if it is an
/// explicit argument.
pub open spec fn ret_own(vs: Seq<Var>, r: Ret) -> Option<Var> {
    if r.arg < vs.len() {
        Some(vs[r.arg as int])
    } else {
        None
    }
}

/// A returned reference must come from an anchor that the call does not
/// kill, for each possible group of the argument. Each possible group of
/// the argument has `up` labels or more. The argument itself does not
/// count: in a run it has the group of the argument, and the anchor is at
/// or above that group.
pub open spec fn ret_ok_m(gs: Seq<(ISet<Group>, bool)>, vs: Seq<Var>, ret: Option<Ret>) -> bool {
    match ret {
        None => true,
        Some(r) => {
            &&& r.arg < gs.len()
            &&& forall|g: Group| #[trigger] gs[r.arg as int].0.contains(g) ==> r.up <= g.path.len()
            &&& !killed_mo(gs, vs, ret_own(vs, r), anchor_set(gs[r.arg as int].0, r.up))
        },
    }
}

/// The B1m state after a call with the argument sets `gs` and the explicit
/// argument variables `vs`.
pub open spec fn post_call_m(ms: MState, gs: Seq<(ISet<Group>, bool)>, vs: Seq<Var>, ret: Option<Ret>) -> MState {
    let ms1 = MState { vars: survivors_m(ms, gs, vs), clos: clos_survivors_m(ms, gs), ..ms };
    match ret {
        None => ms1,
        Some(r) => MState { vars: ms1.vars.insert(r.dst, ext_set(gs[r.arg as int].0, r.path)), ..ms1 },
    }
}

/// A one-shot invoke removes the closure value.
pub open spec fn consume_m(ms: MState, clo: CVar, once: bool) -> MState {
    if once {
        MState { clos: ms.clos.remove(clo), ..ms }
    } else {
        ms
    }
}

/// The B1m state after a free of `x`: each reference and each closure value
/// with a possible group of root `x` dies.
pub open spec fn post_free_m(ms: MState, x: Local) -> MState {
    MState {
        locals: ms.locals.remove(x),
        vars: Map::new(
            ms.vars.dom().filter(|v: Var| forall|g: Group| #[trigger] ms.vars[v].contains(g) ==> g.root != x),
            |v: Var| ms.vars[v],
        ),
        clos: Map::new(
            ms.clos.dom().filter(
                |c: CVar|
                    forall|j: int, g: Group|
                        0 <= j < ms.clos[c].len() && #[trigger] ms.clos[c][j].0.contains(g) ==> g.root != x,
            ),
            |c: CVar| ms.clos[c],
        ),
    }
}

/// B1m accepts instruction `i` in state `ms`.
pub open spec fn instr_ok_m(ms: MState, i: Instr) -> bool {
    match i {
        Instr::Borrow { x, .. } => ms.locals.contains(x),
        Instr::Child { src, .. } => ms.vars.contains_key(src),
        Instr::Copy { .. } => true,
        Instr::Read { src, .. } => ms.vars.contains_key(src),
        Instr::Write { src, .. } => ms.vars.contains_key(src),
        Instr::Call { args, ret } => {
            &&& forall|k: int| 0 <= k < args.len() ==> ms.vars.contains_key(#[trigger] args[k].0)
            &&& ret_ok_m(arg_sets(ms, args), arg_vars(args), ret)
        },
        Instr::MkClosure { caps, .. } => forall|k: int|
            0 <= k < caps.len() ==> ms.vars.contains_key(#[trigger] caps[k].0),
        Instr::Invoke { clo, args, ret, .. } => {
            &&& ms.clos.contains_key(clo)
            &&& forall|k: int| 0 <= k < args.len() ==> ms.vars.contains_key(#[trigger] args[k].0)
            &&& ret_ok_m(invoke_sets(ms, clo, args), arg_vars(args), ret)
        },
        Instr::Alloc { x } => !ms.locals.contains(x),
        Instr::Free { x } => ms.locals.contains(x),
        Instr::CopyClo { .. } => true,
        Instr::CallClo { args, clos, ret } => {
            &&& forall|k: int| 0 <= k < args.len() ==> ms.vars.contains_key(#[trigger] args[k].0)
            &&& forall|j: int| 0 <= j < clos.len() ==> ms.clos.contains_key(#[trigger] clos[j])
            &&& ret_ok_m(hcall_sets(ms, args, clos), arg_vars(args), ret)
        },
        Instr::BorrowPath { x, .. } => ms.locals.contains(x),
        Instr::JoinClo { .. } => true,
        Instr::Load { src, .. } => ms.vars.contains_key(src),
    }
}

/// The B1m state after instruction `i`.
pub open spec fn post_m(ms: MState, i: Instr) -> MState {
    match i {
        Instr::Borrow { dst, x } => MState { vars: ms.vars.insert(dst, iset![root_group(x)]), ..ms },
        Instr::Child { dst, src, label } => MState {
            vars: ms.vars.insert(dst, child_set(ms.vars[src], label)),
            ..ms
        },
        Instr::Copy { dst, src } => MState {
            vars: if ms.vars.contains_key(src) {
                ms.vars.insert(dst, ms.vars[src])
            } else {
                ms.vars.remove(dst)
            },
            ..ms
        },
        Instr::Load { dst, held, .. } => MState {
            vars: if ms.vars.contains_key(held) {
                ms.vars.insert(dst, ms.vars[held])
            } else {
                ms.vars.remove(dst)
            },
            ..ms
        },
        Instr::Read { .. } => ms,
        Instr::Write { .. } => ms,
        Instr::Call { args, ret } => post_call_m(ms, arg_sets(ms, args), arg_vars(args), ret),
        Instr::MkClosure { clo, caps } => MState { clos: ms.clos.insert(clo, arg_sets(ms, caps)), ..ms },
        Instr::Invoke { clo, args, ret, once } => post_call_m(
            consume_m(ms, clo, once),
            invoke_sets(ms, clo, args),
            arg_vars(args),
            ret,
        ),
        Instr::Alloc { x } => MState { locals: ms.locals.insert(x), ..ms },
        Instr::Free { x } => post_free_m(ms, x),
        Instr::CopyClo { cdst, csrc } => MState {
            clos: if ms.clos.contains_key(csrc) {
                ms.clos.insert(cdst, ms.clos[csrc])
            } else {
                ms.clos.remove(cdst)
            },
            ..ms
        },
        Instr::CallClo { args, clos, ret } => post_call_m(ms, hcall_sets(ms, args, clos), arg_vars(args), ret),
        Instr::JoinClo { cdst, cs } => MState { clos: join_clos(ms.clos, cdst, cs), ..ms },
        Instr::BorrowPath { dst, x, path } => MState {
            vars: ms.vars.insert(dst, iset![Group { root: x, path }]),
            ..ms
        },
    }
}

/// B1m accepts the CFG with the entry states `ann`: each instruction is
/// accepted in its entry state, and each edge `n -> m` gives
/// `sub_m(ann[m], post_m(ann[n], instr))`. At a join, a reference can keep
/// the union of the possible groups of the two sides.
pub open spec fn cfg_check_m(cfg: Cfg, ms0: MState, ann: Seq<MState>) -> bool {
    &&& 0 < cfg.len()
    &&& ann.len() == cfg.len()
    &&& sub_m(ann[0], ms0)
    &&& forall|n: int| 0 <= n < cfg.len() ==> #[trigger] instr_ok_m(ann[n], cfg[n].instr)
    &&& forall|n: int, j: int|
        0 <= n < cfg.len() && 0 <= j < cfg[n].succs.len() ==> #[trigger] cfg[n].succs[j] < cfg.len()
            && sub_m(ann[cfg[n].succs[j] as int], post_m(ann[n], cfg[n].instr))
}

// ---------------------------------------------------------------------------
// Lemmas: selection
// ---------------------------------------------------------------------------

/// A B1 state that selects `b` selects each state below `b`.
pub proof fn lemma_sel_sub(ss: SState, a: MState, b: MState)
    requires
        sel(ss, b),
        sub_m(a, b),
    ensures
        sel(ss, a),
{
    assert forall|c: CVar| #[trigger] a.clos.contains_key(c) implies ss.clos.contains_key(c) && sel_seq(
        ss.clos[c],
        a.clos[c],
    ) by {
        assert(b.clos.contains_key(c));
        assert(sel_seq(ss.clos[c], b.clos[c]));
        assert(sub_seq_m(a.clos[c], b.clos[c]));
        assert forall|k: int| #![trigger ss.clos[c][k]] 0 <= k < ss.clos[c].len() implies a.clos[c][k].0.contains(
            ss.clos[c][k].0,
        ) && a.clos[c][k].1 == ss.clos[c][k].1 by {
            assert(b.clos[c][k].0.contains(ss.clos[c][k].0));
            assert(b.clos[c][k].0.subset_of(a.clos[c][k].0));
        }
    }
}

/// B1 rule 3 on selected groups is B1m rule 3 on the sets.
pub proof fn lemma_killed_sel(gs: Seq<(Group, bool)>, gsm: Seq<(ISet<Group>, bool)>, gset: ISet<Group>, g: Group)
    requires
        sel_seq(gs, gsm),
        gset.contains(g),
        killed(gs, g),
    ensures
        killed_m(gsm, gset),
{
    let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] strict_child(g, gs[k].0);
    assert(gsm[k].0.contains(gs[k].0) && gsm[k].1 == gs[k].1);
    let m = gs[k].0;
    assert(0 <= k < gsm.len() && gsm[k].1 && gsm[k].0.contains(m) && gset.contains(g) && strict_child(g, m));
}

/// B1 rule 3 on selected groups is B1m rule 3 on the sets for the
/// reference `own`, if no argument that is `own` itself kills `g`.
pub proof fn lemma_killed_sel_o(
    gs: Seq<(Group, bool)>,
    gsm: Seq<(ISet<Group>, bool)>,
    vs: Seq<Var>,
    own: Option<Var>,
    gset: ISet<Group>,
    g: Group,
)
    requires
        sel_seq(gs, gsm),
        gset.contains(g),
        killed(gs, g),
        forall|k: int| 0 <= k < gs.len() && #[trigger] is_own(vs, own, k) ==> !strict_child(g, gs[k].0),
    ensures
        killed_mo(gsm, vs, own, gset),
{
    let k = choose|k: int| 0 <= k < gs.len() && gs[k].1 && #[trigger] strict_child(g, gs[k].0);
    assert(!is_own(vs, own, k));
    assert(gsm[k].0.contains(gs[k].0) && gsm[k].1 == gs[k].1);
    let m = gs[k].0;
    assert(0 <= k < gsm.len() && gsm[k].1 && !is_own(vs, own, k) && gsm[k].0.contains(m) && gset.contains(g)
        && strict_child(g, m));
}

/// A rule 3 kill without the arguments of `own` is a rule 3 kill.
pub proof fn lemma_killed_mo_m(gs: Seq<(ISet<Group>, bool)>, vs: Seq<Var>, own: Option<Var>, gset: ISet<Group>)
    requires
        killed_mo(gs, vs, own, gset),
    ensures
        killed_m(gs, gset),
{
    let (k, m, g) = choose|k: int, m: Group, g: Group|
        #![trigger gs[k], strict_child(g, m)]
        0 <= k < gs.len() && gs[k].1 && !is_own(vs, own, k) && gs[k].0.contains(m) && gset.contains(g)
            && strict_child(g, m);
    assert(0 <= k < gs.len() && gs[k].1 && gs[k].0.contains(m) && gset.contains(g) && strict_child(g, m));
}

/// **Kill by overlap.** Rule 3 kills the wildcard set of `p` exactly when
/// a mutable argument has a possible group `m` such that one of `m` and
/// `p` is at or below the other (the same root, and one path is a prefix
/// of the other).
pub proof fn lemma_killed_down(gs: Seq<(ISet<Group>, bool)>, vs: Seq<Var>, own: Option<Var>, p: Group)
    ensures
        killed_mo(gs, vs, own, down_set(p)) <==> exists|k: int, m: Group|
            #![trigger gs[k].0.contains(m)]
            0 <= k < gs.len() && gs[k].1 && !is_own(vs, own, k) && gs[k].0.contains(m) && m.root == p.root && (
            m.path.is_prefix_of(p.path) || p.path.is_prefix_of(m.path)),
{
    if killed_mo(gs, vs, own, down_set(p)) {
        let (k, m, g) = choose|k: int, m: Group, g: Group|
            #![trigger gs[k], strict_child(g, m)]
            0 <= k < gs.len() && gs[k].1 && !is_own(vs, own, k) && gs[k].0.contains(m) && down_set(p).contains(g)
                && strict_child(g, m);
        // `m` and `p` are both prefixes of the path of `g`.
        if m.path.len() <= p.path.len() {
            assert forall|i: int| 0 <= i < m.path.len() implies m.path[i] == p.path[i] by {
                assert(g.path.subrange(0, m.path.len() as int)[i] == m.path[i]);
                assert(p.path.is_prefix_of(g.path));
                assert(g.path[i] == p.path[i]);
            }
            assert(m.path.is_prefix_of(p.path));
        } else {
            assert forall|i: int| 0 <= i < p.path.len() implies p.path[i] == m.path[i] by {
                assert(g.path.subrange(0, m.path.len() as int)[i] == m.path[i]);
                assert(g.path[i] == p.path[i]);
            }
            assert(p.path.is_prefix_of(m.path));
        }
    }
    if exists|k: int, m: Group|
        #![trigger gs[k].0.contains(m)]
        0 <= k < gs.len() && gs[k].1 && !is_own(vs, own, k) && gs[k].0.contains(m) && m.root == p.root && (
        m.path.is_prefix_of(p.path) || p.path.is_prefix_of(m.path)) {
        let (k, m) = choose|k: int, m: Group|
            #![trigger gs[k].0.contains(m)]
            0 <= k < gs.len() && gs[k].1 && !is_own(vs, own, k) && gs[k].0.contains(m) && m.root == p.root && (
            m.path.is_prefix_of(p.path) || p.path.is_prefix_of(m.path));
        // A group below both: the longer path, with one more label.
        let long = if m.path.len() <= p.path.len() { p.path } else { m.path };
        let g = Group { root: p.root, path: long.push(0) };
        assert(g.path.subrange(0, m.path.len() as int) =~= m.path) by {
            assert forall|i: int| 0 <= i < m.path.len() implies g.path[i] == m.path[i] by {
                if m.path.len() > p.path.len() {
                } else {
                    assert(m.path.is_prefix_of(p.path) || m.path.len() == p.path.len());
                    if p.path.is_prefix_of(m.path) {
                        assert(m.path.len() == p.path.len());
                        assert(p.path[i] == m.path[i]);
                    }
                }
            }
        }
        assert(p.path.is_prefix_of(g.path)) by {
            assert forall|i: int| 0 <= i < p.path.len() implies p.path[i] == g.path[i] by {
                if m.path.len() > p.path.len() {
                    assert(p.path.is_prefix_of(m.path) || m.path.is_prefix_of(p.path));
                    assert(p.path.is_prefix_of(m.path));
                }
            }
        }
        assert(down_set(p).contains(g));
        assert(strict_child(g, m));
    }
}

/// The argument groups of a call select its argument sets.
pub proof fn lemma_sel_args(ss: SState, ms: MState, args: Seq<(Var, bool)>)
    requires
        sel(ss, ms),
        forall|k: int| 0 <= k < args.len() ==> ms.vars.contains_key(#[trigger] args[k].0),
    ensures
        forall|k: int| 0 <= k < args.len() ==> ss.vars.contains_key(#[trigger] args[k].0),
        sel_seq(arg_groups(ss, args), arg_sets(ms, args)),
{
    let gs = arg_groups(ss, args);
    let gsm = arg_sets(ms, args);
    assert forall|k: int| 0 <= k < args.len() implies ss.vars.contains_key(#[trigger] args[k].0) by {
        assert(ms.vars.contains_key(args[k].0));
    }
    assert forall|k: int| #![trigger gs[k]] 0 <= k < gs.len() implies gsm[k].0.contains(gs[k].0) && gsm[k].1
        == gs[k].1 by {
        assert(ms.vars.contains_key(args[k].0));
    }
}

/// The selection of two sequences gives the selection of their concatenation.
pub proof fn lemma_sel_seq_concat(
    a: Seq<(Group, bool)>,
    am: Seq<(ISet<Group>, bool)>,
    b: Seq<(Group, bool)>,
    bm: Seq<(ISet<Group>, bool)>,
)
    requires
        sel_seq(a, am),
        sel_seq(b, bm),
    ensures
        sel_seq(a + b, am + bm),
{
    let s = a + b;
    let sm = am + bm;
    assert forall|k: int| #![trigger s[k]] 0 <= k < s.len() implies sm[k].0.contains(s[k].0) && sm[k].1 == s[k].1 by {
        if k < a.len() {
            assert(s[k] == a[k]);
            assert(sm[k] == am[k]);
        } else {
            assert(s[k] == b[k - a.len()]);
            assert(sm[k] == bm[k - a.len()]);
        }
    }
}

/// The captured groups of closure values select their captured sets, one
/// closure value after the other.
pub proof fn lemma_sel_cat_clos(ss: SState, ms: MState, cs: Seq<CVar>)
    requires
        sel(ss, ms),
        forall|j: int| 0 <= j < cs.len() ==> ms.clos.contains_key(#[trigger] cs[j]),
    ensures
        forall|j: int| 0 <= j < cs.len() ==> ss.clos.contains_key(#[trigger] cs[j]),
        sel_seq(cat_clos(ss.clos, cs), cat_clos(ms.clos, cs)),
    decreases cs.len(),
{
    assert forall|j: int| 0 <= j < cs.len() implies ss.clos.contains_key(#[trigger] cs[j]) by {
        assert(ms.clos.contains_key(cs[j]));
    }
    if cs.len() > 0 {
        let init = cs.drop_last();
        assert forall|j: int| 0 <= j < init.len() implies ms.clos.contains_key(#[trigger] init[j]) by {
            assert(init[j] == cs[j]);
        }
        lemma_sel_cat_clos(ss, ms, init);
        assert(ms.clos.contains_key(cs[cs.len() - 1]));
        assert(sel_seq(ss.clos[cs.last()], ms.clos[cs.last()]));
        lemma_sel_seq_concat(cat_clos(ss.clos, init), cat_clos(ms.clos, init), ss.clos[cs.last()], ms.clos[cs.last()]);
    } else {
        assert(sel_seq(cat_clos(ss.clos, cs), cat_clos(ms.clos, cs)));
    }
}

/// A call: B1 accepts the result and the B1 state after it selects the B1m
/// state after it.
pub proof fn lemma_sel_post_call(
    ss: SState,
    ms: MState,
    gs: Seq<(Group, bool)>,
    gsm: Seq<(ISet<Group>, bool)>,
    vs: Seq<Var>,
    ret: Option<Ret>,
)
    requires
        sel(ss, ms),
        sel_seq(gs, gsm),
        ret_ok_m(gsm, vs, ret),
        forall|k: int| 0 <= k < vs.len() ==> k < gs.len() && gs[k].0 == ss.vars[#[trigger] vs[k]],
    ensures
        ret_ok(gs, ret),
        sel(post_call(ss, gs, ret), post_call_m(ms, gsm, vs, ret)),
{
    let p = post_call(ss, gs, ret);
    let pm = post_call_m(ms, gsm, vs, ret);
    if let Some(r) = ret {
        let g = gs[r.arg as int].0;
        assert(gsm[r.arg as int].0.contains(g));
        let a = anchor_group(g, r.up);
        lemma_imap_contains(gsm[r.arg as int].0, |h: Group| anchor_group(h, r.up), a);
        assert(anchor_set(gsm[r.arg as int].0, r.up).contains(a));
        if killed(gs, a) {
            // An argument that is the reference of the argument has the
            // group `g`, and the anchor is not a strict child group of `g`.
            assert forall|k: int| 0 <= k < gs.len() && #[trigger] is_own(vs, ret_own(vs, r), k) implies !strict_child(
                a,
                gs[k].0,
            ) by {
                assert(vs[k] == vs[r.arg as int]);
                assert(gs[k].0 == ss.vars[vs[k]]);
                assert(gs[r.arg as int].0 == ss.vars[vs[r.arg as int]]);
            }
            lemma_killed_sel_o(gs, gsm, vs, ret_own(vs, r), anchor_set(gsm[r.arg as int].0, r.up), a);
        }
    }
    assert forall|v: Var| #[trigger] pm.vars.contains_key(v) implies p.vars.contains_key(v) && pm.vars[v].contains(
        p.vars[v],
    ) by {
        let is_ret = match ret {
            Some(r) => r.dst == v,
            None => false,
        };
        if is_ret {
            let r = ret->0;
            let h = gs[r.arg as int].0;
            assert(gsm[r.arg as int].0.contains(h));
            assert(p.vars[v] == Group { root: h.root, path: h.path + r.path });
            lemma_imap_contains(gsm[r.arg as int].0, |h: Group| Group { root: h.root, path: h.path + r.path }, p.vars[v]);
            assert(ext_set(gsm[r.arg as int].0, r.path).contains(p.vars[v]));
        } else {
            assert(survivors_m(ms, gsm, vs).contains_key(v));
            assert(ms.vars.contains_key(v));
            assert(!killed_mo(gsm, vs, Some(v), ms.vars[v]));
            if killed(gs, ss.vars[v]) {
                // An argument that is `v` itself has the group of `v`.
                assert forall|k: int| 0 <= k < gs.len() && #[trigger] is_own(vs, Some(v), k) implies !strict_child(
                    ss.vars[v],
                    gs[k].0,
                ) by {
                    assert(gs[k].0 == ss.vars[vs[k]]);
                }
                lemma_killed_sel_o(gs, gsm, vs, Some(v), ms.vars[v], ss.vars[v]);
            }
            assert(survivors(ss, gs).contains_key(v));
        }
    }
    assert forall|c: CVar| #[trigger] pm.clos.contains_key(c) implies p.clos.contains_key(c) && sel_seq(
        p.clos[c],
        pm.clos[c],
    ) by {
        assert(clos_survivors_m(ms, gsm).contains_key(c));
        assert(ms.clos.contains_key(c));
        assert(!caps_killed_m(gsm, ms.clos[c]));
        assert(sel_seq(ss.clos[c], ms.clos[c]));
        if caps_killed(gs, ss.clos[c]) {
            let j = choose|j: int| 0 <= j < ss.clos[c].len() && killed(gs, #[trigger] ss.clos[c][j].0);
            assert(ms.clos[c][j].0.contains(ss.clos[c][j].0));
            lemma_killed_sel(gs, gsm, ms.clos[c][j].0, ss.clos[c][j].0);
            assert(caps_killed_m(gsm, ms.clos[c]));
        }
        assert(clos_survivors(ss, gs).contains_key(c));
    }
}

/// The explicit arguments come first: their groups are the groups of
/// their variables.
pub proof fn lemma_vars_prefix(ss: SState, args: Seq<(Var, bool)>, rest: Seq<(Group, bool)>)
    ensures
        forall|k: int|
            0 <= k < arg_vars(args).len() ==> k < (arg_groups(ss, args) + rest).len() && (arg_groups(ss, args)
                + rest)[k].0 == ss.vars[#[trigger] arg_vars(args)[k]],
{
    assert forall|k: int| 0 <= k < arg_vars(args).len() implies k < (arg_groups(ss, args) + rest).len() && (
    arg_groups(ss, args) + rest)[k].0 == ss.vars[#[trigger] arg_vars(args)[k]] by {
        assert((arg_groups(ss, args) + rest)[k] == arg_groups(ss, args)[k]);
    }
}

/// **Key lemma (static).** If `ss` selects `ms` and B1m accepts `i` in
/// `ms`, then B1 accepts `i` in `ss`, and the B1 state after `i` selects the
/// B1m state after `i`.
pub proof fn lemma_sel_post(ss: SState, ms: MState, i: Instr)
    requires
        sel(ss, ms),
        instr_ok_m(ms, i),
    ensures
        instr_ok(ss, i),
        sel(post(ss, i), post_m(ms, i)),
{
    let p = post(ss, i);
    let pm = post_m(ms, i);
    match i {
        Instr::Borrow { dst, x } => {
            assert forall|v: Var| #[trigger] pm.vars.contains_key(v) implies p.vars.contains_key(v) && pm.vars[v].contains(
                p.vars[v],
            ) by {
                if v != dst {
                    assert(ms.vars.contains_key(v));
                }
            }
        },
        Instr::Child { dst, src, label } => {
            assert forall|v: Var| #[trigger] pm.vars.contains_key(v) implies p.vars.contains_key(v) && pm.vars[v].contains(
                p.vars[v],
            ) by {
                if v != dst {
                    assert(ms.vars.contains_key(v));
                } else {
                    let h = ss.vars[src];
                    assert(ms.vars[src].contains(h));
                    lemma_imap_contains(ms.vars[src], |h: Group| Group { root: h.root, path: h.path.push(label) }, p.vars[v]);
                    assert(child_set(ms.vars[src], label).contains(p.vars[v]));
                }
            }
        },
        Instr::Copy { dst, src } => {
            assert forall|v: Var| #[trigger] pm.vars.contains_key(v) implies p.vars.contains_key(v) && pm.vars[v].contains(
                p.vars[v],
            ) by {
                if v != dst {
                    assert(ms.vars.contains_key(v));
                } else {
                    assert(ms.vars.contains_key(src));
                }
            }
        },
        Instr::Load { dst, held, .. } => {
            assert forall|v: Var| #[trigger] pm.vars.contains_key(v) implies p.vars.contains_key(v) && pm.vars[v].contains(
                p.vars[v],
            ) by {
                if v != dst {
                    assert(ms.vars.contains_key(v));
                } else {
                    assert(ms.vars.contains_key(held));
                }
            }
        },
        Instr::Read { .. } => {},
        Instr::Write { .. } => {},
        Instr::Call { args, ret } => {
            lemma_sel_args(ss, ms, args);
            lemma_sel_post_call(ss, ms, arg_groups(ss, args), arg_sets(ms, args), arg_vars(args), ret);
        },
        Instr::MkClosure { clo, caps } => {
            lemma_sel_args(ss, ms, caps);
            assert forall|c: CVar| #[trigger] pm.clos.contains_key(c) implies p.clos.contains_key(c) && sel_seq(
                p.clos[c],
                pm.clos[c],
            ) by {
                if c != clo {
                    assert(ms.clos.contains_key(c));
                }
            }
        },
        Instr::Invoke { clo, args, ret, once } => {
            lemma_sel_args(ss, ms, args);
            assert(sel_seq(ss.clos[clo], ms.clos[clo]));
            lemma_sel_seq_concat(arg_groups(ss, args), arg_sets(ms, args), ss.clos[clo], ms.clos[clo]);
            let cs = consume_s(ss, clo, once);
            let cm = consume_m(ms, clo, once);
            assert forall|c: CVar| #[trigger] cm.clos.contains_key(c) implies cs.clos.contains_key(c) && sel_seq(
                cs.clos[c],
                cm.clos[c],
            ) by {
                assert(ms.clos.contains_key(c));
            }
            assert(sel(cs, cm));
            lemma_vars_prefix(ss, args, ss.clos[clo]);
            lemma_sel_post_call(cs, cm, invoke_groups(ss, clo, args), invoke_sets(ms, clo, args), arg_vars(args), ret);
        },
        Instr::Alloc { x } => {},
        Instr::CopyClo { cdst, csrc } => {
            assert forall|c: CVar| #[trigger] pm.clos.contains_key(c) implies p.clos.contains_key(c) && sel_seq(
                p.clos[c],
                pm.clos[c],
            ) by {
                if c != cdst {
                    assert(ms.clos.contains_key(c));
                } else {
                    assert(ms.clos.contains_key(csrc));
                }
            }
        },
        Instr::CallClo { args, clos, ret } => {
            lemma_sel_args(ss, ms, args);
            lemma_sel_cat_clos(ss, ms, clos);
            lemma_sel_seq_concat(arg_groups(ss, args), arg_sets(ms, args), cat_clos(ss.clos, clos), cat_clos(ms.clos, clos));
            lemma_vars_prefix(ss, args, cat_clos(ss.clos, clos));
            lemma_sel_post_call(ss, ms, hcall_groups(ss, args, clos), hcall_sets(ms, args, clos), arg_vars(args), ret);
        },
        Instr::JoinClo { cdst, cs } => {
            assert forall|c: CVar| #[trigger] pm.clos.contains_key(c) implies p.clos.contains_key(c) && sel_seq(
                p.clos[c],
                pm.clos[c],
            ) by {
                if c != cdst {
                    assert(ms.clos.contains_key(c));
                } else {
                    assert(has_clos(ms.clos, cs));
                    lemma_sel_cat_clos(ss, ms, cs);
                    assert(has_clos(ss.clos, cs));
                }
            }
        },
        Instr::BorrowPath { dst, x, path } => {
            assert forall|v: Var| #[trigger] pm.vars.contains_key(v) implies p.vars.contains_key(v) && pm.vars[v].contains(
                p.vars[v],
            ) by {
                if v != dst {
                    assert(ms.vars.contains_key(v));
                }
            }
        },
        Instr::Free { x } => {
            assert forall|v: Var| #[trigger] pm.vars.contains_key(v) implies p.vars.contains_key(v) && pm.vars[v].contains(
                p.vars[v],
            ) by {
                assert(ms.vars.contains_key(v));
                assert(ms.vars[v].contains(ss.vars[v]));
                assert(ss.vars[v].root != x);
            }
            assert forall|c: CVar| #[trigger] pm.clos.contains_key(c) implies p.clos.contains_key(c) && sel_seq(
                p.clos[c],
                pm.clos[c],
            ) by {
                assert(ms.clos.contains_key(c));
                assert(sel_seq(ss.clos[c], ms.clos[c]));
                assert forall|j: int| 0 <= j < ss.clos[c].len() implies (#[trigger] ss.clos[c][j]).0.root != x by {
                    assert(ms.clos[c][j].0.contains(ss.clos[c][j].0));
                }
            }
        },
    }
}

// ---------------------------------------------------------------------------
// Soundness
// ---------------------------------------------------------------------------

/// Along an accepted run, a B1 state that the run gives keeps the
/// invariant and selects the B1m state of the node. It returns that state.
pub proof fn lemma_cfg_inv_along_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ann: Seq<MState>,
    path: Seq<nat>,
    trace: Seq<DState>,
    k: nat,
) -> (ss: SState)
    requires
        inv(trace[0], ss0),
        sel(ss0, ms0),
        cfg_check_m(cfg, ms0, ann),
        is_cfg_trace(cfg, path, trace),
        k < trace.len(),
    ensures
        inv(trace[k as int], ss),
        sel(ss, ann[path[k as int] as int]),
    decreases k,
{
    if k == 0 {
        lemma_sel_sub(ss0, ann[0], ms0);
        ss0
    } else {
        let km = (k - 1) as int;
        let ss1 = lemma_cfg_inv_along_m(cfg, ss0, ms0, ann, path, trace, km as nat);
        let n = path[km] as int;
        assert(path[km] < cfg.len());
        let i = cfg[n].instr;
        assert(instr_ok_m(ann[n], i));
        lemma_sel_post(ss1, ann[n], i);
        assert(step(trace[km], i, trace[km + 1]));
        lemma_preserve(trace[km], ss1, i, trace[km + 1]);
        assert(cfg[n].succs.contains(path[km + 1]));
        let j = choose|j: int| 0 <= j < cfg[n].succs.len() && cfg[n].succs[j] == path[km + 1];
        assert(sub_m(ann[cfg[n].succs[j] as int], post_m(ann[n], i)));
        lemma_sel_sub(post(ss1, i), ann[path[k as int] as int], post_m(ann[n], i));
        post(ss1, i)
    }
}

/// **Soundness of B1m.** If B1m accepts the CFG, then no run that follows
/// the CFG edges, from a state with a B1 state that selects the start state,
/// has UB.
pub proof fn cfg_soundness_m(
    cfg: Cfg,
    ss0: SState,
    ms0: MState,
    ann: Seq<MState>,
    path: Seq<nat>,
    trace: Seq<DState>,
)
    requires
        inv(trace[0], ss0),
        sel(ss0, ms0),
        cfg_check_m(cfg, ms0, ann),
        is_cfg_trace(cfg, path, trace),
    ensures
        forall|k: int| 0 <= k < trace.len() ==> !#[trigger] ub(trace[k], cfg[path[k] as int].instr),
{
    assert forall|k: int| 0 <= k < trace.len() implies !#[trigger] ub(trace[k], cfg[path[k] as int].instr) by {
        let ss = lemma_cfg_inv_along_m(cfg, ss0, ms0, ann, path, trace, k as nat);
        let n = path[k] as int;
        assert(path[k] < cfg.len());
        assert(instr_ok_m(ann[n], cfg[n].instr));
        lemma_sel_post(ss, ann[n], cfg[n].instr);
        lemma_no_ub(trace[k], ss, cfg[n].instr);
    }
}

// ---------------------------------------------------------------------------
// B1 is a special case
// ---------------------------------------------------------------------------

/// The B1m state of a B1 state: each group as a set of one group.
pub open spec fn lift(ss: SState) -> MState {
    MState {
        locals: ss.locals,
        vars: Map::new(ss.vars.dom(), |v: Var| iset![ss.vars[v]]),
        clos: Map::new(
            ss.clos.dom(),
            |c: CVar| Seq::new(ss.clos[c].len(), |j: int| (iset![ss.clos[c][j].0], ss.clos[c][j].1)),
        ),
    }
}

/// A B1 state selects its own lift.
pub proof fn lemma_sel_lift(ss: SState)
    ensures
        sel(ss, lift(ss)),
{
    let m = lift(ss);
    assert forall|c: CVar| #[trigger] m.clos.contains_key(c) implies ss.clos.contains_key(c) && sel_seq(
        ss.clos[c],
        m.clos[c],
    ) by {
        assert forall|k: int| #![trigger ss.clos[c][k]] 0 <= k < ss.clos[c].len() implies m.clos[c][k].0.contains(
            ss.clos[c][k].0,
        ) && m.clos[c][k].1 == ss.clos[c][k].1 by {}
    }
}

} // verus!
