//! # B1rc. Shared `rc` objects that their handles keep alive
//!
//! Weft has `rc` groups (ADR 0003): an `Rc<T>` handle points to a shared
//! object, and the object goes away with its last handle. A reference
//! through a handle `h` (`&h.items[i]`) points into the object. The checker
//! gives it two kinds of places: a place below the group root of `T`
//! (`T.items[]`), and the handle place `h.*`. A change of the group (through
//! any handle) kills it by rule 3 on the group place. A new value, a move or
//! the end of `h` kills it through the handle place. The end of another
//! handle of the same object does not kill it.
//!
//! B1 cannot show this: ownership in B1 is a forest, and an object with two
//! handles has no single owner. B1rc adds the shared objects:
//!
//! * The run state (`RState`) is a B1 state `v` plus the objects `og` (each
//!   object with its group root) and the handles `held` (the object that
//!   each handle local holds now). An object is a root of the forest. The
//!   state names it with the ghost local `k + a` (`a` is its address), above
//!   each real local and each group root.
//! * A run can, at each point, make an allocation with no owner into a new
//!   object (`adopt`: the result of `Rc.new`), give a handle with no object
//!   an object of its group (`init`: `Rc.new`, `clone`, a handle that a
//!   call gives back), and free an object that no handle holds (`gc`: the
//!   end of its last handle). `gc` is the B1 free of the ghost local.
//! * A call can take the object away from a handle whose local is a mutable
//!   argument (`fp_handle`), and the free of a handle local takes its object
//!   away. Each other step keeps the handles.
//! * A borrow through handle `h` (a node of `rb`) is a B1 `BorrowPath` from
//!   the object that `h` holds now.
//!
//! The checker is B1m (`multi.rs`) on the same CFG, unchanged. A borrow
//! through `h` is a `BorrowPath` of the group root `r` of `h`, and the
//! successor gives the reference a set with `r.path` and a group of `h`
//! below its root (`h.*`): the dependency on the handle. `tr` reads a set of
//! groups in a run state: a group of a real local, or `k + held[h]` plus
//! the path of a group `r.path`, for each handle `h` of the set that holds an
//! object of group `r`. So a reference with groups `{T.items*, a.*, b.*}`
//! can point into the object of `a` or into the object of `b`.
//!
//! The proof reduces to B1, as B1m does: a B1 state of the run (with the
//! ghost locals) selects `tr` of the B1m state (`sel_rc`). A B1m kill of
//! `r.p` covers each object of group `r`, so it covers the B1 kill in the
//! object that a run selects (`lemma_killed_cov`). A free or a call that
//! takes the object away from `h` kills each set with a group of `h` below
//! its root, so no valid reference depends on a handle that lost its object
//! (`lemma_call_removed`). An object that no handle holds has no valid
//! reference, so `gc` is a B1 free with no kill (`lemma_gc`).
//!
//! A move of a handle is a call with a mutable argument whose set has only
//! the root group of the handle: the call can take the object away
//! (`lemma_cell_fp`, `thm_cell_moves_rc`).
//!
//! Main theorem: `cfg_soundness_rc`.

use vstd::prelude::*;
use crate::model::*;
use crate::soundness::*;
use crate::cfg::*;
use crate::multi::*;

verus! {

// ---------------------------------------------------------------------------
// The run state
// ---------------------------------------------------------------------------

/// The run state of B1rc: a B1 state, the objects with their group roots,
/// and the object that each handle local holds now.
pub struct RState {
    /// The B1 state. Its locals are the real locals (below `k`) and one
    /// ghost local `k + a` for each object at address `a`.
    pub v: DState,
    /// The object that each handle local holds now.
    pub held: Map<Local, Addr>,
    /// The objects, each with the group root of its type.
    pub og: Map<Addr, Local>,
}

/// The parameters: each group root of `rr` is below `k`; each handle local
/// of `hg` is below `k`, is not a group root, and has a group root.
pub open spec fn params_ok(k: nat, rr: Set<Local>, hg: Map<Local, Local>) -> bool {
    &&& forall|r: Local| #[trigger] rr.contains(r) ==> r < k
    &&& forall|h: Local| #[trigger] hg.contains_key(h) ==> h < k && !rr.contains(h) && rr.contains(hg[h])
}

/// The ghost locals are the objects: `k + a` is the local of the object at `a`.
pub open spec fn ghosts_ok(k: nat, rs: RState) -> bool {
    &&& forall|a: Addr| #[trigger] rs.og.contains_key(a) ==> rs.v.locals.contains_key(k + a) && rs.v.locals[k + a] == a
    &&& forall|x: Local| #[trigger] rs.v.locals.contains_key(x) && x >= k ==> rs.og.contains_key((x - k) as nat)
}

/// The run state is well formed: the ghost locals are the objects, no real
/// local is a group root, each object has a group root, and each handle is
/// a real local that holds an object of its group.
pub open spec fn rc_wf(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState) -> bool {
    &&& ghosts_ok(k, rs)
    &&& forall|x: Local| #[trigger] rs.v.locals.contains_key(x) && x < k ==> !rr.contains(x)
    &&& forall|a: Addr| #[trigger] rs.og.contains_key(a) ==> rr.contains(rs.og[a])
    &&& forall|h: Local| #[trigger] rs.held.contains_key(h) ==> h < k && rs.v.locals.contains_key(h) && hg.contains_key(h)
        && rs.og.contains_key(rs.held[h]) && rs.og[rs.held[h]] == hg[h]
}

// ---------------------------------------------------------------------------
// The groups of the run
// ---------------------------------------------------------------------------

/// `g` is a group in the object that handle `h` holds: the set `s` has a
/// group of `h` below its root (the handle place `h.*`) and the group of
/// the object root with the path of `g`.
pub open spec fn wit(k: nat, rs: RState, s: ISet<Group>, g: Group, h: Local, q: Seq<Label>) -> bool {
    &&& q.len() > 0
    &&& s.contains(Group { root: h, path: q })
    &&& rs.held.contains_key(h)
    &&& g.root == k + rs.held[h]
    &&& s.contains(Group { root: rs.og[rs.held[h]], path: g.path })
}

/// `g` is a group of the set `s` in the run state `rs`: a group of a real
/// local of `s`, or a group in an object that a handle of `s` holds.
pub open spec fn tr_g(k: nat, rr: Set<Local>, rs: RState, s: ISet<Group>, g: Group) -> bool {
    ||| (g.root < k && !rr.contains(g.root) && s.contains(g))
    ||| (exists|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g, h, q))
}

/// The groups of the set `s` in the run state `rs`.
pub open spec fn tr_set(k: nat, rr: Set<Local>, rs: RState, s: ISet<Group>) -> ISet<Group> {
    ISet::new(|g: Group| tr_g(k, rr, rs, s, g))
}

/// The groups of each set of `gs` in the run state `rs`, with the modes.
pub open spec fn tr_seq(k: nat, rr: Set<Local>, rs: RState, gs: Seq<(ISet<Group>, bool)>) -> Seq<(ISet<Group>, bool)> {
    Seq::new(gs.len(), |j: int| (tr_set(k, rr, rs, gs[j].0), gs[j].1))
}

/// The B1m state `ms` in the run state `rs`: the locals of the run, and
/// each set with the groups of the run.
pub open spec fn tr(k: nat, rr: Set<Local>, rs: RState, ms: MState) -> MState {
    MState {
        locals: rs.v.locals.dom(),
        vars: Map::new(ms.vars.dom(), |v: Var| tr_set(k, rr, rs, ms.vars[v])),
        clos: Map::new(ms.clos.dom(), |c: CVar| tr_seq(k, rr, rs, ms.clos[c])),
    }
}

/// The real locals of the run are the locals of `ms` that are not group roots.
pub open spec fn lok(k: nat, rr: Set<Local>, rs: RState, ms: MState) -> bool {
    forall|x: Local|
        #![trigger ms.locals.contains(x)]
        #![trigger rs.v.locals.contains_key(x)]
        x < k && !rr.contains(x) ==> (ms.locals.contains(x) <==> rs.v.locals.contains_key(x))
}

/// The B1 state `ss` selects the B1m state `ms` in the run state `rs`.
pub open spec fn sel_rc(k: nat, rr: Set<Local>, rs: RState, ss: SState, ms: MState) -> bool {
    &&& sel(ss, tr(k, rr, rs, ms))
    &&& lok(k, rr, rs, ms)
}

/// The group of the checker for a group of the run: the same group for a
/// real local, the group root of the object for a ghost local.
pub open spec fn orig(k: nat, rs: RState, g: Group) -> Group {
    if g.root < k {
        g
    } else {
        Group { root: rs.og[(g.root - k) as nat], path: g.path }
    }
}

/// The set `gs2` of the run covers the sets `gs` of the checker: the same
/// modes, and the group of the checker of each group of `gs2` is in `gs`.
pub open spec fn covered(k: nat, rs: RState, gs2: Seq<(ISet<Group>, bool)>, gs: Seq<(ISet<Group>, bool)>) -> bool {
    &&& gs2.len() == gs.len()
    &&& forall|j: int| #![trigger gs2[j]] 0 <= j < gs2.len() ==> gs2[j].1 == gs[j].1
    &&& forall|j: int, m: Group| 0 <= j < gs2.len() && #[trigger] gs2[j].0.contains(m) ==> gs[j].0.contains(orig(k, rs, m))
}

// ---------------------------------------------------------------------------
// The groups of the run: lemmas
// ---------------------------------------------------------------------------

/// The members of `tr_set`.
pub proof fn lemma_tr_set(k: nat, rr: Set<Local>, rs: RState, s: ISet<Group>)
    ensures
        forall|g: Group| #[trigger] tr_set(k, rr, rs, s).contains(g) <==> tr_g(k, rr, rs, s, g),
{
    broadcast use vstd::iset::lemma_iset_new;
}

/// The group of the checker of a group of the run is in the set, with the
/// same path.
pub proof fn lemma_orig(k: nat, rr: Set<Local>, rs: RState, s: ISet<Group>, g: Group)
    requires
        tr_g(k, rr, rs, s, g),
    ensures
        s.contains(orig(k, rs, g)),
        orig(k, rs, g).path == g.path,
        g.root < k ==> s.contains(g),
{
    if g.root < k {
        if !(g.root < k && !rr.contains(g.root) && s.contains(g)) {
            let (h, q) = choose|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g, h, q);
        }
    } else {
        let (h, q) = choose|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g, h, q);
        assert((g.root - k) as nat == rs.held[h]);
    }
}

/// Rule 3 on the groups of the run gives rule 3 on the groups of the checker.
pub proof fn lemma_strict_orig(k: nat, rs: RState, g: Group, m: Group)
    requires
        strict_child(g, m),
    ensures
        strict_child(orig(k, rs, g), orig(k, rs, m)),
{
}

/// The sets of the run of `gs` cover `gs`.
pub proof fn lemma_tr_seq_cov(k: nat, rr: Set<Local>, rs: RState, gs: Seq<(ISet<Group>, bool)>)
    ensures
        covered(k, rs, tr_seq(k, rr, rs, gs), gs),
{
    let t = tr_seq(k, rr, rs, gs);
    assert forall|j: int, m: Group| 0 <= j < t.len() && #[trigger] t[j].0.contains(m) implies gs[j].0.contains(
        orig(k, rs, m),
    ) by {
        lemma_tr_set(k, rr, rs, gs[j].0);
        lemma_orig(k, rr, rs, gs[j].0, m);
    }
}

/// A kill on the sets of the run is a kill on the sets of the checker.
pub proof fn lemma_killed_cov(
    k: nat,
    rs: RState,
    gs2: Seq<(ISet<Group>, bool)>,
    gs: Seq<(ISet<Group>, bool)>,
    vs: Seq<Var>,
    own: Option<Var>,
    t: ISet<Group>,
    s: ISet<Group>,
)
    requires
        covered(k, rs, gs2, gs),
        forall|g: Group| #[trigger] t.contains(g) ==> s.contains(orig(k, rs, g)),
        killed_mo(gs2, vs, own, t),
    ensures
        killed_mo(gs, vs, own, s),
{
    let (j, m, g) = choose|j: int, m: Group, g: Group|
        #![trigger gs2[j], strict_child(g, m)]
        0 <= j < gs2.len() && gs2[j].1 && !is_own(vs, own, j) && gs2[j].0.contains(m) && t.contains(g)
            && strict_child(g, m);
    assert(gs2[j].1 == gs[j].1);
    lemma_strict_orig(k, rs, g, m);
    let om = orig(k, rs, m);
    let og = orig(k, rs, g);
    assert(0 <= j < gs.len() && gs[j].1 && !is_own(vs, own, j) && gs[j].0.contains(om) && s.contains(og)
        && strict_child(og, om));
}

/// A kill of a captured set on the sets of the run is a kill on the sets
/// of the checker.
pub proof fn lemma_killed_m_cov(
    k: nat,
    rs: RState,
    gs2: Seq<(ISet<Group>, bool)>,
    gs: Seq<(ISet<Group>, bool)>,
    t: ISet<Group>,
    s: ISet<Group>,
)
    requires
        covered(k, rs, gs2, gs),
        forall|g: Group| #[trigger] t.contains(g) ==> s.contains(orig(k, rs, g)),
        killed_m(gs2, t),
    ensures
        killed_m(gs, s),
{
    let (j, m, g) = choose|j: int, m: Group, g: Group|
        #![trigger gs2[j], strict_child(g, m)]
        0 <= j < gs2.len() && gs2[j].1 && gs2[j].0.contains(m) && t.contains(g) && strict_child(g, m);
    assert(gs2[j].1 == gs[j].1);
    lemma_strict_orig(k, rs, g, m);
    let om = orig(k, rs, m);
    let og = orig(k, rs, g);
    assert(0 <= j < gs.len() && gs[j].1 && gs[j].0.contains(om) && s.contains(og) && strict_child(og, om));
}

/// The groups of the run of a set cover the set.
pub proof fn lemma_tr_set_cov(k: nat, rr: Set<Local>, rs: RState, s: ISet<Group>)
    ensures
        forall|g: Group| #[trigger] tr_set(k, rr, rs, s).contains(g) ==> s.contains(orig(k, rs, g)),
{
    lemma_tr_set(k, rr, rs, s);
    assert forall|g: Group| #[trigger] tr_set(k, rr, rs, s).contains(g) implies s.contains(orig(k, rs, g)) by {
        lemma_orig(k, rr, rs, s, g);
    }
}

/// `tr_seq` of a concatenation.
pub proof fn lemma_tr_seq_concat(k: nat, rr: Set<Local>, rs: RState, a: Seq<(ISet<Group>, bool)>, b: Seq<(ISet<Group>, bool)>)
    ensures
        tr_seq(k, rr, rs, a + b) == tr_seq(k, rr, rs, a) + tr_seq(k, rr, rs, b),
{
    assert(tr_seq(k, rr, rs, a + b) =~= tr_seq(k, rr, rs, a) + tr_seq(k, rr, rs, b));
}

/// The argument sets of `tr(ms)` are the sets of the run of the argument
/// sets of `ms`.
pub proof fn lemma_arg_sets_tr(k: nat, rr: Set<Local>, rs: RState, ms: MState, args: Seq<(Var, bool)>)
    requires
        forall|j: int| 0 <= j < args.len() ==> ms.vars.contains_key(#[trigger] args[j].0),
    ensures
        arg_sets(tr(k, rr, rs, ms), args) == tr_seq(k, rr, rs, arg_sets(ms, args)),
{
    let a = arg_sets(tr(k, rr, rs, ms), args);
    let b = tr_seq(k, rr, rs, arg_sets(ms, args));
    assert forall|j: int| 0 <= j < a.len() implies a[j] == b[j] by {
        assert(ms.vars.contains_key(args[j].0));
    }
    assert(a =~= b);
}

/// The captured sets of `tr(ms)` are the sets of the run of the captured
/// sets of `ms`, one closure value after the other.
pub proof fn lemma_cat_tr(k: nat, rr: Set<Local>, rs: RState, ms: MState, cs: Seq<CVar>)
    requires
        forall|j: int| 0 <= j < cs.len() ==> ms.clos.contains_key(#[trigger] cs[j]),
    ensures
        cat_clos(tr(k, rr, rs, ms).clos, cs) == tr_seq(k, rr, rs, cat_clos(ms.clos, cs)),
    decreases cs.len(),
{
    if cs.len() == 0 {
        assert(tr_seq(k, rr, rs, cat_clos(ms.clos, cs)) =~= Seq::<(ISet<Group>, bool)>::empty());
    } else {
        let init = cs.drop_last();
        assert forall|j: int| 0 <= j < init.len() implies ms.clos.contains_key(#[trigger] init[j]) by {
            assert(init[j] == cs[j]);
        }
        lemma_cat_tr(k, rr, rs, ms, init);
        assert(ms.clos.contains_key(cs[cs.len() - 1]));
        lemma_tr_seq_concat(k, rr, rs, cat_clos(ms.clos, init), ms.clos[cs.last()]);
    }
}

// ---------------------------------------------------------------------------
// The checker on the groups of the run
// ---------------------------------------------------------------------------

/// The instruction names no group root and no ghost local.
pub open spec fn plain_instr(k: nat, rr: Set<Local>, i: Instr) -> bool {
    match i {
        Instr::Borrow { x, .. } => x < k && !rr.contains(x),
        Instr::BorrowPath { x, .. } => x < k && !rr.contains(x),
        Instr::Alloc { x } => x < k && !rr.contains(x),
        Instr::Free { x } => x < k && !rr.contains(x),
        _ => true,
    }
}

/// The argument sets of a call, an invoke or a call with closure values:
/// the explicit arguments, then the captured sets.
pub open spec fn eff_sets(ms: MState, i: Instr) -> Seq<(ISet<Group>, bool)> {
    match i {
        Instr::Call { args, .. } => arg_sets(ms, args),
        Instr::Invoke { clo, args, .. } => invoke_sets(ms, clo, args),
        Instr::CallClo { args, clos, .. } => hcall_sets(ms, args, clos),
        _ => Seq::empty(),
    }
}

/// The instruction is a call with a returned reference.
pub open spec fn has_ret(i: Instr) -> bool {
    match i {
        Instr::Call { ret, .. } => ret is Some,
        Instr::Invoke { ret, .. } => ret is Some,
        Instr::CallClo { ret, .. } => ret is Some,
        _ => false,
    }
}

/// No mutable argument set has the root group of a handle local: the call
/// cannot give a handle a new object.
pub open spec fn no_cell_mut(hg: Map<Local, Local>, gs: Seq<(ISet<Group>, bool)>) -> bool {
    forall|j: int, h: Local|
        #![trigger gs[j], hg.contains_key(h)]
        0 <= j < gs.len() && gs[j].1 && hg.contains_key(h) ==> !gs[j].0.contains(Group { root: h, path: Seq::empty() })
}

/// The anchor rule on the sets of the run.
pub proof fn lemma_ret_ok_tr(k: nat, rr: Set<Local>, rs: RState, gs: Seq<(ISet<Group>, bool)>, vs: Seq<Var>, ret: Option<Ret>)
    requires
        ret_ok_m(gs, vs, ret),
    ensures
        ret_ok_m(tr_seq(k, rr, rs, gs), vs, ret),
{
    if let Some(r) = ret {
        let t = tr_seq(k, rr, rs, gs);
        let s = gs[r.arg as int].0;
        lemma_tr_set(k, rr, rs, s);
        assert forall|g: Group| #[trigger] t[r.arg as int].0.contains(g) implies r.up <= g.path.len() by {
            lemma_orig(k, rr, rs, s, g);
        }
        let ta = anchor_set(tr_set(k, rr, rs, s), r.up);
        let sa = anchor_set(s, r.up);
        lemma_tr_seq_cov(k, rr, rs, gs);
        assert forall|g: Group| #[trigger] ta.contains(g) implies sa.contains(orig(k, rs, g)) by {
            lemma_imap_contains(tr_set(k, rr, rs, s), |h: Group| anchor_group(h, r.up), g);
            let g0 = choose|g0: Group| tr_set(k, rr, rs, s).contains(g0) && g == anchor_group(g0, r.up);
            lemma_orig(k, rr, rs, s, g0);
            assert(orig(k, rs, g) == anchor_group(orig(k, rs, g0), r.up));
            lemma_imap_contains(s, |h: Group| anchor_group(h, r.up), orig(k, rs, g));
        }
        if killed_mo(t, vs, ret_own(vs, r), ta) {
            lemma_killed_cov(k, rs, t, gs, vs, ret_own(vs, r), ta, sa);
        }
    }
}

/// The variables and closure values of `tr(ms)` are those of `ms`.
pub proof fn lemma_tr_doms(k: nat, rr: Set<Local>, rs: RState, ms: MState)
    ensures
        tr(k, rr, rs, ms).vars.dom() == ms.vars.dom(),
        tr(k, rr, rs, ms).clos.dom() == ms.clos.dom(),
        forall|v: Var| #[trigger] ms.vars.contains_key(v) ==> tr(k, rr, rs, ms).vars[v] == tr_set(k, rr, rs, ms.vars[v]),
        forall|c: CVar| #[trigger] ms.clos.contains_key(c) ==> tr(k, rr, rs, ms).clos[c] == tr_seq(k, rr, rs, ms.clos[c]),
{
}

/// The invoke sets of `tr(ms)`.
pub proof fn lemma_invoke_sets_tr(k: nat, rr: Set<Local>, rs: RState, ms: MState, clo: CVar, args: Seq<(Var, bool)>)
    requires
        forall|j: int| 0 <= j < args.len() ==> ms.vars.contains_key(#[trigger] args[j].0),
        ms.clos.contains_key(clo),
    ensures
        invoke_sets(tr(k, rr, rs, ms), clo, args) == tr_seq(k, rr, rs, invoke_sets(ms, clo, args)),
{
    lemma_arg_sets_tr(k, rr, rs, ms, args);
    lemma_tr_seq_concat(k, rr, rs, arg_sets(ms, args), ms.clos[clo]);
}

/// The sets of a call with closure values of `tr(ms)`.
pub proof fn lemma_hcall_sets_tr(k: nat, rr: Set<Local>, rs: RState, ms: MState, args: Seq<(Var, bool)>, cs: Seq<CVar>)
    requires
        forall|j: int| 0 <= j < args.len() ==> ms.vars.contains_key(#[trigger] args[j].0),
        forall|j: int| 0 <= j < cs.len() ==> ms.clos.contains_key(#[trigger] cs[j]),
    ensures
        hcall_sets(tr(k, rr, rs, ms), args, cs) == tr_seq(k, rr, rs, hcall_sets(ms, args, cs)),
{
    lemma_arg_sets_tr(k, rr, rs, ms, args);
    lemma_cat_tr(k, rr, rs, ms, cs);
    lemma_tr_seq_concat(k, rr, rs, arg_sets(ms, args), cat_clos(ms.clos, cs));
}

/// If B1m accepts `i` in `ms`, it accepts `i` in `tr(ms)`.
pub proof fn lemma_tr_instr_ok(k: nat, rr: Set<Local>, rs: RState, ms: MState, i: Instr)
    requires
        lok(k, rr, rs, ms),
        plain_instr(k, rr, i),
        instr_ok_m(ms, i),
    ensures
        instr_ok_m(tr(k, rr, rs, ms), i),
{
    let t = tr(k, rr, rs, ms);
    lemma_tr_doms(k, rr, rs, ms);
    match i {
        Instr::Call { args, ret } => {
            lemma_arg_sets_tr(k, rr, rs, ms, args);
            lemma_ret_ok_tr(k, rr, rs, arg_sets(ms, args), arg_vars(args), ret);
        },
        Instr::Invoke { clo, args, ret, .. } => {
            lemma_invoke_sets_tr(k, rr, rs, ms, clo, args);
            lemma_ret_ok_tr(k, rr, rs, invoke_sets(ms, clo, args), arg_vars(args), ret);
        },
        Instr::CallClo { args, clos, ret } => {
            lemma_hcall_sets_tr(k, rr, rs, ms, args, clos);
            lemma_ret_ok_tr(k, rr, rs, hcall_sets(ms, args, clos), arg_vars(args), ret);
        },
        _ => {},
    }
}

// ---------------------------------------------------------------------------
// The checker state after an instruction, on the groups of the run
// ---------------------------------------------------------------------------

/// Each reference and each closure value of `b` is in `a`, and each group
/// of `a` for it is a group of the run of its set in `b`.
pub open spec fn under(k: nat, rr: Set<Local>, rs: RState, a: MState, b: MState) -> bool {
    &&& forall|v: Var| #[trigger] b.vars.contains_key(v) ==> a.vars.contains_key(v)
    &&& forall|v: Var, g: Group| b.vars.contains_key(v) && #[trigger] a.vars[v].contains(g) ==> tr_g(k, rr, rs, b.vars[v], g)
    &&& forall|c: CVar| #[trigger] b.clos.contains_key(c) ==> a.clos.contains_key(c) && a.clos[c].len() == b.clos[c].len()
    &&& forall|c: CVar, j: int| b.clos.contains_key(c) && 0 <= j < b.clos[c].len() ==> #[trigger] a.clos[c][j].1 == b.clos[c][j].1
    &&& forall|c: CVar, j: int, g: Group|
        b.clos.contains_key(c) && 0 <= j < b.clos[c].len() && #[trigger] a.clos[c][j].0.contains(g) ==> tr_g(k, rr, rs, b.clos[c][j].0, g)
}

/// The groups of the run of `s` with the labels `path` added are groups
/// of the run of the extended set.
pub proof fn lemma_ext_tr(k: nat, rr: Set<Local>, rs: RState, s: ISet<Group>, path: Seq<Label>, g: Group)
    requires
        ext_set(tr_set(k, rr, rs, s), path).contains(g),
    ensures
        tr_g(k, rr, rs, ext_set(s, path), g),
{
    let f = |h: Group| Group { root: h.root, path: h.path + path };
    lemma_imap_contains(tr_set(k, rr, rs, s), f, g);
    let g0 = choose|g0: Group| tr_set(k, rr, rs, s).contains(g0) && g == f(g0);
    lemma_tr_set(k, rr, rs, s);
    if g0.root < k && !rr.contains(g0.root) && s.contains(g0) {
        lemma_imap_contains(s, f, g);
    } else {
        let (h, q) = choose|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g0, h, q);
        let hq = Group { root: h, path: q };
        let ro = Group { root: rs.og[rs.held[h]], path: g0.path };
        lemma_imap_contains(s, f, f(hq));
        lemma_imap_contains(s, f, f(ro));
        assert(f(ro) == Group { root: rs.og[rs.held[h]], path: g.path });
        assert(wit(k, rs, ext_set(s, path), g, h, q + path));
    }
}

/// The same for one label.
pub proof fn lemma_child_tr(k: nat, rr: Set<Local>, rs: RState, s: ISet<Group>, label: Label, g: Group)
    requires
        child_set(tr_set(k, rr, rs, s), label).contains(g),
    ensures
        tr_g(k, rr, rs, child_set(s, label), g),
{
    let f = |h: Group| Group { root: h.root, path: h.path.push(label) };
    lemma_imap_contains(tr_set(k, rr, rs, s), f, g);
    let g0 = choose|g0: Group| tr_set(k, rr, rs, s).contains(g0) && g == f(g0);
    lemma_tr_set(k, rr, rs, s);
    if g0.root < k && !rr.contains(g0.root) && s.contains(g0) {
        lemma_imap_contains(s, f, g);
    } else {
        let (h, q) = choose|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g0, h, q);
        let hq = Group { root: h, path: q };
        let ro = Group { root: rs.og[rs.held[h]], path: g0.path };
        lemma_imap_contains(s, f, f(hq));
        lemma_imap_contains(s, f, f(ro));
        assert(wit(k, rs, child_set(s, label), g, h, q.push(label)));
    }
}

/// A call: the state after the call on the sets of the run is under the
/// state after the call on the sets of the checker.
pub proof fn lemma_under_call(
    k: nat,
    rr: Set<Local>,
    rs: RState,
    b: MState,
    gs: Seq<(ISet<Group>, bool)>,
    vs: Seq<Var>,
    ret: Option<Ret>,
)
    requires
        match ret {
            Some(r) => r.arg < gs.len(),
            None => true,
        },
    ensures
        under(k, rr, rs, post_call_m(tr(k, rr, rs, b), tr_seq(k, rr, rs, gs), vs, ret), post_call_m(b, gs, vs, ret)),
{
    let t = tr(k, rr, rs, b);
    let tg = tr_seq(k, rr, rs, gs);
    let pa = post_call_m(t, tg, vs, ret);
    let pb = post_call_m(b, gs, vs, ret);
    lemma_tr_doms(k, rr, rs, b);
    lemma_tr_seq_cov(k, rr, rs, gs);
    assert forall|v: Var| #[trigger] pb.vars.contains_key(v) implies pa.vars.contains_key(v) && (forall|g: Group|
        #[trigger] pa.vars[v].contains(g) ==> tr_g(k, rr, rs, pb.vars[v], g)) by {
        let is_ret = match ret {
            Some(r) => r.dst == v,
            None => false,
        };
        if is_ret {
            let r = ret->0;
            assert forall|g: Group| #[trigger] pa.vars[v].contains(g) implies tr_g(k, rr, rs, pb.vars[v], g) by {
                lemma_ext_tr(k, rr, rs, gs[r.arg as int].0, r.path, g);
            }
        } else {
            assert(survivors_m(b, gs, vs).contains_key(v));
            assert(b.vars.contains_key(v));
            lemma_tr_set_cov(k, rr, rs, b.vars[v]);
            if killed_mo(tg, vs, Some(v), tr_set(k, rr, rs, b.vars[v])) {
                lemma_killed_cov(k, rs, tg, gs, vs, Some(v), tr_set(k, rr, rs, b.vars[v]), b.vars[v]);
            }
            assert(survivors_m(t, tg, vs).contains_key(v));
            lemma_tr_set(k, rr, rs, b.vars[v]);
        }
    }
    assert forall|c: CVar| #[trigger] pb.clos.contains_key(c) implies pa.clos.contains_key(c) && pa.clos[c]
        == tr_seq(k, rr, rs, pb.clos[c]) by {
        assert(clos_survivors_m(b, gs).contains_key(c));
        assert(b.clos.contains_key(c));
        if caps_killed_m(tg, tr_seq(k, rr, rs, b.clos[c])) {
            let j = choose|j: int| 0 <= j < tr_seq(k, rr, rs, b.clos[c]).len() && killed_m(tg, #[trigger] tr_seq(k, rr, rs, b.clos[c])[j].0);
            lemma_tr_set_cov(k, rr, rs, b.clos[c][j].0);
            lemma_killed_m_cov(k, rs, tg, gs, tr_set(k, rr, rs, b.clos[c][j].0), b.clos[c][j].0);
            assert(caps_killed_m(gs, b.clos[c]));
        }
        assert(clos_survivors_m(t, tg).contains_key(c));
    }
    assert forall|c: CVar, j: int, g: Group|
        pb.clos.contains_key(c) && 0 <= j < pb.clos[c].len() && #[trigger] pa.clos[c][j].0.contains(g) implies tr_g(
        k, rr, rs, pb.clos[c][j].0, g) by {
        lemma_tr_set(k, rr, rs, pb.clos[c][j].0);
    }
}

/// `under` for a state whose sets are the sets of the run of the other.
pub proof fn lemma_under_tr(k: nat, rr: Set<Local>, rs: RState, a: MState, b: MState)
    requires
        a.vars.dom() == b.vars.dom(),
        a.clos.dom() == b.clos.dom(),
        forall|v: Var| #[trigger] b.vars.contains_key(v) ==> a.vars[v] == tr_set(k, rr, rs, b.vars[v]),
        forall|c: CVar| #[trigger] b.clos.contains_key(c) ==> a.clos[c] == tr_seq(k, rr, rs, b.clos[c]),
    ensures
        under(k, rr, rs, a, b),
{
    assert forall|v: Var, g: Group| b.vars.contains_key(v) && #[trigger] a.vars[v].contains(g) implies tr_g(
        k, rr, rs, b.vars[v], g) by {
        lemma_tr_set(k, rr, rs, b.vars[v]);
    }
    assert forall|c: CVar, j: int, g: Group|
        b.clos.contains_key(c) && 0 <= j < b.clos[c].len() && #[trigger] a.clos[c][j].0.contains(g) implies tr_g(
        k, rr, rs, b.clos[c][j].0, g) by {
        lemma_tr_set(k, rr, rs, b.clos[c][j].0);
    }
}

/// `tr` of a one-shot consume is the consume of `tr`.
pub proof fn lemma_consume_tr(k: nat, rr: Set<Local>, rs: RState, ms: MState, clo: CVar, once: bool)
    ensures
        consume_m(tr(k, rr, rs, ms), clo, once) == tr(k, rr, rs, consume_m(ms, clo, once)),
{
    if once {
        assert(consume_m(tr(k, rr, rs, ms), clo, once).clos =~= tr(k, rr, rs, consume_m(ms, clo, once)).clos);
        assert(consume_m(tr(k, rr, rs, ms), clo, once).vars =~= tr(k, rr, rs, consume_m(ms, clo, once)).vars);
    }
}

/// **Static step.** The B1m state after `i` on the sets of the run is under
/// the B1m state after `i`.
pub proof fn lemma_tr_post(k: nat, rr: Set<Local>, rs: RState, ms: MState, i: Instr)
    requires
        plain_instr(k, rr, i),
        instr_ok_m(ms, i),
    ensures
        under(k, rr, rs, post_m(tr(k, rr, rs, ms), i), post_m(ms, i)),
{
    let t = tr(k, rr, rs, ms);
    let pa = post_m(t, i);
    let pb = post_m(ms, i);
    lemma_tr_doms(k, rr, rs, ms);
    match i {
        Instr::Call { args, ret } => {
            lemma_arg_sets_tr(k, rr, rs, ms, args);
            lemma_under_call(k, rr, rs, ms, arg_sets(ms, args), arg_vars(args), ret);
        },
        Instr::Invoke { clo, args, ret, once } => {
            lemma_invoke_sets_tr(k, rr, rs, ms, clo, args);
            lemma_consume_tr(k, rr, rs, ms, clo, once);
            lemma_under_call(k, rr, rs, consume_m(ms, clo, once), invoke_sets(ms, clo, args), arg_vars(args), ret);
        },
        Instr::CallClo { args, clos, ret } => {
            lemma_hcall_sets_tr(k, rr, rs, ms, args, clos);
            lemma_under_call(k, rr, rs, ms, hcall_sets(ms, args, clos), arg_vars(args), ret);
        },
        Instr::Borrow { dst, x } => {
            assert forall|v: Var, g: Group| pb.vars.contains_key(v) && #[trigger] pa.vars[v].contains(g) implies tr_g(
                k, rr, rs, pb.vars[v], g) by {
                if v != dst {
                    lemma_tr_set(k, rr, rs, ms.vars[v]);
                }
            }
            assert forall|c: CVar, j: int, g: Group|
                pb.clos.contains_key(c) && 0 <= j < pb.clos[c].len() && #[trigger] pa.clos[c][j].0.contains(g) implies tr_g(
                k, rr, rs, pb.clos[c][j].0, g) by {
                lemma_tr_set(k, rr, rs, pb.clos[c][j].0);
            }
        },
        Instr::BorrowPath { dst, x, path } => {
            assert forall|v: Var, g: Group| pb.vars.contains_key(v) && #[trigger] pa.vars[v].contains(g) implies tr_g(
                k, rr, rs, pb.vars[v], g) by {
                if v != dst {
                    lemma_tr_set(k, rr, rs, ms.vars[v]);
                }
            }
            assert forall|c: CVar, j: int, g: Group|
                pb.clos.contains_key(c) && 0 <= j < pb.clos[c].len() && #[trigger] pa.clos[c][j].0.contains(g) implies tr_g(
                k, rr, rs, pb.clos[c][j].0, g) by {
                lemma_tr_set(k, rr, rs, pb.clos[c][j].0);
            }
        },
        Instr::Child { dst, src, label } => {
            assert forall|v: Var, g: Group| pb.vars.contains_key(v) && #[trigger] pa.vars[v].contains(g) implies tr_g(
                k, rr, rs, pb.vars[v], g) by {
                if v != dst {
                    lemma_tr_set(k, rr, rs, ms.vars[v]);
                } else {
                    lemma_child_tr(k, rr, rs, ms.vars[src], label, g);
                }
            }
            assert forall|c: CVar, j: int, g: Group|
                pb.clos.contains_key(c) && 0 <= j < pb.clos[c].len() && #[trigger] pa.clos[c][j].0.contains(g) implies tr_g(
                k, rr, rs, pb.clos[c][j].0, g) by {
                lemma_tr_set(k, rr, rs, pb.clos[c][j].0);
            }
        },
        Instr::Copy { dst, src } => {
            lemma_under_tr(k, rr, rs, pa, pb);
        },
        Instr::Free { x } => {
            assert forall|v: Var| #[trigger] pb.vars.contains_key(v) implies pa.vars.contains_key(v) by {
                assert(ms.vars.contains_key(v));
                lemma_tr_set(k, rr, rs, ms.vars[v]);
                assert forall|g: Group| #[trigger] t.vars[v].contains(g) implies g.root != x by {
                    lemma_orig(k, rr, rs, ms.vars[v], g);
                }
            }
            assert forall|v: Var, g: Group| pb.vars.contains_key(v) && #[trigger] pa.vars[v].contains(g) implies tr_g(
                k, rr, rs, pb.vars[v], g) by {
                lemma_tr_set(k, rr, rs, ms.vars[v]);
            }
            assert forall|c: CVar| #[trigger] pb.clos.contains_key(c) implies pa.clos.contains_key(c) by {
                assert(ms.clos.contains_key(c));
                assert forall|j: int, g: Group| 0 <= j < t.clos[c].len() && #[trigger] t.clos[c][j].0.contains(g) implies g.root
                    != x by {
                    lemma_tr_set(k, rr, rs, ms.clos[c][j].0);
                    lemma_orig(k, rr, rs, ms.clos[c][j].0, g);
                }
            }
            assert forall|c: CVar, j: int, g: Group|
                pb.clos.contains_key(c) && 0 <= j < pb.clos[c].len() && #[trigger] pa.clos[c][j].0.contains(g) implies tr_g(
                k, rr, rs, pb.clos[c][j].0, g) by {
                lemma_tr_set(k, rr, rs, pb.clos[c][j].0);
            }
        },
        Instr::MkClosure { clo, caps } => {
            lemma_arg_sets_tr(k, rr, rs, ms, caps);
            lemma_under_tr(k, rr, rs, pa, pb);
        },
        Instr::CopyClo { cdst, csrc } => {
            lemma_under_tr(k, rr, rs, pa, pb);
        },
        Instr::JoinClo { cdst, cs } => {
            if has_clos(ms.clos, cs) {
                lemma_cat_tr(k, rr, rs, ms, cs);
                assert(has_clos(t.clos, cs));
            } else {
                assert(!has_clos(t.clos, cs));
            }
            lemma_under_tr(k, rr, rs, pa, pb);
        },
        _ => {
            lemma_under_tr(k, rr, rs, pa, pb);
        },
    }
}

// ---------------------------------------------------------------------------
// The groups of the run: more lemmas
// ---------------------------------------------------------------------------

/// `tr_g` keeps a group when the set gets more groups.
pub proof fn lemma_tr_g_sub(k: nat, rr: Set<Local>, rs: RState, s: ISet<Group>, s2: ISet<Group>, g: Group)
    requires
        s.subset_of(s2),
        tr_g(k, rr, rs, s, g),
    ensures
        tr_g(k, rr, rs, s2, g),
{
    if !(g.root < k && !rr.contains(g.root) && s.contains(g)) {
        let (h, q) = choose|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g, h, q);
        assert(wit(k, rs, s2, g, h, q));
    }
}

/// Handle `h` holds the same object in `rs2`, and the object has the same
/// group root.
pub open spec fn keeps(rs: RState, rs2: RState, h: Local) -> bool {
    &&& rs2.held.contains_key(h)
    &&& rs2.held[h] == rs.held[h]
    &&& rs2.og[rs.held[h]] == rs.og[rs.held[h]]
}

/// Each handle of `rs` keeps its object in `rs2`.
pub open spec fn mono(rs: RState, rs2: RState) -> bool {
    forall|h: Local| #[trigger] rs.held.contains_key(h) ==> keeps(rs, rs2, h)
}

/// A witness through a handle that keeps its object is a witness in `rs2`.
pub proof fn lemma_tr_g_keep(k: nat, rr: Set<Local>, rs: RState, rs2: RState, s: ISet<Group>, g: Group)
    requires
        tr_g(k, rr, rs, s, g),
        forall|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g, h, q) ==> keeps(rs, rs2, h),
    ensures
        tr_g(k, rr, rs2, s, g),
{
    if !(g.root < k && !rr.contains(g.root) && s.contains(g)) {
        let (h, q) = choose|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g, h, q);
        assert(keeps(rs, rs2, h));
        assert(wit(k, rs2, s, g, h, q));
    }
}

/// The run state `rs2` keeps each handle: `tr_g` in `rs` gives `tr_g` in `rs2`.
pub proof fn lemma_tr_g_mono(k: nat, rr: Set<Local>, rs: RState, rs2: RState, s: ISet<Group>, g: Group)
    requires
        tr_g(k, rr, rs, s, g),
        mono(rs, rs2),
    ensures
        tr_g(k, rr, rs2, s, g),
{
    assert forall|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g, h, q) implies keeps(rs, rs2, h) by {
        assert(rs.held.contains_key(h));
    }
    lemma_tr_g_keep(k, rr, rs, rs2, s, g);
}

/// The groups of the selected B1 state are groups of the run of the sets
/// of `ms`, and the B1 state has the locals of the run.
pub open spec fn sel_tr(k: nat, rr: Set<Local>, rs: RState, ss: SState, ms: MState) -> bool {
    &&& forall|v: Var| #[trigger] ms.vars.contains_key(v) ==> ss.vars.contains_key(v) && tr_g(k, rr, rs, ms.vars[v], ss.vars[v])
    &&& forall|c: CVar| #[trigger] ms.clos.contains_key(c) ==> ss.clos.contains_key(c) && ss.clos[c].len() == ms.clos[c].len()
    &&& forall|c: CVar, j: int| ms.clos.contains_key(c) && 0 <= j < ms.clos[c].len() ==> #[trigger] ss.clos[c][j].1 == ms.clos[c][j].1
    &&& forall|c: CVar, j: int|
        ms.clos.contains_key(c) && 0 <= j < ms.clos[c].len() ==> tr_g(k, rr, rs, ms.clos[c][j].0, #[trigger] ss.clos[c][j].0)
}

/// `sel_tr` with the locals of the run is `sel` of `tr`.
pub proof fn lemma_sel_tr(k: nat, rr: Set<Local>, rs: RState, ss: SState, ms: MState)
    requires
        ss.locals == rs.v.locals.dom(),
    ensures
        sel(ss, tr(k, rr, rs, ms)) <==> sel_tr(k, rr, rs, ss, ms),
{
    let t = tr(k, rr, rs, ms);
    lemma_tr_doms(k, rr, rs, ms);
    if sel(ss, t) {
        assert forall|v: Var| #[trigger] ms.vars.contains_key(v) implies ss.vars.contains_key(v) && tr_g(
            k, rr, rs, ms.vars[v], ss.vars[v]) by {
            lemma_tr_set(k, rr, rs, ms.vars[v]);
        }
        assert forall|c: CVar, j: int|
            ms.clos.contains_key(c) && 0 <= j < ms.clos[c].len() implies tr_g(k, rr, rs, ms.clos[c][j].0, #[trigger] ss.clos[c][j].0) by {
            assert(t.clos.contains_key(c));
            assert(sel_seq(ss.clos[c], t.clos[c]));
            lemma_tr_set(k, rr, rs, ms.clos[c][j].0);
            assert(t.clos[c][j].0.contains(ss.clos[c][j].0));
        }
        assert forall|c: CVar, j: int| ms.clos.contains_key(c) && 0 <= j < ms.clos[c].len() implies #[trigger] ss.clos[c][j].1
            == ms.clos[c][j].1 by {
            assert(t.clos.contains_key(c));
            assert(sel_seq(ss.clos[c], t.clos[c]));
            assert(t.clos[c][j].1 == ss.clos[c][j].1);
        }
    }
    if sel_tr(k, rr, rs, ss, ms) {
        assert forall|v: Var| #[trigger] t.vars.contains_key(v) implies ss.vars.contains_key(v) && t.vars[v].contains(ss.vars[v]) by {
            lemma_tr_set(k, rr, rs, ms.vars[v]);
        }
        assert forall|c: CVar| #[trigger] t.clos.contains_key(c) implies ss.clos.contains_key(c) && sel_seq(ss.clos[c], t.clos[c]) by {
            assert forall|j: int| #![trigger ss.clos[c][j]] 0 <= j < ss.clos[c].len() implies t.clos[c][j].0.contains(ss.clos[c][j].0)
                && t.clos[c][j].1 == ss.clos[c][j].1 by {
                lemma_tr_set(k, rr, rs, ms.clos[c][j].0);
                assert(tr_g(k, rr, rs, ms.clos[c][j].0, ss.clos[c][j].0));
            }
        }
    }
}

/// `sel_tr` for a state with fewer references and more groups.
pub proof fn lemma_sel_tr_sub(k: nat, rr: Set<Local>, rs: RState, ss: SState, a: MState, b: MState)
    requires
        sel_tr(k, rr, rs, ss, b),
        sub_m(a, b),
    ensures
        sel_tr(k, rr, rs, ss, a),
{
    assert forall|v: Var| #[trigger] a.vars.contains_key(v) implies ss.vars.contains_key(v) && tr_g(k, rr, rs, a.vars[v], ss.vars[v]) by {
        assert(b.vars.contains_key(v));
        lemma_tr_g_sub(k, rr, rs, b.vars[v], a.vars[v], ss.vars[v]);
    }
    assert forall|c: CVar, j: int| a.clos.contains_key(c) && 0 <= j < a.clos[c].len() implies tr_g(
        k, rr, rs, a.clos[c][j].0, #[trigger] ss.clos[c][j].0) by {
        assert(b.clos.contains_key(c));
        assert(sub_seq_m(a.clos[c], b.clos[c]));
        assert(b.clos[c][j].0.subset_of(a.clos[c][j].0));
        lemma_tr_g_sub(k, rr, rs, b.clos[c][j].0, a.clos[c][j].0, ss.clos[c][j].0);
    }
    assert forall|c: CVar, j: int| a.clos.contains_key(c) && 0 <= j < a.clos[c].len() implies #[trigger] ss.clos[c][j].1
        == a.clos[c][j].1 by {
        assert(b.clos.contains_key(c));
        assert(sub_seq_m(a.clos[c], b.clos[c]));
        assert(a.clos[c][j].1 == b.clos[c][j].1);
    }
}

/// `sel_tr` in a run state that keeps each handle.
pub proof fn lemma_sel_tr_mono(k: nat, rr: Set<Local>, rs: RState, rs2: RState, ss: SState, ms: MState)
    requires
        sel_tr(k, rr, rs, ss, ms),
        mono(rs, rs2),
    ensures
        sel_tr(k, rr, rs2, ss, ms),
{
    assert forall|v: Var| #[trigger] ms.vars.contains_key(v) implies ss.vars.contains_key(v) && tr_g(k, rr, rs2, ms.vars[v], ss.vars[v]) by {
        lemma_tr_g_mono(k, rr, rs, rs2, ms.vars[v], ss.vars[v]);
    }
    assert forall|c: CVar, j: int| ms.clos.contains_key(c) && 0 <= j < ms.clos[c].len() implies tr_g(
        k, rr, rs2, ms.clos[c][j].0, #[trigger] ss.clos[c][j].0) by {
        lemma_tr_g_mono(k, rr, rs, rs2, ms.clos[c][j].0, ss.clos[c][j].0);
    }
}

// ---------------------------------------------------------------------------
// Roots
// ---------------------------------------------------------------------------

/// A group that reaches the root allocation of local `h` is the root group of `h`.
pub proof fn lemma_root_group(s: DState, g: Group, h: Local)
    requires
        wf(s),
        s.locals.contains_key(g.root),
        s.locals.contains_key(h),
        reaches(s, g, s.locals[h]),
    ensures
        g == root_group(h),
{
    let r = choose|r: Route| labels(r) == g.path && #[trigger] resolve(s.heap, s.locals[g.root], r) == Some(s.locals[h]);
    lemma_resolve_unique(s.heap, s.locals[g.root], s.locals[h], r, Seq::empty(), s.locals[h]);
    assert(g.path =~= Seq::<Label>::empty());
}

/// The locals after a step: only `Alloc` and `Free` change them, at their local.
pub proof fn lemma_step_locals(s: DState, i: Instr, s2: DState)
    requires
        step(s, i, s2),
    ensures
        match i {
            Instr::Alloc { x } => s2.locals.dom() == s.locals.dom().insert(x) && forall|y: Local|
                y != x && #[trigger] s.locals.contains_key(y) ==> s2.locals[y] == s.locals[y],
            Instr::Free { x } => s2.locals == s.locals.remove(x),
            _ => s2.locals == s.locals,
        },
{
    match i {
        Instr::Call { args, ret } => {
            let (h2, n2) = choose|h2: Heap, n2: Stamp| #[trigger] callee_effect(s, arg_ptrs(s, args), h2, n2) && call_result(s, arg_ptrs(s, args), ret, h2, n2, s2);
        },
        Instr::Invoke { clo, args, ret, once } => {
            let s1 = consume(s, clo, once);
            let ps = invoke_ptrs(s, clo, args);
            let (h2, n2) = choose|h2: Heap, n2: Stamp| #[trigger] callee_effect(s1, ps, h2, n2) && call_result(s1, ps, ret, h2, n2, s2);
        },
        Instr::CallClo { args, clos, ret } => {
            let ps = hcall_ptrs(s, args, clos);
            let (h2, n2) = choose|h2: Heap, n2: Stamp| #[trigger] callee_effect(s, ps, h2, n2) && call_result(s, ps, ret, h2, n2, s2);
        },
        Instr::Alloc { x } => {
            let (a, o) = choose|a: Addr, o: Obj| #[trigger] fresh_obj(s, a, o) && s2 == DState {
                heap: s.heap.insert(a, o),
                locals: s.locals.insert(x, a),
                next_stamp: s.next_stamp + 1,
                ..s
            };
            assert(s2.locals.dom() =~= s.locals.dom().insert(x));
        },
        Instr::Free { x } => {
            let sm = choose|sm: DState| #[trigger] call_step(s, free_ptrs(s, x), None, sm) && s2 == drop_local(sm, x);
            let (h2, n2) = choose|h2: Heap, n2: Stamp| #[trigger] callee_effect(s, free_ptrs(s, x), h2, n2) && call_result(s, free_ptrs(s, x), None, h2, n2, sm);
        },
        _ => {},
    }
}

// ---------------------------------------------------------------------------
// A step that takes the object away from a handle
// ---------------------------------------------------------------------------

/// Step `i` in `s` can take the object away from handle `h`: a call with a
/// mutable argument at the root of `h` (a new value of the handle), or the
/// free of `h`.
pub open spec fn fp_handle(s: DState, i: Instr, h: Local) -> bool {
    &&& s.locals.contains_key(h)
    &&& match i {
        Instr::Call { args, .. } => is_mut_root(arg_ptrs(s, args), s.locals[h]),
        Instr::Invoke { clo, args, .. } => is_mut_root(invoke_ptrs(s, clo, args), s.locals[h]),
        Instr::CallClo { args, clos, .. } => is_mut_root(hcall_ptrs(s, args, clos), s.locals[h]),
        Instr::Free { x } => x == h,
        _ => false,
    }
}

/// A mutable argument at the root of `h` has the root group of `h`, in the
/// B1 state and in the checker.
pub proof fn lemma_removed_core(
    k: nat,
    rr: Set<Local>,
    rs: RState,
    gs: Seq<(Group, bool)>,
    gsm: Seq<(ISet<Group>, bool)>,
    ps: Seq<(Ptr, bool)>,
    h: Local,
) -> (j: int)
    requires
        wf(rs.v),
        args_ok(rs.v, gs, ps),
        sel_seq(gs, tr_seq(k, rr, rs, gsm)),
        is_mut_root(ps, rs.v.locals[h]),
        rs.v.locals.contains_key(h),
        h < k,
        !rr.contains(h),
    ensures
        0 <= j < gs.len(),
        gs.len() == gsm.len(),
        gs[j].1,
        gsm[j].1,
        gs[j].0 == root_group(h),
        gsm[j].0.contains(root_group(h)),
{
    let j = choose|j: int| 0 <= j < ps.len() && ps[j].1 && #[trigger] ps[j].0.addr == rs.v.locals[h];
    assert(gs[j].1 == ps[j].1 && ptr_ok(rs.v, gs[j].0, ps[j].0));
    lemma_root_group(rs.v, gs[j].0, h);
    let t = tr_seq(k, rr, rs, gsm);
    assert(t[j].0.contains(gs[j].0));
    lemma_tr_set(k, rr, rs, gsm[j].0);
    if !(h < k && !rr.contains(h) && gsm[j].0.contains(root_group(h))) {
        let (h2, q) = choose|h2: Local, q: Seq<Label>| #[trigger] wit(k, rs, gsm[j].0, root_group(h), h2, q);
        assert(false);
    }
    j
}

/// A reference that survives a call with a mutable argument at the root of
/// `h`, with a group of `h` below its root, is that argument: its group is
/// the root group of `h`.
pub proof fn lemma_call_kill(
    ss: SState,
    gs: Seq<(Group, bool)>,
    gsm: Seq<(ISet<Group>, bool)>,
    vs: Seq<Var>,
    ms1: MState,
    h: Local,
    j: int,
    w: Var,
    q: Seq<Label>,
)
    requires
        0 <= j < gsm.len(),
        gsm[j].1,
        gsm[j].0.contains(root_group(h)),
        gs[j].0 == root_group(h),
        forall|i: int| 0 <= i < vs.len() ==> i < gs.len() && gs[i].0 == ss.vars[#[trigger] vs[i]],
        survivors_m(ms1, gsm, vs).contains_key(w),
        q.len() > 0,
        ms1.vars[w].contains(Group { root: h, path: q }),
    ensures
        ss.vars[w].root == h,
{
    let g = Group { root: h, path: q };
    assert(q.subrange(0, 0) =~= Seq::<Label>::empty());
    assert(strict_child(g, root_group(h)));
    if !is_own(vs, Some(w), j) {
        assert(killed_mo(gsm, vs, Some(w), ms1.vars[w]));
    }
}

/// A closure value that survives a call with a mutable argument at the root
/// of `h` has no group of `h` below its root.
pub proof fn lemma_call_kill_clos(
    gsm: Seq<(ISet<Group>, bool)>,
    ms1: MState,
    h: Local,
    j: int,
    c: CVar,
    jj: int,
    q: Seq<Label>,
)
    requires
        0 <= j < gsm.len(),
        gsm[j].1,
        gsm[j].0.contains(root_group(h)),
        clos_survivors_m(ms1, gsm).contains_key(c),
        0 <= jj < ms1.clos[c].len(),
        q.len() > 0,
    ensures
        !ms1.clos[c][jj].0.contains(Group { root: h, path: q }),
{
    let g = Group { root: h, path: q };
    assert(q.subrange(0, 0) =~= Seq::<Label>::empty());
    assert(strict_child(g, root_group(h)));
    if ms1.clos[c][jj].0.contains(g) {
        assert(killed_m(gsm, ms1.clos[c][jj].0));
        assert(caps_killed_m(gsm, ms1.clos[c]));
    }
}

/// No mutable argument set of the checker has the root group of a handle.
pub proof fn lemma_no_cell(hg: Map<Local, Local>, gsm: Seq<(ISet<Group>, bool)>, h: Local, j: int)
    requires
        no_cell_mut(hg, gsm),
        hg.contains_key(h),
        0 <= j < gsm.len(),
        gsm[j].1,
    ensures
        !gsm[j].0.contains(root_group(h)),
{
}

/// **The end of a handle.** A step that takes the object away from handle
/// `h` kills each reference and each closure value with a group of `h`
/// below its root, except a mutable argument at the root of `h` itself.
pub proof fn lemma_removed(
    k: nat,
    rr: Set<Local>,
    hg: Map<Local, Local>,
    rs: RState,
    ss: SState,
    ms: MState,
    i: Instr,
    h: Local,
)
    requires
        params_ok(k, rr, hg),
        rc_wf(k, rr, hg, rs),
        inv(rs.v, ss),
        sel(ss, tr(k, rr, rs, ms)),
        instr_ok_m(ms, i),
        plain_instr(k, rr, i),
        has_ret(i) ==> no_cell_mut(hg, eff_sets(ms, i)),
        fp_handle(rs.v, i, h),
        rs.held.contains_key(h),
    ensures
        forall|w: Var, q: Seq<Label>|
            #![trigger post_m(ms, i).vars[w].contains(Group { root: h, path: q })]
            post_m(ms, i).vars.contains_key(w) && post(ss, i).vars.contains_key(w) && q.len() > 0
                && post_m(ms, i).vars[w].contains(Group { root: h, path: q }) ==> post(ss, i).vars[w].root == h,
        forall|c: CVar, jj: int, q: Seq<Label>|
            #![trigger post_m(ms, i).clos[c][jj].0.contains(Group { root: h, path: q })]
            post_m(ms, i).clos.contains_key(c) && 0 <= jj < post_m(ms, i).clos[c].len() && q.len() > 0
                ==> !post_m(ms, i).clos[c][jj].0.contains(Group { root: h, path: q }),
{
    let v = rs.v;
    let t = tr(k, rr, rs, ms);
    let pm = post_m(ms, i);
    let p = post(ss, i);
    lemma_tr_doms(k, rr, rs, ms);
    match i {
        Instr::Free { x } => {
            assert forall|w: Var, q: Seq<Label>|
                #![trigger pm.vars[w].contains(Group { root: h, path: q })]
                pm.vars.contains_key(w) && p.vars.contains_key(w) && q.len() > 0
                    && pm.vars[w].contains(Group { root: h, path: q }) implies p.vars[w].root == h by {
                assert(ms.vars.contains_key(w));
            }
            assert forall|c: CVar, jj: int, q: Seq<Label>|
                #![trigger pm.clos[c][jj].0.contains(Group { root: h, path: q })]
                pm.clos.contains_key(c) && 0 <= jj < pm.clos[c].len() && q.len() > 0
                    implies !pm.clos[c][jj].0.contains(Group { root: h, path: q }) by {
                assert(ms.clos.contains_key(c));
            }
        },
        Instr::Call { args, ret } => {
            lemma_sel_args(ss, t, args);
            lemma_arg_sets_tr(k, rr, rs, ms, args);
            lemma_args_ok_vars(v, ss, args);
            let gs = arg_groups(ss, args);
            let gsm = arg_sets(ms, args);
            let j = lemma_removed_core(k, rr, rs, gs, gsm, arg_ptrs(v, args), h);
            if ret is Some {
                lemma_no_cell(hg, gsm, h, j);
            }
            lemma_vars_prefix(ss, args, Seq::empty());
            assert(gs + Seq::<(Group, bool)>::empty() =~= gs);
            assert forall|w: Var, q: Seq<Label>|
                #![trigger pm.vars[w].contains(Group { root: h, path: q })]
                pm.vars.contains_key(w) && p.vars.contains_key(w) && q.len() > 0
                    && pm.vars[w].contains(Group { root: h, path: q }) implies p.vars[w].root == h by {
                lemma_call_kill(ss, gs, gsm, arg_vars(args), ms, h, j, w, q);
            }
            assert forall|c: CVar, jj: int, q: Seq<Label>|
                #![trigger pm.clos[c][jj].0.contains(Group { root: h, path: q })]
                pm.clos.contains_key(c) && 0 <= jj < pm.clos[c].len() && q.len() > 0
                    implies !pm.clos[c][jj].0.contains(Group { root: h, path: q }) by {
                lemma_call_kill_clos(gsm, ms, h, j, c, jj, q);
            }
        },
        Instr::Invoke { clo, args, ret, once } => {
            lemma_sel_args(ss, t, args);
            lemma_invoke_sets_tr(k, rr, rs, ms, clo, args);
            lemma_arg_sets_tr(k, rr, rs, ms, args);
            lemma_args_ok_vars(v, ss, args);
            assert(t.clos.contains_key(clo));
            lemma_sel_seq_concat(arg_groups(ss, args), arg_sets(t, args), ss.clos[clo], t.clos[clo]);
            lemma_args_ok_concat(v, arg_groups(ss, args), arg_ptrs(v, args), ss.clos[clo], v.clos[clo]);
            let gs = invoke_groups(ss, clo, args);
            let gsm = invoke_sets(ms, clo, args);
            let j = lemma_removed_core(k, rr, rs, gs, gsm, invoke_ptrs(v, clo, args), h);
            if ret is Some {
                lemma_no_cell(hg, gsm, h, j);
            }
            lemma_vars_prefix(ss, args, ss.clos[clo]);
            let ms1 = consume_m(ms, clo, once);
            let ss1 = consume_s(ss, clo, once);
            assert forall|w: Var, q: Seq<Label>|
                #![trigger pm.vars[w].contains(Group { root: h, path: q })]
                pm.vars.contains_key(w) && p.vars.contains_key(w) && q.len() > 0
                    && pm.vars[w].contains(Group { root: h, path: q }) implies p.vars[w].root == h by {
                lemma_call_kill(ss1, gs, gsm, arg_vars(args), ms1, h, j, w, q);
            }
            assert forall|c: CVar, jj: int, q: Seq<Label>|
                #![trigger pm.clos[c][jj].0.contains(Group { root: h, path: q })]
                pm.clos.contains_key(c) && 0 <= jj < pm.clos[c].len() && q.len() > 0
                    implies !pm.clos[c][jj].0.contains(Group { root: h, path: q }) by {
                lemma_call_kill_clos(gsm, ms1, h, j, c, jj, q);
            }
        },
        Instr::CallClo { args, clos, ret } => {
            lemma_sel_args(ss, t, args);
            lemma_hcall_sets_tr(k, rr, rs, ms, args, clos);
            lemma_arg_sets_tr(k, rr, rs, ms, args);
            lemma_cat_tr(k, rr, rs, ms, clos);
            lemma_args_ok_vars(v, ss, args);
            lemma_sel_cat_clos(ss, t, clos);
            lemma_args_ok_clos(v, ss, clos);
            lemma_sel_seq_concat(arg_groups(ss, args), arg_sets(t, args), cat_clos(ss.clos, clos), cat_clos(t.clos, clos));
            lemma_args_ok_concat(v, arg_groups(ss, args), arg_ptrs(v, args), cat_clos(ss.clos, clos), cat_clos(v.clos, clos));
            let gs = hcall_groups(ss, args, clos);
            let gsm = hcall_sets(ms, args, clos);
            let j = lemma_removed_core(k, rr, rs, gs, gsm, hcall_ptrs(v, args, clos), h);
            if ret is Some {
                lemma_no_cell(hg, gsm, h, j);
            }
            lemma_vars_prefix(ss, args, cat_clos(ss.clos, clos));
            assert forall|w: Var, q: Seq<Label>|
                #![trigger pm.vars[w].contains(Group { root: h, path: q })]
                pm.vars.contains_key(w) && p.vars.contains_key(w) && q.len() > 0
                    && pm.vars[w].contains(Group { root: h, path: q }) implies p.vars[w].root == h by {
                lemma_call_kill(ss, gs, gsm, arg_vars(args), ms, h, j, w, q);
            }
            assert forall|c: CVar, jj: int, q: Seq<Label>|
                #![trigger pm.clos[c][jj].0.contains(Group { root: h, path: q })]
                pm.clos.contains_key(c) && 0 <= jj < pm.clos[c].len() && q.len() > 0
                    implies !pm.clos[c][jj].0.contains(Group { root: h, path: q }) by {
                lemma_call_kill_clos(gsm, ms, h, j, c, jj, q);
            }
        },
        _ => {},
    }
}

// ---------------------------------------------------------------------------
// The steps of a run
// ---------------------------------------------------------------------------

/// A step of a node with an instruction of B1: the B1 step on the run
/// state. Each handle keeps its object, or the step can take the object
/// away from it (`fp_handle`). A handle with an object has a local.
pub open spec fn plain_step(rs: RState, i: Instr, rs2: RState) -> bool {
    &&& step(rs.v, i, rs2.v)
    &&& rs2.og == rs.og
    &&& forall|h: Local| #[trigger] rs2.held.contains_key(h) ==> rs.held.contains_key(h) && rs2.held[h] == rs.held[h]
        && rs2.v.locals.contains_key(h)
    &&& forall|h: Local| #[trigger] rs.held.contains_key(h) && !rs2.held.contains_key(h) ==> fp_handle(rs.v, i, h)
}

/// A step of a borrow through handle `h`: the instruction of the checker
/// is a `BorrowPath` of the group root of `h`. The run borrows from the
/// object that `h` holds now.
pub open spec fn rc_step(k: nat, h: Local, i: Instr, rs: RState, rs2: RState) -> bool {
    match i {
        Instr::BorrowPath { dst, x, path } => {
            &&& rs.held.contains_key(h)
            &&& step(rs.v, Instr::BorrowPath { dst, x: k + rs.held[h], path }, rs2.v)
            &&& rs2.og == rs.og
            &&& rs2.held == rs.held
        },
        _ => false,
    }
}

/// An allocation with no owner and no local becomes an object of group
/// root `r` (the result of `Rc.new`).
pub open spec fn adopt(k: nat, rr: Set<Local>, rs: RState, rs2: RState) -> bool {
    exists|a: Addr, r: Local|
        #![trigger rr.contains(r), rs.v.heap.contains_key(a)]
        {
            &&& rr.contains(r)
            &&& rs.v.heap.contains_key(a)
            &&& unowned(rs.v.heap, a)
            &&& forall|x: Local| #[trigger] rs.v.locals.contains_key(x) ==> rs.v.locals[x] != a
            &&& rs2 == RState {
                v: DState { locals: rs.v.locals.insert(k + a, a), ..rs.v },
                og: rs.og.insert(a, r),
                held: rs.held,
            }
        }
}

/// A handle with no object gets an object of its group (`Rc.new`, a
/// clone, a handle that a call gives back).
pub open spec fn init(hg: Map<Local, Local>, rs: RState, rs2: RState) -> bool {
    exists|h: Local, a: Addr|
        #![trigger hg.contains_key(h), rs.og.contains_key(a)]
        {
            &&& hg.contains_key(h)
            &&& rs.v.locals.contains_key(h)
            &&& !rs.held.contains_key(h)
            &&& rs.og.contains_key(a)
            &&& rs.og[a] == hg[h]
            &&& rs2 == RState { held: rs.held.insert(h, a), ..rs }
        }
}

/// An object that no handle holds goes away: the B1 free of its ghost local.
pub open spec fn gc(k: nat, rs: RState, rs2: RState) -> bool {
    exists|a: Addr|
        {
            &&& #[trigger] rs.og.contains_key(a)
            &&& forall|h: Local| #[trigger] rs.held.contains_key(h) ==> rs.held[h] != a
            &&& step(rs.v, Instr::Free { x: k + a }, rs2.v)
            &&& rs2.og == rs.og.remove(a)
            &&& rs2.held == rs.held
        }
}

/// A step of the run between two nodes.
pub open spec fn env_step(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState, rs2: RState) -> bool {
    adopt(k, rr, rs, rs2) || init(hg, rs, rs2) || gc(k, rs, rs2)
}

/// The step of node `n`.
pub open spec fn node_step(k: nat, cfg: Cfg, rb: Seq<Option<Local>>, n: int, rs: RState, rs2: RState) -> bool {
    match rb[n] {
        Some(h) => rc_step(k, h, cfg[n].instr, rs, rs2),
        None => plain_step(rs, cfg[n].instr, rs2),
    }
}

/// A run that follows the CFG edges, with steps between the nodes.
/// Node `path[j]` is the next node in state `trace[j]`.
pub open spec fn is_rc_trace(
    k: nat,
    rr: Set<Local>,
    hg: Map<Local, Local>,
    cfg: Cfg,
    rb: Seq<Option<Local>>,
    path: Seq<nat>,
    trace: Seq<RState>,
) -> bool {
    &&& 1 <= trace.len()
    &&& path.len() == trace.len()
    &&& path[0] == 0
    &&& forall|j: int| 0 <= j < path.len() ==> #[trigger] path[j] < cfg.len()
    &&& forall|j: int|
        0 <= j < trace.len() - 1 ==> {
            ||| (env_step(k, rr, hg, #[trigger] trace[j], trace[j + 1]) && path[j + 1] == path[j])
            ||| (node_step(k, cfg, rb, path[j] as int, trace[j], trace[j + 1]) && cfg[path[j] as int].succs.contains(
                path[j + 1],
            ))
        }
}

// ---------------------------------------------------------------------------
// The static conditions
// ---------------------------------------------------------------------------

/// A node with an instruction of B1: it names no group root, and a call
/// with a result gives no handle a new value.
pub open spec fn plain_node_ok(k: nat, rr: Set<Local>, hg: Map<Local, Local>, i: Instr, ms: MState) -> bool {
    &&& plain_instr(k, rr, i)
    &&& has_ret(i) ==> no_cell_mut(hg, eff_sets(ms, i))
}

/// A borrow through handle `h`: a `BorrowPath` of the group root of `h`,
/// and after it the reference has a group of `h` below its root.
pub open spec fn rc_node_ok(hg: Map<Local, Local>, cfg: Cfg, ann: Seq<MState>, n: int, h: Local) -> bool {
    &&& hg.contains_key(h)
    &&& match cfg[n].instr {
        Instr::BorrowPath { dst, x, .. } => {
            &&& x == hg[h]
            &&& forall|j: int|
                0 <= j < cfg[n].succs.len() && #[trigger] ann[cfg[n].succs[j] as int].vars.contains_key(dst) ==> exists|
                    q: Seq<Label>,
                | q.len() > 0 && #[trigger] ann[cfg[n].succs[j] as int].vars[dst].contains(Group { root: h, path: q })
        },
        _ => false,
    }
}

/// The conditions of B1rc on an accepted CFG.
pub open spec fn rc_cfg_ok(
    k: nat,
    rr: Set<Local>,
    hg: Map<Local, Local>,
    cfg: Cfg,
    rb: Seq<Option<Local>>,
    ann: Seq<MState>,
) -> bool {
    &&& rb.len() == cfg.len()
    &&& forall|n: int| 0 <= n < cfg.len() ==> match #[trigger] rb[n] {
        Some(h) => rc_node_ok(hg, cfg, ann, n, h),
        None => plain_node_ok(k, rr, hg, cfg[n].instr, ann[n]),
    }
}

// ---------------------------------------------------------------------------
// The invariant of B1rc
// ---------------------------------------------------------------------------

/// The invariant at a point of the run: the run state is well formed, the
/// B1 state `ss` of the run keeps the B1 invariant, and it selects the
/// checker state `ms` on the groups of the run.
pub open spec fn rc_inv(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState, ss: SState, ms: MState) -> bool {
    &&& rc_wf(k, rr, hg, rs)
    &&& inv(rs.v, ss)
    &&& sel_tr(k, rr, rs, ss, ms)
    &&& lok(k, rr, rs, ms)
}

/// The invariant with fewer references and more groups.
pub proof fn lemma_rc_inv_sub(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState, ss: SState, a: MState, b: MState)
    requires
        rc_inv(k, rr, hg, rs, ss, b),
        sub_m(a, b),
    ensures
        rc_inv(k, rr, hg, rs, ss, a),
{
    lemma_sel_tr_sub(k, rr, rs, ss, a, b);
}

/// The locals of the checker after an instruction.
pub proof fn lemma_post_m_locals(ms: MState, i: Instr)
    ensures
        match i {
            Instr::Alloc { x } => post_m(ms, i).locals == ms.locals.insert(x),
            Instr::Free { x } => post_m(ms, i).locals == ms.locals.remove(x),
            _ => post_m(ms, i).locals == ms.locals,
        },
{
}

/// A step of a node with a B1 instruction keeps the run state well formed.
pub proof fn lemma_plain_wf(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState, i: Instr, rs2: RState)
    requires
        params_ok(k, rr, hg),
        rc_wf(k, rr, hg, rs),
        plain_instr(k, rr, i),
        plain_step(rs, i, rs2),
    ensures
        rc_wf(k, rr, hg, rs2),
{
    lemma_step_locals(rs.v, i, rs2.v);
    let v = rs.v;
    let v2 = rs2.v;
    assert forall|a: Addr| #[trigger] rs2.og.contains_key(a) implies v2.locals.contains_key(k + a) && v2.locals[k + a] == a by {
        assert(v.locals.contains_key(k + a));
    }
    assert forall|x: Local| #[trigger] v2.locals.contains_key(x) && x >= k implies rs2.og.contains_key((x - k) as nat) by {
        assert(v.locals.contains_key(x));
    }
    assert forall|x: Local| #[trigger] v2.locals.contains_key(x) && x < k implies !rr.contains(x) by {
        match i {
            Instr::Alloc { x: y } => {
                if x != y {
                    assert(v.locals.contains_key(x));
                }
            },
            _ => {
                assert(v.locals.contains_key(x));
            },
        }
    }
    assert forall|h: Local| #[trigger] rs2.held.contains_key(h) implies h < k && v2.locals.contains_key(h) && hg.contains_key(h)
        && rs2.og.contains_key(rs2.held[h]) && rs2.og[rs2.held[h]] == hg[h] by {
        assert(rs.held.contains_key(h));
    }
}

/// **A node with a B1 instruction.** The invariant holds after the step,
/// for the state of each successor.
pub proof fn lemma_plain_node(
    k: nat,
    rr: Set<Local>,
    hg: Map<Local, Local>,
    rs: RState,
    rs2: RState,
    ss: SState,
    ms: MState,
    i: Instr,
    c: MState,
)
    requires
        params_ok(k, rr, hg),
        rc_inv(k, rr, hg, rs, ss, ms),
        instr_ok_m(ms, i),
        plain_node_ok(k, rr, hg, i, ms),
        plain_step(rs, i, rs2),
        sub_m(c, post_m(ms, i)),
    ensures
        rc_inv(k, rr, hg, rs2, post(ss, i), c),
{
    let t = tr(k, rr, rs, ms);
    lemma_sel_tr(k, rr, rs, ss, ms);
    lemma_tr_instr_ok(k, rr, rs, ms, i);
    lemma_sel_post(ss, t, i);
    lemma_preserve(rs.v, ss, i, rs2.v);
    lemma_tr_post(k, rr, rs, ms, i);
    lemma_plain_wf(k, rr, hg, rs, i, rs2);
    let p = post(ss, i);
    let pa = post_m(t, i);
    let pb = post_m(ms, i);
    // Each witness of a group of `p` keeps its handle.
    assert forall|w: Var| #[trigger] pb.vars.contains_key(w) implies p.vars.contains_key(w) && tr_g(
        k, rr, rs2, pb.vars[w], p.vars[w]) by {
        assert(pa.vars.contains_key(w));
        let g = p.vars[w];
        assert(tr_g(k, rr, rs, pb.vars[w], g));
        assert forall|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, pb.vars[w], g, h, q) implies keeps(rs, rs2, h) by {
            if !rs2.held.contains_key(h) {
                lemma_removed(k, rr, hg, rs, ss, ms, i, h);
                assert(pb.vars[w].contains(Group { root: h, path: q }));
                assert(false);
            }
        }
        lemma_tr_g_keep(k, rr, rs, rs2, pb.vars[w], g);
    }
    assert forall|cv: CVar| #[trigger] pb.clos.contains_key(cv) implies p.clos.contains_key(cv) && p.clos[cv].len()
        == pb.clos[cv].len() by {
        assert(pa.clos.contains_key(cv));
        assert(sel_seq(p.clos[cv], pa.clos[cv]));
    }
    assert forall|cv: CVar, jj: int| pb.clos.contains_key(cv) && 0 <= jj < pb.clos[cv].len() implies #[trigger] p.clos[cv][jj].1
        == pb.clos[cv][jj].1 by {
        assert(pa.clos.contains_key(cv));
        assert(sel_seq(p.clos[cv], pa.clos[cv]));
        assert(pa.clos[cv][jj].1 == pb.clos[cv][jj].1);
    }
    assert forall|cv: CVar, jj: int| pb.clos.contains_key(cv) && 0 <= jj < pb.clos[cv].len() implies tr_g(
        k, rr, rs2, pb.clos[cv][jj].0, #[trigger] p.clos[cv][jj].0) by {
        assert(pa.clos.contains_key(cv));
        assert(sel_seq(p.clos[cv], pa.clos[cv]));
        let g = p.clos[cv][jj].0;
        assert(pa.clos[cv][jj].0.contains(g));
        assert(tr_g(k, rr, rs, pb.clos[cv][jj].0, g));
        assert forall|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, pb.clos[cv][jj].0, g, h, q) implies keeps(rs, rs2, h) by {
            if !rs2.held.contains_key(h) {
                lemma_removed(k, rr, hg, rs, ss, ms, i, h);
                assert(pb.clos[cv][jj].0.contains(Group { root: h, path: q }));
                assert(false);
            }
        }
        lemma_tr_g_keep(k, rr, rs, rs2, pb.clos[cv][jj].0, g);
    }
    assert(sel_tr(k, rr, rs2, p, pb));
    lemma_sel_tr_sub(k, rr, rs2, p, c, pb);
    // The real locals.
    lemma_step_locals(rs.v, i, rs2.v);
    lemma_post_m_locals(ms, i);
    assert forall|x: Local| x < k && !rr.contains(x) implies (#[trigger] c.locals.contains(x) <==> rs2.v.locals.contains_key(x)) by {
        assert(ms.locals.contains(x) <==> rs.v.locals.contains_key(x));
    }
}

/// **A borrow through a handle.** The run borrows from the object of the
/// handle. After it, the reference has the witness of the handle.
pub proof fn lemma_rc_node(
    k: nat,
    rr: Set<Local>,
    hg: Map<Local, Local>,
    rs: RState,
    rs2: RState,
    ss: SState,
    ms: MState,
    h: Local,
    i: Instr,
    c: MState,
) -> (ss2: SState)
    requires
        params_ok(k, rr, hg),
        rc_inv(k, rr, hg, rs, ss, ms),
        hg.contains_key(h),
        i is BorrowPath,
        i->BorrowPath_x == hg[h],
        rc_step(k, h, i, rs, rs2),
        sub_m(c, post_m(ms, i)),
        c.vars.contains_key(i->BorrowPath_dst) ==> exists|q: Seq<Label>|
            q.len() > 0 && #[trigger] c.vars[i->BorrowPath_dst].contains(Group { root: h, path: q }),
    ensures
        rc_inv(k, rr, hg, rs2, ss2, c),
{
    let dst = i->BorrowPath_dst;
    let path = i->BorrowPath_path;
    let a = rs.held[h];
    let i2 = Instr::BorrowPath { dst, x: k + a, path };
    assert(rs.v.locals.contains_key(k + a));
    lemma_preserve(rs.v, ss, i2, rs2.v);
    let ss2 = post(ss, i2);
    let pb = post_m(ms, i);
    // `rs2` is `rs` with a new B1 state.
    assert(mono(rs, rs2));
    assert(sel_tr(k, rr, rs, ss, ms));
    assert forall|w: Var| #[trigger] c.vars.contains_key(w) implies ss2.vars.contains_key(w) && tr_g(
        k, rr, rs2, c.vars[w], ss2.vars[w]) by {
        assert(pb.vars.contains_key(w));
        if w == dst {
            let q = choose|q: Seq<Label>| q.len() > 0 && #[trigger] c.vars[dst].contains(Group { root: h, path: q });
            let g = Group { root: k + a, path };
            assert(pb.vars[dst].contains(Group { root: hg[h], path }));
            assert(wit(k, rs2, c.vars[dst], g, h, q));
        } else {
            assert(ms.vars.contains_key(w));
            lemma_tr_g_sub(k, rr, rs, ms.vars[w], c.vars[w], ss.vars[w]);
            lemma_tr_g_mono(k, rr, rs, rs2, c.vars[w], ss.vars[w]);
        }
    }
    assert forall|cv: CVar, jj: int| c.clos.contains_key(cv) && 0 <= jj < c.clos[cv].len() implies tr_g(
        k, rr, rs2, c.clos[cv][jj].0, #[trigger] ss2.clos[cv][jj].0) by {
        assert(sub_seq_m(c.clos[cv], pb.clos[cv]));
        assert(pb.clos[cv][jj].0.subset_of(c.clos[cv][jj].0));
        lemma_tr_g_sub(k, rr, rs, ms.clos[cv][jj].0, c.clos[cv][jj].0, ss.clos[cv][jj].0);
        lemma_tr_g_mono(k, rr, rs, rs2, c.clos[cv][jj].0, ss.clos[cv][jj].0);
    }
    assert forall|cv: CVar, jj: int| c.clos.contains_key(cv) && 0 <= jj < c.clos[cv].len() implies #[trigger] ss2.clos[cv][jj].1
        == c.clos[cv][jj].1 by {
        assert(sub_seq_m(c.clos[cv], pb.clos[cv]));
        assert(c.clos[cv][jj].1 == pb.clos[cv][jj].1);
    }
    assert forall|cv: CVar| #[trigger] c.clos.contains_key(cv) implies ss2.clos.contains_key(cv) && ss2.clos[cv].len()
        == c.clos[cv].len() by {
        assert(sub_seq_m(c.clos[cv], pb.clos[cv]));
    }
    ss2
}

// ---------------------------------------------------------------------------
// The steps between the nodes
// ---------------------------------------------------------------------------

/// `ptr_ok` with a new local: the heap is the same, and the root of the
/// group has the same allocation.
pub proof fn lemma_ptr_ok_locals(s: DState, s2: DState, g: Group, p: Ptr)
    requires
        ptr_ok(s, g, p),
        s2.heap == s.heap,
        s2.locals.contains_key(g.root),
        s2.locals[g.root] == s.locals[g.root],
    ensures
        ptr_ok(s2, g, p),
{
    let r = choose|r: Route| labels(r) == g.path && #[trigger] resolve(s.heap, s.locals[g.root], r) == Some(p.addr);
    assert(resolve(s2.heap, s2.locals[g.root], r) == Some(p.addr));
}

/// **adopt.** An allocation with no owner and no local becomes an object.
pub proof fn lemma_adopt(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState, rs2: RState, ss: SState, ms: MState) -> (ss2: SState)
    requires
        params_ok(k, rr, hg),
        rc_inv(k, rr, hg, rs, ss, ms),
        adopt(k, rr, rs, rs2),
    ensures
        rc_inv(k, rr, hg, rs2, ss2, ms),
{
    let (a, r) = choose|a: Addr, r: Local|
        #![trigger rr.contains(r), rs.v.heap.contains_key(a)]
        {
            &&& rr.contains(r)
            &&& rs.v.heap.contains_key(a)
            &&& unowned(rs.v.heap, a)
            &&& forall|x: Local| #[trigger] rs.v.locals.contains_key(x) ==> rs.v.locals[x] != a
            &&& rs2 == RState {
                v: DState { locals: rs.v.locals.insert(k + a, a), ..rs.v },
                og: rs.og.insert(a, r),
                held: rs.held,
            }
        };
    let v = rs.v;
    let v2 = rs2.v;
    if v.locals.contains_key(k + a) {
        assert(rs.og.contains_key(a));
        assert(false);
    }
    assert(!rs.og.contains_key(a));
    let ss2 = SState { locals: ss.locals.insert(k + a), ..ss };
    // The B1 invariant.
    assert forall|x: Local, y: Local|
        v2.locals.contains_key(x) && v2.locals.contains_key(y) && #[trigger] v2.locals[x] == #[trigger] v2.locals[y] implies x
        == y by {
        if x != k + a && y != k + a {
            assert(v.locals.contains_key(x) && v.locals.contains_key(y));
        } else if x != k + a {
            assert(v.locals.contains_key(x));
        } else if y != k + a {
            assert(v.locals.contains_key(y));
        }
    }
    assert forall|x: Local| #[trigger] v2.locals.contains_key(x) implies unowned(v2.heap, v2.locals[x]) by {
        if x != k + a {
            assert(v.locals.contains_key(x));
        }
    }
    assert(wf(v2));
    assert(ss2.locals =~= v2.locals.dom());
    assert forall|w: Var| #[trigger] ss2.vars.contains_key(w) implies ref_ok(v2, ss2.vars[w], w) by {
        assert(ref_ok(v, ss.vars[w], w));
        lemma_ptr_ok_locals(v, v2, ss.vars[w], v.vars[w]);
    }
    assert forall|c: CVar| #[trigger] ss2.clos.contains_key(c) implies v2.clos.contains_key(c) && args_ok(v2, ss2.clos[c], v2.clos[c]) by {
        assert(args_ok(v, ss.clos[c], v.clos[c]));
        assert forall|j: int| 0 <= j < ss.clos[c].len() implies #[trigger] ss.clos[c][j].1 == v.clos[c][j].1 && ptr_ok(
            v2, ss.clos[c][j].0, v.clos[c][j].0) by {
            assert(ptr_ok(v, ss.clos[c][j].0, v.clos[c][j].0));
            lemma_ptr_ok_locals(v, v2, ss.clos[c][j].0, v.clos[c][j].0);
        }
    }
    assert(inv(v2, ss2));
    // The run state.
    assert forall|b: Addr| #[trigger] rs2.og.contains_key(b) implies v2.locals.contains_key(k + b) && v2.locals[k + b] == b by {
        if b != a {
            assert(rs.og.contains_key(b));
        }
    }
    assert forall|x: Local| #[trigger] v2.locals.contains_key(x) && x >= k implies rs2.og.contains_key((x - k) as nat) by {
        if x != k + a {
            assert(v.locals.contains_key(x));
        }
    }
    assert forall|x: Local| #[trigger] v2.locals.contains_key(x) && x < k implies !rr.contains(x) by {
        assert(v.locals.contains_key(x));
    }
    assert forall|h: Local| #[trigger] rs.held.contains_key(h) implies keeps(rs, rs2, h) by {
        assert(rs.og.contains_key(rs.held[h]));
    }
    assert(rc_wf(k, rr, hg, rs2));
    lemma_sel_tr_mono(k, rr, rs, rs2, ss, ms);
    assert forall|x: Local| x < k && !rr.contains(x) implies (#[trigger] ms.locals.contains(x) <==> v2.locals.contains_key(x)) by {
        assert(ms.locals.contains(x) <==> v.locals.contains_key(x));
    }
    ss2
}

/// **init.** A handle with no object gets an object of its group.
pub proof fn lemma_init(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState, rs2: RState, ss: SState, ms: MState)
    requires
        params_ok(k, rr, hg),
        rc_inv(k, rr, hg, rs, ss, ms),
        init(hg, rs, rs2),
    ensures
        rc_inv(k, rr, hg, rs2, ss, ms),
{
    let (h, a) = choose|h: Local, a: Addr|
        #![trigger hg.contains_key(h), rs.og.contains_key(a)]
        {
            &&& hg.contains_key(h)
            &&& rs.v.locals.contains_key(h)
            &&& !rs.held.contains_key(h)
            &&& rs.og.contains_key(a)
            &&& rs.og[a] == hg[h]
            &&& rs2 == RState { held: rs.held.insert(h, a), ..rs }
        };
    assert forall|g: Local| #[trigger] rs.held.contains_key(g) implies keeps(rs, rs2, g) by {}
    lemma_sel_tr_mono(k, rr, rs, rs2, ss, ms);
}

/// **gc.** An object that no handle holds goes away. No reference of the
/// checker points into it.
pub proof fn lemma_gc(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState, rs2: RState, ss: SState, ms: MState) -> (ss2: SState)
    requires
        params_ok(k, rr, hg),
        rc_inv(k, rr, hg, rs, ss, ms),
        gc(k, rs, rs2),
    ensures
        rc_inv(k, rr, hg, rs2, ss2, ms),
{
    let a = choose|a: Addr|
        {
            &&& #[trigger] rs.og.contains_key(a)
            &&& forall|h: Local| #[trigger] rs.held.contains_key(h) ==> rs.held[h] != a
            &&& step(rs.v, Instr::Free { x: k + a }, rs2.v)
            &&& rs2.og == rs.og.remove(a)
            &&& rs2.held == rs.held
        };
    let x = k + a;
    let i = Instr::Free { x };
    let v = rs.v;
    let v2 = rs2.v;
    assert(ss.locals.contains(x));
    lemma_preserve(v, ss, i, v2);
    lemma_step_locals(v, i, v2);
    let ss2 = post(ss, i);
    assert forall|h: Local| #[trigger] rs.held.contains_key(h) implies keeps(rs, rs2, h) by {}
    // No group of the run is in the object.
    assert forall|s: ISet<Group>, g: Group| #[trigger] tr_g(k, rr, rs, s, g) implies g.root != x by {
        if !(g.root < k && !rr.contains(g.root) && s.contains(g)) {
            let (h, q) = choose|h: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, g, h, q);
        }
    }
    assert forall|w: Var| #[trigger] ms.vars.contains_key(w) implies ss2.vars.contains_key(w) && tr_g(
        k, rr, rs2, ms.vars[w], ss2.vars[w]) by {
        assert(tr_g(k, rr, rs, ms.vars[w], ss.vars[w]));
        assert(ss.vars[w].root != x);
        lemma_tr_g_mono(k, rr, rs, rs2, ms.vars[w], ss.vars[w]);
    }
    assert forall|c: CVar| #[trigger] ms.clos.contains_key(c) implies ss2.clos.contains_key(c) && ss2.clos[c] == ss.clos[c] by {
        assert forall|j: int| 0 <= j < ss.clos[c].len() implies (#[trigger] ss.clos[c][j]).0.root != x by {
            assert(tr_g(k, rr, rs, ms.clos[c][j].0, ss.clos[c][j].0));
        }
    }
    assert forall|c: CVar, j: int| ms.clos.contains_key(c) && 0 <= j < ms.clos[c].len() implies tr_g(
        k, rr, rs2, ms.clos[c][j].0, #[trigger] ss2.clos[c][j].0) by {
        assert(ss2.clos[c] == ss.clos[c]);
        lemma_tr_g_mono(k, rr, rs, rs2, ms.clos[c][j].0, ss.clos[c][j].0);
    }
    assert forall|c: CVar, j: int| ms.clos.contains_key(c) && 0 <= j < ms.clos[c].len() implies #[trigger] ss2.clos[c][j].1
        == ms.clos[c][j].1 by {
        assert(ss2.clos[c] == ss.clos[c]);
    }
    assert forall|c: CVar| #[trigger] ms.clos.contains_key(c) implies ss2.clos.contains_key(c) && ss2.clos[c].len()
        == ms.clos[c].len() by {
        assert(ss2.clos[c] == ss.clos[c]);
    }
    // The run state.
    assert forall|b: Addr| #[trigger] rs2.og.contains_key(b) implies v2.locals.contains_key(k + b) && v2.locals[k + b] == b by {
        assert(rs.og.contains_key(b));
    }
    assert forall|y: Local| #[trigger] v2.locals.contains_key(y) && y >= k implies rs2.og.contains_key((y - k) as nat) by {
        assert(v.locals.contains_key(y));
    }
    assert forall|y: Local| #[trigger] v2.locals.contains_key(y) && y < k implies !rr.contains(y) by {
        assert(v.locals.contains_key(y));
    }
    assert forall|h: Local| #[trigger] rs2.held.contains_key(h) implies h < k && v2.locals.contains_key(h) && hg.contains_key(h)
        && rs2.og.contains_key(rs2.held[h]) && rs2.og[rs2.held[h]] == hg[h] by {
        assert(rs.held.contains_key(h));
    }
    assert forall|y: Local| y < k && !rr.contains(y) implies (#[trigger] ms.locals.contains(y) <==> v2.locals.contains_key(y)) by {
        assert(ms.locals.contains(y) <==> v.locals.contains_key(y));
    }
    ss2
}

/// A step between two nodes keeps the invariant.
pub proof fn lemma_env(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState, rs2: RState, ss: SState, ms: MState) -> (ss2: SState)
    requires
        params_ok(k, rr, hg),
        rc_inv(k, rr, hg, rs, ss, ms),
        env_step(k, rr, hg, rs, rs2),
    ensures
        rc_inv(k, rr, hg, rs2, ss2, ms),
{
    if adopt(k, rr, rs, rs2) {
        lemma_adopt(k, rr, hg, rs, rs2, ss, ms)
    } else if init(hg, rs, rs2) {
        lemma_init(k, rr, hg, rs, rs2, ss, ms);
        ss
    } else {
        lemma_gc(k, rr, hg, rs, rs2, ss, ms)
    }
}

// ---------------------------------------------------------------------------
// Main theorem
// ---------------------------------------------------------------------------

/// The invariant with covers for the wide closure values `w`: it holds
/// for a checker state `m2` with exact captured lists below `ms`.
pub open spec fn rc_inv_w(k: nat, rr: Set<Local>, hg: Map<Local, Local>, rs: RState, ss: SState, ms: MState, w: Set<CVar>) -> bool {
    exists|m2: MState| rc_inv(k, rr, hg, rs, ss, m2) && #[trigger] sub_w(ms, m2, w)
}

/// The argument sets of a state below `a` are covered by the argument sets
/// of `a`.
pub proof fn lemma_eff_sets_w(a: MState, b: MState, i: Instr, w: Set<CVar>)
    requires
        sub_w(a, b, w),
        instr_ok_m(a, i),
    ensures
        cov_n(eff_sets(a, i), eff_sets(b, i), 0),
{
    match i {
        Instr::Call { args, .. } => {
            lemma_arg_sets_w(a, b, w, args);
            lemma_sub_seq_cov(arg_sets(a, args), arg_sets(b, args), 0);
        },
        Instr::Invoke { clo, args, .. } => {
            lemma_arg_sets_w(a, b, w, args);
            assert(b.clos.contains_key(clo));
            lemma_sub_seq_cov(arg_sets(a, args), arg_sets(b, args), 0);
            lemma_clo_sub_cov(a.clos[clo], b.clos[clo], w.contains(clo));
            lemma_cov_concat0(arg_sets(a, args), arg_sets(b, args), a.clos[clo], b.clos[clo]);
        },
        Instr::CallClo { args, clos, .. } => {
            lemma_arg_sets_w(a, b, w, args);
            assert forall|j: int| 0 <= j < clos.len() implies #[trigger] a.clos.contains_key(clos[j]) && b.clos.contains_key(clos[j])
                && clo_sub(a.clos[clos[j]], b.clos[clos[j]], w.contains(clos[j])) by {
                assert(a.clos.contains_key(clos[j]));
            }
            lemma_cat_clos_w(a.clos, b.clos, clos, w);
            lemma_sub_seq_cov(arg_sets(a, args), arg_sets(b, args), 0);
            lemma_cov_concat0(arg_sets(a, args), arg_sets(b, args), cat_clos(a.clos, clos), cat_clos(b.clos, clos));
        },
        _ => {
            assert(eff_sets(b, i).len() == 0);
        },
    }
}

/// `plain_node_ok` in a state below `a`.
pub proof fn lemma_plain_node_w(k: nat, rr: Set<Local>, hg: Map<Local, Local>, i: Instr, a: MState, b: MState, w: Set<CVar>)
    requires
        sub_w(a, b, w),
        instr_ok_m(a, i),
        plain_node_ok(k, rr, hg, i, a),
    ensures
        plain_node_ok(k, rr, hg, i, b),
{
    if has_ret(i) {
        lemma_eff_sets_w(a, b, i, w);
        let ga = eff_sets(a, i);
        let gb = eff_sets(b, i);
        assert forall|j: int, h: Local|
            #![trigger gb[j], hg.contains_key(h)]
            0 <= j < gb.len() && gb[j].1 && hg.contains_key(h) implies !gb[j].0.contains(Group { root: h, path: Seq::empty() }) by {
            assert(has_cov(ga, gb, 0, j));
            let j2 = choose|j2: int| #[trigger] cov_at(ga, gb, 0, j, j2);
            assert(ga[j2].1);
            assert(!ga[j2].0.contains(Group { root: h, path: Seq::empty() }));
        }
    }
}

/// Along an accepted run with covers for the wide closure values `w`, a B1
/// state that the run gives keeps the invariant with the checker state of
/// the next node.
pub proof fn lemma_rc_along(
    k: nat,
    rr: Set<Local>,
    hg: Map<Local, Local>,
    cfg: Cfg,
    rb: Seq<Option<Local>>,
    ss0: SState,
    ms0: MState,
    ann: Seq<MState>,
    w: Set<CVar>,
    path: Seq<nat>,
    trace: Seq<RState>,
    j: nat,
) -> (ss: SState)
    requires
        params_ok(k, rr, hg),
        rc_cfg_ok(k, rr, hg, cfg, rb, ann),
        cfg_check_w(cfg, ms0, ann, w),
        rc_inv(k, rr, hg, trace[0], ss0, ms0),
        is_rc_trace(k, rr, hg, cfg, rb, path, trace),
        j < trace.len(),
    ensures
        rc_inv_w(k, rr, hg, trace[j as int], ss, ann[path[j as int] as int], w),
    decreases j,
{
    if j == 0 {
        assert(sub_w(ann[0], ms0, w));
        ss0
    } else {
        let jm = (j - 1) as int;
        let ss1 = lemma_rc_along(k, rr, hg, cfg, rb, ss0, ms0, ann, w, path, trace, jm as nat);
        let n = path[jm] as int;
        assert(path[jm] < cfg.len());
        let ms = ann[n];
        let m2 = choose|m2: MState| rc_inv(k, rr, hg, trace[jm], ss1, m2) && #[trigger] sub_w(ms, m2, w);
        let rs = trace[jm];
        let rs2 = trace[jm + 1];
        if env_step(k, rr, hg, rs, rs2) && path[jm + 1] == path[jm] {
            let ss2 = lemma_env(k, rr, hg, rs, rs2, ss1, m2);
            assert(sub_w(ann[path[j as int] as int], m2, w));
            ss2
        } else {
            assert(node_step(k, cfg, rb, n, rs, rs2) && cfg[n].succs.contains(path[jm + 1]));
            let i = cfg[n].instr;
            let jj = choose|jj: int| 0 <= jj < cfg[n].succs.len() && cfg[n].succs[jj] == path[jm + 1];
            assert(instr_ok_m(ms, i));
            assert(wide_ok(i, w));
            let c = ann[path[j as int] as int];
            assert(sub_w(ann[cfg[n].succs[jj] as int], post_m(ms, i), w));
            lemma_post_w(ms, m2, i, w);
            let p2 = post_m(m2, i);
            lemma_sub_w_trans(c, post_m(ms, i), p2, w);
            match rb[n] {
                Some(h) => {
                    assert(rc_node_ok(hg, cfg, ann, n, h));
                    // The references of `c`, with the exact captured lists
                    // of `m2` (a borrow changes no closure value).
                    let c2 = MState { locals: c.locals, vars: c.vars, clos: Map::new(c.clos.dom(), |cv: CVar| m2.clos[cv]) };
                    assert(p2.clos == m2.clos);
                    assert forall|cv: CVar| #[trigger] c2.clos.contains_key(cv) implies p2.clos.contains_key(cv) && sub_seq_m(
                        c2.clos[cv],
                        p2.clos[cv],
                    ) by {
                        assert(c.clos.contains_key(cv));
                    }
                    assert(sub_m(c2, p2));
                    if c2.vars.contains_key(i->BorrowPath_dst) {
                        assert(ann[cfg[n].succs[jj] as int].vars.contains_key(i->BorrowPath_dst));
                    }
                    let ss2 = lemma_rc_node(k, rr, hg, rs, rs2, ss1, m2, h, i, c2);
                    assert forall|cv: CVar| #[trigger] c.clos.contains_key(cv) implies c2.clos.contains_key(cv) && clo_sub(
                        c.clos[cv],
                        c2.clos[cv],
                        w.contains(cv),
                    ) by {
                        assert(p2.clos.contains_key(cv));
                    }
                    assert(sub_w(c, c2, w));
                    ss2
                },
                None => {
                    assert(plain_node_ok(k, rr, hg, i, ms));
                    lemma_plain_node_w(k, rr, hg, i, ms, m2, w);
                    lemma_sub_m_refl(p2);
                    lemma_plain_node(k, rr, hg, rs, rs2, ss1, m2, i, p2);
                    post(ss1, i)
                },
            }
        }
    }
}

/// **Soundness of B1rc.** If B1m accepts the CFG with covers for the wide
/// closure values `w` and the conditions of B1rc hold, then no run with
/// shared `rc` objects, from a state whose B1 state selects the start state
/// on the groups of the run, has UB.
pub proof fn cfg_soundness_rc(
    k: nat,
    rr: Set<Local>,
    hg: Map<Local, Local>,
    cfg: Cfg,
    rb: Seq<Option<Local>>,
    ss0: SState,
    ms0: MState,
    ann: Seq<MState>,
    w: Set<CVar>,
    path: Seq<nat>,
    trace: Seq<RState>,
)
    requires
        params_ok(k, rr, hg),
        rc_cfg_ok(k, rr, hg, cfg, rb, ann),
        cfg_check_w(cfg, ms0, ann, w),
        rc_inv(k, rr, hg, trace[0], ss0, ms0),
        is_rc_trace(k, rr, hg, cfg, rb, path, trace),
    ensures
        forall|j: int| 0 <= j < trace.len() ==> !#[trigger] ub(trace[j].v, cfg[path[j] as int].instr),
{
    assert forall|j: int| 0 <= j < trace.len() implies !#[trigger] ub(trace[j].v, cfg[path[j] as int].instr) by {
        let ss = lemma_rc_along(k, rr, hg, cfg, rb, ss0, ms0, ann, w, path, trace, j as nat);
        let n = path[j] as int;
        assert(path[j] < cfg.len());
        let ms = ann[n];
        let m2 = choose|m2: MState| rc_inv(k, rr, hg, trace[j], ss, m2) && #[trigger] sub_w(ms, m2, w);
        let i = cfg[n].instr;
        assert(instr_ok_m(ms, i));
        assert(wide_ok(i, w));
        lemma_post_w(ms, m2, i, w);
        if rb[n] is None {
            assert(plain_node_ok(k, rr, hg, i, ms));
            lemma_plain_node_w(k, rr, hg, i, ms, m2, w);
            lemma_sel_tr(k, rr, trace[j], ss, m2);
            lemma_tr_instr_ok(k, rr, trace[j], m2, i);
            lemma_sel_post(ss, tr(k, rr, trace[j], m2), i);
            lemma_no_ub(trace[j].v, ss, i);
        } else {
            assert(rc_node_ok(hg, cfg, ann, n, rb[n]->0));
        }
    }
}

// ---------------------------------------------------------------------------
// A call that takes the object away from a handle
// ---------------------------------------------------------------------------

/// **A reference to the handle itself.** If the set of the checker of a
/// mutable argument of a call has only the root group of handle `h`, then
/// in each run state of the invariant the argument points to the root of
/// `h`: the call can take the object away from `h` (`fp_handle`). So a run
/// of B1rc can follow a program that moves the handle into the call.
pub proof fn lemma_cell_fp(
    k: nat,
    rr: Set<Local>,
    hg: Map<Local, Local>,
    rs: RState,
    ss: SState,
    ms: MState,
    args: Seq<(Var, bool)>,
    ret: Option<Ret>,
    h: Local,
    a: int,
)
    requires
        params_ok(k, rr, hg),
        rc_inv(k, rr, hg, rs, ss, ms),
        hg.contains_key(h),
        0 <= a < args.len(),
        args[a].1,
        ms.vars.contains_key(args[a].0),
        forall|g: Group| #[trigger] ms.vars[args[a].0].contains(g) ==> g == root_group(h),
    ensures
        fp_handle(rs.v, Instr::Call { args, ret }, h),
{
    let w = args[a].0;
    let s = ms.vars[w];
    assert(ss.vars.contains_key(w) && tr_g(k, rr, rs, s, ss.vars[w]));
    if exists|h2: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, ss.vars[w], h2, q) {
        let (h2, q) = choose|h2: Local, q: Seq<Label>| #[trigger] wit(k, rs, s, ss.vars[w], h2, q);
        assert(s.contains(Group { root: h2, path: q }));
        assert(Group { root: h2, path: q } == root_group(h));
        assert(false);
    }
    assert(s.contains(ss.vars[w]));
    assert(ss.vars[w] == root_group(h));
    assert(ref_ok(rs.v, ss.vars[w], w));
    let g = root_group(h);
    let r = choose|r: Route| labels(r) == g.path && #[trigger] resolve(rs.v.heap, rs.v.locals[g.root], r) == Some(rs.v.vars[w].addr);
    assert(labels(r).len() == r.len());
    assert(r.len() == 0);
    assert(rs.v.vars[w].addr == rs.v.locals[h]);
    let ps = arg_ptrs(rs.v, args);
    assert(ps[a].1 && ps[a].0.addr == rs.v.locals[h]);
    assert(is_mut_root(ps, rs.v.locals[h]));
}

/// **B1rc, moves of a handle.** On each step of a run at a node whose
/// instruction is a `Call` with a mutable argument whose set at the node has
/// only the root group of handle `h`, the call can take the object away
/// from `h` (`fp_handle`). So the run can follow a program that moves `h`
/// into the call there: `plain_step` lets the step drop the object of `h`.
pub proof fn thm_cell_moves_rc(
    k: nat,
    rr: Set<Local>,
    hg: Map<Local, Local>,
    cfg: Cfg,
    rb: Seq<Option<Local>>,
    ss0: SState,
    ms0: MState,
    ann: Seq<MState>,
    w: Set<CVar>,
    path: Seq<nat>,
    trace: Seq<RState>,
    j: int,
    h: Local,
    a: int,
)
    requires
        params_ok(k, rr, hg),
        rc_cfg_ok(k, rr, hg, cfg, rb, ann),
        cfg_check_w(cfg, ms0, ann, w),
        rc_inv(k, rr, hg, trace[0], ss0, ms0),
        is_rc_trace(k, rr, hg, cfg, rb, path, trace),
        0 <= j < trace.len(),
        hg.contains_key(h),
        cfg[path[j] as int].instr is Call,
        0 <= a < cfg[path[j] as int].instr->Call_args.len(),
        cfg[path[j] as int].instr->Call_args[a].1,
        forall|g: Group|
            ann[path[j] as int].vars.contains_key(cfg[path[j] as int].instr->Call_args[a].0)
                && #[trigger] ann[path[j] as int].vars[cfg[path[j] as int].instr->Call_args[a].0].contains(g) ==> g
                == root_group(h),
    ensures
        fp_handle(trace[j].v, cfg[path[j] as int].instr, h),
{
    let ss = lemma_rc_along(k, rr, hg, cfg, rb, ss0, ms0, ann, w, path, trace, j as nat);
    let n = path[j] as int;
    assert(path[j] < cfg.len());
    let i = cfg[n].instr;
    let m2 = choose|m2: MState| rc_inv(k, rr, hg, trace[j], ss, m2) && #[trigger] sub_w(ann[n], m2, w);
    assert(instr_ok_m(ann[n], i));
    match i {
        Instr::Call { args, ret } => {
            assert(ann[n].vars.contains_key(args[a].0));
            assert(m2.vars.contains_key(args[a].0));
            lemma_cell_fp(k, rr, hg, trace[j], ss, m2, args, ret, h, a);
        },
        _ => {},
    }
}

} // verus!
