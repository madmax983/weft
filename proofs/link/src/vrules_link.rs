//! # L-vrules. The rules of signatures, calls and tasks
//!
//! Track P, "The rules of signatures, calls and tasks as built"
//! (`docs/plan/core-ir.md` 6). The checker decides W0402, W0703, W0312,
//! W0203, W0204, W0605, W0406, W0401, W0403 and `stealable` with the
//! verified `sig_rules` and `task_modes`. Their postconditions are the
//! relations of `spec/weft.dl` in the form of the Datalog rules. This file
//! joins them to the facts and to the models:
//!
//! * `thm_mutates_on_tables`: on the copy of the row form of the tables,
//!   `mutates_at(P, M)` with the rule of the effects is exactly a typed fact
//!   `mutates_at(P, M)` of the tables, or a typed fact `performs_at(P, Cap)`
//!   with a typed fact `footprint(Cap, M)`.
//! * `thm_checker_mut_rules`, `thm_checker_call_rules`: the steps of the
//!   checker as one exec function, from the tables of `FnFacts` to the
//!   results: the row form (`fact_rows`), the copy (`w_facts`), the indexes
//!   (`W0301::new`) and the decisions. Each result is exactly the relation of
//!   the spec on the copy of the row form of the tables.
//! * `thm_within_model`: `within(M, D)` of the spec on well formed facts
//!   puts the footprint of `M` inside the footprint of `D` in the B3 layout
//!   model, when the steps have the same stability. So a mutation that a
//!   declared place covers (W0703) or that is below a shared root (W0402)
//!   writes only memory of that place.
//! * `thm_inside_model`: `inside_stated(A, D)` of the spec (W0203, W0204,
//!   W0605) puts the footprint of `A` inside the footprint of `D` (or of the
//!   base of a wildcard `D`), and a change of `D` does not invalidate a
//!   reference into `A` (rule 3).
//! * The vacuity guards `ex_sig_rules_not_vacuous`,
//!   `ex_call_rules_not_vacuous` and `ex_task_modes_not_vacuous`: on small
//!   facts, each decision gives a fact, and leaves out another fact.

use vstd::prelude::*;
use crate::copies::*;
use crate::footprint_link::{foot, same_stab, thm_inside_stated_sound, thm_within_footprint};
use crate::ids::*;
use crate::layout::{lkills, PStep};
use crate::model::Local;
use crate::places::{spec_inside_stated, spec_invalidates, spec_within, Step, StepKind};
use crate::places_link::lplace;
use crate::sig_rules::*;
use crate::tables::*;
use crate::task_modes::*;
use crate::w0301::{W0301, WFacts, WPlace, s_mutates_at, s_wf, s_overlaps, s_prefix, s_alias, s_place_wf, rel, st, rt, par};

verus! {

// ---------------------------------------------------------------------------
// The facts of the tables
// ---------------------------------------------------------------------------

/// **The mutations are the typed facts.** On the copy `w` of the row form
/// `r` of the tables `t`, `mutates_at(P, M)` with the rule of the effects
/// (`s_mutates_at`) holds exactly when the tables have the fact
/// `mutates_at(P, M)`, or the facts `performs_at(P, Cap)` and
/// `footprint(Cap, M)`.
pub proof fn thm_mutates_on_tables(t: Tables, r: FactRows, w: WFacts, n: NodeId, m: PlaceId)
    requires
        spec_rows_of(t, r),
        spec_w_of(r, w),
    ensures
        s_mutates_at(w, n.spec_ix() as int, m.spec_ix() as int) == (spec_fact2(t.mutates_at@, n, m) || exists|c: CapId|
            #[trigger] spec_fact2(t.performs_at@, n, c) && spec_fact2(t.footprint@, c, m)),
{
    let (ni, mi) = (n.spec_ix() as int, m.spec_ix() as int);
    lemma_rows_are_facts(t.mutates_at@, n, m);
    assert(rel(w.mutates_at@, ni, mi) == crate::flows::spec_has(r.mutates_at@, ni, mi));
    if exists|c: int| #[trigger] rel(w.performs_at@, ni, c) && rel(w.footprint@, c, mi) {
        let c = choose|c: int| #[trigger] rel(w.performs_at@, ni, c) && rel(w.footprint@, c, mi);
        let k = choose|k: int| 0 <= k < w.performs_at@.len() && (#[trigger] w.performs_at@[k]).0 as int == ni
            && w.performs_at@[k].1 as int == c;
        let cid = t.performs_at@[k].1;
        assert(r.performs_at@[k] == (t.performs_at@[k].0.spec_ix(), cid.spec_ix()));
        assert(crate::flows::spec_has(r.performs_at@, ni, cid.spec_ix() as int));
        lemma_rows_are_facts(t.performs_at@, n, cid);
        assert(crate::flows::spec_has(r.footprint@, cid.spec_ix() as int, mi));
        lemma_rows_are_facts(t.footprint@, cid, m);
        assert(spec_fact2(t.performs_at@, n, cid) && spec_fact2(t.footprint@, cid, m));
    }
    if exists|c: CapId| #[trigger] spec_fact2(t.performs_at@, n, c) && spec_fact2(t.footprint@, c, m) {
        let c = choose|c: CapId| #[trigger] spec_fact2(t.performs_at@, n, c) && spec_fact2(t.footprint@, c, m);
        lemma_rows_are_facts(t.performs_at@, n, c);
        lemma_rows_are_facts(t.footprint@, c, m);
        assert(rel(w.performs_at@, ni, c.spec_ix() as int) && rel(w.footprint@, c.spec_ix() as int, mi));
    }
}

// ---------------------------------------------------------------------------
// The steps of the checker
// ---------------------------------------------------------------------------

/// **W0402 and W0703 as the checker runs them.** From the tables of
/// `FnFacts`: the row form, the copy, the indexes and
/// `sig_rules::mutation_rules`, with the verified input flag
/// `param_rooted(P)` of each place (`tables::param_rooted`). The rows of the
/// result are exactly `shared_mutation(P, M)` and `unauthorized_mut(P, M)`
/// of the spec on the copy of the row form of the tables, with
/// `param_rooted(P)` of the roots of the tables (`s_param_rooted`). `None`
/// makes the checker stop.
pub fn thm_checker_mut_rules(
    t: &Tables,
    sig: bool,
    declared: &[PlaceId],
    shared: &[PlaceId],
) -> (res: (FactRows, Option<(W0301, MutHits)>))
    ensures
        spec_rows_of(*t, res.0),
        res.1 matches Some((s, h)) ==> {
            &&& spec_w_of(res.0, s.facts)
            &&& s.inv()
            &&& forall|p: int, m: int|
                #[trigger] crate::flows::spec_has(h.shared@, p, m) == s_shared_mutation(s.facts, shared@, p, m)
            &&& forall|p: int, m: int|
                #[trigger] crate::flows::spec_has(h.unauthorized@, p, m) == s_unauthorized_mut(
                    s.facts,
                    sig,
                    Seq::new(t.places@.len(), |k: int| s_param_rooted(*t, k)),
                    declared@,
                    p,
                    m,
                )
        },
{
    let r = fact_rows(t);
    let w = w_facts(&r);
    let s = match W0301::new(w) {
        Some(s) => s,
        None => return (r, None),
    };
    let rooted = param_rooted(t);
    match mutation_rules(&s, sig, &rooted, declared, shared) {
        Some(h) => (r, Some((s, h))),
        None => (r, None),
    }
}

/// The results of [`thm_checker_call_rules`].
pub struct CallHits {
    /// `alias_conflict(P, M, A)`.
    pub conflicts: Vec<(NodeId, PlaceId, PlaceId)>,
    /// `arg_outside(P, I, A)`.
    pub args: Vec<(NodeId, u32, PlaceId)>,
    /// `ref_outside(P, A)`.
    pub refs: Vec<(NodeId, PlaceId)>,
    /// `not_uniq(P, I)`.
    pub uniq: Vec<(NodeId, u32)>,
}

/// **W0312, W0203, W0204, W0605 and W0406 as the checker runs them.** From
/// the tables of `FnFacts` and the facts of the calls: each result is
/// exactly the relation of the spec on the copy of the row form of the
/// tables. `None` makes the checker stop.
pub fn thm_checker_call_rules(
    t: &Tables,
    call_mut: &[(NodeId, PlaceId, u32)],
    arg_at: &[(NodeId, u32, PlaceId)],
    param_in: &[(NodeId, u32, PlaceId)],
    ref_at: &[(NodeId, PlaceId)],
    ref_in: &[(NodeId, PlaceId)],
    uniq_param: &[(NodeId, u32)],
    arg_aliased: &[(NodeId, u32)],
) -> (res: (FactRows, Option<(W0301, CallHits)>))
    ensures
        spec_rows_of(*t, res.0),
        res.1 matches Some((s, h)) ==> {
            &&& spec_w_of(res.0, s.facts)
            &&& s.inv()
            &&& forall|x: (NodeId, PlaceId, PlaceId)|
                #[trigger] h.conflicts@.contains(x) == s_alias_conflict(s.facts, call_mut@, t.call_arg@, x)
            &&& forall|x: (NodeId, u32, PlaceId)| #[trigger] h.args@.contains(x) == s_arg_outside(s.facts, arg_at@, param_in@, x)
            &&& forall|x: (NodeId, PlaceId)| #[trigger] h.refs@.contains(x) == s_ref_outside(s.facts, ref_at@, ref_in@, x)
            &&& forall|x: (NodeId, u32)| #[trigger] h.uniq@.contains(x) == s_not_uniq(uniq_param@, arg_aliased@, x)
        },
{
    let r = fact_rows(t);
    let w = w_facts(&r);
    let s = match W0301::new(w) {
        Some(s) => s,
        None => return (r, None),
    };
    let mut calls: u64 = 0;
    let conflicts = match alias_conflict(&s, call_mut, t.call_arg, &mut calls) {
        Some(x) => x,
        None => return (r, None),
    };
    let args = match arg_outside(&s, arg_at, param_in) {
        Some(x) => x,
        None => return (r, None),
    };
    let refs = match ref_outside(&s, ref_at, ref_in) {
        Some(x) => x,
        None => return (r, None),
    };
    let uniq = match not_uniq(&s, uniq_param, arg_aliased) {
        Some(x) => x,
        None => return (r, None),
    };
    (r, Some((s, CallHits { conflicts, args, refs, uniq })))
}

// ---------------------------------------------------------------------------
// The input flags of the task rules
// ---------------------------------------------------------------------------

/// The task facts `f` are the facts of the tables `t`: the input flags
/// `fork_task(T)`, `nonportable(V)` and `uniq(V)` of the tables
/// (`tables::s_task_flags`), the captures of the tables, and the other
/// relations of the task rules.
pub open spec fn s_task_facts_of(
    t: Tables,
    mut_through: Seq<(TaskId, VarId)>,
    opaque: Seq<TaskId>,
    spawns_in: Seq<(TaskId, TaskId)>,
    f: TaskFacts,
) -> bool {
    &&& f.tasks == t.tasks
    &&& f.fork@ == Seq::new(t.task_kinds@.len(), |k: int| s_fork_task(t, k))
    &&& f.nonportable@ == Seq::new(t.vars@.len(), |k: int| t.vars@[k].nonportable)
    &&& f.uniq@ == Seq::new(t.vars@.len(), |k: int| t.vars@[k].uniq)
    &&& f.captures@ == t.captures@
    &&& f.mut_through@ == mut_through
    &&& f.opaque@ == opaque
    &&& f.spawns_in@ == spawns_in
}

/// A set that is closed under the rules of `pinned` for `f` is closed for
/// `g`, if `g` has the same pins and the same `spawns_in`.
proof fn lemma_pin_closed_same(f: TaskFacts, g: TaskFacts, s: Set<int>)
    requires
        forall|i: int| #[trigger] s_pin_base(f, i) == s_pin_base(g, i),
        f.spawns_in@ == g.spawns_in@,
        s_pin_closed(f, s),
    ensures
        s_pin_closed(g, s),
{
    assert forall|t: int| #[trigger] s_pin_base(g, t) implies s.contains(t) by {
        assert(s_pin_base(f, t));
    }
    assert forall|k: int|
        0 <= k < g.spawns_in@.len() && s.contains((#[trigger] g.spawns_in@[k]).1.spec_ix() as int) implies s.contains(
        g.spawns_in@[k].0.spec_ix() as int,
    ) by {
        assert(f.spawns_in@[k] == g.spawns_in@[k]);
    }
}

/// The task rules read only the facts of their input: two task facts with
/// the same lists give the same relations.
pub proof fn lemma_task_facts_same(f: TaskFacts, g: TaskFacts)
    requires
        f.tasks == g.tasks,
        f.fork@ == g.fork@,
        f.nonportable@ == g.nonportable@,
        f.uniq@ == g.uniq@,
        f.captures@ == g.captures@,
        f.mut_through@ == g.mut_through@,
        f.opaque@ == g.opaque@,
        f.spawns_in@ == g.spawns_in@,
    ensures
        forall|x: (TaskId, VarId)| #[trigger] s_nonportable_capture(f, x) == s_nonportable_capture(g, x),
        forall|x: (TaskId, VarId)| #[trigger] s_shared_mut_capture(f, x) == s_shared_mut_capture(g, x),
        forall|i: int| #[trigger] s_stealable(f, i) == s_stealable(g, i),
{
    assert forall|i: int| #[trigger] s_pin_base(f, i) == s_pin_base(g, i) by {
        assert forall|x: (TaskId, VarId)| #[trigger] s_pins(f, x) == s_pins(g, x) by {}
    }
    assert forall|s: Set<int>| #[trigger] s_pin_closed(f, s) == s_pin_closed(g, s) by {
        if s_pin_closed(f, s) {
            lemma_pin_closed_same(f, g, s);
        }
        if s_pin_closed(g, s) {
            lemma_pin_closed_same(g, f, s);
        }
    }
    assert forall|i: int| #[trigger] s_stealable(f, i) == s_stealable(g, i) by {
        if s_pinned(f, i) {
            assert forall|s: Set<int>| #[trigger] s_pin_closed(g, s) implies s.contains(i) by {
                assert(s_pin_closed(f, s));
            }
        }
        if s_pinned(g, i) {
            assert forall|s: Set<int>| #[trigger] s_pin_closed(f, s) implies s.contains(i) by {
                assert(s_pin_closed(g, s));
            }
        }
    }
}

/// **W0401, W0403 and `stealable` as the checker runs them.** From the
/// tables of `FnFacts`: the verified input flags (`tables::task_flags`),
/// the task facts and the decisions of `task_modes`. For each task facts
/// with the input flags of the tables (`s_task_facts_of`), the results are
/// exactly `nonportable_capture(T, V)`, `shared_mut_capture(T, V)` and
/// `stealable(T)` of the spec. `None` makes the checker stop.
pub fn thm_checker_task_rules(
    t: &Tables,
    mut_through: &[(TaskId, VarId)],
    opaque: &[TaskId],
    spawns_in: &[(TaskId, TaskId)],
) -> (res: Option<(ForkHits, Vec<usize>)>)
    ensures
        res matches Some((h, out)) ==> forall|f: TaskFacts| #[trigger] s_task_facts_of(*t, mut_through@, opaque@, spawns_in@, f) ==> {
            &&& forall|x: (TaskId, VarId)| #[trigger] h.nonportable@.contains(x) == s_nonportable_capture(f, x)
            &&& forall|x: (TaskId, VarId)| #[trigger] h.shared_mut@.contains(x) == s_shared_mut_capture(f, x)
            &&& forall|i: int| #[trigger] crate::copies::spec_item(out@, i) == s_stealable(f, i)
        },
{
    let flags = task_flags(t);
    let tf = TaskFacts {
        tasks: t.tasks,
        fork: flags.fork.as_slice(),
        nonportable: flags.nonportable.as_slice(),
        uniq: flags.uniq.as_slice(),
        captures: t.captures,
        mut_through,
        opaque,
        spawns_in,
    };
    let h = match fork_captures(&tf) {
        Some(h) => h,
        None => return None,
    };
    let out = match stealable(&tf) {
        Some(x) => x,
        None => return None,
    };
    proof {
        assert forall|f: TaskFacts| #[trigger] s_task_facts_of(*t, mut_through@, opaque@, spawns_in@, f) implies {
            &&& forall|x: (TaskId, VarId)| #[trigger] h.nonportable@.contains(x) == s_nonportable_capture(f, x)
            &&& forall|x: (TaskId, VarId)| #[trigger] h.shared_mut@.contains(x) == s_shared_mut_capture(f, x)
            &&& forall|i: int| #[trigger] crate::copies::spec_item(out@, i) == s_stealable(f, i)
        } by {
            lemma_task_facts_same(tf, f);
        }
    }
    Some((h, out))
}

// ---------------------------------------------------------------------------
// The place relations in the layout model
// ---------------------------------------------------------------------------

/// **`within` in the model.** On well formed facts, `within(M, D)` of the
/// spec gives one root, and if the steps of `M` and `D` have the same
/// stability, the B3 footprint of `M` is inside the footprint of `D`, for
/// all split points.
pub proof fn thm_within_model(
    w: WFacts,
    m: int,
    d: int,
    cut: spec_fn(u32) -> nat,
    root: Local,
    r: Local,
    c: Seq<(PStep, nat)>,
)
    requires
        s_wf(w),
        0 <= m < w.places@.len(),
        0 <= d < w.places@.len(),
        s_within(w, m, d),
    ensures
        rt(w, m) == rt(w, d),
        spec_within(st(w, m), st(w, d)),
        same_stab(st(w, m), st(w, d)) && foot(cut, root, st(w, m), r, c) ==> foot(cut, root, st(w, d), r, c),
{
    lemma_within(w, m, d);
    thm_within_footprint(cut, root, st(w, m), st(w, d), r, c);
}

/// **`inside_stated` in the model.** On well formed facts,
/// `inside_stated(A, D)` of the spec gives the test of the checker on the
/// steps. For a plain `D`: the roots are equal, a change of `D` does not
/// invalidate a reference into `A` (rule 3, also in the B3 model), and the
/// footprint of `A` is inside the footprint of `D` when the steps have the
/// same stability. For a wildcard `D`: the same with the base of `D`.
pub proof fn thm_inside_model(
    w: WFacts,
    a: int,
    d: int,
    cut: spec_fn(u32) -> nat,
    root: Local,
    r: Local,
    c: Seq<(PStep, nat)>,
)
    requires
        s_wf(w),
        0 <= a < w.places@.len(),
        0 <= d < w.places@.len(),
        s_inside_stated(w, a, d),
    ensures
        !w.places@[d].wildcard ==> rt(w, a) == rt(w, d) && !spec_invalidates(st(w, d), st(w, a))
            && !lkills(lplace(root, st(w, d)), lplace(root, st(w, a)))
            && (same_stab(st(w, a), st(w, d)) && foot(cut, root, st(w, a), r, c) ==> foot(cut, root, st(w, d), r, c)),
        w.places@[d].wildcard ==> rt(w, a) == rt(w, par(w, d))
            && (same_stab(st(w, a), st(w, par(w, d))) && foot(cut, root, st(w, a), r, c) ==> foot(
            cut,
            root,
            st(w, par(w, d)),
            r,
            c,
        )),
{
    lemma_inside(w, a, d);
    let wild = w.places@[d].wildcard;
    let base = if wild { Some(st(w, par(w, d))) } else { None::<Seq<Step>> };
    thm_inside_stated_sound(cut, root, st(w, a), st(w, d), wild, base, r, c);
}

// ---------------------------------------------------------------------------
// Vacuity guards
// ---------------------------------------------------------------------------

/// The facts of the guards: three places of one root `p0`, `p1 = p0.f`
/// (a stable field step) and `p2 = p0[_]` (an unstable element step). Node
/// 0 mutates `p1`, node 1 mutates `p2`.
fn ex_facts() -> (w: WFacts)
    ensures
        s_wf(w),
        w.nodes == 2,
        w.places@.len() == 3,
        w.mutates_at@ == seq![(0usize, 1usize), (1usize, 2usize)],
        rt(w, 0) == 0 && rt(w, 1) == 0 && rt(w, 2) == 0,
        !w.places@[0].wildcard && !w.places@[1].wildcard && !w.places@[2].wildcard,
        st(w, 0).len() == 0,
        st(w, 1) == seq![Step { kind: StepKind::Field { id: 1 }, unstable: false }],
        st(w, 2) == seq![Step { kind: StepKind::Elem, unstable: true }],
        w.places@[1].parent == Some(0usize),
        w.places@[2].parent == Some(0usize),
{
    let mut places: Vec<WPlace> = Vec::new();
    places.push(WPlace { root: 0, parent: None, steps: Vec::new(), wildcard: false, one_place: false });
    let mut s1: Vec<Step> = Vec::new();
    s1.push(Step { kind: StepKind::Field { id: 1 }, unstable: false });
    places.push(WPlace { root: 0, parent: Some(0), steps: s1, wildcard: false, one_place: false });
    let mut s2: Vec<Step> = Vec::new();
    s2.push(Step { kind: StepKind::Elem, unstable: true });
    places.push(WPlace { root: 0, parent: Some(0), steps: s2, wildcard: false, one_place: false });
    let mut mutates_at: Vec<(usize, usize)> = Vec::new();
    mutates_at.push((0, 1));
    mutates_at.push((1, 2));
    let w = WFacts {
        places,
        nodes: 2,
        vars: 1,
        roots: 1,
        caps: 0,
        points_into: Vec::new(),
        mutates_at,
        performs_at: Vec::new(),
        footprint: Vec::new(),
        lends_mut: Vec::new(),
        writes_via: Vec::new(),
        owner: Vec::new(),
        moved_at: Vec::new(),
        scope_end: Vec::new(),
        unwound_at: Vec::new(),
        releases_at: Vec::new(),
        moved_part: Vec::new(),
    };
    proof {
        assert(st(w, 1).drop_last() =~= st(w, 0));
        assert(st(w, 2).drop_last() =~= st(w, 0));
        assert(s_place_wf(w, 0));
        assert(s_place_wf(w, 1));
        assert(s_place_wf(w, 2));
        assert(w.mutates_at@[0] == (0usize, 1usize));
        assert(w.mutates_at@[1] == (1usize, 2usize));
        assert(st(w, 1) =~= seq![Step { kind: StepKind::Field { id: 1 }, unstable: false }]);
        assert(st(w, 2) =~= seq![Step { kind: StepKind::Elem, unstable: true }]);
        assert(w.mutates_at@ =~= seq![(0usize, 1usize), (1usize, 2usize)]);
    }
    w
}

/// **W0402 and W0703 are not vacuous.** With `shared_root(p1)` and
/// `declared_mut(p1)` on the facts of `ex_facts`: node 0 mutates the
/// shared place `p1` (W0402) inside the declared place (no W0703), and
/// node 1 mutates `p2`, which is not inside `p1` (W0703, no W0402).
pub fn ex_sig_rules_not_vacuous() {
    let w = ex_facts();
    let s = match W0301::new(w) {
        Some(s) => s,
        None => {
            proof {
                assert(false);
            }
            return;
        },
    };
    let mut rooted: Vec<bool> = Vec::new();
    rooted.push(true);
    rooted.push(true);
    rooted.push(true);
    let mut ds: Vec<PlaceId> = Vec::new();
    ds.push(PlaceId(1));
    proof {
        assert(s_places_in(s.facts, ds@));
    }
    let h = match mutation_rules(&s, true, &rooted, &ds, &ds) {
        Some(h) => h,
        None => {
            proof {
                assert(false);
            }
            return;
        },
    };
    proof {
        let w = s.facts;
        assert(rel(w.mutates_at@, 0, 1)) by {
            assert(w.mutates_at@[0] == (0usize, 1usize));
        }
        assert(rel(w.mutates_at@, 1, 2)) by {
            assert(w.mutates_at@[1] == (1usize, 2usize));
        }
        assert(s_within(w, 1, 1)) by {
            assert(s_pointwise(w, 1, 1));
        }
        lemma_within(w, 2, 1);
        assert(!s_within(w, 2, 1)) by {
            assert(!crate::places::spec_step_within(st(w, 2)[0], st(w, 1)[0]));
        }
        assert(ds@[0].spec_ix() == 1);
        assert(s_any_within(w, 1, ds@));
        assert(!s_any_within(w, 2, ds@));
        assert(rooted@[1] && rooted@[2]);
        // W0402 at node 0, not at node 1.
        assert(crate::flows::spec_has(h.shared@, 0, 1));
        assert(!crate::flows::spec_has(h.shared@, 1, 2));
        // W0703 at node 1, not at node 0.
        assert(crate::flows::spec_has(h.unauthorized@, 1, 2));
        assert(!crate::flows::spec_has(h.unauthorized@, 0, 1));
    }
}

/// **W0312, W0203, W0204 and W0406 are not vacuous.** On the facts of
/// `ex_facts`: a call at node 0 mutates `p0` through parameter 0, and gives
/// `p1` to parameter 1 (W0312), and `p1` to parameter 0 too (no conflict:
/// the same parameter). Parameters 0 and 1 state `in p0`: the argument `p1`
/// (a stable step) is inside, the argument `p2` (an unstable step) is not
/// (W0203). The same for a returned reference (W0204). A `@ uniq` parameter
/// with an aliased argument gives W0406, one with a `uniq` argument does
/// not.
pub fn ex_call_rules_not_vacuous() {
    let w = ex_facts();
    let s = match W0301::new(w) {
        Some(s) => s,
        None => {
            proof {
                assert(false);
            }
            return;
        },
    };
    let (n0, p0, p1, p2) = (NodeId(0), PlaceId(0), PlaceId(1), PlaceId(2));
    let mut cm: Vec<(NodeId, PlaceId, u32)> = Vec::new();
    cm.push((n0, p0, 0));
    let mut ca: Vec<(NodeId, PlaceId, u32)> = Vec::new();
    ca.push((n0, p1, 1));
    ca.push((n0, p1, 0));
    let mut calls: u64 = 0;
    let mut at: Vec<(NodeId, u32, PlaceId)> = Vec::new();
    at.push((n0, 0, p1));
    at.push((n0, 1, p2));
    let mut pin: Vec<(NodeId, u32, PlaceId)> = Vec::new();
    pin.push((n0, 0, p0));
    pin.push((n0, 1, p0));
    let mut rat: Vec<(NodeId, PlaceId)> = Vec::new();
    rat.push((n0, p1));
    rat.push((n0, p2));
    let mut rin: Vec<(NodeId, PlaceId)> = Vec::new();
    rin.push((n0, p0));
    let mut up: Vec<(NodeId, u32)> = Vec::new();
    up.push((n0, 0));
    up.push((n0, 1));
    let mut al: Vec<(NodeId, u32)> = Vec::new();
    al.push((n0, 1));
    proof {
        let w = s.facts;
        assert(s_calls_in(w, cm@) && s_calls_in(w, ca@));
        assert(s_args_in(w, at@) && s_args_in(w, pin@));
        assert(s_refs_in(w, rat@) && s_refs_in(w, rin@));
        assert(s_keys_in(w, up@) && s_keys_in(w, al@));
    }
    let conflicts = match alias_conflict(&s, &cm, &ca, &mut calls) {
        Some(x) => x,
        None => {
            proof {
                assert(false);
            }
            return;
        },
    };
    let args = match arg_outside(&s, &at, &pin) {
        Some(x) => x,
        None => {
            proof {
                assert(false);
            }
            return;
        },
    };
    let refs = match ref_outside(&s, &rat, &rin) {
        Some(x) => x,
        None => {
            proof {
                assert(false);
            }
            return;
        },
    };
    let uniq = match not_uniq(&s, &up, &al) {
        Some(x) => x,
        None => {
            proof {
                assert(false);
            }
            return;
        },
    };
    proof {
        let w = s.facts;
        // W0312: `p0` overlaps `p1` (a prefix), and the parameters differ.
        assert(s_alias(w, 0, 0));
        assert(s_prefix(w, 0, 0));
        assert(s_prefix(w, 0, 1));
        assert(s_overlaps(w, 0, 1));
        assert(s_conflict_at(w, cm@, ca@, 0, 0));
        assert(s_conflict_fact(cm@, ca@, 0, 0) == (n0, p0, p1));
        assert(conflicts@.contains((n0, p0, p1)));
        // The fact of the same parameter gives no conflict: each conflict
        // is the conflict of the first fact of `call_arg`.
        assert(!s_conflict_at(w, cm@, ca@, 0, 1));
        // W0203 for `p2`, not for `p1`.
        lemma_inside(w, 1, 0);
        lemma_inside(w, 2, 0);
        assert(s_inside_stated(w, 1, 0)) by {
            assert(!crate::places::spec_crosses_unstable(0, st(w, 1))) by {
                assert(!st(w, 1)[0].unstable);
            }
        }
        assert(!s_inside_stated(w, 2, 0)) by {
            assert(st(w, 2)[0].unstable);
        }
        assert(at@[0] == (n0, 0u32, p1));
        assert(at@[1] == (n0, 1u32, p2));
        assert(s_arg_inside(w, pin@, (n0, 0u32, p1))) by {
            assert(pin@[0] == (n0, 0u32, p0));
        }
        assert(!s_arg_inside(w, pin@, (n0, 1u32, p2)));
        assert(args@.contains((n0, 1u32, p2)));
        assert(!args@.contains((n0, 0u32, p1)));
        // W0204 for `p2`, not for `p1`.
        assert(rat@[0] == (n0, p1));
        assert(rat@[1] == (n0, p2));
        assert(s_ref_inside(w, rin@, (n0, p1))) by {
            assert(rin@[0] == (n0, p0));
        }
        assert(!s_ref_inside(w, rin@, (n0, p2)));
        assert(refs@.contains((n0, p2)));
        assert(!refs@.contains((n0, p1)));
        // W0406 for parameter 1, not for parameter 0.
        assert(up@[1] == (n0, 1u32));
        assert(al@[0] == (n0, 1u32));
        assert(uniq@.contains((n0, 1u32)));
        assert(!al@.contains((n0, 0u32)));
        assert(!uniq@.contains((n0, 0u32)));
    }
}

/// **W0401 and `stealable` are not vacuous.** Three tasks: the fork branch
/// `t1` captures the nonportable `v0` (W0401), and `t0` starts `t1`
/// (`spawns_in(t0, t1)`). So `t1` and `t0` are pinned, and only `t2` is
/// stealable.
pub fn ex_task_modes_not_vacuous() {
    let mut fork: Vec<bool> = Vec::new();
    fork.push(false);
    fork.push(true);
    fork.push(false);
    let mut np: Vec<bool> = Vec::new();
    np.push(true);
    let mut un: Vec<bool> = Vec::new();
    un.push(false);
    let mut cap: Vec<(TaskId, VarId)> = Vec::new();
    cap.push((TaskId(1), VarId(0)));
    let mt: Vec<(TaskId, VarId)> = Vec::new();
    let op: Vec<TaskId> = Vec::new();
    let mut sp: Vec<(TaskId, TaskId)> = Vec::new();
    sp.push((TaskId(0), TaskId(1)));
    let f = TaskFacts {
        tasks: 3,
        fork: fork.as_slice(),
        nonportable: np.as_slice(),
        uniq: un.as_slice(),
        captures: cap.as_slice(),
        mut_through: mt.as_slice(),
        opaque: op.as_slice(),
        spawns_in: sp.as_slice(),
    };
    proof {
        assert(f.captures@[0] == (TaskId(1), VarId(0)));
        assert(f.spawns_in@[0] == (TaskId(0), TaskId(1)));
        assert(s_tasks_in(f));
    }
    let hits = match fork_captures(&f) {
        Some(h) => h,
        None => {
            proof {
                assert(false);
            }
            return;
        },
    };
    let free = match stealable(&f) {
        Some(x) => x,
        None => {
            proof {
                assert(false);
            }
            return;
        },
    };
    proof {
        assert(f.captures@.contains((TaskId(1), VarId(0))));
        assert(hits.nonportable@.contains((TaskId(1), VarId(0))));
        assert(!hits.shared_mut@.contains((TaskId(1), VarId(0))));
        assert(s_pin_base(f, 1)) by {
            assert(s_pins(f, f.captures@[0]));
        }
        assert(s_pinned(f, 1));
        assert forall|s: Set<int>| #[trigger] s_pin_closed(f, s) implies s.contains(0) by {
            assert(s.contains(1));
            assert(s.contains(f.spawns_in@[0].1.spec_ix() as int));
        }
        assert(s_pinned(f, 0));
        // The set {t0, t1} is closed, so `t2` is not pinned.
        let x = set![0int, 1int];
        assert forall|t: int| #[trigger] s_pin_base(f, t) implies x.contains(t) by {
            if exists|k: int| 0 <= k < f.captures@.len() && (#[trigger] f.captures@[k]).0.spec_ix() as int == t
                && s_pins(f, f.captures@[k]) {
                let k = choose|k: int| 0 <= k < f.captures@.len() && (#[trigger] f.captures@[k]).0.spec_ix() as int == t
                    && s_pins(f, f.captures@[k]);
                assert(k == 0);
            }
        }
        assert forall|k: int|
            0 <= k < f.spawns_in@.len() && x.contains((#[trigger] f.spawns_in@[k]).1.spec_ix() as int) implies x.contains(
            f.spawns_in@[k].0.spec_ix() as int,
        ) by {
            assert(k == 0);
        }
        assert(s_pin_closed(f, x));
        assert(!x.contains(2));
        assert(!s_pinned(f, 2));
        assert(crate::copies::spec_item(free@, 2));
        assert(!crate::copies::spec_item(free@, 0));
        assert(!crate::copies::spec_item(free@, 1));
    }
}

/// **The input flags are not vacuous.** Two places: `p0` with the
/// parameter root `r0` (`param_rooted`) and `p1` with the local root `r1`
/// (not `param_rooted`). Two tasks: the fork branch `t0` (`fork_task`) and
/// the spawned task `t1`. One variable that is nonportable and not `uniq`.
pub fn ex_input_flags_not_vacuous() {
    let e0: Vec<(NodeId, NodeId)> = Vec::new();
    let e1: Vec<(VarId, PlaceId)> = Vec::new();
    let e2: Vec<(NodeId, PlaceId)> = Vec::new();
    let e3: Vec<(NodeId, CapId)> = Vec::new();
    let e4: Vec<(CapId, PlaceId)> = Vec::new();
    let e5: Vec<(VarId, NodeId)> = Vec::new();
    let e6: Vec<(PlaceId, VarId)> = Vec::new();
    let e7: Vec<(PlaceId, NodeId)> = Vec::new();
    let e8: Vec<(TaskId, NodeId)> = Vec::new();
    let e9: Vec<(TaskId, VarId)> = Vec::new();
    let e10: Vec<(NodeId, VarId)> = Vec::new();
    let e11: Vec<(NodeId, PlaceId, u32)> = Vec::new();
    let e12: Vec<NodeId> = Vec::new();
    let e13: Vec<CapId> = Vec::new();
    let e14: Vec<(TaskId, PlaceId)> = Vec::new();
    let e15: Vec<(TaskId, TaskId)> = Vec::new();
    let e16: Vec<TaskId> = Vec::new();
    let e17: Vec<PlaceId> = Vec::new();
    let e18: Vec<(NodeId, u32, PlaceId)> = Vec::new();
    let e19: Vec<(NodeId, u32)> = Vec::new();
    let mut places: Vec<TPlace> = Vec::new();
    places.push(TPlace { root: RootId(0), parent: None, steps: Vec::new(), display: String::new(), wild_base: None, one: None });
    places.push(TPlace { root: RootId(1), parent: None, steps: Vec::new(), display: String::new(), wild_base: None, one: None });
    let mut vars: Vec<VarFlags> = Vec::new();
    vars.push(
        VarFlags { linear: false, has_on_abort: false, once: false, immovable: false, nonportable: true, uniq: false },
    );
    let mut root_kinds: Vec<RootKind> = Vec::new();
    root_kinds.push(RootKind::Param);
    root_kinds.push(RootKind::Local);
    let mut task_kinds: Vec<TaskKind> = Vec::new();
    task_kinds.push(TaskKind::Fork);
    task_kinds.push(TaskKind::Spawn);
    let t = Tables {
        nodes: 1,
        roots: 2,
        tasks: 2,
        caps: 0,
        places: places.as_slice(),
        vars,
        root_kinds,
        task_kinds,
        cfg_edge: e0.as_slice(),
        points_into: e1.as_slice(),
        mutates_at: e2.as_slice(),
        releases_at: e2.as_slice(),
        lends_mut: e2.as_slice(),
        performs_at: e3.as_slice(),
        performs_once_at: e3.as_slice(),
        resumes_at: e3.as_slice(),
        footprint: e4.as_slice(),
        rebound_at: e5.as_slice(),
        uses: e5.as_slice(),
        moved_at: e5.as_slice(),
        scope_end: e5.as_slice(),
        overwrites: e5.as_slice(),
        unset_at: e5.as_slice(),
        empty_at: e5.as_slice(),
        unwound_at: e5.as_slice(),
        rest_linear: e5.as_slice(),
        renews_at: e5.as_slice(),
        spared_at: e5.as_slice(),
        owner: e6.as_slice(),
        moved_part: e7.as_slice(),
        spawned_at: e8.as_slice(),
        captures: e9.as_slice(),
        writes_via: e10.as_slice(),
        call_arg: e11.as_slice(),
        may_abort: e12.as_slice(),
        multi_at: e12.as_slice(),
        clause_multi: e13.as_slice(),
        body_multi: e13.as_slice(),
        reads_at: e2.as_slice(),
        joined_at: e8.as_slice(),
        task_reads: e14.as_slice(),
        task_writes: e14.as_slice(),
        mut_through: e9.as_slice(),
        kept: e14.as_slice(),
        spawns_in: e15.as_slice(),
        opaque: e16.as_slice(),
        declared_mut: e17.as_slice(),
        shared_root: e17.as_slice(),
        call_mut: e11.as_slice(),
        arg_at: e18.as_slice(),
        param_in: e18.as_slice(),
        uniq_param: e19.as_slice(),
        arg_aliased: e19.as_slice(),
        ref_at: e2.as_slice(),
        ref_in: e2.as_slice(),
    };
    let rooted = param_rooted(&t);
    let flags = task_flags(&t);
    proof {
        assert(rooted@[0]);
        assert(!rooted@[1]);
        assert(flags.fork@[0]);
        assert(!flags.fork@[1]);
        assert(flags.nonportable@[0]);
        assert(!flags.uniq@[0]);
    }
}

} // verus!
