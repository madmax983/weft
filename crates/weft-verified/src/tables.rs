//! The row form of the facts (track P, "The row form as built" in
//! `docs/plan/core-ir.md` 6).
//!
//! The verified checks read the facts in the row form `copies::FactRows`:
//! each relation is a list of rows of indices. [`Tables`] holds the facts of
//! `weft_facts::FnFacts` as they are: each relation is the list of its typed
//! facts, by reference, and each place and each variable has its record.
//! [`fact_rows`] makes the row form from it. Its postcondition `spec_rows_of`
//! is exact: each relation of the rows is the list of the indices of the
//! typed facts of the relation with the same name, in the same order; each
//! place row has the root, the parent and the steps of its place, and the
//! flags `wildcard` and `one_place` of its last step; each flag list has the
//! flag of each variable; the counts are the counts of the tables.
//!
//! `FnFacts::rows` gives the tables to [`fact_rows`]. The macro
//! `weft_facts::tables!` writes each relation of the tables as the field of
//! `FnFacts` with the same name, and the compiler makes sure that each field
//! of [`Tables`] has a value.
//!
//! `proofs/link` includes this file (`proofs/link/src/tables_link.rs`).

// The Verus code compares lengths, casts, matches and returns early in
// the forms that Verus reads.
#![allow(
    clippy::len_zero,
    clippy::needless_range_loop,
    clippy::ptr_arg,
    clippy::manual_map,
    clippy::missing_const_for_fn,
    clippy::match_like_matches_macro
)]

use crate::copies::{FactRows, RowPlace};
use crate::ids::{rows1, rows2, rows3, CapId, Id, NodeId, PlaceId, RootId, TaskId, VarId};
use crate::places::{Step, StepKind};
use vstd::prelude::*;

verus! {

/// The first field id of the steps of one-place wildcard places. No type
/// has a field with such an id.
pub const ONE_FIRST: u32 = 0x8000_0000;

/// The step `s` is the last step of a wildcard place: a field step with an
/// id of `ONE_FIRST` or more, and unstable.
pub open spec fn spec_wild_step(s: Step) -> bool {
    &&& s.kind matches StepKind::Field { id } && id >= ONE_FIRST
    &&& s.unstable
}

/// The step `s` is the last step of a one-place wildcard place: a wildcard
/// step with an id other than `u32::MAX`.
pub open spec fn spec_one_step(s: Step) -> bool {
    &&& spec_wild_step(s)
    &&& !(s.kind matches StepKind::Field { id } && id == u32::MAX)
}

/// Returns true if `s` is the last step of a wildcard place
/// (`spec_wild_step`).
pub fn is_wild_step(s: &Step) -> (r: bool)
    ensures
        r == spec_wild_step(*s),
{
    match s.kind {
        StepKind::Field { id } => id >= ONE_FIRST && s.unstable,
        _ => false,
    }
}

/// Returns true if `s` is the last step of a one-place wildcard place
/// (`spec_one_step`).
pub fn is_one_step(s: &Step) -> (r: bool)
    ensures
        r == spec_one_step(*s),
{
    match s.kind {
        StepKind::Field { id } => id >= ONE_FIRST && s.unstable && id != u32::MAX,
        _ => false,
    }
}

/// The last step of the steps `p` passes the test `f`. False for no steps.
pub open spec fn spec_last_is(p: Seq<Step>, f: spec_fn(Step) -> bool) -> bool {
    p.len() > 0 && f(p.last())
}

/// What a place root is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RootKind {
    /// The referent of a reference parameter. Mutations need a declaration.
    Param,
    /// An owned local or an owned parameter. Mutations are local.
    Local,
    /// The group of an `rc` type. Mutations need a declaration.
    Group,
    /// The referent of a reference parameter of a closure or a handler clause.
    /// A mutation through it changes what the caller gives, and the caller sees
    /// that mutation. So it needs no declaration here.
    Arg,
}

/// The kind of task.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TaskKind {
    /// A branch of `fork`: it runs on another thread.
    Fork,
    /// A task from `s.spawn`.
    Spawn,
}

/// One place of the facts.
///
/// It is the record of the place in `weft_facts::FnFacts` itself (`weft_facts::PlaceInfo`), so that no copy
/// is between the facts and [`Tables`]. The verified checks read `root`,
/// `parent` and `steps`. The other fields are for the fact generator and
/// for diagnostics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TPlace {
    /// The root.
    pub root: RootId,
    /// The place without its last step. `None` for a root place.
    pub parent: Option<PlaceId>,
    /// All steps from the root.
    pub steps: Vec<Step>,
    /// The text form, for example `world.entities[]`.
    pub display: String,
    /// The parent of the outermost wildcard step on the path
    /// (`weft_facts::FnFacts::wild_base`).
    pub wild_base: Option<PlaceId>,
    /// The outermost one-place wildcard place at or above the place
    /// (`weft_facts::FnFacts::one_place_of`).
    pub one: Option<PlaceId>,
}

impl TPlace {
    /// Returns true if the last step is a wildcard step ([`is_wild_step`]).
    pub fn is_wildcard(&self) -> (r: bool)
        ensures
            r == spec_last_is(self.steps@, |s: Step| spec_wild_step(s)),
    {
        let n = self.steps.len();
        n > 0 && is_wild_step(&self.steps[n - 1])
    }

    /// Returns true if the place is a one-place wildcard place
    /// ([`is_one_step`]).
    pub fn is_one_place(&self) -> (r: bool)
        ensures
            r == spec_last_is(self.steps@, |s: Step| spec_one_step(s)),
    {
        let n = self.steps.len();
        n > 0 && is_one_step(&self.steps[n - 1])
    }
}

/// The flags of one variable that the verified checks read. It is the
/// field `flags` of the record of the variable in `weft_facts::FnFacts`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct VarFlags {
    /// `linear(V)`.
    pub linear: bool,
    /// `has_on_abort(V)`.
    pub has_on_abort: bool,
    /// `once_var(V)`.
    pub once: bool,
    /// `immovable(V)`.
    pub immovable: bool,
    /// `nonportable(V)`.
    pub nonportable: bool,
    /// `uniq(V)`.
    pub uniq: bool,
}

/// The facts of one function, with typed ids: each relation is the list of
/// its facts.
pub struct Tables<'a> {
    /// The count of nodes.
    pub nodes: usize,
    /// The count of roots.
    pub roots: usize,
    /// The count of tasks.
    pub tasks: usize,
    /// The count of capabilities that local handlers create.
    pub caps: usize,
    /// The places: the records of `weft_facts::FnFacts::places` by
    /// reference.
    pub places: &'a [TPlace],
    /// The flags of each variable.
    pub vars: Vec<VarFlags>,
    /// The kind of each root.
    pub root_kinds: Vec<RootKind>,
    /// The kind of each task.
    pub task_kinds: Vec<TaskKind>,
    /// `cfg_edge(P, Q)`.
    pub cfg_edge: &'a [(NodeId, NodeId)],
    /// `points_into(R, Path)`.
    pub points_into: &'a [(VarId, PlaceId)],
    /// `mutates_at(P, M)`.
    pub mutates_at: &'a [(NodeId, PlaceId)],
    /// `performs_at(P, Cap)`.
    pub performs_at: &'a [(NodeId, CapId)],
    /// `performs_once_at(P, Cap)`.
    pub performs_once_at: &'a [(NodeId, CapId)],
    /// `footprint(Cap, M)`.
    pub footprint: &'a [(CapId, PlaceId)],
    /// `rebound_at(V, P)`.
    pub rebound_at: &'a [(VarId, NodeId)],
    /// `uses(V, P)`.
    pub uses: &'a [(VarId, NodeId)],
    /// `moved_at(V, P)`.
    pub moved_at: &'a [(VarId, NodeId)],
    /// `scope_end(V, P)`.
    pub scope_end: &'a [(VarId, NodeId)],
    /// `overwrites(V, P)`.
    pub overwrites: &'a [(VarId, NodeId)],
    /// `unset_at(V, P)`.
    pub unset_at: &'a [(VarId, NodeId)],
    /// `empty_at(V, P)`.
    pub empty_at: &'a [(VarId, NodeId)],
    /// `unwound_at(V, P)`.
    pub unwound_at: &'a [(VarId, NodeId)],
    /// `owner(Rt, V)`.
    pub owner: &'a [(PlaceId, VarId)],
    /// `moved_part(M, P)`.
    pub moved_part: &'a [(PlaceId, NodeId)],
    /// `rest_linear(V, P)`.
    pub rest_linear: &'a [(VarId, NodeId)],
    /// `renews_at(V, P)`.
    pub renews_at: &'a [(VarId, NodeId)],
    /// `releases_at(P, M)`.
    pub releases_at: &'a [(NodeId, PlaceId)],
    /// `spared_at(V, P)`.
    pub spared_at: &'a [(VarId, NodeId)],
    /// `resumes_at(P, Cap)`.
    pub resumes_at: &'a [(NodeId, CapId)],
    /// `spawned_at(T, P)`.
    pub spawned_at: &'a [(TaskId, NodeId)],
    /// `captures(T, V)`.
    pub captures: &'a [(TaskId, VarId)],
    /// `lends_mut(P, M)`.
    pub lends_mut: &'a [(NodeId, PlaceId)],
    /// `writes_via(P, R)`.
    pub writes_via: &'a [(NodeId, VarId)],
    /// `call_arg(P, A, I)`.
    pub call_arg: &'a [(NodeId, PlaceId, u32)],
    /// `may_abort(P)`.
    pub may_abort: &'a [NodeId],
    /// `multi_at(P)`.
    pub multi_at: &'a [NodeId],
    /// `clause_multi(Cap)`.
    pub clause_multi: &'a [CapId],
    /// `body_multi(Cap)`.
    pub body_multi: &'a [CapId],
    /// `reads_at(P, A)`.
    pub reads_at: &'a [(NodeId, PlaceId)],
    /// `joined_at(T, P)`.
    pub joined_at: &'a [(TaskId, NodeId)],
    /// `task_reads(T, A)`.
    pub task_reads: &'a [(TaskId, PlaceId)],
    /// `task_writes(T, M)`.
    pub task_writes: &'a [(TaskId, PlaceId)],
    /// `mut_through(T, V)`.
    pub mut_through: &'a [(TaskId, VarId)],
    /// `kept(T, M)`.
    pub kept: &'a [(TaskId, PlaceId)],
    /// `spawns_in(T, U)`.
    pub spawns_in: &'a [(TaskId, TaskId)],
    /// `opaque(T)`.
    pub opaque: &'a [TaskId],
    /// `declared_mut(D)`.
    pub declared_mut: &'a [PlaceId],
    /// `shared_root(Rt)`.
    pub shared_root: &'a [PlaceId],
    /// `call_mut(P, M, I)`.
    pub call_mut: &'a [(NodeId, PlaceId, u32)],
    /// `arg_at(P, I, A)`.
    pub arg_at: &'a [(NodeId, u32, PlaceId)],
    /// `param_in(P, I, D)`.
    pub param_in: &'a [(NodeId, u32, PlaceId)],
    /// `uniq_param(P, I)`.
    pub uniq_param: &'a [(NodeId, u32)],
    /// `arg_aliased(P, I)`.
    pub arg_aliased: &'a [(NodeId, u32)],
    /// `ref_at(P, A)`.
    pub ref_at: &'a [(NodeId, PlaceId)],
    /// `ref_in(P, D)`.
    pub ref_in: &'a [(NodeId, PlaceId)],
}

/// The place row `q` is the row of the place `p`.
pub open spec fn spec_place_of(p: TPlace, q: RowPlace) -> bool {
    &&& q.root == p.root.spec_ix()
    &&& q.parent == (match p.parent {
        Some(x) => Some(x.spec_ix()),
        None => None,
    })
    &&& q.steps@ == p.steps@
    &&& q.wildcard == spec_last_is(p.steps@, |s: Step| spec_wild_step(s))
    &&& q.one_place == spec_last_is(p.steps@, |s: Step| spec_one_step(s))
}

/// The rows `r` are the row form of the tables `t`.
pub open spec fn spec_rows_of(t: Tables, r: FactRows) -> bool {
    &&& r.nodes == t.nodes
    &&& r.vars == t.vars.len()
    &&& r.roots == t.roots
    &&& r.tasks == t.tasks
    &&& r.caps == t.caps
    &&& r.places@.len() == t.places@.len()
    &&& forall|k: int| 0 <= k < t.places@.len() ==> spec_place_of(#[trigger] t.places@[k], r.places@[k])
    &&& r.linear@ == Seq::new(t.vars@.len(), |k: int| t.vars@[k].linear)
    &&& r.has_on_abort@ == Seq::new(t.vars@.len(), |k: int| t.vars@[k].has_on_abort)
    &&& r.once@ == Seq::new(t.vars@.len(), |k: int| t.vars@[k].once)
    &&& r.immovable@ == Seq::new(t.vars@.len(), |k: int| t.vars@[k].immovable)
    &&& r.cfg_edge@ == crate::ids::spec_ix2(t.cfg_edge@)
    &&& r.points_into@ == crate::ids::spec_ix2(t.points_into@)
    &&& r.mutates_at@ == crate::ids::spec_ix2(t.mutates_at@)
    &&& r.performs_at@ == crate::ids::spec_ix2(t.performs_at@)
    &&& r.performs_once_at@ == crate::ids::spec_ix2(t.performs_once_at@)
    &&& r.footprint@ == crate::ids::spec_ix2(t.footprint@)
    &&& r.rebound_at@ == crate::ids::spec_ix2(t.rebound_at@)
    &&& r.uses@ == crate::ids::spec_ix2(t.uses@)
    &&& r.moved_at@ == crate::ids::spec_ix2(t.moved_at@)
    &&& r.scope_end@ == crate::ids::spec_ix2(t.scope_end@)
    &&& r.overwrites@ == crate::ids::spec_ix2(t.overwrites@)
    &&& r.unset_at@ == crate::ids::spec_ix2(t.unset_at@)
    &&& r.empty_at@ == crate::ids::spec_ix2(t.empty_at@)
    &&& r.unwound_at@ == crate::ids::spec_ix2(t.unwound_at@)
    &&& r.owner@ == crate::ids::spec_ix2(t.owner@)
    &&& r.moved_part@ == crate::ids::spec_ix2(t.moved_part@)
    &&& r.rest_linear@ == crate::ids::spec_ix2(t.rest_linear@)
    &&& r.renews_at@ == crate::ids::spec_ix2(t.renews_at@)
    &&& r.releases_at@ == crate::ids::spec_ix2(t.releases_at@)
    &&& r.spared_at@ == crate::ids::spec_ix2(t.spared_at@)
    &&& r.resumes_at@ == crate::ids::spec_ix2(t.resumes_at@)
    &&& r.spawned_at@ == crate::ids::spec_ix2(t.spawned_at@)
    &&& r.captures@ == crate::ids::spec_ix2(t.captures@)
    &&& r.lends_mut@ == crate::ids::spec_ix2(t.lends_mut@)
    &&& r.writes_via@ == crate::ids::spec_ix2(t.writes_via@)
    &&& r.call_arg@ == crate::ids::spec_ix3(t.call_arg@)
    &&& r.may_abort@ == crate::ids::spec_ix1(t.may_abort@)
    &&& r.multi_at@ == crate::ids::spec_ix1(t.multi_at@)
    &&& r.clause_multi@ == crate::ids::spec_ix1(t.clause_multi@)
    &&& r.body_multi@ == crate::ids::spec_ix1(t.body_multi@)
}

/// The row of the place `p`.
pub fn place_row(p: &TPlace) -> (q: RowPlace)
    ensures
        spec_place_of(*p, q),
{
    let mut steps: Vec<Step> = Vec::new();
    let mut i: usize = 0;
    while i < p.steps.len()
        invariant
            i <= p.steps@.len(),
            steps@ =~= p.steps@.subrange(0, i as int),
        decreases p.steps@.len() - i,
    {
        steps.push(p.steps[i]);
        proof {
            assert(p.steps@.subrange(0, i as int + 1) =~= p.steps@.subrange(0, i as int).push(p.steps@[i as int]));
        }
        i += 1;
    }
    proof {
        assert(p.steps@.subrange(0, p.steps@.len() as int) =~= p.steps@);
    }
    let n = p.steps.len();
    let (wildcard, one_place) = if n == 0 {
        (false, false)
    } else {
        (is_wild_step(&p.steps[n - 1]), is_one_step(&p.steps[n - 1]))
    };
    let parent = match p.parent {
        Some(x) => Some(x.ix()),
        None => None,
    };
    RowPlace { root: p.root.ix(), parent, steps, wildcard, one_place }
}

/// The flag `which` (0: `linear`, 1: `has_on_abort`, 2: `once`, 3:
/// `immovable`, 4: `nonportable`, 5: `uniq`) of the flags `f`.
pub open spec fn spec_flag_of(f: VarFlags, which: u8) -> bool {
    if which == 0 {
        f.linear
    } else if which == 1 {
        f.has_on_abort
    } else if which == 2 {
        f.once
    } else if which == 3 {
        f.immovable
    } else if which == 4 {
        f.nonportable
    } else {
        f.uniq
    }
}

/// The list of the flag `which` of each variable.
fn flag_col(vars: &Vec<VarFlags>, which: u8) -> (c: Vec<bool>)
    ensures
        c@ == Seq::new(vars@.len(), |k: int| spec_flag_of(vars@[k], which)),
{
    let mut c: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < vars.len()
        invariant
            i <= vars@.len(),
            c@ =~= Seq::new(vars@.len(), |k: int| spec_flag_of(vars@[k], which)).subrange(0, i as int),
        decreases vars@.len() - i,
    {
        let f = vars[i];
        let x = if which == 0 {
            f.linear
        } else if which == 1 {
            f.has_on_abort
        } else if which == 2 {
            f.once
        } else if which == 3 {
            f.immovable
        } else if which == 4 {
            f.nonportable
        } else {
            f.uniq
        };
        c.push(x);
        proof {
            let s = Seq::new(vars@.len(), |k: int| spec_flag_of(vars@[k], which));
            assert(s.subrange(0, i as int + 1) =~= s.subrange(0, i as int).push(s[i as int]));
        }
        i += 1;
    }
    proof {
        let s = Seq::new(vars@.len(), |k: int| spec_flag_of(vars@[k], which));
        assert(s.subrange(0, vars@.len() as int) =~= s);
    }
    c
}

/// The row form of the tables `t` (`spec_rows_of`).
pub fn fact_rows(t: &Tables) -> (r: FactRows)
    ensures
        spec_rows_of(*t, r),
{
    let mut places: Vec<RowPlace> = Vec::new();
    let mut i: usize = 0;
    while i < t.places.len()
        invariant
            i <= t.places@.len(),
            places@.len() == i,
            forall|k: int| 0 <= k < i ==> spec_place_of(#[trigger] t.places@[k], places@[k]),
        decreases t.places@.len() - i,
    {
        let q = place_row(&t.places[i]);
        places.push(q);
        i += 1;
    }
    let linear = flag_col(&t.vars, 0);
    let has_on_abort = flag_col(&t.vars, 1);
    let once = flag_col(&t.vars, 2);
    let immovable = flag_col(&t.vars, 3);
    let r = FactRows {
        nodes: t.nodes,
        vars: t.vars.len(),
        roots: t.roots,
        tasks: t.tasks,
        caps: t.caps,
        places,
        linear,
        has_on_abort,
        once,
        immovable,
        cfg_edge: rows2(t.cfg_edge),
        points_into: rows2(t.points_into),
        mutates_at: rows2(t.mutates_at),
        performs_at: rows2(t.performs_at),
        performs_once_at: rows2(t.performs_once_at),
        footprint: rows2(t.footprint),
        rebound_at: rows2(t.rebound_at),
        uses: rows2(t.uses),
        moved_at: rows2(t.moved_at),
        scope_end: rows2(t.scope_end),
        overwrites: rows2(t.overwrites),
        unset_at: rows2(t.unset_at),
        empty_at: rows2(t.empty_at),
        unwound_at: rows2(t.unwound_at),
        owner: rows2(t.owner),
        moved_part: rows2(t.moved_part),
        rest_linear: rows2(t.rest_linear),
        renews_at: rows2(t.renews_at),
        releases_at: rows2(t.releases_at),
        spared_at: rows2(t.spared_at),
        resumes_at: rows2(t.resumes_at),
        spawned_at: rows2(t.spawned_at),
        captures: rows2(t.captures),
        lends_mut: rows2(t.lends_mut),
        writes_via: rows2(t.writes_via),
        call_arg: rows3(t.call_arg),
        may_abort: rows1(t.may_abort),
        multi_at: rows1(t.multi_at),
        clause_multi: rows1(t.clause_multi),
        body_multi: rows1(t.body_multi),
    };
    proof {
        assert(r.linear@ =~= Seq::new(t.vars@.len(), |k: int| t.vars@[k].linear));
        assert(r.has_on_abort@ =~= Seq::new(t.vars@.len(), |k: int| t.vars@[k].has_on_abort));
        assert(r.once@ =~= Seq::new(t.vars@.len(), |k: int| t.vars@[k].once));
        assert(r.immovable@ =~= Seq::new(t.vars@.len(), |k: int| t.vars@[k].immovable));
    }
    r
}

// ---------------------------------------------------------------------------
// The input flags of the rules of signatures and tasks
// ---------------------------------------------------------------------------

/// `param_rooted(P)`: the root of the place `k` is a parameter of the
/// function or an `rc` group. A place with a root that the tables do not
/// have is not `param_rooted`.
pub open spec fn s_param_rooted(t: Tables, k: int) -> bool {
    let r = t.places@[k].root.spec_ix() as int;
    &&& 0 <= r < t.root_kinds@.len()
    &&& (t.root_kinds@[r] == RootKind::Param || t.root_kinds@[r] == RootKind::Group)
}

/// `param_rooted(P)` for each place (`s_param_rooted`).
pub fn param_rooted(t: &Tables) -> (r: Vec<bool>)
    ensures
        r@ == Seq::new(t.places@.len(), |k: int| s_param_rooted(*t, k)),
{
    let mut r: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < t.places.len()
        invariant
            i <= t.places@.len(),
            r@ =~= Seq::new(t.places@.len(), |k: int| s_param_rooted(*t, k)).subrange(0, i as int),
        decreases t.places@.len() - i,
    {
        let root = t.places[i].root.ix();
        let x = if root < t.root_kinds.len() {
            match t.root_kinds[root] {
                RootKind::Param | RootKind::Group => true,
                _ => false,
            }
        } else {
            false
        };
        r.push(x);
        proof {
            let s = Seq::new(t.places@.len(), |k: int| s_param_rooted(*t, k));
            assert(s.subrange(0, i as int + 1) =~= s.subrange(0, i as int).push(s[i as int]));
        }
        i += 1;
    }
    proof {
        let s = Seq::new(t.places@.len(), |k: int| s_param_rooted(*t, k));
        assert(s.subrange(0, t.places@.len() as int) =~= s);
    }
    r
}

/// `fork_task(T)` for each task, and `nonportable(V)` and `uniq(V)` for
/// each variable.
pub struct TaskFlags {
    /// `fork_task(T)`.
    pub fork: Vec<bool>,
    /// `nonportable(V)`.
    pub nonportable: Vec<bool>,
    /// `uniq(V)`.
    pub uniq: Vec<bool>,
}

/// `fork_task(T)`: the task `k` is a fork branch.
pub open spec fn s_fork_task(t: Tables, k: int) -> bool {
    t.task_kinds@[k] == TaskKind::Fork
}

/// The flags `f` are the input flags of the tables `t`: each list has the
/// flag of each task or variable.
pub open spec fn s_task_flags(t: Tables, f: TaskFlags) -> bool {
    &&& f.fork@ == Seq::new(t.task_kinds@.len(), |k: int| s_fork_task(t, k))
    &&& f.nonportable@ == Seq::new(t.vars@.len(), |k: int| t.vars@[k].nonportable)
    &&& f.uniq@ == Seq::new(t.vars@.len(), |k: int| t.vars@[k].uniq)
}

/// `fork_task(T)`, `nonportable(V)` and `uniq(V)` (`s_task_flags`).
pub fn task_flags(t: &Tables) -> (f: TaskFlags)
    ensures
        s_task_flags(*t, f),
{
    let mut fork: Vec<bool> = Vec::new();
    let mut i: usize = 0;
    while i < t.task_kinds.len()
        invariant
            i <= t.task_kinds@.len(),
            fork@ =~= Seq::new(t.task_kinds@.len(), |k: int| s_fork_task(*t, k)).subrange(0, i as int),
        decreases t.task_kinds@.len() - i,
    {
        let x = match t.task_kinds[i] {
            TaskKind::Fork => true,
            TaskKind::Spawn => false,
        };
        fork.push(x);
        proof {
            let s = Seq::new(t.task_kinds@.len(), |k: int| s_fork_task(*t, k));
            assert(s.subrange(0, i as int + 1) =~= s.subrange(0, i as int).push(s[i as int]));
        }
        i += 1;
    }
    let nonportable = flag_col(&t.vars, 4);
    let uniq = flag_col(&t.vars, 5);
    proof {
        let s = Seq::new(t.task_kinds@.len(), |k: int| s_fork_task(*t, k));
        assert(s.subrange(0, t.task_kinds@.len() as int) =~= s);
        assert(nonportable@ =~= Seq::new(t.vars@.len(), |k: int| t.vars@[k].nonportable));
        assert(uniq@ =~= Seq::new(t.vars@.len(), |k: int| t.vars@[k].uniq));
    }
    TaskFlags { fork, nonportable, uniq }
}

} // verus!
