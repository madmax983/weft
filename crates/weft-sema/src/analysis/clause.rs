//! Handlers in the analysis (`docs/ir.md` 6.5, 6.7; plan stage F14).
//!
//! A `handle` runs its handled body once (V15), so the analysis runs the
//! handled body as a part of the run of its site: the state before the
//! `handle`, with the capability, is the state at the entry of the handled
//! body ([`handle_run`]).
//!
//! A perform through the capability of a local handler runs the clause of
//! its operation. The clause runs while the handled body waits at the
//! perform, so the analysis runs the code of the clause before its first
//! resume point (the `pre` part) from the state at the perform, with the
//! parameters of the clause bound to the values of the arguments
//! ([`perform_run`]). The state after the perform is the join of the states
//! at the resume points of the clause, and the result of the perform is the
//! join of the values that the clause gives to `resume`. A clause that ends
//! with no `resume` aborts to its handler: the state of such an end joins the
//! state after the `handle`, and the abort edge of the perform gets it
//! ([`AbortEdge`], plan stage F15). A clause that resumes on each path never
//! aborts to its handler ([`lands`]).
//!
//! A call that runs a clause gives each parameter of the clause the places
//! that the callee can give it ([`given`], plan stage F15): the places that
//! the arguments reach, and the callee frame if the callee can give a place
//! of its frame.
//!
//! When the handled body returns, a `resume` of each clause that ran gives
//! back the value of the handled body, and the code of the clause after its
//! resume point runs (the `post` part): the analysis runs each clause from
//! the blocks after its resume points, with the locals of the clause from
//! the state at the resume point and the other locals from the state at the
//! end of the handled body. The value of the `handle` is the value of the
//! handled body and the value of each clause.
//!
//! The facts of a clause body are a component of the facts of its function
//! (`crate::factgen`), as a closure body is. Their analysis starts from the
//! join of the states at the performs that run the clause ([`Info::seeds`]),
//! and a `resume` there gives back the value of the handled body and the
//! state at its end ([`resume`]).
//!
//! A clause of a `multi` operation that can resume more than once runs the
//! rest of the handled body again from the node that ran it (plan stage
//! F16): the run of the handled body goes on from the block after each such
//! node, with the locals of the handled body as at the node (their copies)
//! and the locals of the site as at the later `resume` ([`handle_run`]).

use std::collections::{BTreeMap, BTreeSet};

use weft_ir::{BlockId, BodyId, BodyKind, HandlerId, LocalKind, Operand, Place, Program, TermKind};

use super::domain::{AbsVal, State, Tree};

/// The result of a transfer function.
type R = Result<(), AlphaError>;
use super::transfer::{self, Cx};
use super::widen::Rounds;
use super::{run_from, Mode, States};
use crate::factgen::alpha::AlphaError;

/// The blocks where a run starts, with the state there.
type Seeds = Vec<(BlockId, State)>;

/// How many times a node performs an effect through the row, and the order
/// of its operations (`Summary::perform_once`, `Summary::perform_sure`,
/// `Summary::perform_twice`, `Summary::perform_order`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SiteCount {
    /// The node performs the effect at most once on a path.
    pub once: bool,
    /// The node performs the effect on each path that returns.
    pub sure: bool,
    /// The node performs the effect two times or more on each path that
    /// returns.
    pub twice: bool,
    /// The node performs the effect on each path before it can abort
    /// (`Summary::perform_early`).
    pub early: bool,
    /// The node performs the effect two times or more on each path before
    /// it can abort (`Summary::perform_twice_early`).
    pub twice_early: bool,
    /// The order of the operations. `None`: each operation can lead and
    /// follow.
    pub order: Option<super::summary::OpOrder>,
    /// The other effects that the node can perform after this one
    /// (`Summary::perform_after`). `None`: the node can perform the effect
    /// before and after each other effect.
    pub after: Option<BTreeSet<String>>,
    /// The effects whose performs are the only aborts of the node. `None`:
    /// the node can abort in other ways too. For a callee, the set keeps
    /// only the effect of the count and one other effect
    /// (`apply::keep_abort_by`).
    pub abort_by: Option<BTreeSet<String>>,
}

impl SiteCount {
    /// True if the node can perform effect `e` (with the count `other`)
    /// after the effect of `self`.
    #[must_use]
    pub fn can_precede(&self, e: &str, other: &Self) -> bool {
        other.after.is_none() || self.after.as_ref().is_none_or(|x| x.contains(e))
    }

    /// The count of a node that performs operation `op` one time.
    #[must_use]
    pub fn perform(op: u32) -> Self {
        Self {
            once: true,
            sure: true,
            twice: false,
            early: true,
            twice_early: false,
            order: Some(super::summary::OpOrder {
                first: [op].into(),
                lead: BTreeSet::new(),
                follow: BTreeSet::new(),
            }),
            after: Some(BTreeSet::new()),
            abort_by: None,
        }
    }

    /// The count of a node that performs the effect for `self` and for
    /// `other` too: the node can perform it more than once, and in each
    /// order. The two need not both run, so the node is not sure to
    /// perform it two times.
    pub fn add(&mut self, other: &Self) {
        self.once = false;
        self.sure = self.sure && other.sure;
        self.twice = false;
        self.early = false;
        self.twice_early = false;
        self.order = match (&self.order, &other.order) {
            (Some(a), Some(b)) => Some(a.both(b)),
            _ => None,
        };
        self.after = None;
        self.abort_by = match (&self.abort_by, &other.abort_by) {
            (Some(a), Some(b)) => Some(a.union(b).cloned().collect()),
            _ => None,
        };
    }
}

/// The nodes that give places to operations of handlers of a caller
/// (`Summary::op_places`).
#[derive(Clone, Debug, Default)]
pub struct OpNodes {
    /// Each node that performs an operation, or whose callee does, with the
    /// places that the operation gets.
    pub at: Vec<(weft_facts::NodeId, Vec<weft_facts::PlaceId>)>,
    /// The places that are gone at a later operation: of the callees
    /// (`OpPlaces::lost`), and of the body (`crate::factgen` `lost_runs`).
    pub lost: Vec<weft_facts::PlaceId>,
    /// What each node whose callee does operations or runs values changes
    /// before one of them.
    pub first: Vec<OpFirst>,
    /// The effects of the operations of each node of `at`.
    pub acts: Vec<(weft_facts::NodeId, String)>,
    /// The places that a reference keeps across an operation of the node,
    /// with the effect of the operation: of the callees (`OpPlaces::kept`),
    /// and then of the body (`crate::factgen` `kept_ops`).
    pub kept: Vec<(weft_facts::NodeId, String, weft_facts::PlaceId)>,
    /// The places that the code reads after an operation of the node, as
    /// `kept` (`OpPlaces::read`).
    pub read: Vec<(weft_facts::NodeId, String, weft_facts::PlaceId)>,
    /// The places that a run of a value changes, each with its node.
    pub run_changes: Vec<(weft_facts::NodeId, weft_facts::PlaceId)>,
    /// The places that a callee changes through the result of a run of a
    /// value (`Run::ret_changed`), each with its node. The places are in no
    /// argument of the call, so they have no `call_mut` row.
    pub ret_changes: Vec<(weft_facts::NodeId, weft_facts::PlaceId)>,
    /// The places that the clauses of the operations of `OpFirst::op_first`
    /// change at their run nodes.
    pub clause_changes: Vec<(weft_facts::NodeId, weft_facts::PlaceId)>,
    /// The part `before` of `OpPlaces` of the body (`crate::factgen`
    /// `changed_first`).
    pub before: Vec<weft_facts::PlaceId>,
    /// The part `run_first`.
    pub run_first: bool,
    /// The part `op_first`.
    pub op_first: BTreeSet<String>,
}

/// What the callee of a node changes before an operation or a run of a value
/// (`OpPlaces::before`, `run_first`, `op_first`).
#[derive(Clone, Debug)]
pub struct OpFirst {
    /// The node.
    pub node: weft_facts::NodeId,
    /// The places that the callee itself changes.
    pub before: Vec<weft_facts::PlaceId>,
    /// A run of a value comes first.
    pub run_first: bool,
    /// The effects with an operation that comes first.
    pub op_first: BTreeSet<String>,
}

/// The values of the locals of each clause that waits at a `resume`.
///
/// The states of the handled body have no values for these locals. But the
/// handled body can run a closure that the clause stored in a place of the
/// site, and the captures of the closure are locals of the clause (hole hunt
/// round 42: `fn e(k) { let a = || v.clear(); m = || a(); resume(()) }`).
#[derive(Clone, Debug, Default)]
pub struct Waiting {
    /// For each clause: the join of its locals at its resume points.
    at: BTreeMap<BodyId, State>,
    /// For each clause: the places that the value of each local points into
    /// at its resume points (the locals of the site too).
    held: BTreeMap<BodyId, Held>,
    /// For each clause: the variables that the closures in the value of each
    /// local share with their maker, at its resume points. A value does not
    /// point into the cell of each such variable.
    shared: BTreeMap<BodyId, Shared>,
    /// The clauses whose locals a node of another body read.
    read: BTreeSet<BodyId>,
    /// The locals of a clause changed after a read: the analysis must run
    /// again.
    pub stale: bool,
}

/// The places that the value of each local points into.
pub type Held = BTreeMap<super::domain::Key, BTreeSet<weft_facts::PlaceId>>;

/// The variables that the closures in the value of each local capture by
/// reference.
pub type Shared = BTreeMap<super::domain::Key, BTreeSet<super::domain::Key>>;

/// The variables that the closures `fns` capture by reference.
fn shared_vars(p: &Program, fns: &BTreeSet<super::FnVal>) -> BTreeSet<super::domain::Key> {
    let closures = fns.iter().filter_map(|f| match f {
        super::FnVal::Closure(c) | super::FnVal::Made(c, _) => p.closures.get(c.index()),
        _ => None,
    });
    closures
        .flat_map(|d| d.captures.iter().map(|cap| (d.maker, cap)))
        .filter(|(_, cap)| {
            matches!(
                cap.mode,
                weft_ir::CaptureMode::Kept | weft_ir::CaptureMode::ByRef
            )
        })
        .filter_map(|(m, cap)| crate::factgen::alpha::owner_local(p, m, cap.source.local).ok())
        .collect()
}

impl Waiting {
    /// The variables that the closures in the locals share while clause `cb`
    /// waits.
    pub fn shared(&self, cb: BodyId) -> Option<&Shared> {
        self.shared.get(&cb)
    }

    /// The places that the locals hold while clause `cb` waits.
    pub fn held(&self, cb: BodyId) -> Option<&Held> {
        self.held.get(&cb)
    }

    /// Joins the locals of clause `cb` in the state `s` at a resume point.
    fn note(&mut self, p: &Program, cb: BodyId, s: &State) {
        let held = self.held.entry(cb).or_default();
        for (k, ps) in s.places() {
            held.entry(k).or_default().extend(ps);
        }
        let shared = self.shared.entry(cb).or_default();
        for (k, fns) in s.fns() {
            let vars = shared_vars(p, &fns);
            if !vars.is_empty() {
                shared.entry(k).or_default().extend(vars);
            }
        }
        self.note_values(p, cb, s);
    }

    /// Joins the values that the locals of clause `cb` have in the state `s`.
    ///
    /// The end of the clause has values that the code after a `resume` gave
    /// them, and a state of other code has the values that a stored closure
    /// gave them (`t = || { a = &w }`, and a run of `t` in the handled code).
    fn note_values(&mut self, p: &Program, cb: BodyId, s: &State) {
        if !s.has_bodies(&|b| inside(p, b, cb)) {
            return;
        }
        let own = State::default().with_bodies_of(s, &|b| inside(p, b, cb));
        if join_into(&mut self.at, cb, &own) && self.read.contains(&cb) {
            self.stale = true;
        }
    }

    /// The variable that capture `k` of closure `c` shares, if it is a local
    /// of a clause.
    pub fn source(
        &self,
        p: &Program,
        c: weft_ir::ClosureId,
        k: usize,
    ) -> Option<(BodyId, weft_ir::Place)> {
        if self.at.is_empty() {
            return None;
        }
        let (b, src) = super::apply::capture_var(p, c, k)?;
        // A local of a closure that the clause makes is not in the table: the
        // value of the closure `c` keeps it (hole hunt round 52).
        let known = frame_clause(p, b).is_some_and(|cb| self.at.contains_key(&cb));
        let plain = !src.has_deref() && crate::factgen::alpha::env_capture(p, b, &src).is_none();
        (known && plain).then_some((b, src))
    }

    /// The state `st` with the locals of the clause around body `b`, if `st`
    /// has no local of that clause and the clause waits at a `resume`.
    pub fn with_locals<'s>(
        &mut self,
        p: &Program,
        b: BodyId,
        st: &'s State,
    ) -> std::borrow::Cow<'s, State> {
        use std::borrow::Cow;
        if self.at.is_empty() {
            return Cow::Borrowed(st);
        }
        let Some(cb) = enclosing_clause(p, b) else {
            return Cow::Borrowed(st);
        };
        if st.has_bodies(&|x| inside_or_made(p, x, cb)) {
            return Cow::Borrowed(st);
        }
        self.read.insert(cb);
        self.at.get(&cb).map_or(Cow::Borrowed(st), |own| {
            Cow::Owned(st.with_bodies_of(own, &|x| inside(p, x, cb)))
        })
    }

    /// The state `st` for a read of a captured variable of body `maker`: a
    /// closure that an earlier run of a clause stored has the variables of
    /// that run, and `st` has those of this run. So each local of the clause
    /// has the two values (hole hunt round 42).
    pub fn of_maker<'s>(
        &mut self,
        p: &Program,
        maker: BodyId,
        st: &'s State,
    ) -> std::borrow::Cow<'s, State> {
        use std::borrow::Cow;
        let out = self.with_locals(p, maker, st);
        if self.at.is_empty() || matches!(out, Cow::Owned(_)) {
            return out;
        }
        let Some(cb) = enclosing_clause(p, maker) else {
            return out;
        };
        self.read.insert(cb);
        let Some(own) = self.at.get(&cb) else {
            return out;
        };
        match st.with_values_of(own) {
            Some(joined) => Cow::Owned(joined),
            None => out,
        }
    }

    /// The table for a new run of the analysis: it keeps the locals.
    #[must_use]
    pub fn carry_over(&mut self) -> Self {
        Self {
            at: std::mem::take(&mut self.at),
            ..Self::default()
        }
    }
}

/// What the analysis keeps about the handlers of one component, and the
/// run nodes of the clauses in the facts.
#[derive(Clone, Debug, Default)]
pub struct Handlers {
    /// The handlers whose handled body runs now, the innermost last.
    open: Vec<Open>,
    /// What the runs of each handler found (a join over the runs).
    info: BTreeMap<HandlerId, Info>,
    /// The locals of the clauses that wait at a `resume` ([`Waiting`]).
    pub waiting: Waiting,
    /// The nodes where the code of a clause runs (`crate::factgen::handlers`).
    pub runs: Vec<ClauseRun>,
    /// The rows of `task_writes` that the templates add outside the node where
    /// the task starts: they are changes of the body, also if a run of a
    /// value of the interface makes them too (`super::apart::Aparts::add_own`).
    pub own_writes: BTreeSet<(weft_facts::TaskId, weft_facts::PlaceId)>,
    /// The `Main` node of each `Resume` of a clause in the facts, with the
    /// handler and the clause body.
    pub resumes: Vec<(weft_facts::NodeId, HandlerId, BodyId)>,
    /// The `Main` nodes of [`Self::resumes`] in a scope body of the clause
    /// (plan stage R0z Z5): each task that is active there runs while the
    /// rest of the handled body runs.
    pub scope_resumes: Vec<weft_facts::NodeId>,
    /// The handler id and the capability id of each handler in the facts.
    pub ids: BTreeMap<HandlerId, (weft_facts::HandlerId, weft_facts::CapId)>,
    /// The `Exit` and `Post` nodes of each `handle` in the facts.
    pub ends: Vec<(HandlerId, weft_facts::NodeId, weft_facts::NodeId)>,
    /// The calls whose clauses of a local handler run while a task of the
    /// call can run (follow-up F19.5): the `Main` node, the handler, the
    /// task node that reads what the code of the clause at `Main` accesses,
    /// and the task that changes what the code of the clause changes
    /// (`crate::factgen::handlers::project`).
    pub wait_copies: Vec<(
        weft_facts::NodeId,
        HandlerId,
        weft_facts::NodeId,
        weft_facts::TaskId,
    )>,
    /// The tasks of the calls that stand for the tasks that can run while a
    /// clause of a local handler runs (follow-up F19.5,
    /// `crate::factgen::templates::wait_tasks`).
    pub wait_tasks: Vec<crate::factgen::templates::WaitTask>,
    /// The nodes that start a task: the spawn site and the node.
    pub spawn_nodes: Vec<(weft_ir::SpawnId, weft_facts::NodeId)>,
    /// The nodes after a `join` that ends each task of a spawn site.
    pub join_nodes: Vec<(weft_ir::SpawnId, weft_facts::NodeId)>,
    /// The `join`s (and calls that join) of a task of a scope outside the
    /// body, with the normal successor
    /// (`crate::factgen::templates::stopped_joins`).
    pub stopped_joins: Vec<(
        weft_facts::TaskId,
        weft_facts::NodeId,
        Option<weft_facts::NodeId>,
    )>,
    /// The spawn sites whose tasks a run of a function value starts, and
    /// true if the task ends before the run does (`Summary::tasks_ended`),
    /// with the node of the run.
    pub run_starts: Vec<(u32, bool, weft_facts::NodeId)>,
    /// The places of the tasks that the body starts in a scope of the maker
    /// of the closure, which have no task in the facts (hole hunt round 26).
    pub maker_uses: Vec<super::tasks::MakerUse>,
    /// The spawn sites of closures that a closure body makes, for tasks in a
    /// scope of the body (hole hunt round 26). Only in the facts of a closure
    /// body: they do not have the code of the inner closure.
    pub made_sites: std::collections::BTreeSet<weft_ir::SpawnId>,
    /// The tasks that a function value starts in a scope of the component,
    /// with the places that the callee that ran the value accesses after the
    /// run (`crate::factgen::templates::rest_places`).
    pub rest_tasks: Vec<crate::factgen::templates::RestTask>,
    /// The function values that the body gives to code of a caller (hole hunt
    /// round 83).
    pub given_values: Vec<super::tasks::GivenValue>,
    /// The same of a callee, for a value of the interface of the body.
    pub given_up: Vec<super::tasks::RawDuring>,
    /// The `Landing` node of each `handle` in the facts.
    pub landings: Vec<(HandlerId, weft_facts::NodeId)>,
    /// The state of the abort edge of the terminator that the analysis ran
    /// last, if it ran a clause (`super::edges` takes it).
    pub abort_edge: Option<AbortEdge>,
    /// For each body of the program: the bodies whose parent it is. It is
    /// made once, at the first [`must_written`] that needs it.
    children: std::cell::OnceCell<Vec<Vec<BodyId>>>,
    /// The orders of the blocks of each body that a run of the analysis
    /// visited ([`Handlers::block_order`]).
    orders: BTreeMap<BodyId, std::rc::Rc<super::BlockOrder>>,
    /// The clauses whose continuation a capture of a closure of the program
    /// holds ([`kont_clauses`]). It is made once, at the first
    /// [`check_kont_escape`] that needs it.
    kont_held: std::cell::OnceCell<BTreeSet<BodyId>>,
    /// For each body: the locals that a path from the entry to the
    /// terminator of each block can assign (one bit set for each block;
    /// `crate::factgen::handlers::unassigned`).
    pub assigned: BTreeMap<BodyId, Vec<Vec<u64>>>,
    /// For each body: its locals that a closure captures and that can hold
    /// a reference, with their variables
    /// (`crate::factgen::handlers::unbound_at_aborts`).
    pub unbound_vars: BTreeMap<BodyId, Vec<(weft_ir::LocalId, weft_facts::VarId)>>,
    /// The state at the re-entry of each node of a handled body that runs a
    /// clause of a `multi` handler (plan stage F16): the state before its
    /// `Copy` node, by body and block, with the values that the later
    /// `resume`s give to a perform.
    pub reentry: BTreeMap<(BodyId, BlockId), (State, Tree)>,
    /// The re-entry seeds of the handled bodies inside other bodies: a
    /// node of such a body that a later `resume` runs again (plan stage
    /// F16). The `handle` of the body adds them to the seeds of its run
    /// ([`handle_run`]).
    pub extra: BTreeMap<BodyId, Vec<(BlockId, State)>>,
    /// The nodes that can wait at a `multi` operation of a handler of a
    /// caller (`crate::factgen::frames::row_multi`, OL-R2a) that the run of
    /// a body passed: the body, the block, the block after the node and the
    /// state on its normal edge (`super::run`).
    pub rows: Vec<(BodyId, BlockId, BlockId, State)>,
    /// For each node of a clause that can wait at a `multi` operation of a
    /// handler of a caller (stage R0k-c2, E5): the heap slots at the
    /// `Return`s of the function (or closure) that the clause runs below
    /// (`crate::factgen::handlers::clause_chain`). A later `resume` runs the
    /// rest of the clause again from a copy of the frames: the locals of the
    /// copied frames have their state at the node, and the shared places
    /// their state after the previous run. So the normal edge of the node
    /// joins these slots (`super::edges`).
    pub row_heap: BTreeMap<(BodyId, BlockId), State>,
    /// For each node of a clause inside the handled body of a local `multi`
    /// handler that runs a clause of the handler that can resume more than
    /// once (C8, stage R0k-c2): the state of the re-entry and the handled
    /// body. A later `resume` runs the rest of the clause again from a copy
    /// of the frames inside the handled body: the normal edge of the node
    /// joins the values of the locals outside the handled body and the heap
    /// of that state (`super::edges`).
    pub row_join: BTreeMap<(BodyId, BlockId), (State, BodyId)>,
    /// The `Copy` nodes of the facts whose copied frames include frames of
    /// clauses (stage R0k-c2 fix 1, `crate::factgen::handlers::copy_node`):
    /// `crate::factgen::handlers::project` relates the variables of these
    /// frames that point into a parameter of their clause to the arguments.
    pub clause_copies: Vec<crate::factgen::handlers::ClauseCopy>,
    /// The variables of copied frames that a `Copy` node binds again,
    /// although they point into an `rc` group too (plan stage R0z Z2,
    /// `crate::factgen::handlers::copy_node`), each with the `Copy` node:
    /// `crate::factgen::handlers::project` gives each one a shadow variable
    /// that keeps the state of the group part.
    pub rc_splits: Vec<(weft_facts::VarId, weft_facts::NodeId)>,
    /// The references of the copied frames of each `Copy` node into places
    /// that the copies share: `crate::factgen::handlers::project` checks the
    /// ones that the previous run of the frame replaces.
    pub frame_refs: Vec<crate::factgen::handlers::FrameRefs>,
    /// The variables "the copy of the frame that `f` runs" of the calls:
    /// `crate::factgen::handlers::frame_vars` gives the nodes where each one
    /// gets a new value.
    pub frame_vars: Vec<crate::factgen::handlers::FrameVar>,
    /// The parts `at`, `kept`, `read`, `first` and `run_changes` of
    /// [`OpNodes`] of the closure bodies of the component. A clause runs at
    /// these nodes too, but they are no part of the summary of the function:
    /// the summary of the closure has them.
    pub inner_ops: OpNodes,
    /// The variables of the versions of each part, by the variable that the
    /// templates use (`crate::factgen::holders::Holders::finish`).
    pub versions: std::collections::HashMap<weft_facts::VarId, Vec<weft_facts::VarId>>,
    /// The `rc` groups that the frames hold a reference into at the nodes
    /// that wait at a `multi` operation of a handler of a caller (part
    /// `row_refs` of the summary, plan stage R0z Z2, fix 1).
    pub row_refs: super::summary::RowRefs,
    /// The variables "the copy of the frame" of the calls for their `rc`
    /// groups (plan stage R0z Z2, fix 1): `crate::factgen::handlers::project`
    /// gives them their facts.
    pub copy_groups: Vec<crate::factgen::handlers::CopyGroups>,
    /// The run nodes whose function values can resume more than once (the
    /// analysis finds them: an applied summary is `multi`, plan stage F16).
    /// They are nodes of `crate::factgen::frames::row_multi` too.
    pub dyn_rows: std::collections::BTreeSet<(BodyId, BlockId)>,
    /// The nodes of `dyn_rows` where a summary other than code of a caller
    /// for a value of the interface is `multi` (issue #56). At another node
    /// of `dyn_rows` only the value that the caller gives can resume more
    /// than once (`crate::analysis::widen::Cycles::add_code_rows_at`).
    pub real_rows: std::collections::BTreeSet<(BodyId, BlockId)>,
    /// The handlers that a value that a run node (a body and a block) runs
    /// can reach (issues #57 and #58): a handler whose capability a closure
    /// captures (code of a caller, or a summary that performs the effect of
    /// the handler), and the local `Fail` handler of the call (code of a
    /// caller, or a summary that can fail). [`run_handlers`] reads it.
    pub cap_active: std::collections::BTreeSet<(BodyId, BlockId, HandlerId)>,
    /// The call of a function value at each block, with each local handler
    /// whose clauses the call cannot run (stage R0k-a): the analysis knows
    /// each value that the call runs, and no one performs the effect of the
    /// handler or runs a function value. [`call_clauses`] notes it, and
    /// [`run_handlers`] reads it.
    pub no_clause: std::collections::BTreeSet<(BodyId, BlockId, HandlerId)>,
    /// The `Main` node of each perform of a closure body through a captured
    /// capability, with the index of the capture and the identity of the
    /// effect (plan stage F16): the summary of the closure performs through
    /// `Cap(k)`.
    pub cap_performs: Vec<(weft_facts::NodeId, u32, String)>,
    /// The nodes of [`Self::cap_performs`] where an operation can pass on to
    /// a caller through the handlers on the way (stage R0d): a `multi_at`
    /// row there stays a row of the summary of the closure.
    pub cap_callers: Vec<weft_facts::NodeId>,
    /// The places that a value that runs at a node gives to an operation
    /// (`Summary::gives`, or the arguments of a function item). `None` is a
    /// place of the frame of the callee or the value (`Summary::gives_frame`),
    /// which ends before the node does.
    pub cap_given: BTreeSet<(weft_facts::NodeId, Option<weft_facts::PlaceId>)>,
    /// The nodes that perform an effect only for the row (issue #187,
    /// `Summary::row_only`): a local handler of the effect runs no clause
    /// there, and the summary of the body does not perform it.
    pub row_only_at: BTreeSet<(weft_facts::NodeId, String)>,
    /// The places that a callee changes only in its row (`Summary::row_muts`):
    /// a closure that the callee gives back changes them when it runs. The
    /// node does not change them, but the row of the body names them.
    pub row_muts_at: BTreeSet<(weft_facts::NodeId, weft_facts::PlaceId)>,
    /// For each node and each effect that the node performs through the row:
    /// how many times the node performs it, and the order of its operations
    /// ([`SiteCount`]). A node with no entry can perform the effect zero
    /// times or more than once.
    pub perform_counts: BTreeMap<(weft_facts::NodeId, String), SiteCount>,
    /// The nodes that run the clauses of a handler at a call where the
    /// callee can perform the effect zero times: each such pair is a run
    /// that does not touch the values of the site (`project`).
    pub maybe_runs: BTreeSet<(weft_facts::NodeId, HandlerId)>,
    /// The `Ret` nodes that run the clauses of a handler again only because
    /// the callee can perform the effect more than once (not a `multi`
    /// resume). The `Main` node checks the arguments of the call for them
    /// (`call_mut`).
    pub repeat_runs: BTreeSet<(weft_facts::NodeId, HandlerId)>,
    /// The `Main` nodes of calls where a clause of a handler runs on each
    /// path before each abort of the callee (`SiteCount::early`), and no
    /// clause of the handler that runs there can abort. A run of another
    /// handler at the node comes after it, not in place of it
    /// (`split_moves`).
    pub certain_runs: BTreeSet<(weft_facts::NodeId, HandlerId)>,
    /// The runs at the `Main` node of a call of a clause of an operation
    /// that cannot be the first perform of the effect (`OpOrder::first`)
    /// and that runs at `Ret` too: the node, the handler and the clause.
    /// Such a run comes after a run of an operation of `first`. If the
    /// handler is in [`Self::certain_runs`], the runs of `first` end a value
    /// of the site on each path, and the run does not touch that value, it
    /// does not keep the old value (`split_moves`, `Settle`).
    pub later_runs: BTreeSet<(weft_facts::NodeId, HandlerId, BodyId)>,
    /// The nodes of the values that a callee loses in an abort that a handler
    /// of the callee catches (`Summary::lost`, `Run::caught`).
    pub lost_at: BTreeSet<weft_facts::NodeId>,
    /// The nodes of the values that a callee holds while it runs a value of
    /// the interface of the body (`Summary::held_over`), with that value.
    pub over_at: BTreeSet<(u32, bool, weft_facts::NodeId)>,
    /// The moves of the value of a `handle` between two runs of its handled
    /// body: facts of a linear value only.
    pub result_moves: BTreeSet<(weft_facts::VarId, weft_facts::NodeId)>,
    /// The places of the parts `self_read` of the callees, at the nodes of
    /// their calls (`Summary::self_read`).
    pub self_reads: Vec<(weft_facts::NodeId, weft_facts::PlaceId)>,
    /// The `Main` nodes of calls where the callee can abort before it
    /// performs the effect of a handler (no `SiteCount::early`). On that
    /// abort no clause of the handler ran: a value of the site that a
    /// clause moves is still live there (`project`).
    pub early_aborts: BTreeSet<(weft_facts::NodeId, HandlerId)>,
    /// The `Main` nodes of calls whose aborts each come after the runs at
    /// their `Ret` node (`factgen::handlers::ret_aborts`,
    /// `Summary::perform_twice_early`). The `Main` node cannot abort: a run
    /// there gives it no `may_abort` (`project`).
    pub ret_aborts: BTreeSet<weft_facts::NodeId>,
    /// For a call node and a handler with a clause that can end with no
    /// resume: the `AbortValue` node of the abort to the handler. The clause
    /// runs at the call node, but it runs after the other runs there, so
    /// its uses of the values of the site are uses at that node too
    /// (`project`).
    pub land_uses: BTreeMap<(weft_facts::NodeId, HandlerId), weft_facts::NodeId>,
    /// For a node that a failure of a task can stop and the handler whose
    /// clause of `Fail` runs then: the last nodes of the unwinding of the
    /// scope bodies. The uses of the clause are uses at these nodes too
    /// (`project`, hole hunt round 46).
    pub stop_uses:
        BTreeMap<(weft_facts::NodeId, HandlerId), std::collections::BTreeSet<weft_facts::NodeId>>,
    /// The pairs of handlers `(n, g, h)` whose clauses run at the `Main`
    /// node `n` of one call, where the callee can perform the effect of `h`
    /// after the effect of `g`. The nodes are the ones that follow `n`: a
    /// use by a clause of `h` of a value that a clause of `g` moves is a use
    /// there (`project`).
    pub after_runs: BTreeMap<(weft_facts::NodeId, HandlerId, HandlerId), Vec<weft_facts::NodeId>>,
    /// The nodes of [`Self::cap_performs`] whose capture is a capture of a
    /// capability of the maker of the closure body (plan stage R0z Z8, part
    /// c, [`maker_cap_of`]): their runs of clauses are [`ClauseRun::maker`].
    pub maker_cap_nodes: BTreeSet<weft_facts::NodeId>,
    /// Each capability of each local handler in the facts of a closure body
    /// of the component (stage O97, issue #97): a closure body with its own
    /// table of handlers gives a handler a capability of its own. Only the
    /// fact oracle reads them (A5).
    pub all_caps: Vec<(HandlerId, weft_facts::CapId)>,
    /// Each node of [`Self::cap_performs`] of a closure body, with each
    /// handler whose clause the perform can run ([`capture_handler`] and
    /// [`serving_all`]; stage O97, issue #97). Only the fact oracle reads
    /// them (A5).
    pub cap_runs: Vec<(weft_facts::NodeId, HandlerId)>,
    /// The callee frames whose heap slots hold while the clauses that their
    /// calls run are running, with the body of the call, the innermost last
    /// (`run_clause`).
    pub frames: Vec<(weft_facts::PlaceId, BodyId)>,
    /// The handlers whose capability a closure takes out of the `handle`,
    /// with how it leaves (W0313, plan stage F17).
    pub escapes: Vec<(HandlerId, Escape)>,
    /// The test blocks of the dispatches that the analysis reached (plan
    /// stage R0z Z6, `super::edges`).
    pub dispatch_reached: std::collections::BTreeSet<(BodyId, BlockId)>,
    /// The arm entries of the dispatches that got a state (plan stage R0z
    /// Z6): an arm of a reached dispatch that is not here is dead.
    pub dispatch_live: std::collections::BTreeSet<(BodyId, BlockId)>,
    /// The first test blocks of the dispatches where the value can be a value
    /// that is not a closure of the dispatch (plan stage R0z Z6,
    /// `DISPATCH_MISS`).
    pub dispatch_miss: std::collections::BTreeSet<(BodyId, BlockId)>,
    /// The value of the result of the task of each spawn site, a join over
    /// the runs of the spawn (plan stage F18, `super::tasks`): `ScopeWait`
    /// gives it to the `TaskResult` local of a spawn statement.
    pub task_values: BTreeMap<weft_ir::SpawnId, Tree>,
    /// The blocks of the spawns whose task runs a value more than once
    /// (an app with `again` and not `order`; plan stage R0z Z9a). The fact
    /// generator gives such a spawn a second node of the run
    /// (`crate::factgen::nodes::NodeTable::again_nodes`).
    pub again_spawns: std::collections::BTreeSet<(BodyId, BlockId)>,
    /// The late slots of each run node of a function value, in order (plan
    /// stage R0z Z9c-B, S1; `super::transfer::SlotKey`): a union over the
    /// runs of the node. The fact generator gives each slot four task nodes
    /// after the other task nodes of the node
    /// (`crate::factgen::nodes::NodeTable::late_slot_nodes`).
    pub late_slots: BTreeMap<(BodyId, BlockId), Vec<super::transfer::SlotKey>>,
    /// The scopes that the scope operand of each spawn site with no scope
    /// of its own (`SpawnDecl::scope` is `None`) can be, a join over the
    /// runs of the spawn (stage R0e, `super::tasks::SiteScope`).
    pub site_scopes: BTreeMap<weft_ir::SpawnId, super::tasks::SiteScope>,
    /// The `ScopeWait` nodes of each scope in the facts, with the node after
    /// each (stage R0e): a task of a spawn site that the analysis of a
    /// closure body finds later ends there too.
    pub scope_waits: Vec<(
        weft_ir::ScopeId,
        weft_facts::NodeId,
        Option<weft_facts::NodeId>,
    )>,
    /// The nodes where the cleanup chain of a scope body joins the tasks of
    /// the scope (stage R0e, as [`Self::scope_waits`]).
    pub scope_unwinds: Vec<(weft_ir::ScopeId, weft_facts::NodeId)>,
    /// The task of each spawn site of the component in the facts (plan
    /// stage F18).
    pub task_ids: BTreeMap<weft_ir::SpawnId, weft_facts::TaskId>,
    /// The nodes where a task ends (`joined_at` at a `join` or at
    /// `ScopeWait`): the templates give them the `lends_mut` of the writes
    /// of the task when the component is done (`crate::factgen::templates::task_ends`).
    pub task_ends: Vec<(weft_facts::TaskId, weft_facts::NodeId)>,
    /// The variables of the `ByRef` and `Kept` captures of each task that can hold a
    /// reference: the task reads (and writes, with `mut_through`) what each
    /// later value of the variable points into.
    /// The places that the variable points into at the spawn are in the
    /// footprint already: only the other places count.
    pub task_cells: Vec<(
        weft_facts::TaskId,
        weft_facts::VarId,
        std::collections::BTreeSet<weft_facts::PlaceId>,
    )>,
    /// The `Main` node of each `join` that ends the handle of a task of a
    /// caller (`super::tasks::iface`), with its interface site.
    pub iface_joins: Vec<(weft_ir::SpawnId, weft_facts::NodeId)>,
    /// The program runs with no runtime (`// weft: no-runtime`): no root
    /// handler serves a standard effect on a task (plan stage F18).
    pub no_runtime: bool,
    /// The clause bodies whose code before their resume points runs now
    /// (`run_clause`), the innermost last (plan stage R0z Z5): a scope
    /// body of the chain of such a clause with a resume point
    /// ([`scope_resumes`]) stops at its `Resume`s too
    /// (`super::tasks::scope_run`).
    pub pre_stop: Vec<BodyId>,
    /// The states at the resume points in scope bodies that the runs of
    /// [`Self::pre_stop`] found: the scope body, the block of the `Resume`
    /// and the state before its terminator (plan stage R0z Z5).
    pub pre_resumes: Vec<(BodyId, BlockId, State)>,
    /// The terminator that the analysis ran last has no normal successor: a
    /// `scope` whose scope body stops at its resume points on each path
    /// (plan stage R0z Z5, `super::edges` takes it).
    pub no_normal: bool,
    /// The closure bodies that a task runs, for each task that W0314
    /// rejects (`crate::factgen::templates::task_start`, stage R0c). A
    /// clause that a node of such a body runs runs on another task: the
    /// continuation of its `resume` has no node of the handled body
    /// (`crate::factgen::handlers`, `Region::starts`).
    pub w0314_bodies: std::collections::BTreeSet<BodyId>,
    /// The places that the clauses of the local handlers of a call can give
    /// back to the callee in a reference result of their operation, by the
    /// run node of the call (stage R0h, D3 form R, [`back_places`]): σ of
    /// `Caller` at the call has them too (`super::apply`).
    pub back: BTreeMap<u32, Vec<weft_facts::PlaceId>>,
    /// The places of [`Self::back`] that an operation can really give, by the
    /// run node (hole hunt round 40): those in the variables that the clauses
    /// name, and each place if a clause gets a reference or a function value.
    pub back_sure: BTreeMap<u32, Vec<weft_facts::PlaceId>>,
    /// The function values that the clauses of the local handlers of a call
    /// give back to the callee with `resume`, and the places that their
    /// values point into, by the body and the block of the call (stage R0h,
    /// D3 form F, [`call_clauses`]): a join over the runs of the call. The
    /// call node runs them as code of a caller runs a value.
    pub given_back: BTreeMap<(BodyId, BlockId), (BTreeSet<super::FnVal>, Vec<weft_facts::PlaceId>)>,
    /// The places that the values of [`Self::given_back`] point into, by the
    /// run node: the environment of a closure of a clause that has no
    /// operand at the call (`super::apply::made_sigma`).
    pub given_refs: BTreeMap<u32, Vec<weft_facts::PlaceId>>,
    /// [`back_places`] runs: the run nodes that it reads ([`given`]) do not
    /// look for their own back places again.
    pub back_busy: bool,
    /// The run nodes that apply the summary of a function with the part
    /// `caller_muts` and that have no back places (stage R0h fix): the body
    /// itself can change a place that a clause of a caller gives back, so
    /// its summary gets `caller_muts` too (`Emitted::caller_muts`).
    pub caller_muts_at: BTreeSet<weft_facts::NodeId>,
    /// The run nodes that apply a summary with the part `caller_reads` (hole
    /// hunt round 82).
    pub caller_reads_at: BTreeSet<weft_facts::NodeId>,
    /// The run nodes that apply the summary of a function or a closure with
    /// the part `unknown_runs` (plan stage R0i fix): the body runs a
    /// function value that it does not know through its callee, so its
    /// summary gets the part too (`Emitted::code_unknown`).
    pub unknown_runs_at: BTreeSet<weft_facts::NodeId>,
    /// The nodes of the check of a held result with `other` (plan stage
    /// R0z GENERIC, `factgen::templates::held_results_at`), each with its
    /// call node: the node gets the changes of the call node after the
    /// clauses of the local handlers (`factgen::gret::copy_other`).
    pub gret_like: Vec<(weft_facts::NodeId, weft_facts::NodeId)>,
    /// The held results of the callees of the body whose value is a value of
    /// the interface of the body (plan stage R0z GENERIC): the body holds
    /// them too, in its own terms (`factgen::templates::held_results_at`).
    pub gret_up: Vec<crate::analysis::summary::HeldResult>,
    /// The call nodes whose callee stores a result of a `Gret` root behind a
    /// place that is no local of the body (part `stores`, plan stage R0z
    /// GENERIC): the body holds the result after the node.
    pub gret_puts: Vec<(weft_facts::NodeId, weft_facts::PlaceId)>,
    /// The call nodes that run a value of the interface itself (`h(f(), w)`),
    /// with the other values of the interface that run there (an argument).
    /// The caller applies the value with what it gets, so the body does not
    /// hold a result across it, if no other value runs there (hole hunt
    /// round 86).
    pub value_calls:
        std::collections::BTreeMap<weft_facts::NodeId, std::collections::BTreeSet<(u32, bool)>>,
    /// The states at the `Return` nodes of each clause of the facts.
    pub clause_returns: BTreeMap<BodyId, Vec<State>>,
    /// The nodes where the closure bodies of the component run a value of the
    /// interface, with the value (`factgen::gret::finish`).
    pub inner_run_at: Vec<(u32, bool, weft_facts::NodeId)>,
    /// The nodes of `inner_run_at` where a closure body runs a parameter of
    /// its own (`|u: fn()| u()`): the run of the closure can give it each
    /// value of the interface (hole hunt round 84).
    pub any_run_at: BTreeSet<weft_facts::NodeId>,
    /// The same for the clauses inside the closure bodies, with the clause:
    /// the value runs at each node that runs the clause.
    pub inner_clause_at: Vec<(BodyId, (u32, bool, weft_facts::NodeId))>,
    /// The tasks that run a value of the interface in the closure bodies and
    /// the clauses of the component (`Em::task_runs`).
    pub inner_task_runs: Vec<(weft_facts::TaskId, u32, bool, bool)>,
    /// A clause of a handler of the body runs a function value that it
    /// does not know (`templates::Em::code_unknown` of the clause, plan stage
    /// R0i-b): the body runs it where the clause runs.
    pub clause_unknown: bool,
    /// The parameters whose function value the body gives to a callee that
    /// can use it more than one time (`Summary::dups`).
    pub dup_args: BTreeSet<u32>,
    /// The pairs of `Summary::self_kept` of the closures that the body runs,
    /// in the places of the body.
    pub inner_kept: BTreeSet<super::apply::Pair>,
    /// The pairs of a change through the result of an operation of a caller
    /// that a callee of the body gives on (hole hunt round 82).
    pub inner_caller: BTreeSet<super::apply::Pair>,
    /// The function body whose own nodes the fact generation makes now, if
    /// it makes them (`apply::Passed`). A call there can give a pair of
    /// `Summary::self_kept` of one parameter to the caller of the body.
    pub pass_entry: Option<BodyId>,
    /// The pairs of `Summary::self_kept` that a call gives to the caller of
    /// the body (`apply::Passed`).
    pub passed_kept: BTreeSet<super::apply::Passed>,
    /// The places that the body gives to operations of handlers of a caller.
    pub op_places: OpNodes,
    /// What the values that the clauses of the local handlers of a call give
    /// to `resume` point into, for an operation with a reference result, by
    /// the body and the block of the call (stage R0h, D3 form R): a join
    /// over the runs of the call. [`back_places`] adds them (a reference
    /// into a local of a clause, too).
    pub back_refs: BTreeMap<(BodyId, BlockId), BTreeSet<weft_facts::PlaceId>>,
    /// R-KEPT-LIVE (plan stage R0z Q01, [`kept_nodes`]): the capability
    /// captures that were live at a resume point of a clause, in a closure
    /// that a local of the clause holds there ([`note_kept_caps`]). The
    /// clause body, the closure and the index of the capture. The table only
    /// grows in a run of the analysis.
    pub kept_caps: BTreeSet<(BodyId, weft_ir::ClosureId, u32)>,
    /// The run nodes where a closure performs through a capture whose
    /// capability is not live, in a clause whose `handle` is outside the
    /// handled body of the handler of the capture
    /// (`transfer::note_dead_cap`): the closure, the index of the capture and
    /// the handler, by the body and the block of the node. A union over the
    /// visits of the node.
    pub dead_caps: BTreeMap<(BodyId, BlockId), BTreeSet<DeadCap>>,
    /// The function values of the callee operand of each call of a function
    /// value in a clause (`transfer::note_run_values`), by the body and the
    /// block of the node. A union over the visits of the node, so a value
    /// of a later visit stays (R-KEPT-SOLE reads each one).
    pub run_values: BTreeMap<(BodyId, BlockId), BTreeSet<super::FnVal>>,
    /// The parameter seeds of the closures (stage RCODE-P1, issue #101): the
    /// function values that the run sites of a closure give to its argument
    /// `k`, by the closure and `k`. A run node whose callee value is the
    /// closure gives the value of its argument (S-direct). A node that
    /// applies a summary whose value runs through code of the caller
    /// (`Run::via`) gives the value to each closure of that code (S-via).
    /// The instantiated facts of the closure body start each parameter of
    /// function type with these values too (`factgen::emit_closure`).
    /// A parameter whose type holds function values in its parts (an
    /// `Option`, a tuple, a struct, a `Vec`) gets them part by part: the seed
    /// is a tree with function values only (stage R0zrm P101).
    pub param_seeds: BTreeMap<(weft_ir::ClosureId, u32), super::Tree>,
    /// The closures that can get parameter seeds (`factgen::seeds`): S-direct
    /// closures for `Handlers::param_seeds` from a run node, S-via closures
    /// from a `via` entry.
    pub seed_ok: (BTreeSet<weft_ir::ClosureId>, BTreeSet<weft_ir::ClosureId>),
    /// For an S-direct closure: the function items that get a closure that
    /// its body makes, with the index of the argument and true if the result
    /// of the call stays in the run (`factgen::seeds::Sites::given`, issues
    /// #169 and #173).
    pub seed_given: BTreeMap<weft_ir::ClosureId, Vec<(weft_ir::FnId, u32, bool)>>,
}

/// How a closure that captures the capability of a handler leaves the
/// `handle` (W0313, `docs/ir.md` 6.9).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Escape {
    /// It is in the value of the `handle`.
    Value,
    /// A local of the site keeps it (the name of the local).
    Local(String),
    /// A heap slot that a local of the site or a parameter reaches keeps it.
    Stored,
    /// The handled body gives it to code that can keep it (a clause of the
    /// handler itself runs it).
    Given,
    /// A `resume` in the handled body gives it to the handled computation
    /// of a clause around the `handle`. The `resume` is a resume point of
    /// that clause (plan stage R0z Z4 Part B), and its value goes out of the
    /// `handle` (the old lowering gave W0313 here).
    Resumed,
    /// A closure that resumes the continuation of a clause (the body) leaves
    /// the clause (stage R0g; the old lowering, `check_cont_escape`).
    Kont(BodyId, KontEscape),
}

/// How a closure that resumes the continuation of a clause leaves the
/// clause (W0313, [`Escape::Kont`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum KontEscape {
    /// It is in the value of the clause.
    Value,
    /// A local outside the `handle` keeps it (the name of the local).
    Local(Option<String>),
    /// A heap slot keeps it.
    Stored,
    /// A `resume` gives it to the handled body.
    Resumed,
}

impl Escape {
    /// True if `self` and `o` are one report: the same handler and the same
    /// kind (a capability, or the continuation of one clause).
    pub fn same_report(a: &(HandlerId, Self), b: &(HandlerId, Self)) -> bool {
        let clause = |e: &Self| match e {
            Self::Kont(cb, _) => Some(*cb),
            _ => None,
        };
        a.0 == b.0 && clause(&a.1) == clause(&b.1)
    }
}

/// The clause whose continuation capture `k` of closure `c` holds.
///
/// The source of the capture is the continuation local of a clause (or an
/// upvar local of one), or a `Kont` capture of the maker (stage R0g).
pub fn kont_capture_clause(p: &Program, c: weft_ir::ClosureId, k: u32) -> Option<BodyId> {
    let mut decl = p.closures.get(c.index())?;
    let mut k = k;
    for _ in 0..=p.closures.len() {
        let cap = decl.captures.get(k as usize)?;
        if cap.mode != weft_ir::CaptureMode::Kont {
            return None;
        }
        if let Some((_, cb, _)) = kont_handler(p, decl.maker, &cap.source) {
            return Some(cb);
        }
        let (c2, k2, _) = crate::factgen::alpha::env_capture(p, decl.maker, &cap.source)?;
        decl = p.closures.get(c2.index())?;
        k = k2;
    }
    None
}

/// True if one of the function values `fns` can resume the continuation of
/// clause `cb`: a closure that captures it, or that holds such a value (a
/// `ByMove` capture is in the value; a `Kept` or `ByRef` capture has the
/// value of its variable in state `st`). The walk visits each closure one
/// time: closures that hold each other through many variables have a number
/// of paths that grows exponentially.
fn resumes_kont<'f>(
    p: &Program,
    cb: BodyId,
    fns: impl IntoIterator<Item = &'f super::FnVal>,
    st: &State,
) -> bool {
    let closure = |f: &super::FnVal| match f {
        super::FnVal::Closure(c) | super::FnVal::Made(c, _) => Some(*c),
        _ => None,
    };
    let mut work: Vec<weft_ir::ClosureId> = fns.into_iter().filter_map(closure).collect();
    let mut seen = std::collections::BTreeSet::new();
    while let Some(c) = work.pop() {
        if !seen.insert(c) {
            continue;
        }
        let Some(d) = p.closures.get(c.index()) else {
            continue;
        };
        for (k, cap) in d.captures.iter().enumerate() {
            match cap.mode {
                weft_ir::CaptureMode::Kont => {
                    let of = u32::try_from(k)
                        .ok()
                        .and_then(|k| kont_capture_clause(p, c, k));
                    if of == Some(cb) {
                        return true;
                    }
                }
                weft_ir::CaptureMode::Kept | weft_ir::CaptureMode::ByRef
                    if cap.source.proj.is_empty() =>
                {
                    let held = crate::factgen::alpha::owner_local(p, d.maker, cap.source.local)
                        .ok()
                        .and_then(|key| st.tree(key));
                    work.extend(
                        held.iter()
                            .flat_map(|t| t.flat().fns)
                            .filter_map(|f| closure(&f)),
                    );
                }
                _ => {}
            }
        }
    }
    false
}

/// The clauses whose continuation a `Kont` capture of a closure of the
/// program holds ([`kont_capture_clause`]). Only such a capture makes
/// [`resumes_kont`] true: for another clause it is false for each value.
fn kont_clauses(p: &Program) -> BTreeSet<BodyId> {
    let mut out = BTreeSet::new();
    for (ci, d) in p.closures.iter().enumerate() {
        let Ok(c) = u32::try_from(ci) else {
            continue;
        };
        for (k, cap) in d.captures.iter().enumerate() {
            if cap.mode != weft_ir::CaptureMode::Kont {
                continue;
            }
            let of = u32::try_from(k)
                .ok()
                .and_then(|k| kont_capture_clause(p, weft_ir::ClosureId(c), k));
            out.extend(of);
        }
    }
    out
}

/// True if value `v` holds a function value that can resume the
/// continuation of clause `cb` ([`resumes_kont`]).
fn holds_kont(p: &Program, cb: BodyId, v: &Tree, st: &State) -> bool {
    resumes_kont(p, cb, &v.flat().fns, st)
}

/// Notes W0313 for a closure that resumes the continuation of clause `cb`
/// of handler `h` and leaves the clause (stage R0g; the old lowering,
/// `check_cont_escape`): in the value `value` of the clause, in a local
/// outside the `handle` or in a heap slot of state `st` at an end of the
/// clause, or in the argument `resumed` of a `resume`.
fn check_kont_escape(
    cx: &mut Cx<'_>,
    (h, cb): (HandlerId, BodyId),
    st: &State,
    value: Option<&Tree>,
    resumed: Option<&Tree>,
) {
    let p = cx.p;
    if p.body(cb).and_then(|b| b.kont).is_none() {
        return;
    }
    // No closure captures the continuation of `cb`: no value can resume it,
    // and the tests below all give false. A clause runs at each perform,
    // and the tests read each local of the state.
    if !cx
        .hx
        .kont_held
        .get_or_init(|| kont_clauses(p))
        .contains(&cb)
    {
        return;
    }
    let Some(d) = p.handlers.get(h.index()) else {
        return;
    };
    let frame = InsideAny::new(
        p,
        d.clauses
            .iter()
            .map(|(_, c)| *c)
            .chain([d.handled])
            .collect(),
    );
    let how = if value.is_some_and(|v| holds_kont(p, cb, v, st)) {
        Some(KontEscape::Value)
    } else if resumed.is_some_and(|v| holds_kont(p, cb, v, st)) {
        Some(KontEscape::Resumed)
    } else if let Some((k, _)) = st
        .trees()
        .filter(|(k, _)| !frame.test(k.0))
        .find(|(_, t)| holds_kont(p, cb, t, st))
    {
        Some(KontEscape::Local(
            p.body(k.0)
                .and_then(|b| b.local(k.1))
                .and_then(|x| x.name.clone()),
        ))
    } else if st
        .behind_fns()
        .values()
        .any(|fs| resumes_kont(p, cb, fs, st))
    {
        Some(KontEscape::Stored)
    } else {
        None
    };
    if let Some(how) = how {
        let e = (h, Escape::Kont(cb, how));
        if !cx.hx.escapes.iter().any(|x| Escape::same_report(x, &e)) {
            cx.hx.escapes.push(e);
        }
    }
}

/// Notes W0313 ([`Escape::Resumed`]) for each local handler `g` whose
/// `handle` is in clause body `cb` and whose handled body has `rbody`, if
/// the argument `v` of a `resume` of the continuation of `cb` in `rbody`
/// holds a closure that performs through the capability of `g` in state
/// `st`. The `resume` gives
/// the value to the handled computation of the handler of `cb`. That
/// computation is outside the `handle` of `g`, so the closure leaves its
/// handler.
fn check_cap_resumed(cx: &mut Cx<'_>, cb: BodyId, rbody: BodyId, st: &State, v: &Tree) {
    let p = cx.p;
    let sums = cx.sums;
    for (gi, d) in p.handlers.iter().enumerate() {
        let g = HandlerId(u32::try_from(gi).unwrap_or(u32::MAX));
        if !inside(p, d.site, cb) || !inside(p, rbody, d.handled) {
            continue;
        }
        let own = |f: &super::FnVal| performs_cap(p, sums, g, f, &[st]);
        if !v.flat().fns.iter().any(own) {
            continue;
        }
        let e = (g, Escape::Resumed);
        if !cx.hx.escapes.iter().any(|x| Escape::same_report(x, &e)) {
            cx.hx.escapes.push(e);
        }
    }
}

/// The state of the abort edge of a terminator that runs a clause.
///
/// It is the state of the clause where it aborts (plan stage F15), to its
/// handler (it ends with no `resume`) or past it, with no local of the
/// clause.
#[derive(Clone, Debug)]
pub enum AbortEdge {
    /// A `perform` through a local capability: it aborts only where the
    /// clause aborts.
    Replace(State),
    /// A call: the callee can abort too, so the state before the call
    /// joins.
    Join(State),
}

/// A node where the code of a clause runs (plan stage F14).
///
/// A perform through the capability of a local handler runs the code of the
/// clause before its first resume point, and the `Post` node of a `handle`
/// runs the code after its resume points.
#[derive(Clone, Debug)]
pub struct ClauseRun {
    /// The node.
    pub node: weft_facts::NodeId,
    /// The handler.
    pub handler: HandlerId,
    /// The clause body.
    pub clause: BodyId,
    /// The code after the resume points (`Post`), else the code before them.
    pub post: bool,
    /// σ of each parameter of the clause: the places of the argument
    /// (empty at `Post`: the places of each perform of the clause).
    pub args: Vec<Vec<weft_facts::PlaceId>>,
    /// What the references behind each argument point into.
    pub helds: Vec<Vec<weft_facts::PlaceId>>,
    /// The handle places `h.*` of the `Rc` handles on the way to each
    /// argument: a reference through a handle depends on it (ADR 0003).
    pub deps: Vec<Vec<weft_facts::PlaceId>>,
    /// The body of the node.
    pub at: BodyId,
    /// The handled bodies of the local handlers that each abort of the node
    /// goes to, if each abort goes to one (none if one can go past the
    /// function): the variables outside them are spared (`spared_at`).
    pub spares: Option<Vec<BodyId>>,
    /// The parameter whose root each parameter of the clause has in
    /// `call_mut`: a parameter of the operation with an `in` place has the
    /// root of the parameter of its place (R3RT7). Empty: its own root.
    pub ins: Vec<usize>,
    /// The node is a call: σ of each parameter is the places that the call
    /// gives (`given`, plan stage F15), not an argument of the node. Each
    /// given place of an argument has the callee root of its parameter: a
    /// change below it has that root in `call_mut`.
    pub given: Option<Vec<(weft_facts::PlaceId, u32)>>,
    /// The run is in a closure body, through a capture of a capability of
    /// the maker of the closure body (plan stage R0z Z8, part c,
    /// [`Handlers::maker_cap_nodes`]). If no node of the handled body runs
    /// the closure, it is a run outside the handler (R-DEAD).
    pub maker: bool,
}

/// A handler whose handled body runs now.
#[derive(Clone, Debug)]
struct Open {
    /// The handler.
    handler: HandlerId,
    /// The state at each resume point of a clause that a perform ran: the
    /// clause body, the block and the state after its statements.
    resumes: Vec<(BodyId, BlockId, State)>,
    /// For each clause that ended with no `resume`: the join of the states
    /// there, with no local of the clause.
    landings: BTreeMap<BodyId, State>,
    /// The blocks of the handled body with a call that runs a clause, and
    /// the clause.
    calls: BTreeSet<(BlockId, BodyId)>,
    /// The clauses that one node can run more than one time ([`Runs`]).
    many: BTreeSet<BodyId>,
    /// For each clause that ended with no `resume`: the join of its values.
    landing_values: BTreeMap<BodyId, Tree>,
    /// The nodes of the handled body that run a clause of a `multi`
    /// handler that can resume more than once ([`multi_twice`]), with the
    /// state on their normal edge (plan stage F16): a later `resume` runs
    /// the code after them again.
    reentries: Vec<Reentry>,
    /// A node in a body inside the handled body runs such a clause (not
    /// in scope).
    nested: bool,
    /// The value and the state (before the `resume`) of each `resume` that
    /// the code of a clause after its first resume point runs: a second
    /// `resume` of a `multi` continuation (plan stage F16).
    again: Vec<(Tree, State)>,
    /// The state on each abort edge of a node of the run that goes to a
    /// local handler outside this handler, with that handler (stage R0g):
    /// the abort leaves the handled body.
    past: Vec<(State, HandlerId)>,
}

/// A node of the handled body that runs a clause that can resume more than
/// once (plan stage F16).
#[derive(Clone, Debug)]
struct Reentry {
    /// The body of the node.
    body: BodyId,
    /// The block of the node.
    block: BlockId,
    /// The block after the node.
    next: BlockId,
    /// The destination of a perform: it gets the values of the later
    /// `resume`s too. None for a call (the callee gives its result).
    dest: Option<Place>,
    /// The state on the normal edge of the node.
    state: State,
}

/// The number of runs of a handled body that the analysis does to find the
/// states of the re-runs of a `multi` handler (plan stage F16).
const MULTI_ROUNDS: usize = 8;

/// What the runs of one handler found.
#[derive(Clone, Debug, Default)]
pub struct Info {
    /// For each clause body: the join of the states at the performs that
    /// run it, after the moves of the arguments (the parameters of the clause
    /// do not have a value there).
    pub seeds: BTreeMap<BodyId, State>,
    /// For each clause: the state where its code after a `resume` starts. It
    /// is the join of the states at the `Return` of the handled body, where
    /// a clause with no `resume` ends the `handle`, and after the runs of
    /// the code after a `resume`.
    pub enter: BTreeMap<BodyId, State>,
    /// What a `resume` gives back: the value of the handled body, and the
    /// value of each clause after a `resume`. See [`Info::gives_back`].
    pub resumed: Tree,
    /// For each clause: the values of the clauses that end the `handle` with
    /// no `resume` while it waits at its `resume`.
    pub landed: BTreeMap<BodyId, Tree>,
    /// For each clause body: the join of the values of its parameters at
    /// the nodes that run it (the places of the arguments). The facts of
    /// the clause give each parameter these places besides its own root,
    /// so a value of the clause in a place of the site has places of the
    /// site (plan stage F15).
    pub params: BTreeMap<BodyId, Vec<Tree>>,
}

impl Info {
    /// What a `resume` of clause `cb` gives back.
    pub fn gives_back(&self, cb: BodyId) -> Tree {
        given_back(&self.resumed, &self.landed, cb)
    }
}

/// The value `resumed` that each `resume` gives back, and the part of it
/// that only the `resume` of clause `cb` gets (`landed`).
fn given_back(resumed: &Tree, landed: &BTreeMap<BodyId, Tree>, cb: BodyId) -> Tree {
    let mut v = resumed.clone();
    if let Some(l) = landed.get(&cb) {
        v.join(l);
    }
    v
}

impl Handlers {
    /// The orders of the blocks of body `b` with the id `id`
    /// ([`super::BlockOrder`]), made at the first run of the body.
    pub fn block_order(&mut self, id: BodyId, b: &weft_ir::Body) -> std::rc::Rc<super::BlockOrder> {
        std::rc::Rc::clone(
            self.orders
                .entry(id)
                .or_insert_with(|| std::rc::Rc::new(super::BlockOrder::of(b))),
        )
    }

    /// What the runs of handler `h` found, if a run found something.
    pub fn info(&self, h: HandlerId) -> Option<&Info> {
        self.info.get(&h)
    }

    /// The open handler `h`, if its handled body runs now.
    fn open_mut(&mut self, h: HandlerId) -> Option<&mut Open> {
        self.open.iter_mut().rev().find(|o| o.handler == h)
    }
}

/// True if body `b` is handled body `hb`, or a handled body whose nodes
/// splice into `hb` (through the handled bodies on the way): its frames
/// are frames of a run of `hb`.
pub fn spliced_into(p: &Program, b: BodyId, hb: BodyId) -> bool {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        if at == hb {
            return true;
        }
        let Some(x) = p.bodies.get(at.index()) else {
            return false;
        };
        match (x.kind, x.parent) {
            // A scope body splices into its site too (plan stage F19).
            (BodyKind::Handled(_) | BodyKind::Scope(_), Some(site)) => at = site,
            _ => return false,
        }
    }
    false
}

/// [`spliced_into`], also through clauses: the code of a clause runs with the
/// handlers around its `handle` active, so a node of the clause can run their
/// clauses (hole hunt round 26).
pub fn runs_inside(p: &Program, b: BodyId, hb: BodyId) -> bool {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        if at == hb {
            return true;
        }
        match p.body(at).map(|x| (x.kind, x.parent)) {
            Some((
                BodyKind::Handled(_) | BodyKind::Scope(_) | BodyKind::Clause(..),
                Some(site),
            )) => at = site,
            _ => return false,
        }
    }
    false
}

/// A test if a body is inside one of the bodies `roots` (each [`inside`]),
/// with the result of each body on the way kept: a state has the locals of
/// many bodies of one chain, and a test for each of them walked the chain
/// again (stage C1.4, `redteam/crash/d09.wf`).
struct InsideAny<'a> {
    /// The program.
    p: &'a Program,
    /// The bodies.
    roots: Vec<BodyId>,
    /// The result of each body, once known.
    memo: std::cell::RefCell<std::collections::HashMap<BodyId, bool>>,
}

impl<'a> InsideAny<'a> {
    /// The test for the bodies `roots`.
    fn new(p: &'a Program, roots: Vec<BodyId>) -> Self {
        Self {
            p,
            roots,
            memo: std::cell::RefCell::default(),
        }
    }

    /// True if `inside(p, b, r)` for a body `r` of the roots.
    fn test(&self, b: BodyId) -> bool {
        let mut memo = self.memo.borrow_mut();
        let mut path = Vec::new();
        let mut at = Some(b);
        let mut out = false;
        for _ in 0..=self.p.bodies.len() {
            let Some(x) = at else {
                break;
            };
            if let Some(&known) = memo.get(&x) {
                out = known;
                break;
            }
            path.push(x);
            if self.roots.contains(&x) {
                out = true;
                break;
            }
            at = self.p.bodies.get(x.index()).and_then(|d| d.parent);
        }
        for x in path {
            memo.insert(x, out);
        }
        out
    }
}

/// True if body `b` is body `root` or a body inside it: the parent chain of
/// `b` reaches `root`.
pub fn inside(p: &Program, b: BodyId, root: BodyId) -> bool {
    let mut at = Some(b);
    for _ in 0..=p.bodies.len() {
        let Some(x) = at else {
            return false;
        };
        if x == root {
            return true;
        }
        at = p.bodies.get(x.index()).and_then(|d| d.parent);
    }
    false
}

/// The handler of the capability in `place` of body `body`.
///
/// `place` is a whole capability local of a handled body, or an upvar local
/// of one. `None` for another place (a capability in the environment of a
/// closure).
pub fn cap_handler(p: &Program, body: BodyId, place: &Place) -> Option<HandlerId> {
    if !place.proj.is_empty() {
        return None;
    }
    let (ob, ol) = crate::factgen::alpha::owner_local(p, body, place.local).ok()?;
    let b = p.body(ob)?;
    match (b.kind, b.local_kind(ol)?) {
        (BodyKind::Handled(h), LocalKind::Cap(_)) => Some(h),
        _ => None,
    }
}

/// True if terminator `t` of body `body` never goes on to its next block.
///
/// It is a perform through the capability of a local handler whose clause
/// of the operation has no `resume` (plan stage F19), such as `fail` of a
/// local `Fail` handler.
pub fn perform_never_returns(p: &Program, body: BodyId, t: &TermKind) -> bool {
    let TermKind::Perform {
        cap: weft_ir::CapOperand::Local(cap),
        op,
        ..
    } = t
    else {
        return false;
    };
    perform_target(p, body, cap, *op)
        .flatten()
        .and_then(|h| p.handlers.get(h.index()))
        .and_then(|d| d.clauses.iter().find(|(o, _)| o == op).map(|(_, c)| *c))
        .is_some_and(|c| !has_resume(p, c))
}

/// The capture index and the effect of a captured capability.
///
/// Closure body `body` holds the capability in its environment field
/// `place` (a `Cap` capture, plan stage F16): a perform through it is a
/// perform of an operation of a handler outside the closure.
pub fn captured_cap(
    p: &Program,
    tys: &weft_ir::TyTable,
    body: BodyId,
    place: &Place,
) -> Option<(u32, weft_ir::EffectId)> {
    if place.proj.len() != 1 {
        return None;
    }
    let (c, k, mode) = crate::factgen::alpha::env_capture(p, body, place)?;
    if mode != weft_ir::CaptureMode::Cap {
        return None;
    }
    let decl = p.closures.get(c.index())?;
    let src = &decl.captures.get(k as usize)?.source;
    let e = cap_effect_of(p, tys, decl.maker, src, 0)?;
    Some((k, e))
}

/// The effect of the capability in place `src` of body `body`: a
/// capability local, an upvar local of one, or a `Cap` capture of a closure
/// environment (through the makers).
fn cap_effect_of(
    p: &Program,
    tys: &weft_ir::TyTable,
    body: BodyId,
    src: &Place,
    depth: usize,
) -> Option<weft_ir::EffectId> {
    if depth > p.bodies.len() {
        return None;
    }
    if src.proj.is_empty() {
        let ty = p.body(body)?.local(src.local)?.ty;
        return match tys.try_get(ty) {
            Some(weft_ir::Ty::Cap(e)) => Some(*e),
            _ => None,
        };
    }
    let (c, k, mode) = crate::factgen::alpha::env_capture(p, body, src)?;
    if mode != weft_ir::CaptureMode::Cap || src.proj.len() != 1 {
        return None;
    }
    let decl = p.closures.get(c.index())?;
    let inner = &decl.captures.get(k as usize)?.source;
    cap_effect_of(p, tys, decl.maker, inner, depth + 1)
}

/// The local handler whose capability capture `k` of closure `c` holds.
///
/// The source of the capture is a capability local of a handled body (or
/// an upvar local of one), or a `Cap` capture of the maker (plan stage
/// F16).
pub fn capture_handler(p: &Program, c: weft_ir::ClosureId, k: u32) -> Option<HandlerId> {
    let mut decl = p.closures.get(c.index())?;
    let mut k = k;
    for _ in 0..=p.closures.len() {
        let cap = decl.captures.get(k as usize)?;
        if cap.mode != weft_ir::CaptureMode::Cap {
            return None;
        }
        if let Some(h) = cap_handler(p, decl.maker, &cap.source) {
            return Some(h);
        }
        let (c2, k2, _) = crate::factgen::alpha::env_capture(p, decl.maker, &cap.source)?;
        decl = p.closures.get(c2.index())?;
        k = k2;
    }
    None
}

/// The handler that serves operation `op` of a perform through the
/// capability of handler `h` (stage R0d).
///
/// A handler with no clause for an operation passes it on to the handler
/// of the effect around its `handle` (stage R0b, `docs/ir.md` 5.26): the
/// handler of the first environment of that chain that adds the effect. A
/// closure environment adds a captured capability: its handler is the
/// handler of the capture (`capture_handler`). Returns `None` if no local
/// handler serves it: the operation passes on to a caller (through the
/// row).
pub fn serving(p: &Program, h: HandlerId, op: weft_ir::OpIdx) -> Option<HandlerId> {
    let mut h = h;
    for _ in 0..=p.handlers.len() {
        match serving_path(p, h, op) {
            Served::Local(x) => return Some(x),
            Served::Caller => return None,
            Served::Capture(cb, k) => {
                let (c, _) = p.closure_of(cb)?;
                h = capture_handler(p, c, k)?;
            }
        }
    }
    None
}

/// Where an operation that the capability of a handler gets goes, up to the
/// first closure environment on the way ([`serving_path`], stage R0d).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Served {
    /// A local handler with a clause for the operation.
    Local(HandlerId),
    /// The capture `k` of closure body `cb`: a handler outside the closure
    /// serves it. The summary of the closure performs through `Cap(k)`.
    Capture(BodyId, u32),
    /// No handler of the program around serves it: a handler of a caller.
    Caller,
}

/// The clauses of handler `h` that a call runs (plan stage R0z P-OP).
///
/// `ops` holds the operations of each effect that the call can perform to
/// the handlers of its body ([`crate::factgen::frames::call_row_ops`]).
/// A clause runs only if the call can perform its operation. With no
/// `ops`, or no entry for the effect of `h`, each clause runs.
pub fn call_op_clauses(
    p: &Program,
    tys: &weft_ir::TyTable,
    h: HandlerId,
    ops: Option<&crate::factgen::frames::RowOps>,
) -> Vec<(weft_ir::OpIdx, BodyId)> {
    let Some(d) = p.handlers.get(h.index()) else {
        return Vec::new();
    };
    let known = ops.and_then(|m| {
        let e = tys.effects().get(d.effect.index())?;
        m.get(&e.identity)
    });
    // The verified filter (`weft_verified::eff_sites::kept_clauses`, L5
    // part 2).
    let ops: Vec<u32> = d.clauses.iter().map(|(op, _)| op.0).collect();
    let w: Vec<u32> = known.map_or_else(Vec::new, |k| k.iter().copied().collect());
    let kept = weft_verified::eff_sites::kept_clauses(&ops, known.is_some(), &w);
    d.clauses
        .iter()
        .zip(kept)
        .filter(|(_, k)| *k)
        .map(|(c, _)| *c)
        .collect()
}

/// [`serving`] up to the first closure environment on the way (stage R0d).
pub fn serving_path(p: &Program, h: HandlerId, op: weft_ir::OpIdx) -> Served {
    let mut h = h;
    for _ in 0..=p.handlers.len() {
        let Some(d) = p.handlers.get(h.index()) else {
            return Served::Caller;
        };
        if d.clauses.iter().any(|(o, _)| *o == op) {
            return Served::Local(h);
        }
        let Some(hb) = p.body(d.handled) else {
            return Served::Caller;
        };
        let mut at = p.cap_envs.get(hb.cap_env.index()).and_then(|e| e.parent);
        let mut next = None;
        for _ in 0..=p.cap_envs.len() {
            let Some(id) = at else { break };
            let Some(env) = p.cap_envs.get(id.index()) else {
                break;
            };
            if let Some((_, place)) = env.adds.iter().find(|(e, _)| *e == d.effect) {
                next = Some((id, place.clone()));
                break;
            }
            at = env.parent;
        }
        let Some((id, place)) = next else {
            return Served::Caller;
        };
        let opener = p.bodies.iter().enumerate().find_map(|(i, b)| {
            (b.cap_env == id && matches!(b.kind, BodyKind::Handled(_) | BodyKind::Closure(_)))
                .then(|| BodyId(u32::try_from(i).unwrap_or(u32::MAX)))
        });
        let Some(opener) = opener else {
            return Served::Caller;
        };
        match p.body(opener).map(|b| b.kind) {
            Some(BodyKind::Handled(h2)) => h = h2,
            Some(BodyKind::Closure(_)) => {
                return match crate::factgen::alpha::env_capture(p, opener, &place) {
                    Some((_, k, weft_ir::CaptureMode::Cap)) => Served::Capture(opener, k),
                    _ => Served::Caller,
                };
            }
            _ => return Served::Caller,
        }
    }
    Served::Caller
}

/// [`serving_path`] of each operation of the effect of handler `h` (stage R0d).
///
/// For an operation that the node does not know: a callee or a closure
/// that performs the effect.
pub fn serving_paths(p: &Program, tys: &weft_ir::TyTable, h: HandlerId) -> Vec<Served> {
    let n = p
        .handlers
        .get(h.index())
        .and_then(|d| tys.effects().get(d.effect.index()))
        .map_or(0, |e| e.ops.len());
    let mut out: Vec<Served> = (0..n)
        .map(|i| serving_path(p, h, weft_ir::OpIdx(u32::try_from(i).unwrap_or(u32::MAX))))
        .collect();
    if out.is_empty() {
        out.push(Served::Local(h));
    }
    out.dedup();
    out
}

/// The capture and the effect of a perform that passes on out of the closure
/// (stage R0d, [`Served::Capture`]).
///
/// The perform is through the capability local `cap` of body `body`, and
/// the capture is a capture of the closure body of `body`.
pub fn passes_to_capture(
    p: &Program,
    body: BodyId,
    cap: &Place,
    op: weft_ir::OpIdx,
) -> Option<(u32, weft_ir::EffectId)> {
    let h = cap_handler(p, body, cap)?;
    match serving_path(p, h, op) {
        Served::Capture(cb, k) if Some(cb) == crate::factgen::alpha::unit_closure(p, body) => {
            p.handlers.get(h.index()).map(|d| (k, d.effect))
        }
        _ => None,
    }
}

/// The handlers that a perform through the capability of handler `h` can
/// run, for an operation that the node does not know.
///
/// The node is a callee or a closure that performs the effect. They are
/// `h`, and the handler that serves each operation that `h` passes on
/// ([`serving`]). The flag is true if an operation passes on to a caller.
pub fn serving_all(p: &Program, tys: &weft_ir::TyTable, h: HandlerId) -> (Vec<HandlerId>, bool) {
    let mut out = vec![h];
    let mut caller = false;
    let n = p
        .handlers
        .get(h.index())
        .and_then(|d| tys.effects().get(d.effect.index()))
        .map_or(0, |e| e.ops.len());
    for i in 0..n {
        let op = weft_ir::OpIdx(u32::try_from(i).unwrap_or(u32::MAX));
        match serving(p, h, op) {
            Some(x) => out.push(x),
            None => caller = true,
        }
    }
    out.sort();
    out.dedup();
    (out, caller)
}

/// Where a perform of operation `op` through the whole capability local
/// `cap` of body `body` goes (stage R0d).
///
/// `Some(Some(h))` for the local handler `h` that serves it ([`serving`]),
/// `Some(None)` if it passes on to a caller, and `None` if `cap` is not the
/// capability of a local handler (a captured capability).
pub fn perform_target(
    p: &Program,
    body: BodyId,
    cap: &Place,
    op: weft_ir::OpIdx,
) -> Option<Option<HandlerId>> {
    cap_handler(p, body, cap).map(|h| match serving_path(p, h, op) {
        Served::Local(x) => Some(x),
        Served::Capture(..) | Served::Caller => None,
    })
}

/// The effect of a perform that passes on to a caller ([`perform_target`]).
///
/// The perform is of operation `op` through the capability local `cap` of
/// body `body`: the handler of the capability has no clause for it, and no
/// local handler serves it. `None` for each other perform.
pub fn passes_to_caller(
    p: &Program,
    body: BodyId,
    cap: &Place,
    op: weft_ir::OpIdx,
) -> Option<weft_ir::EffectId> {
    let h = cap_handler(p, body, cap)?;
    if serving_path(p, h, op) != Served::Caller {
        return None;
    }
    p.handlers.get(h.index()).map(|d| d.effect)
}

/// The closure body and the index of the `Cap` capture whose field of the
/// environment fact place `q` is (stage R0d).
///
/// A closure that a closure makes captures the capability again, and a
/// perform through the inner capture is a perform through this one.
pub fn env_cap_of(
    p: &Program,
    facts: &weft_facts::FnFacts,
    roots: &crate::factgen::alpha::Roots,
    q: weft_facts::PlaceId,
) -> Option<(BodyId, u32)> {
    let ((cb, l), path) = roots.path_of(facts, q)?;
    let (_, decl) = p.closure_of(cb)?;
    if p.body(cb)?.params.first() != Some(&l) {
        return None;
    }
    let [super::domain::PathStep::Field(k)] = path.as_slice() else {
        return None;
    };
    (decl.captures.get(*k as usize)?.mode == weft_ir::CaptureMode::Cap).then_some((cb, *k))
}

/// The index of the `Cap` capture of the closure that body `body` runs in
/// (`crate::factgen::alpha::unit_closure`) that holds the capability of fact
/// place `q` (plan stage R0z Z8).
///
/// `q` is a whole capability local of the maker of that closure, and the
/// closure captures that local (a closure that runs a function value
/// captures the capabilities of its environment). A closure that the maker
/// made with the same local (a `Kept` capture of the closure) performs
/// through the same capability, so a perform through it is a perform
/// through this capture, as for [`env_cap_of`].
///
/// The capture can be an upvar local of the maker that points to `q`: the
/// maker is a `handle` body or a `scope` body inside the body of `q` (a
/// closure that a nested `handle` makes). The upvar local and its site
/// local hold the same capability ([`crate::factgen::alpha::owner_local`]).
pub fn maker_cap_of(
    p: &Program,
    facts: &weft_facts::FnFacts,
    roots: &crate::factgen::alpha::Roots,
    body: BodyId,
    q: weft_facts::PlaceId,
) -> Option<u32> {
    let cb = crate::factgen::alpha::unit_closure(p, body)?;
    let (_, decl) = p.closure_of(cb)?;
    let ((mb, l), path) = roots.path_of(facts, q)?;
    if !path.is_empty() {
        return None;
    }
    let kind = p.body(mb)?.locals.get(l.index())?.kind;
    if !matches!(kind, weft_ir::LocalKind::Cap(_)) {
        return None;
    }
    let k = decl.captures.iter().position(|c| {
        c.mode == weft_ir::CaptureMode::Cap
            && c.source.proj.is_empty()
            && crate::factgen::alpha::owner_local(p, decl.maker, c.source.local)
                .is_ok_and(|o| o == (mb, l))
    })?;
    u32::try_from(k).ok()
}

/// The local handlers whose capability a closure of the program captures.
///
/// A run of such a closure can perform through the capability (plan stage
/// F16), so a node of the handled body that can run a function value runs
/// the clauses of the handler.
pub fn captured_handlers(p: &Program, tys: &weft_ir::TyTable) -> Vec<HandlerId> {
    // Each call node asks this, and most programs have no `Cap` capture. So
    // the common case is one fast pass over the closures.
    let cap = |c: &weft_ir::ClosureDecl| {
        c.captures
            .iter()
            .any(|x| x.mode == weft_ir::CaptureMode::Cap)
    };
    if p.handlers.is_empty() || !p.closures.iter().any(cap) {
        return Vec::new();
    }
    let mut out: Vec<HandlerId> = p
        .closures
        .iter()
        .enumerate()
        .flat_map(|(i, d)| {
            let c = weft_ir::ClosureId(u32::try_from(i).unwrap_or(u32::MAX));
            (0..d.captures.len())
                .filter_map(move |k| capture_handler(p, c, u32::try_from(k).unwrap_or(u32::MAX)))
        })
        .collect();
    // A handler that passes an operation on: the handler that serves it
    // runs the clause too (stage R0d).
    let more: Vec<HandlerId> = out.iter().flat_map(|&h| serving_all(p, tys, h).0).collect();
    out.extend(more);
    out.sort();
    out.dedup();
    out
}

/// The handler, the clause body and the mode (`multi`) of a continuation.
///
/// `place` of body `body` is a whole continuation local of a clause, or an
/// upvar local of one. `None` for another place (a continuation in the
/// environment of a closure).
pub fn kont_handler(p: &Program, body: BodyId, place: &Place) -> Option<(HandlerId, BodyId, bool)> {
    if !place.proj.is_empty() {
        return region_kont(p, body, place);
    }
    let (ob, ol) = crate::factgen::alpha::owner_local(p, body, place.local).ok()?;
    let b = p.body(ob)?;
    match (b.kind, b.kont) {
        (BodyKind::Clause(h, _), Some((k, multi))) if k == ol => Some((h, ob, multi)),
        _ => None,
    }
}

/// The handler, the clause body and the mode of the continuation that place
/// `e.i` of body `body` holds, if `e` is the environment local of a kont
/// region (plan stage R0z Z4, `weft_ir::CopyRegion::kont`): capture `i` of
/// the closure of the region is its `Kont` capture, and its source is the
/// continuation local of the clause that made the closure (the walk of the
/// region gives a value that this activation of the clause made, so the cell
/// holds the continuation of this activation).
fn region_kont(p: &Program, body: BodyId, place: &Place) -> Option<(HandlerId, BodyId, bool)> {
    let [weft_ir::Proj::Field(i)] = place.proj.as_slice() else {
        return None;
    };
    let b = p.body(body)?;
    let LocalKind::CopyEnv(c) = b.local_kind(place.local)? else {
        return None;
    };
    let r = p
        .regions
        .iter()
        .find(|r| r.body == body && r.env_local == Some(place.local))?;
    if r.closure != c || r.kont != Some(i.0) {
        return None;
    }
    let d = p.closures.get(c.index())?;
    let cap = d.captures.get(i.index())?;
    if cap.mode != weft_ir::CaptureMode::Kont {
        return None;
    }
    kont_handler(p, d.maker, &cap.source)
}

/// The clause body above body `b` through scope bodies only (plan stage R0z
/// Z5): `b` is a scope body, and its parent chain has only scope bodies up
/// to a clause body.
///
/// From plan stage R0z Z4 Part B also through handled bodies only: `b` is a
/// handled body of a record of [`weft_ir::ResumeHandle`], and its parent
/// chain has only handled bodies of records of that clause up to it. A chain
/// with scope bodies and handled bodies is not a chain here.
pub fn scope_chain_clause(p: &Program, b: BodyId) -> Option<BodyId> {
    let handled = matches!(p.body(b)?.kind, BodyKind::Handled(_));
    let mut at = b;
    let mut records: Vec<BodyId> = Vec::new();
    for _ in 0..=p.bodies.len() {
        let x = p.body(at)?;
        match (x.kind, x.parent) {
            (BodyKind::Scope(_), Some(up)) if !handled => at = up,
            (BodyKind::Handled(g), Some(up)) if handled => {
                records.push(p.resume_handle(g)?.clause);
                at = up;
            }
            (BodyKind::Clause(..), _) if at != b => {
                return records.iter().all(|&c| c == at).then_some(at);
            }
            _ => return None,
        }
    }
    None
}

/// The continuation of a `resume` that is a resume point of its clause.
///
/// The result is the handler, the clause body and the flag `multi` of the
/// continuation of a `resume` of `kont` in body `body` (plan stage R0z Z5):
/// a `resume` in the clause body itself, or in a scope body inside the
/// clause through scope bodies only ([`scope_resumes`] is true for the
/// outermost of these scope bodies).
pub fn resume_point(p: &Program, body: BodyId, kont: &Place) -> Option<(HandlerId, BodyId, bool)> {
    let (h, cb, multi) = kont_handler(p, body, kont)?;
    if cb == body {
        return Some((h, cb, multi));
    }
    let top = top_scope(p, body, cb)?;
    scope_resumes(p, top, cb).then_some((h, cb, multi))
}

/// A runtime resume node (plan stage R0z Z4b, [`weft_ir::ResumeRun`]).
///
/// The call of `sim.run` or `with_timeout` at the terminator of a block of
/// clause body [`RtResume::cb`] runs its block at the call, on this task, and
/// the block resumes the `once` continuation of the clause. So the call node
/// is a resume point of the clause: the rest of the handled body of
/// [`RtResume::h`] runs there. The block runs no other code that touches a
/// place outside its frame (`factgen::instantiate`, the rules of a resumer),
/// so the facts and the analysis do not apply its summary.
#[derive(Clone, Copy, Debug)]
pub struct RtResume<'a> {
    /// The handler of the clause.
    pub h: HandlerId,
    /// The clause body: the body of the call.
    pub cb: BodyId,
    /// The argument of the `resume` of the block: a constant.
    pub arg: &'a Operand,
}

/// The runtime resume node at the terminator of block `block` of body
/// `body` (plan stage R0z Z4b), if the program has one there.
pub fn runtime_resume(p: &Program, body: BodyId, block: BlockId) -> Option<RtResume<'_>> {
    let r = p.resume_run_at(body, block)?;
    let b = p.body(body)?;
    let BodyKind::Clause(h, _) = b.kind else {
        return None;
    };
    if b.kont.is_none_or(|(_, multi)| multi) {
        return None;
    }
    let d = p.closures.get(r.closure.index())?;
    let arg = p
        .body(d.body)?
        .blocks
        .iter()
        .filter(|x| !x.cleanup)
        .find_map(|x| match &x.term.kind {
            TermKind::Resume { arg, .. } => Some(arg),
            _ => None,
        })?;
    Some(RtResume { h, cb: body, arg })
}

/// True if terminator `t` of block `block` of body `body` is a resume point
/// in the body itself: a `Resume`, or a runtime resume node (plan stage R0z
/// Z4b, [`runtime_resume`]).
pub fn resume_term(p: &Program, body: BodyId, block: BlockId, t: &TermKind) -> bool {
    matches!(t, TermKind::Resume { .. }) || p.resume_run_at(body, block).is_some()
}

/// The scope body of clause `cb` whose site is `cb` and that is `b` or has
/// `b` inside it through scope bodies only.
fn top_scope(p: &Program, b: BodyId, cb: BodyId) -> Option<BodyId> {
    if scope_chain_clause(p, b) != Some(cb) {
        return None;
    }
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        let up = p.body(at)?.parent?;
        if up == cb {
            return Some(at);
        }
        at = up;
    }
    None
}

/// True if scope body `sb` has a resume point of clause `cb` (plan stage
/// R0z Z5).
///
/// The chain of scope bodies of `sb` reaches `cb` ([`scope_chain_clause`]),
/// and `sb` or a scope body inside it through scope bodies only has a
/// `Resume` of the continuation of `cb`. Each `Resume` of these scope bodies
/// must resume that continuation, and no other body inside `sb` (a closure,
/// a handled body, a clause) can resume it: else the test is false.
pub fn scope_resumes(p: &Program, sb: BodyId, cb: BodyId) -> bool {
    if scope_chain_clause(p, sb) != Some(cb) {
        return false;
    }
    let mut any = false;
    for (i, x) in p.bodies.iter().enumerate() {
        let id = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        if !inside(p, id, sb) {
            continue;
        }
        let chain = scope_chain_clause(p, id) == Some(cb);
        for blk in x.blocks.iter().filter(|blk| !blk.cleanup) {
            let TermKind::Resume { kont, .. } = &blk.term.kind else {
                continue;
            };
            let of_cb = kont_handler(p, id, kont).is_some_and(|k| k.1 == cb);
            match (chain, of_cb) {
                (true, true) => any = true,
                (false, false) => {}
                _ => return false,
            }
        }
    }
    any
}

/// The scope body of the `scope` terminator `t` of body `b` of clause
/// chain `cb` if [`scope_resumes`] is true for it: the terminator runs a
/// resume point of the clause (plan stage R0z Z5).
///
/// From plan stage R0z Z4 Part B also the handled body of a `handle`
/// terminator `t` whose handler has a record ([`weft_ir::ResumeHandle`]) if
/// [`scope_resumes`] is true for that handled body.
pub fn resume_scope(p: &Program, b: BodyId, t: &TermKind, cb: BodyId) -> Option<BodyId> {
    let sb = match t {
        TermKind::Scope { scope, .. } => p.scopes.get(scope.index())?.body,
        TermKind::Handle { handler, .. } => {
            p.resume_handle(*handler)?;
            p.handlers.get(handler.index())?.handled
        }
        _ => return None,
    };
    (p.body(sb)?.parent == Some(b) && scope_resumes(p, sb, cb)).then_some(sb)
}

/// The clause body of operation `op` of handler `h`.
pub fn clause_of(p: &Program, h: HandlerId, op: weft_ir::OpIdx) -> Option<BodyId> {
    p.handlers
        .get(h.index())?
        .clauses
        .iter()
        .find(|(o, _)| *o == op)
        .map(|(_, b)| *b)
}

/// True if clause body `cb` can end with no resume point: a path from its
/// entry reaches a `Return` with no `Resume` on the way (plan stage F15).
///
/// Such an end aborts to the handler of the clause: its value binds to the
/// destination of the `handle`, and the frames of the handled body unwind.
/// A clause that resumes on each path to its `Return` never aborts to its
/// handler, so a perform of its operation has no abort edge to the handler.
/// The test is on the blocks of the clause body: a `resume` in a body
/// inside the clause is not a resume point here (stage F16), so the clause
/// counts as one that can end with no resume point. From plan stage R0z Z5
/// a `scope` whose scope body has a resume point of the clause
/// ([`resume_scope`]) is a resume point here if its scope body does not
/// land ([`lands_in`]).
pub fn lands(p: &Program, cb: BodyId) -> bool {
    lands_in(p, cb, cb)
}

/// True if body `b_id` can end with no resume point of clause `cb`.
///
/// `b_id` is `cb` or a scope body of its chain. A path from its entry
/// reaches a `Return` with no resume point on the way. A `scope` whose
/// scope body has a resume point of `cb` ([`resume_scope`]) goes on only if
/// that body can end with no resume point (plan stage R0z Z5).
pub fn lands_in(p: &Program, b_id: BodyId, cb: BodyId) -> bool {
    let Some(b) = p.body(b_id) else {
        return true;
    };
    let mut seen = vec![false; b.blocks.len()];
    let mut work = vec![b.entry];
    while let Some(at) = work.pop() {
        match seen.get_mut(at.index()) {
            Some(s) if !*s => *s = true,
            _ => continue,
        }
        let Some(blk) = b.blocks.get(at.index()) else {
            continue;
        };
        if blk.cleanup {
            continue;
        }
        // A runtime resume node (plan stage R0z Z4b) is a resume point.
        if p.resume_run_at(b_id, at).is_some() {
            continue;
        }
        match blk.term.kind {
            TermKind::Return => return true,
            TermKind::Resume { .. } => {}
            ref t => match resume_scope(p, b_id, t, cb) {
                Some(sb) if !lands_in(p, sb, cb) => {}
                _ => work.extend(t.normal_successors()),
            },
        }
    }
    false
}

/// True if a clause of handler `h` can end with no resume point
/// ([`lands`]). With `op`, only the clause of that operation.
pub fn handler_lands(p: &Program, h: HandlerId, op: Option<weft_ir::OpIdx>) -> bool {
    let Some(hd) = p.handlers.get(h.index()) else {
        return true;
    };
    hd.clauses
        .iter()
        .filter(|(o, _)| op.is_none_or(|x| x == *o))
        .any(|&(_, c)| lands(p, c))
}

/// The handler `h`, or [`AlphaError::Later`] for a handler of a later
/// stage.
fn handler(p: &Program, h: HandlerId) -> Result<&weft_ir::HandlerDecl, AlphaError> {
    p.handlers
        .get(h.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no handler h{}", h.0)))
}

/// True if clause body `cb` can resume its continuation more than once.
///
/// The continuation is `multi`, and a path from the entry passes two
/// `Resume`s (also one `Resume` in a cycle), or a body inside the clause can
/// resume it (plan stage F16).
pub fn resumes_twice(p: &Program, cb: BodyId) -> bool {
    let Some(b) = p.body(cb) else {
        return false;
    };
    if !b.kont.is_some_and(|(_, multi)| multi) {
        return false;
    }
    // A body inside the clause (a closure, a handled body) can resume the
    // continuation of the clause: count it as twice.
    let inner = p.bodies.iter().enumerate().any(|(i, x)| {
        let id = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        id != cb
            && inside_or_made(p, id, cb)
            && x.blocks
                .iter()
                .any(|blk| !blk.cleanup && matches!(blk.term.kind, TermKind::Resume { .. }))
    });
    if inner {
        return true;
    }
    // A walk over (block, resumes passed, capped at 2).
    let mut seen = vec![[false; 3]; b.blocks.len()];
    let mut work = vec![(b.entry, 0usize)];
    while let Some((at, n)) = work.pop() {
        if n >= 2 {
            return true;
        }
        match seen.get_mut(at.index()).and_then(|s| s.get_mut(n)) {
            Some(s) if !*s => *s = true,
            _ => continue,
        }
        let Some(blk) = b.blocks.get(at.index()) else {
            continue;
        };
        if blk.cleanup {
            continue;
        }
        let n = if matches!(blk.term.kind, TermKind::Resume { .. }) {
            n + 1
        } else {
            n
        };
        work.extend(
            blk.term
                .kind
                .normal_successors()
                .into_iter()
                .map(|x| (x, n)),
        );
    }
    false
}

/// True if body `b` is body `root`, a body inside it, or a closure that a
/// body inside it makes (through the parents and the makers).
pub fn inside_or_made(p: &Program, b: BodyId, root: BodyId) -> bool {
    let mut at = Some(b);
    for _ in 0..=p.bodies.len() {
        let Some(x) = at else {
            return false;
        };
        if x == root {
            return true;
        }
        at = p.bodies.get(x.index()).and_then(|d| match d.kind {
            BodyKind::Closure(c) => p.closures.get(c.index()).map(|cd| cd.maker),
            _ => d.parent,
        });
    }
    false
}

/// The clause body that body `b` is in: `b` itself, or the clause that its
/// parents (or the makers of the closures on the way) reach first.
pub fn enclosing_clause(p: &Program, b: BodyId) -> Option<BodyId> {
    let mut at = Some(b);
    for _ in 0..=p.bodies.len() {
        let x = at?;
        let d = p.body(x)?;
        if matches!(d.kind, BodyKind::Clause(..)) {
            return Some(x);
        }
        at = match d.kind {
            BodyKind::Closure(c) => p.closures.get(c.index()).map(|cd| cd.maker),
            _ => d.parent,
        };
    }
    None
}

/// The clause body whose run has the locals of body `b`: the first clause on
/// the way up, with no closure body before it (a run of a closure has its
/// own locals).
fn frame_clause(p: &Program, b: BodyId) -> Option<BodyId> {
    let mut at = Some(b);
    for _ in 0..=p.bodies.len() {
        let x = at?;
        let d = p.body(x)?;
        match d.kind {
            BodyKind::Clause(..) => return Some(x),
            BodyKind::Closure(_) => return None,
            _ => at = d.parent,
        }
    }
    None
}

/// True if a closure that body `maker` makes can run at a node of body
/// `body` with the states of the analysis there (plan stage F16).
///
/// `maker` is in no clause, or `body` is in the same clause (the locals of
/// the clause have their values there). A closure that a clause gives to the
/// handled body (through `resume`, or a place of the site) runs where the
/// locals of the clause have no value in the states: not in scope.
pub fn runs_with_maker(p: &Program, maker: BodyId, body: BodyId) -> bool {
    enclosing_clause(p, maker).is_none_or(|c| inside_or_made(p, body, c))
}

/// True if a clause of handler `h` can resume more than once.
///
/// The clause is of a `multi` operation ([`resumes_twice`]): a node that
/// runs the clause runs the code after it again (the re-entry edges, plan
/// stage F16).
pub fn multi_twice(p: &Program, h: HandlerId) -> bool {
    p.handlers
        .get(h.index())
        .is_some_and(|d| d.multi && d.clauses.iter().any(|&(_, c)| resumes_twice(p, c)))
}

/// True if terminator `t` runs a clause of handler `h` that can resume more
/// than once.
///
/// The handler can ([`multi_twice`]), and for a perform, the clause of its
/// operation can ([`resumes_twice`]). The clause of a `once`
/// operation has a `once` continuation: it resumes the perform at most
/// once, also if another clause of the handler can resume more than once
/// (`performs_once_at`). A node that is not a perform (a call, a run of a
/// function value) can run each clause.
pub fn runs_twice_at(p: &Program, h: HandlerId, t: &TermKind) -> bool {
    multi_twice(p, h)
        && match t {
            TermKind::Perform { op, .. } => {
                clause_of(p, h, *op).is_none_or(|c| resumes_twice(p, c))
            }
            _ => true,
        }
}

/// The body `b`.
fn body_of(p: &Program, b: BodyId) -> Result<&weft_ir::Body, AlphaError> {
    p.body(b)
        .ok_or_else(|| AlphaError::BadPlace(format!("no body b{}", b.0)))
}

/// The state at the entry of the handled body of handler `h`: the state
/// `st` before the `handle`, and the capability. The value of the
/// capability local holds the root of the local (`docs/ir.md` 6.3).
///
/// # Errors
///
/// The errors of α.
pub fn handled_entry(cx: &mut Cx<'_>, st: &State, h: HandlerId) -> Result<State, AlphaError> {
    let p = cx.p;
    let hd = handler(p, h)?;
    let hb = hd.handled;
    let hbody = body_of(p, hb)?;
    let mut init = st.clone();
    for &(_, c) in &hbody.caps {
        let r = cx.roots.local(p, cx.tys, cx.facts, hb, c)?;
        let mut v = AbsVal::plain();
        v.caps.insert(r);
        init.write((hb, c), &[], Tree::leaf(v));
    }
    Ok(init)
}

/// What the run of a `handle` gives ([`handle_run`]).
#[derive(Clone, Debug)]
pub struct HandleOut {
    /// The states of the handled body.
    pub states: States,
    /// The join of the states at the `Return` of the handled body, after its
    /// statements: the state at the `Exit` node.
    pub exit: Option<State>,
    /// The state after the `handle`, before its destination gets the value:
    /// the end of the handled body, the code of the clauses after their
    /// resume points, and the clauses that end with no `resume`. It has no
    /// local of the handled body or of a clause.
    pub after: State,
    /// The join of the states where an abort leaves the `handle` for a
    /// handler outside it (or for the caller), with the locals of `after`.
    pub unwind: Option<State>,
    /// The value of the `handle`.
    pub value: Tree,
    /// The join of the states where a clause ended with no `resume` (the
    /// state at the `Landing` node), with no local of a clause.
    pub landing: Option<State>,
    /// The re-entries of a `multi` handler (plan stage F16): the body and
    /// the block of each node of the handled body (or of a handled body
    /// inside it) that runs a clause that can resume more than once, the
    /// state before its `Copy` node, and the values that the later
    /// `resume`s give to a perform.
    pub reentries: Vec<(BodyId, BlockId, State, Tree)>,
    /// The handled body stops at a resume point of a clause on each path
    /// (plan stage R0z Z4 Part B): the `handle` has no normal successor in
    /// this run of the clause up to its resume points.
    pub no_normal: bool,
    /// The number of the clauses that can wait at a `resume` when another
    /// run of a clause ends the `handle` with no `resume`: their code after
    /// the `resume` runs then.
    pub waiting: usize,
}

/// The run of a `handle` of handler `h` in body `body`, from the state `st`
/// before it (see the module text).
///
/// # Errors
///
/// The errors of the transfer functions, and [`AlphaError::Later`] for a
/// handler of a later stage.
pub fn handle_run(
    cx: &mut Cx<'_>,
    _body: BodyId,
    st: &State,
    h: HandlerId,
) -> Result<HandleOut, AlphaError> {
    let p = cx.p;
    let hd = handler(p, h)?;
    let hb = hd.handled;
    let hbody = body_of(p, hb)?;
    let init = handled_entry(cx, st, h)?;
    let clauses: Vec<BodyId> = hd.clauses.iter().map(|(_, c)| *c).collect();
    let multi = multi_twice(p, h);
    // A `multi` resume runs the code after a node that runs a clause again,
    // from the copy of the frames of the handled body at that node (plan
    // stage F16): the runs of the handled body go on until the states at
    // these re-entries do not change. A node in a handled body inside `hb`
    // gets its re-entry state through `Handlers::extra` (the `handle` of
    // that body adds it to its seeds).
    let mut again: BTreeMap<BlockId, State> = BTreeMap::new();
    let mut round = 0usize;
    loop {
        let mut seeds = vec![(hbody.entry, init.clone())];
        seeds.extend(again.iter().map(|(b, s)| (*b, s.clone())));
        seeds.extend(cx.hx.extra.get(&hb).into_iter().flatten().cloned());
        let r = run_handled(cx, (h, hb, &clauses), st, seeds)?;
        if !multi || r.again.is_empty() {
            return Ok(finish_handle(cx, h, hb, r, Vec::new()));
        }
        if r.nested {
            // No re-entry of a node in a clause or a closure inside the
            // handled body: the program is in scope only if the `ir`
            // pipeline rejects it (stage R0g).
            note_pending(crate::factgen::Unsupported {
                group: crate::irbuild::scope::Group::D,
                reason: "a `multi` resume of a node in a clause or a closure inside the handled body (stage F16)"
                    .to_string(),
            });
            return Ok(finish_handle(cx, h, hb, r, Vec::new()));
        }
        // The state where a later `resume` starts the rest of the handled
        // body: the locals of the site as at that `resume`, the locals of
        // the handled body as at the node (their copies).
        let mut back: Option<State> = None;
        let mut values = Tree::none();
        for (v, s) in &r.again {
            values.join(v);
            let mut s = s.clone();
            s.remove_bodies(&|b| clauses.iter().any(|&c| inside(p, b, c)));
            match &mut back {
                Some(x) => {
                    x.join(&s);
                }
                None => back = Some(s),
            }
        }
        let back = back.unwrap_or_default();
        let mut changed = false;
        let mut out: Vec<(BodyId, BlockId, State, Tree)> = Vec::new();
        for re in &r.reentries {
            let mut s = back.with_bodies_of(&re.state, &|b| inside(p, b, hb));
            s.join_heap(&re.state);
            if let Some(dest) = &re.dest {
                if let Some((k, path)) = transfer::move_path(p, re.body, dest)? {
                    let mut v = s.value(k, &path);
                    v.join(&values);
                    transfer::bind_result(cx, re.body, &mut s, &[], dest, v)?;
                }
            }
            out.push((re.body, re.block, s.clone(), values.clone()));
            if re.body == hb {
                changed |= join_seed(&mut again, re.next, &s);
            } else if spliced_into(p, re.body, hb) {
                let seeds = cx.hx.extra.entry(re.body).or_default();
                changed |= join_seed_list(seeds, re.next, &s);
            } else {
                // A node in a clause inside the handled body (C8, stage
                // R0k-c2): the normal edge of the node joins the values of
                // the locals outside the handled body at the later
                // `resume` and the heap (`super::edges`), in each run of
                // the clause.
                changed |= join_row(cx, (re.body, re.block), hb, &s);
            }
        }
        if !changed {
            return Ok(finish_handle(cx, h, hb, r, out));
        }
        round += 1;
        if round > MULTI_ROUNDS {
            return Err(AlphaError::Later(
                "a `multi` handled body whose re-runs do not end (stage F16)",
            ));
        }
    }
}

/// Joins the state `s` into the re-entry join of node `at` of a clause
/// inside handled body `hb` (`Handlers::row_join`). Returns true if it
/// changed.
fn join_row(cx: &mut Cx<'_>, at: (BodyId, BlockId), hb: BodyId, s: &State) -> bool {
    if let Some((have, _)) = cx.hx.row_join.get_mut(&at) {
        return have.join(s);
    }
    cx.hx.row_join.insert(at, (s.clone(), hb));
    true
}

/// Joins the state `s` into the seed of block `b` in `seeds`. Returns true
/// if the seed changed.
fn join_seed(seeds: &mut BTreeMap<BlockId, State>, b: BlockId, s: &State) -> bool {
    join_into(seeds, b, s)
}

/// Joins the state `s` into the state of `b` in `seeds`. Returns true if the
/// state changed.
fn join_into<K: Ord>(seeds: &mut BTreeMap<K, State>, b: K, s: &State) -> bool {
    if let Some(have) = seeds.get_mut(&b) {
        return have.join(s);
    }
    seeds.insert(b, s.clone());
    true
}

/// Joins the state `s` into the seed of block `b` in the list `seeds`.
/// Returns true if the seed changed.
pub fn join_seed_list(seeds: &mut Vec<(BlockId, State)>, b: BlockId, s: &State) -> bool {
    if let Some((_, have)) = seeds.iter_mut().find(|(x, _)| *x == b) {
        return have.join(s);
    }
    seeds.push((b, s.clone()));
    true
}

/// What one run of a handled body and of the code of its clauses after
/// their resume points gives ([`run_handled`]).
struct HandledRun {
    /// The states of the handled body.
    states: States,
    /// The state at the `Exit` node.
    exit: Option<State>,
    /// For each clause: the state where its code after a resume point can
    /// start ([`Info::enter`]).
    enter: BTreeMap<BodyId, State>,
    /// The state after the `handle` (see [`HandleOut::after`]), with the
    /// locals of the handled body and of the clauses.
    after: State,
    /// See [`HandleOut::unwind`], with the same locals as `after`.
    unwind: Option<State>,
    /// The value of the handled body.
    body_value: Tree,
    /// What a `resume` gives back.
    resumed: Tree,
    /// See [`Info::landed`].
    landed: BTreeMap<BodyId, Tree>,
    /// The values of the clauses after a `resume`.
    clause_values: Tree,
    /// The record of the run of the handled body.
    open: Open,
    /// The `resume`s of the code of the clauses after their first resume
    /// point: their values and the states before them.
    again: Vec<(Tree, State)>,
    /// The nodes of the handled body that run a clause that can resume
    /// more than once.
    reentries: Vec<Reentry>,
    /// Such a node is in a body inside the handled body.
    nested: bool,
    /// The run stopped at resume points of a clause on each path (plan stage
    /// R0z Z4 Part B, [`HandleOut::no_normal`]).
    stopped: bool,
    /// See [`HandleOut::waiting`].
    waiting: usize,
}

/// The handled body of handler `h`.
fn handled_of(p: &Program, h: HandlerId) -> Option<BodyId> {
    p.handlers.get(h.index()).map(|d| d.handled)
}

/// The clause body around the body `b` of a resume point (or `b`).
fn clause_around(p: &Program, b: BodyId) -> BodyId {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        match p.body(at).map(|x| (x.kind, x.parent)) {
            Some((BodyKind::Scope(_) | BodyKind::Handled(_), Some(up))) => at = up,
            _ => break,
        }
    }
    at
}

/// True if the callee of the call `t` performs the effect of handler `h` one
/// time at most, and runs no function value.
fn performs_once(cx: &Cx<'_>, t: &TermKind, h: HandlerId) -> bool {
    own_performs(cx, t, h).is_some_and(|(s, e)| s.perform_once.contains(e))
}

/// The summary of the callee of the call `t` and the effect of handler `h`,
/// if the callee runs no function value: then the summary counts each
/// perform of the effect at the call.
fn own_performs<'a>(
    cx: &'a Cx<'_>,
    t: &TermKind,
    h: HandlerId,
) -> Option<(&'a super::summary::Summary, &'a str)> {
    let TermKind::Call {
        callee: weft_ir::Callee::Fn(g, _),
        ..
    } = t
    else {
        return None;
    };
    let d = cx.p.handlers.get(h.index())?;
    let e = cx.tys.effects().get(d.effect.index())?;
    let s = cx.sums.get(*g).ok()?;
    s.runs.is_empty().then_some((s, e.identity.as_str()))
}

/// Notes the run of clause `cb` of handler `h` at the call `t` at block
/// `block` of body `body` ([`Runs`]).
fn note_call_run(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    t: &TermKind,
    (h, cb): (HandlerId, BodyId),
) {
    let once = performs_once(cx, t, h) && handled_of(cx.p, h) == Some(body);
    if let Some(o) = cx.hx.open_mut(h) {
        if once {
            o.calls.insert((block, cb));
        } else {
            o.many.insert(cb);
        }
    }
}

/// True if the callee of the call `t` can perform operation `b` after
/// operation `a`, each with its handler (`Summary::perform_order`).
fn performs_after(
    cx: &Cx<'_>,
    t: &TermKind,
    (ha, a): (HandlerId, weft_ir::OpIdx),
    (hb, b): (HandlerId, weft_ir::OpIdx),
) -> bool {
    if ha != hb {
        return true;
    }
    own_performs(cx, t, ha).is_none_or(|(s, e)| {
        !s.perform_once.contains(e)
            && s.perform_order
                .get(e)
                .is_none_or(|o| o.lead.contains(&a.0) && o.follow.contains(&b.0))
    })
}

/// The runs of the clauses of the handlers `hs` at the call `t` at block
/// `block` of body `body`, from the state `start` ([`run_clause`]), with the
/// values `gv` that the call gives. `ops` holds the operations that the call
/// can perform.
///
/// The callee can perform more than one operation. So a clause can start in
/// the state after another clause: a fixpoint.
///
/// # Errors
///
/// The errors of [`run_clause`], and [`AlphaError::Later`] if the runs do not
/// reach a fixpoint.
fn clause_runs(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    t: &TermKind,
    (hs, ops): (&[HandlerId], Option<&crate::factgen::frames::RowOps>),
    (start, gv): (&State, &Given),
) -> Result<Vec<(HandlerId, weft_ir::OpIdx, ClauseOut)>, AlphaError> {
    let p = cx.p;
    let mut clauses: Vec<(HandlerId, weft_ir::OpIdx, BodyId)> = Vec::new();
    for &h in hs {
        handler(p, h)?;
        for (op, cb) in call_op_clauses(p, cx.tys, h, ops) {
            note_call_run(cx, (body, block), t, (h, cb));
            clauses.push((h, op, cb));
        }
    }
    let mut from: Vec<State> = vec![start.clone(); clauses.len()];
    let mut outs: Vec<Option<ClauseOut>> = vec![None; clauses.len()];
    let mut rounds = Rounds::<usize>::default();
    for _ in 0..Rounds::<usize>::MOST {
        rounds.next();
        for ((&(h, _, cb), s), out) in clauses.iter().zip(&from).zip(&mut outs) {
            if out.is_none() {
                let vals = gv.values(cx, cb)?;
                let s0 = gv.state(s);
                let frame = gv.frame.map(|f| (f, body));
                *out = Some(run_clause(cx, h, cb, (&s0, frame), &vals)?);
            }
        }
        let mut again: Vec<usize> = Vec::new();
        for (i, s) in from.iter_mut().enumerate() {
            let Some(&(h, op, _)) = clauses.get(i) else {
                continue;
            };
            let mut grew = false;
            for (&(g, o, _), out) in clauses.iter().zip(&outs) {
                let after = out.as_ref().and_then(|x| x.after.as_ref());
                if let (Some(a), true) = (after, performs_after(cx, t, (g, o), (h, op))) {
                    let to = (&mut *cx.facts, &*cx.roots);
                    grew |= rounds.join(to, i, s, &mut |s| s.join(a));
                }
            }
            if grew {
                again.push(i);
            }
        }
        if again.is_empty() {
            return Ok(clauses
                .into_iter()
                .zip(outs)
                .filter_map(|((h, op, _), out)| Some((h, op, out?)))
                .collect());
        }
        for i in again {
            if let Some(out) = outs.get_mut(i) {
                *out = None;
            }
        }
    }
    Err(AlphaError::Later(
        "the runs of the clauses at a call that do not reach a fixpoint (stage F17)",
    ))
}

/// How many times the clauses of a handler can run in one run of its handled
/// body.
struct Runs {
    /// The clauses that can run more than one time: one node can run the
    /// clause more than one time (`Open::many`, a node in a cycle, a `multi`
    /// continuation), or two nodes run it.
    many: BTreeSet<BodyId>,
    /// All clauses together run at most one time.
    one: bool,
}

impl Runs {
    /// The runs of the clauses `clauses` of handler `h` in the run `open` of
    /// its handled body `hb`.
    fn new(p: &Program, hb: &weft_ir::Body, h: HandlerId, clauses: &[BodyId], open: &Open) -> Self {
        let multi = multi_twice(p, h);
        let mut at: BTreeSet<(BlockId, BodyId)> = open.calls.clone();
        for (i, b) in hb.blocks.iter().enumerate() {
            let TermKind::Perform {
                cap: weft_ir::CapOperand::Local(cap),
                op,
                ..
            } = &b.term.kind
            else {
                continue;
            };
            let served = handled_of(p, h)
                .and_then(|hb| cap_handler(p, hb, cap))
                .map(|g| serving_path(p, g, *op));
            if let (Some(Served::Local(g)), Ok(i)) = (served, u32::try_from(i)) {
                if g == h {
                    at.extend(clause_of(p, h, *op).map(|c| (BlockId(i), c)));
                }
            }
        }
        let cyclic = crate::factgen::frames::cyclic(hb);
        let many: BTreeSet<BodyId> = clauses
            .iter()
            .copied()
            .filter(|c| {
                let mut nodes = at.iter().filter(|(_, x)| x == c);
                let first = nodes.next();
                multi
                    || open.many.contains(c)
                    || nodes.next().is_some()
                    || first.is_some_and(|(b, _)| cyclic.contains(b))
            })
            .collect();
        let blocks: BTreeSet<BlockId> = at.iter().map(|&(b, _)| b).collect();
        Self {
            one: many.is_empty() && blocks.len() < 2,
            many,
        }
    }

    /// True if a run of clause `a` and another run of clause `b` can be in
    /// one run of the handled body.
    fn both(&self, a: BodyId, b: BodyId) -> bool {
        !self.one && (a != b || self.many.contains(&b))
    }
}

/// The code of the clauses of a handler after their resume points
/// ([`run_handled`]).
struct PostCode<'a> {
    /// The handler.
    h: HandlerId,
    /// Its clauses.
    clauses: &'a [BodyId],
    /// The state at each resume point (`Open::resumes`).
    resumes: &'a [(BodyId, BlockId, State)],
    /// See [`Info::landed`].
    landed: &'a BTreeMap<BodyId, Tree>,
    /// The value of the handled body.
    body_value: &'a Tree,
    /// The bodies of the clauses.
    frame: InsideAny<'a>,
    /// True if the code of the second clause can run after the code of the
    /// first one.
    feeds: &'a dyn Fn(BodyId, BodyId) -> bool,
}

/// The runs of a [`PostCode`].
#[derive(Default)]
struct PostRun {
    /// See [`Info::enter`].
    enter: BTreeMap<BodyId, State>,
    /// See [`Info::resumed`].
    resumed: Tree,
    /// The values of the clauses after a `resume`.
    values: Tree,
    /// The state at each end of a clause after a `resume`.
    post: Vec<(BodyId, State)>,
    /// The states where an abort leaves the code of a clause after a
    /// `resume`.
    unwinds: Vec<State>,
    /// See [`HandledRun::again`].
    again: Vec<(Tree, State)>,
    /// The clauses whose state in `enter` got the state after a clause.
    grown: BTreeSet<BodyId>,
}

impl PostCode<'_> {
    /// Runs the code of each clause but `skip` one time, from the states and
    /// the values of `run`.
    ///
    /// # Errors
    ///
    /// The errors of the transfer functions.
    fn round(
        &self,
        cx: &mut Cx<'_>,
        run: &mut PostRun,
        skip: Option<BodyId>,
    ) -> Result<(), AlphaError> {
        let p = cx.p;
        run.post.clear();
        run.unwinds.clear();
        run.values = Tree::none();
        cx.hx.open.push(Open::new(self.h));
        let mut each = || -> Result<(), AlphaError> {
            let gives = (&run.resumed, self.landed);
            for (rbody, seeds) in post_seeds(cx, self.resumes, &run.enter, gives)? {
                if Some(clause_around(p, rbody)) == skip {
                    continue;
                }
                let (cb, returns) = post_run(cx, rbody, seeds, &mut run.unwinds)?;
                let ret = body_of(p, cb)?.ret;
                for s in returns {
                    let v = s.value((cb, ret), &[]);
                    check_kont_escape(cx, (self.h, cb), &s, Some(&v), None);
                    run.values.join(&v);
                    run.post.push((cb, s));
                }
            }
            Ok(())
        };
        let r = each();
        let rec = cx.hx.open.pop();
        r?;
        run.again = rec.map(|o| o.again).unwrap_or_default();
        Ok(())
    }

    /// The runs of the code of each clause but `skip` from the states
    /// `first`, until the states and the values do not change.
    ///
    /// # Errors
    ///
    /// The errors of [`Self::round`], and [`AlphaError::Later`] if the runs do
    /// not reach a fixpoint (E-POST-ROUNDS of the review of group D): the
    /// analysis does not know them.
    fn fixpoint(
        &self,
        cx: &mut Cx<'_>,
        first: &BTreeMap<BodyId, State>,
        skip: Option<BodyId>,
    ) -> Result<PostRun, AlphaError> {
        let mut run = PostRun {
            enter: first.clone(),
            resumed: self.body_value.clone(),
            ..PostRun::default()
        };
        let mut rounds = Rounds::<BodyId>::default();
        for _ in 0..Rounds::<BodyId>::MOST {
            rounds.next();
            self.round(cx, &mut run, skip)?;
            let mut resumed = self.body_value.clone();
            resumed.join(&run.values);
            if rounds.wide() {
                // A clause can put the result of `resume` into its value.
                resumed.join(&run.resumed);
                resumed.limit_depth(super::widen::DEPTH_MAX);
            }
            let mut stable = resumed == run.resumed;
            for (from, s) in &run.post {
                let mut s = s.clone();
                s.remove_bodies(&|b| self.frame.test(b));
                for &c in self.clauses.iter().filter(|&&c| (self.feeds)(*from, c)) {
                    let grew = match run.enter.get_mut(&c) {
                        Some(have) => {
                            let to = (&mut *cx.facts, &*cx.roots);
                            rounds.join(to, c, have, &mut |have| have.join(&s))
                        }
                        None => join_into(&mut run.enter, c, &s),
                    };
                    if grew {
                        run.grown.insert(c);
                        stable = false;
                    }
                }
            }
            if stable {
                return Ok(run);
            }
            run.resumed = resumed;
        }
        Err(AlphaError::Later(
            "the values of the clauses of a handler that do not reach a fixpoint (stage F17)",
        ))
    }
}

/// One run of the handled body `hb` of handler `h` from the states `seeds`
/// (the entry, and the re-entries of a `multi` handler), then the code of
/// each clause after its resume points. `st` is the state before the
/// `handle`.
///
/// # Errors
///
/// The errors of the transfer functions.
fn run_handled(
    cx: &mut Cx<'_>,
    (h, hb, clauses): (HandlerId, BodyId, &[BodyId]),
    st: &State,
    seeds: Vec<(BlockId, State)>,
) -> Result<HandledRun, AlphaError> {
    let p = cx.p;
    let hbody = body_of(p, hb)?;
    // The code of a clause before its resume points (plan stage R0z Z4 Part
    // B): a handled body with a record whose chain reaches the clause stops
    // at its `Resume`s, and the clause gets their states
    // (`Handlers::pre_resumes`), as for a scope body of Z5.
    let stop = p.resume_handle(h).is_some()
        && cx
            .hx
            .pre_stop
            .last()
            .is_some_and(|&c| scope_resumes(p, hb, c));
    let mode = Mode {
        all: false,
        stop_at_resume: stop,
    };
    cx.hx.open.push(Open::new(h));
    let run = run_from(cx, hb, seeds, mode);
    let open = cx.hx.open.pop();
    let (states, ends) = run?;
    if stop {
        for (rb, s) in &ends.resumes {
            cx.hx.pre_resumes.push((hb, *rb, s.clone()));
        }
    }
    let stopped = stop && ends.returns.is_empty() && !ends.resumes.is_empty();
    let mut open = open.ok_or_else(|| AlphaError::BadPlace("no open handler".to_string()))?;
    let mut exit: Option<State> = None;
    for s in ends.returns.values() {
        match &mut exit {
            Some(e) => {
                e.join(s);
            }
            None => exit = Some(s.clone()),
        }
    }
    let body_value = exit
        .as_ref()
        .map_or_else(Tree::none, |e| e.value((hb, hbody.ret), &[]));
    // The code of each clause after its resume points: a `resume` gives back
    // the value of the handled body, or the value of a clause that resumed
    // (a nested run of a clause). A later `resume` there (a `multi`
    // continuation) goes to the record of the handler.
    //
    // The code after a `resume` runs when the handled body ends, or when
    // another clause ends the `handle` with no `resume`. It also runs after
    // the same code of another run, which can store a value in a local of
    // the site. So its state is the join of all of these, a fixpoint.
    //
    // A clause that runs at most one time does not get its own states, and a
    // clause with no run waits at no `resume`.
    let runs = Runs::new(p, hbody, h, clauses, &open);
    let resumed_in: BTreeSet<BodyId> = open
        .resumes
        .iter()
        .map(|&(c, ..)| clause_around(p, c))
        .collect();
    let feeds = |from: BodyId, to: BodyId| resumed_in.contains(&to) && runs.both(from, to);
    let mut enter: BTreeMap<BodyId, State> = BTreeMap::new();
    let mut waiting = 0;
    for &c in clauses {
        if let Some(ex) = &exit {
            enter.insert(c, ex.clone());
        }
        let mut waits = false;
        for (_, l) in open.landings.iter().filter(|(d, _)| feeds(**d, c)) {
            join_into(&mut enter, c, l);
            waits = true;
        }
        waiting += usize::from(waits);
    }
    // The code after a `resume` gets the value of a clause that ends the
    // `handle`.
    let mut landed: BTreeMap<BodyId, Tree> = BTreeMap::new();
    for &c in clauses {
        for (_, v) in open.landing_values.iter().filter(|(d, _)| feeds(**d, c)) {
            landed.entry(c).or_insert_with(Tree::none).join(v);
        }
    }
    let code = PostCode {
        h,
        clauses,
        resumes: &open.resumes,
        landed: &landed,
        body_value: &body_value,
        frame: InsideAny::new(p, clauses.to_vec()),
        feeds: &feeds,
    };
    let mut run = PostRun {
        enter,
        resumed: body_value.clone(),
        ..PostRun::default()
    };
    if !open.resumes.is_empty() {
        let first = run.enter.clone();
        run = code.fixpoint(cx, &first, None)?;
        // The states of other clauses can come from the code of clause `c`
        // itself. A clause that runs one time does not get these: its state
        // comes from the runs of the other clauses only.
        let own: Vec<BodyId> = resumed_in
            .iter()
            .copied()
            .filter(|&c| resumed_in.len() > 1 && !feeds(c, c) && run.grown.contains(&c))
            .collect();
        for &c in &own {
            let others = code.fixpoint(cx, &first, Some(c))?;
            if let Some(s) = others.enter.get(&c) {
                run.enter.insert(c, s.clone());
            }
        }
        if !own.is_empty() {
            code.round(cx, &mut run, None)?;
        }
    }
    let PostRun {
        enter,
        resumed,
        values: clause_values,
        post,
        unwinds,
        again,
        ..
    } = run;
    let mut unwind: Option<State> = None;
    for s in ends.unwinds.values().chain(&unwinds) {
        match &mut unwind {
            Some(u) => {
                u.join(s);
            }
            None => unwind = Some(s.clone()),
        }
    }
    let mut after: Option<State> = exit.clone();
    for s in post.iter().map(|(_, s)| s).chain(open.landings.values()) {
        match &mut after {
            Some(a) => {
                a.join(s);
            }
            None => after = Some(s.clone()),
        }
    }
    let after = after.unwrap_or_else(|| st.clone());
    let reentries = std::mem::take(&mut open.reentries);
    let nested = open.nested;
    Ok(HandledRun {
        states,
        exit,
        enter,
        after,
        unwind,
        body_value,
        resumed,
        landed,
        clause_values,
        open,
        again,
        reentries,
        nested,
        stopped,
        waiting,
    })
}

/// The end of the run of a `handle` of handler `h` with handled body `hb`
/// ([`handle_run`]): the state after it, its value, and what the handler
/// keeps ([`Info`]). `reentries` are the re-entries of a `multi` handler:
/// the body and the block of each node, the state before its `Copy` node
/// and the values of the later `resume`s. A closure that takes the
/// capability of the handler out of the `handle` is an escape (W0313,
/// [`Escape`]).
fn finish_handle(
    cx: &mut Cx<'_>,
    h: HandlerId,
    hb: BodyId,
    r: HandledRun,
    reentries: Vec<(BodyId, BlockId, State, Tree)>,
) -> HandleOut {
    let p = cx.p;
    let clauses: Vec<BodyId> = p
        .handlers
        .get(h.index())
        .map(|d| d.clauses.iter().map(|(_, c)| *c).collect())
        .unwrap_or_default();
    for &cb in &clauses {
        for s in std::iter::once(&r.after).chain(&r.unwind) {
            cx.hx.waiting.note_values(p, cb, s);
        }
    }
    let mut landing: Option<State> = None;
    for s in r.open.landings.values() {
        match &mut landing {
            Some(l) => {
                l.join(s);
            }
            None => landing = Some(s.clone()),
        }
    }
    let mut roots = clauses;
    roots.push(hb);
    let frame = InsideAny::new(p, roots);
    // A closure that the handled body makes keeps the values of the locals
    // that it captures (`Kept`, `ByRef`): it can run after the `handle`.
    let captured = captured_locals(p, hb);
    let finish = |mut s: State| {
        let kept: Vec<(super::Key, Tree)> = captured
            .iter()
            .filter_map(|&k| s.tree(k).map(|t| (k, t.clone())))
            .collect();
        s.remove_bodies(&|b| frame.test(b));
        for (k, t) in kept {
            s.keep_value(k, t);
        }
        s
    };
    let after = finish(r.after);
    let unwind = r.unwind.map(finish);
    let mut value = r.body_value;
    value.join(&r.clause_values);
    for v in r.open.landing_values.values() {
        value.join(v);
    }
    // A closure that captures the capability of the handler and leaves the
    // `handle` (in its value, in a local of the site or in a heap slot)
    // takes the capability out of its handler: W0313 of stage F17.
    // The states where the handled body ends: its exit and the landing of
    // a clause that ends with no `resume`. The code of a clause after its
    // `resume` (`Post`) sees the locals of the site with their values at the
    // resume point too, so its states are not used here: a closure that a
    // clause puts into a place of the site after `resume` and that runs
    // later is a run outside its handler (`transfer::check_cap_apps`).
    let ends: Vec<&State> = r.exit.iter().chain(landing.iter()).collect();
    let site = |k: &super::Key| !frame.test(k.0);
    // The closure can perform through the capture (`performs_cap`). The IR
    // gives a closure of the handled body each capability in scope, so a
    // closure that holds it for nothing does not count.
    let sums = cx.sums;
    let own = |f: &super::FnVal| performs_cap(p, sums, h, f, &ends);
    let local = ends
        .iter()
        .flat_map(|s| s.trees())
        .filter(|(k, _)| site(k))
        .find(|(_, t)| t.flat().fns.iter().any(own))
        .map(|(k, _)| {
            p.body(k.0)
                .and_then(|b| b.local(k.1))
                .and_then(|d| d.name.clone())
        });
    // An abort from the handled body to a local handler `g` outside the
    // handler leaves the locals outside the handled body of `g` with their
    // values at the abort: a closure there leaves the handler too (stage
    // R0g; the old lowering checks these abort paths, `check_local_keeps`).
    let local = local.or_else(|| {
        r.open.past.iter().find_map(|(s, g)| {
            let gb = p.handlers.get(g.index()).map(|d| d.handled)?;
            s.trees()
                .filter(|(k, _)| !frame.test(k.0) && !inside_or_made(p, k.0, gb))
                .find(|(_, t)| t.flat().fns.iter().any(own))
                .map(|(k, _)| {
                    p.body(k.0)
                        .and_then(|b| b.local(k.1))
                        .and_then(|d| d.name.clone())
                })
        })
    });
    // The carriers in their order: the value of the `handle`, a local, a
    // heap slot. The decision is verified (`weft_verified::eff_escape`, L5
    // part 2: rule d of the effects checker).
    let carriers = vec![
        value.flat().fns.iter().any(own),
        local.is_some(),
        ends.iter()
            .any(|s| s.behind_fns().values().any(|fs| fs.iter().any(own))),
    ];
    let how = match weft_verified::eff_escape::first_escape(&carriers) {
        Some(0) => Some(Escape::Value),
        Some(1) => Some(local.flatten().map_or(Escape::Stored, Escape::Local)),
        Some(_) => Some(Escape::Stored),
        None => None,
    };
    // The check gives W0313 (`crate::factgen::checks::cap_escapes`).
    if let Some(how) = how {
        let e = (h, how);
        if !cx.hx.escapes.iter().any(|x| Escape::same_report(x, &e)) {
            cx.hx.escapes.push(e);
        }
    }
    let info = cx.hx.info.entry(h).or_default();
    for (&c, s) in &r.enter {
        join_into(&mut info.enter, c, s);
    }
    info.resumed.join(&r.resumed);
    for (&c, v) in &r.landed {
        info.landed.entry(c).or_insert_with(Tree::none).join(v);
    }
    HandleOut {
        states: r.states,
        exit: r.exit,
        after,
        unwind,
        value,
        landing,
        reentries,
        no_normal: r.stopped,
        waiting: r.waiting,
    }
}

impl Open {
    /// The record of a run of the handled body of handler `h`.
    const fn new(h: HandlerId) -> Self {
        Self {
            handler: h,
            resumes: Vec::new(),
            landings: BTreeMap::new(),
            calls: BTreeSet::new(),
            many: BTreeSet::new(),
            landing_values: BTreeMap::new(),
            reentries: Vec::new(),
            nested: false,
            again: Vec::new(),
            past: Vec::new(),
        }
    }
}

thread_local! {
    /// The handlers whose capability a closure takes to a run node that does
    /// not run the clause of the handler, where the analysis of that node
    /// found no escape (stage R0g): `crate::factgen::emit` needs a W0313 of
    /// each handler (or a W0314 with the flag: the run can be on another
    /// task).
    static PENDING: std::cell::RefCell<Vec<(HandlerId, bool, bool)>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// The emit of the body whose notes [`NoteLog`] gives to it: a body has
/// no full facts if the emit of its component notes a construct
/// (`crate::factgen::components_split`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Noted {
    /// A construct with no full facts ([`note_pending`]): its reason.
    Construct(String),
    /// A run outside a handler ([`note_pending_escape`]), and true if the
    /// perform is in a copy of the fact generator ([`in_copy`]).
    Escape(HandlerId, bool),
    /// A `resume` of a captured continuation ([`note_kont`]), with the
    /// construct. Its reason is [`KONT_CAPTURED`].
    Kont(KontSrc),
}

/// The construct of a note of [`KONT_CAPTURED`] ([`note_kont`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KontSrc {
    /// A `Resume` with no resume point in this body.
    Resume(BodyId),
    /// A run of this closure, which has a `Kont` capture.
    Run(weft_ir::ClosureId),
}

/// Notes [`KONT_CAPTURED`] for construct `src`, as [`note_pending`] does.
/// The log of a [`NoteLog`] keeps the construct
/// (`crate::factgen::components_split` reads it: rule R-LATE).
pub fn note_kont(src: KontSrc) {
    log_note(Noted::Kont(src));
    restore_pending(crate::factgen::Unsupported {
        group: crate::irbuild::scope::Group::D,
        reason: KONT_CAPTURED.to_string(),
    });
}

/// The notes of a [`NoteLog`]: each note with the entry body of the emit
/// that made it (`None`: no emit ran).
pub type LoggedNotes = Vec<(Option<usize>, Noted)>;

thread_local! {
    /// The entry body (its index in `Analysis::bodies`) of the emit that
    /// runs now (`crate::factgen::emit_parts`), if one runs.
    static EMITTING: std::cell::Cell<Option<usize>> = const { std::cell::Cell::new(None) };
    /// The notes of [`note_pending`] and [`note_pending_escape`] with the
    /// body of the emit that made them (`None`: no emit ran), while a
    /// [`NoteLog`] is live.
    static NOTE_LOG: std::cell::RefCell<Option<LoggedNotes>> =
        const { std::cell::RefCell::new(None) };
}

/// A log of the notes with the body of each one.
///
/// While a value of this type is live, each note of [`note_pending`] and
/// [`note_pending_escape`] goes into a log with the entry body of the emit
/// that made it ([`EmitOf`]). The log keeps a note that the sinks already
/// have, so each body has all its notes.
#[derive(Debug)]
pub struct NoteLog {
    old: Option<LoggedNotes>,
}

impl NoteLog {
    /// Starts an empty log.
    pub fn enter() -> Self {
        let old = NOTE_LOG.with(|l| l.replace(Some(Vec::new())));
        Self { old }
    }

    /// The notes of the log until now, in their order.
    pub fn notes(&self) -> LoggedNotes {
        NOTE_LOG.with(|l| l.borrow().clone().unwrap_or_default())
    }
}

impl Drop for NoteLog {
    fn drop(&mut self) {
        let old = self.old.take();
        NOTE_LOG.with(|l| l.replace(old));
    }
}

/// While a value of this type is live, the emit of the entry body of a
/// component runs ([`NoteLog`]).
#[derive(Debug)]
pub struct EmitOf {
    old: Option<usize>,
}

impl EmitOf {
    /// Starts the emit of the entry body with index `index`.
    pub fn enter(index: usize) -> Self {
        let old = EMITTING.with(|e| e.replace(Some(index)));
        Self { old }
    }
}

impl Drop for EmitOf {
    fn drop(&mut self) {
        EMITTING.with(|e| e.set(self.old));
    }
}

/// Puts note `n` into the log of a live [`NoteLog`].
fn log_note(n: Noted) {
    let at = EMITTING.with(std::cell::Cell::get);
    NOTE_LOG.with(|l| {
        if let Some(v) = l.borrow_mut().as_mut() {
            v.push((at, n));
        }
    });
}

/// Notes a run outside handler `h` (stage R0g, [`take_pending_escapes`]).
///
/// With `task`, a W0314 rejects the program too. `copy` is true if the
/// perform is in a copy of the fact generator ([`in_copy`]): there the
/// machine does not stop at it (plan stage DEADCAP).
pub fn note_pending_escape(h: HandlerId, task: bool, copy: bool) {
    log_note(Noted::Escape(h, copy));
    PENDING.with(|p| {
        let mut p = p.borrow_mut();
        if !p.contains(&(h, task, copy)) {
            p.push((h, task, copy));
        }
    });
}

/// True if body `b` of program `p` is a body of a copy of the fact
/// generator (`weft_ir::Program::first_copy`).
///
/// The machine stops at a
/// perform through a capability whose handler is not on the stack only
/// outside such a body (plan stage DEADCAP, ADR 0017).
pub fn in_copy(p: &weft_ir::Program, b: BodyId) -> bool {
    p.first_copy.is_some_and(|f| b.0 >= f)
}

/// The handlers of [`note_pending_escape`] since the last call, which
/// clears them.
pub fn take_pending_escapes() -> Vec<(HandlerId, bool)> {
    let mut out: Vec<(HandlerId, bool)> = Vec::new();
    for (h, task, _) in take_pending_escapes_copy() {
        if !out.contains(&(h, task)) {
            out.push((h, task));
        }
    }
    out
}

/// The notes of [`note_pending_escape`] since the last call, with the flag
/// of a perform in a copy, which clears them.
pub fn take_pending_escapes_copy() -> Vec<(HandlerId, bool, bool)> {
    PENDING.with(|p| std::mem::take(&mut *p.borrow_mut()))
}

/// A run of a closure through a capture whose capability is not live
/// ([`Handlers::dead_caps`]): the closure, the index of the capture and the
/// handler of the capture.
pub type DeadCap = (weft_ir::ClosureId, u32, HandlerId);

/// One run node of a clause that runs only closures that perform through a
/// dead capability (rule D, form 3, "kept across the resume"; plan stage R0z
/// Q01, [`kept_nodes`]).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct KeptNode {
    /// The body of the node.
    pub body: BodyId,
    /// The block of the node.
    pub block: BlockId,
    /// The handlers of the dead capabilities of the values of the node.
    pub handlers: BTreeSet<HandlerId>,
}

/// Notes the capability captures that are live at a resume point of body
/// `rb` in state `sr` (R-KEPT-LIVE, plan stage R0z Q01).
///
/// `rb` is a clause body, or a body inside a clause. For each local of a
/// body inside that clause that holds a closure of the component in `sr`
/// (also in a part of its value), each capability capture of the closure
/// whose handled body runs there (`super::apply::live_cap`) goes into
/// [`Handlers::kept_caps`]. The `resume` runs the rest of the handled body
/// of the clause to its end, so a capability of a handler inside it is not
/// live after the `resume`, and the local of the clause keeps the closure.
pub fn note_kept_caps(cx: &mut Cx<'_>, rb: BodyId, sr: &State) {
    let p = cx.p;
    let Some(cb) = enclosing_clause(p, rb) else {
        return;
    };
    let mut found = Vec::new();
    for (k, t) in sr.trees() {
        if !inside(p, k.0, cb) {
            continue;
        }
        for f in t.flat().fns {
            let super::FnVal::Closure(c) = f else {
                continue;
            };
            let Some(decl) = p.closures.get(c.index()) else {
                continue;
            };
            for (i, cap) in decl.captures.iter().enumerate() {
                if cap.mode == weft_ir::CaptureMode::Cap
                    && !super::apply::live_cap(cx, sr, c, i).is_empty()
                {
                    found.push((cb, c, u32::try_from(i).unwrap_or(u32::MAX)));
                }
            }
        }
    }
    cx.hx.kept_caps.extend(found);
}

/// The run nodes of the tables `hx` that pass R-KEPT-SOLE and R-KEPT-LIVE
/// (rule D, form 3; plan stage R0z Q01), after the last run of the analysis
/// of a component.
///
/// A node passes if each function value of its callee operand
/// ([`Handlers::run_values`], each visit) is a closure of the component that
/// has a record of [`Handlers::dead_caps`] at the node whose capture was
/// live at a resume point of the clause of the node
/// ([`Handlers::kept_caps`]). Then the node runs only closures that perform
/// through a capability that ended in the rest of the handled body. A value
/// that is not such a closure (a parameter, a value that the analysis does
/// not know, an item, a closure of a callee, a closure with no such record)
/// can run with no fault, so the node does not pass. A record of a closure
/// that is not a value of the callee operand (a value that a value runs)
/// does not count. The handlers of a node are those of the records that
/// count.
pub fn kept_nodes(p: &Program, hx: &Handlers) -> Vec<KeptNode> {
    let mut out = Vec::new();
    for (&(body, block), recs) in &hx.dead_caps {
        let (Some(vals), Some(cb)) = (hx.run_values.get(&(body, block)), enclosing_clause(p, body))
        else {
            continue;
        };
        let mut handlers = BTreeSet::new();
        let all = !vals.is_empty()
            && vals.iter().all(|v| {
                let super::FnVal::Closure(c) = v else {
                    return false;
                };
                let hs: Vec<HandlerId> = recs
                    .iter()
                    .filter(|(c2, k, _)| c2 == c && hx.kept_caps.contains(&(cb, *c, *k)))
                    .map(|(_, _, h)| *h)
                    .collect();
                handlers.extend(hs.iter().copied());
                !hs.is_empty()
            });
        if all {
            out.push(KeptNode {
                body,
                block,
                handlers,
            });
        }
    }
    out
}

thread_local! {
    /// The nodes of [`kept_nodes`] of the body that the fact generator
    /// emitted last ([`sink_kept`], [`take_kept`]).
    static KEPT: std::cell::RefCell<Vec<KeptNode>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Adds the nodes of [`kept_nodes`] of a body (`crate::factgen::emit_parts`).
///
/// The caller of the emit takes them ([`take_kept`]) after each body, so
/// the nodes of a round of the fixpoint do not stay for the next one.
pub fn sink_kept(nodes: Vec<KeptNode>) {
    KEPT.with(|k| k.borrow_mut().extend(nodes));
}

/// The nodes of [`sink_kept`] since the last call, which clears them.
pub fn take_kept() -> Vec<KeptNode> {
    KEPT.with(|k| std::mem::take(&mut *k.borrow_mut()))
}

thread_local! {
    /// The constructs that the facts do not model in the program of the
    /// fact generator now (stage R0g): the `ir` pipeline checks such a
    /// program only if it rejects it (`crate::factgen::Scope::pending`).
    static UNMODELED: std::cell::RefCell<Vec<crate::factgen::Unsupported>> = const { std::cell::RefCell::new(Vec::new()) };
}

/// Notes a construct that the facts do not model (stage R0g): the program
/// is in scope only if the `ir` pipeline rejects it.
pub fn note_pending(u: crate::factgen::Unsupported) {
    log_note(Noted::Construct(u.reason.clone()));
    restore_pending(u);
}

/// Puts back a note that a reader took from the sink of [`note_pending`].
/// The log of a [`NoteLog`] has it already, so it does not get it again.
pub fn restore_pending(u: crate::factgen::Unsupported) {
    UNMODELED.with(|p| {
        let mut p = p.borrow_mut();
        if !p.contains(&u) {
            p.push(u);
        }
    });
}

thread_local! {
    /// The bodies of the closures whose one run has a copy of their body
    /// (stage R0k-c1, [`KontCovered`]).
    static KONT_COVERED: std::cell::RefCell<BTreeSet<BodyId>> =
        const { std::cell::RefCell::new(BTreeSet::new()) };
}

/// While a value of this type is live, a `resume` of a captured
/// continuation in the body of a closure of the set (or in a body inside
/// it) is not a construct with no full facts (stage R0k-c1).
///
/// Such a closure resumes the continuation of the clause that makes it, and
/// its one run has a copy of its body (`factgen::instantiate::
/// instantiate_kont`): the copy has the resume point of the clause, and no
/// run applies the summary of the closure. The facts of the closure body
/// keep the weak form of the `resume` (it moves its argument and uses the
/// continuation).
#[derive(Debug)]
pub struct KontCovered {
    old: BTreeSet<BodyId>,
}

impl KontCovered {
    /// Covers the closure bodies `bodies` until the value drops.
    pub fn enter(bodies: BTreeSet<BodyId>) -> Self {
        let old = KONT_COVERED.with(|c| c.replace(bodies));
        Self { old }
    }
}

impl Drop for KontCovered {
    fn drop(&mut self) {
        let old = std::mem::take(&mut self.old);
        KONT_COVERED.with(|c| c.replace(old));
    }
}

/// Notes [`KONT_CAPTURED`] for a `resume` of a captured continuation in
/// body `body`, but not in a body that [`KontCovered`] covers.
pub fn note_kont_pending(p: &Program, body: BodyId) {
    let covered = KONT_COVERED.with(|c| c.borrow().iter().any(|&cb| inside(p, body, cb)));
    if covered {
        return;
    }
    note_kont(KontSrc::Resume(body));
}

/// The constructs of [`note_pending`] since the last call, which clears
/// them, as main has them: each marker ([`is_marker`]) is the note of main
/// ([`main_list`]).
pub fn take_pending() -> Vec<crate::factgen::Unsupported> {
    main_list(take_pending_raw())
}

/// The constructs of [`note_pending`] since the last call, with the marker
/// markers ([`is_marker`]: plan stages R0z C10, NREF and RCODE-P3). It clears them.
///
/// Only a reader that decides R-SELF-ALONE ([`alone`]) or that puts the
/// notes back takes this list.
pub fn take_pending_raw() -> Vec<crate::factgen::Unsupported> {
    UNMODELED.with(|p| std::mem::take(&mut *p.borrow_mut()))
}

/// The marker of a run node of the self form of plan stage R0z C10
/// (`super::reentry`): the node of main notes
/// `transfer::NESTED_TASK_RUN` there. An internal text: no reader shows it.
pub const SELF_FORM: &str = "the run node of a self form (plan stage R0z C10, an internal marker)";

/// The marker of a run node of plan stage R0z NREF (`transfer::known_refs`).
///
/// The node has a nested slot for a value that it knows, and its body has a
/// local that is not plain. The node of main
/// notes `transfer::NESTED_TASK_RUN` there. An internal text: no reader
/// shows it.
pub const NREF_FORM: &str =
    "the run node of a known value with a nested slot (plan stage R0z NREF, an internal marker)";

/// The marker of a spawn of plan stage R0z RCODE-P3 (`crate::factgen::code_frame`).
///
/// The task runs code of a caller again, and only the frame rule of the
/// stage lets the run node have a second node. The spawn of main notes the
/// reason `TASK_AGAIN` of group E there (`crate::factgen::templates`). An
/// internal text: no reader shows it.
pub const CODE_FRAME: &str =
    "the spawn of a task that runs code of a caller again in a clear frame (plan stage R0z RCODE-P3, an internal marker)";

/// The reason of main at the spawn of a [`CODE_FRAME`] marker. It is the
/// text `TASK_AGAIN` of `crate::factgen::templates`.
pub const CODE_FRAME_MAIN: &str = "a task that runs a callback more than once";

/// True if `reason` is a marker: [`SELF_FORM`], [`NREF_FORM`] or
/// [`CODE_FRAME`]. A marker is a reason of main at a node that now has full
/// facts ([`main_of`]).
pub fn is_marker(reason: &str) -> bool {
    reason == SELF_FORM || reason == NREF_FORM || reason == CODE_FRAME
}

/// The note of main for the marker `reason` ([`is_marker`]).
///
/// It is the reason [`CODE_FRAME_MAIN`] of group E for [`CODE_FRAME`], else the reason
/// `transfer::NESTED_TASK_RUN` of group C. For a reason that is not a
/// marker, `None`.
pub fn main_of(reason: &str) -> Option<crate::factgen::Unsupported> {
    if reason == CODE_FRAME {
        return Some(crate::factgen::Unsupported {
            group: crate::irbuild::scope::Group::E,
            reason: CODE_FRAME_MAIN.to_string(),
        });
    }
    is_marker(reason).then(|| crate::factgen::Unsupported {
        group: crate::irbuild::scope::Group::C,
        reason: super::transfer::NESTED_TASK_RUN.to_string(),
    })
}

/// The list `raw` as main has it: each marker ([`is_marker`]) is the note
/// of main ([`main_of`]), at its place; equal entries are
/// removed, and the order stays.
pub fn main_list(raw: Vec<crate::factgen::Unsupported>) -> Vec<crate::factgen::Unsupported> {
    let mut out: Vec<crate::factgen::Unsupported> = Vec::with_capacity(raw.len());
    for u in raw {
        let u = main_of(&u.reason).unwrap_or(u);
        if !out.contains(&u) {
            out.push(u);
        }
    }
    out
}

/// True if the list `raw` is not empty and each entry is a marker
/// ([`is_marker`]).
///
/// Then the program has full facts only by the self form of plan stage R0z
/// C10 (R-SELF-ALONE) or by the nested slots of known values of plan stage
/// R0z NREF (R-NKALONE) (`crate::factgen::Pending::markers_only`).
pub fn only_markers(raw: &[crate::factgen::Unsupported]) -> bool {
    !raw.is_empty() && raw.iter().all(|u| is_marker(&u.reason))
}

/// R-SELF-ALONE of plan stage R0z C10: the list `raw` of a first emit with
/// no failed body, as the decision of the scope reads it.
///
/// If each entry is a marker ([`is_marker`]), the program has no other
/// reason, and the list is empty: the program is in scope. Else the list of
/// main ([`main_list`]): a program with another reason keeps each note of
/// main.
pub fn alone(raw: Vec<crate::factgen::Unsupported>) -> Vec<crate::factgen::Unsupported> {
    if raw.iter().all(|u| is_marker(&u.reason)) {
        return Vec::new();
    }
    main_list(raw)
}

thread_local! {
    /// The errors of the rules of plan stage R0z (Z1) that the analysis of
    /// the body of the fact generator now finds ([`note_error`]).
    static ERRORS: std::cell::RefCell<Vec<weft_syntax::diag::Diagnostic>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Notes an error of a rule of plan stage R0z (Z1).
///
/// It is an error of the language that the analysis finds at a construct
/// with no full facts (a `Later`, or a construct of [`note_pending`]). It
/// never goes into the diagnostics of a body: the fixpoint of the summaries
/// keeps it apart, by body (`super::callgraph::Inference::z1` for a body
/// that the fact generator supports, `Inference::later` for a body that it
/// does not support), and `factgen::IrFacts::z1` holds it. The check uses
/// it only for a program that the `ir` pipeline sends to the old pipeline
/// without the rules of Z1 (`weft_check::check_analysis`). With Z1 off
/// ([`set_z1`]) it notes nothing.
pub fn note_error(d: weft_syntax::diag::Diagnostic) {
    if !z1_on() {
        return;
    }
    ERRORS.with(|e| {
        let mut e = e.borrow_mut();
        if !e.contains(&d) {
            e.push(d);
        }
    });
}

/// The errors of [`note_error`] since the last call, which clears them.
pub fn take_errors() -> Vec<weft_syntax::diag::Diagnostic> {
    ERRORS.with(|e| std::mem::take(&mut *e.borrow_mut()))
}

/// The rules of plan stage R0z (Z1) are off ([`set_z1`]).
static Z1_OFF: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// True if the rules of plan stage R0z (Z1) are on (the default).
pub fn z1_on() -> bool {
    !Z1_OFF.load(std::sync::atomic::Ordering::Relaxed)
}

/// Turns the rules of plan stage R0z (Z1) on or off for the process. A test
/// hook: with Z1 off, the pipeline is the pipeline before Z1, so a test can
/// show that the rules change no program that is in scope.
#[doc(hidden)]
pub fn set_z1(on: bool) {
    Z1_OFF.store(!on, std::sync::atomic::Ordering::Relaxed);
}

thread_local! {
    /// The errors of the rules of Z1 of the bodies that the last emit
    /// supports ([`take_z1_sink`]).
    static Z1_SINK: std::cell::RefCell<Vec<weft_syntax::diag::Diagnostic>> =
        const { std::cell::RefCell::new(Vec::new()) };
}

/// Adds errors of the rules of Z1 of a body that the emit supports
/// (`factgen::emit_each`).
pub fn sink_z1(ds: Vec<weft_syntax::diag::Diagnostic>) {
    Z1_SINK.with(|z| z.borrow_mut().extend(ds));
}

/// The errors of [`sink_z1`] since the last call, which clears them.
pub fn take_z1_sink() -> Vec<weft_syntax::diag::Diagnostic> {
    Z1_SINK.with(|z| std::mem::take(&mut *z.borrow_mut()))
}

/// Notes the state `st` on the abort edge of terminator `t` of body `body`.
///
/// It goes to each handler whose handled body runs now and that the abort
/// leaves to a local handler outside it (stage R0g; the end of the `handle` reads it).
pub fn note_past(cx: &mut Cx<'_>, body: BodyId, t: &TermKind, st: &State) {
    if cx.hx.open.len() < 2 {
        return;
    }
    let dests = crate::factgen::frames::destinations(cx.p, cx.tys, cx.sums, body, t);
    for d in dests {
        let crate::factgen::frames::Dest::Handler { handler: g, .. } = d else {
            continue;
        };
        let Some(ig) = cx.hx.open.iter().position(|o| o.handler == g) else {
            continue;
        };
        for o in cx.hx.open.iter_mut().skip(ig + 1) {
            o.past.push((st.clone(), g));
        }
    }
}

/// Notes a node that a later `resume` can run again (plan stage F16).
///
/// Terminator `t` of block `block` of body `body` runs a clause of a
/// `multi` handler that can resume more than once, with the state `st` on
/// its normal edge: the run of the handled body of the handler gets it
/// ([`handle_run`]). A node that can wait at a `multi` operation of a
/// caller goes to `Handlers::rows` (`super::run`).
pub fn note_reentry(cx: &mut Cx<'_>, body: BodyId, block: BlockId, t: &TermKind, st: &State) {
    let p = cx.p;
    // A node that can wait at a `multi` operation of a caller (OL-R2a).
    if crate::factgen::frames::row_multi(p, cx.tys, cx.sums, body, t)
        || cx.hx.dyn_rows.contains(&(body, block))
    {
        if let Some(next) = t.normal_successors().first() {
            cx.hx.rows.push((body, block, *next, st.clone()));
        }
    }
    let (hs, dest, next): (Vec<HandlerId>, Option<Place>, Option<BlockId>) = match t {
        TermKind::Perform {
            cap: weft_ir::CapOperand::Local(cap),
            dest,
            next,
            op,
            ..
        } => (
            perform_target(p, body, cap, *op)
                .flatten()
                .into_iter()
                .collect(),
            Some(dest.clone()),
            Some(*next),
        ),
        TermKind::Call { next, .. } => (run_handlers(cx, body, block, t), None, *next),
        _ => return,
    };
    let Some(next) = next else {
        return;
    };
    for h in hs {
        // A perform runs only the clause of its operation ([`runs_twice_at`]).
        if !runs_twice_at(p, h, t) {
            continue;
        }
        let Some(hb) = p.handlers.get(h.index()).map(|d| d.handled) else {
            continue;
        };
        let spliced = spliced_into(p, body, hb);
        // A node in a clause inside the handled body (C8, stage R0k-c2):
        // the clause frames on the way are copied frames too.
        let in_clause = !spliced
            && crate::factgen::handlers::local_chain(p, body, hb).is_some_and(|c| !c.is_empty());
        let Some(o) = cx.hx.open_mut(h) else {
            continue;
        };
        if !spliced && !in_clause {
            o.nested = true;
            continue;
        }
        o.reentries.push(Reentry {
            body,
            block,
            next,
            dest: dest.clone(),
            state: st.clone(),
        });
    }
}

/// The locals of handled body `hb` (and of the bodies inside it) that a
/// closure made inside it captures `Kept` or `ByRef`.
pub(crate) fn captured_locals(p: &Program, hb: BodyId) -> Vec<super::Key> {
    let mut out = Vec::new();
    for c in &p.closures {
        if !inside(p, c.maker, hb) {
            continue;
        }
        for cap in &c.captures {
            if !matches!(
                cap.mode,
                weft_ir::CaptureMode::Kept | weft_ir::CaptureMode::ByRef
            ) {
                continue;
            }
            if let Ok(k) = crate::factgen::alpha::owner_local(p, c.maker, cap.source.local) {
                if inside(p, k.0, hb) {
                    out.push(k);
                }
            }
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The seeds of the runs of the clauses after their resume points: for each
/// clause body, the block after each resume point with the state there (the
/// locals of the clause from the state at the resume point, the other
/// locals from the state of the clause in `enter`, and the
/// destination of the `resume` with the value `resumed`).
///
/// # Errors
///
/// The errors of α.
fn post_seeds(
    cx: &mut Cx<'_>,
    resumes: &[(BodyId, BlockId, State)],
    enter: &BTreeMap<BodyId, State>,
    (resumed, landed): (&Tree, &BTreeMap<BodyId, Tree>),
) -> Result<Vec<(BodyId, Seeds)>, AlphaError> {
    let p = cx.p;
    let mut by: BTreeMap<BodyId, Seeds> = BTreeMap::new();
    for (cb, rb, sr) in resumes {
        let cbody = body_of(p, *cb)?;
        let clause = clause_around(p, *cb);
        let Some(exit) = enter.get(&clause) else {
            continue;
        };
        let t = cbody.blocks.get(rb.index()).map(|b| &b.term.kind);
        // A runtime resume node (plan stage R0z Z4b): the call moves its
        // operands, the rest of the handled body runs, and the destination
        // gets the plain value of the block.
        if let (Some(rt), Some(call @ TermKind::Call { next, .. })) =
            (runtime_resume(p, *cb, *rb), t)
        {
            let mut s = sr.clone();
            runtime_resume_with(cx, (*cb, *rb), &mut s, (&rt, call), Some(exit))?;
            if let Some(next) = next {
                by.entry(*cb).or_default().push((*next, s));
            }
            continue;
        }
        let Some(TermKind::Resume {
            kont,
            arg,
            dest,
            next,
            ..
        }) = t
        else {
            continue;
        };
        note_kept_caps(cx, *cb, sr);
        let mut s = sr.clone();
        let gets = given_back(resumed, landed, clause);
        resume_with(cx, *cb, &mut s, (kont, arg, dest), Some(exit), &gets)?;
        by.entry(*cb).or_default().push((*next, s));
    }
    Ok(by.into_iter().collect())
}

/// The run of the code of a clause after its resume points in body `body`
/// from the seeds `seeds` ([`post_seeds`]): the clause body, and the states
/// at its `Return`s.
///
/// A resume point in a scope body of the clause (plan stage R0z Z5) goes on
/// after the scope body: from the `Return`s of the scope body, the `scope`
/// ends (`super::tasks::scope_after`), its destination gets the value of the
/// scope body, and the run goes on in the body around it from the normal
/// successor of the `scope`, up to the clause body.
///
/// The states where an abort leaves one of these bodies go to `unwinds`.
///
/// # Errors
///
/// The errors of the transfer functions.
fn post_run(
    cx: &mut Cx<'_>,
    body: BodyId,
    seeds: Seeds,
    unwinds: &mut Vec<State>,
) -> Result<(BodyId, Vec<State>), AlphaError> {
    let p = cx.p;
    let mut at = body;
    let mut seeds = seeds;
    for _ in 0..=p.bodies.len() {
        let (_, ends) = run_from(cx, at, seeds, Mode::default())?;
        unwinds.extend(ends.unwinds.into_values());
        let b = body_of(p, at)?;
        // A handled body of a record (plan stage R0z Z4 Part B): from its
        // `Return`s the `handle` ends ([`handled_after`]), and the run goes on
        // after it in the body around it.
        if let (BodyKind::Handled(g), Some(up)) = (b.kind, b.parent) {
            if p.resume_handle(g).is_some() {
                let mut exit: Option<State> = None;
                for s in ends.returns.values() {
                    match &mut exit {
                        Some(e) => {
                            e.join(s);
                        }
                        None => exit = Some(s.clone()),
                    }
                }
                let ub = body_of(p, up)?;
                let site = ub.blocks.iter().find_map(|blk| match &blk.term.kind {
                    TermKind::Handle { handler, dest, .. } if *handler == g => {
                        Some((dest, blk.term.kind.normal_successors()))
                    }
                    _ => None,
                });
                let (Some(exit), Some((dest, next))) = (exit, site) else {
                    // The handled body does not end: the clause does not go on.
                    let top = scope_chain_clause(p, at).unwrap_or(up);
                    return Ok((top, Vec::new()));
                };
                let (mut after, value) = handled_after(p, g, &exit)?;
                transfer::bind_result(cx, up, &mut after, &[], dest, value)?;
                seeds = next.into_iter().map(|x| (x, after.clone())).collect();
                at = up;
                continue;
            }
        }
        let (BodyKind::Scope(k), Some(up)) = (b.kind, b.parent) else {
            return Ok((at, ends.returns.into_values().collect()));
        };
        let mut exit: Option<State> = None;
        for s in ends.returns.values() {
            match &mut exit {
                Some(e) => {
                    e.join(s);
                }
                None => exit = Some(s.clone()),
            }
        }
        let ub = body_of(p, up)?;
        let site = ub.blocks.iter().find_map(|blk| match &blk.term.kind {
            TermKind::Scope { scope, dest, .. } if *scope == k => {
                Some((dest, blk.term.kind.normal_successors()))
            }
            _ => None,
        });
        let (Some(exit), Some((dest, next))) = (exit, site) else {
            // The scope body does not end: the clause does not go on.
            let top = scope_chain_clause(p, at).unwrap_or(up);
            return Ok((top, Vec::new()));
        };
        let (mut after, value) = super::tasks::scope_after(cx, k, &exit)?;
        transfer::bind_result(cx, up, &mut after, &[], dest, value)?;
        seeds = next.into_iter().map(|x| (x, after.clone())).collect();
        at = up;
    }
    Err(AlphaError::BadPlace(
        "a chain of scope bodies with no end".to_string(),
    ))
}

/// The end of the `handle` of handler `g` of a record (plan stage R0z Z4
/// Part B) from the state `exit` at the `Return`s of its handled body: the
/// state after the `handle` (with no local of the handled body or of a clause
/// of `g`, but the locals that a closure of the handled body captures, as
/// [`finish_handle`]), and the value of the `handle` (the value of the handled
/// body: no clause of `g` runs).
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the handler or a body does not exist.
fn handled_after(p: &Program, g: HandlerId, exit: &State) -> Result<(State, Tree), AlphaError> {
    let hd = handler(p, g)?;
    let hb = hd.handled;
    let value = exit.value((hb, body_of(p, hb)?.ret), &[]);
    let mut after = exit.clone();
    let captured: Vec<(super::Key, Tree)> = captured_locals(p, hb)
        .into_iter()
        .filter_map(|k| after.tree(k).map(|t| (k, t.clone())))
        .collect();
    let mut roots: Vec<BodyId> = hd.clauses.iter().map(|(_, c)| *c).collect();
    roots.push(hb);
    let frame = InsideAny::new(p, roots);
    after.remove_bodies(&|b| frame.test(b));
    for (k, t) in captured {
        after.keep_value(k, t);
    }
    Ok((after, value))
}

/// The transfer of a `Resume` of body `body` in state `st`: the argument
/// moves, a `once` continuation moves, the locals that are not of the clause
/// get their values from the state `exit` at the end of the handled body
/// (if the handled body can end), joined with their values in `st` (in the
/// terms of the clause), and the destination gets the value `resumed`.
///
/// # Errors
///
/// The errors of α.
fn resume_with(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    (kont, arg, dest): (&Place, &Operand, &Place),
    exit: Option<&State>,
    resumed: &Tree,
) -> Result<(), AlphaError> {
    let p = cx.p;
    let (h, cb, multi) = kont_handler(p, body, kont)
        .ok_or(AlphaError::Later("a continuation in a closure (stage F16)"))?;
    transfer::moves(p, body, st, [arg])?;
    if !multi {
        if let Some((k, path)) = transfer::move_path(p, body, kont)? {
            st.clear(k, &path);
        }
    }
    rest_exit(cx, st, (h, cb, multi), exit)?;
    transfer::bind_result(cx, body, st, &[], dest, resumed.clone())
}

/// The transfer of a runtime resume node `rt` (the call `t` at block
/// `block` of body `body`) in state `st` (plan stage R0z Z4b): the call with
/// no run of its block (`transfer::call_out`: it moves the closure value of
/// the block, and its destination gets the value of the block, plain data by
/// the rules of a resumer), and the rest of the handled body (as at a
/// `Resume`, [`rest_exit`] with the state `exit` at its end). The destination
/// is a local of the clause, so the rest does not change it.
///
/// # Errors
///
/// The errors of α and of the transfer of a call.
fn runtime_resume_with(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    st: &mut State,
    (rt, t): (&RtResume<'_>, &TermKind),
    exit: Option<&State>,
) -> Result<(), AlphaError> {
    let TermKind::Call {
        callee: weft_ir::Callee::Fn(f, targs),
        args,
        dest,
        ..
    } = t
    else {
        return Err(AlphaError::BadPlace(
            "not a runtime resume node".to_string(),
        ));
    };
    transfer::call(cx, body, block, st, *f, targs, args, dest)?;
    rest_exit(cx, st, (rt.h, rt.cb, false), exit)
}

/// The transfer of a runtime resume node in the code of a clause after its
/// first resume point (plan stage R0z Z4b, as [`resume`] for a `Resume`
/// there).
///
/// # Errors
///
/// The errors of α.
pub fn runtime_resume_term(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    st: &mut State,
    t: &TermKind,
) -> Result<(), AlphaError> {
    let p = cx.p;
    let rt = runtime_resume(p, body, block)
        .ok_or_else(|| AlphaError::BadPlace("not a runtime resume node".to_string()))?;
    handler(p, rt.h)?;
    if cx.hx.open.iter().any(|o| o.handler == rt.h) {
        let v = Tree::leaf(AbsVal::plain());
        if let Some(o) = cx.hx.open_mut(rt.h) {
            o.again.push((v, st.clone()));
        }
    }
    let info = cx.hx.info(rt.h).cloned().unwrap_or_default();
    runtime_resume_with(cx, (body, block), st, (&rt, t), info.enter.get(&rt.cb))
}

/// The locals that are not of clause `cb` of handler `h` get their values
/// from the state `exit` at the end of the handled body (if it can end),
/// joined with their values in `st`: the rest of the handled body runs at a
/// resume point. `multi` is the mode of the continuation.
///
/// # Errors
///
/// The errors of [`must_written`].
fn rest_exit(
    cx: &Cx<'_>,
    st: &mut State,
    (h, cb, multi): (HandlerId, BodyId, bool),
    exit: Option<&State>,
) -> Result<(), AlphaError> {
    let p = cx.p;
    if let Some(ex) = exit {
        let mut after = ex.with_bodies_of(st, &|b| inside(p, b, cb));
        // The values that a stored closure gave the locals of the clause (hole
        // hunt round 42).
        let given = State::default().with_bodies_of(ex, &|b| inside(p, b, cb));
        if let Some(joined) = after.with_values_of(&given) {
            after = joined;
        }
        // A local of the site that the rest of the handled body gives a
        // whole value on each path has that value after the `resume` (a
        // strong update, stage R0k-d1). A `multi` continuation too (plan
        // stage R0z Z8): each run of the rest starts at a node that runs a
        // clause and ends at the end of the handled body, and the local of
        // the site is a cell that a re-entry does not copy (the copies of
        // the frames are the frames of the handled body and of its
        // callees). Refusal: a `multi` continuation in a program with
        // another handler (any handler of the program, not only a local
        // one) keeps the weak update. The rest of the
        // handled body can run a clause of the other handler from the
        // `resume`, and the facts of the `resume` do not have it (the clause
        // oracle A5 of the fact oracle fails on main too, issue #95).
        let strong = if multi && p.handlers.len() > 1 {
            BTreeSet::new()
        } else {
            must_written(cx, h)?
        };
        after.join_values_but_keys(st, &|b| inside(p, b, cb), &strong);
        *st = after;
    }
    Ok(())
}

/// The locals of the site that the rest of the handled body of handler `h`
/// gives a whole value on each path, after each node that runs a clause of
/// `h` (stage R0k-d1, D4): the state keys of their upvar locals.
///
/// After a `resume` the rest of the handled body has run once more, to its
/// end, and a value that the clause put into such a local before the
/// `resume` is gone, so the value at the end of the handled body is the
/// value. This is true for a `multi` continuation too (plan stage R0z Z8):
/// each run of the rest (also a re-entry) starts after a node that runs a
/// clause, and a re-entry copies the frames of the handled body, not the
/// cell of a local of the site. The set is empty (each local joins, the weak
/// update) if a body inside the handled body that is not a closure body
/// runs a clause of `h`, or if no node of the handled body runs one. Only a
/// whole `Assign` of the upvar local in the handled body itself counts as a
/// write.
///
/// # Errors
///
/// The errors of `transfer::move_path`.
fn must_written(cx: &Cx<'_>, h: HandlerId) -> Result<BTreeSet<super::domain::Key>, AlphaError> {
    let p = cx.p;
    let mut out = BTreeSet::new();
    let Some(hb) = p.handlers.get(h.index()).map(|d| d.handled) else {
        return Ok(out);
    };
    let Some(b) = p.body(hb) else {
        return Ok(out);
    };
    let runs_h = |x: BodyId, t: &TermKind| {
        crate::factgen::frames::clause_handlers(p, cx.tys, cx.sums, x, t).contains(&h)
    };
    // A body inside the handled body (not a closure body: its performs are
    // runs at the node that runs the closure) that runs a clause of `h`.
    // The search goes down from the handled body through the children of
    // each body: a search of all bodies of the program for each handler
    // made the work grow with the square of the handlers.
    let children = cx.hx.children.get_or_init(|| {
        let mut out: Vec<Vec<BodyId>> = vec![Vec::new(); p.bodies.len()];
        for (i, x) in p.bodies.iter().enumerate() {
            let id = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
            if let Some(c) = x.parent.and_then(|q| out.get_mut(q.index())) {
                c.push(id);
            }
        }
        out
    });
    let mut work: Vec<BodyId> = children.get(hb.index()).cloned().unwrap_or_default();
    let mut seen: BTreeSet<BodyId> = BTreeSet::new();
    while let Some(id) = work.pop() {
        if id == hb || !seen.insert(id) {
            continue;
        }
        work.extend(children.get(id.index()).into_iter().flatten().copied());
        if p.closure_of(id).is_some() {
            continue;
        }
        let Some(x) = p.body(id) else {
            continue;
        };
        if x.blocks.iter().any(|k| runs_h(id, &k.term.kind)) {
            return Ok(out);
        }
    }
    let runs: Vec<usize> = b
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, k)| !k.cleanup && runs_h(hb, &k.term.kind))
        .map(|(i, _)| i)
        .collect();
    if runs.is_empty() {
        return Ok(out);
    }
    for (li, d) in b.locals.iter().enumerate() {
        if !matches!(d.kind, LocalKind::Upvar(_)) {
            continue;
        }
        let u = weft_ir::LocalId(u32::try_from(li).unwrap_or(u32::MAX));
        let writes = |k: &weft_ir::Block| {
            k.stmts.iter().any(|s| {
                matches!(&s.kind, weft_ir::StmtKind::Assign(q, _) if q.local == u && q.is_local())
            })
        };
        // The blocks from which each path to a `Return` writes `u`: the
        // greatest fixpoint (a path with no end needs no write).
        let n = b.blocks.len();
        let mut w = vec![true; n];
        loop {
            let mut changed = false;
            for (i, k) in b.blocks.iter().enumerate() {
                let v = if k.cleanup {
                    false
                } else if writes(k) {
                    true
                } else {
                    let succ = k.term.kind.normal_successors();
                    !succ.is_empty()
                        && !matches!(k.term.kind, TermKind::Return)
                        && succ
                            .iter()
                            .all(|s| w.get(s.index()).copied().unwrap_or(false))
                };
                if w.get(i).copied() != Some(v) {
                    if let Some(x) = w.get_mut(i) {
                        *x = v;
                    }
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let after_each_run = runs.iter().all(|&r| {
            b.blocks.get(r).is_some_and(|k| {
                let succ = k.term.kind.normal_successors();
                !succ.is_empty()
                    && succ
                        .iter()
                        .all(|s| w.get(s.index()).copied().unwrap_or(false))
            })
        });
        if after_each_run {
            if let Some((key, path)) = transfer::move_path(p, hb, &Place::local(u))? {
                if path.is_empty() {
                    out.insert(key);
                }
            }
        }
    }
    Ok(out)
}

/// The transfer of a `handle` of handler `h` in body `body`: the run of the
/// handled body and of the clauses ([`handle_run`]), then the destination
/// gets the value of the `handle`.
///
/// The abort edge of the `handle` gets the states where an abort leaves the
/// handled body or a clause.
///
/// # Errors
///
/// The errors of [`handle_run`].
pub fn handle(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    h: HandlerId,
    dest: &Place,
) -> Result<(), AlphaError> {
    let out = handle_run(cx, body, st, h)?;
    *st = out.after;
    cx.hx.abort_edge = out.unwind.map(AbortEdge::Replace);
    let no_normal = out.no_normal;
    transfer::bind_result(cx, body, st, &[], dest, out.value)?;
    // A handled body that stops at a resume point of a clause on each path
    // (plan stage R0z Z4 Part B): `super::edges` takes it.
    cx.hx.no_normal = no_normal;
    Ok(())
}

/// What a perform through the capability of a local handler gives
/// ([`perform_run`]).
#[derive(Clone, Debug)]
pub struct PerformOut {
    /// The handler.
    pub handler: HandlerId,
    /// The clause body.
    pub clause: BodyId,
    /// The value of each argument.
    pub args: Vec<Tree>,
    /// The state after the perform, before its destination gets the value.
    pub after: State,
    /// The result of the perform: the join of the values that the clause
    /// gives to `resume`.
    pub value: Tree,
    /// The value of the clause where it ends with no `resume`: the value of
    /// the `handle` after the abort to the handler.
    pub landing: Tree,
    /// The state of the clause where it aborts (`AbortEdge`).
    pub abort: Option<State>,
}

/// The run of a clause at a perform of body `body` (see the module text).
///
/// The perform is of operation `op` through the capability `cap` of a local
/// handler, with the arguments `args`, from the state `st` before it.
///
/// # Errors
///
/// The errors of the transfer functions, and [`AlphaError::Later`] for a
/// capability that the analysis does not know (a capability in the
/// environment of a closure) and for a handler of a later stage.
pub fn perform_run(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    cap: &Place,
    op: weft_ir::OpIdx,
    args: &[Operand],
) -> Result<PerformOut, AlphaError> {
    let p = cx.p;
    let h = cap_handler(p, body, cap).ok_or(AlphaError::Later(
        "a perform through a captured capability (stage F16)",
    ))?;
    // A handler with no clause for the operation passes it on (stage R0d,
    // [`serving`]). An operation that passes on to a caller is a perform
    // through the row (`transfer`).
    let Served::Local(h) = serving_path(p, h, op) else {
        return Err(AlphaError::BadPlace(format!(
            "handler h{} passes an operation out of the body",
            h.0
        )));
    };
    handler(p, h)?;
    let cb = clause_of(p, h, op).ok_or_else(|| {
        AlphaError::BadPlace(format!("handler h{} has no clause of an operation", h.0))
    })?;
    let mut vals = Vec::with_capacity(args.len());
    for a in args {
        vals.push(transfer::operand(cx, body, st, a)?);
    }
    let mut s0 = st.clone();
    transfer::moves(p, body, &mut s0, args)?;
    if let Some(o) = cx.hx.open_mut(h) {
        // A perform in a body inside the handled body.
        if handled_of(p, h) != Some(body) {
            o.many.insert(cb);
        }
    }
    let run = run_clause(cx, h, cb, (&s0, None), &vals)?;
    // A clause with no resume point: the code after the perform does not
    // run, and any state is right there.
    let after = run.after.unwrap_or(s0);
    Ok(PerformOut {
        handler: h,
        clause: cb,
        args: vals,
        after,
        value: run.value,
        landing: run.landing,
        abort: run.abort,
    })
}

/// The run of clause body `cb` of handler `h` from the state `s0`, with the
/// values `vals` of its parameters, up to its resume points.
///
/// What the run of a clause up to its resume points gives ([`run_clause`]).
#[derive(Clone, Debug)]
struct ClauseOut {
    /// The join of the states at the resume points with no local of the
    /// clause (none if the clause has no resume point).
    after: Option<State>,
    /// The join of the values that the clause gives to `resume`.
    value: Tree,
    /// The join of the values of the clause where it ends with no `resume`.
    landing: Tree,
    /// The join of the states where the clause aborts: where it ends with no
    /// `resume`, and where an abort leaves it (its `UnwindExit`), with no
    /// local of the clause (plan stage F15).
    abort: Option<State>,
}

/// The run of clause body `cb` of handler `h` from the state `s0`, with the
/// values `vals` of its parameters, up to its resume points
/// ([`ClauseOut`]). The state `s0` joins the seed of the facts of the
/// clause; the open run of the handler gets the states at the resume
/// points and at each end with no `resume`.
///
/// # Errors
///
/// The errors of the transfer functions.
fn run_clause(
    cx: &mut Cx<'_>,
    h: HandlerId,
    cb: BodyId,
    (s0, frame): (&State, Option<(weft_facts::PlaceId, BodyId)>),
    vals: &[Tree],
) -> Result<ClauseOut, AlphaError> {
    let p = cx.p;
    let cbody = body_of(p, cb)?;
    let hb = p.handlers.get(h.index()).map(|d| d.handled);
    // The heap slot of the callee frame (`Given::state`) holds only while
    // the clause runs: the states that leave the run do not have it. The
    // records that outlive the runs of the enclosing clauses (the seeds of
    // the facts of the clause, the states at its resume points for the code
    // after them, and its ends with no `resume`) do not have the slots of
    // their callee frames either (plan stage F16).
    let strip = |st: &State, frames: &[weft_facts::PlaceId]| -> State {
        let mut st = st.clone();
        if !frames.is_empty() {
            st.map_behind(&mut |q, refs| {
                let hit = frames.contains(&q) && !refs.is_empty();
                if hit {
                    refs.clear();
                }
                hit
            });
        }
        st
    };
    let own: Vec<weft_facts::PlaceId> = frame.iter().map(|f| f.0).collect();
    // The frames of the calls in the handled body of `h`: the records of
    // the clause outlive them.
    let all: Vec<weft_facts::PlaceId> = cx
        .hx
        .frames
        .iter()
        .chain(frame.iter())
        .filter(|(_, b)| hb.is_some_and(|hb| spliced_into(p, *b, hb)))
        .map(|(f, _)| *f)
        .collect();
    let clean = |st: &State| strip(st, &own);
    let clean_all = |st: &State| strip(st, &all);
    {
        let s0 = clean_all(s0);
        let info = cx.hx.info.entry(h).or_default();
        match info.seeds.get_mut(&cb) {
            Some(s) => {
                s.join(&s0);
            }
            None => {
                info.seeds.insert(cb, s0);
            }
        }
        let ps = info.params.entry(cb).or_default();
        for (i, v) in vals.iter().enumerate() {
            match ps.get_mut(i) {
                Some(have) => {
                    have.join(v);
                }
                None => ps.push(v.clone()),
            }
        }
    }
    cx.hx.waiting.note_values(p, cb, &clean_all(s0));
    let mut init = s0.clone();
    for (i, &l) in cbody.params.iter().enumerate() {
        let v = vals.get(i).cloned().unwrap_or_else(Tree::none);
        init.write(transfer::key(p, cb, l)?, &[], v);
    }
    if let Some((k, _)) = cbody.kont {
        init.write((cb, k), &[], Tree::leaf(AbsVal::plain()));
    }
    let mode = Mode {
        all: false,
        stop_at_resume: true,
    };
    cx.hx.frames.extend(frame.iter().copied());
    // The resume points in the scope bodies of the clause (plan stage R0z
    // Z5): the run of such a scope body stops at them too.
    let mark = cx.hx.pre_resumes.len();
    cx.hx.pre_stop.push(cb);
    let run = run_from(cx, cb, vec![(cbody.entry, init)], mode);
    cx.hx.pre_stop.pop();
    cx.hx.no_normal = false;
    let inner: Vec<(BodyId, BlockId, State)> = cx.hx.pre_resumes.split_off(mark);
    let n = cx.hx.frames.len().saturating_sub(own.len());
    cx.hx.frames.truncate(n);
    let (_, ends) = run?;
    let mine = |b: BodyId| inside(p, b, cb);
    let mut after: Option<State> = None;
    let mut value = Tree::none();
    let points: Vec<(BodyId, BlockId, &State)> = ends
        .resumes
        .iter()
        .map(|(rb, sr)| (cb, *rb, sr))
        .chain(inner.iter().map(|(b, rb, sr)| (*b, *rb, sr)))
        .collect();
    for (rbody, rb, sr) in points {
        if let Some(TermKind::Resume { arg, .. }) = p
            .body(rbody)
            .and_then(|b| b.blocks.get(rb.index()))
            .map(|b| &b.term.kind)
        {
            let v = transfer::operand(cx, rbody, sr, arg)?;
            check_kont_escape(cx, (h, cb), sr, None, Some(&v));
            value.join(&v);
        } else if let Some(rt) = runtime_resume(p, rbody, rb) {
            // A runtime resume node (plan stage R0z Z4b): the argument of
            // the `resume` of the block is a constant.
            let v = transfer::operand(cx, rbody, sr, rt.arg)?;
            value.join(&v);
        }
        let sr = clean(sr);
        let mut s = sr.clone();
        s.remove_bodies(&mine);
        match &mut after {
            Some(a) => {
                a.join(&s);
            }
            None => after = Some(s),
        }
        let rec = clean_all(&sr);
        cx.hx.waiting.note(p, cb, &rec);
        if let Some(o) = cx.hx.open_mut(h) {
            o.resumes.push((rbody, rb, rec));
        }
    }
    // A clause that ends with no `resume` aborts to its handler.
    let mut landing = Tree::none();
    let mut abort: Option<State> = None;
    let mut add = |s: &State| match &mut abort {
        Some(a) => {
            a.join(s);
        }
        None => abort = Some(s.clone()),
    };
    for sret in ends.returns.values() {
        cx.hx.waiting.note_values(p, cb, &clean_all(sret));
        let v = sret.value((cb, cbody.ret), &[]);
        check_kont_escape(cx, (h, cb), sret, Some(&v), None);
        landing.join(&v);
        let mut s = clean(sret);
        s.remove_bodies(&mine);
        add(&s);
        let mut rec = clean_all(sret);
        rec.remove_bodies(&mine);
        if let Some(o) = cx.hx.open_mut(h) {
            o.landing_values
                .entry(cb)
                .or_insert_with(Tree::none)
                .join(&v);
            join_into(&mut o.landings, cb, &rec);
        }
    }
    // An abort that leaves the clause (past its handler).
    for su in ends.unwinds.values() {
        let mut s = clean(su);
        s.remove_bodies(&mine);
        add(&s);
    }
    Ok(ClauseOut {
        after,
        value,
        landing,
        abort,
    })
}

/// The local handlers whose clauses a call can run.
///
/// They are the handlers that call `t` of body `body` performs through or
/// fails to (an effect of the row of the callee, or a failure, that
/// resolves to a handler of the component,
/// `crate::factgen::frames::clause_handlers`), also if their clauses resume
/// on each path.
pub fn call_handlers(cx: &Cx<'_>, body: BodyId, t: &TermKind) -> Vec<HandlerId> {
    crate::factgen::frames::clause_handlers(cx.p, cx.tys, cx.sums, body, t)
}

/// The handlers of [`call_handlers`] whose clauses call `t` of block `block`
/// of body `body` can run (issue #57).
///
/// A handler that the call reaches only through the values that the callee
/// runs (a closure of the program captures its capability, or a failure of
/// such a value; `crate::factgen::frames::own_clause_handlers` does not
/// give it) counts only if the analysis found a value at the node that can
/// reach it (`Handlers::cap_active`): a closure that runs a known closure
/// that performs nothing and cannot fail does not run the clause.
pub fn run_handlers(cx: &Cx<'_>, body: BodyId, block: BlockId, t: &TermKind) -> Vec<HandlerId> {
    let own = crate::factgen::frames::own_clause_handlers(cx.p, cx.tys, cx.sums, body, t);
    let mut hs = call_handlers(cx, body, t);
    hs.retain(|h| own.contains(h) || cx.hx.cap_active.contains(&(body, block, *h)));
    hs.retain(|h| !cx.hx.no_clause.contains(&(body, block, *h)));
    hs
}

/// Notes the handlers that the values of a run node can reach.
///
/// The run node is at block `block` of body `body` (`Handlers::cap_active`,
/// issues #57 and #58). `apps` are the summaries that the node applies:
/// code of a caller can perform each effect and fail, and a summary can
/// perform its effects (through the row or through a captured capability)
/// and fail.
pub fn note_cap_apps(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    apps: &[super::transfer::Applied],
) {
    let p = cx.p;
    for h in captured_handlers(p, cx.tys) {
        let effect = p
            .handlers
            .get(h.index())
            .and_then(|d| cx.tys.effects().get(d.effect.index()))
            .map(|e| e.identity.clone());
        let active = apps.iter().any(|a| {
            a.code
                || a.summary
                    .performs
                    .iter()
                    .any(|pf| effect.as_ref().is_none_or(|e| *e == pf.effect))
        });
        if active {
            cx.hx.cap_active.insert((body, block, h));
        }
    }
    // A value that the callee runs and that can fail: the failure goes to
    // the local `Fail` handler of the call (issue #58).
    let fail = crate::factgen::frames::FAIL;
    let fails = apps.iter().any(|a| {
        a.code
            || a.summary.aborts.contains(&super::summary::Abort::Raises)
            || a.summary.performs.iter().any(|pf| pf.effect == fail)
    });
    let term = p
        .body(body)
        .and_then(|b| b.blocks.get(block.index()))
        .map(|b| &b.term.kind);
    let env = term.and_then(|t| match t {
        TermKind::Call {
            caps: weft_ir::CapArgs::Lexical(e),
            ..
        } => Some(*e),
        _ => None,
    });
    if let (true, Some(e), Some(t)) = (fails, env, term) {
        // A value whose handler environment the facts do not know fails to
        // each local `Fail` handler of the chain (HENV-SHADOW).
        let ds = crate::factgen::frames::value_run_dests(p, cx.tys, cx.sums, (body, t), e, fail);
        for d in ds {
            if let crate::factgen::frames::Dest::Handler { handler, .. } = d {
                cx.hx.cap_active.insert((body, block, handler));
            }
        }
    }
    if let (Some(e), Some(t)) = (env, term) {
        note_value_dests(cx, (body, block), t, e, apps);
    }
}

/// True if each operand of call `t` of body `body` that can hold a function
/// value is a local whose values are closures that a callee made outside the
/// handled body of handler `h` (`crate::factgen::frames::made_outside`), and
/// one such operand exists (plan stage R0z O97B, part 2).
fn made_outside_all(cx: &Cx<'_>, body: BodyId, t: &TermKind, h: HandlerId) -> bool {
    let TermKind::Call { callee, args, .. } = t else {
        return false;
    };
    let Some(b) = cx.p.body(body) else {
        return false;
    };
    let ops = match callee {
        weft_ir::Callee::Value(f) => std::iter::once(f).chain(args.iter()).collect::<Vec<_>>(),
        weft_ir::Callee::Fn(..) => args.iter().collect(),
    };
    let mut any = false;
    for op in ops {
        match op {
            weft_ir::Operand::Const(weft_ir::Const::Fn(..)) => return false,
            weft_ir::Operand::Const(_) => {}
            weft_ir::Operand::Copy(q) | weft_ir::Operand::Move(q) => {
                let fns = b
                    .local(q.local)
                    .is_none_or(|d| crate::props::ir_has_fns(cx.tys, d.ty));
                if !fns {
                    continue;
                }
                if !q.proj.is_empty()
                    || !crate::factgen::frames::made_outside(cx.p, cx.sums, (body, q.local), h, 0)
                {
                    return false;
                }
                any = true;
            }
        }
    }
    any
}

/// Notes the local handlers that the function values of the run node at
/// block `block` of body `body` reach with their effects (plan stage R0z
/// O97B, part 2, `crate::factgen::frames::ValueDests`).
///
/// `t` is the call and `env` its capability environment. For each app of a
/// value that a callee runs (kind `Run`), or of a value that the call
/// itself runs (`Callee::Value`), that is not a task run:
///
/// - a function item: its effects through the row, less the effects that a
///   handler of a callee serves around the run (`Applied::handled`);
/// - code of a caller (a parameter, a capture, a result of a run of one):
///   the effects of its stated row, or each local effect if its type states
///   no row, less `Applied::handled`;
/// - a value that the analysis does not know (not one that only stands for
///   a value that a callee gives, `Applied::stand_in`): each local effect;
/// - a closure that a callee made: its effects through the row, less the
///   handlers outside whose handled body each such closure was made (the
///   made-site rule, `made_outside_all`);
/// - a closure of the component: none (it performs through its captured
///   capabilities, or past the function from where it was made).
///
/// The effects go to the destinations of
/// [`crate::factgen::frames::run_dests`]: the handler of the node, or each
/// local handler of the chain if the node can run a value whose handler
/// environment the facts do not know (HENV-SHADOW).
fn note_value_dests(
    cx: &Cx<'_>,
    (body, block): (BodyId, BlockId),
    t: &TermKind,
    env: weft_ir::CapEnvId,
    apps: &[super::transfer::Applied],
) {
    use crate::factgen::frames;
    let p = cx.p;
    let direct = matches!(
        t,
        TermKind::Call {
            callee: weft_ir::Callee::Value(_),
            ..
        }
    );
    let local = frames::local_effects(p, cx.tys, env);
    if local.is_empty() {
        return;
    }
    for a in apps {
        let run = a.kind == super::apply::RunKind::Run;
        if !(run || direct) || a.kind == super::apply::RunKind::OnAbort {
            continue;
        }
        let task = a.task_run.is_some()
            || a.task_how.is_some()
            || a.nested.is_some()
            || a.run.as_ref().is_some_and(|x| x.task || x.in_task);
        if task {
            continue;
        }
        let row = |a: &super::transfer::Applied| -> Vec<String> {
            a.summary
                .performs
                .iter()
                .filter(|pf| matches!(pf.cap, super::summary::CapIface::Row))
                .map(|pf| pf.effect.clone())
                .collect()
        };
        // The effects, and true if `Applied::handled` does not count (a
        // closure that a callee made, and a value that the analysis does not
        // know).
        let mut known = None;
        let (effects, chain): (Vec<String>, bool) = match (a.closure, a.code, a.run.is_some()) {
            (Some(_), _, _) if a.made => (row(a), true),
            (Some(_), _, _) => continue,
            (None, true, false) if a.stand_in => continue,
            (None, true, false) => (local.clone(), true),
            // A capture whose values are all closures that the maker of the
            // closure makes: each one runs with the handlers where it was
            // made, outside the local handlers of this node.
            (None, true, true)
                if a.run
                    .as_ref()
                    .is_some_and(|r| r.capture && capture_only_closures(p, body, r.param)) =>
            {
                continue
            }
            (None, true, true) if a.open_row => match open_param_ops(p, cx.tys, body, a) {
                // The values that the callers give (class U1 of the review).
                Some(m) => {
                    let es = m.keys().cloned().collect();
                    known = Some(m);
                    (es, false)
                }
                None => (local.clone(), false),
            },
            (None, _, _) => (row(a), false),
        };
        for e in effects {
            let ops = a.ops.as_ref().or(known.as_ref()).and_then(|m| m.get(&e));
            if !local.contains(&e) || (!chain && super::summary::handles(&a.handled, &e, ops)) {
                continue;
            }
            // HENV-SHADOW: a value whose handler environment the facts do
            // not know goes to each local handler of the chain
            // (`frames::run_dests`, `frames::henv_unknown`).
            // The made-site rule (issue #120): at a run of a closure whose
            // environment the facts know, the effect goes there.
            let ds = frames::value_run_dests(p, cx.tys, cx.sums, (body, t), env, &e);
            for d in ds {
                let frames::Dest::Handler { handler, .. } = d else {
                    continue;
                };
                // The made-site rule: a closure that a callee made outside
                // the handled body of the handler does not perform to it.
                if a.made && made_outside_all(cx, body, t, handler) {
                    continue;
                }
                for s in serving_paths(p, cx.tys, handler) {
                    if let Served::Local(h) = s {
                        frames::note_value_dest(body, block, h);
                    }
                }
            }
        }
    }
}

/// The row operations of the values that the callers of the function of
/// body `body` give to the parameter that app `a` runs (class U1 of the
/// review of plan stage R0z O97B; [`frames::param_row_ops`]).
///
/// `None` for a capture, a result, a body in a closure, and a walk that
/// does not know.
fn open_param_ops(
    p: &Program,
    tys: &weft_ir::TyTable,
    body: BodyId,
    a: &super::transfer::Applied,
) -> Option<BTreeMap<String, BTreeSet<u32>>> {
    let r = a.run.as_ref().filter(|r| !r.capture && !r.result)?;
    let mut at = Some(body);
    for _ in 0..=p.bodies.len() {
        let b = p.body(at?)?;
        match b.kind {
            BodyKind::Fn(f) => return crate::factgen::frames::param_row_ops(p, tys, f, r.param),
            BodyKind::Closure(_) | BodyKind::Test(_) => return None,
            _ => at = b.parent,
        }
    }
    None
}

/// True if each value of capture `k` of the closure that body `body` is in
/// is a closure that the maker of that closure makes (plan stage R0z O97B,
/// the review of tier 2: `p32947`).
///
/// The capture names a local `L` of a body `M` (through its upvar locals).
/// Each write of `L` in the program is an `Assign` in `M` of a new closure
/// with no projection, no body takes a reference to `L`, and no closure
/// body writes a capture whose source is `L`. A parameter, an upvar local
/// that the walk does not resolve, and each other write give false.
fn capture_only_closures(p: &Program, body: BodyId, k: u32) -> bool {
    use weft_ir::{AggKind, Proj, Rvalue, StmtKind};
    // The closure that `body` is in: the body itself, or a parent of it.
    let mut at = Some(body);
    let mut c = None;
    for _ in 0..=p.bodies.len() {
        let Some(b) = at else { break };
        if let Some(i) = p.closures.iter().position(|d| d.body == b) {
            c = Some(i);
            break;
        }
        at = p.body(b).and_then(|x| x.parent);
    }
    let Some(decl) = c.and_then(|i| p.closures.get(i)) else {
        return false;
    };
    let Some(cap) = decl.captures.get(k as usize) else {
        return false;
    };
    if !matches!(
        cap.mode,
        weft_ir::CaptureMode::ByRef | weft_ir::CaptureMode::ByMove | weft_ir::CaptureMode::Kept
    ) || !cap.source.proj.is_empty()
    {
        return false;
    }
    let Ok(root) = crate::factgen::alpha::owner_local(p, decl.maker, cap.source.local) else {
        return false;
    };
    let user = p
        .body(root.0)
        .and_then(|b| b.local(root.1))
        .is_some_and(|d| matches!(d.kind, LocalKind::User | LocalKind::Temp(_)));
    if !user {
        return false;
    }
    // The owner of the place `pl` of body `b`: `Some(true)` if it is `L`,
    // `None` if the walk does not know it.
    let is_root = |b: BodyId, pl: &Place| -> Option<bool> {
        let d = p.body(b)?.local(pl.local)?;
        if matches!(d.kind, LocalKind::Env) {
            // A write below the environment of a closure body: the source of
            // the capture of its first field.
            let Some(Proj::Field(j)) = pl.proj.first() else {
                return None;
            };
            let cd = p.closures.iter().find(|x| x.body == b)?;
            let src = &cd.captures.get(j.index())?.source;
            let o = crate::factgen::alpha::owner_local(p, cd.maker, src.local).ok()?;
            return Some(o == root);
        }
        if matches!(d.kind, LocalKind::CopyEnv(_)) {
            return None;
        }
        let o = crate::factgen::alpha::owner_local(p, b, pl.local).ok()?;
        Some(o == root)
    };
    for (bi, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        for blk in &b.blocks {
            for st in &blk.stmts {
                let (pl, rv) = match &st.kind {
                    StmtKind::Assign(pl, rv) => (pl, Some(rv)),
                    StmtKind::Drop(pl) | StmtKind::Uninit(pl) => (pl, None),
                    _ => {
                        continue;
                    }
                };
                if let Some(Rvalue::Ref(r)) = rv {
                    if is_root(bid, r) != Some(false) {
                        return false;
                    }
                }
                match is_root(bid, pl) {
                    Some(false) => {}
                    None => return false,
                    Some(true) => {
                        let closure = matches!(rv, Some(Rvalue::Aggregate(AggKind::Closure(_), _)));
                        if bid != root.0 || !pl.proj.is_empty() || !closure {
                            return false;
                        }
                    }
                }
            }
            let dest = match &blk.term.kind {
                TermKind::Call { dest, .. }
                | TermKind::Perform { dest, .. }
                | TermKind::Resume { dest, .. }
                | TermKind::Handle { dest, .. }
                | TermKind::Scope { dest, .. }
                | TermKind::Join { dest, .. }
                | TermKind::Fork { dest, .. }
                | TermKind::IterNext { dest, .. } => Some(dest),
                TermKind::Spawn { dest, .. } => dest.as_ref(),
                _ => None,
            };
            if let Some(d) = dest {
                if is_root(bid, d) != Some(false) {
                    return false;
                }
            }
        }
    }
    true
}

/// True if clause body `cb` has a resume point.
///
/// It is a `Resume` of its own blocks, a runtime resume node (plan stage R0z
/// Z4b, [`resume_term`]), or a `scope` whose scope body has one (plan stage
/// R0z Z5, [`resume_scope`]).
pub fn has_resume(p: &Program, cb: BodyId) -> bool {
    p.body(cb).is_some_and(|b| {
        b.blocks.iter().enumerate().any(|(i, blk)| {
            let k = BlockId(u32::try_from(i).unwrap_or(u32::MAX));
            !blk.cleanup
                && (resume_term(p, cb, k, &blk.term.kind)
                    || resume_scope(p, cb, &blk.term.kind, cb).is_some())
        })
    })
}

/// True if a call can run the clauses of handler `h` (plan stage F15).
///
/// No parameter and no result of an operation of a clause of the handler
/// holds a function value, and a result
/// holds no reference if the clause can resume: the values that a clause
/// gives back to the callee hold no place of the site. A parameter can
/// hold a reference: it points into the places that the callee gives
/// ([`given`]).
pub fn given_ops(p: &Program, tys: &weft_ir::TyTable, h: HandlerId) -> bool {
    let Some(hd) = p.handlers.get(h.index()) else {
        return false;
    };
    let Some(e) = tys.effects().get(hd.effect.index()) else {
        return false;
    };
    // An effect has no type parameter, so no type of an operation names one
    // (the part of follow-up F16.3 for type parameters, plan stage F20).
    let no_fns = |t: weft_ir::TyId| {
        let pr = crate::props::ir_props(tys, t);
        !pr.callable && !crate::props::ir_has_fns(tys, t)
    };
    hd.clauses.iter().all(|&(op, c)| {
        e.ops.get(op.index()).is_some_and(|o| {
            o.params.iter().all(|&t| no_fns(t))
                && no_fns(o.ret)
                && (!crate::props::ir_props(tys, o.ret).holds_refs || !has_resume(p, c))
        })
    })
}

/// True if a parameter of an operation of a clause of handler `h` can hold
/// a reference: a call that runs the clause gives it places ([`given`]).
pub fn gives_refs(p: &Program, tys: &weft_ir::TyTable, h: HandlerId) -> bool {
    let Some(hd) = p.handlers.get(h.index()) else {
        return false;
    };
    let Some(e) = tys.effects().get(hd.effect.index()) else {
        return false;
    };
    hd.clauses.iter().any(|(op, _)| {
        e.ops.get(op.index()).is_some_and(|o| {
            o.params
                .iter()
                .any(|&t| crate::props::ir_props(tys, t).holds_refs)
        })
    })
}

/// The places that a call gives to the parameters of the clauses that it
/// runs (plan stage F15).
///
/// The callee performs through the capability of a caller, so the arguments
/// of the operation are places that it can name: a local of its frame (the
/// callee frame root of the call, `docs/ir.md` 6.3, which ends at the
/// `FrameEnd` of the call and on each abort path; only if the summary of
/// the callee says that it can give one, `Summary::gives_frame`), and the
/// places that the
/// arguments of the call reach (the places of each argument, the places
/// that its references point into, the places that the references behind
/// them point into, and the `rc` groups that they reach). Each one is a
/// wildcard place: the callee can
/// give a place below it. `st` is the state before call `t` of block
/// `block` of body `body`. Empty for a call of a function value (it runs
/// no local clause).
///
/// # Errors
///
/// The errors of σ.
pub fn given(
    cx: &mut Cx<'_>,
    body: BodyId,
    block: BlockId,
    st: &State,
    t: &TermKind,
) -> Result<Given, AlphaError> {
    if let TermKind::Call {
        callee: weft_ir::Callee::Value(f),
        args,
        ..
    } = t
    {
        return given_value(cx, (body, block), st, t, (f, args));
    }
    let TermKind::Call {
        callee: weft_ir::Callee::Fn(f, targs),
        args,
        ..
    } = t
    else {
        return Ok(Given::default());
    };
    let p = cx.p;
    let decl = p
        .fns
        .get(f.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no function f{}", f.0)))?;
    let inst = transfer::run_inst(body, block);
    let s = super::apply::sigma(cx, body, st, decl, targs, args, inst)?;
    // The callee frame root, if the callee can give a place of its frame
    // to an operation (`Summary::gives_frame`).
    // A function value that the callee runs and that performs through a
    // captured capability gives the places that it reads, and a place of
    // its frame (plan stage F16).
    let app = cap_given(cx, (body, block), st)?;
    let app_places = app.places;
    let closed = app.closed;
    let gives = app.frame || cx.sums.get(*f).map_or(true, |x| x.gives_frame);
    let frame = gives.then(|| cx.roots.frame(cx.facts, inst, &decl.name));
    // The `rc` objects that the arguments reach: a place in one is a place
    // of the group root of its type, not a place below the argument.
    let mut groups = Vec::new();
    for &t in &s.tys {
        for inner in transfer::rc_inners(cx.tys, t) {
            groups.push(cx.roots.group(cx.tys, cx.facts, inner));
        }
    }
    // The places of each argument, with the callee root of its parameter
    // (`call_arg`): a change through a place that the callee gives is a
    // change through that parameter (W0312, as for a call).
    let sum_roots: Vec<u32> = cx
        .sums
        .get(*f)
        .map(|x| x.params.iter().map(|q| q.root).collect())
        .unwrap_or_default();
    // A closure literal argument gives an operation only the places that
    // its performs read if each run of the call is sealed ([`cap_given`]):
    // the callee cannot get a reference into the environment of the
    // closure. A callee that performs through its row stays on the
    // wildcard places.
    let quiet = closed
        && cx.sums.get(*f).is_ok_and(|x| {
            x.performs
                .iter()
                .all(|pf| matches!(pf.cap, super::summary::CapIface::Cap(_)))
        });
    let mut sealed: Vec<bool> = Vec::new();
    for a in args {
        sealed.push(quiet && closure_literal(cx, body, st, a)?);
    }
    let mut roots: Vec<(weft_facts::PlaceId, u32)> = Vec::new();
    let mut exact: Vec<weft_facts::PlaceId> = Vec::new();
    for i in 0..args.len() {
        let root = sum_roots
            .get(i)
            .copied()
            .unwrap_or_else(|| crate::roots::param(i));
        let of = |v: &Vec<Vec<weft_facts::PlaceId>>| v.get(i).cloned().unwrap_or_default();
        let env = sealed.get(i).copied().unwrap_or(false);
        for q in of(&s.args)
            .into_iter()
            .chain(of(&s.values))
            .chain(of(&s.helds))
        {
            let w = cx.facts.wildcard(q);
            roots.push((w, root));
            if !env {
                exact.push(w);
            }
        }
    }
    for &q in &app_places {
        roots.push((q, crate::roots::STORED));
        exact.push(q);
    }
    // A run of a closure that can hand out a place of its environment
    // (`both(|x| put(x), || &v[0])`) gives the callee the places that the
    // environment points into, not only its cells (hole hunt round 40).
    // The callee can also perform the two operations itself.
    let mut runs = performs_row(cx, *f);
    for a in args {
        for q in handed_out(cx, body, st, a)? {
            roots.push((q, crate::roots::STORED));
            exact.push(q);
        }
        runs |= has_giver(cx, body, a)? || is_performer(cx, body, st, a)?;
    }
    for q in given_again(cx, body, st, (t, runs))? {
        roots.push((q, crate::roots::STORED));
        exact.push(q);
    }
    roots.sort();
    roots.dedup();
    let others: Vec<weft_facts::PlaceId> = groups
        .into_iter()
        .chain(frame)
        .map(|q| cx.facts.wildcard(q))
        .collect();
    let mut places: Vec<weft_facts::PlaceId> = roots
        .iter()
        .map(|&(q, _)| q)
        .chain(others.iter().copied())
        .collect();
    places.sort();
    places.dedup();
    exact.extend(others);
    exact.sort();
    exact.dedup();
    let exact = (sealed.iter().any(|&x| x) && exact.len() < places.len()).then_some(exact);
    let mut deps: Vec<weft_facts::PlaceId> = s.deps.into_iter().flatten().collect();
    deps.sort();
    deps.dedup();
    let frame = frame.map(|q| cx.facts.wildcard(q));
    Ok(Given {
        places,
        deps,
        roots,
        plain: BTreeSet::new(),
        frame,
        exact,
    })
}

/// True if operand `op` of body `body` in state `st` is a function value
/// that can only be closure literals of the component.
///
/// # Errors
///
/// The errors of α.
fn closure_literal(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    op: &Operand,
) -> Result<bool, AlphaError> {
    let ty = match op {
        Operand::Copy(q) | Operand::Move(q) => transfer::place_ty(cx, body, q)?,
        Operand::Const(_) => return Ok(false),
    };
    if !crate::props::ir_props(cx.tys, ty).callable || hands_out(cx.tys, ty) {
        return Ok(false);
    }
    let fns = transfer::operand(cx, body, st, op)?.flat().fns;
    Ok(!fns.is_empty() && fns.iter().all(|x| matches!(x, super::FnVal::Closure(_))))
}

/// [`given`] for a call of a function value `f` with the arguments `args`
/// (plan stage F16): a closure that performs through a captured capability
/// gives the clause a local of its frame (the frame root of the run node),
/// or a place that its arguments or its environment reach (each as a
/// wildcard place).
///
/// A closure literal of the component that runs no function value, and
/// that performs only through captured capabilities, gives a reference
/// parameter of a clause only the places that its performs read
/// ([`cap_given`]), not each place below its environment
/// ([`Given::exact`]).
///
/// # Errors
///
/// The errors of α.
fn given_value(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    st: &State,
    t: &TermKind,
    (f, args): (&Operand, &[Operand]),
) -> Result<Given, AlphaError> {
    let inst = transfer::run_inst(body, block);
    let mut roots: Vec<(weft_facts::PlaceId, u32)> = Vec::new();
    // The places that the environments of the arguments reach.
    let mut known: BTreeSet<weft_facts::PlaceId> = BTreeSet::new();
    let app = cap_given(cx, (body, block), st)?;
    let mut runs = app.row;
    for a in args {
        runs |= has_giver(cx, body, a)? || is_performer(cx, body, st, a)?;
    }
    for q in given_again(cx, body, st, (t, runs))? {
        roots.push((q, crate::roots::STORED));
    }
    for (i, a) in args.iter().enumerate() {
        let root = crate::roots::param(i);
        for q in transfer::reach_refs(cx, body, st, a)? {
            let w = cx.facts.wildcard(q);
            known.insert(w);
            roots.push((w, root));
        }
    }
    // The closure can give the operation its own parameter: the places below
    // the argument that its summary names (part `gives`). If it gives a place
    // of its frame, a local there can hold the references of each parameter:
    // the places that the references of each argument point into, and the
    // places that the references there point into, as for a call of a
    // function ([`given`]).
    let params = transfer::value_params(cx, body, f);
    let mut plain = BTreeSet::new();
    let n = params.len().min(args.len());
    // As for a call of a function ([`given`], hole hunt round 40).
    for (i, a) in args.iter().enumerate() {
        for q in handed_out(cx, body, st, a)? {
            roots.push((q, crate::roots::param(i)));
            if !known.contains(&q) {
                plain.insert(q);
            }
        }
    }
    let s = super::apply::sigma_with(
        cx,
        body,
        st,
        params.get(..n).unwrap_or_default(),
        args.get(..n).unwrap_or_default(),
        inst,
    )?;
    let mut groups = Vec::new();
    for (q, root) in app.args {
        roots.push((q, root));
        if !known.contains(&q) {
            plain.insert(q);
        }
    }
    for i in (0..n).filter(|_| app.frame || app.row) {
        let root = crate::roots::param(i);
        for inner in s
            .tys
            .get(i)
            .map(|&t| transfer::rc_inners(cx.tys, t))
            .unwrap_or_default()
        {
            groups.push(cx.roots.group(cx.tys, cx.facts, inner));
        }
        let of = |v: &Vec<Vec<weft_facts::PlaceId>>| v.get(i).cloned().unwrap_or_default();
        for q in of(&s.values).into_iter().chain(of(&s.helds)) {
            let w = cx.facts.wildcard(q);
            roots.push((w, root));
            if !known.contains(&w) {
                plain.insert(w);
            }
        }
    }
    // The places of a perform of the closure are exact places: the perform
    // lends them (plan stage F16).
    let closed = app.closed;
    for q in app.places {
        plain.remove(&q);
        roots.push((q, crate::roots::STORED));
    }
    // The frame of the closure, if the closure can give a place of it.
    let frame = app.frame.then(|| {
        let frame = cx.roots.frame(cx.facts, inst, "the closure");
        cx.facts.wildcard(frame)
    });
    let groups: Vec<weft_facts::PlaceId> =
        groups.into_iter().map(|q| cx.facts.wildcard(q)).collect();
    // The places without the environment of the closure ([`Given::exact`]).
    let mut exact: Vec<weft_facts::PlaceId> = roots.iter().map(|&(q, _)| q).collect();
    exact.extend(groups.iter().copied());
    exact.extend(frame);
    exact.sort();
    exact.dedup();
    for q in transfer::reach_refs(cx, body, st, f)? {
        roots.push((cx.facts.wildcard(q), crate::roots::STORED));
    }
    roots.sort();
    roots.dedup();
    let mut places: Vec<weft_facts::PlaceId> = roots.iter().map(|&(q, _)| q).collect();
    places.extend(groups);
    places.extend(frame);
    places.sort();
    places.dedup();
    let literal = closure_literal(cx, body, st, f)?;
    let mut deps: Vec<weft_facts::PlaceId> = s.deps.into_iter().flatten().collect();
    deps.sort();
    deps.dedup();
    Ok(Given {
        places,
        deps,
        roots,
        plain,
        frame,
        exact: (closed && literal).then_some(exact),
    })
}

/// What the function values of a run node give to the clauses of the handlers
/// of their captured capabilities ([`cap_given`]).
#[derive(Debug, Default)]
struct CapGiven {
    /// A value can give a place of its frame, or of the frame of the callee
    /// that runs it.
    frame: bool,
    /// A value performs through its row (a function item): it can give each
    /// argument.
    row: bool,
    /// The places that the values read or change (a perform gives a place
    /// that it reads).
    places: Vec<weft_facts::PlaceId>,
    /// The places below the arguments that a value can give
    /// (`Summary::gives`), each with the callee root of its parameter.
    args: Vec<(weft_facts::PlaceId, u32)>,
    /// True if each value is not code of a caller, runs no function value
    /// and performs only through a captured capability ([`sealed_run`]):
    /// then `places` are all the places of the environments that they can
    /// give to an operation.
    closed: bool,
}

/// True if place `q` is a place of the frame of a callee.
fn in_frame(cx: &Cx<'_>, q: weft_facts::PlaceId) -> bool {
    matches!(
        cx.roots.role(cx.facts.place(q).root),
        Some(crate::factgen::alpha::Role::Frame(_))
    )
}

/// What the function values that the run node of block `block` applies
/// give to the clauses of the handlers of their captured capabilities (plan
/// stage F16).
fn cap_given(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    st: &State,
) -> Result<CapGiven, AlphaError> {
    let Some(t) =
        cx.p.body(body)
            .and_then(|b| b.blocks.get(block.index()))
            .map(|b| b.term.kind.clone())
    else {
        return Ok(CapGiven::default());
    };
    let apps = match &t {
        TermKind::Call {
            callee: weft_ir::Callee::Value(f),
            args,
            dest,
            ..
        } => transfer::value_out(cx, body, block, st, f, args, dest)?.apps,
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, targs),
            args,
            dest,
            ..
        } => transfer::call_out(cx, body, block, st, *f, targs, args, dest)?.apps,
        _ => return Ok(CapGiven::default()),
    };
    let mut gives = false;
    let mut by_row = false;
    let mut out = Vec::new();
    let mut given = Vec::new();
    let closed = apps.iter().all(|a| !a.code && sealed_run(&a.summary));
    for a in &apps {
        // Code of a caller can give each place that it has.
        gives |= a.code;
        let cap = a
            .summary
            .performs
            .iter()
            .any(|pf| matches!(pf.cap, super::summary::CapIface::Cap(_)));
        // A value that performs through its row is a function item (`run(h)`),
        // or a closure of a function whose row has the effect.
        if a.summary.performs.is_empty() {
            continue;
        }
        gives |= a.summary.gives_frame;
        if !cap {
            by_row |= a.kind == super::apply::RunKind::Item;
            // The callee can run the value with a place of its own frame.
            let args = a.sigma.args.iter().chain(&a.sigma.helds).flatten();
            gives |= args.copied().any(|q| in_frame(cx, q));
        }
        for r in &a.summary.gives {
            let (super::summary::IRoot::Param(i) | super::summary::IRoot::Held(i)) = r.root else {
                continue;
            };
            let root = crate::roots::param(usize::try_from(i).unwrap_or(usize::MAX));
            let ps = super::apply::iplaces(cx, &a.sigma, r)?;
            // The callee can run the value with a place of its own frame:
            // the value can give its parameter to the operation.
            gives |= ps.iter().any(|&q| in_frame(cx, q));
            given.extend(ps.into_iter().map(|q| (q, root)));
        }
        if !cap {
            continue;
        }
        // A place of a parameter is a place of an argument: the call gives
        // it with the root of its parameter.
        let env = |r: &&super::summary::IPlace| {
            matches!(
                r.root,
                super::summary::IRoot::CaptureCell(_)
                    | super::summary::IRoot::Capture(_)
                    | super::summary::IRoot::CaptureHeld(_)
                    | super::summary::IRoot::CaptureDeep(_)
            )
        };
        let places: Vec<&super::summary::IPlace> = a
            .summary
            .reads
            .iter()
            .chain(&a.summary.lends)
            .chain(a.summary.muts.iter().map(|m| &m.0))
            .filter(env)
            .collect();
        for r in places {
            out.extend(super::apply::iplaces(cx, &a.sigma, r)?);
        }
    }
    out.sort();
    out.dedup();
    Ok(CapGiven {
        frame: gives,
        row: by_row,
        places: out,
        args: given,
        closed,
    })
}

/// True if a run with summary `s` can give an operation only the places
/// that its performs read: it runs no function value, it performs only
/// through captured capabilities, and it gives no reference to its caller
/// (no result with a reference, no store into a place of the caller).
fn sealed_run(s: &super::summary::Summary) -> bool {
    s.runs.is_empty()
        && s.performs
            .iter()
            .all(|pf| matches!(pf.cap, super::summary::CapIface::Cap(_)))
        && s.stores.is_empty()
        && s.puts.is_empty()
        && s.put_fns.is_empty()
        && s.ret.places.is_empty()
        && s.ret.parts.is_empty()
        && s.ret.flows.is_empty()
        && s.ret.fns.is_empty()
        && !s.ret.given
}

/// True if argument `a` is or holds a function value whose run can hand out
/// a reference ([`hands_out`]).
fn has_giver(cx: &mut Cx<'_>, body: BodyId, a: &Operand) -> Result<bool, AlphaError> {
    let ty = match a {
        Operand::Copy(q) | Operand::Move(q) => transfer::place_ty(cx, body, q)?,
        Operand::Const(weft_ir::Const::Fn(..)) => return Ok(true),
        Operand::Const(_) => return Ok(false),
    };
    Ok(crate::props::ir_has_fns(cx.tys, ty) && hands_out(cx.tys, ty))
}

/// The places that a clause of call `t` gives back and that the callee can
/// give to a clause again (hole hunt round 40): `both(|x| put(x), || get())`
/// runs the second value and gives its result to the first one. `runs` is
/// true if an argument of the call can hand out a reference, or if the callee
/// performs operations itself (`fn copy() / E { put(get()) }`). A closure that
/// calls such a function counts too ([`passes_result`]).
fn given_again(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    (t, runs): (&TermKind, bool),
) -> Result<Vec<weft_facts::PlaceId>, AlphaError> {
    let p = cx.p;
    let hs = call_handlers(cx, body, t);
    let ops: Vec<_> = hs.iter().flat_map(|&h| ref_ops(p, cx.tys, h)).collect();
    if ops.is_empty() || !hs.iter().any(|&h| op_gets_refs(p, cx.tys, h)) {
        return Ok(Vec::new());
    }
    if !runs && !passes_result(cx, &hs)? {
        return Ok(Vec::new());
    }
    clauses_back(cx, st, body, ops, None)
}

/// True if function `f` performs operations through its row.
fn performs_row(cx: &Cx<'_>, f: weft_ir::FnId) -> bool {
    cx.sums.get(f).map_or(true, |x| {
        x.performs
            .iter()
            .any(|pf| matches!(pf.cap, super::summary::CapIface::Row))
    })
}

/// True if operand `o` names a function that performs operations through its
/// row.
fn performer(cx: &Cx<'_>, o: &Operand) -> bool {
    matches!(o, Operand::Const(weft_ir::Const::Fn(f, _)) if performs_row(cx, *f))
}

/// True if argument `a` can be a function that performs (`app(copy)`).
fn is_performer(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    a: &Operand,
) -> Result<bool, AlphaError> {
    let fns = transfer::operand(cx, body, st, a)?.flat().fns;
    Ok(fns
        .iter()
        .any(|f| matches!(f, super::FnVal::Item(f, _) if performs_row(cx, *f))))
}

/// True if a closure that captures the capability of a handler of `hs` calls a
/// function that can give the result of one operation to another one: a
/// function that performs, or one that gets a function value that can hand out
/// a reference ([`has_giver`]).
fn passes_result(cx: &mut Cx<'_>, hs: &[HandlerId]) -> Result<bool, AlphaError> {
    let p = cx.p;
    for (bi, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        if !crate::factgen::frames::captured_handlers(p, cx.tys, bid)
            .iter()
            .any(|h| hs.contains(h))
        {
            continue;
        }
        for blk in &b.blocks {
            // The closure can give such a function to a callee (`app(copy)`).
            let names = blk.stmts.iter().any(|x| match &x.kind {
                weft_ir::StmtKind::Assign(_, weft_ir::Rvalue::Use(o)) => performer(cx, o),
                weft_ir::StmtKind::Assign(_, weft_ir::Rvalue::Aggregate(_, os)) => {
                    os.iter().any(|o| performer(cx, o))
                }
                _ => false,
            });
            if names {
                return Ok(true);
            }
            let TermKind::Call { callee, args, .. } = &blk.term.kind else {
                continue;
            };
            if matches!(callee, weft_ir::Callee::Fn(f, _) if performs_row(cx, *f)) {
                return Ok(true);
            }
            for a in args {
                if has_giver(cx, bid, a)? {
                    return Ok(true);
                }
            }
        }
    }
    Ok(false)
}

/// The wildcard places that the environment of argument `a` points into, if
/// a run of the argument can hand them out ([`hands_out`]).
fn handed_out(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    a: &Operand,
) -> Result<BTreeSet<weft_facts::PlaceId>, AlphaError> {
    let mut out = BTreeSet::new();
    let ty = match a {
        Operand::Copy(q) | Operand::Move(q) => transfer::place_ty(cx, body, q)?,
        Operand::Const(_) => return Ok(out),
    };
    if !crate::props::ir_has_fns(cx.tys, ty) || !hands_out(cx.tys, ty) {
        return Ok(out);
    }
    let env: Vec<weft_facts::PlaceId> =
        transfer::reach_refs(cx, body, st, a)?.into_iter().collect();
    // A `ByRef` capture points to the cell of a variable: the places are
    // those of the value of the variable now.
    let (cells, held) = transfer::cell_values(cx, st, &env)?;
    let mut at: Vec<weft_facts::PlaceId> = env;
    at.extend(cells);
    at.extend(held);
    at.extend(super::apply::held_closure(cx, st, &at));
    for q in at {
        out.insert(cx.facts.wildcard(q));
    }
    Ok(out)
}

/// Returns true if a run of a function value of type `ty` can hand a place of
/// its environment to the code that runs it: the result can hold a reference
/// or a function value, or a parameter has a container of them (`|t| t.push(&v[0])`).
fn hands_out(tys: &weft_ir::TyTable, ty: weft_ir::TyId) -> bool {
    let carries = |t: weft_ir::TyId| {
        crate::props::ir_props(tys, t).holds_refs || crate::props::ir_has_fns(tys, t)
    };
    let Some(weft_ir::Ty::Fn(f)) = tys.try_get(ty) else {
        return true;
    };
    carries(f.ret)
        || f.params.iter().any(|&t| match tys.try_get(t) {
            Some(weft_ir::Ty::Ref(inner)) => carries(*inner),
            _ => crate::props::ir_has_fns(tys, t) || super::sig::byval_refs(tys, t),
        })
}

/// The places that a call gives to the clauses that it runs ([`given`]).
#[derive(Clone, Debug, Default)]
pub struct Given {
    /// The wildcard places that a parameter of a clause can point into.
    pub places: Vec<weft_facts::PlaceId>,
    /// The handle places `h.*` of the `Rc` handles on the way to the
    /// arguments of the call.
    pub deps: Vec<weft_facts::PlaceId>,
    /// The given places of the arguments, each with the callee root of its
    /// parameter.
    pub roots: Vec<(weft_facts::PlaceId, u32)>,
    /// The places in `roots` that only the references of the arguments of a
    /// call of a function value give (not the environment of a value).
    pub plain: BTreeSet<weft_facts::PlaceId>,
    /// The wildcard place of the callee frame root, if the callee can give
    /// a place of its frame.
    pub frame: Option<weft_facts::PlaceId>,
    /// The places for a parameter whose type has no function part, if they
    /// are fewer than [`Given::places`]: a closure literal that runs no
    /// function value gives only the places that its performs read, the
    /// places that its arguments reach and the places of its frame (see
    /// [`given`]). A function value in such a parameter is not possible, so
    /// the environments of the closures are not necessary.
    pub exact: Option<Vec<weft_facts::PlaceId>>,
}

impl Given {
    /// The places for a parameter whose type can hold a reference but has
    /// no function part ([`Given::exact`]).
    fn plain_places(&self) -> &[weft_facts::PlaceId] {
        self.exact.as_deref().unwrap_or(&self.places)
    }

    /// The state `st` where the clauses run: a reference that the callee
    /// keeps in its frame can point into each given place (a parameter of
    /// a clause can point into a local of the callee that holds one).
    pub fn state(&self, st: &State) -> State {
        let mut out = st.clone();
        if let Some(f) = self.frame {
            out.store_behind(f, self.places.iter().copied());
        }
        out
    }

    /// The value of each parameter of clause body `cb`: a parameter whose
    /// type can hold a reference points into the given places.
    ///
    /// # Errors
    ///
    /// Returns [`AlphaError::BadPlace`] for a clause body that does not
    /// exist.
    pub fn values(&self, cx: &Cx<'_>, cb: BodyId) -> Result<Vec<Tree>, AlphaError> {
        let b = body_of(cx.p, cb)?;
        Ok(b.params
            .iter()
            .map(|&l| {
                let refs = b
                    .local(l)
                    .is_some_and(|d| crate::props::ir_props(cx.tys, d.ty).holds_refs);
                // A function value of the callee (stage R0h, D3 form P): in the
                // clause it is code of a caller whose environment is the
                // places that the call gives, so a run of it lends them.
                let fns = b.local(l).is_some_and(|d| {
                    crate::props::ir_props(cx.tys, d.ty).callable
                        || crate::props::ir_has_fns(cx.tys, d.ty)
                });
                if fns {
                    let mut v = AbsVal::refs(self.places.iter().copied());
                    v.fns.insert(super::FnVal::Unknown);
                    Tree::leaf(v)
                } else if refs {
                    Tree::leaf(AbsVal::refs(self.plain_places().iter().copied()))
                } else {
                    Tree::leaf(AbsVal::plain())
                }
            })
            .collect())
    }

    /// σ of each parameter of clause body `cb` in the facts: the given
    /// places for a parameter whose type can hold a reference (its places
    /// and what the references behind it point into), else none.
    pub fn sigma(
        &self,
        p: &Program,
        tys: &weft_ir::TyTable,
        cb: BodyId,
    ) -> (Vec<Vec<weft_facts::PlaceId>>, Vec<Vec<weft_facts::PlaceId>>) {
        let Some(b) = p.body(cb) else {
            return (Vec::new(), Vec::new());
        };
        let mut args = Vec::new();
        let mut deps = Vec::new();
        for &l in &b.params {
            let refs = b
                .local(l)
                .is_some_and(|d| crate::props::ir_props(tys, d.ty).holds_refs);
            let fns = b.local(l).is_some_and(|d| {
                crate::props::ir_props(tys, d.ty).callable || crate::props::ir_has_fns(tys, d.ty)
            });
            args.push(if refs && fns {
                self.places.clone()
            } else if refs {
                self.plain_places().to_vec()
            } else {
                Vec::new()
            });
            deps.push(if refs { self.deps.clone() } else { Vec::new() });
        }
        (args, deps)
    }
}

/// The values of the clauses of the local handlers that a call aborts to.
///
/// For each local handler that call `t` of body `body` can abort to: the
/// values of its clauses where they end with no `resume`, from the state
/// `st` before the call (the value of the `handle` after the abort).
///
/// # Errors
///
/// The errors of the transfer functions.
pub fn call_landings(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    st: &State,
    t: &TermKind,
) -> Result<Vec<(HandlerId, Tree)>, AlphaError> {
    let p = cx.p;
    let mut out = Vec::new();
    // Only the handlers whose clauses the call can run ([`run_handlers`], as
    // the clause runs of [`call_clauses`]): a run of a function value that runs
    // no clause gives no values to the parameters of a clause (plan stage R0z
    // Z6, the review: else the run of a closure that holds a reference gave
    // that reference to a function-typed parameter of each reachable clause).
    let hs = run_handlers(cx, body, block, t);
    if hs.is_empty() {
        return Ok(out);
    }
    let gv = given(cx, body, block, st, t)?;
    let ops = crate::factgen::frames::call_row_ops(p, cx.tys, body, t);
    let runs = clause_runs(cx, (body, block), t, (&hs, ops.as_ref()), (st, &gv))?;
    for h in hs {
        let mut v = Tree::none();
        for (_, _, run) in runs.iter().filter(|(g, ..)| *g == h) {
            v.join(&run.landing);
        }
        out.push((h, v));
    }
    Ok(out)
}

/// The clauses that a call runs (plan stages F14, F15).
///
/// After the transfer of call `t` of block `block` of body `body`, each
/// clause of each local handler that the callee can perform through (or
/// fail to) runs up to its resume points from the state `st` after the
/// call. A parameter that can hold a reference points into the places that
/// the call gives ([`given`], from the state `before` the call). The state
/// after the call is the join of `st` and the states at the resume points.
///
/// # Errors
///
/// The errors of the transfer functions, and [`AlphaError::Later`] for a
/// clause whose operation gives a function value or a reference back to
/// the callee ([`given_ops`]).
pub fn call_clauses(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    before: Option<&State>,
    st: &mut State,
    t: &TermKind,
) -> R {
    let p = cx.p;
    let mut hs = call_handlers(cx, body, t);
    // The guard of the weak form of a perform through the row (stage
    // R0k-a, `transfer::note_weak_call`).
    if transfer::weak_row_ops() {
        let served: BTreeSet<String> = hs
            .iter()
            .filter_map(|h| p.handlers.get(h.index()))
            .filter_map(|d| cx.tys.effects().get(d.effect.index()))
            .map(|e| e.identity.clone())
            .collect();
        // The summaries that the call runs: the callee, the values that a
        // call of a function value can run, and the closures and the items
        // that the call gives to its callee (the callee can run them).
        let from = before.cloned().unwrap_or_else(|| st.clone());
        let mut callees: Vec<transfer::WeakKey> = Vec::new();
        let key = |g: &super::FnVal| match g {
            super::FnVal::Item(f, _) => Some(transfer::WeakKey::Fn(*f)),
            super::FnVal::Closure(c) | super::FnVal::Made(c, _) => {
                Some(transfer::WeakKey::Closure(*c))
            }
            _ => None,
        };
        if let TermKind::Call { callee, args, .. } = t {
            match callee {
                weft_ir::Callee::Fn(f, _) => callees.push(transfer::WeakKey::Fn(*f)),
                weft_ir::Callee::Value(v) => {
                    callees.extend(
                        transfer::reach_fns(cx, body, &from, v)?
                            .iter()
                            .filter_map(key),
                    );
                }
            }
            for a in args {
                callees.extend(
                    transfer::reach_fns(cx, body, &from, a)?
                        .iter()
                        .filter_map(key),
                );
            }
        }
        transfer::note_weak_call(p, body, &callees, &served)?;
    }
    // A call of a function value runs no clause of a local handler when each
    // value that it can run is known and none performs the effect of the
    // handler or runs a function value (stage R0k-a: a closure that a clause
    // gives back with `resume`, `k06_d3_once_ok`). A `Fail` handler stays: a
    // value can fail with no perform.
    if matches!(
        t,
        TermKind::Call {
            callee: weft_ir::Callee::Value(_),
            ..
        }
    ) {
        let from = before.cloned().unwrap_or_else(|| st.clone());
        let mut keep = Vec::new();
        for h in hs {
            let fail = p
                .handlers
                .get(h.index())
                .and_then(|d| cx.tys.effects().get(d.effect.index()))
                .is_some_and(|e| e.identity == crate::factgen::frames::FAIL);
            if fail
                || crate::factgen::frames::value_dest(body, block, h)
                || call_performs(cx, body, &from, t, h)?
            {
                cx.hx.no_clause.remove(&(body, block, h));
                keep.push(h);
            } else {
                cx.hx.no_clause.insert((body, block, h));
            }
        }
        hs = keep;
    }
    if hs.is_empty() {
        return Ok(());
    }
    // The clause can run before the callee changes a variable: the values
    // before the call are possible too.
    let mut start = st.clone();
    if let Some(b) = before {
        start.join_values(b, &|f| transfer::once_value(p, f), true);
    }
    let gv = given(cx, body, block, before.unwrap_or(&start), t)?;
    // A clause runs while the callee waits, and a clause with no `resume`
    // ends the callee: a task handle that the call takes is lost there,
    // unless the callee joins it on each path of an abort (part
    // `abort_joins`; R2-2, follow-up F19.4).
    if let Some(b) = before {
        let ts = transfer::given_tasks(cx, body, b, t, true);
        if !ts.is_empty() {
            start.lose_tasks(ts);
        }
    }
    let mut abort: Option<State> = None;
    // The function values that the clauses give back to the callee with
    // `resume` (stage R0h, D3 form F), and what their values point into.
    let mut back_fns: BTreeSet<super::FnVal> = BTreeSet::new();
    let mut back_refs: BTreeSet<weft_facts::PlaceId> = BTreeSet::new();
    // Only the clauses of the operations that the call can perform (plan
    // stage R0z P-OP).
    let ops = crate::factgen::frames::call_row_ops(p, cx.tys, body, t);
    for (h, op, run) in clause_runs(cx, (body, block), t, (&hs, ops.as_ref()), (&start, &gv))? {
        if op_gives_refs(p, cx.tys, h, op) {
            let refs = run.value.flat().refs;
            if !refs.is_empty() {
                cx.hx
                    .back_refs
                    .entry((body, block))
                    .or_default()
                    .extend(refs);
            }
        }
        if op_gives_fns(p, cx.tys, h, op)
            && call_performs(cx, body, before.unwrap_or(&start), t, h)?
        {
            // The run of the clause stops at its first `resume`: the
            // values of a later `resume` of a `multi` operation are not in
            // it (the review of R0k: `rv_p09_d3_multi`).
            if op_multi(p, cx.tys, h, op) {
                return Err(AlphaError::Later(GIVES_BACK));
            }
            let v = run.value.flat();
            back_fns.extend(v.fns.iter().cloned());
            back_refs.extend(v.refs.iter().copied());
        }
        if let Some(a) = run.after {
            st.join(&a);
        }
        if let Some(x) = run.abort {
            match &mut abort {
                Some(a) => {
                    a.join(&x);
                }
                None => abort = Some(x),
            }
        }
    }
    // The callee runs each value that a clause gives back as code of a
    // caller runs a value: more than once, at `Main` and at `Ret`, on some
    // paths only. A value that can race needs the task nodes of the worst
    // way, which the call does not have: the old pipeline checks the program
    // (stage R0h).
    back_fns.remove(&super::FnVal::Unknown);
    if !back_fns.is_empty() {
        let key = (body, block);
        let rec = cx.hx.given_back.entry(key).or_default();
        rec.0.extend(back_fns.iter().cloned());
        rec.1.extend(back_refs.iter().copied());
        rec.1.sort();
        rec.1.dedup();
        let (fns, refs) = rec.clone();
        // The callee can also keep a value in a place that it gets, and the
        // facts have no part for that (`transfer::kept_value_risk`); and a
        // `once` value has no operand at the call that a second run uses.
        // A value of the interface of the site (a parameter, its result, a
        // capture) is code of a caller of the site: the callee can keep it
        // in a place that the call gives, and the summary of the callee says
        // that the place holds code of a caller (`put_values`), not this
        // value (stage R0h fix, the review of R0h: `f32_param_back_keep`).
        let known = |g: &super::FnVal| {
            matches!(
                g,
                super::FnVal::Closure(_) | super::FnVal::Made(_, _) | super::FnVal::Item(..)
            )
        };
        for g in &fns {
            if !known(g)
                || transfer::can_race(cx, g)
                || transfer::kept_value_risk(cx, g)
                || transfer::once_value(p, g)
            {
                return Err(AlphaError::Later(GIVES_BACK));
            }
        }
        let inst = transfer::run_inst(body, block);
        cx.hx.given_refs.insert(inst, refs.clone());
        let from = before.cloned().unwrap_or_else(|| st.clone());
        let multi = transfer::callee_multi(cx, t);
        let apps = transfer::given_back_apps(cx, (body, block), &from, &fns, &gv.places, multi)?;
        transfer::apply_given_back(cx, (body, block), st, &apps, t, (&fns, &refs))?;
    }
    // The abort edge of the call: the state before it, and the states of
    // the clauses where they abort.
    cx.hx.abort_edge = abort.map(AbortEdge::Join);
    Ok(())
}

/// True if call `t` of body `body` can perform an operation of the effect of
/// handler `h` in state `st` (stage R0h): a callee or a closure whose
/// summary performs it or runs a function value, a callee with no summary,
/// and a function value that the analysis does not know. Else the clauses of
/// `h` do not run at the call, and they give the callee nothing.
///
/// # Errors
///
/// The errors of α.
fn call_performs(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    t: &TermKind,
    h: HandlerId,
) -> Result<bool, AlphaError> {
    let Some(effect) =
        cx.p.handlers
            .get(h.index())
            .and_then(|d| cx.tys.effects().get(d.effect.index()))
            .map(|e| e.identity.clone())
    else {
        return Ok(true);
    };
    let does = |s: &super::summary::Summary| {
        !s.runs.is_empty() || s.performs.iter().any(|pf| pf.effect == effect)
    };
    match t {
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, _),
            ..
        } => Ok(cx.sums.get(*f).map_or(true, does)),
        TermKind::Call {
            callee: weft_ir::Callee::Value(v),
            ..
        } => {
            let fns = transfer::reach_fns(cx, body, st, v)?;
            if fns.is_empty() {
                return Ok(true);
            }
            // A perform through a capture of a known closure goes to the
            // handler of the capture (and to the handlers that it passes
            // operations on to), not to another handler of the same effect
            // (plan stage R0z Z8: a closure that a clause of an inner
            // handler makes performs to the outer handler, `g2_lexical`).
            let p = cx.p;
            let tys = &*cx.tys;
            // Refusal: only a closure whose captures are all capabilities.
            // A closure that a clause makes with a capture of a local of the
            // clause fails the summary oracle A3 at its run (an old gap of
            // the facts, also on main), so such a run keeps the old rule.
            let only_caps = |c: weft_ir::ClosureId| {
                p.closures.get(c.index()).is_some_and(|d| {
                    d.captures
                        .iter()
                        .all(|x| x.mode == weft_ir::CaptureMode::Cap)
                })
            };
            let to_h =
                |c: Option<weft_ir::ClosureId>, pf: &super::summary::Perform| match (c, &pf.cap) {
                    (Some(c), super::summary::CapIface::Cap(k)) if only_caps(c) => {
                        capture_handler(p, c, *k)
                            .is_none_or(|h2| serving_all(p, tys, h2).0.contains(&h))
                    }
                    _ => true,
                };
            for g in &fns {
                let (sum, c) = match g {
                    super::FnVal::Closure(c) | super::FnVal::Made(c, _) => {
                        (cx.sums.closure(*c).ok(), Some(*c))
                    }
                    super::FnVal::Item(f, _) => (cx.sums.get(*f).ok(), None),
                    _ => (None, None),
                };
                let does = |s: &super::summary::Summary| {
                    !s.runs.is_empty()
                        || s.performs
                            .iter()
                            .any(|pf| pf.effect == effect && to_h(c, pf))
                };
                if sum.is_none_or(does) {
                    return Ok(true);
                }
            }
            Ok(false)
        }
        _ => Ok(true),
    }
}

/// True if operation `op` of the effect of handler `h` gives a function
/// value back to the callee in its result (stage R0h, D3 form F).
pub fn op_gives_fns(p: &Program, tys: &weft_ir::TyTable, h: HandlerId, op: weft_ir::OpIdx) -> bool {
    let Some(e) = p
        .handlers
        .get(h.index())
        .and_then(|hd| tys.effects().get(hd.effect.index()))
    else {
        return false;
    };
    e.ops.get(op.index()).is_some_and(|o| {
        let pr = crate::props::ir_props(tys, o.ret);
        pr.callable || crate::props::ir_has_fns(tys, o.ret)
    })
}

/// True if operation `op` of the effect of handler `h` is `multi`: its
/// clause can resume more than once.
pub fn op_multi(p: &Program, tys: &weft_ir::TyTable, h: HandlerId, op: weft_ir::OpIdx) -> bool {
    p.handlers
        .get(h.index())
        .and_then(|hd| tys.effects().get(hd.effect.index()))
        .and_then(|e| e.ops.get(op.index()))
        .is_some_and(|o| o.multi)
}

/// True if operation `op` of the effect of handler `h` gives a reference
/// back to the callee in its result (stage R0h, D3 form R).
fn op_gives_refs(p: &Program, tys: &weft_ir::TyTable, h: HandlerId, op: weft_ir::OpIdx) -> bool {
    p.handlers
        .get(h.index())
        .and_then(|hd| tys.effects().get(hd.effect.index()))
        .and_then(|e| e.ops.get(op.index()))
        .is_some_and(|o| crate::props::ir_props(tys, o.ret).holds_refs)
}

/// True if an operation of the effect of handler `h` gives its clause a
/// reference or a function value: the clause can keep it and give it back.
fn op_gets_refs(p: &Program, tys: &weft_ir::TyTable, h: HandlerId) -> bool {
    let e = p
        .handlers
        .get(h.index())
        .and_then(|hd| tys.effects().get(hd.effect.index()));
    e.is_some_and(|e| {
        e.ops.iter().flat_map(|o| &o.params).any(|&t| {
            let pr = crate::props::ir_props(tys, t);
            pr.holds_refs || pr.callable || crate::props::ir_has_fns(tys, t)
        })
    })
}

/// True if a clause of handler `h` can give a reference back to the callee:
/// the result of its operation holds a reference and the clause resumes
/// (stage R0h, D3 form R).
pub fn gives_refs_back(p: &Program, tys: &weft_ir::TyTable, h: HandlerId) -> bool {
    let Some(hd) = p.handlers.get(h.index()) else {
        return false;
    };
    let Some(e) = tys.effects().get(hd.effect.index()) else {
        return false;
    };
    hd.clauses.iter().any(|&(op, c)| {
        e.ops.get(op.index()).is_some_and(|o| {
            let pr = crate::props::ir_props(tys, o.ret);
            pr.holds_refs && has_resume(p, c)
        })
    })
}

/// The places that the clauses of the local handlers of call `t` of block
/// `block` of body `body` can give back to the callee in a reference result
/// of their operation (stage R0h, D3 form R).
///
/// From the state `st` before the call: each wildcard place that a clause
/// can name. These are the places
/// that the call gives ([`given`]), and for each local of a site that a
/// clause or a body inside it names (an upvar local): its place, what its
/// references point into (also behind them), and the `rc` groups of its
/// type. A reference into a local of the clause lives while the handled body
/// runs. `None` if a clause names a local whose frame the call does not run
/// in (a call in a closure body inside the handled body).
///
/// # Errors
///
/// The errors of α.
pub fn back_places(
    cx: &mut Cx<'_>,
    (body, block): (BodyId, BlockId),
    st: &State,
    t: &TermKind,
) -> Result<Option<BackPlaces>, AlphaError> {
    let p = cx.p;
    let hs: Vec<HandlerId> = call_handlers(cx, body, t)
        .into_iter()
        .filter(|&h| gives_refs_back(p, cx.tys, h))
        .collect();
    if hs.is_empty() {
        return Ok(Some(BackPlaces::default()));
    }
    cx.hx.back_busy = true;
    let gv = given(cx, body, block, st, t);
    cx.hx.back_busy = false;
    let mut out: Vec<weft_facts::PlaceId> = gv?.places;
    // The places after this index are the places that the clauses name
    // themselves (not the places that the call gives).
    let given_len = out.len();
    let gets = hs.iter().any(|&h| op_gets_refs(p, cx.tys, h));
    let unit = crate::factgen::alpha::unit_root(p, body);
    let mut keys: BTreeSet<super::Key> = BTreeSet::new();
    for h in hs {
        let clauses: Vec<BodyId> = p
            .handlers
            .get(h.index())
            .map(|d| d.clauses.iter().map(|(_, c)| *c).collect())
            .unwrap_or_default();
        for cb in clauses {
            for k in outer_locals(p, cb)? {
                if crate::factgen::alpha::unit_root(p, k.0) != unit {
                    return Ok(None);
                }
                keys.insert(k);
            }
        }
    }
    named_places(cx, st, &keys, None, &mut out)?;
    // What the values of the clauses at `resume` point into (the runs of
    // the call so far): a local of a clause too.
    let recorded: Vec<weft_facts::PlaceId> = cx
        .hx
        .back_refs
        .get(&(body, block))
        .into_iter()
        .flatten()
        .copied()
        .collect();
    for q in recorded {
        out.push(cx.facts.wildcard(q));
    }
    let named: BTreeSet<weft_facts::RootId> = out
        .get(given_len..)
        .unwrap_or_default()
        .iter()
        .filter_map(|q| cx.facts.places.get(q.index()).map(|i| i.root))
        .collect();
    out.sort();
    out.dedup();
    Ok(Some(BackPlaces {
        places: out,
        named,
        gets,
    }))
}

/// Adds the places that code which names the locals `keys` can reach, in state
/// `st`, to `out`: the wildcard place of each local, of what its references
/// point into (also behind them), and of the `rc` groups of its type.
///
/// With `whole`, the code gives back a reference to a whole value of that type
/// ([`whole_result`]): a local of the type, and a local that is a reference to
/// the type, give that place itself and no place below it.
fn named_places(
    cx: &mut Cx<'_>,
    st: &State,
    keys: &BTreeSet<super::Key>,
    whole: Option<weft_ir::TyId>,
    out: &mut Vec<weft_facts::PlaceId>,
) -> Result<(), AlphaError> {
    let p = cx.p;
    for &(ob, ol) in keys {
        let place = Place {
            local: ol,
            proj: Vec::new(),
        };
        let ty = p
            .bodies
            .get(ob.index())
            .and_then(|b| b.locals.get(ol.index()))
            .map(|d| d.ty);
        let own = whole.is_some() && ty == whole;
        let behind = whole.is_some()
            && matches!(ty.and_then(|t| cx.tys.try_get(t)), Some(weft_ir::Ty::Ref(x)) if Some(*x) == whole);
        for q in transfer::alpha(cx, ob, st, &place)?.places {
            out.push(if own { q } else { cx.facts.wildcard(q) });
        }
        let refs: Vec<weft_facts::PlaceId> = transfer::place_value(cx, ob, st, &place)?
            .flat()
            .refs
            .into_iter()
            .collect();
        for &q in &refs {
            out.push(if behind { q } else { cx.facts.wildcard(q) });
            for d in transfer::held_at(cx.p, st, cx.facts, cx.roots, q, None)? {
                out.push(cx.facts.wildcard(d));
            }
        }
        if let Some(ty) = ty {
            for inner in transfer::rc_inners(cx.tys, ty) {
                let g = cx.roots.group(cx.tys, cx.facts, inner);
                out.push(cx.facts.wildcard(g));
            }
        }
    }
    Ok(())
}

/// The type `T` of a result of type `&T` that can only be a reference to a
/// whole variable or element: no value of the type has a value of the type
/// below it. A nested value of the same `struct` or `enum` counts as one, and
/// so does a type parameter.
fn whole_result(tys: &weft_ir::TyTable, ret: weft_ir::TyId) -> Option<weft_ir::TyId> {
    let Some(weft_ir::Ty::Ref(t)) = tys.try_get(ret) else {
        return None;
    };
    let adt = |x: weft_ir::TyId| match tys.try_get(x) {
        Some(weft_ir::Ty::Adt(a, _)) => Some(*a),
        _ => None,
    };
    let mut work = transfer::parts_of(tys, *t);
    let mut seen = BTreeSet::new();
    while let Some(x) = work.pop() {
        if !seen.insert(x) {
            continue;
        }
        let same = x == *t || (adt(x).is_some() && adt(x) == adt(*t));
        if same || matches!(tys.try_get(x), Some(weft_ir::Ty::Param(_))) {
            return None;
        }
        work.extend(transfer::parts_of(tys, x));
    }
    Some(*t)
}

/// The locals outside clause `cb` that the clause and the bodies inside it
/// name.
fn outer_locals(p: &Program, cb: BodyId) -> Result<BTreeSet<super::Key>, AlphaError> {
    let mut keys = BTreeSet::new();
    for (bi, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        if !inside(p, bid, cb) {
            continue;
        }
        for (li, d) in b.locals.iter().enumerate() {
            if !matches!(d.kind, weft_ir::LocalKind::Upvar(_)) {
                continue;
            }
            let k = transfer::key(
                p,
                bid,
                weft_ir::LocalId(u32::try_from(li).unwrap_or(u32::MAX)),
            )?;
            if !inside(p, k.0, cb) {
                keys.insert(k);
            }
        }
    }
    Ok(keys)
}

/// True if the value that statement `s` makes can point to a variable that the
/// statement names: `&x`, an iterator or a closure.
const fn takes_places(s: &weft_ir::StmtKind) -> bool {
    use weft_ir::{AggKind, Rvalue, StmtKind};
    matches!(
        s,
        StmtKind::Assign(
            _,
            Rvalue::Ref(_) | Rvalue::Iter(_) | Rvalue::Aggregate(AggKind::Closure(_), _)
        )
    )
}

/// The locals outside clause `cb` that can give a place to a `resume` of the
/// clause (hole hunt round 40): a part of [`outer_locals`].
///
/// The check ignores the order of the code. Two locals that one statement or
/// one terminator names are connected. All locals that can hold more than a
/// plain reference (a list of references, a closure) are connected too,
/// because two of them can name one object. The result has the locals that
/// are connected to the argument of a `resume`. For `w.clear(); resume(&v[0])`
/// it has `v` and not `w`.
///
/// If a clause inside `cb` gets a reference, or a scope inside `cb` runs tasks,
/// the result is [`outer_locals`].
fn resumed_locals(
    p: &Program,
    tys: &weft_ir::TyTable,
    cb: BodyId,
) -> Result<BTreeSet<super::Key>, AlphaError> {
    let all = outer_locals(p, cb)?;
    let carries = |t: weft_ir::TyId| {
        crate::props::ir_props(tys, t).holds_refs || crate::props::ir_has_fns(tys, t)
    };
    let plain = |t: weft_ir::TyId| match tys.try_get(t) {
        Some(weft_ir::Ty::Ref(x)) => !carries(*x),
        _ => !carries(t),
    };
    // A copy of plain data is a new object: it connects nothing.
    let data = |t: weft_ir::TyId| {
        let x = crate::props::ir_props(tys, t);
        x.copy && !x.generic && !carries(t)
    };
    // Each group of connected locals. The first one starts with the arguments
    // of the `resume`s.
    let mut to: BTreeSet<super::Key> = BTreeSet::new();
    let mut groups: Vec<BTreeSet<super::Key>> = Vec::new();
    for (bi, b) in p.bodies.iter().enumerate() {
        let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
        if !inside(p, bid, cb) {
            continue;
        }
        let ty = |l: weft_ir::LocalId| b.local(l).map(|d| d.ty);
        let gets = bid != cb && b.params.iter().any(|&l| ty(l).is_none_or(carries));
        match b.kind {
            weft_ir::BodyKind::Clause(..) if gets => return Ok(all),
            weft_ir::BodyKind::Scope(_) => return Ok(all),
            _ => {}
        }
        for li in 0..b.locals.len() {
            let l = weft_ir::LocalId(u32::try_from(li).unwrap_or(u32::MAX));
            // The first local of a body inside is its result.
            if !ty(l).is_some_and(plain) || (bid != cb && li == 0) {
                to.insert(transfer::key(p, bid, l)?);
            }
        }
        for blk in &b.blocks {
            let t = &blk.term.kind;
            let mut named = Vec::new();
            for x in &blk.stmts {
                let mut places = Vec::new();
                crate::factgen::instantiate::stmt_places_of(x, &mut places);
                if !takes_places(&x.kind) {
                    places.retain(|q| !ty(q.local).is_some_and(data));
                }
                named.push(places);
            }
            let mut places = Vec::new();
            crate::factgen::instantiate::term_places_of(t, &mut places);
            let joins = matches!(
                t,
                TermKind::Resume { .. } | TermKind::Handle { .. } | TermKind::Perform { .. }
            );
            named.push(places);
            let last = named.len() - 1;
            for (i, places) in named.into_iter().enumerate() {
                let mut g = BTreeSet::new();
                for q in places {
                    g.insert(transfer::key(p, bid, q.local)?);
                }
                if joins && i == last {
                    to.extend(g);
                } else if g.len() > 1 {
                    groups.push(g);
                }
            }
        }
    }
    loop {
        let n = to.len();
        for g in &groups {
            if !g.is_disjoint(&to) {
                to.extend(g.iter().copied());
            }
        }
        if to.len() == n {
            break;
        }
    }
    Ok(all.intersection(&to).copied().collect())
}

/// The places that a perform of operation `op` in a closure body can get in
/// its reference result from a clause of a handler outside the closure (hole
/// hunt round 39).
///
/// `cap` is the captured capability. The body of the closure sees the
/// variables of its maker, so `{ let q = get(); v.clear(); print(q) }` with a
/// clause `resume(&v[0])` must know that `q` can point into `v`. The places
/// are those that the clause can name. If a reference can stay in one of
/// them, they are also the places that the closure captures: an operation
/// before this one can put a reference to them there.
///
/// Only the instantiated facts have the state of the maker: the result is
/// empty in the generic facts of a closure.
///
/// # Errors
///
/// The errors of α.
pub fn captured_back(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    cap: &Place,
    op: weft_ir::OpIdx,
) -> Result<Vec<weft_facts::PlaceId>, AlphaError> {
    let p = cx.p;
    let Some(cb) = crate::factgen::alpha::unit_closure(p, body) else {
        return Ok(Vec::new());
    };
    if !cx.roots.is_instantiated(cb) {
        return Ok(Vec::new());
    }
    let k = captured_cap(p, cx.tys, body, cap)
        .map(|x| x.0)
        .or_else(|| passes_to_capture(p, body, cap, op).map(|x| x.0));
    let (Some(k), Some((c, _))) = (k, p.closure_of(cb)) else {
        return Ok(Vec::new());
    };
    let Some(h) = capture_handler(p, c, k).and_then(|h| serving(p, h, op)) else {
        return Ok(Vec::new());
    };
    if !op_gives_refs(p, cx.tys, h, op) {
        return Ok(Vec::new());
    }
    let whole = p
        .handlers
        .get(h.index())
        .and_then(|d| cx.tys.effects().get(d.effect.index()))
        .and_then(|e| e.ops.get(op.index()))
        .and_then(|o| whole_result(cx.tys, o.ret));
    clauses_back(cx, st, body, vec![(h, op)], whole)
}

/// As [`captured_back`], for the result of type `ret` of a call of a function
/// value in a closure body (hole hunt round 40).
///
/// `apps` are the summaries that the node applies. A value that performs an
/// operation of a handler outside the closure can give back what the clause
/// gives it (`|| { let q = k(); v.clear(); print(q) }` with `k = || get()`).
///
/// # Errors
///
/// The errors of α.
pub fn captured_call_back(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
    apps: &[super::transfer::Applied],
    ret: weft_ir::TyId,
) -> Result<Vec<weft_facts::PlaceId>, AlphaError> {
    let p = cx.p;
    let unit =
        crate::factgen::alpha::unit_closure(p, body).filter(|&cb| cx.roots.is_instantiated(cb));
    if unit.and_then(|cb| p.closure_of(cb)).is_none() {
        return Ok(Vec::new());
    }
    if !crate::props::ir_props(cx.tys, ret).holds_refs {
        return Ok(Vec::new());
    }
    let mut ops = Vec::new();
    for h in crate::factgen::frames::captured_handlers(p, cx.tys, body) {
        let Some(e) = p
            .handlers
            .get(h.index())
            .and_then(|d| cx.tys.effects().get(d.effect.index()))
        else {
            continue;
        };
        let performs = |a: &super::transfer::Applied| {
            a.code || a.summary.performs.iter().any(|pf| pf.effect == e.identity)
        };
        if apps.iter().any(performs) {
            ops.extend(ref_ops(p, cx.tys, h));
        }
    }
    if ops.is_empty() {
        return Ok(Vec::new());
    }
    let whole = whole_result(cx.tys, ret);
    clauses_back(cx, st, body, ops, whole)
}

/// The places that the clauses of the handlers outside a closure can give
/// back to a callee of the closure.
///
/// The state is `st`, and the closure is that of body `body` (hole hunt
/// round 40). Empty in a function, and in the generic facts of a closure.
///
/// # Errors
///
/// The errors of α.
pub fn captured_all_back(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &State,
) -> Result<Vec<weft_facts::PlaceId>, AlphaError> {
    let p = cx.p;
    let unit =
        crate::factgen::alpha::unit_closure(p, body).filter(|&cb| cx.roots.is_instantiated(cb));
    if unit.and_then(|cb| p.closure_of(cb)).is_none() {
        return Ok(Vec::new());
    }
    let ops: Vec<_> = crate::factgen::frames::captured_handlers(p, cx.tys, body)
        .into_iter()
        .flat_map(|h| ref_ops(p, cx.tys, h))
        .collect();
    if ops.is_empty() {
        return Ok(Vec::new());
    }
    clauses_back(cx, st, body, ops, None)
}

/// The operations of handler `h` that have a clause and give a reference back.
fn ref_ops(p: &Program, tys: &weft_ir::TyTable, h: HandlerId) -> Vec<(HandlerId, weft_ir::OpIdx)> {
    p.handlers
        .get(h.index())
        .into_iter()
        .flat_map(|d| &d.clauses)
        .map(|&(op, _)| (h, op))
        .filter(|&(h, op)| op_gives_refs(p, tys, h, op))
        .collect()
}

/// The operations `ops`, and each operation that gives a reference back and
/// that a clause of one of them can perform: the clause can pass the reference
/// on (`fn via() { resume(get()) }`). The value is true for an operation with
/// such a clause.
fn ops_through_clauses(
    cx: &Cx<'_>,
    ops: Vec<(HandlerId, weft_ir::OpIdx)>,
) -> BTreeMap<(HandlerId, weft_ir::OpIdx), bool> {
    let p = cx.p;
    let mut seen = BTreeMap::new();
    let mut work = ops;
    while let Some((h, op)) = work.pop() {
        if seen.contains_key(&(h, op)) {
            continue;
        }
        let mut more = Vec::new();
        let clauses = p
            .handlers
            .get(h.index())
            .into_iter()
            .flat_map(|d| &d.clauses);
        for &(_, cb) in clauses.filter(|(o, _)| *o == op) {
            for (bi, b) in p.bodies.iter().enumerate() {
                let bid = BodyId(u32::try_from(bi).unwrap_or(u32::MAX));
                if !inside(p, bid, cb) {
                    continue;
                }
                for blk in &b.blocks {
                    let t = &blk.term.kind;
                    if !matches!(t, TermKind::Perform { .. } | TermKind::Call { .. }) {
                        continue;
                    }
                    let to = crate::factgen::frames::clause_handlers(cx.p, cx.tys, cx.sums, bid, t);
                    let inner = crate::factgen::frames::captured_handlers(p, cx.tys, bid);
                    for x in to.into_iter().chain(inner) {
                        more.extend(ref_ops(p, cx.tys, x));
                    }
                }
            }
        }
        seen.insert((h, op), !more.is_empty());
        work.extend(more);
    }
    seen
}

/// The places that the clauses of the operations `ops` can give back to code
/// in body `body`, in state `st` ([`captured_back`]). Empty in the generic facts
/// of a closure if a clause names a local outside the closure. `whole` is the type of
/// [`whole_result`].
fn clauses_back(
    cx: &mut Cx<'_>,
    st: &State,
    body: BodyId,
    ops: Vec<(HandlerId, weft_ir::OpIdx)>,
    whole: Option<weft_ir::TyId>,
) -> Result<Vec<weft_facts::PlaceId>, AlphaError> {
    let p = cx.p;
    let mut keys = BTreeSet::new();
    for ((h, op), through) in ops_through_clauses(cx, ops) {
        let clauses = p
            .handlers
            .get(h.index())
            .into_iter()
            .flat_map(|d| &d.clauses);
        for &(_, cb) in clauses.filter(|(o, _)| *o == op) {
            keys.extend(if through {
                outer_locals(p, cb)?
            } else {
                resumed_locals(p, cx.tys, cb)?
            });
        }
    }
    let unit = crate::factgen::alpha::unit_closure(p, body);
    if unit.is_some_and(|cb| !cx.roots.is_instantiated(cb)) {
        let root = crate::factgen::alpha::unit_root(p, body);
        if keys
            .iter()
            .any(|k| crate::factgen::alpha::unit_root(p, k.0) != root)
        {
            return Ok(Vec::new());
        }
    }
    let keeps = keys.iter().any(|k| {
        p.body(k.0)
            .and_then(|b| b.locals.get(k.1.index()))
            .is_some_and(|d| {
                crate::props::ir_props(cx.tys, d.ty).holds_refs
                    || crate::props::ir_has_fns(cx.tys, d.ty)
            })
    });
    if let Some((_, decl)) = unit.and_then(|cb| p.closure_of(cb)).filter(|_| keeps) {
        for cap in &decl.captures {
            if cap.mode != weft_ir::CaptureMode::Cap {
                keys.insert(transfer::key(p, decl.maker, cap.source.local)?);
            }
        }
    }
    let mut out = Vec::new();
    named_places(cx, st, &keys, whole, &mut out)?;
    out.sort();
    out.dedup();
    Ok(out)
}

/// What [`back_places`] gives: the places that the clauses can give back,
/// and the roots of the places that the clauses name themselves (not the
/// places that the call gives).
#[derive(Clone, Debug, Default)]
pub struct BackPlaces {
    /// The wildcard places.
    pub places: Vec<weft_facts::PlaceId>,
    /// The roots of the places that a clause names itself.
    pub named: BTreeSet<weft_facts::RootId>,
    /// A clause gets a reference or a function value, so it can give back each
    /// place of the call.
    pub gets: bool,
}

/// Why the facts do not model a `resume` in a closure or in a body inside
/// the clause (stage R0g: such a program is in scope only if the `ir`
/// pipeline rejects it).
pub const KONT_CAPTURED: &str = "a `resume` of a captured continuation (stage F16)";

/// Why a call that runs a clause is not in scope ([`given_ops`]).
pub const GIVES_BACK: &str = "a call that runs a clause of a local handler whose operation gives a function value or a reference back to the callee (stage F16)";

/// True if call `t` of body `body` runs a clause of a local handler: a
/// call, or a `join` or a `ScopeWait` whose child failure goes to a local
/// `Fail` handler (plan stage F18).
pub fn runs_clauses(cx: &Cx<'_>, body: BodyId, t: &TermKind) -> bool {
    matches!(
        t,
        TermKind::Call { .. }
            | TermKind::Join { .. }
            | TermKind::ScopeWait { .. }
            | TermKind::Fork { .. }
    ) && !call_handlers(cx, body, t).is_empty()
}

/// The transfer of a perform through the capability `cap` of a local
/// handler: the run of the clause ([`perform_run`]), then the destination
/// gets the result.
///
/// # Errors
///
/// The errors of [`perform_run`].
pub fn perform_local(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    (cap, op, args): (&Place, weft_ir::OpIdx, &[Operand]),
    dest: &Place,
) -> Result<(), AlphaError> {
    let out = perform_run(cx, body, st, cap, op, args)?;
    let abort = out.abort.map(AbortEdge::Replace);
    *st = out.after;
    transfer::bind_result(cx, body, st, &[], dest, out.value)?;
    // The abort edge of the perform: the states of the clause where it
    // aborts (`super::edges` takes it).
    cx.hx.abort_edge = abort;
    Ok(())
}

/// The transfer of a `Resume` in the facts of a clause body (its component).
///
/// The destination gets what a `resume` of the handler gives back, and the
/// locals that are not of the clause get the state at the end of the
/// handled body ([`Info`]).
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a continuation that the
/// analysis does not know (a continuation in the environment of a closure).
pub fn resume(
    cx: &mut Cx<'_>,
    body: BodyId,
    st: &mut State,
    (kont, arg, dest): (&Place, &Operand, &Place),
) -> Result<(), AlphaError> {
    let p = cx.p;
    let Some((h, cb, _)) = kont_handler(p, body, kont) else {
        // A continuation in a closure (stage R0g): no resume point. The
        // argument moves, and the result is a plain value. The program is
        // in scope only if the `ir` pipeline rejects it.
        note_kont_pending(p, body);
        transfer::moves(p, body, st, [arg])?;
        return transfer::bind_result(cx, body, st, &[], dest, Tree::leaf(AbsVal::plain()));
    };
    handler(p, h)?;
    if body != cb {
        let v = transfer::operand(cx, body, st, arg)?;
        check_cap_resumed(cx, cb, body, st, &v);
    }
    // A `resume` in the code of a clause after its first resume point,
    // while the handled body runs: a `multi` continuation runs the rest of
    // the handled body again (plan stage F16).
    if cx.hx.open.iter().any(|o| o.handler == h) {
        let v = transfer::operand(cx, body, st, arg)?;
        if let Some(o) = cx.hx.open_mut(h) {
            o.again.push((v, st.clone()));
        }
    }
    let info = cx.hx.info(h).cloned().unwrap_or_default();
    resume_with(
        cx,
        body,
        st,
        (kont, arg, dest),
        info.enter.get(&cb),
        &info.gives_back(cb),
    )
}

/// True if the function value `f` can perform through the capability of
/// handler `h` (W0313, plan stage F17): a closure that captures the
/// capability and whose summary performs through it, runs a value of one of
/// its captures that can (with the values of the locals in the states
/// `ends`), runs a parameter, or gives a function value back or away. With
/// no summary, a capture of the capability counts. Class FP-W0313-RUN of the
/// second review of group D: a closure that runs a known closure with no
/// perform does not count. The walk visits each closure one time, as
/// [`resumes_kont`] does.
fn performs_cap(
    p: &Program,
    sums: &super::Summaries,
    h: HandlerId,
    f: &super::FnVal,
    ends: &[&State],
) -> bool {
    let mut work = vec![f.clone()];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(f) = work.pop() {
        let (super::FnVal::Closure(c) | super::FnVal::Made(c, _)) = f else {
            continue;
        };
        if !seen.insert(c) {
            continue;
        }
        let Some(d) = p.closures.get(c.index()) else {
            continue;
        };
        let caps: Vec<u32> = (0..d.captures.len())
            .map(|k| u32::try_from(k).unwrap_or(u32::MAX))
            .filter(|&k| capture_handler(p, c, k) == Some(h))
            .collect();
        if caps.is_empty() {
            continue;
        }
        let Ok(s) = sums.closure(c) else {
            return true;
        };
        if s.performs.iter().any(|pf| {
            caps.iter()
                .any(|&k| pf.cap == super::summary::CapIface::Cap(k))
        }) || !s.put_fns.is_empty()
            || !s.ret.fns.is_empty()
        {
            return true;
        }
        for r in &s.runs {
            if !r.capture {
                return true;
            }
            let Some(src) = d.captures.get(r.param as usize).map(|x| &x.source) else {
                return true;
            };
            let Ok(k) = crate::factgen::alpha::owner_local(p, d.maker, src.local) else {
                return true;
            };
            for st in ends {
                let Some(t) = st.tree(k) else {
                    return true;
                };
                for g in t.flat().fns {
                    match g {
                        super::FnVal::Unknown
                        | super::FnVal::Param(_)
                        | super::FnVal::ParamResult(_)
                        | super::FnVal::Capture(_)
                        | super::FnVal::CaptureResult(_) => return true,
                        super::FnVal::Closure(_) | super::FnVal::Made(_, _) => work.push(g),
                        super::FnVal::Item(..) => {}
                    }
                }
            }
        }
    }
    false
}
