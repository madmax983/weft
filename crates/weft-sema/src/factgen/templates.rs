//! The templates of the instructions (`docs/ir.md` 6.4).
//!
//! Each statement kind and each terminator phase has one function here. A
//! template reads the state of the analysis before its node (`crate::analysis`)
//! and writes the facts of the node. No other code writes node facts: the
//! relations with no node come from the declarations (`super::decls`), and
//! the edges come from the node table (`super::nodes`).
//!
//! Stage F4 has the templates of the statements, of the operands, and of the
//! terminators that run no other body: `Goto`, `Switch`, `Return`,
//! `Unreachable`, `UnwindExit` and `Assert`. Stage F5 adds the phases of a
//! `Call` of a function item ([`call`]): `Main`, `Ret` and `FrameEnd`, with
//! the summary of the callee (`crate::analysis::apply`). Stage F7 adds the
//! `on abort` function of an `UnwindValue` ([`unwind_value`]) and gives
//! `may_abort` only to a node with an abort destination. The rules of a reference
//! fragment (a borrow, a copy of a reference, a read and a write through a
//! reference) are pure functions in `super::kernel`.
//!
//! Notation of the comments: `n` is the node; `v(q)` are the variables of the
//! move paths that overlap place `q` (`S` of the base, the `H` and `U`
//! variables at, above or below the move path of `q`), and of the index
//! locals of `q`.

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::{FnFacts, NodeId, PlaceId, RefKind, RefSite, Span, VarId};
use weft_ir::ty::AdtKind;
use weft_ir::{
    BodyId, LocalId, LocalKind, Operand, Place, Program, Proj, Rvalue, StmtKind, TermKind, Ty,
    TyId, TyTable, UnwindAction,
};

use super::alpha::{Alpha, AlphaError, Roots};
use super::holders::Reader;
use super::kernel::{self, Access, Frag};
use super::vars::{PartKind, VarKey, Vars};
use crate::analysis::transfer::{self, Cx};
use crate::analysis::{FnVal, Key, PathStep, State, Tree};
use crate::irbuild::subst;
use crate::props::ir_props;

/// The result of a template.
pub type R = Result<(), AlphaError>;

/// What the templates of one body read and write.
pub struct Em<'a> {
    /// The program.
    pub p: &'a Program,
    /// The program of the analysis: the place fields of the structs.
    pub sema: &'a crate::Program,
    /// The types.
    pub tys: &'a mut TyTable,
    /// The facts of the component.
    pub facts: &'a mut FnFacts,
    /// The roots of the component.
    pub roots: &'a mut Roots,
    /// The variables of the component.
    pub vars: &'a Vars,
    /// The values of the parts with variables of their own.
    pub holders: &'a mut super::holders::Holders,
    /// The body of the nodes.
    pub body: BodyId,
    /// The node is on a cleanup path.
    pub cleanup: bool,
    /// The places that the signature states for a returned reference, if it
    /// states them.
    pub ret_places: Option<&'a [PlaceId]>,
    /// The `@ uniq` mode of each value of each variable, so far: the meet.
    pub uniq: &'a mut BTreeMap<VarId, bool>,
    /// The local whose `S` the accesses of the node do not use: a pattern
    /// moves its parts one at a time, and its later parts are not a use of
    /// a moved value (the old lowering moves the whole value once).
    pub skip_s: Option<Key>,
    /// The parts that the earlier binds of the current pattern moved. A copy
    /// of a `once` closure moves it, but the state of the analysis has no
    /// hole for it. Also the parts that the operands of the current node
    /// move (`(p.1, p.0)`).
    pub taken: Vec<(Key, Vec<PathStep>)>,
    /// The summary of each function that a call can run.
    pub sums: &'a crate::analysis::Summaries,
    /// The blocks of the component that are in a cycle of the CFG.
    pub cycles: &'a crate::analysis::widen::Cycles,
    /// The references that the body puts behind a reference parameter or
    /// into an `rc` object (the W0204 store check, `docs/ir.md` 6.9).
    pub stored: Vec<Stored>,
    /// The block and the statement index of the node of now: the id of a
    /// run node of a statement (an `UnwindValue` with an `on abort`
    /// function).
    pub at: (weft_ir::BlockId, u32),
    /// The state before each `Return` of the body: the summary of a closure
    /// reads the values that leave it (`crate::analysis::summarize::closure`).
    pub returns: Vec<State>,
    /// The aborts (a failure, an `assert`) of the summaries that the body
    /// applies at its calls of function values: the summary of the body
    /// gets them.
    pub aborts: std::collections::BTreeSet<crate::analysis::summary::Abort>,
    /// With `Some`, the join of the states before each terminator and before
    /// each closure literal of the body: the values that a closure of the
    /// body can see when it runs (the instantiation of its facts,
    /// `docs/ir.md` 6.5).
    pub union: Option<State>,
    /// The runs of function values of the interface (a parameter, a capture
    /// of a closure) at the run nodes of the body, each with `many` (part
    /// `runs`, stage F12).
    pub runs: Vec<(crate::analysis::transfer::RunOf, bool)>,
    /// The function values of the interface that a `fork` branch captures and
    /// may not run (`kept_value`). [`kept_runs`] gives them to `runs`.
    pub kept: Vec<crate::analysis::transfer::RunOf>,
    /// A run node of the body runs code of a caller that can resume more
    /// than once (the part `multi` of the summary, as the old inference).
    pub code_multi: bool,
    /// A run node of the body runs a function value that the body does not
    /// know, code of a caller that is no value of the interface (the part
    /// `unknown_runs` of the summary, plan stage R0i fix).
    pub code_unknown: bool,
    /// The run nodes where code of a caller runs a function value of the
    /// interface (an entry of `runs`): a caller applies the value that it
    /// gives there (no part `lends` of a closure summary).
    pub run_nodes: Vec<NodeId>,
    /// One entry for each `multi_at` row that code of a caller adds at a
    /// run node of `run_nodes` (issue #56). The caller applies the value
    /// that it gives there, with the `multi` part of that value (part
    /// `runs`), so these rows are no part `multi` of a closure summary. The
    /// body itself keeps the rows: it does not know the value.
    pub run_multi: Vec<NodeId>,
    /// The `lends_mut` of each summary that the body applies at a run node
    /// and that no entry of `runs` gives again to a caller: code of a caller
    /// of a value that the body does not know, the captures of a closure
    /// that a callee made, a callee or a closure that lends. The summary of
    /// the body gets their interface places (part `lends`, follow-up F13.2).
    pub own_lends: Vec<(NodeId, PlaceId)>,
    /// The rows of `lends_mut` of the values of the interface that the body
    /// runs: the caller applies these values again with the values that it
    /// knows. `own_lends` has the other rows of the function values.
    pub run_lends: Vec<(NodeId, PlaceId)>,
    /// The rows of `reads_at` of the same runs. The other rows of the nodes
    /// that run such values are reads of the body (`super::gret::changed_keys`).
    pub run_reads: Vec<(NodeId, PlaceId)>,
    /// The `lends_mut` of the environment of a function value of the
    /// interface at a run node of it (an entry of `runs`): the caller
    /// applies the value that it gives there, so the summary has no row
    /// for them (`crate::analysis::summary_check`).
    pub value_lends: Vec<(NodeId, PlaceId)>,
    /// The rows of `lends_mut` that `call_tasks` copies from a task whose
    /// lend is a row of `run_lends`.
    pub copy_lends: Vec<(NodeId, PlaceId)>,
    /// The rows of `task_writes` that only the runs of values of the
    /// interface make (`run_only`): `analysis::apart::Aparts`.
    pub run_writes: std::collections::BTreeSet<(weft_facts::TaskId, PlaceId)>,
    /// The tasks of the body that run a function value of the interface
    /// (code of a caller, plan stage F19): the task, the parameter (or
    /// capture) and if it is a capture, and if the task is a `fork` branch.
    pub task_runs: Vec<(weft_facts::TaskId, u32, bool, bool)>,
    /// The values of the interface that run while a task of a call slot
    /// runs, outside the window of the task (plan stage R0z Z9c-A, C1): the
    /// task, and the parameter (or capture) and if it is a capture. A value
    /// that the callee runs with the task (`TaskHow::with` of the callee)
    /// runs at `Ret` or at the task nodes of another slot of the call
    /// (`analysis::tasks::add_with`).
    pub task_with: Vec<(weft_facts::TaskId, u32, bool)>,
    /// The task of the second run of a call slot whose two runs get separate
    /// places (`TaskSlot::caps_only`), and the task of the first run.
    pub second: BTreeMap<weft_facts::TaskId, weft_facts::TaskId>,
    /// The pairs of `Summary::cap_kept` of the closures that the body makes,
    /// in the places of the body (`made_kept`).
    pub made_kept: Vec<crate::analysis::apply::Pair>,
    /// How the code of a task of the body runs the values of the interface
    /// in tasks of its own (`analysis::tasks::add_inner`).
    pub inner_hows: Vec<crate::analysis::tasks::RawHow>,
    /// While a node emits its apps one by one: the values of the interface
    /// that all of them run.
    pub ifaces: Option<IfaceValues>,
    /// While the template of a spawn applies its task: the spawn site, if
    /// the facts have no task for it (a task of a scope of the maker of a
    /// closure, in the facts of the closure summary; stage R0f).
    pub maker_site: Option<u32>,
    /// The runs of a value of the interface in a task of [`Em::maker_site`]:
    /// the site, the parameter (or capture), and if it is a capture (part
    /// `TaskHow::tasks` of the closure summary, stage R0f).
    pub maker_runs: Vec<crate::analysis::tasks::MakerRun>,
    /// The runs of `run_at` that a task of the body of a closure that the
    /// node runs does (`Applied::maker_tasks`): the task is in `task_runs`,
    /// so [`crate::analysis::tasks::task_hows`] does not count them as code
    /// that is not a task.
    pub maker_at: std::collections::BTreeSet<(u32, bool, NodeId)>,
    /// The nodes where the body runs a function value of the interface (a
    /// parameter, or a capture with `true`) as code that is not a task.
    pub run_at: Vec<(u32, bool, NodeId)>,
    /// The values of the interface (index, capture) that a callee runs at a
    /// node of the body and after whose run the callee can perform or abort
    /// (`Run::then` of the callee, follow-up F19.4).
    pub then_runs: Vec<(u32, bool)>,
    /// The values of the interface (index, capture) that a callee runs at a
    /// node of the body and that the callee can hold across an abort before
    /// its run (`Run::before` of the callee).
    pub before_runs: Vec<(u32, bool)>,
    /// The nodes of each run of a value of the interface (index, capture):
    /// their aborts are those of the run (`Run::before`).
    pub before_at: Vec<(u32, bool, NodeId)>,
    /// The places that the tasks of a callee change (`true`) and read while
    /// it runs a function value of the interface of the body (index,
    /// capture): the part `during` of the runs of the callee (`Run::during`,
    /// stage R0e fix, OR7). The body gives them to its own runs.
    pub run_during: Vec<crate::analysis::tasks::Inherited>,
    /// The runs of the values of the interface, with what the callee says of
    /// their order (`Run::turns`, hole hunt round 26).
    pub turn_at: Vec<crate::analysis::tasks::TurnAt>,
    /// The task whose run `emit_apps` emits now, and if it is a `fork`
    /// branch: a run of a function value of the interface there is a run
    /// as a task (`task_runs`).
    pub in_task: Option<(weft_facts::TaskId, bool)>,
    /// The task of `in_task` is a task of a call slot whose run of the
    /// value has `Run::self_via` (issue #165).
    pub in_task_self: bool,
    /// The values of the interface (index, capture) that a task of the body
    /// runs with no `Run::self_via` (issue #165): their `TaskHow` has no
    /// `RawHow::self_via`.
    pub unself: std::collections::BTreeSet<(u32, bool)>,
    /// The tasks that are `opaque` only because they run code of a caller:
    /// the body does not pin for them (`Summary::pins`), as the caller
    /// checks the value that it gives.
    pub code_opaque: Vec<weft_facts::TaskId>,
    /// The [`super::nodes::Phase::Task`] nodes of the call that the
    /// template emits now (plan stage F19).
    pub task_nodes: Vec<NodeId>,
    /// The task nodes of the late slots of the call that the template emits
    /// now, four for each key of `Handlers::late_slots`, in order (plan
    /// stage R0z Z9c-B, S1; `super::nodes::NodeTable::late_slot_nodes`).
    pub late_nodes: Vec<NodeId>,
    /// The local handlers whose clauses the call that the template emits
    /// now runs while a task of the call can run, each with its four task
    /// nodes (`super::frames::Frames::wait_handlers`, follow-up F19.5).
    pub wait_nodes: Vec<(weft_ir::HandlerId, [NodeId; 4])>,
    /// The `FrameEnd` nodes of the aborts of the call that the template
    /// emits now to a local handler, if it has `wait_nodes` (follow-up
    /// F19.5): a task that a late run starts and that runs while the callee
    /// aborts starts there too, so it runs at the code after the `handle`.
    pub abort_starts: Vec<NodeId>,
    /// The facts of the part `waits` of the body (follow-up F19.5).
    pub waits: crate::analysis::tasks::WaitRaw,
    /// The spawn sites (`SpawnId`) whose tasks the body starts, also
    /// through the closures that it runs (part `tasks` of a closure
    /// summary, plan stage F19).
    pub started: Vec<u32>,
    /// The effects that a task of the body performs through a handler of a
    /// caller (part `task_effects`, plan stage F19).
    pub task_effects: std::collections::BTreeSet<String>,
    /// W0314 (`docs/ir.md` 6.9, plan stage F19): the span and the text of
    /// each task that performs through a handler of this task.
    pub w0314: Vec<(weft_ir::Span, String)>,
    /// The ends of the tasks (`Handlers::task_ends`): [`task_end_lends`]
    /// gives their `lends_mut` when the facts of the component are whole.
    pub task_end_list: Vec<(weft_facts::TaskId, NodeId)>,
    /// The frame variables of the runs of each task (a local of the task
    /// body that a reference of the task holds): they end where the task
    /// ends ([`task_end_lends`]).
    pub task_frames: Vec<(weft_facts::TaskId, VarId)>,
    /// The join of the states before each `Dead` of the body, if it has
    /// closures: the last value of a variable that a closure keeps (`Kept`)
    /// when the body gives the closure back (stage F12).
    pub last: Option<State>,
    /// The runtime starts the body (`main`, a test): no closure of the body
    /// runs after its end.
    pub runtime_starts: bool,
    /// The handlers of the component (plan stage F14): the analysis keeps
    /// what their runs found, and the templates keep the run nodes of the
    /// clauses (`super::handlers`).
    pub hx: &'a mut crate::analysis::clause::Handlers,
    /// The place of the first `Assign` of each whole local of each body from
    /// a borrow or a copy (`receiver_ref`), made at the first use (stage
    /// C1.4: a search of the body for each call was quadratic). The flag is
    /// true for a borrow.
    pub temp_src:
        std::collections::HashMap<BodyId, std::collections::HashMap<LocalId, (Place, bool)>>,
    /// The state before the one call of each S-direct closure of the
    /// component (stage RCODE-P1, `super::seeds`), by the body and the block
    /// of the call: its instantiated facts start from it. `None` in the
    /// facts of a closure body or a clause.
    pub sites: Option<
        std::collections::BTreeMap<(BodyId, weft_ir::BlockId), Option<crate::analysis::State>>,
    >,
}

/// The tasks of a call that stand for the tasks that can run while a clause
/// of a local handler runs at the call (follow-up F19.5, issue #50).
///
/// The handler has four task nodes (`super::frames::Frames::wait_handlers`).
/// `task` starts at the first one and ends at the second one, which reads
/// each place that the code of the clause accesses at `Main`
/// (`super::handlers::project`); its changes are the changes of the tasks
/// that run while the clause runs. `back` starts at the third node and
/// ends at the fourth one, which reads each place that these tasks read;
/// its changes are the changes of the code of the clause. So a clause
/// that reads or changes what such a task changes, or changes what such a
/// task reads, conflicts with it (W0405). The places of the tasks are the
/// places of the part `waits` of the summaries that the call applies for
/// the effect of the handler, and the places of each task of `writes_of`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WaitTask {
    /// The task with the changes of the tasks.
    pub task: weft_facts::TaskId,
    /// The task with the changes of the clause.
    pub back: weft_facts::TaskId,
    /// The fourth task node: it reads the places that the tasks read.
    pub reads_at: NodeId,
    /// The `Main` node of the call.
    pub main: NodeId,
    /// The local handler.
    pub handler: weft_ir::HandlerId,
    /// The tasks of the component that a run of the call starts before the
    /// clause can run.
    pub stands: Vec<weft_facts::TaskId>,
    /// The tasks of `stands` that do not run at the task nodes of the call
    /// already (they start after `Main`), and that only the code of the
    /// callee after the run can make wait: `task` gets their changes, and
    /// `reads_at` their reads.
    pub writes_of: Vec<weft_facts::TaskId>,
    /// The tasks that start at `main` and run at the task nodes already: the
    /// last task node reads what they read (hole hunt round 71).
    pub reads_of: Vec<weft_facts::TaskId>,
}

/// References that a node puts into a place that a caller keeps: behind a
/// reference parameter, or into an `rc` object.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stored {
    /// The place that gets the references.
    pub into: PlaceId,
    /// The places that the references point into.
    pub refs: Vec<PlaceId>,
    /// The span of the node.
    pub span: Span,
    /// The handle places `h.*` of `refs` of a whole local handle of the
    /// `rc` type of the object that gets the store, that can be a handle of
    /// that object: the handle of the store itself (`c.refs.push(&c.data[0])`),
    /// or a template that does not know the handle of the store. The
    /// reference goes away with the object: no W0204 for them.
    pub same: Vec<PlaceId>,
    /// The handle places of `refs` of a whole local handle of the `rc` type
    /// of the store that can be a copy of a handle of the object
    /// (`let d = c.clone()`): the fact generator cannot tell if the object
    /// is the same (`same_object` does not show it). The check reports
    /// them as handles of another object (W0204, stage R0c).
    pub maybe_same: Vec<PlaceId>,
}

/// The span of the facts for an IR span.
const fn span(s: weft_ir::Span) -> Span {
    Span { lo: s.lo, hi: s.hi }
}

/// The steps of a move path, if each projection is a field or a variant.
pub(super) fn steps(proj: &[Proj]) -> Option<Vec<PathStep>> {
    proj.iter()
        .map(|p| match p {
            Proj::Field(f) => Some(PathStep::Field(f.0)),
            Proj::Variant(v) => Some(PathStep::Variant(v.0)),
            _ => None,
        })
        .collect()
}

/// The projections of `place` up to the first one that is not a field or a
/// variant: the move path of the local that the place starts in.
fn move_prefix(place: &Place) -> &[Proj] {
    let end = place
        .proj
        .iter()
        .position(|p| !matches!(p, Proj::Field(_) | Proj::Variant(_)))
        .unwrap_or(place.proj.len());
    place.proj.get(..end).unwrap_or(&[])
}

/// The projections of `place` up to the first one that is not a field, a
/// variant or a dereference of a `Box`: the path that the local owns, with
/// the boxed values in it.
fn owned_prefix(place: &Place) -> &[Proj] {
    let end = place
        .proj
        .iter()
        .position(|p| {
            !matches!(
                p,
                Proj::Field(_) | Proj::Variant(_) | Proj::Deref(weft_ir::DerefKind::Box)
            )
        })
        .unwrap_or(place.proj.len());
    place.proj.get(..end).unwrap_or(&[])
}

/// True if type `t` has elements that move when the buffer grows: an
/// extern type with an unstable element step (`Vec`).
fn moving_elems(tys: &TyTable, t: TyId) -> bool {
    match tys.try_get(t) {
        Some(weft_ir::Ty::Adt(a, _)) => matches!(
            tys.adts().get(a.index()).map(|d| &d.kind),
            Some(weft_ir::ty::AdtKind::Extern {
                elem_unstable: Some(true),
                ..
            })
        ),
        _ => false,
    }
}

/// True if `a` is a prefix of `b` (or equal to it).
fn is_prefix<T: PartialEq>(a: &[T], b: &[T]) -> bool {
    a.len() <= b.len() && a.iter().zip(b).all(|(x, y)| x == y)
}

impl Em<'_> {
    /// The parameter whose references point into the root of place `q`, or
    /// whose references reach it.
    fn param_of_root(&self, q: PlaceId) -> Option<u32> {
        match self.roots.role(self.facts.place(q).root)? {
            super::alpha::Role::Param(_, i) | super::alpha::Role::Held(_, i) => Some(i),
            _ => None,
        }
    }

    /// The context of the transfer functions.
    pub(super) const fn cx(&mut self) -> Cx<'_> {
        Cx {
            p: self.p,
            tys: self.tys,
            facts: self.facts,
            roots: self.roots,
            sums: self.sums,
            cycles: self.cycles,
            hx: self.hx,
        }
    }

    /// The key of local `l` of the body.
    pub(super) fn key(&self, l: LocalId) -> Result<Key, AlphaError> {
        transfer::key(self.p, self.body, l)
    }

    /// `S` of the local with key `k`.
    pub(super) fn s_var(&self, k: Key) -> Option<VarId> {
        self.vars.get(&VarKey::S(k.0, k.1))
    }

    /// True if the local with key `k` is a source local: a variable of the
    /// program or a parameter.
    fn source_local(&self, k: Key) -> bool {
        self.p
            .bodies
            .get(k.0.index())
            .and_then(|b| b.locals.get(k.1.index()))
            .is_some_and(|d| matches!(d.kind, LocalKind::User | LocalKind::Param(_)))
    }

    /// α of `place` with the state `st`.
    fn alpha(&mut self, st: &State, place: &Place) -> Result<Alpha, AlphaError> {
        let body = self.body;
        transfer::alpha(&mut self.cx(), body, st, place)
    }

    /// The type of `place`.
    fn place_ty(&mut self, place: &Place) -> Option<TyId> {
        super::alpha::place_ty(self.p, self.tys, self.body, place)
    }

    /// The variables `v(q)` of `place`: `S` of its base, the `H` and `U`
    /// variables that overlap its move path, and `S` of its index locals.
    fn vars_of(&self, place: &Place) -> Result<Vec<VarId>, AlphaError> {
        self.vars_with(place, true)
    }

    /// The variables `v(q)` of `place`; with `unset` false, with no `U`
    /// variable (a move of a whole value that does not read its place
    /// fields).
    fn vars_with(&self, place: &Place, unset: bool) -> Result<Vec<VarId>, AlphaError> {
        self.vars_in(self.body, place, unset)
    }

    /// The variable of the base of `place` of body `body`: `S` of its local,
    /// or for a capture of a closure body the variable of the capture (`E`
    /// of a `ByMove` capture; none for a `ByRef` capture, a reference in the
    /// environment; a `Kept` capture is the variable of the maker,
    /// [`Em::vars_in`]).
    fn base_var(&self, body: BodyId, place: &Place) -> Result<Option<VarId>, AlphaError> {
        if let Some((c, k, mode)) = super::alpha::env_capture(self.p, body, place) {
            let cb = self.p.closures.get(c.index()).map_or(body, |d| d.body);
            return Ok(match mode {
                weft_ir::CaptureMode::ByMove => self.vars.get(&VarKey::E(cb, k)),
                _ => None,
            });
        }
        let k = transfer::key(self.p, body, place.local)?;
        Ok(if self.skip_s == Some(k) {
            None
        } else {
            self.s_var(k)
        })
    }

    /// The variables `v(q)` of `place` of body `body` (a body of the
    /// component: the maker of a closure for the source of a capture). A
    /// `Kept` capture of a closure body is the variable of its source in
    /// the maker.
    fn vars_in(&self, body: BodyId, place: &Place, unset: bool) -> Result<Vec<VarId>, AlphaError> {
        if let Some((c, k, weft_ir::CaptureMode::Kept)) =
            super::alpha::env_capture(self.p, body, place)
        {
            let Some(src) = self.p.closures.get(c.index()).and_then(|d| {
                d.captures
                    .get(k as usize)
                    .map(|x| (d.maker, x.source.clone()))
            }) else {
                return Ok(Vec::new());
            };
            // The rest of the place below the capture, on the source. An
            // index local is a local of this body.
            let mut q = src.1;
            q.proj.extend(
                place
                    .proj
                    .iter()
                    .skip(1)
                    .take_while(|x| !matches!(x, Proj::Index(_)))
                    .cloned(),
            );
            let mut out = self.vars_in(src.0, &q, unset)?;
            out.extend(self.index_vars(body, place)?);
            return Ok(out);
        }
        // A place through a `ByRef` capture is a place of its variable.
        if let Some((c, k, weft_ir::CaptureMode::ByRef)) =
            super::alpha::env_capture(self.p, body, place)
        {
            if place.proj.get(1) == Some(&Proj::Deref(weft_ir::DerefKind::Ref)) {
                let src = self.p.closures.get(c.index()).and_then(|d| {
                    d.captures
                        .get(k as usize)
                        .map(|x| (d.maker, x.source.clone()))
                });
                if let Some((maker, mut q)) = src {
                    q.proj.extend(
                        place
                            .proj
                            .iter()
                            .skip(2)
                            .take_while(|x| !matches!(x, Proj::Index(_)))
                            .cloned(),
                    );
                    let mut out = self.vars_in(maker, &q, unset)?;
                    out.extend(self.index_vars(body, place)?);
                    return Ok(out);
                }
            }
        }
        let k = transfer::key(self.p, body, place.local)?;
        let mut out: Vec<VarId> = self.base_var(body, place)?.into_iter().collect();
        let prefix = move_prefix(place);
        // A place field of a boxed value is a path through `Deref(Box)`
        // (`docs/ir.md` 5.8): a `U` variable compares with the owned path.
        let owned = owned_prefix(place);
        for (kind, proj, v) in self.vars.parts_of(k.0, k.1) {
            if *kind == PartKind::U && !unset {
                continue;
            }
            let at = if *kind == PartKind::U { owned } else { prefix };
            if is_prefix(proj, at) || is_prefix(at, proj) {
                out.push(*v);
            }
        }
        out.extend(self.index_vars(body, place)?);
        out.sort();
        out.dedup();
        Ok(out)
    }

    /// The variables of the index locals of `place` of body `body`.
    fn index_vars(&self, body: BodyId, place: &Place) -> Result<Vec<VarId>, AlphaError> {
        let mut out = Vec::new();
        for pr in &place.proj {
            if let Proj::Index(i) = pr {
                out.extend(self.s_var(transfer::key(self.p, body, *i)?));
            }
        }
        Ok(out)
    }

    /// What a template knows about an access of `place` in state `st`.
    /// With `root`, an access of a whole source local reads its root.
    fn access(
        &mut self,
        st: &State,
        place: &Place,
        root: bool,
    ) -> Result<(Access, Alpha), AlphaError> {
        let a = self.alpha(st, place)?;
        let mut ptrs = a.ptrs.clone();
        for (j, pr) in place.proj.iter().enumerate() {
            if let Proj::Index(i) = pr {
                ptrs.push(self.root_of(*i)?);
            }
            // An element of a buffer that moves (a `Vec`) is behind the
            // handle of the buffer: the access reads the handle, as it reads
            // a pointer (trace of the fact oracle, `docs/ir.md` 8.5).
            if matches!(pr, Proj::Index(_) | Proj::Elems) {
                let base = Place {
                    local: place.local,
                    proj: place
                        .proj
                        .get(..j)
                        .map(<[Proj]>::to_vec)
                        .unwrap_or_default(),
                };
                if self
                    .place_ty(&base)
                    .is_some_and(|t| moving_elems(self.tys, t))
                {
                    ptrs.extend(self.alpha(st, &base)?.places);
                }
            }
        }
        ptrs.sort();
        ptrs.dedup();
        let k = self.key(place.local)?;
        // A use of a whole variable reads its root (OR8). An access of a
        // part reads the places of the part only: a task that changes
        // another part of the variable runs at the same time with no
        // conflict (corpus 136, `field_part`; plan stage F19).
        let root = if root && place.proj.is_empty() && self.source_local(k) {
            Some(self.root_of(place.local)?)
        } else {
            None
        };
        // The variables of each pointer local on the path (`docs/ir.md` 6.4,
        // operands): a pointer in a place of another local is a use of that
        // local.
        let mut vars = self.vars_of(place)?;
        for &q in &a.ptrs {
            vars.extend(self.owner_vars(q, Some(k)));
        }
        vars.extend(self.tests_of(place)?);
        vars.sort();
        vars.dedup();
        let acc = Access {
            vars,
            places: a.places.clone(),
            ptrs,
            root,
        };
        Ok((acc, a))
    }

    /// The variables of the move path of the local that owns fact place
    /// `q`, if it is not the local with key `base`: `S` of the local, and the
    /// `H` and `U` variables at, above or below the path. A place that no
    /// local owns gives the variables of the heap slots that overlap it
    /// (`super::holders`, stage F10.1).
    fn owner_vars(&self, q: PlaceId, base: Option<Key>) -> Vec<VarId> {
        let mut out = self.holders.unset_vars(self.facts, q, Reader::Body);
        let Some((k, path)) = self.roots.path_of(self.facts, q) else {
            out.extend(self.holders.slot_vars(self.facts, q, Reader::Body));
            return out;
        };
        if Some(k) == base {
            return out;
        }
        let s: Vec<VarId> = if self.skip_s == Some(k) {
            Vec::new()
        } else {
            self.s_var(k).into_iter().collect()
        };
        out.extend(s);
        for (_, proj, v) in self.vars.parts_of(k.0, k.1) {
            if let Some(s) = steps(proj) {
                if is_prefix(&s, &path) || is_prefix(&path, &s) {
                    out.push(*v);
                }
            }
        }
        out
    }

    /// The `W` variables of the variant steps of `place` (`docs/ir.md`
    /// 6.3): an access through a step uses the test of its variant. A later
    /// bind of a pattern does not use them: the tests of the pattern come
    /// right before its binds, and an earlier bind can move a part below the
    /// variant place.
    fn tests_of(&self, place: &Place) -> Result<Vec<VarId>, AlphaError> {
        if self.skip_s == Some(self.key(place.local)?) {
            return Ok(Vec::new());
        }
        Ok(self.vars.tests_of(self.body, place))
    }

    /// Variable `var` gets a value at node `n` that points into the places
    /// of the variant place `(base as v)` in state `st`, and into the handle
    /// places on its path (as a borrow of the place).
    fn bind_variant(&mut self, n: NodeId, st: &State, var: VarId, base: &Place, v: u32) -> R {
        let al = self.alpha(st, &super::vars::variant_place(base, v))?;
        // The places of a borrow of the variant place: the places, then the
        // handles, sorted with no duplicates.
        let a = Access {
            places: al.places,
            ..Access::default()
        };
        let (_, refs) = kernel::borrow(&a, &al.handles);
        self.apply(n, kernel::bind(var, &refs));
        Ok(())
    }

    /// The root place of the value of local `l`.
    fn root_of(&mut self, l: LocalId) -> Result<PlaceId, AlphaError> {
        self.roots.local(self.p, self.tys, self.facts, self.body, l)
    }

    /// Puts the facts of fragment `f` at node `n`.
    fn apply(&mut self, n: NodeId, f: Frag) {
        kernel::put(self.facts, n, f);
    }

    /// The `H` variables of the local with key `k` at or below the move path
    /// `path`, with their paths relative to `path`.
    fn h_below(&self, k: Key, path: &[PathStep]) -> Vec<(Vec<PathStep>, VarId)> {
        let mut out = Vec::new();
        for (kind, proj, v) in self.vars.parts_of(k.0, k.1) {
            if *kind != PartKind::H {
                continue;
            }
            if let Some(s) = steps(proj) {
                if is_prefix(path, &s) {
                    out.push((s.get(path.len()..).unwrap_or(&[]).to_vec(), *v));
                }
            }
        }
        out
    }

    /// The facts of a new value `v` of the move path `path` of the local
    /// with key `k` at node `n`: each `H` variable at or below the path gets
    /// a new value with the places of its part (`super::holders`). The
    /// places of the parts with no `H` variable go to `whole` (`S(l)`, or a
    /// weak definition of the variable above the path).
    fn give_value(&mut self, n: NodeId, k: Key, path: &[PathStep], v: &Tree, whole: Option<VarId>) {
        let hs = self.h_below(k, path);
        let all: Vec<&[PathStep]> = hs.iter().map(|(p, _)| p.as_slice()).collect();
        for (rel, var) in &hs {
            let deeper: Vec<&[PathStep]> = hs
                .iter()
                .filter(|(o, _)| o.len() > rel.len() && is_prefix(rel, o))
                .filter_map(|(o, _)| o.get(rel.len()..))
                .collect();
            let refs: Vec<PlaceId> = v.get(rel).flat_without(&deeper).refs.into_iter().collect();
            self.hold(None, *var, &refs);
        }
        if let Some(w) = whole {
            let refs: Vec<PlaceId> = v.flat_without(&all).refs.into_iter().collect();
            // A new value of a whole local with versions is a strong
            // definition at the node: a version of its own (track P stage
            // P1).
            if !(path.is_empty() && self.holders.value_at(n, w, &refs, self.facts)) {
                self.hold(Some(n), w, &refs);
            }
        }
    }

    /// The variable `var` points into `refs`: with no node, a new value of
    /// a part with a variable of its own; with node `n`, a weak definition
    /// of the part at `n`. Another variable gets `points_into`.
    fn hold(&mut self, n: Option<NodeId>, var: VarId, refs: &[PlaceId]) {
        let part = match n {
            None => self.holders.value(var, refs),
            Some(n) => self.holders.add(n, var, refs),
        };
        if !part {
            let frag = kernel::copy_ref(&[var], refs);
            self.facts.points_into.extend(frag.points_into);
        }
    }

    /// Meets the `@ uniq` mode of a new value of `var`.
    fn meet_uniq(&mut self, var: VarId, uniq: bool) {
        let m = self.uniq.entry(var).or_insert(true);
        *m &= uniq;
    }
}

/// True if a part of type `t` other than the part at `proj` can hold a
/// linear value: the rest of a value after a move of the part (the R3a
/// encoding, `rest_linear`).
fn rest_linear(tys: &mut TyTable, t: TyId, proj: &[Proj]) -> bool {
    let Some((first, rest)) = proj.split_first() else {
        return false;
    };
    let others = |tys: &TyTable, ts: &[TyId], i: usize| {
        ts.iter()
            .enumerate()
            .any(|(j, &x)| j != i && ir_props(tys, x).linear)
    };
    match (tys.try_get(t).cloned(), first) {
        (Some(Ty::Tuple(ts)), Proj::Field(f)) => {
            let i = f.index();
            others(tys, &ts, i) || ts.get(i).is_some_and(|&x| rest_linear(tys, x, rest))
        }
        (Some(Ty::Adt(a, args)), Proj::Field(f)) => {
            let Some(d) = tys.adts().get(a.index()).cloned() else {
                return true;
            };
            match &d.kind {
                AdtKind::Struct(fs) => {
                    let ts: Vec<TyId> = fs.iter().map(|x| subst(tys, x.ty, &args)).collect();
                    let i = f.index();
                    d.linear
                        || others(tys, &ts, i)
                        || ts.get(i).is_some_and(|&x| rest_linear(tys, x, rest))
                }
                _ => ir_props(tys, t).linear,
            }
        }
        (Some(Ty::Adt(a, args)), Proj::Variant(v)) => {
            let Some(d) = tys.adts().get(a.index()).cloned() else {
                return true;
            };
            match &d.kind {
                AdtKind::Enum(vs) => {
                    let ts: Vec<TyId> = vs
                        .get(v.index())
                        .map(|x| x.fields.iter().map(|&y| subst(tys, y, &args)).collect())
                        .unwrap_or_default();
                    d.linear
                        || match rest.split_first() {
                            Some((Proj::Field(k), more)) => {
                                let i = k.index();
                                others(tys, &ts, i)
                                    || ts.get(i).is_some_and(|&x| rest_linear(tys, x, more))
                            }
                            _ => false,
                        }
                }
                _ => ir_props(tys, t).linear,
            }
        }
        _ => ir_props(tys, t).linear,
    }
}

/// True if a part of a value of type `t` that is not at or below a path of
/// `skip` can hold a linear value: a linear type, a part of a tuple, a
/// field of a struct, or a field of the payload of a variant. A linear
/// struct or enum holds a linear value with each of its parts gone.
fn linear_outside(tys: &mut TyTable, t: TyId, skip: &[Vec<PathStep>]) -> bool {
    if skip.iter().any(Vec::is_empty) {
        return false;
    }
    if skip.is_empty() {
        return ir_props(tys, t).linear;
    }
    // The paths of `skip` below step `s`, relative to it.
    let below = |s: PathStep| -> Vec<Vec<PathStep>> {
        skip.iter()
            .filter_map(|p| {
                p.split_first()
                    .filter(|(h, _)| **h == s)
                    .map(|(_, r)| r.to_vec())
            })
            .collect()
    };
    match tys.try_get(t).cloned() {
        Some(Ty::Tuple(ts)) => ts.iter().enumerate().any(|(i, &x)| {
            let i = u32::try_from(i).unwrap_or(u32::MAX);
            linear_outside(tys, x, &below(PathStep::Field(i)))
        }),
        Some(Ty::Adt(a, args)) => {
            let Some(d) = tys.adts().get(a.index()).cloned() else {
                return true;
            };
            if d.linear {
                return true;
            }
            match &d.kind {
                AdtKind::Struct(fs) => fs.iter().enumerate().any(|(i, f)| {
                    let x = subst(tys, f.ty, &args);
                    let i = u32::try_from(i).unwrap_or(u32::MAX);
                    linear_outside(tys, x, &below(PathStep::Field(i)))
                }),
                AdtKind::Enum(vs) => vs.iter().enumerate().any(|(v, var)| {
                    let v = u32::try_from(v).unwrap_or(u32::MAX);
                    let inside = below(PathStep::Variant(v));
                    if inside.iter().any(Vec::is_empty) {
                        return false;
                    }
                    var.fields.iter().enumerate().any(|(i, &y)| {
                        let x = subst(tys, y, &args);
                        let i = u32::try_from(i).unwrap_or(u32::MAX);
                        let sub: Vec<Vec<PathStep>> = inside
                            .iter()
                            .filter_map(|p| {
                                p.split_first()
                                    .filter(|(h, _)| **h == PathStep::Field(i))
                                    .map(|(_, r)| r.to_vec())
                            })
                            .collect();
                        linear_outside(tys, x, &sub)
                    })
                }),
                AdtKind::Extern { .. } => ir_props(tys, t).linear,
            }
        }
        _ => ir_props(tys, t).linear,
    }
}

/// True if a part of a value of type `t` that is not at or below a path of
/// `skip` can hold a function value. A path through a variant says that the
/// value is that variant, so the payloads of the other ones do not count.
fn fns_outside(tys: &mut TyTable, t: TyId, skip: &[Vec<PathStep>]) -> bool {
    if skip.iter().any(Vec::is_empty) {
        return false;
    }
    if skip.is_empty() || !crate::props::ir_has_fns(tys, t) {
        return crate::props::ir_has_fns(tys, t);
    }
    let below = |s: PathStep| -> Vec<Vec<PathStep>> {
        skip.iter()
            .filter(|p| p.first() == Some(&s))
            .map(|p| p.get(1..).unwrap_or(&[]).to_vec())
            .collect()
    };
    let parts: Vec<(PathStep, TyId)> = match tys.try_get(t).cloned() {
        Some(Ty::Tuple(ts)) => fields(&ts),
        Some(Ty::Adt(a, args)) => match tys.adts().get(a.index()).map(|d| d.kind.clone()) {
            Some(AdtKind::Struct(fs)) => {
                let ts: Vec<TyId> = fs.iter().map(|f| subst(tys, f.ty, &args)).collect();
                fields(&ts)
            }
            Some(AdtKind::Enum(vs)) => {
                return vs.iter().enumerate().any(|(v, var)| {
                    let inside = below(PathStep::Variant(u32::try_from(v).unwrap_or(u32::MAX)));
                    if inside.is_empty() || inside.iter().any(Vec::is_empty) {
                        return false;
                    }
                    let ts: Vec<TyId> = var.fields.iter().map(|&y| subst(tys, y, &args)).collect();
                    // The payload is a tuple of the fields of the variant.
                    let payload = tys.intern(Ty::Tuple(ts));
                    fns_outside(tys, payload, &inside)
                });
            }
            _ => return true,
        },
        _ => return true,
    };
    parts
        .into_iter()
        .any(|(s, x)| fns_outside(tys, x, &below(s)))
}

/// The steps and the types of the fields `ts`.
fn fields(ts: &[TyId]) -> Vec<(PathStep, TyId)> {
    ts.iter()
        .enumerate()
        .map(|(i, &x)| (PathStep::Field(u32::try_from(i).unwrap_or(u32::MAX)), x))
        .collect()
}

// ------------------------------------------------------------ operands

/// An operand at node `n`.
///
/// `copy q` and `move q` use `v(q)` and the
/// variables of the pointer locals of `q`, read α of `q`, the pointer places
/// and the root of a source local. A `move` of a value that is not plain
/// data also moves the base local: `moved_at(S(l), n)`, and for a part
/// `moved_part(α(q), n)` and `rest_linear(S(l), n)` if another part can
/// hold a linear value.
///
/// # Errors
///
/// The errors of α.
pub fn operand(em: &mut Em<'_>, n: NodeId, st: &State, op: &Operand) -> R {
    operand_in(em, n, st, op, false)
}

/// An operand at node `n`. With `relocate`, a `move` of a whole local
/// gives the value with its place fields to the destination (a value that a
/// construction built in place, or the result of the body): it does not
/// read the place fields. A `!Move` value does not read them either: its
/// move is W0604.
fn operand_in(em: &mut Em<'_>, n: NodeId, st: &State, op: &Operand, relocate: bool) -> R {
    operand_moves(em, n, st, op, relocate, true)
}

/// An operand at node `n`, as [`operand_in`]. With `moves` false, a `move`
/// does not move the base local at `n`: a callee that holds the argument
/// moves it at the `Ret` node of the call.
pub(super) fn operand_moves(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    op: &Operand,
    relocate: bool,
    moves: bool,
) -> R {
    match op {
        Operand::Const(_) => Ok(()),
        Operand::Copy(q) => {
            let (mut a, al) = em.access(st, q, true)?;
            copied_refs(em, q, &al, &mut a)?;
            for &x in &al.places {
                a.vars
                    .extend(em.holders.unset_vars(em.facts, x, Reader::Body));
            }
            em.apply(n, kernel::read(&a));
            // A read of a value that can be a `once` closure moves it: a
            // copy would let two calls run the closure (the decision of
            // stage F11 for the class closure-copy, `docs/ir.md` 5.22).
            if moves && once_read(em, st, q)? {
                moved(em, n, st, q, &al)?;
            }
            Ok(())
        }
        Operand::Move(q) => {
            let (mut a, al) = em.access(st, q, true)?;
            copied_refs(em, q, &al, &mut a)?;
            let ty = em.place_ty(q);
            let immovable = ty.is_some_and(|t| ir_props(em.tys, t).immovable);
            if relocate || immovable {
                a.vars = em.vars_with(q, false)?;
            }
            em.apply(n, kernel::read(&a));
            let plain = ty.is_some_and(|t| !em.tys.not_copy(t));
            if (!plain || once_read(em, st, q)?) && moves {
                moved(em, n, st, q, &al)?;
            }
            Ok(())
        }
    }
}

/// The move of operand `op` at node `n`, with no read (the read is at an
/// earlier node; plan stage R0z Z9a): as [`operand_moves`] with `moves`.
///
/// # Errors
///
/// The errors of α.
fn operand_move_only(em: &mut Em<'_>, n: NodeId, st: &State, op: &Operand) -> R {
    let q = match op {
        Operand::Const(_) => return Ok(()),
        Operand::Copy(q) | Operand::Move(q) => q,
    };
    let (_, al) = em.access(st, q, true)?;
    let moves = match op {
        Operand::Move(_) => {
            let plain = em.place_ty(q).is_some_and(|t| !em.tys.not_copy(t));
            !plain || once_read(em, st, q)?
        }
        _ => once_read(em, st, q)?,
    };
    if moves {
        moved(em, n, st, q, &al)?;
    }
    Ok(())
}

/// Variable `v` moves and then is used in a part of the graph of its own:
/// one node moves it two times.
fn move_twice(em: &mut Em<'_>, v: VarId, at: Span) {
    let a = em.facts.add_ir_node(at, "first move", "moved twice", "");
    let b = em.facts.add_ir_node(at, "second move", "moved twice", "");
    em.facts.cfg_edge.push((a, b));
    em.facts.moved_at.push((v, a));
    em.facts.uses.push((v, b));
}

/// Two operands of one node that move the same place (`(f, f)`,
/// `pair(f, f)`, `(p.0, p.0)`, a capture of a closure body, the arguments of
/// a perform; I-2 of the second review of group F, follow-up F20.3; I-8 of
/// the third review, follow-up F20.4).
///
/// The spec gives `moved` only after the node of a move, so the second move
/// at the node is not a use after the first. For each such second move, the
/// variable of the place moves and then is used in a part of the graph of
/// its own (W0302, or W0502 for a `once` closure), with the span `at`. A
/// place with an index step is not compared: two indexes can name two
/// elements.
///
/// # Errors
///
/// The errors of α.
pub(super) fn dup_moves(em: &mut Em<'_>, st: &State, ops: &[&Operand], at: Span) -> R {
    let mut seen: Vec<&Place> = Vec::new();
    for op in ops {
        let (Operand::Copy(q) | Operand::Move(q)) = op else {
            continue;
        };
        if q.proj.iter().any(|x| matches!(x, Proj::Index(_))) {
            continue;
        }
        let plain = em.place_ty(q).is_some_and(|t| !em.tys.not_copy(t));
        let moves = match op {
            Operand::Move(_) => !plain || once_read(em, st, q)?,
            _ => once_read(em, st, q)?,
        };
        if !moves {
            continue;
        }
        if !seen.contains(&q) {
            seen.push(q);
            continue;
        }
        let body = em.body;
        // The variable of the place: `S` of its local, `E` of a `ByMove`
        // capture, the variable of the source of a `Kept` capture.
        let v = match em.base_var(body, q)? {
            Some(v) => Some(v),
            None => em.vars_with(q, false)?.first().copied(),
        };
        let Some(v) = v else {
            continue;
        };
        move_twice(em, v, at);
    }
    Ok(())
}

/// True if the value at `q` in state `st` can be a `once` closure (it moves
/// a capture when it runs): a read of it moves it.
///
/// # Errors
///
/// The errors of α.
pub(super) fn once_read(em: &mut Em<'_>, st: &State, q: &Place) -> Result<bool, AlphaError> {
    let Some(t) = em.place_ty(q) else {
        return Ok(false);
    };
    if !crate::props::ir_has_fns(em.tys, t) {
        return Ok(false);
    }
    let body = em.body;
    let v = transfer::place_value(&mut em.cx(), body, st, q)?.flat();
    Ok(v.fns.iter().any(|fv| transfer::once_value(em.p, fv)))
}

/// A read of the value at `q` through a pointer that copies references out
/// of a place of another local, or a borrow of such a place (R3RT2,
/// `docs/ir.md` 5.13): the access uses the variables of the move paths that
/// own the places, as an access of the local itself does. A function value
/// carries the references of its environment, so a copy of one is a copy of
/// references too: a read back of a closure from a heap slot (`let g = cb.f`)
/// uses the slot (classes H-S1 and H-RC1 of the review of stage F13).
fn copied_refs(em: &mut Em<'_>, q: &Place, al: &Alpha, a: &mut Access) -> R {
    if !q.has_deref() {
        return Ok(());
    }
    let holds = em
        .place_ty(q)
        .is_some_and(|t| ir_props(em.tys, t).holds_refs || crate::props::ir_has_fns(em.tys, t));
    if !holds {
        return Ok(());
    }
    let base = em.key(q.local)?;
    for &p in &al.places {
        a.vars.extend(em.owner_vars(p, Some(base)));
    }
    a.vars.sort();
    a.vars.dedup();
    Ok(())
}

/// The move of the value at `q` at node `n` (a `move` operand or a
/// `Consume`): `moved_at` of the base local, and for a part `moved_part` and
/// `rest_linear`. The rest of the local is linear if the type of another
/// part can hold a linear value and the state says that the rest of the
/// value can (a part that moved before holds nothing).
fn moved(em: &mut Em<'_>, n: NodeId, st: &State, q: &Place, al: &Alpha) -> R {
    let k = em.key(q.local)?;
    // A move of a capture of the environment moves its variable `E`: the
    // other captures are apart. The places of the capture have no owner,
    // so the move frees them as a part (`moved_part`): a reference into
    // the capture is invalid after it, also for a move of the whole capture
    // (P-1 of the review of group F, follow-up F20.2).
    if super::alpha::env_capture(em.p, em.body, q).is_some() {
        let Some(s) = em.base_var(em.body, q)? else {
            return Ok(());
        };
        em.facts.moved_at.push((s, n));
        em.facts
            .moved_part
            .extend(al.places.iter().map(|&m| (m, n)));
        // A handled body or a clause inside the closure body takes the value
        // out of the environment of the closure, a place of the frame below
        // it (stage R0d): the node changes that place too (A3 of the summary
        // oracle; the code of a clause gives it to the nodes that run it).
        if em.p.closure_of(em.body).is_none() {
            em.facts.lends_mut.extend(al.places.iter().map(|&m| (n, m)));
        }
        if q.proj.len() > 1 {
            // Another part of the capture can still hold a linear value.
            let t = super::alpha::env_capture(em.p, em.body, q)
                .and_then(|(c, ck, _)| super::alpha::capture_ty(em.p, em.tys, c, ck));
            let rest = q.proj.get(1..).unwrap_or(&[]);
            if t.is_some_and(|t| rest_linear(em.tys, t, rest)) {
                em.facts.rest_linear.push((s, n));
            }
        }
        return Ok(());
    }
    let Some(s) = em.s_var(k) else {
        return Ok(());
    };
    em.facts.moved_at.push((s, n));
    if !q.proj.is_empty() {
        em.facts
            .moved_part
            .extend(al.places.iter().map(|&m| (m, n)));
        let t = super::alpha::place_ty(em.p, em.tys, em.body, &Place::local(q.local));
        // The parts that moved before (the holes of the state) hold
        // nothing: `let (a, b) = p` ends `p` at the move of `p.1`. A move
        // of an element (`a[0]`, `s.v[0]`) leaves the other elements.
        let mut skip = st.holes_below(k, &[]);
        if move_prefix(q).len() == q.proj.len() {
            skip.extend(steps(&q.proj));
        }
        let by_type =
            t.is_some_and(|t| rest_linear(em.tys, t, &q.proj) && linear_outside(em.tys, t, &skip));
        let by_state = match steps(move_prefix(q)) {
            Some(path) if !path.is_empty() => {
                st.value(k, &[]).flat_without(&[path.as_slice()]).linear
            }
            _ => true,
        };
        if (by_type && by_state) || closures_stay(em, st, k, q) {
            em.facts.rest_linear.push((s, n));
        }
    }
    Ok(())
}

/// True if a closure that owns a linear value can stay in local `k` after a
/// move of the part `q` of it: another field holds one, or `q` is an element
/// and the elements can be more than one closure at the same time
/// (`AbsVal::many`; one element that an `if` chooses is one closure). The type
/// of a closure does not tell that it is linear, so [`rest_linear`] does not
/// see it.
fn closures_stay(em: &mut Em<'_>, st: &State, k: (BodyId, LocalId), q: &Place) -> bool {
    let prefix = move_prefix(q);
    let Some(path) = steps(prefix) else {
        return false;
    };
    let mut skip = st.holes_below(k, &[]);
    skip.push(path.clone());
    let taken = em.taken.iter().filter(|(x, _)| *x == k);
    skip.extend(taken.map(|(_, p)| p.clone()));
    // The value can be in the local as a whole (`let w = mk(c); w.x`): the
    // type tells if another part can hold a closure.
    let t = super::alpha::place_ty(em.p, em.tys, em.body, &Place::local(q.local));
    let other = t.is_none_or(|t| fns_outside(em.tys, t, &skip));
    let skip: Vec<&[PathStep]> = skip.iter().map(Vec::as_slice).collect();
    let rest = st.value(k, &[]).flat_without(&skip).fns;
    let mut linear = |fns: &std::collections::BTreeSet<FnVal>| {
        let mut cx = em.cx();
        fns.iter().any(|f| transfer::linear_closure(&mut cx, f))
    };
    if other && linear(&rest) {
        return true;
    }
    let element = q
        .proj
        .get(prefix.len()..)
        .unwrap_or(&[])
        .iter()
        .any(|p| matches!(p, Proj::Index(_)));
    let all = st.value(k, &path).flat();
    element && all.many && linear(&all.fns)
}

// ------------------------------------------------------------ statements

/// The template of statement `s` at node `n`, with the state `st` before
/// it. `pair` is the drop pair variable of a `Drop` right before an
/// `Assign`, or of the `Drop` itself.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a construct of a later
/// stage.
pub fn stmt(em: &mut Em<'_>, n: NodeId, st: &State, s: &StmtKind, pair: Option<VarId>) -> R {
    match s {
        StmtKind::Live(l) => live(em, n, st, *l),
        StmtKind::Dead(l) => dead(em, n, *l),
        StmtKind::Assign(p, rv) => assign(em, n, st, p, rv, pair),
        StmtKind::Drop(p) => drop_place(em, n, st, p, pair),
        StmtKind::Consume(p) => consume(em, n, st, p),
        StmtKind::Uninit(p) => uninit(em, n, p),
        StmtKind::Bounds(p, i) => bounds(em, n, st, p, i),
        StmtKind::Mention(p) => mention(em, n, st, p),
        StmtKind::Print(ops) => print(em, n, st, ops),
        StmtKind::UnwindValue(p, a) => unwind_value(em, n, st, p, a),
        StmtKind::UnwindKont(k) => unwind_kont(em, n, *k),
    }
}

/// `Live(l)`: the edge. The first value after it writes nothing
/// (`assign`).
///
/// If `l` is the temporary that the value of an assignment starts with,
/// each `N` variable of a variant step of the target binds here: it points
/// into the variant place of the target in the state before the value
/// (`docs/ir.md` 5.6, 6.3). The write of the target uses it.
///
/// # Errors
///
/// The errors of α.
pub fn live(em: &mut Em<'_>, n: NodeId, st: &State, l: LocalId) -> R {
    let vars = em.vars;
    for (base, v, var) in vars.named_by(em.body, l) {
        em.bind_variant(n, st, *var, base, *v)?;
    }
    Ok(())
}

/// `Dead(l)`: the end of the variables of `l`.
///
/// It gives `scope_end` of `S(l)`, of each `H` and `U` variable of `l` and of
/// `C(l)` on a normal path, and `unwound_at` in place of `scope_end` on a
/// cleanup path. A value that is not plain data ends here too.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn dead(em: &mut Em<'_>, n: NodeId, l: LocalId) -> R {
    let k = em.key(l)?;
    let vars = em.vars;
    let vs: Vec<VarId> = em
        .s_var(k)
        .into_iter()
        .chain(vars.parts_of(k.0, k.1).iter().map(|(_, _, v)| *v))
        .chain(vars.get(&VarKey::C(k.0, k.1)))
        .collect();
    let cleanup = em.cleanup;
    em.apply(n, kernel::end(&vs, cleanup));
    Ok(())
}

/// The pairs of `Summary::cap_kept` of closure `c` at the node `n` that makes
/// it: `Em::made_kept` gets them in the places of the body.
///
/// In a closure body, the pairs with a parameter go to the caller of the body
/// (`Summary::self_kept`). In a clause, a parameter points into the places of
/// the arguments of the perform too. So the node knows both places: a change
/// that makes the reference invalid is W0312 there.
///
/// # Errors
///
/// The errors of σ.
fn made_kept(em: &mut Em<'_>, n: NodeId, st: &State, c: weft_ir::ClosureId) -> R {
    use crate::analysis::apply;
    let Ok(sum) = em.sums.closure(c) else {
        return Ok(());
    };
    if sum.cap_kept.is_empty() {
        return Ok(());
    }
    let pairs = sum.cap_kept.clone();
    let body = em.body;
    let sigma = apply::capture_sigma(&mut em.cx(), body, st, c)?;
    let clause =
        em.p.body(body)
            .is_some_and(|b| matches!(b.kind, weft_ir::BodyKind::Clause(..)));
    for &(ref m, ref k, how) in &pairs {
        let ms = apply::iplaces(&mut em.cx(), &sigma, m)?;
        let ks = apply::iplaces(&mut em.cx(), &sigma, k)?;
        // A place with no parameter of the clause is a place of the site: the
        // run of the closure checks it (W0301).
        let given = clause
            && ms.iter().chain(&ks).any(|&q| {
                let root = em.facts.places.get(q.index()).map(|i| i.root);
                root.is_some_and(|r| {
                    matches!(
                        em.roots.role(r),
                        Some(super::alpha::Role::Param(b, _) | super::alpha::Role::Held(b, _)) if b == body
                    )
                })
            });
        for &x in &ks {
            for &q in &ms {
                em.made_kept.push((q, x, how));
                if given && apply::clashes(em.facts, (q, x, how)) {
                    em.facts.call_arg.push((n, x, how.root()));
                    em.facts.call_mut.push((n, q, crate::roots::KEPT_CHANGE));
                }
            }
        }
    }
    Ok(())
}

/// `Assign(p, rv)`: the operands of `rv` (a borrow uses its place and reads
/// its pointers; `Len` and `Discriminant` read their place), then the
/// destination:
///
/// - a whole local `l`: `rebound_at` of `S(l)` and of each `H` and `U`
///   variable of `l`; `points_into` of the places of the value (each `H`
///   variable gets the places of its part); `empty_at(S(l))` if the value
///   has no linear part; `mutates_at(n, root(l))` if `l` is a source local
///   that can hold a value before `n`. The first value after `Live` or
///   `Uninit` writes nothing.
/// - a part of `l`: `uses(S(l))`; `rebound_at` and `points_into` of the `H`
///   variables at or below the part; `rebound_at` of the `U` variables at
///   or below it; `mutates_at(n, α(p))`; `overwrites(S(l))` if the part can
///   hold a linear value.
/// - an element of `l`: as a part, with `points_into` of the variable
///   above it (a weak definition).
/// - a place through a reference: the write rule of the kernel
///   (`mutates_at`, the pointers, `writes_via`); a weak definition of each
///   local that the place can be; the end of the drop pair `pair`.
///
/// A reference into a place field of a `!Move` struct gives `ref_at` and
/// `ref_in` (W0605), and so does a reference in a place field of a struct
/// literal (`ref_at` only).
///
/// # Errors
///
/// The errors of α and of the analysis.
pub fn assign(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    place: &Place,
    rv: &Rvalue,
    pair: Option<VarId>,
) -> R {
    // W0705 (ADR 0014): a field or a payload of a literal, and a write into a
    // place with a declared type.
    super::flows::assign(em, n, st, place, rv)?;
    let ret_local = em.p.bodies.get(em.body.index()).map(|b| b.ret);
    let to_result = place.proj.is_empty() && Some(place.local) == ret_local;
    let wholes = transfer::moved_wholes(rv);
    let relocates = |em: &Em<'_>, l: LocalId| {
        to_result || em.key(l).is_ok_and(|k| em.vars.built_in_place(k.0, k.1))
    };
    // The `Kept` operands of a closure aggregate share the cell of their
    // variable: no copy of the value, so no move of a `once` value.
    let kept: Vec<bool> = match rv {
        Rvalue::Aggregate(weft_ir::AggKind::Closure(c), ops) => {
            let decl = em.p.closures.get(c.index());
            (0..ops.len())
                .map(|i| {
                    decl.and_then(|d| d.captures.get(i))
                        .is_some_and(|x| x.mode == weft_ir::CaptureMode::Kept)
                })
                .collect()
        }
        _ => Vec::new(),
    };
    for (i, op) in transfer::rvalue_operands(rv).into_iter().enumerate() {
        let relocate = match op {
            Operand::Move(q) if q.proj.is_empty() => relocates(em, q.local),
            _ => false,
        };
        let shares = kept.get(i).copied().unwrap_or(false);
        let reads = em.facts.reads_at.len();
        operand_moves(em, n, st, op, relocate, !shares)?;
        // The closure shares the cell of a `Kept` variable: the literal
        // reads no value of it, so a task that writes the variable does
        // not conflict with the literal (OR8, plan stage F18). A program
        // with no task keeps the read.
        if shares && !em.p.spawns.is_empty() {
            em.facts.reads_at.truncate(reads);
            // A `Kept` source through a reference (`*env.k` of a `ByRef`
            // capture, stage R0d): the literal reads the reference to find
            // the cell.
            if let Operand::Copy(q) | Operand::Move(q) = op {
                if q.has_deref() {
                    let al = em.alpha(st, q)?;
                    em.facts.reads_at.extend(al.ptrs.iter().map(|&x| (n, x)));
                }
            }
        }
        if let Operand::Const(weft_ir::Const::Fn(f, _)) = op {
            let sim =
                em.p.fns
                    .get(f.index())
                    .is_some_and(|d| d.intrinsic == Some(weft_ir::Intrinsic::SimRun));
            if sim {
                em.facts.sim_run_at.push(n);
            }
        }
    }
    let moving: Vec<&Operand> = transfer::rvalue_operands(rv)
        .into_iter()
        .enumerate()
        .filter(|(i, _)| !kept.get(*i).copied().unwrap_or(false))
        .map(|(_, op)| op)
        .collect();
    let at = em.facts.node(n).span;
    dup_moves(em, st, &moving, at)?;
    if let Rvalue::Aggregate(weft_ir::AggKind::Closure(c), ops) = rv {
        linear_fn_captures(em, st, *c, ops)?;
        made_kept(em, n, st, *c)?;
    }
    match rv {
        // An iterator over the elements borrows them (`docs/ir.md` 5.14).
        Rvalue::Iter(weft_ir::IterSource::Elems(q)) => {
            let (a, al) = em.access(st, q, false)?;
            let (f, _) = kernel::borrow(&a, &al.handles);
            em.apply(n, f);
        }
        Rvalue::Ref(q) => {
            let (mut a, al) = em.access(st, q, false)?;
            // The borrow of a `ByRef` capture for a closure reads no place
            // field of the variable: the body of the closure reads what it
            // reads, with the `U` variables of the maker.
            if place.proj.is_empty() && em.vars.is_capture_ref(em.body, place.local) {
                let k = em.key(q.local)?;
                let us: Vec<VarId> = em
                    .vars
                    .parts_of(k.0, k.1)
                    .iter()
                    .filter(|(kind, _, _)| *kind == PartKind::U)
                    .map(|(_, _, v)| *v)
                    .collect();
                a.vars.retain(|v| !us.contains(v));
            }
            // A borrow of a place that holds references, through a pointer,
            // uses the references there (R3RT2: a binding by reference). The
            // receiver of a call that grows a list does not.
            copied_refs(em, q, &al, &mut a)?;
            let slots = receiver_slots(em, &al.places);
            if !slots.is_empty() && place.proj.is_empty() && grows_list(em, place.local) {
                a.vars.retain(|v| !slots.contains(v));
            }
            let (f, _) = kernel::borrow(&a, &al.handles);
            em.apply(n, f);
        }
        // The test of a dispatch (plan stage R0z Z6) reads the closure value:
        // it reads its code, not its captures.
        Rvalue::Len(q) | Rvalue::ClosureIs(q, _) => {
            let (a, _) = em.access(st, q, true)?;
            em.apply(n, kernel::read(&a));
        }
        // The test of a variant binds the `W` variable of each variant step
        // that the body reads through `q` (`docs/ir.md` 6.3), but only of
        // the variants that the `Switch` after the test selects (stage
        // C1.4): a `match` is a chain of tests, one for each arm.
        Rvalue::Discriminant(q) => {
            let (mut a, _) = em.access(st, q, true)?;
            tag_there(em, st, q, &mut a.vars)?;
            em.apply(n, kernel::read(&a));
            let vars = em.vars;
            match selected_variants(em, place).as_deref() {
                // One variant (each test of the builder): its variable.
                Some(&[v]) => {
                    if let Some(var) = vars.get(&VarKey::W(em.body, q.clone(), v)) {
                        em.bind_variant(n, st, var, q, v)?;
                    }
                }
                selected => {
                    for &(v, var) in vars.tested_at(em.body, q) {
                        if selected.is_none_or(|s| s.contains(&v)) {
                            em.bind_variant(n, st, var, q, v)?;
                        }
                    }
                }
            }
        }
        Rvalue::Aggregate(weft_ir::AggKind::Struct(t), ops) => literal_fields(em, st, n, *t, ops)?,
        // The text of a part and a comparison read the whole value, through
        // its references (hole N2).
        Rvalue::Concat(ops) => {
            for op in ops {
                read_through(em, n, st, op)?;
            }
        }
        Rvalue::Binary(_, _, a, b) => {
            read_through(em, n, st, a)?;
            read_through(em, n, st, b)?;
        }
        _ => {}
    }
    // The target of an assignment, and the read of the target of a compound
    // assignment, use the `N` variables that bound where the value starts.
    let named = match rv {
        Rvalue::Use(Operand::Move(t)) if t.proj.is_empty() => {
            em.vars.named_of(em.body, t.local, place)
        }
        Rvalue::Binary(_, _, Operand::Copy(q), Operand::Move(t)) if t.proj.is_empty() => {
            em.vars.named_of(em.body, t.local, q)
        }
        _ => Vec::new(),
    };
    em.facts.uses.extend(named.into_iter().map(|v| (v, n)));
    let body = em.body;
    let mut v = transfer::rvalue(&mut em.cx(), body, st, rv)?;
    transfer::relocate_moved(&mut em.cx(), body, st, place, rv, &mut v)?;
    let dest = match transfer::move_path(em.p, body, place)? {
        Some(d) => Some(d),
        None => transfer::kept_whole(&mut em.cx(), body, st, place)?.map(|k| (k, Vec::new())),
    };
    // A `Kept` capture is the cell of a variable of the maker: a write
    // through the closure is a write of a place that the body does not own.
    let kept = matches!(
        super::alpha::env_capture(em.p, body, place),
        Some((_, _, weft_ir::CaptureMode::Kept))
    );
    match &dest {
        Some((k, path)) if path.is_empty() => whole(em, n, st, *k, &v),
        Some((k, path)) => part(em, n, st, *k, place, path, &v)?,
        None if !place.has_deref() && !kept => element(em, n, st, place, &v)?,
        None => through(em, n, st, place, &v)?,
    }
    if let Some(d) = pair {
        em.apply(n, kernel::end(&[d], false));
    }
    // The place fields of a value built in place go with it: a place field
    // with no value has no value in the destination.
    if dest.is_some() {
        for (steps_in, t) in wholes {
            if relocates(em, t) && !to_result {
                relocate(em, n, st, place, &steps_in, t)?;
            }
        }
    }
    place_field(em, st, n, place, &v)?;
    Ok(())
}

/// The variants that the test with destination `dest` selects: the values
/// of the arms of the `Switch` that ends the block of the test and reads
/// `dest`, if the test is the last statement of the block. `None` if the
/// test has another form: then each variant counts.
///
/// A read through `(b as v)` comes only after an arm of value `v` of such
/// a `Switch` (`irbuild::pattern`, `irbuild::place`). So a test that
/// cannot select `v` does not give the `W` variable of `v` a value: the
/// test of `v` comes later on each path to the read.
fn selected_variants(em: &Em<'_>, dest: &Place) -> Option<Vec<u32>> {
    let (block, at) = em.at;
    let b =
        em.p.bodies
            .get(em.body.index())?
            .blocks
            .get(block.index())?;
    if usize::try_from(at).ok()? + 1 != b.stmts.len() || !dest.proj.is_empty() {
        return None;
    }
    let TermKind::Switch {
        on: Operand::Move(on) | Operand::Copy(on),
        arms,
        ..
    } = &b.term.kind
    else {
        return None;
    };
    if on != dest {
        return None;
    }
    arms.iter().map(|(x, _)| u32::try_from(*x).ok()).collect()
}

/// The place fields of the whole local `t` that moves to `place` (at the
/// steps `steps_in` of the value): each `U` variable of `t` whose place can
/// have no value gives `unset_at` of the `U` variable of the destination,
/// in place of its `rebound_at`.
fn relocate(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    place: &Place,
    steps_in: &[PathStep],
    t: LocalId,
) -> R {
    let tk = em.key(t)?;
    let dk = em.key(place.local)?;
    let us: Vec<Vec<Proj>> = em
        .vars
        .parts_of(tk.0, tk.1)
        .iter()
        .filter(|(kind, _, _)| *kind == PartKind::U)
        .map(|(_, r, _)| r.clone())
        .collect();
    for r in us {
        let unset = steps(&r).is_none_or(|rs| !st.must_hold(tk, &rs));
        if !unset {
            continue;
        }
        let mut proj = place.proj.clone();
        proj.extend(steps_in.iter().map(|s| match s {
            PathStep::Field(i) => Proj::Field(weft_ir::FieldIdx(*i)),
            PathStep::Variant(v) => Proj::Variant(weft_ir::VariantIdx(*v)),
        }));
        proj.extend(r);
        let key = VarKey::U(dk.0, Place { local: dk.1, proj });
        if let Some(u) = em.vars.get(&key) {
            em.facts.rebound_at.retain(|x| *x != (u, n));
            em.facts.unset_at.push((u, n));
        }
    }
    Ok(())
}

/// The destination of an `Assign` is the whole local with key `k`.
fn whole(em: &mut Em<'_>, n: NodeId, st: &State, k: Key, v: &Tree) {
    let flat = v.flat();
    let inside = v.kids.values().any(|t| t.flat().linear);
    mark_fn_linear_in(em, k, &flat, inside);
    mark_fn_once(em, k, &flat);
    let s = em.s_var(k);
    if let Some(s) = s {
        em.facts.rebound_at.push((s, n));
        if flat.empty {
            em.facts.empty_at.push((s, n));
        }
        em.meet_uniq(s, flat.uniq);
    }
    em.facts
        .rebound_at
        .extend(em.vars.parts_of(k.0, k.1).iter().map(|(_, _, v)| (*v, n)));
    em.give_value(n, k, &[], v, s);
    if em.source_local(k) && st.may_hold(k) {
        if let Ok(r) = em.roots.local(em.p, em.tys, em.facts, k.0, k.1) {
            em.facts.mutates_at.push((n, r));
        }
    }
}

/// The local with key `k` can get the new value `v` at node `n`, or keep
/// its old value (a weak update, stage R0zrm P101): a closure that rebinds
/// a capture runs on some paths only (`transfer::Applied::alt`). No
/// variable is rebound: each one can hold the places of the new value too.
fn whole_weak(em: &mut Em<'_>, n: NodeId, st: &State, k: Key, v: &Tree) {
    let flat = v.flat();
    let inside = v.kids.values().any(|t| t.flat().linear);
    mark_fn_linear_in(em, k, &flat, inside);
    mark_fn_once(em, k, &flat);
    let s = em.s_var(k);
    if let Some(s) = s {
        em.meet_uniq(s, flat.uniq);
    }
    let hs = em.h_below(k, &[]);
    let all: Vec<&[PathStep]> = hs.iter().map(|(p, _)| p.as_slice()).collect();
    for (rel, var) in &hs {
        let deeper: Vec<&[PathStep]> = hs
            .iter()
            .filter(|(o, _)| o.len() > rel.len() && is_prefix(rel, o))
            .filter_map(|(o, _)| o.get(rel.len()..))
            .collect();
        let refs: Vec<PlaceId> = v.get(rel).flat_without(&deeper).refs.into_iter().collect();
        em.hold(Some(n), *var, &refs);
    }
    if let Some(s) = s {
        let refs: Vec<PlaceId> = v.flat_without(&all).refs.into_iter().collect();
        em.hold(Some(n), s, &refs);
    }
    if em.source_local(k) && st.may_hold(k) {
        if let Ok(r) = em.roots.local(em.p, em.tys, em.facts, k.0, k.1) {
            em.facts.mutates_at.push((n, r));
        }
    }
}

/// The destination of an `Assign` is the part `path` of the local with key
/// `k`.
fn part(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    k: Key,
    place: &Place,
    path: &[PathStep],
    v: &Tree,
) -> R {
    // A new value of a whole `ByMove` capture of a closure body: its `E`
    // variable gets a new value.
    if let Some((c, ck, weft_ir::CaptureMode::ByMove)) =
        super::alpha::env_capture(em.p, em.body, place)
    {
        let cb = em.p.closures.get(c.index()).map_or(em.body, |d| d.body);
        if path.len() == 1 {
            if let Some(e) = em.vars.get(&VarKey::E(cb, ck)) {
                let flat = v.flat();
                em.facts.rebound_at.push((e, n));
                if flat.empty {
                    em.facts.empty_at.push((e, n));
                }
                let refs: Vec<PlaceId> = flat.refs.into_iter().collect();
                em.hold(None, e, &refs);
            }
            let al = em.alpha(st, place)?;
            em.facts
                .mutates_at
                .extend(al.places.iter().map(|&m| (n, m)));
            return Ok(());
        }
    }
    let s = em.s_var(k);
    // The variable of the moves of the value: `S` of the local, or `E` of a
    // `ByMove` capture for a write below the capture. `root` is the move
    // path of that variable.
    let (mover, root) = match super::alpha::env_capture(em.p, em.body, place) {
        Some((c, ck, weft_ir::CaptureMode::ByMove)) => {
            let cb = em.p.closures.get(c.index()).map_or(em.body, |d| d.body);
            (
                em.vars.get(&VarKey::E(cb, ck)),
                path.get(..1).unwrap_or(&[]),
            )
        }
        _ => (s, &[][..]),
    };
    if let Some(m) = mover {
        match refill(em, st, k, place, root, path) {
            Refill::Use => em.facts.uses.push((m, n)),
            Refill::Part => {}
            Refill::Whole => em.facts.rebound_at.push((m, n)),
        }
    }
    let tests = em.tests_of(place)?;
    em.facts.uses.extend(tests.into_iter().map(|w| (w, n)));
    // A part below `path`, also behind a pointer of the old value (the
    // place below a `Box`, `(*(n.next as Some).0)`): the old value goes,
    // and the new value gives the part its value (follow-up F8.1, a `None`
    // with no place field).
    em.facts.rebound_at.extend(
        em.vars
            .parts_of(k.0, k.1)
            .iter()
            .filter(|(_, proj, _)| {
                let fields = proj
                    .iter()
                    .take_while(|p| matches!(p, Proj::Field(_) | Proj::Variant(_)))
                    .count();
                proj.get(..fields)
                    .and_then(steps)
                    .is_some_and(|x| is_prefix(path, &x))
            })
            .map(|(_, _, v)| (*v, n)),
    );
    // The places of a part with no variable of its own go to the variable
    // above it: no `rebound_at`, the other parts keep their places.
    let above = em
        .h_below(k, &[])
        .into_iter()
        .filter(|(p, _)| p.len() < path.len() && is_prefix(p, path))
        .max_by_key(|(p, _)| p.len())
        .map(|(_, v)| v)
        .or(s);
    em.give_value(n, k, path, v, above);
    // A linear closure in a part of the local (`cb.f = || rollback(t)`):
    // the local holds a linear value (class H-LIN of the review of stage
    // F13).
    mark_fn_linear_in(em, k, &v.flat(), true);
    mark_fn_once(em, k, &v.flat());
    let al = em.alpha(st, place)?;
    em.facts
        .mutates_at
        .extend(al.places.iter().map(|&m| (n, m)));
    // The local holds the linear value after the store: a linear part, or
    // a linear closure in a part with a function type (class H-LIN; the
    // store into a local whose value was plain data, `cb.f = || unlock(l)`
    // after `Cb { f: || print(0) }`, stage C1).
    if let (Some(s), Some(t)) = (s, em.place_ty(place)) {
        let closure = v.flat().linear && crate::props::ir_has_fns(em.tys, t);
        if ir_props(em.tys, t).linear || closure {
            em.facts.overwrites.push((s, n));
        }
    }
    Ok(())
}

/// What a new value of a part does to the variable of the moves of its
/// value ([`refill`]).
enum Refill {
    /// The write uses the variable: the value can have no value there
    /// (W0302 if it moved).
    Use,
    /// The write goes into a value that is there, but another part can
    /// have no value: the variable stays as it is.
    Part,
    /// The write gives a value to each part that can have no value: the
    /// value is whole again (`rebound_at`).
    Whole,
}

/// What the new value of the part `path` of the local with key `k` does to
/// the variable of the moves of the value at move path `root` (`S` of the
/// local, or `E` of a `ByMove` capture). The state `st` is the state before
/// the write.
///
/// The write is not a use if the value is there above `path`: a part moved
/// out at or below `path` gets a new value. If no hole stays after the
/// write, the value is whole again. This applies only to a value of plain
/// shape (no linear, `once`, `!Move` part, no reference, function value or
/// `Rc` handle), to a value with a hole, and to a local of this body or, in a
/// handled body or a clause, of a body around it (not of the maker of a
/// closure: a closure can run at another time, so its state does not
/// show the moves of the maker): the
/// other cases keep the use (a part move is a move of the whole value,
/// `docs/ir.md` 6.3).
fn refill(
    em: &mut Em<'_>,
    st: &State,
    k: Key,
    place: &Place,
    root: &[PathStep],
    path: &[PathStep],
) -> Refill {
    let holes = st.holes_below(k, root);
    if holes.is_empty() || !st.holds_above(k, path) || !plain_root(em, k, place, root) {
        return Refill::Use;
    }
    let rel = path.get(root.len()..).unwrap_or(&[]);
    if st.must_reach(k, root) && holes.iter().all(|h| is_prefix(rel, h)) {
        Refill::Whole
    } else {
        Refill::Part
    }
}

/// The test of the variant of `q` reads only the tag of the value. If a part
/// below `q` moved out (a payload) and the value is there at `q`, the test
/// is not a use of the moved value: removes `S` of the local (or `E` of a
/// `ByMove` capture) from `vars`, with the conditions of [`refill`].
fn tag_there(em: &mut Em<'_>, st: &State, q: &Place, vars: &mut Vec<VarId>) -> R {
    let Some((k, path)) = transfer::move_path(em.p, em.body, q)? else {
        return Ok(());
    };
    if q.proj.len() != path.len() {
        return Ok(());
    }
    let (mover, root) = match super::alpha::env_capture(em.p, em.body, q) {
        Some((c, ck, weft_ir::CaptureMode::ByMove)) => {
            let cb = em.p.closures.get(c.index()).map_or(em.body, |d| d.body);
            (
                em.vars.get(&VarKey::E(cb, ck)),
                path.get(..1).unwrap_or(&[]).to_vec(),
            )
        }
        _ => (em.s_var(k), Vec::new()),
    };
    let Some(m) = mover else {
        return Ok(());
    };
    let holes = st.holes_below(k, &root);
    let rel = path.get(root.len()..).unwrap_or(&[]);
    let below = !holes.is_empty()
        && holes
            .iter()
            .all(|h| h.len() > rel.len() && is_prefix(rel, h));
    if below && st.must_reach(k, &path) && plain_root(em, k, q, &root) {
        vars.retain(|&v| v != m);
    }
    Ok(())
}

/// True if the value at move path `root` of the local with key `k` (the base
/// local of `place`) is a value of plain shape, of a local that the state of
/// this body follows (the conditions of [`refill`]).
fn plain_root(em: &mut Em<'_>, k: Key, place: &Place, root: &[PathStep]) -> bool {
    if k.0 != em.body && em.p.closure_of(em.body).is_some() {
        return false;
    }
    let base = Place {
        local: place.local,
        proj: place.proj.get(..root.len()).unwrap_or(&[]).to_vec(),
    };
    em.place_ty(&base).is_some_and(|t| {
        let pr = ir_props(em.tys, t);
        let fns = crate::props::ir_has_fns(em.tys, t);
        let shaped = [
            pr.linear,
            pr.once,
            pr.immovable,
            pr.callable,
            pr.generic,
            pr.holds_refs,
            fns,
        ];
        !shaped.contains(&true) && transfer::rc_inners(em.tys, t).is_empty()
    })
}

/// The destination of an `Assign` is an element of a local (an index or
/// the elements, with no dereference).
fn element(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place, v: &Tree) -> R {
    let (a, _) = em.access(st, place, false)?;
    let k = em.key(place.local)?;
    let s = em.s_var(k);
    let prefix = steps(move_prefix(place)).unwrap_or_default();
    let holder = em
        .h_below(k, &[])
        .into_iter()
        .filter(|(p, _)| is_prefix(p, &prefix))
        .max_by_key(|(p, _)| p.len())
        .map(|(_, v)| v)
        .or(s);
    let refs: Vec<PlaceId> = v.flat().refs.into_iter().collect();
    let f = Frag {
        uses: a.vars.clone(),
        reads: a.ptrs.clone(),
        mutates: a.places,
        ..Frag::default()
    };
    em.apply(n, f);
    if let Some(h) = holder {
        em.hold(Some(n), h, &refs);
    }
    mark_fn_linear_in(em, k, &v.flat(), true);
    mark_fn_once(em, k, &v.flat());
    if let (Some(s), Some(t)) = (s, em.place_ty(place)) {
        if ir_props(em.tys, t).linear {
            em.facts.overwrites.push((s, n));
        }
    }
    Ok(())
}

/// True if the type of `place` can hold a function value.
fn place_has_fns(em: &mut Em<'_>, place: &Place) -> bool {
    let t = em.place_ty(place);
    t.is_some_and(|t| crate::props::ir_has_fns(em.tys, t))
}

/// The destination of an `Assign` goes through a reference.
fn through(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place, v: &Tree) -> R {
    let (mut a, al) = em.access(st, place, false)?;
    // A store into a path that the local owns through a `Box` gives the
    // place fields at or below it a value: the store does not read them.
    if owned_prefix(place).len() == place.proj.len() {
        let k = em.key(place.local)?;
        let given: Vec<VarId> = em
            .vars
            .parts_of(k.0, k.1)
            .iter()
            .filter(|(kind, proj, _)| *kind == PartKind::U && is_prefix(&place.proj, proj))
            .map(|(_, _, v)| *v)
            .collect();
        a.vars.retain(|v| !given.contains(v));
        em.facts
            .rebound_at
            .extend(given.into_iter().map(|u| (u, n)));
    }
    // `writes_via`: the first dereference is of a whole local of type `&X`,
    // with no reference in `X` (the rule of `via_receiver` and of the old
    // lowering, `writes_through`).
    let via = match place.proj.first() {
        Some(Proj::Deref(weft_ir::DerefKind::Ref)) => {
            let k = em.key(place.local)?;
            let plain = em
                .place_ty(&Place::local(place.local))
                .and_then(|t| match em.tys.try_get(t) {
                    Some(Ty::Ref(x)) => Some(*x),
                    _ => None,
                })
                .is_some_and(|x| !ir_props(em.tys, x).holds_refs);
            let refs: Vec<PlaceId> = st.value(k, &[]).flat().refs.into_iter().collect();
            match em.s_var(k) {
                Some(s) if plain && !refs.is_empty() => Some((s, refs)),
                _ => None,
            }
        }
        _ => None,
    };
    let facts = &*em.facts;
    let below = |m: PlaceId, d: PlaceId| {
        let mut cur = Some(m);
        while let Some(c) = cur {
            if c == d {
                return true;
            }
            cur = facts.places.get(c.index()).and_then(|i| i.parent);
        }
        false
    };
    let f = kernel::write_through(&a, via.as_ref().map(|(s, r)| (*s, r.as_slice())), &below);
    em.apply(n, f);
    // A linear closure through a pointer (`c.f = || rollback(t)` with
    // `c = &cb`, a `Box`, an `rc` object): the local that owns the place, or
    // the local of each handle on the way, holds a linear value (class H-LIN
    // of the review of stage F13). A place of a caller gets it from the part
    // `put_fns` ([`put_linear`]).
    // The store gives the local a new linear value (`overwrites`): it is
    // live after the node, and a linear value there before is overwritten.
    // A store of another value over a linear closure overwrites it too.
    let flat = v.flat();
    let fns = place_has_fns(em, place);
    // A `once` closure through a pointer: the local that owns the place, or
    // the local of each handle on the way, holds it (hole C1-HB, stage
    // C1.6).
    if fns && once_fns(em, &flat) {
        let mut owners: Vec<Key> = al
            .places
            .iter()
            .filter_map(|&q| em.roots.path_of(em.facts, q).map(|(k, _)| k))
            .collect();
        owners.extend(
            al.handles
                .iter()
                .filter_map(|&h| whole_or_local_handle(em, h)),
        );
        for k in owners {
            mark_fn_once(em, k, &flat);
        }
    }
    let mut keys: Vec<Key> = Vec::new();
    for &q in &al.places {
        if let Some((k, path)) = em.roots.path_of(em.facts, q) {
            let before = st.value(k, &path).flat();
            if fns && (flat.linear || before.linear) {
                keys.push(k);
            }
        }
    }
    if fns && flat.linear {
        keys.extend(
            al.handles
                .iter()
                .filter_map(|&h| whole_or_local_handle(em, h)),
        );
    }
    keys.sort();
    keys.dedup();
    for k in keys {
        let mut lin = flat.clone();
        lin.linear = true;
        mark_fn_linear_in(em, k, &lin, true);
        if let Some(s) = em.s_var(k) {
            if em.facts.var(s).flags.linear {
                em.facts.overwrites.push((s, n));
            }
        }
    }
    // A store of a reference into a local through a pointer: a weak
    // definition of the variable of the place (no `rebound_at`).
    let refs: Vec<PlaceId> = v.flat().refs.into_iter().collect();
    if refs.is_empty() {
        return Ok(());
    }
    // A self-reference field has its own check (W0605).
    let self_ref = field_place(em, st, place)?.is_some();
    let sp = em.facts.node(n).span;
    let own = (!al.handles.is_empty()).then_some((st, al.handles.as_slice()));
    for &q in &al.places {
        store(em, n, q, &refs, sp, !self_ref, own);
    }
    Ok(())
}

/// The references `refs` go into place `q` at a node with span `span`. A
/// place of a local: a weak definition of the variable of the place (no
/// `rebound_at`). A place that a caller keeps (behind a reference
/// parameter, in an `rc` object): with `check`, the W0204 store check gets
/// it ([`Stored`]). `own` is the state before the node and the handle
/// places through which the store reaches `q`, if the template knows them
/// ([`rc_handles`]).
fn store(
    em: &mut Em<'_>,
    n: NodeId,
    q: PlaceId,
    refs: &[PlaceId],
    span: Span,
    check: bool,
    own: Option<(&State, &[PlaceId])>,
) {
    let Some((k, path)) = em.roots.path_of(em.facts, q) else {
        if check {
            let (same, maybe_same) = rc_handles(em, q, refs, own);
            em.stored.push(Stored {
                into: q,
                refs: refs.to_vec(),
                span,
                same,
                maybe_same,
            });
        }
        return;
    };
    let holder = em
        .h_below(k, &[])
        .into_iter()
        .filter(|(p, _)| is_prefix(p, &path))
        .max_by_key(|(p, _)| p.len())
        .map(|(_, v)| v)
        .or_else(|| em.s_var(k));
    if let Some(h) = holder {
        em.hold(Some(n), h, refs);
    }
}

/// The handle places of `refs` that are a whole local handle `h.*` of the
/// `rc` type of the object that gets the store into `q` (the W0204 store
/// check, `docs/ir.md` 6.9): the handles that can be a handle of that object
/// (the first list) and the handles that can be a copy of one (the second
/// list).
///
/// A handle of the store itself (in `own`) is a handle of the object. A
/// local whose value can come from the same local or parameter as a handle
/// of the store (`let d = c.clone()`) can be a copy: the facts cannot tell
/// if the objects are the same, unless the IR shows that the local is a
/// copy of the one handle parameter of the store ([`same_object`], stage
/// R0c). Another local is a handle of another object
/// (`let d = newc()`, a second parameter): the object of `h` can go away at
/// the return, so the check reports it (class AB-RC1 of the review of stage
/// F13). A handle in a container, a struct or a tuple is no whole local:
/// the check reports it, as the old lowering (class AB-RC2). With no `own`
/// (a template that does not know the handle of the store) each whole local
/// handle is in the first list, as the old lowering.
fn rc_handles(
    em: &Em<'_>,
    q: PlaceId,
    refs: &[PlaceId],
    own: Option<(&State, &[PlaceId])>,
) -> (Vec<PlaceId>, Vec<PlaceId>) {
    let mut same = Vec::new();
    let mut maybe = Vec::new();
    let into = em.facts.places.get(q.index()).map(|i| i.root);
    for &r in refs {
        let group = em
            .roots
            .handle_group(r)
            .and_then(|g| em.facts.places.get(g.index()).map(|i| i.root));
        if group.is_none() || group != into {
            continue;
        }
        let Some(k) = whole_local_handle(em, r) else {
            continue;
        };
        let Some((st, own)) = own else {
            same.push(r);
            continue;
        };
        let mine = handle_sources(em, st, k);
        if own.contains(&r) {
            // A handle of the store. It is the handle of the object only if
            // each other handle of the store is a handle of the same local.
            // A join of handles (`if b { &c } else { &d }`) can store into
            // another object: a handle whose sources are not the sources of
            // `h` is a handle of another object (W0204, class AB-RC1-join of
            // the final check of group C), and a handle that shares a source
            // can be a copy.
            let mut other = false;
            let mut copy = false;
            for &h in own {
                let Some(o) = whole_or_local_handle(em, h) else {
                    copy = true;
                    continue;
                };
                if o == k {
                    continue;
                }
                match (&mine, handle_sources(em, st, o)) {
                    (Some(m), Some(x)) if m.is_disjoint(&x) => other = true,
                    _ => copy = true,
                }
            }
            if other {
                continue;
            }
            if copy {
                maybe.push(r);
            } else {
                same.push(r);
            }
            continue;
        }
        // The locals and parameters that the handles of the store can come
        // from. A handle of the store that is not of a local (a handle in an
        // `rc` object) can be a copy of any handle.
        let mut sources = std::collections::BTreeSet::new();
        let mut known = true;
        for &h in own {
            match whole_or_local_handle(em, h).and_then(|o| handle_sources(em, st, o)) {
                Some(o) => sources.extend(o),
                None => known = false,
            }
        }
        let shared = mine.is_none_or(|m| m.iter().any(|x| sources.contains(x)));
        if !known || shared {
            // A copy of the one handle of the store that is sure to be a
            // handle of its object (stage R0c, [`same_object`]).
            if store_handle(em, own).is_some_and(|h| same_object(em.p, k, h)) {
                same.push(r);
            } else {
                maybe.push(r);
            }
        }
    }
    (same, maybe)
}

/// The key of the parameter or the local `h` if each handle place of `own`
/// is the handle place `h.*` of the whole value of `h`: the store reaches
/// the object through `h` only.
fn store_handle(em: &Em<'_>, own: &[PlaceId]) -> Option<Key> {
    let mut out: Option<Key> = None;
    for &r in own {
        let parent = em.facts.places.get(r.index())?.parent?;
        let info = em.facts.places.get(parent.index())?;
        if !info.steps.is_empty() {
            return None;
        }
        let k = match em.roots.role(info.root)? {
            super::alpha::Role::Local(k) => k,
            super::alpha::Role::Param(b, i) => param_key(em, b, i)?,
            _ => return None,
        };
        if out.is_some_and(|o| o != k) {
            return None;
        }
        out = Some(k);
    }
    out
}

/// True if the whole handle in local `k` is sure to be a handle of the
/// object of the handle in parameter `h` at each point of the frame (the
/// W0204 store check, stage R0c): `k` gets a value at one place only, `let
/// d = c.clone()` (or a copy `let d = c`), and `h` never gets a new value.
///
/// The rule reads the IR of each body of the frame (the upvar locals of
/// `k` and `h` are the same cells). It fails (the check then reports W0204)
/// for each other write of the handles: a second assignment of `k`, an
/// assignment of `h`, a reference to the whole handle (other than the
/// receiver of an `Rc.clone`), and a closure that captures `k` or `h` by
/// reference (`ByRef`, `Kept`). A write through a handle (`d.data.push(1)`)
/// changes the object, not the handle, so it does not count.
fn same_object(p: &weft_ir::Program, k: Key, h: Key) -> bool {
    use weft_ir::{Callee, LocalKind, Proj, Rvalue, StmtKind};
    if k == h {
        return true;
    }
    let is_param = p
        .body(h.0)
        .and_then(|b| b.local(h.1))
        .is_some_and(|d| matches!(d.kind, LocalKind::Param(_)));
    if !is_param {
        return false;
    }
    let owner = |b: BodyId, l: weft_ir::LocalId| super::alpha::owner_local(p, b, l).ok();
    // The handle (`k` or `h`) whose whole value the place `q` names: not a
    // place through the handle.
    let target = |b: BodyId, q: &Place| -> Option<Key> {
        if matches!(q.proj.first(), Some(Proj::Deref(_))) {
            return None;
        }
        owner(b, q.local).filter(|o| *o == k || *o == h)
    };
    let is_clone = |f: weft_ir::FnId| {
        p.fns
            .get(f.index())
            .is_some_and(|d| d.body.is_none() && d.name == "Rc.clone")
    };
    // A closure that captures a cell of `k` or `h`.
    for c in &p.closures {
        for cap in &c.captures {
            let by_cell = matches!(
                cap.mode,
                weft_ir::CaptureMode::ByRef | weft_ir::CaptureMode::Kept
            );
            if by_cell && target(c.maker, &cap.source).is_some() {
                return false;
            }
        }
    }
    let mut defs = 0usize;
    for (bi, b) in p.bodies.iter().enumerate() {
        let Ok(bi) = u32::try_from(bi) else {
            return false;
        };
        let body = BodyId(bi);
        // The temporaries that hold a reference to the whole handle of `h`:
        // each one must be the receiver of an `Rc.clone`.
        let mut refs: Vec<weft_ir::LocalId> = Vec::new();
        for blk in &b.blocks {
            for st in &blk.stmts {
                match &st.kind {
                    StmtKind::Assign(q, rv) => {
                        if let Some(o) = target(body, q) {
                            if o == h {
                                return false;
                            }
                            defs += 1;
                            if !copies_handle(p, body, rv, h) {
                                return false;
                            }
                        }
                        if let Rvalue::Ref(x) = rv {
                            match target(body, x) {
                                Some(o) if o == h && q.proj.is_empty() && x.proj.is_empty() => {
                                    refs.push(q.local);
                                }
                                Some(_) => return false,
                                None => {}
                            }
                        }
                    }
                    StmtKind::Uninit(q) if target(body, q).is_some() => return false,
                    _ => {}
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
            if let Some(o) = dest.and_then(|q| target(body, q)) {
                if o == h {
                    return false;
                }
                defs += 1;
                // The one form of a call that gives `k` its value:
                // `Rc.clone(&h)`.
                let TermKind::Call {
                    callee: Callee::Fn(f, _),
                    args,
                    ..
                } = &blk.term.kind
                else {
                    return false;
                };
                let arg_ok = matches!(
                    args.as_slice(),
                    [Operand::Move(t) | Operand::Copy(t)]
                        if t.proj.is_empty() && is_ref_of(p, body, t.local, h)
                );
                if !is_clone(*f) || !arg_ok {
                    return false;
                }
            }
        }
        // Each reference to the whole handle of `h` goes to an `Rc.clone`.
        for t in refs {
            let receiver = b.blocks.iter().any(|blk| {
                matches!(
                    &blk.term.kind,
                    TermKind::Call { callee: Callee::Fn(f, _), args, .. }
                        if is_clone(*f)
                            && matches!(args.as_slice(), [Operand::Move(x) | Operand::Copy(x)] if x.local == t && x.proj.is_empty())
                )
            });
            let temp = b
                .local(t)
                .is_some_and(|d| matches!(d.kind, LocalKind::Temp(_)));
            if !receiver || !temp {
                return false;
            }
        }
    }
    defs == 1
}

/// True if the rvalue `rv` of body `body` is a copy or a move of the whole
/// handle of `h`.
fn copies_handle(p: &weft_ir::Program, body: BodyId, rv: &weft_ir::Rvalue, h: Key) -> bool {
    match rv {
        weft_ir::Rvalue::Use(Operand::Copy(q) | Operand::Move(q)) => {
            q.proj.is_empty() && super::alpha::owner_local(p, body, q.local).ok() == Some(h)
        }
        _ => false,
    }
}

/// True if local `t` of body `body` gets a value at one place only, a
/// reference to the whole handle of `h` (`_t = &_h`).
fn is_ref_of(p: &weft_ir::Program, body: BodyId, t: weft_ir::LocalId, h: Key) -> bool {
    let Some(b) = p.body(body) else {
        return false;
    };
    let mut found = 0usize;
    for blk in &b.blocks {
        for st in &blk.stmts {
            if let weft_ir::StmtKind::Assign(q, rv) = &st.kind {
                if q.local != t {
                    continue;
                }
                let ok = q.proj.is_empty()
                    && matches!(rv, weft_ir::Rvalue::Ref(x)
                        if x.proj.is_empty() && super::alpha::owner_local(p, body, x.local).ok() == Some(h));
                if !ok {
                    return false;
                }
                found += 1;
            }
        }
    }
    found == 1
}

/// The key of local `h` if `r` is the handle place `h.*` of the whole local
/// `h`.
fn whole_local_handle(em: &Em<'_>, r: PlaceId) -> Option<Key> {
    let parent = em.facts.places.get(r.index())?.parent?;
    let info = em.facts.places.get(parent.index())?;
    if !info.steps.is_empty() {
        return None;
    }
    match em.roots.role(info.root)? {
        super::alpha::Role::Local(k) => Some(k),
        _ => None,
    }
}

/// The key of the local or the parameter that owns the handle place `r`,
/// at any depth (`hs[].*` gives `hs`).
fn whole_or_local_handle(em: &Em<'_>, r: PlaceId) -> Option<Key> {
    let root = em.facts.places.get(r.index())?.root;
    match em.roots.role(root)? {
        super::alpha::Role::Local(k) => Some(k),
        super::alpha::Role::Param(b, i) => param_key(em, b, i),
        _ => None,
    }
}

/// The key of the local of parameter `i` of body `b`.
fn param_key(em: &Em<'_>, b: BodyId, i: u32) -> Option<Key> {
    let body = em.p.bodies.get(b.index())?;
    body.params.get(i as usize).map(|&l| (b, l))
}

/// The locals and parameters that the value of local `k` can come from in
/// state `st`: `k`, and each local or parameter whose place a reference in
/// the value points into, to a fixpoint (a copy of a handle,
/// `let d = c.clone()`, points into `c`). None for more than 64 locals:
/// the caller then cannot tell the objects apart.
fn handle_sources(em: &Em<'_>, st: &State, k: Key) -> Option<std::collections::BTreeSet<Key>> {
    let mut seen = std::collections::BTreeSet::new();
    let mut work = vec![k];
    while let Some(x) = work.pop() {
        if !seen.insert(x) {
            continue;
        }
        if seen.len() > 64 {
            return None;
        }
        for r in st.value(x, &[]).flat().refs {
            let Some(info) = em.facts.places.get(r.index()) else {
                continue;
            };
            let next = match em.roots.role(info.root) {
                Some(super::alpha::Role::Local(y)) => Some(y),
                Some(super::alpha::Role::Param(b, i)) => param_key(em, b, i),
                _ => None,
            };
            work.extend(next.filter(|y| !seen.contains(y)));
        }
    }
    Some(seen)
}

/// The stated place of the place field that `place` names, if `place` is a
/// place field of a struct: the places of the field in terms of the place
/// of the struct, and the text.
fn field_place(
    em: &mut Em<'_>,
    st: &State,
    place: &Place,
) -> Result<Option<(Vec<PlaceId>, String)>, AlphaError> {
    let Some((Proj::Field(f), base)) = place.proj.split_last() else {
        return Ok(None);
    };
    let base = Place {
        local: place.local,
        proj: base.to_vec(),
    };
    let Some(t) = em.place_ty(&base) else {
        return Ok(None);
    };
    let Some(Ty::Adt(a, _)) = em.tys.try_get(t).cloned() else {
        return Ok(None);
    };
    let Some(sp) = sema_field_place(em.sema, a, f.index()) else {
        return Ok(None);
    };
    let bases = vec![em.alpha(st, &base)?.places];
    let allowed = super::decls::subst(em.p, em.tys, em.facts, em.roots, &sp, &bases);
    Ok(Some((allowed, sp.text)))
}

/// The stated place of field `i` of definition `a` of the analysis.
fn sema_field_place(
    sema: &crate::Program,
    a: weft_ir::AdtId,
    i: usize,
) -> Option<crate::program::SigPlace> {
    let d = sema.adts.get(a.index())?;
    match &d.kind {
        crate::program::AdtKind::Struct(fs) => fs.get(i).and_then(|f| f.place.clone()),
        _ => None,
    }
}

/// The places of `refs` that a stated place can hold: not a handle place.
pub(super) fn named_refs(em: &Em<'_>, refs: impl IntoIterator<Item = PlaceId>) -> Vec<PlaceId> {
    refs.into_iter()
        .filter(|&r| !em.roots.is_handle(r))
        .collect()
}

/// W0605: a reference into place field `place` of a `!Move` struct must be
/// inside the stated place of the field (`ref_at`, `ref_in`, on a node with
/// no edges that only `ref_outside` reads).
///
/// A store to a place field of a struct behind a parameter also replaces the
/// value that the field has from the entry on (`Holders::entry_slot`), if the
/// place is one place.
fn place_field(em: &mut Em<'_>, st: &State, n: NodeId, place: &Place, v: &Tree) -> R {
    if let ([q], false) = (&em.alpha(st, place)?.places[..], place.proj.is_empty()) {
        // A store to one place behind a reference parameter ends what the
        // caller has there (`Holders::param_slot`).
        let steps = &em.facts.place(*q).steps;
        let one = em.facts.wild_base(*q).is_none()
            && steps.iter().all(|s| s.kind != weft_facts::StepKind::Elem);
        if one {
            em.holders.replaces(em.facts, *q, n);
        }
    }
    let Some((allowed, text)) = field_place(em, st, place)? else {
        return Ok(());
    };
    if let [q] = em.alpha(st, place)?.places[..] {
        // A place of an `Rc` group stands for each object of the type.
        let one = em.roots.role(em.facts.place(q).root) != Some(super::alpha::Role::Group);
        if let Some(var) = em.holders.entry_var(em.facts, q).filter(|_| one) {
            em.facts.rebound_at.push((var, n));
        }
    }
    let refs = named_refs(em, v.flat().refs);
    if refs.is_empty() {
        return Ok(());
    }
    // The text names the places of the struct in the body (`f.buf[]`), as
    // the old lowering, if the struct is a local or a parameter of the
    // source. Else it is the stated place (`self.buf[]`).
    let named =
        em.p.bodies
            .get(em.body.index())
            .and_then(|b| b.locals.get(place.local.index()))
            .is_some_and(|d| {
                d.name.is_some() && matches!(d.kind, LocalKind::User | LocalKind::Param(_))
            });
    let text = if named && !allowed.is_empty() {
        let shown: Vec<&str> = allowed
            .iter()
            .map(|&d| em.facts.place(d).display.as_str())
            .collect();
        shown.join(" | ")
    } else {
        text
    };
    let sp = em.facts.node(n).span;
    let m = em.facts.add_ir_node(sp, "field", "field", "");
    em.facts.ref_in.extend(allowed.into_iter().map(|d| (m, d)));
    em.facts.ref_at.extend(refs.into_iter().map(|r| (m, r)));
    em.facts.ref_sites.push(RefSite {
        node: m,
        kind: RefKind::Field,
        needs: text,
    });
    Ok(())
}

/// W0605 for a struct literal: a reference in a place field of the literal
/// has no stated place of the body (`ref_at` with no `ref_in`): the struct
/// has no place yet.
fn literal_fields(em: &mut Em<'_>, st: &State, n: NodeId, t: TyId, ops: &[Operand]) -> R {
    let Some(Ty::Adt(a, _)) = em.tys.try_get(t).cloned() else {
        return Ok(());
    };
    let names: Vec<(usize, String)> = match em.sema.adts.get(a.index()).map(|d| &d.kind) {
        Some(crate::program::AdtKind::Struct(fs)) => fs
            .iter()
            .enumerate()
            .filter(|(_, f)| f.place.is_some())
            .map(|(i, f)| (i, f.name.clone()))
            .collect(),
        _ => return Ok(()),
    };
    for (i, name) in names {
        let Some(op) = ops.get(i) else {
            continue;
        };
        let body = em.body;
        let v = transfer::operand(&mut em.cx(), body, st, op)?;
        let refs = named_refs(em, v.flat().refs);
        if refs.is_empty() {
            continue;
        }
        let needs = sema_field_place(em.sema, a, i).map_or_else(String::new, |p| p.text);
        let sp = em.facts.node(n).span;
        let m = em.facts.add_ir_node(sp, "field", "field", "");
        em.facts.ref_at.extend(refs.into_iter().map(|r| (m, r)));
        em.facts.ref_sites.push(RefSite {
            node: m,
            kind: RefKind::Literal { field: name },
            needs,
        });
    }
    Ok(())
}

/// `Drop(p)`: the old value of a place behind a pointer goes away.
///
/// It uses and reads the pointers of `p`, changes `p` (the old value goes
/// away: the IR engine clears the cell, also for a value of a type
/// parameter that is plain data at run time, plan stage F20), and binds the
/// drop pair `pair` (with the props of the old value). The pair ends at the
/// `Assign` after it.
///
/// # Errors
///
/// The errors of α.
pub fn drop_place(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place, pair: Option<VarId>) -> R {
    let (a, al) = em.access(st, place, false)?;
    em.apply(
        n,
        Frag {
            uses: a.vars,
            reads: a.ptrs,
            mutates: al.places,
            ..Frag::default()
        },
    );
    if let Some(d) = pair {
        em.facts.rebound_at.push((d, n));
    }
    Ok(())
}

/// `Consume(p)`: the linear value at `p` is finished.
///
/// It moves the base local; a part is a move of a part (`moved_part`,
/// `rest_linear`), as a `move` operand. It is not a use: the parts of the
/// value moved before it (a pattern binds them), so a use would be a use
/// after a move.
///
/// # Errors
///
/// The errors of α.
pub fn consume(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place) -> R {
    let al = em.alpha(st, place)?;
    moved(em, n, st, place, &al)?;
    consume_tasks(em, n, st, place)
}

/// A `Consume` of a value with no linear part here (a variant with no
/// payload, `None`): a task handle that the analysis puts in the value is
/// not there on this path. A task of a site that no other value holds and
/// that is not lost cannot run then: `joined_at(T, n)` (O3-9, a join in a
/// `match` of an `Option`; plan stage F18).
///
/// # Errors
///
/// The errors of α.
fn consume_tasks(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place) -> R {
    if em.hx.task_ids.is_empty() {
        return Ok(());
    }
    let Some((k, path)) = transfer::move_path(em.p, em.body, place)? else {
        return Ok(());
    };
    let ts = st.value(k, &path).flat().tasks;
    if ts.is_empty() {
        return Ok(());
    }
    let others = crate::analysis::tasks::held_tasks(st, Some((k, &path)));
    for site in ts {
        if others.contains(&site) || st.lost_tasks().contains(&site) {
            continue;
        }
        if let Some(t) = em.hx.task_ids.get(&site).copied() {
            em.facts.joined_at.push((t, n));
        }
    }
    Ok(())
}

/// `Uninit(p)`: `unset_at(S(l))` for a whole local, `unset_at(U(p))` for a
/// place field path.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
pub fn uninit(em: &mut Em<'_>, n: NodeId, place: &Place) -> R {
    let k = em.key(place.local)?;
    let v = if place.proj.is_empty() {
        em.s_var(k)
    } else {
        em.vars.get(&VarKey::U(
            k.0,
            Place {
                local: k.1,
                proj: place.proj.clone(),
            },
        ))
    };
    if let Some(v) = v {
        em.facts.unset_at.push((v, n));
    }
    Ok(())
}

/// `Bounds(q, i)`: a read of `q` (the length and the buffer) and the
/// operand `i`.
///
/// # Errors
///
/// The errors of α.
pub fn bounds(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place, i: &Operand) -> R {
    let (a, _) = em.access(st, place, true)?;
    em.apply(n, kernel::read(&a));
    operand(em, n, st, i)
}

/// `Mention(q)`: `uses` of `v(q)` and of the pointer locals; no read.
///
/// # Errors
///
/// The errors of α.
pub fn mention(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place) -> R {
    let (a, _) = em.access(st, place, false)?;
    em.apply(n, kernel::mention(&a));
    Ok(())
}

/// `Print(ops)`: the operands; an operand that holds a reference reads
/// through it (`reads_at` of the places of its value).
///
/// # Errors
///
/// The errors of α.
pub fn print(em: &mut Em<'_>, n: NodeId, st: &State, ops: &[Operand]) -> R {
    for op in ops {
        operand(em, n, st, op)?;
        read_through(em, n, st, op)?;
    }
    Ok(())
}

/// A read at node `n` of the whole value of operand `op` through its
/// references (a `print` operand, a part of an interpolation, an operand of
/// a comparison): `reads_at` of the places that its value points into, and
/// the deep `uses` of the chain of references ([`deep_uses`]).
///
/// # Errors
///
/// The errors of α.
fn read_through(em: &mut Em<'_>, n: NodeId, st: &State, op: &Operand) -> R {
    let body = em.body;
    let v = transfer::operand(&mut em.cx(), body, st, op)?;
    let refs = named_refs(em, v.flat().refs);
    em.apply(n, kernel::read_through(&refs));
    deep_uses(em, n, st, op, &refs)
}

/// The most places that [`deep_uses`] visits on one chain of references. A
/// longer chain is not in the scope of the `ir` pipeline: the old pipeline
/// checks the program.
const DEEP_LIMIT: usize = 4096;

/// A read through the value of operand `op` at node `n` that can read a
/// reference in a place that the value points into (`**r` with `r:
/// &&u64`): `uses` of the variables of the owners of the places `refs` of
/// the value that hold references, and of the owners of the places that
/// those references point into that hold references, to a fixpoint
/// (`docs/ir.md` 6.4). So the end of a
/// place at any level of the chain makes the read invalid (review of stage
/// F8, holes H3 and N1: `t = (5, &b[0]); u = (6, &t); r = &u.1`, the read
/// goes `r -> u.1 -> t -> t.1 -> b[]`). A `print` of the operand, a part of
/// an interpolation, an operand of a comparison, and an argument of a call
/// or of a `perform` read through it.
///
/// The node also reads each place on the chain. Each place is visited one
/// time. The cost is linear in the number of
/// places on the chain.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a chain of more than
/// [`DEEP_LIMIT`] places.
pub(super) fn deep_uses(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    op: &Operand,
    refs: &[PlaceId],
) -> R {
    let (Operand::Copy(q) | Operand::Move(q)) = op else {
        return Ok(());
    };
    let deep = em.place_ty(q).is_some_and(|t| refs_to_refs(em.tys, t));
    if !deep {
        return Ok(());
    }
    let base = em.key(q.local)?;
    // The handles on the way to the places: the object behind a handle can
    // hold a reference that only the variable of the handle knows.
    let body = em.body;
    let v = transfer::operand(&mut em.cx(), body, st, op)?;
    let mut start = refs.to_vec();
    start.extend(v.flat().refs.into_iter().filter(|&r| em.roots.is_handle(r)));
    deep_chain(em, n, st, &start, Some(base))
}

/// The walk of [`deep_uses`] from the places `refs` at node `n`: `uses` of
/// the variables of the owners of the places on the chain that hold
/// references (but not of `base`, the local of the operand), and
/// `reads_at` of each place on the chain.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a chain of more than
/// [`DEEP_LIMIT`] places.
fn deep_chain(em: &mut Em<'_>, n: NodeId, st: &State, refs: &[PlaceId], base: Option<Key>) -> R {
    if refs.is_empty() {
        return Ok(());
    }
    let mut seen: std::collections::BTreeSet<PlaceId> = std::collections::BTreeSet::new();
    let mut work: Vec<PlaceId> = refs.to_vec();
    let mut uses = Vec::new();
    while let Some(r) = work.pop() {
        if !seen.insert(r) {
            continue;
        }
        if seen.len() > DEEP_LIMIT {
            return Err(AlphaError::Later(
                "a chain of references of more than 4096 places",
            ));
        }
        let next = transfer::held_at(em.p, st, em.facts, em.roots, r, None)?;
        // Only a place that holds a reference has a variable that the read
        // needs: the variable of the reference that the read follows. The
        // last place of the chain (`b[]`) is the data that the read gets.
        if next.is_empty() {
            continue;
        }
        uses.extend(em.owner_vars(r, base));
        work.extend(next.into_iter().filter(|p| !seen.contains(p)));
    }
    uses.sort();
    uses.dedup();
    // The read reads each place on the chain (C5 of the fact oracle,
    // `docs/ir.md` 8.5).
    let reads = named_refs(em, seen);
    em.apply(
        n,
        Frag {
            uses,
            reads,
            ..Frag::default()
        },
    );
    Ok(())
}

/// True if a value of type `t` can hold a reference to a value that holds
/// a reference: a reference whose pointee holds references, also in a
/// tuple, an array, a slice, a type argument, or a field or a payload of a
/// struct or an enum (class C-RR: `enum E { A(&Vec<&i64>) }`).
/// A function value behind a reference counts too (`&Vec<fn()>`): the closure
/// can hold a reference in its environment, and the type does not name it. So
/// does a type parameter (`&T`): the value can be a result of a callback that
/// holds a reference (hole hunt round 88).
///
/// The walk does each type one time: types can share parts. A declaration can
/// have larger types of itself as parts (`enum E<T> { End, L(E<(T, bool)>),
/// R(E<(bool, T)>) }`), so the walk ends after some types. The answer is then
/// `true`: the walk did not see each part.
pub(crate) fn refs_to_refs(tys: &mut TyTable, t: TyId) -> bool {
    const TYPES: usize = 1024;
    if !ir_props(tys, t).holds_refs {
        return false;
    }
    let mut seen = std::collections::BTreeSet::from([t]);
    let mut level = vec![t];
    while seen.len() <= TYPES {
        let mut next: Vec<TyId> = Vec::new();
        for t in level {
            match tys.try_get(t).cloned() {
                Some(Ty::Ref(p)) => {
                    if ir_props(tys, p).holds_refs
                        || crate::props::ir_has_fns(tys, p)
                        || tys.mentions_param(p)
                    {
                        return true;
                    }
                    next.push(p);
                }
                Some(Ty::Tuple(xs)) => next.extend(xs),
                Some(Ty::Array(x, _) | Ty::Slice(x)) => next.push(x),
                Some(Ty::Adt(a, xs)) => {
                    let parts: Vec<TyId> = match tys.adts().get(a.index()).map(|d| &d.kind) {
                        Some(AdtKind::Struct(fs)) => fs.iter().map(|f| f.ty).collect(),
                        Some(AdtKind::Enum(vs)) => {
                            vs.iter().flat_map(|v| v.fields.iter().copied()).collect()
                        }
                        _ => Vec::new(),
                    };
                    next.extend(parts.into_iter().map(|f| subst(tys, f, &xs)));
                    next.extend(xs);
                }
                _ => {}
            }
        }
        next.retain(|&x| seen.insert(x));
        if next.is_empty() {
            return false;
        }
        level = next;
    }
    true
}

/// `UnwindValue(p, a)`: `unwound_at` of `S(l)` and of the variables below
/// `p`.
///
/// An `OnAbort(f)` action also applies the summary of `f` at `n`, with
/// its parameter mapped onto the value at `p` and the root handlers
/// (`on_abort`).
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a function `f` with no
/// summary.
pub fn unwind_value(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place, a: &UnwindAction) -> R {
    let k = em.key(place.local)?;
    let prefix = move_prefix(place);
    let vars = em.vars;
    let vs: Vec<VarId> = em
        .s_var(k)
        .into_iter()
        .chain(
            vars.parts_of(k.0, k.1)
                .iter()
                .filter(|(_, proj, _)| is_prefix(prefix, proj))
                .map(|(_, _, v)| *v),
        )
        .collect();
    em.apply(n, kernel::end(&vs, true));
    scope_unwind(em, n, place);
    if let UnwindAction::OnAbort(f) = a {
        on_abort(em, n, st, place, *f)?;
    }
    Ok(())
}

/// The run node `n` of the `on abort` function `f` for the value at `place`
/// (`docs/ir.md` 5.28 and 6.7): the parts of the summary of `f` that act at
/// the node (`crate::analysis::apply::main` with
/// [`crate::analysis::apply::RunKind::OnAbort`]). A change through a
/// reference in the value changes the place that it points into, here
/// (F3-1). The function gets the root handlers: no effect leaves the code
/// that aborts, and the unwinder drops the result.
///
/// # Errors
///
/// The errors of α and of σ, and [`AlphaError::Later`] for a function with
/// no summary.
fn on_abort(em: &mut Em<'_>, n: NodeId, st: &State, place: &Place, f: weft_ir::FnId) -> R {
    use crate::analysis::apply;
    let sum = em.sums.get(f).map_err(AlphaError::Later)?.clone();
    let p = em.p;
    let decl = p
        .fns
        .get(f.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no function f{}", f.0)))?;
    // The function takes each instance of the type: the type arguments of
    // the value.
    let targs = match em.place_ty(place).and_then(|t| em.tys.try_get(t).cloned()) {
        Some(Ty::Adt(_, args)) => args,
        _ => Vec::new(),
    };
    let body = em.body;
    let inst = transfer::run_inst(body, em.at.0).saturating_add(em.at.1.saturating_mul(1 << 24));
    let args = [Operand::Copy(place.clone())];
    let sigma = apply::sigma(&mut em.cx(), body, st, decl, &targs, &args, inst)?;
    let name = decl.name.rsplit('.').next().unwrap_or(decl.name.as_str());
    let span = em.facts.node(n).span;
    let site = apply::Site {
        body: em.body,
        callee: name,
        spans: vec![span],
        bases: vec![em.alpha(st, place)?.places],
    };
    apply::main(
        &mut em.cx(),
        n,
        &sum,
        &sigma,
        &site,
        apply::RunKind::OnAbort,
    )?;
    Ok(())
}

/// `UnwindKont(k)`: the edge only. The frames of the continuation unwind in
/// the component where they live.
///
/// # Errors
///
/// None.
pub const fn unwind_kont(_em: &mut Em<'_>, _n: NodeId, _k: LocalId) -> R {
    Ok(())
}

// ----------------------------------------------------------- terminators

/// The template of terminator `t` at its node `n` (phase `Main`), with the
/// state `st` before it. `origin` is the span of the terminator.
///
/// # Errors
///
/// The errors of α, and [`AlphaError::Later`] for a terminator of a later
/// stage.
pub fn term(em: &mut Em<'_>, n: NodeId, st: &State, t: &TermKind, origin: weft_ir::Span) -> R {
    match t {
        TermKind::Goto(_) => goto(em, n),
        TermKind::Unreachable => unreachable(em, n),
        TermKind::UnwindExit => unwind_exit(em, n),
        TermKind::Switch { on, .. } => switch(em, n, st, on),
        TermKind::Return => ret(em, n, st, origin),
        TermKind::Assert { cond, .. } => assert(em, n, st, cond),
        TermKind::Call { .. } => Err(AlphaError::BadPlace(
            "a call needs the nodes of its phases (`call`)".to_string(),
        )),
        TermKind::IterNext { iter, dest, .. } => iter_next(em, n, st, iter, dest),
        _ => Err(AlphaError::Later(
            "a terminator that runs another body (stages F14 and later)",
        )),
    }
}

/// `IterNext(iter, dest)` (`docs/ir.md` 6.4).
///
/// `uses` of the variables of
/// the iterator and the reads of its place; `reads_at` of the elements that
/// it points into (each step reads the length and an element); then `dest`
/// gets the element as the destination of an `Assign` (`rebound_at`,
/// `points_into`, `empty_at`).
///
/// # Errors
///
/// The errors of α.
pub fn iter_next(em: &mut Em<'_>, n: NodeId, st: &State, iter: &Place, dest: &Place) -> R {
    let (a, _) = em.access(st, iter, false)?;
    em.apply(n, kernel::read(&a));
    let body = em.body;
    let it = transfer::place_value(&mut em.cx(), body, st, iter)?;
    let refs = named_refs(em, it.flat().refs);
    em.apply(n, kernel::read_through(&refs));
    let v = transfer::next_value(&mut em.cx(), body, st, iter, dest)?;
    match transfer::move_path(em.p, body, dest)? {
        Some((k, path)) if path.is_empty() => whole(em, n, st, k, &v),
        _ => {
            return Err(AlphaError::BadPlace(
                "the element of an iterator that is not a whole local".to_string(),
            ))
        }
    }
    Ok(())
}

/// `Goto`: the edge only.
///
/// # Errors
///
/// None.
pub const fn goto(_em: &mut Em<'_>, _n: NodeId) -> R {
    Ok(())
}

/// The `Goto` of a call whose callee body got a copy.
///
/// Issues #166 and #170, `weft_ir::CopiedCall`: the alias check of the call
/// at node `n` (`crate::analysis::apply::copied_alias`), with the state `st`
/// before it. The copy gives the other facts of the call. For a function item
/// σ is that of a call of the item; for a closure value it is that of a run
/// of the closure (`apply::closure_sigma`).
///
/// # Errors
///
/// None: a check that the view cannot make is left out.
pub fn copied_call(em: &mut Em<'_>, n: NodeId, st: &State, block: weft_ir::BlockId) -> R {
    use crate::analysis::apply;
    let p = em.p;
    let body = em.body;
    let Some(rec) = p.copied_call_at(body, block) else {
        return Ok(());
    };
    let TermKind::Call { callee, args, .. } = &rec.call else {
        return Ok(());
    };
    // A callee with no summary in this view (its body is only in the
    // copies): no check, as before the fix. A limit of issue #166.
    let sum = match (callee, rec.closure) {
        (weft_ir::Callee::Fn(f, _), None) => em.sums.get(*f).cloned(),
        (weft_ir::Callee::Value(_), Some(c)) => em.sums.closure(c).cloned(),
        _ => return Ok(()),
    };
    let Ok(sum) = sum else {
        return Ok(());
    };
    let inst = transfer::run_inst(body, block);
    // A `once` value that the copy moved first is in its new local.
    let moved = rec
        .value
        .map(|t| weft_ir::Operand::Copy(weft_ir::Place::local(t)));
    let local_ops = super::frames::row_local(p, em.tys, em.sums, &rec.call);
    let (args_len, muts_len) = (em.facts.call_arg.len(), em.facts.call_mut.len());
    let done = match (callee, rec.closure) {
        (weft_ir::Callee::Fn(f, targs), _) => p
            .fns
            .get(f.index())
            .ok_or_else(|| AlphaError::BadPlace(format!("no function f{}", f.0)))
            .and_then(|decl| apply::sigma(&mut em.cx(), body, st, decl, targs, args, inst))
            .and_then(|mut s| {
                s.local_ops = local_ops;
                apply::copied_alias(&mut em.cx(), n, &sum, &s)
            }),
        // A value that can be more than one closure: the check of each.
        (weft_ir::Callee::Value(v), Some(c)) => std::iter::once(Ok((c, sum)))
            .chain(rec.also.iter().map(|&x| {
                em.sums
                    .closure(x)
                    .cloned()
                    .map(|s| (x, s))
                    .map_err(|e| AlphaError::BadPlace(e.to_string()))
            }))
            .try_for_each(|x| {
                let (c, sum) = x?;
                let mut s = apply::closure_sigma(
                    &mut em.cx(),
                    body,
                    st,
                    c,
                    (moved.as_ref().unwrap_or(v), body),
                    transfer::Given::Args(args),
                    inst,
                )?;
                s.local_ops = local_ops;
                apply::copied_alias(&mut em.cx(), n, &sum, &s)
            }),
        (weft_ir::Callee::Value(_), None) => return Ok(()),
    };
    // A σ that the view cannot make: no check, as before the fix (the copy
    // gives the other facts of the call). A limit of issue #166.
    if done.is_err() {
        em.facts.call_arg.truncate(args_len);
        em.facts.call_mut.truncate(muts_len);
    }
    Ok(())
}

/// `Unreachable`: the edge only.
///
/// # Errors
///
/// None.
pub const fn unreachable(_em: &mut Em<'_>, _n: NodeId) -> R {
    Ok(())
}

/// `UnwindExit`: the edge only.
///
/// # Errors
///
/// None.
pub fn unwind_exit(em: &mut Em<'_>, n: NodeId) -> R {
    // The unwinder finishes the `ByMove` captures that the closure owns
    // (`docs/ir.md` 8.2: the owned cells of the frame).
    let es = env_vars(em);
    em.apply(n, kernel::end(&es, true));
    Ok(())
}

/// The `E` variables of the `ByMove` captures of the body of `em`, if it is
/// a closure body: the values that the closure owns.
fn env_vars(em: &Em<'_>) -> Vec<VarId> {
    let Some((_, decl)) = em.p.closure_of(em.body) else {
        return Vec::new();
    };
    (0..decl.captures.len())
        .filter_map(|k| u32::try_from(k).ok())
        .filter_map(|k| em.vars.get(&VarKey::E(em.body, k)))
        .collect()
}

/// `Switch`: its operand.
///
/// # Errors
///
/// The errors of α.
pub fn switch(em: &mut Em<'_>, n: NodeId, st: &State, on: &Operand) -> R {
    operand(em, n, st, on)
}

/// `Return`: `uses(S(_0), n)` and of the `H` variables of `_0`.
///
/// So a reference in `_0` into a local that the frame end freed is
/// `error(_0, Return)`. If the signature states the returned places, a node
/// with no edges gets `ref_at` of the places of `_0` that are not locals
/// and `ref_in` of the stated places (W0204).
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the body has no `_0`.
pub fn ret(em: &mut Em<'_>, n: NodeId, st: &State, origin: weft_ir::Span) -> R {
    let b =
        em.p.bodies
            .get(em.body.index())
            .ok_or_else(|| AlphaError::BadPlace("no body".to_string()))?;
    let k = em.key(b.ret)?;
    let vars = em.vars;
    let vs = em.s_var(k).into_iter().chain(
        vars.parts_of(k.0, k.1)
            .iter()
            .filter(|(kind, _, _)| *kind == PartKind::H)
            .map(|(_, _, v)| *v),
    );
    em.facts.uses.extend(vs.map(|v| (v, n)));
    // W0705 (ADR 0014): the stated result type of a function.
    if let Some(weft_ir::BodyKind::Fn(f)) = em.p.body(em.body).map(|x| x.kind) {
        if let Some(d) = em.p.fns.get(f.index()) {
            let (t, name) = (
                d.ret,
                d.name.rsplit('.').next().unwrap_or(&d.name).to_string(),
            );
            super::flows::flow(
                em,
                n,
                st,
                t,
                super::flows::Source::Local(b.ret),
                span(origin),
                &format!("the type of the result of `{name}`"),
            )?;
        }
    }
    // The `ByMove` captures end with the closure: a linear value that the
    // body does not consume on each path is dropped (W0601, as the end of a
    // local).
    let es = env_vars(em);
    em.apply(n, kernel::end(&es, false));
    let Some(allowed) = em.ret_places else {
        return Ok(());
    };
    let all = named_refs(em, st.value(k, &[]).flat().refs);
    // A reference into a local of the body is `error(_0, Return)` (W0204 of
    // the diagnostics). The node of the stated places is there too: the
    // diagnostics do not report a by-value parameter that the signature
    // states twice.
    let mut refs = all.clone();
    refs.retain(|&r| !super::decls::is_local_root(em.facts, r));
    if all.is_empty() {
        return Ok(());
    }
    let allowed = allowed.to_vec();
    let m = em.facts.add_ir_node(span(origin), "return", "return", "");
    let needs: Vec<String> = allowed
        .iter()
        .map(|&d| em.facts.place(d).display.clone())
        .collect();
    em.facts.ref_in.extend(allowed.into_iter().map(|d| (m, d)));
    em.facts.ref_at.extend(refs.into_iter().map(|r| (m, r)));
    em.facts.ref_sites.push(RefSite {
        node: m,
        kind: RefKind::Return { env: None },
        needs: needs.join(" | "),
    });
    Ok(())
}

/// `Assert`: its operand and `may_abort(n)`. A failed `assert` ends the
/// task: the abort goes past the function (no local handler spares a
/// variable, so no `spared_at`).
///
/// # Errors
///
/// The errors of α.
pub fn assert(em: &mut Em<'_>, n: NodeId, st: &State, cond: &Operand) -> R {
    operand(em, n, st, cond)?;
    em.facts.may_abort.push(n);
    Ok(())
}

/// The entry of a function body: each parameter binds.
///
/// It gives `rebound_at` of each parameter, with the places of its value
/// (`points_into`) and `empty_at` if it has no linear part. The `H` and `U`
/// variables of a parameter bind too.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if a parameter does not exist.
pub fn entry(em: &mut Em<'_>, n: NodeId, params: &[(LocalId, Tree)]) -> R {
    for (l, v) in params {
        let k = em.key(*l)?;
        let flat = v.flat();
        let s = em.s_var(k);
        if let Some(s) = s {
            em.facts.rebound_at.push((s, n));
            if flat.empty {
                em.facts.empty_at.push((s, n));
            }
            em.meet_uniq(s, flat.uniq);
            let refs: Vec<PlaceId> = flat.refs.iter().copied().collect();
            let f = kernel::copy_ref(&[s], &refs);
            em.facts.points_into.extend(f.points_into);
        }
        let parts: Vec<(PartKind, VarId)> = em
            .vars
            .parts_of(k.0, k.1)
            .iter()
            .map(|(kind, _, v)| (*kind, *v))
            .collect();
        for (kind, var) in parts {
            em.facts.rebound_at.push((var, n));
            if kind == PartKind::H {
                let refs: Vec<PlaceId> = flat.refs.iter().copied().collect();
                em.hold(None, var, &refs);
            }
        }
    }
    Ok(())
}

// ------------------------------------------------------------------ calls

/// The nodes of a `Call` (`docs/ir.md` 6.2).
#[derive(Clone, Debug)]
pub struct CallNodes {
    /// The node `Main`.
    pub main: NodeId,
    /// The node `Ret`, if the call returns.
    pub ret: Option<NodeId>,
    /// The node `FrameEnd` of the normal path.
    pub frame_end: Option<NodeId>,
    /// The node `FrameEnd(d)` of the path of each abort.
    pub aborts: Vec<NodeId>,
    /// The node keeps an abort edge: it has an abort destination
    /// (`super::frames`).
    pub may_abort: bool,
    /// The `AbortValue` node of each destination (by its id) whose clause
    /// gives a value: the value of the `handle` binds there (plan stage
    /// F14, `super::handlers`).
    pub values: Vec<(u32, NodeId)>,
    /// Code of the component other than the callee can run at the node
    /// while the callee runs (follow-up F19.4, R2-1): a clause of a local
    /// handler, the destination of an abort at a local handler, or the code
    /// after the node again (a `multi` resume). A call with wait nodes
    /// (follow-up F19.5) has it only for a `multi` resume.
    pub local_code: bool,
}

/// The span of operand `op` of a call with span `at`: the origin of its
/// temporary, or the span of the call.
pub(super) fn operand_span(em: &Em<'_>, op: &Operand, at: Span) -> Span {
    let local = match op {
        Operand::Copy(q) | Operand::Move(q) if q.proj.is_empty() => Some(q.local),
        _ => None,
    };
    local
        .and_then(|l| {
            em.p.bodies
                .get(em.body.index())
                .and_then(|b| b.locals.get(l.index()))
        })
        .filter(|d| matches!(d.kind, LocalKind::Temp(_)))
        .map_or(at, |d| span(d.origin.span))
}

/// The local that a receiver argument reaches through: `r` for a receiver
/// `&(*r).q` (a temporary that the body borrows through `r`) or `copy r`,
/// where `r` is a reference.
///
/// The flag is true if the receiver points at or below the place that `r`
/// points to: the receiver is `r`, or a borrow of `(*r).q` with no other
/// dereference in `q`. A copy of `(*r).q` is a reference that `*r` holds: it
/// can point to another place.
fn receiver_ref(em: &mut Em<'_>, op: &Operand) -> Option<(LocalId, bool)> {
    let (Operand::Copy(q) | Operand::Move(q)) = op else {
        return None;
    };
    if !q.proj.is_empty() {
        return None;
    }
    let b = em.p.bodies.get(em.body.index())?;
    let d = b.locals.get(q.local.index())?;
    let (place, borrow) = if matches!(d.kind, LocalKind::Temp(_)) {
        let srcs = em.temp_src.entry(em.body).or_insert_with(|| {
            let mut m: std::collections::HashMap<LocalId, (Place, bool)> =
                std::collections::HashMap::new();
            for s in b.blocks.iter().flat_map(|blk| &blk.stmts) {
                let (dest, p, borrow) = match &s.kind {
                    StmtKind::Assign(dest, Rvalue::Ref(p)) => (dest, p, true),
                    StmtKind::Assign(dest, Rvalue::Use(Operand::Copy(p) | Operand::Move(p))) => {
                        (dest, p, false)
                    }
                    _ => continue,
                };
                if dest.proj.is_empty() {
                    m.entry(dest.local).or_insert_with(|| (p.clone(), borrow));
                }
            }
            m
        });
        srcs.get(&q.local)?.clone()
    } else {
        (q.clone(), false)
    };
    let is_ref = |l: LocalId| {
        b.locals
            .get(l.index())
            .is_some_and(|d| matches!(em.tys.try_get(d.ty), Some(Ty::Ref(_))))
    };
    match place.proj.first() {
        None if is_ref(place.local) => Some((place.local, true)),
        Some(Proj::Deref(weft_ir::DerefKind::Ref)) => {
            let one_deref = !place
                .proj
                .iter()
                .skip(1)
                .any(|s| matches!(s, Proj::Deref(_)));
            Some((place.local, borrow && one_deref))
        }
        _ => None,
    }
}

/// `writes_via` at a method call (`docs/ir.md` 6.4, QA6): the callee
/// changes only places below its receiver, and the receiver reaches through
/// a local `r` of type `&X` (with no reference in `X`). If each place that the
/// node changes is at or below a place that `r` points into, the node
/// gets `writes_via(n, S(r))`.
///
/// `X` can hold references if the callee changes and lends only places
/// below its receiver, not behind it (`own`), the receiver points at or
/// below `*r` ([`receiver_ref`]), and no reference in `X` can point into a
/// value of `X` ([`crate::props::ir_refs_apart`]). The holder `S(r)` then
/// can hold the references of `*r` too, such as the holder of the result of
/// a callback, and the change invalidates none of them.
fn via_receiver(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    args: &[Operand],
    (only_self, own): (bool, bool),
    changed: &[(PlaceId, u32)],
) -> R {
    if !only_self || changed.is_empty() {
        return Ok(());
    }
    let Some((r, direct)) = args.first().and_then(|op| receiver_ref(em, op)) else {
        return Ok(());
    };
    let ty = em.place_ty(&Place::local(r));
    let one = ty
        .and_then(|t| match em.tys.try_get(t) {
            Some(Ty::Ref(x)) => Some(*x),
            _ => None,
        })
        .is_some_and(|x| {
            !ir_props(em.tys, x).holds_refs
                || (own && direct && crate::props::ir_refs_apart(em.tys, x))
        });
    if !one {
        return Ok(());
    }
    let k = em.key(r)?;
    let Some(s) = em.s_var(k) else {
        return Ok(());
    };
    let refs = st.value(k, &[]).flat().refs;
    let facts = &*em.facts;
    let below = |p: PlaceId| {
        let mut at = Some(p);
        while let Some(q) = at {
            if refs.contains(&q) {
                return true;
            }
            at = facts.places.get(q.index()).and_then(|i| i.parent);
        }
        false
    };
    if changed.iter().all(|&(m, _)| below(m)) {
        em.facts.writes_via.push((n, s));
    }
    Ok(())
}

/// The value `v` binds to the destination `dest` of a node `n`, as the
/// destination of an `Assign` ([`assign`]).
pub(super) fn bind_dest(em: &mut Em<'_>, n: NodeId, st: &State, dest: &Place, v: &Tree) -> R {
    let body = em.body;
    let typed = transfer::typed_result(&mut em.cx(), body, dest, v.clone())?;
    let v = &typed;
    let target = match transfer::move_path(em.p, body, dest)? {
        Some(d) => Some(d),
        None => transfer::kept_whole(&mut em.cx(), body, st, dest)?.map(|k| (k, Vec::new())),
    };
    let kept = matches!(
        super::alpha::env_capture(em.p, body, dest),
        Some((_, _, weft_ir::CaptureMode::Kept))
    );
    match target {
        Some((k, path)) if path.is_empty() => whole(em, n, st, k, v),
        Some((k, path)) => part(em, n, st, k, dest, &path, v)?,
        None if !dest.has_deref() && !kept => element(em, n, st, dest, v)?,
        None => through(em, n, st, dest, v)?,
    }
    place_field(em, st, n, dest, v)
}

/// A `Call` of a function item: its nodes `Main`, `Ret` and `FrameEnd`
/// (`docs/ir.md` 6.4), with the summary of the callee (`docs/ir.md` 6.7).
///
/// - `Main`: the operands; the parts of the summary that act at the call
///   (`crate::analysis::apply::main`); `writes_via` at a method call whose
///   callee changes only places below its receiver; the binding of the
///   callee frame root and of a value that the callee drops.
/// - `Ret`: the result binds to `dest`; the values that go behind a
///   reference argument (part `stores`); a value that the callee drops ends
///   here (W0601). An argument that the callee holds (part `holds`) moves
///   at `Main` as each argument: a variable of its own stands for the held
///   value (`held_args`, follow-up F20.2).
/// - `FrameEnd`: the callee frame root ends, on the normal path and on the
///   path of each abort.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a call of a function value or of a
/// function with no summary yet, and the errors of α.
pub fn call(
    em: &mut Em<'_>,
    nodes: &CallNodes,
    st: &State,
    block: weft_ir::BlockId,
    t: &TermKind,
    origin: weft_ir::Span,
) -> R {
    let (f, targs, args, dest) = match t {
        TermKind::Call {
            callee: weft_ir::Callee::Fn(f, targs),
            args,
            dest,
            ..
        } => (f, targs, args, dest),
        TermKind::Call {
            callee: weft_ir::Callee::Value(v),
            args,
            dest,
            ..
        } => return call_value(em, nodes, st, block, v, args, dest, origin),
        _ => return Err(AlphaError::Later("a call of a function value (stage F12)")),
    };
    let body = em.body;
    let out = transfer::call_out(&mut em.cx(), body, block, st, *f, targs, args, dest)?;
    let sum = &out.summary;
    let p = em.p;
    let decl = p
        .fns
        .get(f.index())
        .ok_or_else(|| AlphaError::BadPlace(format!("no function f{}", f.0)))?;
    let callee = decl
        .name
        .rsplit('.')
        .next()
        .unwrap_or(decl.name.as_str())
        .to_string();
    let main = nodes.main;
    let at = span(origin);
    let used = em.facts.uses.len();
    let mut spans = Vec::new();
    let mut bases = Vec::new();
    for op in args {
        // A value that the call builds in place (`Box.new(Frame { .. })`,
        // `docs/ir.md` 5.36) goes to the callee with its place fields: the
        // call does not read them. The result gets them (the `Uninit`
        // after the call).
        let relocate = match op {
            Operand::Move(q) if q.proj.is_empty() => em
                .key(q.local)
                .is_ok_and(|k| em.vars.built_in_place(k.0, k.1)),
            _ => false,
        };
        operand_in(em, main, st, op, relocate)?;
        // The callee can read through the argument (hole H3).
        let v = transfer::operand(&mut em.cx(), body, st, op)?;
        let refs = named_refs(em, v.flat().refs);
        deep_uses(em, main, st, op, &refs)?;
        spans.push(operand_span(em, op, at));
        bases.push(match op {
            Operand::Copy(q) | Operand::Move(q) => em.alpha(st, q)?.places,
            Operand::Const(_) => Vec::new(),
        });
    }
    dup_moves(em, st, &args.iter().collect::<Vec<_>>(), at)?;
    let site = crate::analysis::apply::Site {
        body: em.body,
        callee: &callee,
        spans: spans.clone(),
        bases: bases.clone(),
    };
    let read = em.facts.reads_at.len();
    let changed = crate::analysis::apply::main(
        &mut em.cx(),
        main,
        sum,
        &out.sigma,
        &site,
        crate::analysis::apply::RunKind::Item,
    )?;
    // Foreign code (`v.len()`) does not know the place fields of a struct.
    let foreign = decl.body.is_none() && decl.intrinsic.is_none();
    let by = if foreign {
        Reader::Body
    } else {
        Reader::Callee
    };
    slot_reads(em, main, read, by);
    // `v.push(x)` moves the references in `v`, but it does not read through
    // them. So it does not use the heap slot that holds them, except for `x`.
    if let (true, Some(Operand::Copy(q) | Operand::Move(q))) = (grows(em, *f), args.first()) {
        let v = transfer::place_value(&mut em.cx(), body, st, q)?.flat();
        let deep = args
            .iter()
            .skip(1)
            .filter_map(Operand::place)
            .any(|x| em.place_ty(x).is_some_and(|t| refs_to_refs(em.tys, t)));
        if !deep {
            let recv: Vec<PlaceId> = v.refs.iter().copied().collect();
            let slots = receiver_slots(em, &recv);
            let tail = em.facts.uses.split_off(used);
            let kept = tail
                .into_iter()
                .filter(|(v, n)| *n != main || !slots.contains(v));
            em.facts.uses.extend(kept);
        }
    }
    // The tasks of the callee that run while it waits at an operation of a
    // handler (part `waits`, follow-up F19.5).
    waits_at(em, main, &sum.waits, &out.sigma)?;
    // The function values that the callee runs (part `runs`, stage F12). A
    // value that the callee runs as a task applies at the task nodes; a
    // value that it runs while a task runs gives its places to them (plan
    // stage F19).
    let tasks = out.apps.iter().any(|a| a.task_run.is_some());
    let mut plain = PlainPlaces::new();
    let ifaces = iface_values(&out.apps);
    // The nested slots of the call (plan stage R0z Z9c-C, part 2): their
    // apps run at the late slot nodes of the call only, not at `Main` or
    // `Ret` (but their `Ret` parts, `apps_at_ret`, change C3). The analysis
    // gives no nested slot to a call with an item slot (R-NSLOT).
    let nested = if out.late.is_empty() || tasks {
        None
    } else {
        let s = nested_slots(em, block, &out.late, &out.apps);
        if s.is_none() {
            pending(crate::irbuild::scope::Group::C, transfer::NESTED_TASK_RUN);
        }
        s
    };
    let run_frames = if let Some(slots) = nested {
        em.task_nodes = std::mem::take(&mut em.late_nodes);
        let rest: Vec<transfer::Applied> = out
            .apps
            .iter()
            .filter(|a| a.nested.is_none())
            .cloned()
            .collect();
        let frames = emit_apps(em, nodes, st, block, args, &rest, at, &spans, &bases)?;
        call_tasks(
            em,
            nodes,
            st,
            block,
            slots,
            args,
            (&plain, &ifaces),
            (&spans, at, origin, &callee),
            shared_frame(&out),
        )?;
        frames
    } else if tasks {
        let mut frames = Vec::new();
        em.ifaces = Some(ifaces.clone());
        for app in out.apps.iter().filter(|a| a.task_run.is_none()) {
            let marks = (
                em.facts.mutates_at.len(),
                em.facts.lends_mut.len(),
                em.facts.reads_at.len(),
            );
            let one = std::slice::from_ref(app);
            frames.extend(emit_apps(
                em, nodes, st, block, args, one, at, &spans, &bases,
            )?);
            if let Some(j) = app.callee_param {
                let e: &mut (Vec<PlaceId>, Vec<PlaceId>) = plain.entry((j, false)).or_default();
                let (w, rd) = places_since(em.facts, marks, |_| true);
                e.0.extend(w);
                e.1.extend(rd);
            }
        }
        em.ifaces = None;
        frames
    } else {
        emit_apps(em, nodes, st, block, args, &out.apps, at, &spans, &bases)?
    };
    if tasks {
        let slots = item_slots(em, sum, &out.sigma, (&out.apps, &out.caps_only))?;
        call_tasks(
            em,
            nodes,
            st,
            block,
            slots,
            args,
            (&plain, &ifaces),
            (&spans, at, origin, &callee),
            shared_frame(&out),
        )?;
    }
    // The results that the callee holds across code of a caller (part
    // `held_results`, plan stage R0z GENERIC).
    held_results_at(em, (main, st), &out, targs, (at, &callee))?;
    held_over_at(em, main, (&out, &decl.params), targs, (at, &callee));
    gret_puts(em, main, st, &out, args)?;
    if decl.intrinsic == Some(weft_ir::Intrinsic::SimRun) {
        sim_run(em, nodes, at);
    }
    if !sum.task_effects.is_empty() {
        task_effects_at(em, &sum.task_effects, &callee, at);
    }
    // W0705 (ADR 0014): the declared parameter types, with the type
    // parameters of the callee, and the row bounds of the callee.
    let names: Vec<String> = (0..decl.params.len())
        .map(|i| {
            decl.body.map_or_else(String::new, |b| {
                transfer::param_name(p, b, u32::try_from(i).unwrap_or(u32::MAX))
            })
        })
        .collect();
    let bounds = sum.row_bounds.clone();
    super::flows::call_args(
        em,
        main,
        st,
        &decl.params,
        &names,
        &callee,
        Some(&bounds),
        args,
        &spans,
    )?;
    // A callee that runs function values has the abort edges of each way
    // (`super::frames`): the node can abort if the callee can.
    if nodes.may_abort && sum.can_abort() {
        em.facts.may_abort.push(main);
    }
    // The callee changes and lends only places below its receiver, not the
    // places behind the references there.
    let own = sum
        .muts
        .iter()
        .all(|(m, _)| m.root == crate::analysis::summary::IRoot::Param(0))
        && sum
            .lends
            .iter()
            .all(|l| l.root == crate::analysis::summary::IRoot::Param(0));
    via_receiver(em, main, st, args, (sum.only_self, own), &changed)?;
    let places: Vec<PlaceId> = changed.iter().map(|(q, _)| *q).collect();
    fn_linear_args(em, st, args, &places, sum, &decl.params)?;
    put_linear(em, &out.put_fns);
    gets_linear(em, main, st, &places);
    // The callee frame root: a local of the callee that the result points
    // into.
    let frame = out.sigma.frame.map(|r| {
        let v = em.facts.add_var(weft_facts::VarInfo::plain(
            format!("a local of `{callee}`"),
            weft_facts::VarKind::Temp,
            at,
            String::new(),
        ));
        em.facts.owner.push((r, v));
        em.facts.rebound_at.push((v, main));
        v
    });
    // A value that the callee drops: a linear type argument goes away at the
    // call (W0601).
    let mut drops = Vec::new();
    for &j in &sum.drops {
        let Some(&targ) = targs.get(j as usize) else {
            continue;
        };
        let props = ir_props(em.tys, targ);
        // A type argument that is not linear by its type, with a linear
        // closure in an argument of the type parameter (V056): the callee
        // can drop the closure.
        let mut by_value = None;
        if !props.linear {
            for (op, &pt) in args.iter().zip(&decl.params) {
                if !crate::props::ir_part_linear_params(em.tys, pt).contains(&j) {
                    continue;
                }
                // Only the function parts of the argument: a linear part
                // with no function part has its own check by its type.
                let (v, inside) = fn_parts(em, (body, st), op, (pt, Some(j)))?;
                if v.linear && !v.fns.is_empty() {
                    by_value = Some((v, inside));
                    break;
                }
            }
            if by_value.is_none() {
                continue;
            }
        }
        // The diagnostic names the argument if it can (as the old
        // lowering), else the callee.
        let named = if by_value.is_none() {
            dropped_arg_name(em, &decl.params, j, args)
        } else {
            None
        };
        let mut info = match named {
            Some(name) => {
                weft_facts::VarInfo::plain(name, weft_facts::VarKind::Temp, at, em.tys.show(targ))
            }
            None => weft_facts::VarInfo::plain(
                callee.clone(),
                weft_facts::VarKind::Dropped,
                at,
                em.tys.show(targ),
            ),
        };
        info.flags.linear = true;
        info.flags.has_on_abort = props.on_abort;
        info.generic.linear =
            super::vars::generic_linear(em.tys, targ, crate::props::ir_strict_linear(em.tys, targ))
                .1;
        info.generic.parts = super::vars::generic_parts(em.tys, targ);
        if let Some((v, inside)) = &by_value {
            info.flags.has_on_abort = !inside && closure_on_abort(em, v);
            info.generic.linear = fns_generic(em, v);
            // The value is a closure: the diagnostic says so.
            info.callable = true;
        }
        let v = em.facts.add_var(info);
        em.facts.rebound_at.push((v, main));
        drops.push(v);
    }
    held_args(
        em,
        st,
        main,
        (sum, &decl.params, targs),
        args,
        (at, &callee),
    )?;
    given_out(em, st, nodes, (sum, &decl.params), args, (at, &callee))?;
    let before = |i: usize| runs_before(sum, i);
    held_closures(em, (st, main), &decl.params, args, (at, &callee), &before)?;
    // A value of a type parameter in `forks`: a `fork` branch of the callee
    // captures it (OL-NR-ptrfork). A nonportable type argument is W0401: a
    // branch of its own captures a variable of the type.
    for &j in &sum.forks {
        let Some(&targ) = targs.get(j as usize) else {
            continue;
        };
        let mut nonportable = ir_props(em.tys, targ).nonportable;
        let generic = super::vars::generic_nonportable(em.tys, targ);
        // The type of a closure does not say what it captures, so the
        // branch gets the captures of the closures in the arguments (hole
        // hunt round 24).
        let mut fns = std::collections::BTreeSet::new();
        if crate::props::ir_has_fns(em.tys, targ) {
            for (op, &pt) in args.iter().zip(&decl.params) {
                if crate::props::ir_nonportable_params(em.tys, pt).contains(&j) {
                    fns.extend(held_fns(em, body, st, op)?);
                }
            }
            for f in &fns {
                nonportable |= match f {
                    FnVal::Unknown => true,
                    FnVal::Closure(c) | FnVal::Made(c, _) => made_nonportable(em, *c),
                    _ => false,
                };
            }
        }
        if !nonportable && generic.is_empty() && fns.is_empty() {
            continue;
        }
        let mut info = weft_facts::VarInfo::plain(
            format!("{{value that `{callee}` forks with}}"),
            weft_facts::VarKind::Temp,
            at,
            em.tys.show(targ),
        );
        info.flags.nonportable = nonportable;
        info.generic.nonportable = generic;
        let v = em.facts.add_var(info);
        let t = em.facts.add_task(weft_facts::TaskKind::Fork, at);
        em.facts.captures.push((t, v));
        task_captures(em, (st, block, main), t, &fns, &[])?;
        for f in &fns {
            kept_value(em, (block, main), (t, None), f);
        }
    }
    // A value of a type parameter in `relocates`: the callee moves it, and a
    // `!Move` type argument is W0604 (issue #54). An argument of the type
    // parameter moves at the call, with its own error.
    for &j in &sum.relocates {
        let Some(&targ) = targs.get(j as usize) else {
            continue;
        };
        let given = args.iter().zip(&decl.params).any(|(op, &pt)| {
            matches!(op, Operand::Move(_))
                && crate::props::ir_immovable_params(em.tys, pt).contains(&j)
        });
        if !given {
            super::generic::moved_value(em.facts, em.tys, at, &callee, targ);
        }
    }
    // A linear closure that goes to a parameter of a type that is not
    // linear, and that the callee does not run (part `runs`): the callee can
    // drop it (W0601, as the old lowering: "a closure moves a linear value,
    // but it can go out of scope without a call").
    // A parameter of a type parameter keeps the value (`push`): its
    // summary says what it drops (part `drops`).
    for (i, op) in args.iter().enumerate() {
        let (Some(&pt), Some(&declared)) = (out.sigma.tys.get(i), decl.params.get(i)) else {
            continue;
        };
        // The callee can also give it to code that the call gives
        // (`fn mid<T>(g: fn(T), t: T) { g(t) }`): that code has the type of
        // the argument, which is not linear, so it can drop the value with
        // no error of its own (hole hunt round 26).
        if crate::props::ir_maybe_linear(em.tys, pt) {
            continue;
        }
        if em.tys.mentions_param(declared) {
            let v = transfer::operand(&mut em.cx(), body, st, op)?.flat();
            if !(v.linear && !v.fns.is_empty() && code_drops(em, st, sum, args, i)?) {
                continue;
            }
        } else if !crate::props::ir_has_fns(em.tys, declared) {
            continue;
        }
        // A value that the callee runs as a task can go away with no run:
        // the scope or the `fork` can cancel the task first (plan stage
        // F19).
        let runs = sum
            .runs
            .iter()
            .any(|r| !r.capture && r.param as usize == i && !r.maybe && !r.task);
        let back = gives_arg_back(em.tys, sum, (i, pt), out.sigma.ret_ty);
        let late = holds_first(sum, i, back);
        let runs = runs || back;
        // A maker whose result is linear: the callee does not know that
        // the result is linear, so it can drop it also when it runs the
        // maker (hole H3b of the second review of the ABC preview).
        let reach = transfer::reach_fns(&mut em.cx(), body, st, op)?;
        let results = gives_linear(em, &reach);
        if runs && !results && !several_linear(em, st, pt, op)? {
            if let Some(lost) = late {
                held_closure(em, st, (main, at, &callee, lost), op, pt)?;
            }
            continue;
        }
        let v = transfer::operand(&mut em.cx(), body, st, op)?.flat();
        if !(v.linear || results) || v.fns.is_empty() {
            continue;
        }
        let mut info = weft_facts::VarInfo::plain(
            callee.clone(),
            weft_facts::VarKind::Dropped,
            at,
            em.tys.show(pt),
        );
        info.flags.linear = true;
        info.flags.has_on_abort = closure_on_abort(em, &v);
        if !results {
            info.generic.linear = fns_generic(em, &v);
            // A closure that moves a linear value: the diagnostic says so.
            info.callable = true;
        }
        let var = em.facts.add_var(info);
        em.facts.rebound_at.push((var, main));
        drops.push(var);
    }
    if let Some(r) = nodes.ret {
        held_refs(em, r, st, args)?;
        bind_dest(em, r, st, dest, &out.ret)?;
        dup_args(em, (main, r), st, sum, args, origin)?;
        drops.extend(once_copied_out(
            em,
            r,
            st,
            sum,
            args,
            (main, dest, at, &callee),
        )?);
        // Only in the body that has the local: a new value of an upvar in a
        // clause or a closure is a change of the local for the other bodies.
        let own = (em.p.body(em.body)).is_some_and(|b| !b.kind.has_upvars());
        let quiet = out.apps.is_empty() && sum.performs.is_empty() && sum.stale.is_empty();
        if own && quiet && sum.runs.is_empty() {
            for v in first_stores(em, st, main, &out.stores) {
                em.facts.rebound_at.push((v, r));
            }
        }
        for (q, refs) in &out.stores {
            // A store with no known handle (a `puts` of an `rc` object
            // through a by-value handle) keeps the rule of the old lowering.
            let own = sigma_handles(&out.sigma, *q);
            let own = (!own.is_empty()).then_some((st, own.as_slice()));
            store(em, r, *q, refs, at, true, own);
        }
        stale_at_end(
            em,
            (main, r, nodes.frame_end.unwrap_or(r)),
            (sum, false),
            &out.sigma,
        )?;
        let changed: Vec<PlaceId> = out
            .muts
            .iter()
            .chain(out.apps.iter().flat_map(|a| a.muts.iter()))
            .map(|(q, _)| *q)
            .collect();
        fn_stores(em, r, st, (args, &decl.params), &changed, at)?;
        apps_at_ret(
            em,
            (main, r, nodes.frame_end.unwrap_or(r)),
            st,
            &out.apps,
            at,
        )?;
        em.apply(r, kernel::end(&drops, false));
    }
    end_frames(em, nodes, &run_frames);
    // The callee frame root ends at `FrameEnd` and on each abort path (the
    // abort node is the end of the frame there); a dropped value unwinds.
    let frame: Vec<VarId> = frame.into_iter().collect();
    if let Some(fe) = nodes.frame_end {
        em.apply(fe, kernel::end(&frame, false));
    }
    for &a in &nodes.aborts {
        em.apply(a, kernel::end(&frame, false));
        em.apply(a, kernel::end(&drops, true));
    }
    Ok(())
}

/// True if code that the call gives to a callee with summary `sum` can drop
/// the function value of argument `i` (hole hunt round 26).
///
/// The callee gives the value to that code (`Run::via_only`). Each value of
/// the code (`Run::via`) must be a function that the node knows, and it must
/// run the value on each path or give it back.
///
/// # Errors
///
/// The errors of α.
fn code_drops(
    em: &mut Em<'_>,
    st: &State,
    sum: &crate::analysis::Summary,
    args: &[Operand],
    i: usize,
) -> Result<bool, AlphaError> {
    use crate::analysis::summary::RetFn;
    let body = em.body;
    for run in &sum.runs {
        if run.capture || run.result || !run.via_only || run.param as usize != i {
            continue;
        }
        if run.via.is_empty() {
            return Ok(true);
        }
        for v in &run.via {
            let Some(code) = args
                .get(v.value as usize)
                .filter(|_| !v.capture && !v.result)
            else {
                return Ok(true);
            };
            let fns = transfer::reach_fns(&mut em.cx(), body, st, code)?;
            let keeps = |s: &crate::analysis::Summary| {
                s.ret.fns.contains(&RetFn::Param(v.arg))
                    || s.runs.iter().any(|r| {
                        v.arg == r.param
                            && !r.capture
                            && !r.result
                            && !r.maybe
                            && !r.task
                            && !r.via_only
                    })
            };
            let sure = !fns.is_empty()
                && fns.iter().all(|f| match f {
                    FnVal::Closure(c) | FnVal::Made(c, _) => em.sums.closure(*c).is_ok_and(keeps),
                    FnVal::Item(g, _) => em.sums.get(*g).is_ok_and(keeps),
                    _ => false,
                });
            if !sure {
                return Ok(true);
            }
        }
    }
    Ok(false)
}

/// The check of the part `held_over` of the callee at the call node `main`
/// (hole hunt round 84), with the type arguments `targs` of the call.
///
/// The callee holds a value of a type parameter while it runs a value of
/// `main` that can abort or resume more than once. A linear value then needs
/// its `on abort` (W0602), and a `!Move` value has W0503. A variable of the
/// value has a node of its own with the abort and the `multi` of `main`. A
/// value that an argument gives has its check in [`held_args`], but for a
/// value of the interface of the body.
///
/// If the value that runs is a value of the interface of the body, the body
/// does not know it: for a type that names a type parameter, a caller of the
/// body checks it (`Handlers::over_at`).
fn held_over_at(
    em: &mut Em<'_>,
    main: NodeId,
    (out, params): (&transfer::CallOut, &[weft_ir::TyId]),
    targs: &[weft_ir::TyId],
    (at, callee): (Span, &str),
) {
    let mut of: std::collections::BTreeMap<u32, BTreeSet<(u32, bool)>> =
        std::collections::BTreeMap::new();
    for &(j, key) in &out.summary.held_over {
        of.entry(j).or_default().insert(key);
    }
    for (j, keys) in of {
        let given = params
            .iter()
            .any(|&t| crate::props::ir_part_linear_params(em.tys, t).contains(&j));
        let Some(&targ) = targs.get(j as usize) else {
            continue;
        };
        // A value of `main` that runs there can abort, or resume more than
        // once.
        let (mut aborts, mut again) = (false, false);
        let mut ups = BTreeSet::new();
        for k in transfer::reached_by(&out.ran, &|k| keys.contains(&k)) {
            let Some(app) = out.apps.get(k) else {
                continue;
            };
            let sum = &app.summary;
            if let Some(r) = &app.run {
                ups.insert((r.param, r.capture));
            }
            let open = app.run.is_some() || app.code || !sum.performs.is_empty();
            aborts |= open || sum.can_abort();
            again |= open || sum.multi || sum.unknown_multi;
        }
        let up = !ups.is_empty() && em.tys.mentions_param(targ);
        if !(aborts || again) || (given && !up) {
            continue;
        }
        let name = "temporary".to_string();
        let v = if again {
            super::generic::held_var(em.facts, em.tys, at, (name, true), targ)
        } else {
            let temp = weft_facts::VarKind::Temp;
            super::generic::linear_var(em.facts, em.tys, at, name, temp, targ)
        };
        let Some(v) = v else {
            continue;
        };
        let a = super::generic::held_node(em.facts, at, v, callee);
        em.holders.held_like(a, main);
        em.hx
            .over_at
            .extend(ups.into_iter().map(|(i, capture)| (i, capture, a)));
    }
}

/// The check of the part `held_results` of the callee at the call node
/// `main` (plan stage R0z GENERIC, gret; `super::gret`), with the type
/// arguments `targs` of the call.
///
/// For each held result whose type with `targs` holds a reference:
///
/// - A value of `from` that the body knows (a closure, an item): a node of
///   its own gets `call_arg` of the places that the value gives back (the
///   root of the function argument), and `call_mut` of the places that the
///   values of `across` change. W0312 then says that the callee keeps a
///   reference into a place across code that changes it. A value that runs
///   across its own result has the root `STORED` for its changes. With
///   `other` (code of a caller that is no value of the interface), or with a
///   value of `across` that performs (a clause of a handler of the body can
///   change the place), the node also gets the changes of each other value
///   and of `main` (fail closed, `super::gret::copy_other`).
/// - A value of `from` that is a value of the interface of the body (code of
///   a caller): the body holds the result too, in its own terms
///   (`Handlers::gret_up`): a caller of the body checks it. The same holds
///   for a type that still names a type parameter of the body.
///
/// # Errors
///
/// The errors of α.
fn held_results_at(
    em: &mut Em<'_>,
    (main, st): (NodeId, &State),
    out: &transfer::CallOut,
    targs: &[weft_ir::TyId],
    (at, callee): (Span, &str),
) -> R {
    use crate::analysis::summary::HeldResult;
    let held: Vec<HeldResult> = out
        .summary
        .held_results
        .iter()
        .filter(|h| !h.from.1)
        .cloned()
        .collect();
    for h in held {
        let from = h.from.0;
        let rt = crate::irbuild::subst(em.tys, h.ty, targs);
        let generic = em.tys.mentions_param(rt);
        if !(generic || ir_props(em.tys, rt).holds_refs || crate::props::ir_has_fns(em.tys, rt)) {
            continue;
        }
        // The values of `across` (all values with `other`); a value that
        // performs makes the check fail closed.
        let by_others = transfer::reached_by(&out.ran, &|k| k != h.from && h.across.contains(&k));
        let other = h.other
            || by_others
                .iter()
                .filter_map(|&k| out.apps.get(k))
                .any(|a| !a.summary.performs.is_empty());
        let mut crossing = transfer::reached_by(&out.ran, &|k| {
            h.across.contains(&k) || (other && k != h.from)
        });
        if other {
            let no_key =
                |(k, a): (usize, &transfer::Applied)| a.callee_param.is_none().then_some(k);
            crossing.extend(out.apps.iter().enumerate().filter_map(no_key));
        }
        let crossing: Vec<&transfer::Applied> =
            crossing.iter().filter_map(|&k| out.apps.get(k)).collect();
        let direct: Vec<&transfer::Applied> = out
            .ran
            .get(&h.from)
            .into_iter()
            .flat_map(|r| &r.direct)
            .filter_map(|&k| out.apps.get(k))
            .collect();
        let (used, known, threads) = transfer::thread_uses(
            &mut em.cx(),
            (&out.summary, &out.sigma),
            (&out.apps, &out.ran),
            h.from,
            &h.threads,
        )?;
        // The body holds the result too, if the value of `from` is a value of
        // its interface, or if the type names a type parameter of the body.
        let ups: Vec<(u32, bool)> = direct
            .iter()
            .filter_map(|a| a.run.as_ref().map(|r| (r.param, r.capture)))
            .collect();
        if !ups.is_empty() {
            let mut across = BTreeSet::new();
            let mut up_other = other;
            for app in &crossing {
                match &app.run {
                    Some(r) => {
                        across.insert((r.param, r.capture));
                    }
                    None => up_other |= !app.muts.is_empty() || app.code,
                }
            }
            // A value that the body knows uses a place while the callee
            // changes the result: the caller of the body does not know the
            // value (fail closed).
            up_other |= known;
            for &k in &ups {
                em.hx.gret_up.push(HeldResult {
                    from: k,
                    ty: rt,
                    across: across.clone(),
                    other: up_other,
                    threads: threads.clone(),
                });
            }
        }
        if generic {
            continue;
        }
        // What a value of `from` that the body knows gives back.
        let mut given = Vec::new();
        // A run as a task counts too: a `join` can give its result to the
        // callee (hole hunt round 26).
        for app in direct.iter().filter(|a| a.run.is_none()) {
            let (sum, sigma) = (&app.summary, &app.sigma);
            let mut v = crate::analysis::apply::ret_value(&mut em.cx(), sum, sigma, rt)?;
            // What the values that it runs give back: `y(|| z(), ..)` gives
            // what `z` gives (hole hunt round 71).
            crate::analysis::apply::add_gives(&mut em.cx(), sum, sigma, &mut v);
            given.extend(v.flat().refs);
        }
        given.sort();
        given.dedup();
        if given.is_empty() {
            continue;
        }
        thread_change(em, (at, callee), &given, &used);
        // What the values that run while the callee holds the result change.
        let mut changed: Vec<(PlaceId, u32)> = Vec::new();
        for app in &crossing {
            let root = match app.callee_param {
                Some(j) if j == from => crate::roots::STORED,
                Some(j) => crate::roots::fn_arg(j as usize),
                None => crate::roots::STORED,
            };
            changed.extend(app.muts.iter().map(|&(q, _)| (q, root)));
            if app.code {
                changed.extend(app.lends.iter().map(|&q| (q, root)));
            }
        }
        changed.sort();
        changed.dedup();
        // A closure is good after a change of a variable that it captures
        // (`|| || w.push(1)`). Only a change that makes a reference in its
        // environment invalid is an error (hole hunt round 87). The body of
        // the callee checks the places of its own frame.
        let clash = |em: &Em<'_>, q: PlaceId, x: PlaceId| {
            let root = em.facts.place(q).root;
            let frame = matches!(em.roots.role(root), Some(super::alpha::Role::Frame(_)));
            let same = frame && root == em.facts.place(x).root;
            let how = crate::analysis::summary::Clash::Ref;
            !same && crate::analysis::apply::clashes(em.facts, (q, x, how))
        };
        if !ir_props(em.tys, rt).holds_refs {
            changed.retain(|&(q, _)| given.iter().any(|&x| clash(em, q, x)));
        } else if crate::props::ir_has_fns(em.tys, rt) {
            // The closures behind the reference (`&Vec<fn()>`).
            let behind = crate::analysis::apply::held_closure(&mut em.cx(), st, &given);
            let bad = |x: &PlaceId| changed.iter().any(|&(q, _)| clash(em, q, *x));
            let behind: Vec<PlaceId> = behind.into_iter().filter(bad).collect();
            given.extend(behind);
        }
        if changed.is_empty() && !other {
            continue;
        }
        let x = em.facts.add_ir_node(at, callee, "held result", "");
        // The changes of `main` (the footprint of the clauses of a local
        // handler) are complete only after the clauses
        // (`super::gret::copy_other`).
        if other {
            em.hx.gret_like.push((x, main));
        }
        let root = crate::roots::fn_arg(from as usize);
        em.facts
            .call_arg
            .extend(given.iter().map(|&p| (x, p, root)));
        em.facts
            .call_mut
            .extend(changed.iter().map(|&(q, r)| (x, q, r)));
    }
    Ok(())
}

/// True if `q` is a place of a caller that the body cannot name.
fn of_caller(em: &Em<'_>, q: PlaceId) -> bool {
    let role = em.roots.role(em.facts.place(q).root);
    matches!(role, Some(super::alpha::Role::Caller))
}

/// The number of the rows before the template of a call ([`closures_behind`]).
pub struct CallRows {
    /// `mutates_at`, `lends_mut` and `call_mut`.
    facts: [usize; 3],
    /// `OpNodes::acts`.
    acts: usize,
    /// `OpNodes::ret_changes`.
    results: usize,
}

impl CallRows {
    /// The numbers now.
    pub fn new(em: &Em<'_>) -> Self {
        let f = &em.facts;
        Self {
            facts: [f.mutates_at.len(), f.lends_mut.len(), f.call_mut.len()],
            acts: em.hx.op_places.acts.len(),
            results: em.hx.op_places.ret_changes.len(),
        }
    }
}

/// The closures in the arguments of a call (`run(&fs, g)` with
/// `fs: &Vec<fn()>`, hole hunt round 87).
///
/// The type of a reference argument names no reference behind it, so σ has no
/// places for a closure there (`Sigma::helds`). But the closure can hold a
/// reference in its environment. A change of the call (by the callee, by a value
/// that it runs, by a task of it, or by a clause of a handler around the call)
/// that makes such a reference invalid is W0312. A change of a variable that a
/// closure captures leaves the closure good.
///
/// For a closure in an argument by value, the alias check of the call has each
/// change with a `call_mut` row. Here only the other changes count: the callee
/// changes what a value gives back (`g().push(1)`).
///
/// `rows` has the rows before the template of the call. `st` is the state before
/// the call: what the callee puts behind the reference comes from its other
/// arguments, and its own body checks it. Two places of a caller are no
/// pair here: the body cannot tell them apart, and the part `held_results` gives
/// them to the caller.
///
/// # Errors
///
/// The errors of α.
pub fn closures_behind(
    em: &mut Em<'_>,
    (nodes, rows): (&CallNodes, &CallRows),
    st: &State,
    t: &TermKind,
) -> R {
    use crate::analysis::summary::Clash;
    let TermKind::Call { args, dest, .. } = t else {
        return Ok(());
    };
    let (main, body) = (nodes.main, em.body);
    let mut behind: BTreeSet<PlaceId> = BTreeSet::new();
    let mut inside: BTreeSet<PlaceId> = BTreeSet::new();
    for op in args {
        let (Operand::Copy(q) | Operand::Move(q)) = op else {
            continue;
        };
        let Some(t) = em.place_ty(q) else { continue };
        if !crate::props::ir_has_fns(em.tys, t) {
            continue;
        }
        let v = transfer::operand(&mut em.cx(), body, st, op)?.flat();
        if matches!(em.tys.try_get(t), Some(Ty::Ref(_))) {
            let all: Vec<PlaceId> = v.refs.iter().copied().collect();
            behind.extend(crate::analysis::apply::held_closure(&mut em.cx(), st, &all));
        } else {
            inside.extend(v.refs);
        }
    }
    if behind.is_empty() && inside.is_empty() {
        return Ok(());
    }
    // The write of the result is after the callee.
    let to = em.alpha(st, dest)?.places;
    let [muts, lends, alias] = rows.facts;
    let writes: Vec<(NodeId, PlaceId)> = (em.facts.mutates_at.iter().skip(muts))
        .chain(em.facts.lends_mut.iter().skip(lends))
        .copied()
        .collect();
    let writes: Vec<(NodeId, PlaceId)> = writes
        .iter()
        .filter(|r| {
            let result = Some(r.0) == nodes.ret && to.contains(&r.1);
            !result || writes.iter().filter(|x| x == r).count() > 1
        })
        .copied()
        .collect();
    let checked: BTreeSet<(NodeId, PlaceId)> = (em.facts.call_mut.iter().skip(alias))
        .map(|r| (r.0, r.1))
        .collect();
    let of_results = em.hx.op_places.ret_changes.iter().skip(rows.results);
    let of_results: BTreeSet<PlaceId> = of_results.map(|r| r.1).collect();
    let all = writes.iter().chain(&checked);
    let all: BTreeSet<PlaceId> = all.map(|r| r.1).collect();
    for (held, changes) in [(&behind, &all), (&inside, &of_results)] {
        for &m in changes {
            for &x in held {
                if of_caller(em, m) && of_caller(em, x) {
                    continue;
                }
                if crate::analysis::apply::clashes(em.facts, (m, x, Clash::Ref)) {
                    em.facts.call_arg.push((main, x, crate::roots::KEPT));
                    em.facts.call_mut.push((main, m, crate::roots::KEPT_CHANGE));
                }
            }
        }
    }
    // The clauses come later (`OpNodes::kept`).
    let ops = em.hx.op_places.acts.iter().skip(rows.acts);
    let kept: Vec<_> = ops
        .flat_map(|(n, e)| behind.iter().map(move |&x| (*n, e.clone(), x)))
        .collect();
    em.hx.op_places.kept.extend(kept);
    Ok(())
}

/// A callee changes the places `given` of a result on one thread while another
/// thread uses the places `used` (hole hunt round 31): a node of its own, whose
/// W0312 says that the callee changes a place that it also uses.
fn thread_change(em: &mut Em<'_>, (at, callee): (Span, &str), given: &[PlaceId], used: &[PlaceId]) {
    if given.is_empty() || used.is_empty() {
        return;
    }
    let x = em.facts.add_ir_node(at, callee, "held result", "");
    let row = |root: u32| move |&p: &PlaceId| (x, p, root);
    em.facts
        .call_mut
        .extend(given.iter().map(row(crate::roots::KEPT_CHANGE)));
    em.facts
        .call_arg
        .extend(used.iter().map(row(crate::roots::KEPT_COPY)));
}

/// The call node `main` stores a result of a `Gret` root behind a place
/// that is no local of the body: the body holds the result after the node
/// (`Handlers::gret_puts`, plan stage R0z GENERIC).
///
/// The store is in the part `stores` of the callee with σ (`out.stores`), or
/// it is a store of the summary from an argument that holds such a result
/// into an argument whose places are no locals of the body (a type argument
/// that names a type parameter of the body: σ does not give the store).
///
/// # Errors
///
/// The errors of α.
fn gret_puts(
    em: &mut Em<'_>,
    main: NodeId,
    st: &State,
    out: &transfer::CallOut,
    args: &[Operand],
) -> R {
    use crate::analysis::summary::Flow;
    let grets: BTreeSet<weft_facts::RootId> = em
        .roots
        .grets()
        .filter_map(|(_, p, _, _)| em.facts.places.get(p.index()).map(|i| i.root))
        .collect();
    if grets.is_empty() {
        return Ok(());
    }
    let is_gret = |facts: &FnFacts, r: PlaceId| {
        facts
            .places
            .get(r.index())
            .is_some_and(|i| grets.contains(&i.root))
    };
    let mut found = Vec::new();
    for (q, refs) in &out.stores {
        if super::gret::outer(em.roots, em.facts, *q) {
            found.extend(refs.iter().copied().filter(|&r| is_gret(em.facts, r)));
        }
    }
    let body = em.body;
    for s in &out.summary.stores {
        let into: Vec<PlaceId> = out
            .sigma
            .args
            .get(s.into as usize)
            .cloned()
            .unwrap_or_default();
        if !into
            .iter()
            .any(|&q| super::gret::outer(em.roots, em.facts, q))
        {
            continue;
        }
        for f in &s.flows {
            let (Flow::Held(i) | Flow::Into(i) | Flow::Value(i)) = *f;
            let Some(op) = args.get(i as usize) else {
                continue;
            };
            let v = transfer::operand(&mut em.cx(), body, st, op)?.flat();
            found.extend(v.refs.iter().copied().filter(|&r| is_gret(em.facts, r)));
        }
    }
    em.hx.gret_puts.extend(found.into_iter().map(|r| (main, r)));
    Ok(())
}

/// Returns true if type `t` names type parameter `j`.
fn names_param(tys: &TyTable, t: TyId, j: u32, depth: usize) -> bool {
    let Some(ty) = tys.try_get(t) else {
        return false;
    };
    if depth > 32 {
        return true;
    }
    let m = |x: &TyId| names_param(tys, *x, j, depth + 1);
    match ty {
        Ty::Param(i) => *i == j,
        Ty::Tuple(ts) | Ty::Adt(_, ts) => ts.iter().any(m),
        Ty::Array(x, _) | Ty::Slice(x) | Ty::Ref(x) | Ty::Iter(x) => m(x),
        Ty::Cont(a, b) => m(a) || m(b),
        Ty::Fn(f) => f.params.iter().any(m) || m(&f.ret),
        Ty::Unit | Ty::Bool | Ty::Never | Ty::Int(_) | Ty::Scope | Ty::Cap(_) => false,
    }
}

/// Returns the name of the argument that gives a value of type parameter
/// `j` to a callee that can drop it (part `drops`), as the old lowering
/// names it. The diagnostic names the argument only if one parameter (of
/// the types `params`) names `j`, and the type of that parameter is `j`.
/// The argument must be a local or a parameter of the source. Else the
/// result is `None`, and the diagnostic names the callee.
fn dropped_arg_name(em: &Em<'_>, params: &[TyId], j: u32, args: &[Operand]) -> Option<String> {
    let mut given = params
        .iter()
        .enumerate()
        .filter(|(_, &t)| names_param(em.tys, t, j, 0));
    let (i, &t) = given.next()?;
    let exact = matches!(em.tys.try_get(t), Some(Ty::Param(x)) if *x == j);
    if given.next().is_some() || !exact {
        return None;
    }
    let (Operand::Copy(q) | Operand::Move(q)) = args.get(i)? else {
        return None;
    };
    if !q.proj.is_empty() {
        return None;
    }
    let d =
        em.p.bodies
            .get(em.body.index())?
            .locals
            .get(q.local.index())?;
    if matches!(d.kind, LocalKind::User | LocalKind::Param(_)) {
        d.name.clone()
    } else {
        None
    }
}

/// The values of the type parameters in the part `holds` of the summary
/// `sum` of a call with node `main` (plan stage F20, follow-up F20.2).
///
/// The callee holds such a value across a node that can abort or resume
/// more than once. A variable of the value is live across a node of its own
/// ([`super::generic::held_across`]):
///
/// - a value that no argument gives (the callee makes it: a `Task<T>`
///   handle) gets the abort and the `multi` of the summary;
/// - a value that an argument gives gets the abort and the `multi` of
///   `main` (`super::generic::copy_held`). The argument itself moves at
///   `main`, as each argument (F-1 of the review of group F). A variable of
///   the type argument stands for it: a linear or `once` type argument
///   (`super::generic::held_var`), or a linear or `once` closure in the
///   argument (the type `fn()` is plain data). The
///   type argument gives the variable, not the type of the argument: a
///   part of a tuple that the callee does not hold is no error (FP-1).
///
/// # Errors
///
/// The errors of α.
fn held_args(
    em: &mut Em<'_>,
    st: &State,
    main: NodeId,
    (sum, params, targs): (
        &crate::analysis::Summary,
        &[weft_ir::TyId],
        &[weft_ir::TyId],
    ),
    args: &[Operand],
    (at, callee): (Span, &str),
) -> R {
    let body = em.body;
    for &j in &sum.holds {
        let Some(&targ) = targs.get(j as usize) else {
            continue;
        };
        let given: Vec<usize> = params
            .iter()
            .enumerate()
            .filter(|(_, &t)| crate::props::ir_part_linear_params(em.tys, t).contains(&j))
            .map(|(i, _)| i)
            .collect();
        if given.is_empty() {
            let how = super::generic::held_how(sum, j);
            if how.abort || how.multi {
                let a = super::generic::held_across(
                    em.facts,
                    em.tys,
                    at,
                    ("temporary".to_string(), callee),
                    targ,
                    how,
                );
                // A caller of a generic body checks the abort that the
                // callee catches too (hole hunt round 85).
                if sum.lost.contains(&j) {
                    em.hx.lost_at.extend(a);
                }
            }
            continue;
        }
        let mut held = Vec::new();
        for &i in &given {
            let (Some(op), Some(&pt)) = (args.get(i), params.get(i)) else {
                continue;
            };
            let name = match op {
                Operand::Copy(q) | Operand::Move(q) => {
                    em.base_var(body, q)?.map(|v| em.facts.var(v).name.clone())
                }
                Operand::Const(_) => None,
            }
            .unwrap_or_else(|| "temporary".to_string());
            let whole = transfer::operand(&mut em.cx(), body, st, op)?.flat();
            let named = (name.clone(), !whole.empty);
            if let Some(x) = super::generic::held_var(em.facts, em.tys, at, named, targ) {
                held.push(x);
                continue;
            }
            // A closure in the argument: the type argument can be plain
            // data (`fn()`), but the value is linear or `once`. Only the
            // function parts of the argument count: a linear part with no
            // function part has its own check by its type.
            let (v, inside) = fn_parts(em, (body, st), op, (pt, Some(j)))?;
            let once = v.fns.iter().any(|f| transfer::once_value(em.p, f));
            if v.fns.is_empty() || !(v.linear || once) {
                continue;
            }
            let mut info =
                weft_facts::VarInfo::plain(name, weft_facts::VarKind::Temp, at, em.tys.show(targ));
            info.flags.linear = v.linear;
            info.flags.once = once;
            if v.linear {
                info.flags.has_on_abort = !inside && closure_on_abort(em, &v);
                info.generic.linear = fns_generic(em, &v);
            }
            held.push(em.facts.add_var(info));
        }
        for v in held {
            let a = super::generic::held_node(em.facts, at, v, callee);
            if sum.lost.contains(&j) {
                em.facts.may_abort.push(a);
                em.hx.lost_at.insert(a);
            }
            em.holders.held_like(a, main);
        }
    }
    Ok(())
}

/// The linear closures in the arguments of a call with node `main` that the
/// callee holds across an abort before it runs them (`before` of the index
/// of the argument, from `Run::before` of the summary of the callee): a
/// parameter of a function type (plain data, so the callee
/// does not know that the value is linear) whose value the callee can still
/// hold where it aborts. Then the unwinder finishes the closure, so each
/// linear value that it moved needs `on abort` (W0602), as for a value of a
/// type parameter in the part `holds` ([`held_args`]). A variable of the
/// closure is live across a node of its own that gets the abort and the
/// `multi` of `main` (`super::generic::held_node`). A parameter of a type
/// parameter has its check in [`held_args`].
///
/// # Errors
///
/// The errors of α.
fn held_closures(
    em: &mut Em<'_>,
    (st, main): (&State, NodeId),
    params: &[weft_ir::TyId],
    args: &[Operand],
    (at, callee): (Span, &str),
    before: &dyn Fn(usize) -> bool,
) -> R {
    let body = em.body;
    let mut held = Vec::new();
    for (i, op) in args.iter().enumerate() {
        let Some(&declared) = params.get(i) else {
            continue;
        };
        if !crate::props::ir_has_fns(em.tys, declared) || em.tys.mentions_param(declared) {
            continue;
        }
        if !before(i) {
            continue;
        }
        // Only the function parts of the argument: a linear part with no
        // function part has its own check by its type.
        let (v, inside) = fn_parts(em, (body, st), op, (declared, None))?;
        if !v.linear || v.fns.is_empty() {
            continue;
        }
        let name = match op {
            Operand::Copy(q) | Operand::Move(q) => {
                em.base_var(body, q)?.map(|v| em.facts.var(v).name.clone())
            }
            Operand::Const(_) => None,
        }
        .unwrap_or_else(|| "the closure".to_string());
        let mut info =
            weft_facts::VarInfo::plain(name, weft_facts::VarKind::Temp, at, em.tys.show(declared));
        info.flags.linear = true;
        info.flags.has_on_abort = !inside && closure_on_abort(em, &v);
        info.generic.linear = fns_generic(em, &v);
        info.callable = true;
        held.push(em.facts.add_var(info));
    }
    for v in held {
        let a = super::generic::held_node(em.facts, at, v, callee);
        em.holders.held_like(a, main);
    }
    Ok(())
}

/// True if the body of summary `sum` can abort before it runs the value of
/// its parameter `i` (`Run::before`).
fn runs_before(sum: &crate::analysis::Summary, i: usize) -> bool {
    sum.runs
        .iter()
        .any(|r| !r.capture && !r.result && r.param as usize == i && r.before)
}

/// The arguments of a call whose function values the callee can give back
/// or put into a place (part `ret.fns` and `put_fns`): `None` for each
/// argument (a made closure or a value that the summary does not know can
/// hold any of them).
fn given_out_args(sum: &crate::analysis::Summary) -> Option<std::collections::BTreeSet<u32>> {
    use crate::analysis::summary::RetFn;
    let mut out = std::collections::BTreeSet::new();
    let rets = sum
        .ret
        .fns
        .iter()
        .chain(sum.put_fns.iter().flat_map(|(_, rs)| rs.iter()));
    for r in rets {
        match r {
            RetFn::Param(i) => {
                out.insert(*i);
            }
            RetFn::Item(..) => {}
            RetFn::Made(_) | RetFn::Capture(_) | RetFn::Unknown => return None,
        }
    }
    Some(out)
}

/// A `once` closure in an argument that the callee can give back or put
/// into a place (hole C1-H3, follow-up C1.2): if the call can resume more
/// than once, the callee gives the closure out again, and the caller can
/// run it two times. The closure is live across a node of its own that
/// gets the `multi` of `main` (`generic::held_node`, `copy_held`): W0503.
///
/// # Errors
///
/// The errors of α.
fn given_out(
    em: &mut Em<'_>,
    st: &State,
    nodes: &CallNodes,
    (sum, params): (&crate::analysis::Summary, &[weft_ir::TyId]),
    args: &[Operand],
    (at, callee): (Span, &str),
) -> R {
    let some = given_out_args(sum);
    if some
        .as_ref()
        .is_some_and(std::collections::BTreeSet::is_empty)
    {
        return Ok(());
    }
    let body = em.body;
    let mut held = Vec::new();
    for (i, op) in args.iter().enumerate() {
        let i = u32::try_from(i).unwrap_or(u32::MAX);
        if some.as_ref().is_some_and(|s| !s.contains(&i)) {
            continue;
        }
        // A value of a type parameter that the callee holds has its node
        // already (`held_args`, part `holds`). Only the closures in those
        // parts have it: a closure in another part of the argument (a
        // field `fn()` next to `A`) gets a node here.
        let mut covered = BTreeSet::new();
        if let Some(&t) = params.get(i as usize) {
            let ps = crate::props::ir_part_linear_params(em.tys, t);
            for &j in sum.holds.iter().filter(|j| ps.contains(j)) {
                let (v, _) = fn_parts(em, (body, st), op, (t, Some(j)))?;
                covered.extend(v.fns);
            }
        }
        let fns = transfer::reach_fns(&mut em.cx(), body, st, op)?;
        if !fns
            .iter()
            .any(|f| !covered.contains(f) && transfer::once_value(em.p, f))
        {
            continue;
        }
        let name = match op {
            Operand::Copy(q) | Operand::Move(q) => {
                em.base_var(body, q)?.map(|v| em.facts.var(v).name.clone())
            }
            Operand::Const(_) => None,
        }
        .unwrap_or_else(|| "the closure".to_string());
        let mut info =
            weft_facts::VarInfo::plain(name, weft_facts::VarKind::Temp, at, String::new());
        info.flags.once = true;
        held.push(em.facts.add_var(info));
    }
    for v in held {
        let a = super::generic::held_node(em.facts, at, v, callee);
        held_like_call(em, a, nodes);
    }
    Ok(())
}

/// Gives the node `a` of a held value the abort and the `multi` of each
/// node of the call `nodes` (`generic::copy_held`): `Main`, and `Ret`,
/// where a late run of a value that the callee runs can resume more than
/// once (hole C1-HC, stage C1.6: `fn f(m: fn(), g: fn()) -> Pair { m();
/// Pair { n: 1, h: g } }` gives `g` out again after each resume of `m`).
fn held_like_call(em: &mut Em<'_>, a: NodeId, nodes: &CallNodes) {
    em.holders.held_like(a, nodes.main);
    if let Some(r) = nodes.ret {
        em.holders.held_like(a, r);
    }
}

/// A `once` closure in a capture of closure `c` that the closure gives back
/// or puts into a place (part `ret.fns` or `put_fns` with `RetFn::Capture`,
/// or each capture for a made closure or a value that the summary does not
/// know) is given out again if the call at `main` resumes more than once
/// (hole C1-H3 for a closure, follow-up C1.3): a variable of it is live
/// across a node of its own with the `multi` of `main` (W0503). `callee` is
/// the operand of the closure; the closure itself is no such value.
///
/// # Errors
///
/// The errors of α.
fn captures_given_out(
    em: &mut Em<'_>,
    st: &State,
    nodes: &CallNodes,
    (c, sum): (weft_ir::ClosureId, &crate::analysis::Summary),
    callee: &Operand,
    (at, name): (Span, &str),
) -> R {
    use crate::analysis::summary::RetFn;
    let Some(decl) = em.p.closures.get(c.index()).cloned() else {
        return Ok(());
    };
    let mut ks: std::collections::BTreeSet<u32> = std::collections::BTreeSet::new();
    let rets = sum
        .ret
        .fns
        .iter()
        .chain(sum.put_fns.iter().flat_map(|(_, rs)| rs.iter()));
    for r in rets {
        match r {
            RetFn::Capture(k) => {
                ks.insert(*k);
            }
            RetFn::Made(_) | RetFn::Unknown => {
                ks.extend((0..decl.captures.len()).map(|k| u32::try_from(k).unwrap_or(u32::MAX)));
            }
            RetFn::Param(_) | RetFn::Item(..) => {}
        }
    }
    if ks.is_empty() {
        return Ok(());
    }
    let body = em.body;
    let mut once = false;
    // A closure that a callee made holds the values of its captures in its
    // own value (`made_held`; hole C1-H5 of stage C1.5): the variable of the
    // maker is not in the state of this body. A value that the analysis
    // does not know there can be a `once` value.
    let held = transfer::operand(&mut em.cx(), body, st, callee)?
        .flat()
        .fns;
    let made = transfer::has_made(&held, c);
    let own_comp = crate::factgen::handlers::splice_root(em.p, decl.maker)
        == crate::factgen::handlers::splice_root(em.p, body);
    for k in ks {
        let Some(cap) = decl.captures.get(k as usize) else {
            continue;
        };
        if matches!(
            cap.mode,
            weft_ir::CaptureMode::Cap | weft_ir::CaptureMode::Kont
        ) {
            continue;
        }
        if made || !own_comp {
            let fns = if made {
                transfer::made_held(em.p, c, k, &held)
            } else {
                std::collections::BTreeSet::from([crate::analysis::FnVal::Unknown])
            };
            once |= fns.iter().any(|f| {
                matches!(f, crate::analysis::FnVal::Unknown) || transfer::once_value(em.p, f)
            });
            continue;
        }
        let fns = match cap.mode {
            weft_ir::CaptureMode::ByMove => {
                transfer::operand(&mut em.cx(), body, st, callee)?
                    .flat()
                    .fns
            }
            // The variable of the maker: a maker that is not in the state of
            // this body gives a value that the analysis does not know.
            weft_ir::CaptureMode::Kept | weft_ir::CaptureMode::ByRef => {
                let of = em.hx.waiting.of_maker(em.p, decl.maker, st);
                if let Ok(t) = transfer::place_value(&mut em.cx(), decl.maker, &of, &cap.source) {
                    t.flat().fns
                } else {
                    once = true;
                    continue;
                }
            }
            weft_ir::CaptureMode::Cap | weft_ir::CaptureMode::Kont => continue,
        };
        once |= fns.iter().any(|f| {
            !matches!(f, crate::analysis::FnVal::Closure(x) | crate::analysis::FnVal::Made(x, _) if *x == c)
                && transfer::once_value(em.p, f)
        });
    }
    if once {
        let mut info = weft_facts::VarInfo::plain(
            "a closure that the closure gives out".to_string(),
            weft_facts::VarKind::Temp,
            at,
            String::new(),
        );
        info.flags.once = true;
        let v = em.facts.add_var(info);
        let a = super::generic::held_node(em.facts, at, v, name);
        held_like_call(em, a, nodes);
    }
    Ok(())
}

/// The places that the facts change or lend (first) and read (second)
/// from the marks `marks` (the lengths of `mutates_at`, `lends_mut` and
/// `reads_at`) on, that `keep` keeps.
fn places_since(
    facts: &FnFacts,
    marks: (usize, usize, usize),
    keep: impl Fn(PlaceId) -> bool,
) -> (Vec<PlaceId>, Vec<PlaceId>) {
    let mut writes: Vec<PlaceId> = facts.mutates_at[marks.0..]
        .iter()
        .chain(&facts.lends_mut[marks.1..])
        .map(|(_, q)| *q)
        .filter(|&q| keep(q))
        .collect();
    writes.sort();
    writes.dedup();
    let mut reads: Vec<PlaceId> = facts.reads_at[marks.2..]
        .iter()
        .map(|(_, q)| *q)
        .filter(|&q| keep(q))
        .collect();
    reads.sort();
    reads.dedup();
    (writes, reads)
}

/// The places of the task of site `site` that the closure of `app` starts at
/// node `n` in a scope of the maker of this closure body
/// (`Summary::task_uses`, hole hunt round 26).
///
/// # Errors
///
/// The errors of σ.
fn inner_uses(em: &mut Em<'_>, app: &transfer::Applied, site: u32, n: NodeId) -> R {
    let Some(w) = app.summary.task_uses.get(&site) else {
        return Ok(());
    };
    for (ips, write) in [(&w.writes, true), (&w.reads, false)] {
        for ip in ips {
            for place in crate::analysis::apply::iplaces(&mut em.cx(), &app.sigma, ip)? {
                em.hx.maker_uses.push(crate::analysis::tasks::MakerUse {
                    site,
                    node: n,
                    place,
                    write,
                });
            }
        }
    }
    Ok(())
}

/// The places of the task of site `site` that the closure of `app` starts in a
/// scope of this closure body (`Handlers::made_sites`, hole hunt round 26):
/// `task_writes` and `task_reads`. The code of the closure of `app` is not in
/// these facts.
///
/// # Errors
///
/// The errors of σ.
fn made_task_uses(em: &mut Em<'_>, app: &transfer::Applied, site: u32) -> R {
    let Some(&t) = em.hx.task_ids.get(&weft_ir::SpawnId(site)) else {
        return Ok(());
    };
    let Some(w) = app.summary.task_uses.get(&site) else {
        return Ok(());
    };
    for (ips, write) in [(&w.writes, true), (&w.reads, false)] {
        for ip in ips {
            let places = crate::analysis::apply::iplaces(&mut em.cx(), &app.sigma, ip)?;
            let to = if write {
                &mut em.facts.task_writes
            } else {
                &mut em.facts.task_reads
            };
            for q in places {
                if !to.contains(&(t, q)) {
                    to.push((t, q));
                }
            }
        }
    }
    Ok(())
}

/// The places of the task of site `site` of a scope of the maker of a closure
/// (`Handlers::maker_uses`, hole hunt round 26): the changes and reads at the
/// nodes `n` and `second` of its run, after the marks `marks`. The task starts
/// at `start`.
fn maker_places(
    em: &mut Em<'_>,
    (site, start): (u32, NodeId),
    (n, second): (NodeId, Option<NodeId>),
    marks: (usize, usize, usize),
) {
    let roots = &*em.roots;
    let facts = &*em.facts;
    let ours = |m: NodeId, q: PlaceId| {
        (m == n || Some(m) == second)
            && facts.places.get(q.index()).is_none_or(|i| {
                !matches!(
                    roots.role(i.root),
                    Some(super::alpha::Role::Caller | super::alpha::Role::Frame(_))
                )
            })
    };
    let writes = facts.mutates_at[marks.0..]
        .iter()
        .chain(&facts.lends_mut[marks.1..])
        .map(|&(m, q)| (m, q, true));
    let reads = facts.reads_at[marks.2..]
        .iter()
        .map(|&(m, q)| (m, q, false));
    let uses: Vec<crate::analysis::tasks::MakerUse> = writes
        .chain(reads)
        .filter(|&(m, q, _)| ours(m, q))
        .map(|(_, place, write)| crate::analysis::tasks::MakerUse {
            site,
            node: start,
            place,
            write,
        })
        .collect();
    em.hx.maker_uses.extend(uses);
}

/// The places of `writes` that only runs of values of the interface lend, in
/// the facts after `marks` (the lengths of `mutates_at` and `lends_mut`) and
/// the rows of `run_lends` after `runs`.
fn run_only(em: &Em<'_>, marks: (usize, usize), runs: usize, writes: &[PlaceId]) -> Vec<PlaceId> {
    let count = |rows: &[(NodeId, PlaceId)], q: PlaceId| rows.iter().filter(|r| r.1 == q).count();
    let mutated = em.facts.mutates_at.get(marks.0..).unwrap_or_default();
    let lent = em.facts.lends_mut.get(marks.1..).unwrap_or_default();
    let mine = em.run_lends.get(runs..).unwrap_or_default();
    writes
        .iter()
        .copied()
        .filter(|&q| count(mutated, q) == 0 && count(lent, q) == count(mine, q))
        .collect()
}

/// The places of a value that a task of a scope of a maker runs
/// (`Applied::maker_tasks`, stage R0f): the run node `n` applied it with the
/// facts after `marks`; its changes and reads at `n` are the footprint of
/// these tasks too (`task_writes`, `task_reads`), and an operation of a
/// handler of this task is W0314. A place of a caller and a frame of a
/// callee are no places that the task shares, as at a spawn.
fn maker_task_runs(
    em: &mut Em<'_>,
    n: NodeId,
    app: &transfer::Applied,
    marks: (usize, usize, usize),
) {
    let tasks: Vec<weft_facts::TaskId> = app
        .maker_tasks
        .iter()
        .filter_map(|&s| em.hx.task_ids.get(&weft_ir::SpawnId(s)).copied())
        .collect();
    if tasks.is_empty() {
        return;
    }
    let roots = &*em.roots;
    let facts = &*em.facts;
    let shared = |q: PlaceId| {
        facts.places.get(q.index()).is_none_or(|i| {
            !matches!(
                roots.role(i.root),
                Some(super::alpha::Role::Caller | super::alpha::Role::Frame(_))
            )
        })
    };
    let at_n = |m: &NodeId| *m == n;
    let mut writes: Vec<PlaceId> = facts.mutates_at[marks.0..]
        .iter()
        .chain(&facts.lends_mut[marks.1..])
        .filter(|(m, q)| at_n(m) && shared(*q))
        .map(|(_, q)| *q)
        .collect();
    writes.sort();
    writes.dedup();
    let mut reads: Vec<PlaceId> = facts.reads_at[marks.2..]
        .iter()
        .filter(|(m, q)| at_n(m) && shared(*q))
        .map(|(_, q)| *q)
        .collect();
    reads.sort();
    reads.dedup();
    for &t in &tasks {
        for &q in &writes {
            em.hx.own_writes.insert((t, q));
            if !em.facts.task_writes.contains(&(t, q)) {
                em.facts.task_writes.push((t, q));
            }
        }
        for &q in &reads {
            if !em.facts.task_reads.contains(&(t, q)) {
                em.facts.task_reads.push((t, q));
            }
        }
    }
    let origin =
        em.p.body(em.body)
            .and_then(|b| b.blocks.get(em.at.0.index()))
            .map(|blk| blk.term.origin.span);
    if let Some(origin) = origin {
        task_w0314(em, std::slice::from_ref(app), origin, (None, false));
    }
}

/// The check of a value that a callee runs while tasks of the callee run
/// (`Applied::during_writes`, `Applied::during_reads`; stage R0e fix, OR7).
///
/// The facts from the marks `marks` (the lengths of `mutates_at`,
/// `lends_mut` and `reads_at` before the facts of the run of `app`) on are
/// the places that the value accesses. The places that the callee gives to
/// the run (its arguments) are the places of the callee: its body checks
/// them.
///
/// - A value of the interface of the body (`Applied::run`, code of a
///   caller): the body gives the places of the tasks to its part `runs`
///   (`Em::run_during`). The caller that gives the value checks it.
/// - A value that the body knows: if a task changes a place, each place
///   that the value accesses is an argument of the call (`call_arg`); if a
///   task reads a place, each place that the value changes is a change of
///   the call (`call_mut`), and a place of an `rc` group that the task reads
///   is an argument of the call. The root of these places is the root of the
///   function value argument (`roots::fn_arg`), so a change of the callee
///   (`call_mut` of a parameter, also the change of the task) that overlaps
///   a place of the value is W0312, as for a value that points into an
///   argument that the callee changes. The value runs while the tasks run,
///   so the order of the code of the callee does not protect it.
/// - A clause of a local handler of an effect that the value performs runs
///   while the tasks run: the call gives their places to the tasks of
///   [`wait_tasks`] (`Em::waits`), as the part `waits` does.
fn during_check(
    em: &mut Em<'_>,
    main: NodeId,
    app: &transfer::Applied,
    marks: (usize, usize, usize),
) {
    if app.during_writes.is_empty() && app.during_reads.is_empty() {
        return;
    }
    if let Some(r) = &app.run {
        for (ps, write) in [(&app.during_writes, true), (&app.during_reads, false)] {
            em.run_during
                .extend(ps.iter().map(|&q| crate::analysis::tasks::Inherited {
                    param: r.param,
                    capture: r.capture,
                    place: Some(q),
                    write,
                    rest: false,
                    caught: false,
                    over: false,
                    later: false,
                }));
        }
    }
    // In a task, the code that runs with the value is a task of the call:
    // the footprints of the two tasks are compared (W0401).
    if app.code || em.in_task.is_some() {
        return;
    }
    let given: std::collections::BTreeSet<PlaceId> =
        app.sigma.args.iter().flatten().copied().collect();
    let roots = &*em.roots;
    let facts = &*em.facts;
    let keep = |q: PlaceId| {
        !given.contains(&q)
            && facts.places.get(q.index()).is_none_or(|i| {
                !matches!(
                    roots.role(i.root),
                    Some(super::alpha::Role::Caller | super::alpha::Role::Frame(_))
                )
            })
    };
    let (writes, reads) = places_since(facts, marks, keep);
    let root = crate::roots::fn_arg(app.callee_param.map_or(0, |j| j as usize));
    if app.callee_capture.is_some() {
        // A run of a capture: the places of the tasks are in no argument of
        // the call. The value and the tasks conflict in these pairs (hole
        // hunt round 30).
        let base = |q: PlaceId| {
            let i = facts.places.get(q.index());
            i.and_then(|i| i.wild_base).unwrap_or(q)
        };
        let overlap = |a: PlaceId, b: PlaceId| overlap(facts, base(a), base(b));
        let mut pairs: BTreeSet<(PlaceId, PlaceId)> = BTreeSet::new();
        for &q in writes.iter().chain(&reads) {
            let hit = app.during_writes.iter().filter(|&&w| overlap(w, q));
            pairs.extend(hit.map(|&w| (w, q)));
        }
        for &w in &writes {
            let hit = app.during_reads.iter().filter(|&&q| overlap(w, q));
            pairs.extend(hit.map(|&q| (w, q)));
        }
        for (w, q) in pairs {
            em.facts.call_arg.push((main, q, crate::roots::KEPT_TASK));
            em.facts.call_mut.push((main, w, crate::roots::KEPT_CHANGE));
        }
    } else if !app.during_writes.is_empty() {
        let mut all: Vec<PlaceId> = writes.iter().chain(&reads).copied().collect();
        all.sort();
        all.dedup();
        em.facts
            .call_arg
            .extend(all.into_iter().map(|q| (main, q, root)));
    }
    if !app.during_reads.is_empty() && app.callee_capture.is_none() {
        // The arguments of the call have the places that a task reads, but
        // not a place of an `rc` group: the callee reaches it through a
        // handle. The place is an argument with the root of the group.
        let groups: Vec<(NodeId, PlaceId, u32)> = app
            .during_reads
            .iter()
            .filter_map(|&q| {
                let adt = em.roots.group_adt(em.facts.places.get(q.index())?.root)?;
                Some((main, q, crate::roots::group(crate::AdtId(adt.index()))))
            })
            .collect();
        em.facts.call_arg.extend(groups);
        em.facts
            .call_mut
            .extend(writes.iter().map(|&q| (main, q, root)));
    }
    let effects: std::collections::BTreeSet<&str> = app
        .summary
        .performs
        .iter()
        .map(|pf| pf.effect.as_str())
        .filter(|&e| e != ASYNC)
        .collect();
    for e in effects {
        em.waits.places.push((main, e.to_string(), None, true));
        for (ps, write) in [(&app.during_writes, true), (&app.during_reads, false)] {
            em.waits
                .places
                .extend(ps.iter().map(|&q| (main, e.to_string(), Some(q), write)));
        }
    }
}

/// The part `waits` of a summary that node `main` applies with σ `sigma`
/// (follow-up F19.5): for each effect, the places that σ gives there
/// (`Em::waits`). A node of a task does not wait for a handler of this
/// task (W0314).
///
/// # Errors
///
/// The errors of σ.
fn waits_at(
    em: &mut Em<'_>,
    main: NodeId,
    waits: &std::collections::BTreeMap<String, crate::analysis::summary::Wait>,
    sigma: &crate::analysis::apply::Sigma,
) -> R {
    if em.in_task.is_some() {
        return Ok(());
    }
    for (e, w) in waits {
        em.waits.places.push((main, e.clone(), None, true));
        for (ips, write) in [(&w.writes, true), (&w.reads, false)] {
            for ip in ips {
                for q in crate::analysis::apply::iplaces(&mut em.cx(), sigma, ip)? {
                    em.waits.places.push((main, e.clone(), Some(q), write));
                }
            }
        }
    }
    Ok(())
}

/// The tasks of a call that stand for the tasks that can run while a clause
/// of a local handler runs at the call (follow-up F19.5, issue #50;
/// [`WaitTask`]).
///
/// For each local handler of `Em::wait_nodes`: if a summary that the call
/// applies has the part `waits` for the effect of the handler, or a run of
/// the call starts a task that can run when the clause runs, the call gets
/// the two tasks of a [`WaitTask`]. The first one changes the places of
/// the part `waits`, and the fourth task node reads the places that the
/// part reads. The tasks get the places of the tasks of `writes_of` (tasks
/// that do not run at the task nodes of the call already: a task that
/// starts at `Main` runs there) when the facts of the component are whole
/// ([`wait_task_places`]), and the places of the code of the clause in
/// `super::handlers::project`. So the code of the clause conflicts with
/// these tasks (W0405), but the parts of the call itself at `Main` do not.
pub fn wait_tasks(em: &mut Em<'_>, main: NodeId, origin: weft_ir::Span) {
    let at = span(origin);
    let hs = std::mem::take(&mut em.wait_nodes);
    let mut stands: Vec<weft_facts::TaskId> = em
        .waits
        .starts
        .iter()
        .filter(|&&(m, _, _)| m == main)
        .map(|&(_, t, _)| t)
        .collect();
    stands.sort_unstable();
    stands.dedup();
    // A task that starts at `Main` runs at the task nodes already; the code
    // of a value that waits after its own spawn sees the task in the facts
    // of the value (its part `waits`, or its body in this component).
    let mut writes_of: Vec<weft_facts::TaskId> = em
        .waits
        .starts
        .iter()
        .filter(|&&(m, t, callee)| m == main && callee && !em.facts.spawned_at.contains(&(t, main)))
        .map(|&(_, t, _)| t)
        .collect();
    writes_of.sort_unstable();
    writes_of.dedup();
    // The writes of a task that starts at `Main` conflict with the code of the
    // clause at the second task node. No rule compares its reads with the
    // changes of the clause, which are the changes of the task `back`.
    let mut reads_of: Vec<weft_facts::TaskId> = em
        .waits
        .starts
        .iter()
        .filter(|&&(m, t, callee)| m == main && callee && !writes_of.contains(&t))
        .map(|&(_, t, _)| t)
        .collect();
    reads_of.sort_unstable();
    reads_of.dedup();
    for (h, [s, c, s2, c2]) in hs {
        let Some(effect) =
            em.p.handlers
                .get(h.index())
                .and_then(|d| em.tys.effects().get(d.effect.index()))
                .map(|e| e.identity.clone())
        else {
            continue;
        };
        let given: Vec<(Option<PlaceId>, bool)> = em
            .waits
            .places
            .iter()
            .filter(|(m, e, _, _)| *m == main && *e == effect)
            .map(|&(_, _, q, w)| (q, w))
            .collect();
        if given.is_empty() && stands.is_empty() {
            continue;
        }
        let t = em.facts.add_task(weft_facts::TaskKind::Spawn, at);
        em.facts.spawned_at.push((t, s));
        em.facts.joined_at.push((t, c));
        let back = em.facts.add_task(weft_facts::TaskKind::Spawn, at);
        em.facts.spawned_at.push((back, s2));
        em.facts.joined_at.push((back, c2));
        for (q, w) in given {
            match (q, w) {
                (Some(q), true) => em.facts.task_writes.push((t, q)),
                (Some(q), false) => em.facts.reads_at.push((c2, q)),
                (None, _) => {}
            }
        }
        em.hx.wait_copies.push((main, h, c, back));
        em.hx.wait_tasks.push(WaitTask {
            task: t,
            back,
            reads_at: c2,
            main,
            handler: h,
            stands: stands.clone(),
            writes_of: writes_of.clone(),
            reads_of: reads_of.clone(),
        });
    }
}

/// Gives each [`WaitTask`] of `waits` the places of its tasks (follow-up F19.5).
///
/// The facts of the component are whole. The first task changes what the
/// tasks of `writes_of` change; the fourth task node reads what they read.
pub fn wait_task_places(facts: &mut weft_facts::FnFacts, waits: &[WaitTask]) {
    let mut add = Vec::new();
    let mut reads = Vec::new();
    for w in waits {
        for &u in &w.writes_of {
            add.extend(
                facts
                    .task_writes
                    .iter()
                    .filter(|(x, _)| *x == u)
                    .map(|&(_, q)| (w.task, q)),
            );
            reads.extend(
                facts
                    .task_reads
                    .iter()
                    .filter(|(x, _)| *x == u)
                    .map(|&(_, q)| (w.reads_at, q)),
            );
        }
        // Such a task is active at the node: a read of a place that it changes
        // is no conflict of the task with itself.
        for &u in &w.reads_of {
            let own = |rows: &[(weft_facts::TaskId, PlaceId)]| -> Vec<PlaceId> {
                let of = rows.iter().filter(|(x, _)| *x == u);
                of.map(|&(_, q)| q).collect()
            };
            let changed = own(&facts.task_writes);
            let read = own(&facts.task_reads);
            reads.extend(
                read.into_iter()
                    .filter(|&q| !changed.iter().any(|&m| overlap(facts, q, m)))
                    .map(|q| (w.reads_at, q)),
            );
        }
    }
    facts.task_writes.extend(add);
    facts.reads_at.extend(reads);
}

/// A task that a function value starts in a scope of its maker, and the
/// places that the callee that runs the value accesses after the run
/// (`Run::rest`).
#[derive(Clone, Debug)]
pub struct RestTask {
    /// The `Main` node of the call.
    pub main: NodeId,
    /// The task.
    pub task: weft_facts::TaskId,
    /// The places that the callee changes after the run.
    pub writes: Vec<PlaceId>,
    /// The places that the callee reads after the run.
    pub reads: Vec<PlaceId>,
}

/// The places that a callee accesses after it runs the value of `app` at
/// the call node `main` (`Applied::rest_writes`, `Applied::rest_reads`).
///
/// A value of the interface of the body: the places go to its part `runs`,
/// and the caller that gives the value checks them. A value that starts a
/// task in a scope of its maker: the task can run at that code of the callee
/// ([`rest_places`]). A task that the value joins ends before that code,
/// but not if the callee catches an abort of the value (a timeout stops it at
/// the `join`).
fn rest_tasks(em: &mut Em<'_>, main: NodeId, app: &transfer::Applied) {
    if let Some(r) = &app.run {
        let give = |place, write| crate::analysis::tasks::Inherited {
            param: r.param,
            capture: r.capture,
            place,
            write,
            rest: true,
            caught: app.rest_caught,
            over: false,
            later: false,
        };
        em.run_during
            .extend(app.rest_writes.iter().map(|&q| give(Some(q), true)));
        em.run_during
            .extend(app.rest_reads.iter().map(|&q| give(Some(q), false)));
        em.run_during.extend(app.later.iter().map(|&q| {
            let i = give(Some(q), true);
            crate::analysis::tasks::Inherited { later: true, ..i }
        }));
        if app.rest_caught {
            em.run_during.push(give(None, false));
        }
    }
    if app.rest_writes.is_empty() && app.rest_reads.is_empty() {
        return;
    }
    for &site in &app.summary.tasks {
        if app.summary.tasks_ended.contains(&site) && !app.rest_caught {
            continue;
        }
        if let Some(&task) = em.hx.task_ids.get(&weft_ir::SpawnId(site)) {
            em.hx.rest_tasks.push(RestTask {
                main,
                task,
                writes: app.rest_writes.clone(),
                reads: app.rest_reads.clone(),
            });
        }
    }
}

/// The function values that a callee gives to its run of the value of `app`
/// at the call node `main` (`Applied::given_reads`, hole hunt round 83).
///
/// A value of the interface of the body: its caller checks them
/// (`Handlers::given_up`). A value that runs its argument in a task of a
/// scope of its maker: the task has the places of the given value, and it
/// runs at the code of the callee after the run. If this code changes the
/// places (`Applied::given_race`), the frame of the callee stands for them.
fn given_places(em: &mut Em<'_>, main: NodeId, ret: Option<NodeId>, app: &transfer::Applied) {
    if !app.given_race && app.given_writes.is_empty() && app.given_reads.is_empty() {
        return;
    }
    if let Some(r) = &app.run {
        em.hx.given_up.push(crate::analysis::tasks::RawDuring {
            param: r.param,
            capture: r.capture,
            given_writes: app.given_writes.iter().copied().collect(),
            given_reads: app.given_reads.iter().copied().collect(),
            given_race: app.given_race,
            ..crate::analysis::tasks::RawDuring::default()
        });
        // This body can change the places after the call
        // (`let h = || g(|| print(n)); h(); n += 1`).
        if let Some(ret) = ret {
            em.hx.given_values.push(crate::analysis::tasks::GivenValue {
                task: None,
                writes: app.given_writes.clone(),
                reads: app.given_reads.clone(),
                main,
                ret,
            });
        }
    }
    let runs = app.summary.runs.iter().filter(|r| !r.capture);
    let sites: BTreeSet<u32> = runs.flat_map(|r| r.how.tasks.iter().copied()).collect();
    for site in sites {
        if app.summary.tasks_ended.contains(&site) && !app.rest_caught {
            continue;
        }
        let Some(&task) = em.hx.task_ids.get(&weft_ir::SpawnId(site)) else {
            continue;
        };
        em.facts
            .task_writes
            .extend(app.given_writes.iter().map(|&q| (task, q)));
        em.facts
            .task_reads
            .extend(app.given_reads.iter().map(|&q| (task, q)));
        let mut writes = app.rest_writes.clone();
        if app.given_race {
            let frame = em
                .facts
                .add_root("a local of the callee", weft_facts::RootKind::Local);
            em.facts.task_reads.push((task, frame));
            writes.push(frame);
        }
        em.hx.rest_tasks.push(RestTask {
            main,
            task,
            writes,
            reads: app.rest_reads.clone(),
        });
    }
}

/// The changes of a callee after it runs the value of `app` at the call node
/// `main`, against the references that the value keeps across a `multi`
/// operation (hole hunt round 25).
///
/// `fn step(f, p) { f(p); p.clear() }`: the first `resume` runs the code after
/// the run, and a later `resume` continues a copy of the frame of the value.
/// This frame has the old reference into `p`. The callee does not know the
/// value, so the caller that gives it compares the places: W0312 with the
/// root [`crate::roots::KEPT_COPY`]. The changes are the changes of the
/// callee itself (`Applied::later`), and those of each value of `apps` that
/// the callee runs again or later. For a value of the interface of the body
/// the places go to the part `runs` ([`rest_tasks`]).
///
/// # Errors
///
/// The errors of σ.
fn rest_copies(
    em: &mut Em<'_>,
    main: NodeId,
    app: &transfer::Applied,
    apps: &[transfer::Applied],
) -> R {
    use crate::analysis::apply;
    if app.run.is_some() {
        return Ok(());
    }
    let multi = |effect: &str| {
        em.tys
            .effects()
            .iter()
            .any(|e| e.identity == effect && e.ops.iter().any(|o| o.multi))
    };
    let kept: Vec<_> = app
        .summary
        .op_places
        .kept
        .iter()
        .filter(|(e, _)| multi(e))
        .map(|(_, q)| q.clone())
        .collect();
    if kept.is_empty() {
        return Ok(());
    }
    let mut changes: BTreeSet<PlaceId> = app.later.iter().copied().collect();
    for a in apps {
        if a.again && a.seq {
            changes.extend(a.muts.iter().map(|x| x.0));
            changes.extend(a.lends.iter().copied());
        }
    }
    let kept = apply::kept_places(&mut em.cx(), &app.sigma, &kept)?;
    for x in kept {
        for &m in &changes {
            if apply::may_invalidate(em.facts, m, x) {
                em.facts.call_arg.push((main, x, crate::roots::KEPT_COPY));
                em.facts.call_mut.push((main, m, crate::roots::KEPT_CHANGE));
            }
        }
    }
    Ok(())
}

/// The places that a callee changes while it holds a result of the value of
/// `app` (`Applied::over`).
///
/// A value of the interface of the body: the places go to its part `runs`,
/// and the caller that gives the value checks them. A value that the body
/// knows: a node of its own gets `call_arg` of what the value gives back and
/// `call_mut` of the places. W0312 then says that the callee keeps a reference
/// into a place that it changes. Only the value that the callee runs itself
/// counts: its result holds what the values inside it give back.
///
/// # Errors
///
/// The errors of σ.
fn held_over(em: &mut Em<'_>, main: NodeId, app: &transfer::Applied, at: Span) -> R {
    if app.over.is_empty() {
        return Ok(());
    }
    if let Some(r) = &app.run {
        em.run_during
            .extend(app.over.iter().map(|&q| crate::analysis::tasks::Inherited {
                param: r.param,
                capture: r.capture,
                place: Some(q),
                write: true,
                rest: true,
                caught: false,
                over: true,
                later: false,
            }));
        return Ok(());
    }
    // The run of a capture of a closure (`callee_param` is `None`): the closure
    // comes from another function, or it changes a place of an argument
    // (hole hunt round 31: `|| { let r = m(); u.clear(); print(r) }`).
    let root = app.callee_param.map_or(crate::roots::KEPT_COPY, |j| {
        crate::roots::fn_arg(j as usize)
    });
    let given = transfer::own_result(&mut em.cx(), app, app.over_apart)?;
    if given.is_empty() {
        return Ok(());
    }
    let callee = em
        .facts
        .nodes
        .get(main.index())
        .map_or_else(String::new, |n| n.label.clone());
    let x = em.facts.add_ir_node(at, callee, "held result", "");
    em.facts
        .call_arg
        .extend(given.into_iter().map(|p| (x, p, root)));
    em.facts
        .call_mut
        .extend(app.over.iter().map(|&q| (x, q, crate::roots::STORED)));
    Ok(())
}

/// The results that the closure of `app` holds across the values that it runs
/// (`Applied::held`, hole hunt round 30): the check of [`held_results_at`] for
/// a closure whose maker does not know the values.
///
/// A value of the interface of the body: the body holds the result too, with
/// each type that the value gives (`Roots::grets`).
fn held_runs(em: &mut Em<'_>, main: NodeId, app: &transfer::Applied, at: Span) {
    for h in &app.held {
        for (from, _, _, tys) in em.roots.grets().filter(|g| h.ups.contains(&g.0)) {
            for &ty in tys {
                em.hx.gret_up.push(crate::analysis::summary::HeldResult {
                    from,
                    ty,
                    across: h.across.clone(),
                    other: h.other || !h.changed.is_empty() || h.known,
                    threads: h.threads.clone(),
                });
            }
        }
        let callee = em
            .facts
            .nodes
            .get(main.index())
            .map_or_else(String::new, |n| n.label.clone());
        thread_change(em, (at, &callee), &h.given, &h.read);
        if h.given.is_empty() || (h.changed.is_empty() && !h.other) {
            continue;
        }
        let x = em.facts.add_ir_node(at, callee, "held result", "");
        if h.other {
            em.hx.gret_like.push((x, main));
        }
        em.facts
            .call_arg
            .extend(h.given.iter().map(|&p| (x, p, crate::roots::KEPT_COPY)));
        em.facts
            .call_mut
            .extend(h.changed.iter().map(|&q| (x, q, crate::roots::STORED)));
    }
}

/// Gives each call of `rests` the accesses of its callee that a task of a
/// function value can run with (`Run::rest`).
///
/// The facts of the component are whole. A callee that runs a value and then
/// changes a place, where the value started a task that accesses the place,
/// is a race: `fn f(w, g) { g(); w.push(1) }`. The call has one node for all
/// that the callee does, and the task starts after it. So the task also
/// starts on each edge into the node, and the node lends what the callee
/// changes and reads what it reads, but only in a root that the task
/// accesses in conflict: the order is lost at one node, and a callee that
/// does the same accesses before the run only is correct.
pub fn rest_places(facts: &mut weft_facts::FnFacts, rests: &[RestTask]) {
    for r in rests {
        let root = |q: PlaceId| facts.places.get(q.index()).map(|i| i.root);
        let of = |ps: &[(weft_facts::TaskId, PlaceId)]| -> std::collections::BTreeSet<_> {
            ps.iter()
                .filter(|(t, _)| *t == r.task)
                .filter_map(|&(_, q)| root(q))
                .collect()
        };
        let changed = of(&facts.task_writes);
        let mut all = of(&facts.task_reads);
        all.extend(changed.iter().copied());
        let hit = |ps: &[PlaceId], by: &std::collections::BTreeSet<_>| -> Vec<PlaceId> {
            ps.iter()
                .copied()
                .filter(|&q| root(q).is_some_and(|x| by.contains(&x)))
                .collect()
        };
        let writes = hit(&r.writes, &all);
        let reads = hit(&r.reads, &changed);
        if writes.is_empty() && reads.is_empty() {
            continue;
        }
        let before: Vec<NodeId> = facts
            .cfg_edge
            .iter()
            .filter(|&&(_, b)| b == r.main)
            .map(|&(a, _)| a)
            .collect();
        for n in before {
            if !facts.spawned_at.contains(&(r.task, n)) {
                facts.spawned_at.push((r.task, n));
            }
        }
        facts
            .lends_mut
            .extend(writes.into_iter().map(|q| (r.main, q)));
        facts
            .reads_at
            .extend(reads.into_iter().map(|q| (r.main, q)));
    }
}

/// True if a run of summary `s` can perform an operation other than
/// `Async`, or abort: a clause of a handler of a caller can run.
fn acts(s: &crate::analysis::Summary) -> bool {
    use crate::analysis::summary::Abort;
    s.performs.iter().any(|p| p.effect != ASYNC)
        || s.aborts
            .iter()
            .any(|a| !matches!(a, Abort::Perform(p) if p.effect == ASYNC))
}

/// The nodes with an edge into node `n` (`cfg_edge`).
fn preds(em: &Em<'_>, n: NodeId) -> Vec<NodeId> {
    em.facts
        .cfg_edge
        .iter()
        .filter(|&&(_, b)| b == n)
        .map(|&(a, _)| a)
        .collect()
}

/// The places that the values of each parameter of a callee (or capture of
/// a closure that the call runs, true) change and read where the call runs
/// them as plain code ([`call_tasks`]).
type PlainPlaces = std::collections::BTreeMap<(u32, bool), (Vec<PlaceId>, Vec<PlaceId>)>;

/// The values of the interface of the body that the values of a callee run.
///
/// The key is a parameter of the callee, or a capture of a closure that the
/// call runs (true). Its values are the parameters and the captures (true) of
/// the body that it runs, as plain code or as a task (`call_tasks`, plan
/// stage R0z Z9c-A, C1).
pub type IfaceValues = std::collections::BTreeMap<(u32, bool), Vec<(u32, bool)>>;

/// One value that a call runs as a task at four task nodes ([`call_tasks`]).
///
/// It has the parameter of the callee, how the callee runs it (`TaskHow`,
/// `Run::many`), the places that the callee changes and reads while the
/// task runs, and the values that apply there.
struct TaskSlot {
    /// The index of the slot: the task nodes `4 k` to `4 k + 3` of the call.
    pub k: usize,
    /// The parameter of the callee that the task runs, or the capture of the
    /// closure that the call runs (`key`).
    pub param: u32,
    /// The capture slot of the closure that the call runs (plan stage R0z
    /// Z9c-B, part 1): `param` is a capture of the closure, and `with` has
    /// captures of the closure. `None` for the slot of a parameter.
    pub key: Option<transfer::SlotKey>,
    /// The task is on another thread (a `fork` branch).
    pub thread: bool,
    /// Two tasks of the value can run at the same time.
    pub twice: bool,
    /// The two tasks get separate places (`transfer::TaskOf::apart`): the
    /// apps of the second one, with the places of the captures only.
    pub caps_only: Option<Vec<transfer::Applied>>,
    /// The callee can run the value more than once (`Run::many`).
    pub many: bool,
    /// `many`, and not only by the worst way of a function with no body
    /// (`transfer::TaskOf::own_many`).
    pub own_many: bool,
    /// The tasks of the callee can run the value more than once on one path
    /// (`Run::task_seq`).
    pub seq: bool,
    /// The callee only gives the value to code of a caller (`Run::via_only`;
    /// true for a slot of a function value, whose callee the node does not
    /// know).
    pub via_only: bool,
    /// The callee is code of a caller (`TaskHow::foreign`).
    pub foreign: bool,
    /// Each task of the value comes from code of the value itself
    /// (`Run::self_via`, issue #165).
    pub self_via: bool,
    /// The parameters whose values the callee runs while the task runs.
    pub with: std::collections::BTreeSet<(u32, bool)>,
    /// The places that the callee changes while the task runs.
    pub writes: Vec<PlaceId>,
    /// The places that the callee reads while the task runs.
    pub reads: Vec<PlaceId>,
    /// The effects whose operation the callee can perform while the task
    /// runs (`TaskHow::waits`).
    pub waits: std::collections::BTreeSet<crate::analysis::summary::Waited>,
    /// The values that the task runs.
    pub mine: Vec<transfer::Applied>,
    /// For a capture slot (`key`): the sources of the `once` values of the
    /// capture that the run of the closure moves at `Main`
    /// (`Applied::once`). A second run of the value uses them (W0502).
    pub once_caps: Vec<(BodyId, Place)>,
}

/// The values of the interface of the body that the values of each
/// parameter of the callee run, from the apps `apps` of a call (plan stage
/// R0z Z9c-A, C1): the parameter of each app of a value of the interface
/// (`Applied::callee_param`), and each parameter whose runs reach it
/// (`Applied::reach`).
fn iface_values(apps: &[transfer::Applied]) -> IfaceValues {
    let mut out = IfaceValues::new();
    for a in apps {
        let Some(r) = a.run.as_ref().filter(|r| !r.result) else {
            continue;
        };
        let params = a.callee_param.iter().chain(&a.reach).map(|&j| (j, false));
        // The captures of the closure of the call (plan stage R0z Z9c-B,
        // part 1).
        let caps = a
            .callee_capture
            .iter()
            .chain(&a.cap_reach)
            .map(|&k| (k, true));
        for j in params.chain(caps) {
            let e = out.entry(j).or_default();
            if !e.contains(&(r.param, r.capture)) {
                e.push((r.param, r.capture));
            }
        }
    }
    out
}

/// Gives `Em::inner_hows` how the code of a task, with the apps `apps`, runs
/// the values of the interface of the body in tasks of its own. With `maker`,
/// the task is a task of a scope of the maker of the closure body.
fn inner_hows(em: &mut Em<'_>, apps: &[transfer::Applied], maker: bool) {
    if apps.iter().all(|a| a.task_how.is_none()) {
        return;
    }
    let ifaces = iface_values(apps);
    for a in apps {
        if let Some(how) = &a.task_how {
            inner_how(em, a, (how, &[]), &ifaces, maker);
        }
    }
}

/// Gives `Em::inner_hows` how the callee of app `a` runs the value of the
/// interface of `a` (`how`, and the values `more` that run at the same time).
fn inner_how(
    em: &mut Em<'_>,
    a: &transfer::Applied,
    (how, more): (&transfer::TaskOf, &[(u32, bool)]),
    ifaces: &IfaceValues,
    maker: bool,
) {
    let Some(run) = a.run.as_ref().filter(|r| !r.result) else {
        return;
    };
    // The callee only gives the value to code of a caller: the worst way is
    // no task of the callee. The caller knows the code (`Run::via`).
    if how.foreign && !how.clause {
        return;
    }
    let me = (run.param, run.capture);
    let mut with: std::collections::BTreeSet<(u32, bool)> = how
        .with
        .iter()
        .filter_map(|j| ifaces.get(j))
        .flatten()
        .chain(more)
        .copied()
        .collect();
    // Two values of the callee can be one value of the interface.
    let same = with.remove(&me);
    em.inner_hows.push(crate::analysis::tasks::RawHow {
        param: run.param,
        capture: run.capture,
        thread: how.thread,
        twice: how.twice || same,
        apart: None,
        with,
        writes: how.writes.iter().copied().collect(),
        run_writes: std::collections::BTreeSet::new(),
        reads: how.reads.iter().copied().collect(),
        self_via: false,
        foreign: how.clause,
        maker,
        waits: std::collections::BTreeSet::new(),
    });
}

/// The tasks of the body of the sites `Applied::maker_tasks` of app `app`,
/// and the sites that are tasks of a scope of a maker of the body.
fn maker_sites(em: &Em<'_>, app: &transfer::Applied) -> (Vec<weft_facts::TaskId>, Vec<u32>) {
    let mut tasks = Vec::new();
    let mut sites = Vec::new();
    for &s in &app.maker_tasks {
        match em.hx.task_ids.get(&weft_ir::SpawnId(s)) {
            Some(&t) => tasks.push(t),
            None => sites.push(s),
        }
    }
    (tasks, sites)
}

/// The slots of a call of a function item with summary `sum` and σ `sigma`:
/// one for each entry of the part `runs` that the callee runs as a task
/// (`frames::task_runs`), with the values `apps` of that entry.
///
/// # Errors
///
/// The errors of σ.
fn item_slots(
    em: &mut Em<'_>,
    sum: &crate::analysis::Summary,
    sigma: &crate::analysis::apply::Sigma,
    (apps, caps_only): (&[transfer::Applied], &[transfer::Applied]),
) -> Result<Vec<TaskSlot>, AlphaError> {
    let mut out = Vec::new();
    for (k, (idx, run)) in super::frames::task_runs(sum).enumerate() {
        let mut writes = Vec::new();
        let mut reads = Vec::new();
        for ip in &run.how.writes {
            writes.extend(crate::analysis::apply::iplaces(&mut em.cx(), sigma, ip)?);
        }
        for ip in &run.how.reads {
            reads.extend(crate::analysis::apply::iplaces(&mut em.cx(), sigma, ip)?);
        }
        let mine: Vec<transfer::Applied> = apps
            .iter()
            .filter(|a| a.task_run == Some(idx))
            .cloned()
            .collect();
        // How the code of a caller that gets the value runs it (stage R0f).
        let code_twice = mine
            .iter()
            .any(|a| a.task_how.as_ref().is_some_and(|h| h.twice));
        out.push(TaskSlot {
            k,
            param: run.param,
            key: None,
            thread: run.how.thread,
            twice: run.how.twice || code_twice,
            caps_only: (!mine.is_empty()
                && mine
                    .iter()
                    .all(|a| a.task_how.as_ref().is_some_and(|h| h.apart)))
            .then(|| {
                caps_only
                    .iter()
                    .filter(|a| a.task_run == Some(idx))
                    .cloned()
                    .collect()
            }),
            many: run.many,
            own_many: mine
                .iter()
                .any(|a| a.task_how.as_ref().is_some_and(|h| h.own_many)),
            seq: run.task_seq,
            via_only: run.via_only,
            foreign: run.how.foreign,
            self_via: run.self_via,
            with: run.how.with.clone(),
            writes,
            reads,
            waits: run.how.waits.clone(),
            mine,
            once_caps: Vec::new(),
        });
    }
    value_waits(&mut out, apps);
    Ok(out)
}

/// Adds to `TaskSlot::waits` the effects of the values that the callee runs
/// while the task runs (`TaskSlot::with`): such a value of `apps` can
/// perform an operation of a handler around the call.
fn value_waits(slots: &mut [TaskSlot], apps: &[transfer::Applied]) {
    for slot in slots.iter_mut().filter(|x| !x.with.is_empty()) {
        for a in apps {
            let params = a.callee_param.iter().chain(&a.reach).map(|&j| (j, false));
            let caps = a.callee_capture.iter().chain(&a.cap_reach);
            if params
                .chain(caps.map(|&k| (k, true)))
                .any(|j| slot.with.contains(&j))
            {
                let effects = a.summary.performs.iter().map(|x| (x.effect.clone(), None));
                slot.waits.extend(effects);
            }
        }
    }
}

/// The slots of a call of a function value (stage R0f): the values `apps`
/// that a value of the callee runs as a task (`Applied::task_run`), by the
/// argument that gives them (`Applied::callee_param`), with the join of how
/// each value of the callee runs it (`Applied::task_how`). The slot of an
/// argument is its place in `frames::value_task_args` (`slots`). `None` if
/// a value has no such argument.
fn value_slots(apps: &[transfer::Applied], slots: &[u32]) -> Option<Vec<TaskSlot>> {
    let mut out: Vec<TaskSlot> = Vec::new();
    for a in apps.iter().filter(|a| a.task_run.is_some()) {
        let param = a.callee_param?;
        let how = a.task_how.as_ref()?;
        let k = slots.iter().position(|&j| j == param)?;
        let i = if let Some(i) = out.iter().position(|x| x.param == param) {
            i
        } else {
            out.push(TaskSlot {
                k,
                param,
                key: None,
                thread: false,
                twice: false,
                caps_only: None,
                many: false,
                own_many: false,
                seq: false,
                via_only: true,
                foreign: false,
                self_via: false,
                with: std::collections::BTreeSet::new(),
                writes: Vec::new(),
                reads: Vec::new(),
                waits: std::collections::BTreeSet::new(),
                mine: Vec::new(),
                once_caps: Vec::new(),
            });
            out.len() - 1
        };
        let x = out.get_mut(i)?;
        x.thread |= how.thread;
        x.twice |= how.twice;
        x.many |= how.many;
        x.own_many |= how.own_many;
        x.seq |= how.seq;
        x.foreign |= how.foreign;
        x.with.extend(how.with.iter().copied());
        x.waits.extend(how.waits.iter().cloned());
        x.writes.extend(how.writes.iter().copied());
        x.reads.extend(how.reads.iter().copied());
        x.mine.push(a.clone());
    }
    for x in &mut out {
        x.writes.sort();
        x.writes.dedup();
        x.reads.sort();
        x.reads.dedup();
    }
    value_waits(&mut out, apps);
    out.sort_by_key(|x| x.k);
    Some(out)
}

/// The capture slots of a call of a function value (plan stage R0z Z9c-B,
/// part 1): one for each key of `keys` (`transfer::ValueOut::late`), at the
/// late slot nodes of the call (`Em::late_nodes`, in the order of
/// `Handlers::late_slots`), with the values `apps` that the closure runs as
/// a task through the capture (`Applied::callee_capture`) and the join of
/// how it runs them, as [`value_slots`] does for an argument. `None` if the
/// analysis did not note a key at the node, or the node has no late nodes
/// for it.
fn capture_slots(
    em: &Em<'_>,
    block: weft_ir::BlockId,
    keys: &[transfer::SlotKey],
    apps: &[transfer::Applied],
) -> Option<Vec<TaskSlot>> {
    let have = em.hx.late_slots.get(&(em.body, block))?;
    if em.late_nodes.len() != have.len().saturating_mul(super::frames::TASK_NODES) {
        return None;
    }
    let mut out = Vec::new();
    for key in keys {
        let k = have.iter().position(|x| x == key)?;
        let transfer::SlotKey::Capture { closure, capture } = *key else {
            return None;
        };
        let mut slot = TaskSlot {
            k,
            param: capture,
            key: Some(*key),
            thread: false,
            twice: false,
            caps_only: None,
            many: false,
            own_many: false,
            seq: false,
            via_only: false,
            foreign: false,
            self_via: false,
            with: std::collections::BTreeSet::new(),
            writes: Vec::new(),
            reads: Vec::new(),
            waits: std::collections::BTreeSet::new(),
            mine: Vec::new(),
            once_caps: Vec::new(),
        };
        for a in apps
            .iter()
            .filter(|a| a.task_run.is_some() && a.callee_capture == Some(capture))
        {
            let how = a.task_how.as_ref()?;
            slot.thread |= how.thread;
            slot.twice |= how.twice;
            slot.many |= how.many;
            slot.own_many |= how.own_many;
            slot.seq |= how.seq;
            slot.foreign |= how.foreign;
            slot.with.extend(how.with.iter().copied());
            slot.waits.extend(how.waits.iter().cloned());
            slot.writes.extend(how.writes.iter().copied());
            slot.reads.extend(how.reads.iter().copied());
            slot.mine.push(a.clone());
        }
        if slot.mine.is_empty() {
            return None;
        }
        slot.writes.sort();
        slot.writes.dedup();
        slot.reads.sort();
        slot.reads.dedup();
        // The `once` values of the capture: the run of the closure moves
        // them at `Main` (`transfer::apply_value`, `Applied::once`).
        let src = em.p.closures.get(closure.index()).and_then(|d| {
            d.captures
                .get(capture as usize)
                .map(|c| (d.maker, c.source.clone()))
        });
        if let Some(src) = src {
            let moved = apps.iter().any(|a| {
                a.closure == Some(closure) && a.task_run.is_none() && a.once.contains(&src)
            });
            if moved {
                slot.once_caps.push(src);
            }
        }
        out.push(slot);
    }
    value_waits(&mut out, apps);
    out.sort_by_key(|x| x.k);
    Some(out)
}

/// The nested slots of a call of a function item (plan stage R0z Z9c-C,
/// part 2): one for each key of `keys` (`transfer::CallOut::late`), at the
/// late slot nodes of the call (`Em::late_nodes`, in the order of
/// `Handlers::late_slots`), with the apps `apps` of the key
/// (`Applied::nested`) and how the closure of the key runs them
/// (`Applied::task_how`). `None` if the analysis did not note a key at the
/// node, or the node has no late nodes for it, or a key has no app.
fn nested_slots(
    em: &Em<'_>,
    block: weft_ir::BlockId,
    keys: &[transfer::SlotKey],
    apps: &[transfer::Applied],
) -> Option<Vec<TaskSlot>> {
    let have = em.hx.late_slots.get(&(em.body, block))?;
    if em.late_nodes.len() != have.len().saturating_mul(super::frames::TASK_NODES) {
        return None;
    }
    let mut out = Vec::new();
    for key in keys {
        let k = have.iter().position(|x| x == key)?;
        let mine: Vec<transfer::Applied> = apps
            .iter()
            .filter(|a| a.nested == Some(*key))
            .cloned()
            .collect();
        let first = mine.first()?;
        let how = first.task_how.clone()?;
        // A value that the run node knows has no entry of the part `runs`
        // (plan stage R0z Z9d, part 3): no parameter of the callee names it.
        let param = first.run.as_ref().map_or(u32::MAX, |x| x.param);
        out.push(TaskSlot {
            k,
            param,
            key: Some(*key),
            thread: how.thread,
            twice: how.twice,
            caps_only: None,
            many: how.many,
            own_many: how.own_many,
            seq: how.seq,
            via_only: false,
            foreign: how.foreign,
            self_via: false,
            with: std::collections::BTreeSet::new(),
            writes: how.writes,
            reads: how.reads,
            waits: how.waits,
            mine,
            once_caps: Vec::new(),
        });
    }
    out.sort_by_key(|x| x.k);
    Some(out)
}

/// The frame root of the callee of an item call that its tasks share
/// (issue #159, [`call_tasks`]): only if the call runs no code of a
/// caller (but a stand-in, `Applied::stand_in`: the values that it stands
/// for apply too). Code of a caller changes each place that it gets in the
/// worst way, also a place of the frame that only the environment of a
/// value reaches. A caller that knows the code checks the frame.
fn shared_frame(out: &transfer::CallOut) -> Option<PlaceId> {
    out.sigma
        .frame
        .filter(|_| out.apps.iter().all(|a| !a.code || a.stand_in))
}

/// The function values that a callee runs as tasks, at the task nodes
/// of a call (`docs/ir.md` 6.7, plan stage F19; OR7, V126, V127, V132).
///
/// For each slot of `slots` (an entry of the part `runs` of the summary of
/// an item that runs as a task, or a value that a function value runs as a
/// task, stage R0f), four [`super::nodes::Phase::Task`] nodes (`Em::task_nodes`):
///
/// - the start: a task of the call (`fork_task` for a `fork` branch of the
///   callee) starts there (`spawned_at`), and the values of the argument
///   (`apps`) apply there; their changes and reads are the footprint of
///   the task (`task_writes`, `task_reads`), with `captures`,
///   `mut_through` and `kept` of the closures of the argument, and
///   `opaque` for code of a caller and a callee that pins;
/// - the second start, if the callee can run two tasks of the value at the
///   same time (`twice`): the task starts again, and the node changes and
///   reads the footprint of the task. If the two tasks get separate places
///   (`caps_only`), the node has the footprint of a run with no argument, a
///   task of its own stands for that run from the third node to the end, and
///   the places of the callee itself are at the end;
/// - the code that runs at the same time: the node changes (`lends_mut`)
///   and reads the places of each value that the callee runs while the
///   task runs (`with`: a task of the call, or a value that runs as plain
///   code, `plain`), and the places of the callee itself (`TaskHow::writes`,
///   `TaskHow::reads`);
/// - the end (`joined_at`).
///
/// `frame` is the frame root of the callee of a call of an item that the
/// tasks of the call share ([`shared_frame`], issue #159).
///
/// The values of the interface of the body that these values of `with` run
/// (`ifaces`) go to `Em::task_with`: the how of the value of the task in the
/// summary of the body gets them (plan stage R0z Z9c-A, C1).
///
/// # Errors
///
/// The errors of α.
#[allow(clippy::too_many_arguments)]
fn call_tasks(
    em: &mut Em<'_>,
    nodes: &CallNodes,
    st: &State,
    block: weft_ir::BlockId,
    slots: Vec<TaskSlot>,
    args: &[Operand],
    (plain, ifaces): (&PlainPlaces, &IfaceValues),
    (spans, at, origin, callee): (&[Span], Span, weft_ir::Span, &str),
    frame: Option<PlaceId>,
) -> R {
    let task_nodes = std::mem::take(&mut em.task_nodes);
    let body = em.body;
    let mut places = plain.clone();
    let mut started = Vec::new();
    // The places of each value that only runs of values of the interface of
    // the body lend.
    let mut lent: BTreeMap<(u32, bool), Vec<PlaceId>> = BTreeMap::new();
    for slot in slots {
        // A value that the run node runs as plain code (`transfer::via_plain`)
        // has no values in the slot: no task, and its plain places stay in
        // `places` for the `with` of the other slots (stage R0f fix, B2).
        if slot.mine.is_empty() {
            continue;
        }
        let base = slot.k.saturating_mul(super::frames::TASK_NODES);
        let get = |o: usize| task_nodes.get(base.saturating_add(o)).copied();
        let (Some(s), Some(d), Some(x), Some(e)) = (get(0), get(1), get(2), get(3)) else {
            continue;
        };
        for n in [s, d, x, e] {
            em.holders.before(n, st, em.facts);
        }
        let kind = if slot.thread {
            weft_facts::TaskKind::Fork
        } else {
            weft_facts::TaskKind::Spawn
        };
        let cap = slot.key.is_some();
        let span_of = if cap {
            at
        } else {
            spans.get(slot.param as usize).copied().unwrap_or(at)
        };
        let t = em.facts.add_task(kind, span_of);
        // Review round 1 of plan stage R0z Z9a (B1): the callee can run the
        // value more than once in one task, one run after the other
        // (`Run::many`). The runs happen at the start node and again at the
        // second start node, as `Main` and `Ret` of a call, so the effects of
        // the first run reach the second one (W0301 of a reference that the
        // first run ends). The task then starts at the second start node,
        // after both runs; with `twice` it starts at both nodes (below).
        // A foreign run (the worst way of code of a caller) is `many` by its
        // `many` alone; such code runs the value again only if the node
        // knows that it does (`Applied::via_twice`), as for W0502 below.
        // Review round 2: only a run again on one path (`Run::seq`); a run on
        // each of more than one exclusive path is one run (`if c { spawn(f) }
        // else { f() }`). The count of `via_twice` adds the runs of each
        // entry of `via` and of the other runs of the value, also on
        // exclusive paths, so it counts only for a value that the callee only
        // gives to code of a caller, or that it runs again on one path
        // (`if c { spawn(f) } else { g(f) }` runs `f` one time).
        let via_twice = slot.mine.iter().any(|a| a.via_twice);
        let seq =
            (slot.many && slot.seq && !slot.foreign) || (via_twice && (slot.via_only || slot.seq));
        let first_start = if seq && !slot.twice { d } else { s };
        em.facts.spawned_at.push((t, first_start));
        // Code of a caller gets the value: it can run it as a task of a scope
        // of its maker, after the call (hole hunt round 83).
        if let Some(ret) = nodes.ret.filter(|_| slot.foreign || slot.via_only) {
            em.hx.given_values.push(crate::analysis::tasks::GivenValue {
                task: Some(t),
                writes: Vec::new(),
                reads: Vec::new(),
                main: nodes.main,
                ret,
            });
        }
        // The task can run while the call waits at an operation (follow-up
        // F19.5): a clause of a local handler, a handler of a caller.
        if em.in_task.is_none() {
            em.waits.starts.push((nodes.main, t, true));
            let slots = slot.waits.iter().map(|e| (nodes.main, t, e.clone()));
            em.waits.slots.extend(slots);
        }
        // Code of a local handler at the node runs at `Main` while the task
        // can run (a clause of an operation of a value that the callee runs
        // with the task): the task starts on each edge into `Main` too
        // (follow-up F19.4).
        if nodes.local_code {
            for p in preds(em, nodes.main) {
                if !em.facts.spawned_at.contains(&(t, p)) {
                    em.facts.spawned_at.push((t, p));
                }
            }
        }
        let mine = &slot.mine;
        // A clause of the callee runs the value as a task: the summary of
        // the body says so too.
        for a in mine {
            if let Some(how) = a.task_how.as_ref().filter(|h| h.clause) {
                inner_how(em, a, (how, &[]), ifaces, false);
            }
        }
        let bad = task_w0314(em, mine, origin, (Some(callee), slot.foreign));
        let moves = em.facts.moved_at.len();
        let run_mark = em.run_lends.len();
        let marks = (
            em.facts.mutates_at.len(),
            em.facts.lends_mut.len(),
            em.facts.reads_at.len(),
        );
        let at_s = CallNodes {
            main: s,
            ret: seq.then_some(d),
            frame_end: nodes.frame_end,
            aborts: nodes.aborts.clone(),
            may_abort: false,
            values: Vec::new(),
            local_code: !seq,
        };
        em.in_task = Some((t, slot.thread));
        em.in_task_self = slot.self_via;
        let frames = emit_apps(em, &at_s, st, block, &[], mine, at, &[], &[]);
        em.in_task = None;
        em.in_task_self = false;
        let frames = frames?;
        end_frames(em, &at_s, &frames);
        // A `once` value that the callee runs as a task more than once: two
        // tasks at the same time (two spawns, a spawn in a loop,
        // `TaskHow::twice`), or one task after the other (`Run::many` of a
        // body that the callee has; a foreign run is `many` in the worst
        // way, so its `many` does not count here). The first start moves it, and the
        // second start uses it (W0502; hole O2 of the review of R0e). A
        // value that the callee only gives to code of a caller runs as many
        // times as that code runs it (`Applied::via_twice`, stage R0e fix 3,
        // H19): the worst way, or the count of the code that the node knows.
        // Only the value of the parameter itself: a value that it runs gets
        // its runs from the summary of the value.
        let own = if cap {
            None
        } else {
            args.get(slot.param as usize)
        };
        // A `once` value of a capture that the closure runs more than once:
        // the run of the closure moves it at `Main`, and the second start
        // uses it (plan stage R0z Z9c-B, part 1).
        if slot.twice || slot.own_many || (slot.many && !slot.foreign) {
            for (mb, src) in &slot.once_caps {
                if let Some(v) = em.base_var(*mb, src)? {
                    em.facts.uses.push((v, d));
                }
            }
        }
        for app in mine {
            if slot.twice || slot.own_many || (slot.many && !slot.foreign) || app.via_twice {
                for (mb, op) in app
                    .once_args
                    .iter()
                    .filter(|(mb, op)| *mb == body && Some(op) == own)
                {
                    for v in once_vars(em, st, *mb, op)? {
                        em.facts.moved_at.push((v, s));
                        em.facts.uses.push((v, d));
                    }
                }
            }
        }
        // The frame of the callee of the call (issue #159:
        // `fn y(.., h: fn(fn())) { let s = [u]; let r = &s; h(|| f(r)) }`)
        // is no frame of the task: the tasks of the call share it, as they
        // share a place of the body. Each other frame is of a callee that
        // the task runs: the task has its own. As for `shared_frame`, a
        // task that runs code of a caller does not share it.
        let call_frame = frame
            .filter(|_| mine.iter().all(|a| !a.code || a.stand_in))
            .and_then(|r| em.facts.places.get(r.index()).map(|i| i.root));
        let roots = &*em.roots;
        let shared = |q: PlaceId| {
            em.facts
                .places
                .get(q.index())
                .is_none_or(|i| match roots.role(i.root) {
                    Some(super::alpha::Role::Caller) => false,
                    Some(super::alpha::Role::Frame(_)) => Some(i.root) == call_frame,
                    _ => true,
                })
        };
        let (writes, reads) = places_since(em.facts, marks, shared);
        let only = run_only(em, (marks.0, marks.1), run_mark, &writes);
        em.run_writes.extend(only.iter().map(|&q| (t, q)));
        lent.insert((slot.param, cap), only);
        em.facts.task_writes.extend(writes.iter().map(|&q| (t, q)));
        em.facts.task_reads.extend(reads.iter().map(|&q| (t, q)));
        // An abort of the callee can come after the run of the task: its
        // edge leaves from `Main`.
        changes_before_abort(em, &nodes.aborts, &[s, d], (marks.0, moves));
        // The callee can run other values between two runs of this value: a
        // reference that the first run keeps is invalid at the next run if
        // they change its place (W0301, hole hunt round 26).
        let between: BTreeSet<PlaceId> = mine
            .iter()
            .flat_map(|a| a.between.iter().copied())
            .collect();
        if !between.is_empty() {
            if seq || slot.twice {
                em.facts.mutates_at.extend(between.iter().map(|&q| (s, q)));
            }
            if plain.contains_key(&(slot.param, cap)) {
                let main = nodes.main;
                em.facts
                    .mutates_at
                    .extend(between.iter().map(|&q| (main, q)));
            }
        }
        // The references that this value stores come into their places at
        // `Ret`, after each task. So the changes of the values that run after it
        // come there too (W0301, hole hunt round 28).
        if let Some(ret) = nodes.ret {
            let behind: BTreeSet<PlaceId> = mine
                .iter()
                .filter(|a| !a.stores.is_empty() || !a.rebinds.is_empty())
                .flat_map(|a| a.behind.iter().copied())
                .collect();
            em.facts
                .mutates_at
                .extend(behind.into_iter().map(|q| (ret, q)));
        }
        // The second run gets other places than the first one (ADR 0029,
        // stage F4): the second start node has only the places that the
        // value reaches through its captures.
        let again = if let Some(more) = slot.caps_only.as_ref().filter(|_| slot.twice) {
            let at_d = CallNodes {
                main: d,
                ret: None,
                frame_end: nodes.frame_end,
                aborts: nodes.aborts.clone(),
                may_abort: false,
                values: Vec::new(),
                local_code: true,
            };
            let t2 = em.facts.add_task(kind, span_of);
            let marks = (
                em.facts.mutates_at.len(),
                em.facts.lends_mut.len(),
                em.facts.reads_at.len(),
            );
            em.in_task = Some((t2, slot.thread));
            let frames = emit_apps(em, &at_d, st, block, &[], more, at, &[], &[]);
            em.in_task = None;
            let frames = frames?;
            end_frames(em, &at_d, &frames);
            let (w, r) = places_since(em.facts, marks, |q| {
                writes.contains(&q) || reads.contains(&q)
            });
            em.facts.task_writes.extend(w.iter().map(|&q| (t2, q)));
            em.facts.task_reads.extend(r.iter().map(|&q| (t2, q)));
            em.second.insert(t2, t);
            Some(t2)
        } else {
            None
        };
        let fns = match (slot.key, args.get(slot.param as usize)) {
            // The values of a capture of the closure of the call (plan stage
            // R0z Z9c-B, part 1).
            (Some(transfer::SlotKey::Capture { closure, capture }), _) => {
                let src = em.p.closures.get(closure.index()).and_then(|d| {
                    d.captures
                        .get(capture as usize)
                        .map(|c| (d.maker, c.source.clone()))
                });
                match src {
                    Some((mb, q)) => {
                        transfer::operand(&mut em.cx(), mb, st, &Operand::Copy(q))?
                            .flat()
                            .fns
                    }
                    None => std::collections::BTreeSet::new(),
                }
            }
            // The value of a nested slot that the run node knows (plan stage
            // R0z Z9d, part 3): the closure of its app (no capture slot of a
            // value of the interface has one).
            (Some(transfer::SlotKey::Nested { .. }), _) => mine
                .first()
                .and_then(|a| a.closure)
                .map(FnVal::Closure)
                .into_iter()
                .collect(),
            // The values behind a reference argument too: the callee can run
            // `fs[0]` of a parameter `fs: &Vec<fn()>` as a task.
            (None, Some(op @ (Operand::Copy(_) | Operand::Move(_)))) => held_fns(em, body, st, op)?,
            _ => std::collections::BTreeSet::new(),
        };
        // A clause that the task runs runs on another task (stage R0c).
        if bad {
            w0314_bodies(em, &fns);
        }
        let keeps = task_captures(em, (st, block, s), t, &fns, &writes)?;
        let code = mine.iter().any(|a| a.code);
        let pins = keeps || mine.iter().any(|a| a.summary.pins);
        if code || pins {
            em.facts.opaque.push(t);
        }
        if code && !pins {
            em.code_opaque.push(t);
        }
        places.insert((slot.param, cap), (writes.clone(), reads.clone()));
        started.push((
            ((slot.twice, again), slot.with, slot.writes, slot.reads),
            t,
            (d, x, e),
            writes,
            reads,
        ));
    }
    for (((twice, again), with, how_writes, how_reads), t, (d, x, e), writes, reads) in started {
        // The values of the interface that the callee runs while the task
        // runs (`with`) run outside the window of the task: at `Ret`, or at
        // the task nodes of another slot. The how of the value of the task
        // gets them (plan stage R0z Z9c-A, C1; `analysis::tasks::add_with`).
        for &j in &with {
            for &(q, c) in ifaces.get(&j).into_iter().flatten() {
                em.task_with.push((t, q, c));
                // A value that the callee runs as plain code runs while the
                // task accesses its places (`Run::during`).
                for (ps, write) in [(&writes, true), (&reads, false)] {
                    em.run_during
                        .extend(ps.iter().map(|&p| crate::analysis::tasks::Inherited {
                            param: q,
                            capture: c,
                            place: Some(p),
                            write,
                            rest: false,
                            caught: false,
                            over: false,
                            later: false,
                        }));
                }
            }
        }
        if twice && again.is_none() {
            em.facts.spawned_at.push((t, d));
            em.facts.lends_mut.extend(writes.iter().map(|&q| (d, q)));
            em.facts
                .reads_at
                .extend(writes.iter().chain(&reads).map(|&q| (d, q)));
        }
        for &j in &with {
            if let Some((w, r)) = places.get(&j) {
                em.facts.lends_mut.extend(w.iter().map(|&q| (x, q)));
                let only = lent.get(&j).into_iter().flatten();
                em.copy_lends.extend(only.map(|&q| (x, q)));
                em.facts.reads_at.extend(w.iter().chain(r).map(|&q| (x, q)));
            }
        }
        // The body of the callee compares its own places with the places
        // that a run of the value gets. With `caps_only`, that check is
        // enough for them (`transfer::apart_apps`), so the task of the
        // second run, with the places of the captures, is alone at the end
        // node.
        let own = if let Some(t2) = again {
            em.facts.joined_at.push((t, x));
            em.facts.spawned_at.push((t2, x));
            em.facts.joined_at.push((t2, e));
            e
        } else {
            em.facts.joined_at.push((t, e));
            x
        };
        for &q in &how_writes {
            em.facts.lends_mut.push((own, q));
            em.facts.reads_at.push((own, q));
        }
        for &q in &how_reads {
            em.facts.reads_at.push((own, q));
        }
    }
    Ok(())
}

/// The facts of a call of `sim.run` at its nodes `nodes` (`docs/ir.md`
/// 5.30, plan stage F19): `sim_run_at(Main)` (W0802 in a library); a root
/// handler of the simulation for each standard effect (`handler`,
/// `sim_root`); the block runs with these handlers, so no standard effect
/// of the block leaves the call (`escapes_at`).
fn sim_run(em: &mut Em<'_>, nodes: &CallNodes, at: Span) {
    em.facts.sim_run_at.push(nodes.main);
    for e in crate::effects::STD_EFFECTS {
        em.facts.handlers.push(weft_facts::HandlerInfo {
            rec: weft_facts::THandler {
                effect: e.to_string(),
                sim_root: true,
            },
            span: at,
        });
    }
    let here = |x: NodeId| x == nodes.main || Some(x) == nodes.ret;
    em.facts
        .escapes_at
        .retain(|(x, e)| !(here(*x) && crate::effects::is_std(e)));
}

/// A `Call` of a function value (stage F11): its nodes `Main`, `Ret` and
/// `FrameEnd`, with the summary of each value that the callee can be
/// (`crate::analysis::transfer::value_out`, `docs/ir.md` 6.7).
///
/// - `Main`: the callee and the arguments; a callee that holds a `once`
///   value moves (`props.once`: also a copy of the local moves it, W0502);
///   the parts of each summary that act at the call
///   (`crate::analysis::apply::main`); the variable of each `Kept` and
///   `ByRef` capture that the closure uses (part `uses`, RR7), and the move
///   of each `once` value that the closure runs through a capture.
/// - `Ret`: the result binds to `dest`; the values that the closure puts
///   into places of the caller (a weak definition); the new value of each
///   capture that it rebinds on each path (part `rebinds`, F3-11); a second
///   run of a capture that the closure runs more than once.
/// - `FrameEnd`: the callee frame root ends.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a value that the analysis does not
/// know (stage F12), and the errors of α.
#[allow(clippy::too_many_arguments)]
fn call_value(
    em: &mut Em<'_>,
    nodes: &CallNodes,
    st: &State,
    block: weft_ir::BlockId,
    callee: &Operand,
    args: &[Operand],
    dest: &Place,
    origin: weft_ir::Span,
) -> R {
    let body = em.body;
    let out = transfer::value_out(&mut em.cx(), body, block, st, callee, args, dest)?;
    // The parameter types of the function type of the callee (W0705).
    let fn_params = match callee {
        Operand::Copy(q) | Operand::Move(q) => em
            .place_ty(q)
            .and_then(|t| match em.tys.try_get(t) {
                Some(weft_ir::Ty::Fn(f)) => Some(f.params.clone()),
                _ => None,
            })
            .unwrap_or_default(),
        Operand::Const(_) => Vec::new(),
    };
    // One `once` closure in two arguments, as for a function item (hole hunt
    // round 30: `let t = both; t(c, c)`).
    dup_moves(em, st, &args.iter().collect::<Vec<_>>(), span(origin))?;
    let ret = out.ret.clone();
    value_run(
        em,
        nodes,
        st,
        block,
        (&out, &ret),
        Some(callee),
        &fn_params,
        (args, dest, origin),
    )
}

/// The runs of the function values that the clauses of the local handlers
/// of the call of block `block` give back to the callee with `resume`
/// (stage R0h, D3 form F).
///
/// `clause::call_clauses` keeps them in `Handlers::given_back`. The callee runs each one as code of a caller
/// runs a value that it gets (`transfer::given_back_apps`): at `Main` and at
/// `Ret`, on some paths only, with the places that the call gives. No such
/// value can race (the analysis refuses one), so the runs have no task
/// nodes.
///
/// # Errors
///
/// The errors of α.
pub fn given_back_runs(
    em: &mut Em<'_>,
    nodes: &CallNodes,
    st: &State,
    block: weft_ir::BlockId,
    origin: weft_ir::Span,
) -> R {
    let body = em.body;
    let Some((fns, refs)) = em.hx.given_back.get(&(body, block)).cloned() else {
        return Ok(());
    };
    let Some(t) =
        em.p.body(body)
            .and_then(|b| b.blocks.get(block.index()))
            .map(|b| b.term.kind.clone())
    else {
        return Ok(());
    };
    let gv = crate::analysis::clause::given(&mut em.cx(), body, block, st, &t)?;
    let multi = transfer::callee_multi(&em.cx(), &t);
    let inst = transfer::run_inst(body, block);
    em.hx.given_refs.insert(inst, refs);
    let apps = transfer::given_back_apps(&mut em.cx(), (body, block), st, &fns, &gv.places, multi)?;
    let at = span(origin);
    let tasks = std::mem::take(&mut em.task_nodes);
    let frames = emit_apps(em, nodes, st, block, &[], &apps, at, &[], &[]);
    em.task_nodes = tasks;
    let frames = frames?;
    if let Some(r) = nodes.ret {
        apps_at_ret(
            em,
            (nodes.main, r, nodes.frame_end.unwrap_or(r)),
            st,
            &apps,
            at,
        )?;
    }
    end_frames(em, nodes, &frames);
    Ok(())
}

/// The facts of a run node of a function value (`call_value`), or of the
/// code of a clause of a handler of a caller that runs the function values
/// of the arguments of a perform (stage R0h, `callee` is `None`): the
/// summaries `out` of the values, the result `ret`, the parameter types
/// `fn_params` of the function type.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a value that runs a value of its
/// arguments as a task where the node has no task nodes, and the errors of
/// α.
#[allow(clippy::too_many_arguments, clippy::too_many_lines)]
fn value_run(
    em: &mut Em<'_>,
    nodes: &CallNodes,
    st: &State,
    block: weft_ir::BlockId,
    (out, ret): (&transfer::ValueOut, &Tree),
    callee: Option<&Operand>,
    fn_params: &[TyId],
    (args, dest, origin): (&[Operand], &Place, weft_ir::Span),
) -> R {
    let body = em.body;
    // A function value whose code runs a value of its arguments as a task:
    // the values apply at the task nodes of the call, one slot for each
    // argument that can hold a function value (stage R0f). With no task
    // nodes, or a value of no such argument, the old pipeline checks the
    // program (plan stage F19).
    let late = if out.late.is_empty() || callee.is_none() {
        None
    } else {
        capture_slots(em, block, &out.late, &out.apps)
    };
    let slots = if let Some(s) = late {
        // The capture slots run at the late slot nodes of the call (plan
        // stage R0z Z9c-B, part 1); the node has no argument slot
        // (`transfer::capture_slots`, R-VARG).
        em.task_nodes = std::mem::take(&mut em.late_nodes);
        Some(s)
    } else if out.apps.iter().any(|a| a.task_run.is_some()) {
        let ks = super::frames::value_task_args(em.p, &*em.tys, body, args);
        match value_slots(&out.apps, &ks) {
            Some(s) if !em.task_nodes.is_empty() => Some(s),
            // Plan stage R0j: with no task nodes for the value, the run is
            // a plain run of the call, and the program is in scope only if
            // the `ir` pipeline rejects it.
            _ => {
                pending(crate::irbuild::scope::Group::C, VALUE_TASKS);
                em.task_nodes.clear();
                None
            }
        }
    } else {
        // No value runs as a task: the call is a call with no task nodes.
        em.task_nodes.clear();
        None
    };
    let main = nodes.main;
    let at = span(origin);
    if let Some(callee) = callee {
        operand_moves(em, main, st, callee, false, true)?;
        if let (Operand::Copy(q) | Operand::Move(q), true) = (callee, out.once) {
            if let Some(v) = em.base_var(body, q)? {
                em.facts.moved_at.push((v, main));
            }
        }
    }
    let mut spans = Vec::new();
    let mut bases = Vec::new();
    for op in args {
        operand_moves(em, main, st, op, false, true)?;
        // The callee can read through the argument (hole H3).
        let v = transfer::operand(&mut em.cx(), body, st, op)?;
        let refs = named_refs(em, v.flat().refs);
        deep_uses(em, main, st, op, &refs)?;
        spans.push(operand_span(em, op, at));
        bases.push(match op {
            Operand::Copy(q) | Operand::Move(q) => em.alpha(st, q)?.places,
            Operand::Const(_) => Vec::new(),
        });
    }
    let frames = match slots {
        Some(slots) => {
            let mut frames = Vec::new();
            let mut plain = PlainPlaces::new();
            let ifaces = iface_values(&out.apps);
            em.ifaces = Some(ifaces.clone());
            for app in out.apps.iter().filter(|a| a.task_run.is_none()) {
                let marks = (
                    em.facts.mutates_at.len(),
                    em.facts.lends_mut.len(),
                    em.facts.reads_at.len(),
                );
                let one = std::slice::from_ref(app);
                frames.extend(emit_apps(
                    em, nodes, st, block, args, one, at, &spans, &bases,
                )?);
                // The key of the value: an argument, or a capture of the
                // closure of the call (change C5 of the design review of
                // plan stage R0z Z9c).
                let key = app
                    .callee_param
                    .map(|j| (j, false))
                    .or_else(|| app.callee_capture.map(|k| (k, true)));
                if let Some(j) = key {
                    let e: &mut (Vec<PlaceId>, Vec<PlaceId>) = plain.entry(j).or_default();
                    let (w, rd) = places_since(em.facts, marks, |_| true);
                    e.0.extend(w);
                    e.1.extend(rd);
                }
            }
            em.ifaces = None;
            let label = em
                .facts
                .nodes
                .get(main.index())
                .map(|n| n.label.clone())
                .filter(|l| !l.is_empty())
                .unwrap_or_else(|| "the function value".to_string());
            call_tasks(
                em,
                nodes,
                st,
                block,
                slots,
                args,
                (&plain, &ifaces),
                (&spans, at, origin, &label),
                None,
            )?;
            frames
        }
        None => emit_apps(em, nodes, st, block, args, &out.apps, at, &spans, &bases)?,
    };
    super::flows::call_args(em, main, st, fn_params, &[], "", None, args, &spans)?;
    let key = |a: &transfer::Applied| a.run.as_ref().map(|r| (r.param, r.capture));
    let keys: Option<Vec<(u32, bool)>> = out.apps.iter().map(key).collect();
    if let Some((own, others)) = keys.as_ref().and_then(|k| k.split_first()) {
        let others = others.iter().copied().filter(|k| k != own).collect();
        em.hx.value_calls.insert(main, others);
    }
    // The label of the node names the callee (`nodes::callee_names`).
    let name = em
        .facts
        .nodes
        .get(main.index())
        .map(|n| n.label.clone())
        .filter(|l| !l.is_empty())
        .unwrap_or_else(|| "the function value".to_string());
    // A `once` closure that the value gives out again after a resume (hole
    // C1-H3 for a function value, follow-up C1.3): an argument, or a value
    // of a capture of a closure.
    for app in &out.apps {
        if !matches!(
            app.kind,
            crate::analysis::apply::RunKind::Closure | crate::analysis::apply::RunKind::Item
        ) {
            continue;
        }
        given_out(em, st, nodes, (&app.summary, &[]), args, (at, &name))?;
        if let (Some(c), Some(callee)) = (app.closure, callee) {
            captures_given_out(em, st, nodes, (c, &app.summary), callee, (at, &name))?;
        }
    }
    let mut drops = dropped_fn_args(em, (main, at, &name), st, fn_params, args, &out.apps)?;
    // A linear closure in an argument that an item or a closure of the callee
    // holds across an abort before it runs it (`Run::before`, W0602). Code
    // of a caller can drop the closure: `dropped_fn_args` gives W0601 there.
    let before = |i: usize| {
        out.apps.iter().any(|a| {
            matches!(
                a.kind,
                crate::analysis::apply::RunKind::Item | crate::analysis::apply::RunKind::Closure
            ) && runs_before(&a.summary, i)
        })
    };
    held_closures(em, (st, main), fn_params, args, (at, &name), &before)?;
    if let Some(r) = nodes.ret {
        held_refs(em, r, st, args)?;
        bind_dest(em, r, st, dest, ret)?;
        let changed: Vec<PlaceId> = out
            .apps
            .iter()
            .flat_map(|a| a.muts.iter().map(|(q, _)| *q))
            .collect();
        fn_stores(em, r, st, (args, &[]), &changed, at)?;
        apps_at_ret(
            em,
            (main, r, nodes.frame_end.unwrap_or(r)),
            st,
            &out.apps,
            at,
        )?;
        // A closure that gives back a function value of a reference
        // argument copies it out of the referent (b14-run).
        for app in &out.apps {
            if app.kind == crate::analysis::apply::RunKind::Closure {
                dup_args(em, (main, r), st, &app.summary, args, origin)?;
                let to = (main, dest, at, name.as_str());
                drops.extend(once_copied_out(em, r, st, &app.summary, args, to)?);
            }
        }
        em.apply(r, kernel::end(&drops, false));
    }
    end_frames(em, nodes, &frames);
    for &a in &nodes.aborts {
        em.apply(a, kernel::end(&drops, true));
    }
    Ok(())
}

/// How a callee with summary `sum` holds the function value of parameter `i`
/// while it can abort.
///
/// `None`: it runs the value before it can abort. Else the result is true if
/// a handler of the callee can catch the abort (`Run::caught`). The callee can
/// abort before it runs the value (`Run::late`), or, with `back`, before it
/// gives the value back.
fn holds_first(sum: &crate::analysis::Summary, i: usize, back: bool) -> Option<bool> {
    let runs = || {
        sum.runs
            .iter()
            .filter(|r| !r.capture && r.param as usize == i)
    };
    let lost = runs().any(|r| r.caught);
    let gives = back && (sum.can_abort() || !sum.performs.is_empty());
    (lost || gives || runs().any(|r| r.late)).then_some(lost)
}

/// The linear closure in the argument `op` (of type `t`) of the call node
/// `main`, at `at`, of a callee that can abort while it holds the closure
/// ([`holds_first`]). The unwinder then finishes the values that the closure
/// moved. A variable of the closure is live across a node of its own, as a
/// value of a type parameter in the part `holds` ([`held_args`]): W0602 if a
/// value of the closure has no `on abort`. With `lost`, a handler of the
/// callee can catch the abort.
///
/// # Errors
///
/// The errors of α.
fn held_closure(
    em: &mut Em<'_>,
    st: &State,
    (main, at, callee, lost): (NodeId, Span, &str, bool),
    op: &Operand,
    t: TyId,
) -> R {
    let body = em.body;
    let v = transfer::operand(&mut em.cx(), body, st, op)?.flat();
    if !v.linear || v.fns.is_empty() {
        return Ok(());
    }
    let name = match op {
        Operand::Copy(q) | Operand::Move(q) => {
            em.base_var(body, q)?.map(|v| em.facts.var(v).name.clone())
        }
        Operand::Const(_) => None,
    }
    .unwrap_or_else(|| "temporary".to_string());
    let mut info = weft_facts::VarInfo::plain(name, weft_facts::VarKind::Temp, at, em.tys.show(t));
    info.flags.linear = true;
    info.flags.has_on_abort = closure_on_abort(em, &v);
    info.generic.linear = fns_generic(em, &v);
    let x = em.facts.add_var(info);
    let a = super::generic::held_node(em.facts, at, x, callee);
    // An abort that a handler of the callee catches ends the value too, and
    // `main` does not abort then.
    if lost {
        em.facts.may_abort.push(a);
        em.hx.lost_at.insert(a);
    }
    em.holders.held_like(a, main);
    Ok(())
}

/// The linear closures among the arguments `args` of a call of a function
/// value that a value of the callee can drop (W0601, as the old lowering:
/// "a closure moves a linear value, but it can go out of scope without a
/// call"): code of a caller can drop each one, and an item or a closure
/// drops one that it does not run (part `runs`). The node is `main`, at
/// `at`, of the callee `name`; `params` are the parameter types of the
/// function type of the callee. Returns the `Dropped` variables.
///
/// # Errors
///
/// The errors of α.
fn dropped_fn_args(
    em: &mut Em<'_>,
    (main, at, name): (NodeId, Span, &str),
    st: &State,
    params: &[TyId],
    args: &[Operand],
    apps: &[transfer::Applied],
) -> Result<Vec<VarId>, AlphaError> {
    use crate::analysis::apply::RunKind;
    let mut out = Vec::new();
    let body = em.body;
    for (i, op) in args.iter().enumerate() {
        let Some(&pt) = params.get(i) else {
            continue;
        };
        if crate::props::ir_maybe_linear(em.tys, pt)
            || !crate::props::ir_has_fns(em.tys, pt)
            || em.tys.mentions_param(pt)
        {
            continue;
        }
        // A maker whose result is linear: a value of the callee that gets
        // it can drop its result (hole H3b of the second review of the ABC
        // preview).
        let reach = transfer::reach_fns(&mut em.cx(), body, st, op)?;
        let results = gives_linear(em, &reach);
        let drops = apps.iter().any(|a| match a.kind {
            RunKind::Unknown => true,
            RunKind::Item | RunKind::Closure if results => true,
            // A value that the callee runs on some paths only can go away
            // with no run (hole H5 of the review of the ABC preview).
            RunKind::Item | RunKind::Closure => {
                !gives_arg_back(em.tys, &a.summary, (i, pt), a.sigma.ret_ty)
                    && !a
                        .summary
                        .runs
                        .iter()
                        .any(|r| !r.capture && r.param as usize == i && !r.maybe)
            }
            _ => false,
        });
        if !drops && !several_linear(em, st, pt, op)? {
            // `max`: a value that loses the closure in its own handler comes
            // before one that only aborts.
            let late = apps
                .iter()
                .filter(|a| matches!(a.kind, RunKind::Item | RunKind::Closure))
                .filter_map(|a| {
                    let back = gives_arg_back(em.tys, &a.summary, (i, pt), a.sigma.ret_ty);
                    holds_first(&a.summary, i, back)
                })
                .max();
            if let Some(lost) = late {
                held_closure(em, st, (main, at, name, lost), op, pt)?;
            }
            continue;
        }
        let v = transfer::operand(&mut em.cx(), body, st, op)?.flat();
        if !(v.linear || results) || v.fns.is_empty() {
            continue;
        }
        let mut info = weft_facts::VarInfo::plain(
            name.to_string(),
            weft_facts::VarKind::Dropped,
            at,
            em.tys.show(pt),
        );
        info.flags.linear = true;
        info.flags.has_on_abort = closure_on_abort(em, &v);
        if !results {
            info.generic.linear = fns_generic(em, &v);
            // A closure that moves a linear value: the diagnostic says so.
            info.callable = true;
        }
        let var = em.facts.add_var(info);
        em.facts.rebound_at.push((var, main));
        out.push(var);
    }
    Ok(out)
}

/// True if the argument `op` of type `t` can hold more than one closure at
/// the same time, and one of them owns a linear value (`fst((f, g))`). One
/// run of the argument then does not run each closure that the callee gets.
/// A callee that runs the argument more than once is an error of the `once`
/// rule (W0502).
///
/// # Errors
///
/// The errors of α.
fn several_linear(em: &mut Em<'_>, st: &State, t: TyId, op: &Operand) -> Result<bool, AlphaError> {
    let body = em.body;
    let mut cx = em.cx();
    if !crate::analysis::apply::several_fns(cx.tys, t) {
        return Ok(false);
    }
    let (own, many) = transfer::own_fns(&mut cx, body, st, op)?;
    if !many && own.len() < 2 {
        return Ok(false);
    }
    // `|| f()` owns the linear value of `f`.
    let fns = transfer::reach_fns(&mut cx, body, st, op)?;
    Ok(fns.iter().any(|f| transfer::linear_closure(&mut cx, f)))
}

/// True if the result of `sum`, of type `ret`, is the value of parameter `i`
/// of type `param` on each path (`|q: fn()| q`): the caller gets the value
/// back. Each result must hold the value: `Option<fn()>` can be `None`.
fn gives_arg_back(
    tys: &mut TyTable,
    sum: &crate::analysis::summary::Summary,
    (i, param): (usize, TyId),
    ret: Option<TyId>,
) -> bool {
    use crate::analysis::summary::RetFn;
    let is_fn = matches!(tys.try_get(param), Some(Ty::Fn(_)));
    let mut fns = sum.ret.fns.iter();
    let param_only =
        matches!((fns.next(), fns.next()), (Some(RetFn::Param(j)), None) if *j as usize == i);
    param_only && is_fn && ret.is_some_and(|t| crate::analysis::apply::has_fn(tys, t))
}

/// True if a run of one of the function values `fns` can give back a linear
/// value (part `ret`, `Ret::linear`), also through a value that the result
/// gives back (a maker of makers).
///
/// A callee that runs such a maker (code of a caller there) does not know
/// that the result is linear, so it can drop the result (hole H3b of the
/// second review of the ABC preview). A chain that is too long counts as
/// linear.
fn gives_linear(em: &Em<'_>, fns: &std::collections::BTreeSet<FnVal>) -> bool {
    use crate::analysis::summary::RetFn;
    let mut seen = std::collections::BTreeSet::new();
    let mut level: Vec<FnVal> = fns.iter().cloned().collect();
    for _ in 0..16 {
        let mut next = Vec::new();
        for f in level {
            if !seen.insert(f.clone()) {
                continue;
            }
            let sum = match &f {
                FnVal::Closure(c) | FnVal::Made(c, _) => em.sums.closure(*c).ok(),
                FnVal::Item(g, _) => em.sums.get(*g).ok(),
                FnVal::Param(_)
                | FnVal::ParamResult(_)
                | FnVal::Capture(_)
                | FnVal::CaptureResult(_)
                | FnVal::Unknown => None,
            };
            let Some(sum) = sum else {
                continue;
            };
            if sum.ret.linear {
                return true;
            }
            for rf in &sum.ret.fns {
                match rf {
                    RetFn::Item(g, t) => next.push(FnVal::Item(*g, t.clone())),
                    RetFn::Made(c) => next.push(FnVal::Made(*c, None)),
                    RetFn::Param(_) | RetFn::Capture(_) | RetFn::Unknown => {}
                }
            }
        }
        if next.is_empty() {
            return false;
        }
        level = next;
    }
    true
}

/// The abort paths `aborts` of a call get the changes that
/// `facts.mutates_at` has at the late nodes `runs` of the call from row
/// `from` on.
///
/// The abort edges of a call leave from `Main`, before the late nodes. An
/// abort after a change at such a node must see the change: a reference into
/// the changed place is invalid after the `handle` too. The change is at the
/// `FrameEnd` node of each path, and not at `Main`: the late nodes can give
/// the reference a new value before they use it.
///
/// The rows of `facts.moved_at` from row `moved` on are the same (hole hunt
/// round 26): a run moves its `once` value, so the code after the `handle`
/// cannot use the value. The abort can also come before the run, so a linear
/// value is still live there (`rest_linear`).
fn changes_before_abort(
    em: &mut Em<'_>,
    aborts: &[NodeId],
    runs: &[NodeId],
    (from, moved): (usize, usize),
) {
    let late: std::collections::BTreeSet<PlaceId> = em
        .facts
        .mutates_at
        .iter()
        .skip(from)
        .filter(|(n, _)| runs.contains(n))
        .map(|&(_, q)| q)
        .collect();
    for q in late {
        em.facts.mutates_at.extend(aborts.iter().map(|&a| (a, q)));
    }
    let moves: std::collections::BTreeSet<VarId> = em
        .facts
        .moved_at
        .iter()
        .skip(moved)
        .filter(|(_, n)| runs.contains(n))
        .map(|&(v, _)| v)
        .collect();
    for v in moves {
        for &a in aborts {
            if em.facts.moved_at.contains(&(v, a)) {
                continue;
            }
            em.facts.moved_at.push((v, a));
            if em.facts.var(v).flags.linear {
                em.facts.rest_linear.push((v, a));
            }
        }
    }
}

/// The facts of the summaries `apps` that a run node applies (`Main`, and
/// `Ret` for a run that happens again): the parts that act at the call
/// (`crate::analysis::apply::main`); the variable of each `Kept` and `ByRef`
/// capture that a closure uses (part `uses`, RR7); the move of each `once`
/// value that a closure runs through a capture; the run of each function
/// value of the interface (part `runs` of the summary of the body). The
/// node gets `may_abort` if a summary can abort. Returns the variables of
/// the callee frame roots.
///
/// # Errors
///
/// The errors of σ.
#[allow(clippy::too_many_arguments)]
fn emit_apps(
    em: &mut Em<'_>,
    nodes: &CallNodes,
    st: &State,
    block: weft_ir::BlockId,
    args: &[Operand],
    apps: &[transfer::Applied],
    at: Span,
    spans: &[Span],
    bases: &[Vec<PlaceId>],
) -> Result<Vec<VarId>, AlphaError> {
    let main = nodes.main;
    let mut abort = false;
    let mut frames = Vec::new();
    // A cycle of the re-entry edges after code of a caller only does not
    // run the values of the interface again (exceptions E1 and E2 of stage
    // C1.5, `docs/ir.md` 5.20): each run there gets the part `after`, and
    // the caller decides (E3).
    let cyclic = em.cycles.has_strict(em.body, block);
    let rebinds = apps.iter().any(|a| !a.rebinds.is_empty());
    // One run at the node and no task node: no other code of the call runs
    // while a task of the run runs (E-2, follow-up F19.3), but the code of a
    // local handler that the callee or the value runs after the run (R2-1,
    // follow-up F19.4). An abort past the function unwinds the scope of the
    // task first.
    let alone = apps.len() == 1 && em.task_nodes.is_empty();
    for app in apps {
        if let Some(r) = app.run.as_ref().filter(|r| !r.result) {
            em.turn_at.push(crate::analysis::tasks::TurnAt {
                node: main,
                key: (r.param, r.capture),
                turns: app.turns.clone(),
                clause: None,
                again: app.again && !app.order,
            });
        }
        let n_runs = if app.again {
            vec![Some(main), nodes.ret]
        } else if app.late {
            // A node with no `Ret` (a callee that does not return) runs the
            // value at `Main`.
            vec![nodes.ret.or(Some(main))]
        } else {
            vec![Some(main)]
        };
        for (k, n) in n_runs.into_iter().flatten().enumerate() {
            let first = k == 0;
            let site = crate::analysis::apply::Site {
                body: em.body,
                callee: &app.name,
                spans: spans.to_vec(),
                bases: bases.to_vec(),
            };
            // A run at the start node of a task of the call (`call_tasks`)
            // is no `Main` node of the call: the call has no check of its
            // arguments there, so the run checks the places that the callee
            // keeps across the task against the changes of the value
            // (W0312, as for a plain run at `Ret`).
            let kind = match app.kind {
                crate::analysis::apply::RunKind::Run if n == main && em.in_task.is_none() => {
                    crate::analysis::apply::RunKind::RunShared
                }
                k => k,
            };
            // The tasks of the run that perform through a handler of a
            // caller (part `task_effects`): a handler of this task there is
            // W0314; else they are tasks of the body too (plan stage F19).
            if em.in_task.is_none() && first && !app.summary.task_effects.is_empty() {
                task_effects_at(em, &app.summary.task_effects, &app.name, at);
            }
            // The tasks that the closure starts in a scope of the body
            // (part `tasks`, plan stage F19): they start at `n` too.
            // A late run (a block that a callee runs) starts them at `Main`
            // too: the value that moves into the call goes into the task
            // there (W0602 of a cancel, corpus 163), and another run or task
            // node of the call can run while the task runs. Else the task
            // does not start at `Main`: it would conflict with its own run
            // node `n`, whose summary has the writes of the task (E-2,
            // follow-up F19.3). The closure body checks its own code after
            // the spawn.
            // Code of a local handler at the node can run after the run and
            // while its task runs: the callee performs or aborts after the
            // run (`Run::then`), or the value itself does (R2-1, follow-up
            // F19.4). With the wait nodes of the call (follow-up F19.5),
            // `local_code` holds only for a `multi` resume: a clause runs
            // with the tasks of `wait_tasks`, and an abort starts the task
            // at `Em::abort_starts` (R3-3, R3-4).
            let then = app.then || acts(&app.summary);
            let after = nodes.local_code && then;
            let early_start = n != main
                && (!alone
                    || after
                    || em.facts.moved_at.iter().any(|&(v, m)| {
                        m == main && {
                            let i = em.facts.var(v);
                            i.flags.linear && !i.flags.has_on_abort
                        }
                    }));
            // Code of a local handler at the node (a clause, the destination
            // of an abort, the code after the node again) runs at `Main`, and
            // a late run can start the task before it: the task starts on
            // each edge into `Main` too, so it runs at `Main` and on the
            // abort edges (R2-1, follow-up F19.4).
            let before: Vec<NodeId> = if n != main && after {
                preds(em, main)
            } else {
                Vec::new()
            };
            for &site in &app.summary.tasks {
                em.started.push(site);
                let ended = app.summary.tasks_ended.contains(&site) && !app.rest_caught;
                em.hx.run_starts.push((site, ended, main));
                if !ended && !em.hx.task_ids.contains_key(&weft_ir::SpawnId(site)) {
                    inner_uses(em, app, site, n)?;
                }
                if !ended && em.hx.made_sites.contains(&weft_ir::SpawnId(site)) {
                    made_task_uses(em, app, site)?;
                }
                if let Some(&t) = em.hx.task_ids.get(&weft_ir::SpawnId(site)) {
                    em.facts.spawned_at.push((t, n));
                    if early_start && !em.facts.spawned_at.contains(&(t, main)) {
                        em.facts.spawned_at.push((t, main));
                    }
                    for &p in &before {
                        if !em.facts.spawned_at.contains(&(t, p)) {
                            em.facts.spawned_at.push((t, p));
                        }
                    }
                    // The task can run while the node waits at an operation
                    // of the callee after the run (follow-up F19.5): a clause
                    // of a local handler there (`wait_tasks`), a handler of a
                    // caller (part `waits`), and the code after the `handle`
                    // of an abort to a local handler (`Em::abort_starts`).
                    // The value that the node itself runs orders its own
                    // operations and spawns (its part `waits`).
                    let by_callee = app.late || app.again || app.callee_param.is_some();
                    if then && first && by_callee && em.in_task.is_none() {
                        em.waits.starts.push((main, t, app.then));
                        if n != main {
                            for &a in &em.abort_starts {
                                if !em.facts.spawned_at.contains(&(t, a)) {
                                    em.facts.spawned_at.push((t, a));
                                }
                            }
                        }
                    }
                }
            }
            // The tasks of the value that run while it waits at an operation
            // of a handler (part `waits`, follow-up F19.5).
            if first {
                waits_at(em, main, &app.summary.waits, &app.sigma)?;
            }
            let mutated = em.facts.mutates_at.len();
            let moves = em.facts.moved_at.len();
            let lent = em.facts.lends_mut.len();
            let read = em.facts.reads_at.len();
            let multi = em.facts.multi_at.len();
            let escapes = em.facts.escapes_at.len();
            let changed = crate::analysis::apply::main(
                &mut em.cx(),
                n,
                &app.summary,
                &app.sigma,
                &site,
                kind,
            )?;
            handled_escapes(em, app, escapes, multi);
            // A task runs on a stack of its own: a `multi` resume there does
            // not run the code of this task again (W0314 rejects a task that
            // performs through a handler of this task; O3-10, plan stage
            // F19).
            if em.in_task.is_some() {
                em.facts.multi_at.truncate(multi);
            }
            // Code of a caller for a value of the interface: the caller
            // gives the `multi` part of the value (issue #56).
            if app.code && app.run.is_some() {
                let added = em.facts.multi_at.get(multi..).unwrap_or_default();
                em.run_multi.extend(added.iter().copied());
                // A run of a parameter of a clause where the run of the
                // body that has the handler, with the values that the nodes
                // that run the clause give, finds no row (plan stage R0z
                // Z7, `crate::analysis::code_row`): no `multi` point.
                if crate::analysis::code_row(em.p, em.tys, em.sums, em.hx, (em.body, block)) {
                    em.facts.multi_at.truncate(multi);
                }
            }
            slot_reads(em, n, read, Reader::Callee);
            // Code of a caller reads the places behind the parameters of the
            // body and the `rc` groups that they reach (no slot use: the
            // caller applies the value that it gives).
            // A task that runs a value of the interface has no such reads
            // (ADR 0029, stage F4): the caller applies the value as a task
            // (part `runs`) and compares its places with the places that the
            // body accesses at the same time (`TaskHow`).
            if em.in_task.is_none() || app.run.is_none() {
                em.facts.reads_at.extend(app.reads.iter().map(|&q| (n, q)));
            }
            let places: Vec<PlaceId> = changed.iter().map(|(q, _)| *q).collect();
            fn_linear_args(em, st, args, &places, &app.summary, &[])?;
            put_linear(em, &app.put_fns);
            // A capture that the closure rebinds gets its new value at
            // `Ret` (`whole`): the change at `n` is no overwrite of it.
            let rebound: Vec<Key> = app.rebinds.iter().map(|(k, _)| *k).collect();
            gets_linear_but(em, n, st, &places, &rebound);
            // The variables of the captures, and the `U` variable of each
            // place field that the closure reads (part `reads`): the closure
            // component does not see where the maker gives the field a
            // value, so the call checks it (W0304).
            for (k, mb, src) in &app.uses {
                let mut vs = em.vars_in(*mb, src, false)?;
                vs.extend(read_fields(em, &app.summary, *k, *mb, src)?);
                em.facts.uses.extend(vs.into_iter().map(|v| (v, n)));
            }
            // A capture that holds a reference to a value that holds
            // references: the run can read through the chain, as a callee
            // can read through an argument (class C-RR).
            deep_chain(em, n, st, &app.deep, None)?;
            for (mb, src) in &app.once {
                if let Some(v) = em.base_var(*mb, src)? {
                    em.facts.moved_at.push((v, n));
                    if first && app.once_twice.contains(&(*mb, src.clone())) {
                        move_twice(em, v, at);
                    }
                }
            }
            // A capture that holds references: the closure is behind them, so
            // the owner of its place moves, as for an argument (hole hunt round
            // 25: `let c = || rs(r); c(); rs(&fs)`).
            for &q in &app.once_refs {
                let vs = em.owner_vars(q, None);
                em.facts.moved_at.extend(vs.into_iter().map(|v| (v, n)));
            }
            // Code of a caller can change what the environment of the value
            // points into.
            for &q in &app.lends {
                em.facts.lends_mut.push((n, q));
                em.facts.reads_at.push((n, q));
            }
            // The value of a parameter of this body: the places of its
            // environment are the places that the parameter points into.
            if app.code {
                if let Some(r) = app.run.as_ref().filter(|r| !r.capture) {
                    let at = if rebinds { n } else { main };
                    for &q in &app.lends {
                        if em.param_of_root(q) == Some(r.param) {
                            em.value_lends.push((at, q));
                        }
                    }
                }
            }
            // A late run lends at `Main`: the callee runs the value before
            // it returns, so the lend invalidates each reference that lives
            // across the call, but not the result of the call, which the
            // callee gives back after the run (its body checks that a run
            // leaves its result valid). A capture that the call rebinds at
            // `Ret` keeps the lends at `Ret` (false positive FP3 of the
            // third review of the ABC preview: `fn g2(m) { let g = give(m);
            // g() }`).
            if n != main && !rebinds {
                for (at, _) in em.facts.lends_mut.iter_mut().skip(lent) {
                    if *at == n {
                        *at = main;
                    }
                }
            }
            // The tasks of the callee that run while it runs the value
            // (`Run::during`, stage R0e fix, OR7).
            // A value that runs in a task of the call can also run in a task
            // of a scope of a maker (`Applied::maker_tasks` through the code
            // of a caller, stage R0f fix).
            if first {
                maker_task_runs(em, n, app, (mutated, lent, read));
            }
            if first {
                during_check(em, main, app, (mutated, lent, read));
            }
            if first {
                rest_tasks(em, main, app);
                given_places(em, main, nodes.ret, app);
                // A value of the interface of this body: the caller knows its
                // places (`Run::via`).
                if let Some(ret) = nodes
                    .ret
                    .filter(|_| app.to_code && app.run.is_none() && em.in_task.is_none())
                {
                    let (writes, reads) = places_since(em.facts, (mutated, lent, read), |_| true);
                    let value = crate::analysis::tasks::GivenValue {
                        task: None,
                        writes,
                        reads,
                        main,
                        ret,
                    };
                    em.hx.given_values.push(value);
                }
                rest_copies(em, main, app, apps)?;
                held_over(em, main, app, at)?;
                held_runs(em, main, app, at);
            }
            // The caller of the body does not apply this value again (no
            // entry of `runs`): its lends go into the summary of the body
            // (follow-up F13.2: `let f = mk_call(push1, w); f()`).
            let lends = em.facts.lends_mut.get(lent..).unwrap_or_default().to_vec();
            if app.run.is_none() {
                em.own_lends.extend(lends);
            } else {
                em.run_lends.extend(lends);
                let reads = em.facts.reads_at.get(read..).unwrap_or_default();
                em.run_reads.extend(reads.iter().copied());
            }
            // A `once` closure that a callee runs more than once (part
            // `runs`): the run moves the value that holds it, and the run
            // again uses it, so W0502 (OR3, `or3d`). A value behind a
            // reference argument is the value of the place that the
            // reference points into.
            if app.again && !app.order {
                for (mb, op) in &app.once_args {
                    for v in once_vars(em, st, *mb, op)? {
                        if n == main {
                            em.facts.moved_at.push((v, n));
                        } else {
                            em.facts.uses.push((v, n));
                        }
                    }
                }
            } else {
                // A run of a `once` closure behind a reference argument
                // copies it out of the referent (the closure-copy rule): the
                // run moves the owners of the referent, so a second run is
                // W0302 (old hole b14-run of the second review of the ABC
                // preview: `fn runfirst(fs: &Vec<fn()>) { let g = fs[0]; g() }`).
                for (mb, op) in &app.once_args {
                    if !through_ref(em, *mb, op) {
                        continue;
                    }
                    for v in once_vars(em, st, *mb, op)? {
                        em.facts.moved_at.push((v, n));
                    }
                }
            }
            // The abort edges of the call leave from `Main`. A late run that
            // aborts, or that comes before an abort of the callee, changes
            // its places on these edges too (hole hunt, round 17).
            if n != main && then {
                changes_before_abort(em, &nodes.aborts, &[n], (mutated, moves));
                // A `multi` operation of the run runs these edges again (hole
                // hunt round 26).
                let again = em.facts.multi_at.iter().skip(multi).any(|&x| x == n);
                if again {
                    em.facts.multi_at.extend(nodes.aborts.iter().copied());
                    if app.code && app.run.is_some() {
                        em.run_multi.extend(nodes.aborts.iter().copied());
                    }
                }
            }
            for (k, _) in &app.rebinds {
                let linear =
                    em.p.bodies
                        .get(k.0.index())
                        .and_then(|b| b.locals.get(k.1.index()))
                        .is_some_and(|d| crate::props::ir_maybe_linear(em.tys, d.ty));
                if let (true, Some(v)) = (linear, em.s_var(*k)) {
                    em.facts.moved_at.push((v, n));
                }
            }
        }
        // A closure that owns a linear value, and that the run takes out of a
        // place of this body on some paths only (`fn g(fs: &Vec<fn()>, b:
        // bool) { if b { let f = fs[0]; f() } }`): it can go away with no
        // run (W0601).
        let args = app.once_args.iter().filter(|_| app.unsure);
        let mut unsure: Vec<(BodyId, Operand)> = Vec::new();
        for (mb, op) in args {
            if through_ref(em, *mb, op) {
                unsure.push((*mb, op.clone()));
            }
        }
        for (mb, src) in &app.once {
            if app.unsure || app.once_unsure.contains(&(*mb, src.clone())) {
                unsure.push((*mb, Operand::Copy(src.clone())));
            }
        }
        for (mb, op) in unsure {
            let fns = transfer::reach_fns(&mut em.cx(), mb, st, &op)?;
            frames.extend(taken_linear(em, main, fns, &app.name, at));
        }
        if app.unsure || app.once_refs_unsure {
            for &q in &app.once_refs {
                let fns = transfer::fns_at(&em.cx(), st, q);
                frames.extend(taken_linear(em, main, fns, &app.name, at));
            }
        }
        if let Some(r) = &app.run {
            let mut r = r.clone();
            // The nodes of the run: the references that are live after them
            // are the references that the body keeps across the run
            // (`RunOf::kept`, stage ALIASRUN, `super::kept_runs`).
            r.nodes.push(main);
            r.nodes.extend(nodes.ret);
            for &n in &r.nodes {
                em.before_at.push((r.param, r.capture, n));
            }
            if app.before {
                em.before_runs.push((r.param, r.capture));
            }
            // A closure that the node runs starts a task of a scope of this
            // body, or of a maker of this body, and the task runs the value.
            let (tasks, sites) = maker_sites(em, app);
            for &t in &tasks {
                em.task_runs.push((t, r.param, r.capture, false));
                r.task = true;
                r.in_task = true;
                r.task_id = Some(t);
                em.unself.insert((r.param, r.capture));
            }
            for (how, more) in &app.maker_hows {
                // A node that emits its apps one by one has the values of
                // all of them.
                let ifaces = match &em.ifaces {
                    Some(x) => x.clone(),
                    None => iface_values(apps),
                };
                inner_how(em, app, (how, more), &ifaces, tasks.is_empty());
            }
            // A run of a value of the interface in a task: the body runs it
            // as a task (part `runs`, plan stage F19).
            r.maker = !sites.is_empty() || em.maker_site.is_some();
            if let Some((t, thread)) = em.in_task {
                r.task = true;
                r.in_task = true;
                r.self_via &= em.in_task_self;
                if !r.self_via {
                    em.unself.insert((r.param, r.capture));
                }
                r.task_id = Some(t);
                em.task_runs.push((t, r.param, r.capture, thread));
            } else {
                let at = if app.again {
                    vec![Some(main), nodes.ret]
                } else if app.late {
                    vec![nodes.ret.or(Some(main))]
                } else {
                    vec![Some(main)]
                };
                // A run in a task of a scope of the maker (stage R0f). The
                // task of a spawn starts at the last node of the spawn
                // ([`task_start`]): a run again there is in the same task.
                if let (Some(site), Some(&n)) = (em.maker_site, at.iter().flatten().next_back()) {
                    em.maker_runs.push((site, r.param, r.capture, n));
                }
                for n in at.into_iter().flatten() {
                    for &site in &sites {
                        em.maker_runs.push((site, r.param, r.capture, n));
                    }
                    if !tasks.is_empty() {
                        em.maker_at.insert((r.param, r.capture, n));
                    }
                    em.run_at.push((r.param, r.capture, n));
                }
                if app.then {
                    em.then_runs.push((r.param, r.capture));
                }
            }
            // Review round 3 of Z9a: a cycle that only the re-entry of a
            // `multi` operation makes is no run again on one path here (the
            // rule of main: one run).
            // A block after a node that waits at a `multi` operation runs
            // again after each later `resume` (stage R0zrm P101): that
            // re-entry is a run again on one path, as a loop is. A block
            // before the perform is not (`Cycles::after_multi`).
            let looped = cyclic
                && (crate::analysis::summarize::in_loop(em.p, (em.body, block))
                    || em.cycles.after_multi(em.body, block));
            r.seq = (app.again && !app.order && app.seq) || cyclic;
            r.seq_loop = (app.again && !app.order && app.seq_loop) || looped;
            em.runs.push((r, (app.again && !app.order) || cyclic));
            if app.code {
                em.run_nodes.push(main);
                em.run_nodes.extend(nodes.ret);
            }
        }
        // A value of a parameter passes its effects through: the caller
        // applies the value that it gives (part `runs`).
        em.code_multi |= app.code && app.run.is_none() && app.summary.multi;
        em.code_unknown |= app.code && app.run.is_none();
        abort |= app.summary.can_abort();
        // Code of a caller: the value that the caller gives applies its own
        // aborts where the caller runs it.
        if !app.code {
            em.aborts.extend(
                app.summary
                    .aborts
                    .iter()
                    .filter(|a| {
                        matches!(
                            a,
                            crate::analysis::summary::Abort::Raises
                                | crate::analysis::summary::Abort::Assert
                        )
                    })
                    .cloned(),
            );
        }
        if app.sigma.frame.is_some() {
            let v = em.facts.add_var(weft_facts::VarInfo::plain(
                "a local of the closure".to_string(),
                weft_facts::VarKind::Temp,
                at,
                String::new(),
            ));
            if let Some(r) = app.sigma.frame {
                em.facts.owner.push((r, v));
                // A run again at the `Ret` node: the frame of the run at the
                // `Main` node is gone then.
                if app.again {
                    em.facts.releases_at.push((main, r));
                }
            }
            em.facts.rebound_at.push((v, main));
            frames.push(v);
        }
    }
    if nodes.may_abort && abort && !em.facts.may_abort.contains(&main) {
        em.facts.may_abort.push(main);
    }
    Ok(frames)
}

/// A variable for the closure, one of `fns`, that a callee takes out of a
/// place (behind an operand, or of a variable) and can drop: it is live from
/// node `main` on if the closure owns a linear value (W0601).
fn taken_linear(
    em: &mut Em<'_>,
    main: NodeId,
    fns: BTreeSet<crate::analysis::FnVal>,
    callee: &str,
    at: Span,
) -> Option<VarId> {
    if !fns
        .iter()
        .any(|f| transfer::linear_closure(&mut em.cx(), f))
    {
        return None;
    }
    let mut v = crate::analysis::AbsVal::none();
    v.fns = fns;
    let mut info = weft_facts::VarInfo::plain(
        callee.to_string(),
        weft_facts::VarKind::Dropped,
        at,
        "fn()".to_string(),
    );
    info.flags.linear = true;
    info.callable = true;
    info.flags.has_on_abort = closure_on_abort(em, &v);
    info.generic.linear = fns_generic(em, &v);
    let var = em.facts.add_var(info);
    em.facts.rebound_at.push((var, main));
    Some(var)
}

/// The arguments that a callee can use more than one time (`Summary::dups`):
/// for a `once` closure there, the node `main` moves the variable that holds
/// it and the `Ret` node `r` uses it (W0502). A closure with no variable
/// (`f(|| t)`) gives the error itself. A value of a parameter of this body
/// gives the part to the summary of the body.
///
/// # Errors
///
/// The errors of α.
fn dup_args(
    em: &mut Em<'_>,
    (main, r): (NodeId, NodeId),
    st: &State,
    sum: &crate::analysis::summary::Summary,
    args: &[Operand],
    at: weft_ir::Span,
) -> R {
    let body = em.body;
    for &i in &sum.dups {
        let Some(op) = args.get(i as usize) else {
            continue;
        };
        let reach = transfer::reach_fns(&mut em.cx(), body, st, op)?;
        em.hx.dup_args.extend(reach.iter().filter_map(|f| match f {
            crate::analysis::FnVal::Param(j) => Some(*j),
            _ => None,
        }));
        if !reach.iter().any(|f| transfer::once_value(em.p, f)) {
            continue;
        }
        let vs = once_vars(em, st, body, op)?;
        if vs.is_empty() {
            transfer::note_once_twice(at);
        }
        for v in vs {
            em.facts.moved_at.push((v, main));
            em.facts.uses.push((v, r));
        }
    }
    Ok(())
}

/// A callee whose result is a function value of a reference argument
/// (part `ret`, `RetFn::Param`) copies it out of the referent (`first(&fs)`
/// gives `fs[0]`): when the value can be a `once` closure, the copy moves it
/// there (the closure-copy rule, `docs/ir.md` 5.22), so `moved_at` of the
/// owners of the referent at the `Ret` node `r` (old hole `b14` of the
/// review of the ABC preview).
///
/// # Errors
///
/// The errors of α.
fn once_copied_out(
    em: &mut Em<'_>,
    r: NodeId,
    st: &State,
    sum: &crate::analysis::summary::Summary,
    args: &[Operand],
    (main, dest, at, callee): (NodeId, &Place, Span, &str),
) -> Result<Vec<VarId>, AlphaError> {
    use crate::analysis::summary::RetFn;
    let body = em.body;
    let mut drops = Vec::new();
    // The callee gives the value back for sure only if each result holds it
    // (`fn g(fs: &Vec<fn()>, b: bool) -> Option<fn()>` can give `None`).
    let t = super::alpha::place_ty(em.p, em.tys, body, dest);
    let has_fn = t.is_some_and(|t| crate::analysis::apply::has_fn(em.tys, t));
    let only = has_fn && sum.ret.fns.len() == 1;
    // A value that the callee stores behind another reference leaves the
    // argument too. It does not say if each path stores it. A value that goes
    // back into the same argument (`w.push(w[0])`) is in `Summary::dups`.
    let mut out: std::collections::BTreeMap<u32, bool> = std::collections::BTreeMap::new();
    for (into, fns) in &sum.put_fns {
        for f in fns {
            if let RetFn::Param(i) = f {
                if !crate::analysis::dups::stores_own(into, [&RetFn::Param(*i)]) {
                    out.insert(*i, false);
                }
            }
        }
    }
    for f in &sum.ret.fns {
        if let RetFn::Param(i) = f {
            out.insert(*i, only || sum.ret.sure.contains(i));
        }
    }
    for (i, sure) in &out {
        let sure = *sure;
        let Some(op @ (Operand::Copy(_) | Operand::Move(_))) = args.get(*i as usize) else {
            continue;
        };
        if !through_ref(em, body, op) {
            continue;
        }
        let reach = transfer::reach_fns(&mut em.cx(), body, st, op)?;
        if !reach.iter().any(|fv| transfer::once_value(em.p, fv)) {
            continue;
        }
        let vs = once_vars(em, st, body, op)?;
        em.facts.moved_at.extend(vs.into_iter().map(|v| (v, r)));
        // The callee gives one closure back out of a value that holds
        // several (`fn el(fs: &Vec<fn()>) -> fn() { fs[0] }`). A result with
        // two closures of the value is an error of its own (`dup_args`).
        let left = match op {
            Operand::Copy(q) | Operand::Move(q) => {
                let t = em.place_ty(q);
                t.map_or(Ok(true), |t| several_linear(em, st, t, op))?
            }
            Operand::Const(_) => false,
        };
        if !sure || left {
            let fns = transfer::reach_fns(&mut em.cx(), body, st, op)?;
            drops.extend(taken_linear(em, main, fns, callee, at));
        }
    }
    Ok(drops)
}

/// True if operand `op` of body `mb` is a place of a reference type, or of
/// a type that holds references (an `Option`, a tuple, a `Vec` of
/// references; old holes b14-agg of the third review of the ABC preview).
fn through_ref(em: &mut Em<'_>, mb: BodyId, op: &Operand) -> bool {
    let (Operand::Copy(q) | Operand::Move(q)) = op else {
        return false;
    };
    super::alpha::place_ty(em.p, em.tys, mb, q).is_some_and(|t| {
        crate::analysis::sig::is_ref(em.tys, t) || crate::analysis::sig::byval_refs(em.tys, t)
    })
}

/// The variables of the value of operand `op` of body `mb` that holds a
/// `once` closure that a callee runs: the base variable of a place, or the
/// owners of the places that a reference points into.
///
/// # Errors
///
/// The errors of α.
fn once_vars(
    em: &mut Em<'_>,
    st: &State,
    mb: BodyId,
    op: &Operand,
) -> Result<Vec<VarId>, AlphaError> {
    let (Operand::Copy(q) | Operand::Move(q)) = op else {
        return Ok(Vec::new());
    };
    let ty = super::alpha::place_ty(em.p, em.tys, mb, q);
    let is_ref = ty.is_some_and(|t| crate::analysis::sig::is_ref(em.tys, t));
    let holds = ty.is_some_and(|t| crate::analysis::sig::byval_refs(em.tys, t));
    if !is_ref && !holds {
        return Ok(em.base_var(mb, q)?.into_iter().collect());
    }
    let v = transfer::place_value(&mut em.cx(), mb, st, q)?.flat();
    let base = transfer::key(em.p, mb, q.local)?;
    let mut out = Vec::new();
    // A value that holds references (old holes b14-agg of the third review
    // of the ABC preview: `ro(Some(&fs))`, `rt((&fs, 1))`): the value itself,
    // and the owners of each referent behind which a `once` closure can be.
    if holds && v.fns.iter().any(|f| transfer::once_value(em.p, f)) {
        out.extend(em.base_var(mb, q)?);
    }
    for &r in &v.refs {
        if holds && !once_behind(em, st, r) {
            continue;
        }
        out.extend(em.owner_vars(r, Some(base)));
    }
    // The closure can be behind a reference in the referent too
    // (`let v = [&fs]; rvr(&v)`): the owner of its place moves (hole hunt
    // round 25).
    let mut level: Vec<PlaceId> = v.refs.into_iter().collect();
    for _ in 0..transfer::FN_LEVELS {
        let mut next: BTreeSet<PlaceId> = BTreeSet::new();
        for &q in &level {
            if let Ok(h) = transfer::held_at(em.p, st, em.facts, em.roots, q, None) {
                next.extend(h);
            }
        }
        for &q in &next {
            let once = transfer::fns_at(&em.cx(), st, q)
                .iter()
                .any(|f| transfer::once_value(em.p, f));
            if once {
                out.extend(em.owner_vars(q, Some(base)));
            }
        }
        level = next.into_iter().collect();
    }
    out.sort();
    out.dedup();
    Ok(out)
}

/// True if a `once` closure can be at place `r` or behind a reference
/// there (as `transfer::reach_fns`).
fn once_behind(em: &mut Em<'_>, st: &State, r: PlaceId) -> bool {
    let mut level = vec![r];
    for _ in 0..transfer::FN_LEVELS {
        let mut next = Vec::new();
        for &q in &level {
            let cx = em.cx();
            if transfer::fns_at(&cx, st, q)
                .iter()
                .any(|f| transfer::once_value(em.p, f))
            {
                return true;
            }
            if let Ok(h) = transfer::held_at(em.p, st, em.facts, em.roots, q, None) {
                next.extend(h);
            }
        }
        next.sort();
        next.dedup();
        level = next;
    }
    false
}

/// The handle places on the way to each argument of σ `s` whose places
/// hold place `q`: the handles through which a store of the callee reaches
/// `q` ([`rc_handles`]).
fn sigma_handles(s: &crate::analysis::apply::Sigma, q: PlaceId) -> Vec<PlaceId> {
    let mut out: Vec<PlaceId> = Vec::new();
    for (j, deps) in s.deps.iter().enumerate() {
        let has = |v: &Vec<Vec<PlaceId>>| v.get(j).is_some_and(|ps| ps.contains(&q));
        if has(&s.args) || has(&s.helds) || has(&s.values) {
            out.extend(deps.iter().copied());
        }
    }
    out.sort();
    out.dedup();
    out
}

/// The reads of a run node `n` from index `from` of `reads_at` (the part
/// `reads` of the summary that the node applies): a read of a place of a
/// heap slot reads the references that the slot holds, so the node uses the
/// variables of each slot that overlaps a read place that no local owns
/// (`super::holders`). A callee that reads `c.refs[0]` of an `rc` object
/// after a change of the referent is W0301, as the same read in the body
/// (class AB-RC3 of the review of stage F13).
fn slot_reads(em: &mut Em<'_>, n: NodeId, from: usize, by: Reader) {
    let reads: Vec<PlaceId> = em
        .facts
        .reads_at
        .get(from..)
        .unwrap_or_default()
        .iter()
        .filter(|(m, _)| *m == n)
        .map(|(_, q)| *q)
        .collect();
    let mut uses = Vec::new();
    for q in reads {
        uses.extend(em.holders.unset_vars(em.facts, q, by));
        if em.roots.path_of(em.facts, q).is_none() {
            uses.extend(em.holders.slot_vars(em.facts, q, by));
        }
    }
    uses.sort();
    uses.dedup();
    em.apply(
        n,
        Frag {
            uses,
            ..Frag::default()
        },
    );
}

/// The variables of the heap slots at the places `at` of the receiver of a
/// call.
fn receiver_slots(em: &Em<'_>, at: &[PlaceId]) -> Vec<VarId> {
    at.iter()
        .filter(|&&q| em.roots.path_of(em.facts, q).is_none())
        .flat_map(|&q| em.holders.slot_vars(em.facts, q, Reader::Body))
        .collect()
}

/// True if function `f` is `Vec.push`, `Vec.clear` or `Vec.len` of the
/// prelude. It does not read through the references in the list, and it gives
/// none back. So the list can hold a reference to a place that ended
/// (hole hunt round 19): only a later read of the element is an error.
fn grows(em: &Em<'_>, f: weft_ir::FnId) -> bool {
    em.p.fns.get(f.index()).is_some_and(|d| {
        let recv = d.params.first().and_then(|&r| match em.tys.try_get(r) {
            Some(weft_ir::Ty::Ref(x)) => Some(*x),
            _ => None,
        });
        d.body.is_none()
            && d.intrinsic.is_none()
            && matches!(d.name.as_str(), "Vec.push" | "Vec.clear" | "Vec.len")
            && recv.is_some_and(|t| matches!(em.tys.lang(t), Some((weft_ir::ty::Lang::Vec, [_]))))
    })
}

/// True if the temporary `t` of the body is only the receiver of a call of
/// such a function ([`grows`]).
fn grows_list(em: &Em<'_>, t: LocalId) -> bool {
    let Some(b) = em.p.body(em.body) else {
        return false;
    };
    matches!(b.local_kind(t), Some(weft_ir::LocalKind::Temp(_)))
        && b.blocks.iter().any(|blk| match &blk.term.kind {
            TermKind::Call {
                callee: weft_ir::Callee::Fn(f, _),
                args,
                ..
            } => {
                matches!(args.first(), Some(Operand::Move(q)) if q.proj.is_empty() && q.local == t)
                    && grows(em, *f)
            }
            _ => false,
        })
}

/// The variables of the locals that hold no reference in the state `st` before
/// a call, and that get the first ones from the stores `stores` of the callee.
/// The callee made its changes before the stores (no part `stale`), so the
/// new references are valid after the call: the change of the call must not
/// make the variable invalid
/// (`fn set(p: &K) / mut(p) { p.one = Some(&p.e[0]) }`, hole hunt round 19).
fn first_stores(
    em: &Em<'_>,
    st: &State,
    main: NodeId,
    stores: &[(PlaceId, Vec<PlaceId>)],
) -> std::collections::BTreeSet<VarId> {
    let mut out = std::collections::BTreeSet::new();
    for (q, refs) in stores {
        let Some((k, _)) = em.roots.path_of(em.facts, *q) else {
            continue;
        };
        let Some(v) = em.s_var(k).filter(|_| em.h_below(k, &[]).is_empty()) else {
            continue;
        };
        // Without a change of a place of a new reference, the variable stays
        // valid, and a new version has no use.
        let changed = em.facts.mutates_at.iter().any(|&(n, m)| {
            n == main
                && (refs.iter()).any(|&x| crate::analysis::apply::may_invalidate(em.facts, m, x))
        });
        let flags = &em.facts.var(v).flags;
        if !changed || flags.linear || flags.once || flags.immovable {
            continue;
        }
        if st.value(k, &[]).flat().refs.is_empty() {
            out.insert(v);
        }
    }
    out
}

/// The references that a callee leaves behind a reference, in an `rc` object
/// or in a capture and that its own changes make invalid (part `stale`, hole
/// hunt round 19). The caller has the store after the nodes `main` and `r` of
/// the changes: such a change is also at `end`, the last node of the call.
/// With `again`, the callee runs more than one time at the call (part
/// `stale_again`).
fn stale_at_end(
    em: &mut Em<'_>,
    (main, r, end): (NodeId, NodeId, NodeId),
    (sum, again): (&crate::analysis::summary::Summary, bool),
    sigma: &crate::analysis::apply::Sigma,
) -> R {
    let mut refs = Vec::new();
    let more = sum.stale_again.iter().filter(|_| again);
    for q in sum.stale.iter().chain(more) {
        refs.extend(crate::analysis::apply::iplaces(&mut em.cx(), sigma, q)?);
    }
    if refs.is_empty() || main == end {
        return Ok(());
    }
    let hit = |rows: &[(NodeId, PlaceId)]| -> std::collections::BTreeSet<PlaceId> {
        rows.iter()
            .filter(|(n, m)| {
                (*n == main || *n == r)
                    && refs
                        .iter()
                        .any(|&x| crate::analysis::apply::may_invalidate(em.facts, *m, x))
            })
            .map(|x| x.1)
            .collect()
    };
    let (changes, lends) = (hit(&em.facts.mutates_at), hit(&em.facts.lends_mut));
    em.facts
        .mutates_at
        .extend(changes.iter().map(|&m| (end, m)));
    em.facts.lends_mut.extend(lends.iter().map(|&m| (end, m)));
    Ok(())
}

/// The value of `app` runs more than one time at the call `main`. If it reads
/// a place where it also leaves a reference that its changes make invalid
/// (`|| { show(a); a.one = Some(&a.e[0]); a.e.push(1) }`), the second run
/// reads the reference of the first: W0312 with the roots of
/// `Summary::self_read` (hole hunt round 19).
fn stale_again(em: &mut Em<'_>, main: NodeId, app: &transfer::Applied) -> R {
    use crate::analysis::apply::{iplaces, may_invalidate};
    let (sum, sigma) = (&app.summary, &app.sigma);
    if sum.stale.is_empty() {
        return Ok(());
    }
    let mut stale = Vec::new();
    for q in &sum.stale {
        stale.extend(iplaces(&mut em.cx(), sigma, q)?);
    }
    let mut reads = Vec::new();
    for q in &sum.reads {
        reads.extend(iplaces(&mut em.cx(), sigma, q)?);
    }
    let read_back = |q: PlaceId| reads.iter().any(|&x| overlap(em.facts, x, q));
    let refs: std::collections::BTreeSet<PlaceId> = app
        .stores
        .iter()
        .filter(|(q, _)| read_back(*q))
        .flat_map(|(_, refs)| refs)
        .copied()
        .filter(|r| stale.contains(r))
        .collect();
    for r in refs {
        for &(m, _) in &app.muts {
            if may_invalidate(em.facts, m, r) {
                let change = (main, m, crate::roots::KEPT_CHANGE);
                em.facts.call_mut.push(change);
                em.facts.call_arg.push((main, r, crate::roots::KEPT_SELF));
            }
        }
    }
    Ok(())
}

/// The facts of the summaries `apps` at the `Ret` node `r`: the values that
/// a closure puts into places of the caller (a weak definition), and the
/// new value of each capture that it rebinds on each path (part `rebinds`,
/// F3-11). The changes that the closure makes after such a rebind (part
/// `late_muts`) are at `r` too, for the places that a new value points into
/// (hole H1 of the review of the ABC preview).
///
/// # Errors
///
/// The errors of σ.
fn apps_at_ret(
    em: &mut Em<'_>,
    (main, r, end): (NodeId, NodeId, NodeId),
    st: &State,
    apps: &[transfer::Applied],
    at: Span,
) -> R {
    for app in apps {
        for (q, refs) in &app.stores {
            store(em, r, *q, refs, at, true, None);
        }
        let again = app.again && !app.order;
        stale_at_end(em, (main, r, end), (&app.summary, again), &app.sigma)?;
        if again {
            stale_again(em, main, app)?;
        }
        for (k, v) in &app.rebinds {
            if app.alt {
                whole_weak(em, r, st, *k, v);
            } else {
                whole(em, r, st, *k, v);
            }
        }
        if app.rebinds.is_empty() || app.summary.late_muts.is_empty() {
            continue;
        }
        let late = crate::analysis::summary::Summary {
            muts: app.summary.late_muts.clone(),
            ..Default::default()
        };
        let changed = crate::analysis::apply::muts(&mut em.cx(), &late, &app.sigma)?;
        let refs: Vec<PlaceId> = app
            .rebinds
            .iter()
            .flat_map(|(_, v)| v.flat().refs)
            .collect();
        let norm = |p: PlaceId| em.facts.wild_base(p).unwrap_or(p);
        let mut hit: Vec<PlaceId> = changed
            .iter()
            .map(|(q, _)| *q)
            .filter(|&q| refs.iter().any(|&x| overlap(em.facts, norm(x), norm(q))))
            .collect();
        hit.sort();
        hit.dedup();
        em.facts.mutates_at.extend(hit.into_iter().map(|q| (r, q)));
    }
    Ok(())
}

/// A run node that changes the places `changed` can put a function value of
/// an argument there (`v.push(f)`, `transfer::store_fns`): the holder of each
/// such place whose local can hold a function value gets the places that the
/// environments of the closures of the arguments point into, at the `Ret`
/// node `r` (hole H4 of the review of the ABC preview: a `Vec` of closures
/// holds the cell of a `ByRef` capture and the references of a `ByMove`
/// capture).
///
/// `params` has the declared types of the parameters of a callee that is an
/// item: what an argument gives back can go there too
/// ([`transfer::arg_results`]).
///
/// # Errors
///
/// The errors of α.
fn fn_stores(
    em: &mut Em<'_>,
    r: NodeId,
    st: &State,
    (args, params): (&[Operand], &[TyId]),
    changed: &[PlaceId],
    at: Span,
) -> R {
    use crate::analysis::FnVal;
    let body = em.body;
    let mut refs: Vec<PlaceId> = Vec::new();
    // An argument that points to a place that can hold a function value:
    // the callee can store one behind it (a heap slot, stage F13).
    let mut behind = false;
    for op in args {
        let (Operand::Copy(q) | Operand::Move(q)) = op else {
            continue;
        };
        let Some(t) = em.place_ty(q) else { continue };
        if !crate::props::ir_has_fns(em.tys, t) {
            continue;
        }
        if matches!(em.tys.try_get(t), Some(Ty::Ref(_)))
            || crate::props::ir_props(em.tys, t).holds_refs
        {
            behind = true;
        }
        if matches!(em.tys.try_get(t), Some(Ty::Ref(_))) {
            continue;
        }
        let v = transfer::operand(&mut em.cx(), body, st, op)?.flat();
        if v.fns
            .iter()
            .any(|f| matches!(f, FnVal::Closure(_) | FnVal::Made(_, _)))
        {
            refs.extend(v.refs);
        } else if v.fns.iter().any(|f| {
            matches!(
                f,
                FnVal::Unknown | FnVal::ParamResult(_) | FnVal::CaptureResult(_)
            )
        }) {
            // A result of a value of the interface can have an environment in
            // a place of the caller, which other code of the caller changes
            // (`fs.push(f()); g(); fs[0]`, hole hunt round 86): the caller
            // checks it (`Role::Gret`).
            // A value that the node does not know: a clause gets one from a
            // closure that another function made (hole hunt round 40). The
            // place of the caller is the environment of code of a caller, and
            // no change here reaches it.
            refs.extend(v.refs.into_iter().filter(|&q| {
                let root = em.facts.place(q).root;
                !matches!(em.roots.role(root), Some(super::alpha::Role::Caller))
            }));
        }
    }
    if !changed.is_empty() {
        for i in 0..args.len() {
            let node = (body, em.at.0);
            let v = transfer::arg_results(&mut em.cx(), node, st, params, args, i)?;
            refs.extend(v.refs);
        }
    }
    refs.sort();
    refs.dedup();
    if refs.is_empty() {
        return Ok(());
    }
    let mut done: Vec<PlaceId> = Vec::new();
    for &q in changed {
        if done.contains(&q) {
            continue;
        }
        done.push(q);
        let Some((k, _)) = em.roots.path_of(em.facts, q) else {
            // A place that no local owns: its heap slot holds them, and the
            // W0204 store check gets them (stage F13).
            if behind {
                store(em, r, q, &refs, at, true, None);
            }
            continue;
        };
        let holds =
            em.p.bodies
                .get(k.0.index())
                .and_then(|b| b.locals.get(k.1.index()))
                .is_some_and(|d| crate::props::ir_has_fns(em.tys, d.ty));
        if holds {
            store(em, r, q, &refs, at, false, None);
        }
    }
    Ok(())
}

/// The callee frame roots `frames` end at `FrameEnd` and on each abort path.
fn end_frames(em: &mut Em<'_>, nodes: &CallNodes, frames: &[VarId]) {
    for &v in frames {
        if let Some(fe) = nodes.frame_end {
            em.apply(fe, kernel::end(&[v], false));
        }
        for &a in &nodes.aborts {
            em.apply(a, kernel::end(&[v], false));
        }
    }
}

/// The `U` variables of the place fields at or below the source `src` (of
/// body `mb`) of capture `k` that the closure of summary `sum` reads: a read
/// place of the root `Capture(k)` whose steps overlap the path of the field.
///
/// # Errors
///
/// Returns [`AlphaError::BadPlace`] if the local does not exist.
fn read_fields(
    em: &Em<'_>,
    sum: &crate::analysis::summary::Summary,
    k: u32,
    mb: BodyId,
    src: &Place,
) -> Result<Vec<VarId>, AlphaError> {
    use crate::analysis::summary::{IRoot, IStep};
    use weft_facts::StepKind;
    let key = transfer::key(em.p, mb, src.local)?;
    let reads: Vec<&[IStep]> = sum
        .reads
        .iter()
        .filter(|r| r.root == IRoot::Capture(k))
        .map(|r| r.steps.as_slice())
        .collect();
    if reads.is_empty() {
        return Ok(Vec::new());
    }
    let mut out = Vec::new();
    for (kind, proj, v) in em.vars.parts_of(key.0, key.1) {
        if *kind != PartKind::U || !is_prefix(&src.proj, proj) {
            continue;
        }
        let rel = proj.get(src.proj.len()..).unwrap_or(&[]);
        let kinds: Vec<Option<StepKind>> = rel
            .iter()
            .map(|p| match p {
                Proj::Field(f) => Some(StepKind::Field { id: f.0 }),
                Proj::Variant(x) => Some(StepKind::Variant { id: x.0 }),
                Proj::Deref(weft_ir::DerefKind::Box) => Some(StepKind::Deref),
                _ => None,
            })
            .collect();
        let overlaps = |steps: &[IStep]| {
            for (a, b) in steps.iter().zip(&kinds) {
                match (a, b) {
                    (IStep::Wild, _) | (_, None) => return true,
                    (IStep::Step(s, _), Some(k)) if s.kind == *k => {}
                    _ => return false,
                }
            }
            true
        };
        if reads.iter().any(|r| overlaps(r)) {
            out.push(*v);
        }
    }
    Ok(out)
}

/// The entry node `n` of a closure body: the parameters bind as in
/// [`entry`], and the `E` variable of each `ByMove` capture binds to its
/// value in the environment `env` (`docs/ir.md` 6.5).
///
/// # Errors
///
/// The errors of [`entry`].
pub fn closure_entry(em: &mut Em<'_>, n: NodeId, params: &[(LocalId, Tree)], env: &Tree) -> R {
    entry(em, n, params)?;
    let Some((_, decl)) = em.p.closure_of(em.body) else {
        return Ok(());
    };
    for (k, cap) in decl.captures.iter().enumerate() {
        if cap.mode != weft_ir::CaptureMode::ByMove {
            continue;
        }
        let k = u32::try_from(k).unwrap_or(u32::MAX);
        let Some(e) = em.vars.get(&VarKey::E(em.body, k)) else {
            continue;
        };
        let v = env.get(&[PathStep::Field(k)]).flat();
        em.facts.rebound_at.push((e, n));
        if v.empty {
            em.facts.empty_at.push((e, n));
        }
        let refs: Vec<PlaceId> = v.refs.into_iter().collect();
        let f = kernel::copy_ref(&[e], &refs);
        em.facts.points_into.extend(f.points_into);
    }
    Ok(())
}

/// A `Perform` through the capability of a caller: an operation of a caller
/// (`crate::analysis::unknown`, map N1). Its nodes are `Main` and `Ret`
/// (`docs/ir.md` 6.2).
///
/// - `Main`: the operands; `reads_at`, `call_arg`, `lends_mut` and
///   `call_mut` of the places of each reference argument (the clause gets
///   them and can change them, W0312 compares them); `call_arg` of the
///   places of the references of a by-value argument; `reads_at` and
///   `lends_mut` of the places of the callers; `escapes_at` of the effect;
///   `may_abort`; `multi_at` for a `multi` operation.
/// - `Ret`: the result binds to `dest`.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a perform through a capability of a
/// local handler and for a function value in an argument (stage F14), and
/// the errors of α.
pub fn perform(em: &mut Em<'_>, nodes: &CallNodes, st: &State, t: &TermKind) -> R {
    let TermKind::Perform {
        cap,
        op,
        args,
        dest,
        ..
    } = t
    else {
        return Err(AlphaError::Later(
            "a perform through a capability of a handler (stage F14)",
        ));
    };
    let body = em.body;
    // A capability that the closure captures (plan stage F16): an operation
    // of a handler outside the closure. The effect does not leave the
    // function: the node that runs the closure runs the clause.
    let (e, captured): (weft_ir::EffectId, Option<u32>) = match cap {
        weft_ir::CapOperand::Row(e) => (*e, None),
        weft_ir::CapOperand::Local(c) => {
            // A handler with no clause for the operation passes it on to a
            // caller (stage R0d): a perform through the row.
            if let Some(e) = crate::analysis::clause::passes_to_caller(em.p, body, c, *op) {
                (e, None)
            } else if let Some((k, e)) =
                crate::analysis::clause::passes_to_capture(em.p, body, c, *op)
            {
                // The operation passes on out of the closure through the
                // capture `k` (stage R0d): as a perform through it.
                let id = em
                    .tys
                    .effects()
                    .get(e.index())
                    .map(|d| d.identity.clone())
                    .unwrap_or_default();
                em.hx.cap_performs.push((nodes.main, k, id));
                (e, Some(k))
            } else {
                let Some((k, e)) = crate::analysis::clause::captured_cap(em.p, em.tys, body, c)
                else {
                    return Err(AlphaError::Later(
                        "a perform through a capability of a handler (stage F14)",
                    ));
                };
                // The handler of the capture passes the operation on, and no
                // local handler serves it: the effect leaves the function
                // through the row too.
                let served = super::alpha::unit_closure(em.p, body)
                    .and_then(|cb| em.p.closure_of(cb))
                    .and_then(|(cl, _)| crate::analysis::clause::capture_handler(em.p, cl, k))
                    .and_then(|h| crate::analysis::clause::serving(em.p, h, *op));
                if served.is_none() {
                    (e, None)
                } else {
                    let id = em
                        .tys
                        .effects()
                        .get(e.index())
                        .map(|d| d.identity.clone())
                        .unwrap_or_default();
                    em.hx.cap_performs.push((nodes.main, k, id));
                    (e, Some(k))
                }
            }
        }
    };
    // A handler of a caller can run a function value of an argument, drop
    // it, keep it or run it more than once: the clause is code of a caller
    // that gets the arguments (stage R0h, C2). A clause of a local handler
    // that a captured capability runs in the closure keeps the old pipeline.
    let code = transfer::op_fn_args(&mut em.cx(), body, st, (e, *op), args)?;
    if code.is_some() && captured.is_some() {
        if !transfer::weak_row_ops() {
            return Err(AlphaError::Later(OP_FN_ARGS));
        }
        // The weak form (stage R0k-a2): the clause is code of a caller that
        // runs the values. The summary of the closure must apply at no run
        // where the handler serves the operation (`transfer::note_weak_call`):
        // each such run has a copy of the closure body.
        let id = em
            .tys
            .effects()
            .get(e.index())
            .map(|d| d.identity.clone())
            .unwrap_or_default();
        if let Some(k) = transfer::weak_owner(em.p, body) {
            transfer::note_weak(k, &id);
        }
    }
    let through = match cap {
        weft_ir::CapOperand::Row(_) => None,
        weft_ir::CapOperand::Local(c) => Some(c),
    };
    let out =
        crate::analysis::unknown::op_of_caller(&mut em.cx(), body, st, (through, e, *op), args)?;
    let n = nodes.main;
    // The perform reads the capability: a field of the environment for a
    // captured capability (stage R0d), or a capability local.
    if let weft_ir::CapOperand::Local(c) = cap {
        operand_moves(em, n, st, &Operand::Copy(c.clone()), false, false)?;
    }
    // The run of the code of the clause moves the arguments itself.
    if code.is_none() {
        for op in args {
            operand_moves(em, n, st, op, false, true)?;
            // The handler can read through the argument (hole N1).
            let v = transfer::operand(&mut em.cx(), body, st, op)?;
            let refs = named_refs(em, v.flat().refs);
            deep_uses(em, n, st, op, &refs)?;
        }
    }
    for (i, ps) in out.args.iter().enumerate() {
        let root = crate::roots::param(i);
        for &p in ps {
            em.facts.reads_at.push((n, p));
            em.facts.call_arg.push((n, p, root));
            em.facts.lends_mut.push((n, p));
            em.facts.call_mut.push((n, p, root));
        }
    }
    for (i, ps) in out.values.iter().enumerate() {
        let root = crate::roots::fn_arg(i);
        em.facts.call_arg.extend(ps.iter().map(|&p| (n, p, root)));
    }
    let lent: Vec<PlaceId> = out.args.iter().flatten().copied().collect();
    let mut given: Vec<PlaceId> = lent
        .iter()
        .chain(out.values.iter().flatten())
        .copied()
        .collect();
    given.extend(crate::analysis::apply::held_closure(
        &mut em.cx(),
        st,
        &given,
    ));
    em.hx.op_places.at.push((n, given));
    if let Some(d) = em.tys.effects().get(e.index()) {
        em.hx.op_places.acts.push((n, d.identity.clone()));
    }
    gets_linear(em, n, st, &lent);
    em.facts.reads_at.push((n, out.caller));
    em.facts.lends_mut.push((n, out.caller));
    if captured.is_none() {
        em.facts.escapes_at.push((n, out.effect.clone()));
        // A perform performs the effect one time.
        let one = crate::analysis::clause::SiteCount::perform(op.0);
        em.hx
            .perform_counts
            .entry((n, out.effect.clone()))
            .and_modify(|x| x.add(&one))
            .or_insert(one);
    }
    if nodes.may_abort {
        em.facts.may_abort.push(n);
    }
    if out.multi {
        em.facts.multi_at.push(n);
    }
    // A perform through a captured capability runs the clause of the
    // handler while the closure waits: the node gets the code of the clause
    // before its resume points too (plan stage F16), with the parameters of
    // the clause on the places of the arguments.
    if let Some(k) = captured {
        clause_run_in_closure(em, n, st, k, (*op, args))?;
    }
    match code {
        // The code of the clause runs the values of the arguments; the
        // result is the result of the operation or one of the values.
        Some(ty) => {
            let block = em.at.0;
            let v = transfer::op_value_out(&mut em.cx(), (body, block), st, &ty, args)?;
            let ret = Tree::leaf(out.ret.flat().joined(&v.ret.flat()));
            let origin =
                em.p.body(body)
                    .and_then(|b| b.blocks.get(block.index()))
                    .map_or_else(weft_ir::Span::default, |b| b.term.origin.span);
            value_run(
                em,
                nodes,
                st,
                block,
                (&v, &ret),
                None,
                &ty.params,
                (args, dest, origin),
            )?;
            // The code of the clause that is not known is not code of this
            // body: its frame is no frame of a value that the body gives.
            let unknown = crate::analysis::apply::RunKind::Unknown;
            let gives =
                |a: &transfer::Applied| a.kind != unknown && !a.code && a.summary.gives_frame;
            if !v.apps.iter().any(gives) {
                em.hx.cap_given.retain(|&(x, q)| x != n || q.is_some());
            }
        }
        None => {
            if let Some(r) = nodes.ret {
                held_refs(em, r, st, args)?;
                bind_dest(em, r, st, dest, &out.ret)?;
            }
        }
    }
    Ok(())
}

/// Why a perform through a captured capability of a local handler with a
/// function value in an argument is not in scope (stage R0h: the clause runs
/// in the closure, `clause_run_in_closure`, with no function values).
const OP_FN_ARGS: &str = "a function value that an operation gives to a handler (stage F14)";

/// The type parameters that make the closures of the value `v` linear in a
/// generic body (`crate::props::GenericBody`, `docs/ir.md` 6.7): empty if
/// no generic body is live, or if a closure of `v` is linear with no type
/// parameter (a `ByMove` capture of a linear type, or a capture of a local
/// whose closures are linear by the builder).
pub(crate) fn fns_generic(em: &mut Em<'_>, v: &crate::analysis::AbsVal) -> Vec<u32> {
    if !crate::props::params_linear() {
        return Vec::new();
    }
    let mut out = std::collections::BTreeSet::new();
    for fv in &v.fns {
        let (crate::analysis::FnVal::Closure(c) | crate::analysis::FnVal::Made(c, _)) = fv else {
            continue;
        };
        let Some(decl) = em.p.closures.get(c.index()) else {
            return Vec::new();
        };
        for (k, cap) in decl.captures.iter().enumerate() {
            if cap.mode != weft_ir::CaptureMode::ByMove {
                continue;
            }
            let k = u32::try_from(k).unwrap_or(u32::MAX);
            let Some(t) = super::alpha::capture_ty(em.p, em.tys, *c, k) else {
                return Vec::new();
            };
            if crate::props::ir_strict_linear(em.tys, t) {
                return Vec::new();
            }
            if crate::props::ir_has_fns(em.tys, t) {
                // A function value of the maker: the builder joins the modes
                // of its closures into the props of the local.
                let src =
                    em.p.bodies
                        .get(decl.maker.index())
                        .and_then(|b| b.locals.get(cap.source.local.index()));
                if src.is_some_and(|d| d.props.linear) {
                    return Vec::new();
                }
                if src.is_some_and(|d| d.props.generic) {
                    out.extend(all_params(em.tys, t));
                }
            }
            out.extend(crate::props::ir_linear_params(em.tys, t));
        }
    }
    out.into_iter().collect()
}

/// Each type parameter that type `t` names.
fn all_params(tys: &TyTable, t: TyId) -> Vec<u32> {
    let mut out = Vec::new();
    let mut work = vec![t];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(x) = work.pop() {
        if !seen.insert(x) {
            continue;
        }
        match tys.try_get(x) {
            Some(Ty::Param(j)) => out.push(*j),
            Some(Ty::Tuple(ts) | Ty::Adt(_, ts)) => work.extend(ts.iter().copied()),
            Some(Ty::Array(y, _) | Ty::Slice(y) | Ty::Ref(y) | Ty::Iter(y)) => work.push(*y),
            Some(Ty::Cont(a, b)) => work.extend([*a, *b]),
            Some(Ty::Fn(f)) => {
                work.extend(f.params.iter().copied());
                work.push(f.ret);
            }
            _ => {}
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// The function parts of the value of operand `op` of body `body` in state
/// `st`: the join of the parts of its tree whose types have a function part.
/// A part of the value with no function part (a linear value with its own
/// `on abort`, data) does not count. A part whose type the tree does not
/// show joins as a whole.
///
/// The flag is true if the cleanup chain of the callee does not drop the
/// function parts: `declared`, the type of the parameter in the callee, is
/// linear and not a function type. Then the chain finishes only the linear
/// parts of the value (`UnwindValue` of each part, `docs/ir.md` 5.1.6), and
/// no `on abort` of a capture of a closure in another part runs (as class
/// H-LIN of the review of stage F13). A type that is not linear drops as a
/// whole, and the drop of a closure runs the `on abort` functions of its
/// captures.
///
/// # Errors
///
/// The errors of α.
fn fn_parts(
    em: &mut Em<'_>,
    (body, st): (BodyId, &State),
    op: &Operand,
    (declared, only): (TyId, Option<u32>),
) -> Result<(crate::analysis::AbsVal, bool), AlphaError> {
    let inside =
        !matches!(em.tys.try_get(declared), Some(Ty::Fn(_))) && ir_props(em.tys, declared).linear;
    let tree = transfer::operand(&mut em.cx(), body, st, op)?;
    let ty = match op {
        Operand::Copy(q) | Operand::Move(q) => transfer::place_ty(&mut em.cx(), body, q)?,
        Operand::Const(_) => return Ok((tree.flat(), inside)),
    };
    let v = match only {
        Some(j) => param_fn_parts(em, &tree, ty, (declared, j), 0),
        None => fn_parts_of(em, &tree, ty),
    };
    Ok((v, inside))
}

/// [`fn_parts_of`] of only the parts of the tree `tree` (a value of type
/// `ty`) that the type parameter `j` of the declared type `decl` gives. A
/// part whose declared type has no linear part of `j` does not count. A part
/// that the declared type does not show part by part joins as a whole.
/// `depth` stops a type that grows.
fn param_fn_parts(
    em: &mut Em<'_>,
    tree: &Tree,
    ty: TyId,
    (decl, j): (TyId, u32),
    depth: u32,
) -> crate::analysis::AbsVal {
    if matches!(em.tys.try_get(decl), Some(Ty::Param(k)) if *k == j) {
        return fn_parts_of(em, tree, ty);
    }
    if depth > 64 || !crate::props::ir_part_linear_params(em.tys, decl).contains(&j) {
        return crate::analysis::AbsVal::none();
    }
    let pair = (em.tys.try_get(ty).cloned(), em.tys.try_get(decl).cloned());
    let (ts, ds) = match pair {
        (Some(Ty::Tuple(ts)), Some(Ty::Tuple(ds))) if ts.len() == ds.len() => (ts, ds),
        (Some(Ty::Adt(a, args)), Some(Ty::Adt(b, dargs))) if a == b => {
            let kind = em.tys.adts().get(a.index()).map(|x| x.kind.clone());
            match kind {
                Some(AdtKind::Struct(fs)) => {
                    let ts = fs.iter().map(|f| subst(em.tys, f.ty, &args)).collect();
                    let ds = fs.iter().map(|f| subst(em.tys, f.ty, &dargs)).collect();
                    (ts, ds)
                }
                // An enum: each variant has a payload of fields.
                Some(AdtKind::Enum(vs)) => {
                    // The top of the tree can hold a payload of any variant.
                    let mut v = agg_top(tree);
                    for (step, kid) in &tree.kids {
                        let var = match step {
                            PathStep::Variant(n) => vs.get(*n as usize),
                            PathStep::Field(_) => None,
                        };
                        let Some(var) = var else {
                            v.join(&kid.flat());
                            continue;
                        };
                        let ts: Vec<TyId> = var
                            .fields
                            .iter()
                            .map(|&f| subst(em.tys, f, &args))
                            .collect();
                        let ds: Vec<TyId> = var
                            .fields
                            .iter()
                            .map(|&f| subst(em.tys, f, &dargs))
                            .collect();
                        v.join(&param_fields(em, kid, (&ts, &ds), j, depth));
                    }
                    return v;
                }
                _ => return fn_parts_of(em, tree, ty),
            }
        }
        _ => return fn_parts_of(em, tree, ty),
    };
    param_fields(em, tree, (&ts, &ds), j, depth)
}

/// [`param_fn_parts`] of the fields of the tree `tree`: field `k` has the
/// type `ts[k]` and the declared type `ds[k]`. A field with no kid in the
/// tree has the value of the top of the tree.
fn param_fields(
    em: &mut Em<'_>,
    tree: &Tree,
    (ts, ds): (&[TyId], &[TyId]),
    j: u32,
    depth: u32,
) -> crate::analysis::AbsVal {
    let mut v = crate::analysis::AbsVal::none();
    let mut fields = 0_usize;
    let mut seen = BTreeSet::new();
    for (step, kid) in &tree.kids {
        let part = match step {
            PathStep::Field(k) => {
                seen.insert(*k);
                match (ts.get(*k as usize), ds.get(*k as usize)) {
                    (Some(&t), Some(&d)) => param_fn_parts(em, kid, t, (d, j), depth + 1),
                    _ => kid.flat(),
                }
            }
            PathStep::Variant(_) => kid.flat(),
        };
        if !part.fns.is_empty() {
            fields = fields.saturating_add(1);
        }
        v.join(&part);
    }
    // A field with no kid: its value is in the top of the tree. Count the
    // top if such a field can hold a part of `j`.
    let open = ds.iter().enumerate().any(|(k, &d)| {
        u32::try_from(k).is_ok_and(|k| !seen.contains(&k))
            && crate::props::ir_part_linear_params(em.tys, d).contains(&j)
    });
    if open {
        let top = agg_top(tree);
        if !top.fns.is_empty() {
            fields = fields.saturating_add(1);
        }
        v.join(&top);
    }
    v.many |= fields > 1;
    v
}

/// The top of a node of tree `t` of an aggregate, for [`fn_parts_of`]: a top
/// with no function value holds no closure, so its `linear` (a struct that
/// is linear by its type) does not count.
fn agg_top(t: &Tree) -> crate::analysis::AbsVal {
    let mut v = t.top.clone();
    if v.fns.is_empty() {
        v.linear = false;
    }
    v
}

/// [`fn_parts`] of the tree `tree` of a value of type `ty`.
fn fn_parts_of(em: &mut Em<'_>, tree: &Tree, ty: TyId) -> crate::analysis::AbsVal {
    if !crate::props::ir_has_fns(em.tys, ty) {
        return crate::analysis::AbsVal::none();
    }
    match em.tys.try_get(ty).cloned() {
        Some(Ty::Tuple(ts)) => fields_fn_parts(em, tree, &ts),
        Some(Ty::Adt(a, args)) => {
            let kind = em.tys.adts().get(a.index()).map(|x| x.kind.clone());
            match kind {
                Some(AdtKind::Struct(fs)) => {
                    let ts: Vec<TyId> = fs.iter().map(|f| subst(em.tys, f.ty, &args)).collect();
                    fields_fn_parts(em, tree, &ts)
                }
                // Each variant has a payload of fields.
                Some(AdtKind::Enum(vs)) => {
                    let mut v = agg_top(tree);
                    for (step, kid) in &tree.kids {
                        let var = match step {
                            PathStep::Variant(n) => vs.get(*n as usize),
                            PathStep::Field(_) => None,
                        };
                        let Some(var) = var else {
                            v.join(&kid.flat());
                            continue;
                        };
                        let ts: Vec<TyId> = var
                            .fields
                            .iter()
                            .map(|&f| subst(em.tys, f, &args))
                            .collect();
                        v.join(&fields_fn_parts(em, kid, &ts));
                    }
                    v
                }
                _ => tree.flat(),
            }
        }
        _ => tree.flat(),
    }
}

/// [`fn_parts_of`] of the tree `tree` of a value whose field `k` has type
/// `ts[k]`. As [`Tree::flat`], two fields with function values make a value
/// that holds more than one (`many`).
fn fields_fn_parts(em: &mut Em<'_>, tree: &Tree, ts: &[TyId]) -> crate::analysis::AbsVal {
    let mut v = agg_top(tree);
    let mut fields = 0_usize;
    for (step, kid) in &tree.kids {
        let t = match step {
            PathStep::Field(k) => ts.get(*k as usize).copied(),
            PathStep::Variant(_) => None,
        };
        let part = match t {
            Some(t) => fn_parts_of(em, kid, t),
            None => kid.flat(),
        };
        if !part.fns.is_empty() {
            fields = fields.saturating_add(1);
        }
        v.join(&part);
    }
    v.many |= fields > 1;
    v
}

/// True if each linear closure that the value `v` can be finishes its linear
/// captures with their `on abort` functions (the props of a closure,
/// `docs/ir.md` 5.22): `has_on_abort` of a variable that holds it.
fn closure_on_abort(em: &mut Em<'_>, v: &crate::analysis::AbsVal) -> bool {
    let mut any = false;
    for fv in &v.fns {
        let (crate::analysis::FnVal::Closure(c) | crate::analysis::FnVal::Made(c, _)) = fv else {
            continue;
        };
        let Some(decl) = em.p.closures.get(c.index()) else {
            return false;
        };
        for (k, cap) in decl.captures.iter().enumerate() {
            if cap.mode != weft_ir::CaptureMode::ByMove {
                continue;
            }
            let k = u32::try_from(k).unwrap_or(u32::MAX);
            let Some(t) = super::alpha::capture_ty(em.p, em.tys, *c, k) else {
                return false;
            };
            let props = ir_props(em.tys, t);
            if props.linear && !props.on_abort {
                return false;
            }
            any |= props.linear;
        }
    }
    any
}

/// The `E` variable of a `ByMove` capture of closure `c` whose type has a
/// function part (and is not linear by its type) gets the flags of a linear
/// value if the operand of the capture in `ops` holds a linear closure: the
/// closure body must run or move it on each path (hole H5 of the review of
/// the ABC preview: `|| { if c { k() } }`).
///
/// # Errors
///
/// The errors of α.
fn linear_fn_captures(em: &mut Em<'_>, st: &State, c: weft_ir::ClosureId, ops: &[Operand]) -> R {
    let Some(decl) = em.p.closures.get(c.index()).cloned() else {
        return Ok(());
    };
    let body = em.body;
    for (k, (cap, op)) in decl.captures.iter().zip(ops).enumerate() {
        if cap.mode != weft_ir::CaptureMode::ByMove {
            continue;
        }
        let k = u32::try_from(k).unwrap_or(u32::MAX);
        let fnty = super::alpha::capture_ty(em.p, em.tys, c, k).is_some_and(|t| {
            crate::props::ir_has_fns(em.tys, t) && !crate::props::ir_maybe_linear(em.tys, t)
        });
        if !fnty {
            continue;
        }
        let v = transfer::operand(&mut em.cx(), body, st, op)?.flat();
        if !v.linear {
            continue;
        }
        let on_abort = closure_on_abort(em, &v);
        let generic = fns_generic(em, &v);
        let Some(e) = em.vars.get(&VarKey::E(decl.body, k)) else {
            continue;
        };
        if let Some(info) = em.facts.vars.get_mut(e.index()) {
            if info.flags.linear {
                info.flags.has_on_abort &= on_abort;
                if generic.is_empty() {
                    info.generic.linear.clear();
                }
            } else {
                info.flags.linear = true;
                info.flags.has_on_abort = on_abort;
                info.generic.linear = generic;
            }
        }
    }
    Ok(())
}

/// The local with key `k` gets a linear closure value `v` (stage F11): a
/// local whose type has a function part holds a linear value by its value,
/// not by its type, so its variable `S` gets the flags `linear` and
/// `has_on_abort` (W0601 at its end, W0602 across an abort).
pub(crate) fn mark_fn_linear(em: &mut Em<'_>, k: Key, v: &crate::analysis::AbsVal) {
    mark_fn_linear_in(em, k, v, false);
}

/// [`mark_fn_linear`] for a linear closure that can be `inside` a part of
/// the value (a field, an element, a payload: `cb.f = || rollback(t)`). The
/// unwinder drops the value of the local, and the drop of an aggregate does
/// not run the `on abort` functions of the captures of a closure in it, so
/// the variable gets no `has_on_abort` (W0602 across an abort; class H-LIN
/// of the review of stage F13).
fn mark_fn_linear_in(em: &mut Em<'_>, k: Key, v: &crate::analysis::AbsVal, inside: bool) {
    if !v.linear {
        return;
    }
    let fnty = em
        .p
        .bodies
        .get(k.0.index())
        .and_then(|b| b.locals.get(k.1.index()))
        .is_some_and(|d| {
            crate::props::ir_has_fns(em.tys, d.ty) && !crate::props::ir_maybe_linear(em.tys, d.ty)
        });
    if !fnty {
        return;
    }
    let on_abort = !inside && closure_on_abort(em, v);
    let Some(var) = em.s_var(k) else {
        return;
    };
    let generic = fns_generic(em, v);
    if let Some(info) = em.facts.vars.get_mut(var.index()) {
        if info.flags.linear {
            info.flags.has_on_abort &= on_abort;
            // A value that is linear with no type parameter stays so.
            if generic.is_empty() {
                info.generic.linear.clear();
            } else if !info.generic.linear.is_empty() {
                info.generic.linear.extend(generic);
                info.generic.linear.sort_unstable();
                info.generic.linear.dedup();
            }
        } else {
            info.flags.linear = true;
            info.flags.has_on_abort = on_abort;
            info.generic.linear = generic;
        }
    }
}

/// True if the value `v` can be a `once` closure.
fn once_fns(em: &Em<'_>, v: &crate::analysis::AbsVal) -> bool {
    v.fns.iter().any(|f| transfer::once_value(em.p, f))
}

/// The local with key `k` gets the value `v` (holes C1-HA and C1-HB, stage
/// C1.6). If `v` can be a `once` closure and the type of the local has a
/// function part, the variable `S` of the local gets `once_var`: a `multi`
/// resume would run the closure two times (W0503).
///
/// The analysis gives the value. So the flag holds for each form that puts
/// the closure into the local: a destructure of a result, a projection of a
/// call, a binding of a `match` arm, a store into a field, an element, a
/// payload, or a place behind a `Box`, and a store of a callee. The
/// properties of the binding come from the old analysis, and it does not
/// follow each of these forms.
fn mark_fn_once(em: &mut Em<'_>, k: Key, v: &crate::analysis::AbsVal) {
    if !once_fns(em, v) {
        return;
    }
    let fnty =
        em.p.bodies
            .get(k.0.index())
            .and_then(|b| b.locals.get(k.1.index()))
            .is_some_and(|d| crate::props::ir_has_fns(em.tys, d.ty));
    if !fnty {
        return;
    }
    let Some(var) = em.s_var(k) else {
        return;
    };
    if let Some(info) = em.facts.vars.get_mut(var.index()) {
        info.flags.once = true;
    }
}

/// The places `put_fns` that a callee puts closures into (part `put_fns`,
/// stage F13): a closure that the callee made with a linear capture
/// (`ks.push(|| rollback(t))` in `fn add(ks: &Vec<fn()>, t: Tx)`) is a linear
/// value there, so the local of the place gets the flags of a linear value
/// ([`mark_fn_linear`]): W0601 if it can go out of scope with the closure
/// (a hole of stage F13 that the rerun of the review sets found,
/// `ah6/h6_08`). A `once` closure there gives the local `once_var`
/// ([`mark_fn_once`]).
fn put_linear(
    em: &mut Em<'_>,
    put_fns: &[(PlaceId, std::collections::BTreeSet<crate::analysis::FnVal>)],
) {
    for (q, fns) in put_fns {
        // A `once` closure that the callee puts into a place of a local
        // (hole C1-HB, stage C1.6).
        if let Some((k, _)) = em.roots.path_of(em.facts, *q) {
            let mut v = crate::analysis::AbsVal::none();
            v.fns.clone_from(fns);
            mark_fn_once(em, k, &v);
        }
        let linear = fns.iter().any(|f| match f {
            crate::analysis::FnVal::Made(c, _) | crate::analysis::FnVal::Closure(c) => {
                linear_captures(em, *c)
            }
            _ => false,
        });
        if !linear {
            continue;
        }
        let Some((k, _)) = em.roots.path_of(em.facts, *q) else {
            continue;
        };
        let mut v = crate::analysis::AbsVal::of_type(true);
        v.fns.clone_from(fns);
        mark_fn_linear(em, k, &v);
    }
}

/// True if closure `c` moves a value that can be linear into its
/// environment (a `ByMove` capture of a type that can be linear).
fn linear_captures(em: &mut Em<'_>, c: weft_ir::ClosureId) -> bool {
    let Some(decl) = em.p.closures.get(c.index()) else {
        return false;
    };
    (0..decl.captures.len()).any(|k| {
        decl.captures.get(k).is_some_and(|cap| {
            cap.mode == weft_ir::CaptureMode::ByMove
                && super::alpha::capture_ty(em.p, em.tys, c, u32::try_from(k).unwrap_or(u32::MAX))
                    .is_some_and(|t| crate::props::ir_maybe_linear(em.tys, t))
        })
    })
}

/// A run node `n` with the arguments `args` that changes the places
/// `changed`: a linear closure in an argument can go into a changed place
/// (`v.push(|| rollback(tx))`), so each local of a type with a function part
/// there gets the flags of a linear value ([`mark_fn_linear`]). A `once`
/// closure in an argument gives such a local `once_var` ([`mark_fn_once`]).
///
/// `params` has the declared types of the parameters of a callee that is an
/// item: what an argument gives back can go there too
/// ([`transfer::arg_results`]).
///
/// If summary `sum` of the callee names each value that it stores (part
/// `put_fns`), the other arguments go into no place (`fn f(w: &Vec<fn()>, g:
/// fn()) { g(); w.push(item) }`).
///
/// # Errors
///
/// The errors of α.
fn fn_linear_args(
    em: &mut Em<'_>,
    st: &State,
    args: &[Operand],
    changed: &[PlaceId],
    sum: &crate::analysis::summary::Summary,
    params: &[TyId],
) -> R {
    use crate::analysis::summary::RetFn;
    let body = em.body;
    let stored: Vec<&RetFn> = sum.put_fns.iter().flat_map(|(_, fs)| fs).collect();
    let named = !stored.is_empty()
        && !sum.unknown_runs
        && stored.iter().all(|f| match f {
            RetFn::Item(..) | RetFn::Param(_) => true,
            RetFn::Made(c) => {
                em.p.closures
                    .get(c.index())
                    .is_some_and(|d| d.captures.is_empty())
            }
            RetFn::Capture(_) | RetFn::Unknown => false,
        });
    let mut v = crate::analysis::AbsVal::none();
    let mut once = crate::analysis::AbsVal::none();
    for (i, op) in (0..).zip(args) {
        let (Operand::Copy(q) | Operand::Move(q)) = op else {
            continue;
        };
        if named && !stored.contains(&&RetFn::Param(i)) {
            continue;
        }
        if !em
            .place_ty(q)
            .is_some_and(|t| crate::props::ir_has_fns(em.tys, t))
        {
            continue;
        }
        let mut x = transfer::operand(&mut em.cx(), body, st, op)?.flat();
        if !changed.is_empty() {
            let at = (body, em.at.0);
            x.join(&transfer::arg_results(
                &mut em.cx(),
                at,
                st,
                params,
                args,
                i as usize,
            )?);
        }
        if once_fns(em, &x) {
            once.join(&x);
        }
        if x.linear {
            v.join(&x);
        }
    }
    if !v.linear && once.fns.is_empty() {
        return Ok(());
    }
    let keys: Vec<Key> = changed
        .iter()
        .filter_map(|&q| em.roots.path_of(em.facts, q).map(|(k, _)| k))
        .collect();
    for k in keys {
        // A `once` closure can go into a changed place too (hole C1-HB,
        // stage C1.6).
        mark_fn_once(em, k, &once);
        if v.linear {
            mark_fn_linear(em, k, &v);
        }
    }
    Ok(())
}

/// A run node `n` that changes the places `changed` (the callee, or a clause
/// of a caller, can put a linear value there and keep the old value, as
/// `Vec.push`): a local that can hold a linear value and holds none in the
/// state `st` before the node gets `overwrites(S(l), n)`, so its linear value
/// is live after the node (W0601 at its end). A local that can hold one
/// already is live: the node is no overwrite of it.
pub(super) fn gets_linear(em: &mut Em<'_>, n: NodeId, st: &State, changed: &[PlaceId]) {
    gets_linear_but(em, n, st, changed, &[]);
}

/// [`gets_linear`] for each local but the locals `but`.
fn gets_linear_but(em: &mut Em<'_>, n: NodeId, st: &State, changed: &[PlaceId], but: &[Key]) {
    let paths = transfer::can_get_linear(&em.cx(), changed);
    // The locals with a changed place of a function type (`cb.f`): a callee
    // that changes it puts another value there.
    let fn_slots: Vec<Key> = paths
        .iter()
        .filter(|(k, path)| fn_typed(em, *k, path))
        .map(|(k, _)| *k)
        .collect();
    let keys: Vec<Key> = paths.into_iter().map(|(k, _)| k).collect();
    let mut done: Vec<Key> = but.to_vec();
    for k in keys {
        if done.contains(&k) {
            continue;
        }
        done.push(k);
        // In a cycle, a local whose type has a function part (and cannot
        // be linear by its type) can hold none on the first run of the node
        // although the state joins a linear value of the back edge: it
        // starts empty (`Vec.new()`), so the node starts its linear value
        // (hole H6 of the review of the ABC preview: pushes in a loop).
        let fn_part =
            em.p.bodies
                .get(k.0.index())
                .and_then(|b| b.locals.get(k.1.index()))
                .is_some_and(|d| {
                    crate::props::ir_has_fns(em.tys, d.ty)
                        && !crate::props::ir_maybe_linear(em.tys, d.ty)
                });
        let first_run = fn_part && em.cycles.has(em.body, em.at.0);
        // A linear closure in a part of the local with a function type that
        // the node changes: the callee can put another value there and drop
        // the closure (`calm(&cb)` with `cb.f = || print(2)`, class H-LIN of
        // the review of stage F13). A change of a container (`ks.pop()`) is
        // no overwrite.
        let before = st.value(k, &[]).flat();
        if fn_slots.contains(&k) && before.linear && !before.empty {
            if let Some(v) = em.s_var(k) {
                if em.facts.var(v).flags.linear {
                    em.facts.overwrites.push((v, n));
                }
            }
            continue;
        }
        if !before.empty && !first_run {
            continue;
        }
        if let Some(v) = em.s_var(k) {
            em.facts.overwrites.push((v, n));
        }
    }
}

/// True if the part `path` of the local with key `k` has a function type.
fn fn_typed(em: &mut Em<'_>, k: Key, path: &[crate::analysis::PathStep]) -> bool {
    let proj: Vec<Proj> = path
        .iter()
        .map(|s| match s {
            crate::analysis::PathStep::Field(i) => Proj::Field(weft_ir::FieldIdx(*i)),
            crate::analysis::PathStep::Variant(v) => Proj::Variant(weft_ir::VariantIdx(*v)),
        })
        .collect();
    // The local can be one of a body around this one (`handle … in {
    // calm(&cb) }`).
    let t = super::alpha::place_ty(em.p, em.tys, k.0, &Place { local: k.1, proj });
    t.is_some_and(|t| matches!(em.tys.try_get(t), Some(Ty::Fn(..))))
}

/// The callee (or the clause) holds each reference argument until it
/// returns: at the `Ret` node `r`, `uses` of each argument of plain data
/// that holds a reference into a value that another argument moves at
/// `Main` (`f(&v[0], v)`). The move frees the value, so the reference that
/// the callee holds is invalid (W0301 at the call). A reference into a place
/// that the call only changes is the W0312 check (`call_mut`, `call_arg`).
///
/// # Errors
///
/// The errors of α.
fn held_refs(em: &mut Em<'_>, r: NodeId, st: &State, args: &[Operand]) -> R {
    let mut moved: Vec<PlaceId> = Vec::new();
    for op in args {
        let Operand::Move(q) = op else { continue };
        let plain = em.place_ty(q).is_some_and(|t| !em.tys.not_copy(t));
        if !plain {
            moved.extend(em.alpha(st, q)?.places);
        }
    }
    if moved.is_empty() {
        return Ok(());
    }
    let body = em.body;
    for op in args {
        let (Operand::Copy(q) | Operand::Move(q)) = op else {
            continue;
        };
        let Some(t) = em.place_ty(q) else { continue };
        if em.tys.not_copy(t) || !ir_props(em.tys, t).holds_refs {
            continue;
        }
        let refs = transfer::operand(&mut em.cx(), body, st, op)?.flat().refs;
        let hit = refs
            .iter()
            .any(|&p| moved.iter().any(|&m| overlap(em.facts, p, m)));
        if hit {
            let vs = em.vars_of(q)?;
            em.facts.uses.extend(vs.into_iter().map(|v| (v, r)));
        }
    }
    Ok(())
}

/// True if fact place `a` is at or below `b`, or `b` at or below `a`.
fn overlap(facts: &FnFacts, a: PlaceId, b: PlaceId) -> bool {
    let below = |x: PlaceId, y: PlaceId| {
        let mut at = Some(x);
        while let Some(p) = at {
            if p == y {
                return true;
            }
            at = facts.places.get(p.index()).and_then(|i| i.parent);
        }
        false
    };
    below(a, b) || below(b, a)
}

/// The run of the clause of operation `op` of the handler of captured
/// capability `k` at the perform node `n` of a closure body (plan stage
/// F16): the clause runs while the closure waits, with its parameters on the
/// places of the arguments `args` (`crate::analysis::clause::ClauseRun`).
///
/// # Errors
///
/// The errors of σ.
fn clause_run_in_closure(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    k: u32,
    (op, args): (weft_ir::OpIdx, &[Operand]),
) -> R {
    let body = em.body;
    // A perform in a handled body or a clause inside the closure body names
    // the environment of the closure too (stage R0d).
    let Some((c, _)) = super::alpha::unit_closure(em.p, body).and_then(|cb| em.p.closure_of(cb))
    else {
        return Ok(());
    };
    // A handler with no clause for the operation passes it on (stage R0d).
    let Some(h) = crate::analysis::clause::capture_handler(em.p, c, k)
        .and_then(|h| crate::analysis::clause::serving(em.p, h, op))
    else {
        return Ok(());
    };
    let Some(cb) = crate::analysis::clause::clause_of(em.p, h, op) else {
        return Ok(());
    };
    let params: Vec<(weft_ir::TyId, weft_ir::TyId)> =
        em.p.body(cb)
            .map(|b| {
                b.params
                    .iter()
                    .filter_map(|&l| b.local(l).map(|d| (d.ty, d.ty)))
                    .collect()
            })
            .unwrap_or_default();
    let inst = transfer::run_inst(body, em.at.0);
    let s = crate::analysis::apply::sigma_with(&mut em.cx(), body, st, &params, args, inst)?;
    em.hx.runs.push(crate::analysis::clause::ClauseRun {
        node: n,
        handler: h,
        clause: cb,
        post: false,
        args: s.args,
        helds: s.helds,
        deps: s.deps,
        at: body,
        spares: None,
        ins: Vec::new(),
        given: None,
        maker: false,
    });
    Ok(())
}

/// The identity of the standard effect that a scope, a spawn and a `join`
/// perform.
const ASYNC: &str = "Async";

/// The identity of the standard effect `Fail`.
const FAIL: &str = "Fail";

/// Why a task that runs a function value more than once is not in scope:
/// a spawn has no node for the second run (plan stage F19).
const TASK_AGAIN: &str = crate::analysis::clause::CODE_FRAME_MAIN;

/// Why a task that runs the function value of a shared variable that gets
/// a new value is not in scope (plan stage F19).
const TASK_LATE: &str = "a task that runs a function variable that gets a new value";

/// True if the closure value `f` that the task of the terminator at block
/// `at.1` of body `at.0` runs runs a capture that is a shared cell (a
/// `ByRef` or a `Kept` capture) that can get a new whole value while the
/// task can run: the task runs the value of the cell at that time, and the
/// run at the spawn node applies only the values of the cell there.
///
/// Stage R0k-d2: the cell is the variable that the capture names, whole,
/// through the upvar locals and the `Kept` and `ByRef` captures of the
/// makers (`instantiate::whole_cell_of`); a capture that names no such
/// variable (a part of a variable, a place behind a reference) counts as
/// late. A whole write of the cell counts only in the window of the task
/// ([`late_write`]).
fn runs_rebound_cell(
    p: &weft_ir::Program,
    tys: &TyTable,
    f: &FnVal,
    sums: &crate::analysis::Summaries,
    at: (BodyId, weft_ir::BlockId),
) -> bool {
    let (FnVal::Closure(c) | FnVal::Made(c, _)) = f else {
        return false;
    };
    let (Some(decl), Ok(sum)) = (p.closures.get(c.index()), sums.closure(*c)) else {
        return false;
    };
    sum.runs.iter().filter(|r| r.capture).any(|r| {
        let Some(cap) = decl.captures.get(r.param as usize) else {
            return true;
        };
        if !matches!(
            cap.mode,
            weft_ir::CaptureMode::ByRef | weft_ir::CaptureMode::Kept
        ) {
            return false;
        }
        let Some(cell) = super::instantiate::whole_cell_of(p, decl.maker, &cap.source) else {
            return true;
        };
        late_write(p, (tys, sums), cell, at)
    })
}

/// True if a statement or a terminator can give the cell `cell` a new
/// value while the task of the terminator at block `at.1` of body `at.0`
/// can run (stage R0k-d2): a write whose place names the whole cell
/// (`instantiate::whole_cell_of`), an `Assign` or the destination of a
/// terminator, in a body that is not outside the window:
///
/// - A spawn on the scope of its own body (a scope body, through its scope
///   capability) or a `fork`: a body above the body of the terminator does
///   not run while the task can run (it waits at the scope or at the
///   `fork`), so its writes do not count. In the body of the terminator, a
///   write counts if a path from the terminator reaches it (a loop too),
///   and for a spawn the path stops at a `join` of the handle that the spawn
///   gives; a `fork` waits for its branches, so no write of its own body
///   counts.
/// - Each other write counts: a body inside the body of the terminator (a
///   task, a clause, a closure), a body that the code of the window can call
///   or run.
/// - A spawn in a body inside a scope body on the scope of that body (plan
///   stage R0z Z9b, [`outer_window`]): the task can outlive the body of the
///   spawn, up to the end of the scope. The function around the scope waits
///   at the scope, so its writes before the scope do not count. Each other
///   write counts: in the scope body (the closure can run after it), in a
///   body inside the scope body, in another body, and in the function around
///   the scope on a path from the end of the scope (a closure can go out of
///   the scope and spawn there). The variable is late only if the rule of
///   plan stage R0j also finds it late (more than one whole write): each rule
///   alone is sound.
///
/// For any other spawn (for example on a scope capability that a parameter
/// holds, or on a scope whose parent is a closure or a clause) the variable
/// is late if it has more than one whole write (the rule of plan stage R0j).
fn late_write(
    p: &weft_ir::Program,
    (tys, sums): (&TyTable, &crate::analysis::Summaries),
    cell: (BodyId, weft_ir::LocalId),
    (b, k): (BodyId, weft_ir::BlockId),
) -> bool {
    let Some(body) = p.body(b) else {
        return true;
    };
    let Some(term) = body.block(k).map(|x| &x.term.kind) else {
        return true;
    };
    // The window of the task in its own body: `Some(handle)` for a spawn on
    // the scope of the body, `Some(None)` for a `fork`, `None` else.
    let own_scope = |o: &Operand| {
        o.place().is_some_and(|q| {
            q.is_local() && matches!(body.local_kind(q.local), Some(weft_ir::LocalKind::ScopeCap))
        })
    };
    let window: Option<Option<weft_ir::LocalId>> = match term {
        weft_ir::TermKind::Spawn { scope, dest, .. }
            if matches!(body.kind, weft_ir::BodyKind::Scope(_)) && own_scope(scope) =>
        {
            Some(dest.as_ref().filter(|d| d.is_local()).map(|d| d.local))
        }
        weft_ir::TermKind::Fork { .. } => Some(None),
        _ => None,
    };
    let fork = matches!(term, weft_ir::TermKind::Fork { .. });
    // The number of whole writes of the cell in a block.
    let writes = |x: BodyId, blk: &weft_ir::Block| {
        let assigns = blk
            .stmts
            .iter()
            .filter(|s| {
                matches!(&s.kind, weft_ir::StmtKind::Assign(q, _)
                    if super::instantiate::whole_cell_of(p, x, q) == Some(cell))
            })
            .count();
        let dest = blk
            .term
            .kind
            .dest()
            .is_some_and(|q| super::instantiate::whole_cell_of(p, x, q) == Some(cell));
        assigns + usize::from(dest)
    };
    // The blocks of the body of the terminator that a path from it reaches,
    // up to a `join` of the handle of the spawn.
    let mut reached = vec![false; body.blocks.len()];
    let mut work: Vec<weft_ir::BlockId> = term
        .normal_successors()
        .into_iter()
        .chain(term.unwind())
        .collect();
    while let Some(x) = work.pop() {
        match reached.get_mut(x.index()) {
            Some(r) if !*r => *r = true,
            _ => continue,
        }
        let Some(blk) = body.block(x) else { continue };
        let joins = match (&blk.term.kind, window) {
            (weft_ir::TermKind::Join { task, .. }, Some(Some(h))) => {
                task.place().is_some_and(|q| q.is_local() && q.local == h)
            }
            _ => false,
        };
        if !joins {
            work.extend(blk.term.kind.normal_successors());
            work.extend(blk.term.kind.unwind());
        }
    }
    // With no window: more than one whole write (the rule of plan stage
    // R0j: the one write gives the variable its value before the task can
    // read it). With the window of a scope around the body (stage R0z Z9b):
    // that rule and a write in the window.
    let outer = if window.is_none() {
        outer_window(p, (tys, sums), b, term)
    } else {
        None
    };
    let mut all = 0usize;
    let mut in_outer = false;
    for (i, x) in p.bodies.iter().enumerate() {
        let xid = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
        for (bi, blk) in x.blocks.iter().enumerate() {
            let n = writes(xid, blk);
            if n == 0 {
                continue;
            }
            all += n;
            if let Some(o) = &outer {
                in_outer = in_outer || o.counts(p, cell, xid, bi, blk);
            }
            let counts = match window {
                Some(_) if xid != b && crate::analysis::clause::inside(p, b, xid) => false,
                Some(_) if xid == b => !fork && reached.get(bi).copied().unwrap_or(true),
                Some(_) => true,
                None if outer.is_some() => all > 1 && in_outer,
                None => all > 1,
            };
            if counts {
                return true;
            }
        }
    }
    false
}

/// The window of a spawn in a body inside a scope body on the scope of
/// that body (plan stage R0z Z9b): the function body around the scope, and
/// the blocks of it that a path from the end of the scope reaches.
struct OuterWindow {
    /// The function or test body that runs the scope.
    around: BodyId,
    /// The block of the `scope` terminator in `around`.
    at: weft_ir::BlockId,
    /// The blocks of `around` that a path from the end of the scope reaches.
    reached: Vec<bool>,
}

impl OuterWindow {
    /// True if a whole write of `cell` in block `bi` of body `x` counts: a
    /// write in another body than `around`, or a write in `around` on a path
    /// from the end of the scope (the destination of the `scope` terminator
    /// too).
    fn counts(
        &self,
        p: &weft_ir::Program,
        cell: (BodyId, weft_ir::LocalId),
        x: BodyId,
        bi: usize,
        blk: &weft_ir::Block,
    ) -> bool {
        if x != self.around || self.reached.get(bi).copied().unwrap_or(true) {
            return true;
        }
        bi == self.at.index()
            && blk
                .term
                .kind
                .dest()
                .is_some_and(|q| super::instantiate::whole_cell_of(p, x, q) == Some(cell))
    }
}

/// The window of the spawn `term` of body `b` on the scope of a scope body
/// around `b` (plan stage R0z Z9b). `None` if `term` is no such spawn, or
/// if the window is not exact:
///
/// - the scope operand must name the scope capability of a scope body `s`
///   (through the upvar locals and the captures of the makers), and `b` must
///   be inside `s`;
/// - the parent of `s` must be a function or a test body (a closure or a
///   clause around the scope can run again while the task runs: the rule of
///   plan stage R0j stays), with one `scope` terminator of the scope;
/// - no function value can leave the parent (R-ESCAPE, [`can_leave`]): a
///   closure that holds the scope capability can then spawn after the
///   parent returns, and the task runs in the caller, where the facts of the
///   parent do not follow it.
fn outer_window(
    p: &weft_ir::Program,
    (tys, sums): (&TyTable, &crate::analysis::Summaries),
    b: BodyId,
    term: &weft_ir::TermKind,
) -> Option<OuterWindow> {
    let weft_ir::TermKind::Spawn { scope, .. } = term else {
        return None;
    };
    let (s, cap) = super::instantiate::whole_cell_of(p, b, scope.place()?)?;
    let sb = p.body(s)?;
    let weft_ir::BodyKind::Scope(sid) = sb.kind else {
        return None;
    };
    if s == b
        || !matches!(sb.local_kind(cap), Some(weft_ir::LocalKind::ScopeCap))
        || !crate::analysis::clause::inside(p, b, s)
    {
        return None;
    }
    let around = sb.parent?;
    let ab = p.body(around)?;
    if !matches!(
        ab.kind,
        weft_ir::BodyKind::Fn(_) | weft_ir::BodyKind::Test(_)
    ) || can_leave(tys, sums, ab)
    {
        return None;
    }
    let mut sites = ab.blocks.iter().enumerate().filter(
        |(_, x)| matches!(&x.term.kind, weft_ir::TermKind::Scope { scope, .. } if *scope == sid),
    );
    let (at, blk) = sites.next()?;
    if sites.next().is_some() {
        return None;
    }
    let mut reached = vec![false; ab.blocks.len()];
    let mut work: Vec<weft_ir::BlockId> = blk
        .term
        .kind
        .normal_successors()
        .into_iter()
        .chain(blk.term.kind.unwind())
        .collect();
    while let Some(x) = work.pop() {
        match reached.get_mut(x.index()) {
            Some(r) if !*r => *r = true,
            _ => continue,
        }
        if let Some(next) = ab.block(x) {
            work.extend(next.term.kind.normal_successors());
            work.extend(next.term.kind.unwind());
        }
    }
    Some(OuterWindow {
        around,
        at: weft_ir::BlockId(u32::try_from(at).ok()?),
        reached,
    })
}

/// The standard effects. No operation of them takes or gives a function
/// value (`std/prelude.wf`).
const STD_EFFECTS: [&str; 9] = [
    "Async", "Net", "Fs", "Clock", "Rand", "Log", "Blocking", "Fail", "Par",
];

/// True if a function value can leave the function or test body `ab` (plan
/// stage R0z Z9b, the refusal R-ESCAPE of [`outer_window`]): its result or
/// a parameter has a type that can hold a function value (through
/// references, fields and elements), that is nonportable (a scope
/// capability, an `Rc`), or that has a type parameter; or the body of a
/// function performs an effect that is not a standard effect (an operation
/// can give the value to a handler of a caller). The language has no global
/// variables, and a failure carries a `String`.
fn can_leave(tys: &TyTable, sums: &crate::analysis::Summaries, ab: &weft_ir::Body) -> bool {
    let carries = |t: weft_ir::TyId| {
        crate::props::ir_has_fns(tys, t) || {
            let props = crate::props::ir_props(tys, t);
            props.nonportable || props.generic
        }
    };
    let types = std::iter::once(weft_ir::LocalId(0))
        .chain(ab.params.iter().copied())
        .map(|l| ab.local(l).map(|d| d.ty));
    for t in types {
        match t {
            Some(t) if !carries(t) => {}
            _ => return true,
        }
    }
    match ab.kind {
        weft_ir::BodyKind::Fn(f) => sums.get(f).map_or(true, |sum| {
            sum.performs
                .iter()
                .any(|x| !STD_EFFECTS.contains(&x.effect.as_str()))
        }),
        _ => false,
    }
}

/// Why a call of a function value that runs a value of its arguments as a
/// task is not in scope (plan stage F19).
const VALUE_TASKS: &str = "a function value that runs a value of its arguments as a task";

/// Why a task that runs code of a caller is not in scope (plan stage F19:
/// the caller checks the value as a task).
pub const TASK_CODE: &str = "a task that runs code of a caller (stage F19)";

/// True if fact place `inner` is at or below fact place `outer`.
fn at_or_below(facts: &FnFacts, inner: PlaceId, outer: PlaceId) -> bool {
    let (Some(i), Some(o)) = (
        facts.places.get(inner.index()),
        facts.places.get(outer.index()),
    ) else {
        return false;
    };
    i.root == o.root && weft_verified::places::within(&i.steps, &o.steps)
}

/// `Spawn` `Main` (`docs/ir.md` 6.4, plan stage F18).
///
/// The operands; `spawned_at(T, n)`; the run of the task body at `n` as a
/// run of a closure with no arguments (`emit_apps`), whose changes and
/// lends become `task_writes(T, _)` and whose reads become
/// `task_reads(T, _)` (they stay at `n` too: the task can run before the
/// next node); `captures(T, v)` of the variable of each capture of the
/// closure, `mut_through(T, v)` if the task changes a place that the
/// capture reaches, `kept(T, root(x))` of each `Kept` capture; `opaque(T)`
/// for a value that the analysis does not follow; `escapes_at(n, Async)`.
/// The handle binds (`rebound_at`, `points_into`), or a spawn statement
/// gives its `TaskResult` local `rebound_at`, and `empty_at` if the result
/// is not linear.
///
/// Plan stage R0z Z9a: `again` is the second node of the run of a task that
/// runs a value more than once ([`super::nodes::NodeTable::again_nodes`]).
/// The run happens at `n` and again at `again`, and the task starts at
/// `again` (`task_start`).
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a task that performs through a
/// capability of a local handler, and the errors of α.
pub fn spawn(
    em: &mut Em<'_>,
    (n, again, next): (NodeId, Option<NodeId>, Option<NodeId>),
    st: &State,
    block: weft_ir::BlockId,
    (site, scope, task, dest): (weft_ir::SpawnId, &Operand, &Operand, Option<&Place>),
    origin: weft_ir::Span,
) -> R {
    use crate::analysis::tasks;
    let body = em.body;
    operand(em, n, st, scope)?;
    unowned_spawn(em, site);
    let (ret_ty, out_ret) = task_start(em, (n, again), st, block, site, task, origin)?;
    em.facts.escapes_at.push((n, ASYNC.to_string()));
    em.started.push(site.0);
    em.hx.spawn_nodes.push((site, n));
    em.hx.spawn_nodes.extend(again.map(|a| (site, a)));
    // The value after the spawn: the handle, or the `TaskResult` local.
    let mut after = st.clone();
    tasks::spawn(
        &mut em.cx(),
        (body, block),
        &mut after,
        (site, scope),
        task,
        dest,
    )?;
    if let Some(d) = dest {
        let v = if let Some((k, path)) = transfer::move_path(em.p, body, d)? {
            after.value(k, &path)
        } else {
            let result = tasks::task_result(&em.cx(), ret_ty, &out_ret);
            let t = em
                .place_ty(d)
                .ok_or_else(|| AlphaError::BadPlace("a handle with no type".to_string()))?;
            tasks::handle_value(&mut em.cx(), t, site, &result)
        };
        return bind_dest(em, n, st, d, &v);
    }
    // A spawn statement that does not name its scope: its result goes away
    // (the drop pair of the terminator, stage R0e: W0601 for a linear
    // result at the node after the spawn). The pair has an `on abort` and
    // is not `once` (`vars.rs`): it gives W0601 only.
    if let Some(d) = em.vars.get(&VarKey::D(body, block, super::nodes::TERM)) {
        if let (true, Some(x)) = (em.facts.var(d).flags.linear, next) {
            em.facts.rebound_at.push((d, n));
            em.facts.scope_end.push((d, x));
        }
    }
    let orphan = em.p.body(body).and_then(|b| {
        b.locals
            .iter()
            .position(|d| d.kind == LocalKind::TaskResult(site))
            .and_then(|i| u32::try_from(i).ok())
    });
    if let Some(l) = orphan {
        let k = em.key(LocalId(l))?;
        // The task can be done at each node after the spawn, and the scope
        // keeps its result then: a linear result is there from here on (F3-6:
        // W0602 at a node that can abort).
        let result = tasks::task_result(&em.cx(), ret_ty, &out_ret).flat();
        let mut v = crate::analysis::AbsVal::plain();
        if result.linear {
            v.linear = true;
            v.empty = false;
            v.fns = result.fns;
        }
        whole(em, n, st, k, &Tree::leaf(v));
    }
    Ok(())
}

/// The check of a spawn that does not name its scope (stage R0e): the
/// analysis must find the scope that ends the task (`Handlers::site_scopes`,
/// [`crate::analysis::tasks::SiteScope::end`]: the one scope of the scope
/// operand, or the outer one of more than one nested scope, plan stage R0j).
/// Else the program is pending.
///
/// In the facts of a closure body in the terms of its interface, the scope
/// can be a scope of the maker: then no reference of the operand points
/// into a scope capability of the closure, and the spawn is not in a scope
/// body of the closure (part `tasks`).
fn unowned_spawn(em: &mut Em<'_>, site: weft_ir::SpawnId) {
    let Some(d) = em.p.spawns.get(site.index()) else {
        return;
    };
    if d.fork || d.scope.is_some() {
        return;
    }
    let body = em.body;
    let res = em.hx.site_scopes.get(&site).cloned().unwrap_or_default();
    let ok = match super::alpha::unit_closure(em.p, body) {
        Some(cb) if transfer::in_interface(&em.cx(), body) => {
            let own = |k: &weft_ir::ScopeId| {
                em.p.scopes
                    .get(k.index())
                    .is_some_and(|s| super::alpha::unit_root(em.p, s.body) == cb)
            };
            match res.end(em.p) {
                Some(k) => own(&k),
                None => !res.scopes.iter().any(own) && !in_scope_body(em.p, body),
            }
        }
        // Plan stage R0j: a spawn on one of more than one nested scope ends
        // its task at the outer scope (`SiteScope::end`).
        _ => res.end(em.p).is_some(),
    };
    // Plan stage R0j: else the task ends at no scope of the facts, so the
    // program is in scope only if the `ir` pipeline rejects it.
    if !ok {
        pending(crate::irbuild::scope::Group::E, UNOWNED_SCOPE);
    }
}

/// Notes a construct with no full facts (plan stage R0j, the rule of stage
/// R0g, `Scope::pending`): the `ir` pipeline checks the program, and its
/// error is final; with no error the old pipeline checks it.
fn pending(group: crate::irbuild::scope::Group, reason: &str) {
    crate::analysis::clause::note_pending(super::Unsupported {
        group,
        reason: reason.to_string(),
    });
}

/// True if body `b` is a scope body or splices into one inside its frame
/// (through handled bodies and scope bodies).
fn in_scope_body(p: &weft_ir::Program, b: BodyId) -> bool {
    let mut at = b;
    for _ in 0..=p.bodies.len() {
        let Some(x) = p.body(at) else {
            return false;
        };
        match (x.kind, x.parent) {
            (weft_ir::BodyKind::Scope(_), _) => return true,
            (weft_ir::BodyKind::Handled(_), Some(up)) => at = up,
            _ => return false,
        }
    }
    false
}

/// The reason of the fallback for a spawn whose scope the analysis does not
/// find (stage R0e).
pub const UNOWNED_SCOPE: &str =
    "a task of a scope that the spawn does not name and that the analysis does not find (stage R0e)";

/// The result `v` (of type `t`) of a task that the `fork` or the `join`
/// `what` at node `main` holds while it can abort (F3-6).
///
/// A linear result with no `on abort` is W0602 there: a cancel of the owner,
/// or a failure of the other branch, ends the node when the task is done, and
/// the unwinder cannot finish the result (ADR 0007). The result has a part of
/// the graph of its own, as a value that a callee holds
/// ([`super::generic::held_across`]).
fn held_result(em: &mut Em<'_>, main: NodeId, what: &str, t: TyId, v: &crate::analysis::AbsVal) {
    let Some(at) = em.facts.nodes.get(main.index()).map(|n| n.span) else {
        return;
    };
    let name = "a task result".to_string();
    if ir_props(em.tys, t).linear {
        let how = super::generic::HeldHow {
            abort: true,
            ..Default::default()
        };
        super::generic::held_across(em.facts, em.tys, at, (name, what), t, how);
    } else if v
        .fns
        .iter()
        .any(|f| transfer::linear_closure(&mut em.cx(), f))
    {
        // A closure that moved a linear value. `v.linear` is not enough: the
        // handle of the task is itself linear.
        let mut info =
            weft_facts::VarInfo::plain(name, weft_facts::VarKind::Temp, at, em.tys.show(t));
        info.flags.linear = true;
        info.flags.has_on_abort = closure_on_abort(em, v);
        info.generic.linear = fns_generic(em, v);
        let x = em.facts.add_var(info);
        let a = super::generic::held_node(em.facts, at, x, what);
        em.facts.may_abort.push(a);
    }
}

/// `Fork` (`docs/ir.md` 6.4, plan stage F19): the nodes `Main`, a
/// [`super::nodes::Phase::Task`] node for each branch, the node where the
/// branches end, and `Ret`.
///
/// `Main`: `escapes_at(Main, Par)`; `may_abort(Main)` (a cancel, a child
/// failure). The `fork` can abort when a branch is done, so it holds the value of
/// each branch (`held_result`, F3-6). Branch `i` starts at its node (`branch_nodes[i]`): the start
/// of its task (`task_start`), so a branch that starts later runs at the
/// same time as the branches before it (W0405 between two branches). Each
/// task is a `fork_task` (W0401, W0403). The node `end` ends each task
/// (`joined_at`). `Ret`: the destination gets the tuple of the results of
/// the branches, also of units (IP6).
///
/// # Errors
///
/// The errors of `task_start` and of α.
pub fn fork(
    em: &mut Em<'_>,
    (nodes, branch_nodes, end): (&CallNodes, &[NodeId], Option<NodeId>),
    st: &State,
    block: weft_ir::BlockId,
    (sites, branches, dest): (&[weft_ir::SpawnId], &[Operand], &Place),
    origin: weft_ir::Span,
) -> R {
    let body = em.body;
    let main = nodes.main;
    let mut tasks = Vec::new();
    let old_frames = em.task_frames.len();
    for (i, (site, br)) in sites.iter().zip(branches).enumerate() {
        let n = branch_nodes.get(i).copied().unwrap_or(main);
        if n != main {
            em.holders.before(n, st, em.facts);
        }
        let at =
            em.p.spawns
                .get(site.index())
                .map_or(origin, |d| d.origin.span);
        task_start(em, (n, None), st, block, *site, br, at)?;
        tasks.extend(em.hx.task_ids.get(site).copied());
    }
    // A branch that fails stops the other branches: the frames of all of them
    // end before the clause of `Fail` runs (hole hunt round 48).
    let new_frames = em.task_frames.iter().skip(old_frames);
    let new_frames: Vec<VarId> = new_frames.map(|x| x.1).collect();
    end_frames(em, nodes, &new_frames);
    em.facts.escapes_at.push((main, "Par".to_string()));
    if nodes.may_abort {
        em.facts.may_abort.push(main);
        for br in branches {
            let (t, v) = crate::analysis::tasks::run_result(&mut em.cx(), (body, block), st, br)?;
            held_result(em, main, "fork", t, &v);
        }
    }
    if let Some(e) = end {
        em.holders.before(e, st, em.facts);
    }
    let end = end.or(nodes.ret).unwrap_or(main);
    em.facts.joined_at.extend(tasks.iter().map(|&t| (t, end)));
    if let Some(r) = nodes.ret {
        let mut after = st.clone();
        crate::analysis::tasks::fork(&mut em.cx(), (body, block), &mut after, branches, dest)?;
        let v = match transfer::move_path(em.p, body, dest)? {
            Some((k, path)) => after.value(k, &path),
            None => Tree::none(),
        };
        bind_dest(em, r, st, dest, &v)?;
    }
    Ok(())
}

/// The part `task_effects` (`effects`) of the summary of the callee `name`
/// at a run node of span
/// `at` (plan stage F19): an effect that a local handler of the body
/// handles is W0314 (the handler is on the stack of this task, and the
/// task of the callee runs on another one); another effect goes to the part
/// `task_effects` of the body.
fn task_effects_at(
    em: &mut Em<'_>,
    effects: &std::collections::BTreeSet<String>,
    name: &str,
    at: Span,
) {
    let Some(b) = em.p.body(em.body) else {
        return;
    };
    let env = b.cap_env;
    let unit = b.origin.span.unit;
    let mut bad = false;
    for e in effects {
        let local = matches!(
            super::frames::resolve(em.p, em.tys, env, e, true),
            super::frames::Dest::Handler { .. }
        );
        if local {
            bad = true;
        } else {
            em.task_effects.insert(e.clone());
        }
    }
    if bad {
        let name = name.rsplit('.').next().unwrap_or(name);
        // A closure has no name.
        let of = if name == "the closure" {
            name.to_string()
        } else {
            format!("`{name}`")
        };
        em.w0314.push((
            weft_ir::Span {
                unit,
                lo: at.lo,
                hi: at.hi,
            },
            format!(
                "a task of {of} performs through a handler of this task: the handler runs on another task"
            ),
        ));
    }
}

/// W0314 for a task that runs the summaries `apps` (`docs/ir.md` 6.9, plan
/// stage F19): an operation of the task goes to a handler on the stack of
/// another task. The task starts at `origin`; `callee` names a callee that
/// starts it.
///
/// An operation through a captured capability, an effect of the row that
/// a local handler of the body handles, an effect of a closure that only a
/// handler of a caller can handle (an effect that is not standard), and,
/// with no runtime, each effect: W0314. `Fail` goes to the task that joins
/// the task. Another effect of the row goes to
/// a handler of a caller: part `task_effects` of the body (the caller
/// checks it at its call). A task that holds a continuation gets an error of
/// rule A of plan stage R0z, apart from the diagnostics of the body, but not
/// for code of a caller that runs the value in the worst way (`foreign`).
/// Returns true if it reports W0314.
fn task_w0314(
    em: &mut Em<'_>,
    apps: &[transfer::Applied],
    origin: weft_ir::Span,
    (callee, foreign): (Option<&str>, bool),
) -> bool {
    use crate::analysis::summary::CapIface;
    let env = em.p.body(em.body).map(|b| b.cap_env);
    let local = |em: &Em<'_>, e: &str| {
        env.is_some_and(|env| {
            matches!(
                super::frames::resolve(em.p, em.tys, env, e, true),
                super::frames::Dest::Handler { .. }
            )
        })
    };
    let mut bad = false;
    // Rule A of plan stage R0z: a continuation that the task holds is a
    // capability of the handler of its clause, on the stack of this task.
    // Code of a caller that runs a value in the worst way (`foreign`) is no
    // task of this program that holds it.
    let kont = !foreign
        && apps
            .iter()
            .filter_map(|a| a.closure)
            .any(|c| super::checks::closure_konts(em.p, c));
    for app in apps {
        let item = app.kind == crate::analysis::apply::RunKind::Item;
        let row = app
            .summary
            .performs
            .iter()
            .map(|pf| (pf.effect.as_str(), pf.cap == CapIface::Row, item))
            .chain(
                app.summary
                    .task_effects
                    .iter()
                    .map(|e| (e.as_str(), true, true)),
            );
        for (e, through_row, item) in row {
            if e == FAIL {
                continue;
            }
            let std = crate::effects::is_std(e);
            if !through_row || local(em, e) || (em.hx.no_runtime && std) || (!std && !item) {
                bad = true;
            } else {
                em.task_effects.insert(e.to_string());
            }
        }
    }
    // The error of rule A goes apart from the diagnostics of the body, and
    // the result does not change: the analysis is the analysis before Z1.
    if kont {
        z1_w0314(origin, KONT_TASK);
    }
    if bad {
        let msg = match callee {
            Some(name) => format!(
                "a task of `{name}` performs through a handler of this task: the handler runs on another task"
            ),
            None => "a task cannot perform through a handler of this task: the handler runs on another task".to_string(),
        };
        em.w0314.push((origin, msg));
    }
    bad
}

/// W0314 of a rule of plan stage R0z (rules A and B) at `origin` with the
/// text `msg`: an error of Z1, apart from the diagnostics of the body
/// (`crate::analysis::clause::note_error`).
fn z1_w0314(origin: weft_ir::Span, msg: &str) {
    crate::analysis::clause::note_error(super::checks::error_at(
        weft_syntax::diag::Code::W0314,
        origin,
        msg,
    ));
}

/// The text of W0314 for a task that holds a continuation (rule A of plan
/// stage R0z): the text of the old pipeline.
pub const KONT_TASK: &str = "a task cannot resume a continuation of this task: the rest of the handled body would run on another task";

/// Rule A of plan stage R0z: true if a closure of `fns`, or a closure that a
/// capture of one holds in state `st` (also through other closures),
/// captures a continuation.
fn task_holds_kont(em: &Em<'_>, st: &State, fns: &std::collections::BTreeSet<FnVal>) -> bool {
    let mut work: Vec<weft_ir::ClosureId> = fns
        .iter()
        .filter_map(|f| match f {
            FnVal::Closure(c) | FnVal::Made(c, _) => Some(*c),
            _ => None,
        })
        .collect();
    let mut seen = std::collections::BTreeSet::new();
    while let Some(c) = work.pop() {
        if !seen.insert(c) {
            continue;
        }
        if super::checks::closure_konts(em.p, c) {
            return true;
        }
        let Some(d) = em.p.closures.get(c.index()) else {
            continue;
        };
        for cap in &d.captures {
            let Ok(Some((k, path))) = transfer::move_path(em.p, d.maker, &cap.source) else {
                continue;
            };
            for f in st.value(k, &path).flat().fns {
                if let FnVal::Closure(x) | FnVal::Made(x, _) = f {
                    work.push(x);
                }
            }
        }
    }
    false
}

/// The bodies of the closures `fns` of a task that W0314 rejects go into
/// `Handlers::w0314_bodies` (stage R0c).
fn w0314_bodies(em: &mut Em<'_>, fns: &std::collections::BTreeSet<FnVal>) {
    for f in fns {
        if let FnVal::Closure(c) | FnVal::Made(c, _) = f {
            if let Some(d) = em.p.closures.get(c.index()) {
                em.hx.w0314_bodies.insert(d.body);
            }
        }
    }
}

/// The start of the task of site `site` at node `n`: the run of the task
/// operand `task` (a spawn, or a branch of a `fork`) in state `st`
/// (`docs/ir.md` 6.4, plan stages F18 and F19). `again` is the second node
/// of the run of a spawn whose task runs a value more than once (plan stage
/// R0z Z9a): the value of the task moves and the task starts there.
///
/// The operand moves; the run of the task body at `n` as a run of a
/// closure with no arguments (`emit_apps`), whose changes and lends become
/// `task_writes(T, _)` and whose reads become `task_reads(T, _)` (they stay
/// at `n` too: the task can run before the next node); `spawned_at(T, n)`;
/// `captures(T, v)` of the variable of each capture of the closure,
/// `mut_through(T, v)` if the task changes a place that the capture
/// reaches, `kept(T, root(x))` of each `Kept` capture; `opaque(T)` for a
/// value that the analysis does not follow. Returns the result type of the
/// task and the value of its result.
///
/// # Errors
///
/// Returns [`AlphaError::Later`] for a task that the fact generator does
/// not support yet, and the errors of α.
fn task_start(
    em: &mut Em<'_>,
    (n, again): (NodeId, Option<NodeId>),
    st: &State,
    block: weft_ir::BlockId,
    site: weft_ir::SpawnId,
    task: &Operand,
    origin: weft_ir::Span,
) -> Result<(weft_ir::TyId, Tree), AlphaError> {
    use crate::analysis::tasks;
    let body = em.body;
    let at = span(origin);
    let ret_ty = tasks::task_ret(&mut em.cx(), body, task)?;
    let fns = transfer::operand(&mut em.cx(), body, st, task)?.flat().fns;
    let out = transfer::task_out(&mut em.cx(), (body, block), st, task, ret_ty)?;
    // A failure of the task is a child failure: `join` and `ScopeWait` run
    // the `fail` clause of a local handler (`clause::runs_clauses`). An
    // operation of another handler of this task is W0314.
    // A clause that the task runs runs on another task (stage R0c).
    // A task of a clause outside the handled body of a captured capability
    // runs the closure outside its handler too (W0313, plan stage R0k-b2).
    transfer::note_task_escapes(&mut em.cx(), body, &out.apps);
    if task_holds_kont(em, st, &fns) {
        z1_w0314(origin, KONT_TASK);
    }
    if task_w0314(em, &out.apps, origin, (None, false)) {
        w0314_bodies(em, &fns);
    }
    // A late run (a value that the task body runs through a capture)
    // applies at `n`: the whole run of the task is at `n` (plan stage F19).
    // A run again (a value that runs another value more than once, OR3)
    // needs a second node after the first run.
    // Plan stage R0z Z9a: a spawn whose task runs a value again has a second
    // node of the run (`again`, [`super::nodes::NodeTable::again_nodes`]):
    // the run happens at `n` and again at that node, so the effects of the
    // first run reach the second one (the move of a `once` value, W0502; a
    // reference that the first run ends, W0301). The task starts at the
    // second node, after both runs: the code of the spawn is not code that
    // runs while the task runs. See [`two_runs`] for the forms that keep the
    // rule of R0j.
    // Review round 2 of Z9a: only a run again on one path (`Applied::seq`);
    // a value that the task runs on more than one exclusive path runs at most
    // one time, so the run at `n` is exact.
    let runs_again = out.apps.iter().any(|a| a.again && !a.order && a.seq);
    // Stage RCODE-P3: a frame where R-CODE and R-ORDER guard nothing for the
    // apps of code of a caller (`super::code_frame`).
    // The same for the frame of [`gives_to_code`] (hole hunt round 26).
    let frame = runs_again
        && (gives_to_code(em.p, &fns, &out.apps)
            || super::code_frame::clear(em.p, em.tys, body, task));
    let second = if runs_again && two_runs(em.p, em.tys, &out.apps, frame) {
        again
    } else {
        None
    };
    // The frame alone gave the second node: the spawn notes the marker of the
    // stage (`clause::CODE_FRAME`). The program is in scope only if it has no
    // other reason, and then the check of the `ir` facts decides (plan stage
    // R0zrm removed the refusal R-SELF-AGREE).
    if second.is_some() && frame && !two_runs(em.p, em.tys, &out.apps, false) {
        crate::analysis::clause::note_pending(super::Unsupported {
            group: crate::irbuild::scope::Group::E,
            reason: crate::analysis::clause::CODE_FRAME.to_string(),
        });
    }
    // Plan stage R0j: else the facts have no node for the second run, so
    // the program is in scope only if the `ir` pipeline rejects it
    // (`Scope::pending`, the rule of stage R0g); the run at `n` stays.
    if runs_again && second.is_none() {
        pending(crate::irbuild::scope::Group::E, TASK_AGAIN);
    }
    // The node where the task starts: the second node of the run, or `n` with
    // one run (also a refusal: the facts of main, and the second node has no
    // facts; review round 2 of Z9a, `o21_reassign_loop_ok`). The value of the
    // task moves there too (a linear value that moves into the task:
    // `abort_unhandled` reads the move at the node of `spawned_at`).
    let start = second.unwrap_or(n);
    // A task runs the value that a shared cell (a `ByRef` or `Kept`
    // capture) holds when it runs: a variable that gets a new function value
    // after the spawn gives the task code that the run at `n` does not
    // apply (`zz_late`, `late_task`).
    // Plan stage R0j: the later values of the cell are not in the run at
    // `n`, so the program is in scope only if the `ir` pipeline rejects it.
    if fns
        .iter()
        .any(|f| runs_rebound_cell(em.p, em.tys, f, em.sums, (body, block)))
    {
        pending(crate::irbuild::scope::Group::E, TASK_LATE);
    }
    // Code of a caller that runs as a task (a parameter, a closure that
    // runs one): the caller checks the value that it gives as a task (part
    // `runs`, OR7, V132, plan stage F19). A value that the analysis does
    // not follow and that no caller gives stays with the old pipeline.
    let known = fns.iter().all(|f| {
        matches!(
            f,
            FnVal::Closure(_)
                | FnVal::Made(_, _)
                | FnVal::Item(..)
                | FnVal::Param(_)
                | FnVal::ParamResult(_)
                | FnVal::Capture(_)
                | FnVal::CaptureResult(_)
        )
    });
    // Plan stage R0j: the worst way of a task of such code has no facts of
    // the places that the code changes, so the program is in scope only if
    // the `ir` pipeline rejects it; the run at `n` applies the code of a
    // caller as a plain run.
    if !known || out.apps.iter().any(|a| a.code && a.run.is_none()) {
        pending(crate::irbuild::scope::Group::E, TASK_CODE);
        // Rule B of plan stage R0z: a task that runs the value of an
        // operation of a user effect runs code of a caller, which can
        // perform through each handler on the stack of this task.
        if super::checks::op_result(em.p, em.tys, body, task) {
            z1_w0314(
                origin,
                "a task cannot perform through a handler of this task: the handler runs on another task",
            );
        }
    }
    let caller_code = out.apps.iter().any(|a| a.code);
    // The value of the task is read at `n`, with the first run (review round
    // 3 of Z9a: a read at the second node is a read after the first run, a
    // false W0301 of a reference that a one-time run of the task ends), and
    // moves at the node where the task starts.
    if start == n {
        operand_moves(em, n, st, task, false, true)?;
    } else {
        operand_moves(em, n, st, task, false, false)?;
        operand_move_only(em, start, st, task)?;
    }
    let marks = (
        em.facts.mutates_at.len(),
        em.facts.lends_mut.len(),
        em.facts.reads_at.len(),
    );
    // With a second node, no code of a local handler runs at the nodes of
    // the spawn: the task runs on another stack (W0314 rejects a task that
    // performs through a handler of this task).
    let nodes = CallNodes {
        main: n,
        ret: second,
        frame_end: None,
        aborts: Vec::new(),
        may_abort: false,
        values: Vec::new(),
        local_code: second.is_none(),
    };
    let thread = em.p.spawns.get(site.index()).is_some_and(|d| d.fork);
    em.in_task = em.hx.task_ids.get(&site).map(|&t| (t, thread));
    // A spawn of the body is no task of code of a value (issue #165).
    em.in_task_self = false;
    em.maker_site = em.in_task.is_none().then_some(site.0);
    let run_mark = em.run_lends.len();
    let frames = emit_apps(em, &nodes, st, block, &[], &out.apps, at, &[], &[]);
    em.in_task = None;
    em.maker_site = None;
    let frames = frames?;
    inner_hows(em, &out.apps, !em.hx.task_ids.contains_key(&site));
    if !em.hx.task_ids.contains_key(&site) {
        maker_places(em, (site.0, start), (n, second), marks);
    }
    // The `Ret` parts of a run that happens once go to `n`, and those of a
    // run again to the second node (review round 3 of Z9a: else the one-time
    // run of `cb` in `{ twice(f); cb() }` rebinds `a` after its own push).
    match second {
        Some(n2) => {
            let (twice, once): (Vec<transfer::Applied>, Vec<transfer::Applied>) =
                out.apps.iter().cloned().partition(|a| a.again && !a.order);
            apps_at_ret(em, (n, n, n), st, &once, at)?;
            apps_at_ret(em, (n, n2, n2), st, &twice, at)?;
        }
        None => apps_at_ret(em, (n, n, n), st, &out.apps, at)?,
    }
    end_frames(em, &nodes, &frames);
    // The frame of the task ends where the task ends (a reference that the
    // task puts into a capture points into it: `zz_keep`, plan stage F19).
    if let Some(&t) = em.hx.task_ids.get(&site) {
        em.task_frames.extend(frames.iter().map(|&v| (t, v)));
    }
    if let Some(t) = em.hx.task_ids.get(&site).copied() {
        em.facts.spawned_at.push((t, start));
        // A place of a caller (code of a caller, an operation of a caller)
        // and a local of a callee of the task are no places that the task
        // shares with the body (as the old lowering).
        // The closure value moves into the task: its environment is the
        // task's own.
        let own = match task {
            Operand::Copy(q) | Operand::Move(q) => {
                let k = em.key(q.local)?;
                em.roots
                    .local(em.p, em.tys, em.facts, k.0, k.1)
                    .ok()
                    .and_then(|r| em.facts.places.get(r.index()).map(|i| i.root))
            }
            Operand::Const(_) => None,
        };
        let roots = &*em.roots;
        let facts = &*em.facts;
        let shared = |q: PlaceId| {
            facts.places.get(q.index()).is_none_or(|i| {
                Some(i.root) != own
                    && !matches!(
                        roots.role(i.root),
                        Some(super::alpha::Role::Caller | super::alpha::Role::Frame(_))
                    )
            })
        };
        // The facts of both nodes of the run (plan stage R0z Z9a).
        let ours = |m: NodeId| m == n || Some(m) == second;
        let mut writes: Vec<PlaceId> = em.facts.mutates_at[marks.0..]
            .iter()
            .chain(&em.facts.lends_mut[marks.1..])
            .filter(|(m, q)| ours(*m) && shared(*q))
            .map(|(_, q)| *q)
            .collect();
        writes.sort();
        writes.dedup();
        let mut reads: Vec<PlaceId> = em.facts.reads_at[marks.2..]
            .iter()
            .filter(|(m, q)| ours(*m) && shared(*q))
            .map(|(_, q)| *q)
            .collect();
        reads.sort();
        reads.dedup();
        let only = run_only(em, (marks.0, marks.1), run_mark, &writes);
        em.run_writes.extend(only.iter().map(|&q| (t, q)));
        em.facts.task_writes.extend(writes.iter().map(|&q| (t, q)));
        em.facts.task_reads.extend(reads.iter().map(|&q| (t, q)));
        let keeps = task_captures(em, (st, block, n), t, &fns, &writes)?;
        // A task that starts in the code of this task: a spawn or a `fork`
        // in a body of a closure that the task runs (a scope inside the
        // closure body, stage R0e). A pinned child pins the task
        // (`spawns_in`, as the old lowering).
        for u in inner_tasks(em, &fns) {
            if u != t && !em.facts.spawns_in.contains(&(t, u)) {
                em.facts.spawns_in.push((t, u));
            }
        }
        // A callee that can start a pinned task: work stealing cannot check
        // the task (`pinned`). Code of a caller: the body does not know it
        // (the caller checks the value that it gives, part `runs`).
        let pins = keeps || out.apps.iter().any(|a| a.summary.pins);
        if pins || caller_code {
            em.facts.opaque.push(t);
        }
        if caller_code && !pins {
            em.code_opaque.push(t);
        }
    }
    Ok((ret_ty, out.ret))
}

/// True if the task closures `fns` with the runs `apps` only give values of
/// the interface of the body to code of a caller (`|| g(t)`, hole hunt round
/// 26): each value that runs again runs only through that code
/// (`RunOf::via_only`), and the closures start no task and have no body in
/// them. The values have no accesses in the facts of the body, and the
/// callers check them with the code that they give (part `runs`, `Run::via`).
///
/// A value that the task itself runs again (`f(); h(); f()`) keeps the
/// refusal: a caller has no order of the runs in the task.
fn gives_to_code(
    p: &weft_ir::Program,
    fns: &std::collections::BTreeSet<FnVal>,
    apps: &[transfer::Applied],
) -> bool {
    let plain = fns.iter().all(|f| match f {
        FnVal::Closure(c) => p
            .closures
            .get(c.index())
            .is_some_and(|d| super::instantiate::inner_bodies(p, d.body).is_empty()),
        // A value that only the closure owns (`AbsVal::inner`): its own runs
        // are not `via_only`.
        FnVal::Param(_) | FnVal::ParamResult(_) | FnVal::Capture(_) | FnVal::CaptureResult(_) => {
            true
        }
        _ => false,
    });
    plain
        && apps.iter().all(|a| {
            a.summary.tasks.is_empty()
                && a.maker_tasks.is_empty()
                && (!a.again
                    || a.run
                        .as_ref()
                        .is_some_and(|r| r.via_only || (a.order && a.code)))
        })
}

/// True if the facts of a spawn with two nodes of the run cover the runs
/// `apps` of its task (plan stage R0z Z9a). The forms that keep the rule of
/// R0j (the program is pending, `TASK_AGAIN`):
///
/// - R-INNER: a run starts a task in a scope of a maker (part `tasks`). A
///   task that a run at `Main` starts would not start at the node of the
///   task of the spawn, and the end of that task would end its writes
///   (`task_ends`).
/// - R-REBIND (review round 2 of Z9a): a `once` closure that runs again,
///   and a run that gives a capture that can hold a function value a new
///   whole value (part `rebinds`, or a whole change on some path): the second run can run the new value of the
///   capture, which the state of the spawn does not have
///   (`o21_reassign_loop_ok`: a loop runs a `once` `f`, then gives `f` a new
///   closure).
/// - R-ONCE (review round 1 of Z9a, B2): a run again of a `once` closure
///   whose move does not reach the facts (no `once` and no `once_args`
///   part: a value that the task body reads out of a container, as
///   `let g = fs[0]; g()`). The first run does not move the value, so the
///   second node gives no W0302 and no W0502 (an old gap of the closure
///   body: `s8`, `s13` of the review).
fn two_runs(
    p: &weft_ir::Program,
    tys: &mut TyTable,
    apps: &[transfer::Applied],
    frame: bool,
) -> bool {
    use crate::analysis::summary::IRoot;
    let once = |a: &transfer::Applied| {
        a.closure
            .and_then(|c| p.closures.get(c.index()))
            .is_some_and(|d| d.once)
    };
    // R-MULTI (review round 3): each run again on one path comes only from
    // the re-entry of a `multi` operation (`Applied::seq_loop` false):
    // `Cycles::rows_at` marks the blocks before the perform too, so the rule
    // of main stays.
    let again: Vec<&transfer::Applied> = apps
        .iter()
        .filter(|a| a.again && !a.order && a.seq)
        .collect();
    if !again.is_empty() && !again.iter().any(|a| a.seq_loop) {
        return false;
    }
    // R-ORDER (review round 3): a value that runs one time, in either order
    // with a run again (`again` with `order`: `{ twice(f); cb() }`). The
    // run node applies it at both nodes (each order), so its own change at
    // the first node ends a reference that it reads at the second one (a
    // false W0301; a call has the same old gap).
    // The same for a value that runs one time on more than one exclusive path
    // (`again` with no `seq`, hole hunt round 26).
    if apps
        .iter()
        .any(|a| a.again && (a.order || !a.seq) && !(a.code && frame))
    {
        return false;
    }
    // R-CODE (review round 3): a run again of code of a caller that gets a
    // value of the body (`g(f)`: `Run::via`), or whose count the node knows
    // only from that code (`via_twice`). The run node of the parameter in the
    // body of such code has no accesses of the value that the callee gives
    // (an old gap, `z9arev3/p/fo12`, `l8`), so the second run does not see
    // what the first one ends.
    if !frame
        && apps.iter().any(|a| {
            a.again
                && !a.order
                && (a.via_twice
                    || a.run
                        .as_ref()
                        .is_some_and(|r| r.via_only || !r.via.is_empty()))
        })
    {
        return false;
    }
    // R-ONCE.
    if apps
        .iter()
        .any(|a| a.again && !a.order && once(a) && a.once.is_empty() && a.once_args.is_empty())
    {
        return false;
    }
    // R-REBIND: a `once` closure that runs again, and a whole change of a
    // capture that can hold a function value (the new value of the capture is
    // not the closure that the first run moved).
    let once_again = apps.iter().any(|a| a.again && !a.order && a.seq && once(a));
    for a in apps {
        if !a.summary.tasks.is_empty() {
            return false;
        }
        if !once_again {
            continue;
        }
        let fn_var = |k: &crate::analysis::domain::Key| {
            p.bodies
                .get(k.0.index())
                .and_then(|b| b.locals.get(k.1.index()))
                .is_none_or(|d| crate::props::ir_has_fns(tys, d.ty))
        };
        if a.rebinds.iter().any(|(k, _)| fn_var(k)) {
            return false;
        }
        for (ip, _) in &a.summary.muts {
            let (IRoot::CaptureCell(k) | IRoot::Capture(k)) = ip.root else {
                continue;
            };
            if !ip.steps.is_empty() {
                continue;
            }
            let fns = a.closure.is_none_or(|c| {
                super::alpha::capture_ty(p, tys, c, k)
                    .is_none_or(|t| crate::props::ir_has_fns(tys, t))
            });
            if fns {
                return false;
            }
        }
    }
    true
}

/// The tasks of the component whose spawn site is in a body of a closure of
/// `fns` ([`super::alpha::unit_root`]: the closure body and the scope bodies,
/// handled bodies and clauses inside it; stage R0e).
fn inner_tasks(em: &Em<'_>, fns: &std::collections::BTreeSet<FnVal>) -> Vec<weft_facts::TaskId> {
    let mut out = Vec::new();
    for f in fns {
        let (FnVal::Closure(c) | FnVal::Made(c, _)) = f else {
            continue;
        };
        let Some(cb) = em.p.closures.get(c.index()).map(|d| d.body) else {
            continue;
        };
        for (i, b) in em.p.bodies.iter().enumerate() {
            let id = BodyId(u32::try_from(i).unwrap_or(u32::MAX));
            if super::alpha::unit_root(em.p, id) != cb {
                continue;
            }
            for blk in &b.blocks {
                let sites: Vec<weft_ir::SpawnId> = match &blk.term.kind {
                    TermKind::Spawn { site, .. } => vec![*site],
                    TermKind::Fork { sites, .. } => sites.clone(),
                    _ => Vec::new(),
                };
                out.extend(sites.iter().filter_map(|s| em.hx.task_ids.get(s).copied()));
            }
        }
    }
    out.sort_unstable();
    out.dedup();
    out
}

/// The facts of the captures of the closures `fns` that task `t` runs, in
/// state `st` at the spawn: `captures`, `mut_through` (the task writes the
/// places `writes`), `kept`, and the `ByRef` and `Kept` captures that can
/// hold a reference (`Handlers::task_cells`).
///
/// The result is true if a capture holds a function value of a caller that the
/// task does not run ([`kept_value`]). Then the task is pinned, also for a
/// caller.
///
/// # Errors
///
/// The errors of α.
fn task_captures(
    em: &mut Em<'_>,
    (st, block, n): (&State, weft_ir::BlockId, NodeId),
    t: weft_facts::TaskId,
    fns: &std::collections::BTreeSet<FnVal>,
    writes: &[PlaceId],
) -> Result<bool, AlphaError> {
    let mut keeps = false;
    let mut seen = std::collections::BTreeSet::new();
    let mut work: Vec<weft_ir::ClosureId> = fns
        .iter()
        .filter_map(|f| match f {
            FnVal::Closure(c) | FnVal::Made(c, _) => Some(*c),
            _ => None,
        })
        .collect();
    while let Some(c) = work.pop() {
        if !seen.insert(c) {
            continue;
        }
        let Some(decl) = em.p.closures.get(c.index()) else {
            continue;
        };
        let maker = decl.maker;
        // A capture of a closure body is a capture of the closure that
        // made it: the variables are in its maker. The task is pinned
        // (`opaque`, plan stage F19: a spawn in a closure body on a scope of
        // the maker). If the maker is the body that the template emits now,
        // the state `st` has the values of the sources: the captures are
        // checked as the captures of a closure of a function body (W0401,
        // W0403; P-2 of the review of group F, follow-up F20.2). A `Kept` or
        // a `ByRef` capture of the maker is the variable of its source
        // ([`super::alpha::capture_source`]).
        if em.p.closure_of(maker).is_some() && !em.facts.opaque.contains(&t) {
            em.facts.opaque.push(t);
        }
        if em.p.closure_of(maker).is_some() && maker != em.body {
            // A `ByMove` capture of the maker is its `E` variable: a linear
            // value that moves into the task (W0602 of a cancel).
            for cap in &decl.captures {
                if let Some((_, k, weft_ir::CaptureMode::ByMove)) =
                    super::alpha::env_capture(em.p, maker, &cap.source)
                {
                    if let Some(v) = em.vars.get(&VarKey::E(maker, k)) {
                        em.facts.captures.push((t, v));
                    }
                }
            }
            continue;
        }
        for cap in &decl.captures {
            if matches!(
                cap.mode,
                weft_ir::CaptureMode::Cap | weft_ir::CaptureMode::Kont
            ) {
                continue;
            }
            let (sb, src) = super::alpha::capture_source(em.p, maker, &cap.source);
            let src = &src;
            let v = em.base_var(sb, src)?;
            // The function values that the capture holds, also behind a
            // reference. A variable of a maker outside the facts is a capture
            // of the closure of the facts, so it counts too.
            let ty = super::alpha::place_ty(em.p, em.tys, sb, src);
            if ty.is_some_and(|t| crate::props::ir_has_fns(em.tys, t)) {
                let op = Operand::Copy(cap.source.clone());
                for f in &held_fns(em, maker, st, &op)? {
                    keeps |= kept_value(em, (block, n), (t, v), f);
                    // A closure behind a reference: its captures go to the
                    // task too.
                    if let FnVal::Closure(c2) | FnVal::Made(c2, _) = f {
                        work.push(*c2);
                    }
                }
            }
            let Some(v) = v else {
                continue;
            };
            em.facts.captures.push((t, v));
            let k = transfer::key(em.p, sb, src.local)?;
            let val = st.value(k, &[]).flat();
            // A captured closure: its captures are captures of the task. A
            // closure that another function made (`mk_cb(&n)`) has its
            // captures there: a nonportable one makes the variable that
            // holds it nonportable for the task (W0401, `npret`, plan stage
            // F19).
            for f in &val.fns {
                if let FnVal::Closure(c2) | FnVal::Made(c2, _) = f {
                    work.push(*c2);
                    if made_nonportable(em, *c2) {
                        if let Some(info) = em.facts.vars.get_mut(v.index()) {
                            info.flags.nonportable = true;
                        }
                    }
                }
            }
            let is_ref =
                ty.is_some_and(|t| matches!(em.tys.try_get(t), Some(weft_ir::Ty::Ref(..))));
            let root = em.roots.local(em.p, em.tys, em.facts, k.0, k.1).ok();
            // The references that the value holds: of a reference, or inside
            // a tuple, a struct, an `Option` or a `Vec` (o1_fork, plan stage
            // F19), and the root of a value that is not a reference.
            let mut refs: Vec<PlaceId> = val.refs.iter().copied().collect();
            if !is_ref {
                refs.extend(root);
            }
            let through = writes
                .iter()
                .any(|&m| refs.iter().any(|&r| at_or_below(em.facts, m, r)));
            if through {
                em.facts.mut_through.push((t, v));
            }
            // A capture of a capture of the maker gives only the checks of
            // a `fork` branch (W0401, W0403, and the `captures` of a linear
            // value). The cell of a variable of another body is not `kept`:
            // a closure can take the task out of the scope of that body
            // (RR4), so the end of the cell stays a conflict with the task.
            let nested = sb != maker || em.p.closure_of(maker).is_some();
            if nested {
                continue;
            }
            if cap.mode == weft_ir::CaptureMode::Kept {
                if let Some(r) = root {
                    em.facts.kept.push((t, r));
                }
            }
            let holds_refs = ty.is_some_and(|t| ir_props(em.tys, t).holds_refs);
            // The task reads the cell of the variable when it runs: each
            // later value of the variable (`finish_task_values` of the old
            // lowering).
            let shared = matches!(
                cap.mode,
                weft_ir::CaptureMode::ByRef | weft_ir::CaptureMode::Kept
            );
            if shared && holds_refs {
                em.hx.task_cells.push((t, v, val.refs.clone()));
            }
        }
    }
    Ok(keeps)
}

/// The function values that operand `op` of body `body` holds in state `st`,
/// also behind its references (`fs: &Vec<fn()>`). The references of a function
/// value are its environment, so they lead to no other value here: the
/// captures of a closure show them.
fn held_fns(
    em: &mut Em<'_>,
    body: BodyId,
    st: &State,
    op: &Operand,
) -> Result<std::collections::BTreeSet<FnVal>, AlphaError> {
    let mut out = transfer::operand(&mut em.cx(), body, st, op)?.flat().fns;
    out.extend(transfer::own_fns(&mut em.cx(), body, st, op)?.0);
    Ok(out)
}

/// A function value `f` of a caller that variable `v` holds, and that task `t`
/// captures. If the task runs the value, the caller checks the run (part
/// `runs`). A task that only keeps the value (`|| { let g = f; () }`) or gives
/// it to a callee that does not run it has no run, but the value goes to the
/// thread of the task, and it can hold a nonportable value.
///
/// A `fork` branch gives such a value an entry of the part `runs` as a task of
/// the branch: the caller then checks the captures of the value that it gives
/// (W0401). For a task of a scope, the result is true: the task is pinned.
fn kept_value(
    em: &mut Em<'_>,
    (block, n): (weft_ir::BlockId, NodeId),
    (t, v): (weft_facts::TaskId, Option<weft_facts::VarId>),
    f: &FnVal,
) -> bool {
    let (param, capture, result) = match f {
        FnVal::Param(i) => (*i, false, false),
        FnVal::ParamResult(i) => (*i, false, true),
        FnVal::Capture(k) => (*k, true, false),
        FnVal::CaptureResult(k) => (*k, true, true),
        FnVal::Unknown => (0, false, false),
        FnVal::Closure(_) | FnVal::Made(_, _) | FnVal::Item(..) => return false,
    };
    let known = !matches!(f, FnVal::Unknown);
    let runs = em.runs.iter().any(|(r, _)| {
        r.task_id == Some(t) && (r.param, r.capture, r.result) == (param, capture, result)
    });
    if known && runs {
        return false;
    }
    let fork = em
        .facts
        .tasks
        .get(t.index())
        .is_some_and(|x| x.kind == weft_facts::TaskKind::Fork);
    if !fork {
        if !em.facts.opaque.contains(&t) {
            em.facts.opaque.push(t);
        }
        return true;
    }
    if !known {
        // No caller gives the value, so the branch itself is the error.
        if let Some(info) = v.and_then(|v| em.facts.vars.get_mut(v.index())) {
            info.flags.nonportable = true;
        }
        return false;
    }
    em.kept.push(transfer::RunOf::kept_by_task(
        (param, capture, result),
        (em.body, block, n),
        t,
    ));
    false
}

/// Adds the values that a `fork` branch keeps ([`Em::kept`]) to the runs of the
/// body, after the templates of all nodes.
///
/// The run of a value that also goes to code of a caller stays the worst way
/// (`TaskHow::foreign`): a how of a task of the body would take its place, so the
/// task gets no entry in `task_runs`.
pub fn kept_runs(em: &mut Em<'_>) {
    for run in std::mem::take(&mut em.kept) {
        let same = |r: &transfer::RunOf| {
            (r.param, r.capture, r.result) == (run.param, run.capture, run.result) && r.task
        };
        let mine = |r: &transfer::RunOf| same(r) && r.task_id == run.task_id;
        let Some(t) = run
            .task_id
            .filter(|_| !em.runs.iter().any(|(r, _)| mine(r)))
        else {
            continue;
        };
        let unknown = em
            .runs
            .iter()
            .any(|(r, _)| same(r) && !r.in_task && !r.maker);
        if !unknown {
            em.unself.insert((run.param, run.capture));
            em.task_runs.push((t, run.param, run.capture, true));
        }
        em.runs.push((run, false));
    }
}

/// True if closure `c` was made outside the bodies of the component and a
/// capture of it holds a nonportable value.
fn made_nonportable(em: &mut Em<'_>, c: weft_ir::ClosureId) -> bool {
    let Some(decl) = em.p.closures.get(c.index()) else {
        return false;
    };
    // The maker is in the component if its result has a variable.
    let outside = em
        .vars
        .get(&VarKey::S(decl.maker, weft_ir::LocalId(0)))
        .is_none();
    let n = u32::try_from(decl.captures.len()).unwrap_or(0);
    outside
        && (0..n).any(|k| {
            super::alpha::capture_ty(em.p, em.tys, c, k)
                .is_some_and(|t| ir_props(em.tys, t).nonportable)
        })
}

/// `Join` `Main` and `Ret` (`docs/ir.md` 6.4, plan stage F18).
///
/// `Main`: the handle is used and moves; `joined_at(T, main)` for each task
/// that the handle must hold (`crate::analysis::tasks::must_join`);
/// `may_abort` (a child failure, a cancel); `escapes_at(main, Async)`. The
/// `join` can abort when the task is done, so it holds the result
/// (`held_result`, F3-6).
/// `Ret`: the result binds. The writes of each task that ends there become
/// `lends_mut` at the end of the component ([`task_ends`]).
///
/// # Errors
///
/// The errors of α.
pub fn join(em: &mut Em<'_>, nodes: &CallNodes, st: &State, task: &Operand, dest: &Place) -> R {
    use crate::analysis::tasks;
    let body = em.body;
    let main = nodes.main;
    let joined = tasks::must_join(&mut em.cx(), body, st, task)?;
    operand_moves(em, main, st, task, false, true)?;
    handle_write(em, main, st, task)?;
    let end = nodes.ret.unwrap_or(main);
    for site in joined {
        em.hx.join_nodes.push((site, end));
        if let Some(t) = em.hx.task_ids.get(&site).copied() {
            em.facts.joined_at.push((t, main));
            em.hx.task_ends.push((t, end));
            stopped_join(em, site, t, (main, nodes.ret));
        } else if crate::analysis::tasks::iface_index(site).is_some() {
            em.hx.iface_joins.push((site, main));
        }
    }
    em.facts.escapes_at.push((main, ASYNC.to_string()));
    if nodes.may_abort {
        em.facts.may_abort.push(main);
        if let Some(t) = em.place_ty(dest) {
            let v = transfer::operand(&mut em.cx(), body, st, task)?.flat();
            held_result(em, main, "join", t, &v);
        }
    }
    if let Some(r) = nodes.ret {
        let mut after = st.clone();
        tasks::join(&mut em.cx(), body, &mut after, task, dest)?;
        let v = match transfer::move_path(em.p, body, dest)? {
            Some((k, path)) => after.value(k, &path),
            None => Tree::leaf(transfer::operand(&mut em.cx(), body, st, task)?.flat()),
        };
        bind_dest(em, r, st, dest, &v)?;
    }
    Ok(())
}

/// The writes of each task that ends at a node of `ends` become `lends_mut`.
///
/// They go there (plan stage F18) when the facts of the component are whole: the
/// tasks that the task starts in a closure body (part `tasks`) have their
/// facts then. A task that a task starts begins at the same node and runs
/// on after the end of the outer task: its writes are not writes that end
/// there (plan stage F19).
pub fn task_end_lends(
    facts: &mut FnFacts,
    ends: &[(weft_facts::TaskId, NodeId)],
    frames: &[(weft_facts::TaskId, VarId)],
) {
    let ended: Vec<(VarId, NodeId)> = frames
        .iter()
        .flat_map(|&(t, v)| {
            facts
                .joined_at
                .iter()
                .filter(move |(u, _)| *u == t)
                .map(move |(_, n)| (v, *n))
        })
        .collect();
    facts.scope_end.extend(ended);
    let mut writes: BTreeMap<weft_facts::TaskId, Vec<PlaceId>> = BTreeMap::new();
    for &(t, m) in &facts.task_writes {
        writes.entry(t).or_default().push(m);
    }
    // A task that a task starts (a spawn in the code of the task, part
    // `tasks`) starts at the same node and runs on after the end of the
    // outer task: its writes are not writes that end there (plan stage F19).
    let mut starts: BTreeMap<weft_facts::TaskId, Vec<NodeId>> = BTreeMap::new();
    for &(t, n) in &facts.spawned_at {
        starts.entry(t).or_default().push(n);
    }
    for (t, e) in ends.iter().copied() {
        let mine = starts.get(&t).cloned().unwrap_or_default();
        let inner: Vec<PlaceId> = starts
            .iter()
            .filter(|(u, ns)| **u != t && ns.iter().any(|n| mine.contains(n)))
            .flat_map(|(u, _)| writes.get(u).into_iter().flatten().copied())
            .collect();
        for &m in writes.get(&t).into_iter().flatten() {
            if !inner.contains(&m) {
                facts.lends_mut.push((e, m));
            }
        }
    }
}

/// Notes that the `join` at `main` (with its normal successor `ret`) ends
/// task `t` of spawn site `site`, if the scope of the task is outside the
/// body: see [`stopped_joins`].
fn stopped_join(
    em: &mut Em<'_>,
    site: weft_ir::SpawnId,
    t: weft_facts::TaskId,
    (main, ret): (NodeId, Option<NodeId>),
) {
    if !super::handlers::own_spawn(em.p, em.body, site) {
        em.hx.stopped_joins.push((t, main, ret));
    }
}

/// The tasks that still run after an abort stopped their `join`.
///
/// `joined_at(T, main)` ends the task on each edge from the `join`, but a
/// cancel or a deadline can stop the `join` while the task runs. The frames
/// of the body then end before the scope of the task (which waits for the
/// task) does, if that scope is outside the body: the task runs on at each
/// node after an abort edge of the `join`.
pub fn stopped_joins(
    facts: &mut weft_facts::FnFacts,
    joins: &[(weft_facts::TaskId, NodeId, Option<NodeId>)],
) {
    for &(t, main, ret) in joins {
        let next: Vec<NodeId> = facts
            .cfg_edge
            .iter()
            .filter(|&&(a, b)| a == main && Some(b) != ret)
            .map(|&(_, b)| b)
            .collect();
        for n in next {
            if !facts.spawned_at.contains(&(t, n)) {
                facts.spawned_at.push((t, n));
            }
        }
    }
}

/// The tasks that call `t` ends (O3-9, plan stage F18).
///
/// The part `joins` of the summary of the callee gives the operands. For
/// each task that the operand of a joined handle must hold: if the callee
/// also joins the handle on each path of an abort (part `abort_joins`),
/// `joined_at(T, main)`, and the writes of the task become `lends_mut` at
/// `Ret`. Else the task ends only on the normal path (follow-up F19.3,
/// E-1): an abort of the callee before its `join` leaves the task running,
/// and the abort edge leaves `Main`. Then `joined_at(T, ret)`, and the
/// `lends_mut` go to the normal `FrameEnd`. A handle of a task of a caller
/// goes to the part `joins` of the body, with the same node.
///
/// # Errors
///
/// The errors of α.
pub fn call_joins(em: &mut Em<'_>, nodes: &CallNodes, st: &State, t: &TermKind) -> R {
    use crate::analysis::tasks;
    if em.hx.task_ids.is_empty() && em.p.spawns.is_empty() {
        return Ok(());
    }
    let body = em.body;
    let ops: Vec<(Operand, bool)> = tasks::joined_ops(&mut em.cx(), body, st, t)
        .into_iter()
        .map(|(o, early)| (o.clone(), early))
        .collect();
    for (op, early) in &ops {
        let (at, end) = if *early {
            (nodes.main, nodes.ret.unwrap_or(nodes.main))
        } else {
            let Some(r) = nodes.ret else {
                continue;
            };
            (r, nodes.frame_end.unwrap_or(r))
        };
        for site in tasks::must_join(&mut em.cx(), body, st, op)? {
            if let Some(t) = em.hx.task_ids.get(&site).copied() {
                em.facts.joined_at.push((t, at));
                em.hx.task_ends.push((t, end));
                if *early {
                    stopped_join(em, site, t, (nodes.main, nodes.ret));
                }
            } else if tasks::iface_index(site).is_some() {
                em.hx.iface_joins.push((site, at));
            }
        }
    }
    Ok(())
}

/// A `join` or a `detach` of a handle in a variable, a parameter or a
/// capture.
///
/// The machine can write the place of the handle (it takes the task out),
/// so node `n` changes it (`mutates_at`, C5 of the fact oracle).
///
/// # Errors
///
/// The errors of α.
fn handle_write(em: &mut Em<'_>, n: NodeId, st: &State, task: &Operand) -> R {
    let (Operand::Copy(q) | Operand::Move(q)) = task else {
        return Ok(());
    };
    let body = em.body;
    // The facts of a closure body in the terms of its interface give its
    // summary: a change of its environment there would be a change of the
    // closure value at each run node. Its instantiated facts get it.
    let param =
        em.p.body(body)
            .and_then(|b| b.local(q.local))
            .is_some_and(|d| matches!(d.kind, LocalKind::Param(_) | LocalKind::User));
    let env = super::alpha::env_capture(em.p, body, q).is_some()
        && !transfer::in_interface(&em.cx(), body);
    if param || env {
        let al = em.alpha(st, q)?;
        em.facts
            .mutates_at
            .extend(al.places.iter().map(|&p| (n, p)));
    }
    Ok(())
}

/// The tasks of the component that scope body `sb` joins at its
/// `ScopeWait` and on its cleanup chain: each task of a spawn site of its
/// scope.
fn scope_tasks(em: &Em<'_>, sb: BodyId) -> Vec<weft_facts::TaskId> {
    let Some(weft_ir::BodyKind::Scope(k)) = em.p.body(sb).map(|b| b.kind) else {
        return Vec::new();
    };
    em.hx
        .task_ids
        .iter()
        .filter(|(site, _)| site_in_scope(em.p, &em.hx.site_scopes, **site, k))
        .map(|(_, t)| *t)
        .collect()
}

/// True if spawn site `site` starts its task in scope `k`: the spawn names
/// the scope, or the analysis finds that its scope operand can be only the
/// capability of `k` (`site_scopes`, stage R0e).
pub fn site_in_scope(
    p: &weft_ir::Program,
    site_scopes: &std::collections::BTreeMap<weft_ir::SpawnId, crate::analysis::tasks::SiteScope>,
    site: weft_ir::SpawnId,
    k: weft_ir::ScopeId,
) -> bool {
    p.spawns.get(site.index()).is_some_and(|d| {
        d.scope == Some(k)
            || (!d.fork
                && d.scope.is_none()
                && site_scopes.get(&site).and_then(|r| r.end(p)) == Some(k))
    })
}

/// `ScopeWait` (`docs/ir.md` 6.4, plan stage F18).
///
/// The scope capability is used; `joined_at(T, n)` for each task of the
/// scope; `may_abort` (a child failure, a cancel); each `TaskResult` local of
/// `orphans` gets the result of its task (`rebound_at`, `points_into`), if
/// [`spawn`] did not give it a linear result. The writes of the tasks
/// become `lends_mut` of the node after `n` (`nodes.ret`) at the end of the
/// component ([`task_ends`]).
///
/// # Errors
///
/// The errors of α.
pub fn scope_wait(
    em: &mut Em<'_>,
    nodes: &CallNodes,
    st: &State,
    scope: &Place,
    orphans: &[LocalId],
) -> R {
    let body = em.body;
    let n = nodes.main;
    let (a, _) = em.access(st, scope, false)?;
    em.apply(n, kernel::read(&a));
    // The tasks end at `n`; the node after it changes what they write
    // (`nodes.ret`: the first node of the next block).
    for t in scope_tasks(em, body) {
        em.facts.joined_at.push((t, n));
        if let Some(e) = nodes.ret {
            em.hx.task_ends.push((t, e));
        }
    }
    if let Some(weft_ir::BodyKind::Scope(k)) = em.p.body(body).map(|b| b.kind) {
        em.hx.scope_waits.push((k, n, nodes.ret));
    }
    if nodes.may_abort {
        em.facts.may_abort.push(n);
    }
    let mut after = st.clone();
    crate::analysis::tasks::scope_wait(&mut em.cx(), body, &mut after, orphans)?;
    for &l in orphans {
        let k = em.key(l)?;
        let v = after.value(k, &[]);
        // [`spawn`] gave the local its linear result.
        if v.flat().linear && spawned_here(em.p, body, l) {
            continue;
        }
        whole(em, n, st, k, &v);
    }
    Ok(())
}

/// Tells if the spawn statement of the `TaskResult` local `l` is in `body`.
fn spawned_here(p: &weft_ir::Program, body: BodyId, l: LocalId) -> bool {
    p.body(body).is_some_and(|b| {
        b.local(l).is_some_and(|d| {
            b.blocks.iter().any(|bl| {
                matches!(&bl.term.kind, weft_ir::TermKind::Spawn { site, .. }
                    if d.kind == LocalKind::TaskResult(*site))
            })
        })
    })
}

/// The cleanup chain of a scope body cancels and joins the tasks of its
/// scope at the `UnwindValue` of its `ScopeCap` local (V084, plan stage
/// F18): `joined_at(T, n)` for each task of the scope.
pub fn scope_unwind(em: &mut Em<'_>, n: NodeId, place: &Place) {
    let body = em.body;
    let cap = place.proj.is_empty()
        && em
            .p
            .body(body)
            .and_then(|b| b.local(place.local))
            .is_some_and(|d| d.kind == LocalKind::ScopeCap);
    if cap {
        for t in scope_tasks(em, body) {
            em.facts.joined_at.push((t, n));
        }
        if let Some(weft_ir::BodyKind::Scope(k)) = em.p.body(body).map(|b| b.kind) {
            em.hx.scope_unwinds.push((k, n));
        }
    }
}

/// `Detach` (`docs/ir.md` 6.4, plan stage F18).
///
/// The handle is used and moves; the result of the task goes away, so a linear result is the drop
/// pair of the terminator (`rebound_at` at `n`, `scope_end` at the node
/// `next` after it: W0601, ADR 0007).
///
/// # Errors
///
/// The errors of α.
pub fn detach(
    em: &mut Em<'_>,
    n: NodeId,
    st: &State,
    block: weft_ir::BlockId,
    task: &Operand,
    next: Option<NodeId>,
) -> R {
    operand_moves(em, n, st, task, false, true)?;
    handle_write(em, n, st, task)?;
    if let Some(d) = em.vars.get(&VarKey::D(em.body, block, super::nodes::TERM)) {
        if em.facts.var(d).flags.linear {
            em.facts.rebound_at.push((d, n));
            // The pair ends at `next`: W0601 there, and no later node sees
            // the dropped value (no W0602 at a later node that can abort,
            // N1 of `r3/issues.md`).
            if let Some(x) = next {
                em.facts.scope_end.push((d, x));
                em.facts.moved_at.push((d, x));
            }
        }
    }
    Ok(())
}

/// The scope capability of scope body `sb` binds at `Main` of its
/// `scope` (`n`); the scope performs `Async`, and it can abort (a cancel,
/// `docs/ir.md` 6.4, plan stage F18).
///
/// # Errors
///
/// The errors of α.
pub fn scope_main(em: &mut Em<'_>, n: NodeId, sb: BodyId, may_abort: bool) -> R {
    if let Some(cap) = em.p.body(sb).and_then(|b| {
        b.locals
            .iter()
            .position(|d| d.kind == LocalKind::ScopeCap)
            .and_then(|i| u32::try_from(i).ok())
    }) {
        let k = transfer::key(em.p, sb, LocalId(cap))?;
        let v = crate::analysis::tasks::scope_cap_value(em.p, em.tys, em.facts, em.roots, k)?;
        let saved = em.body;
        em.body = sb;
        whole(em, n, &State::new(), k, &v);
        em.body = saved;
    }
    em.facts.escapes_at.push((n, ASYNC.to_string()));
    if may_abort {
        em.facts.may_abort.push(n);
    }
    Ok(())
}

/// `Scope` `Exit` (`docs/ir.md` 6.4, plan stage F18): `_0` of the scope body
/// `sb` is used (and moves, if it can be linear), and the destination gets
/// the value `value`.
///
/// # Errors
///
/// The errors of α.
pub fn scope_exit(
    em: &mut Em<'_>,
    x: NodeId,
    st: &State,
    sb: BodyId,
    dest: &Place,
    value: &Tree,
) -> R {
    if let Some(ret) = em.p.body(sb).map(|b| b.ret) {
        let k = transfer::key(em.p, sb, ret)?;
        if let Some(s) = em.s_var(k) {
            em.facts.uses.push((s, x));
            if em.facts.var(s).flags.linear {
                em.facts.moved_at.push((s, x));
            }
        }
        let vars = em.vars;
        em.facts.uses.extend(
            vars.parts_of(k.0, k.1)
                .iter()
                .filter(|(kind, _, _)| *kind == PartKind::H)
                .map(|(_, _, v)| (*v, x)),
        );
    }
    bind_dest(em, x, st, dest, value)
}

/// The end of the component (plan stage F18).
///
/// Each node where a task ends changes what the task writes (`lends_mut`): a reference that the body
/// made while the task ran is invalid after it (W0301). A task that a
/// later `ByRef` value of a captured variable reaches reads (and, with
/// `mut_through`, writes) what each value of the variable points into.
pub fn task_ends(em: &mut Em<'_>) {
    let cells = std::mem::take(&mut em.hx.task_cells);
    for (t, v, at_spawn) in cells {
        let places: Vec<PlaceId> = em
            .facts
            .points_into
            .iter()
            .filter(|(x, q)| *x == v && !at_spawn.contains(q))
            .map(|(_, q)| *q)
            .collect();
        let through = em.facts.mut_through.contains(&(t, v));
        for q in places {
            em.facts.task_reads.push((t, q));
            if through {
                em.hx.own_writes.insert((t, q));
                em.facts.task_writes.push((t, q));
            }
        }
    }
    let ends = std::mem::take(&mut em.hx.task_ends);
    em.task_end_list.extend(ends);
    // A task does not keep a variable that a reference of the task points
    // into (a captured reference): the reference is invalid after the end
    // of the variable (as the old lowering, `borrowed_roots`).
    let roots_of = |f: &FnFacts, q: PlaceId| f.places.get(q.index()).map(|i| i.root);
    let mut borrowed: std::collections::BTreeSet<_> = std::collections::BTreeSet::new();
    for &(t, v) in &em.facts.captures {
        for &(x, q) in &em.facts.points_into {
            if x == v {
                if let Some(r) = roots_of(em.facts, q) {
                    borrowed.insert((t, r));
                }
            }
        }
    }
    let kept = std::mem::take(&mut em.facts.kept);
    let facts = &*em.facts;
    let kept: Vec<_> = kept
        .into_iter()
        .filter(|&(t, r)| roots_of(facts, r).is_none_or(|x| !borrowed.contains(&(t, x))))
        .collect();
    em.facts.kept = kept;
    em.facts.task_reads.sort();
    em.facts.task_reads.dedup();
    em.facts.task_writes.sort();
    em.facts.task_writes.dedup();
}

/// Removes the escapes that app `app` added at its run node (from index
/// `escapes` of `escapes_at`) for an effect that a local handler of a
/// callee serves around the run (`Applied::handled`, plan stage R0z O97B,
/// part 1). Only a function item and code of a caller (a value of the
/// interface) perform with the handlers of the frame that runs them; a
/// closure performs with the handlers where it was made.
///
/// The `multi_at` entry of the app (from index `multi`) goes too if each
/// effect with a `multi` operation that the app performs through the row is
/// served so, and nothing else of the app can resume more than once.
fn handled_escapes(em: &mut Em<'_>, app: &transfer::Applied, escapes: usize, multi: usize) {
    if app.handled.is_empty() || app.closure.is_some() || (app.code && app.run.is_none()) {
        return;
    }
    let new = em
        .facts
        .escapes_at
        .split_off(escapes.min(em.facts.escapes_at.len()));
    em.facts.escapes_at.extend(
        new.into_iter()
            .filter(|(_, e)| !handles(&app.handled, e, app_ops(app, e))),
    );
    let multi_row: Vec<&str> = app
        .summary
        .performs
        .iter()
        .filter(|pf| matches!(pf.cap, crate::analysis::summary::CapIface::Row))
        .map(|pf| pf.effect.as_str())
        .filter(|e| {
            em.tys
                .effects()
                .iter()
                .any(|d| d.identity == *e && d.ops.iter().any(|o| o.multi))
        })
        .collect();
    let only_row = !app.summary.unknown_multi && app.summary.runs.iter().all(|r| !r.multi);
    if only_row
        && !multi_row.is_empty()
        && multi_row
            .iter()
            .all(|e| handles(&app.handled, e, app_ops(app, e)))
    {
        em.facts.multi_at.truncate(multi);
    }
}

/// The operations of effect `e` that app `app` performs, if it knows them
/// (plan stage R0z O97B, P-OP).
fn app_ops<'a>(
    app: &'a crate::analysis::transfer::Applied,
    e: &str,
) -> Option<&'a std::collections::BTreeSet<u32>> {
    app.ops.as_ref().and_then(|m| m.get(e))
}

use crate::analysis::summary::handles;
