//! The fact oracle and trace conformance (`docs/ir.md` 8.5): the hypotheses
//! of the proof link (B6) checked on runs of the IR engine.
//!
//! The oracle runs with [`RunOptions::fact_oracle`](crate::RunOptions). It
//! reads the facts of each component of a program in scope
//! (`weft_sema::factgen::components`) and the tables that map the IR to them:
//! the node of each IR location, the roots, the variables and the versions
//! of the parts. Each frame of the entry body of a component has a state,
//! and so has each frame of a closure body of the component (stage F11: the
//! closure body is a component of the facts of its function, from its node
//! `closure entry`). A captured cell of a closure frame is the cell of
//! `env.k` (capture `k`), and the targets of the references in it are
//! `(*env.k)` and below: α of the instantiated closure body names them with
//! the places of the maker (F12-fix). A move of a whole `ByMove` capture is
//! a move of its `E` variable.
//!
//! - **Trace conformance (A1).** Each op of the IR engine has its IR
//!   location. When the location of the next op of a frame changes, the
//!   oracle finds the nodes of the new location that a path of `cfg_edge`
//!   reaches from the nodes of the old one. The path can go through the
//!   other phases of the old terminator and through nodes whose location has
//!   no op (a `Goto` that falls through, an `Uninit`, the entry node). No
//!   such node is a failure: the run left the graph of the facts. An abort
//!   path goes from the aborting terminator to its cleanup copy in the same
//!   way.
//! - **The cell-to-root map.** A concrete place gets the fact places of an
//!   IR place that reaches it: a slot of the frame is its local; a cell that
//!   a value of the frame owns (a `Box`, the buffer of a `Vec`, an `Rc`
//!   object) is the place of the owner with the step of the handle; the
//!   target of a reference parameter at the entry of the frame is the
//!   `Param` root of the parameter, and a target behind it the `Held` root.
//!   α (`weft_sema::factgen::alpha`) gives the fact places of the IR place,
//!   with the roots of the component. A place that no IR place reaches
//!   (for example the result of a call that points into memory of a caller
//!   that no parameter names) has no name: the oracle counts it and does not
//!   check it.
//! - **C1 (points-into cover).** At the entry of each node, each reference
//!   that a used variable holds at run time is inside a `points_into` place
//!   of the variable. `S(l)` holds the references of the value of `l`,
//!   except the parts with variables of their own; the versions of a part
//!   hold the references of the part.
//! - **C2 (holder cover).** When the run follows a reference that a local of
//!   the frame holds, the node uses a variable of that local.
//! - **C4 (free cover).** The end of the cell of a local (`Dead`, also in a
//!   cleanup chain) has a `frees_at` at the node for a place at or above the
//!   root of the local.
//! - **C5 (change cover).** A write of a place that had a value has a
//!   `mutates_at` or a `lends_mut` at the node for a place at or above it.
//!   A read has a `reads_at` for a place that overlaps it.
//! - **D1 (move cover).** A move of a value that is not a copy value at run
//!   time has `moved_at` of the variable of its local at the node, and a
//!   move of a part also `moved_part` of the part.
//! - **D4 (suspension cover).** An abort that unwinds a frame with a live
//!   linear value has `may_abort` at the aborting node.
//! - **C6 (fault cover, `oracle/facts/fault.rs`).** A read of a cell that an earlier op
//!   freed (a dangling reference) has an error of memory safety in the
//!   facts of a frame that was alive at the free, on the path of the run
//!   of the frame from the free. Else the facts lose an event of the run,
//!   and the message names the fact that is missing or wrong.
//!
//! - **A3 (summary cover, the summary oracle, stage F13).** An access of a
//!   callee (a function, a closure, or a callee of these) is also an access
//!   of each frame below it on the stack that waits at a run node. Each
//!   change of a place that such a frame can name has a `mutates_at` or a
//!   `lends_mut` at its run node for a place at or above it, and each read a
//!   `reads_at` that overlaps it: the facts of the summary that the run node
//!   applies (σ maps the interface of the callee to the places of the
//!   frame). A reference that a callee writes into a place of such a frame
//!   (parts `puts` and `put_fns`) is inside a `points_into` place of a
//!   variable that holds the place. A place that the frame cannot name (a
//!   local of the callee) is not checked, and the report counts it. At most
//!   [`SUMMARY_DEPTH`] frames below the callee are checked.
//!
//! - **A5 (clause cover, stage F17.2).** A clause of a local handler runs
//!   from a node of its handled body: the frames above the `handle` that
//!   are of the component of the handled body wait at their nodes. A node
//!   there with `escapes_at` of the effect of the handler and no
//!   `performs_at` with the capability of the handler is a failure: the
//!   facts send the effect past the function, and the clause does not run
//!   at the node. If no node of these frames has `performs_at` with the
//!   capability of the handler, that is a failure too (HENV-SHADOW): the
//!   facts send the effect to another handler, for example an inner
//!   handler of the same effect, and the clause runs at no node. This
//!   check is only for a clause with a resume point: a clause with none
//!   aborts to its handler, and trace conformance checks the abort edge.
//!   The frames of the walk are the frames of the run of the handler (stage
//!   O97, issue #97): a frame whose run line does not hold the run of the
//!   handled body, or whose body is the function body of the unit or a
//!   closure body that holds the handled body, is code of another run, a
//!   callee, and ends the walk. A node with another capability of the
//!   handler, or a perform through a captured capability that runs the
//!   clause (`Emitted::cap_runs`), is not a failure of the escape check, but
//!   only `performs_at` with the capability of the table of the component
//!   runs the clause. A copied frame of a `multi` continuation (stage O95,
//!   issue #95) is a frame of the walk too: it has the nodes of the phase of
//!   its IR location (the entry nodes on the normal path, the view of a
//!   tracked frame that waits there; only positive evidence under an
//!   unwinding), and the handler comes from the first frame above the mark.
//!
//! - **The task cover (plan stage R0z Z9a).** A task whose spawn has a
//!   second node of the run (a node of kind `spawn task`: the task runs a
//!   value more than once) runs on its own stack, so A3 does not see the
//!   frame of the spawn. The oracle names each access of the task with the
//!   frame of the run of the body of the spawn (the innermost tracked frame
//!   of the spawn). Each change of a place that the frame can name is in
//!   `task_writes(T, _)` or in the changes of the nodes of the spawn, and
//!   each read in the accesses of `T` or of these nodes. For a task that
//!   runs code of a caller (`opaque(T)`), a place behind a parameter does not
//!   count: the caller checks the value that it gives as a task. A frame
//!   below the frame of a spawn that waits at a call with late slots (plan
//!   stage R0z Z9c-B: a node of kind `call task late`) gives the task a
//!   cover too: the tasks of the cover are the tasks of the late nodes of
//!   the call, and the nodes are the nodes of the call.
//!
//! - **The `with` check (plan stage R0z Z9c-A, C7).** The summary of a body
//!   says how the body runs each function value of its interface as a task:
//!   the other values of the interface that it runs while the task runs are
//!   in `with`, and a second run of the value itself at that time is
//!   `twice`. The oracle names the closure values of the interface of each
//!   frame of a function or closure body (its parameters and captures that
//!   hold a closure). A task that runs such a value `j` of a frame starts
//!   from a stack with the frame on it. While the task runs, a run of
//!   another value `k` of the interface of the frame, as plain code by the
//!   frame or a callee of it, or as a new task, must be in `with` of the run
//!   of `j` in the summary (for two tasks: of one of the two runs); a run of
//!   `j` itself must be `twice`. A run in the worst way (`foreign`) passes.
//!   The check skips a value that two entries of the interface hold, a run
//!   of a capture beside a run of a parameter (`with` has one kind), a run
//!   that the task itself makes, and a run through a clause frame or through
//!   a frame that the oracle does not follow.
//!
//! Rules of the oracle (`docs/ir.md` 8.5, "As built (F9)"): the read of `_0`
//! at `Return`, a whole write of a temporary or of `_0`, the read of the
//! buffer handle of an array and an access of a cell that the op frees need
//! no fact; a take inside a native function or a `Drop` is a write; a side
//! of a split counts as the element step. The old cell of a temporary that
//! gets a new cell (a promoted temporary in a loop, stage F10a) keeps the
//! name of the local.
//!
//! The checks on a frame in unwind mode are trace conformance and C4: the
//! cleanup chain ends the frame, and `unwound_at` invalidates what points
//! into it. A failure stops the run with a fault whose message starts with
//! `fact oracle` or `trace conformance`: a defect of the fact generator (or
//! of the oracle) with a concrete program and step.

use std::collections::{HashMap, HashSet};
use std::rc::Rc;

mod fault;

use weft_facts::{FnFacts, NodeId, PlaceId, TaskId, VarId};
use weft_ir::{BodyId, DerefKind, FieldIdx, LocalId, Proj, VariantIdx};
use weft_sema::factgen::alpha::{self, Roots};
use weft_sema::factgen::handlers;
use weft_sema::factgen::holders::PartVersions;
use weft_sema::factgen::nodes::{Phase, NORMAL, TERM};
use weft_sema::factgen::vars::VarKey;
use weft_sema::factgen::Component;
use weft_sema::irbuild::Built;

use crate::code::Code;
use crate::heap::Heap;
use crate::value::{CellId, ClosureVal, Place, Value};

/// One step of the IR trace (`--ir-trace`): a frame starts the ops of an IR
/// location.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IrStep {
    /// The frame: a number that the run gives each code frame.
    pub frame: u64,
    /// The body.
    pub body: u32,
    /// The block.
    pub block: u32,
    /// The statement, or the number of statements for the terminator.
    pub stmt: u32,
}

/// What the fact oracle saw in a run.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FactReport {
    /// Why the oracle checked nothing (a program that is not in scope, or a
    /// run with no facts of the `ir` pipeline), or `None`.
    pub skipped: Option<String>,
    /// The frames that the oracle followed.
    pub frames: u64,
    /// The node changes that trace conformance checked.
    pub steps: u64,
    /// The checks of C1, C4, C5, D1 and D4.
    pub checks: u64,
    /// The concrete places that the cell-to-root map cannot name.
    pub unnamed: u64,
    /// The checks of the summary oracle (A3): an access of a callee that a
    /// frame that waits at a run node can name, and a reference that a
    /// callee puts into a place of such a frame.
    pub summary: u64,
    /// The accesses and references of a callee that the summary oracle did
    /// not check: a place that the frame below cannot name, a captured cell
    /// of a closure that a callee puts there, a place of another body.
    pub summary_unnamed: u64,
    /// The frames that the summary oracle did not check: a frame below the
    /// callee that unwinds, or that the oracle does not follow (`uid` 0: a
    /// copied frame of a continuation), at each op of a callee; and each op
    /// of a frame that the oracle does not follow.
    pub summary_skipped: u64,
    /// The checks of the task cover (plan stage R0z Z9a): an access of a
    /// task whose spawn has a second node of the run, to a place that the
    /// frame of the spawn can name.
    pub task: u64,
    /// The accesses of such a task that the task cover did not check: a
    /// place that the frame of the spawn cannot name.
    pub task_unnamed: u64,
    /// The checks of D4 that the oracle did not make: a frame that waits at
    /// a `handle` or at a `resume` unwinds, and no frame of its component
    /// unwound above it (plan stage F14).
    pub abort_skipped: u64,
    /// The checks of A4 (plan stage F17): a clause frame continues after its
    /// `resume`, and the rest of the handled body changed or freed the
    /// target of a reference that a local of the frame holds.
    pub resume: u64,
    /// Such references whose local has no `points_into` place: A4 does not
    /// check them.
    pub resume_unnamed: u64,
    /// The checks of A4 of re-entries (stage R0k-c2): a reference of a frame
    /// of a `multi` continuation whose node has a `Copy` node, at a copy of
    /// the frame (each `resume` of the continuation).
    pub reentry: u64,
    /// The checks of A5 (plan stage F17.2): a clause of a local handler
    /// runs, and a node of its handled body has `performs_at` with the
    /// capability of the handler.
    pub clause: u64,
    /// The checks of the `with` check (plan stage R0z Z9c-A, C7): a run of a
    /// value of the interface of a frame while a task of the frame runs a
    /// value of its interface.
    pub with: u64,
    /// The resume events of the continuation of a clause frame that the
    /// oracle follows (issue #96, [`FactOracle::clause_resumed`]).
    pub site_flips: u64,
    /// Such events while the clause frame is at a node that is not a
    /// `handle`, a `resume`, a runtime resume node or a `scope`: a form of a
    /// resume point that no stage names.
    pub site_flips_other: u64,
    /// The frames of A5 that do not give `ran` and that have a node with
    /// another capability of the handler or a perform through a captured
    /// capability that runs the clause (stage O97, cause C of issue #97):
    /// the escape check does not fail on them.
    pub clause_covered: u64,
    /// The frames of A5 that are copies of a `multi` continuation (stage
    /// O95, issue #95): A5 used the nodes of their IR location.
    pub clause_copied: u64,
    /// The A5 checks whose tracked first frame names another handler than
    /// the code of the clause (stage O95): the check keeps the handler of
    /// the frame. A test counter; it is 0 on the gate.
    pub clause_handler_mismatch: u64,
    /// The tracked frames of A5 whose nodes differ from the view of a copy
    /// at the same place (stage O95). A test counter.
    pub clause_loc_mismatch: u64,
    /// The copies of clause frames that wait at their `resume` by the view
    /// of their IR location (A4, stage O95b).
    pub copy_waits: u64,
    /// The tracked clause frames at their `resume` whose `resume` nodes
    /// differ from the view of a copy at the same place (stage O95b). A test
    /// counter.
    pub wait_loc_mismatch: u64,
    /// The checks of C6 (the fault cover): a tracked frame reads a cell
    /// that an earlier op freed (a dangling reference).
    pub faults: u64,
    /// Such reads that C6 did not check: the time of the free is not known,
    /// or no frame of the stack was alive at the free.
    pub fault_skipped: u64,
    /// Such reads of a program that the checker rejects, with no error in
    /// the facts on the run: another check of the checker (for example a
    /// rule of the summaries) rejects the program. C6 passes them.
    pub fault_rejected: u64,
}

/// What the IR of a run gives the fact oracle: the IR and the components.
#[derive(Clone, Debug)]
pub struct FactInput {
    /// The IR.
    pub built: Built,
    /// The components of the program, or why the oracle checks nothing.
    pub comps: Result<Vec<Component>, String>,
    /// True if the checker rejects the program (an error diagnostic), false
    /// if it accepts it, `None` if the run does not know (a run of an
    /// analysis). C6 uses it (`oracle/facts/fault.rs`).
    pub rejected: Option<bool>,
}

/// An access of a place that the heap records for the oracle.
#[derive(Clone, Debug)]
pub enum HeapEvent {
    /// A read of the value at a place.
    Read(Place),
    /// A write of the value at a place: true if the place had no value (a
    /// first value).
    Write(Place, bool),
    /// A move out of a place.
    Take(Place),
    /// The run follows the reference at a place.
    Deref(Place),
    /// A cell ends: a buffer, a box or an `Rc` object is freed, or the cell
    /// of a local ends.
    Free(CellId),
    /// The run gets the value of a freed cell, or writes it (a dangling
    /// reference): a read or a write through a place, the elements of a
    /// buffer (a `Vec`, a slice, its length), or the target of a box or an
    /// `Rc` (a display, a comparison). Only C6 reads it.
    Freed(CellId),
}

/// What a variable is at run time.
#[derive(Clone, Copy, Debug)]
enum VarRole {
    /// `S(l)`: the value of local `l`.
    Local(LocalId),
    /// A version of the part with this index in [`Comp::parts`].
    Part(usize),
}

/// A component with the indexes of the checks.
#[derive(Clone, Debug)]
struct Comp {
    /// The index of the component of the facts (`FactInput::comps`): a
    /// function body, its closure bodies, its handled bodies and its
    /// clauses share it.
    unit: usize,
    /// The body is a clause: its nodes are in the terms of the clause (its
    /// parameters), not of the site.
    clause: bool,
    /// For a clause: the `Post` nodes of its `handle`. The code of the
    /// clause after its `resume` runs there, in the terms of the site.
    post: Vec<NodeId>,
    body: BodyId,
    facts: FnFacts,
    roots: Roots,
    tys: weft_ir::TyTable,
    entry: NodeId,
    succ: Vec<Vec<NodeId>>,
    /// The location of each node: the block and the statement (or [`TERM`]).
    loc: Vec<Option<(u32, u32)>>,
    /// The nodes of each location.
    at_loc: HashMap<(u32, u32), Vec<NodeId>>,
    /// The entry nodes of each location on the normal path (phase `Main` or
    /// `Overwrite`): the view of a copied frame there (stage O95).
    entry_at: HashMap<(u32, u32), Vec<NodeId>>,
    /// True for a node whose location has no op.
    silent: Vec<bool>,
    uses: Vec<Vec<VarId>>,
    points: HashMap<VarId, Vec<PlaceId>>,
    frees: Vec<Vec<PlaceId>>,
    changes: Vec<Vec<PlaceId>>,
    reads: Vec<Vec<PlaceId>>,
    moved: Vec<Vec<VarId>>,
    moved_part: Vec<Vec<PlaceId>>,
    may_abort: Vec<bool>,
    roles: HashMap<VarId, VarRole>,
    s_of: HashMap<LocalId, VarId>,
    /// The `S` variable of each local of each body of the component (the
    /// maker of a closure body names a captured reference with it).
    s_any: HashMap<(u32, LocalId), VarId>,
    /// The `E` variable of each `ByMove` capture of a closure body, by the
    /// index of the capture.
    e_of: HashMap<u32, VarId>,
    /// The variables of each local: `S`, the versions of its parts, and the
    /// `U`, `C`, `W` and `N` variables of its places.
    of_local: HashMap<LocalId, Vec<VarId>>,
    parts: Vec<PartVersions>,
    /// The variables of each heap slot of the entry body, by the fact place
    /// of the slot.
    slots: Vec<(PlaceId, Vec<VarId>)>,
    /// The roots of the locals that the facts name.
    local_roots: HashMap<LocalId, PlaceId>,
    /// The blocks that end with `Return`, and the local `_0`.
    returns: HashSet<u32>,
    ret: LocalId,
    /// A scope body (follow-up F19.3): the oracle follows its frames only
    /// for trace conformance and the task check ([`FactOracle::light_step`]).
    light: bool,
    /// The tasks that each node starts (`spawned_at`), but the tasks of
    /// `waits`: no task of the run is one of them.
    spawns: Vec<Vec<TaskId>>,
    /// The tasks that end after each node (`joined_at`).
    joins: Vec<Vec<TaskId>>,
    /// The tasks of the calls that stand for the tasks that can run while a
    /// clause of a local handler runs at the call (follow-up F19.5,
    /// `weft_sema::factgen::templates::WaitTask`).
    waits: Vec<weft_sema::factgen::templates::WaitTask>,
}

/// A target of a reference: a place, or the elements of a buffer (a slice).
#[derive(Clone, Debug)]
enum Target {
    Place(Place),
    Elems(CellId),
}

impl Target {
    /// The cell of the target.
    const fn cell(&self) -> CellId {
        match self {
            Self::Place(p) => p.cell,
            Self::Elems(c) => *c,
        }
    }

    /// True if an access of the place at `path` of the cell of the target
    /// (`None`: the whole cell ends) reaches the target: the place is at,
    /// above or below the target.
    fn reached_by(&self, path: Option<&[u32]>) -> bool {
        match (self, path) {
            (_, None) | (Self::Elems(_), _) => true,
            (Self::Place(t), Some(p)) => t.path.starts_with(p) || p.starts_with(&t.path),
        }
    }
}

/// A clause frame that waits at a `resume` (A4, plan stage F17): the rest
/// of the handled body runs above it. The `Resume` node lends and frees what
/// that code changes and frees (`lends_mut`, `releases_at`).
#[derive(Clone, Debug)]
struct Wait {
    /// The component of the clause frame.
    comp: usize,
    /// The nodes of the `resume`.
    nodes: Vec<NodeId>,
    /// The task of the frame.
    task: usize,
    /// The frame (0 for a copy of a frame).
    uid: u64,
    /// Each reference that a local of the frame holds, with the local.
    refs: Vec<(Target, LocalId)>,
    /// The references whose target an access of the code above reached,
    /// with the kind of the access, and true if a frame of the unit of the
    /// component `comp` made it (plan stage R0z Z2, fix 1: the facts of
    /// `comp` see that access).
    hits: Vec<(usize, &'static str, bool)>,
    /// For a frame in a `multi` continuation that a caller frame of the
    /// continuation runs (A4 of copies, plan stage F17.1): the fact places
    /// of each reference in the terms of that caller frame, and `nodes` are
    /// the `Copy` nodes of its run node. `None` for a clause frame that
    /// waits at its `resume`.
    names: Option<Vec<Vec<PlaceId>>>,
}

/// A frame of a `multi` continuation whose node has a `Copy` node in the
/// facts (A4 of re-entries, stage R0k-c2): each later `resume` runs a copy
/// of the frame again from the node, and the `Copy` node gives the state of
/// its locals there. A place that the copied frames own has a copy in the
/// state at the operation (E5: a reference into it is valid); a shared place
/// has its state after the previous run.
#[derive(Clone, Debug)]
struct Reentry {
    /// The component of the frame.
    comp: usize,
    /// The `Copy` nodes of the node of the frame.
    copies: Vec<NodeId>,
    /// The task of the frame.
    task: usize,
    /// Each reference that a local of the frame holds at the operation,
    /// with the local.
    refs: Vec<(Target, LocalId)>,
    /// The references whose target an access since the operation reached
    /// (a write strictly above it, a move at or above it, a free), with the
    /// kind of the access.
    hits: Vec<(usize, &'static str)>,
    /// For each reference: its target is a place in the buffer of a `Vec`
    /// (stage R0k-c2 fix 1). A write of the whole buffer (as `clear` or
    /// `push`) changes the elements: an unstable step.
    bufs: Vec<bool>,
    /// The copies of the frame so far.
    runs: usize,
}

/// The target of a reference parameter at the entry of a frame, or a
/// captured cell of a frame of a closure body.
#[derive(Clone, Debug)]
struct Anchor {
    /// The concrete place.
    place: Place,
    /// The parameter local (the environment for a captured cell).
    local: LocalId,
    /// The index of the parameter. A captured cell has none: α names the
    /// places of the environment itself.
    param: Option<u32>,
    /// The projections from the parameter local to the place.
    proj: Vec<Proj>,
}

/// The state of one frame.
#[derive(Clone, Debug)]
struct FrameFacts {
    comp: usize,
    /// The nodes of the current location.
    cur: Vec<NodeId>,
    /// The current location.
    at: Option<(u32, u32)>,
    anchors: Vec<Anchor>,
    /// The old cells of the temporaries that got a new cell (`LiveTemp`
    /// again, a promoted temporary in a loop): a reference of an earlier
    /// iteration points into such a cell, and its name is the local.
    retired: HashMap<CellId, LocalId>,
    /// For the frame of a clause: the component and the nodes of the node
    /// that runs the clause (a `perform` of the handled body, in the terms
    /// of the site), if the frame that ran the op is of the same component.
    site: Option<(usize, Vec<NodeId>)>,
}

/// A code frame above the mark of the handler of a perform, for A5 (stage
/// O95, issue #95): a tracked frame or a copy of a `multi` continuation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClauseFrame {
    /// The frame (0 for a copy).
    pub uid: u64,
    /// The IR location (body, block, statement) of the op that the frame
    /// waits at: its last op.
    pub at: Option<(u32, u32, u32)>,
    /// The frame directly above it.
    pub over: Over,
}

/// The frame directly above a code frame of [`ClauseFrame`] (stage O95).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Over {
    /// None: the frame performs.
    Top,
    /// The mark of a `handle`: the frame waits for its handled body.
    Handle,
    /// Another code frame: the frame waits at a call or a run node.
    Code,
    /// The mark of a clause: the frame waits at a `handle` while a clause
    /// of its handler runs.
    Clause,
    /// An unwinding.
    Unwind,
    /// Another frame (a scope, a marker of `sim.run` or `with_timeout`, a
    /// fork).
    Other,
}

/// True if A5 uses the negative evidence of a copy (a node with no
/// `performs_at`, a node with `escapes_at`; stage O95). The switch of the
/// fallback: false keeps only the positive evidence of copies.
const COPY_NEGATIVE: bool = true;

/// The hand-off of a run line from [`FactOracle::clause_run`] to the clause
/// frame that the perform starts next (stage O97, issue #97). Each clause run
/// clears it first, also when it returns early, and the next frame takes it,
/// so a clause frame never gets the line of an older clause run.
#[derive(Clone, Debug, Default)]
struct LineHandoff(Option<Rc<[u64]>>);

impl LineHandoff {
    /// A clause run starts: no line yet.
    fn begin(&mut self) {
        self.0 = None;
    }

    /// The clause run found the line of its handled body.
    fn set(&mut self, line: Option<Rc<[u64]>>) {
        self.0 = line;
    }

    /// A frame starts: it takes the line, and the hand-off is empty.
    const fn take(&mut self) -> Option<Rc<[u64]>> {
        self.0.take()
    }
}

/// The base of a cell in the heap index: a local or an anchor.
#[derive(Clone, Debug)]
enum Base {
    Local(LocalId),
    Anchor(usize),
}

/// The scope bodies of component `c`, each with the `Main` node of its
/// `scope` terminator (follow-up F19.3).
fn scope_entries(built: &Built, c: &Component) -> Vec<(BodyId, NodeId)> {
    let p = &built.program;
    let mut out = Vec::new();
    for (k, &n) in c.emitted.table.iter() {
        if k.at != TERM || k.phase != Phase::Main || k.dest != NORMAL {
            continue;
        }
        let term = p
            .bodies
            .get(k.body.index())
            .and_then(|b| b.blocks.get(k.block.index()))
            .map(|blk| &blk.term.kind);
        let Some(weft_ir::TermKind::Scope { scope, .. }) = term else {
            continue;
        };
        if let Some(d) = p.scopes.get(scope.index()) {
            out.push((d.body, n));
        }
    }
    out
}

/// The most projections of the walk of [`owner_of`].
const OWNER_DEPTH: usize = 128;

/// The limit of values that one index of the cells of a frame visits.
const INDEX_LIMIT: usize = 200_000;

/// The fact oracle of one run.
#[derive(Debug)]
pub struct FactOracle {
    input: Rc<FactInput>,
    comps: Vec<Comp>,
    by_body: HashMap<u32, usize>,
    frames: HashMap<u64, FrameFacts>,
    /// For the summary oracle (A3) of one op: the component and the nodes of
    /// the frame above the frame that it checks now. A frame that waits at a
    /// `handle` checks with the nodes of the frame above it, if that frame
    /// is of the same component: the handled body and the clauses splice
    /// into the facts of the site there (plan stage F14).
    above: Option<(usize, Vec<NodeId>)>,
    /// For D4: the component and the nodes of the last frame that an abort
    /// unwound. A frame that waits at a `handle` or at a `resume` checks
    /// with them (the frame above it is its handled body or a clause).
    unwound: Option<(usize, Vec<NodeId>)>,
    /// The frame of the last op that the oracle followed: the frame that
    /// runs a clause, when a clause frame starts.
    last: Option<u64>,
    /// The fact places and the type of each IR place that the map named:
    /// the component, the place and the parameter of its anchor.
    names: NameCache,
    /// The clause frames that wait at a `resume` (A4), by frame, or by the
    /// key of a copy of a frame in a `multi` continuation.
    waits: HashMap<u64, Wait>,
    /// The waits and the references that point into each cell.
    wait_cells: HashMap<CellId, Vec<(u64, usize)>>,
    /// The last key of a copy of a waiting frame.
    copy_keys: u64,
    /// The waits that end with the wait of a frame (plan stage R0z Z4 Part
    /// B): the frames below a handled body with a resume point of a clause,
    /// by the frame of the handled body ([`Self::nested_wait_begin`]).
    linked: HashMap<u64, Vec<u64>>,
    /// The frames of `multi` continuations with a `Copy` node (A4 of
    /// re-entries, stage R0k-c2), by frame.
    reentries: HashMap<u64, Reentry>,
    /// The re-entries and the references that point into each cell.
    reentry_cells: HashMap<CellId, Vec<(u64, usize)>>,
    /// For each component of a re-entry (stage R0k-c2 fix 1): the
    /// variables with a place that are invalid at each `Copy` node of the
    /// unit, by the checker ([`copy_invalid`]).
    copy_invalid: HashMap<usize, HashSet<(VarId, NodeId)>>,
    /// The frames of scope bodies ([`LIGHT`]): the oracle follows them only
    /// for the task check (follow-up F19.3).
    light: HashMap<u64, FrameFacts>,
    /// The frame of the last op, if it is a frame of a scope body.
    light_last: Option<u64>,
    /// The run line of each frame (stage O97, issue #97): the frames of the
    /// function body and of the closure bodies whose code the frame is
    /// lexically inside, the outermost first ([`Self::line_of`]).
    lines: HashMap<u64, Rc<[u64]>>,
    /// The run line that the next clause frame gets: the line of the
    /// handled body of the last [`Self::clause_run`].
    clause_line: LineHandoff,
    /// The run of a function or closure body that each frame is part of
    /// (the frame of that body): a handled body and a scope body run in the
    /// run of their site.
    activation: HashMap<u64, u64>,
    /// For each task of the run: the tasks that it knows are done (a
    /// join, the end of a scope, or what its parent knew at the spawn).
    knows: HashMap<usize, HashSet<usize>>,
    /// The tasks of the run that each run of a body started at a node with
    /// `spawned_at(T, _)`: by component, run and `T`. A frame below the
    /// frame of the spawn whose nodes start `T` (a call that runs a closure
    /// that spawns) gets the task too (follow-up F19.4).
    instances: HashMap<(usize, u64, TaskId), Vec<usize>>,
    /// The nodes where task `T` of component `ci` is active (the rules
    /// `active` of the spec), by `(ci, T)`.
    active: HashMap<(usize, TaskId), Vec<bool>>,
    /// For each task of the run whose spawn has a second node of the run
    /// (plan stage R0z Z9a): the task that spawned it, the frame of the run
    /// of the body of the spawn, the task `T` of the facts and the nodes of
    /// the spawn (the task cover).
    covers: HashMap<usize, TaskCover>,
    /// The frames of function and closure bodies whose summary runs a value
    /// of the interface as a task, by frame (the `with` check, plan stage
    /// R0z Z9c-A, C7).
    ifaces: HashMap<u64, IfaceFrame>,
    /// The task that started each task of the run.
    parents: HashMap<usize, usize>,
    /// The tasks of the run that are done.
    done: HashSet<usize>,
    /// The state of C6 (the fault cover, `fault`).
    faults: fault::Faults,
    /// What the run saw.
    pub report: FactReport,
}

/// A run as a task of a summary: the parameter or capture, true for a
/// capture, `with`, `twice` and `foreign`.
type IfaceHow = (
    u32,
    bool,
    std::collections::BTreeSet<(u32, bool)>,
    bool,
    bool,
);

/// A frame of a function or closure body whose summary runs a value of its
/// interface as a task (the `with` check, plan stage R0z Z9c-A, C7).
#[derive(Clone, Debug)]
struct IfaceFrame {
    /// The closure values of the interface: the value (a weak handle, so
    /// that no other closure gets its address), the parameter or capture,
    /// and true for a capture.
    vals: Vec<(std::rc::Weak<ClosureVal>, u32, bool)>,
    /// The runs as a task of the summary.
    hows: Vec<IfaceHow>,
    /// The tasks of the run that run a value of the interface: the task, the
    /// parameter or capture, and true for a capture.
    tasks: Vec<(usize, u32, bool)>,
}

impl IfaceFrame {
    /// True if the summary lets the value `j` (a capture with `jc`) run as
    /// a task while the value `k` (a capture with `kc`) runs: `k` is in `with` (or `twice` for
    /// `k == j`), or the run of `j` is the worst way. `None` if the summary
    /// has no run of `j` as a task: the check does not apply.
    fn lets(&self, j: (u32, bool), k: (u32, bool)) -> Option<bool> {
        let mut found = None;
        for (p, c, with, twice, foreign) in &self.hows {
            if (*p, *c) != j {
                continue;
            }
            let ok = *foreign || if k == j { *twice } else { with.contains(&k) };
            found = Some(found.unwrap_or(false) || ok);
        }
        found
    }
}

/// What the task cover checks a task of the run with (plan stage R0z
/// Z9a): see [`FactOracle::task_cover`].
#[derive(Clone, Debug)]
struct TaskCover {
    /// The task of the run that spawned the task.
    parent: usize,
    /// The frame of the run of the body of the spawn (a tracked frame).
    frame: u64,
    /// The tasks of the facts: the task of the spawn, or the tasks that the
    /// late slots of a call start (plan stage R0z Z9c-B).
    tasks: Vec<TaskId>,
    /// The nodes of the spawn, or of the call.
    group: Vec<NodeId>,
}

/// The kind of the second node of the run of a spawn (plan stage R0z Z9a,
/// `weft_sema::factgen::nodes::NodeTable::again_nodes`).
const AGAIN_KIND: &str = "spawn task";

/// The kind of the nodes of the tasks of a call: the values that the callee
/// runs as tasks (`weft_sema::factgen::nodes::Phase::Task`).
const SLOT_KIND: &str = "call task";

/// The end of the kind of a task node of a late slot (plan stage R0z
/// Z9c-B, `weft_sema::factgen::nodes::LATE_KIND_SUFFIX`): the kind is the
/// kind of the `Main` node of the run node and this suffix.
const LATE_SUFFIX: &str = weft_sema::factgen::nodes::LATE_KIND_SUFFIX;

/// True if `kind` is the kind of a task node of a late slot.
fn late_kind(kind: &str) -> bool {
    kind.strip_suffix(LATE_SUFFIX)
        .is_some_and(|k| k.ends_with(' '))
}

/// The bit of the number of a frame of a scope body.
///
/// The oracle follows such a frame only for the task check of `joined_at`
/// (follow-up F19.3). The machine treats it as a frame that the oracle does
/// not follow.
pub const LIGHT: u64 = 1 << 61;

/// True if the fact oracle follows frame `uid` with each check: not 0 and
/// not a frame of a scope body ([`LIGHT`]).
pub const fn tracked(uid: u64) -> bool {
    uid != 0 && uid & LIGHT == 0
}

/// The cache of [`FactOracle::name`].
type NameCache =
    HashMap<(usize, weft_ir::Place, Option<u32>), (Vec<PlaceId>, Option<weft_ir::TyId>)>;

/// The most frames below a callee that the summary oracle checks.
pub const SUMMARY_DEPTH: usize = 16;

/// The first key of a copy of a waiting frame: above the numbers of the
/// frames.
const COPY_KEYS: u64 = 1 << 62;

/// A dummy index local for an element step: α does not read it.
const ELEM: LocalId = LocalId(u32::MAX);

fn u32_of(n: usize) -> u32 {
    u32::try_from(n).unwrap_or(u32::MAX)
}

impl Comp {
    /// True if the nodes `group` of a frame are a `handle` or a `resume`:
    /// the frame waits for its handled body or for the rest of the handled
    /// body (plan stage F14). A runtime resume node (plan stage R0z Z4b: a
    /// call with `resumes_at`) is a `resume` here: the frames above it are
    /// the marker frame of the call, the block, and the rest of the handled
    /// body.
    fn waits(&self, group: &[NodeId]) -> bool {
        group.iter().any(|n| {
            self.facts.nodes.get(n.index()).is_some_and(|x| {
                x.kind == "handle"
                    || x.kind == "resume"
                    || (x.kind == "call" && self.facts.resumes_at.iter().any(|(m, _)| m == n))
            })
        })
    }

    /// The component of body `body` (the entry body of `c`, or a closure
    /// body of it) with the entry node `entry` and the code `code`.
    fn new(
        built: &Built,
        (unit, c): (usize, &Component),
        code: Option<&Code>,
        body_id: BodyId,
        entry: NodeId,
    ) -> Self {
        let f = &c.facts;
        let n = f.nodes.len();
        let mut succ = vec![Vec::new(); n];
        for &(a, b) in &f.cfg_edge {
            if let Some(s) = succ.get_mut(a.index()) {
                s.push(b);
            }
        }
        let post = clause_post(built, c, body_id);
        let mut loc = vec![None; n];
        let mut at_loc: HashMap<(u32, u32), Vec<NodeId>> = HashMap::new();
        let mut entry_at: HashMap<(u32, u32), Vec<NodeId>> = HashMap::new();
        for (k, &id) in c.emitted.table.iter() {
            if k.body != body_id {
                continue;
            }
            if let Some(x) = loc.get_mut(id.index()) {
                *x = Some((k.block.0, k.at));
            }
            at_loc.entry((k.block.0, k.at)).or_default().push(id);
            if k.dest == NORMAL && matches!(k.phase, Phase::Main | Phase::Overwrite) {
                entry_at.entry((k.block.0, k.at)).or_default().push(id);
            }
        }
        // The locations with an op.
        let body = built.program.bodies.get(body_id.index());
        let mut ops: HashSet<(u32, u32)> = HashSet::new();
        if let (Some(code), Some(b)) = (code, body) {
            for l in &code.locs {
                let n_stmts = b
                    .blocks
                    .get(l.block as usize)
                    .map_or(0, |x| u32_of(x.stmts.len()));
                let at = if l.stmt >= n_stmts { TERM } else { l.stmt };
                ops.insert((l.block, at));
            }
        }
        let silent = loc
            .iter()
            .map(|l| l.is_none_or(|l| !ops.contains(&l)))
            .collect();
        let per_node = |rel: &[(NodeId, PlaceId)]| {
            let mut out = vec![Vec::new(); n];
            for &(m, p) in rel {
                if let Some(x) = out.get_mut(m.index()) {
                    x.push(p);
                }
            }
            out
        };
        let mut uses = vec![Vec::new(); n];
        for &(v, m) in &f.uses {
            if let Some(x) = uses.get_mut(m.index()) {
                x.push(v);
            }
        }
        let mut points: HashMap<VarId, Vec<PlaceId>> = HashMap::new();
        for &(v, p) in &f.points_into {
            points.entry(v).or_default().push(p);
        }
        let mut owned: HashMap<VarId, Vec<PlaceId>> = HashMap::new();
        for &(p, v) in &f.owner {
            owned.entry(v).or_default().push(p);
        }
        let mut frees = per_node(&f.releases_at);
        let mut moved_part = vec![Vec::new(); n];
        for &(p, m) in &f.moved_part {
            if let Some(x) = frees.get_mut(m.index()) {
                x.push(p);
            }
            if let Some(x) = moved_part.get_mut(m.index()) {
                x.push(p);
            }
        }
        let mut moved = vec![Vec::new(); n];
        for &(v, m) in &f.moved_at {
            if let Some(x) = moved.get_mut(m.index()) {
                x.push(v);
            }
        }
        for &(v, m) in f.moved_at.iter().chain(&f.scope_end).chain(&f.unwound_at) {
            if let (Some(x), Some(rs)) = (frees.get_mut(m.index()), owned.get(&v)) {
                x.extend(rs.iter().copied());
            }
        }
        let mut changes = per_node(&f.mutates_at);
        for &(m, p) in &f.lends_mut {
            if let Some(x) = changes.get_mut(m.index()) {
                x.push(p);
            }
        }
        let mut footprint: HashMap<weft_facts::CapId, Vec<PlaceId>> = HashMap::new();
        for &(cap, p) in &f.footprint {
            footprint.entry(cap).or_default().push(p);
        }
        for &(m, cap) in &f.performs_at {
            if let (Some(x), Some(ps)) = (changes.get_mut(m.index()), footprint.get(&cap)) {
                x.extend(ps.iter().copied());
            }
        }
        let reads = per_node(&f.reads_at);
        let mut may_abort = vec![false; n];
        for &m in &f.may_abort {
            if let Some(x) = may_abort.get_mut(m.index()) {
                *x = true;
            }
        }
        let mut roles = HashMap::new();
        let mut s_of = HashMap::new();
        let mut s_any = HashMap::new();
        for key in c.emitted.vars.keys() {
            if let VarKey::S(b, l) = key {
                if let Some(v) = c.emitted.vars.get(key) {
                    s_any.insert((b.0, *l), v);
                }
                if *b == body_id {
                    if let Some(v) = c.emitted.vars.get(key) {
                        roles.insert(v, VarRole::Local(*l));
                        s_of.insert(*l, v);
                    }
                }
            }
        }
        let mut e_of = HashMap::new();
        for key in c.emitted.vars.keys() {
            if let VarKey::E(b, k) = key {
                if let (true, Some(v)) = (*b == body_id, c.emitted.vars.get(key)) {
                    e_of.insert(*k, v);
                }
            }
        }
        let mut of_local: HashMap<LocalId, Vec<VarId>> = HashMap::new();
        for key in c.emitted.vars.keys() {
            let local = match key {
                VarKey::S(b, l) | VarKey::C(b, l) if *b == body_id => Some(*l),
                VarKey::H(b, pl) | VarKey::U(b, pl) | VarKey::W(b, pl, _) if *b == body_id => {
                    Some(pl.local)
                }
                VarKey::N(b, _, pl, _) if *b == body_id => Some(pl.local),
                _ => None,
            };
            if let (Some(l), Some(v)) = (local, c.emitted.vars.get(key)) {
                of_local.entry(l).or_default().push(v);
            }
        }
        for (i, p) in c.emitted.parts.iter().enumerate() {
            if p.key.0 != body_id {
                continue;
            }
            for &v in &p.vars {
                roles.insert(v, VarRole::Part(i));
                of_local.entry(p.key.1).or_default().push(v);
            }
        }
        let returns = body.map_or_else(HashSet::new, |b| {
            b.blocks
                .iter()
                .enumerate()
                .filter(|(_, x)| x.term.kind == weft_ir::TermKind::Return)
                .map(|(i, _)| u32_of(i))
                .collect()
        });
        let ret = body.map_or(LocalId(0), |b| b.ret);
        let per_task = |rel: &[(TaskId, NodeId)]| {
            let mut out: Vec<Vec<TaskId>> = vec![Vec::new(); n];
            for &(t, m) in rel {
                if let Some(x) = out.get_mut(m.index()) {
                    if !x.contains(&t) {
                        x.push(t);
                    }
                }
            }
            out
        };
        let local_roots = c
            .emitted
            .roots
            .local_roots()
            .filter(|(k, _)| k.0 == body_id)
            .map(|(k, p)| (k.1, p))
            .collect();
        Self {
            unit,
            clause: built
                .program
                .bodies
                .get(body_id.index())
                .is_some_and(|b| matches!(b.kind, weft_ir::BodyKind::Clause(..))),
            post,
            body: body_id,
            facts: c.facts.clone(),
            roots: c.emitted.roots.clone(),
            tys: c.emitted.tys.clone(),
            entry,
            succ,
            loc,
            at_loc,
            entry_at,
            silent,
            uses,
            points,
            frees,
            changes,
            reads,
            moved,
            moved_part,
            may_abort,
            roles,
            s_of,
            s_any,
            e_of,
            of_local,
            parts: c.emitted.parts.clone(),
            slots: c
                .emitted
                .slots
                .iter()
                .map(|x| (x.key, x.vars.clone()))
                .collect(),
            local_roots,
            returns,
            ret,
            light: body.is_some_and(|b| matches!(b.kind, weft_ir::BodyKind::Scope(_))),
            spawns: per_task(
                &f.spawned_at
                    .iter()
                    .copied()
                    .filter(|(t, _)| {
                        !c.emitted
                            .wait_tasks
                            .iter()
                            .any(|w| w.task == *t || w.back == *t)
                    })
                    .collect::<Vec<_>>(),
            ),
            joins: per_task(&f.joined_at),
            waits: c.emitted.wait_tasks.clone(),
        }
    }

    /// True if the facts start task `t` at some node (`spawned_at`).
    fn starts_task(&self, t: TaskId) -> bool {
        self.facts.spawned_at.iter().any(|&(u, _)| u == t)
    }

    /// True if the facts start task `t` at a node after `n`.
    fn starts_after(&self, t: TaskId, n: NodeId) -> bool {
        self.succ
            .get(n.index())
            .into_iter()
            .flatten()
            .any(|m| self.spawns.get(m.index()).is_some_and(|ts| ts.contains(&t)))
    }

    /// The kind of node `n` (`""` for a node of no kind).
    fn kind_of(&self, n: NodeId) -> &str {
        self.facts
            .nodes
            .get(n.index())
            .map_or("", |x| x.kind.as_str())
    }

    /// The label of node `n`.
    fn label_of(&self, n: NodeId) -> &str {
        self.facts
            .nodes
            .get(n.index())
            .map_or("", |x| x.label.as_str())
    }

    /// The text of node `n` for a message.
    fn node_text(&self, n: NodeId) -> String {
        self.facts.nodes.get(n.index()).map_or_else(
            || format!("{n}"),
            |i| {
                if i.kind.is_empty() {
                    format!("{n} `{}` ({})", i.label, i.detail)
                } else {
                    format!("{n} `{}` ({}, {})", i.label, i.kind, i.at)
                }
            },
        )
    }

    /// True if place `q` is below a parameter of the body of the component
    /// (a clause: the terms of its interface).
    fn in_params(&self, q: PlaceId) -> bool {
        let root = self.facts.place(q).root;
        matches!(
            self.roots.role(root),
            Some(alpha::Role::Param(b, _) | alpha::Role::Held(b, _)) if b == self.body
        )
    }

    /// Adds the variables of the locals that the variables `vars` point to,
    /// to a fixpoint: a closure that captures a local by reference reaches
    /// what the local holds, and the facts keep that in the variables of the
    /// local.
    fn add_vars_behind(&self, vars: &mut Vec<VarId>) {
        let mut at = 0;
        while let Some(v) = vars.get(at).copied() {
            at += 1;
            for &d in self.points.get(&v).into_iter().flatten() {
                let root = self.facts.place(d).root;
                let mut locals: Vec<_> = self
                    .local_roots
                    .iter()
                    .filter(|(_, r)| self.facts.place(**r).root == root)
                    .map(|(k, _)| *k)
                    .collect();
                locals.extend(
                    self.roots
                        .cell_roots()
                        .filter(|(k, c)| k.0 == self.body && self.facts.place(*c).root == root)
                        .map(|(k, _)| k.1),
                );
                for l in locals {
                    for &x in self.of_local.get(&l).into_iter().flatten() {
                        if !vars.contains(&x) {
                            vars.push(x);
                        }
                    }
                }
            }
        }
    }

    /// True if event `e` takes the value of a place (with the names `names`)
    /// that a node of `group` moves out of its owner: `y = v[0]` in a handled
    /// body moves a part of `v`. The facts then have `moved_part` for the
    /// part, and not a change of it.
    fn takes_part(&self, group: &[NodeId], e: &HeapEvent, names: &[PlaceId]) -> bool {
        matches!(e, HeapEvent::Take(_))
            && group
                .iter()
                .filter_map(|n| self.moved_part.get(n.index()))
                .flatten()
                .any(|&m| names.iter().any(|&q| self.below(q, m)))
    }

    /// True if place `q` stands for the places of a caller, or for a result of
    /// code of a caller. The body does not know which place it is, also where
    /// it has a name of its own for the place. The callers of the body check
    /// it (the parts `Run::kept`, `Run::over`, `Run::during` and `Run::rest`
    /// of the summary).
    ///
    /// In a handled body, a scope body or a clause of a closure, what a
    /// parameter of the closure points into is such a place too: the frame of
    /// the inner body can have only the name of the place in the maker.
    fn of_caller(&self, q: PlaceId) -> bool {
        match self.roots.role(self.facts.place(q).root) {
            Some(alpha::Role::Caller | alpha::Role::Gret(..)) => true,
            Some(alpha::Role::Param(b, _) | alpha::Role::Held(b, _)) => b != self.body,
            _ => false,
        }
    }

    /// True if an access of place `m` can be an access of place `q`, because
    /// the body does not know the place `m` ([`Self::of_caller`]). A local of
    /// the component is no such place: the body knows it, so the facts must
    /// name it.
    fn can_be(&self, m: PlaceId, q: PlaceId) -> bool {
        self.of_caller(m)
            && !matches!(
                self.roots.role(self.facts.place(q).root),
                Some(alpha::Role::Local(_))
            )
    }

    /// True if place `q` is the target of a reference that points into `d`
    /// ([`Self::ref_inside`]). A wildcard name `q` comes from a captured
    /// reference whose place is not exact: the target is anywhere in its base.
    fn target_inside(&self, q: PlaceId, d: PlaceId) -> bool {
        self.ref_inside(q, d) || (self.facts.wild_base(q).is_some() && self.below(d, q))
    }

    /// The nodes of the location of the nodes `cur`: the nodes `cur` and
    /// the nodes that their edges reach at the same location (the later
    /// phases of a terminator).
    fn group(&self, cur: &[NodeId]) -> Vec<NodeId> {
        let mut out: Vec<NodeId> = cur.to_vec();
        let mut i = 0;
        while let Some(&x) = out.get(i) {
            i += 1;
            let at = self.loc.get(x.index()).copied().flatten();
            for &y in self.succ.get(x.index()).map_or(&[][..], Vec::as_slice) {
                let same = at.is_some() && self.loc.get(y.index()).copied().flatten() == at;
                if same && !out.contains(&y) {
                    out.push(y);
                }
            }
        }
        out
    }

    /// The nodes of location `to` that a path reaches from the nodes `from`
    /// (at location `at`) through the later phases of `at` and through
    /// silent nodes.
    fn reach(&self, from: &[NodeId], at: Option<(u32, u32)>, to: (u32, u32)) -> Vec<NodeId> {
        // The sets are small: the nodes of a few locations.
        let mut seen: Vec<NodeId> = from.to_vec();
        let mut work: Vec<NodeId> = from.to_vec();
        let mut out = Vec::new();
        while let Some(x) = work.pop() {
            for &y in self.succ.get(x.index()).map_or(&[][..], Vec::as_slice) {
                if seen.contains(&y) {
                    continue;
                }
                seen.push(y);
                let yl = self.loc.get(y.index()).copied().flatten();
                if yl == Some(to) {
                    out.push(y);
                } else if (at.is_some() && yl == at)
                    || self.silent.get(y.index()).copied().unwrap_or(false)
                {
                    work.push(y);
                }
            }
        }
        out.sort();
        out
    }

    /// The nodes that a path from the nodes `from` (at location `at`) to the
    /// nodes `next` of location `to` leaves (the paths of [`Self::reach`]):
    /// the nodes `from` and the nodes between them and `next`, with no node
    /// of `next` and no node of another body.
    fn left(
        &self,
        from: &[NodeId],
        at: Option<(u32, u32)>,
        to: (u32, u32),
        next: &[NodeId],
    ) -> Vec<NodeId> {
        let mut seen: Vec<NodeId> = from.to_vec();
        let mut work: Vec<NodeId> = from.to_vec();
        let mut edges: Vec<(NodeId, NodeId)> = Vec::new();
        while let Some(x) = work.pop() {
            for &y in self.succ.get(x.index()).map_or(&[][..], Vec::as_slice) {
                let yl = self.loc.get(y.index()).copied().flatten();
                let inner = yl != Some(to)
                    && ((at.is_some() && yl == at)
                        || self.silent.get(y.index()).copied().unwrap_or(false));
                if yl == Some(to) || inner {
                    edges.push((x, y));
                }
                if inner && !seen.contains(&y) {
                    seen.push(y);
                    work.push(y);
                }
            }
        }
        // Back from `next` over the edges of the paths.
        let mut on: Vec<NodeId> = next.to_vec();
        let mut i = 0;
        while let Some(&y) = on.get(i) {
            i += 1;
            for &(a, b) in &edges {
                if b == y && !on.contains(&a) {
                    on.push(a);
                }
            }
        }
        // A node of another body (a handled body, a scope body, a clause
        // that the frame of another body runs) is that frame's to check.
        on.retain(|x| !next.contains(x) && self.loc.get(x.index()).copied().flatten().is_some());
        on
    }

    /// True if fact place `q` is inside the place `d` that a reference
    /// points into: `d` is a wildcard place or a place below one, and `q`
    /// is at or below the base of its outermost wildcard step; or `q` is at
    /// or below `d` by stable steps only.
    fn ref_inside(&self, q: PlaceId, d: PlaceId) -> bool {
        let (pq, pd) = (self.facts.place(q), self.facts.place(d));
        if pq.root != pd.root {
            return false;
        }
        // A wildcard place, and a place below one, is anywhere inside the
        // base of its outermost wildcard step (`wild_at` of the spec).
        if let Some(b) = self.facts.wild_base(d) {
            return weft_verified::places::within(&pq.steps, &coarse(&self.facts.place(b).steps));
        }
        weft_verified::places::within(&pq.steps, &coarse(&pd.steps))
            && pq.steps.iter().skip(pd.steps.len()).all(|s| !s.unstable)
    }

    /// True if fact place `q` is at or below place `m`, or below the base of
    /// the outermost wildcard step of `m` (a wildcard place, or a place below
    /// one).
    /// True if place `q` and place `m` overlap ([`Self::below`]), or if `m`
    /// is a place of a shadow root of the `rc` group of `q` (plan stage R0z
    /// Z2, fix 1: a root of kind `Arg` with the name of the group).
    fn overlaps(&self, q: PlaceId, m: PlaceId) -> bool {
        if self.below(q, m) || self.below(m, q) {
            return true;
        }
        let (rq, rm) = (self.facts.place(q).root, self.facts.place(m).root);
        match (
            self.facts.roots.get(rq.index()),
            self.facts.roots.get(rm.index()),
        ) {
            (Some(a), Some(b)) => {
                a.kind == weft_facts::RootKind::Group
                    && b.kind == weft_facts::RootKind::Arg
                    && a.name == b.name
            }
            _ => false,
        }
    }

    /// True if the root of place `q` is an `rc` group.
    fn in_group(&self, q: PlaceId) -> bool {
        self.facts
            .roots
            .get(self.facts.place(q).root.index())
            .is_some_and(|r| r.kind == weft_facts::RootKind::Group)
    }

    fn below(&self, q: PlaceId, m: PlaceId) -> bool {
        let (pq, pm) = (self.facts.place(q), self.facts.place(m));
        if pq.root != pm.root {
            return false;
        }
        let base = if pm.is_wildcard() || self.facts.wild_base(m).is_some() {
            self.facts.wild_base(m).or(pm.parent)
        } else {
            Some(m)
        };
        base.is_some_and(|b| {
            weft_verified::places::within(&pq.steps, &coarse(&self.facts.place(b).steps))
        })
    }
}

impl FactOracle {
    /// The oracle of a run with the IR `input` and the code `codes` (code
    /// unit `i` is IR body `i`).
    pub fn new(input: Rc<FactInput>, codes: &[Rc<Code>]) -> Self {
        let mut comps = Vec::new();
        let mut by_body = HashMap::new();
        let mut report = FactReport::default();
        match &input.comps {
            Ok(cs) => {
                for (unit, c) in cs.iter().enumerate() {
                    by_body.insert(c.entry.0, comps.len());
                    let code = codes.get(c.entry.index()).map(Rc::as_ref);
                    comps.push(Comp::new(
                        &input.built,
                        (unit, c),
                        code,
                        c.entry,
                        c.emitted.entry_node,
                    ));
                    // Each closure body and each clause body of the
                    // component, from its entry node, and each handled body,
                    // from the `Main` node of its `handle` (plan stage F14).
                    for &(cb, n) in c
                        .emitted
                        .closure_entries
                        .iter()
                        .chain(&c.emitted.clause_entries)
                        .chain(&c.emitted.handled_entries)
                    {
                        by_body.insert(cb.0, comps.len());
                        let code = codes.get(cb.index()).map(Rc::as_ref);
                        comps.push(Comp::new(&input.built, (unit, c), code, cb, n));
                    }
                    // Each scope body, from the `Main` node of its `scope`:
                    // the oracle follows it only for the task check
                    // (follow-up F19.3).
                    for (sb, n) in scope_entries(&input.built, c) {
                        if by_body.contains_key(&sb.0) {
                            continue;
                        }
                        by_body.insert(sb.0, comps.len());
                        let code = codes.get(sb.index()).map(Rc::as_ref);
                        comps.push(Comp::new(&input.built, (unit, c), code, sb, n));
                    }
                }
            }
            Err(why) => report.skipped = Some(why.clone()),
        }
        Self {
            input,
            comps,
            by_body,
            frames: HashMap::new(),
            above: None,
            unwound: None,
            last: None,
            names: HashMap::new(),
            waits: HashMap::new(),
            wait_cells: HashMap::new(),
            copy_keys: COPY_KEYS,
            linked: HashMap::new(),
            reentries: HashMap::new(),
            reentry_cells: HashMap::new(),
            copy_invalid: HashMap::new(),
            light: HashMap::new(),
            light_last: None,
            lines: HashMap::new(),
            clause_line: LineHandoff::default(),
            activation: HashMap::new(),
            knows: HashMap::new(),
            instances: HashMap::new(),
            active: HashMap::new(),
            covers: HashMap::new(),
            ifaces: HashMap::new(),
            parents: HashMap::new(),
            done: HashSet::new(),
            faults: fault::Faults::default(),
            report,
        }
    }

    /// True if the frames of code `code` are frames of a scope body: the
    /// oracle follows them only for the task check ([`LIGHT`]).
    pub fn light_code(&self, code: &Code) -> bool {
        code.locs
            .first()
            .and_then(|l| self.by_body.get(&l.body))
            .and_then(|&ci| self.comps.get(ci))
            .is_some_and(|c| c.light)
    }

    /// Task `parent` starts task `child`; `frames` are the frames of the
    /// parent, from the top (the frame of the spawn) down. The child knows
    /// what its parent knows. For each frame whose nodes start one task `T`
    /// of the facts (`spawned_at`), the child is a task of `T` of the run of
    /// the frame: the frame of the spawn, and a frame below it that waits
    /// at a node that starts `T` (a call that runs a closure that spawns,
    /// follow-up F19.4).
    ///
    /// The flag of a frame is true if the frame runs inside the scope of the
    /// child. A task of a call slot (`SLOT_KIND`) is a task of a scope of
    /// the callee, which is above the frame of the call: a child of a scope
    /// that the frame runs inside is no such task. The code of a caller that
    /// the callee runs started it in a scope of its maker, and the facts of
    /// that maker have it (`Run::rest`).
    pub fn task_spawned(&mut self, parent: usize, child: usize, frames: &[(u64, bool)]) {
        let known = self.knows.get(&parent).cloned().unwrap_or_default();
        self.knows.insert(child, known);
        self.parents.insert(child, parent);
        for (depth, &(uid, inside)) in frames.iter().enumerate() {
            let Some(fr) = self.frames.get(&uid).or_else(|| self.light.get(&uid)) else {
                continue;
            };
            let Some(comp) = self.comps.get(fr.comp) else {
                continue;
            };
            let mut ts: Vec<TaskId> = comp
                .group(&fr.cur)
                .iter()
                .flat_map(|n| comp.spawns.get(n.index()).into_iter().flatten().copied())
                .collect();
            ts.sort_unstable();
            ts.dedup();
            let run = self.activation.get(&uid).copied().unwrap_or(uid);
            // A call with late slots (plan stage R0z Z9c-B, S1): a frame
            // below the frame of the spawn waits at a call whose callee
            // runs a value of a capture as a task. The task cover checks the
            // task with the frame of the run of the body of the call, the
            // innermost such frame. Its tasks are the tasks that the late
            // nodes of the call start.
            let group = comp.group(&fr.cur);
            let mut late: Vec<TaskId> = group
                .iter()
                .filter(|n| late_kind(comp.kind_of(**n)))
                .flat_map(|n| comp.spawns.get(n.index()).into_iter().flatten().copied())
                .collect();
            late.sort_unstable();
            late.dedup();
            if depth > 0
                && !late.is_empty()
                && self.frames.contains_key(&run)
                && !self.covers.contains_key(&child)
            {
                self.covers.insert(
                    child,
                    TaskCover {
                        parent,
                        frame: run,
                        tasks: late,
                        group: group.clone(),
                    },
                );
            }
            let [t] = ts.as_slice() else {
                continue;
            };
            let slot = |n: &NodeId| {
                comp.spawns.get(n.index()).is_some_and(|x| x.contains(t))
                    && comp.kind_of(*n) == SLOT_KIND
            };
            if inside && comp.group(&fr.cur).iter().any(slot) {
                continue;
            }
            // A spawn with a second node of the run (plan stage R0z Z9a):
            // the task cover checks the task with the frame of the run
            // of the body of the spawn, the innermost such frame.
            let again = group.iter().any(|n| {
                comp.kind_of(*n) == AGAIN_KIND
                    && comp
                        .facts
                        .spawned_at
                        .iter()
                        .any(|&(u, p)| u == *t && p == *n)
            });
            if again && self.frames.contains_key(&run) && !self.covers.contains_key(&child) {
                self.covers.insert(
                    child,
                    TaskCover {
                        parent,
                        frame: run,
                        tasks: vec![*t],
                        group,
                    },
                );
            }
            let e = self.instances.entry((comp.unit, run, *t)).or_default();
            if !e.contains(&child) {
                e.push(child);
            }
        }
    }

    /// The task and the frame that the task cover (plan stage R0z Z9a)
    /// checks an op of task `task` with: the task that spawned it and the
    /// frame of the run of the body of the spawn, if the spawn has a second
    /// node of the run.
    pub fn task_cover(&self, task: usize) -> Option<(usize, u64)> {
        self.covers.get(&task).map(|c| (c.parent, c.frame))
    }

    /// The task cover (plan stage R0z Z9a): the accesses `events` of an
    /// op of task `task`, whose spawn has a second node of the run. The
    /// frame of the run of the body of the spawn (`code`, `slots`) names
    /// each place. Each change of a place that it can name is in the writes
    /// of the task (`task_writes`) or in the changes of the nodes of the
    /// spawn (the run of the task stays there too), and each read in the
    /// accesses of the task or in the accesses of these nodes. A move of the
    /// value of a local of the frame at these nodes covers a change of its
    /// cell.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn check_task(
        &mut self,
        task: usize,
        code: &Code,
        slots: &[Option<CellId>],
        heap: &Heap,
        events: &[HeapEvent],
    ) -> Result<(), String> {
        let Some(cover) = self.covers.get(&task).cloned() else {
            return Ok(());
        };
        let Some(ci) = self.frames.get(&cover.frame).map(|f| f.comp) else {
            return Ok(());
        };
        for e in events {
            let (place, kind) = match e {
                HeapEvent::Read(p) => (p, "read"),
                HeapEvent::Write(_, true)
                | HeapEvent::Deref(_)
                | HeapEvent::Free(_)
                | HeapEvent::Freed(_) => continue,
                HeapEvent::Write(p, false) | HeapEvent::Take(p) => (p, "write"),
            };
            if heap
                .slot(place.cell)
                .is_ok_and(|x| x.kind == crate::heap::SlotKind::Free)
            {
                continue;
            }
            let Some((names, ty)) = self.name(
                cover.frame,
                code,
                slots,
                heap,
                &Target::Place(place.clone()),
            ) else {
                self.report.task_unnamed += 1;
                continue;
            };
            if kind == "read" && self.is_array(ci, ty) {
                continue;
            }
            let Some(comp) = self.comps.get(ci) else {
                return Ok(());
            };
            // Code of a caller that the task runs (`opaque(T)`): the caller
            // checks the value that it gives as a task (part `runs`, plan
            // stage F19), so a place behind a parameter of the body is not in
            // the facts of the spawn. Such a name does not count.
            let opaque = cover.tasks.iter().any(|t| comp.facts.opaque.contains(t));
            let names: Vec<PlaceId> = if opaque {
                names.into_iter().filter(|&q| !comp.in_params(q)).collect()
            } else {
                names
            };
            if names.is_empty() {
                self.report.task_unnamed += 1;
                continue;
            }
            self.report.task += 1;
            let at = |rel: &Vec<Vec<PlaceId>>| -> Vec<PlaceId> {
                cover
                    .group
                    .iter()
                    .flat_map(|n| rel.get(n.index()).cloned().unwrap_or_default())
                    .collect()
            };
            let of_task = |rel: &[(TaskId, PlaceId)]| -> Vec<PlaceId> {
                rel.iter()
                    .filter(|(t, _)| cover.tasks.contains(t))
                    .map(|(_, q)| *q)
                    .collect()
            };
            let mut cs = at(&comp.changes);
            cs.extend(of_task(&comp.facts.task_writes));
            let ok = if kind == "read" {
                let mut rs = at(&comp.reads);
                rs.extend(cs.iter().copied());
                rs.extend(of_task(&comp.facts.task_reads));
                names
                    .iter()
                    .any(|&q| rs.iter().any(|&m| comp.below(q, m) || comp.below(m, q)))
            } else {
                let moved = cell_local(code, slots, place.cell)
                    .and_then(|l| comp.s_of.get(&l).copied())
                    .or_else(|| self.captured_var(cover.frame, place.cell))
                    .is_some_and(|v| {
                        cover
                            .group
                            .iter()
                            .any(|n| comp.moved.get(n.index()).is_some_and(|vs| vs.contains(&v)))
                    });
                moved
                    || comp.takes_part(&cover.group, e, &names)
                    || names.iter().any(|&q| cs.iter().any(|&m| comp.below(q, m)))
            };
            if !ok {
                let shown: Vec<String> = names
                    .iter()
                    .map(|&q| comp.facts.place(q).display.clone())
                    .collect();
                let nodes: Vec<String> = cover.group.iter().map(|&n| comp.node_text(n)).collect();
                let rel = if kind == "read" {
                    "`task_reads` or `reads_at`"
                } else {
                    "`task_writes`, `mutates_at` or `lends_mut`"
                };
                return Err(format!(
                    "fact oracle (task cover): in `{}` at {}, the task makes a {kind} of `{}`, and the spawn has no {rel} that covers it",
                    comp.facts.name,
                    nodes.join(", "),
                    shown.join("` or `"),
                ));
            }
        }
        Ok(())
    }

    /// The nodes of component `ci` where task `t` is active: the rules
    /// `active(T, Q) :- spawned_at(T, P), cfg_edge(P, Q)` and
    /// `active(T, Q) :- active(T, P), cfg_edge(P, Q), !joined_at(T, P)`.
    fn active_nodes(&mut self, ci: usize, t: TaskId) -> Option<&Vec<bool>> {
        if !self.active.contains_key(&(ci, t)) {
            let comp = self.comps.get(ci)?;
            let n = comp.succ.len();
            let mut on = vec![false; n];
            let mut work: Vec<NodeId> = Vec::new();
            for &(u, p) in &comp.facts.spawned_at {
                if u != t {
                    continue;
                }
                for &q in comp.succ.get(p.index()).into_iter().flatten() {
                    if let Some(x) = on.get_mut(q.index()) {
                        if !*x {
                            *x = true;
                            work.push(q);
                        }
                    }
                }
            }
            while let Some(p) = work.pop() {
                if comp.joins.get(p.index()).is_some_and(|ts| ts.contains(&t)) {
                    continue;
                }
                for &q in comp.succ.get(p.index()).into_iter().flatten() {
                    if let Some(x) = on.get_mut(q.index()) {
                        if !*x {
                            *x = true;
                            work.push(q);
                        }
                    }
                }
            }
            self.active.insert((ci, t), on);
        }
        self.active.get(&(ci, t))
    }

    /// The task start check (follow-up F19.4): a clause of a local handler
    /// runs on task `task` while each frame of `starts` (frame, component,
    /// nodes; from the handled body up) waits at its nodes: the nodes that
    /// run the clause, or the current nodes of a frame that does not. Each task of `T`
    /// that the run of such a frame started and that can still run (no join
    /// ordered its end before) runs at the same time as the clause. The
    /// innermost such frame names the code of the clause in its facts, so
    /// `T` must be active at a node of its `at`.
    fn check_started(
        &mut self,
        starts: &[(u64, usize, Vec<NodeId>)],
        task: usize,
        handler: weft_ir::HandlerId,
    ) -> Result<(), String> {
        let known = self.knows.get(&task).cloned().unwrap_or_default();
        // The innermost frame of each live task, with the task of the facts.
        let mut at_of: std::collections::BTreeMap<usize, (usize, TaskId)> =
            std::collections::BTreeMap::new();
        for (i, (uid, ci, _)) in starts.iter().enumerate() {
            let Some(unit) = self.comps.get(*ci).map(|c| c.unit) else {
                continue;
            };
            let run = self.activation.get(uid).copied().unwrap_or(*uid);
            for ((u, r, t), rs) in &self.instances {
                if *u != unit || *r != run {
                    continue;
                }
                for &x in rs {
                    if x != task && !known.contains(&x) {
                        at_of.insert(x, (i, *t));
                    }
                }
            }
        }
        for (r, (i, t)) in at_of {
            let Some((_, ci, at)) = starts.get(i) else {
                continue;
            };
            let ci = *ci;
            // A task of the call that stands for `T` while the clause runs
            // (follow-up F19.5) names the code of the clause too.
            let stands = self.comps.get(ci).is_some_and(|c| {
                c.waits.iter().any(|w| {
                    w.handler == handler
                        && at.contains(&w.main)
                        && w.stands.contains(&t)
                        && c.starts_task(w.task)
                })
            });
            let ok = stands
                || self.active_nodes(ci, t).is_some_and(|on| {
                    at.iter()
                        .any(|n| on.get(n.index()).copied().unwrap_or(false))
                });
            if !ok {
                let (text, name) = self
                    .comps
                    .get(ci)
                    .map(|c| {
                        let t: Vec<String> = at.iter().map(|&n| c.node_text(n)).collect();
                        (t.join(", "), c.facts.name.clone())
                    })
                    .unwrap_or_default();
                return Err(format!(
                    "fact oracle (task start): in `{name}`, a clause of a local handler runs at {text}, and task {r} of `{t}` can run at the same time, but `{t}` is not active there"
                ));
            }
        }
        Ok(())
    }

    /// True if component `inner` is the body of a closure that the function
    /// of component `outer` makes, or a body in such a closure.
    fn closure_of_component(&self, inner: usize, outer: usize) -> bool {
        let p = &self.input.built.program;
        // The function body of a body (its parents and makers), and if a
        // closure body is on the way. Each step goes to a lower id, so the
        // walk ends.
        let function = |c: usize| {
            let mut b = self.comps.get(c)?.body;
            let mut closure = false;
            loop {
                let made = p.closure_of(b).map(|(_, d)| d.maker);
                closure |= made.is_some();
                let up = p.body(b)?.parent.or(made);
                let Some(up) = up.filter(|up| up.index() < b.index()) else {
                    return Some((b, closure));
                };
                b = up;
            }
        };
        match (function(inner), function(outer)) {
            (Some((f, closure)), Some((g, _))) => closure && f == g,
            _ => false,
        }
    }

    /// The task start check for the tasks of a callee (follow-up F19.5,
    /// issue #50): a clause of a local handler runs on task `task`, and the
    /// last frame of `starts` (frame, component, nodes) is the frame of the
    /// component of the handler that waits at a call. The frames of
    /// `outer` (frame, component) are the frames of other components above
    /// it: the callees. If a task that the run of such a frame started can
    /// still run (no join ordered its end before), the call must have a task
    /// for the handler that stands for it (a `WaitTask` at a node of the
    /// nodes of the frame, whose task the facts start): else the facts of
    /// the component of the handler do not see that the task runs while the
    /// clause runs.
    fn check_waits(
        &self,
        last: Option<&(usize, Vec<NodeId>)>,
        outer: &[(u64, usize)],
        task: usize,
        handler: weft_ir::HandlerId,
    ) -> Result<(), String> {
        let Some((ci, at)) = last else {
            return Ok(());
        };
        let known = self.knows.get(&task);
        let mut live: Option<(usize, usize, TaskId)> = None;
        for (uid, oci) in outer {
            // A closure of the function: its facts have the closure's task, and
            // the clause runs at the perform in the body of the closure too.
            // The rules compare them there.
            if self.closure_of_component(*oci, *ci) {
                continue;
            }
            let Some(unit) = self.comps.get(*oci).map(|c| c.unit) else {
                continue;
            };
            let run = self.activation.get(uid).copied().unwrap_or(*uid);
            for ((u, r, t), rs) in &self.instances {
                if *u != unit || *r != run {
                    continue;
                }
                if let Some(&x) = rs
                    .iter()
                    .find(|&&x| x != task && !known.is_some_and(|k| k.contains(&x)))
                {
                    live = Some((x, *oci, *t));
                    break;
                }
            }
            if live.is_some() {
                break;
            }
        }
        let Some((r, oci, t)) = live else {
            return Ok(());
        };
        let Some(comp) = self.comps.get(*ci) else {
            return Ok(());
        };
        if comp
            .waits
            .iter()
            .any(|w| w.handler == handler && at.contains(&w.main) && comp.starts_task(w.task))
        {
            return Ok(());
        }
        let text: Vec<String> = at.iter().map(|&n| comp.node_text(n)).collect();
        let callee = self
            .comps
            .get(oci)
            .map(|c| c.facts.name.clone())
            .unwrap_or_default();
        Err(format!(
            "fact oracle (task start): in `{}`, a clause of a local handler runs at {}, and task {r} of `{t}` of `{callee}` can run at the same time, but the call has no task that stands for it",
            comp.facts.name,
            text.join(", "),
        ))
    }

    /// Task `cur` knows that task `u` is done (a join, the end of a scope or
    /// of a `fork`, an unwinding that waits for it), and what `u` knew.
    pub fn task_joined(&mut self, cur: usize, u: usize) {
        if cur == u {
            return;
        }
        let theirs = self.knows.get(&u).cloned().unwrap_or_default();
        let mine = self.knows.entry(cur).or_default();
        mine.insert(u);
        mine.extend(theirs);
    }

    /// The task check (follow-up F19.3): the run of frame `uid`, on task
    /// `task`, leaves the nodes `left` of component `ci`. For each
    /// `joined_at(T, n)` of a node `n` of them, each task of `T` that the
    /// run of the frame started must be done, and task `task` must know it
    /// (a join orders the end of the task before the code after `n`).
    fn check_joined(
        &self,
        uid: u64,
        ci: usize,
        left: &[NodeId],
        task: usize,
    ) -> Result<(), String> {
        let Some(comp) = self.comps.get(ci) else {
            return Ok(());
        };
        let run = self.activation.get(&uid).copied().unwrap_or(uid);
        let known = self.knows.get(&task);
        for &n in left {
            for &t in comp.joins.get(n.index()).into_iter().flatten() {
                // An abort (a timeout) can stop the `join`: the facts start
                // the task again on that edge.
                if comp.starts_after(t, n) {
                    continue;
                }
                let Some(rs) = self.instances.get(&(comp.unit, run, t)) else {
                    continue;
                };
                if let Some(&r) = rs.iter().find(|&&r| !known.is_some_and(|k| k.contains(&r))) {
                    return Err(format!(
                        "fact oracle (task end): in `{}`, the run leaves {} with `joined_at({t}, {n})`, and task {r} of `{t}` is not joined: it can still run",
                        comp.facts.name,
                        comp.node_text(n),
                    ));
                }
            }
        }
        Ok(())
    }

    /// One op of the frame `uid` of a scope body ([`LIGHT`]) on task `task`
    /// runs at the location `block`, `stmt`: the task check of the nodes
    /// that the run leaves. A location that no path of the facts reaches
    /// ends the following of the frame (trace conformance is for the
    /// frames of [`Self::step`]).
    ///
    /// # Errors
    ///
    /// The message of a failure of the task check.
    pub fn light_step(
        &mut self,
        uid: u64,
        block: u32,
        stmt: u32,
        task: usize,
    ) -> Result<(), String> {
        self.light_last = Some(uid);
        let Some(fr) = self.light.get(&uid) else {
            return Ok(());
        };
        let ci = fr.comp;
        let Some(comp) = self.comps.get(ci) else {
            return Ok(());
        };
        let n_stmts = self
            .input
            .built
            .program
            .bodies
            .get(comp.body.index())
            .and_then(|b| b.blocks.get(block as usize))
            .map_or(0, |b| u32_of(b.stmts.len()));
        let at = if stmt >= n_stmts { TERM } else { stmt };
        let to = (block, at);
        if fr.at == Some(to) {
            return Ok(());
        }
        let next = comp.reach(&fr.cur, fr.at, to);
        if next.is_empty() {
            self.light.remove(&uid);
            return Ok(());
        }
        let left = comp.left(&fr.cur, fr.at, to, &next);
        self.check_joined(uid, ci, &left, task)?;
        if let Some(fr) = self.light.get_mut(&uid) {
            fr.cur = next;
            fr.at = Some(to);
        }
        Ok(())
    }

    /// True if the oracle checks the frames of code `code` (IR body `code`).
    pub fn follows(&self, code: &Code) -> bool {
        code.locs
            .first()
            .is_some_and(|l| self.by_body.contains_key(&l.body))
    }

    /// A frame `uid` of `code` starts with the cells `slots` and the
    /// captured cells `caps`: its state, the targets of the references in
    /// its parameters, and the captured cells of a closure body. Capture `k`
    /// is the cell of `env.k` (`docs/ir.md` 5.1.7: a `Kept` capture shares
    /// the cell of the variable, a `ByMove` capture has a cell of its own,
    /// a `ByRef` capture holds a reference to the cell of the variable), and
    /// the targets of the references in it are `(*env.k)` and below.
    pub fn enter(
        &mut self,
        uid: u64,
        code: &Code,
        slots: &[Option<CellId>],
        caps: &[CellId],
        heap: &Heap,
    ) {
        // The line of a clause frame comes from the last clause run, and only
        // the next frame can take it (stage O97).
        let clause_line = self.clause_line.take();
        // C6: a clause frame takes the frames of the continuation of its run.
        self.faults.take_site(uid);
        let Some(&ci) = code.locs.first().and_then(|l| self.by_body.get(&l.body)) else {
            return;
        };
        self.report.frames += 1;
        let Some(comp) = self.comps.get(ci) else {
            return;
        };
        // A handled body and a scope body run in the run of their site: the
        // frame of the last op (follow-up F19.3).
        let site_run = matches!(
            self.input
                .built
                .program
                .bodies
                .get(comp.body.index())
                .map(|b| b.kind),
            Some(weft_ir::BodyKind::Handled(_) | weft_ir::BodyKind::Scope(_))
        );
        let prev = self.last.or(self.light_last).filter(|p| {
            self.frames
                .get(p)
                .or_else(|| self.light.get(p))
                .and_then(|f| self.comps.get(f.comp))
                .is_some_and(|c| c.unit == comp.unit)
        });
        let run = match prev {
            Some(p) if site_run => self.activation.get(&p).copied().unwrap_or(p),
            _ => uid,
        };
        self.activation.insert(uid, run);
        // The run line (stage O97): a function body starts a run; a handled
        // body and a scope body are in the run of their site; a clause is in
        // the run of the handled body of its handler. A closure body gets its
        // line from the closure value ([`Self::closure_frame`]). An unknown
        // site gives no line.
        let kind = self
            .input
            .built
            .program
            .bodies
            .get(comp.body.index())
            .map(|b| b.kind);
        let line: Option<Rc<[u64]>> = match kind {
            _ if uid == 0 => None,
            Some(weft_ir::BodyKind::Fn(_) | weft_ir::BodyKind::Test(_)) => {
                Some(Rc::from(vec![uid]))
            }
            Some(weft_ir::BodyKind::Handled(_) | weft_ir::BodyKind::Scope(_)) => {
                prev.and_then(|p| self.lines.get(&p).cloned())
            }
            Some(weft_ir::BodyKind::Clause(..)) => clause_line.clone(),
            _ => None,
        };
        match line {
            Some(l) => {
                self.lines.insert(uid, l);
            }
            None => {
                self.lines.remove(&uid);
            }
        }
        if comp.light {
            self.light.insert(
                uid,
                FrameFacts {
                    comp: ci,
                    cur: vec![comp.entry],
                    at: None,
                    anchors: Vec::new(),
                    retired: HashMap::new(),
                    site: None,
                },
            );
            return;
        }
        let body = self.input.built.program.bodies.get(comp.body.index());
        let mut anchors = Vec::new();
        if let Some(b) = body {
            for (i, &l) in b.params.iter().enumerate() {
                // The slot of the parameter: the environment of a closure
                // body has no slot.
                let Some(s) = code.slot_locals.iter().position(|&x| x == l.0) else {
                    continue;
                };
                let Some(Some(cell)) = slots.get(s) else {
                    continue;
                };
                let Ok(s) = heap.slot(*cell) else {
                    continue;
                };
                let mut found = Vec::new();
                param_targets(heap, &s.val, &mut Vec::new(), 0, &mut found);
                for (proj, place) in found {
                    anchors.push(Anchor {
                        place,
                        local: l,
                        param: Some(u32_of(i)),
                        proj,
                    });
                }
            }
            let env = b.params.first().copied().filter(|&l| {
                matches!(b.kind, weft_ir::BodyKind::Closure(_))
                    && b.local(l)
                        .is_some_and(|d| matches!(d.kind, weft_ir::LocalKind::Env))
            });
            // The captured cells: the captures of a closure, or the locals
            // of the site that a handled body, a clause or a scope body
            // names (none in a function body).
            let captured: Vec<(LocalId, Vec<Proj>)> = match env {
                Some(env) => (0..caps.len())
                    .map(|k| (env, vec![Proj::Field(FieldIdx(u32_of(k)))]))
                    .collect(),
                None => crate::compile_ir::upvar_cells(&self.input.built.program, comp.body)
                    .into_iter()
                    .map(|(l, k)| {
                        let field = k.map(|k| Proj::Field(FieldIdx(k)));
                        (l, field.into_iter().collect())
                    })
                    .collect(),
            };
            for ((local, field), &cell) in captured.into_iter().zip(caps) {
                anchors.push(Anchor {
                    place: Place::root(cell),
                    local,
                    param: None,
                    proj: field.clone(),
                });
                let Ok(s) = heap.slot(cell) else {
                    continue;
                };
                let mut found = Vec::new();
                param_targets(heap, &s.val, &mut field.clone(), 0, &mut found);
                for (proj, place) in found {
                    anchors.push(Anchor {
                        place,
                        local,
                        param: None,
                        proj,
                    });
                }
            }
        }
        // A clause frame: the frame of the last op runs the clause (plan
        // stage F14).
        // A frame of another run of the function (stage O97) is a callee of
        // the run of the handler: its nodes are not the nodes of the site.
        let site = if comp.clause {
            let unit = comp.unit;
            let run = clause_line.as_ref().and_then(|l| l.last().copied());
            self.last
                .filter(|&l| !self.outside(l, run))
                .and_then(|l| self.site_of(l))
                .filter(|(u, _)| *u == unit)
        } else {
            None
        };
        if run == uid {
            if let Some(f) = self.iface_frame(ci, code, slots, caps, heap) {
                self.ifaces.insert(uid, f);
            }
        }
        self.faults.moved(uid, ci, &comp.group(&[comp.entry]));
        self.frames.insert(
            uid,
            FrameFacts {
                comp: ci,
                cur: vec![comp.entry],
                at: None,
                anchors,
                retired: HashMap::new(),
                site,
            },
        );
    }

    /// The closure values of the interface of a new frame of component `ci`
    /// (a function body or a closure body), if its summary runs a value of
    /// the interface as a task (the `with` check, plan stage R0z Z9c-A, C7).
    fn iface_frame(
        &self,
        ci: usize,
        code: &Code,
        slots: &[Option<CellId>],
        caps: &[CellId],
        heap: &Heap,
    ) -> Option<IfaceFrame> {
        let comp = self.comps.get(ci)?;
        let unit = self.input.comps.as_ref().ok()?.get(comp.unit)?;
        let p = &self.input.built.program;
        let b = p.bodies.get(comp.body.index())?;
        let (sum, closure) = match b.kind {
            weft_ir::BodyKind::Closure(c) => (
                unit.emitted
                    .closures
                    .iter()
                    .find(|(x, _)| *x == c)
                    .map(|(_, s)| s)?,
                true,
            ),
            _ if comp.body == unit.entry => (unit.summary.as_ref()?, false),
            _ => return None,
        };
        let hows: Vec<_> = sum
            .runs
            .iter()
            .filter(|r| r.task && !r.result)
            .map(|r| {
                (
                    r.param,
                    r.capture,
                    r.how.with.clone(),
                    r.how.twice,
                    r.how.foreign,
                )
            })
            .collect();
        if hows.is_empty() {
            return None;
        }
        let mut vals = Vec::new();
        let closure_of = |cell: CellId| match heap.slot(cell).map(|s| &s.val) {
            Ok(Value::Closure(c)) => Some(Rc::downgrade(c)),
            _ => None,
        };
        // A closure body has its environment first (`weft_ir::Body::params`).
        let skip = usize::from(closure);
        for (i, &l) in b.params.iter().enumerate().skip(skip) {
            let Some(s) = code.slot_locals.iter().position(|&x| x == l.0) else {
                continue;
            };
            if let Some(w) = slots.get(s).copied().flatten().and_then(closure_of) {
                vals.push((w, u32_of(i - skip), false));
            }
        }
        if closure {
            for (k, &cell) in caps.iter().enumerate() {
                if let Some(w) = closure_of(cell) {
                    vals.push((w, u32_of(k), true));
                }
            }
        }
        // A value that another value of the interface holds too
        // (`bg(f, || f())`): a run of it can be a run of each of them, so it
        // has more than one entry.
        let mut held = Vec::new();
        for (i, (w, k, kc)) in vals.iter().enumerate() {
            let Some(outer) = w.upgrade() else {
                continue;
            };
            for (j, (inner, _, _)) in vals.iter().enumerate() {
                let hit = |c: &CellId| {
                    heap.slot(*c)
                        .is_ok_and(|s| holds_closure(heap, &s.val, inner.as_ptr(), 0))
                };
                if i != j && outer.cells.iter().any(hit) {
                    held.push((inner.clone(), *k, *kc));
                }
            }
        }
        vals.extend(held);
        (!vals.is_empty()).then_some(IfaceFrame {
            vals,
            hows,
            tasks: Vec::new(),
        })
    }

    /// Task `t` of the run is done (the `with` check).
    pub fn task_done(&mut self, t: usize) {
        self.done.insert(t);
    }

    /// True if task `t` is task `u` or a task that `u` started, also
    /// through other tasks.
    fn started_by(&self, mut t: usize, u: usize) -> bool {
        for _ in 0..=self.parents.len() {
            if t == u {
                return true;
            }
            match self.parents.get(&t) {
                Some(&p) => t = p,
                None => return false,
            }
        }
        false
    }

    /// The `with` check (plan stage R0z Z9c-A, C7): task `task` runs the
    /// closure `c`, as plain code (`child` is `None`) or as the new task
    /// `child`. `frames` are the frames of the stack of the run, from the
    /// top down (0 for a frame that the oracle does not follow).
    ///
    /// For each frame on the stack whose interface holds `c` (one entry
    /// only), each task of the frame that runs a value of its interface and
    /// is not done must let `c` run at the same time (its summary,
    /// `IfaceFrame::lets`). A run as a task is a task of the frame then.
    /// The walk stops at a frame that the oracle does not follow, and at a
    /// clause frame: the code of a clause of a caller of the frames below it,
    /// or of a local handler of one of them at a call whose callee runs a
    /// task. The facts do not know for that second form which task of the
    /// call runs while the clause runs (review round 1 of Z9c-A, B1), so the
    /// summary does not have it, and the check does not look at it.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn value_run(
        &mut self,
        task: usize,
        c: &Rc<ClosureVal>,
        frames: &[u64],
        child: Option<usize>,
    ) -> Result<(), String> {
        let ptr = Rc::as_ptr(c);
        let mut seen: Vec<u64> = Vec::new();
        for &uid in frames {
            if uid == 0 {
                break;
            }
            let Some(fr) = self.frames.get(&uid).or_else(|| self.light.get(&uid)) else {
                break;
            };
            let Some(comp) = self.comps.get(fr.comp) else {
                break;
            };
            if comp.clause {
                break;
            }
            let act = self.activation.get(&uid).copied().unwrap_or(uid);
            if seen.contains(&act) {
                continue;
            }
            seen.push(act);
            let Some(fi) = self.ifaces.get(&act) else {
                continue;
            };
            let mine: Vec<(u32, bool)> = fi
                .vals
                .iter()
                .filter(|(w, _, _)| std::ptr::eq(w.as_ptr(), ptr))
                .map(|&(_, k, kc)| (k, kc))
                .collect();
            let [(k, kc)] = mine.as_slice() else {
                continue;
            };
            let (k, kc) = (*k, *kc);
            for &(u, j, jc) in &fi.tasks {
                if self.done.contains(&u) || Some(u) == child || self.started_by(task, u) {
                    continue;
                }
                let ok = match child {
                    // Two tasks: the summary must let one run with the other.
                    Some(_) => match (fi.lets((j, jc), (k, kc)), fi.lets((k, kc), (j, jc))) {
                        (None, None) => None,
                        (a, b) => Some(a.unwrap_or(false) || b.unwrap_or(false)),
                    },
                    None => fi.lets((j, jc), (k, kc)),
                };
                let Some(ok) = ok else {
                    continue;
                };
                self.report.with += 1;
                if !ok {
                    let kind = |c: bool| if c { "capture" } else { "parameter" };
                    let (kj, kk) = (kind(jc), kind(kc));
                    let how = if child.is_some() {
                        "as a task"
                    } else {
                        "as plain code"
                    };
                    let name = self
                        .comps
                        .get(fr.comp)
                        .map_or_else(String::new, |c| c.facts.name.clone());
                    let part = if (j, jc) == (k, kc) {
                        "is not `twice`".to_string()
                    } else {
                        format!("does not have {kk} {k} in `with`")
                    };
                    return Err(format!(
                        "fact oracle (with): in `{name}`, a task runs {kj} {j}, and {kk} {k} runs {how} at the same time, but the run of {kj} {j} in the summary of `{name}` {part}"
                    ));
                }
            }
            if let (Some(u), Some(fi)) = (child, self.ifaces.get_mut(&act)) {
                fi.tasks.push((u, k, kc));
            }
        }
        Ok(())
    }

    /// The state of frame `uid` with no anchors: the component and the
    /// nodes.
    fn cursor(&self, uid: u64) -> Option<FrameFacts> {
        self.frames.get(&uid).map(|f| FrameFacts {
            comp: f.comp,
            cur: f.cur.clone(),
            at: f.at,
            anchors: Vec::new(),
            retired: HashMap::new(),
            site: f.site.clone(),
        })
    }

    /// The component and the nodes of frame `uid` in the terms of the site
    /// of its handlers: the nodes of the frame, or for a clause frame the
    /// nodes that run the clause (`None` if the oracle does not know them).
    fn site_of(&self, uid: u64) -> Option<(usize, Vec<NodeId>)> {
        let f = self.frames.get(&uid)?;
        let c = self.comps.get(f.comp)?;
        if c.clause {
            f.site.clone()
        } else {
            Some((c.unit, c.group(&f.cur)))
        }
    }

    /// What a frame below frame `uid` that waits at a `handle` or at a
    /// `resume` checks with: the nodes `group` of frame `uid` (which may
    /// wait itself, and then has the nodes of the frame above it), or the
    /// nodes that run the clause of a clause frame.
    fn passed_down(&self, uid: u64, waits: bool, group: &[NodeId]) -> Option<(usize, Vec<NodeId>)> {
        let f = self.frames.get(&uid)?;
        let c = self.comps.get(f.comp)?;
        if waits || !c.clause {
            Some((c.unit, group.to_vec()))
        } else {
            f.site.clone()
        }
    }

    /// The temporary `l` of frame `uid` gets a new cell, and its old cell
    /// `c` stays (`LiveTemp` of a promoted temporary in a loop: the end of
    /// a cell of plain data keeps its value, `docs/ir.md` 5.10). The old
    /// cell keeps the name of the local.
    pub fn retire(&mut self, uid: u64, c: CellId, l: LocalId) {
        if let Some(fr) = self.frames.get_mut(&uid) {
            fr.retired.insert(c, l);
        }
    }

    /// An op of a frame that the oracle does not follow (a copied frame of
    /// a continuation, plan stage F16) runs. A clause that the op runs has
    /// no known site.
    pub const fn untracked_op(&mut self) {
        self.last = None;
        self.light_last = None;
    }

    /// The summary oracle (A3) checks the frames below the frame `uid` of
    /// an op: the frame of the op is the first frame above them.
    pub fn begin_summary(&mut self, uid: u64) {
        self.above = self.site_of(uid);
    }

    /// The summary oracle (A3) skips a frame below an op: the frame below it
    /// has no frame of its component above it.
    pub fn break_summary(&mut self) {
        self.above = None;
    }

    /// The run line of frame `uid` (stage O97, issue #97), if the oracle
    /// knows it. A closure value keeps the line of the frame that made it.
    pub fn line_of(&self, uid: u64) -> Option<Rc<[u64]>> {
        self.lines.get(&uid).cloned()
    }

    /// Frame `uid` of a closure body starts from a closure value that a frame
    /// with the run line `made_in` made (stage O97): its line is that line
    /// and `uid`. With no line of the maker, the frame has no line.
    pub fn closure_frame(&mut self, uid: u64, made_in: Option<Rc<[u64]>>) {
        if uid == 0 || (!self.frames.contains_key(&uid) && !self.light.contains_key(&uid)) {
            return;
        }
        match made_in {
            Some(m) => {
                let mut l = m.to_vec();
                l.push(uid);
                self.lines.insert(uid, Rc::from(l));
            }
            None => {
                self.lines.remove(&uid);
            }
        }
    }

    /// True if the line of frame `uid` is known and does not hold the run
    /// `run` (stage O97): the frame is code of another run, a callee of the
    /// run. False if the line or the run is not known.
    fn outside(&self, uid: u64, run: Option<u64>) -> bool {
        run.is_some_and(|r| self.lines.get(&uid).is_some_and(|l| !l.contains(&r)))
    }

    /// The frame `uid` ended.
    pub fn leave(&mut self, uid: u64) {
        self.frames.remove(&uid);
        self.faults.left(uid);
        self.light.remove(&uid);
        self.lines.remove(&uid);
        self.activation.remove(&uid);
        self.drop_wait(uid);
        for k in self.linked.remove(&uid).unwrap_or_default() {
            self.drop_wait(k);
        }
    }

    /// The continuation of the activation of the clause frame `uid` is
    /// resumed (issue #96). From this event on, the frame names its code
    /// with `Post` of its `handle` (plan stage F14): the code after a resume
    /// point of the clause runs in the terms of the site after the rest of
    /// the handled body. Before the first event, the frame names its code
    /// with the nodes that run the clause (the `pre` part). The `resume` can
    /// be an op of the clause frame, of a block of `sim.run` or
    /// `with_timeout` above it (plan stage R0z Z4b), of a handled body above
    /// it (Z4 Part B), or of a scope body above it (Z5). The ops of the
    /// location before the event (the read of the operand of `resume`, stage
    /// R0k-a) stay at the nodes that run the clause.
    ///
    /// A frame that the oracle does not follow, or that is not a clause
    /// frame, does not change. A second event (a `multi` continuation) does
    /// not change the site again. The report counts each event at a node
    /// that is not a `handle`, a `resume`, a runtime resume node or a
    /// `scope` (`site_flips_other`).
    pub fn clause_resumed(&mut self, uid: u64) {
        let Some(fr) = self.frames.get_mut(&uid) else {
            return;
        };
        let Some(comp) = self.comps.get(fr.comp) else {
            return;
        };
        if !comp.clause {
            return;
        }
        self.report.site_flips += 1;
        let group = comp.group(&fr.cur);
        let scope = group.iter().any(|n| {
            comp.facts
                .nodes
                .get(n.index())
                .is_some_and(|x| x.kind == "scope")
        });
        if !comp.waits(&group) && !scope {
            self.report.site_flips_other += 1;
        }
        fr.site = Some((comp.unit, comp.post.clone()));
    }

    /// A4: the clause frame `uid` of task `task`, with the code `code` and
    /// the cells `slots`, starts to wait at its `resume`. The oracle records
    /// the references that its locals hold.
    pub fn wait_begin(
        &mut self,
        uid: u64,
        code: &Code,
        slots: &[Option<CellId>],
        heap: &Heap,
        task: usize,
    ) {
        self.wait_begin_at(uid, (code, slots), heap, task, false);
    }

    /// True if the clause frame `uid` is at a runtime resume node (plan stage
    /// R0z Z4b): a node of its current location has `resumes_at` in the
    /// facts. The call of `sim.run` or `with_timeout` there runs a block that
    /// resumes the continuation of the clause.
    pub fn at_runtime_resume(&self, uid: u64) -> bool {
        let Some(fr) = self.frames.get(&uid) else {
            return false;
        };
        let Some(comp) = self.comps.get(fr.comp) else {
            return false;
        };
        comp.clause && !runtime_resume_nodes(comp, &fr.cur).is_empty()
    }

    /// A4 for a runtime resume node (plan stage R0z Z4b): the clause frame
    /// `uid` waits at its call of `sim.run` or `with_timeout` while the block
    /// resumes its continuation, as at a `resume` ([`Self::wait_begin`]). The
    /// block runs in a frame above the clause frame and the marker frame of
    /// the call.
    pub fn runtime_wait_begin(
        &mut self,
        uid: u64,
        code: &Code,
        slots: &[Option<CellId>],
        heap: &Heap,
        task: usize,
    ) {
        self.wait_begin_at(uid, (code, slots), heap, task, true);
    }

    /// The IR body and block of the current location of frame `uid`.
    fn frame_block(&self, uid: u64) -> Option<(BodyId, weft_ir::BlockId)> {
        let fr = self.frames.get(&uid)?;
        let comp = self.comps.get(fr.comp)?;
        let (b, _) = fr
            .cur
            .iter()
            .find_map(|n| comp.loc.get(n.index()).copied().flatten())?;
        Some((comp.body, weft_ir::BlockId(b)))
    }

    /// True if the IR has a record of a runtime resume node at the current
    /// location of frame `uid` (plan stage R0z Z4b, `Program::resume_runs`).
    /// The record does not depend on the facts.
    pub fn runtime_record(&self, uid: u64) -> bool {
        self.frame_block(uid)
            .is_some_and(|(b, k)| self.input.built.program.resume_run_at(b, k).is_some())
    }

    /// True if frame `uid` is a frame of a handled body with a record of the
    /// IR (plan stage R0z Z4 Part B, `Program::resume_handles`) at a block
    /// whose terminator is a `Resume`. The record does not depend on the
    /// facts.
    pub fn nested_record(&self, uid: u64) -> bool {
        let Some((b, k)) = self.frame_block(uid) else {
            return false;
        };
        let p = &self.input.built.program;
        let Some(body) = p.body(b) else {
            return false;
        };
        let weft_ir::BodyKind::Handled(g) = body.kind else {
            return false;
        };
        p.resume_handle(g).is_some()
            && body
                .block(k)
                .is_some_and(|x| matches!(x.term.kind, weft_ir::TermKind::Resume { .. }))
    }

    /// True if frame `uid` (a frame of a handled body) is at a `resume` that
    /// the facts take as a resume point of a clause (plan stage R0z Z4 Part
    /// B): a `resume` node of its current location has `resumes_at`.
    pub fn at_nested_resume(&self, uid: u64) -> bool {
        let Some(fr) = self.frames.get(&uid) else {
            return false;
        };
        let Some(comp) = self.comps.get(fr.comp) else {
            return false;
        };
        !comp.clause && !nested_resume_nodes(comp, &fr.cur).is_empty()
    }

    /// A4 at a resume point in a handled body of a clause (plan stage R0z Z4
    /// Part B). `frames` are the code frames from the frame of the handled
    /// body (first) down to the clause frame (last); between them are only
    /// the marks of the `handle`s. Each of these frames of the unit of the
    /// first one waits while the rest of the handled body of the handler of
    /// the clause runs, as a clause frame at its `resume`
    /// ([`Self::wait_begin`]): its references must be inside a place that the
    /// `resume` node lends or frees. All these waits end when the first frame
    /// goes on ([`Self::wait_end`] of its key).
    pub fn nested_wait_begin(
        &mut self,
        frames: &[(u64, &Code, &[Option<CellId>])],
        heap: &Heap,
        task: usize,
    ) {
        let Some(&(top, ..)) = frames.first() else {
            return;
        };
        self.drop_wait(top);
        for k in self.linked.remove(&top).unwrap_or_default() {
            self.drop_wait(k);
        }
        let Some(fr) = self.frames.get(&top) else {
            return;
        };
        let Some(comp) = self.comps.get(fr.comp) else {
            return;
        };
        let unit = comp.unit;
        let nodes = nested_resume_nodes(comp, &fr.cur);
        if comp.clause || nodes.is_empty() {
            return;
        }
        let mut keys = Vec::new();
        for &(uid, code, slots) in frames {
            let Some(ci) = self.frames.get(&uid).map(|f| f.comp) else {
                continue;
            };
            let Some(c) = self.comps.get(ci) else {
                continue;
            };
            if c.unit != unit {
                continue;
            }
            let mut refs = Vec::new();
            for (s, cell) in slots.iter().enumerate() {
                let (Some(cell), Some(&l)) = (cell, code.slot_locals.get(s)) else {
                    continue;
                };
                let l = LocalId(l);
                if !c.of_local.contains_key(&l) {
                    continue;
                }
                let Ok(x) = heap.slot(*cell) else {
                    continue;
                };
                let mut out = Vec::new();
                refs_of(heap, &x.val, &mut Vec::new(), &[], false, 0, &mut out);
                refs.extend(out.into_iter().map(|t| (t, l)));
            }
            if refs.is_empty() {
                continue;
            }
            let key = if uid == top {
                top
            } else {
                self.copy_keys += 1;
                keys.push(self.copy_keys);
                self.copy_keys
            };
            let w = Wait {
                comp: ci,
                nodes: nodes.clone(),
                task,
                uid,
                refs,
                hits: Vec::new(),
                names: None,
            };
            self.add_wait(key, w);
        }
        if !keys.is_empty() {
            self.linked.insert(top, keys);
        }
    }

    /// [`Self::wait_begin`] at a `resume`, or with `runtime` at a runtime
    /// resume node ([`Self::runtime_wait_begin`]).
    fn wait_begin_at(
        &mut self,
        uid: u64,
        (code, slots): (&Code, &[Option<CellId>]),
        heap: &Heap,
        task: usize,
        runtime: bool,
    ) {
        self.drop_wait(uid);
        let Some(fr) = self.frames.get(&uid) else {
            return;
        };
        let Some(comp) = self.comps.get(fr.comp) else {
            return;
        };
        // The `Main` node of the `resume` (or of the call of a runtime resume
        // node): its `lends_mut` and `releases_at` are the summary of the rest
        // of the handled body.
        let nodes: Vec<NodeId> = if runtime {
            runtime_resume_nodes(comp, &fr.cur)
        } else {
            comp.group(&fr.cur)
                .into_iter()
                .filter(|&n| comp.kind_of(n) == "resume" && comp.label_of(n) == "resume")
                .collect()
        };
        if !comp.clause || nodes.is_empty() {
            return;
        }
        let refs = local_refs(comp, code, slots, heap);
        if refs.is_empty() {
            return;
        }
        let w = Wait {
            comp: fr.comp,
            nodes,
            task,
            uid,
            refs,
            hits: Vec::new(),
            names: None,
        };
        self.add_wait(uid, w);
    }

    /// The `resume` nodes of A4 for a copied clause frame whose last op is at
    /// `pc - 1` of `code` (stage O95b): the component and the `resume` nodes
    /// of the entry nodes of the IR location. `None` if the location has no
    /// clause component or no `resume` node.
    fn copy_wait_view(&self, code: &Code, pc: usize) -> Option<(usize, Vec<NodeId>)> {
        let loc = pc.checked_sub(1).and_then(|p| code.locs.get(p))?;
        let (ci, nodes) = self.copy_view(&ClauseFrame {
            uid: 0,
            at: Some((loc.body, loc.block, loc.stmt)),
            over: Over::Top,
        })?;
        let comp = self.comps.get(ci)?;
        let nodes: Vec<NodeId> = nodes
            .into_iter()
            .filter(|&n| comp.kind_of(n) == "resume" && comp.label_of(n) == "resume")
            .collect();
        (comp.clause && !nodes.is_empty()).then_some((ci, nodes))
    }

    /// The test of the view of O95b on a tracked clause frame `uid` at its
    /// `resume`, whose last op is at `pc - 1` of `code`: the view of a copy
    /// at that place must have the component and the `resume` nodes of the
    /// frame. Each difference counts in `wait_loc_mismatch`.
    pub fn check_wait_view(&mut self, uid: u64, code: &Code, pc: usize) {
        let Some(fr) = self.frames.get(&uid) else {
            return;
        };
        let Some(comp) = self.comps.get(fr.comp) else {
            return;
        };
        if !comp.clause {
            return;
        }
        let mut mine: Vec<NodeId> = comp
            .group(&fr.cur)
            .into_iter()
            .filter(|&n| comp.kind_of(n) == "resume" && comp.label_of(n) == "resume")
            .collect();
        if mine.is_empty() {
            return;
        }
        mine.sort();
        let view = self.copy_wait_view(code, pc).map(|(ci, mut ns)| {
            ns.sort();
            (ci, ns)
        });
        if view != Some((fr.comp, mine)) {
            self.report.wait_loc_mismatch += 1;
        }
    }

    /// A4 of a copied clause frame (stage O95b): a copy (no `uid`) of a
    /// clause frame in a `multi` continuation runs its `resume`, and waits
    /// there while the rest of the handled body runs. The frame has the code
    /// `code`, its last op is at `pc - 1`, and it has the cells `slots`.
    /// The oracle does not follow the copy, so the view comes from the IR
    /// location of the op, as the view of a tracked frame at the same place
    /// (`copy_view`): the `resume` nodes of the entry nodes of the
    /// location. The old key `old` of the frame (a wait that the copy got
    /// from its template, [`Self::copy_wait`]) ends with no check: the frame
    /// went on since then. Returns the new key (a fresh value: copies share
    /// the `uid` 0), or 0 if the frame does not wait (no clause component,
    /// no `resume` node, or no reference in a local).
    pub fn copy_wait_begin(
        &mut self,
        old: u64,
        (code, pc, slots): (&Code, usize, &[Option<CellId>]),
        heap: &Heap,
        task: usize,
    ) -> u64 {
        if old != 0 {
            self.drop_wait(old);
        }
        let Some((ci, nodes)) = self.copy_wait_view(code, pc) else {
            return 0;
        };
        let Some(comp) = self.comps.get(ci) else {
            return 0;
        };
        let refs = local_refs(comp, code, slots, heap);
        if refs.is_empty() {
            return 0;
        }
        self.report.copy_waits += 1;
        self.copy_keys += 1;
        let key = self.copy_keys;
        let w = Wait {
            comp: ci,
            nodes,
            task,
            uid: 0,
            refs,
            hits: Vec::new(),
            names: None,
        };
        self.add_wait(key, w);
        key
    }

    /// The view of A5 of a code frame at its IR location (stage O95): the
    /// component and the entry nodes of the location on the normal path,
    /// with the nodes of the same location that they reach. This is the
    /// view of a tracked frame that waits there (the frame does not step
    /// while it waits), also under a clause that resumed: the `Post` nodes
    /// hold the code of the clause after its `resume` in the terms of the
    /// site, and the clause frame names that code itself. `None` if the
    /// location has no component.
    fn copy_view(&self, cf: &ClauseFrame) -> Option<(usize, Vec<NodeId>)> {
        let (body, block, stmt) = cf.at?;
        let &ci = self.by_body.get(&body)?;
        let comp = self.comps.get(ci)?;
        let n_stmts = self
            .input
            .built
            .program
            .bodies
            .get(comp.body.index())
            .and_then(|b| b.blocks.get(block as usize))
            .map_or(0, |b| u32_of(b.stmts.len()));
        let at = if stmt >= n_stmts { TERM } else { stmt };
        let nodes = comp.entry_at.get(&(block, at))?;
        Some((ci, comp.group(nodes)))
    }

    /// A5 (plan stage F17.2): a clause of the local handler of the handled
    /// body of frame `frames[0]` runs; `frames` are the code frames above
    /// the `handle`, the bottom first, also the copies of a `multi`
    /// continuation (stage O95, issue #95: a copy has the nodes of the phase
    /// of its IR location), and `clause` is the body of
    /// the code of the clause. The handler comes from the first frame: a
    /// tracked frame keeps the check of main when the code of the clause
    /// names another handler (and the report counts it); a copy gives no
    /// check then. The frames of the component of the
    /// handled body wait at their nodes; one such node must have
    /// `performs_at` with the capability of the handler. If none does and
    /// one has `escapes_at` of the effect of the handler, the facts send
    /// the effect past the function: a failure. If none does and none has
    /// `escapes_at`, the facts send the effect to another handler (an
    /// inner handler of the same effect: HENV-SHADOW): a failure too, if the
    /// clause of operation `op` has a resume point (a clause with none
    /// aborts to the handler, and trace conformance checks the abort edge).
    ///
    /// # Errors
    ///
    /// The message of the failure.
    pub fn clause_run(
        &mut self,
        frames: &[ClauseFrame],
        clause: Option<u32>,
        task: usize,
        op: usize,
    ) -> Result<(), String> {
        // The line of the next clause frame (stage O97): none unless this
        // run finds the handled body.
        self.clause_line.begin();
        // C6: the next clause frame runs in the place of these frames.
        self.faults.clause_run(
            frames
                .iter()
                .rev()
                .map(|f| f.uid)
                .filter(|&u| tracked(u))
                .collect(),
        );
        // The handler comes from the mark (stage O95): the first code frame
        // above it is the handled body of the handler, a tracked frame or a
        // copy. The code of the clause names the handler too.
        let Some(top) = frames.first() else {
            return Ok(());
        };
        let first = top.uid;
        let first_comp = if first == 0 {
            self.copy_view(top).map(|(ci, _)| ci)
        } else if tracked(first) {
            self.frames.get(&first).map(|f| f.comp)
        } else {
            None
        };
        let Some(comp) = first_comp.and_then(|ci| self.comps.get(ci)) else {
            return Ok(());
        };
        let unit = comp.unit;
        let p = &self.input.built.program;
        let Some(weft_ir::BodyKind::Handled(h)) = p.bodies.get(comp.body.index()).map(|b| b.kind)
        else {
            return Ok(());
        };
        let of_clause = clause
            .and_then(|b| p.bodies.get(b as usize))
            .and_then(|b| match b.kind {
                weft_ir::BodyKind::Clause(x, _) => Some(x),
                _ => None,
            });
        if of_clause != Some(h) {
            // A tracked first frame keeps the check of main and counts the
            // mismatch; a copy gives no check.
            if first == 0 {
                return Ok(());
            }
            self.report.clause_handler_mismatch += 1;
        }
        let effect = self
            .input
            .built
            .program
            .handlers
            .get(h.index())
            .and_then(|d| comp.tys.effects().get(d.effect.index()))
            .map(|e| e.identity.clone())
            .unwrap_or_default();
        let emitted = self
            .input
            .comps
            .as_ref()
            .ok()
            .and_then(|cs| cs.get(unit))
            .map(|c| &c.emitted);
        // The capability of the table of the component: only a node with it
        // runs the clause (`ran`).
        let cap = emitted.and_then(|e| {
            e.handler_caps
                .iter()
                .find(|(x, _)| *x == h)
                .map(|&(_, k)| k)
        });
        // The other capabilities of the handler (the table of a closure
        // body) and the performs of a closure body through a captured
        // capability that can run the clause (stage O97, cause C). A node
        // with one of them is not a failure of the escape check, but it does
        // not give `ran`: the run node of the closure must still have
        // `performs_at` with `cap` (HENV-SHADOW).
        let others: Vec<weft_facts::CapId> = emitted
            .map(|e| {
                e.handler_caps
                    .iter()
                    .filter(|&&(x, k)| x == h && Some(k) != cap)
                    .map(|&(_, k)| k)
                    .collect()
            })
            .unwrap_or_default();
        let cap_runs: Vec<NodeId> = emitted
            .map(|e| {
                e.cap_runs
                    .iter()
                    .filter(|&&(_, x)| x == h)
                    .map(|&(n, _)| n)
                    .collect()
            })
            .unwrap_or_default();
        // The run of the handler (stage O97, cause A): the last frame of the
        // line of the handled body. A frame of the unit whose line is known
        // and does not hold it is code of another run: a callee.
        let line = self.lines.get(&first).cloned();
        let run = line.as_ref().and_then(|l| l.last().copied());
        self.clause_line.set(line);
        // The bodies that start another run when a frame of them is above the
        // mark (stage O97, a rule with no state): the function body of the
        // unit, and each closure body that holds the handled body. Their
        // frame of the run of the handler is below the mark.
        let p = &self.input.built.program;
        let mut enclosing: Vec<weft_ir::BodyId> = Vec::new();
        let mut b = p.bodies.get(comp.body.index()).and_then(|x| x.parent);
        for _ in 0..p.bodies.len() {
            let Some(id) = b else { break };
            let Some(x) = p.bodies.get(id.index()) else {
                break;
            };
            if matches!(
                x.kind,
                weft_ir::BodyKind::Closure(_)
                    | weft_ir::BodyKind::Fn(_)
                    | weft_ir::BodyKind::Test(_)
            ) {
                enclosing.push(id);
            }
            b = x.parent;
        }
        let starts_run = |c: &Comp| {
            enclosing.contains(&c.body)
                || p.bodies.get(c.body.index()).is_some_and(|x| {
                    matches!(
                        x.kind,
                        weft_ir::BodyKind::Fn(_) | weft_ir::BodyKind::Test(_)
                    )
                })
        };
        // The frames of the component from the handled body up: a frame of
        // another component (a callee) ends them. A frame whose node sends
        // the effect past the function and does not run the clause is a
        // failure (the frame of a closure that runs a function with the
        // effect in its row, too).
        let mut escapes: Option<(NodeId, usize)> = None;
        // A node of a frame of the component that has `performs_at` with
        // the capability of the handler (`ran`), and the innermost node of
        // such a frame with none (`silent`; HENV-SHADOW).
        let mut ran = false;
        let mut silent: Option<(NodeId, usize)> = None;
        let mut starts: Vec<(u64, usize, Vec<NodeId>)> = Vec::new();
        // The frames of the callees above the component (follow-up F19.5).
        let mut outer: Vec<(u64, usize)> = Vec::new();
        let mut beyond = false;
        // The last frame of the unit that the walk saw (a copy too): the
        // nodes of the task check of the call (follow-up F19.5).
        let mut last_unit: Option<(usize, Vec<NodeId>)> = None;
        for (i, cf) in frames.iter().enumerate() {
            let uid = &cf.uid;
            if *uid == 0 {
                // A copy of a frame of a `multi` continuation (stage O95):
                // the nodes of the phase of its IR location. A copy has no
                // run line, and it does not go into the task checks.
                let Some((ci, nodes)) = self.copy_view(cf) else {
                    break;
                };
                if beyond {
                    continue;
                }
                let Some(c) = self.comps.get(ci) else {
                    break;
                };
                if c.unit != unit || (i > 0 && starts_run(c)) {
                    beyond = true;
                    continue;
                }
                self.report.clause_copied += 1;
                let runs: Vec<NodeId> = nodes
                    .iter()
                    .copied()
                    .filter(|&n| cap.is_some_and(|k| c.facts.performs_at.contains(&(n, k))))
                    .collect();
                if !runs.is_empty() {
                    ran = true;
                    last_unit = Some((ci, runs));
                    continue;
                }
                // Under an unwinding, or with no known phase, or for a frame
                // of a scope body, only positive evidence counts.
                if c.light || !COPY_NEGATIVE || matches!(cf.over, Over::Unwind | Over::Other) {
                    continue;
                }
                last_unit = Some((ci, nodes.clone()));
                if let Some(&n) = nodes.first() {
                    silent = Some((n, ci));
                }
                let covered = nodes.iter().any(|n| {
                    cap_runs.contains(n)
                        || others
                            .iter()
                            .any(|&k| c.facts.performs_at.contains(&(*n, k)))
                });
                if covered {
                    self.report.clause_covered += 1;
                    continue;
                }
                if let Some(&n) = nodes.iter().find(|&&n| {
                    c.facts
                        .escapes_at
                        .iter()
                        .any(|(m, e)| *m == n && *e == effect)
                }) {
                    escapes = Some((n, ci));
                    break;
                }
                continue;
            }
            if beyond {
                if let Some(f) = self.frames.get(uid).or_else(|| self.light.get(uid)) {
                    outer.push((*uid, f.comp));
                }
                continue;
            }
            if !tracked(*uid) {
                // A frame of a scope body: the task start check only.
                if let Some(f) = self.light.get(uid) {
                    match self.comps.get(f.comp) {
                        Some(c) if c.unit == unit && self.outside(*uid, run) => {
                            beyond = true;
                            outer.push((*uid, f.comp));
                        }
                        Some(c) if c.unit == unit => {
                            let group = c.group(&f.cur);
                            let runs: Vec<NodeId> = group
                                .iter()
                                .copied()
                                .filter(|&n| {
                                    cap.is_some_and(|k| c.facts.performs_at.contains(&(n, k)))
                                })
                                .collect();
                            ran |= !runs.is_empty();
                            let at = if runs.is_empty() { group } else { runs };
                            last_unit = Some((f.comp, at.clone()));
                            starts.push((*uid, f.comp, at));
                        }
                        Some(_) => outer.push((*uid, f.comp)),
                        None => {}
                    }
                }
                continue;
            }
            let Some(f) = self.frames.get(uid) else {
                break;
            };
            let Some(c) = self.comps.get(f.comp) else {
                break;
            };
            // A frame of another unit, or of another run of the unit (stage
            // O97: its line does not hold the run, or its body starts a run),
            // is a callee: the frames above it are callees too.
            if c.unit != unit || (*uid != first && (starts_run(c) || self.outside(*uid, run))) {
                beyond = true;
                outer.push((*uid, f.comp));
                continue;
            }
            let group = c.group(&f.cur);
            // The view of a copy at the same place must be the view of the
            // tracked frame (a test counter, stage O95).
            if matches!(
                cf.over,
                Over::Top | Over::Handle | Over::Code | Over::Clause
            ) {
                if let Some((_, view)) = self.copy_view(cf) {
                    let mut a = view.clone();
                    let mut b = group.clone();
                    a.sort();
                    b.sort();
                    if a != b {
                        self.report.clause_loc_mismatch += 1;
                    }
                }
            }
            let runs: Vec<NodeId> = group
                .iter()
                .copied()
                .filter(|&n| cap.is_some_and(|k| c.facts.performs_at.contains(&(n, k))))
                .collect();
            if !runs.is_empty() {
                ran = true;
                last_unit = Some((f.comp, runs.clone()));
                starts.push((*uid, f.comp, runs));
                continue;
            }
            if let Some(&n) = group.first() {
                silent = Some((n, f.comp));
            }
            // A frame that does not run the clause (a closure that performs
            // through a capability that it captures) names the code of the
            // clause at its own nodes.
            last_unit = Some((f.comp, group.clone()));
            starts.push((*uid, f.comp, group.clone()));
            let covered = group.iter().any(|n| {
                cap_runs.contains(n)
                    || others
                        .iter()
                        .any(|&k| c.facts.performs_at.contains(&(*n, k)))
            });
            if covered {
                self.report.clause_covered += 1;
                continue;
            }
            if let Some(&n) = group.iter().find(|&&n| {
                c.facts
                    .escapes_at
                    .iter()
                    .any(|(m, e)| *m == n && *e == effect)
            }) {
                escapes = Some((n, f.comp));
                break;
            }
        }
        self.report.clause += 1;
        self.check_started(&starts, task, h)?;
        self.check_waits(last_unit.as_ref(), &outer, task, h)?;
        // HENV-SHADOW: a closure runs with the handlers where it was made, so
        // the clause can run from a node that sends the effect to an inner
        // handler of the same effect. Then no node of the component has
        // `performs_at` with the capability of the handler, and the facts
        // do not run the clause at all.
        // Only for a clause with a resume point: a clause with none (a
        // `Fail` clause at the end of a scope) aborts to the handler, and
        // trace conformance checks the abort edge of the node.
        let resumes = self
            .input
            .built
            .program
            .handlers
            .get(h.index())
            .and_then(|d| d.clauses.iter().find(|(o, _)| o.index() == op))
            .and_then(|&(_, cb)| self.input.built.program.body(cb))
            .is_some_and(|b| {
                b.blocks.iter().any(|blk| {
                    !blk.cleanup && matches!(blk.term.kind, weft_ir::TermKind::Resume { .. })
                })
            });
        if let (true, Some(_), false, None, Some((n, ci))) = (resumes, cap, ran, escapes, silent) {
            let (text, fname) = self
                .comps
                .get(ci)
                .map(|c| (c.node_text(n), c.facts.name.clone()))
                .unwrap_or_default();
            return Err(format!(
                "clause oracle (A5): in `{fname}` at {text}, a clause of the local handler of `{effect}` runs from the node, and no node of the frames of `{fname}` above the `handle` has `performs_at` with the capability of the handler"
            ));
        }
        let Some((n, ci)) = escapes else {
            return Ok(());
        };
        let (text, fname) = self
            .comps
            .get(ci)
            .map(|c| (c.node_text(n), c.facts.name.clone()))
            .unwrap_or_default();
        Err(format!(
            "clause oracle (A5): in `{fname}` at {text}, a clause of the local handler of `{effect}` runs from the node, and the node has `escapes_at` of `{effect}` and no `performs_at` with the capability of the handler"
        ))
    }

    /// A4 of copies (plan stage F17.1): a `multi` operation of task `task`
    /// takes the frames `frames` (the bottom first) into its continuation;
    /// a later `resume` runs copies of them again. For each frame `g` that
    /// the frame `f` below it runs (a callee or a closure; `f` waits at its
    /// run node), the oracle records the references that the locals of `g`
    /// hold, named in the terms of `f`. When a copy of `g` goes on, each
    /// such reference whose target the code in between reached must be used
    /// at the `Copy` node of the run node of `f` (a use of a variable with
    /// a `points_into` place that overlaps it).
    pub fn multi_frames(
        &mut self,
        frames: &[(u64, &Code, &[Option<CellId>])],
        site: Option<(u64, &Code, &[Option<CellId>])>,
        heap: &Heap,
        task: usize,
    ) {
        self.note_reentries(frames, heap, task);
        for pair in frames.windows(2) {
            let (Some(&(fu, fcode, fslots)), Some(&(gu, gcode, gslots))) =
                (pair.first(), pair.get(1))
            else {
                continue;
            };
            if fu == 0 || gu == 0 || self.waits.contains_key(&gu) {
                continue;
            }
            let (Some(f), Some(g)) = (self.frames.get(&fu), self.frames.get(&gu)) else {
                continue;
            };
            let (fc, gc) = (f.comp, g.comp);
            let Some(comp) = self.comps.get(fc) else {
                continue;
            };
            let group = comp.group(&f.cur);
            let nodes: Vec<NodeId> = (0..comp.succ.len())
                .filter(|&m| {
                    comp.facts
                        .nodes
                        .get(m)
                        .is_some_and(|x| x.kind.ends_with(" copy"))
                        && comp
                            .succ
                            .get(m)
                            .is_some_and(|ss| ss.iter().any(|y| group.contains(y)))
                })
                .map(|m| NodeId(u32_of(m)))
                .collect();
            if nodes.is_empty() {
                continue;
            }
            let Some(gcomp) = self.comps.get(gc) else {
                continue;
            };
            let mut refs = Vec::new();
            for (s, cell) in gslots.iter().enumerate() {
                let (Some(cell), Some(&l)) = (cell, gcode.slot_locals.get(s)) else {
                    continue;
                };
                let l = LocalId(l);
                if !gcomp.of_local.contains_key(&l) {
                    continue;
                }
                let Ok(x) = heap.slot(*cell) else {
                    continue;
                };
                let mut out = Vec::new();
                refs_of(heap, &x.val, &mut Vec::new(), &[], false, 0, &mut out);
                refs.extend(out.into_iter().map(|t| (t, l)));
            }
            if refs.is_empty() {
                continue;
            }
            // A handled body names the locals of its site as upvars: the
            // frame of the site (below the continuation, in the same facts)
            // names them.
            let unit = comp.unit;
            let site = site.filter(|(su, _, _)| {
                self.frames
                    .get(su)
                    .and_then(|x| self.comps.get(x.comp))
                    .is_some_and(|c| c.unit == unit)
            });
            let mut names: Vec<Vec<PlaceId>> = Vec::new();
            for (t, _) in &refs {
                if let Some((ns, _)) = self.name(fu, fcode, fslots, heap, t) {
                    names.push(ns);
                    continue;
                }
                // The facts of the site frame are another copy of the facts
                // of the unit: a place maps by its text.
                let Some((su, sc, ss)) = site else {
                    names.push(Vec::new());
                    continue;
                };
                let found = self
                    .name(su, sc, ss, heap, t)
                    .map(|(ns, _)| ns)
                    .unwrap_or_default();
                let (Some(sf), Some(ff)) = (
                    self.frames.get(&su).and_then(|x| self.comps.get(x.comp)),
                    self.comps.get(fc),
                ) else {
                    names.push(Vec::new());
                    continue;
                };
                // A place that the facts of the frame do not have maps to
                // its nearest parent that they have (a change of the parent
                // covers it).
                let mut out: Vec<PlaceId> = Vec::new();
                for &q in &found {
                    let mut at = Some(q);
                    while let Some(x) = at {
                        let text = &sf.facts.place(x).display;
                        let hit: Vec<PlaceId> = (0..ff.facts.places.len())
                            .map(|i| PlaceId(u32_of(i)))
                            .filter(|&y| &ff.facts.place(y).display == text)
                            .collect();
                        if !hit.is_empty() {
                            out.extend(hit);
                            break;
                        }
                        at = sf.facts.place(x).parent;
                    }
                }
                names.push(out);
            }
            let w = Wait {
                comp: fc,
                nodes,
                task,
                uid: gu,
                refs,
                hits: Vec::new(),
                names: Some(names),
            };
            self.add_wait(gu, w);
        }
    }

    /// A4 of re-entries (stage R0k-c2): a `multi` operation takes the frames
    /// `frames` into its continuation. Each frame that the oracle follows
    /// and whose node has a `Copy` node gets a record of the references that
    /// its locals hold now ([`Reentry`]).
    fn note_reentries(
        &mut self,
        frames: &[(u64, &Code, &[Option<CellId>])],
        heap: &Heap,
        task: usize,
    ) {
        // The `Copy` nodes of the node of each frame. The frames of one
        // component (a function body, its handled bodies and its clauses)
        // share them: a local of the function that the clause names goes
        // on at the `Copy` node of the clause too.
        let mut by_unit: HashMap<usize, Vec<NodeId>> = HashMap::new();
        let mut followed: Vec<(u64, usize)> = Vec::new();
        for &(u, _, _) in frames {
            if !tracked(u) {
                continue;
            }
            let Some(f) = self.frames.get(&u) else {
                continue;
            };
            let Some(comp) = self.comps.get(f.comp) else {
                continue;
            };
            followed.push((u, f.comp));
            let group = comp.group(&f.cur);
            let copies = by_unit.entry(comp.unit).or_default();
            for m in 0..comp.succ.len() {
                let copy = comp
                    .facts
                    .nodes
                    .get(m)
                    .is_some_and(|x| x.kind.ends_with(" copy"))
                    && comp
                        .succ
                        .get(m)
                        .is_some_and(|ss| ss.iter().any(|y| group.contains(y)));
                let n = NodeId(u32_of(m));
                if copy && !copies.contains(&n) {
                    copies.push(n);
                }
            }
        }
        for &(u, code, slots) in frames {
            let Some(&(_, ci)) = followed.iter().find(|(x, _)| *x == u) else {
                continue;
            };
            let Some(comp) = self.comps.get(ci) else {
                continue;
            };
            let copies = by_unit.get(&comp.unit).cloned().unwrap_or_default();
            if copies.is_empty() {
                continue;
            }
            let mut refs = Vec::new();
            for (s, cell) in slots.iter().enumerate() {
                let (Some(cell), Some(&l)) = (cell, code.slot_locals.get(s)) else {
                    continue;
                };
                let l = LocalId(l);
                if !comp.of_local.contains_key(&l) {
                    continue;
                }
                let Ok(x) = heap.slot(*cell) else {
                    continue;
                };
                let mut out = Vec::new();
                refs_of(heap, &x.val, &mut Vec::new(), &[], false, 0, &mut out);
                refs.extend(out.into_iter().map(|t| (t, l)));
            }
            self.drop_reentry(u);
            if refs.is_empty() {
                continue;
            }
            for (i, (t, _)) in refs.iter().enumerate() {
                self.reentry_cells.entry(t.cell()).or_default().push((u, i));
            }
            let bufs = refs
                .iter()
                .map(|(t, _)| {
                    matches!(t, Target::Place(_))
                        && heap
                            .slot(t.cell())
                            .is_ok_and(|x| x.kind == crate::heap::SlotKind::Buf)
                })
                .collect();
            self.reentries.insert(
                u,
                Reentry {
                    comp: ci,
                    copies,
                    task,
                    refs,
                    hits: Vec::new(),
                    bufs,
                    runs: 0,
                },
            );
        }
    }

    /// Removes the re-entry record of frame `u`, if there is one.
    fn drop_reentry(&mut self, u: u64) {
        let Some(r) = self.reentries.remove(&u) else {
            return;
        };
        for (t, _) in &r.refs {
            if let Some(v) = self.reentry_cells.get_mut(&t.cell()) {
                v.retain(|(k, _)| *k != u);
                if v.is_empty() {
                    self.reentry_cells.remove(&t.cell());
                }
            }
        }
    }

    /// A4 of re-entries (stage R0k-c2): a `resume` copies the frame `u` of
    /// a `multi` continuation, and `map` gives the new cell of each cell
    /// that the copied frames own; `bodies` are the IR bodies of the copied
    /// frames. For each reference that a local of the frame held at the
    /// operation:
    ///
    /// - its target is a copied cell (an owned place, valid in the copy, E5):
    ///   if each `points_into` place of a variable of the local is a place
    ///   of a local of a copied frame, the `Copy` node binds the variable
    ///   again;
    /// - at a later copy (not the first), its target is a shared cell that
    ///   an access since the operation reached: the `Copy` node does not
    ///   bind a variable of the local again (its state is the state after
    ///   the previous run).
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn reentry_copy(
        &mut self,
        u: u64,
        map: &std::collections::BTreeMap<CellId, CellId>,
        bodies: &[u32],
    ) -> Result<(), String> {
        let Some(r) = self.reentries.get_mut(&u) else {
            return Ok(());
        };
        r.runs += 1;
        let r = r.clone();
        let Some(comp) = self.comps.get(r.comp) else {
            return Ok(());
        };
        let rebound: HashSet<VarId> = comp
            .facts
            .rebound_at
            .iter()
            .filter(|(_, n)| r.copies.contains(n))
            .map(|(v, _)| *v)
            .collect();
        let copied_place = |q: PlaceId| match comp.roots.role(comp.facts.place(q).root) {
            Some(alpha::Role::Local(k) | alpha::Role::Cell(k)) => bodies.contains(&k.0 .0),
            _ => false,
        };
        let nodes = || -> String {
            r.copies
                .iter()
                .map(|&n| comp.node_text(n))
                .collect::<Vec<_>>()
                .join(", ")
        };
        for (i, (t, l)) in r.refs.iter().enumerate() {
            let vars: Vec<VarId> = comp
                .of_local
                .get(l)
                .cloned()
                .unwrap_or_default()
                .into_iter()
                .filter(|v| comp.points.get(v).is_some_and(|ps| !ps.is_empty()))
                .collect();
            if vars.is_empty() {
                continue;
            }
            self.report.reentry += 1;
            let owned = map.contains_key(&t.cell());

            if owned {
                for v in &vars {
                    let all_copied = comp
                        .points
                        .get(v)
                        .is_some_and(|ps| ps.iter().all(|&q| copied_place(q)));
                    if all_copied && !rebound.contains(v) {
                        return Err(format!(
                            "summary oracle (A4): in `{}` at {}, a `multi` `resume` runs a copy of a frame again, and `{}` holds a reference into a cell that the copy owns (valid in the copy, E5); the `Copy` node does not bind it again",
                            comp.facts.name,
                            nodes(),
                            var_name(&comp.facts, *v),
                        ));
                    }
                }
                continue;
            }
            if r.runs < 2 {
                continue;
            }
            let Some(&(_, what)) = r.hits.iter().find(|(j, _)| *j == i) else {
                continue;
            };
            // A variable that the `Copy` node binds again because the copy
            // holds its own copy of an `Rc` handle on the way (plan stage
            // R0z Z2) has a shadow variable for its group part
            // (`handlers::rc_shadow_name`): the shadow variable keeps the
            // state of the shared object. It must point into a place, and
            // the `Copy` node must not bind it again.
            let rc_shadow = |v: &VarId| -> Option<VarId> {
                let info = comp.facts.vars.get(v.index())?;
                let name = handlers::rc_shadow_name(&info.name);
                comp.facts
                    .vars
                    .iter()
                    .enumerate()
                    .filter(|(_, x)| x.name == name && x.span == info.span)
                    .map(|(j, _)| VarId(u32_of(j)))
                    .find(|g| {
                        comp.points.get(g).is_some_and(|ps| !ps.is_empty()) && !rebound.contains(g)
                    })
            };
            let rc_shadows: Vec<VarId> = vars.iter().filter_map(rc_shadow).collect();
            // A local that the copy does not use before a new value is dead
            // at the operation: the analysis clears its value there, so each
            // version of it can bind at the `Copy` node.
            if !vars.iter().any(|&v| used_after(comp, v, &r.copies)) {
                continue;
            }
            if let Some(v) = vars
                .iter()
                .find(|v| rebound.contains(v) && rc_shadow(v).is_none())
            {
                return Err(format!(
                    "summary oracle (A4): in `{}` at {}, a `multi` `resume` runs a copy of a frame again, and the code since the operation made {what} of the target of `{}`, a place that the copies share (E5); the `Copy` node binds it again",
                    comp.facts.name,
                    nodes(),
                    var_name(&comp.facts, *v),
                ));
            }
            // Stage R0k-c2 fix 1: in a clause frame, a free or a move of the
            // target, or a write of the buffer of a `Vec` above it (an
            // unstable step), makes the reference invalid. So a variable of
            // the local must be invalid at a `Copy` node (`invalid(V, P)` of
            // the checker). Another write above a place can keep the
            // reference valid (only stable steps, rule 4): it only must not
            // bind it again. In the frame of a function the change can come
            // from a clause of a caller between two `resume`s: the facts of
            // the caller check it at the `Copy` node of their call
            // (D-MULTI-MID), not the facts of the frame. A variable that
            // points into a parameter of its clause has a shadow variable
            // for its argument (`handlers::arg_shadow_name`): the shadow
            // variable can be the invalid one.
            let strict = comp.clause
                && (matches!(what, "a free" | "a move" | "a write of the buffer")
                    || matches!(t, Target::Elems(_)));
            if !strict {
                continue;
            }
            let invalid = self
                .copy_invalid
                .entry(r.comp)
                .or_insert_with(|| copy_invalid(&comp.facts));
            let shadows: Vec<VarId> = vars
                .iter()
                .map(|v| handlers::arg_shadow_name(&var_name(&comp.facts, *v)))
                .flat_map(|name| {
                    comp.facts
                        .vars
                        .iter()
                        .enumerate()
                        .filter(move |(_, x)| x.name == name)
                        .map(|(j, _)| VarId(u32_of(j)))
                })
                .collect();
            let made_invalid = vars
                .iter()
                .chain(&shadows)
                .chain(&rc_shadows)
                .any(|v| r.copies.iter().any(|&n| invalid.contains(&(*v, n))));
            if !made_invalid {
                let v = vars.first().copied().unwrap_or(VarId(0));
                return Err(format!(
                    "summary oracle (A4): in `{}` at {}, a `multi` `resume` runs a copy of a frame again, and the code since the operation made {what} of the target of `{}`, a place that the copies share (E5); the variable is not invalid at the `Copy` node",
                    comp.facts.name,
                    nodes(),
                    var_name(&comp.facts, v),
                ));
            }
        }
        Ok(())
    }

    /// Records wait `w` with key `key`.
    fn add_wait(&mut self, key: u64, w: Wait) {
        for (i, (t, _)) in w.refs.iter().enumerate() {
            self.wait_cells.entry(t.cell()).or_default().push((key, i));
        }
        self.waits.insert(key, w);
    }

    /// Removes the wait with key `key`, if there is one.
    fn drop_wait(&mut self, key: u64) -> Option<Wait> {
        let w = self.waits.remove(&key)?;
        for (t, _) in &w.refs {
            if let Some(v) = self.wait_cells.get_mut(&t.cell()) {
                v.retain(|(k, _)| *k != key);
                if v.is_empty() {
                    self.wait_cells.remove(&t.cell());
                }
            }
        }
        Some(w)
    }

    /// A4: the op of frame `uid` (0 for a copied frame) of task `task`, in
    /// IR body `body` if the caller knows it, made the accesses `events`. An
    /// access that reaches the target of a reference of a waiting clause
    /// frame of the task (not the frame of the op) is a hit of that wait.
    pub fn wait_events(
        &mut self,
        task: usize,
        (uid, body): (u64, Option<u32>),
        events: &[HeapEvent],
    ) {
        self.faults.note(events);
        self.reentry_events(task, events);
        if self.waits.is_empty() {
            return;
        }
        // The unit (the facts) of the frame that made the accesses: of a
        // followed frame, or of the body of the op of a copied frame (plan
        // stage R0z Z2, fix 2: a clause in a copy of the frames of an outer
        // `multi` handler).
        let by = if uid != 0 {
            self.frames
                .get(&uid)
                .and_then(|f| self.comps.get(f.comp))
                .map(|c| c.unit)
        } else {
            body.and_then(|b| self.comps.iter().find(|c| c.body.0 == b).map(|c| c.unit))
        };
        let unit_of: HashMap<usize, usize> = self
            .waits
            .values()
            .filter_map(|w| self.comps.get(w.comp).map(|c| (w.comp, c.unit)))
            .collect();
        for e in events {
            let (cell, path, what) = match e {
                HeapEvent::Write(p, false) => (p.cell, Some(p.path.as_slice()), "a write"),
                HeapEvent::Take(p) => (p.cell, Some(p.path.as_slice()), "a move"),
                HeapEvent::Free(c) => (*c, None, "a free"),
                _ => continue,
            };
            let Some(ws) = self.wait_cells.get(&cell) else {
                continue;
            };
            for &(key, i) in ws {
                let Some(w) = self.waits.get_mut(&key) else {
                    continue;
                };
                if w.task != task || (uid != 0 && w.uid == uid) {
                    continue;
                }
                // A copy of a frame (A4 of copies): a write at or below the
                // target keeps the reference valid; a write strictly above
                // it, a move at or above it, and a free end it.
                let reached = w.refs.get(i).is_some_and(|(t, _)| {
                    if w.names.is_none() {
                        return t.reached_by(path);
                    }
                    match (t, path, what) {
                        (_, None, _) => true,
                        (Target::Elems(_), Some(p), _) => p.is_empty(),
                        (Target::Place(tp), Some(p), "a move") => tp.path.starts_with(p),
                        (Target::Place(tp), Some(p), _) => {
                            tp.path.len() > p.len() && tp.path.starts_with(p)
                        }
                    }
                });
                let own = by.is_some() && by == unit_of.get(&w.comp).copied();
                if reached {
                    match w.hits.iter_mut().find(|(j, _, _)| *j == i) {
                        Some(h) => h.2 |= own,
                        None => w.hits.push((i, what, own)),
                    }
                }
            }
        }
    }

    /// A4 of re-entries: the accesses `events` of task `task`. An access
    /// that ends the target of a reference of a [`Reentry`] of the task (a
    /// write strictly above the target, a move at or above it, a free) is a
    /// hit of that record.
    fn reentry_events(&mut self, task: usize, events: &[HeapEvent]) {
        if self.reentries.is_empty() {
            return;
        }
        for e in events {
            let (cell, path, what) = match e {
                HeapEvent::Write(p, false) => (p.cell, Some(p.path.as_slice()), "a write"),
                HeapEvent::Take(p) => (p.cell, Some(p.path.as_slice()), "a move"),
                HeapEvent::Free(c) => (*c, None, "a free"),
                _ => continue,
            };
            let Some(rs) = self.reentry_cells.get(&cell) else {
                continue;
            };
            for &(key, i) in rs {
                let Some(r) = self.reentries.get_mut(&key) else {
                    continue;
                };
                if r.task != task {
                    continue;
                }
                let reached = r.refs.get(i).is_some_and(|(t, _)| match (t, path, what) {
                    (_, None, _) => true,
                    (Target::Elems(_), Some(p), _) => p.is_empty(),
                    (Target::Place(tp), Some(p), "a move") => tp.path.starts_with(p),
                    (Target::Place(tp), Some(p), _) => {
                        tp.path.len() > p.len() && tp.path.starts_with(p)
                    }
                });
                // A write of the whole buffer of a `Vec` above an element
                // (stage R0k-c2 fix 1).
                let what = match (what, path) {
                    ("a write", Some(p)) if p.is_empty() && r.bufs.get(i) == Some(&true) => {
                        "a write of the buffer"
                    }
                    _ => what,
                };
                if reached && !r.hits.iter().any(|(j, _)| *j == i) {
                    r.hits.push((i, what));
                }
            }
        }
    }

    /// A4: the frame with wait key `key` (a frame, or a copy of a frame)
    /// continues after its `resume`. Each reference of the frame whose
    /// target the code above reached is inside a place that the `Resume`
    /// node lends or frees: a `lends_mut`, a `mutates_at` or a free of a
    /// place that overlaps a `points_into` place of a variable of its
    /// local.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn wait_end(&mut self, key: u64) -> Result<(), String> {
        // The waits of the frames below a handled body (plan stage R0z Z4
        // Part B) end with the wait of the frame of the handled body.
        for k in self.linked.remove(&key).unwrap_or_default() {
            self.wait_end(k)?;
        }
        let Some(w) = self.drop_wait(key) else {
            return Ok(());
        };
        let Some(comp) = self.comps.get(w.comp) else {
            return Ok(());
        };
        if let Some(names) = &w.names {
            let used: Vec<PlaceId> = w
                .nodes
                .iter()
                .flat_map(|n| comp.uses.get(n.index()).cloned().unwrap_or_default())
                .flat_map(|v| comp.points.get(&v).cloned().unwrap_or_default())
                .collect();
            // The `Copy` nodes and the `Ret` nodes after them (plan stage R0z
            // Z2, fix 1: the variable of the frame that waits is used at
            // `Ret`).
            let mut at: Vec<NodeId> = w.nodes.clone();
            for n in &w.nodes {
                at.extend(comp.succ.get(n.index()).into_iter().flatten().copied());
            }
            for &(i, what, own) in &w.hits {
                let ns = names.get(i).cloned().unwrap_or_default();
                if ns.is_empty() {
                    self.report.resume_unnamed += 1;
                    continue;
                }
                self.report.resume += 1;
                let ok = ns
                    .iter()
                    .any(|&q| used.iter().any(|&m| comp.overlaps(q, m)));
                // Plan stage R0z Z2, fix 1: a change of an `rc` object that
                // code of the component made (a clause of a handler of the
                // component, or the code after the run node) must make a
                // variable that points there invalid at a `Copy` node, or at
                // a `Ret` node after it (the frame that waits at its first
                // `resume`): the facts see the change.
                let group = ns.iter().any(|&q| comp.in_group(q));
                if ok && own && group {
                    let invalid = self
                        .copy_invalid
                        .entry(w.comp)
                        .or_insert_with(|| copy_invalid(&comp.facts));
                    let made = at.iter().any(|&n| {
                        comp.uses.get(n.index()).into_iter().flatten().any(|v| {
                            invalid.contains(&(*v, n))
                                && comp.points.get(v).is_some_and(|ps| {
                                    ps.iter().any(|&m| ns.iter().any(|&q| comp.overlaps(q, m)))
                                })
                        })
                    });
                    if !made {
                        let shown: Vec<String> = ns
                            .iter()
                            .map(|&q| comp.facts.place(q).display.clone())
                            .collect();
                        let nodes: Vec<String> =
                            w.nodes.iter().map(|&n| comp.node_text(n)).collect();
                        return Err(format!(
                            "summary oracle (A4): in `{}` at {}, a frame that the run node runs goes on after a `multi` `resume`, and code of `{}` made {what} of `{}` before, which a reference of the frame points into; no variable that points there is invalid at the `Copy` node or at the `Ret` node after it",
                            comp.facts.name,
                            nodes.join(", "),
                            comp.facts.name,
                            shown.join("` or `"),
                        ));
                    }
                }
                if !ok {
                    let shown: Vec<String> = ns
                        .iter()
                        .map(|&q| comp.facts.place(q).display.clone())
                        .collect();
                    let nodes: Vec<String> = w.nodes.iter().map(|&n| comp.node_text(n)).collect();
                    return Err(format!(
                        "summary oracle (A4): in `{}` at {}, a copy of a frame that the run node runs goes on after a `multi` `resume`, and the code before made {what} of `{}`, which a reference of the copy points into; the `Copy` node uses no variable that points there",
                        comp.facts.name,
                        nodes.join(", "),
                        shown.join("` or `"),
                    ));
                }
            }
            return Ok(());
        }
        let cover: Vec<PlaceId> = w
            .nodes
            .iter()
            .flat_map(|n| {
                let i = n.index();
                let c = comp.changes.get(i).map_or(&[][..], Vec::as_slice);
                let f = comp.frees.get(i).map_or(&[][..], Vec::as_slice);
                c.iter().chain(f).copied()
            })
            .collect();
        for &(i, what, _) in &w.hits {
            let Some((_, l)) = w.refs.get(i) else {
                continue;
            };
            let vars = comp.of_local.get(l).cloned().unwrap_or_default();
            let mut points: Vec<PlaceId> = vars
                .iter()
                .flat_map(|v| comp.points.get(v).cloned().unwrap_or_default())
                .collect();
            points.sort();
            points.dedup();
            if points.is_empty() {
                self.report.resume_unnamed += 1;
                continue;
            }
            self.report.resume += 1;
            let ok = points.iter().any(|&q| {
                comp.of_caller(q) || cover.iter().any(|&m| comp.below(q, m) || comp.below(m, q))
            });
            if !ok {
                let name = comp
                    .s_of
                    .get(l)
                    .map_or_else(|| format!("{l:?}"), |v| var_name(&comp.facts, *v));
                let shown: Vec<String> = points
                    .iter()
                    .map(|&q| comp.facts.place(q).display.clone())
                    .collect();
                let nodes: Vec<String> = w.nodes.iter().map(|&n| comp.node_text(n)).collect();
                return Err(format!(
                    "summary oracle (A4): in `{}` at {}, the clause waits at its `resume`, and the rest of the handled body makes {what} of the target of `{name}` (in `{}`); the `resume` node has no `lends_mut` or `releases_at` that covers it",
                    comp.facts.name,
                    nodes.join(", "),
                    shown.join("`, `"),
                ));
            }
        }
        Ok(())
    }

    /// A4: the frame with wait key `key` goes into a copy of a `multi`
    /// continuation, and `map` gives the new cell of each copied cell. The
    /// copy waits too, with the hits of the frame so far. Returns the key of
    /// the copy, or 0 if the frame does not wait.
    pub fn copy_wait(&mut self, key: u64, map: &std::collections::BTreeMap<CellId, CellId>) -> u64 {
        let Some(w) = self.waits.get(&key) else {
            return 0;
        };
        let mut c = w.clone();
        c.uid = 0;
        for (t, _) in &mut c.refs {
            match t {
                Target::Place(p) => {
                    if let Some(&n) = map.get(&p.cell) {
                        p.cell = n;
                    }
                }
                Target::Elems(b) => {
                    if let Some(&n) = map.get(b) {
                        *b = n;
                    }
                }
            }
        }
        self.copy_keys += 1;
        let k = self.copy_keys;
        self.add_wait(k, c);
        k
    }

    /// The next op of frame `uid` is at location (`block`, `stmt`) of a body
    /// with `n_stmts` statements in the block. Returns the nodes of the
    /// location when the location changed, or a failure of trace
    /// conformance.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn step(&mut self, uid: u64, block: u32, stmt: u32, task: usize) -> Result<bool, String> {
        let Some(fr) = self.frames.get_mut(&uid) else {
            return Ok(false);
        };
        self.last = Some(uid);
        self.light_last = None;
        let Some(comp) = self.comps.get(fr.comp) else {
            return Ok(false);
        };
        let n_stmts = self
            .input
            .built
            .program
            .bodies
            .get(comp.body.index())
            .and_then(|b| b.blocks.get(block as usize))
            .map_or(0, |b| u32_of(b.stmts.len()));
        let at = if stmt >= n_stmts { TERM } else { stmt };
        let to = (block, at);
        if fr.at == Some(to) {
            return Ok(false);
        }
        // The site of a clause frame changes at the resume event, not here
        // ([`Self::clause_resumed`], issue #96).
        self.report.steps += 1;
        let next = comp.reach(&fr.cur, fr.at, to);
        if next.is_empty() {
            let from: Vec<String> = fr.cur.iter().map(|&n| comp.node_text(n)).collect();
            let want: Vec<String> = comp
                .at_loc
                .get(&to)
                .map(|ns| ns.iter().map(|&n| comp.node_text(n)).collect())
                .unwrap_or_default();
            return Err(format!(
                "trace conformance: in `{}`, the run goes from {} to bb{block} {} ({}), and no `cfg_edge` path of the facts goes there",
                comp.facts.name,
                from.join(", "),
                if at == TERM { "terminator".to_string() } else { format!("statement {at}") },
                if want.is_empty() { "no node".to_string() } else { want.join(", ") },
            ));
        }
        let left = comp.left(&fr.cur, fr.at, to, &next);
        let ci = fr.comp;
        self.faults.moved(uid, ci, &comp.group(&next));
        fr.cur = next;
        fr.at = Some(to);
        self.check_joined(uid, ci, &left, task)?;
        Ok(true)
    }

    /// C1 at the entry of the current nodes of frame `uid`, whose slots are
    /// `slots` and whose code is `code`.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn check_uses(
        &mut self,
        uid: u64,
        code: &Code,
        slots: &[Option<CellId>],
        heap: &Heap,
    ) -> Result<(), String> {
        let Some(fr) = self.cursor(uid) else {
            return Ok(());
        };
        let Some(comp) = self.comps.get(fr.comp) else {
            return Ok(());
        };
        let group = comp.group(&fr.cur);
        let mut used: Vec<VarId> = Vec::new();
        for n in &group {
            used.extend(comp.uses.get(n.index()).map_or(&[][..], Vec::as_slice));
        }
        used.sort();
        used.dedup();
        // The references of each used local and part, with the variables
        // whose places cover them.
        let mut todo: Vec<(String, Vec<VarId>, Vec<Target>)> = Vec::new();
        let mut parts_done: HashSet<usize> = HashSet::new();
        for &v in &used {
            match comp.roles.get(&v) {
                Some(VarRole::Local(l)) => {
                    if !holds_refs(&self.input.built, comp.body, *l) {
                        continue;
                    }
                    let Some(val) = local_value(code, slots, heap, *l) else {
                        continue;
                    };
                    let skip: Vec<Vec<weft_sema::analysis::PathStep>> = comp
                        .parts
                        .iter()
                        .filter(|p| p.key.1 == *l)
                        .map(|p| p.steps.clone())
                        .collect();
                    let mut refs = Vec::new();
                    refs_of(heap, val, &mut Vec::new(), &skip, true, 0, &mut refs);
                    if !refs.is_empty() {
                        todo.push((var_name(&comp.facts, v), vec![v], refs));
                    }
                }
                Some(VarRole::Part(i)) => {
                    if !parts_done.insert(*i) {
                        continue;
                    }
                    let Some(p) = comp.parts.get(*i) else {
                        continue;
                    };
                    let Some(val) = local_value(code, slots, heap, p.key.1) else {
                        continue;
                    };
                    let Some(val) = part_value(val, &p.steps) else {
                        continue;
                    };
                    let mut refs = Vec::new();
                    refs_of(heap, val, &mut Vec::new(), &p.deeper, true, 0, &mut refs);
                    let vars: Vec<VarId> = p
                        .vars
                        .iter()
                        .copied()
                        .filter(|x| used.contains(x))
                        .collect();
                    if !refs.is_empty() {
                        todo.push((var_name(&comp.facts, v), vars, refs));
                    }
                }
                None => {}
            }
        }
        for (name, vars, refs) in todo {
            for t in refs {
                self.report.checks += 1;
                let Some((names, _)) = self.name(uid, code, slots, heap, &t) else {
                    self.report.unnamed += 1;
                    continue;
                };
                let Some(comp) = self.comps.get(fr.comp) else {
                    return Ok(());
                };
                let ok = names.iter().any(|&q| {
                    vars.iter().any(|v| {
                        comp.points.get(v).is_some_and(|ps| {
                            ps.iter()
                                .any(|&d| comp.target_inside(q, d) || comp.of_caller(d))
                        })
                    })
                });
                if !ok {
                    let shown: Vec<String> = names
                        .iter()
                        .map(|&q| comp.facts.place(q).display.clone())
                        .collect();
                    let have: Vec<String> = vars
                        .iter()
                        .flat_map(|v| comp.points.get(v).cloned().unwrap_or_default())
                        .map(|d| comp.facts.place(d).display.clone())
                        .collect();
                    let nodes: Vec<String> = group.iter().map(|&n| comp.node_text(n)).collect();
                    return Err(format!(
                        "fact oracle (C1): in `{}` at {}, `{name}` holds a reference to `{}`, and no `points_into` place of the variable covers it (it has {})",
                        comp.facts.name,
                        nodes.join(", "),
                        shown.join("` or `"),
                        if have.is_empty() { "none".to_string() } else { format!("`{}`", have.join("`, `")) },
                    ));
                }
            }
        }
        Ok(())
    }

    /// C4: the op of frame `uid` ends the cell of local `l`.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn check_end(&mut self, uid: u64, l: LocalId) -> Result<(), String> {
        let Some(fr) = self.frames.get(&uid) else {
            return Ok(());
        };
        let Some(comp) = self.comps.get(fr.comp) else {
            return Ok(());
        };
        let Some(&root) = comp.local_roots.get(&l) else {
            return Ok(());
        };
        self.report.checks += 1;
        let group = comp.group(&fr.cur);
        let ok = group.iter().any(|n| {
            comp.frees
                .get(n.index())
                .is_some_and(|ms| ms.iter().any(|&m| comp.below(root, m)))
        });
        if ok {
            return Ok(());
        }
        let nodes: Vec<String> = group.iter().map(|&n| comp.node_text(n)).collect();
        Err(format!(
            "fact oracle (C4): in `{}` at {}, the cell of `{}` ends, and no `frees_at` of the node covers it",
            comp.facts.name,
            nodes.join(", "),
            comp.facts.place(root).display,
        ))
    }

    /// D4: an abort unwinds frame `uid`. If `live`, the frame holds a live
    /// linear value, and a node of the frame has `may_abort`.
    ///
    /// A frame that waits at a `handle` or at a `resume` checks with the
    /// nodes of the frame that unwound before it, if that frame is of the
    /// same component: the abort comes from a node of the handled body or
    /// of a clause, whose nodes are in the facts of this frame (plan stage
    /// F14). Else the check is not made (`abort_skipped`).
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn check_abort(&mut self, uid: u64, live: bool) -> Result<(), String> {
        let Some((ci, own)) = self
            .frames
            .get(&uid)
            .and_then(|fr| Some((fr.comp, self.comps.get(fr.comp)?.group(&fr.cur))))
        else {
            self.unwound = None;
            return Ok(());
        };
        let Some(comp) = self.comps.get(ci) else {
            self.unwound = None;
            return Ok(());
        };
        let waits = comp.waits(&own);
        let group = if waits {
            match &self.unwound {
                Some((u, g)) if *u == comp.unit => g.clone(),
                _ => {
                    if live {
                        self.report.abort_skipped += 1;
                    }
                    self.unwound = None;
                    return Ok(());
                }
            }
        } else {
            own
        };
        let down = self.passed_down(uid, waits, &group);
        self.unwound = down;
        if !live {
            return Ok(());
        }
        let Some(comp) = self.comps.get(ci) else {
            return Ok(());
        };
        self.report.checks += 1;
        if group
            .iter()
            .any(|n| comp.may_abort.get(n.index()).copied().unwrap_or(false))
        {
            return Ok(());
        }
        let nodes: Vec<String> = group.iter().map(|&n| comp.node_text(n)).collect();
        Err(format!(
            "fact oracle (D4): in `{}` at {}, an abort unwinds the frame with a live linear value, and the node has no `may_abort`",
            comp.facts.name,
            nodes.join(", "),
        ))
    }

    /// C5 and D1: the accesses `events` of an op of frame `uid`. `moves` is
    /// false for an op whose take is not a move of the program (a drop, a
    /// native function): the take is a write.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn check_events(
        &mut self,
        uid: u64,
        code: &Code,
        slots: &[Option<CellId>],
        heap: &Heap,
        events: &[HeapEvent],
        moves: bool,
    ) -> Result<(), String> {
        let Some(fr) = self.cursor(uid) else {
            return Ok(());
        };
        let group = match self.comps.get(fr.comp) {
            Some(c) => c.group(&fr.cur),
            None => return Ok(()),
        };
        // The captured cell of each capture of a frame of a closure body.
        let cap_cells: Vec<(CellId, u32)> = self
            .frames
            .get(&uid)
            .map(|f| {
                f.anchors
                    .iter()
                    .filter(|a| a.param.is_none() && a.place.path.is_empty())
                    .filter_map(|a| match a.proj.as_slice() {
                        [Proj::Field(k)] => Some((a.place.cell, k.0)),
                        _ => None,
                    })
                    .collect()
            })
            .unwrap_or_default();
        for e in events {
            let (place, kind) = match e {
                HeapEvent::Read(p) => (p, "read"),
                HeapEvent::Write(_, true) | HeapEvent::Free(_) | HeapEvent::Freed(_) => continue,
                HeapEvent::Write(p, false) => (p, "write"),
                HeapEvent::Take(p) => (p, if moves { "move" } else { "write" }),
                HeapEvent::Deref(p) => {
                    self.check_holder(uid, code, slots, heap, &group, p)?;
                    continue;
                }
            };
            // A cell that the op freed (the old buffer of a `Vec` that the
            // memory oracle moves): the write of its owner is the change. A
            // read of a cell that an earlier op freed is for C6 (below).
            if heap
                .slot(place.cell)
                .is_ok_and(|x| x.kind == crate::heap::SlotKind::Free)
            {
                continue;
            }
            // A whole write of a local that is not a local of the program (a
            // temporary, `_0`) rebinds its variable: the facts give no
            // `mutates_at` (`docs/ir.md` 6.4, `Assign`). No reference
            // points into such a value when it gets a new one.
            if let (HeapEvent::Write(p, _), Some(comp)) = (e, self.comps.get(fr.comp)) {
                let whole = p.path.is_empty();
                let source = cell_local(code, slots, p.cell).is_some_and(|l| {
                    self.input
                        .built
                        .program
                        .bodies
                        .get(comp.body.index())
                        .and_then(|b| b.locals.get(l.index()))
                        .is_some_and(|d| {
                            matches!(
                                d.kind,
                                weft_ir::LocalKind::User | weft_ir::LocalKind::Param(_)
                            )
                        })
                });
                if whole && cell_local(code, slots, p.cell).is_some() && !source {
                    continue;
                }
            }
            // `Return` gives the value of `_0` to the frame of the caller:
            // the read is the end of the frame value, which no place of
            // the facts can name (`docs/ir.md` 6.9).
            if let (Some(comp), Some((b, TERM))) = (self.comps.get(fr.comp), fr.at) {
                if comp.returns.contains(&b)
                    && cell_local(code, slots, place.cell) == Some(comp.ret)
                {
                    continue;
                }
            }
            self.report.checks += 1;
            let Some((names, ty)) =
                self.name(uid, code, slots, heap, &Target::Place(place.clone()))
            else {
                self.report.unnamed += 1;
                continue;
            };
            // An array is in place: the machine keeps its elements in a
            // buffer cell, and the read of the handle of that buffer reads
            // no place of the facts.
            if kind == "read" && self.is_array(fr.comp, ty) {
                continue;
            }
            // A move of plain data is a copy: the facts give no `moved_at`
            // (`docs/ir.md` 6.4, operands).
            if kind == "move" && !self.not_copy(fr.comp, ty) {
                continue;
            }
            let Some(comp) = self.comps.get(fr.comp) else {
                return Ok(());
            };
            let at = |rel: &Vec<Vec<PlaceId>>| -> Vec<PlaceId> {
                group
                    .iter()
                    .flat_map(|n| rel.get(n.index()).cloned().unwrap_or_default())
                    .collect()
            };
            let ok = match kind {
                "read" => {
                    let rs = at(&comp.reads);
                    names.iter().any(|&q| {
                        rs.iter()
                            .any(|&m| comp.below(q, m) || comp.below(m, q) || comp.can_be(m, q))
                    })
                }
                "write" => {
                    let cs = at(&comp.changes);
                    names
                        .iter()
                        .any(|&q| cs.iter().any(|&m| comp.below(q, m) || comp.can_be(m, q)))
                }
                _ => {
                    // A move of a whole `ByMove` capture moves its `E`
                    // variable.
                    let cap = cap_cells
                        .iter()
                        .find(|(c, _)| *c == place.cell && place.path.is_empty())
                        .and_then(|(_, k)| comp.e_of.get(k));
                    let cap_moved = cap.is_some_and(|v| {
                        group
                            .iter()
                            .any(|n| comp.moved.get(n.index()).is_some_and(|vs| vs.contains(v)))
                    });
                    let whole =
                        cap_moved || names.iter().any(|&q| comp.facts.place(q).steps.is_empty());
                    let local = cell_local(code, slots, place.cell);
                    let var_moved = local.and_then(|l| comp.s_of.get(&l)).is_some_and(|v| {
                        group
                            .iter()
                            .any(|n| comp.moved.get(n.index()).is_some_and(|vs| vs.contains(v)))
                    });
                    let part_ok = whole || {
                        let ms = at(&comp.moved_part);
                        names
                            .iter()
                            .any(|&q| ms.iter().any(|&m| comp.below(q, m) || comp.below(m, q)))
                    };
                    // A move out of a place that no local owns (a cell of
                    // a `Box`) has its part only.
                    (var_moved || local.is_none()) && part_ok
                }
            };
            if !ok {
                let shown: Vec<String> = names
                    .iter()
                    .map(|&q| comp.facts.place(q).display.clone())
                    .collect();
                let nodes: Vec<String> = group.iter().map(|&n| comp.node_text(n)).collect();
                let (code_id, rel) = match kind {
                    "read" => ("C5", "`reads_at`"),
                    "write" => ("C5", "`mutates_at` or `lends_mut`"),
                    _ => ("D1", "`moved_at` (and `moved_part`)"),
                };
                return Err(format!(
                    "fact oracle ({code_id}): in `{}` at {}, the run makes a {kind} of `{}`, and the node has no {rel} that covers it",
                    comp.facts.name,
                    nodes.join(", "),
                    shown.join("` or `"),
                ));
            }
        }
        Ok(())
    }

    /// A3 (summary cover): the accesses `events` of an op of a callee of
    /// frame `uid`, which waits at a run node, whose slots are `slots` and
    /// whose code is `code`. Each change and each read of a place that the
    /// frame can name is in the facts of its run node.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    pub fn check_summary(
        &mut self,
        uid: u64,
        code: &Code,
        slots: &[Option<CellId>],
        heap: &Heap,
        events: &[HeapEvent],
    ) -> Result<(), String> {
        let Some(fr) = self.cursor(uid) else {
            self.above = None;
            return Ok(());
        };
        let (unit, mut group) = match self.comps.get(fr.comp) {
            Some(c) => (c.unit, c.group(&fr.cur)),
            None => return Ok(()),
        };
        // A frame that waits at a `handle`: the frame above it is its handled
        // body or a clause of the handler. A clause frame that waits at a
        // `resume`: the frame above it is the rest of the handled body. The
        // nodes of that frame are in the facts of this frame (plan stage
        // F14). It checks with their nodes.
        let waits = self.comps.get(fr.comp).is_some_and(|c| c.waits(&group));
        if waits {
            match &self.above {
                Some((u, g)) if *u == unit => group.clone_from(g),
                _ => {
                    self.report.summary_skipped += 1;
                    self.above = None;
                    return Ok(());
                }
            }
        }
        self.above = self.passed_down(uid, waits, &group);
        for e in events {
            let (place, kind) = match e {
                HeapEvent::Read(p) => (p, "read"),
                HeapEvent::Write(_, true)
                | HeapEvent::Deref(_)
                | HeapEvent::Free(_)
                | HeapEvent::Freed(_) => continue,
                HeapEvent::Write(p, false) | HeapEvent::Take(p) => (p, "write"),
            };
            // A cell that the op freed: the write of its owner is the
            // change.
            if heap
                .slot(place.cell)
                .is_ok_and(|x| x.kind == crate::heap::SlotKind::Free)
            {
                continue;
            }
            let Some((names, ty)) =
                self.name(uid, code, slots, heap, &Target::Place(place.clone()))
            else {
                self.report.summary_unnamed += 1;
                continue;
            };
            if kind == "read" && self.is_array(fr.comp, ty) {
                continue;
            }
            let Some(comp) = self.comps.get(fr.comp) else {
                return Ok(());
            };
            // A clause frame that waits at a `resume` checks with the nodes
            // of the frame above it, in the terms of the site. A place below
            // a parameter of the clause is in the terms of the clause: the
            // facts map it at the node that runs the clause, with the
            // places of the arguments (plan stages F14, F15), and the oracle
            // does not know them there. Such a name does not count.
            let names: Vec<PlaceId> = if waits && comp.clause {
                names.into_iter().filter(|&q| !comp.in_params(q)).collect()
            } else {
                names
            };
            if names.is_empty() {
                self.report.summary_unnamed += 1;
                continue;
            }
            self.report.summary += 1;
            let at = |rel: &Vec<Vec<PlaceId>>| -> Vec<PlaceId> {
                group
                    .iter()
                    .flat_map(|n| rel.get(n.index()).cloned().unwrap_or_default())
                    .collect()
            };
            let ok = if kind == "read" {
                let rs = at(&comp.reads);
                names.iter().any(|&q| {
                    rs.iter()
                        .any(|&m| comp.below(q, m) || comp.below(m, q) || comp.can_be(m, q))
                })
            } else {
                let cs = at(&comp.changes);
                // The run node moved the value of the local into the callee
                // (a frame that waits at a `handle` keeps the cell of a
                // local that its handled body moved, plan stage F14): the
                // callee owns the value.
                let moved = cell_local(code, slots, place.cell)
                    .and_then(|l| comp.s_of.get(&l).copied())
                    .or_else(|| self.captured_var(uid, place.cell))
                    .is_some_and(|v| {
                        group
                            .iter()
                            .any(|n| comp.moved.get(n.index()).is_some_and(|vs| vs.contains(&v)))
                    });
                moved
                    || comp.takes_part(&group, e, &names)
                    || names
                        .iter()
                        .any(|&q| cs.iter().any(|&m| comp.below(q, m) || comp.can_be(m, q)))
            };
            if !ok {
                let shown: Vec<String> = names
                    .iter()
                    .map(|&q| comp.facts.place(q).display.clone())
                    .collect();
                let nodes: Vec<String> = group.iter().map(|&n| comp.node_text(n)).collect();
                let rel = if kind == "read" {
                    "`reads_at`"
                } else {
                    "`mutates_at` or `lends_mut`"
                };
                return Err(format!(
                    "summary oracle (A3): in `{}` at {}, a callee makes a {kind} of `{}`, and the run node has no {rel} that covers it",
                    comp.facts.name,
                    nodes.join(", "),
                    shown.join("` or `"),
                ));
            }
        }
        for e in events {
            if let HeapEvent::Write(place, _) = e {
                self.check_put(uid, code, slots, heap, place)?;
            }
        }
        Ok(())
    }

    /// A3 for the parts `puts` and `put_fns`: a callee writes a value with
    /// references (or a closure with references in its environment) into
    /// `place` of the frame `uid`, which waits at a run node. Each reference
    /// that the frame can name is inside a `points_into` place of a variable
    /// that holds `place`: a variable of the local that owns it, or a
    /// version of the heap slot that overlaps it.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    fn check_put(
        &mut self,
        uid: u64,
        code: &Code,
        slots: &[Option<CellId>],
        heap: &Heap,
        place: &Place,
    ) -> Result<(), String> {
        let Some(fr) = self.frames.get(&uid) else {
            return Ok(());
        };
        let comp_ix = fr.comp;
        let cur = fr.cur.clone();
        let Ok(v) = heap.peek(place) else {
            return Ok(());
        };
        let mut targets = Vec::new();
        let mut cells = 0;
        put_targets(heap, v, 0, &mut targets, &mut cells);
        self.report.summary_unnamed += cells;
        if targets.is_empty() {
            return Ok(());
        }
        let Some((dest, _)) = self.name(uid, code, slots, heap, &Target::Place(place.clone()))
        else {
            self.report.summary_unnamed += 1;
            return Ok(());
        };
        let Some(comp) = self.comps.get(comp_ix) else {
            return Ok(());
        };
        // The variables that hold the place.
        let mut vars: Vec<VarId> = Vec::new();
        let mut other = false;
        for &q in &dest {
            match comp.roots.path_of(&comp.facts, q) {
                Some((k, _)) if k.0 == comp.body => {
                    vars.extend(comp.of_local.get(&k.1).into_iter().flatten().copied());
                }
                Some(_) => other = true,
                None => {
                    for (key, vs) in &comp.slots {
                        if comp.below(q, *key) || comp.below(*key, q) {
                            vars.extend(vs.iter().copied());
                        }
                    }
                }
            }
        }
        if vars.is_empty() {
            // A place of another body of the component (a variable of the
            // maker of a closure), or a place with no holder: not checked.
            if other || !dest.is_empty() {
                self.report.summary_unnamed += 1;
            }
            return Ok(());
        }
        if let Some(comp) = self.comps.get(comp_ix) {
            comp.add_vars_behind(&mut vars);
        }
        for t in targets {
            let Some((names, _)) = self.name(uid, code, slots, heap, &t) else {
                self.report.summary_unnamed += 1;
                continue;
            };
            self.report.summary += 1;
            let Some(comp) = self.comps.get(comp_ix) else {
                return Ok(());
            };
            // A closure that captures a local by reference points into the
            // cell root of the local in the facts (`docs/ir.md` 6.5): the run
            // gives the place of the local.
            let cell_of = |q: PlaceId| -> Option<weft_facts::RootId> {
                let root = comp.facts.places.get(q.index())?.root;
                comp.roots.cell_roots().find_map(|(k, c)| {
                    let local = comp.local_roots.get(&k.1)?;
                    (k.0 == comp.body && comp.facts.place(*local).root == root)
                        .then(|| comp.facts.place(c).root)
                })
            };
            // A reference that was behind a parameter at the entry: what the
            // references behind the parameter point into has one root (`Held`),
            // also for a place that has such a reference itself (`c: &Vec<&Vec<&u64>>`
            // with a callee that does `c[0].push(b)`: the old elements). It
            // needs no version of the heap slot (hole hunt round 35). `Param` is
            // the place that the references in a by-value parameter point into.
            let role = |q: PlaceId| comp.roots.role(comp.facts.places.get(q.index())?.root);
            let entry = |q: PlaceId| {
                let Some(alpha::Role::Held(b, i)) = role(q) else {
                    return false;
                };
                dest.iter().any(|&d| match role(d) {
                    Some(alpha::Role::Param(b2, i2) | alpha::Role::Held(b2, i2)) => {
                        (b, i) == (b2, i2)
                    }
                    _ => false,
                })
            };
            let ok = names.iter().any(|&q| {
                if entry(q) {
                    return true;
                }
                let cell = cell_of(q);
                vars.iter().any(|v| {
                    comp.points.get(v).is_some_and(|ps| {
                        ps.iter().any(|&d| {
                            comp.ref_inside(q, d)
                                || cell.is_some_and(|c| comp.facts.place(d).root == c)
                        })
                    })
                })
            });
            if !ok {
                let shown = |ps: &[PlaceId]| -> String {
                    ps.iter()
                        .map(|&q| comp.facts.place(q).display.clone())
                        .collect::<Vec<_>>()
                        .join("` or `")
                };
                let group = comp.group(&cur);
                let nodes: Vec<String> = group.iter().map(|&n| comp.node_text(n)).collect();
                return Err(format!(
                    "summary oracle (A3): in `{}` at {}, a callee puts a reference to `{}` into `{}`, and no `points_into` place of a variable that holds it covers it",
                    comp.facts.name,
                    nodes.join(", "),
                    shown(&names),
                    shown(&dest),
                ));
            }
        }
        Ok(())
    }

    /// C2 (holder cover): the run follows the reference at place `p` of
    /// frame `uid` at the nodes `group`. If a local of the frame holds `p`,
    /// a variable of that local is used at the node.
    ///
    /// # Errors
    ///
    /// The message of a failure.
    fn check_holder(
        &mut self,
        uid: u64,
        code: &Code,
        slots: &[Option<CellId>],
        heap: &Heap,
        group: &[NodeId],
        p: &Place,
    ) -> Result<(), String> {
        let Some(fr) = self.frames.get(&uid) else {
            return Ok(());
        };
        let found = locate(
            code,
            slots,
            heap,
            (&fr.anchors, &fr.retired),
            p.cell,
            &p.path,
        );
        let locals: Vec<LocalId> = found
            .iter()
            .filter_map(|(b, _)| match b {
                Base::Local(l) => Some(*l),
                Base::Anchor(_) => None,
            })
            .collect();
        let Some(comp) = self.comps.get(fr.comp) else {
            return Ok(());
        };
        if locals.is_empty() {
            return Ok(());
        }
        self.report.checks += 1;
        let ok = locals.iter().any(|l| {
            let vars = comp.of_local.get(l).map_or(&[][..], Vec::as_slice);
            group.iter().any(|n| {
                comp.uses
                    .get(n.index())
                    .is_some_and(|us| us.iter().any(|u| vars.contains(u)))
            })
        });
        if ok {
            return Ok(());
        }
        let names: Vec<String> = locals
            .iter()
            .filter_map(|l| comp.s_of.get(l))
            .map(|&v| var_name(&comp.facts, v))
            .collect();
        let nodes: Vec<String> = group.iter().map(|&n| comp.node_text(n)).collect();
        Err(format!(
            "fact oracle (C2): in `{}` at {}, the run follows a reference that `{}` holds, and the node uses no variable of it",
            comp.facts.name,
            nodes.join(", "),
            names.join("` or `"),
        ))
    }

    /// The variable of the site whose cell `cell` frame `uid` of a handled
    /// body, a clause or a scope body captures.
    fn captured_var(&self, uid: u64, cell: CellId) -> Option<VarId> {
        let fr = self.frames.get(&uid)?;
        let comp = self.comps.get(fr.comp)?;
        let a = fr
            .anchors
            .iter()
            .find(|a| a.param.is_none() && a.proj.is_empty() && a.place == Place::root(cell))?;
        let (b, l) = alpha::owner_local(&self.input.built.program, comp.body, a.local).ok()?;
        comp.s_any.get(&(b.0, l)).copied()
    }

    /// The fact places of the concrete target `t` in frame `uid`, with the
    /// IR type of the place, or `None` if no IR place of the frame reaches
    /// it. Each IR place that reaches it gives its places.
    fn name(
        &mut self,
        uid: u64,
        code: &Code,
        slots: &[Option<CellId>],
        heap: &Heap,
        t: &Target,
    ) -> Option<(Vec<PlaceId>, Option<weft_ir::TyId>)> {
        let fr = self.frames.get(&uid)?;
        let (cell, path, elems) = match t {
            Target::Place(p) => (p.cell, p.path.clone(), false),
            Target::Elems(b) => (*b, Vec::new(), true),
        };
        let found = locate(code, slots, heap, (&fr.anchors, &fr.retired), cell, &path);
        let ci = fr.comp;
        let mut bases = Vec::new();
        for (base, mut proj) in found {
            if elems {
                proj.push(Proj::Elems);
            }
            let (local, param, mut full) = match base {
                Base::Local(l) => (l, None, Vec::new()),
                Base::Anchor(i) => {
                    let Some(a) = fr.anchors.get(i) else {
                        continue;
                    };
                    (a.local, a.param, a.proj.clone())
                }
            };
            full.extend(proj);
            bases.push((weft_ir::Place { local, proj: full }, param));
        }
        let input = Rc::clone(&self.input);
        let p = &input.built.program;
        let comp_body = self.comps.get(ci)?.body;
        let mut out: Vec<PlaceId> = Vec::new();
        let mut ty = None;
        for (place, param) in bases {
            let key = (ci, place.clone(), param);
            if let Some((ps, t)) = self.names.get(&key) {
                out.extend(ps.iter().copied());
                ty = ty.or(*t);
                continue;
            }
            let Some(comp) = self.comps.get_mut(ci) else {
                continue;
            };
            // A place through a `ByRef` capture of a closure body is the
            // place of the captured variable in the maker (second review of
            // the ABC preview, 5): the facts of the instantiated body name
            // the variable itself.
            let (body, place, param) = match param {
                None => through_env(p, comp_body, place),
                Some(i) => (comp_body, place, Some(i)),
            };
            let name_of = p
                .bodies
                .get(body.index())
                .and_then(|b| b.locals.get(place.local.index()))
                .map_or_else(String::new, |d| alpha::local_text(&comp.tys, d));
            // A local of the maker that holds a reference (a capture of a
            // reference, `through_env`): its target is a place that the
            // variable of the local points into (gap FO-G1 of the third
            // review of the ABC preview).
            let held: Option<Vec<PlaceId>> = match (param, place.proj.first()) {
                (None, Some(Proj::Deref(DerefKind::Ref))) => comp
                    .s_any
                    .get(&(body.0, place.local))
                    .and_then(|v| comp.points.get(v))
                    .filter(|ps| !ps.is_empty())
                    .cloned(),
                _ => None,
            };
            let mut derefs = 0u32;
            let mut pointees = |facts: &mut FnFacts,
                                roots: &mut Roots,
                                _: PlaceId,
                                _: Option<(weft_ir::AdtId, u32)>|
             -> Result<Vec<PlaceId>, alpha::AlphaError> {
                let Some(i) = param else {
                    derefs += 1;
                    return match (&held, derefs) {
                        (Some(ps), 1) => Ok(ps.clone()),
                        _ => Err(alpha::AlphaError::Later(
                            "a reference that is not a parameter",
                        )),
                    };
                };
                derefs += 1;
                Ok(vec![if derefs == 1 {
                    roots.param(facts, body, i, &name_of)
                } else {
                    roots.held(facts, body, i, &name_of)
                }])
            };
            let Ok(al) = alpha::alpha_with(
                p,
                &mut comp.tys,
                &mut comp.facts,
                &mut comp.roots,
                body,
                &place,
                &mut pointees,
            ) else {
                continue;
            };
            let t = alpha::place_ty(p, &mut comp.tys, body, &place);
            ty = ty.or(t);
            out.extend(al.places.iter().copied());
            self.names.insert(key, (al.places, t));
        }
        out.sort();
        out.dedup();
        (!out.is_empty()).then_some((out, ty))
    }
}

impl FactOracle {
    /// True if `ty` is a type of component `ci` that is not plain data, or
    /// is not known.
    fn not_copy(&self, ci: usize, ty: Option<weft_ir::TyId>) -> bool {
        match (self.comps.get(ci), ty) {
            (Some(c), Some(t)) => c.tys.not_copy(t),
            _ => true,
        }
    }

    /// True if `ty` is an array type of the types of component `ci`.
    fn is_array(&self, ci: usize, ty: Option<weft_ir::TyId>) -> bool {
        let Some(comp) = self.comps.get(ci) else {
            return false;
        };
        ty.and_then(|t| comp.tys.try_get(t))
            .is_some_and(|t| matches!(t, weft_ir::Ty::Array(..)))
    }
}

/// True if the props of local `l` of body `body` say that its value can
/// hold a reference.
fn holds_refs(built: &Built, body: BodyId, l: LocalId) -> bool {
    built
        .program
        .bodies
        .get(body.index())
        .and_then(|b| b.locals.get(l.index()))
        .is_none_or(|d| d.props.holds_refs)
}

/// The steps `steps` with each side of a split as the element step: the
/// concrete place of a slice names its elements, not the side of a split
/// (the coarse embedding of the proof link, `proofs/link/README.md`).
fn coarse(steps: &[weft_facts::Step]) -> Vec<weft_facts::Step> {
    steps
        .iter()
        .map(|s| match s.kind {
            weft_facts::StepKind::Seg { .. } => weft_facts::Step {
                kind: weft_facts::StepKind::Elem,
                unstable: s.unstable,
            },
            _ => *s,
        })
        .collect()
}

/// The place `place` of body `body` with each step through a capture of a
/// closure body, or a captured local of a handled body or a clause, replaced
/// by the source of the capture in the maker
/// (`(*env.k).f` is `x.f` for a `ByRef` capture of `x`, and `(*x).f` for a
/// `ByMove` or `Kept` capture of a reference `x`), and the index of the
/// parameter that the place then starts at, if any.
///
/// A `ByRef` capture holds a reference to the cell of the variable of the
/// maker, so the target is the current value of the variable (`docs/ir.md`
/// 6.3). The facts of an instantiated closure body name it with the place
/// of the variable. A capture that holds a reference names the target of
/// the reference of the variable ([`FactOracle::name`] follows a local of
/// the maker through its `points_into` places).
fn through_env(
    p: &weft_ir::Program,
    mut body: BodyId,
    mut place: weft_ir::Place,
) -> (BodyId, weft_ir::Place, Option<u32>) {
    // Each step goes to the maker, a body with a lower id: the walk ends.
    for _ in 0..=p.bodies.len() {
        // A captured local of a handled body or a clause is the local of its
        // site.
        if let Ok((b, l)) = alpha::owner_local(p, body, place.local) {
            body = b;
            place.local = l;
        }
        let Some((_, decl)) = p.closure_of(body) else {
            break;
        };
        let env = p.body(body).and_then(|b| b.params.first().copied());
        if env != Some(place.local) {
            break;
        }
        let [Proj::Field(k), Proj::Deref(DerefKind::Ref), rest @ ..] = place.proj.as_slice() else {
            break;
        };
        let Some(cap) = decl.captures.get(k.0 as usize) else {
            break;
        };
        let mut proj = cap.source.proj.clone();
        match cap.mode {
            // The reference in the environment points into the cell of the
            // variable: `(*env.k).f` is `x.f`.
            weft_ir::CaptureMode::ByRef => {}
            // The capture holds a reference (a copy of it, or the cell of the
            // variable): `(*env.k).f` is `(*x).f` (gap FO-G1 of the third
            // review of the ABC preview: `fn go(w: &W) { let f = ||
            // w.items.push(10); f() }`).
            weft_ir::CaptureMode::ByMove | weft_ir::CaptureMode::Kept => {
                proj.push(Proj::Deref(DerefKind::Ref));
            }
            _ => break,
        }
        proj.extend(rest.iter().cloned());
        place = weft_ir::Place {
            local: cap.source.local,
            proj,
        };
        body = decl.maker;
    }
    // The environment of a closure has no index: a reference in it stays
    // with no name. A parameter of a function body starts at its `Param`
    // root.
    let param = p.body(body).and_then(|b| {
        let closure = p.closure_of(body).is_some();
        b.params
            .iter()
            .position(|&l| l == place.local)
            .filter(|&i| !(closure && i == 0))
            .map(u32_of)
    });
    (body, place, param)
}

/// The text of variable `v`.
fn var_name(f: &FnFacts, v: VarId) -> String {
    f.vars
        .get(v.index())
        .map_or_else(|| format!("{v}"), |i| i.name.clone())
}

/// True if a path from a node of `from` reaches a use of variable `v` before
/// a new value of `v`.
fn used_after(comp: &Comp, v: VarId, from: &[NodeId]) -> bool {
    let nodes = |rel: &[(VarId, NodeId)]| -> HashSet<NodeId> {
        rel.iter()
            .filter(|(w, _)| *w == v)
            .map(|(_, n)| *n)
            .collect()
    };
    let used = nodes(&comp.facts.uses);
    if used.is_empty() {
        return false;
    }
    let binds = nodes(&comp.facts.rebound_at);
    let mut seen: HashSet<NodeId> = HashSet::new();
    let mut work = from.to_vec();
    while let Some(n) = work.pop() {
        for &x in comp.succ.get(n.index()).into_iter().flatten() {
            if !seen.insert(x) {
                continue;
            }
            if used.contains(&x) {
                return true;
            }
            if !binds.contains(&x) {
                work.push(x);
            }
        }
    }
    false
}

/// The variables with a place that are invalid at each `Copy` node of the
/// facts `f`, and at each node after one (A4 of re-entries, stage R0k-c2
/// fix 1; A4 of copies, plan stage R0z Z2 fix 1): `invalid(V, P)` of
/// the checker. The checker reports `error(V, P)` for each use of an
/// invalid variable, so the facts get a use of each such variable at each
/// `Copy` node first.
fn copy_invalid(f: &FnFacts) -> HashSet<(VarId, NodeId)> {
    let mut copies: Vec<NodeId> = f
        .nodes
        .iter()
        .enumerate()
        .filter(|(_, n)| n.kind.ends_with(" copy"))
        .map(|(i, _)| NodeId(u32_of(i)))
        .collect();
    if copies.is_empty() {
        return HashSet::new();
    }
    // The `Ret` nodes after them too (plan stage R0z Z2, fix 1).
    let after: Vec<NodeId> = f
        .cfg_edge
        .iter()
        .filter(|(a, _)| copies.contains(a))
        .map(|&(_, b)| b)
        .collect();
    copies.extend(after);
    copies.sort();
    copies.dedup();
    let mut vars: Vec<VarId> = f.points_into.iter().map(|(v, _)| *v).collect();
    vars.sort();
    vars.dedup();
    let mut probe = f.clone();
    for &v in &vars {
        for &n in &copies {
            probe.uses.push((v, n));
        }
    }
    let report = weft_check::rules::check(&probe);
    report
        .violations
        .error
        .into_iter()
        .filter(|(_, n)| copies.contains(n))
        .collect()
}

/// The local of the slot that holds cell `c`, if one does.
/// The `Post` nodes of the `handle` of clause body `body` of component
/// `c` (empty for another body).
fn clause_post(built: &Built, c: &Component, body: BodyId) -> Vec<NodeId> {
    let p = &built.program;
    let Some(weft_ir::BodyKind::Clause(h, _)) = p.bodies.get(body.index()).map(|b| b.kind) else {
        return Vec::new();
    };
    let Some(site) = p.handlers.get(h.index()).map(|d| d.site) else {
        return Vec::new();
    };
    let Some(sb) = p.bodies.get(site.index()) else {
        return Vec::new();
    };
    let blocks: Vec<u32> = sb
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| matches!(b.term.kind, weft_ir::TermKind::Handle { handler, .. } if handler == h))
        .map(|(i, _)| u32_of(i))
        .collect();
    let mut out: Vec<NodeId> = c
        .emitted
        .table
        .iter()
        .filter(|(k, _)| {
            k.body == site
                && blocks.contains(&k.block.0)
                && k.phase == weft_sema::factgen::nodes::Phase::Post
        })
        .map(|(_, &id)| id)
        .collect();
    out.sort();
    out.dedup();
    out
}

fn cell_local(code: &Code, slots: &[Option<CellId>], c: CellId) -> Option<LocalId> {
    let s = slots.iter().position(|x| *x == Some(c))?;
    code.slot_locals.get(s).map(|&l| LocalId(l))
}

/// The value of local `l` of a frame.
fn local_value<'h>(
    code: &Code,
    slots: &[Option<CellId>],
    heap: &'h Heap,
    l: LocalId,
) -> Option<&'h Value> {
    let s = code.slot_locals.iter().position(|&x| x == l.0)?;
    let c = (*slots.get(s)?)?;
    heap.slot(c).ok().map(|s| &s.val)
}

/// The value of the move path `steps` of value `v`: `None` if the value is
/// another variant.
fn part_value<'v>(v: &'v Value, steps: &[weft_sema::analysis::PathStep]) -> Option<&'v Value> {
    use weft_sema::analysis::PathStep;
    let mut v = v;
    for s in steps {
        v = match (s, v) {
            (PathStep::Field(i), Value::Struct(o)) => o.fields.get(*i as usize)?,
            (PathStep::Field(i), Value::Tuple(vs)) => vs.get(*i as usize)?,
            (PathStep::Field(i), Value::Enum(e)) => e.fields.get(*i as usize)?,
            (PathStep::Variant(x), Value::Enum(e)) if e.variant == *x => v,
            _ => return None,
        };
    }
    Some(v)
}

/// The references that the locals of a frame of component `comp` hold: for
/// each slot of `code` whose local the component knows, the references in
/// the value of its cell in `heap`, with the local (A4).
fn local_refs(
    comp: &Comp,
    code: &Code,
    slots: &[Option<CellId>],
    heap: &Heap,
) -> Vec<(Target, LocalId)> {
    let mut refs = Vec::new();
    for (s, cell) in slots.iter().enumerate() {
        let (Some(cell), Some(&l)) = (cell, code.slot_locals.get(s)) else {
            continue;
        };
        let l = LocalId(l);
        if !comp.of_local.contains_key(&l) {
            continue;
        }
        let Ok(x) = heap.slot(*cell) else {
            continue;
        };
        let mut out = Vec::new();
        refs_of(heap, &x.val, &mut Vec::new(), &[], false, 0, &mut out);
        refs.extend(out.into_iter().map(|t| (t, l)));
    }
    refs
}

/// The references in value `v` (the move path of `v` is `at`), not in the
/// parts at the move paths `skip`. With `path`, the walk is still on a move
/// path (no `Box` or buffer on the way). A value in an `Rc` object belongs
/// to its group, not to the value.
fn refs_of(
    heap: &Heap,
    v: &Value,
    at: &mut Vec<weft_sema::analysis::PathStep>,
    skip: &[Vec<weft_sema::analysis::PathStep>],
    path: bool,
    depth: usize,
    out: &mut Vec<Target>,
) {
    use weft_sema::analysis::PathStep;
    if depth > 64 || out.len() > 4096 {
        return;
    }
    if path && !at.is_empty() && skip.iter().any(|s| s == at) {
        return;
    }
    match v {
        Value::Ref(p) => out.push(Target::Place(p.clone())),
        Value::Slice { buf, .. } => out.push(Target::Elems(*buf)),
        Value::Struct(o) => {
            for (i, f) in o.fields.iter().enumerate() {
                at.push(PathStep::Field(u32_of(i)));
                refs_of(heap, f, at, skip, path, depth + 1, out);
                at.pop();
            }
        }
        Value::Tuple(vs) => {
            for (i, f) in vs.iter().enumerate() {
                at.push(PathStep::Field(u32_of(i)));
                refs_of(heap, f, at, skip, path, depth + 1, out);
                at.pop();
            }
        }
        Value::Enum(e) => {
            at.push(PathStep::Variant(e.variant));
            if path && skip.iter().any(|s| s == at) {
                at.pop();
                return;
            }
            for (i, f) in e.fields.iter().enumerate() {
                at.push(PathStep::Field(u32_of(i)));
                refs_of(heap, f, at, skip, path, depth + 1, out);
                at.pop();
            }
            at.pop();
        }
        Value::Boxed(c) | Value::Vec(c) => {
            if let Ok(s) = heap.slot(*c) {
                refs_of(heap, &s.val, at, skip, false, depth + 1, out);
            }
        }
        Value::List(vs) => {
            for f in vs {
                refs_of(heap, f, at, skip, false, depth + 1, out);
            }
        }
        _ => {}
    }
}

/// The targets of the references in value `v` that a callee writes into a
/// place of a caller ([`FactOracle::check_put`]): the references in it, in its
/// boxes and buffers, and in the captured cells of its closures. A captured
/// cell of a closure (a capture by reference) counts in `cells`: its root is
/// the cell root of the variable, which this check does not name.
fn put_targets(heap: &Heap, v: &Value, depth: usize, out: &mut Vec<Target>, cells: &mut u64) {
    if depth > 64 || out.len() > 4096 {
        return;
    }
    match v {
        Value::Ref(p) => out.push(Target::Place(p.clone())),
        Value::Slice { buf, .. } => out.push(Target::Elems(*buf)),
        Value::Struct(o) => {
            for f in &o.fields {
                put_targets(heap, f, depth + 1, out, cells);
            }
        }
        Value::Tuple(vs) | Value::List(vs) => {
            for f in vs {
                put_targets(heap, f, depth + 1, out, cells);
            }
        }
        Value::Enum(e) => {
            for f in &e.fields {
                put_targets(heap, f, depth + 1, out, cells);
            }
        }
        Value::Boxed(c) | Value::Vec(c) => {
            if let Ok(s) = heap.slot(*c) {
                put_targets(heap, &s.val, depth + 1, out, cells);
            }
        }
        Value::Closure(k) => {
            for c in &k.cells {
                // A capture by reference shares the cell of the variable:
                // the cell itself is not named here, the references in its
                // value are.
                if !k.owned.contains(c) {
                    *cells += 1;
                }
                if let Ok(s) = heap.slot(*c) {
                    put_targets(heap, &s.val, depth + 1, out, cells);
                }
            }
        }
        _ => {}
    }
}

/// True if value `v` holds closure `c`, or reaches it through its
/// references, its boxes and buffers, and the captures of its closures.
fn holds_closure(heap: &Heap, v: &Value, c: *const ClosureVal, depth: usize) -> bool {
    if depth > 16 {
        return false;
    }
    let deeper = |v: &Value| holds_closure(heap, v, c, depth + 1);
    let cell = |k: &CellId| heap.slot(*k).is_ok_and(|s| deeper(&s.val));
    match v {
        Value::Closure(k) => std::ptr::eq(Rc::as_ptr(k), c) || k.cells.iter().any(cell),
        Value::Ref(p) | Value::Loc(p, _) => heap
            .peek(&Place::new(p.cell, p.path.clone()))
            .is_ok_and(deeper),
        Value::Struct(o) => o.fields.iter().any(deeper),
        Value::Tuple(vs) | Value::List(vs) => vs.iter().any(deeper),
        Value::Enum(e) => e.fields.iter().any(deeper),
        Value::Boxed(k) | Value::Vec(k) | Value::Rc(k) => cell(k),
        _ => false,
    }
}

/// The targets of the references in the value of a parameter, with the
/// projections from the parameter (`Deref(Ref)` for each reference), up to
/// a depth of four references.
fn param_targets(
    heap: &Heap,
    v: &Value,
    proj: &mut Vec<Proj>,
    refs: usize,
    out: &mut Vec<(Vec<Proj>, Place)>,
) {
    if refs > 4 || proj.len() > 64 || out.len() > 4096 {
        return;
    }
    match v {
        Value::Ref(p) => {
            proj.push(Proj::Deref(DerefKind::Ref));
            out.push((proj.clone(), Place::new(p.cell, p.path.clone())));
            if let Ok(t) = heap.peek(&Place::new(p.cell, p.path.clone())) {
                param_targets(heap, t, proj, refs + 1, out);
            }
            proj.pop();
        }
        Value::Slice { buf, .. } => {
            proj.push(Proj::Deref(DerefKind::Ref));
            out.push((proj.clone(), Place::root(*buf)));
            proj.pop();
        }
        Value::Struct(o) => {
            for (i, f) in o.fields.iter().enumerate() {
                proj.push(Proj::Field(FieldIdx(u32_of(i))));
                param_targets(heap, f, proj, refs, out);
                proj.pop();
            }
        }
        Value::Tuple(vs) => {
            for (i, f) in vs.iter().enumerate() {
                proj.push(Proj::Field(FieldIdx(u32_of(i))));
                param_targets(heap, f, proj, refs, out);
                proj.pop();
            }
        }
        Value::Enum(e) => {
            for (i, f) in e.fields.iter().enumerate() {
                proj.push(Proj::Variant(VariantIdx(e.variant)));
                proj.push(Proj::Field(FieldIdx(u32_of(i))));
                param_targets(heap, f, proj, refs, out);
                proj.pop();
                proj.pop();
            }
        }
        Value::Boxed(c) => {
            if let Ok(s) = heap.slot(*c) {
                proj.push(Proj::Deref(DerefKind::Box));
                param_targets(heap, &s.val, proj, refs, out);
                proj.pop();
            }
        }
        Value::Vec(c) => {
            if let Ok(s) = heap.slot(*c) {
                param_targets(heap, &s.val, proj, refs, out);
            }
        }
        Value::List(vs) => {
            for f in vs {
                proj.push(Proj::Index(ELEM));
                param_targets(heap, f, proj, refs, out);
                proj.pop();
            }
        }
        _ => {}
    }
}

/// The projections in value `v` along the concrete path `path`, or `None` if
/// the path does not fit the value.
fn translate(v: &Value, path: &[u32]) -> Option<Vec<Proj>> {
    let mut out = Vec::new();
    let mut v = v;
    for &i in path {
        v = match v {
            Value::Struct(o) => {
                out.push(Proj::Field(FieldIdx(i)));
                o.fields.get(i as usize)?
            }
            Value::Tuple(vs) => {
                out.push(Proj::Field(FieldIdx(i)));
                vs.get(i as usize)?
            }
            Value::Enum(e) => {
                out.push(Proj::Variant(VariantIdx(e.variant)));
                out.push(Proj::Field(FieldIdx(i)));
                e.fields.get(i as usize)?
            }
            Value::List(vs) => {
                out.push(Proj::Index(ELEM));
                vs.get(i as usize)?
            }
            _ => return None,
        };
    }
    Some(out)
}

/// The bases and the projections of the concrete place (`cell`, `path`) in
/// a frame with the slots `slots`, the anchors `anchors` and the retired
/// cells `retired` of its temporaries: the slot of a local (or a retired
/// cell of it), each anchor at or above it, and the first owner of the cell
/// in each local and each anchor.
fn locate(
    code: &Code,
    slots: &[Option<CellId>],
    heap: &Heap,
    (anchors, retired): (&[Anchor], &HashMap<CellId, LocalId>),
    cell: CellId,
    path: &[u32],
) -> Vec<(Base, Vec<Proj>)> {
    let in_cell = |c: CellId, at: &[u32]| -> Option<Vec<Proj>> {
        let v = &heap.slot(c).ok()?.val;
        translate(v, at)
    };
    let mut out = Vec::new();
    if let Some(l) = cell_local(code, slots, cell).or_else(|| retired.get(&cell).copied()) {
        if let Some(p) = in_cell(cell, path) {
            out.push((Base::Local(l), p));
        }
        return out;
    }
    for (i, a) in anchors.iter().enumerate() {
        if a.place.cell == cell && path.starts_with(&a.place.path) {
            let rest = path.get(a.place.path.len()..).unwrap_or_default();
            if let Some(p) = heap.peek(&a.place).ok().and_then(|v| translate(v, rest)) {
                out.push((Base::Anchor(i), p));
            }
        }
    }
    // A cell that a value of the frame owns.
    let mut budget = INDEX_LIMIT;
    let mut roots: Vec<(Base, &Value)> = Vec::new();
    for (s, c) in slots.iter().enumerate() {
        let (Some(c), Some(&l)) = (c, code.slot_locals.get(s)) else {
            continue;
        };
        if let Ok(x) = heap.slot(*c) {
            roots.push((Base::Local(LocalId(l)), &x.val));
        }
    }
    for (i, a) in anchors.iter().enumerate() {
        if let Ok(v) = heap.peek(&a.place) {
            roots.push((Base::Anchor(i), v));
        }
    }
    for (base, v) in roots {
        if let Some(mut found) = owner_of(heap, v, &mut Vec::new(), cell, &mut budget) {
            if let Some(rest) = in_cell(cell, path) {
                found.extend(rest);
                out.push((base, found));
            }
        }
        if budget == 0 {
            break;
        }
    }
    out
}

/// The projections from value `v` (at projections `proj`) to the root of
/// the heap cell `cell` that the value owns, if it does.
fn owner_of(
    heap: &Heap,
    v: &Value,
    proj: &mut Vec<Proj>,
    cell: CellId,
    budget: &mut usize,
) -> Option<Vec<Proj>> {
    // A deep value (an inline recursive enum) has no owner of a cell below
    // this depth: the walk does not use the stack of the machine for it.
    if *budget == 0 || proj.len() > OWNER_DEPTH {
        return None;
    }
    *budget -= 1;
    let mut inside = |proj: &mut Vec<Proj>, step: Option<Proj>, c: CellId| -> Option<Vec<Proj>> {
        let pushed = step.is_some();
        if let Some(s) = step {
            proj.push(s);
        }
        let r = if c == cell {
            Some(proj.clone())
        } else {
            heap.slot(c)
                .ok()
                .and_then(|x| owner_of(heap, &x.val, proj, cell, budget))
        };
        if pushed {
            proj.pop();
        }
        r
    };
    match v {
        Value::Boxed(c) => inside(proj, Some(Proj::Deref(DerefKind::Box)), *c),
        Value::Rc(c) => inside(proj, Some(Proj::Deref(DerefKind::Rc)), *c),
        Value::Vec(c) => inside(proj, None, *c),
        Value::Struct(o) => o.fields.iter().enumerate().find_map(|(i, f)| {
            proj.push(Proj::Field(FieldIdx(u32_of(i))));
            let r = owner_of(heap, f, proj, cell, budget);
            proj.pop();
            r
        }),
        Value::Tuple(vs) => vs.iter().enumerate().find_map(|(i, f)| {
            proj.push(Proj::Field(FieldIdx(u32_of(i))));
            let r = owner_of(heap, f, proj, cell, budget);
            proj.pop();
            r
        }),
        Value::Enum(e) => e.fields.iter().enumerate().find_map(|(i, f)| {
            proj.push(Proj::Variant(VariantIdx(e.variant)));
            proj.push(Proj::Field(FieldIdx(u32_of(i))));
            let r = owner_of(heap, f, proj, cell, budget);
            proj.pop();
            proj.pop();
            r
        }),
        Value::List(vs) => vs.iter().find_map(|f| {
            proj.push(Proj::Index(ELEM));
            let r = owner_of(heap, f, proj, cell, budget);
            proj.pop();
            r
        }),
        _ => None,
    }
}

/// The `resume` nodes with `resumes_at` of the location `cur` of a frame of
/// a handled body (plan stage R0z Z4 Part B): a resume point of a clause.
fn nested_resume_nodes(comp: &Comp, cur: &[NodeId]) -> Vec<NodeId> {
    comp.group(cur)
        .into_iter()
        .filter(|&n| {
            comp.kind_of(n) == "resume"
                && comp.label_of(n) == "resume"
                && comp.facts.resumes_at.iter().any(|(m, _)| *m == n)
        })
        .collect()
}

/// The nodes of the location `cur` of a frame of component `comp` with a
/// `resumes_at` row (plan stage R0z Z4b): the `Main` node of a runtime resume
/// node, a call of `sim.run` or `with_timeout` whose block resumes the
/// continuation of the clause.
fn runtime_resume_nodes(comp: &Comp, cur: &[NodeId]) -> Vec<NodeId> {
    comp.group(cur)
        .into_iter()
        .filter(|&n| {
            comp.kind_of(n) == "call" && comp.facts.resumes_at.iter().any(|(m, _)| *m == n)
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::LineHandoff;
    use std::rc::Rc;

    /// The run line of a clause frame (stage O97): a clause run that
    /// returns early leaves no line, and a line goes to one frame only.
    #[test]
    fn a_clause_frame_never_takes_a_stale_run_line() {
        let mut h = LineHandoff::default();
        let line: Rc<[u64]> = Rc::from(vec![3, 7]);
        // A clause run finds the line, and the clause frame takes it.
        h.begin();
        h.set(Some(Rc::clone(&line)));
        assert_eq!(h.take().as_deref(), Some(&[3, 7][..]));
        // The next frame gets no line.
        assert!(h.take().is_none());
        // A clause run that returns early (no handled body) clears an older
        // line that no frame took.
        h.set(Some(line));
        h.begin();
        assert!(h.take().is_none());
    }
}
