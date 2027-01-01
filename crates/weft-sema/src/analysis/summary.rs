//! Summaries (`docs/ir.md` 6.7): what a body does, in the terms of its
//! interface.
//!
//! A [`Summary`] has the parts of `docs/ir.md` 6.7. Each part names places of
//! the interface of the body ([`IPlace`]): the pointee of a parameter, the
//! places that the references behind a parameter point into, a capture, a
//! capability, the frame of the body, a place of a caller, the `rc` group of
//! a type. A run node maps them onto its own places with `σ`
//! (`super::apply`). The relation table `RELS` (`crate::factgen::rels`) says
//! which part carries each relation of the spec.
//!
//! A place of a summary has at most [`SIG_PLACE_STEPS`] steps. A longer place
//! is cut there, and a wildcard step after the cut stands for each place
//! below it ([`IPlace::cut`]). So the parts are finite, and a fixpoint over
//! summaries ends (`docs/ir.md` 6.6).
//!
//! Stage F5 makes summaries from signatures (`super::sig`). Stage F6 makes
//! the summary of a function with a body from its facts (`super::summarize`)
//! in the fixpoint of the call graph (`super::callgraph`). Stage F11 makes
//! the summary of a closure body (`super::summarize::closure`): its parts
//! name the captures (`Capture`, `CaptureHeld`) and the parameters of the
//! closure, and it has the parts `runs` (the captures that hold a function
//! value and that the body calls), `uses`, `moves`, `rebinds` and `puts`
//! (the values that the body stores into a capture or behind a reference).
//! The parts that only a handler or a task gives (`tasks`, `frees`) stay
//! empty; later stages fill them.

use std::collections::{BTreeMap, BTreeSet};

use weft_facts::Step;
use weft_ir::{AdtId, ClosureId, FnId, TyId};

use crate::factgen::rels::Part;

/// The most steps of a place of a summary (`docs/ir.md` 6.6).
pub const SIG_PLACE_STEPS: usize = 8;

/// The root of a place of an interface (`docs/ir.md` 6.7).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum IRoot {
    /// What reference parameter `i` points into, or the places that the
    /// references in by-value parameter `i` point into.
    Param(u32),
    /// The places that the references behind parameter `i` point into.
    Held(u32),
    /// The cell of capture or upvar `k`.
    CaptureCell(u32),
    /// The value of capture or upvar `k`: what a `ByRef` capture points
    /// into, the cell of a `Kept` capture, or the value in the environment
    /// of a `ByMove` capture.
    Capture(u32),
    /// What the references in the value of capture `k` point into.
    CaptureHeld(u32),
    /// What the references behind the references of capture `k` point into.
    CaptureDeep(u32),
    /// A capability: an effect of the row, or a captured capability.
    Cap(u32),
    /// In a handled body: what a `resume` gives to operation `op`.
    OpResult(u32),
    /// In a clause: what `resume` gives back.
    ResumeResult,
    /// A local of the frame of the body that leaves it (the callee frame).
    Frame,
    /// A place of a caller.
    Caller,
    /// In a value that a closure body gives back or stores: a result of a
    /// value of the interface, with a type parameter as its type (`|| f()`
    /// with `f: fn() -> T`). It names no place: the run node knows what the
    /// value gives back (`apply::Sigma::gives`).
    Given,
    /// What the results of the runs of value `i` of the interface point into
    /// (true: capture `i`): only the target of the part `puts` (`m().push(a)`,
    /// hole hunt round 35). The run node knows it (`apply::Sigma::gives`).
    Result(u32, bool),
    /// The `rc` group of a type definition.
    Group(AdtId),
}

/// One step of a place of an interface.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum IStep {
    /// A fixed step, with its text.
    Step(Step, String),
    /// The wildcard step: each place at or below.
    Wild,
    /// A side of a split at the parameter `label`. Each run node gives the
    /// split an id of its own (QA17).
    Seg {
        /// The parameter that names the split point.
        label: u32,
        /// True for `[k..]`.
        hi: bool,
        /// The stability of the element step.
        unstable: bool,
    },
}

/// A place of an interface: a root and its steps.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct IPlace {
    /// The root.
    pub root: IRoot,
    /// The steps, at most [`SIG_PLACE_STEPS`] and a wildcard.
    pub steps: Vec<IStep>,
}

impl IPlace {
    /// The place `root` with the steps `steps`, cut at
    /// [`SIG_PLACE_STEPS`] steps: a longer place keeps its first steps and
    /// gets a wildcard step.
    pub fn cut(root: IRoot, mut steps: Vec<IStep>) -> Self {
        if steps.len() > SIG_PLACE_STEPS {
            steps.truncate(SIG_PLACE_STEPS);
            steps.push(IStep::Wild);
        }
        Self { root, steps }
    }

    /// The root itself.
    pub const fn root(root: IRoot) -> Self {
        Self {
            root,
            steps: Vec::new(),
        }
    }

    /// The wildcard place of the root: each place at or below it.
    pub fn wild(root: IRoot) -> Self {
        Self {
            root,
            steps: vec![IStep::Wild],
        }
    }

    /// True if the place starts at the frame of the body.
    pub const fn in_frame(&self) -> bool {
        matches!(self.root, IRoot::Frame)
    }
}

/// The capability interface of an operation.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum CapIface {
    /// The capability of the effect that a caller gives (the row).
    Row,
    /// A capability of the interface: an effect of the row, or a captured
    /// capability (`IRoot::Cap`).
    Cap(u32),
}

/// The key of operation `op` of effect `effect` in a set of handled effects
/// (`Run::handled`, plan stage R0z O97B, P-OP).
///
/// The set holds the identity of an effect whose local handler serves each
/// operation, and this key for each operation that a local handler serves
/// when another operation of the effect passes on. An identity has no `#`.
pub fn op_key(effect: &str, op: u32) -> String {
    format!("{effect}#{op}")
}

/// True if a value that performs `effect` (its operations `ops`, or each
/// operation if `None`) runs with `effect` served by the handled set
/// `handled` (plan stage R0z O97B, P-OP).
pub fn handles(
    handled: &std::collections::BTreeSet<String>,
    effect: &str,
    ops: Option<&std::collections::BTreeSet<u32>>,
) -> bool {
    handled.contains(effect)
        || ops.is_some_and(|o| {
            !o.is_empty() && o.iter().all(|&i| handled.contains(&op_key(effect, i)))
        })
}

/// An effect that the body performs, and through which capability.
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Perform {
    /// The identity of the effect (`crate::effects::identity`).
    pub effect: String,
    /// The capability.
    pub cap: CapIface,
}

/// A way the body can end with an abort (`docs/ir.md` 6.5).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Abort {
    /// An operation of the effect through the capability can abort.
    Perform(Perform),
    /// A failure that the runtime makes (`raises`).
    Raises,
    /// A failed `assert`.
    Assert,
}

/// The key of a run of a value of the interface: the parameter (or the
/// capture), true for a capture, and true for a run of a result of a run of
/// the parameter (`Run::after`, stage C1.5).
pub type RunKey = (u32, bool, bool);

/// A function value of the interface that the body runs.
///
/// It is a capture of a closure (stage F11), or a value that a parameter holds (stage F12: the
/// value of the parameter, or a function value inside it or behind it).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Run {
    /// The function parameter (or capture) that the body runs.
    pub param: u32,
    /// True if `param` is a capture of the closure, not a parameter.
    pub capture: bool,
    /// True for a run of a result of a run of the parameter
    /// (`FnVal::ParamResult`): the caller applies the values that the
    /// runs of its values give back.
    pub result: bool,
    /// The body can run it more than once.
    pub many: bool,
    /// The body can run it more than once on one path: a loop, two runs one
    /// after the other, or a run node that runs it again on one path (plan
    /// stage R0z Z9a, review round 2). `many` without `seq` is a run on each
    /// of more than one exclusive path (`if c { f() } else { f() }`).
    pub seq: bool,
    /// `seq` with no cycle that only the re-entry of a `multi` operation
    /// makes (review round 3 of Z9a): a loop, or two runs on one path.
    pub seq_loop: bool,
    /// The body runs it more than once on one path by its own run nodes,
    /// not counting the runs that only code of a caller does (`via_only`):
    /// ONCE-a of the R0z hole report. A caller counts the runs of that code
    /// apart (`Run::via`).
    pub direct_seq: bool,
    /// The tasks of the body run it more than once on one path: a task that
    /// runs it again, or two tasks of it one after the other (`seq` of the
    /// runs as a task only; plan stage R0z Z9a, review round 2). A caller
    /// applies such a task run two times (`templates::call_tasks`).
    pub task_seq: bool,
    /// The body runs it as a task.
    pub task: bool,
    /// How the body runs it as a task (plan stage F19, OR7).
    pub how: TaskHow,
    /// The interface places that the body gives to the runs (the places of
    /// their arguments): the run node gives each parameter of the value
    /// that runs these places.
    pub args: Vec<IPlace>,
    /// Code of a caller there can resume more than once (the row of the
    /// function type of the value): a value of a caller that the run node
    /// does not know runs with it.
    pub multi: bool,
    /// The body can return with no run of it: a normal path to a `Return`
    /// passes no run node (hole H5 of the review of the ABC preview). A
    /// linear closure that goes there can go away with no run.
    pub maybe: bool,
    /// The body can abort before it runs the value: a path to an abort that
    /// leaves the body passes no run node, or a run node gives the value to a
    /// callee that can abort first. The unwinder then finishes the value: a
    /// linear closure needs an `on abort` of its values (W0602 at the call,
    /// hole hunt round 18).
    pub late: bool,
    /// The body can abort before it runs the value, and a handler of the body
    /// or of a callee catches the abort: the call does not abort, but the
    /// value is lost as with `late` (hole hunt round 18).
    pub caught: bool,
    /// After a run of it, the body can perform an operation or abort (a
    /// node after a run node has `escapes_at` of an effect other than
    /// `Async`, `performs_at` or `may_abort`; follow-up F19.4, R2-1): a
    /// clause of a handler of a caller can run while a task that the value
    /// starts runs.
    pub then: bool,
    /// Before a run of it, the body can abort: a path from the entry
    /// reaches a node with `may_abort` or `escapes_at` of an effect other
    /// than `Async` (not an operation of a local handler, which aborts only
    /// its handled body), and passes no run node of it; or a callee at a run node can do so before its run of the
    /// value (`before` of the callee). The body then holds the value across
    /// an abort: a caller that gives a linear closure there needs its
    /// `on abort` (W0602), as for a value of a type parameter in `holds`.
    pub before: bool,
    /// The values of the interface (by parameter, or by capture, and a
    /// result of a run of one: `(param, capture, result)`, gap G3 of stage
    /// C1.5) whose run comes before this run on a path, where code of a
    /// caller can resume more than once (a re-entry edge after that run reaches this run;
    /// hole C1-H1 of stage C1.1). If the caller gives such a value that can
    /// resume more than once, this run happens again (`many`).
    pub after: std::collections::BTreeSet<RunKey>,
    /// The values of the interface (the index, true for a capture) whose run
    /// can come before a run of this value, in the body of a closure. A task
    /// that such a value starts in a scope of the maker runs while the body
    /// runs this value (hole hunt round 26).
    pub follows: std::collections::BTreeSet<(u32, bool)>,
    /// The order of the runs of this value and of the other values of the
    /// interface (hole hunt round 26).
    pub turns: Turns,
    /// The interface places that the tasks of the body (and of its callees)
    /// change and read while the body runs the value as code that is not a
    /// task (stage R0e fix, OR7). A caller compares them with the places
    /// that the value it gives accesses: a task of the callee that changes a
    /// place while the value reads it is a race (W0312).
    pub during: Wait,
    /// The interface places that the body (and its callees) can change and
    /// read after a run of the value, or while its own tasks run then. A
    /// task that the value starts in a scope of its maker still runs: a
    /// caller that knows such a task compares these places with the places
    /// that the task accesses (W0405, `fn f(w, g) { g(); w.push(1) }`).
    pub rest: Wait,
    /// A part of `rest` can happen after an abort of the run: a handler of
    /// the body (or of a callee) catches the abort. The run then stops where
    /// it waits, so also a task that the value joins can still run.
    pub rest_caught: bool,
    /// The interface places that the function values use that the body gives
    /// to the runs (`fn f(g, c) { g(|| print(c.n)) }`). The value can start
    /// a task with such a value in a scope of its maker: a caller that knows
    /// this task gives it these places (hole hunt round 83).
    pub given: Wait,
    /// The body changes a place after a run that gives a function value that
    /// uses the place, or uses a place that the function value changes
    /// (`g(|| print(n)); n += 1`). It is a race if a task of a scope of the
    /// maker of the value runs the given value (hole hunt round 83).
    pub given_race: bool,
    /// The interface places that are in conflict with a result of the value
    /// in the body or in its callees (`factgen::gret::held_over`): the body
    /// changes the place while it (or a task) holds the result, or it holds
    /// or accesses the place where it changes the result. The value can give
    /// back a reference into such a place: the caller that knows the value
    /// compares them (W0312, `fn f(w, g) { let r = g(); w.push(1); r.len() }`).
    pub over: Vec<IPlace>,
    /// The places of `rest` that the body (or a callee) itself changes after
    /// a run of the value, not a value of the interface. A value can keep a
    /// reference across a `multi` operation, and a later `resume` continues
    /// a copy of its frame with the old reference: the caller that gives the
    /// value compares them (W0312, `fn f(p, g) { g(p); p.clear() }`, hole
    /// hunt round 25).
    pub later: Vec<IPlace>,
    /// True if the body only gives the value to code of a caller as an
    /// argument (stage R0e fix 3, H19): the run is the worst way of that
    /// code (`task`, `TaskHow::foreign`). Then `via` names that code, if it
    /// is a value of the interface each time.
    pub via_only: bool,
    /// The values of the interface whose runs get this value as an argument
    /// (with `via_only`): a caller that knows these values counts how many
    /// times their summaries run the argument (W0502 for a `once` value).
    pub via: Vec<Via>,
    /// True if each run of the value as a task comes from a run that gives
    /// the value to code of the same value as an argument (issue #165): the
    /// worst way of that code (`via_only` with each `via` entry the value
    /// itself), or a task of a callee whose run of the value has
    /// `self_via` too. A recursive callee has it: `fn y(f: fn(fn())) { f(||
    /// y(f)) }`. A caller that knows each value of the value, where no one
    /// of them runs an argument as a task or keeps it, runs the value as
    /// plain code. A must part: the join keeps it only if both runs have it.
    /// A run with no task has it.
    pub self_via: bool,
    /// The identities of the effects that a local handler of the body
    /// serves around each run of the value (plan stage R0z O97B, part 1). A
    /// function item, or code of a caller that is an item, performs such an
    /// effect to that handler, not to a handler of a caller. A must part:
    /// the join keeps the effects that both runs have.
    pub handled: std::collections::BTreeSet<String>,
    /// The interface places that a reference of the body keeps across a run
    /// node of the value: the reference is live before the node and the
    /// body uses it after the node (stage ALIASRUN, Phase R removal). A
    /// caller that gives a value that changes such a place (through a place
    /// that the body gives to the run, which can alias one of these places
    /// at the caller) makes the reference of the body invalid (W0312 at the
    /// run node of the caller).
    pub kept: Vec<IPlace>,
    /// The interface places of each position of the run, if the body gives
    /// the same number of arguments at each run node (stage ALIASRUN).
    /// `args` is the union of them. A caller uses them to find which
    /// position a change of the value goes through. `None` means the
    /// positions are not known: each change can go through each position.
    pub by_arg: Option<Vec<Vec<IPlace>>>,
    /// The body changes a place that a result of the run points into (a
    /// result that holds a reference, issue #156). The body does not know
    /// that place: it is a place of the value. A caller changes the places
    /// that each value that it gives for the run gives back.
    pub ret_changed: bool,
    /// The change of `ret_changed` can be behind a reference in the place that
    /// the result points into (`m()[0].clear()` with `m: fn() -> &Vec<&Vec<u64>>`).
    /// If not, the changes are at or below that place only (`m().clear()`), and
    /// the places behind it stay as they are.
    pub ret_deep: bool,
    /// The body reads a place that a result of the run points into (issue
    /// #156). A caller reads the places that its values give back.
    pub ret_read: bool,
    /// No code of the body uses the result of any run (`f()` as a statement):
    /// the body cannot store it or give it back.
    pub ret_dropped: bool,
    /// No result of a run reaches the result of the body, and no other code
    /// can get one: the body does not store it, and no other run, operation
    /// or foreign code gets it as an argument
    /// (`fn f(g: fn() -> &u64, h: fn() -> &u64) -> &u64 { print(g()); h() }`).
    /// `false` if the analysis does not know it.
    pub ret_local: bool,
    /// The parameters (or captures, with `true`) whose runs give back what
    /// the body gives to this run (`fn g(f: fn(&P), h: fn() -> &P) { f(h()) }`:
    /// the runs of `f` get what `h` gives back). The summary cannot name such
    /// a place: only the run node knows the value of `h`.
    pub from: std::collections::BTreeSet<(u32, bool)>,
    /// The interface places behind each position of the run (issue #157):
    /// what the references in the argument point into, at each level. It is
    /// `Held(i)` of the value for position `i`. A body can give a local that
    /// holds references into a parameter (`f(&[u])`): the local is no
    /// interface place, but these places are. `None` if the body gives other
    /// numbers of arguments at its run nodes.
    pub held_by_arg: Option<Vec<Vec<IPlace>>>,
    /// The interface places that the body gives to a run of a value of the
    /// interface, and that can be gone at a later run of this value
    /// (`fn t(f) { let b = [1]; f(&b[0]); b.clear(); f(&a) }`). A value can
    /// keep a reference that a run gives it. So a caller that gives a value
    /// whose environment points into such a place gets W0312. It has the
    /// places of the locals of the body too (`IRoot::Frame`).
    pub lost: Vec<IPlace>,
}

/// The places that a body gives to the operations of handlers of a caller.
///
/// A clause can keep a reference that an operation gives it, as a value of
/// the interface can (`Run::lost`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OpPlaces {
    /// The interface places that the body (or a callee) gives to an
    /// operation.
    pub given: std::collections::BTreeSet<IPlace>,
    /// The interface places that the body gives to an operation, or to a run
    /// of a value of the interface, and that can be gone at a later
    /// operation.
    pub lost: std::collections::BTreeSet<IPlace>,
    /// The effects whose operations the body (or a callee) does.
    pub acts: std::collections::BTreeSet<String>,
    /// The interface places that the body (or a callee) can change or free
    /// before an operation or a run of a value of the interface. A clause
    /// that runs then and reads a reference into such a place gets W0301.
    pub before: std::collections::BTreeSet<IPlace>,
    /// A run of a value of the interface can come before an operation or
    /// another run: what it changes counts as `before` too.
    pub run_first: bool,
    /// The effects with an operation that can come before another operation
    /// or a run: what the clause changes counts as `before` for the clauses
    /// of the other handlers.
    pub op_first: std::collections::BTreeSet<String>,
    /// The interface places that a reference of the body (or of a callee)
    /// keeps across an operation, each with the effect of the operation, as
    /// `Run::kept` for a run. A clause that changes such a place at the run
    /// node, so that the reference is invalid, gets W0312.
    pub kept: std::collections::BTreeSet<(String, IPlace)>,
    /// The interface places that the body (or a callee) can read after an
    /// operation, before it gives them a new value, each with the effect of
    /// the operation. A clause that moves a part of such a place gets W0312
    /// if a reference of `kept` points to the value: a reference to a value
    /// stays valid if a part of the value moves, but it cannot read the part.
    pub read: std::collections::BTreeSet<(String, IPlace)>,
}

impl OpPlaces {
    /// Adds the places of `o`. True if `self` grew.
    pub fn join(&mut self, o: &Self) -> bool {
        let size = |x: &Self| {
            (
                x.given.len() + x.lost.len() + x.before.len() + x.kept.len() + x.read.len(),
                (x.acts.len(), x.run_first, x.op_first.len()),
            )
        };
        let old = size(self);
        self.given.extend(o.given.iter().cloned());
        self.lost.extend(o.lost.iter().cloned());
        self.before.extend(o.before.iter().cloned());
        self.kept.extend(o.kept.iter().cloned());
        self.read.extend(o.read.iter().cloned());
        self.acts.extend(o.acts.iter().cloned());
        self.run_first |= o.run_first;
        self.op_first.extend(o.op_first.iter().cloned());
        size(self) != old
    }
}

/// A run of a value of the interface that gets another value of the
/// interface as an argument (`Run::via`, stage R0e fix 3, H19).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Via {
    /// The parameter (or capture) whose value the body runs.
    pub value: u32,
    /// True if `value` is a capture of the closure.
    pub capture: bool,
    /// True if the code is a result of `value` (`let c = z(); c(f)`, hole
    /// hunt round 38).
    pub result: bool,
    /// The index of the argument of that run that gets the value.
    pub arg: u32,
    /// The body can give the value there more than once (two run nodes, or
    /// a run node in a loop).
    pub again: bool,
}

impl Via {
    /// The key of the runs of the code (`Run::param`, `capture`, `result`).
    #[must_use]
    pub const fn key(&self) -> RunKey {
        (self.value, self.capture, self.result)
    }
}

/// How a body runs a function value of its interface as a task.
///
/// It is in the part `runs` (`docs/ir.md` 6.7, plan stage F19; the
/// `task_runs` part of the old inference). A run node applies the value as
/// a task with these facts (OR7, V126, V127, V132).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct TaskHow {
    /// The task is a branch of a `fork`: it runs on another thread
    /// (`fork_task`: W0401, W0403).
    pub thread: bool,
    /// Two tasks of the value can run at the same time (a spawn in a loop,
    /// two spawns): each run of the task conflicts with the other one.
    pub twice: bool,
    /// With `twice`: any two runs of the value that can be at the same time
    /// get separate places, and the body checks it (ADR 0029, stage F4,
    /// [`super::apart`]). It holds if the arguments of each pair of
    /// parameters here are separate at the caller. `None` if it is not known.
    pub apart: Option<super::apart::Cross>,
    /// The function values of the interface (the parameter or the capture,
    /// true for a capture) that the body runs while the task runs. A closure
    /// body has values of both kinds.
    pub with: BTreeSet<(u32, bool)>,
    /// The interface places that the body changes while the task runs.
    pub writes: Vec<IPlace>,
    /// The interface places that the body reads while the task runs.
    pub reads: Vec<IPlace>,
    /// The body is code of a caller with no body (a foreign function): it
    /// runs the value in the worst way.
    pub foreign: bool,
    /// The spawn sites of the part `tasks` (a task of a scope of the maker
    /// of a closure) whose task runs the value (stage R0f). The run is a
    /// run at the node that runs the closure too, but the task can run it
    /// after the node: the caller gives the places of the value to these
    /// tasks.
    pub tasks: Vec<u32>,
    /// The body is a function with no body (`sig::foreign_fn_parts`): the
    /// worst way of `foreign` is the whole run (stage R0f).
    pub no_body: bool,
    /// The operations that the body can perform, for a handler of a caller,
    /// while the task runs. The clause of that operation then runs at the
    /// same time as the value.
    pub waits: BTreeSet<Waited>,
}

/// An operation that a body can perform: the effect, and the index of the
/// operation (`OpIdx`). `None`: each operation of the effect.
pub type Waited = (String, Option<u32>);

/// The other values of an interface (the index, true for a capture) that a body
/// can run before a run of one value, and between two runs of it (part `turns`
/// of a run, hole hunt round 26).
///
/// `fn mid(f: fn(), h: fn()) { f(); h(); f() }`: `h` runs between two runs of
/// `f`. A reference that the first run of `f` keeps can point into a place
/// that `h` changes. The caller knows the places.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Turns {
    /// The values that can run before a run of the value.
    pub earlier: BTreeSet<(u32, bool)>,
    /// The values that can run between two runs of the value.
    pub between: BTreeSet<(u32, bool)>,
}

impl Turns {
    /// Adds the values of `other`: a value that can run in one of the two
    /// orders can run in the join.
    pub fn join(&mut self, other: &Self) {
        self.earlier.extend(other.earlier.iter().copied());
        self.between.extend(other.between.iter().copied());
    }

    /// The number of values in both parts. A join never makes it smaller.
    #[must_use]
    pub fn len(&self) -> usize {
        self.earlier.len() + self.between.len()
    }

    /// True if no value is in the two parts.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.earlier.is_empty() && self.between.is_empty()
    }
}

/// The places of the tasks that can run while a body waits at an operation
/// of one effect (part `waits`, follow-up F19.5), or while it runs a
/// function value of its interface (`Run::during`).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Wait {
    /// The interface places that the tasks change.
    pub writes: Vec<IPlace>,
    /// The interface places that the tasks read.
    pub reads: Vec<IPlace>,
}

/// A function value that the result can be (part `ret`, stage F12).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum RetFn {
    /// A function item with its type arguments.
    Item(FnId, Vec<TyId>),
    /// A closure that the body (or a callee of it) made: the result holds its
    /// environment.
    Made(ClosureId),
    /// The function values of parameter `i` (a value of the caller).
    Param(u32),
    /// The function values of capture `k` of a closure.
    Capture(u32),
    /// A value that the body does not know.
    Unknown,
}

/// The abstract value of `_0` (`docs/ir.md` 6.7, part `ret`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ret {
    /// The places that the result points into, with no part of its own.
    pub places: Vec<IPlace>,
    /// The places of a part of a tuple result: the index of the part, its
    /// places, and the `@ uniq` mode of the part.
    pub parts: Vec<(u32, Vec<IPlace>, bool)>,
    /// The result is `@ uniq`.
    pub uniq: bool,
    /// The places that flow from the arguments into a result with no stated
    /// place: a `Param(i)` root names the places that the references in
    /// argument `i` point into. They hold only if the type of the result can
    /// hold a reference. A one-place result (`&T` or `Option<&T>`) gets a
    /// one-place instance of each wildcard place (ADR 0003).
    pub flows: Vec<IPlace>,
    /// The result can be (or hold) the result of a value that the body runs.
    /// `flows` comes from the types: `fn f<T>(g: fn() -> &u64, x: T) -> T {
    /// g(); x }` never gives back what `g` gives.
    pub given: bool,
    /// The function values that the result can be (stage F12). The places
    /// that their environments point into are in `places`.
    pub fns: Vec<RetFn>,
    /// The result can hold a linear value that its type does not show: a
    /// linear closure in a value of a type with a function part (hole H3 of
    /// the review of the ABC preview).
    pub linear: bool,
    /// The result can hold more than one function value at the same time
    /// ([`super::AbsVal::many`]).
    pub many: bool,
    /// The parameters `i` whose function value ([`RetFn::Param`]) each result
    /// holds: at each `Return`, some part of the result with a function type
    /// can only be that value (`fn f(w: &Vec<fn()>, z: &Vec<fn()>) -> (fn(),
    /// fn()) { (w[0], z[0]) }`). A must part: empty if it is not known,
    /// or if `fns` has one value.
    pub sure: Vec<u32>,
    /// The spawn sites of the part `tasks` whose handle the result holds,
    /// and no other value of the body at a `Return` (follow-up F19.3, E-3):
    /// a closure that gives back the handle of a task that it starts. A
    /// `join` of the result can end the task.
    pub tasks: Vec<u32>,
}

/// How a value of an argument flows into the pointee of a reference
/// argument that the body changes (part `stores`, R3RT6).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub enum Flow {
    /// The references behind argument `i` (`Held(i)`, wildcard).
    Held(u32),
    /// A reference into argument `i` (`Param(i)`, wildcard). It goes in only
    /// if the type of the pointee can hold a reference to a part of the
    /// pointee of the argument.
    Into(u32),
    /// The references of the by-value argument `i` as they are. They go in
    /// only if the type of the pointee can hold a reference of their type.
    Value(u32),
}

/// A store of the body: values of other arguments that go behind
/// reference parameter `into` (part `stores`).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Store {
    /// The reference parameter whose pointee gets the values.
    pub into: u32,
    /// What goes there.
    pub flows: Vec<Flow>,
}

/// The `rc` groups that a reference of a frame of the body holds across a
/// node that waits at a `multi` operation of a handler of a caller.
///
/// This is the part `row_refs` (plan stage R0z Z2, fix 1). A later `resume` of the caller
/// runs a copy of the frames again, and the copies share the objects of
/// these groups: a caller that changes such an object between the operation
/// and a copy must see it (`crate::factgen::handlers::copy_node`).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub enum RowRefs {
    /// No run of the body gave the part yet (the start of the fixpoint). A
    /// caller reads it as [`RowRefs::Any`].
    #[default]
    Unset,
    /// The groups, by their definitions, each with the first steps of the
    /// places below the group root that the references point into (`None`:
    /// the whole group; fix 2). `twice` says that a run of the body can wait
    /// at such a node more than once (two nodes on a path, a node in a loop,
    /// a callee that can): a clause of the caller can then change the object
    /// after its last `resume` and before a later copy of an outer run of
    /// the clause.
    Groups {
        /// The groups and the first steps.
        groups: RowGroups,
        /// The body can wait at such a node more than once in one run.
        twice: bool,
    },
    /// Each group can be one (a group that is not a definition, a run of a
    /// function value, a callee with no part).
    Any,
}

/// The groups of [`RowRefs::Groups`], each with the first steps of its
/// places.
pub type RowGroups = BTreeMap<weft_ir::AdtId, BTreeSet<Option<RowStep>>>;

/// The first step of a place below the root of an `rc` group, with its
/// text (part `row_refs`, plan stage R0z Z2, fix 2).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct RowStep {
    /// The step.
    pub step: Step,
    /// The text of the step.
    pub text: String,
}

impl RowRefs {
    /// The groups and the flag `twice`, if the part names them.
    pub const fn known(&self) -> Option<(&RowGroups, bool)> {
        match self {
            Self::Groups { groups, twice } => Some((groups, *twice)),
            Self::Unset | Self::Any => None,
        }
    }

    /// An empty part: no group, no second wait.
    pub const fn none() -> Self {
        Self::Groups {
            groups: BTreeMap::new(),
            twice: false,
        }
    }

    /// Adds the groups of `o`. Returns true if the part grows.
    pub fn join(&mut self, o: &Self) -> bool {
        match (&mut *self, o) {
            (_, Self::Unset) | (Self::Any, _) => false,
            (Self::Unset, x) => {
                *self = x.clone();
                true
            }
            (Self::Groups { .. }, Self::Any) => {
                *self = Self::Any;
                true
            }
            (
                Self::Groups {
                    groups: a,
                    twice: ta,
                },
                Self::Groups {
                    groups: b,
                    twice: tb,
                },
            ) => {
                let mut grew = false;
                for (g, steps) in b {
                    let e = a.entry(*g).or_default();
                    for x in steps {
                        grew |= e.insert(x.clone());
                    }
                }
                if *tb && !*ta {
                    *ta = true;
                    grew = true;
                }
                grew
            }
        }
    }

    /// Adds group `a` with the first step `step`.
    pub fn add(&mut self, a: weft_ir::AdtId, step: Option<RowStep>) {
        let mut groups = BTreeMap::new();
        groups.insert(a, std::iter::once(step).collect());
        let _ = self.join(&Self::Groups {
            groups,
            twice: false,
        });
    }

    /// Notes that the body can wait at such a node more than once.
    pub fn twice(&mut self) {
        let _ = self.join(&Self::Groups {
            groups: BTreeMap::new(),
            twice: true,
        });
    }

    /// Makes the part [`RowRefs::Any`].
    pub fn any(&mut self) {
        *self = Self::Any;
    }
}

/// The order of the operations of one effect on the paths of a body (the
/// runs of the clauses at a call, track P).
///
/// For each pair of performs of the effect on one path, the first is in
/// `lead` and the second is in `follow`. The first perform of each path is
/// in `first`.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct OpOrder {
    /// The operations (`OpIdx`) that can be the first perform of the effect
    /// on a path.
    pub first: BTreeSet<u32>,
    /// The operations that a perform of the effect can come after.
    pub lead: BTreeSet<u32>,
    /// The operations that can come after a perform of the effect.
    pub follow: BTreeSet<u32>,
}

impl OpOrder {
    /// The order of `self`, then `other` on one path, or the two in the
    /// other order: each operation of the two can lead and follow.
    #[must_use]
    pub fn both(&self, other: &Self) -> Self {
        let all: BTreeSet<u32> = self.all().chain(other.all()).collect();
        Self {
            first: all.clone(),
            lead: all.clone(),
            follow: all,
        }
    }

    /// Each operation of `self`.
    pub fn all(&self) -> impl Iterator<Item = u32> + '_ {
        self.first
            .iter()
            .chain(&self.lead)
            .chain(&self.follow)
            .copied()
    }
}

/// How the two places of a pair of [`Summary::self_kept`] can conflict. The
/// first place of the pair is always a place that code changes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum Clash {
    /// A live reference points into the second place: the change can make
    /// the reference invalid (W0301 in one body).
    Ref,
    /// A task and other code have the two places at the same time: a data
    /// race if the places overlap (W0405 in one body).
    Task,
    /// A call in the body gets the two places as separate arguments: the
    /// rule of the arguments of a call (W0312 in one body).
    Call,
}

impl Clash {
    /// The root of the second place in `call_arg`.
    #[must_use]
    pub const fn root(self) -> u32 {
        match self {
            Self::Ref => crate::roots::KEPT,
            Self::Task => crate::roots::KEPT_TASK,
            Self::Call => crate::roots::KEPT_CALL,
        }
    }
}

/// The parts of a summary (`docs/ir.md` 6.7).
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Summary {
    /// Places that the body changes, each with the callee root index of the
    /// parameter that it names (`call_mut`).
    pub muts: Vec<(IPlace, u32)>,
    /// Places that a closure that the body gives back or stores changes when
    /// it runs (issue #187 for `muts`). They are only in the row (W0701,
    /// `to_effect_sig`): a call of the body does not change them. The run
    /// of the closure changes them.
    pub row_muts: Vec<(IPlace, u32)>,
    /// Places that the body reads.
    pub reads: Vec<IPlace>,
    /// Places that the body frees.
    pub frees: Vec<IPlace>,
    /// Places that the body gives to code that it does not know.
    pub lends: Vec<IPlace>,
    /// The operations that the body performs.
    pub performs: BTreeSet<Perform>,
    /// The effects of [`Summary::performs`] (through `CapIface::Row`) that
    /// the body performs at most once on each path. An effect that is not
    /// here can be performed more than once: a clause of a handler of a
    /// caller can run more than once at the call.
    pub perform_once: BTreeSet<String>,
    /// The effects of [`Summary::performs`] (through `CapIface::Row`) that
    /// the body performs on each path that returns. An effect that is not
    /// here can be performed zero times.
    pub perform_sure: BTreeSet<String>,
    /// The effects of [`Summary::performs`] (through `CapIface::Row`) that
    /// the body performs two times or more on each path that returns.
    pub perform_twice: BTreeSet<String>,
    /// For each effect of [`Summary::performs`] (through `CapIface::Row`),
    /// the order of its operations on the paths of the body. An effect
    /// that is not here can perform each operation first, last and after
    /// another operation.
    pub perform_order: BTreeMap<String, OpOrder>,
    /// The pairs `(e, f)` of different effects of [`Summary::performs`]
    /// (through `CapIface::Row`): a path of the body can perform `f` after
    /// it performs `e`. The effects of [`Summary::perform_loose`] have no
    /// pair here.
    pub perform_after: BTreeSet<(String, String)>,
    /// The effects of [`Summary::performs`] (through `CapIface::Row`) that
    /// the body can perform before and after each other effect.
    pub perform_loose: BTreeSet<String>,
    /// The body never returns: each path performs `fail` (a clause of
    /// `Fail.fail` cannot resume, W0504) or calls a function that never
    /// returns. A call of the body has no normal successor.
    pub no_return: bool,
    /// The effects of [`Summary::performs`] (through `CapIface::Row`) that
    /// the body performs on each path before it can abort, and before it
    /// returns. A clause of a handler of such an effect at a call runs
    /// before each abort of the callee.
    pub perform_early: BTreeSet<String>,
    /// The effects of [`Summary::performs`] (through `CapIface::Row`) that
    /// the body performs two times or more on each path before it can
    /// abort. A `perform` of the effect itself does not count as an abort
    /// here. So if each clause of a handler of such an effect at a call
    /// resumes and cannot abort, the clauses run two times before each
    /// abort of the callee.
    pub perform_twice_early: BTreeSet<String>,
    /// The effects of [`Summary::performs`] (through `CapIface::Row`) that
    /// are only in the row (issue #187): a closure that the body gives back
    /// or stores performs them when it runs, and the body does not. A call
    /// of the function gives them to the row of the caller, but runs no
    /// clause of them and cannot abort through them.
    pub row_only: BTreeSet<String>,
    /// The ways the body can abort.
    pub aborts: BTreeSet<Abort>,
    /// The body can resume a `multi` continuation more than once.
    pub multi: bool,
    /// The body can resume more than once with no effect of its row that
    /// says so (a call of an unknown function value): the `multi` part of
    /// the `EffectSig` of today.
    pub unknown_multi: bool,
    /// The function values of the interface that the body runs.
    pub runs: Vec<Run>,
    /// The tasks that the body starts in a scope that it does not own
    /// (stage F18 fills this part).
    pub tasks: Vec<u32>,
    /// The entries of `tasks` whose task ends before the body returns, on
    /// each path (a `join` in the body). An abort of the body can leave the
    /// task running.
    pub tasks_ended: BTreeSet<u32>,
    /// The interface places that each task of `tasks` changes and reads (hole
    /// hunt round 26): a closure that runs this closure, and then a value of
    /// its own interface, runs the value while the task runs (`Run::during`).
    pub task_uses: std::collections::BTreeMap<u32, Wait>,
    /// The body can start a pinned task (a task that captures a
    /// nonportable value, writes through a reference that is not `@ uniq`,
    /// or runs code that the analysis does not follow), or it calls a
    /// function that can: a task that runs the body is pinned too (part
    /// `pins` of the signature, plan stage F18).
    pub pins: bool,
    /// The task handles of the interface (parameters of a function,
    /// captures of a closure) that the body joins on each path to its
    /// `Return` (a must part; plan stage F18, O3-9): a run node ends their
    /// tasks.
    pub joins: BTreeSet<u32>,
    /// The task handles of the interface that the body joins on each path
    /// where an abort leaves it (a must part; follow-up F19.3, E-1). A call
    /// ends the task of a handle of `joins` at its `Main` node only if the
    /// handle is here too; else at its `Ret` node, because an abort of the
    /// call can leave the task running.
    pub abort_joins: BTreeSet<u32>,
    /// The effects that a task of the body (or of a callee) performs
    /// through a handler of a caller (plan stage F19): a call where a
    /// handler of this task handles such an effect is W0314.
    pub task_effects: BTreeSet<String>,
    /// The tasks that can run while the body waits at an operation that a
    /// handler of a caller handles (follow-up F19.5, issue #50): for each
    /// effect, the interface places that such tasks change and read. The
    /// operation is a perform through the row (also a `fail` and a
    /// timeout), a call of a callee or a run of a value that waits there, or
    /// a run of a value that starts a task before such an operation of the
    /// callee. A key with no places says that a task runs there, but that
    /// it accesses no place of the interface. A call that runs a clause of a
    /// local handler of the effect gives these places to the tasks of the
    /// call that run while the clause runs
    /// (`factgen::templates::wait_tasks`).
    pub waits: std::collections::BTreeMap<String, Wait>,
    /// The value of `_0`.
    pub ret: Ret,
    /// The values that the body writes behind a reference parameter.
    pub stores: Vec<Store>,
    /// The type parameters of the values that the body drops.
    pub drops: BTreeSet<u32>,
    /// The type parameters of the values that the body holds across a node
    /// that can abort or resume more than once.
    pub holds: BTreeSet<u32>,
    /// The type parameters of `holds` whose value the body can lose in an
    /// abort that a handler of the body or of a callee catches: the call does
    /// not abort then (hole hunt round 18).
    pub lost: BTreeSet<u32>,
    /// The type parameters of the values that a `fork` branch of the body
    /// captures (plan stage F20, OL-NR-ptrfork): the branch runs on another
    /// thread, so a nonportable type argument is W0401 at a call.
    pub forks: BTreeSet<u32>,
    /// The type parameters of the values that the body moves: a `!Move` type
    /// argument is W0604 at a call (hole hunt round 84, issue #54).
    pub relocates: BTreeSet<u32>,
    /// The type parameters of `holds` whose value the body holds at a node
    /// that can resume more than once: each resume runs with a copy, so a
    /// `!Move` type argument is W0503 at a call (hole hunt round 84).
    pub copied: BTreeSet<u32>,
    /// A value of a type parameter that the body holds while it runs a value
    /// of the interface (the parameter, or the capture with `true`) that can
    /// abort or resume more than once: `let a = f(); g(); h(a)`. The body does
    /// not know what `g` does, so a call checks the value that it gives (hole
    /// hunt round 84).
    pub held_over: BTreeSet<(u32, (u32, bool))>,
    /// The captures and upvars that the body uses.
    pub uses: BTreeSet<u32>,
    /// The captures and upvars that the body moves.
    pub moves: BTreeSet<u32>,
    /// The captures and upvars that the body gives a whole new value on each
    /// path to its `Return` (a must part).
    pub rebinds: BTreeSet<u32>,
    /// In the summary of a closure with `rebinds`: the places that the body
    /// changes or lends after it gives a capture its new value (on some
    /// path). A call gives the new values at `Ret`, and these changes there
    /// too, so the new value of a capture sees them.
    pub late_muts: Vec<(IPlace, u32)>,
    /// The captures of `rebinds` that can get a store into a part (`h.r = b`)
    /// after the last whole new value (on some path). A call adds the part
    /// `puts` of these to the new value (hole hunt round 57).
    pub late_parts: BTreeSet<u32>,
    /// The references that the body puts into an interface place: for a
    /// closure, a capture, a part of it, or a place behind a reference (the
    /// heap slots of the body at its `Return`); for a function, a place of
    /// an `rc` object, and the environments of the function values that it
    /// puts behind a reference (stage F13; the part `stores` has the other
    /// references of a function). Each entry is the place and the places
    /// that the references there can point into. A place of a local of the
    /// body of a closure is the `Frame` root.
    pub puts: Vec<(IPlace, Vec<IPlace>)>,
    /// The places of references that the body leaves behind a reference
    /// parameter, in an `rc` object or in a capture at its `Return`, and
    /// that a change of the body after the store can make invalid
    /// (`b.one = Some(&b.e[0]); b.e.push(1)`, hole hunt round 19).
    pub stale: BTreeSet<IPlace>,
    /// The places of references that the body leaves there, and that one
    /// more run of the body makes invalid, with no new value for the place
    /// (`b.e.push(1); b.refs.push(&b.e[0])`, hole hunt round 19).
    pub stale_again: BTreeSet<IPlace>,
    /// The places behind a reference parameter that the body changes before
    /// it reads references behind the same parameter (`b.e.push(1);
    /// print(b.refs[0])`, hole hunt round 19). The body does not know what
    /// the caller has there: the caller must not give a value with a
    /// reference that such a change makes invalid (W0312).
    pub self_read: BTreeSet<IPlace>,
    /// The function values that the body puts into an interface place (a
    /// place behind a reference parameter, in an `rc` object, a capture):
    /// the function values of the heap slots of the body at its `Return`
    /// (stage F13). The places that their environments point into are in
    /// `puts`. A run node gives the place of the caller these values.
    pub put_fns: Vec<(IPlace, Vec<RetFn>)>,
    /// The body can put more than one function value into a place of
    /// `put_fns` ([`super::AbsVal::many`]).
    pub put_many: bool,
    /// The reference parameters that are `@ uniq`.
    pub uniq_needs: BTreeSet<u32>,
    /// Each change of the body is below its first parameter (`writes_via`
    /// at a method call).
    pub only_self: bool,
    /// The interface of each parameter: its name, its callee root index
    /// (`call_arg`), and its stated `in` place (`param_in`).
    pub params: Vec<ParamIface>,
    /// The body can give a place of its own frame (a local of the body or
    /// of a callee) to an operation of a caller, also through a callee
    /// (plan stage F15): a local clause that a call runs can get a
    /// reference into the callee frame (`clause::given`).
    pub gives_frame: bool,
    /// In a closure body: the places below a parameter or a capture that the
    /// body can give
    /// to an operation through a captured capability. The clause that a run
    /// of the closure runs gets them (`clause::given`).
    pub gives: Vec<IPlace>,
    /// The interface places that the references in the frame of the body
    /// can point into, where a run of a value of the interface gets a
    /// place of the frame (issue #171: `let s = [u]; f(&s)`). A run node
    /// gives them to its frame root: a value that gets the frame reaches
    /// them through it (`transfer::held_at`).
    pub frame_held: Vec<IPlace>,
    /// The `rc` groups that the frames of the body hold a reference into
    /// across a `multi` operation of a handler of a caller ([`RowRefs`]).
    pub row_refs: RowRefs,
    /// The body changes a place of a caller that it names through a
    /// reference of the result of an operation of a caller (stage R0h): a
    /// call whose local clause gives the callee a reference changes the
    /// places that the clause gives back (`clause::Handlers::back`).
    pub caller_muts: bool,
    /// The body reads a place of a caller that it names through the result of
    /// an operation of a caller (hole hunt round 82). An operation itself is
    /// no such read: the caller knows what its clause reads.
    pub caller_reads: bool,
    /// The body runs a function value that it does not know: code of a
    /// caller that is no value of its interface (a value from an `rc`
    /// object, the result of an extern function), also through a callee
    /// (plan stage R0i fix). It does not depend on the `multi` operations
    /// of the program, as `unknown_multi` does. W0118 reads it
    /// (`factgen::checks`, the part `reaches` of the old inference).
    pub unknown_runs: bool,
    /// The places of `lends` that code of a caller other than an operation
    /// of the row gets (the inferred part `lends`, follow-up F13.2). A call
    /// that runs a local clause for each effect of the row lends only these
    /// (plan stage F15): it runs the clauses itself.
    pub code_lends: Vec<IPlace>,
    /// The re-entrant parameters (plan stage R0z C10): the parameters of a
    /// function item whose value gets, at a run node of the root body, a
    /// closure that calls the function again with the same value (the self
    /// form, `reentry::self_code`). The body has no note for the task run
    /// of that closure. So a call of the function must give such a parameter
    /// an inert value, or the call notes the reason of main
    /// (`reentry::reentry_args`). Only a function item has this part.
    pub reentry: BTreeSet<u32>,
    /// The row bounds of the parameters (ADR 0014, W0705): for a function
    /// position with no row in a parameter, the path to it from the
    /// parameter, and the effects that the value there can perform through
    /// its row. The body gives such a value to a place whose declared type
    /// states a row. A call checks the argument at the path against the
    /// bound. A path with a [`BoundStep::Any`] step stands for each function
    /// position below it.
    pub row_bounds: RowBounds,
    /// For a closure body (stage ALIASRUN): each pair of a place that the
    /// body changes and a place that a reference of the body points into
    /// while it is live across that change, with roots that the body sees
    /// as separate (a capture and a parameter). A caller can give the
    /// closure a parameter that aliases its capture: then the change can
    /// make the reference invalid. A node that runs the closure checks each
    /// pair with its σ (W0312).
    ///
    /// With [`Clash::Task`], a task of the body has one place of the pair
    /// and code that can run at the same time has the other one.
    ///
    /// For a function: the pairs of a place of a parameter and a place in an
    /// `rc` group (`f(&w.v, w)`). The call checks two parameters with the
    /// rule of its arguments.
    pub self_kept: Vec<(IPlace, IPlace, Clash)>,
    /// As [`Summary::self_kept`], for a change through one capture and a
    /// live reference in another capture. The node that makes the closure
    /// knows the values of the captures. If one of them comes from a
    /// parameter of the maker, only the caller of the maker knows that the
    /// two places are one (`|q| || { v.push(1); print(q) }`): the pair goes
    /// to the part `self_kept` of the maker.
    pub cap_kept: Vec<(IPlace, IPlace, Clash)>,
    /// The parameters whose function value the body can use more than one
    /// time, where one use at least is a copy that it gives back or stores:
    /// a later run of the copy is a use too (`fn f(g: fn()) -> (fn(), fn())
    /// { (g, g) }`, `fn f(g: fn()) -> fn() { g(); g }`). A caller must not
    /// give a `once` closure there (W0502).
    pub dups: Vec<u32>,
    /// The places of the operations that a handler of a caller handles.
    pub op_places: OpPlaces,
    /// The results of runs of values of the interface that the body holds
    /// across code of a caller, where the result type names a type
    /// parameter (plan stage R0z GENERIC, gret). The body gives no error for
    /// them: a call checks them with its type arguments.
    pub held_results: BTreeSet<HeldResult>,
}

/// A result of a run of a value of the interface that a generic body holds
/// across code of a caller (part `held_results`, plan stage R0z GENERIC).
///
/// The result type names a type parameter. If a call gives a type argument
/// that holds a reference, the result can point into a place of the caller
/// that the code changes. The call then compares what the value of `from`
/// gives back with what the values of `across` change (W0312).
#[derive(Clone, Debug, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct HeldResult {
    /// The value whose result the body holds: the parameter, or the capture
    /// with `true`.
    pub from: (u32, bool),
    /// The type of the result, in the terms of the body.
    pub ty: TyId,
    /// The values of the interface that run while the body holds the result
    /// (the parameter, or the capture with `true`).
    pub across: BTreeSet<(u32, bool)>,
    /// Other code of a caller runs while the body holds the result: an
    /// operation of a handler of a caller, a task, or code of a caller that
    /// is no value of the interface.
    pub other: bool,
    /// What other threads do while a thread changes the result.
    pub threads: Threads,
}

/// The values of the interface that other threads use while one thread changes a
/// result (hole hunt round 31).
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash, PartialOrd, Ord)]
pub struct Threads {
    /// The values that can run on another thread: what they read must not
    /// overlap the result, too.
    pub reads: BTreeSet<(u32, bool)>,
    /// The values whose results another thread uses
    /// (`s.spawn(|| m().push(1)); print(n()[0])`).
    pub with: BTreeSet<(u32, bool)>,
    /// Two tasks use the result of the value itself, and one changes it. The two
    /// runs can get separate places (`TaskHow::apart`, a parallel step).
    pub twice: bool,
}

impl Threads {
    /// True if no other thread uses a value.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.reads.is_empty() && self.with.is_empty() && !self.twice
    }

    /// Adds the values of `more`.
    pub fn join(&mut self, more: &Self) {
        self.reads.extend(more.reads.iter().copied());
        self.with.extend(more.with.iter().copied());
        self.twice |= more.twice;
    }
}

/// One step of the path of a row bound (ADR 0014).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub enum BoundStep {
    /// A field of a struct, or a part of a tuple.
    Field(u32),
    /// A variant of an enum: the next step is a field of its payload.
    Variant(u32),
    /// The target of a reference, a `Box` or an `Rc`.
    Deref,
    /// An element of a `Vec`, an array or a slice.
    Elem,
    /// Each function position at or below the place (a path that the body
    /// does not know).
    Any,
}

/// The row bounds of a summary: a key is a parameter and a path in it.
pub type RowBounds = BTreeMap<(u32, Vec<BoundStep>), BTreeSet<String>>;

/// Joins the row bounds `o` into `out`. Returns true if `out` changed.
///
/// A key of `o` that `out` does not have comes in, and the effects of a key
/// of both are the intersection. The join only makes the bounds stronger,
/// and a bound has a finite set of effects, so a fixpoint ends.
pub fn join_bounds(out: &mut RowBounds, o: &RowBounds) -> bool {
    let mut grew = false;
    for (k, es) in o {
        match out.get_mut(k) {
            None => {
                out.insert(k.clone(), es.clone());
                grew = true;
            }
            Some(mine) => {
                let before = mine.len();
                mine.retain(|e| es.contains(e));
                grew |= mine.len() != before;
            }
        }
    }
    grew
}

/// The interface of one parameter.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ParamIface {
    /// The name of the parameter.
    pub name: String,
    /// The callee root index (`crate::roots`): a parameter with an
    /// `in` place has the root of the parameter of its place.
    pub root: u32,
    /// The stated `in` place of a reference parameter.
    pub in_place: Option<IPlace>,
}

impl Summary {
    /// True if the result (or a function value that the body runs, or an
    /// operation of a handler of a caller) can point into the frame of the body: then the frame root of a run node
    /// ends at its `FrameEnd`.
    pub fn ret_in_frame(&self) -> bool {
        self.runs
            .iter()
            .any(|r| r.args.iter().any(IPlace::in_frame))
            || self.op_places.given.iter().any(IPlace::in_frame)
            || self
                .puts
                .iter()
                .any(|(_, ps)| ps.iter().any(IPlace::in_frame))
            || self.ret.places.iter().any(IPlace::in_frame)
            || self.ret.flows.iter().any(IPlace::in_frame)
            || self
                .ret
                .parts
                .iter()
                .any(|(_, ps, _)| ps.iter().any(IPlace::in_frame))
    }

    /// True if the body can abort.
    pub fn can_abort(&self) -> bool {
        !self.aborts.is_empty()
    }

    /// True if the part `part` of the relation table `RELS` has content. The
    /// match is exhaustive: each part that `RELS` names has a field here.
    pub fn has(&self, part: Part) -> bool {
        match part {
            Part::Muts => !self.muts.is_empty(),
            Part::Reads => !self.reads.is_empty(),
            Part::Frees => !self.frees.is_empty(),
            Part::Lends => !self.lends.is_empty(),
            Part::Performs => !self.performs.is_empty(),
            Part::Aborts => !self.aborts.is_empty(),
            Part::Multi => self.multi,
            Part::Runs => !self.runs.is_empty(),
            Part::Tasks => !self.tasks.is_empty(),
            Part::Ret => {
                !self.ret.places.is_empty()
                    || !self.ret.parts.is_empty()
                    || !self.ret.flows.is_empty()
                    || !self.ret.fns.is_empty()
            }
            Part::Stores => {
                !self.stores.is_empty() || !self.puts.is_empty() || !self.put_fns.is_empty()
            }
            Part::Drops => !self.drops.is_empty(),
            Part::Holds => !self.holds.is_empty(),
            Part::UsesMoves => !self.uses.is_empty() || !self.moves.is_empty(),
            Part::Rebinds => !self.rebinds.is_empty(),
            Part::UniqNeeds => !self.uniq_needs.is_empty(),
            Part::OnlySelf => self.only_self,
        }
    }
}

/// The summary of each function that a call can run, and of each closure.
///
/// The functions are keyed by the function of the IR, the closures by the
/// closure of a component (`super::summarize::closure`). A function with no
/// summary has the reason (a later stage gives it).
#[derive(Clone, Debug, Default)]
pub struct Summaries {
    /// The summary of each function, or why it has none.
    by_fn: std::collections::HashMap<weft_ir::FnId, Result<Summary, &'static str>>,
    /// The summary of each closure of the component that the fact generator
    /// emits.
    by_closure: std::collections::HashMap<weft_ir::ClosureId, Summary>,
    /// The variables that a closure changes ([`Self::changed_vars`]).
    changed: std::cell::OnceCell<std::collections::HashSet<VarKey>>,
}

/// A variable that a closure captures: its body, its local, and for a value
/// in the environment of a closure body its field.
pub(crate) type VarKey = (weft_ir::BodyId, weft_ir::LocalId, Option<u32>);

impl Summaries {
    /// The summary of function `f`.
    ///
    /// # Errors
    ///
    /// Returns why `f` has no summary yet.
    pub fn get(&self, f: weft_ir::FnId) -> Result<&Summary, &'static str> {
        match self.by_fn.get(&f) {
            Some(Ok(s)) => Ok(s),
            Some(Err(why)) => Err(why),
            None => Err("a call of a function with no summary"),
        }
    }

    /// Gives function `f` the summary `s`, or the reason why it has none.
    pub fn insert(&mut self, f: weft_ir::FnId, s: Result<Summary, &'static str>) {
        self.by_fn.insert(f, s);
    }

    /// The summary of closure `c`.
    ///
    /// # Errors
    ///
    /// Returns why `c` has no summary.
    pub fn closure(&self, c: weft_ir::ClosureId) -> Result<&Summary, &'static str> {
        self.by_closure
            .get(&c)
            .ok_or("a call of a closure with no summary")
    }

    /// Gives closure `c` the summary `s`.
    pub fn insert_closure(&mut self, c: weft_ir::ClosureId, s: Summary) {
        self.by_closure.insert(c, s);
        self.changed.take();
    }

    /// The variables that a closure with a summary changes through a `Kept`
    /// or a `ByRef` capture.
    pub(crate) fn changed_vars(&self, p: &weft_ir::Program) -> &std::collections::HashSet<VarKey> {
        self.changed.get_or_init(|| {
            let mut out = std::collections::HashSet::new();
            for (c, s) in &self.by_closure {
                for (m, _) in &s.muts {
                    let IRoot::Capture(k) = m.root else { continue };
                    if let Some((b, src)) = super::apply::capture_var(p, *c, k as usize) {
                        out.insert(super::apply::var_key(b, &src));
                    }
                }
            }
            out
        })
    }

    /// True if a closure has a summary.
    pub fn has_closures(&self) -> bool {
        !self.by_closure.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn set(es: &[&str]) -> BTreeSet<String> {
        es.iter().map(|e| (*e).to_string()).collect()
    }

    #[test]
    fn a_join_of_row_bounds_keeps_the_common_effects() {
        let key = (0, vec![BoundStep::Field(1)]);
        let mut a = RowBounds::new();
        a.insert(key.clone(), set(&["Aux", "Tick"]));
        let mut b = RowBounds::new();
        b.insert(key.clone(), set(&["Aux"]));
        b.insert((1, vec![BoundStep::Any]), set(&[]));
        assert!(join_bounds(&mut a, &b));
        assert_eq!(a.get(&key), Some(&set(&["Aux"])));
        assert_eq!(a.get(&(1, vec![BoundStep::Any])), Some(&set(&[])));
        // The bounds are stable now: a second join changes nothing.
        assert!(!join_bounds(&mut a, &b));
    }
}
