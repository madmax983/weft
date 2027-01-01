//! The fact tables that the rules query.
//!
//! Semantic analysis writes one [`FnFacts`] per function. The Datalog engine runs
//! `spec/weft.dl` over these facts. The production checker reads the same facts.
//! Both produce a [`Violations`] value, and the two values must be equal.
//!
//! A function body, each closure body and each handler clause is one connected
//! component of the control-flow graph. All components share the place and
//! variable tables.

use std::collections::{BTreeSet, HashMap};

pub use weft_syntax::ast::Span;
pub use weft_verified::modes::Modes;
pub use weft_verified::places::{Step, StepKind};

/// The ids of the facts. They are defined in the verified code
/// (`weft_verified::ids`), so that the verified copy of the row form
/// ([`FnFacts::rows`]) can read them. Each id is a `u32` index into its
/// table: [`NodeId`] a node of the control-flow graph, [`VarId`] a
/// variable (a local, a parameter, a temporary or a hidden value),
/// [`PlaceId`] an interned place, [`RootId`] a place root, [`CapId`] a
/// capability that a local handler creates, [`TaskId`] a spawned task or a
/// fork branch, and [`HandlerId`] a `handle` expression.
pub use weft_verified::ids::{CapId, HandlerId, NodeId, PlaceId, RootId, TaskId, VarId};

/// The tests of the last step of a wildcard place. They are verified
/// (`weft_verified::tables`), because the row form of the facts reads them.
pub use weft_verified::tables::{is_one_step, is_wild_step};

/// The kinds of roots and tasks. They are in the verified crate, because the
/// verified input flags (`weft_verified::tables::param_rooted`,
/// `weft_verified::tables::task_flags`) read them.
pub use weft_verified::tables::{RootKind, TaskKind};

/// The last step of a wildcard place. A wildcard place stands for any place at or
/// below its parent. No type has a field with this id.
pub const WILD: Step = Step {
    kind: StepKind::Field { id: u32::MAX },
    unstable: true,
};

/// The first field id of the steps of one-place wildcard places ([`wild_one`]).
/// No type has a field with such an id.
const ONE_FIRST: u32 = weft_verified::tables::ONE_FIRST;

/// The last step of the one-place wildcard place `inst`.
///
/// Such a place stands for one place at or below its parent: the place that
/// one reference points to, such as the result of one call. All places at or
/// below it are inside that one place. Two different instances can be the same
/// place, as two wildcard places can.
pub const fn wild_one(inst: u32) -> Step {
    Step {
        kind: StepKind::Field {
            id: ONE_FIRST + inst % (u32::MAX - ONE_FIRST),
        },
        unstable: true,
    }
}

/// A place root.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Root {
    /// The name, as shown in diagnostics.
    pub name: String,
    /// The kind.
    pub kind: RootKind,
}

/// An interned place: a root plus steps. It is the verified record
/// `weft_verified::tables::TPlace` itself: [`FnFacts::tables`] gives the
/// verified checks the list [`FnFacts::places`] as it is, with no copy
/// (trusted-base item T3, `docs/plan/trusted-base.md`).
pub use weft_verified::tables::TPlace as PlaceInfo;

/// The flags of a variable that the verified checks read
/// (`weft_verified::tables::VarFlags`), and the record of a handler that
/// the verified rules of the effect names read
/// (`weft_verified::eff_names::THandler`).
pub use weft_verified::{eff_names::THandler, tables::VarFlags};

/// What a variable is.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum VarKind {
    /// A named local.
    Local,
    /// A parameter.
    Param,
    /// A temporary value inside an expression.
    Temp,
    /// The value of a block, held across the end of the block.
    BlockValue,
    /// The hidden iterator of a `for` loop.
    Iterator,
    /// A closure value.
    Closure,
    /// A captured continuation (`resume`).
    Continuation,
    /// A task handle.
    Task,
    /// A value that a generic function item can drop where the body uses the
    /// item as a value. The name is the item.
    Dropped,
    /// The value that a body gives back (`_0` of the IR, `docs/ir.md` 6.9).
    /// The name tells the frame: `the result` (a function), `the closure
    /// result`, `handled body value`, `scope body value` or `clause value`.
    Result,
}

/// A variable and its static properties.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct VarInfo {
    /// The name, as shown in diagnostics.
    pub name: String,
    /// The kind.
    pub kind: VarKind,
    /// The declaration.
    pub span: Span,
    /// The type, as shown in diagnostics.
    pub ty: String,
    /// The flags that the verified checks and the spec read: the value is
    /// linear (`linear`), its type declares `on abort` (`has_on_abort`), it
    /// is not `many` (`once`), its type is `!Move` (`immovable`), it is
    /// `@ uniq` (`uniq`), and it cannot cross threads (`nonportable`).
    /// [`FnFacts::tables`] gives this record to the verified checks as it is.
    pub flags: VarFlags,
    /// The value is a function value: a closure, a function parameter or a
    /// function item. A second call of a `once` function value is W0502.
    pub callable: bool,
    /// The type parameters that the flags of the value depend on in a
    /// generic body (`docs/ir.md` 6.7, plan stage F20). Empty for each value
    /// of a body that is not generic. No rule of the spec reads it.
    pub generic: Generic,
}

/// The type parameters that the flags of a value of a generic body depend on.
///
/// A caller can give them a type with the property (`docs/ir.md` 6.7, parts
/// `drops`, `holds` and `forks`). The fact generator of the core IR finds the
/// values of a type parameter that the body drops, holds or gives to a `fork`
/// branch with them.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Generic {
    /// The value is linear only through these type parameters. The fact
    /// generator clears `linear` after it finds the parts `drops` and
    /// `holds`.
    pub linear: Vec<u32>,
    /// The value is linear by its type, and parts of it are linear through
    /// these type parameters (a parameter `p: (A, T)` with a linear `T`).
    /// The type gives the check of the value itself. A caller can give a
    /// linear type argument for the parts, so the body drops or holds them
    /// with the value (parts `drops` and `holds`).
    pub parts: Vec<u32>,
    /// The value is linear, and it has `on abort` only if the type arguments
    /// of these type parameters have it (a `Task<T>` handle).
    pub on_abort: Vec<u32>,
    /// The value is nonportable if the type argument of one of these type
    /// parameters is.
    pub nonportable: Vec<u32>,
    /// The value is `!Move` if the type argument of one of these type
    /// parameters is.
    pub immovable: Vec<u32>,
}

impl Generic {
    /// No flag depends on a type parameter.
    pub const NONE: Self = Self {
        linear: Vec::new(),
        parts: Vec::new(),
        on_abort: Vec::new(),
        nonportable: Vec::new(),
        immovable: Vec::new(),
    };

    /// True if no flag depends on a type parameter.
    pub fn is_empty(&self) -> bool {
        self.linear.is_empty()
            && self.parts.is_empty()
            && self.on_abort.is_empty()
            && self.nonportable.is_empty()
            && self.immovable.is_empty()
    }
}

/// The mode that a value needs to cross threads.
///
/// It is `portable`, with any value on the other axes. A task can move to
/// another worker only if the join of the modes of its captures is a submode
/// of it (`pinned`, `stealable`).
pub const CROSSES_THREADS: Modes = Modes {
    aliased: true,
    nonportable: false,
    shared: true,
    once: true,
};

/// Returns the mode of a value on the axis of uniqueness: `uniq`, or `aliased`.
pub const fn uniqueness(uniq: bool) -> Modes {
    Modes {
        aliased: !uniq,
        ..weft_verified::modes::bottom()
    }
}

/// Returns true if the join of two values is `@ uniq`: a value that can be
/// either one is `@ uniq` only if both are. The verified join of the mode
/// lattice decides it.
pub const fn join_uniq(a: bool, b: bool) -> bool {
    !weft_verified::modes::join(&uniqueness(a), &uniqueness(b)).aliased
}

impl VarInfo {
    /// Returns the mode of the variable where a task captures it, on the axes
    /// of uniqueness and portability. A variable that the task writes
    /// through, with an aliased reference, is shared-mutable, so it is
    /// nonportable too (ADR 0006).
    pub const fn capture_mode(&self, writes: bool) -> Modes {
        Modes {
            aliased: !self.flags.uniq,
            nonportable: self.flags.nonportable || (writes && !self.flags.uniq),
            ..weft_verified::modes::bottom()
        }
    }

    /// Makes a plain `many`, portable, aliased variable.
    ///
    /// `callable` is true for a closure. A producer that knows the type sets
    /// `callable` itself.
    pub fn plain(
        name: impl Into<String>,
        kind: VarKind,
        span: Span,
        ty: impl Into<String>,
    ) -> Self {
        Self {
            name: name.into(),
            callable: kind == VarKind::Closure,
            kind,
            span,
            ty: ty.into(),
            flags: VarFlags {
                linear: false,
                has_on_abort: false,
                once: false,
                immovable: false,
                nonportable: false,
                uniq: false,
            },
            generic: Generic::NONE,
        }
    }
}

/// A node and what it does, for diagnostics.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct NodeInfo {
    /// The source location.
    pub span: Span,
    /// A short label, such as the callee name `push`.
    pub label: String,
    /// More text, such as the effect `mut(world.entities)`.
    pub detail: String,
    /// The kind of a node of the facts of the IR and its phase, such as
    /// `call ret` or `dead`. Empty in the old pipeline. The label of a call
    /// names the callee, as the old pipeline; tests and tools use the kind.
    pub kind: String,
    /// The IR location of the node, such as `b1 bb3`. Empty in the old
    /// pipeline.
    pub at: String,
}

/// The label of a node right after the end of a task. Semantic analysis gives
/// it the places that the task writes (`lends_mut`): the task can change them
/// at any time while it runs.
pub const TASK_END: &str = "task end";

/// The label of a node where a callee runs a function argument as a task.
///
/// The node comes after the call. Semantic analysis gives it what the run reads
/// and writes, and what the callee writes and reads while it runs (ADR 0006).
pub const ARG_TASK: &str = "task of the callee";

/// A task and its source location.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TaskInfo {
    /// The kind.
    pub kind: TaskKind,
    /// The closure that the task runs.
    pub span: Span,
}

/// A `handle` expression, for the root-handler rule.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HandlerInfo {
    /// The record that the verified rules of the effect names and the spec
    /// read: the handled effect (`effect`, `handler(H, E)`), and whether the
    /// handler is a root handler of `sim.run`, which W0802 checks
    /// (`sim_root`, `sim_root(H)`). A root handler forwards its effect
    /// whatever its clauses do. Other handlers forward through their clauses
    /// (`clause_performs`). [`FnFacts::eff_tables`] gives this record to the
    /// verified rules as it is.
    pub rec: THandler,
    /// The source location.
    pub span: Span,
}

/// The first parameter index of `uniq_param(P, I)` for a call in a closure.
///
/// The closure runs at node `P`. The index of such a call is this number plus
/// its position, so it is not the index of an argument of the call at `P`.
pub const CLOSURE_ARG: u32 = 1 << 16;

/// An argument of a call that a check of the spec looks at, for diagnostics:
/// W0203 (`arg_outside`), W0406 (`not_uniq`) and W0705 (`arg_effect_outside`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ArgSite {
    /// The call node.
    pub node: NodeId,
    /// The index of the parameter.
    pub index: u32,
    /// The argument.
    pub span: Span,
    /// The name of the callee.
    pub callee: String,
    /// The name of the parameter.
    pub param: String,
    /// The places that the parameter states with `in`, as text: `world.a[]`.
    pub needs: String,
    /// For a call inside a closure that runs at the node: the local that the
    /// closure gives to the parameter.
    pub via: Option<String>,
}

/// A receiving position of a function value whose type states a row, for the
/// diagnostics of `flow_effect_outside` (W0705, ADR 0014). This is not a
/// relation of the spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FlowSite {
    /// The node of `fn_flow_effect` and `flow_effect`.
    pub node: NodeId,
    /// The key of the position at the node.
    pub index: u32,
    /// The value that flows.
    pub span: Span,
    /// What gets the value, for the text: "the parameter `f` of `call`",
    /// "the field `f` of `S`", "the result of `mk`".
    pub what: String,
    /// The value is a value that the checker does not know: it counts each
    /// effect of the program.
    pub unknown: bool,
}

/// A place that states where a reference in it can point, for the diagnostics
/// of `ref_outside` (W0204, W0605). This is not a relation of the spec.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RefSite {
    /// The node of `ref_at` and `ref_in`. It has no edges: only `ref_outside`
    /// reads it.
    pub node: NodeId,
    /// What gets the reference.
    pub kind: RefKind,
    /// The places that the place states, as text: `v[]`.
    pub needs: String,
}

/// What gets a reference at a [`RefSite`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum RefKind {
    /// The function returns the reference, and its signature states the
    /// returned places (W0204). `env` is the root of the references that a
    /// handler of a caller gives, if the body has them.
    Return {
        /// The root of the references that a handler of a caller gives.
        env: Option<RootId>,
    },
    /// An assignment gives a place field of a `!Move` struct a new value
    /// (W0605).
    Field,
    /// A struct literal gives the place field `field` a value (W0605). The
    /// struct has no place yet, so the field states no place of the body.
    Literal {
        /// The name of the field.
        field: String,
    },
}

/// All facts of one function.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct FnFacts {
    /// The function name.
    pub name: String,
    /// The place roots.
    pub roots: Vec<Root>,
    /// The places. A parent comes before its children.
    pub places: Vec<PlaceInfo>,
    /// The variables.
    pub vars: Vec<VarInfo>,
    /// The nodes.
    pub nodes: Vec<NodeInfo>,
    /// The tasks.
    pub tasks: Vec<TaskInfo>,
    /// The `handle` expressions.
    pub handlers: Vec<HandlerInfo>,
    /// The name that the body can write for each user effect that its
    /// diagnostics can name (the effects of `escapes_at`, `declared_effect`,
    /// `clause_performs` and `handlers`): the identity (`main.a.Note`) and the
    /// written name (`a.Note`, or `util.Note` for a dependency `util`). An
    /// effect that the body cannot name has no written name. Diagnostics show
    /// these names. This is not a relation of the spec.
    pub effect_names: Vec<(String, String)>,
    /// The user effects of `effect_names` that the body can see but cannot
    /// write: a nearer name hides the first name of each path to them (a
    /// module `a` inside the module of the body hides the module `a` of the
    /// root). Diagnostics tell why they show the identity. This is not a
    /// relation of the spec.
    pub hidden_effects: Vec<String>,
    /// The places that go through a part that the module of the body cannot
    /// name, for example a private field of another module: each with the text
    /// that a diagnostic shows, in the order of the places. Another place
    /// shows its `display`. This is not a relation of the spec (ADR 0027).
    pub shown_places: Vec<(PlaceId, String)>,
    /// The same for the row of the signature: the smallest place around it that
    /// the signature can name. For a `pub` function each caller must be able
    /// to name it. W0703 proposes it.
    pub row_places: Vec<(PlaceId, String)>,
    /// The arguments that `arg_at`, `uniq_param` and `fn_arg_effect` name, for
    /// diagnostics. This is not a relation of the spec.
    pub arg_sites: Vec<ArgSite>,
    /// The places that `ref_at` and `ref_in` name, for diagnostics. This is not
    /// a relation of the spec.
    pub ref_sites: Vec<RefSite>,
    /// The receiving positions that `fn_flow_effect` and `flow_effect` name,
    /// for diagnostics. This is not a relation of the spec.
    pub flow_sites: Vec<FlowSite>,
    /// The number of local capabilities.
    pub caps: u32,

    /// `cfg_edge(P, Q)`.
    pub cfg_edge: Vec<(NodeId, NodeId)>,
    /// `points_into(R, Path)`.
    pub points_into: Vec<(VarId, PlaceId)>,
    /// `mutates_at(P, M)`.
    pub mutates_at: Vec<(NodeId, PlaceId)>,
    /// `reads_at(P, A)`.
    pub reads_at: Vec<(NodeId, PlaceId)>,
    /// `performs_at(P, Cap)`.
    pub performs_at: Vec<(NodeId, CapId)>,
    /// `performs_once_at(P, Cap)`: node `P` performs a `once` operation
    /// through `Cap`. The clause gets a `once` continuation and resumes `P`
    /// at most once. A node with `performs_at` and no such row is a `multi`
    /// point if `clause_multi(Cap)` holds.
    pub performs_once_at: Vec<(NodeId, CapId)>,
    /// `footprint(Cap, M)`.
    pub footprint: Vec<(CapId, PlaceId)>,
    /// `rebound_at(V, P)`.
    pub rebound_at: Vec<(VarId, NodeId)>,
    /// `uses(V, P)`.
    pub uses: Vec<(VarId, NodeId)>,
    /// `moved_at(V, P)`.
    pub moved_at: Vec<(VarId, NodeId)>,
    /// `scope_end(V, P)`.
    pub scope_end: Vec<(VarId, NodeId)>,
    /// `overwrites(V, P)`: node `P` gives a part of `V` a new value, and the old
    /// value of the part goes away.
    pub overwrites: Vec<(VarId, NodeId)>,
    /// `unset_at(V, P)`: node `P` declares `V` with no value.
    pub unset_at: Vec<(VarId, NodeId)>,
    /// `empty_at(V, P)`: node `P` gives `V` a new value with no linear part, such
    /// as `None`.
    pub empty_at: Vec<(VarId, NodeId)>,
    /// `unwound_at(V, P)`: an abort path leaves the scope of `V` at node `P`. The
    /// unwinder finishes `V`.
    pub unwound_at: Vec<(VarId, NodeId)>,
    /// `owner(Rt, V)`: the root place `Rt` holds the value of `V`.
    pub owner: Vec<(PlaceId, VarId)>,
    /// `moved_part(M, P)`: node `P` moves the value at place `M` out of its owner.
    pub moved_part: Vec<(PlaceId, NodeId)>,
    /// `rest_linear(V, P)`: node `P` moves a part of `V`, and another part of
    /// `V` can hold a linear value. The rest of `V` is still live.
    pub rest_linear: Vec<(VarId, NodeId)>,
    /// `renews_at(V, P)`: each run at node `P` of a clause that changes `V`
    /// moves `V` and then gives `V` a new value, on each path of the clause
    /// (ADR 0026). `V` is not moved after `P`, and the overwrite at `P` drops
    /// no live value.
    pub renews_at: Vec<(VarId, NodeId)>,
    /// `releases_at(P, M)`: node `P` can free the memory at place `M`, as a move
    /// out of its owner does. A `resume` does this for what a clause parameter
    /// points into.
    pub releases_at: Vec<(NodeId, PlaceId)>,
    /// `may_abort(P)`.
    pub may_abort: Vec<NodeId>,
    /// `multi_at(P)`.
    pub multi_at: Vec<NodeId>,
    /// `spared_at(V, P)`: an abort or a `multi` resume at node `P` does not
    /// reach `V`. Each handler that `P` suspends to is a local handler, and `V`
    /// lives outside its handled body.
    pub spared_at: Vec<(VarId, NodeId)>,
    /// `clause_multi(Cap)`: a clause of the handler behind `Cap` can resume a
    /// `multi` continuation more than once.
    pub clause_multi: Vec<CapId>,
    /// `body_multi(Cap)`: the computation that the handler behind `Cap` handles
    /// can resume a `multi` continuation more than once.
    pub body_multi: Vec<CapId>,
    /// `resumes_at(P, Cap)`: node `P` resumes the computation that the handler
    /// behind `Cap` handles.
    pub resumes_at: Vec<(NodeId, CapId)>,
    /// `clause_performs(H, E)`: a clause of handler `H` performs effect `E`
    /// through a handler outside `H`.
    pub clause_performs: Vec<(HandlerId, String)>,

    /// `has_signature()`.
    pub has_signature: bool,
    /// `declared_mut(D)`.
    pub declared_mut: Vec<PlaceId>,
    /// `declared_effect(E)`, closed under implication.
    pub declared_effect: Vec<String>,
    /// `escapes_at(P, E)`.
    pub escapes_at: Vec<(NodeId, String)>,
    /// `shared_root(S)`.
    pub shared_root: Vec<PlaceId>,

    /// `spawned_at(T, P)`.
    pub spawned_at: Vec<(TaskId, NodeId)>,
    /// `joined_at(T, P)`.
    pub joined_at: Vec<(TaskId, NodeId)>,
    /// `task_reads(T, A)`.
    pub task_reads: Vec<(TaskId, PlaceId)>,
    /// `task_writes(T, M)`.
    pub task_writes: Vec<(TaskId, PlaceId)>,
    /// `captures(T, V)`.
    pub captures: Vec<(TaskId, VarId)>,
    /// `mut_through(T, V)`.
    pub mut_through: Vec<(TaskId, VarId)>,
    /// `kept(T, Rt)`: task `T` keeps the variable at root place `Rt`. Its
    /// closure captures the variable, and the value is a copy value. The end of
    /// the variable leaves the value readable for `T`.
    pub kept: Vec<(TaskId, PlaceId)>,
    /// `spawns_in(T, U)`: task `U` starts inside the code of task `T`.
    pub spawns_in: Vec<(TaskId, TaskId)>,
    /// `opaque(T)`: task `T` runs code that the function cannot check for work
    /// stealing: a function value that it does not follow, or a callee that can
    /// start a pinned task.
    pub opaque: Vec<TaskId>,

    /// `call_mut(P, M, I)`.
    pub call_mut: Vec<(NodeId, PlaceId, u32)>,
    /// `call_arg(P, A, I)`.
    pub call_arg: Vec<(NodeId, PlaceId, u32)>,
    /// `lends_mut(P, M)`: the call at `P` gives `M` to a function value that can
    /// mutate through it.
    pub lends_mut: Vec<(NodeId, PlaceId)>,
    /// `writes_via(P, R)`: each mutation at node `P` is at or below the place
    /// that the reference `R` points to when `P` runs. `R` holds one reference.
    pub writes_via: Vec<(NodeId, VarId)>,
    /// `arg_at(P, I, A)`: the call at `P` gives parameter `I` a reference into
    /// `A`, and the parameter states an `in` place.
    pub arg_at: Vec<(NodeId, u32, PlaceId)>,
    /// `param_in(P, I, D)`: parameter `I` of the callee of the call at `P`
    /// states `in D`, in the places of the caller.
    pub param_in: Vec<(NodeId, u32, PlaceId)>,
    /// `uniq_param(P, I)`: parameter `I` of the callee of the call at `P` is a
    /// `@ uniq` reference. [`CLOSURE_ARG`] and more is a parameter of a call
    /// inside a closure that runs at `P`.
    pub uniq_param: Vec<(NodeId, u32)>,
    /// `arg_aliased(P, I)`: the argument for parameter `I` of the call at `P`
    /// can be aliased: it is not `@ uniq` there.
    pub arg_aliased: Vec<(NodeId, u32)>,
    /// `fn_arg_effect(P, I, E)`: the function argument for parameter `I` of the
    /// call at `P` performs `E`, and the parameter type states a row.
    pub fn_arg_effect: Vec<(NodeId, u32, String)>,
    /// `param_effect(P, I, E)`: the row of the type of parameter `I` of the
    /// callee of the call at `P` allows `E` (closed under implication).
    pub param_effect: Vec<(NodeId, u32, String)>,
    /// `fn_flow_effect(P, K, E)`: at node `P`, the function value at the
    /// receiving position `K` performs `E` through its row. A receiving
    /// position is a function type with a row in a declared type that gets a
    /// value (at any depth), or a row bound of a callee (ADR 0014).
    pub fn_flow_effect: Vec<(NodeId, u32, String)>,
    /// `flow_effect(P, K, E)`: the row of the receiving position `K` at `P`
    /// allows `E` (closed under implication).
    pub flow_effect: Vec<(NodeId, u32, String)>,
    /// `sim_run_at(P)`: node `P` runs `sim.run`, or makes a value that can run it.
    pub sim_run_at: Vec<NodeId>,
    /// `ref_at(P, A)`: node `P` gives a reference into `A` to a place that
    /// states where it can point: the result of a function that states its
    /// returned places, or a place field of a `!Move` struct.
    pub ref_at: Vec<(NodeId, PlaceId)>,
    /// `ref_in(P, D)`: the place that gets the reference at node `P` states
    /// `D`, in the places of the body.
    pub ref_in: Vec<(NodeId, PlaceId)>,
    /// `std_effect(E)`: `E` is a standard effect. The list holds the standard
    /// effects that the other relations name.
    pub std_effects: Vec<String>,

    /// `library()`.
    pub library: bool,
    /// `started()`: the runtime starts the body: `main` or a test of the root.
    pub started: bool,
    /// `no_runtime()`: the runtime handles no effect of the body. The program
    /// has no runtime, and the body is `main`.
    pub no_runtime: bool,

    /// The interning index of places: parent and step to child. `add_root` and
    /// `child` keep it current.
    pub place_index: HashMap<(PlaceId, Step), PlaceId>,
}

/// The tables of `$f` (`weft_verified::tables::Tables`): the fields that
/// are given, and each relation as a reference to the field of `$f` with
/// the same name. The compiler makes
/// sure that each field of the tables has a value, and the name of a
/// relation is written one time, so a relation cannot get another field.
macro_rules! tables {
    ($f:ident, Tables { $($given:ident: $value:expr,)* }) => {
        tables!(@rels $f, { $($given: $value,)* },
            cfg_edge, points_into, mutates_at, performs_at, performs_once_at, footprint,
            rebound_at, uses, moved_at, scope_end, overwrites, unset_at, empty_at, unwound_at, owner,
            moved_part, rest_linear, renews_at, releases_at, spared_at, resumes_at, spawned_at,
            captures, lends_mut, writes_via, call_arg, may_abort, multi_at, clause_multi,
            body_multi, reads_at, joined_at, task_reads, task_writes, mut_through, kept,
            spawns_in, opaque, declared_mut, shared_root, call_mut, arg_at, param_in,
            uniq_param, arg_aliased, ref_at, ref_in)
    };
    (@rels $f:ident, { $($given:ident: $value:expr,)* }, $($rel:ident),*) => {
        weft_verified::tables::Tables {
            $($given: $value,)*
            $($rel: &$f.$rel,)*
        }
    };
}

/// Returns true if step `s` names elements of a buffer: all of them, or one
/// side of a split.
const fn is_elems(s: &Step) -> bool {
    matches!(s.kind, StepKind::Elem | StepKind::Seg { .. })
}

impl FnFacts {
    /// The facts as they are, with typed ids, in the form that the
    /// verified code reads (`weft_verified::tables::Tables`). Each relation
    /// is the field of `FnFacts` with the same name (the macro `tables!`).
    /// The records are not copied field by field (trusted-base item T3):
    /// the places are [`FnFacts::places`] itself, the flags of each
    /// variable are its record [`VarInfo::flags`], and the kind of each root
    /// and task is its record `kind`.
    pub fn tables(&self) -> weft_verified::tables::Tables<'_> {
        tables!(
            self,
            Tables {
                nodes: self.nodes.len(),
                roots: self.roots.len(),
                tasks: self.tasks.len(),
                caps: self.caps as usize,
                places: &self.places,
                vars: self.vars.iter().map(|v| v.flags).collect(),
                root_kinds: self.roots.iter().map(|r| r.kind).collect(),
                task_kinds: self.tasks.iter().map(|t| t.kind).collect(),
            }
        )
    }

    /// The facts in the row form of the verified copies
    /// (`weft_verified::copies::FactRows`). The verified
    /// `weft_verified::tables::fact_rows` makes it from [`FnFacts::tables`]:
    /// each relation is the list of the indices of its facts, in the same
    /// order (`spec_rows_of`).
    pub fn rows(&self) -> weft_verified::copies::FactRows {
        weft_verified::tables::fact_rows(&self.tables())
    }

    /// The facts of the effect names as they are, in the form that the
    /// verified rules of the effect names read
    /// (`weft_verified::eff_names::EffTables`). Each field is the field of
    /// `FnFacts` with the same name. The record of each handler is its
    /// record [`HandlerInfo::rec`], by reference.
    pub fn eff_tables(&self) -> weft_verified::eff_names::EffTables<'_> {
        use weft_verified::eff_names::EffTables;
        EffTables {
            has_signature: self.has_signature,
            library: self.library,
            started: self.started,
            no_runtime: self.no_runtime,
            declared_effect: &self.declared_effect,
            escapes_at: &self.escapes_at,
            std_effects: &self.std_effects,
            handlers: self.handlers.iter().map(|h| &h.rec).collect(),
            clause_performs: &self.clause_performs,
            sim_run_at: &self.sim_run_at,
            fn_arg_effect: &self.fn_arg_effect,
            param_effect: &self.param_effect,
            fn_flow_effect: &self.fn_flow_effect,
            flow_effect: &self.flow_effect,
        }
    }

    /// Returns the place record.
    pub fn place(&self, p: PlaceId) -> &PlaceInfo {
        &self.places[p.index()]
    }

    /// Returns the name that the body can write for user effect `id`
    /// (see [`FnFacts::effect_names`]), or `None` if it has none.
    pub fn effect_name(&self, id: &str) -> Option<&str> {
        self.effect_names
            .iter()
            .find(|(e, _)| e == id)
            .map(|(_, w)| w.as_str())
    }

    /// Returns true if the body can see user effect `id` but cannot write a
    /// name for it (see [`FnFacts::hidden_effects`]).
    pub fn effect_hidden(&self, id: &str) -> bool {
        self.hidden_effects.iter().any(|e| e == id)
    }

    /// Returns the text of place `p` for a diagnostic: its display, or a text
    /// with no private name ([`FnFacts::shown_places`]).
    pub fn shown(&self, p: PlaceId) -> &str {
        Self::text_in(&self.shown_places, p).unwrap_or(&self.place(p).display)
    }

    /// Returns the text of place `p` for a `mut(..)` of the signature
    /// ([`FnFacts::row_places`]).
    pub fn row_text(&self, p: PlaceId) -> &str {
        Self::text_in(&self.row_places, p).unwrap_or(&self.place(p).display)
    }

    fn text_in(list: &[(PlaceId, String)], p: PlaceId) -> Option<&str> {
        let i = list.binary_search_by_key(&p, |x| x.0).ok()?;
        list.get(i).map(|x| x.1.as_str())
    }

    /// Returns the variable record.
    pub fn var(&self, v: VarId) -> &VarInfo {
        &self.vars[v.index()]
    }

    /// Returns the node record.
    pub fn node(&self, n: NodeId) -> &NodeInfo {
        &self.nodes[n.index()]
    }

    /// Returns true if the root of `p` needs a declaration to mutate.
    pub fn param_rooted(&self, p: PlaceId) -> bool {
        matches!(
            self.roots[self.place(p).root.index()].kind,
            RootKind::Param | RootKind::Group
        )
    }

    /// Adds a root and its root place. Returns the root place.
    pub fn add_root(&mut self, name: impl Into<String>, kind: RootKind) -> PlaceId {
        let name = name.into();
        let root = RootId(u32::try_from(self.roots.len()).unwrap_or(u32::MAX));
        self.roots.push(Root {
            name: name.clone(),
            kind,
        });
        self.push_place(PlaceInfo {
            root,
            parent: None,
            steps: Vec::new(),
            display: name,
            wild_base: None,
            one: None,
        })
    }

    /// Returns the child place of `parent` with one more step. Interns it.
    ///
    /// A place has one step for the elements of a buffer, however many slices
    /// are between: the rules compare two places step by step. So a stable
    /// element step (of a slice or an array) below an element step or a side of
    /// a split adds nothing: `v[]` names the elements of `&v[]` too. A side
    /// of a split of a slice takes the place of that step. It then does not
    /// say which side of an earlier split the slice is, so it aliases each one.
    pub fn child(&mut self, parent: PlaceId, step: Step, text: &str) -> PlaceId {
        let (parent, step) = match self.place(parent) {
            PlaceInfo {
                parent: Some(above),
                steps,
                ..
            } => match (steps.last(), step.kind) {
                (Some(l), StepKind::Elem) if !step.unstable && is_elems(l) => return parent,
                (Some(l), StepKind::Seg { .. }) if !step.unstable && is_elems(l) => (
                    *above,
                    Step {
                        unstable: l.unstable,
                        ..step
                    },
                ),
                _ => (parent, step),
            },
            _ => (parent, step),
        };
        if let Some(&p) = self.place_index.get(&(parent, step)) {
            return p;
        }
        let base = self.place(parent);
        let mut steps = base.steps.clone();
        steps.push(step);
        // A place below a wildcard place is still somewhere inside its base. A
        // place below a one-place wildcard place `b..` is a place inside that
        // one place: `(b..).x`.
        let display = match base.steps.iter().find(|s| is_wild_step(s)) {
            Some(w) if is_one_step(w) && base.is_one_place() => {
                format!("({}){}", base.display, text)
            }
            Some(w) if is_one_step(w) => format!("{}{}", base.display, text),
            Some(_) => base.display.clone(),
            None => format!("{}{}", base.display, text),
        };
        let id = PlaceId(u32::try_from(self.places.len()).unwrap_or(u32::MAX));
        let wild_base = base
            .wild_base
            .or_else(|| is_wild_step(&step).then_some(parent));
        let one = base.one.or_else(|| is_one_step(&step).then_some(id));
        let info = PlaceInfo {
            root: base.root,
            parent: Some(parent),
            steps,
            display,
            wild_base,
            one,
        };
        let id = self.push_place(info);
        self.place_index.insert((parent, step), id);
        id
    }

    /// Returns the wildcard place under `p`: any place at or below `p`.
    ///
    /// If `p` is already at or below a wildcard place `b..`, the result is the
    /// outermost one, `b..`. Each place at or below `p` is inside `b..`, so
    /// this set includes the set of `p..`. Thus no place has two wildcard
    /// steps, and a chain such as `cur = step(cur)` stops at `b..`.
    pub fn wildcard(&mut self, p: PlaceId) -> PlaceId {
        let base = self.wild_base(p).unwrap_or(p);
        self.child(base, WILD, "..")
    }

    /// Returns the one-place wildcard place `inst` under `p` ([`wild_one`]): one
    /// place at or below `p`. As with [`FnFacts::wildcard`], a place at or below
    /// a wildcard place `b..` gives a place under `b`, so no place has two
    /// wildcard steps.
    pub fn wildcard_one(&mut self, p: PlaceId, inst: u32) -> PlaceId {
        let base = self.wild_base(p).unwrap_or(p);
        self.child(base, wild_one(inst), "..")
    }

    /// Returns the outermost one-place wildcard place at or above `p`. Two places
    /// with the same one are inside one place.
    pub fn one_place_of(&self, p: PlaceId) -> Option<PlaceId> {
        self.place(p).one
    }

    /// Returns the parent of the outermost wildcard step on the path of `p`.
    /// `p` can be any place at or below it.
    pub fn wild_base(&self, p: PlaceId) -> Option<PlaceId> {
        self.place(p).wild_base
    }

    fn push_place(&mut self, info: PlaceInfo) -> PlaceId {
        let id = PlaceId(u32::try_from(self.places.len()).unwrap_or(u32::MAX));
        self.places.push(info);
        id
    }

    /// Adds a variable.
    pub fn add_var(&mut self, info: VarInfo) -> VarId {
        let id = VarId(u32::try_from(self.vars.len()).unwrap_or(u32::MAX));
        self.vars.push(info);
        id
    }

    /// Adds a node.
    pub fn add_node(
        &mut self,
        span: Span,
        label: impl Into<String>,
        detail: impl Into<String>,
    ) -> NodeId {
        let id = NodeId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(NodeInfo {
            span,
            label: label.into(),
            detail: detail.into(),
            kind: String::new(),
            at: String::new(),
        });
        id
    }

    /// Adds a node of the facts of the IR: `label` names it in diagnostics,
    /// `kind` is the IR statement or terminator and its phase, and `at` is
    /// the IR location. The node has no detail.
    pub fn add_ir_node(
        &mut self,
        span: Span,
        label: impl Into<String>,
        kind: impl Into<String>,
        at: impl Into<String>,
    ) -> NodeId {
        let id = NodeId(u32::try_from(self.nodes.len()).unwrap_or(u32::MAX));
        self.nodes.push(NodeInfo {
            span,
            label: label.into(),
            detail: String::new(),
            kind: kind.into(),
            at: at.into(),
        });
        id
    }

    /// Adds a task.
    pub fn add_task(&mut self, kind: TaskKind, span: Span) -> TaskId {
        let id = TaskId(u32::try_from(self.tasks.len()).unwrap_or(u32::MAX));
        self.tasks.push(TaskInfo { kind, span });
        id
    }

    /// Adds a capability.
    pub const fn add_cap(&mut self) -> CapId {
        let id = CapId(self.caps);
        self.caps += 1;
        id
    }

    /// Sorts and deduplicates every relation, so that equal facts compare equal.
    pub fn normalize(&mut self) {
        fn nd<T: Ord>(v: &mut Vec<T>) {
            v.sort();
            v.dedup();
        }
        nd(&mut self.cfg_edge);
        nd(&mut self.points_into);
        nd(&mut self.mutates_at);
        nd(&mut self.reads_at);
        nd(&mut self.performs_at);
        nd(&mut self.performs_once_at);
        nd(&mut self.footprint);
        nd(&mut self.rebound_at);
        nd(&mut self.uses);
        nd(&mut self.moved_at);
        nd(&mut self.scope_end);
        nd(&mut self.overwrites);
        nd(&mut self.unset_at);
        nd(&mut self.empty_at);
        nd(&mut self.unwound_at);
        nd(&mut self.owner);
        nd(&mut self.moved_part);
        nd(&mut self.rest_linear);
        nd(&mut self.renews_at);
        nd(&mut self.releases_at);
        nd(&mut self.may_abort);
        nd(&mut self.multi_at);
        nd(&mut self.spared_at);
        nd(&mut self.clause_multi);
        nd(&mut self.body_multi);
        nd(&mut self.resumes_at);
        nd(&mut self.clause_performs);
        nd(&mut self.declared_mut);
        nd(&mut self.declared_effect);
        nd(&mut self.escapes_at);
        nd(&mut self.shared_root);
        nd(&mut self.spawned_at);
        nd(&mut self.joined_at);
        nd(&mut self.task_reads);
        nd(&mut self.task_writes);
        nd(&mut self.captures);
        nd(&mut self.mut_through);
        nd(&mut self.kept);
        nd(&mut self.spawns_in);
        nd(&mut self.opaque);
        nd(&mut self.call_mut);
        nd(&mut self.call_arg);
        nd(&mut self.lends_mut);
        nd(&mut self.writes_via);
        nd(&mut self.arg_at);
        nd(&mut self.param_in);
        nd(&mut self.uniq_param);
        nd(&mut self.arg_aliased);
        nd(&mut self.fn_arg_effect);
        nd(&mut self.param_effect);
        nd(&mut self.fn_flow_effect);
        nd(&mut self.flow_effect);
        nd(&mut self.sim_run_at);
        nd(&mut self.ref_at);
        nd(&mut self.ref_in);
        nd(&mut self.std_effects);
    }
}

/// The violation relations of the spec. Both checkers produce this value.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Violations {
    /// `error(R, P)`: W0301.
    pub error: BTreeSet<(VarId, NodeId)>,
    /// `use_after_move(V, P)`: W0302, W0501, W0502.
    pub use_after_move: BTreeSet<(VarId, NodeId)>,
    /// `use_before_set(V, P)`: W0304.
    pub use_before_set: BTreeSet<(VarId, NodeId)>,
    /// `moved_immovable(V, P)`: W0604.
    pub moved_immovable: BTreeSet<(VarId, NodeId)>,
    /// `unconsumed(V, P)`: W0601.
    pub unconsumed: BTreeSet<(VarId, NodeId)>,
    /// `overwritten(V, P)`: W0601.
    pub overwritten: BTreeSet<(VarId, NodeId)>,
    /// `abort_unhandled(V, P)`: W0602.
    pub abort_unhandled: BTreeSet<(VarId, NodeId)>,
    /// `live_across_multi(V, P)`: W0503.
    pub live_across_multi: BTreeSet<(VarId, NodeId)>,
    /// `unauthorized_mut(P, M)`: W0703.
    pub unauthorized_mut: BTreeSet<(NodeId, PlaceId)>,
    /// `unauthorized_effect(P, E)`: W0702.
    pub unauthorized_effect: BTreeSet<(NodeId, String)>,
    /// `shared_mutation(P, M)`: W0402.
    pub shared_mutation: BTreeSet<(NodeId, PlaceId)>,
    /// `alias_conflict(P, M, A)`: W0312.
    pub alias_conflict: BTreeSet<(NodeId, PlaceId, PlaceId)>,
    /// `task_conflict(T, P)`: W0405.
    pub task_conflict: BTreeSet<(TaskId, NodeId)>,
    /// `nonportable_capture(T, V)`: W0401.
    pub nonportable_capture: BTreeSet<(TaskId, VarId)>,
    /// `shared_mut_capture(T, V)`: W0403.
    pub shared_mut_capture: BTreeSet<(TaskId, VarId)>,
    /// `root_handler_in_lib(H)`: W0801.
    pub root_handler_in_lib: BTreeSet<HandlerId>,
    /// `arg_outside(P, I, A)`: W0203.
    pub arg_outside: BTreeSet<(NodeId, u32, PlaceId)>,
    /// `ref_outside(P, A)`: W0204, W0605.
    pub ref_outside: BTreeSet<(NodeId, PlaceId)>,
    /// `not_uniq(P, I)`: W0406.
    pub not_uniq: BTreeSet<(NodeId, u32)>,
    /// `arg_effect_outside(P, I, E)`: W0705.
    pub arg_effect_outside: BTreeSet<(NodeId, u32, String)>,
    /// `flow_effect_outside(P, K, E)`: W0705 at a receiving position (ADR 0014).
    pub flow_effect_outside: BTreeSet<(NodeId, u32, String)>,
    /// `sim_in_lib(P)`: W0802.
    pub sim_in_lib: BTreeSet<NodeId>,
    /// `unhandled_effect(P, E)`: W0805.
    pub unhandled_effect: BTreeSet<(NodeId, String)>,
    /// `embedded_effect(P, E)`: W0803.
    pub embedded_effect: BTreeSet<(NodeId, String)>,
    /// `stealable(T)`: information for the scheduler.
    pub stealable: BTreeSet<TaskId>,
}

impl Violations {
    /// Returns true if no rule fired (the `stealable` relation is not a violation).
    pub fn is_clean(&self) -> bool {
        self.error.is_empty()
            && self.use_after_move.is_empty()
            && self.use_before_set.is_empty()
            && self.moved_immovable.is_empty()
            && self.unconsumed.is_empty()
            && self.overwritten.is_empty()
            && self.abort_unhandled.is_empty()
            && self.live_across_multi.is_empty()
            && self.unauthorized_mut.is_empty()
            && self.unauthorized_effect.is_empty()
            && self.shared_mutation.is_empty()
            && self.alias_conflict.is_empty()
            && self.task_conflict.is_empty()
            && self.nonportable_capture.is_empty()
            && self.shared_mut_capture.is_empty()
            && self.root_handler_in_lib.is_empty()
            && self.arg_outside.is_empty()
            && self.ref_outside.is_empty()
            && self.not_uniq.is_empty()
            && self.arg_effect_outside.is_empty()
            && self.flow_effect_outside.is_empty()
            && self.sim_in_lib.is_empty()
            && self.unhandled_effect.is_empty()
            && self.embedded_effect.is_empty()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn child_places_are_interned() {
        let mut f = FnFacts::default();
        let w = f.add_root("world", RootKind::Param);
        let s = Step {
            kind: StepKind::Field { id: 0 },
            unstable: false,
        };
        let a = f.child(w, s, ".entities");
        let b = f.child(w, s, ".entities");
        assert_eq!(a, b);
        assert_eq!(f.place(a).display, "world.entities");
        assert_eq!(f.place(a).parent, Some(w));
        assert!(f.param_rooted(a));
        let l = f.add_root("lines", RootKind::Local);
        assert!(!f.param_rooted(l));
    }

    #[test]
    fn modes_of_values_and_captures() {
        // A join is `@ uniq` only if both values are.
        assert!(join_uniq(true, true));
        assert!(!join_uniq(true, false));
        assert!(!join_uniq(false, true));
        let mut v = VarInfo::plain("r", VarKind::Local, Span::default(), "&T");
        // A plain value crosses threads; a write through an aliased reference
        // makes it shared-mutable, so it does not.
        let crosses = |m: Modes| weft_verified::modes::submode(&m, &CROSSES_THREADS);
        assert!(crosses(v.capture_mode(false)));
        assert!(!crosses(v.capture_mode(true)));
        v.flags.uniq = true;
        assert!(crosses(v.capture_mode(true)));
        v.flags.nonportable = true;
        assert!(!crosses(v.capture_mode(false)));
    }

    #[test]
    fn ids_display_with_prefix() {
        assert_eq!(NodeId(3).to_string(), "n3");
        assert_eq!(VarId(1).to_string(), "v1");
        assert_eq!(PlaceId(0).to_string(), "p0");
        assert_eq!(TaskId(2).index(), 2);
    }

    #[test]
    fn normalize_sorts_and_dedups() {
        let mut f = FnFacts {
            cfg_edge: vec![
                (NodeId(2), NodeId(3)),
                (NodeId(0), NodeId(1)),
                (NodeId(2), NodeId(3)),
            ],
            ..FnFacts::default()
        };
        f.normalize();
        assert_eq!(
            f.cfg_edge,
            vec![(NodeId(0), NodeId(1)), (NodeId(2), NodeId(3))]
        );
        assert!(Violations::default().is_clean());
    }
}
