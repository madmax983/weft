# The Weft core IR: specification

Status: specification for ADR 0012 (proposed). Date: 2026-10-20. Base: `/home/user/weft`
at commit `b25faf0` (the R3a fixes are in it; the spec has 74 input relations).

This document specifies the core IR that goes between the typed tree and fact
generation. It is the synthesis of three designs and three judge reports:

| Source | Role in this document |
| --- | --- |
| `docs/plan/core-ir-inputs/design_machine.md` | the base: the IR copies the interpreter frames and the proof models |
| `docs/plan/core-ir-inputs/design_mir.md` | grafts: upvar locals, the resume point, the handle value, the fact oracle, the claims test, the gate ledger, reference versions (after the migration), the verified fact kernel (after the migration) |
| `docs/plan/core-ir-inputs/design_minimal.md` | grafts: rule CAPTURE, the relation table `RELS`, validator rules per component, the rollout by construct group, the parity tests before any fact change |
| `docs/plan/core-ir-inputs/judge_soundness.md`, `docs/plan/core-ir-inputs/judge_feasibility.md`, `docs/plan/core-ir-inputs/judge_proofs.md` | the fixes H6 to H9, H15, the gate rule, the W0313 and W0204 decisions, the proof decisions |

`SCRATCH` is `SCRATCH`.
All other paths are relative to the root of the repository. The compiled sketch of the
types, the verifier, the fact templates and the relation table is
`SCRATCH/ir/work/final/weft_ir_final/` (14 tests and `cargo clippy -D warnings` pass).
Section 3 copies its types. The implementation plan is `plan.md` next to this file.
In the repository, stage S00 of the plan copies this file to `docs/ir.md`, the ADR to
`docs/adr/0012-core-ir.md` and the plan to `docs/plan/core-ir.md`.

## Contents

1. Overview: problem, answer, pipeline, code, principles
2. The typed tree (THIR)
3. The IR types
4. Well-formedness rules (the verifier)
5. Lowering rules: typed tree to IR
6. Fact generation
7. The invariants and how each one holds
8. The interpreter and the run-time semantics
9. Proof alignment
10. Verdicts: what the IR removes and what stays
11. Options after the migration

Terms:

| Term | Meaning |
| --- | --- |
| THIR | the typed tree: the AST with final types, resolved names, callees, argument order and implicit dereferences |
| body | one frame: a function, a test, a closure, a clause, a handled body or a scope body |
| inner body | a closure, a clause, a handled body or a scope body |
| once-run frame | a handled body or a scope body: it runs once each time its terminator runs (a `multi` resume aside) |
| splice | the fact generator puts the nodes of a once-run frame into the component of its site |
| component | one CFG of the facts: a function or a test with its spliced bodies, or a closure or a clause with its spliced bodies |
| run node | a node that runs another body through its summary: a call, a perform, a resume, a spawn, a cleanup node with `on abort`, the `Post` node of a `handle` |
| summary | what one run of a body does to what it can name from outside: its parameters, its environment, its upvars, its capabilities, its result |
| cleanup chain | the cleanup blocks of a frame: they finish the values of the frame on an abort path and end at `UnwindExit` |
| abort destination | where an abort stops: the `handle` of a local handler, or the caller of the function |
| move path | a local or a part of a local with no `Deref` and no `Index`: the unit of moves, ends and fact variables |
| α | the place abstraction: it maps an IR place to fact places (section 6.3) |
| σ | the substitution of a summary at one run node (section 6.7) |
| old pipeline | `crates/weft-sema/src/body/` and `crates/weft-interp/src/compile.rs` at `b25faf0` |

---

## 1. Overview

### 1.1 The problem

Fact generation lowers the surface AST straight to facts (`crates/weft-sema/src/body/`,
19 410 lines). Each surface form needs its own special case: temporaries, block tails,
handled-body tails, partial moves, closures in fields, clauses, `resume`, `multi`
re-runs, tasks, generics, `on abort`, loops. The cases meet, and a fix in one breaks an
assumption of another. Three internal review rounds each found about 20 soundness
blockers. `docs/plan/core-ir-inputs/root_causes.md` classifies 180 unsound findings and 53 false positives
into 27 root-cause classes. Most of them are in the lowering mechanics.

### 1.2 The answer

A small IR between the typed tree and the facts. Its form copies the machines that the
proofs and the interpreter use:

| Machine object | Interpreter | Proof model | IR form |
| --- | --- | --- | --- |
| frame | `CodeFrame`, one `Code` unit | effects `CFrame`, one `Block` | `Body` |
| instruction | `Op` | B1 `Node { instr, succs }` | one `Stmt` or one `Term` (one fact node, plus fixed phases) |
| local cell | slot, temporary cell | B1 local, effects slot | `LocalDecl` with `Live` and `Dead` |
| captured cell | `Var(Cap(k))` | captured group | upvar local (clause, handled body, scope body); environment field (closure) |
| capability | handler id in `HEnv` | `env: Seq<HId>`, `Perform { cap }`, `Call { caps }` | `CapOperand`, `CapArgs`, a `Cap` local of a handled body |
| continuation | `Clause { cont }` | `CFrame::k`, `Resume` | `LocalKind::Kont`, `TermKind::Resume` |
| unwinder | `unwind_frame`, `frame_values` | `step_unwind_abort`, `step_unwind_drop`, `step_unwind_pop` | cleanup blocks: `UnwindValue`, `UnwindKont`, `UnwindExit` |
| suspension point | `Perform`, `Call`, `Join`, `ScopeWait`, `Fork` | `is_susp` | a terminator with an `unwind` block |
| `multi` copy | `copy_frames` | `Resume` of a `multi` `Kont` | a re-entry edge through a `Copy` node in the facts |

The facts become a function of the IR. Each instruction has one fact template. One
analysis (a fixpoint for each body, and one over the call graph) gives the abstract
values. One pure function emits the facts. There are no post-passes, no pending queue,
no hidden variables and no re-lowering of loops. The spec (`spec/weft.dl`), the facts
schema (`crates/weft-facts`) and the checker (`crates/weft-check`) do not change before
the cut over. The interpreter runs the same IR.

### 1.3 Pipeline

```text
source ──parse──► AST (an ExprId on each expression)
       ──resolve + typeck──► THIR: final types, callees, effect identities, argument
                             order, implicit dereferences, integer types
       ──build──► IR: bodies, blocks, locals, cleanup chains (no places, no rows)
       ──verify──► V1 to V21
       ──analyze──► for each body: abstract states (places, function values, tasks, init)
                    for each SCC of the call graph: summaries and effect rows
       ──emit──► FnFacts (schema unchanged) ──► checker and spec (unchanged) ──► diagnostics
       ──compile_ir──► stack code ──► machine (frames, effects, unwinder, scheduler)
```

During the migration the old pipeline ran next to the new one (`--facts=old|ir|both`,
`--engine=ast|ir`). Plan stage R3 removed `--facts`, and plan stage R4 removed the AST
engine and `--engine`. Section 8 and `plan.md` give the details.

### 1.4 Where the code goes

| Code | Content |
| --- | --- |
| `crates/weft-syntax` | `ExprId` and `PatId` on the AST nodes |
| `crates/weft-ir` (new) | the IR types, the final type table (`ty.rs`), the printer, the verifier. No dependence on `weft-sema`. |
| `crates/weft-sema/src/thir/` (new) | the THIR tables; first a recorder inside the old lowering, later the standalone `typeck` |
| `crates/weft-sema/src/irbuild/` (new) | the builder: THIR to IR; the scope test of the migration (`scope.rs`) |
| `crates/weft-sema/src/analysis/` (new) | the abstract domain, the transfer functions, widening, heap slots, summaries, `apply`, the fixpoint over the call graph (effect inference) |
| `crates/weft-sema/src/factgen/` (new) | nodes and phases, roots and α, variables, templates, frames (splices, cleanup copies, re-entry), `RELS`, the Rust checks (W0313, W0314, W0204 stores), the reference-fragment kernel |
| `crates/weft-interp/src/compile_ir.rs` (new) | IR to the stack code of today; landing pads |
| `crates/weft-gate` (new, not published) | the diff gate, the oracle cache, the ledger, the claims test, the sweeps |
| `crates/weft-sema/src/body/`, `infer.rs` re-lowering, `crates/weft-interp/src/compile.rs` | removed (stages R3 and R4 of the plan) |

### 1.5 Principles

1. **One body is one frame.** Each function, test, closure, clause, handled body and
   scope body is a body with its own locals, `_0` and cleanup chain.
2. **One instruction is one node.** A terminator that hands control to another frame
   has a fixed list of more nodes (phases). The order inside a node is the order of one
   instruction.
3. **A value binds where it exists, before each free that comes after it.** No node
   binds and frees one variable. This is the rule that the round-3 frame findings broke.
4. **Explicit machine objects.** Capabilities, continuations, the unwinder and `multi`
   copies are IR forms.
5. **The facts are a function of the IR.** One template for each instruction kind. One
   analysis. One emit pass.
6. **The IR holds no analysis results.** No places, no effect rows, no function value
   sets. So the IR is built once, before effect inference.
7. **The interpreter runs the IR.** The checker and the interpreter read one set of
   decisions: order, moves, captures, temporaries, ends, unwind order.
8. **One decision, one place.** `typeck` decides types and names. The builder decides
   order, temporaries, ends and cleanup. The analysis decides places, function values,
   tasks and capabilities. The fact generator only translates.
9. **The spec stays the single source of the rules.** Checks that stay in Rust (W0313,
   W0314, the store forms of W0204) read the abstract values of the analysis, and
   `RELS` says which relation carries what.

---

## 2. The typed tree (THIR)

### 2.1 What the THIR holds

The THIR is the AST plus side tables keyed by `ExprId` and `PatId`. The builder reads
only the AST and these tables. It never infers a type.

| Table | Content | Today in |
| --- | --- | --- |
| `expr_ty: ExprId → TyId` | the final type of each expression | `Lower` unification (`body/expr.rs`) |
| `pat_ty: PatId → TyId`, `binding: PatId → BindingId` | the type and the binding of each pattern | `body/stmt.rs` |
| `res: ExprId → Res` | each name: a binding, a function item with type arguments, a variant, an operation, a built-in (`print`, `fork`, `assert`) | `Lower` name resolution |
| `call: ExprId → CallInfo` | the callee (item, method, value, operation, intrinsic, constructor); the receiver mode (by reference, by value) and its dereference count; the argument order (`Vec<Option<u32>>`, ADR 0009) | `body/call.rs`, `body/args.rs`, `FnFacts::arg_order` |
| `adjust: ExprId → Vec<DerefKind>` | the implicit dereferences of section 2.4 of `docs/plan/core-ir-inputs/semantics.md`: at a field, an index, a method receiver, a compound store, an operator, a condition, a pattern | `deref_lval`, `through_ref`, `resolve` |
| `field: ExprId → FieldIdx` | the field index after the dereferences | `body/expr.rs` |
| `int_ty: ExprId → IntTy` | the integer type of each arithmetic operation and compound assignment | `FnFacts::int_ops` |
| `closure: ExprId → ClosureInfo` | the parameters, the result type, the stated row of the type, if any | `body/fnval.rs` |
| `handle: ExprId → HandleInfo` | the effect (with its identity), the clause of each operation, `multi` | `body/mod.rs` |
| `effect: ExprId → EffectId` | the effect identity of each operation name and effect path | `program.rs` |

A function type in the THIR has its parameter types, its result type and its stated
row. It has no closure summary and no item (today `FnTy::summary`, `fn_joins`). Value
flow is a result of the analysis, not of the types.

The types of the tables are in `crates/weft-sema/src/thir/mod.rs` (plan stage T3). The
tables there also have:

| Table | Content |
| --- | --- |
| `bindings: BindingId → Binding` | the binder (a parameter, a name pattern, a closure or clause parameter, a `resume`, a scope binder), the name and the type of the local |
| `pat_adjust: PatId → Vec<DerefKind>` | the implicit dereferences of the value at a pattern, before its test |
| `conflicts` | the keys whose visits gave two values (test D0 fails on them) |
| `error`, `free` | the body has an error type; the expressions whose type had a free type variable |

`FieldIdx` is a field of a struct or a tuple, or the payload of a variant (`o.Some`).
`adjust` is keyed by the expression whose value the lowering dereferences: the base of a
field or an index, a receiver, the place of a borrow or a compound store, an operand, a
condition and a call argument.

### 2.2 Two phases of `typeck`

The type inference is mixed with value flow in `body/` (191 call sites of `unify` and
`inf`). All three designs rate its extraction as the highest risk. This specification
splits the risk:

1. **Phase 1 (plan stage T3): the recorder.** The old lowering fills the THIR tables
   during its last lowering of each body, after its types settle. The recorder only
   adds calls; it changes no behaviour. The tables are then right by construction for
   the old types, and every later stage can use them.
2. **Phase 2 (plan stages R1, R2): the standalone `typeck`.** Before `body/` goes away,
   `crates/weft-sema/src/thir/typeck/` is carved out of a copy of the inference parts
   of `body/`. A parity test compares its tables with the recorded tables on each input
   of the gate (test D0). When D0 holds, `typeck` becomes the source of the tables, and
   the recorder goes away with `body/`.

As built (plan stages R2 and R3): `typeck` is the source of the tables and of the
W01xx and W0504 diagnostics. It writes its decisions into the recorder
(`thir/record.rs`), so the recorder stays: only the calls of the old lowering went
away. The effect rows of the functions that state none come from the tables
(`crates/weft-sema/src/rows.rs`). Plan stage R3 removed `body/` and test D0 part 2,
which compared `typeck` with it.

### 2.3 Final types and properties

`crates/weft-ir/src/ty.rs` holds the final type table: an interner of `Ty` values with
no inference variables. `Ty` has the cases of `crates/weft-sema/src/types.rs` minus
`Ty::Var`, `Ty::IntVar`, `Ty::Error` and the closure summary of `Ty::Fn`: unit, bool,
`Never`, the integer types, `String`, `Duration`, references, `Box`, `Rc`, `Weak`, `Vec`,
arrays, slices, tuples, ADTs with type arguments (the prelude types, the extern types
with their declared props, and raw pointers `*T`, which are opaque copy values with no
place and no `Deref`), function types (parameters, result, stated row), type
parameters, `Task<T>`, the scope capability, capabilities, continuations, iterators. An
`AdtDecl` table gives the fields and variants with their types, the place fields,
`on abort`, linear and `!Move`.

In `ty.rs` (plan stage T2), the prelude types `String`, `Duration`, `Box`, `Rc`, `Weak`,
`Vec`, `Task`, the extern type `Scope` and raw pointers are ADTs: `AdtDecl::lang` names
them, so the builder finds a `Box` or an `Rc` without a search by name. Each `AdtDecl`
also holds the property rows of its definition (`Program::props`), so `Props` comes from
the table alone. `Props` is in `ty.rs` too.

A reference type has no place. The `in` place and the modes (`@ uniq`, `@ shared`,
`@ once`, `@ portable`, ...) of a parameter, a field or a declared local are in the
declaration tables (`FnDecl` parameters, `AdtDecl` fields, `LocalDecl`), as in
`types.rs` today. `Props` and the static facts (6.3) read them there.

**Free variables.** `Infer::resolve` gives `i64` to a free integer variable, but it keeps
a free type variable (for example the element type of `Vec.new()` when the program puts
no element in it). `to_ir_ty` gives such a variable the type unit. This is sound: each
value that the program makes fixes the type of the variable that holds it, so no value
of a free type variable can exist at run time. A body with `Ty::Error` gets no IR (5).

`Props` (section 3) comes from one function, `crates/weft-sema/src/props.rs`, applied to
the final type. The builder stores it in each `LocalDecl`. For a binding whose type has
a function part, the builder joins the modes that the analysis infers for its values
(5.22). From plan stage R0i-b these modes come from a value flow over the IR
(`irbuild::values`), not from the old lowering (`thir::Binding::value`): the builder
runs again with the modes of the round before until they do not change. The facts read the flags of a variable from the props of
its move path, joined with the modes of the closures that the analysis says it can hold
(V061).

### 2.4 Checks that stay in `typeck`

W01xx (names, types, signatures, W0107, W0116, W0119; the statement structure: W0111
`break` or `continue` outside a loop, also in a closure inside a loop; W0114 a range
outside `for`), W0102 (a literal that does not fit), W0120 (exhaustiveness, with its
budget), W0504 (a clause of `Fail.fail` resumes), the into-plain-data form of W0502, the
`fip` checks (W1001 to W1004) and the struct-declaration form of W0605. They read types
and the syntax tree, not places or flow. ADR 0002 lists them already.

The old lowering is the `typeck`. The pipeline keeps only these diagnostics of the old lowering. It drops each other
diagnostic of the old lowering (W0204, W0313, W0314, W0315, W0701, W0704, W0707)
and its facts, and the IR pipeline gives its own (5.36, 6.8, 6.9). W0303 stays a
diagnostic of the old lowering: a body with W0303 gets no IR (5.36).

As built (plan stage F1): the drop list is by code, and only for the diagnostics of the
lowering and of its effect inference (`weft_sema::IR_DROPS`); the item checks (also the
W0204 of a signature) stay. The W0315 of the builder replaces the W0315 of the lowering.
Until plan stage R5 the `ir` pipeline also gave the exports of the AST compiler
(`FnFacts::by_value`, `arg_order`, `int_ops`). Plan stage R4 removed the AST compiler,
and plan stage R5 removed the exports.

---

## 3. The IR types

### 3.1 Design rules of the types

- **No right side can change memory or suspend.** `Rvalue` reads and builds values.
  Each change of memory is an `Assign` destination, a `Drop`, a `Dead`, or a
  terminator. Each suspension is a terminator.
- **Each read of a place is an `Operand`** at exactly one statement or terminator.
- **`Deref` is a projection of its own.** A place through a reference, a `Box` or an
  `Rc` names the pointer local in its path.
- **Moves are `Operand::Move`.** A move of a part is a `Move` of a projection.
- **Storage is explicit.** Each local except the parameters, `_0`, the capability
  parameter, the continuation, the upvar locals and the environment of a closure gets
  `Live` before its first use. Each local except the upvar locals and the environment
  gets `Dead` on each path out of its scope, also the parameters and the continuation at
  the frame end. At `Return` only `_0` has a cell (and the locals whose cells belong to
  another frame: the upvar locals and the environment).
- **`Dead` is the drop.** `Dead(l)` drops the value that is still in `l` and ends the
  cell. An `Assign` drops the old value of its place. `Drop(p)` exists only for a place
  behind a pointer, right before a new value of it (ADR 0007: behind a reference the
  old value is always there). So each free is a `Dead`, a move, a consume, an unwind
  step or a summary part, and the verifier checks each `Dead` (soundness judge, H9).
- **Frames are bodies.** A `Handle` names a handler declaration with the handled body
  and the clause bodies. A `Scope` names the scope body. A closure aggregate names the
  closure body.
- **Upvar locals and environments.** A clause, a handled body and a scope body name
  each local of the site that they use as an upvar local (`LocalKind::Upvar`). An upvar
  local has the cell of the site local, has no `Live` and no `Dead`, and a move of it
  moves the site local. A closure is a value: its captures are fields of its
  environment, with the mode of rule CAPTURE (section 5.1.7). A body nested in a
  closure body names the captures through an upvar local of the environment (a view,
  `u.k`; section 5.1.7).
- **Capabilities.** `CapOperand::Local` is a capability value: the `Cap` local of a
  handled body, an upvar local that names one, or a `Cap` field of a closure
  environment. `CapOperand::Row(E)` is the capability that the caller gives, valid in
  each body whose capability environment does not bind `E`. A call passes
  `CapArgs::Lexical(env)`; an `on abort` call passes `CapArgs::Root`.
- **The IR has no places, no rows and no function value sets.**

### 3.2 The types

This is the type part of `SCRATCH/ir/work/final/weft_ir_final/src/lib.rs`, with the doc
comments cut to one line. The compiled file is the reference; plan stage B1 copies it to
`crates/weft-ir/src/lib.rs` and adds the type table.

```rust
// Ids: u32 newtypes with `index()`: BodyId, BlockId, LocalId, FnId, ClosureId,
// HandlerId, ScopeId, TestId, SpawnId, TyId, EffectId, OpIdx, FieldIdx, VariantIdx,
// SplitId, CapEnvId, ExprId. Plain data: Span { unit, lo, hi }, Origin { span, expr },
// IntTy { U8, U16, U32, U64, Usize, I8, I16, I32, I64 }.

/// A whole program: each body of each unit, and the declarations.
pub struct Program {
    pub bodies: Vec<Body>,          // index: BodyId
    pub fns: Vec<FnDecl>,           // index: FnId
    pub closures: Vec<ClosureDecl>, // index: ClosureId
    pub handlers: Vec<HandlerDecl>, // index: HandlerId
    pub scopes: Vec<ScopeDecl>,     // index: ScopeId
    pub spawns: Vec<SpawnDecl>,     // index: SpawnId
    pub cap_envs: Vec<CapEnv>,      // index: CapEnvId
    pub tests: Vec<TestDecl>,       // index: TestId
    pub regions: Vec<CopyRegion>,   // the copy regions of the fact generator (6.1); none from the builder
    pub dispatches: Vec<Dispatch>,  // the dispatches of the fact generator (6.1, plan stage R0z Z6)
    pub resume_runs: Vec<ResumeRun>, // the runtime resume nodes of the fact generator (6.1, plan stage R0z Z4b)
    pub resume_handles: Vec<ResumeHandle>, // the handled bodies with a resume point of a clause (6.1, plan stage R0z Z4 Part B)
    pub unrun: Vec<ClosureId>,      // the closures that no code runs (6.1, plan stage R0z C16)
    pub copied_calls: Vec<CopiedCall>, // the calls that got a copy of the callee (6.1, issues #166 and #170)
}
/// A test block: its name (the interpreter runs tests by name) and its body.
pub struct TestDecl { pub name: String, pub body: BodyId }

/// A function item. `body: None` for an extern function: its summary comes from its signature.
pub struct FnDecl {
    pub name: String,
    pub body: Option<BodyId>,
    pub params: Vec<TyId>,
    pub ret: TyId,
    pub generics: u32,
    pub stated_row: Option<Vec<EffectId>>,
    pub intrinsic: Option<Intrinsic>,
}
pub enum Intrinsic { SimRun, WithTimeout }

/// A closure literal.
pub struct ClosureDecl {
    pub body: BodyId,
    pub maker: BodyId,
    pub captures: Vec<Capture>, // in the order of the fields of the environment
    pub once: bool,             // it moves a capture that is not plain data, or holds a once value
    pub cap_env: CapEnvId,      // where it is made: it performs through it
}
pub struct Capture {
    pub source: Place, // a local or an upvar local of the maker, or a capture of a maker closure: env.j, (*env.j)
    pub mode: CaptureMode,
}
/// One function (`capture_mode`, rule CAPTURE) decides the mode.
pub enum CaptureMode {
    ByRef, // a reference to the cell; in the closure body `(*env.k)`
    ByMove, // the value moves in when the closure is made; `env.k`
    Kept,  // the cell of plain data that no body borrows; `env.k`; it outlives the variable
    Cap,   // a copy of a capability value
    Kont,  // a copy (or a move, for once) of a continuation value
}

pub struct HandlerDecl {
    pub effect: EffectId,
    pub clauses: Vec<(OpIdx, BodyId)>,
    pub handled: BodyId,
    pub site: BodyId,
    pub multi: bool,
}
pub struct ScopeDecl { pub body: BodyId, pub site: BodyId }
pub struct SpawnDecl { pub scope: Option<ScopeId>, pub fork: bool, pub fan: Option<Fan>, pub origin: Origin } // scope: None for a fork branch, or a capability that is not a scope binder; origin: the task argument or the fork branch
pub struct Fan { pub parts: Vec<FanPart>, pub index: Option<u32>, pub join: FanJoin } // a fork branch of a parallel chain (5.29): the sources, and the capture with the index of the item
pub struct FanPart { pub part: u32, pub size: Option<u32> } // one source: the captures with the slice of the items and with the chunk size
pub enum FanJoin { Unit, List, Tree }  // for_each, collect, reduce
/// A static capability environment: handlers are lexical.
pub struct CapEnv {
    pub parent: Option<CapEnvId>,      // None at the entry of a function or a test
    pub adds: Vec<(EffectId, Place)>, // the Cap local of a handled body, or a Cap field
}

/// What a body is. Each kind is one `CodeKind` of the interpreter.
pub enum BodyKind {
    Fn(FnId),
    Test(TestId),
    Closure(ClosureId),           // first parameter: the environment
    Clause(HandlerId, OpIdx),     // parameters: the operation arguments; upvar locals
    Handled(HandlerId),           // the Cap local; upvar locals
    Scope(ScopeId),               // parameter: the scope capability; upvar locals
}

/// One body: one frame.
pub struct Body {
    pub kind: BodyKind,
    pub parent: Option<BodyId>,
    pub locals: Vec<LocalDecl>,   // index: LocalId
    pub ret: LocalId,             // `_0`
    pub params: Vec<LocalId>,
    pub caps: Vec<(EffectId, LocalId)>, // only a handled body: its capability
    pub kont: Option<(LocalId, bool)>,  // only a clause: the continuation and `multi`
    pub blocks: Vec<Block>,       // index: BlockId
    pub entry: BlockId,
    pub unwind_exit: BlockId,     // the block with `UnwindExit`
    pub cap_env: CapEnvId,
    pub origin: Origin,
}

pub struct LocalDecl {
    pub ty: TyId,
    pub kind: LocalKind,
    pub name: Option<String>,
    pub props: Props,
    pub in_place: bool, // built for one call in place: not a move of a !Move value (W0604)
    pub origin: Origin,
}
pub enum LocalKind {
    Return,
    Param(u32),
    Env,            // the closure value of the run node; no Live, no Dead; a Move below it only in a once closure
    User,
    Temp(TempKind),
    Iterator,
    Cap(EffectId),
    Kont(bool),
    ScopeCap,
    TaskResult(SpawnId),
    Upvar(LocalId), // the cell of this local of the parent body
}
pub enum TempKind {
    Operand, Callee, Receiver, Scrutinee, Borrowed, Discarded, Value,
    Promoted, // a borrowed value of plain data: in the Frame scope, Dead at each frame exit (5.10)
}
pub struct Props {
    pub copy: bool, pub linear: bool, pub on_abort: bool, pub once: bool,
    pub immovable: bool, pub nonportable: bool, pub uniq: bool, pub callable: bool,
    pub generic: bool, pub holds_refs: bool,
}

pub struct Place { pub local: LocalId, pub proj: Vec<Proj> }
pub enum Proj {
    Deref(DerefKind),
    Field(FieldIdx),    // stable
    Variant(VariantIdx), // unstable; only after a test of the variant
    Index(LocalId),     // stability from the type; `Bounds` before it
    Elems,              // `&v[]`
    Split(SplitId, Side), // only in interface places of a summary (a signature place `v[..k]`); no expression writes it
}
pub enum DerefKind { Ref, Box, Rc }
pub enum Side { Left, Right }

pub enum Operand { Copy(Place), Move(Place), Const(Const) }
pub enum Const { Unit, Bool(bool), Int(i128, IntTy), Str(String), Duration(u64), Fn(FnId, Vec<TyId>) }

/// No right side can change memory or suspend.
pub enum Rvalue {
    Use(Operand),
    Ref(Place),
    Binary(BinOp, Option<IntTy>, Operand, Operand), // the result is checked against its type
    Unary(UnOp, Option<IntTy>, Operand),
    Aggregate(AggKind, Vec<Operand>),
    Len(Place),
    Discriminant(Place),
    ClosureIs(Place, Vec<ClosureId>), // plan stage R0z Z6: the test of a dispatch (6.1)
    Concat(Vec<Operand>),
    Iter(IterSource),
}
pub enum BinOp { Add, Sub, Mul, Div, Rem, Eq, Ne, Lt, Le, Gt, Ge }
pub enum UnOp { Neg, Not }
/// For a closure: one operand for each capture, in order: `&x` (ByRef), `move x`
/// (ByMove), `copy x` of the whole local whose cell the environment shares (Kept),
/// `copy` of a capability (Cap), `copy` or `move` of a continuation (Kont).
pub enum AggKind { Tuple, Array, Vec, Struct(TyId), Variant(TyId, VariantIdx), Closure(ClosureId) }
pub enum IterSource { Elems(Place), Range(Operand, Operand) }

pub enum CapOperand {
    Local(Place),   // a Cap local, an upvar local that names one, or a Cap field of an environment
    Row(EffectId),  // the capability that the caller gives; valid where the cap env does not bind E
}
pub enum CapArgs { Lexical(CapEnvId), Root }

pub struct Block { pub stmts: Vec<Stmt>, pub term: Term, pub cleanup: bool }
pub struct Stmt { pub kind: StmtKind, pub origin: Origin }
pub enum StmtKind {
    Live(LocalId),       // a new cell, no value
    Dead(LocalId),       // drop what is left, end the cell
    Assign(Place, Rvalue), // the old value goes away first
    Drop(Place),         // only behind a pointer, right before an Assign of the same place
    Consume(Place),      // a linear value is finished
    Uninit(Place),       // no value from here
    Bounds(Place, Operand),
    Mention(Place),      // named, not read
    Print(Vec<Operand>),
    UnwindValue(Place, UnwindAction), // only on a cleanup path
    UnwindKont(LocalId), // only on a cleanup path, first in the chain of a clause
}
pub enum UnwindAction { OnAbort(FnId), Drop, Fault }

/// The origin of a `Return` is the expression whose value the frame gives back.
pub struct Term { pub kind: TermKind, pub origin: Origin }
pub enum TermKind {
    Goto(BlockId),
    Switch { on: Operand, arms: Vec<(u128, BlockId)>, otherwise: BlockId },
    Return,
    UnwindExit,
    Unreachable,
    Call { callee: Callee, args: Vec<Operand>, dest: Place, caps: CapArgs,
           next: Option<BlockId>, unwind: Option<BlockId> },
    Perform { cap: CapOperand, op: OpIdx, args: Vec<Operand>, dest: Place,
              next: BlockId, unwind: Option<BlockId> },
    Resume { kont: Place, arg: Operand, dest: Place, next: BlockId, unwind: Option<BlockId> },
    Handle { handler: HandlerId, dest: Place, next: BlockId, unwind: Option<BlockId> },
    Scope { scope: ScopeId, dest: Place, next: BlockId, unwind: Option<BlockId> },
    ScopeWait { scope: Place, orphans: Vec<LocalId>, next: BlockId, unwind: Option<BlockId> },
    Spawn { site: SpawnId, scope: Operand, task: Operand, dest: Option<Place>, next: BlockId },
    Join { task: Operand, dest: Place, next: BlockId, unwind: Option<BlockId> },
    Detach { task: Operand, next: BlockId },
    Fork { sites: Vec<SpawnId>, branches: Vec<Operand>, dest: Place, next: BlockId,
           unwind: Option<BlockId> },
    Assert { cond: Operand, next: BlockId, unwind: Option<BlockId> },
    IterNext { iter: Place, dest: Place, next: BlockId, done: BlockId },
}
pub enum Callee { Fn(FnId, Vec<TyId>), Value(Operand) }
// TermKind::{normal_successors, unwind, suspends, can_abort}: see the sketch.
// can_abort = suspends || Assert. suspends = Call, Perform, Resume, Handle, Scope,
// ScopeWait, Join, Fork.
```

Changes from the machine sketch, each with its source:

| Change | Why | Source |
| --- | --- | --- |
| `LocalKind::Upvar` replaces the environment operands of `Handle` and `Scope` | a handled body can move an outer local (O3-14); `(*env.k)` with rule V9 forbade it | proofs judge, graft 4 (MIR `Upvar`) |
| `CaptureMode::Kept` only for plain data that no body borrows | J5 and J5d: a closure that borrows a kept cell after its variable ended | soundness judge, graft 1 (minimal rule CAPTURE) |
| `Dead` always drops and emits `scope_end`; `Drop` only behind a pointer | each free had to hang on a `Drop` that the verifier did not check | soundness judge, H9 |
| `Row(E)` valid wherever the capability environment does not bind `E` | a handled body or a clause can perform an effect of a caller | proofs judge, fix 10 |
| no `CapOperand::Root` | root capabilities come from `CapArgs::Root` and the driver | simplification |
| `UnwindKont` first in the chain of a clause | the order of `step_unwind_drop` of the effects model | proofs judge, graft 7 |
| parameters and the continuation end before `Return` | W0204 of a reference into a by-value parameter; the continuation root ends at the clause end | minimal rule FRAME, step 5 |
| `Term::origin` of `Return` is the returned expression | W0204 reports the line of the returned expression (45 corpus markers) | feasibility judge, 3.3 |
| a cleanup chain finishes `_0` first (after `UnwindKont`), then the temporaries, the locals and the parameters | today the value of a frame is on the operand stack, which `frame_values` unwinds first; an `on abort` of the value can still read the locals | completeness review |
| `Program::tests` (`TestDecl`) | the interpreter runs a test by its name | completeness review |

### 3.3 Text form

`weft ir FILE [FUNCTION]` prints the IR (with `FUNCTION`: its body and the bodies inside
it, such as its closures). `weft ir --json FILE` prints the whole program and its type
table as JSON (`crates/weft-ir/src/json.rs`); Track M reads it into Lean (ADR 0018). Each local is `_n` with its kind and name. A
block is `bbN`, and `(cleanup)` marks a cleanup block. Each terminator shows its normal
successors and its cleanup block. The printer is the format of the golden files
(`crates/weft-sema/tests/ir_golden/*.ir`). Section 5.37 has an example.

---

## 4. Well-formedness rules (the verifier)

`weft_ir::verify::verify_program` checks these rules. It runs in each unit test, in
debug builds after each build, and on each input of the gate. A broken rule is a bug of
the builder, not an error of the program. The sketch implements V1 to V7, V11 and V13
to V17; the others need the type table.

| Rule | Statement | What the facts get from it |
| --- | --- | --- |
| V1 | Each successor is a block of the body. | A1 path cover |
| V2 | A normal edge goes from a normal block to a normal block. An `unwind` edge goes to a cleanup block. A cleanup block goes only to cleanup blocks. | the abort paths are separate (D3 versus `unwound_at`) |
| V3 | A cleanup block ends with `Goto` to a cleanup block or with `UnwindExit`. No `Return` is on a cleanup path. | each abort path ends at the frame boundary |
| V4 | Each use of a local is on a path where the local has a cell on each path from the entry. The `Dead` of a promoted temporary (5.10) needs no cell: its `Live` can be on one path only. | `bound_before_use` for each component (closure and clause components too) |
| V5 | No `Live` of a local that has a cell, except a promoted temporary in a loop: each run of its `Live` makes a new cell (5.10). | one binding for each cell |
| V6 | At `Return` only `_0` (and the upvar locals and the environment) has a cell. At `UnwindExit` only the upvar locals, the environment and the promoted temporaries (5.10) have a cell. | D3 (each normal end has `scope_end`), C4 (each free has a node), W0204 of parameters |
| V7 | `UnwindExit` is the only terminator of `Body::unwind_exit`, and only there. | one frame boundary for the unwinder |
| V8 | Each projection fits the type: `Deref` only on a reference, a `Box` or an `Rc`; `Field` in range; `Variant` only in a block that a `Switch` on the discriminant of the same place dominates (not in an `Uninit`: it names a path and reads nothing, 5.2; not in an `UnwindValue`: the unwinder finishes the payload only if the value has the variant, 5.1.6); `Index` with a `usize` local; `Split` only on a slice. | B2 typed stability, B3 variant steps |
| V9 | `Copy` only for a type with `Props::copy`; `Move` only for other types; no `Move` through `Deref(Ref)` (W0303: the body gets no IR, 5.36). A `Move` of an upvar local is valid. A part of a function or continuation type is not checked: the props of a closure come from the analysis, and a `multi` continuation is plain data while a `once` one is not. | D1 (each move is a `moved_at`), C4 |
| V10 | Each terminator with `can_abort()` has an `unwind` block, except a `Call` of an extern function whose stated row is empty and that has no `assert`. | A1 for abort paths, D4 |
| V11 | `CapOperand::Local` names a `Cap` local, an upvar local of one, or a `Cap` field of the environment. `Row(E)` appears only where the capability environment of the body does not bind `E`. `Resume` names a `Kont` local of the clause, an upvar local of one (a body inside the clause), or a `Kont` field of an environment. A field of an environment view (5.1.7) is a field of the environment. | capabilities and continuations are values of one frame |
| V12 | A temporary has one `Live`, and a `Dead` on each path from it to an exit (a promoted temporary: on each normal path to a `Return`, 5.10). A temporary of the tail of a frame body ends after `_0` gets the value. | C2 holder cover, the frame-end order |
| V13 | A `Kept` capture is never borrowed: its aggregate operand is `copy` of its source, the source is a cell (a whole local, or a capture `env.j` or `(*env.j)` of a maker closure), and no `Ref` in the closure body (or an inner body) names a place at or below `env.k` that is not behind a further reference. The verifier also recomputes `capture_mode` and compares. It reads each environment view (5.1.7): `u.k` in a handled body, a clause or a scope body inside the closure is `env.k`, and a source `u.j` or `(*u.j)` is a cell. | F5 `kept`; the kept cell is outside the reference fragment of B1 |
| V14 | Upvar locals exist only in clause, handled and scope bodies; each names a local of the parent body; none has `Live` or `Dead`. The environment local exists only in a closure body and has no `Live` or `Dead`; a `Move` of a place below it, or below an environment view of it (5.1.7), is valid only in a `once` closure. | splices share the cells of the site; the closure value outlives each run |
| V15 | Each handled body and each scope body is named by exactly one terminator; each clause by exactly one handler; each closure body by one aggregate kind. | the splice assumes a once-run frame (machine risk R10) |
| V16 | The cleanup chain of a clause starts with `UnwindKont` of its continuation. In a scope body, the `UnwindValue` of the `ScopeCap` local (the cancel of the tasks, 5.1.6) comes before each other value of a chain. A cleanup chain lists `_0` if it has a value, then the live temporaries newest first, then the live locals from the highest index, then the parameters. (`Dead(_0)` with no value comes before the parameters.) | one unwind order for the interpreter, the facts and the effects model |
| V17 | `Drop(p)` only on a place with a `Deref`, and the next statement is `Assign(p, _)`. | the drop pair of W0601 behind a reference |
| V18 | Each `Return` has the origin of the expression whose value it returns. | W0204 spans |
| V19 | (Plan stage R0k-b1'.) Each copy region (`Program::regions`, 6.1) is in one body: its blocks and its value exist, only its entry has an edge from a block outside it, each edge out of it is a `Goto`, and two regions share no block. In a region, V11 reads the capability environment of the region: `Row(E)` is valid there if the region does not bind `E`, also in a handled body of `E`. (Plan stage R0k-b2.) The environment local of a region is a local of kind `CopyEnv` of the closure of the region, and the value of the region is a whole local; a `CopyEnv` local that no region of its body names breaks V14, and so does its `Live` or `Dead`; a move below it breaks V14 (`EnvMove`), but in a region of a `once` closure (plan stage R0z Z3). | the interpreter takes the handlers of the closure value at the entry and gives them back at each exit (8.4) |
| V20 | (Plan stage R0z Z6.) Each dispatch (`Program::dispatches`, 6.1) has two arms or more; its value is a whole local of its body (an upvar local has no `Live`, so the rule asks for none); the groups are not empty, do not meet, and name closures with distinct bodies (distinct code units) and one `once` flag. The last statement of each test block is `g = ClosureIs(value, group)` and its terminator is `switch g -> [1: entry, otherwise: next]` (the next test, or the miss block after the last arm). The miss block has only `Dead` statements (the end of the result of the last test, as each successor of a test has) and `Unreachable`. The one edge into an arm entry is from its test; a plain arm ends with a call of the value; the region of a copy arm copies the closures of the group, and its value is the value of the dispatch or the local of a `once` move of it. Each `ClosureIs` of the program is the test of an arm. | the interpreter tests the code of the closure value (8.4) |
| V21 | (Plan stage R0z Z4.) The continuation of a `Resume` is a `Kont` local of a clause, an upvar local of a continuation type, a `Kont` field of a closure environment (V11), or the `Kont` field of the environment local of a kont region: a local of kind `CopyEnv(c)` that is the `env_local` of the region that holds the block, one `Field(i)` projection, `i` the `kont` of the region, and capture `i` of `c` of mode `Kont`. Else the rule `BadKont` breaks. | the interpreter reads the continuation from the cell of the closure value (8.4) |
| V22 | (Plan stage R0z Z4b.) Each runtime resume node (`Program::resume_runs`, 6.1) names a block of a clause body whose terminator is a call of `sim.run` or `with_timeout` with an `unwind` block. The last argument of the call is a move of a whole local `t`, and the last statement of the block that is not `Live` or `Dead` is `t = closure c(move k)`, with `c` the closure of the record and `k` the continuation local of the clause, which is `once`. The clause body is the maker of `c`, and `c` has one capture, `kont` (index 0), a `Kont` capture of `k`. Two records do not name one block. (The form of the block, R-RESUMER of 6.1, is a rule of the fact generator at the one maker of `c`, not of V22.) Else the rule `BadResumeRun` breaks. | the runtime runs the block at the call, on this task (8.4) |
| V23 | (Plan stage R0z Z4 Part B.) Each handled body with a resume point of a clause (`Program::resume_handles`, 6.1) names a handler whose `handle` is in the clause body of the record, or in the handled body of another record of the same clause, so the chain from the handled body up to the clause has only handled bodies of records. The clause body has a `once` continuation. At least one `Resume` of that continuation is in the handled body, or in a handled body of a record inside it: its place is an upvar local whose chain of `Upvar` kinds ends at the continuation local, or field `i` of the environment of a kont region of its body whose closure has a `Kont` capture `i` of such a place. One handler has one record. (The cause of a record, that no clause of the handler can run, is a rule of the fact generator, R-INNER of 6.1, not of V23.) Else the rule `BadResumeHandle` breaks. | the handled body runs in the run of the clause (8.1) |
| V24 | (Plan stage R0z C16.) The closures that no code runs (`Program::unrun`, 6.1) are sorted, with no id two times. Each id names a closure that is not the closure of a copy region. One statement of the program makes the closure, into a whole local, and no terminator of that body names the local (no call runs the value or gets it as an argument, and no perform, `resume`, spawn or fork gets it). (Each other use of the value, also in the bodies inside, is a rule of the fact generator, `sole_runs` of 6.1, not of V24.) Else the rule `BadUnrun` breaks. | the body of the closure never runs (8.1) |
| V25 | (Plan stage R0z Z3b.) Each slot region (`CopyRegion::slot`, 6.1) has a whole local of its body as its value, and its slot is a local of its body of the type `Vec<F>` of the prelude, with `F` the type of the value. The rule reads no other part of the region, so a slot region can also be a kont region. Else the rule `BadSlot` breaks. | the value of the run is a copy of an element of the `Vec` (6.1) |

---
## 5. Lowering rules: typed tree to IR

The builder `irbuild::build` lowers the THIR of one item (a function or a test, with the
closures, clauses, handled bodies and scope bodies inside it) to bodies. It runs once,
before effect inference. Section 5.1 gives the general rules. Sections 5.2 to 5.35 give
the rule for each construct of `docs/plan/core-ir-inputs/map_lowering.md`, section 2 (the map number is in
brackets), and name the special cases of the old lowering that go away.

The builder builds a body only if `typeck` reports no error in it. A body with a type
error gets no IR and no facts; the program keeps its `typeck` diagnostics (W01xx), as the
corpus markers expect. W0118 at the name of an `on abort` function is not a `typeck`
error: it is a check of the effects of the function, and the `ir` pipeline asks the
summary of the body for it (6.9). So such a body gets its IR (plan stage F7).

Notation: `t`, `t1` are new temporaries. `t := rv` is `Live(t); t = rv`. A terminator is
`dest = kind(args) -> [next, unwind: C]`. `C` is the cleanup block of the current point
(section 5.1.6).

### 5.1 General rules

#### 5.1.1 Destinations and operands

The builder has three entry points for an expression `e`:

- `into(e, dest)`: write the value of `e` into the place `dest`. A block tail, a branch,
  an arm, a `handle`, a `scope` and a call use it. So the value of each frame and each
  branch is an assignment of an operand: a move if the type is not plain data, else a
  copy (class TAIL). An aggregate, a call, a `handle`, a `scope`, a block, an `if` and a
  `match` write into `dest` itself, with no temporary between: a value is built where it
  stays. So the construction of a `!Move` value is not a move of it (W0604, 5.36).
- `operand(e)`: evaluate `e` now and give an `Operand`. **An operand is read where it is
  written (choice A of `docs/plan/core-ir-inputs/semantics.md` 2.2).** A place of a copy type gives
  `t := copy p`. A place of another type gives `t := move p` in a move position (an
  argument, a field value, a `let` value), and `t := &p` in a read position (a
  comparison, `print`). A value gives a temporary. A constant stays a constant. A place
  operand may skip the temporary only if no later operand of the same construct can run
  code (each later operand is a constant or a plain local): then the order cannot show.
  As built (plan stage F8): a `move` operand also needs a temporary if a later operand
  names the same local (`f(v, v)`, `f(s.items, s.n)`): the move is then a statement
  before the call or the aggregate, and the facts see the later read after the move
  (W0302). One node with both would hide the order (review of stage F8, hole H1).
- `place(e)`: evaluate a place expression and give a `Place`. Its index expressions run
  now, in order, into temporaries (`Index(t)`). A value that is not a place goes into a
  temporary of the current statement.

The order inside one construct is the order of `docs/plan/core-ir-inputs/semantics.md` 2.1, with the three
changes of choice A (a place operand of a binary operator, of `print`, and the base of
an index are read where they are written). The other exceptions stay and are written
once in the builder: named arguments in parameter order (ADR 0009, from the THIR
argument order), the value before the target in an assignment, a positional struct in
field order, and a method receiver read at the call.

Why choice A: the facts of the old pipeline already put the read at the operand. The
interpreter reads later. That gap is the unsound findings N1 to N3 of
`docs/plan/core-ir-inputs/semantics.md`. Choice A moves the interpreter to the point that the checker
assumes, so both agree by construction. The cost: `x + { x = 5; 1 }` gives 2, not 6
(probe p1). `docs/design.md` states the order (plan stage C3).

#### 5.1.2 Scopes

The builder keeps a stack of scopes:

| Scope | Opened by | Holds | Closed by |
| --- | --- | --- | --- |
| `Frame` | each body | the parameters, the tail temporaries of the body, the promoted temporaries (5.10) | the frame end (5.1.4) |
| `Block` | each block `{ }` | its `let` locals and the bindings of `match` arms | the end of the block, or a jump out of it |
| `Stmt` | each statement that is not a tail; the condition of `while`; the tail of a loop body | the temporaries of the statement | the end of the statement |
| `Loop` | `while`, `loop`, `for` | the iterator of `for`; the `break` and `continue` targets | the end of the loop |
| `Fence` | a handled body, a clause, a scope body | nothing; `break`, `continue` and `return` cannot cross it (W0315) | the end of the body |

A temporary goes into the innermost `Stmt` scope; a promoted temporary goes into the
`Frame` scope (5.10). A block tail is not a statement, so
its temporaries go into the scope around the block (`docs/plan/core-ir-inputs/semantics.md` 4.2). The
temporaries of the tail of a loop body go into a `Stmt` scope of their own: they end at
the end of each iteration (decision N5, a run-time change).

#### 5.1.3 Ends and drops

- At each exit of a scope, on each path, the builder writes `Dead(l)` for each local of
  the scope that has a cell, in reverse declaration order. `Dead` drops the value that
  is still there. A moved local has nothing to drop: the interpreter skips `Moved`, and
  the facts see the move (`moved_at`) before the end (`scope_end`).
- `Assign(p, rv)` drops the old value of `p` first, as the `Store` of the interpreter
  does. No `Drop` statement is needed for it. The facts see the overwrite through
  `rebound_at` (a whole local) or `overwrites` (a part).
- A place behind a pointer gets `Drop(p)` right before its `Assign(p, rv)`, if the old
  value can be linear (V17). The facts give the old value a drop pair (W0601: behind a
  reference the old value is always there, ADR 0007).
- A value that nothing keeps goes into a temporary of kind `Discarded`, and its `Dead`
  at the end of its statement drops it: an expression statement, `let _ = e`, a block
  statement, the tail of a loop body, the branch of an `if` with no `else`.
- A pattern `_` over a part of a value that an arm or a `let` takes: `t := move p.k;
  Dead(t)`. So the facts see a part move and the end of the part (W0601 for a linear
  part).
- The results of tasks with no handle are `TaskResult` locals of the scope body.
  `ScopeWait` gives them their values, and the frame end ends them.

A linear value at a `Dead` is the error that W0601 reports: `scope_end` of a live
linear value. So the forms of RT14 (`let _`, a wildcard part, `print`, `match _`, an
overwrite) and V057 (a `T` moved into a holder that goes away) are one rule.

#### 5.1.4 The end of a frame

Each body ends in the order of the machine (`docs/plan/core-ir-inputs/semantics.md` 5.3):

```text
_0 = <tail operand>        // the value leaves into the return slot (a call writes _0 itself)
ScopeWait(s) -> [next, C]  // only a scope body: wait for the tasks
Dead of the block locals   // reverse declaration order (TaskResult locals too)
Dead of the tail temporaries and the promoted temporaries (5.10)
Dead of the parameters, the capability parameter and the continuation (not the environment)
Return                     // origin: the expression whose value leaves
```

A reference in `_0` into a local, a tail temporary or a by-value parameter of the frame
is a reference into a dead cell at the node that uses `_0` next: the `Return` node
(`uses(_0)`), the `Exit` of a spliced frame, or the `Ret` of a call (section 6). This
is the rule that O3-2, O3-3 and F3-7 needed, written once for each frame kind. A
reference parameter ends its own cell, not what it points into.

The `Dead` of a fresh continuation drops it: the frames of the handled body unwind
after the clause returns, as `do_return` of the effects model. A `return e` writes
`_0 = <e>` and jumps to the frame end of its own exit, which has its own `Return` with
the origin of `e` (V18).

#### 5.1.5 Jumps

`break`, `continue` and `return` exit each scope between the jump and its target, from
the innermost: the `Dead` of 5.1.3 for each one, then `Goto`. A value on its way (an
operand in a temporary of an open statement) is a temporary of an exited `Stmt` scope,
so it gets its `Dead` there (OL-3c). A `Fence` scope stops the search: W0315 for a jump
out of a handled body, a clause or a scope body. The builder reports W0315
(`Built::diags`), only at a point that can run, and ends the path with `Unreachable`; a
`return e` there evaluates `e` as an expression statement first. A `Frame` scope (a
closure body) stops the search of `break` and `continue`: that is W0111 of `typeck`.

#### 5.1.6 Cleanup chains

Each terminator with `can_abort()` gets `unwind: C`. `C` is the cleanup chain of the
frame at that point. It finishes each value that has a cell there:

```text
cleanup:     [UnwindValue(s, Drop)]                                // a scope body: cancel and join its tasks first
             UnwindKont(k) ; Dead(k)                               // a clause: the fresh continuation first
             [UnwindValue(_0, a) ; Dead(_0)]                       // `_0`, only if it has a value
             UnwindValue(t_newest, a) ; Dead(t_newest) ; ...       // live temporaries, newest first (not a promoted one, 5.10)
             UnwindValue(l_highest, a) ; Dead(l_highest) ; ...     // live locals, highest index first
             [Dead(_0)]                                            // `_0` with no value
             Dead(params), Dead(cap)                               // the parameters (also the ScopeCap `s`), the capability
             Goto(unwind_exit)
unwind_exit: UnwindExit
```

- The order of values inside a frame is the order of the unwinder of the interpreter
  (`frame_values`, `machine/effects.rs:424`): first the operand stack (today the value of
  the frame, for example the value of a scope body at its end, and each operand on its
  way), then the temporary cells newest first, then the slots from the highest. In the IR
  the value of the frame is `_0` and the operands are temporaries. So the chain finishes
  `_0` first, then the temporaries newest first, then the locals from the highest index,
  then the parameters. The effects model changes `max_slot` to compare slots, not
  resource ids, with the slot numbers of section 9.5. One order for the interpreter, the
  facts and the model (N6). The value of the frame goes before the locals, so an
  `on abort` of the value can still read a local that the value points into.
- In a clause, the fresh continuation unwinds first: the order of `step_unwind_drop`
  of the effects model. The interpreter changes to this order when it runs the cleanup
  chains (plan stage I6; N7). `UnwindKont` of a continuation that is no longer fresh does
  nothing at run time.
- `_0` is in the chain only after it gets a value: the value of a scope body is in `_0`
  across `ScopeWait`, which can abort (F3-7; soundness judge H9). Before that, the chain
  has only `Dead(_0)`, before the parameters.
- A plain-data value needs no `UnwindValue`: its `Dead` is enough. The builder writes
  `UnwindValue` for each value that is not plain data.
- `UnwindValue` of the `ScopeCap` local of a scope body cancels the tasks of the scope
  and waits for them (V084). It is the first statement of each chain of a scope body,
  before `_0` and the locals: the unwinder cancels the children of each scope in the
  frames of an unwinding and waits for them before it finishes a value of a frame (the
  prepass of `unwind_step`, `machine/effects.rs`; ADR 0006). So a task of the scope
  is not active when the chain frees a local that the task reads (`joined_at` at the
  cancel, 6.4). The IR cancel is at the same time as the cancel of the unwinder or
  later, never earlier: the prepass also runs before the chains of the frames above
  the scope body (a callee, a handled body). `Dead(s)` stays with the parameters.
- Two chains with the same suffix share the blocks of the suffix, as the drop trees of
  MIR do. The chain of a handled body and of a scope body ends at their own
  `UnwindExit`; the fact generator connects it to the site (section 6.5).

`a` (the `UnwindAction`) comes from the type:

| Type of the value | Action |
| --- | --- |
| no linear part | `Drop` |
| linear, and the type declares `on abort = f` | `OnAbort(f)` |
| linear, no `on abort` on the type, each linear part has one | one `UnwindValue` for each linear part, in field order (`extract_linear`, `machine/effects.rs:458`) |
| a linear part with no `on abort` | `Fault`: W0602 rejects each program that can reach it |

How the builder applies the table (`irbuild/cleanup.rs`, plan stage B8):

- The walk follows the fields of a struct, the parts of a tuple, the payload of each
  variant of an enum (`(p as V).k`) and the target of a `Box` (`(*p)`), in that order.
  A `Variant` step in an `UnwindValue` needs no test (V8): the unwinder finishes the
  payload only if the value has the variant. The elements of an array or of a `Vec`
  get one `UnwindValue(p[], a)` if the element type has one action for the whole
  value; else the buffer gets one action as a whole.
- A part that the walk does not follow (a recursive type on the way, an `Rc`, more
  than 16 steps deep, or more than 64 parts) gets one action for the whole part:
  `Fault` if a linear part in it has no `on abort`, else `Drop`.
- A linear extern type whose runtime gives `on abort` (a `Task` handle: a cancel) gets
  `Drop`, or `Fault` if a type argument has a linear part with no `on abort`.
- A value of a type parameter gets `Drop`: the instance decides at run time, and the
  summary of the function gives the obligation to its callers (W0602 of a generic
  callee, section 6.7).
- A value whose type has no linear part, but whose local properties say linear (a
  closure: plan stage B9), gets `Fault` if its properties have no `on abort`, else
  `Drop`. The `Drop` of a closure finishes the linear values that it owns in its
  `ByMove` fields, each with its `on abort` (`extract_linear` goes into the cells of a
  closure). A field of an environment is not a place of the IR, so the action is one
  for the whole closure.
- A parameter that is not plain data gets its `UnwindValue` too, before its `Dead`.
- A parameter that can hold a function value (a function type, or a type with a
  function type in a part; not a reference) gets `UnwindValue(p, Drop)` too, also if it
  is plain data. A parameter gets no properties from its callers, so the body does not
  know if the value is a linear closure. A caller can give a linear closure there (the
  shape `fn h(f: fn()) / fail { may(1); f() }`, called as `h(|| close(t))`). The
  closure moves into the frame of the callee at the call, so the chain of the callee
  finishes it when the callee aborts: the `Drop` of the closure runs the `on abort` of
  each linear value that it moved. The caller checks that each such value has an
  `on abort`: a run of a parameter in the summary has `Run::before` if the body can abort
  before it runs the value (an operation of a local handler with no `escapes_at` does
  not count: it aborts only its handled body), and a linear closure in the argument is
  then live across the call (W0602, `templates::held_closures`), as a value of a type
  parameter in `holds` is. Only the function parts of the argument count
  (`templates::fn_parts`): a linear part of a tuple, a struct or a payload, with its own
  `on abort`, is no error there. A parameter of a linear type with a function part
  (`(T, fn())`) gets the `UnwindValue` of its linear parts only (`unwind_parts`), so
  the chain does not drop a closure in another part: such a closure gets no
  `on abort`, and it is W0602 also if its captures have one (program 442b). The variable gets the abort and the `multi` of the call
  (`generic::copy_held`), but it is not `once`, so W0503 does not apply to it: a `multi`
  operation after the run gives no error (`once` closures have their checks in
  `templates::given_out` and `Run::after`).
- `_0` has a value from the write of the frame value (the frame end) or of a `return`
  value, to the `Return`. In a scope body `ScopeWait` comes between (5.29), so its chain
  starts with the cancel and then `_0`. `Dead(_0)` with no value has no `UnwindValue`.
- The `ScopeCap` local of a scope body is plain data, but each chain of the body starts
  with its `UnwindValue(s, Drop)`: the unwinder cancels the tasks of the scope and waits
  for them before it finishes a value. Its `Dead` stays with the parameters.
- An `UnwindValue` of a local with a cell but with no value (a `let` local before its
  value, a moved value) finishes nothing at run time; the facts see the move first.

#### 5.1.7 Captures and upvars

**Rule CAPTURE.** One function, `capture_mode(var, closure)`, decides how a closure
holds each local of an outer body that its body (or a body inside it) names. The
interpreter reads the decision from the IR (no `by_value` side table).

1. `ByMove` if the body (or an inner closure of it) moves the variable or a place below
   it: a `Move` operand, a by-value pattern (a `Consume` too), or an inner closure with
   a `ByMove` field for it. An inner closure that moves a capture makes each closure
   around it move it (ADR 0003, OR2).
2. Else `Kept` if the type is plain data and no statement of the body, or of a body
   inside it, borrows a place at or below the variable: no `Rvalue::Ref`, no binding by
   reference, no by-reference receiver or argument, no iterator over its elements. A
   borrow through a reference that the variable holds (`&(*r).f` with `r: &T`) points
   into the target, not into the cell of `r`: it does not count.
3. Else `ByRef`.
4. `Cap` and `Kont` for capability and continuation values.

How the builder applies the rule (`irbuild/closure.rs`, plan stage B9):

- The captures of a closure literal are the names of its body (and of the bodies inside
  it) that the maker resolves: a local, an upvar local, or a capture of the maker when
  the maker is a closure body. They are the fields of the environment, in the order of
  their first use. So an inner closure that names a variable of the function makes each
  closure around it capture the variable too, and `Capture::source` of the inner
  closure is the field of the maker (`env.j`, or `(*env.j)` for a `ByRef` capture).
- The builder builds the closure body with each capture as `env.k`. Then it reads the
  body: a `Move` or a `Consume` at or below `env.k` gives `ByMove`; else a borrow at or
  below `env.k` with no `Deref(Ref)` after `env.k` gives `ByRef`, and so does a variable
  that is not plain data; else `Kept`. The aggregate of an inner closure is in the
  body, so its operand (`&env.k`, `move env.k`, `copy env.k`) counts. Then each place of
  a `ByRef` capture gets its `Deref` (`(*env.k)`), also the sources of the inner
  closures. A store into a capture gets its `Drop` (5.1.3) only if the capture is
  `ByRef`.
- A `Kept` capture of a `ByRef` capture of the maker shares the cell that `(*env.j)`
  names: the cell of the variable, not a copy of its value. The mode of an inner
  closure depends only on its own body and the bodies inside it.

So `|| count += 1` is `Kept` (it writes, it does not borrow): the counter closure that
leaves its function stays legal (`125_multi_values.wf` `shared_closure`,
`ir/work/judge/p/d5_count.wf`). `|| print(norm(&p))` is `ByRef`: the closure points into
the cell of `p`, so a maker that returns it gets W0204, and a call after the end of `p`
gets W0301 (J5, J5d; open today). V13 checks the rule.

A `ByRef` capture points into the **cell root** of the variable, not into its value
root (section 6.3). A move of the variable frees its value root but not its cell: a
closure that holds `&x` reads the new value of `x` when it runs (O3-11). Only `Dead(x)`
and the unwinding of `x` end the cell.

A `Kept` cell stays readable for the closure after the end of the variable (the
interpreter today, ADR 0006 `kept`). While the variable lives, the closure and its maker
share the cell: a write of the closure (`|| count += 1`) is a write of the variable at
each node that runs the closure (6.7), so a task that writes a kept counter conflicts
with a read of the counter in the parent (W0405). No reference can point into it (V13), so its
lifetime is outside the reference fragment of the proofs (section 9.1).

**Upvars.** A clause, a handled body and a scope body do not capture into an
environment. They name each local of the site that they use as an upvar local
(`LocalKind::Upvar(site_local)`). A body inside a handled body names a local of the
function through the chain of upvar locals. An upvar local has the cell of the site
local. A read, a write, a borrow or a move of it is a read, a write, a borrow or a move
of the site local. The interpreter gives the frame the captured cells of its upvar
locals (`Var(Cap(k))`).

How the builder makes upvar locals (`irbuild/upvar.rs`, plan stage B10):

- Before it builds the bodies of a `handle`, the site finds each name of the handled
  body and of the clauses (and of the bodies inside them) that it resolves, and each
  capability that they can use (5.1.8). A name of an outer body gets an upvar local in
  the site too, so the chain of upvar locals reaches the function.
- A nested body makes the upvar local of a site local at its first use. It has the type,
  the name and the props of the site local, no `Live`, no `Dead`, and it is not in a
  cleanup chain.
- An upvar local names a whole local of the site. A capture of a closure body (`env.k`)
  is not a whole local, so a `handle` or a `scope` in a closure body names the captures
  and the `Cap` fields of the closure through an **upvar local of the environment**
  (plan stage B12). Its kind is `Upvar(env)` (or `Upvar(u)` of such an upvar local of
  the site, in a deeper body), and it has the type and the props of the environment. A
  capture is the place `u.k` (or `(*u.k)` for a `ByRef` capture), as `env.k` is in the
  closure body. All captures of one closure share one upvar local in each nested body.
  The *environment views* of a closure are its environment local and each upvar local
  whose chain of `Upvar` kinds ends at it. A view has the place type of the
  environment: `u.k` has the type of field `k`.
- Rule CAPTURE reads each view: a `Move`, a `Consume` or a borrow at or below `u.k` in
  a handled body, a clause or a scope body inside the closure counts as one at or
  below `env.k` (a closure that a nested body makes counts by its aggregate operand, as
  in the closure body). The builder builds the nested bodies before it knows the modes
  of the closure, with `u.k` for each capture. When it knows the modes, it puts the
  `Deref` of each `ByRef` capture into each place of each view (`(*u.k)`), also into the
  sources of the closures that the nested bodies make, and it keeps the `Drop` of a
  store only for a `ByRef` capture (5.1.3).
- V13 and V14 read the views too: no `Ref` names a place at or below a `Kept` capture
  in any view; a `Move` of a place below a view is valid only in a `once` closure; a
  `Kept` capture of a nested body has the source `u.j` or `(*u.j)`. V11 accepts a
  `Cap` or `Kont` field of a view. At run time a view has the cell of the environment,
  as each upvar local has the cell of its site local.

#### 5.1.8 Capabilities

Handlers are lexical, so the builder resolves each effect at each point from the static
capability environment (`CapEnv`):

- In a handled body, the innermost `handle` of `E` around the point binds `E` to the
  `Cap` local of that handled body (or to an upvar local that names it, in a nested
  body).
- In a closure, the closure's `cap_env` binds `E` to a `Cap` field of the environment if
  the closure is made inside the handled body of `E`; the aggregate copies the
  capability into that field.
- Else `E` resolves to `CapOperand::Row(E)`: the caller of the function gives it.

A clause runs in the capability environment of its site, without the capability of its
own handler (rule 6 of the effects proof). A call passes `CapArgs::Lexical(env)`: the
callee takes the capability of each effect of its row from `env`. An `on abort` call
passes `CapArgs::Root`.

How the builder applies this (`irbuild/caps.rs`, plan stage B10):

- Each body keeps the capabilities that it binds, with their places in the body: the
  `Cap` local of a handled body, the `Cap` fields of a closure, and the upvar locals of
  the capabilities of the site (made at the first perform). A perform takes the first of
  these for its effect, else `Row(E)`. As built (plan stage R0b): in a handled body
  whose handler has no clause for the operation, a perform takes the capability of the
  site for its effect, else `Row(E)` (`Builder::op_cap`): the handler passes the
  operation on to the handler outside it. V11 accepts this `Row(E)` although the
  environment of the handled body binds `E`.
- A handled body gets a new environment: its parent is the environment of the site, and
  it adds `(E, _1)`. A clause has the environment of its site. The place of an `adds`
  entry is a place of the body that opens the environment; a nested body names it
  through an upvar local.
- A closure gets one `Cap` field, after its variables, for each effect that its maker
  binds and that its body (or a body inside it) can use: an effect that it performs, an
  effect of the stated row of a call in it, and each effect if a call in it has a row
  that the builder does not know (a function with no stated row, a function value with
  no stated row, a task builtin). An effect that the code does not use gets no field,
  so a closure that only computes holds no capability (no W0313 for it). A closure with
  `Cap` fields has its own environment: its parent is the environment of the maker, and
  it adds `(E, env.k)` for each field. `ClosureDecl::cap_env` stays the environment of
  the maker.
- The site of a `handle` finds the capabilities of the handled body and the clauses by
  the same rule, with only the calls inside closures counted: a call outside a closure
  passes the lexical environment and needs no place.

#### 5.1.9 Builder limits

The parser bounds nesting at 96 levels and cuts long operator chains into hidden locals
(`docs/architecture.md`, "Size limits"). The builder recurses only along that nesting,
so its depth is bounded. It runs inside `weft_sema::on_large_stack`. Long flat chains
(`1 + 1 + ...`, `t && t || t ...`, 20 000 terms) give long straight lines of blocks;
each later pass works over blocks in reverse post-order with a worklist, so its cost is
linear on such chains. `crates/weft-cli/tests/limits.rs` and
`crates/weft-check/tests/scale.rs` run with the IR pipeline in each stage of the plan
that changes the builder or the analysis.

As built (plan stage B12):

- At the end of the build, `weft_ir::order::renumber` gives the blocks of each body new
  numbers in reverse post-order. The walk visits the successors of a block from the
  last one, so the first successor comes right after its block: the next block of a
  call before its cleanup block, the first arm of a `Switch` before the others, the
  body of a loop before its exit. The blocks that the entry does not reach come last.
  So the text reads from top to bottom, and each edge that is not a back edge goes to a
  larger number. The verifier does not need this order: it computes its own.
- The verifier has no pass that is quadratic in the blocks. The dominators come from
  the algorithm of Lengauer and Tarjan (a wide `match` has one block with an edge in
  from each failed test). The storage rules V4 to V6 keep one bit set of cells only for
  the entry and for each block with more than one edge in; a walk from such a block
  goes on into each block with one edge in, and a worklist takes these blocks in
  reverse post-order. So the memory is the join blocks times the locals / 64 words.
- The size of the IR itself is not linear in the source in one case: each abort point
  lists each live temporary in its cleanup chain, and a temporary of an outer statement
  (the value of an `if` statement) lives across all of its inner statements. So nested
  `if` statements with calls give about depth times calls cleanup blocks (80 levels with
  100 calls each: 330 000 blocks). The nesting limit of the parser bounds the factor.

### 5.2 Function body, parameters, exit [2.1]

```text
body f (Fn):  params _1.._n (cells at the entry), _0
  bb0: <body block into _0>; <frame end>; Return
  unwind_exit: UnwindExit
```

- A by-value parameter is a local of the frame. A reference parameter is a local of
  reference type: a place through it is `(*_i).proj`.
- A by-value parameter is built in place (ADR 0007): at the entry, `Uninit(_i.q)` for
  each place field path `q` of its full type (5.17), also below a variant or a `Box`.
  A path that stops at a struct or an enum of a cycle on the way stands for each place
  field at or below it.
- The row capabilities are `CapOperand::Row(E)`.
- A test body is a `Test` body with no parameters.
- **Goes away:** the second `Param` root of a by-value parameter that holds references
  (α of `Deref`, section 6.3); "the temporaries of the tail get no `scope_end`"
  (`stmt.rs`); `check_returned_refs` after `op_refs` (the local W0204 forms are
  `error(_0, Return)` in the spec, section 6.9).

### 5.3 `let` and patterns [2.2]

```text
let x = e        =>  Live(x); <into(e, x)>
let x: T         =>  Live(x); Uninit(x)                (a tuple pattern: the same for each binding)
let (a, b) = e   =>  t := <e>; Live(a); a = move t.0; Live(b); b = move t.1   (copy for plain data)
let S(a, b) = s  =>  Live(a); a = move s.0; Live(b); b = move s.1; Consume(s)  (a linear struct)
let _ = e        =>  t := <e>; Dead(t)
```

- The binding is one `Assign` node after the nodes of the value. A call result binds at
  the `Ret` node of the call (section 6.2), so no node both invalidates and binds.
- **Goes away:** `assign_local`, the cell root of a reference local, `point_local`,
  `wild_drops`, `drop_linear`.
- **Closes:** O3-2: the temporary of a handled body ends before its `Return`; `_0`
  holds the value across that free; `Exit` uses `_0`: W0301.

### 5.4 Expression statements and place statements [2.3]

```text
e;  (a value)            =>  Stmt scope { t := <e>; Dead(t) }
p;  (a place of a local) =>  Stmt scope { <index temporaries>; Bounds(..); Mention(p) }
{ ... v };  (a block)    =>  Stmt scope { t := <block>; Dead(t) }
```

- A place in statement position names the place. It reads only the lengths of its
  indexes. It moves nothing (OR6).
- A discarded value always gets a temporary and its `Dead`: a scope statement (O3-1),
  a spawn statement with a handle type (O3-4, unless it is the `dest: None` form of
  5.29), a block statement (V118).
- The tail of a block whose value nothing keeps (the branch of an `if` with no `else`,
  a loop body) is not a place statement (ADR 0003, 5.1.3): a tail place whose value is
  not plain data moves into a `Discarded` temporary, and its `Dead` drops it
  (`t := move p; Dead(t)`); a tail place of plain data is a `Mention`. As built (plan
  stage F8, `irbuild/stmt.rs` `drop_tail`; review of stage F8, hole H2): until F8 the
  builder gave a `Mention` there, which accepted `if c { v }; print(v.len())`. The tail
  of a frame body whose `_0` is `()` (`fn f() { v }`) stays an expression statement, as
  in the old lowering.
- **Goes away:** `drop_value` and its early returns, `discard_block_value`,
  `local_place`.

### 5.5 Assignment to a local: `x = v` [2.4]

```text
x = v   =>  t := <v>; x = move t
```

- The value runs first, then the target, then the store (`compile.rs:481`). The
  `Assign` drops the old value.
- `x = v` on a reference local gives `x` a new reference. `x += v` on a reference local
  writes through it: `(*x) = (*x) + v` (RT9).

### 5.6 Assignment to a place [2.5]

```text
p.f = v       =>  t := <v>; <place p>; p.f = move t
(*r).f = v    =>  t := <v>; [Drop((*r).f)]; (*r).f = move t     (Drop if the old value can be linear)
v[i] = x      =>  t := <x>; ti := <i>; Bounds((*v), copy ti); (*v)[ti] = move t
```

- The target place runs after the value (its index expressions too).
- The source names the target before the value. So a value that gives the base of a
  variant step of the target a new value is W0301, also when the test of the variant
  after the value would stop the run (`e.A.hp = { e = Two.B(..); 5 }`, and the same
  with `+=`): the write uses the `N` variable of the step, which binds where the value
  starts (6.3).
- A new value of a part of a local is an assignment to a move path. The fact generator
  gives each move path that the body assigns its own fact variable (section 6.3): the
  part holders of today (`part_holder`, `retire_holders`, `retire_stale`, S069) are
  this rule.
- A self-reference field of a `!Move` struct: the `Assign` emits `ref_at` and `ref_in`
  (W0605).
- **Goes away:** `drop_replaced_uses`, `assigned_places`, `field_referents`,
  `writes_through`.

### 5.7 Compound assignment: `x += v`, `x -= v`, `x *= v` [2.6]

```text
x += v   (x a local)        =>  t := <v>; t2 := Add(copy x, move t) as T; x = move t2
p += v   (p through a ref)  =>  t := <v>; t2 := Add(copy p, move t) as T; p = move t2
```

`-=` and `*=` are the same with `Sub` and `Mul`. The grammar has no other compound
assignment.

The integer type is in the `Binary` right side, from the THIR (`int_ty`). The
span-keyed `int_ops` table goes away (RR14). The builder writes each `Deref` that the
type asks for (RT9, V014, V098).

### 5.8 Names, field places, index places, slices [2.7]

| Source | IR place |
| --- | --- |
| `x` (a local) | `x` |
| `x` (a local of the site, in a clause, handled body or scope body) | the upvar local `u` with `Upvar(x)` |
| `x` (a closure capture, `ByRef`) | `(*env.k)` |
| `x` (a closure capture, `ByMove` or `Kept`) | `env.k` |
| `x` (a closure capture, in a clause, handled body or scope body inside the closure) | `u.k` or `(*u.k)`, with `u` the upvar local of the environment (5.1.7) |
| `r.f` with `r: &S` | `(*r).f` |
| `b.f` with `b: Box<S>` | `(*b).f` (`Deref(Box)`) |
| `h.f` with `h: Rc<S>` | `(*h).f` (`Deref(Rc)`) |
| `v[i]` with `v: Vec<T>` | `ti := <i>; Bounds(v, copy ti); v[ti]` (unstable element step) |
| `a[i]` with `a: [T; n]` | `a[ti]` (stable element step) |
| `t.0` | `t.0` |
| `o.Some` | `td := Discriminant(o); Switch(move td) [Some: next, otherwise: Unreachable]`, then `(o as Some).0` (the interpreter faults on another variant) |
| `o.A` with `A` of no field or of more than one field | no place: `typeck` rejects it (W0121, plan stage R0b), so the body gets no IR (5.36) |
| `&v[]` | `&v[]` (`Elems`) |

No expression writes a split step. A split place (`v[..k]`, `v[k..]`) comes only from a
signature, for example the result of `split_at`. α gives it the split step of the
`SplitId` of its call node and parameter when the summary applies (6.3, 6.7). So
`Proj::Split` appears only in interface places of a summary.

The builder writes each implicit dereference of the THIR (`adjust`). So `held_refs`,
`deref_lval`, `through_ref`, the `*rs` roots of `held_root` and `handle_deps` become α of
one projection (section 6.3). A read through `(*h).f` names `h`, so a task that reads
it reads the handle (O3-6).

### 5.9 Borrow [2.8]

```text
&p        =>  t := &<place p>
&p[]      =>  t := &<place p>[]
&value    =>  tv := <value>; t := &tv          (tv in the current Stmt scope)
&plain    =>  tv := <plain>; t := &tv          (tv promoted: in the Frame scope, 5.10)
&plain.f  =>  tv := <plain>; t := &tv.f        (the base value promoted; also `&plain.f.g`, `&(1, 2).0`)
&b.items  =>  t := &(*b).items                 (names b: a read of the Box, OL-R2d-box)
```

`plain` is a value (not a place) of plain data with no function part and no resource
part (`weft_sema::props::ir_promotes`): a constant (`&1`, `&"s"`, `&true`, `&()`,
`&2.s`), a tuple or a struct of plain data (`&(1, 2)`, `&P { x: 1, y: 2 }`), the result
of a call or an operator (`&g()`, `&(a + 1)`). A `Vec` literal, an array and a struct
with a `Vec` are not plain data: `&mkv()[0]` and `&V { v: Vec.new() }` borrow a
temporary of the statement (W0301 at a later use, `32_temporaries.wf`).

A borrow does not read the value. A borrow of a place field with no value is a use
(W0304). **Goes away:** `temp_root` (S007).

### 5.10 Temporaries [2.9]

A temporary ends at the end of its `Stmt` scope, or at the frame end for a tail
temporary of a frame body. Each frame kind uses 5.1.4. The summary of a closure or a
clause reports the frees of its own temporaries as frees of the callee frame root, not
as `scope_end` of hidden variables (`Summary::dropped` goes away).

**Promoted temporaries.** Weft has no `let` extension of temporaries: `let r =
&mkv()[0]; print(r)` is W0301. But a borrowed temporary of plain data (5.9) is a
*promoted* temporary (`TempKind::Promoted`): it ends with its frame, not with its
statement. So `let r = &1; print(r)` (`temp_copy` of `32_temporaries.wf`, no marker)
is valid, and `fn f() -> &u64 { &1 }` is W0204 (`error(_0, Return)`, 6.9: a reference
into a local of the frame at the `Return`).

- The builder writes `Live(t)` at the borrow and puts `t` into the `Frame` scope. So
  each exit of the frame (the frame end and each `return`) has `Dead(t)`, with the
  tail temporaries (5.1.4). The `Live` can be in a branch: on a path that did not run
  it, the `Dead` has no cell to end (V4 allows it, and the interpreter does nothing).
- The `Live` can be in a loop. Each run of it makes a new cell (V5 allows it); the old
  cell stays, so a reference of an earlier iteration stays valid
  (`while i < n { v.push(&(i + 1)); i += 1 }` keeps one cell for each element). The
  facts see one variable `S(t)`: its first value after a `Live` writes nothing (6.4),
  and its `scope_end` is at the frame exit.
- No cleanup chain lists `t` (5.1.6): its value is plain data, so the unwinder has
  nothing to finish (V6 allows the cell at `UnwindExit`).

Why this rule: it is the rule of the old pipeline. The old lowering gives a temporary
of plain data no variable (`Lower::temp_root`: no `may_free`), so no node ends it in
the body, and the check of a returned reference sees a temporary of the frame (W0204).
At run time, both engines keep the value of a temporary cell of plain data after its
end and the oracle does not mark the cell as ended (`Heap::end_cell_value`): a read
through the reference runs clean, after the statement and after the frame. So the rule
changes no run-time behaviour. A temporary that is not plain data can hold a linear
value or a buffer, and its end frees them: it keeps the end of its statement.

Two choices that the rule does not take: a constant place that never ends (Rust
promotion to `'static`) accepts `fn f() -> &u64 { &1 }`, which the old pipeline
rejects, and covers only constants, not `&g()` or `&(a + 1)`; a temporary with its
`Live` at the frame entry shares one cell between the iterations of a loop, so a
reference of an earlier iteration would see a later value.

The old lowering also promotes a plain-data temporary that holds a reference, but it
drops the references in it: `let rr = &&v; let w = v; print(rr.len())` is accepted
and faults at run time. The IR keeps them: `t := &v; rr := &t`, and the facts see
`rr` through `t` into `v`.

A known false positive of this rule with loops (stage F10b, review of stage F10,
`pt09`): `v.push(1); while i < 3 { rs.push(&&v[0]); i += 1 }; print(rs[0])` is W0301.
`S(t)` points into `v[]` at each node, so the change of `v` before the loop makes it
invalid, and the path with no iteration takes that to the read. A new value of `S(t)`
at its first value in an iteration would be unsound: `rs` keeps the references to the
cells of the earlier iterations, and a later change of `v` must make them invalid.
The fix is a version for each definition (plan track P1; test `ir_loops`
`a_promoted_temporary_in_a_loop_after_an_earlier_change_is_a_known_false_positive`).

A receiver value of plain data that a method borrows (`self` by reference, 5.19) is a
borrow of a value too: `mkp().px()` with `fn px(self) -> &u64 in self` puts `mkp()`
into a promoted temporary, and `let r = mkp().px(); print(r)` is valid, as in the old
pipeline.

### 5.11 Blocks and tails [2.10]

```text
into({ s1; ...; sn; e }, dest)  =>  Block scope { Stmt{s1} ... Stmt{sn}; into(e, dest) }; <Dead of the block locals>
```

The value moves into `dest` before the block locals end. A reference in the value into
a block local is invalid after the end (`hold_out` and `use_held` of RT1/F1 go away).

### 5.12 `if`, `&&`, `||` [2.11]

```text
into(if c { a } else { b }, dest)  =>  tc := <c>; Switch(move tc) [true: bbA, false: bbB]
  bbA: into(a, dest); Goto(join)      bbB: into(b, dest); Goto(join)
a && b  =>  t := <a>; Switch(copy t) [false: done, true: bbB];  bbB: t = <b>; Goto(done)
```

The temporaries of the condition belong to the statement around the `if`. A condition
that is a place or a constant is the operand of the `Switch` itself (no code runs
between). `a && b` and `a || b` write `dest` itself and switch on `copy dest`. But if
`dest` is `_0`, `t` is a temporary and `_0 = move t` comes at `done`: `b` can abort, and
a cleanup chain finishes `_0` only when the frame has its value (V16). Each
branch has a `Stmt` scope of its own: its temporaries end before the join. With no
`else`, the value of the `then` block is dropped (its tail place moves, 5.4) and `dest`
gets `()`. The value of
each branch moves into `dest` (S059, V059). A branch of type `Never` ends in
`Unreachable` or in a jump. **Goes away:** `branch_state`, `set_branch`, `joined`,
`join_uniq` (the join of the analysis), `retire_stale`, `join_val`.

### 5.13 `match` and its patterns [2.12]

```text
into(match e { P1 => a1, P2 => a2 }, dest)
  =>  s := <place_or_temp e>
      td := Discriminant(s); Switch(move td) [v1: bbA1, v2: bbA2, otherwise: Unreachable]
  bbA1: Block scope { <bind P1 from s>; into(a1, dest) }; Goto(end)
```

This is the form for flat variant patterns. The general rule, which the interpreter
follows today (`Op::Match`: `pat_test`, then `pat_bind`; the first arm that matches
wins):

```text
test_i:  the tests of P_i, in pre-order, left to right:
           a variant at place q:          td := Discriminant(q); Switch(move td) [v: next, otherwise: test_i+1]
           an integer or bool literal:    Switch(copy q) [lit: next, otherwise: test_i+1]
           a unit literal:                no test (`()` has one value)
           a string literal:              tb := Eq(copy q, const "..."); Switch(move tb) [true: next, false: test_i+1]
                                          (a `String` is plain data; else tq := &q and Eq(move tq, ..))
           a tuple, a binding, `_`:       no test (a tuple tests its parts)
         then: Block scope { <bind P_i from s>; into(a_i, dest) }; Goto(end)
test_n+1: Unreachable                    (W0120 says that the arms cover each value)
```

- No binding and no move happens before all the tests of the arm pass. A test only
  reads (`Discriminant`, `copy` of a scalar, a borrow for a string). A `Variant`
  projection comes only after the test of its variant (V8).
- The temporaries of the tests (`td`, `tb`) end on each edge out of their tests: first
  in the block after the last test of the arm, and in a block of its own on each failed
  test, before the `Goto` to the tests of the next arm. They are in no scope. The
  bindings live in the `Block` scope of the arm; the value of the arm has a `Stmt`
  scope inside it.
- The arm takes the value if a binding moves a part of it, or if the scrutinee is a
  temporary. A `let` always takes it. `let (a, b) = e` puts the value in a temporary
  first; `let S(a, b) = s` takes the parts of the place `s`.
- A binding by value: `x = move (s as V).0`. A binding through a reference (the
  scrutinee is `(*r)`): `x = &((*r) as V).0`. A binding of a reference payload by value
  copies the reference, and α of a copy of a reference is the places that the stored
  reference points into (R3RT2).
- A pattern `_` over a linear part of a value that the arm takes: `t := move (s as V).k;
  Dead(t)`.
- An arm that matches a variant with no payload consumes a linear local scrutinee:
  `Consume(s)` (ADR 0007 `empty`).
  As built (follow-up F20.1, issue 47): a type with a function part (`Option<fn()>`) has
  no linear part, but its value can hold a linear closure. The arm also consumes such a
  value if the root of the place is a temporary, or a local that has the flag `linear`
  from the analysis (`binding_props_of`, 2.3). On this path the value holds no closure,
  so the `Consume` is sound. Before the fix the arm `None` did not end the value, and a
  `match o { Some(g) => g(), None => {} }` was W0601 at the end of the scope of `o`. A
  temporary has no later use, so its `Consume` cannot make a use after a move. A
  capture (`env.k`, `u.k`) does not get it: a `Consume` there would make the capture
  `ByMove`, and a move of plain data breaks V9. A struct pattern does not get it
  either: a `_` over a part of a function type does not move it, so a `Consume` would
  hide a lost closure. The bad case stays W0601: an arm `Some(_)` does not run the
  closure, and the local is still linear at its end.
- An arm that matches a variant whose payload holds nothing linear (`Two(n)` with
  `n: u64`, no part that can be linear or hold a function value) also consumes a linear
  scrutinee, if the `match` takes the value: an arm moves a part of it, or the value is
  a temporary (`Act::Empty`, `Plan::takes_all`). Then no code reads the value after the
  `match`, so the `Consume` cannot make a use after a move. An arm whose body names the
  scrutinee (`Two(n) => p`) has no `Consume`: the body can read the value or move it.
  If no arm that moves a part comes to the end of the `match` (each one returns), the
  builder takes the `Consume` statements out again: the code after the `match` can read
  the value (`match p { One(a, t) => { return One(a, t) }, Two(n) => {} }; p`).
  Before, the arm `Two(n)` did not end the value, and
  `match p { One(a, t) => close(t), Two(n) => {} }` was W0601 at the end of the scope
  of `p`. A `match` that takes no part (`One(a, _)` in each arm)
  does not consume the value: it stays live after the `match`.
- W0120 (exhaustiveness) stays in `typeck`. A variant pattern in a `let` is W0113 in
  `typeck`: a `let` pattern never fails.

### 5.14 Loops [2.13]

```text
while c { b }    =>  head: Stmt scope { tc := <c> }; Switch(move tc) [true: body, false: out]
                     out:  <Dead of the condition temporaries>; Goto(exit)
                     body: <Dead of the condition temporaries>
                           Block scope { b (tail in its own Stmt scope) }; Goto(head)
loop { b }       =>  head: Block scope { b }; Goto(head)
for p in e { b } =>  it := Iter(Elems(<place_or_temp e>))   (or Range(lo, hi))
                     head: Live(x); IterNext(it, x) -> [next: body, done: out]
                     out:  Dead(x); Goto(exit)
                     body: Block scope { <bind p from x>; b }; Dead(x); Goto(head)
                     exit: Dead(it)
break / continue =>  <exit scopes up to the loop>; Goto(exit / head)
```

- Each statement of a loop body, the tail too, is in a `Stmt` scope of its own. A tail
  value goes into a `Discarded` temporary (5.1.3). With no condition temporary, the
  `Switch` of a `while` goes to the exit itself.
- The condition of a `while` and the source of a `for` run before the `Loop` scope
  opens: a `break` in them goes to an outer loop, as in `typeck`. The temporaries of the
  source belong to the `for` statement, so they end after `Dead(it)`.
- `x` is a temporary (`Scrutinee`) of a `Stmt` scope of each iteration: `break` and
  `continue` end it, and the head can give it a new cell (V5). The bindings of `p` are in
  a `Block` scope inside it. A `for` pattern has no test.
- The place of `Elems` has the type `[T]`: `v[]` itself, or `v` with an `Elems` step for
  `for x in v`. `x` has the type `T` for a scalar `T` (an integer, `bool`, `()`,
  `String`, `Duration`), else `&T`. `it` has the type `Iter<type of x>` and the `@ uniq`
  mode of the local of the place.

- The loop is a cycle in the CFG. The analysis iterates to a fixpoint with widening at
  the loop head (section 6.6). **Goes away:** `lower_loop`, `LoopHead`,
  `FnFacts::rewind`, `Locals::restore`, `next_carry`, `retire_loop_stale`, the pass
  bound W0707. V025, V041 and RR1 came from the passes.
- An element of scalar type is a copy. Another element is a reference into the buffer.
  The iterator is `@ uniq` if its source is (RT18). `IterNext` reads the length at each
  step.
- As built (plan stage F10a, facts): `Iter(Elems(q))` is a borrow of `q` (`uses` of the
  variables of `q`, `reads_at` of its pointers); the value of the iterator points into
  α(`q`) and the handle places on the way, and is `@ uniq` if the value of the local of
  `q` is. `Iter(Range(a, b))` reads its operands and holds nothing. `IterNext(it, x)`
  uses the variables of `it`, reads its place and the places that it points into, and
  gives `x` the element as an `Assign` of a whole local: a reference into the places of
  the iterator (an element type that can hold a reference), else plain data. The `done`
  edge gets the same state; the block there ends `x`. The iterator does not point into
  the places that the elements point into (the old lowering added them): so a stale
  reference in an element is an error at the first read through the element, not at the
  `for` (`r3/redteam/p/i5_formatch.wf`, class `moved`).

### 5.15 `return` [2.14]

`return e => into(e, _0); <exit all scopes of the frame>; <end of parameters>; Return`
(origin: `e`). In a closure, `return` leaves the closure frame. W0315 for a handled
body, a clause or a scope body.

### 5.16 Operators and literals [2.15]

```text
a + b    =>  ta := <operand a>; tb := <operand b>; t := Add(move ta, move tb) as T
a == b   =>  ta := &<place a>; tb := &<place b>; t := Eq(move ta, move tb)   (not plain data)
-a, !a   =>  ta := <operand a>; t := Neg(move ta) as T
"{a}{b}" =>  ta := <operand a>; tb := <operand b>; t := Concat(...)
```

Choice A: `r.hp + { v.push(..); 1 }` copies `r.hp` before the push (safe), and a
comparison of two `Vec`s borrows each where it is written, so a push in a later operand
invalidates the borrow: W0301 (N1 of `docs/plan/core-ir-inputs/semantics.md`, probe p2). `-128` is one literal.

- `a - b`, `a * b`, `a / b`, `a % b` and the comparisons are the same as `+` and `==`.
  `/` and `%` by zero, and an overflow, are faults that stop the run (5.33).
- The type pass gives W0102 for an operand type that has no such operator. Integers have
  each operator. A `Duration` has `+`, `-` and the order (`<`, `<=`, `>`, `>=`). A
  `String` has `+` and the order. Each type has `==` and `!=`. A type parameter has no
  other operator. The type of a closure parameter can come after the operator, so the end
  of the body checks it (`Tc::check_late_ops`).
- An interpolation `{e}` in a string is a read position, as `print` is: a place of
  another type than plain data is borrowed where it is written (`t := &p`), and `Concat`
  reads through the borrow. The interpreter compiles each part to `ToStr`. The value is
  not moved.
- `2.s` (an integer, a dot and a unit name) is a `Const::Duration`. The THIR `res` table
  gives the unit.
- `a..b` is valid only as the source of `for` (`IterSource::Range`). `typeck` reports
  W0114 for each other range.

### 5.17 Aggregates [2.16]

```text
(a, b)           =>  ta := <a>; tb := <b>; t := Tuple(move ta, move tb)
S { b: x, a: y } =>  tx := <x>; ty := <y>; t := Struct(S)(move ty, move tx)   (written order; field order in the aggregate)
S(x, y)          =>  in the order of the fields of S
Some(a)          =>  ta := <a>; t := Variant(Option, Some)(move ta)
[a, b]           =>  ta := <a>; tb := <b>; t := Vec(move ta, move tb)      (Array if the expected type is an array)
```

- A part that moves is a temporary that lives until the aggregate: a jump or an abort in
  a later part finishes it (its `Stmt` scope and the cleanup chain). **Goes away:**
  `hold_moved`, `hold_later`, `hold_part`, `take_held_here` (RT4, V015, V072, OL-3c, S072).
- A struct with a place field that the literal does not give: `Uninit(t.f)` after the
  aggregate, for each place field at each depth of the full type. The walk is keyed by
  the full type with a visited set, so a recursive or polymorphic type ends (Q3-1, V062,
  the R3a review item on `place_paths`). The aggregate has one operand for each field;
  the operand of a field that the literal does not give is `const ()`, and the `Uninit`
  after the aggregate tells that the field has no value.
- A call result is built in place too (ADR 0007): `Uninit(dest.q)` after the call, on
  its normal edge, for each place field path `q` of the result type. The result of a
  perform is the value of a `resume`, which a place of the clause held: no `Uninit`.
- A `!Move` part that the aggregate builds (a literal or a call result, not a place) is
  built in place: its temporary has `in_place: true`, as the old lowering, which reports
  W0604 only for an argument of a call.
- `[a, b]` is an `Array` aggregate if the THIR type of the literal is an array (the type
  of a field or a parameter gives it), else a `Vec` aggregate.
- A variant with no payload as a value (`None`, `Color.Red`) is a `Variant` aggregate
  with no operand. A variant or a function item as a function value is section 5.23.
- A struct literal that gives a place field a reference: `ref_at` with no `ref_in`.

### 5.18 Calls of function items [2.17]

```text
f(x, y)  =>  tx := <operand x>; ty := <operand y>;           (parameter order)
             Live(t); t = call f<T..>(move tx, move ty) caps Lexical(env) -> [next: bb, unwind: C]
```

- One terminator for each call form. A by-value argument moves where it is evaluated.
- The THIR `CallInfo::args` gives the argument of each parameter (ADR 0009): an index
  into the written arguments, or the trailing block. The builder evaluates the
  arguments in that order. A parameter with no argument is W0103 of `typeck`, so the
  body has no IR. `sim.run` can leave out `workers`: then the argument is the constant
  `4u64` (5.30).
- A place argument skips its temporary only if no later argument can run code (5.1.1),
  and only in a call with no receiver: the read of a receiver comes after the
  arguments (5.19).
- A `!Move` value built for a parameter of its own type (the declared type, not a type
  parameter), or for `Box.new` and `Rc.new`, has `in_place: true` (W0604 skips it).
- `unwind` is present if the callee can abort by its kind (V10): each callee but an
  extern function whose stated row is empty and that has no run-time meaning. The
  stated row of an extern function is its full row. An extern function that the
  runtime can make fail with an empty row (`raises`, as `FsCap.read`) gets no stated
  row, so its calls get an `unwind` block. The fact generator keeps the abort edge only
  when the summary says the call can abort.
- An extern function of the prelude gets its `FnDecl` at its first call in a body that
  the builder finishes (`Built::fns`). `sim.run` (the function `run` of the standard
  module `sim`) and `with_timeout` have their `Intrinsic`.
- The cleanup chain of a call is the chain of 5.1.6 (plan stage B8,
  `irbuild/cleanup.rs`). Chains share their suffixes: one block for each local and the
  block after it.
- **Goes away:** `item_arg_slots`, `eval_item_args`, the `arg_order` export (RR10),
  `hold_operand`, `hold_generic`, `release_generic`, `callee_drops`, `item_fn_args`,
  `arg_tasks`, the "call again" nodes (a `Many` run applies a second time at `Ret`).

### 5.19 Method calls [2.18]

```text
x.m(a)  (self by reference)  =>  ta := <a>; tr := &<place x>; t = call m(move tr, move ta)
x.m(a)  (self by value)      =>  ta := <a>; t = call m(move <place x>, move ta)
T.f(a), module.f(a)          =>  a function item call
E.op(a), op(a)               =>  a perform (5.26), from the THIR `res` of the name
f(a) { block }               =>  f(a, || { block })          (a trailing block is a closure with no parameters)
```

The receiver is a place first; the call reads it after the arguments (p7, p8). The
index value of a receiver place is fixed before the arguments, and the element is the
one at that index when the call reads the receiver, after the arguments: the `Bounds`
before the arguments gives no safety, the check of the index at the read does (the
engine checks it again, 8.1; `w.entities[0].plus(reorder(&w))` runs `plus` on the
element that `reorder` put at index 0). A variant step of a receiver place is tested
before the arguments too, and read after them. So an argument that gives the base of
the step a new value (an assignment, a move, a change through a reference or by a
call) is W0301: the read uses the `W` variable of the test (6.3). The engine checks
the tag again at the read (8.1).

The THIR `Recv::mode` gives the read: `Borrow` is `tr := &<place x>` (a `Receiver`
temporary), `Ref` copies the reference, `Value` copies plain data and moves another
value, `Deref` copies the value through the reference (`adjust` of the receiver has the
dereferences). A receiver that is not a place goes into a `Receiver` temporary first;
with `Borrow` and a value of plain data it goes into a promoted temporary (5.10).
`s.spawn(..)`, `t.join()`, `t.detach()` are `Spawn`, `Join`, `Detach` (5.29). **Goes
away:** `note_via_call`, `finish_via_calls` (QA6): `writes_via` at a call is one rule of
the template.

### 5.20 Generic calls and type parameters [2.19]

- The IR is generic: a value of type `T` is a local of a type parameter. Its props are
  "maybe linear, maybe not plain data" (`Props::generic`). The builder writes `Dead` and
  `UnwindValue` for it as for a value that is not plain data.
- The `drops` and `holds` parts of the summary are queries over the IR (section 6.7).
- The types are final when the builder runs, so a move of a value whose type was an
  inference variable is a move or a copy for sure (`tentative`, `settle_moves`, V060 go
  away).
- A generic function item as a value is `Const::Fn(f, tys)`. A value that code outside
  the body can run gets the summary check of `f` with those type arguments where it is
  made (RR9, V081).

As built (plan stage F20): the fact generator writes the facts of the component of a
generic body with each type parameter linear (`props::GenericBody`; `once` stays as the
type says). A variable that is linear only through a type parameter names them
(`VarInfo::generic`). The queries `drops`, `holds` and `forks` of section 6.7 run over
these facts (`factgen::generic::finish`), and then such a variable loses `linear`: the
generic body has no error for it. A value of a type parameter can be a function value
(`FnVal::Param` of a parameter of a type parameter, `reach_fns`, the result of a type
parameter; V075, V056). Each `Const::Fn(f, tys)` gets the checks of a call of `f` with
`tys` in a part of the graph of its own (`generic::item_values`): a variable of a type
argument in `holds` across a node that can abort or resume more than once, and a dropped
value of a type argument in `drops`. A call of `f` applies the parts with its type
arguments (6.4 `Call`).

As built (hole H2 of the review of #441): a value that is linear by its own type can
have a part of a type parameter: `p: (A, T)` with a linear `T`, a struct `S<A>` with a
field `t: T`, `Option<(A, T)>`. Before the fix, `props::ir_linear_params` of such a
type was empty, so a call did not find the argument that gives the type argument of
`A` (`held_args`, the part `drops` of a closure), and the facts did not show the part
`A` of the value. Now `props::ir_part_linear_params` gives the type parameters of the
parts also for such a type. The call uses it to find the argument. The variable of the
value keeps `linear`, and `Generic::parts` names the type parameters of its parts:
`generic::finish` adds them to `drops` if the value goes away, and to `holds` if it is
live across a node that can abort or resume more than once. (The part `holds` of a
value whose `on abort` comes from a type argument was there before, through
`Generic::on_abort`.) The effects proof refuses a body that holds such a value across
an abort (`proof::EFF_GENERIC_ABORT`), so the cases of `holds` are in
`crates/weft-check/tests/data/generics/held_parts.wf`, not in the corpus.

As built (issue #139): the result of a call of a function value keeps the function values
and the places of their environments (`transfer::with_fns`) when its type can hold a
function value or names a type parameter. Before, a call `f()` with `f: fn() -> T` in a
generic body gave a value with no function values, so the part `ret` of the body had no
`RetFn::Param`, and a caller that gives `T = fn()` did not run what `f` returns at a later
call of the result (`let g = pick(mk); ...; g()`).

As built (follow-up F20.2, the review of group F at a813be3): five changes.

- F-1. An argument that the callee holds (part `holds`) moves at `Main`, as each
  argument. Before the fix it moved at `Ret`, so a closure that the callee ran during
  the call could read the moved value, and a `once` closure (plain data in the IR)
  did not move at all. Now a variable of its own stands for the held value
  (`templates::held_args`): a variable of the type argument if the argument can hold
  a linear value (`None` holds none), or if the type is not `many` (`once`, `!Move`);
  else a variable of a linear or `once` closure in the argument. The variable is live
  across a node of its own (`generic::held_node`). After the clauses of the local
  handlers are in the facts, that node gets the abort and the `multi` of `Main`
  (`generic::copy_held`). A value that no argument gives keeps the abort and the
  `multi` of the summary.
- FP-1. The type argument gives the held variable, not the type of the argument. A
  tuple `(Tx, u64)` with only `B = u64` in `holds` is no W0602.
- F-2. A `join` of a result of a type parameter ends a task only if one parameter
  names a type parameter, the parameter is not a reference, and the argument holds
  the handle of one task site (`transfer::call_out`, `back_tasks`). A callee with two
  handle arguments can give one back and the other away. The O3-9 case
  (`id(t).join()`) stays accepted.
- P-1 (not of group F). A move of a `ByMove` capture in a closure body also frees the
  places of the capture (`moved_part`): they have no owner, so before the fix a
  reference into the capture stayed valid after the move.
- P-2 (not of group F). A `fork` branch that a closure body makes and gives to a
  callee gets the captures of a branch of a function body (`task_captures`), if the
  maker is the body that the template emits. A `Kept` or a `ByRef` capture of the
  maker is the variable of its source (`alpha::capture_source`). So W0401 and W0403
  apply. The task stays pinned, and the cell of a variable of another body is not
  `kept`: a closure can take the task out of the scope of that body (RR4).

As built (follow-up F20.3, the second review of group F at b6a417f): two changes.

- B-1. A clause of a local handler runs while the call waits, so it runs after the call
  moved its arguments at `Main`. The facts of the clause go to the run node
  (`handlers::project`), and the spec gives `moved` only at a node after the node of the
  move. So a clause that used a moved argument was no use after the move. Now a use of
  the clause of a variable that the run node moves also goes to each successor of the
  run node (W0302). This is also true for a call that is not generic: the hole was
  there before group F.
- I-2. One `once` or linear closure in two operands of one node (`(f, f)`,
  `pair(f, f)`) moves two times at that node. For each second move of a whole local,
  the variable moves and then is used in a part of the graph of its own
  (`templates::dup_moves`): W0502 (W0302 for a value that is not a closure). A closure
  that moves nothing is plain data and can go two times.

As built (follow-up F20.4, the third review of group F at d1ddac6): two changes.

- B-2. A clause that reads a reference into an argument that the call moved got no
  W0301: the fix of B-1 looked only at a use of the moved variable. The check of the
  uses of a clause now runs after the owners and the versions of the parts are in the
  facts (`handlers::late_uses`). A use of the clause also goes to each successor of the
  run node if the run node moves the variable (all of it, or a part that the clause
  reads, changes or lends), or if the variable points into a place that a move of the
  run node frees (the root of a variable that moves, or a part that moves). A closure
  that captures the reference points there too. The use must see the value of the site:
  a clause that gives the variable a new value on each path to the use does not use the
  moved value (`handlers::exposed`). So the false W0302 of I-10 (a new value first, or
  another field than the moved part) is gone too.
- I-8. `templates::dup_moves` compares the whole place of each operand (the local and
  its projection, no index step), so `(p.0, p.0)` is two moves. A capture of a closure
  body is the variable of the capture (`E`, or the source of a `Kept` capture). A
  perform calls it for its arguments.

As built (stage C1, issues #56 to #59): the precision causes of the tier-2 new-fp rows.
Code of a caller for a value of the interface (a run of a parameter or of a capture) is a
worst case in the body that runs it, but the caller gives the value and applies its own
summary there (part `runs`). Six changes keep that worst case out of the summaries and of
the nodes of the caller.

- #56 (stage C1.5 replaces the rule of C1 to C1.3 with an allow-list; see "As built
  (stage C1.5)" below). A run of a value of the interface is `many` where a re-entry
  edge reaches it, except where the exceptions E1 to E4 hold. Each such run gets the part
  `after` (follow-up C1.1, hole C1-H1 of the review of C1), and the caller decides if
  the run happens again (`transfer::apply_runs`). So
  `run_both(|| { pick() }, || commit(t))` is W0502, and `run_both(|| print(0), ..)` is
  not. A run of a capture of a closure that a callee made moves the value of the closure
  for a `once` capture value there too (follow-up C1.2, hole C1-H2: `mk(m, g)` gives
  `|| { m(); g() }`).
- Follow-up C1.2, hole C1-H3 (older than C1). A callee that gives a function value of an
  argument back or puts it into a place (part `ret.fns` with `RetFn::Param(i)`, or each
  argument for a made closure or a value that the summary does not know; part
  `put_fns`) gives a `once` closure there out again if the call resumes more than once:
  the caller can run it two times. The closure gets a variable that is live across a
  node of its own with the `multi` of the call node (`templates::given_out`, as
  `held_args` for the part `holds`): W0503. A value of a type parameter in `holds` has
  its node from `held_args` already. Stage C1.6 gives that node the `multi` of `Ret`
  too (hole C1-HC).
- Follow-up C1.3, hole C1-H4. A closure body that performs through a captured capability
  whose handler can resume more than once (`frames::captured_multi_nodes`) runs the code
  after the perform again on a second resume. The blocks after such a perform are in a
  cycle (`Cycles::add_captured`), so the runs of the values of the interface there are
  `many`. The node has a re-entry edge too (D-COPY-REFS, section 6.5), and the `Copy`
  node binds the captures again: the copy of the frames gives a value that the closure
  moved a new copy (a moved capture of plain data is no error). A `ByMove`
  capture is a value in the value of the closure, as for a closure that a callee made:
  a run of it that happens again moves the value of the closure (W0502 at the run of the
  closure). A call of a function value gives out again a `once` closure of an argument or
  of a capture that the value gives back or puts into a place
  (`templates::captures_given_out`, and `given_out` for a value call): W0503.
- #56. A place of the `rc` group of a definition with no function part (row `Fns` with no
  parameter) reaches no function value (`transfer::fns_of_role`).
- #57, #58. A call runs the clauses of a handler that it reaches only through the values
  that the callee runs (a handler whose capability a closure captures, or the local
  `Fail` handler of a failure of such a value; `frames::own_clause_handlers` does not give
  them) only if the analysis finds a value at the node that can reach it
  (`clause::note_cap_apps`, `Handlers::cap_active`, `clause::run_handlers`): code of a
  caller, a summary that performs the effect, or a summary that can fail. The frames and
  the abort edges stay as before.
- #58. The places that a closure gives to a run of a captured value are no arguments of
  the node (`Sigma::nested`: no `call_arg`, except a place of an environment). The body
  of the closure checks that run.
- #59. A change of a closure through a capture gives the place of the capture a value of
  the type of the capture (`transfer::plain_env`): a capture of a type that can hold no
  linear value and no function value gets no linear value.

The self-attack of the stage found two old holes of the `ir` pipeline (the old pipeline
rejects each program, the `ir` pipeline accepted it, and the run leaks a linear value):

- A closure that gives a captured function variable a new closure that moves a value
  that can be linear (`let set = || { g = || commit(tx) }; set()`): the new value of
  the part `rebinds` is linear now (`transfer::linear_closure`).
- A store of a linear closure into a function part of a local whose value was plain
  data (`cb.f = || unlock(l)` after `Cb { f: || print(0) }`): the store gives
  `overwrites` of the variable of the local, as a store of a linear part does.

As built (stage C1.5, the reviews of C1 to C1.3: holes C1-H5 and C1-H6, gaps G1 to G5;
issue #68). The rule of #56 is an allow-list now. A run of a value of the interface (a
parameter, a capture, or a result of a run of one) is `many` if a cycle of the CFG or a
re-entry edge reaches its block. It is not `many` only if each of the exceptions E1 to
E4 holds. Each exception is a fact that the fact generator makes, not an assumption.

The cycles (`analysis::widen::Cycles`):

- G1. A handled body, a scope body and a clause body run in a frame of their own, at a
  site block (the `handle` or the `scope`). `Cycles::has`, `Cycles::has_strict` and
  `Cycles::code_from` read the chain of sites: a body runs again when its site block is
  in a cycle (`while .. { handle .. in { g() } }`, also with `scope` and with a clause
  that runs `g`). A nested body with no site in the component is in a cycle.
- G2 (hole C1-H6). The walk after a row goes through the spliced graph of the component:
  from a `handle` or a `scope` into the entry of the nested body (and of the clauses of
  the handler), from a `Return` of a nested body to the normal successors of its site,
  from an `UnwindExit` to the `unwind` block of the site (with none, to each `UnwindExit`
  of the site body), and from a `resume` to the entry of the handled body of the clause.
  The walk does not enter a closure body: the node that runs the closure applies its
  summary.

The keys and the caller (`transfer::apply_runs`):

- G3. The key of a run is `(param, capture, result)` (`Run::after`). A run of a result
  of a parameter comes after the run of the parameter that gives it, so its part
  `after` has the key of the parameter (`fn run2(w) { let k = w(); k() }`). A closure
  that a callee made and that gives back a capture gives the values that the operand
  holds (`with_results`, `capture_fns`).
- G4 (issue #68). `Run::multi` and `unknown::code_of_caller` do not read a stated row: a
  value with no row can go into a place of a type with a row, and its effects pass
  through (ADR 0005). Code of a caller can resume more than once if an effect of the
  program has a `multi` operation.
- G5. A key whose values the node does not know (no values, or no source) counts as a
  key that can resume more than once. A value can resume more than once if its own app
  can, or the app of a value that its first application reached (`Apps::inner`, at each
  depth), or if it has no app.
- Hole C1-H5. A closure that a callee made holds the values of its captures in its own
  value: `templates::captures_given_out` reads them there (`made_held`), not from the
  variable of the maker. A closure of another component gives a value that the analysis
  does not know: it counts as a `once` value.

The exceptions. A run r of a value of the interface at block b is not `many` only if:

- E1. Each run node X of code of a caller whose re-entry reaches b in the spliced graph
  is a run of a value of the interface, and the key of X is in `r.after`
  (`Cycles::add_code_rows_at`, `Cycles::code_from`, `factgen::runs_after`).
- E2. No strict row reaches b (`Cycles::has_strict`): no perform of a `multi` operation
  through the row, no call whose summary can resume more than once, no local handler
  whose clause resumes more than once (`add_handlers`), no captured capability of a
  `multi` handler in a closure body (`add_captured`), no loop, no cyclic site block of an
  enclosing body (G1), and no strict row in a nested body that reaches b (G2).
- E3. Where a caller applies the summary, r happens again (`again`, no order; for a
  `once` value of a made closure or of a `ByMove` capture also the move of the value of
  the closure) if a key of `r.after` is a key that can resume more than once (G5). A
  value of the interface of the caller itself (a parameter, a capture, or a result of
  one) is code of a caller there too: the runs after it do not happen again, but their
  values of the interface get its key in their part `after`. So the key goes up the
  chain of callers to the caller that knows the value.
- E4. A closure summary leaves out of its part `multi` only the `multi_at` rows of code
  of a caller at a run of a capture or a parameter of the closure (`Em::run_multi`,
  `FnParts::run_multi`). The row stays in the facts of the body. Each other row (a
  perform, a callee, a clause, a nested body) stays in the part `multi`.

Proof sketch: a second resume of a multi point M runs the code after M again. That code
reaches b in one of these ways:

1. M is a node of the body of r, or of a body that splices into it, or of a clause body
   of a local handler. Then M is a row. A strict row makes b strict-cyclic (E2), and r
   is `many`. A row of code of a caller puts its key into `r.after` (E1). The walk
   follows each edge of the spliced CFG, so each path from M to b in the IR is a path of
   the walk. A loop of an enclosing body runs the nested body again (G1, E2).
2. M is inside a value v that a run node X of the body runs. The resume runs the rest of
   v, then the code after X. The key of X is in `r.after` (E1), and the caller checks v
   and each value that v runs (E3). A run of a result has its own key (G3). If the
   caller does not know v (a value of its own interface), the runs after X get the key
   of v in their part `after` at the caller, and the same argument holds one level up.
3. M is inside a callee that is no value of the interface. Its summary is `multi` or
   `unknown_multi`, so its call node is a strict row (E2). A value of the interface that
   the callee runs is a run of the summary of the callee: the node applies its `after`
   and its `many`, and the node itself gets `again`.
4. M is in a caller, and the body waits at an operation of a handler of the caller. The
   perform, or the call that performs, is a strict row (E2).
5. M is in a task. A task runs on a stack of its own: a `multi` resume there does not
   run the code of the parent again (O3-10, W0314).
6. M is in a value with a stated row with no `multi` effect. The row does not count
   (G4), so case 2 applies.

For E4: the node that runs a closure applies the summary of the closure and the summary
of each value that the closure runs (part `runs`). The row that the closure leaves out is
the row of such a run. So the node of the caller gets `multi_at` from the summary of the
value, a `dyn_rows` row if the value can resume more than once, and `Run::multi` for a
value that the node does not know. The readers of the part `multi` of a closure summary
are `apply::main`, `transfer::note_multi_apps` and the keys of `apply_runs` (G5 reads the
values that the closure runs too).

Two parts of the analysis do not find the rows of a body. They are safe only because the
`ir` pipeline stops there (`AlphaError::Later`) and the old pipeline checks the program:

- A clause body has no loop of new rows: `emit_clause` runs the analysis one time with
  the cycles of the function. A row in a clause, or in a body that does not splice into
  the body under analysis, stops the analysis ("a `multi` operation of a handler of a
  caller in a clause (stage F16)", group D).
- `frames::captured_multi_nodes` reads only the closure body itself. A handler in a
  closure body stops the analysis ("a handler in a closure body (stage F16)", group D),
  and a `scope` is in scope only in a body that splices into a function, a test or a
  clause.

A test pins each of these fallbacks (`ir_handlers.rs`), so a change of a fallback breaks
the test. If a fallback goes away, the rows of the body must be found first.

As built (plan stage R0d): the second fallback is gone. The rows of a closure body are
the rows of each body that splices into it (6.5, "Handlers in closure bodies"):
`captured_multi_nodes` reads a handled body and a clause inside the closure body too
(their performs through a captured capability name the environment of the closure
through an upvar local), `Cycles::of`, `add_handlers`, `add_rows` and `add_captured` get
the bodies of the closure (`closure_units`), and the walk of G2 goes through the spliced
graph of the closure. A `multi` handler inside the closure body re-runs the rest of its
handled body there: the runs of the values of the interface after such a node are in a
cycle (E2), so they are `many`. A clause of a handler inside the closure body is a body
of the closure: its runs of the values of the interface are `many`, as in a function
(D-CLAUSE-RUNS). Part `multi` of the closure summary (E4) has each `multi_at` row of the
facts of the closure, also of its clauses; a perform of an operation of a local handler
of the closure is no such row (`clause_multi`), so a run of the closure does not resume
more than once for it (O3-8). The first fallback (a row in a clause, also through a
`multi` local handler: "a `multi` resume of a node in a clause or a closure inside the
handled body") stays: see the design note of R0d in the plan.

As built (stage C1.6, issue #71: holes C1-HA, C1-HB and C1-HC of the review of C1.5).
The three holes are older than C1. In each hole, a `once` closure runs a second time
after a `multi` operation resumes two times, and the `ir` pipeline accepted the program.

- C1-HA and C1-HB (cause): the flag `once` of the variable `S` of a local came only from
  the properties of the local (`Props::once`). For a local of a function type, the
  builder joins the modes of the values that the old analysis gives the binding
  (`binding_props_of`). The old analysis does not follow a `once` closure through a
  destructure of a call result (`let (n, h) = mk(g)`, `let Pair(n, h) = mkp(g)`), a
  projection of a call (`let h = mk(g).1`), a binding of a `match` arm, a temporary, or
  a store into a part of a struct (`s.o = Some(g)`, `put(g, &s)`). So the local had no
  `once_var`, and W0503 did not apply.
- C1-HA and C1-HB (fix): the analysis of the IR gives the flag. Each template that gives
  a local a value (`whole`, `part`, `element`, `through`, the part `put_fns` of a
  callee, and a changed place of a callee that can take a function value of an
  argument) calls `templates::mark_fn_once`, next to `mark_fn_linear_in`. If the value
  can be a `once` closure (`transfer::once_value` of a value of its set `fns`, also in a
  part: `Tree::flat`) and the type of the local has a function part, `S` gets
  `once_var`. This holds for each form that puts the value into the local: a tuple, a
  struct, an enum payload, a nested struct, a `Box`, a `Vec` and a temporary. The flag
  is for the whole body, as in the old lowering: a local that gets the closure after a
  `multi` node and is live across it is W0503 too (the old pipeline also rejects such a
  program).
- C1-HC (cause): `templates::given_out` (follow-up C1.2) gives a `once` argument that the
  callee gives back or puts into a place a variable that is live across a node of its
  own. That node got the `multi` of `Main` only (`generic::copy_held`). But a callee
  that runs a value of an argument and then returns runs the value late: the run node
  is `Ret` (`emit_apps`), and `Ret` has the `multi_at` row. So `fn f(m: fn(), g: fn())
  -> Pair { m(); Pair { n: 1, h: g } }` gave no W0503. The guess of the review (no
  function value in a struct field) was wrong: `ret.fns` has `Param(1)`.
- C1-HC (fix): `templates::held_like_call` gives the node of the value the abort and the
  `multi` of `Main` and of `Ret` (`given_out`, `captures_given_out`).

The proof sketch above needs these base facts. Stage C1.6 makes them hold:

- B1. If a local can hold a `once` closure at a node (in the state of the analysis, in
  each part of its value), its variable `S` has `once_var`. A value that the analysis
  does not know (`FnVal::Unknown`, a parameter, a capture) is not a `once` closure of
  this body: the caller that knows it checks it (cases 2 and 3 of the proof).
- B2. If a callee can give a `once` value of an argument or of a capture out (part
  `ret.fns` or `put_fns`), the value has a variable that is live across a node with the
  `multi_at` row of each node of the call that can resume more than once (`Main` and
  `Ret`).

Tests: `ir_handlers.rs` (data `handlers/c16/`). Probes `tests/gate/probes/fixes/c1/c16_*`,
claims C1-HA, C1-HB and C1-HC. One review program stays with the old pipeline, and the
old pipeline misses it too (`e04_tuple_res.wf`: the closure gives a capability out, group
C).

### 5.21 Calls of function values [2.20]

```text
v(a)  =>  tv := copy v; ta := <a>; t = call (copy tv)(move ta) caps Lexical(env) -> [bb, C]
```

The callee is an operand, read before the arguments. As each place operand (5.1.1),
it skips its temporary (`TempKind::Callee`) if no argument can run code: then the call
reads `v` itself. The analysis gives the set of values the callee can be (section 6.6).
A `once` closure moves at the call: the callee operand is `move v` (W0502). The builder
knows this for a local that a closure literal goes into: the local gets the properties
of the closure (5.22), and a read of a local or of a capture whose properties are not
plain data is a `move`. For another value (a parameter, a field, a local that gets a
closure through a copy) the call copies the value, and the fact generator adds
`moved_at` of the callee from the analysis (6.4). A call of a function value always has
an `unwind` block (V10).

Named arguments of a function value bind by the parameter names of the function item
that the local holds (ADR 0009), so the THIR order of the arguments comes from the
value flow of the old lowering. A local that a loop gives another value can get a
second order in a later pass: the THIR then has a conflict for the call. `typeck`
reports W0104 for such a call, so the body gets no IR (a conflict alone gives
`NoIr::Conflict` too). Else the builder uses the THIR order, as for a call of a
function item.

### 5.22 Closures [2.21]

```text
|p| body  =>  te := Aggregate(Closure(c))(<one operand for each capture>)
              &x (ByRef), move x (ByMove), copy x (Kept: the cell), copy cap (Cap), copy/move kont (Kont)
body c (Closure):  params _1 = env, _2 = p; _0
  bb0: <body into _0>; <frame end>; Return
```

- The abstract value of the closure (section 6.6) holds its body and its environment:
  the cell roots of its `ByRef` captures, what its `ByMove` values hold, the capabilities
  of its `Cap` fields.
- The modes of the closure are the props of its fields: linear if a field is linear,
  `once` if a `ByMove` field is not plain data or a field is `once`, nonportable if a
  field is (RT8, OL-5, V061).
- One `ClosureDecl` and one body for each literal. A trailing block is a literal with
  no parameters (5.19). The ids of the closures and of their bodies follow the order of
  the literals in the function (pre-order), after the body of the function: a maker has
  a lower id than its closures. `_1` is the environment (`LocalKind::Env`, the type of
  the closure; no `Live`, no `Dead`, not in a cleanup chain); the parameters follow, with
  the `Uninit` of their place fields at the entry (5.2). The body writes its value into
  `_0`; a body whose closure type returns `()` but whose value has another type is an
  expression statement, then `_0 = ()`. The `Return` has the origin of the body (or of
  the literal, if the body gives no value).
- The type of a function value is plain data (`TyTable::not_copy`). A whole local that
  a closure literal goes into (a `let` local, an operand temporary, `_0`) gets the props
  of the closure joined into its own: linear, `on_abort`, nonportable, `holds_refs`,
  `once` (also for a field that is `@ uniq`), and `copy` only if the closure is not
  `once`. So the chains finish it (5.1.6), and a read of it moves it (5.21). The analysis
  joins the modes of the closures that a value can hold for each other place (2.3).
- Each other local of a binding whose type has a function part (`let g = f`, a
  parameter of a function, of a closure or of a clause, a pattern binding) gets the
  modes that the analysis infers for the values of the binding: linear, no `on abort`,
  nonportable, `once`, and `copy` only if it is not `once` (plan stage B12). Until plan
  stage R0i-b they came from `Binding::value` of the THIR (the `VarInfo` flags of the
  variables of the old lowering). From R0i-b they come from `irbuild::values`: a value
  flow over the IR of the program (a closure gets the modes of its captures and of
  `ClosureDecl::once`; an assignment, an aggregate, a reference, a call with the
  arguments for the parameters that its result can be, a write behind a reference, a
  callee with no body that can keep an argument behind a reference argument, a clause
  parameter, a `resume` (the value of the handled body), a task (its handle names the
  site; a `join` gets the result of a run of the value of the task), a `fork` (the
  results of the branches), a `handle`, a `scope` and an upvar pass them on), and the
  builder runs again with them until they do not change (`irbuild::build`). A closure
  that captures a `@ uniq` value (the analysis gives the mode) is not `many`: the fact
  generator marks each variable that can hold it (`factgen::not_many`, W0503). A function parameter
  holds a value that the body does not know, so the analysis gives it no closure modes.
  A field of a function type has the props of its type: the facts take the modes of the
  closures that it can hold from the analysis (2.3).
- **The modes of a part.** The analysis keeps the modes of a whole local. A read of a part
  (`p.1`, a payload, a field) and the result of a call get the modes of their type, and
  for a type that can hold a function value also the modes of the closures in the value
  (`irbuild::parts`): in `p: (T, fn())` with a linear `T`, `p.1` is not linear if no
  closure in `p` is linear. A value from a source that the analysis does not see (a
  parameter of a closure, of a clause or of a function that the program uses as a value,
  a callee with no body, an unknown function value) keeps the modes of the whole value.
  A caller can give a linear closure in a part of a parameter whose type is linear, so a
  function that the program calls only by its item gets the modes of the function values
  of its arguments. `irbuild::Built::plain_params` names each parameter whose type can be
  linear and can hold a function value, and whose callers give no linear closure in it:
  the fact generator gives each part of it the linear flag of its type at the entry
  (`factgen::decls::plain_tree`). A part of another value has the linear flag of its type
  if no function value in the value can be linear (`analysis::transfer::part_of_whole`).
- **Goes away:** `{closure}` hidden variables, `note_capture`, `moved_captures`,
  `captures_live_at`, the `closure end` node, `late_join` and its functions (RR7, V103,
  V104, O3-11, F3-11), `union_ret`, the `by_value` export (OR2, V017).
- **Decision of stage F11 (the class closure-copy of stage I5).** A function value is
  plain data in the IR, and the run time shares a closure value: a copy does not clone
  the environment (I2). The old analysis moves a value that holds a function value when
  a body reads it (13 programs of tier 1, all rejected: `exports_parity.rs`
  `CLOSURE_COPY`). The old behaviour is right for a `once` closure and too strict for
  any other: two copies of a `once` closure share its `ByMove` cells, so a call through
  each copy runs the closure twice (the IR engine faults at the second call). So the
  facts give `moved_at` of the variable at each read of a value that the analysis says
  can be a `once` closure (a copy into another local, an argument, a part of an
  aggregate) and at each call of it; the IR keeps `copy`, and the capture modes stay
  those of rule CAPTURE. The `Kept` operand of a closure aggregate shares the cell and is
  no read of the value. A read of any other function value is a copy. Stage F11 knows
  the values of whole locals; stage F12 applies the rule to function values in fields,
  elements and captures (the 13 programs: a closure that reads `a[1]` out of a captured
  array moves the element when it can be `once`). The mode `once` of a local that comes
  from a `@ uniq` field is for a `multi` resume only (W0503): it does not make a call a
  move (B12-fn-once uses the `once` of the closures that the value can be, not the
  `once` of the local).

### 5.23 Function items as values, joins [2.22], stored values [2.23]

```text
f (an item as a value)   =>  t := Use(Const::Fn(f, tys))
a store into a field      =>  (*r).f = move tclosure
```

A function value is a value. It flows through locals, fields, elements and tuples as
other values do. A struct constructor or a variant with a payload is not a value in
Weft: `typeck` reports `Some`, `S` or `E.A` as a value (W0101, W0104), so the body gets
no IR (plan stage B12 checked this; no IR form is necessary). A variant with no payload
as a value is an aggregate with no operand (`None`). The analysis keeps the set of
closures and items that each place can hold, also in the abstract heap behind references (heap slots). **Goes away:**
`FnTy::summary`, `fn_joins` (RR2, V107), `join_val`, `escape`, `escape_all`, `keep`,
`store_into`, `apply_stored`, `insert_after`, `reach`, `known_at` (V027, V028, V089,
QA17). `sim.run` as a value emits `sim_run_at` at the `Assign` (RT17).

### 5.24 `handle`, clauses and the handled body [2.24]

```text
dest = handle E { op_i(params) { clause_i } } in body
  =>  dest = handle h -> [next, unwind: C]
body H (Handled h):  cap _1 = the new capability of E; upvar locals; _0
body K_i (Clause h, op_i):  params = the operation arguments; kont = resume; upvar locals; _0
```

- The `Handle` makes the capability, runs the handled body, and gives `dest` the value
  of the body or of a clause. Its `unwind` is for an abort that goes past the handler.
  The value comes from a frame, as a call result: `dest` gets the `Uninit` of its place
  fields after the `Handle` (5.17).
- The clauses run in the capability environment of the site, without the new
  capability.
- As built (`irbuild/handle.rs`, plan stage B10): the ids of the handler, the handled
  body and the clauses are reserved at the `handle`, in that order, so the site has a
  lower id than its bodies. The handled body has the `Cap` local `_1` (in `Body::caps`,
  not a parameter), then its upvar locals and its own locals; `_1` ends with the
  parameters, after the locals and the temporaries of the tail, and is last in each
  cleanup chain. A clause has its parameters, then the `Kont` local `resume` (its
  binding, or the type `resume(ret) -> T` of the operation), with `props.copy` for a
  `multi` operation; the continuation ends after the locals and before the parameters,
  and is first in each cleanup chain. The body of each one has a fence scope (5.1.5): a
  `return`, `break` or `continue` that leaves it is W0315. The value of the handled body
  is an expression into `_0` (as a closure body, 5.22); the value of a clause is its
  block into `_0` (as a function body, 5.2). Both have the parent and the site.
- **Goes away:** the inline lowering of the handled body (map 4.3), its own statement
  record (R2c), `body_frees`, `inner_frees`, `merge_summary`, `run_handler`,
  `run_clause_caps`, `end_clause_locals`, `join_clause_vals`, `clause_refs_onto_args`,
  `finish_aborts`, `finish_spared`, `op_refs`, `resume_refs_pending`,
  `check_cont_escape` and `check_cap_escape` (W0313 reads roots, section 6.9).
- The fact generator splices the handled body into the component of the site, with the
  phases `Exit`, `Post` and `Landing`, and each suspending node that aborts to the
  handler gets an `AbortValue` node (section 6.5). This is where M1, M3, J1 and J3 close.

### 5.25 A `multi` handled body [2.25]

No special lowering. The fact generator adds re-entry edges for each `multi`
suspension point (section 6.5). **Goes away:** `handled_again`, `again_node`,
`resumes_at_most_once` (a syntax count; the clause summary counts resume points on the
CFG). O3-14: the tail move `_0 = move u` of an upvar local `u` is on the cycle, so the
second run sees `moved`: W0302.

### 5.26 Perform [2.26]

```text
op(a, b)  =>  ta := <a>; tb := <b>;                         (parameter order)
              t = perform cap.op(move ta, move tb) -> [next, unwind: C]
```

`cap` comes from 5.1.8. **Goes away:** `perform_op`, `op_slots`, `eval_op_args`,
`perform_effect`, `note_abort_ctx`, `note_op_fn`, `give_held_to_op`, `op_arg_places`,
`op_fn_values`, `op_suspends`, `op_result`.

### 5.27 `resume` [2.27]

```text
resume(v)  =>  tv := <v>; t = resume(kont, move tv) -> [next, unwind: C]
```

In a clause body `kont` is the `Kont` local. In a closure inside the clause it is a
`Kont` field of the environment (the closure copies a `multi` continuation and moves a
`once` one; then the closure is `once`). In a handled body or a clause inside the clause
it is an upvar local of the `Kont` local. The argument is an operand: a constant or a
place with no later code is the operand itself, as for a perform (5.1.1). **Goes away:** `ContInfo::muts`,
`ContInfo::frees`, `resume_through_params`, `onto_param`, `finish_resume_runs`.

### 5.28 `on abort` [2.31]

An `on abort` function is a function item with a body. The cleanup chain names it
(`UnwindAction::OnAbort(f)`). The fact generator applies the summary of `f` at the
`UnwindValue` node, with `CapArgs::Root`. W0118 becomes a query over that summary
(section 6.9).

As built (plan stage F7): `apply` with `RunKind::OnAbort` gives `reads_at`,
`mutates_at` and `lends_mut` (not of `Caller..`) at the `UnwindValue` node, with σ of the
parameter onto the value at the place (a change through a reference in the value changes
the place that it points into, F3-1). With the root handlers, no effect leaves the code
that aborts (no `escapes_at`), no clause resumes it (no `multi_at`), and the node has no
`may_abort` and no argument checks. The analysis state does not change at the node: the
unwinder drops the result, and W0118 rejects a function that keeps a value outside its
parameter. The call graph links a body to the `on abort` function of each of its
`UnwindValue` statements, so its summary is ready first.

### 5.29 `scope`, `spawn`, `join`, `detach`, `fork` [2.28]

```text
dest = scope { s => body }  =>  dest = scope k -> [next, unwind: C]
body S (Scope k): params _1 = s (ScopeCap); upvar locals
  ... <body into _0>; ScopeWait(_1, orphans) -> [bb, unwind: C]; <frame end>; Return

h = s.spawn(f)    =>  tf := <f>; Live(h); spawn site_i(copy s, move tf) -> h, [next]
s.spawn(f);       =>  tf := <f>; spawn site_i(copy s, move tf) -> None, [next]
                      (a TaskResult local r of the scope body; ScopeWait gives it its value)
x = h.join()      =>  join(move h) -> x, [next, unwind: C]
h.detach()        =>  detach(move h) -> [next]
dest = fork(f, g) =>  tf := <f>; tg := <g>; dest = fork(move tf, move tg) -> [next, unwind: C]
```

The scope body waits for its tasks before its locals end (ADR 0006). `ScopeWait` can
abort (F3-7). A spawn in statement position gives the result to the scope (O3-4,
I3-1). Its `TaskResult` local is a once value of the scope body from the `Spawn` on: the
`Spawn` gives it `rebound_at` and `empty_at` (no linear value yet), and `ScopeWait`
gives it the result. So a `multi` node of the scope body between the spawn and
`ScopeWait` is W0503: a `multi` resume cannot copy a scope that has children (I3-8). A
task handle `h` is a once value too (`once_var`). As built (plan stage F19): the
`TaskResult` local and the scope capability are not once values; the IR engine runs
each copy of the scope body with its children, and the probes of the shape run clean.
I3-8 is open (plan follow-up F19.1).

As built (`irbuild/task.rs`, plan stage B11):

- The ids of the scope and of the scope body are reserved at the `scope`, so the site
  has a lower id than its body. The scope body has the `ScopeCap` local `_1` (its only
  parameter), then the `TaskResult` locals, then its own locals and its upvar locals
  (made at the first use, as in a handled body, 5.24). It runs in the capability
  environment of the site. A fence scope stops each jump (W0315).
- The scopes of the scope body, from the outermost: the frame (`_1`, the temporaries of
  the tail), the fence, a block with the `TaskResult` locals, the block of the body. So
  the frame end is: the value into `_0`; `ScopeWait`; `Dead` of the block locals, of
  the `TaskResult` locals, of the tail temporaries, of `_1`; `Return` (5.1.4). A body
  whose end cannot run has no `ScopeWait`.
- A spawn is in statement position if `Builder::expr_stmt` lowers it: a statement of a
  block that is not its tail, the tail of a loop body, or the tail of the block of an
  `if` with no `else` (5.4, 5.12, 5.14). Before it lowers the block, the scope body
  finds each such spawn whose receiver names its own `s`, also in the closures and the
  bodies inside it. Each gets its `SpawnDecl` and a `TaskResult` local now, with `Live`
  at the entry (in source order). So each chain of the scope body has the local, and a
  spawn in a loop has one cell (each run of the spawn rebinds it). `ScopeWait` lists
  these locals as `orphans`. The props of a `TaskResult` local are those of the result
  type, with `once`.
- A spawn in statement position that the search does not find (a receiver that is not
  a scope binder, such as a parameter `s: Scope`; the tail of a closure or a clause
  whose value goes away; a `return` out of the fence) is a `Spawn` with no `dest` and
  no `TaskResult` local: the scope at run time keeps its result, and the facts do not
  see it. A spawn whose value is used (a `let`, a tail, `let _ = s.spawn(f)`) has its
  `dest`.
- `SpawnDecl::scope` is the scope of the receiver if the receiver names the scope
  binder `s` (also through a capture or an upvar of a nested body: the THIR binding
  names the `scope`); else `None`. For `None`, the analysis finds the scope from the
  value of the receiver (plan stage R0e, 6.4).
- `spawn`, `join` and `detach` are method calls: the receiver is a place first, then the
  arguments, then the read of the receiver (5.19). The spawn reads `s` as plain data
  (`copy s`). `join` and `detach` move the handle (a move through a reference is
  W0303, 5.36). `detach` writes `dest = ()` after it.
- The value of `scope`, `join` and `fork` comes from another frame, as a call result:
  the destination gets the `Uninit` of its place fields after the terminator (5.17).
- `fork` evaluates its branches as operands in written order (a trailing block is the
  last branch); each branch gets a `SpawnDecl` with `fork: true` and no scope.
- The origin of a `SpawnDecl` is the task argument of the spawn (the closure or the
  function value), or the branch of the `fork` (plan stage I4). The checker names a
  task by the span of this expression, and the interpreter finds the `stealable`
  mark of the task by it (8.1). **Goes away:** `start_task`, `task_captures`, `task_ret`, `end_tasks`,
`finish_task_values`, `finish_task_ends`, `finish_task_marks`, "task end" nodes,
`restart_after`.

#### Parallel chains (ADR 0029)

`v.par_iter().map(f).for_each(g)` is one expression. Before the collector runs,
`weft_sema::chain::expand` replaces it with a block of the constructs above:

```text
{ let part = v.par_iter()
  let (low, high) = part.split_mut(0)
  let (out, rest) = fan(|| { .. the steps, with an item of low .. },
                        || { .. the steps, with an item of high .. })
  out.append(rest); out }                                  // collect only
```

- The hidden names have a `'`, so no program can name them, and `chain::tidy` takes them
  out of each message. Each branch gets its own copy of a step that is a closure
  literal. Another step is a name, or a hidden local before the split.
- `fan` is a `Fork` whose `SpawnDecl`s have a `Fan`. **The facts do not read the `Fan`**: they
  are the facts of a `fork` over the two sides of a split. Any two items are on two
  sides of some split, so these facts have each race of two items. No rule is new.
- **The machine does not run the two branches.** `Op::Fork` with a `Fan` takes the closure of
  the last branch and starts one task for each item, in order: a copy of the closure
  whose capture `part` is the slice of this item (one element, or `size` elements). With `zip`,
  there is one `part` for each source, and a fault if the sources have different numbers of
  items. With `enumerate`, a capture of the closure gets the index of the item. No item
  gives no task. The split is at 0, so the last branch has each item. The value is
  the pair of an empty list and the list of the results (`collect`), or a pair of units.
- A source that is a new value, such as `list().par_iter()`, goes to a hidden local first. It
  lives to the end of the chain.
- **A range** `(a..b).par_iter()` is a hidden list of its numbers, and each item is a copy
  of one number.
- **`reduce(start, g)`** is a `collect` and then a second `Fork` with `FanJoin::Tree`. It
  starts one task for each pair of neighbours in the list, waits for them, puts the
  results in the list, and does this again until one value is left. A last value with no
  neighbour goes to the next level. This gives the tree that splits `n` items at the
  largest power of two below `n`, so the shape comes from `n` only. `g(start, value)` runs
  one time at the end, and no item gives `start`. The facts of the second fork are those
  of two calls of `g` on any items of the list. A native backend can start a pair
  before the last step ends, so each branch of the first fork also has a call of `g` that
  no run reaches: `g` must be free of races with the steps too.
- A chain with no join, or with a step that the pass does not know, stays a call of
  `par_iter`. The type pass reports it (W0115). A chain can be inside three others: each
  level makes two copies of the steps below it.

**A step that is a parameter (stage F4).** `fn each(v: &Vec<P>, f: fn(&P)) { v.par_iter().for_each(f) }`
runs `f` in two tasks at one time (`TaskHow::twice`). The body lends the item to `f` in each task, so
its own W0405 check shows that the two items are separate. Three parts keep this fact:

- `analysis::apart::Aparts` finds it for each pair of tasks. Each place that `f` gets must be in a
  local of the body, or behind a parameter `&T` with no reference, function value or type parameter in
  `T` (`apply::plain_data`). Such a parameter is one object at each call.
- `TaskHow::apart` of the summary has the pairs of parameters whose places the two runs get. With it,
  `TaskHow::writes` has no place that the body only lends to values of its interface
  (`RawHow::run_writes`).
- `transfer::apart_apps` checks at the call of an item that the arguments of each pair are separate
  (`f(v, v, step)` is not), also for the places that the callee itself uses. Then it applies the value
  one more time with no places for its arguments. These are the places of its captures.

In `templates::call_tasks`, the first task has all places of the value. The second task node has only
the places of the captures, so a change of a captured counter is W0405 and a change of the item is
not. A second task with the places of the captures runs at the end node, where the places that the
callee itself uses are. If one check fails, the call has the facts of `twice` as before.

These forms still give an error for a correct step: two parameters where one uses what the other one
changes in the item (`{ f(p); g(p) }`), and a closure value as the helper.

### 5.30 `sim.run` [2.29]

`sim.run(seed, workers) { body } => t = call sim.run(seed, workers, move tclosure)`.
`workers = 4` when the call leaves it out is a constant argument (`4u64`). The THIR
`CallInfo` of `sim.run` gives the argument of each parameter, with no argument for a
`workers` that the call leaves out. The function has `Intrinsic::SimRun`, so the call
has an `unwind` block (V10). The fact generator
emits `sim_run_at`, the `handler` and `sim_root` facts of the root handlers of the
simulation, and applies the summary of the closure with those handlers as its
capabilities. A block that resumes the continuation of the clause around the call is a
runtime resume node of plan stage R0z Z4b (6.1): the call is a resume point of the clause,
and the call applies no summary of the block.

### 5.31 `with_timeout` [2.30]

A call. Its summary runs the closure exactly once; the call can abort and perform `fail`
through the capabilities at the call. The result is the result of the closure: it holds
the places and the function values that the closure gives back (part `ret` of 6.7). A block that resumes the continuation of the clause
around the call is a runtime resume node (plan stage R0z Z4b, 6.1); the deadline then
cuts the rest of the handled body at a wait, or holds when the `resume` returns (ADR
0010), and the call fails.

### 5.32 `Rc`, `Box`, `Weak` [2.32]

`Deref(Rc)` goes to the group root of the inner type, and α adds the handle place
(`h.*`) to the places of each reference made through it. `Deref(Box)` is an unstable
step below the owner. `Box.new` builds its argument in place. `Weak` has no `Deref`.

### 5.33 `print` and `assert` [2.33]

```text
print(a, b)  =>  ta := <operand a>; tb := <operand b>; Print(copy ta, copy tb); Dead of the temporaries
assert(c)    =>  tc := <c>; Assert(move tc) -> [next, unwind: C]
```

`print` reads its operands where they are written (N2). A value that is not plain data
is borrowed, not moved. A local or a capture that holds a `once` closure (its
`props.copy` is false, 5.22) is not plain data here either: a read of it would move it,
so `print(f)` and an interpolation `"{f}"` borrow it (plan stage B11; a tier-2 program
broke V9 before). So each operand of `Print` is plain data or a reference, and
`Print` copies it. A condition of `assert` that is a place or a constant is the
operand itself, as the condition of `if`. `assert` can abort the task: its cleanup
edge and `may_abort` come from the terminator, and the summary of a body with an
`Assert` can abort, so its callers get `may_abort` too (N4, probes p25 and p27). A
bounds check, an overflow and a division by zero are faults: they stop the run and
have no cleanup edge.

### 5.34 Effects at calls and handlers of a caller [2.34]

For each effect `E` of the callee row, the analysis resolves `E` through `CapArgs` to a
local handler capability (then `performs_at` with the footprint of its clauses), to
`Row(E)` (then `escapes_at`), or to a root handler. **Goes away:** `perform_at`,
`effect_lends`, `raise_here`, `callee_ops`, `may_run_again`.

### 5.35 Item values and checks of code a caller runs

A function item or a closure that a caller can run (a returned closure, a value stored
behind a parameter, an argument of an extern function) gets its summary checked where
it is made, with the type arguments of that point. This is the rule of `check_item_value`
of today, as one query (RT24a, RR9).

### 5.36 What the builder reports

W0315 (a jump out of a fence). Type errors, names, W0111, W0113, W0114, W0120, W0102 and
W0107 stay in `typeck` (2.4).

A body that moves a value that is not plain data through a reference (W0303) gets no IR,
as a body with a type error: `NoIr::MoveThroughRef`, "no IR: W0303". The old lowering
gives the W0303 diagnostic, and it stays the error of the program (2.4). The IR has no
form for the move: V9 rejects a `Move` through `Deref(Ref)` and a `Copy` of a value that
is not plain data. A move in a closure or a nested body of the function gives the whole
function no IR.

As built (plan stage R0i-b): the builder gives W0303 itself. A read of a place
(`read_place`, a binding of a pattern) records each move through a reference with the
location of the expression (of the statement for `let x = <place>`) and the type
(`TyTable::show`), and goes on, so each move of the body gets a diagnostic; the body then
has no IR (also when the builder stops later for another reason), and
`irbuild::reported` counts it. A move out of an `rc` object is W0303 too, but the IR has
a form for it, so the body keeps its IR. A copy of a function value out of a place
behind a reference or an `rc` object whose type does not come from a declared function
type (a field of a type parameter) is W0303 if the value can be a closure that moves a
capture (`values::once_reads`): the old type showed such a closure. W0303 and W0502 of the
old lowering are in `IR_DROPS`.

W0502 of a `once` closure in a place of plain data (`Lower::keep_modes` of the old
lowering) comes from `values::once_into_plain` (plan stage R0i-b): a closure that moves
a capture (`ClosureDecl::once`) and is not linear (a linear one is W0601 there) goes into
a field of a declared function type of a struct or a variant literal, into the place of
an assignment whose last projection is such a field, or into an argument of a function
item whose parameter type is not a function type while another argument is a place of a
stated type with a function part (a parameter, a `let` with a stated type, a field:
`v.push(|| eat(b))` with `let v: Vec<fn()>`). A type that the analysis infers from the
closure shows it, as the old type did, so `let v = Vec.new(); v.push(|| eat(b))` is
valid. A body with no IR gets no W0502 (it has the error of the body).

Other bodies with no IR (plan stage B12), each with its reason:

- `NoIr::VariantPayload`: a field expression `o.A` of a variant `A` with no field or
  with more than one field (5.8). The payload has no place of the type `()` or of a
  tuple. Until plan stage R0b `typeck` accepted it, so the body had no IR and no error,
  and the old pipeline checked the program (5 hand probes of tier 1,
  `tests/gate/probes/fixes/f10/hb/th15` to `th20`). From R0b `typeck` reports W0121
  there: the body has no IR for a type error, and the builder keeps this reason only as
  a guard. The smaller choice: an rvalue tuple of the fields would need a form for a
  borrow, a move and an assignment of `o.A` too, and it would change what the IR engine
  runs with no change of the interpreter sources (the key of the oracle cache).
- A perform of an operation in the handled body of a handler with no clause for it
  (`handle E {} in op()`, `handle Log { fn info(m) ... } in log.warn(..)`): the
  handler passes the operation on to the handler outside it, as the interpreter does
  (`semantics.rs` `partial_handler_forwards_other_operations`). Until plan stage R0b
  the builder gave the perform the capability of that handler, and the fact generator
  found no clause ("a place that does not fit its type"). From R0b the builder gives it
  the capability of the handler outside (`Builder::op_cap`, 5.1.8): an upvar local of
  the capability of the site, or `Row(E)` if no handler of the function is around the
  `handle`. V11 accepts that `Row` operand in such a handled body. A closure in the
  handled body and a handler with no clause inside another one with no clause keep the
  old capability. As built (plan stage R0d): the fact generator finds the handler that
  serves the operation (`clause::serving`): the handler of the capability if it has a
  clause for the operation, else the handler of the effect around its `handle` (the
  first environment of that chain that adds the effect; for a closure environment, the
  handler of the capture), and so on. If no local handler serves it, the operation
  passes on to a caller: a perform through the row (`clause::passes_to_caller`). The
  analysis, the templates and the abort destinations (`frames::reach`) use that
  handler. Before R0d the destinations took the innermost handler of the effect: a
  clause of the outer handler that ends with no `resume` gave no abort edge (a hole of
  R0b, `fixes/r0d/ph3_landing_pass_on.wf`), and a closure that performs the operation
  ran no clause (a hole that the old pipeline has too, `ph1_closure_pass_on.wf`). As
  built (the fix of the review of R0d): a call does not name the operation, so each
  local handler that the destinations of a call give is replaced by the handler that
  serves each operation of its effect (`clause::serving_paths`, `frames::served_dests`):
  a call through a handler with no clause for an operation runs the clauses of each
  handler that serves one, and an operation that passes on to a caller, or out of the
  closure, is an abort past the function. `clause::serving_path` stops at the first
  closure environment on the way (`Served::Capture(cb, k)`): in closure body `cb` the
  operation is a perform through the capture `k` (the summary gets `Cap(k)`,
  `handlers::call_clauses` and `templates::perform`, `clause::passes_to_capture`). A
  node keeps the `escapes_at` of the effect if an operation passes on to a caller. A
  call in the handled body of such a handler whose operation goes out of the closure
  to a capture of a `multi` handler is a row of `add_captured` (`frames::passes_out_multi`).
  The review found three holes of R0d here (`fixes/r0d/pi1` to `pi3`); the function-body
  form through a callee was a hole of R0c and of the old pipeline
  (`pi_ph5_direct_callee.wf`, `pi_c6z_*`). Fix 2 (round 2 of the review): an operation that
  the handlers on the way (through any number of captures) pass on to a caller is an
  operation of the row: a call through such a handler is a row of `frames::row_multi`
  (`past` reads `serving_all(..).1`), and a perform through a captured capability or a
  capture whose operation can reach a caller keeps its `multi_at` row in the summary of
  the closure (`Handlers::cap_callers`). A call that a `multi` resume runs again (a
  re-entry node) runs the clauses of the other handlers that the callee reaches at
  `Ret` too, so a clause after the operation that resumed runs again
  (`handlers::call_clauses`, `captured_calls`).
- An assignment whose left side is not a place is W0112 of `typeck` (a type error). A
  constructor as a value is W0101 or W0104 (5.23). The builder never sees these bodies.

W0604 stays the spec rule `moved_immovable(V, P)`: a `moved_at` of a variable with the
`immovable` flag. The fact generator gives the flag from the props of the type (6.3),
with two exceptions, as the old lowering does today: the variable of an `in_place`
local (a value built for a parameter of its own type, or for `Box.new` and `Rc.new`),
and a construction that `into` writes into its destination (5.1.1). A `!Move` value
that goes to a parameter of a type parameter is a move of its temporary, so it is W0604
(the callee can move it, as `Vec.push` does).

### 5.37 Example: probe M3

`SCRATCH/ir/work/machine/m8_abort_value_into_body.wf`:

```weft
effect Pick { fn pick(v: &Vec<u64>) -> &u64 }

fn main() {
    let r = handle Pick {
        fn pick(v) { &v[0] }
    } in {
        let w = Vec.new()
        w.push(3)
        pick(&w)
    }
    print(r)
}
```

The IR, as `example.rs` of the sketch builds and prints it (`verify_program` accepts
it):

```text
body main (Fn)                         body handled (Handled h0)
  _0: Return; _1: User `r`               _0: Return; _1: Cap(Pick); _2: User `w`
  bb0: Live(_1)                          _3: Temp(Receiver); _4: Temp(Discarded); _5: Temp(Operand)
       _1 = handle h0 -> [bb1, unwind: bb2]   bb0: Live(_2); _2 = call Vec.new() -> [bb1]
  bb1: Print(copy _1)                    bb1: Live(_3); _3 = &_2; Live(_4)
       _0 = const ()                          _4 = call push(move _3, const 3u64) -> [bb2]
       Dead(_1); Return                  bb2: Dead(_4); Dead(_3); Live(_5); _5 = &_2
  bb2 (cleanup): Dead(_1); Dead(_0)           _0 = perform Local(_1).pick(move _5) -> [bb3, unwind: bb4]
       Goto(bb3)                         bb3: Dead(_2); Dead(_5); Dead(_1); Return
  bb3 (cleanup): UnwindExit              bb4 (cleanup): Dead(_5); UnwindValue(_2, Drop); Dead(_2)
                                              Dead(_0); Dead(_1); Goto(bb5)
body clause (Clause h0, pick)            bb5 (cleanup): UnwindExit
  _0: Return; _1: Param `v`; _2: Kont `resume`; _3: Temp(Operand)
  bb0: Live(_3); _3 = const 0usize; Bounds((*_1), copy _3); _0 = &(*_1)[_3]
       Dead(_3); Dead(_2); Dead(_1); Return
  bb1 (cleanup): UnwindKont(_2); Dead(_2); Dead(_0); Dead(_1); Goto(bb2)
  bb2 (cleanup): UnwindExit
```

Section 6.10 gives the facts of the abort path, which reject `print(r)` with W0301.

---
## 6. Fact generation

The fact generator `factgen::emit` reads the IR, the states of the analysis (6.6) and the
summaries (6.7). It writes one `FnFacts` for each function and each test, with the schema
of `crates/weft-facts` as it is. It is a pure function: no fact depends on the order of
passes, and no node is added after the analysis.

### 6.1 Components and splices

One `FnFacts` holds the components of one function or test:

- the component of the function (or test) body;
- one component for each closure body and each clause body inside it.

A handled body and a scope body are spliced into the component of the body that runs
them: they run once for each run of their terminator (V15), so a summary would only lose
order. A closure and a clause can run at many nodes, so their effects reach each run
node through their summary. The components share the tables of roots, places and
variables of the `FnFacts`.

As built (plan stage R0k-a, call-site copies, `factgen/instantiate.rs`): a summary
of a callee cannot tell what the clause of a local handler does with a function
value that the callee gives to an operation (C2), or when the callee runs a value
that the clause gives back (D3). So for such a program the fact generator works on
a copy of the IR in which each such call is the code of the callee. A call gets a
copy when the capability environment of the call binds an effect that the callee
performs through its row (also through its callees) with a function value or a
reference in an argument or in the result, the call has no type arguments, the
callee has a body and is not recursive, the chain of copies is at most 8 calls
deep, and the copies add at most 6000 blocks. The copy of the code of the callee
in the site body:

- each local of the callee is a new local of the site: a parameter is a variable of
  the source, `_0` a temporary;
- a new block gives each parameter the operand of the call and goes to the entry of
  the callee; a `Return` gives `_0` to the destination of the call and goes to its
  next block; the `UnwindExit` of the callee goes to the cleanup block of the call;
- each body inside the callee (closure, handled body, clause, scope body) gets a copy
  with new ids of its declarations, spawn sites and capability environments; the
  root environment of the callee is the environment of the call;
- a perform through the row that the environment of the call serves goes to the
  capability of the serving handler (through new upvar locals in a body inside the
  copy); a closure of the callee gets a `Cap` capture for each such effect that its
  code can use, as the builder gives a closure of the site.

Then the perform is a perform of a local handler, and the rules of a handled body
apply (the clause at the node of the perform, the resume regions, the `multi`
re-entry, the abort edges). The copies change no other program: `factgen::run` makes
them only if the program falls back with C2 or D3 without them, and the program keeps
its fallback if the copies bring in a construct with no full facts
(`Scope::pending`). The verifier checks the copy (V16, the order of a cleanup chain,
is not checked in a body with a copy: the chain of the callee ends before the chain
of the site, as in the machine). The fact oracle runs the copy (`components_built`),
and the test `copies.rs` of `weft-interp` runs each copied probe with and without
the copies and compares the runs.

In the facts of the callee itself (its own diagnostics and its summary), a perform
through the row of a value that the clause can keep has the weak form of R0h (code
of a caller runs the values). This holds only if no call that a local handler
serves applies that summary (`Instantiated::weak_ok`: each such call has a copy,
and no closure, function item value, `main` or test can run such a callee). The
analysis checks the invariant (`transfer::note_weak_call`): a served call of a
summary with the weak form, also through a callee, keeps the old pipeline.

As built (plan stage R0k-a2): three more kinds of copy, under the same rules (two
phases, the verifier, the fact oracle runs the copy).

- A static closure copy. A call of a function value whose callee is a local that gets
  one value, a closure that the same body makes (also through copies of locals, as the
  callee temporary of a call), gets a copy of the closure body when the closure performs
  an operation with a function value or a reference through a captured capability, or
  calls a callee that performs one. The environment goes to the site: a `Kept` capture
  is its source (the closure shares the cell of the variable), a `ByRef` capture a new
  borrow of its source at the entry of the copy, a `Cap` capture the capability of the
  site. The copy mentions the closure value at its entry, so its references live up to
  the run. Refused: another way to give the local a value (two closures can reach it),
  also a write, a move or a borrow of the local in a body inside its owner through an
  upvar local or a capture (a task, a scope body, a handled body, a clause; the fix of the
  review of R0k-a2), a
  move or a borrow of the local, a `once` closure, a `ByMove` or `Kont` capture, a source
  that ends or gets a new cell between the closure and the run, a use of the whole
  environment, a body inside the closure that names the environment.
- A generic callee. The copy substitutes the type arguments of the call in the types of
  the locals, the aggregates, the calls and the function item values of the callee and of
  the bodies inside it (new types go into the type table); a local whose type changes
  gets the properties of its new type, and a `move` of a place that is a copy type now is
  a copy (V9).
- The closure guard. A perform through a captured capability with a function value has
  the weak form in the facts of the closure (the clause is code of a caller that runs
  the values). The guard of the analysis (`transfer::note_weak_call`) keeps a summary of a
  closure with the weak form too (`WeakKey::Closure`): a call that runs it, or that gives
  it to its callee, where a local handler serves the effect keeps the old pipeline, and a
  `spawn`, a `fork`, a `perform` or a `resume` that gives such a value away keeps it too.

As built (plan stage R0k-c1, `instantiate::instantiate_kont`): a closure that a clause
makes and that resumes the continuation of the clause (the reason D1, "a `resume` of a
captured continuation") gets a copy of its body at its one run, so the `resume` is a
resume point of the clause. The closure is made in the clause, so its handler environment
is the static environment of its declaration, and its `Kont` capture is the continuation
of the same activation of the clause. A callee that gets such a closure gets a copy at
the call first (D1c, as R0k-a: its bounds, `weak_ok`, the verifier), then the run in that
copy gets the copy of the closure body (D1a).

- The phase. The copies apply only to a program whose constructs with no full facts are
  all such a `resume` (stage R0g, `Scope::pending`). The emit of the program with the
  copies, with the closures of the copies covered (`clause::KontCovered`: their bodies
  keep the weak form of the `resume`, and no run applies their summary), must give no
  error and no construct with no full facts: then its facts are `Pending::copy`. The check
  (`weft_check::check_pending`) takes the facts without the copies first: if they find an
  error, the result is as before (so no program in scope changes); else it takes the
  facts of the copies, and the program is in scope. The fact oracle runs the program with
  the copies (`factgen::components_built`).
- The hard rules. Each one is checked on the IR of the clause body; if one fails, the run
  keeps the summary and the program its fallback (`Inst::kont_copy`):
  1. The run is a call (`Call` of a function value `copy l` or `move l`), not a spawn, a
     fork or a task.
  2. The closure value goes from the make to `l` along a chain of whole locals
     (`x = move y` or `x = copy y`): no field, no container, no reference. Each local of
     the chain is a variable or a temporary with one write and one read (the next step
     or the run) besides `Live`, `Dead` and the drops of the cleanup blocks.
  3. No body inside the clause names a local of the chain or the continuation local
     (through an upvar local or a capture; `nested_uses`, which is `nested_writes` of
     R0k-a2 for each kind of use).
  4. The closure is made by the clause, captures the `Kont` local of the clause and no
     value `ByMove`, and its body uses only fields of its environment.
  5. The continuation local is named nowhere else in the clause body after the make, and
     not before it either: no use, no borrow, no move, no drop; only `Dead` and
     `UnwindKont`, the end of its scope and the cleanup of the builder, and none of them
     between the make and the run.
  6. Each path of the CFG from the make reaches the run, with no cycle, through blocks
     that are not cleanup blocks and whose terminators are `Goto` or `Switch`: no unwind
     edge, no abort edge, no perform, no call. The statements on those paths are only
     `Live` and `Dead` of other locals and the steps of the chain.
- A `once` continuation (a `move` capture) moves into the closure value at the make. The
  copy resumes the continuation local, so the make and the steps of the chain go, and the
  copy does not mention the closure value. By rules 2, 5 and 6 nothing runs between the
  make and the run, and the value has no other use, so the program with the copy does
  what the program does. A `multi` continuation (a `copy` capture) keeps the make, and the
  copy reads the source, as in R0k-a2.
- The verifier. The cleanup chain of a copy ends the values of the closure frame, then
  goes to the chain of the clause, which starts with `UnwindKont`: V16 (`KontNotFirst`)
  does not hold for the chains that start in the blocks of a copy, and the machine ends
  them in the same order as before the copy.

As built (plan stage R0k-b1', copy regions, `instantiate::closure_copy`): a closure runs
with the handlers of the point where it is made, not with the handlers of its run node
(the interpreter takes the handler environment of the closure value). So a copy of a
closure body at a run node in another body than the maker is a copy region
(`weft_ir::CopyRegion`): its code runs with the handlers of the closure value, and its
static capability environment is the environment where the closure is made.

- The forms (`Inst::walk_value`). The callee of the run is `copy l`, and the value of
  `l` is one closure on each path: a local with one value (a closure that the body makes,
  or a copy or a move of another whole local); an upvar local (the local of the parent
  body); a parameter of a clause that the clause does not write, move or borrow, if one
  perform through the capability of its handler can run the clause (`Inst::clause_arg`:
  no other perform of the effect in the handled body, no callee or function value that
  performs it there through the row, no task, no closure that captures the capability);
  a local that one call of a function item gives a value, if the callee makes a closure
  with no capture in its body and gives it back (`ret_closure`). A body inside a body of
  the way must not write, move or borrow the local (`nested_writes`). The run of R0k-a2
  (the maker is the body of the run node) is the first form; it is not a region.
- The environment of the region (`CopyRegion::env`): the capability environment of the
  closure declaration, or for a closure that a callee makes, the environment of the call
  of the callee. The copy maps each construct that reads the handler environment through
  it: a perform through the row that the environment serves goes to the capability of
  the serving handler (through upvar locals); a perform through the row that it does not
  bind stays, and goes past the function (V11 reads the environment of the region, so
  this is valid also in a handled body of the effect: the pass-on form); each call, each
  closure, each handled body, each clause and each scope body of the copy gets the copied
  environment with the environment of the region as its root. The facts read these
  environments: the `Lexical` environment of a call, the capability of a perform, the
  environment of a body inside the copy.
- The captures go to the site through upvar locals: a `Kept` capture is its source, a
  `ByRef` capture a new borrow of its source at the entry, a `Cap` capture the capability
  of its source. The source must be a cell of a body around the maker, or of the maker if
  the maker is around the run node and the source does not end or get a new cell between
  the make and the terminator of the maker that runs the body of the run node. A `ByMove`
  or `Kont` capture, and a source that ends, need the environment of the value (the local
  `CopyEnv` of R0k-b1): not built, so the program keeps the fallback.
- The extent rule (`Inst::extent_ok`). For each effect that the code of the closure can
  use through its handlers (its operations through the row, the rows of its calls, and
  `Fail`), each body that opens a capability of the effect on the chain of the environment
  of the region, and the handled body of each `Cap` capture, is around each body of the
  way of the value. Then the run node sees the handler instance of the make. A value that
  leaves the handled body (through a local outside it, or the clause of its own handler)
  or a new instance of the handler in a loop goes to the next handler of the chain at run
  time: no copy.
- The agreement rule (`Inst::agrees`). The facts of a `join`, a `fork`, a `spawn` and a
  `scope` take the capability environment of the body. If the code of the closure has one
  of them, the environment of the region and that of the body of the run node must send
  each effect to the same destination: else no copy.
- The entry of the region reads the closure value first (`Mention`). The interpreter
  (8.4) takes the handlers of the value there (`PushHenv`) and gives the frame its own
  handlers back at each exit (`PopHenv`), on a normal path and on a cleanup chain. A copy
  at a call inside a region is a part of the region; no region is inside another one, and
  a closure copy in a region needs a closure that the region makes. A body with a region
  gets no copy of its own.
- The weak form (`weak_ok`). A closure whose run got a copy region is not in the
  structural check: the guard of the analysis (`note_weak_call`, `weak_values_stay`)
  checks each other run of its summary.
- `CopyRegion::sole`: no code but the regions reads the value of the closure
  (`sole_runs`), so the closure body never runs (`Program::never_runs`). Its perform
  then runs no clause: the resume regions of a clause do not need a node for it
  (`handlers::Region::starts`).
- The fact oracle runs the program with the regions. A5 (8.5) checks at each node of a
  region that a clause that runs is in the facts of the node. The mutation of the tests
  (`RunOptions::site_henv_in_copies`: no regions, so the copy runs with the handlers of
  the run node) fails A5 (`fact_oracle.rs`). The test `copies.rs` runs `fixes/r0k3/h02`
  and `fixes/r0kb1/n06` with and without the copies (the same output), and with no
  regions (another output).


As built (plan stage R0k-b2, the environment local of a copy region,
`instantiate::Inst::env_capture_ok`): a copy region of stage R0k-b1' names each capture
through a place of the site. It cannot do that for a capture whose source ends before the
run, or is a local of a callee that made the closure, or a capture of a closure in a field.
For these captures the copy now reads the cell that the closure value holds.

- The environment local. A copy region can have a local `e` of kind
  `LocalKind::CopyEnv(c)` (`CopyRegion::env_local`). It is a view of the closure value of
  the region (`CopyRegion::value`, a whole local): `e.k` is the cell of capture `k` of that
  value, as `env.k` is in the closure body. It has no `Live` and no `Dead`, as the
  environment of a closure body: the closure value holds the cells. A copy with such a
  capture is always a copy region, also in the body of the maker, so its code runs with the
  handlers of the closure value and the extent and the agreement rules apply.
- The captures that the copy reads through `e`. The capture is `Kept` (or `ByMove`), its
  type has no linear value, and the closure body uses it only as a whole copy (`copy env.k`:
  no write, no move, no borrow, no place below it). For a `Kept` capture the cell does not
  change after the make: its source is a whole local of the maker (or of a body around
  it) with at most one write, and no statement and no body inside the owner moves, borrows
  or writes it in another way (`cell_constant`). Each other capture keeps the forms of stage
  R0k-b1' (a source through upvar locals, a new borrow of a `ByRef` source, the capability
  of a `Cap` capture). A `once` closure, a `Kont` capture and a `Cap` capture of a closure
  that a callee makes stay refused.
- The forms of the value (`Inst::walk_value`). Form 2: a closure that a callee makes and
  gives back can have captures now (`ret_closure`: each capture is read through `e`). Form
  3: the way of the value can go through a part of a struct, a tuple or a variant: a copy
  of a part (`c = copy b.f`, `c = copy (o as Some).0`) goes on to the part of the base
  local, and a local with one aggregate value (a struct, a tuple, a variant) goes on to the
  operand of the part; the result of a callee too. A value in a `Vec`, a `Box` or another
  heap slot keeps the fallback. Form 4: a clause that runs its parameter can get a copy of
  a closure with captures. Each local of the way gets one value, and no statement or body
  moves, borrows or writes it in another way, as in stage R0k-b1'.
- α and the analysis. A place `e.k` has the places of the closure value
  (`alpha::copy_env_capture`): the local of `e` is the local of the value
  (`alpha::owner_local`), as at a run of a closure that a callee made (`apply::made_sigma`).
  It has no move path. A `Kept` capture whose variable is a variable of the frame of the
  region (through scope bodies, handled bodies and clauses) also has the places and the
  value of that variable, as in `made_sigma`. Its value (`transfer::copy_env_value`) has
  the references of the closure value; its function values are those of the capture of a made closure
  (`made_held`), the closure that the copy knows for the cell (`CopyRegion::env_fns`: one
  closure of the same function gives the cell its one value), or an unknown value. A use of
  `e.k` uses the variable `S` of the closure value, so its loans live up to the use. A
  closure that the copy makes with a `Kept` capture of `e.k` shares the cell (V13).
- The interpreter. The IR engine reads `e.k` with `EnvCell(k)` on the place of the value
  (8.4). The AST engine and the summaries do not change.
- The fact oracle. At the entry of each copy region the closure value must run the code of
  the copied closure (`PushHenv`, 8.5): a copy replaces the run by the body of one
  closure, so its facts hold only for a run of that closure. The mutation
  `RunOptions::wrong_closure_in_copies` (each region names another closure) fails the check
  (`fact_oracle.rs`). The cell of a capture whose source has ended has no name in the
  cell-to-root map, so the oracle does not check its accesses through `e`; the cell of a
  source that is a live variable of the frame is that variable.
- The escape check. A clause runs with the handlers of the site of its own handler, so a
  closure that performs through the capability of a local handler H and runs (a call or a
  task) in a clause whose `handle` is outside the handled body of H runs outside H: W0313
  (`clause::Escape::Given`; before stage R0k-b2, only for a clause of H itself).
- `weak_ok`. A closure of a function that no code can run is not in the structural check:
  no call of the function is left (each one has a copy), and no function item value names
  it. The guard of the analysis (`weak_values_stay`) does not refuse a closure whose only
  runs are copy regions (`CopyRegion::sole`): no run applies its summary. `sole` takes a
  part of the way (an aggregate, a copy of a part) and a test of the variant of a local of
  the way as steps.

As built (plan stage R0z Z3, the small steps of the way; `factgen/instantiate.rs`):

- A second write of the local of the way (part a). In a second sweep of the copies
  (`instantiate::sweep`, after the first sweep made the copies of the makers), a run
  whose local gets more than one value can get a copy region (`Inst::walk_multi`). The
  local (also through upvar locals) gets each value by a whole `move` or `copy` of a
  local, or a make, in the body that owns it or in a scope body, a handled body or a
  clause inside it, and each value has an exact way to a closure. No other statement or
  terminator writes, moves or borrows it; a write in a closure body (a task) refuses.
  Each value is a copy of the same closure of a function with no type parameters
  (`Inst::origin`). The region names one closure, and `CopyRegion::also` names the
  others. It reads each capture that is not `Cap` through its environment local, so its
  code is the code of a run of each of them; a `Cap` capture of each closure must name
  the same capability of the site. Each closure has the capture modes of the first, its
  environment sends each effect to the destination of the environment of the region,
  and the extent rule holds for it (`Inst::also_ok`). Such a region is never `sole`.
  Fix 2: it is refused if the code gives a function value or a reference to an operation
  whose clause can run at another node (`Inst::one_clause_node`): the facts of a clause
  join the values of its parameters over its nodes (issue #79). Fix 3: a write of the
  local in a clause is a value of the way only in one form (`Inst::clause_write_ok`):
  one direct perform runs the clause before the run, and the write comes before each
  `resume` of the clause; else the facts give the local a weak update at the node that
  runs the clause.
- The analysis of such a region (part a). The value of `e.k` is the join of the value of
  capture `k` of each closure that the value can be in the state (fix 2; each closure of
  the region if the state names none of them) (`transfer::copy_env_value_of`): the value of its variable
  if the variable is a variable of the frame of the region and the state has it, else
  the held values of a made closure, else an unknown function value; the references are
  those of the whole closure value. α of `e.k` has the variable of each closure
  (`alpha`). The fact oracle accepts each closure of the region at `PushHenv` (8.5).
- A part with no function type (part c). `CopyRegion::sole` does not count a place of a
  local of the way whose type holds no function value and names no type parameter (a
  read or a test of `b.n`): it reads no closure (`instantiate::fn_part`).
- A `once` closure (parts d and e). A run `call (move l)()` of a `once` closure gets a
  copy region (`RunPlan::moves`). The block of the run moves the value into a new local
  `t` first (`t = move l`), as the run did; `t` is the value of the region, and each exit
  of the region ends it (`Dead(t)`, and `UnwindValue(t, Drop)` on the cleanup path). A
  second run of the value moves a moved value: W0502, as before. The copy reads each
  capture that is not `Cap` through the environment local, and the closure body can move
  it (`move e.k`; V14 allows it for a `once` closure). Each such capture is `ByMove` or
  `Kept`, and its type has no linear, `once` or immovable value (`Inst::once_ok`). The
  run of a `once` closure (`call (move l)`, and the move of a copy into `t`) is not
  another write of `l` for the walks (`runs_moved`, `Inst::run_moves`).
- The copies for a program whose only pending reason is `REST_NOT_FOUND` (part f,
  `factgen::rest_view`). As for the copies of stage R0k-c1: the check takes the facts
  without the copies first; if they find no error, it takes the facts with the copies,
  if those have no construct with no full facts (`Pending::copy`).
- The weak guard (part g). A call of a function item gets a call-site copy also if an
  argument is a whole local with an exact way to a closure that performs an operation with
  a function value or a reference through a captured capability, of an effect that the
  environment of the call binds (`Inst::weak_arg`). Without the copy the guard of the weak
  form refuses the call (`transfer::note_weak_call`). With the copy, the run of the
  closure is in the site and gets a copy of its body. The order of `callgraph::infer` does
  not change.
- Fix 1 (the review of Z3): `spared_at` for a function value outside the handled body
  of a local `multi` handler (`handlers::project`, the candidates of `spare`). See 6.5,
  the parts of stage F15 in a first form.
- A heap slot (part b, a value in a `Vec`): built in plan stage R0z Z3b. See "As built
  (plan stage R0z Z3b)" below.

As built (plan stage R0z Z3b, a heap slot whose values are all one closure;
`factgen/instantiate.rs`, `Inst::walk_slot`; `factgen/handlers.rs`, `slot_drops`):

- The way. A run `call (copy l)()` of the C2 copies whose local `l` gets its value from
  an element of a `Vec` (`l = copy v[i]`, through whole `copy` and `move` steps of locals
  of the body of the run; no upvar local, no parameter, one write over all bodies) gets a
  slot region if each element of `v` is a closure of one origin (`Inst::slot_ways`):
  - `v` is a variable or a temporary of the body, of the type `Vec<F>` of the prelude
    (`Lang::Vec` of the type table) with a function type `F`. Its one write is a call of
    `Vec.new` of the prelude (extern, no body, the name, `Lang::Vec` in its result).
  - Each borrow of `v` is `&v` into a receiver temporary, whose one other use is the
    first argument of a call of `Vec.push` of the prelude in the same block; the value is
    a whole local with an exact way to a closure that the body makes. Each other mention
    of `v` is `Live`, `Dead`, `UnwindValue`, `Bounds`, or a copy of an element into a
    whole local. No body inside names `v` (R-SLOT-FORM).
  - R-SLOT-LOOP: the call of `Vec.new`, each push, each make and each step of a way are
    on no cycle. R-SLOT-ORDER: no path from the entry reaches a read of an element before
    a push (also a read in the block of the push). R-SLOT-FRESH: between the call of
    `Vec.new` and a push, each terminator is a `Goto` or a push, and each statement is
    `Live`, `Dead`, `Bounds`, `Mention`, `Print`, or the first write of a whole local. The
    facts give the `Vec` each place that a value points into with no node, so a change of
    a referent of a later push before that push would invalidate the `Vec` (a false
    W0301, the `Vec` rule of 6.6).
  - R-SLOT-WAY: one origin, of a function with no type parameters; a `once` closure and a
    `move` run refuse.
  These rules are in `slot_ways` and `walk_slot`, which read no rule of the mode of the
  caller.
- The rules of the C2 copies (`Inst::slot_c2_ok`; a caller in the kont mode turns them off
  with one test): the weak form (the code of the closure performs an operation with a
  function value in an argument through a captured capability: only such a run keeps a
  program out of scope, so no program in scope without the slot gets a region);
  R-SLOT-MULTI (the program declares no `multi` operation: a `multi` resume copies the
  frame); R-SLOT-OWNER (the run is not in or inside a closure body or a clause body); and
  R-SLOT-JOIN (`Inst::slot_join_ok`). R-SLOT-JOIN: the code of the closure has no run of
  a function value, no call of a callee that can perform an effect or that gets a
  function value, and no `spawn`, `fork`, `scope`, `handle`, `join` or `resume`; a perform
  of an operation with a function value or a reference is in the closure body, through a
  `Cap` capture of a local handler H, with a result that holds no function value and no
  reference, and each such argument is a closure that the closure body makes; the clause
  of the operation only runs its parameters before its `resume`, and the result of such a
  run holds no function value and no reference (`Inst::clause_runs_only`); no other node
  can run the clause (`Inst::slot_other_node`), but a run of an element of the same `Vec`
  and a block of a slot region of the same `Vec`.
- The region. The first closure, `CopyRegion::also` (the other closures, empty for one
  closure), and `CopyRegion::slot` (the `Vec` local). It reads each capture but `Cap`
  through its environment local, as a region with `also`; `env_fns` is empty. A slot
  region is never `sole`. The printer shows `, slot _N`. V25 checks the form.
- The slot filter (`handlers::project`, `slot_drops`). At the run node of a clause in a
  slot region R of a C2 copy (`kont` is `None`), the projection does not copy a use (the
  relation `uses`, and so `late.uses`) of: the value local and the environment local of
  another slot region of the same `Vec` with another value local, and each local of the
  frame whose every mention is in the blocks of one such region
  (`instantiate::slot_region_locals`). Never the `Vec`, a capture source of a closure of
  the body, the value local or the environment local of R, or a local that a block
  outside that region names. The soundness argument does not need R-SLOT-JOIN (a rule of
  precision): each element copy and the `Vec` have the places of each element of the
  slot (one summary value), and their uses stay. A removed use `uses(l_i, N_j)` is
  implied by the use of the `Vec` at the read of region `j` if the change is before that
  read, or by the kept use of the value local `l_j` at `N_j` if the change is after it. A
  value that the clause keeps has its own variable (a local of the site, a field), whose
  uses stay. The tests turn the filter off (`a02_ok`, `q2_ok`, `q3_ok` get the false
  W0301), turn R-SLOT-JOIN off (each bad twin of its refusals is still rejected), and
  make the filter drop the `Vec` (the bad twin of `a02` loses its W0301: the `Vec` rule
  rejects it).
- The `Vec` rule (6.6) stays: the slot is one summary value, so a clean program whose
  `Vec` has a closure with a stale reference, and that then uses the `Vec` or an element
  copy, is W0301 (`weft-work/z3b/decision1/`, user decision 1 of the stage).

As built (plan stage R0z Z6, dispatches; `factgen/instantiate.rs`, `Inst::dispatch_plan`):

- The form. A run `call (op l)(args)` whose local can hold closures of two to four
  origins (`DISPATCH_ARMS`) gets a dispatch (`weft_ir::Dispatch`). The block of the run
  gets the first test, `g1 = ClosureIs(l, group1); switch move g1 -> [1: arm1, otherwise:
  test2]`; each other test is a new block; after the last test the miss block is
  `Unreachable`. Each arm entry is a new block with the call of the run. A copy arm gets
  the copy of the closure body at its entry (a copy region, with `PushHenv` and
  `PopHenv`, its environment and its environment local); a plain arm keeps the call. The
  closures of one origin (`Inst::origin`) are one group, as `CopyRegion::also` of Z3. No
  new terminator: the test is a read of one place, as `Discriminant`, and the `Switch`
  on a `bool` is a node that the facts and the analysis know.
- The value set (`Inst::walk_set`). The walk of `walk_multi` (Z3 part a) with no rule of
  one origin: the cell of the run through upvar locals; each write in the owner or in a
  body inside it is a make, or a whole `move` or `copy` of a local with an exact way to a
  closure that the program makes (`walk_from`), or, if that local has more writes, the
  value set of that local (four levels; the read that the walk follows is not another
  use). No other statement or terminator writes, moves or borrows the cell or a part of
  it. A write in a clause has the form of `u13` (Z3 fix 3). A closure that a callee gives
  back (`Source::Call`), the destination of a terminator (a call, a perform, a
  `resume`), a value of a caller, a value of a heap slot and a part of a local with more
  values are no leaf: the walk refuses. So `None` of an `Option` (or another variant) on
  the path of a part is never a leaf. The set is complete: each value of the cell at the
  run is the value of one enumerated write.
- The arms (`Inst::plan_run` with `arm`). A closure with no served operation (the rule of
  a copy, with `region`) is a plain arm, before each other check. Else the arm is a copy
  region with the rules of R0k-b1', R0k-b2 and Z3 on the way of the arm: it reads each
  capture but `Cap` through the environment local, the extent and the agreement rules,
  `once_ok`, `also_ok` for a group with more closures, `one_clause_node` (the arms of one
  dispatch are one node: one run takes one arm). One refusal refuses the dispatch; one
  arm at least is a copy. A dispatch in a copy region or in a closure body is refused.
  Each closure of the set has the `once` flag of the run (a `move` run); the copy arm
  moves the value into its own local, as in Z3 part d.
- R-ROW, the syntactic part (`Inst::row_refused`): no dispatch if the program has a
  `multi` operation and the run is in a clause (or in a body that splices into one), or
  if a closure of the set can perform an effect with a `multi` operation (a perform, a
  callee of `Needs::row` or `Needs::unknown`, a function value whose row can have one).
- The refusals of round 1 of the review of Z6 (`Inst::arm_join_refused`, for each
  operation with a function value or a reference that a copy arm performs through a
  captured capability of a local handler H). R-JOIN: another node can run the clause of
  that operation (a perform through the capability of H; in the handled body of H, a
  perform of the effect through the row, a callee whose row has the effect or that gets
  a function value of the site, a run of a value that performs the operation through a
  capture of the capability of H, or of a value that the walk does not know): the facts
  of the clause join its parameter over the nodes (issue #79; two dispatches one after
  the other). R-REF, a refusal of rounds 1 and 2 for a false W0301 after a run of a
  function value that holds a reference, is gone: round 3 found its root in the facts
  and fixed it (below). R-ROW also refuses a run
  in the handled body of a local handler of an effect with a `multi` operation (a later
  `resume` runs the dispatch again; the fact oracle failed A5 there).
- The root fix of round 3 of the review (`analysis::clause::call_landings`, also for
  programs that main checks in scope). The values that a call gives to the clauses of
  the local handlers that it aborts to came from each handler that the call can reach
  (`call_handlers`), not only from those whose clauses it can run (`run_handlers`, the
  filter of `call_clauses`). So a run of a closure that holds a reference, and that runs
  no clause, gave that reference (and an unknown value) to a function-typed parameter of
  each such clause (`run_clause`, the seeds of the clause), and the facts of a run of
  that parameter in the clause lent its places at each node that runs the clause: a false
  W0301. `call_landings` now takes `run_handlers`. The other users of `call_handlers`
  stay: they run in the analysis before the filter is known (`back_places`, `sigma`,
  the guard of the weak form), or they only ask if a clause can run, and a larger set
  there is only less precise.
- R-LOOP: no dispatch at a run in a loop (a cycle of its body, or of a body around it
  through the terminator that runs it) if a copy arm gives a function value or a
  reference to an operation. The facts of a clause that keeps such a value join the value
  of one turn with the changes of the next turn (a false W0301 that main gives for the
  form with one value, issue #79).
- The value of a capture of a copy arm is the value of the state (`copy_env_value_of`),
  as for a region of Z3 with more closures, not `CopyRegion::env_fns`.
- The bounds: four groups, the block bound of the copies (the tests, the arms and each
  copy), `DISPATCH_TRIES` (64) runs of a program for the walk (and for the pre-scan of
  Part B); the writes of each cell are kept until the program changes.
- No later copy: the tests, the arm entries and the miss block are not copied again
  (`Inst::no_copy`), and a body with a dispatch gets no copy (`copy_code`), so the ids of
  the tests and of the record never change.
- `sole` (`sole_runs`): a `ClosureIs` reads the code of the value and does not run it, as
  `Discriminant`; an arm entry of another group (a plain call, or the move of a copy arm)
  does not run the closure. So the region of `a01` stays `sole`.
- The analysis (`analysis::edges`, `transfer::dispatch_cut`, the same function for the
  facts). The edge into an arm gets the state with only the closures of the group in the
  value; the next edge gets the other closures. An edge with no closure left gets no
  state: the arm is dead. At the first test, a value that is not a closure of the set
  (`Unknown`, a value of a caller, a capture, a function item, another closure) notes
  `DISPATCH_MISS`.
- After the last run of the analysis (`factgen::dispatch_checks`, also after the
  re-entry runs and the runs of `infer_rows`): a block of a dispatch (a test, an arm
  entry, a block of a copy arm) that is a node of a row notes `DISPATCH_ROW`; a dead arm
  of a reached dispatch loses the `cfg_edge` into its entry, if the static check allows
  it (`DispatchArm::killable`: each path from each write of a closure of the group to the
  run passes another write of the cell; a write in a body inside the owner counts at its
  gateway terminator), else `DISPATCH_MISS`. The static check is weak: a conditional
  write in a clause, a handled body or a scope body counts as a kill at its gateway. It
  only allows the cut; the analysis must also find the arm dead, and it keeps the value
  of the arm after such a write. A block with no state gets no templates
  (`emit_blocks`). Each of `DISPATCH_MISS` and `DISPATCH_ROW` is a construct with no full
  facts in the program with the copies: the program keeps its fallback.
- Part B, the pre-scan (`Inst::clause_callees`): before the first sweep, a run of the
  original program whose value set has more values, and whose only refusal is a clause
  write that Z3 fix 3 refuses, gives a copy to each call of a callee that can run that
  clause (`Inst::clause_calls`; none if a function value, a task, another capability or a
  closure can run it). Then the clause has one direct perform (`u10`).
- Why it is sound. The test is total: the set is complete, and the interpreter tests the
  code of the closure value. On the arm of a group the value is a closure of the group,
  so the copy of R0k-b1' to Z3 is the code of the run, with the captures through the
  cells of the value and the handlers of the closure value. The analysis cuts the value
  only on a tested edge. With the fact oracle, a run that comes to the miss block faults
  ("fact oracle (dispatch)"), a run into a dead arm fails trace conformance (no edge), and
  the closure check of `PushHenv` holds at each copy arm.

As built (plan stage R0z Z6 Part C, the value set of a part of a local;
`factgen/instantiate/part.rs`, `Inst::part_set`):

- The form. A run `c = copy l.path; c()` reads its closure out of a field of a local
  `l`. A write of `l`, of `l.path`, or of `(*r).path` where the one value of `r` is `&l`
  can put a closure in the part cell `(l, path)`. `Inst::part_set` gives each closure
  that one of these writes can put there. The set does not use the order of the writes
  and claims no kill. The run then gets the dispatch of Z6.
- The view. The part-cell step is on only in the view of
  `instantiate::instantiate_part`. The fact generator runs main first and takes the part
  view only if main keeps a pending reason and the part view is full. The check takes
  the part view before the view of the closure runs of C16. (Plan stage R0zrm removed the
  guard R-WERR: the verdict of the view is final.)

As built (plan stage R0z Z4, kont regions; `factgen/instantiate.rs`, `Inst::kont_region`):

- The form. In the mode of R0k-c1 (`instantiate_kont`), a run `call (op l)(args)` in a
  clause body (not in a scope body of it, R-MAKER below) that the copy of
  R0k-c1 refuses gets a kont region when the static way of `l` gives a closure `c` that
  this activation of the clause made, and `c` resumes the continuation of the clause. The
  region (`weft_ir::CopyRegion`, `kont = Some(i)`) is a copy region of R0k-b1' and R0k-b2:
  it reads each capture of `c` through its environment local `e`, also the `Kont`
  capture `i`, so the `resume` of the body of `c` is `Resume { kont: e.i }` in the
  clause body. The make stays. So the copy runs the same code as the original program
  also for a `once` continuation, a perform or a call between the make and the run, a
  borrow of the value, a field, two runs, and a path with no run.
- The facts. `clause::kont_handler` gives the handler, the clause and the mode of the
  continuation of `e.i` (the source of capture `i` is the continuation local of the clause).
  So the `Resume` of the region is a resume point of the clause, with each rule of a
  resume point (6.5: the `pre` and `post` parts, the region of the rest of the handled
  body, the strong update of D4, the rows). The body of `c` is covered
  (`clause::KontCovered`): each other run of `c` applies its summary, which notes
  `KONT_CAPTURED`, so the program keeps the fallback.
- The way. The walk of R0k-b1' (`Inst::walk_from`) with two changes: a step through a
  parameter of a clause (`Walk::jumped`) refuses (another activation can give the
  value), and a shared borrow `x = &l` of a local of a function type is not a use of the
  way (a reference to a function value cannot change or run it). The guard of the
  activation is `nested_writes_but` of the walk: no body inside the owner of a local of the
  way writes it. The run node and the maker of `c` are in the clause body itself. (In a
  scope body of the clause the summary oracle A3 failed at the resume point, issue #96. The
  cause was the oracle, and stage O96 fixes it: 8.5. The refusal stays, because A4 does not
  check a `resume` in a scope body yet.)
- The refusals (the run keeps the summary): R-WAY (no one closure of the program, or a
  step through a clause parameter); R-MAKER (the run node or the maker is not the clause
  body itself); R-NESTED (a body inside the closure body resumes); R-ROW-K (a handler of the
  program other than the handler of the clause has a `multi` operation: a `multi` resume
  of it can copy a frame that holds the closure value, and the IR engine keeps the old
  continuation record in the copy, issue #94); R-A5 (a `multi` continuation and another
  handler in the program: the fact oracle fails A5 at a copy of a `multi` resume whose rest
  runs a clause of an outer local handler, issue #95); R-SITE (R-ROW-K and R-A5 compare
  static handlers, so a handler of a `multi` effect gets a region only if the program is
  a binary, its `handle` is in `main` or in a scope body of it, `main` has no parameters,
  and no code names `main`: no second instance of the handler is live while one runs); R-REC (for each handler, `once` or `multi`: its
  `handle` is in a function that can run again while it runs: a direct recursion, a
  function value that names it or a function that reaches it, a closure body that calls
  such a function; the clause of an inner instance can
  perform the effect of the outer instance of the same static handler, and the clause
  oracle A5 fails there, issue #97); R-AFTER (a `once` continuation, and
  the closure body names its environment after the `resume`: the facts move the whole
  environment local at the `resume`, because α of `e.i` is the root of `e`); and the rules
  of each copy region. After plan stage R0z Z4C-a (below), R-ROW-K, R-A5 and R-SITE find a
  class that has rules of its own, and are no refusals.
- The fact oracle runs the program with the region: the `Resume` is an op of the clause
  frame, so the clause frame waits there (A4) and A5 sees the clause run. New: with the
  fact oracle on, a clause frame resumes only the continuation of its own activation
  ("fact oracle (kont region)").
- Not built: a dispatch in the mode of R0k-c1, a `multi` re-entry of a kont region. The
  runtime runs of `sim.run` and `with_timeout` are stage Z4b, and a resume point in a
  handled body inside the clause is stage Z4 Part B (below).

As built (plan stage R0z Z4C-a, the new class of the kont regions; `factgen/instantiate.rs`,
`Inst::old_gates`, `Inst::part_c`, `site_ok`, `single_live`):

- The class. R-ROW-K, R-A5 and R-SITE of Z4 are not refusals now. They stay in the code
  (`Inst::old_gates`, on the program of the pass, as on main) as the test of a class: a
  clause for which one of them fires is in the new class. For each other clause the code of
  main decides, with no change. The causes of the three gates are gone: after I94 a frame
  copy maps the frame, the capture cells of each closure value in it and the continuation
  record together, so the cell of the `Kont` capture holds the continuation of the
  activation that runs the region in each copy; after O95 and O95b the fact oracle checks
  A5 and A4 in copies. So no static A5 rule is built (path A of the design).
- The rules of the new class (`Inst::part_c`, each on the source program `Inst::orig`; the
  copies of the kont mode only repeat its call paths):
  - R-SITE: the program is a binary; the handler is a handler of the source program (not
    of a copy of a callee); its site is the body of a function, or a scope body of `main`
    through scope bodies (`site_ok`; a site in a scope body of another function, a handled
    body, a clause body, a closure body or a test body is a refusal); and the function of
    the site is live one time at most (`single_live`: `main` with no parameters that no
    code names; or a function that cannot run again while it runs, that no operand names
    as a value, with a call, and each call in a chain of scope bodies and handled bodies
    up to the body of a function that is `single_live` too; a clause body, a closure body,
    a test body or a cycle in a chain is a refusal). A frame copy is not a second live
    activation: it runs with its own mark, record and closure cells.
  - R-ROW-ONCE: the continuation is `multi`. A copy shares the `Moved` cell of a `once`
    closure, and W0503 rejects each program that runs such a closure after the row.
  - R-PC-CLOCK, R-PC-UNWIND: the narrow R-RT-CLOCK (`Inst::clock_ok`), and no `on abort`
    function that can wait (the predicates of R-RT-CLOCK and R-RT-UNWIND of Z4b; the
    late-timeout class of issue #78).
  - R-REC reads the source program in the new class.
- Then R-AFTER and the rules of each copy region, as main. Census row 86
  (`fd2_v2_closure_resume`, both tiers) gets a region and is in scope with no error.
- The fact oracle. The region runs after a row of another handler, so each `resume` of it
  runs in a copy of the clause frame. The frame-list check "fact oracle (kont region)"
  tests the record at each `resume`, also in a copy (with the fix of I94 off,
  `RunOptions::no_capture_copies`, it fails on row 86). A4 waits for the copy at the
  `Resume` of the region (stage O95b, 8.5): with no region at the `resume` nodes A4 fails
  on `fixes/r0z4c/a01`, `a02`, `a03`. A5 sees the copies (O95).
- Probes (`fixes/r0z4c`): the bad and clean twins of a row between the make and the run,
  two runs, the rest that performs the operation of the other handler (class 2 of issue
  #95), a captured reference, the cross-copy twins (`a16` to `a20`: the bad twins keep the
  W0301 of main at the same line; the clean twins come into scope with no error), the
  forms of issue #95 (`a21` to `a27`, in scope with no static A5 rule); the `once` forms
  (`r01` to `r05`, rejected at the lines of main); the refusals (`f01` to `f09`).
- Not in this stage: a closure in a `Vec` (row 87, Z4C-b, below); a site in a handled
  body (`fixes/r0z4/rev_j2`, R-SITE).

As built (plan stage R0z Z4C-b, a closure in a `Vec` of a clause in the kont mode;
`factgen/instantiate.rs`, `Inst::kont_region_with`, `Inst::kslot_quiet`):

- The form (census row 87, `fd2_v3_vec_of_closures`): the clause body makes a `Vec`, pushes
  a closure that resumes the continuation of the clause, performs an operation of another
  `multi` handler, copies an element into a local and runs it. `walk_from` gives no way
  for the element copy.
- The change. If `walk_from` gives no way, `kont_region_with` takes the slot walk of Z3b
  (`Inst::walk_slot`: R-SLOT-FORM with `Lang::Vec`, R-SLOT-WAY, R-SLOT-LOOP, R-SLOT-ORDER,
  R-SLOT-FRESH and the chain with no upvar local and no parameter). Then three rules of the
  kont mode:
  - R-KSLOT-ONE: each push gives the same closure id (no second sweep in the kont mode).
  - R-KSLOT-CAPS: the closure has one capture, the `Kont` capture.
  - R-KSLOT-QUIET (`Inst::kslot_quiet`): the code of the closure performs no operation with
    a function value or a reference in an argument or in the result, calls no function
    value, and calls no function that can perform such an operation or each effect. So no
    region of a slot gives such a value to a clause, and two regions of one slot need no
    slot filter.
- Then R-MAKER (the maker is the clause body), the gates and the rules of the new class of
  Z4C-a, R-REC, R-AFTER and the rules of each kont region, as for a way of `walk_from`.
  `plan_run` applies the rules of a slot region for each caller (the run copies the value,
  no `once` closure). It does not apply the rules of the C2 path (the weak form,
  R-SLOT-MULTI, R-SLOT-OWNER, R-SLOT-JOIN) in the kont mode (`Inst::slot_plan_ok`). The
  region has `kont` and `slot`, it is never sole, and the slot filter (M4) reads only slot
  regions with no `kont`. V25 accepts a slot region that is also a kont region.
- Why the C2 rules are not necessary in the kont mode. A clause frame is a new frame for
  each activation: `Vec.new` runs one time in it (R-SLOT-LOOP), and no other code gets the
  `Vec` (R-SLOT-FORM). A `multi` resume of another handler copies the frame with the buffer
  of the `Vec` and the capture cells of each closure value in it (I94), so in each copy each
  element is the closure that this frame made, and its `Kont` cell is the record of the
  copy. The frame-list check of the fact oracle tests this at each `resume`: with the fix of
  I94 off it fails on row 87.
- Probes (`fixes/r0z4c`): in scope `b01_vec_ref`, `b02_vec_two_runs` (two element copies,
  two runs), `b04_vec_row_not_taken` (bad twins W0301, clean twins no error),
  `b05_vec_one_handler_ok`; the fallback `s01` to `s13` (a `ByRef` capture, a push in a
  loop, two origins, the `Vec` of the function, a callee, a slot write, a callee push, a
  moved `Vec`, no run, two ids, a read before a push, a run of a function value in the
  closure, the element in an upvar local). Tests: `weft-check` `ir_kont_slots`,
  `analysis_units` `r0z4c::a_closure_in_a_vec_of_a_clause_gets_a_kont_region_with_a_slot`,
  `fact_oracle.rs` (the probes and row 87 pass; `no_capture_copies` fails on row 87;
  `no_resume_region` fails A4 on `b01` and `b02`).

As built (plan stage R0z Z4b, runtime resume nodes; `factgen/instantiate.rs`,
`Inst::resume_run`, `analysis::clause::runtime_resume`):

- The form. `sim.run(seed, workers) { block }` and `with_timeout(d) { block }` are calls of
  intrinsics (5.30, 5.31), and the runtime runs the block at the call, on this task: it
  pushes a marker frame (`Frame::Sim`, `Frame::Timeout`), then the frame of the closure. A
  copy is not possible: the runtime puts the simulation or the deadline around the block.
  So, in the mode of R0k-c1 (`instantiate_kont`), a call in a clause body whose block
  resumes the continuation of the clause gets a record (`weft_ir::ResumeRun`,
  `Program::resume_runs`, V22), not a copy: the call node is a resume point of the clause
  (form 2 of the design of Z4, `weft-work/z4/design.md` 2.11).
- The rules of the record (each refusal keeps the summary of the block, which notes
  `KONT_CAPTURED`, so the program keeps the fallback):
  - R-RT-FORM: the clause has a `once` continuation; the terminator is a call of the
    intrinsic with an `unwind` block, its last argument is `move t`, and the last
    statement of the block that is not `Live` or `Dead` is `t = closure c(move k)`, with
    `k` the continuation local of the clause. So the value of the block is this closure,
    and it holds the continuation of this activation. A call in a handled body or a scope
    body inside the clause gets no record.
  - R-RESUMER: `c` has one capture (the `Kont` capture), no parameter and no body inside
    its body. Its locals are plain data (no reference, no function value, no linear,
    `once` or immovable value). Its normal blocks are one path from the entry to a
    `Return`, with no branch and no cycle, and with exactly one `Resume` of the capture,
    whose argument is a constant. Each statement there is `Live`, `Dead`, `print`, or a
    write of a whole local of `c` from constants and whole locals of `c` (no read of the
    environment). So the code of the block outside its `resume` touches no place outside
    its frame and performs nothing.
  - R-RT-MULTI: a handler of the program has a `multi` operation (a `multi` resume can
    copy the frames of the clause, issues #94 and #95).
  - R-RT-FAIL: a handler of the program handles `Fail` (the failure of the deadline could
    run a clause of a local handler at the call).
  - R-RT-TASK: the program has a spawn site, a `fork` or a `scope`, and a task can live
    while the block runs (`instantiate::rt_task_free`, the local form of track P stage
    F16b). The test is fail-closed. The `handle` must be in
    a function body, and each body that calls the function, or a caller of it through
    direct calls, must be a function body or a test body (not a scope, handled, clause
    or closure body). The bodies of the handler, the bodies inside them and the code
    that they reach through direct calls must start no task (no `scope`, spawn, join,
    detach or `fork`), run no function value and name no function. For `sim.run` the
    rest of the handled body would start its tasks on the scheduler of the simulation,
    and for `with_timeout` the deadline can cut the rest while a task that it started
    lives on; the facts of the tasks have one runtime.
  - R-RT-CLOCK (review round 1 of Z4b, narrowed with the fix of the late timeout): the
    program has an extern function `advance` (`sim.clock.advance`), and a handled body can
    run a clause of a handler outside it (`Inst::clock_ok`, `Inst::clock_quiet`). The
    function moves the clock with no wait, so a deadline that passes there does not cut
    the rest of the handled body. A `resume` is a check only for the blocks that it puts
    back (ADR 0010): the resume of a handler inside the rest does not cut it (`c05_nosim`
    of the review and the probe `c02_advance_late` now run clean). But a perform in the
    rest to a handler outside the handled body captures the clause with its `Timeout`
    frame, and the resume of that handler cuts the rest there with no wait, at a node with
    no abort edge of the block in the facts (a trace conformance failure).
  - R-RT-UNWIND (review round 2 of Z4b): an `on abort` function of the program can wait
    (`instantiate::unwind_can_wait`, by the effects of the code, fail-closed: the function
    or a callee performs, runs a function value, has a task, scope or handler terminator,
    or calls an extern function whose row is not stated or not empty, as `sleep` with
    `clock`; a type whose `on abort` the runtime gives or whose function is not in the
    program counts too, but the `Task` of the prelude: its `on abort` is a cancel, which
    does not wait, and an unwinding waits only for the tasks of a scope or `fork` frame
    that it cuts, which R-RT-TASK leaves out of the rest). A
    deadline that passes while an unwinding waits does not cut there: the timeout is only
    marked, and the cut comes at the end of the unwinding (`check_interrupt`), at a node
    with no abort edge in the facts (`c01_onabort_sleep` of the review).
  - The property that R-RT-CLOCK, R-RT-UNWIND and R-RT-TASK give: the deadline cuts the
    rest of the handled body only at a wait of the rest itself, and each such wait has an
    abort edge in the facts. In the interpreter (`fire_timers`, `late_timeout`) the clock
    moves only at a wait, by another task, or by `sim.clock.advance`. A passed deadline
    cuts a blocked task at its wait; it waits only for the end of an unwinding
    (`live_base`), or for the `resume` of a continuation that holds the `Timeout` frame
    (the rest performs an operation of an outer handler whose clause waits: the cut is at
    that perform, a node with `may_abort`). The refusals apply to `sim.run` nodes too.
  - R-REC (as for a kont region): the `handle` of the handler is in a function body, and
    that function cannot run again while it runs.
- The analysis. A runtime resume node is a resume point of its clause wherever a
  `Resume` of the clause body is one (`clause::resume_term`): the run of the code before
  the resume points stops there (`Mode::stop_at_resume`), `lands_in`, `has_resume` and
  the widening cycles see it. After the handled body, the code after the node starts from
  the state there with the call (`transfer::call`; `call_out` applies no run of the block
  at the node) and the rest of the handled body (`clause::rest_exit`, the transfer of a
  `Resume`). The destination gets the value of the call: plain data, by R-RESUMER.
- The facts. The node has the facts of the call with no summary of the block, and the
  facts of a resume point: `resumes_at` of the capability of the handler and the region
  of the rest of the handled body (`handlers::runtime_resume`, `Handlers::resumes`). The
  `pre` and `post` parts of the clause split there (`frames::resume_parts`,
  `handlers::regions`): `Main` is in the `pre` part, `Ret` and the abort nodes in the
  `post` part. The continuation local moved at the make of the closure, so a second use of
  it is W0501. Unlike a `Resume`, the abort of the node is an abort of the clause too (the
  deadline): `frames::past_clauses` and the `abort` flag of `project` keep it. A cut rest
  changes and frees less than the whole rest, and its frames end at the unwind, as at the
  normal end; the facts of the handled body have the abort edge of the wait where the
  deadline cuts it.
- The fact oracle. The block resumes in the frame of the closure, above the marker frame
  of the call. With the facts of the clause frame below at a runtime resume node (a node
  `call` with `resumes_at`): the continuation must be the continuation of that clause frame
  ("fact oracle (runtime resume)"), and the clause frame waits at the node while the rest
  runs (A4, `FactOracle::runtime_wait_begin`). The summary oracle A3 takes such a frame as a
  frame that waits at a `resume` (`Comp::waits`): the frames above it are the marker, the
  block and the rest of the handled body.

As built (plan stage R0z Z4 Part B, a resume point in a handled body inside the clause;
`factgen/instantiate.rs`, `Inst::resume_handles`, `analysis::clause`):

- The form. A clause body `cb` runs a `handle` of a local handler `g`, and the handled body
  of `g` (or a handled body of another such handler inside it) resumes the continuation of
  `cb`: a direct `resume`, or the `resume` of a closure that the handled body makes and
  runs (its run gets a kont region of Z4 in the handled body, R-MAKER: the maker and the
  run node are that handled body). The handled body runs in the run of the clause, in
  frames above the clause frame, and the rest of the handled body of the handler of `cb`
  runs above them. So that `resume` is a resume point of the clause, as a `resume` in a
  scope body of plan stage R0z Z5. In the mode of R0k-c1 (`instantiate_kont`) each such
  handler gets a record (`weft_ir::ResumeHandle`, `Program::resume_handles`, V23), with no
  copy.
- The conditions of a record. Each one must be true; if one is false, the handler gets
  no record (a refusal), the `resume` keeps the reason `KONT_CAPTURED`, and the program
  keeps the fallback:
  - R-PB-ONCE: the continuation of `cb` is `once` (the flag of `Body::kont` is `multi`, so
    it is false).
  - R-PB-MULTI: no handler of the program has a `multi` operation (a `multi` resume can
    copy the frames of the clause and of the handled body, issues #94 and #95).
  - R-PB-CHAIN: the chain from the body of the `resume` up to `cb` has only handled bodies
    of records: no scope body (the tasks of Z5), no closure body, no clause body of another
    handler. A `resume` of the continuation of `cb` in another body inside the handled body
    (a clause of a handler inside it, a closure with no kont region) is not a resume point
    (`clause::scope_resumes`).
  - R-INNER (by cause): no clause of `g` can run. Thus the `handle` of `g` adds no code and
    no abort to the run of the clause. The rule looks at each terminator of the handled
    body of `g` and of each body inside it:
    - A jump, a branch, a `resume` and a `handle` are allowed.
    - A perform is allowed only through the capability of a local handler of another
      effect. A perform through the row is a refusal.
    - A call of a function value is a refusal.
    - A call of a function with a body is allowed only if it cannot perform the effect of
      `g`. No function that it reaches through direct calls can perform that effect
      through its row. No such function can run a function value with no stated row. No
      intrinsic or extern function that it reaches can have a row that is not stated or
      that names the effect.
    - A call of an extern function is allowed only if its stated row does not name the
      effect of `g`.
    - A terminator that starts or ends a task or a scope is a refusal.
    - For a handler of `Fail`, each call of a function with a body is a refusal. A call of
      an extern function is a refusal if its stated row is not empty. The runtime can raise
      a failure in a function with no `fail` in its row (a read of a file, a `join`,
      foreign code). The IR has `stated_row: None` only for such a function with an empty
      row.
    - For a `g` of another effect, a call of an extern function that waits (`sleep`,
      `FsCap.read`) is allowed. It runs no clause of `g`.

    No closure that the handled body (or a body inside it) makes can capture the
    capability of `g`. The rest of the handled body of the handler of `cb` performs
    through the handlers around its own `handle`. The handlers are lexical (8.1), so the
    rest cannot reach `g`.
  - R-REC (as for a kont region): the `handle` of the handler of `cb` is not in a closure
    body (also the block of `sim.run`), and its function cannot run again while it runs.
  - R-PB-CLOCK and R-PB-UNWIND (the predicates of R-RT-CLOCK and R-RT-UNWIND of Z4b): no
    `on abort` function that can wait, and, with an extern function `advance`, no handled
    body that can run a clause of a handler outside it (`Inst::clock_ok`). Else a deadline
    of `with_timeout` in the rest of the handled body can cut the rest at a node with no
    abort edge in the facts (the probe `a27_onabort_sleep` failed trace conformance before
    the refusal). A `resume` is a check only for the blocks that it puts back (ADR 0010),
    so the resume of a handler inside the rest does not cut it: the probe
    `a26_advance_late` keeps its record and runs clean.
- The analysis. The view functions of Z5 take a handled body of a record as a body of the
  chain of the clause (`clause::scope_chain_clause`, a chain of handled bodies only, and
  `clause::resume_scope`, a `handle` terminator too); so `resume_point`, `lands_in`,
  `has_resume`, `frames::resume_parts`, `frames::clause_rows`, `handlers::regions` and
  `handlers::clause_nodes` see the resume point through the `handle`. The run of the
  clause up to its resume points runs such a handled body up to its `Resume`s
  (`run_handled` with `Mode::stop_at_resume` when the clause is the innermost of
  `Handlers::pre_stop`; the states go to `Handlers::pre_resumes`), and a `handle` whose
  handled body stops on each path has no normal successor in that run
  (`HandleOut::no_normal`). The code after the resume point runs from the end of the
  handled body of the handler of the clause to the end of the handled body of `g`; then the
  `handle` of `g` ends (`clause::handled_after`: no local of the handled body or of a clause
  of `g`, but the locals that a closure of the handled body captures, and the value of the
  handled body) and the run goes on in the body around it (`clause::post_run`). A `resume`
  in a handled body is not a `resume` of a scope body for the tasks of Z5
  (`Handlers::scope_resumes`).
- V23 checks the form of a record only (the chain, the `once` continuation, the
  `Resume`). It cannot check R-INNER, R-REC, R-PB-MULTI, R-PB-CLOCK or R-PB-UNWIND, and it
  is weaker than R-MAKER: for the `Resume` of a kont region it accepts a closure whose
  maker is outside the handled body (with an upvar chain to the continuation), but the
  fact generator makes a kont region only where the maker is the run body. Its walk of the
  `Upvar` chain needs a parent id lower than the id of the body (a copy body that comes
  after the bodies inside it breaks V23: a verify error, fail-closed).
- The facts. The `resume` node in the handled body has the facts of a resume point of the
  clause (`handlers::resume`): `resumes_at` of the capability of the handler, the region of
  the rest of the handled body, the move of the continuation. The `pre` part of the clause
  stops at the `handle` of `g`; the nodes of the handled body after the resume point and
  the nodes of the `handle` after the handled body (`Exit`, `Post`) are in the `post` part.
- The fact oracle. The `resume` runs in the frame of the handled body, above the marks of
  the `handle`s and the clause frame. If the facts of that frame have a `resume` node with
  `resumes_at` at its location (`FactOracle::at_nested_resume`), `Machine::resume` checks
  that the continuation is the continuation of the clause frame below ("fact oracle (nested
  resume)"), and each code frame from the frame of the handled body down to the clause
  frame waits at that node while the rest runs (A4, `FactOracle::nested_wait_begin`). These
  waits end together when the frame of the handled body goes on (the linked keys of
  `FactOracle::wait_end`). A3 takes the clause frame at the `handle` node as a frame that
  waits (`Comp::waits`). The hook is strict (review round 1, N2): it keys on the record of
  the IR (`FactOracle::nested_record`: the frame is of a handled body with a record, at a
  `Resume`), not on the facts. A `Resume` with a record but no `resumes_at` in the facts, or
  with frames below it that are not the marks and the frames of the chain, fails ("fact
  oracle (nested resume)"). The check of Z4b is strict in the same way: a call with a record
  of `Program::resume_runs` and no `resumes_at` fails ("fact oracle (runtime resume)",
  `FactOracle::runtime_record`). From review round 2 both checks are strict in the other
  way too: `resumes_at` at a `resume` of a frame that is not a clause frame with no record of
  a handled body, and `resumes_at` at a call below a marker of `sim.run` or `with_timeout`
  with no record of a runtime resume node, fail (`machine::effects::nested_check`,
  `runtime_check`). No older stage gives `resumes_at` there: a `resume` of a clause body
  (also of a kont region of Z4) is in a clause frame, a scope body of Z5 is a light frame
  that the oracle does not follow, and only Z4b gives `resumes_at` at a call.

As built (plan stage R0z C16, the copies of the closure runs; `factgen/instantiate.rs`,
`instantiate_weak_runs`, `factgen/mod.rs`, `weft-check` `driver::check_pending`):

- The form. A function or a closure makes a closure `k` and runs it in the same body, and
  the code of `k` performs an operation through the row with a function value or a
  reference (or calls a function that performs one through its row). No local handler
  serves the effect there: the environment of the make, the environment of the body of
  the run and the environment of the perform do not bind it. With the copies of the
  callees (R0k-a) the body of the maker that the copy leaves keeps the call `k()`, and the
  facts of the perform have the weak form (`WeakRowOps`): the clause is code of a caller.
  The run of `k` then needs a task slot for a capture that is a value of the interface,
  which the facts do not have (`VALUE_TASKS`).
- Part M1, the weak run copy (`Inst::weak_run`). In the mode of the closure runs the run
  gets the static copy of R0k-a2 with all its refusals, only after the captures gave no
  region: not in the kont mode, not for an arm of a dispatch, and not for a `once` closure.
  The perform is then a node of the body of the run, and its facts are the facts of the
  flat form `run(h)` (the weak form with the argument slot of the perform). The sweep sees
  the new blocks, so a chain of such closures becomes flat too. Refusals (the node keeps
  `VALUE_TASKS`, the program keeps the fallback): R-WREGION (the run is not in the body of
  the maker, the closure is `once`, or a capture needs the environment local: a copy region
  would be necessary) and R-WVALUE (the local has more than one value, or the value goes to
  a helper, a field, a `Vec`, a task, or a capture of another closure).
- Part M2, the closures that no code runs (`Program::unrun`, V24). After each copy,
  `finish_inst` takes each closure whose origin got a static copy at a run. If one
  statement of the final program makes it, into a whole local, and `sole_runs` holds for
  the chain of that local (each use is the make, a `Mention`, the start or the end of the
  cell, or a value of a cleanup chain; no terminator names it), the closure goes into
  `unrun`. The test reads the uses of the final program, not a record of the copies: a copy
  region can copy a body that has the static copy in it. `Program::never_runs` is true for
  the body of such a closure and for each body inside it. The only reader of `unrun` in the
  fact generator is `handlers::Region::starts`. The M1 copies do not go into
  `Inst::copied`, so `weak_ok` and `transfer::weak_values_stay` do not change. R-WLIVE: a
  closure with another use of its local is not in `unrun`.
- The view. It is the third one, and it applies only to a program whose first facts stop
  with a reason of the copies of the callees (`instantiate::wanted`) and whose facts with
  those copies are not full. `factgen::run` makes the facts of the view if they are full (no
  error, no construct with no full facts, no pending escape) and keeps them in
  `Pending::weak`, next to the result of rule G. `components_built` (the program of the fact
  oracle) and `reasons` (the lines "with the copies of the closure runs: ...") make the same
  choice (`factgen::weak_inst`). The check takes the view in `check_pending` only where the
  program goes to the old pipeline (so a program that rule G rejects in scope keeps that
  result), and only if the result of the check of the view agrees with the old pipeline:
  no error and the old pipeline accepts, or the same errors as the old pipeline, by code
  and line (the class `same` of the gate) (R-WERR). Three cases keep the fallback. (1) The view finds an error that the old pipeline does not
  give: the facts of the view have the worst way of code of a caller, which can reject a
  program that the old pipeline accepts and that runs with no fault (an IR-only W0405 for a
  closure that reads a local of the maker). (2) The view finds no error, and the old
  pipeline rejects: the facts of the view are the `ir` facts of each body, so a miss of the
  `ir` pipeline in another body would become a lost diagnostic. (3) Both reject, with other
  errors: a true error of the old pipeline would go, or a false positive of the view would be
  the only error. `check --reasons` names the case.
  Update (plan stage R0zrm, the removal of the old pipeline): the guard R-WERR is gone. The
  verdict of the view is final. Case (1) is the rule of ADR 0006 (a clause of a caller can
  run the closure as a task; `r0zc16/w03_spawn_handler_bad` is such a caller, and the old
  pipeline misses it): ledger `new-fp`, `stricter`. Cases (2) and (3) had no fault on tier 1
  after the Phase R hole fixes.
- The fact oracle. The IR engine has a trap at the entry of each body that never runs
  (`Op::NeverRuns`: the closures of `unrun`, the closures of `sole` regions, and the bodies
  inside them). With the fact oracle on, the trap fails ("fact oracle (copy): the body of a
  closure that never runs ran"); else it does nothing. The mutation
  `RunOptions::closures_never_run` marks each closure that runs, and the trap fails.

#### The alias check of a copied call (issues #166 and #170)

A copy of a function item at a call (`What::Fn`) replaces the `Call` terminator with a
`Goto` to the entry of the copy. The callee is a unit of its own: it sees its parameters
as separate places, so the call must keep its check of the arguments against the callee
(W0312, `call_arg` and `call_mut`). Before the fix the copy lost this check, in each view
with copies (the view of main and the part view of Z6 Part C).

- `copy_code` adds a record `weft_ir::CopiedCall` (`Program::copied_calls`) with the body,
  the block and the old `Call` terminator. It adds no record for a call in the code of
  another copy (a block of `Inst::sites` or a body of `Inst::body_sites`): that call is a
  call of the copied callee, and the facts of that callee check it with its own places.
- The fact generator gives the `Goto` of the record the alias check of the call
  (`templates::copied_call`, `apply::copied_alias`): σ of the callee at the state before
  the `Goto`, then the `call_arg` and `call_mut` facts that `apply::main` gives with
  `RunKind::Item`, and no other fact. The node keeps the name of the callee
  (`nodes::callee_names`), so W0312 names it.
- Issue #170: a copy of a closure body at a run of a closure value (`What::Closure`) gets
  a record too, with `CopiedCall::closure`. σ is that of a run of the closure
  (`apply::closure_sigma`), with the summary of the closure: W0312 compares the arguments
  of the run and the places that the closure changes, also through a capture.
- The gaps after #185: a closure copy whose value can be more than one closure
  (`RunPlan::also`, a heap slot) gets a record too, with the other closures in
  `CopiedCall::also`: the check compares the arguments with each closure. A copy that
  moves a `once` value first gets a record with `CopiedCall::value`, the local that holds
  the value at the `Goto`: σ reads the captures there. Each arm of a dispatch is a closure
  copy, so it gets a record of its own.
- Limits: a closure that captures a continuation (the copies of `instantiate_kont`) gets
  no record: its σ needs the facts of the clause, and the view would stop. The probes of
  this form keep W0312 from the facts of the clause body. A callee with no summary in the
  view (`Summaries::get` fails), or a σ that the view cannot make, gets no check, as
  before.

### 6.2 Nodes and phases

Each statement is one node. Each terminator is one node (phase `Main`), and some
terminators have more nodes in a fixed order. A node is a `NodeKey`:

```rust
pub struct NodeKey {
    pub body: BodyId,
    pub block: BlockId,
    pub at: u32,      // the statement index, or u32::MAX for the terminator
    pub phase: Phase, // Main, Ret, FrameEnd, AbortValue, Exit, Post, Landing, Copy
    pub dest: u32,    // the abort destination that this node serves (0: the normal path)
}
```

| Terminator | Nodes on the normal path | Nodes on the abort path to destination `d` |
| --- | --- | --- |
| `Call`, `Resume` | `Main` → `Ret` → `FrameEnd` → next | `Main` → [`AbortValue(d)` if `d` is a local handler whose clause gives a value] → `FrameEnd(d)` → the cleanup copy for `d` |
| `Perform` | `Main` → `Ret` → next | `Main` → [`AbortValue(d)`] → the cleanup copy for `d` |
| `Join` | `Main` → `Ret` → next | `Main` → [`AbortValue(d)` if `d` is a local `Fail` handler: a child failure, 6.5] → the cleanup copy for `d` |
| `Fork` | `Main` → a node for each branch → `Ret` → next | as `Join`, with `FrameEnd(d)` (the frames of the branches) before the cleanup copy for `d` |
| `Handle` | `Main` → (the spliced handled body) → `Exit` → `Post` → `PostValue` → next; [`Post` → `Copy` → `Post` if a clause can run more than once] | the end of an abort to this handler: `Landing` → next; [`Landing` → `Post` if other clauses can wait at their `resume`] |
| `Scope` | `Main` → (the spliced scope body) → `Exit` → `FrameEnd` → next | through the chain of the scope body to the cleanup copy of the `Scope` |
| `ScopeWait` | `Main` → next | `Main` → [`AbortValue(d)` if `d` is a local `Fail` handler] → the cleanup copy for `d` |
| `Assert` | `Main` → next | `Main` → the cleanup copy past the function (a failed `assert` ends the task, `abort_task`) |
| other terminators | `Main` → successors | none |
| a cleanup block | one copy of each node for each destination (`NodeKey::dest`) | |

`Copy` nodes are on re-entry edges (6.5). The order of the phases is the order of the
machine: a value binds where it exists (`Ret`, `Exit`, `AbortValue`), before each free
that comes after it (`FrameEnd`, `Post`, `Landing`, the cleanup chain). So no node both
binds and invalidates one variable (`no_gen_kill`, A5).

`cfg_edge` links the nodes of a block in order, the last node of a block to the first
node of each successor, the phases in the order of the table, the `unwind` edges that
the fact generator keeps (6.5), the splice edges and the re-entry edges. A statement
node with no facts and one successor may merge with its successor; this changes no
derivation of the spec.

As built (plan stage C1.4, issue #62, the cost criterion of plan §2.7.4): after the fact
generator, the summaries and the post-passes, `factgen::prune` removes the rows that no
rule of the spec can read. The fact oracle (8.5) reads the facts before this step; the
checker, `weft facts` and the gate read the facts after it. The module text of
`factgen/prune.rs` gives the argument for each step:

- the rows of a variable that no rule reads: `empty_at`, `overwrites` and `rest_linear`
  of a variable that is not `linear`; `spared_at` of a variable that is not `linear`,
  `once_var` or `immovable`; `scope_end` and `unwound_at` of a variable with no `owner`
  row that is not `linear`; `rebound_at` and `uses` of a variable with no
  `points_into`, `moved_at` or `unset_at` row that is not `linear`, `once_var` or
  `immovable` (a temporary of plain data);
- the rows of a place tree that no rule reads: a tree with no place in a `points_into`,
  `task_reads`, `task_writes` or `call_arg` row, no `param_rooted` place and no
  `shared_root` loses its `mutates_at`, `reads_at`, `lends_mut` and `releases_at` rows,
  and the `owner` rows of a variable whose roots are all in such trees go;
- a node with no row of a relation other than `cfg_edge` and at most one predecessor or
  at most one successor leaves the graph (its predecessors get edges to its
  successors); the entry node and the `handler clause` nodes stay;
- a tree that is not read and that no row names leaves the place table; the other
  places keep their order with new ids.

So the verdicts and the diagnostics do not change; a derivation of `--explain` can take
a shorter path or another witness, and the ids of the places can change. The tests
`agreement_random` (`pruned_facts_give_the_same_violations`) and `scale.rs`
(`the_ir_facts_have_at_most_three_times_the_rows_of_the_old_facts`) check it.

As built (plan stage C1.4b, issue #62): an abort to a local handler gives each captured
local that no path assigned a new value at the `AbortValue` node of the abort (6.3,
`handlers::unbound_at_aborts`). After `n` operations in a line the abort of operation
`i` gives `n - i` locals a new value: `n (n + 1) / 2` rows of `rebound_at`
(`verify/s5/S5a/x/p/scale_ops.wf`: 1.15 million rows for 1500 operations, 22.6 times
the old rows). These nodes lead to one node, and their sets of variables are in a
chain. A last step of the prune (`share_new_values`) puts the rows of such nodes on a
chain of new nodes (kind `new values`): the node of each set goes to a new node with
the variables of its set that the next smaller set does not have, then to the node of
that set, and the last one to the successor. Each path from a node to its successor
gives the same variables new values, and each variable has one row. A node takes part
only if it has one successor and no row other than `rebound_at`, `uses`, `empty_at` and
`reads_at`, and only the rows of a variable that is not `linear` move. The module text
of `factgen/prune.rs` gives the argument for each rule that reads `rebound_at`
(`invalid`, `moved`, `unset` forward; `live_in` backward; `live_out` only at a `multi`
node). Then the nodes with no row leave the graph again. The test
`agreement_random` (`shared_new_values_give_the_same_violations`) checks it on random
facts with such fans of nodes, and `scale.rs` checks the rows of the abort shape.

As built (plan stage F12, labels): diagnostics name a node by its label. Each node of a
`Call` or a `Perform` (each phase, also on an abort path) has the label of its callee, as
the old lowering: the name of the function item (`push`, not `Vec.push`), the local of a
function value (also through its callee temporary), or the operation (`note`). An
`Assign` of a whole variable `x` has the label `x =` (a W0301 note says `x : new value`).
Each other node has the name of its statement or terminator kind. The node has no detail
(a W0301 note shows `push : mut(v)`). The kind of the node and its phase (`call ret`) and
its IR location (`b1 bb3`) are the fields `kind` and `at` of `NodeInfo`, for tests and
tools; the old pipeline leaves them empty. Before, the label was the kind (`` `call`
performs `Note` ``) and the detail the location (`call : b1 bb0`).

### 6.3 Roots, α and variables

**Roots.**

| IR object | Root kind | Shown as | Owner variable |
| --- | --- | --- | --- |
| the value of a local of a body of the component (also a temporary, a by-value parameter); an upvar local maps to the root of its site local | `Local` | the name, or the temporary kind | `S(l)` |
| in a closure component: the environment (the closure value of the run node) | `Arg` | `env` | none; instantiated (6.5) |
| the cell of a local that a closure captures `ByRef` | `Local` | `x (cell)` | `C(x)`: only `Dead(x)` and the unwinding of `x` end it, not a move |
| the pointee of reference parameter `i` of the function | `Param` | `*p` | none |
| the pointees of the references inside parameter `i` (by value or behind a reference) | `Param` | `*p..` (wildcard) | none |
| the `rc` group of a type | `Group` | the type | none |
| in a closure or clause component: what an environment field or a reference parameter of the body points into | `Arg` | the capture or the parameter | none; instantiated (6.5) |
| the capability of a `handle` | `Local` | `capability of handle E` | `S` of the `Cap` local: it ends at the frame end of the handled body and on its cleanup chain |
| the continuation of a clause | `Local` | `resume` | `S` of the `Kont` local: it ends at the frame end of the clause |
| the scope capability | `Local` | `s` | `S` of the `ScopeCap` local |
| a place of a caller that the body cannot name | `Arg` | `a place of a caller` | none; `lends_mut` at each node that runs code of a caller |
| a local of the callee of call node `n` that the callee gives back (to a callback, an operation, its result) | `Local` | `a local of f` | `F(n)`: `rebound_at` at `n.Main`, `scope_end` at `n.FrameEnd` and at each `n.FrameEnd(d)` |
| a local of a clause of handler `h` that the clause gives back (to `resume`, as its value) | `Local` | `a local of the clause` | `K(h)`: `rebound_at` at the `Handle` `Main`, `scope_end` at its `Post` and `Landing` |
| in a clause component: a place of the handled body that the clause cannot name, given back by `resume` | `Local` | `a local of the handled body` | `R(n)` of each `Resume` node `n`: `scope_end` at `n.FrameEnd` |

The last four rows are the frames of the machine that a body cannot see. The caller
frame root closes N1 and N2 of `docs/plan/core-ir-inputs/map_lowering.md`: the result of code of a caller (a
perform through `Row`, a call of a function parameter or of an unknown value) points
into the argument places and into the caller frame root. The callee frame root closes M4
and F3-2. The clause frame root closes O3-3 and J6. The handled-body frame root closes
M2 shapes whose value points into a local of the handled body.

**α: from an IR place to fact places.** α walks the projections:

| Projection | Fact step |
| --- | --- |
| the base local `l` (owned), or an upvar local of `l` | the root of `l` |
| `Field(f)` | the field step (stable) |
| `Variant(v)` | the variant step (unstable) |
| `Index(_)`, `Elems` | the element step; its stability comes from the type (`elem_step`) |
| `Split(s, side)` | the split step of split `s` (one split for each call and parameter, QA17) |
| `Deref(Box)` | the deref step (unstable) |
| `Deref(Rc)` | the group root of the inner type; the handle place `h.*` joins the places of each reference made through it (ADR 0003) |
| `Deref(Ref)` of a move path `p` of the component | the places in the abstract value of `p` in the state at the node |
| `Deref(Ref)` of an interface place (a parameter, an environment field) | the interface root of that place, or its `Held` wildcard root for a second `Deref` |
| `Deref(Ref)` of `env.k` of a `ByRef` capture | the value root of the captured variable (its current value at the run node, after instantiation); the closure value itself points into the cell root |

So the stability of each step comes from the type of the projection (B2), and a place
through a reference names the reference (C8). `ptr(q)` is the list of pointer places on
the path of `q`: for each `Deref`, the place before it. An access of `q` reads them.

**Variables.**

| Variable | For | Facts |
| --- | --- | --- |
| `S(l)` of each local `l` | moves, linear values, ends, owners, unset locals, the references of the whole value | `rebound_at` at each whole assignment and at the entry of a parameter, and, for a captured local that no path assigned, at the `AbortValue` node of an abort to a local handler (after the prune on a chain of nodes that the aborts share, 6.2, stage C1.4b); `uses` at each operand at or below `l`; `moved_at`; `scope_end` at `Dead(l)`; `unwound_at` on cleanup paths; `overwrites`; `empty_at`; `unset_at`; `owner(root(l), S(l))`; `points_into` of the values of the parts of `l` that have no `H` variable |
| `H(l.q)` of each move path `l.q` that the body assigns on its own and whose type can hold a reference, a function value, a capability or a task | the references of a part (the part holders of today) | `rebound_at` at a new value of `l.q` or of `l`; `points_into` of the value; `uses` at each use of an overlapping place |
| `U(l.q)` of each place field path that can have no value | W0304 for place fields | `unset_at` where the value is built in place; `rebound_at` at a store into it; `uses` at each read at or below it |
| one variable of each place field of a definition, if the component puts a struct with no value in the field into a list or an `rc` object | W0304 for a place field that no local owns | `unset_at` at the node that puts it there; `rebound_at` at a store, if there is one such struct; `uses` at each read, and where the list or the object goes to code of a caller (6.6) |
| `C(x)` | the cell of a `ByRef` capture | see the roots |
| `F(n)`, `K(h)`, `R(n)` | frames that the body cannot see | see the roots |
| a heap slot variable | a function value or a capability stored behind a reference, in a `Box`, a `Vec` or an `rc` object | `points_into` of the places that its values hold; `uses` at each node that runs a value from the slot; a store is a weak update: no `rebound_at` |
| a drop pair | `Drop(p)` behind a pointer of a maybe-linear type | `rebound_at` at the `Drop` node, `scope_end` at the `Assign` after it (W0601) |
| `W(b, v)` of each base place `b` with a `Discriminant(b)` and each variant `v` that the body reads through `(b as v)` | the variant test of a place (as built F8d) | `rebound_at` and `points_into(α(b as v))` at each `Discriminant(b)` whose `Switch` can select `v` (as built C1.4: a `match` is a chain of tests, one for each arm; a test of another form binds each `W` variable of `b`); `uses` at each access through the step `(b as v)` |
| `N(t, b, v)` of the target of an assignment `p = move t` or `t2 := Op(copy p, move t)` with a step `(b as v)` | the variant that the target names before the value (5.6, 5.7; as built F8d) | `rebound_at` and `points_into(α(b as v))` at `Live(t)`; `uses` at the write (or the read) of the target |

During the migration the move and linear facts use `S(l)` of the whole local, as the R3a
encoding does today: a move of a part `l.q` emits `moved_at(S(l), n)`, `moved_part(α(l.q),
n)`, and `rest_linear(S(l), n)` if another part of `l` can hold a linear value. So W0302
and W0601 keep their meaning; a variable for each move path for moves is an option after
the migration (section 11). A new value of a part (`l.q = v`) is a use of `S(l)`, with
one exception (`templates::refill`). The value is of plain shape (no linear, `once` or
`!Move` part, no reference, function value or `Rc` handle); `l` is a local of the body,
or the body is a handled body or a clause and `l` is a local of a body around it (not in
a closure body); the state has a hole in `l`; and the state says that a path above `l.q`
has a value and no hole is above `l.q`. Then the write is not a use. If each hole is at
or below `l.q` and the whole value has a value on each path, the write gives
`rebound_at(S(l), n)`: the value is whole again. The same holds for `E` of a `ByMove`
capture and a write below the capture (a write below the capture uses `E` in the other
cases). The test of the variant of a value whose payload moved out reads only the tag:
with the same conditions, it does not use `S(l)` (`templates::tag_there`).
Flags: `linear`, `has_on_abort`, `once_var`, `immovable` and
`nonportable` come from the props of the type of the move path, joined with the modes of
the closures that the analysis says it can hold (V061). `immovable` is off for an
`in_place` local and for a value that `into` builds in its destination (5.36).
`once_var` also holds for a task handle, a `TaskResult` local, a `ScopeCap` local and a
`once` continuation. `uniq(v)` holds only if each value of `v` is `@ uniq` (RT24b, V066).
Diagnostics show the name of the local, or the kind of a temporary with the span of its
origin.

**Variant steps (as built F8d).** A variant step `(b as v)` of a place is valid only for
the value of `b` that the test of the variant saw, in the same way as a reference into
`b.v`: the step is unstable, so a write of `b` or of a place above it, a move or the end
of `b`, and a change of `b` by a call (`mutates_at`, `lends_mut`) end it. The `W`
variable of the step points into `α(b as v)` from each test of `b` that can select `v`
(as built C1.4), and each access
through the step uses it (the operands, a borrow, a `Discriminant` of a place below it,
a write). So an access after such a change, with no new test, is W0301 with the text
``the variant test of `b` used after it was invalidated``. Only a receiver place (5.19)
has code between its test and its access; in a `match` the binds come right after the
tests, and a later bind of one pattern does not use `W` (an earlier bind can move a part
below the variant place, as with `S`). A write below the payload (`e.A.hp = 7`) does
not end the step. The target of an assignment runs after the value (5.6) but the source
names it first: its `N` variables bind at `Live(t)` of the temporary that the value
starts with, in the state before the value, and the write of the target uses them
(``the assigned place `e.A` used after it was invalidated``). No new relation: the
W0301 rules of the spec apply to these variables as to a reference. Before F8d the IR
pipeline accepted `e.A.plus({ e = Two.B(..); 0 })` (the old pipeline gives W0301 for its
early borrow of the receiver) and the IR engine read the payload of the other variant
(third review of F8, R1); both pipelines accepted the assignment form. Loops (group B,
F10) keep the rule: each test rebinds `W`.

**Parts with variables of their own.** When a move path `l.q` has an `H` variable, the
places of the value of `l.q` belong to `H(l.q)` only. `S(l)` holds the places of the
parts of `l` that have no `H` variable. A use of a place `p` uses `v(p)`: `S(l)` and the
`H` variables at, above or below `p`. So a new value of `t.1` replaces the places of
`t.1`, and a stale reference in the old `t.1` does not make `t` invalid (R3RT10, V069).

**Relations with no node.** These input relations of the spec hold for the whole
`FnFacts`. They come from the place interner and the declarations, not from a template:

| Relation | Source |
| --- | --- |
| `place`, `parent`, `unstable`, `wildcard` | the place interner of `weft-facts` (unchanged); α gives the steps and their stability from the type of each projection (B2) |
| `one_place` | a one-place instance of a call result (6.6) |
| `step_alias`, `step_within` | the interner, from the steps: two element steps, a split step and an element step, the two sides of one `SplitId` |
| `param_rooted` | each place below a `Param` or `Group` root |
| `owner(Rt, V)` | `owner(root(l), S(l))` for each local with storage (also a temporary and a by-value parameter); the frame roots `F(n)`, `K(h)`, `R(n)` and the cell roots `C(x)` own their roots; `Param`, `Arg` and `Group` roots have no owner |
| `linear`, `has_on_abort`, `once_var`, `immovable`, `nonportable`, `uniq` | the flags above |
| `shared_root(S)` | the root place of each reference parameter whose type states `@ shared` (`FnDecl` parameters) |
| `has_signature`, `declared_mut(D)`, `declared_effect(E)` | the stated row of the function (`FnDecl::stated_row`): α of each `mut` place in the `Param` roots, and each stated effect closed under implication, as `program.rs` does today |
| `task(T)`, `fork_task(T)` | one task for each `SpawnDecl`, each branch of a `Fork`, and each `runs` entry that a run node applies as a task; `fork_task` for a `Fork` branch and for a run as a thread |
| `library()`, `std_effect(E)`, `started()`, `no_runtime()` | the unit and the driver, as today: the file marker or `weft.toml`, the effects of the prelude, `main` or a test of the root, the no-runtime profile |

As built (plan stage F2, `crates/weft-sema/src/factgen/`): `rels.rs` holds `RELS` with
the parts of 6.7 (`rebound_at` in `rebinds`, `joined_at` in `tasks`); `nodes.rs` makes the
nodes of one body for a list of abort destinations (F2 knows one: past the function), with
`Main` of a `handle` or a `scope` linked to its `Exit` until the splices (F14, F18), and no
`Landing` or `Copy` node yet (F15, F16). In `alpha.rs` the payload of a variant with one
field is the variant step itself (as the old lowering), the elements of a slice have one
step with the elements of its buffer (`FnFacts::child`), a split step has the stability of the
element step before it, a `Box` step has the text of the old lowering (none), and
`Deref(Ref)` gives an error until F3, an environment field until F11 (see "As built (F11)"
below). In `vars.rs` the `H`
variables are the parts (fields and variants only) that a statement or a terminator
writes and whose type can hold a reference, a function value, a capability or a task (a
type parameter can); `U` comes from each `Uninit` of a projected place; `C` from each
`ByRef` capture of a whole local (at the site local of an upvar); `has_on_abort` needs
`linear`; `uniq` is the property of the local until the analysis (F3).

As built (plan stage F8a, `factgen/holders.rs`): `points_into` has no node, so one `H`
variable for each part would collect the places of each value that the part gets, and a
reference in an old value would make a later use of the part invalid (76 `reassign_*`,
87 `branch_stale`). Each value of a part gets a *version* of the variable: the versions
of one part are keyed by the places of the new value (two writes with the same places
share one), and a weak definition (a store through a pointer, an element, a part with no
variable of its own) adds its places to each version that the part can hold there. A
version is *current* at a node if the state of the analysis before the node lets the part
hold one of its places. A use of the part uses the current versions; a write of the part
or of a part above it rebinds each version; at each node where a version is not current it
gets `rebound_at`, so an old value that a branch replaced does not carry its invalid state
to the join. The versions have the name of the part holders of the old lowering
(``value in `w.x` ``). Not closed: a place field reference into a boxed value moves with the
box and makes the destination point into the source local (154 `move_set`, and the
W0301 of the `n*_immov` probes): a relocation of place fields (ADR 0007), stage F20.

### 6.4 Templates

Each instruction has one template: the input relations of `spec/weft.dl` that it can emit
at its nodes. `factgen/templates.rs` has one function for each statement kind and each
terminator phase, and no other code emits node facts. The table is the output of the
test `print_table` of the sketch (`facts.rs`); the test `each_relation_has_a_source`
checks it against the input list that it reads from `spec/weft.dl` (74 relations with
`rest_linear`).

Statements (third column: what a cleanup path adds):

| Statement | Relations | On a cleanup path |
| --- | --- | --- |
| `Live` | cfg_edge, rebound_at, points_into (the `N` variables of an assignment target, 6.3) | |
| `Dead` | cfg_edge, scope_end | unwound_at (in place of scope_end) |
| `Assign` | cfg_edge, points_into, mutates_at, reads_at, rebound_at, uses, moved_at, scope_end (a drop pair), overwrites, empty_at, moved_part, rest_linear, writes_via, sim_run_at, ref_at, ref_in, unset_at (the place fields of a value built in place) | |
| `Drop` | cfg_edge, reads_at, rebound_at (a drop pair), uses | |
| `Consume` | cfg_edge, moved_at, moved_part, rest_linear (a part) | |
| `Uninit` | cfg_edge, unset_at | |
| `Bounds` | cfg_edge, reads_at, uses | |
| `Mention` | cfg_edge, uses, reads_at (its pointers and index locals, F9) | |
| `Print` | cfg_edge, reads_at, uses | |
| `UnwindValue` | cfg_edge, unwound_at, and the summary of `on abort` (mutates_at, reads_at, lends_mut, ...) | |
| `UnwindKont` | cfg_edge | |

Terminators:

| Terminator | Phase | Relations |
| --- | --- | --- |
| `Goto`, `Unreachable`, `UnwindExit` | Main | cfg_edge |
| `Switch` | Main | cfg_edge, reads_at, uses |
| `Return` | Main | cfg_edge, uses (of `_0`), ref_at, ref_in |
| `Call` | Main | the operands; the summary parts (points_into, mutates_at, reads_at, performs_at, uses, moved_at, moved_part, rest_linear, releases_at, may_abort, multi_at, spared_at, resumes_at, escapes_at, spawned_at, task_reads, task_writes, captures, mut_through, kept, spawns_in, opaque, call_mut, call_arg, lends_mut); handler, sim_root, sim_run_at (`sim.run`); arg_at, param_in, uniq_param, arg_aliased, fn_arg_effect, param_effect |
| `Call` | Ret | cfg_edge, points_into, rebound_at, moved_at (held arguments), empty_at; a second apply of a `Many` callback; joined_at (a task whose handle the callee joins only on the normal path, follow-up F19.3) |
| `Call` | FrameEnd | cfg_edge, scope_end (the callee frame `F(n)`); lends_mut (the writes of a task that ends at `Ret`, follow-up F19.3); uses (a clause that reads a reference into a place that a function value changes at `Ret`, before the clause runs) |
| any | (a node with an edge into `Main` of a call) | spawned_at of a task that the call starts while code of a local handler can run at `Main` (follow-up F19.4); from follow-up F19.5 only for a `multi` resume, or a call with no wait nodes |
| `Call` | Task (wait nodes, follow-up F19.5) | for each local handler whose clause runs while a task of the call can run, four nodes after the other task nodes: spawned_at and joined_at of the two tasks of `WaitTask`, task_writes (the changes of the tasks of the call; the changes of the clause), reads_at (what the clause accesses; what the tasks read) |
| `Call` | FrameEnd (of an abort to a local handler) | spawned_at of a task of a late run that can run while the callee aborts after the run (follow-up F19.5) |
| `Call` | FrameEnd (of an abort) | mutates_at of the late runs and of the tasks of the callee (hole hunt round 17, program 398) |
| `Call`, `Join`, `Fork`, `ScopeWait` | AbortValue | cfg_edge, points_into, rebound_at, empty_at (the `dest` of the `Handle`) |
| `Call`, `Perform`, `Handle` | Copy | cfg_edge, rebound_at, empty_at |
| `Perform` | Main | as `Call` `Main` without the `sim.run` facts |
| `Perform` | Ret, AbortValue | cfg_edge, points_into, rebound_at, empty_at |
| `Resume` | Main | as `Call` `Main` (the continuation summary) |
| `Resume` | Ret, AbortValue | cfg_edge, points_into, rebound_at, empty_at |
| `Resume` | FrameEnd | cfg_edge, scope_end (`R(n)`) |
| `Handle` | Main | cfg_edge, points_into, rebound_at (the capability), handler, footprint, clause_multi, body_multi, clause_performs |
| `Handle` | Exit | cfg_edge, uses (`_0` of the handled body), rebound_at, points_into, empty_at (`dest`) |
| `Handle` | Post | the post parts of the clauses (as `Call` `Main`), scope_end (`K(h)`) |
| `Handle` | Landing | cfg_edge, scope_end (`K(h)`) |
| `Scope` | Main | cfg_edge, rebound_at, points_into (the scope capability), performs_at or escapes_at (`Async`), may_abort |
| `Scope` | Exit | cfg_edge, uses (`_0` of the scope body), rebound_at, points_into, empty_at |
| `Scope` | FrameEnd | cfg_edge |
| `ScopeWait` | Main | cfg_edge, uses, joined_at, lends_mut, may_abort, spared_at, performs_at, escapes_at, rebound_at (orphans) |
| `Spawn` | Main | the operands; spawned_at, task_reads, task_writes, captures, mut_through, kept, spawns_in, opaque, call_mut, call_arg, performs_at, escapes_at; rebound_at, points_into (the handle); for a spawn statement rebound_at, empty_at (its `TaskResult` local) |
| `Spawn` | Task(1) (plan stage R0z Z9a: a task that runs a value more than once) | the second run of the task body (as `Call` `Ret`); moved_at (the task operand), spawned_at |
| `Call` | Task (the second start of a slot whose callee runs the value more than once in one task, plan stage R0z Z9a) | the second run of the value (as `Call` `Ret`), spawned_at |
| `Join` | Main | cfg_edge, uses, moved_at (the handle), joined_at, may_abort, spared_at, performs_at, escapes_at |
| `Join` | Ret | cfg_edge, rebound_at, points_into, empty_at, lends_mut |
| `Detach` | Main | cfg_edge, uses, moved_at; a drop pair for a linear result |
| `Fork` | Main | the operands; the task facts of each branch; may_abort, spared_at |
| `Fork` | Ret | cfg_edge, joined_at, lends_mut, rebound_at, points_into, empty_at |
| `Assert` | Main | cfg_edge, reads_at, uses, may_abort, spared_at |
| `IterNext` | Main | cfg_edge, reads_at (the elements and the length), uses, rebound_at, points_into, empty_at |

**The rules of the templates.** `n` is the node; `v(p)` are the variables of the move
paths that overlap `p` (`S` of the base, the `H` and `U` variables at, above or below
`p`); `refs(o)` are the places that the value of an operand holds (6.6).

*Operands.* Each operand `copy q` or `move q` at `n` emits: `uses(v, n)` for `v` in
`v(q)` and for the variables of each pointer local on `ptr(q)`; `reads_at(n, α(q))` and
`reads_at(n, a)` for each `a` in α of `ptr(q)` (a task that reads through a handle reads
the handle, O3-6); `reads_at(n, root(x))` if the base `x` is a source local (a use of a
variable reads it, OR8). A `move q` also emits `moved_at(S(l), n)` for the base `l`, and
for a part also `moved_part(α(q), n)` and `rest_linear(S(l), n)` (6.3). A `move` of an
upvar local moves the site local. A `copy` of the `Kept` field operand of a closure
aggregate emits `uses` and `reads_at` of the variable and no reference.

*Statements.*

- `Live(l)`: no fact but the edge, except for the temporary `t` that the value of an
  assignment starts with: `rebound_at(N, n)` and `points_into(N, α(b as v))` of each `N`
  variable of a variant step of the target (6.3).
- `Dead(l)`: on a normal path `scope_end(v, n)` for `S(l)`, for each `H` and `U`
  variable of `l`, and for `C(l)`. On a cleanup path `unwound_at` in place of
  `scope_end`. `Dead` of an upvar local or of the environment does not exist (V14).
- `Assign(p, rv)`: the operands of `rv`. `rv = Discriminant(q)` also gives
  `rebound_at(W, n)` and `points_into(W, α(q as v))` of each `W(q, v)` (6.3). The write
  of an assignment target, and the read `copy p` of a compound assignment, use the `N`
  variables of its value temporary. Then for the destination:
  - `p` is a whole local `l`: `rebound_at(S(l), n)` and `rebound_at` of each `H` and
    `U` variable of `l`; `points_into(S(l), A)` for `A` in `refs(rv)`; `empty_at(S(l), n)`
    if `rv` has no linear part; `mutates_at(n, root(l))` if `l` is a source local and the
    analysis says that `l` can hold a value before `n` (an overwrite writes the variable,
    W0405, and frees what the old value owns below an unstable step). The first value
    after `Live` or `Uninit` writes nothing: a `let` and a loop variable make a new
    variable (ADR 0006), so a task that keeps the old cell does not conflict with it.
  - `p` is a part of `l` (no `Deref`): `uses(S(l), n)`; `rebound_at(H(p), n)` and
    `points_into(H(p), A)`; `rebound_at(U(p), n)` for a place field; `mutates_at(n, α(p))`;
    `overwrites(S(l), n)` if the part can hold a live linear value.
  - `p` goes through `Deref` of `r`: `mutates_at(n, α(p))`; `uses` and `reads_at` of
    `ptr(p)`; `writes_via(n, S(r))` if the first `Deref` is of a whole local `r` of type
    `&X` with no reference in `X`, and each `mutates_at` of `n` is at or below a place of
    `r` (C6; as built F10a, the rule of the old lowering: the places can be more than one,
    or a wildcard place after a loop widens, because at run time `r` points to one place
    and the write changes it or a place below it); a
    store of a reference value into the held places of a local is a weak definition there
    (`points_into` with no `rebound_at`); a store into a `Param`, `Arg` or `Group` root
    goes into the `stores` part (6.7) and the W0204 store check (6.9); the `scope_end` of
    the drop pair of a `Drop` before it.
  - `rv = Ref(q)` into a place field of a `!Move` struct: `ref_at` and `ref_in` (W0605).
  - `rv` holds `Const::Fn(sim.run)`: `sim_run_at(n)` (RT17).
- `Drop(p)`: `uses` and `reads_at` of `ptr(p)`; `rebound_at` of a new drop-pair variable
  with the props of the old value (its `scope_end` is at the next node, the `Assign`).
  As built (plan stage F20): `mutates_at(n, α(p))` too (the IR engine clears the cell).
- As built (plan stage F20, follow-up F8.1): `Assign(place, Use(move t))` of a whole
  local `t`: the references of the value that point behind a `Box` of `t` point into the
  same places below `place` (the target of the `Box` does not move,
  `transfer::relocate_moved`). In a program with a place field, such an assignment of a
  local with a `Box` part has a node of `Phase::Overwrite` before `Main`: the
  `mutates_at` of the old value of the destination is there, so the relocated
  references bind valid at `Main`. A new value of a part rebinds the `H` and `U`
  variables below it, also behind a pointer of the old value.
- `Consume(p)`: `uses(S(l), n)` and `moved_at(S(l), n)`: the linear value is finished.
- `Uninit(p)`: `unset_at(U(p), n)`, or `unset_at(S(l), n)` for a whole local.
- `Bounds(q, i)`: `reads_at(n, α(q))` (the length and the buffer, OR5) and the operand.
- `Mention(q)`: `uses` of `v(q)` and of the pointer locals on `ptr(q)`; no read.
- `Print(ops)`: the operands; an operand that holds a reference reads through it
  (`reads_at` of its `refs`, and the `uses` of the owners of each place on the chain of
  references that holds a reference; as built F8c). A part of a `Concat` and an operand
  of a `Binary` read through their values in the same way.
- `UnwindValue(p, a)`: `unwound_at(v, n)` for `S(l)` and the variables below `p`. If `a`
  is `OnAbort(f)`: `apply` of the summary of `f` at `n` with its parameter mapped onto
  `α(p)` and `CapArgs::Root` (FD1, F3-1, F3-3, V119).
- `UnwindKont(k)`: the edge. The frames of the continuation unwind in the component
  where they live: the site component, through the cleanup copies of 6.5.

*Terminators.*

- `Switch`: its operand.
- `Return`: `uses(S(_0), n)` and of the `H` variables of `_0`. So a reference in `_0`
  into a local, a temporary or a by-value parameter that the frame end freed is
  `error(_0, Return)` (section 6.9: W0204 for a function or a closure); `ref_at(n, A)`
  for `A` in `refs(_0)` and `ref_in(n, D)` for each stated returned place, on a node
  with no edges.
- `Call`, `Perform`, `Resume` at `Main`: the operands; `call_arg(n, A, root)` for each
  place `A` that an argument reaches, also through stored references (R3RT3), with one
  root kind of `roots.rs` (`body/roots.rs` before plan stage R0i) for each; `call_mut(n, M, root)` for each place `M` of the
  applied `muts` part, with the root of the parameter that the summary names (a change
  that comes from a run of function argument `i` gets the root of argument `i`, so a
  closure argument does not conflict with itself, O3-7); `arg_at`, `param_in`, `uniq_param`,
  `arg_aliased`, `fn_arg_effect`, `param_effect` from the signature of the callee (also
  of an operation, R3RT7); the summary of each body that the callee can be (6.7);
  `spared_at(V, n)` (6.5); `may_abort(n)` if `n` keeps an abort edge; `multi_at(n)` if the
  summary, the operation or a clause can resume more than once. For `Resume` also
  `uses(S(k), n)`, `moved_at(S(k), n)` for a `once` continuation (W0501) and
  `resumes_at(n, cap(h))`. For a `Call` of a `once` closure value, `moved_at` of the
  callee (W0502).
- `Ret`: `rebound_at(v(dest), n)`, `points_into(v(dest), σ(Σ.ret))`, `empty_at`;
  `moved_at` of each argument that the callee holds (the `holds` part); a second `apply`
  of a callback that the callee runs `Many` times (OR3, V043, V106).
- `FrameEnd`: `scope_end(F(n), n)` for a call, `scope_end(R(n), n)` for a `Resume`.
- `AbortValue(h)`: `rebound_at(v(dest_h), n)` and `points_into(v(dest_h), A)` for `A` in
  the value of each clause of the operation that can end with no resume point, with σ of
  the node (a clause parameter maps onto the argument places, a clause-local place onto
  the root of `K(h)`); `dest_h` is the `dest` of the `Handle` of `h`.
- `Handle` `Main`: `handler(H, E)`; `footprint(cap(h), M)` for each place that the
  clauses change outside themselves (both parts, mapped at the performs of `h`);
  `clause_multi(cap(h))` if a clause can pass two resume points; `body_multi(cap(h))` if
  a node of the handled body has `multi_at`; `clause_performs(H, E')` for each effect that
  a clause performs through a capability outside `h` (F6); `rebound_at(S(cap), n)` and
  `points_into(S(cap), capability root)`; `rebound_at(K(h), n)`.
- `Handle` `Exit`: `uses(S(_0 of H), n)`; `rebound_at(v(dest), n)`; `points_into(v(dest),
  A)` for `A` in the places of `_0` of the handled body and in the values of the clauses
  of `h` with `ResumeResult` mapped to the places of `_0` (J3; the soundness judge, H8);
  `empty_at` only if all of them are empty (V073).
- `Handle` `Post`: `apply` of the post part of each clause of `h` (6.7), with σ of the
  performs that ran it; then `scope_end(K(h), n)`.
- `Handle` `PostValue` (issue #198; probes `tests/gate/probes/fixes/issue198/`): the
  `rebound_at` of `Exit` again, for each variable that is not linear. A clause that
  resumes gives the value of the `handle` at its end, after its code after `resume`. So a
  change at `Post` does not reach `dest`. The facts of the clause check that value at the
  end of the clause (the variable `clause value`, and the variable of `resume`). Without
  a clause run, `Post` changes nothing. If the handled body does not end (no `Exit`) but
  a clause ends the `handle` while other clauses wait, the node binds `dest` to the value
  of the clauses (`landed_value`).
- `Handle` `Landing`: `scope_end(K(h), n)`. If clauses can wait at their `resume` when
  another run of a clause ends the `handle`, `Landing` has an edge to `Post` too: the code
  after `resume` of the waiting clauses runs then (`nodes::pending_edge`).
- `Scope` `Main`: `rebound_at` and `points_into` of the scope capability (RR4, V134);
  `performs_at` or `escapes_at` of `Async`; `may_abort`.
- `Scope` `Exit`: `uses` of `_0` of the scope body, and its value into `dest`.
- `ScopeWait`: `joined_at(T, n)` for each task of the scope; `lends_mut(n, M)` for each
  place `M` that such a task writes (the end of a task, ADR 0006), except the writes of an
  inner task that is still active (S130); `may_abort`; `rebound_at` of the orphan
  `TaskResult` locals.
- `Spawn`: `spawned_at(T, n)`; the task facts from the summary of the task body with its
  environment (`task_reads`, `task_writes`; `captures(T, v)` for each captured variable;
  `mut_through(T, v)` if the task writes through `v`; `kept(T, root(x))` for each `Kept`
  capture; `spawns_in(T, U)`; `opaque(T)` if the task runs a value that the analysis does
  not know or a callee with `pins`); the task also reads and writes the places of each
  later value of a `ByRef` capture (`finish_task_values` of today); `rebound_at` and
  `points_into` of the handle (its task set is `{T}`). A spawn statement (`dest: None`)
  gives its `TaskResult` local `rebound_at` and `empty_at` instead (I3-8, 5.29).
- `Join` `Main`: `moved_at` of the handle; `joined_at(T, n)` for each `T` of the must-set
  of the handle (6.6); `may_abort`. `Ret`: the result; `lends_mut` of the writes of the
  task.
- `Detach`: `moved_at` of the handle; a drop pair for a linear result (ADR 0007).
- `Fork`: `spawned_at` and the task facts of each branch; `may_abort`. `Ret`: `joined_at`
  of each branch, `lends_mut`, the result (a tuple, also of units, IP6).
- `Assert`: its operand; `may_abort(n)`; `spared_at`.
- `IterNext`: `uses` of the iterator; `reads_at` of the elements and of the length;
  `rebound_at` and `points_into` of the element.

`may_abort(n)` holds at each node whose abort edge the fact generator keeps: a perform
(each effect can abort, ADR 0005), a call or a resume whose summary can abort, `Join`,
`ScopeWait`, `Fork`, `Assert`, `Scope` (it performs `Async`).

As built (plan stage F18, `factgen/templates.rs`, `analysis/tasks.rs`; group E is a
preview until F19): the writes of a task that ends become `lends_mut` at `Join` `Ret`
and at the node after `ScopeWait` (at `ScopeWait` itself the task is still active).
`ScopeWait` of a scope with no spawn cannot abort, and its node has the span of the
scope body. The end of a `TaskResult` local has the span of its spawn. A `join` or a
`detach` of a handle in a parameter (or, in the instantiated facts, a capture) changes
its place (`mutates_at`, C5 of the fact oracle). A spawn as the tail of a scope body
gives a handle of an ended task: with a result that cannot be linear, the value is
not linear. A discarded temporary that a spawn gives a handle to drops only the
result. The spawn performs `Async`.

As built (plan stage F19): `Fork` has the nodes `Main`, a `Task(i)` node for each
branch, a `Task` node where the branches end (`joined_at`), and `Ret` (the tuple of
the results, IP6). Branch `i` starts at its node with the facts of a spawn
(`templates::task_start`): a later branch runs at the same time as the earlier ones
(W0405), and each branch is a `fork_task` (W0401, W0403). The abort edge of `Main` has
no task that runs. A call of a callee whose part `runs` runs a value as a task has four
`Task` nodes for each such run between `Main` and `Ret`: the start of a task of the
call (the values of the argument apply there), a second start if two tasks of the
value can run at the same time, a node that changes and reads the places of the values
that the callee runs at the same time and the places that the callee itself changes
and reads while the task runs (`TaskHow`, 6.7), and the end. A spawn in a closure body
or a clause on a scope of the maker starts its task at the node that runs the closure
(part `tasks`) or the part of the clause with the spawn; the scope ends it. A task
whose run applies a `multi` summary has no `multi_at` (O3-10). A task that performs
through a handler of this task is W0314 (6.9).

As built (follow-up F19.3, the review of group E): a call of a callee or a closure
whose part `joins` holds a handle ends its task at `Main` only if the part
`abort_joins` (6.7) holds the handle too: the callee joins it on each path where an
abort leaves it. Else the callee can abort before its `join` (a failure, a clause that
does not resume, a failed scope of the callee), and the abort edge of `Main` must keep
the task running: a handler of the caller can stop the abort, and the code after the
`handle` then runs while the task runs (E-1). The call then has `joined_at(T, Ret)`,
and the writes of the task are `lends_mut` at the normal `FrameEnd`
(`templates::call_joins`). The abort edge of a terminator loses the task sites of the
handles that it takes, unless the callee joins them on each path of an abort
(`transfer::lose_given`): a later `join` of a handle of the same site does not end such
a task. A run at `Ret` of a closure that a callee runs (a late run) starts the tasks of
the part `tasks` at `Main` too only if a linear value with no `on abort` moves into the
call there (W0602, corpus 163) or another run or task node of the call can run while
the task runs (E-2): else the task conflicted with its own run node, whose summary has
the writes of the task.

As built (follow-up F19.4, the second review of group E): the code of a local handler
that a call runs (a clause of an operation that the callee performs, the `Fail` clause of
an abort of the callee, the code after the call again for a `multi` resume:
`CallNodes::local_code`) is at the `Main` node of the call, and a task is active only
after the node that starts it. So a task that a late run starts, and that can still run
when such code runs, starts on each edge into `Main` too (`templates::preds`), and at
`Main` (R2-1). That is the case when the callee can perform or abort after the run (the
new field `Run::then` of the part `runs`: a node after a run node has `may_abort`,
`performs_at`, or `escapes_at` of an effect other than `Async`; `factgen::then_runs`), or
when the value itself can (its summary performs or aborts). A callee that performs only
before the run (`note(); g()`) keeps the start at `Ret`. A task of a value that a callee
runs as a task (its `Task` start node) starts on the edges into `Main` too when the call
runs code of a local handler. A clause that ends the callee with no `resume` starts from
the state after the call with the task sites of the handles that the call takes lost,
unless the callee joins them on each path of an abort (`clause::call_clauses`,
`transfer::given_tasks`; R2-2): a later `join` of a handle of the same site does not end
the task of the turn that failed.

As built (follow-up F19.5, issue #50: R3-1 and R3-2 of the third review of group E;
issue #51: R3-3 and R3-4). The rule of F19.4 saw only a handler of the same component.
A task of a callee (or a task that a closure starts in a scope of the callee) can run
while the callee waits at an operation that a handler of a caller handles, and the
clause of that handler then runs at the same time as the task. The summary part
`waits` (6.7) gives, for each effect, the interface places that such tasks change and
read: at each node of the body that sends the effect past the function (`escapes_at`,
not `Async`), the tasks that are active there and do not end there, the tasks that a
late run of the node starts when the callee can wait after the run (`Run::then`) or the
value itself can, the tasks of a value that the callee runs as a task, and σ of the part
`waits` of each summary that the node applies (`tasks::waits_of`,
`templates::waits_at`). A call that runs a clause of a local handler of the effect gets
four `Task` nodes for the handler after its other task nodes
(`Frames::wait_handlers`), and two tasks (`templates::WaitTask`): the first one starts
at the first node, ends at the second one, and changes the places of `waits` and of the
tasks of the late runs of the call; the second node reads each place that the code of
the clause accesses at `Main` (`handlers::project`). The second task starts at the third
node, ends at the fourth one, and changes what the code of the clause changes; the
fourth node reads what the tasks read. So the clause conflicts with these tasks
(W0405), but the parts of the call itself at `Main` do not: a task of a late run no
longer starts on the edges into `Main` for a clause (R3-3, R3-4). For an abort of the
callee to a local handler, such a task starts at the `FrameEnd` node of the abort
(`Em::abort_starts`), so the code after the `handle` sees it. The start on the edges
into `Main` stays for a `multi` resume. A value that the call runs itself (not a callee)
orders its own operations and spawns: its body in the component, or its part `waits`.

As built (plan stage R0e: tasks in closure bodies, and a spawn that does not name its
scope):

- A scope body or a `fork` in a closure body. The scope body splices into the closure
  body, as a handled body does (R0d, 6.5): `handlers::spliceable` accepts a closure body
  as the root of a splice. The facts of the summary of the closure (`closure_summary`)
  have a task for each task that starts and ends in a run of the closure: a spawn on a
  scope whose scope body is a body of the closure (`handlers::owned_site`), and a branch
  of a `fork` there (`decls::tasks_where`). These tasks give the part `runs` of the
  summary (`summarize::apply_hows`: a value of the interface that runs as a task, `twice`,
  `thread`, `with`, as for a function body) and its pins (`task_pins` with the code of a
  caller left out). They are not in the part `tasks`: the part has only the tasks of a
  scope of the maker. A closure value whose summary runs a value of its interface as a
  task stayed with the old pipeline at a call of the value (`VALUE_TASKS`); from
  stage R0f the value of the argument applies at the task nodes of the call.
- A value that a value of a callee runs as a task (a closure with such a scope that a
  callee, `sim.run` or `with_timeout` runs, and that spawns a value of its maker; also a
  closure that calls a callee that runs a value of the closure as a task) has no task
  nodes at the call. Before R0e the call dropped such a run: the caller missed W0314
  (`fixes/r0e/a13c_callee_bg_param.wf`, a hole of R0d that the old pipeline catches).
  R0e applied it as plain code, but a plain run loses the second run of a `once` value
  (W0502, B2 of the review of R0e: `fixes/r0e/rv1_b2_*`). As built (stage R0e fix 2): the
  program is not in scope (`transfer::apply_runs` at depth > 0 for a run as a task with
  function values, "a function value that a function value of a callee runs as a
  task"; a run with no function value, as a capture that holds none, stays). A run of the callee itself as a task
  applies at its task nodes (`task_run`).
- A `once` value that a callee runs as a task more than once (two tasks at the same
  time, `TaskHow::twice`, or one after the other, `Run::many` of a callee with a body):
  the first task node moves the argument and the second one uses it (W0502; O2 of the
  review of R0e, `fixes/r0e/rv1_o2_*`). A foreign run (the worst way of code of a
  caller) is not a second run by its `many` alone.
- A `once` value that a callee gives to code of a caller, a function value of its
  interface (stage R0e fix 3, H19: `fn run2(g: fn(fn()), f: fn()) { g(f); g(f) }` with
  `run2(|x| x(), || take(v))`, a hole since C3 that the old pipeline catches). The run
  of `f` is the worst way of the code of `g` (`task`, `TaskHow::foreign`), and its
  `many` is true for each such value, so the rule above did not count it, and the run
  of `g` at the caller does not know that its argument is `f`. The new fields
  `Run::via_only` and `Run::via` of the part `runs` (6.7) say that the body only gives
  the value to code of a caller, and to which values of the interface and arguments
  (`transfer::apply_value`, the code that gets the values that the arguments reach;
  `Via::again` for two blocks or a loop, `Via::result` for code that is a result of the
  value). A call that knows each value of such code
  (`transfer::via_twice`) counts how many times their summaries run the argument
  (`arg_runs`: a run that is `many`, two tasks, the worst way, `after`, or a value that
  the summary gives back or puts into a place counts two), added over the entries of
  `via`; with an unknown value the count is two (the worst way). Two runs or more:
  the task nodes move the argument and use it again (`Applied::via_twice`, W0502). So
  `g(f)` with a `g` that runs its argument one time, or not at all, stays clean
  (`h19_once_ok.wf`, `h19_g_ignores_ok.wf`); a value that the given value runs in turn
  (`g(|| f())`) has no `via` (the worst way: `h19_nested_ok.wf` is rejected, as in the
  old pipeline).
- A scope body in a clause (stage R0e fix 2, B1 of the review of R0e): its code and its
  spawns run at the nodes that run the clause, as the code of a handled body in the
  clause (`handlers::clause_nodes`: the scope body maps to the block of its `scope`).
  Before, `project` did not map the nodes of such a scope body: a write there (a hole
  since C3, `fixes/r0e/rv1_cs2_*`) and a spawn on an outer scope (`rv1_b1_*`) did not
  reach the node that runs the clause. As built (stage R0e fix 4, R2-B1 of the second
  review): a task does not start at that node only if it starts and ends in the run of
  the clause: a spawn on a scope whose scope body is in the clause, or a branch of a
  `fork` there (`handlers::owned_by_clause`), or a task of an outer scope that the
  clause joins on each path before a `resume` or the end of the clause
  (`handlers::joined_in_clause`). Fix 2 skipped the start when any `joined_at` of the
  task was in the clause, so a join on one path and a detach on the other lost the race
  (`fixes/r0e/rv2_b*`).
- `Run::during` and `TaskHow` (stage R0e fix 4, older holes of the second review). A
  run of a value of the interface in a clause of a local handler runs at the nodes that
  run the clause (`handlers::clause_run_at`: the perform for the part before the first
  resume point, `Post` for the part after it), with the places that the clause inherits
  from its callees (`emit_clause` gives back its `run_at` and `run_during`), in the
  summary of a function body and of a closure body (`rv2_a15`, `rv2_a35`). A task of the
  body that runs at the same time as the task of a value of the interface gives its
  changes and reads to `TaskHow::writes` and `reads` (`tasks::task_hows`; `rv2_a31`).
- The `with` of a task of a call slot (plan stage R0z Z9c-A, C1). The window of a task
  of a slot (6.7) has the task nodes of the slot only: a value of the interface that the
  callee runs with the task runs at `Ret`, or at the task nodes of another slot, so it
  was not in the window. The summary of the body then said that the value of the slot
  runs with no other value, and a caller of the body lost the race (`fixes/r0z9c/a01`,
  `a04`, `a10`: HOLE on main). Now `tasks::task_hows` has an input of rows (task,
  value) for each value of the interface that runs with a task outside its window, and
  `tasks::add_with` adds each row to the `with` of the how of the task (`twice` for a row
  of the value itself), with the verified union `weft_verified::tasks::compose` (proof
  P1). The rows come from two places. (1) `templates::call_tasks`: for each `j` of the
  `with` of the slot (`TaskHow::with` of the callee), the values of the interface that
  the values of argument `j` run (`templates::iface_values`: the app of the value, by
  `Applied::callee_param`, and each parameter of the callee whose runs reach it,
  `Applied::reach`, also a run that the node does not apply again, as `both2(h, h)`).
  (2) `tasks::clause_with`, after the clauses: a run of a value of the interface in a
  clause of a local handler in the window of a task (`handlers::clause_perform_run_at`):
  before the first resume point, at a perform of the operation of the clause; after it,
  at the `Post` node of the `handle`, only if the handled body performs the operation
  of the clause (the facts give a `Post` run for each clause of the handler; review
  round 3 of Z9c-A, B3: `d01` to `d27`). The rows are
  exact relative to the summary of the callee: a callee that runs the values on
  exclusive paths or in sequence has no `with` (`b01` to `b08`). A row of a capture for a
  parameter (or the other way) does not count: `with` has one kind. No row gives the
  other value a `with`. The summary has no new part. Not covered: a clause that runs at a
  call. The facts give a run at a call for each clause of the handler whose effect the
  callee can perform, with no regard to the operation, and the part `waits` of the callee
  names an effect, not the task or the operation. Two first forms that used these runs
  gave false positives (review rounds 1 and 2 of Z9c-A, B1 and B2: the clause runs at a
  call while a task of a call slot runs, `c01`, `c09`, `c14`, `c24`, `c27`; the clause
  runs at a call in the window of a task of the body for another operation, `c39`,
  `c43`). So `a10`, `a15`, `z9carev2/p/p01_bad`, `p24_bad` and `z9carev3/p/q03_bad` (the
  operation of the clause through a call) stay holes (HOLE on main too); the exact form
  needs the waits of each task of the callee by operation.
- A closure can also wait for a handler of its maker (`Handlers::cap_performs`). A value that
  the callee runs late performs at the `Ret` node of the call. So the part `waits` has these
  effects, and it counts the rows of each node of the call (`waits_of_calls`, program 399).
- A clause of a handler in a closure body that spawns on a scope of the maker (O1 of
  the review of R0e, since R0d): the task is in the part `tasks` of the closure
  (`emit_clause` gives its spawn sites to `closure_summary`), so the node that runs the
  closure starts it (`fixes/r0e/rv1_o1_*`).
- A spawn in a scope body or a handled body inside a closure body or a clause, on a scope
  of the maker, starts its task at the node that runs the closure, as a spawn in the
  closure body itself (`handlers::frame_of_closure_or_clause`).
- The summary of a closure has the pins of its callees (as the summary of a function
  body). A task whose closure has a spawn or a `fork` in its bodies starts these tasks
  (`spawns_in`, `templates::inner_tasks`). The tasks of a component are in the order of
  the source (the start of the task expression, as the old lowering): a spawn inside the
  task of another spawn has a lower site id.
- A spawn that does not name its scope (`SpawnDecl::scope` is `None`: a copy of the
  scope capability, a capability in a tuple or an `Option`, a capability through a
  closure capture). In a program with such a spawn (`tasks::unowned`), the value of each
  scope capability local points into the root of the local (`tasks::scope_cap_value`).
  So a copy of the capability is invalid after the end of the scope body (W0301, as a
  closure that captures the capability, RR4), and the analysis finds the scope of the
  spawn from the references of its scope operand (`Handlers::site_scopes`,
  `tasks::SiteScope`). The spawn needs exactly one scope and no other value; else the
  program is not in scope (`templates::UNOWNED_SCOPE`: two scopes, a reference through a
  reference, a capability that a generic callee gives back). From plan stage R0j an
  operand that can be the capability of more than one scope, and of no other value,
  ends its task at the outer scope (`SiteScope::end`): each such scope is live at the
  spawn, so the scopes are nested in one unit and the outer one ends last. The facts
  then have a task that runs a longer time, which is sound. The other forms are pending
  (the rule of stage R0g, below). In the facts of a closure
  in the terms of its interface, the scope can be a scope of the maker (no reference into
  a scope capability of the closure, and the spawn is not in a scope body of the
  closure): then the task is in the part `tasks`. `ScopeWait` and the cleanup chain of
  the scope end the task (`templates::site_in_scope`); for a spawn in a closure body that
  the component emits after the scope, `unowned_joins` adds these ends when the facts of
  the component are whole. Each `ScopeWait` of such a program can abort. A spawn
  statement of this kind has no `TaskResult` local: its result goes away at the end of
  the scope. A drop pair at the terminator (`vars.rs`, as for `detach`) gives W0601 for a
  linear result (the old pipeline misses this: `fixes/r0e/u04_linear_result.wf`).

As built (stage R0e fix, OR7: a task of a callee and a function value that the callee
runs). The alias check of a call (W0312) compares the places of the arguments. A closure
that captures a local of the caller by reference gives the call only the place of its
environment, not the local: the run of the value at the call (part `runs`) checks what
the value accesses, in the order of the code of the callee. That order does not hold
when a task of the callee runs while the callee runs the value: before the fix the
caller missed the race (`fixes/r0e/or7_local_ref.wf`; the old pipeline gives W0312, and a
reference parameter that the closure captures gave W0312 in the `ir` pipeline too). The
new field `Run::during` of the part `runs` (6.7) has the interface places that the tasks
of the body change and read while the body runs the value as plain code: the tasks that
are active at a node of `run_at` (`tasks::run_during`, computed when the facts of the
component are whole; the two tasks of a `WaitTask` do not count), and σ of the part
`during` of each callee that runs the value (`Applied::during_writes`,
`Applied::during_reads`, `Em::run_during`). A call that applies a value that the body
knows (`templates::during_check`): if a task changes a place, each place that the value
accesses (but the places that the callee gives to the run) is a `call_arg` of the call
with the root of the function value argument (`roots::fn_arg`); if a task reads a place,
each place that the value changes is a `call_mut` with that root. So a change of the
callee that overlaps a place of the value is W0312 at the call, as in the old pipeline.
A clause of a local handler of an effect that the value performs runs while the tasks
run too: the call gives their places to the tasks of `wait_tasks` (as the part `waits`
does, W0405). A task that ends before the run, or a run with no task, stays clean
(`or7_local_ref_ok.wf`, `or7_seq_ok.wf`). Precision losses: a call where a task runs
during the run compares each place of the value with each change of the callee, also a
change before the task starts; a closure of the callee that spawns on a scope of the
callee and joins the task before it runs the value (`or7_maker_scope_ok.wf`): the
summary of the closure does not order the spawn, the join and the run.

As built (hole hunt round 13, separate places of a body that are one place at a caller).
The facts of a body see two places of its interface as separate: a parameter and a
capture of a closure (`f(&v)`, where `f` captures `v`), or two parameters. A caller can
give them one place. The check of the arguments of a call (`call_mut`, `call_arg`) finds
that for the two arguments of one call only. Two parts carry the other cases to the
caller, and both give W0312 at the node that has the two places:

- `Summary::self_kept` of a closure has pairs of a change and another place
  (`summary::Clash`): a change and a live reference (`Ref`, stage ALIASRUN), a place of a
  task and a place of code that runs at the same time (`Task`, the premises of
  `task_conflict`), and two arguments of one call in the body (`Call`, the premises of
  `alias_conflict`). A node that runs a closure in another closure gives its pairs, in the
  places of the body, to the summary of that body (`Handlers::inner_kept`).
- `Sigma::twins` of a run that a callee does has the places that the callee gives to two
  positions of the run (`Run::by_arg`) from two parts of its interface, if they overlap at
  the caller. A value that changes one of them gets the pair. A value of a type parameter
  (`fn in_turn<A, B>(f: fn(A), g: fn(B), x: A, y: B) { f(x); g(y) }`) has no place in the
  summary, so each such argument counts as a place that the callee gives to the run or
  keeps across it. The two places of `f(x, x)` are the check of the callee.
- The places that a task of the callee reads while it does the run (`Run::during`) count for
  `Sigma::twins` too.
- The summary of a function has `self_kept` for one kind of pair (`summarize::group_pairs`): a
  place of a parameter and a place in an `rc` group. A caller can give a reference into an
  object and a handle of the same object (`f(&w.v, w)`), and the handle has no `call_arg` for
  the parts of its object. The summary of a closure has such a pair with a parameter or a
  capture. Two parameters of a function are the check of the arguments of its call.

As built (hole hunt round 15, a function value that a clause runs after its `resume`).

- A parameter of a clause that has a function value (`f: fn()`, `Option<fn()>`, a struct with
  such a field) has no `Param` root. At the clause entry it points into the places of the
  environments of the function values that the performs give (`points_into`). So a run of it
  after the `resume` is W0301 if a captured local is gone: the `resume` frees the places of the
  handled body.
- If the clause can wait at a `multi` operation of a handler of a caller, the `Post` nodes have
  edges from the nodes of the site. There, each node that runs the clause gives such a parameter
  a new value (`rebound_at`, `fn_params_bind`): a change in the site before the node does not
  count at the `Post` node.
- A `resume` of a `multi` operation runs a copy of the frames of the handled body. So the
  places in these frames, and in a callee frame, are not places of the parameter
  (`in_copied_frames`).

As built (hole hunt round 16, a closure that outlives the locals that it reads).

- A place of the summary of a closure can be in the cell of a captured local (`Role::Cell`), as
  it can be in a local. If the closure ends the local, the place is in its frame
  (`IRoot::Frame`): `|| { let u = [1]; g = || print(u[0]) }` puts a place that is gone into `g`.
- A callee can give a run of its function parameter a function value of its own
  (`f(|| print(u[0]))`). If the run stores the value (`put_fns`), the value is unknown to the
  caller (`FnVal::Unknown`), but its environment points into the places that the callee gives
  to the run, also into places of the frame of the callee (`opaque_env`). A weak store of a
  function value by a closure (`l.push(h)`) gives these places too.
- A callee runs a function argument itself, not the function values that its environment holds
  (`run_fns`): `hold(|h| l.push(h))` does not run what the list `l` holds.
- A function value that a clause puts into a place of its maker can hold a parameter or a local
  of the clause (`fn keep(k) { g = || k() }`). The part `made` has the states of the clauses.
- A closure that puts only known closures with no linear value into a list or a struct
  (`l[0] = || print(2)`) does not make it linear (`known_fn_slot`).

As built (hole hunt round 14, one value with two references into one place).

- A body has one root for all references of a parameter (`Param` of a by-value parameter,
  `Held` behind a reference parameter). So it does not see that a change through one of them
  can end the other one (`fn f(a: (&Vec<u64>, &u64)) { a.0.clear(); print(a.1) }`). If the type
  can hold two references (`apply::many_refs`), the part `self_kept` has the pair of the change
  and the root, and the caller checks it with the places of its argument: `f((&v, &v[0]))` is
  W0312. The same for one capture of a closure (`one_value_pairs`).
- The references behind a parameter or behind a captured reference are in no variable. Each
  node that uses a place of their root is a use (`kept_by_reads`, `param_reads`): a read, a
  change or a move. A node that reads such a reference out of the value that holds it has a
  copy of it, so it is a use too (`copies_from`, hole hunt round 62).
- `Sigma::twins` compares a value of two type parameters with itself
  (`fn f<A, B>(g: fn(A, B), t: (A, B))`). The place itself counts only if two parts of the
  argument can point into it (`Sigma::twice`).
- α of a place through a reference in an `rc` object (`p.0.items` with `p: Rc<(&Node, u64)>`)
  has the places that the value of the handle knows too, as the value of `p.0` has
  (`transfer::handles_held`). Before, a change there changed only the group.

As built (plan stage R0f: task runs, a value of a caller that a callee runs as a task):

- A foreign function and code of a caller run a function value in the worst way
  (`TaskHow::foreign`). Before R0f a value that can race (`transfer::task_unsafe`: it
  changes or lends a place, puts a reference, or has a `ByRef`, nonportable, capability
  or continuation capture) made the program fall back ("that code of a caller can run on
  another thread", C1). Now it applies at the task nodes of the call as each other value
  (`templates::call_tasks`). The worst way: a foreign function (an `extern fn`) runs each
  value on another thread (`thread`: W0401, W0403), two tasks at one time (`twice`:
  W0405, W0502), at the same time as its other values, while it changes and reads each
  place that it gets (`sig::foreign_fn_parts`, `TaskHow::no_body`), reads what each value
  gives back and gives it to each value (`Run::ret_read`, `Run::from`, hole hunt round 56),
  and changes it if the row has `mut(f)` for the parameter `f` of the value
  (`Run::ret_changed`); a function of the
  prelude (`http.serve`) runs it so, but not on another thread (the runtime pins its
  tasks, as the old lowering). Code of a caller (a run as a task with no task of the body,
  `summarize::apply_hows`) runs it on another thread, at the same time as the other values
  of the interface. Two tasks of one value of code of a caller and the changes of the code
  itself are not in the worst way: a value that changes a place is W0403 there, and two
  readers do not race (a value that a callee gives to itself through code of a
  caller, `Core_S2/probes/crash/c08.wf`, stays clean).
- A run node that knows the code of a caller uses it. A value that the callee only gives
  to code of a caller (`Run::via_only`, `Run::via`, stage R0e fix 3) runs as plain code,
  as many times as that code runs it (`transfer::via_plain`, `via_twice`), when the node
  knows each value of the code and no one of them runs the argument as a task, gives it
  back, puts it into a place, starts a task of a scope of its maker, or runs it while a
  task of its own runs (`Run::during`). The plain run gets the places of the tasks of the
  callee that run while it runs the code (`Run::during` of the run of the code: W0312,
  `fixes/r0f/c16_cc_during_plain.wf`). Else the run stays a task, two tasks at one time if
  a value of the code runs the argument so (`transfer::via_code_twice`). So
  `mid(|x| x(), f)` with `fn mid(g: fn(fn()), f: fn()) { g(f) }` is clean, and a `g` that
  spawns `x` two times is W0405.
- A recursive callee can give a value to the code of the same value: `fn y(f: fn(fn()))
  { f(|| y(f)) }`. The body runs `f` itself too, so the run is not `via_only`, but each
  task of it comes from the code of `f` (`Run::self_via`, issue #165; a task of a callee
  slot keeps it only for the value of the slot itself). A run node that knows each value
  of `f`, where no value runs a parameter as a task, runs it while a task of its own
  runs, gives back or keeps a function value, or starts a task, runs `f` as plain code
  (`transfer::self_plain`). Its count is the count of its own run nodes and of that code
  (`Run::direct_seq`, `transfer::via_total`). So `y(2, |g| g())` in a handled body of a
  local `Async` handler is no task and has no W0314 (rule C).
- A run as a task at depth > 0 of a value that the run node does not know (`Unknown`, a
  parameter of a value of a callee) is no fallback (E7 of R0e fix 2 stays for a known
  value): the callee gives that value to code of a caller, so its own run of the value is
  the worst way at the task nodes of the call. The run is a task in the part `runs` of the
  body (`RunOf::task`), not a `task_run` of an index of another summary. As built (stage
  R0f fix, B1 of the review of R0f): E7 stays also for an `Unknown` value whose task runs
  while the value changes places or runs other values (`TaskHow::writes`, `with`): the
  worst way of the callee has no changes of the code of the caller
  (`outer(g) { g(|| print(c.k), &c) }` with a `g` that spawns the reader and writes
  `d.k`). And code of a caller that gets a place in an argument with no function value
  makes each value of the arguments a task of the call also when a value of the body
  only reads a place (`transfer::local_reads`), with these places as the changes of the
  code (`TaskOf::writes`): W0405 in the body that gives the reader
  (`fixes/r0f/rv1_c15_unknown_extern_value.wf`, an older hole of the `ir` pipeline at
  depth 0). A place that only the environment of a value reaches is no such place.
- A call of a function value has task nodes (stage R0f): four for each argument that can
  hold a function value (`frames::value_task_args`), as a call of an item has for each
  entry of `runs` that runs as a task. A value of the callee that runs a value of an
  argument as a task (`Applied::task_run` with `Applied::callee_param`, and how:
  `Applied::task_how`) applies at the nodes of the slot of that argument
  (`templates::value_slots`); a call with no such value has no task nodes in its facts
  (`Em::task_nodes` is empty), so the facts of a call with no task do not change. Before
  R0f such a call fell back (`VALUE_TASKS`, C7). The same nodes take a value that code of
  a caller (a function value that the body does not know, `transfer::apply_value` with
  `Given::Args`) gets and that can race: each value of the arguments of that call runs
  there in the worst way (C1 of an unknown callee: `unknown_rc` of corpus 194, W0401).
- The capture slots of a call (plan stage R0z Z9c-B, S1 and part 1). A closure can run
  one of its captures as a task that ends before the closure returns: a spawn on a scope
  of the closure body, or a slot of a callee of it (`let f = || scope { s =>
  s.spawn(g) }; f()`). No argument of the call gives that value, so before Z9c-B such a
  call was pending (`VALUE_TASKS`). Now the analysis notes a late slot at the call for
  each such capture (`transfer::capture_slots`, `transfer::SlotKey`,
  `Handlers::late_slots`), and the fact generator makes four more task nodes for it
  after the last run of the analysis (`NodeTable::late_slot_nodes`: kind `call task
  late`, after the task nodes of the argument slots and of the wait handlers, on the edge
  into `Ret`). `templates::capture_slots` joins how the closure runs the capture
  (`Applied::callee_capture`, `Applied::task_how`), and `call_tasks` does the rest, as
  for an argument slot: the start, the second start (`twice`), the code that runs with
  the task (`with` of other captures, the plain places of their runs: change C5 of the
  design review, and `TaskHow::writes`, `reads`), the end, W0314, the starts of
  `local_code` and of F19.5. The rows of C1 of Z9c-A for the other captures
  (`Applied::cap_reach`) are in the code, but R-VIFACE (below) keeps each call with a
  value of the interface out of the capture slots. The apps of the
  slot keep their `Ret` parts (change C3). A `once` value of the capture moves at
  `Main` (the run of the closure, `Applied::once`), and the second start of a value
  that runs more than once uses it (W0502); no program in scope reaches that path
  today, as a `once` capture that the closure runs is a `ByMove` capture (R-VMOVE). No fact relation is new. Refusals (the call
  keeps `VALUE_TASKS`): more than one value of the callee runs a capture as a task, or a
  closure that a callee made does (R-VMULTI); the call runs a value of an argument too,
  or has argument slot nodes (R-VARG: `with` has one kind, and the late slot comes
  directly after `Main`); a clause of a local handler can run at the call or at a call
  node of the closure body (R-VCLAUSE: the window rule of Z9c-A does not see a clause run
  at a call, `z9cdrev/p/w02`, `fixes/r0z9cb/b15`); an app of the call is a value of the
  interface of the body, or a run of a capture reaches one (R-VIFACE: only known values
  get a capture slot); a run of the call stores a reference or a function value into a
  place of the caller, or gives a capture a new value that can hold one (R-VSTORE: the
  facts apply the store at `Ret`, after the late slot nodes, issue #104; `b28` to `b36`);
  an argument of the call does not have a ref-free type
  (R-VREF, `transfer::ref_free`, a whitelist: plain data, tuples, arrays, structs and enums
  of plain data, `Vec`, `Box`, `String` of plain data, and function types of plain
  data). Capture slots of values of the interface are left for a later stage: they need
  the alias rule W0312 for the writes of a slot task while a reference into the place is
  live, an old gap of the argument slots too (issue #78; review rounds 1 to 3 of Z9c-B
  found lost faults with a reference parameter, a type parameter, a getter and an `rc`
  handle, `b13` to `b27`); a `ByMove` capture (R-VMOVE); a task of a scope of a maker (R-VMAKER,
  change C6); code of a caller that runs the value more than once, or with
  `Run::task_seq` (R-VCODE, issue #101); a value of the capture that the analysis does
  not know, with more than one run (R-VONCE). A capture that a value of a callee runs as
  a task at depth one or more is part 2 or 3 (below).
- The nested slots of a call (plan stage R0z Z9c-C, part 2, F18). A callee of a function
  body B (an item with a body, `sim.run` or `with_timeout`) runs a closure g of B as plain
  code, and g spawns a parameter h of B in a scope of g (`fn param_in_sim(f: fn()) {
  sim.run(seed: 1) { scope { s => s.spawn(f) } } }`). The task of h ends before g
  returns, so it ends before the call returns. Before Z9c-C the run node had no task
  nodes for it, and the program was pending (`NESTED_TASK_RUN`), or `main` stopped with
  `TASK_RUN` (the summary of B had the worst way). Now `transfer::apply_runs` at depth 1
  asks for a nested slot (`transfer::nested_how`, `SlotKey::Nested`, `Applied::nested`),
  `transfer::nested_slots` notes it at the call (`Handlers::late_slots`, the late slot
  nodes of S1), and `templates::nested_slots` and `call_tasks` put the run of h at the
  four late nodes. The how of the slot is the how of the task in g
  (`weft_verified::tasks::compose`, proof P1, with the empty `Run::during` of the callee:
  a callee with tasks while it runs g is refused). The run of h
  then is a task of B (`Em::task_runs`), and `tasks::task_hows` gives the summary of B
  the how of the window of the slot, not the worst way. A caller of B applies the run
  at its item slot (R0f): W0314, W0301 of a reference across the call, W0405 with a task
  of the caller, W0502 of a `once` value. The apps of the slot keep their `Ret` parts
  (change C3). No fact relation is new. Refusals (the call keeps `NESTED_TASK_RUN`, the
  rule of main): the callee runs g as a task, or only gives it to code of a caller, or g
  is not a closure of the component (R-OUTER-TASK); the callee or g can run the value more
  than once (`many`, `seq`, `after`, `task_seq`, `twice`, two values, the node in a cycle:
  R-AGAIN); a task of a scope of a maker (R-MAKER); a value that is not a parameter of a
  function item, or a node that is not in the root body of the item (R-NITEM); a
  parameter of B that can give B a reference (R-NREF, `transfer::plain_param`: not
  `ref_free`, or a function type whose result has a function type; the direct forms are
  holes of main, issue #78); a task on another thread, code of a caller, another value
  that g runs while the task runs (`TaskHow::with`), a run with places, an operation of
  g of an effect other than `Async`, a wait or a `multi` resume of g (R-NBUSY); more than
  one key at the node, or a callee with more than one entry in its part `runs` (R-NMULTI,
  with change C4); an item slot at the node (R-NSLOT); a clause of a local handler at the
  node or at a call node of g (R-NCLAUSE); a store of the callee into a place of the
  caller (R-NSTORE, issue #104); a value that goes into more than the one capture of g, or
  a closure g that goes into more than the one operand of the node (R-NONE,
  `transfer::one_flow`, by value flow: no copy, field, result or argument; a value on two
  exclusive paths gives two runs in the summary, and a `once` value then gets a false
  W0502 at the caller; an alias that B gives back hides a second run, a lost W0502); a
  local of B or of the callee (each body inside them too) that can hold a reference or an
  `rc` handle (R-NREF of the locals, `transfer::plain_bodies`: the result of an operation
  or of a call can give one), or tasks of the callee that write or read a mapped place while it runs g
  (the places of `Run::during` after the mapping).
- The nested slot of a value that the run node knows, and of a value that the callee
  gives to the closure (plan stage R0z Z9d, part 3 of the design of Z9c). The value of
  the task of g can be a closure of B, a closure that a callee made, an item (a known
  value), or a value that the callee gives to g as a parameter (`FnVal::Unknown`, code of
  the callee: `fn run2(f: fn(fn())) { f(|| print(1)) }`, `run2(|h| { scope { s =>
  s.spawn(h); s.spawn(|| c.k += 1) }; c.k += 2 })`). `transfer::nested_how` gives such a
  run the same nested slot as part 2. The apps of a known value (`apply_value` at depth 2)
  have places, and they go to the slot with its key (not to `Ret`): the footprint of the
  task is at the start nodes of the slot. A value of the callee has the places of the run
  of g in the callee (`Nest::args`, the worst way of code of a caller), and only a run
  whose task runs while g changes places (`busy`) comes here: a quiet run of such a value
  takes the path of main (no note). The closure body of g in the component has the spawn
  of a known value too, with its footprint, so it checks the code of g with the task. The
  slot of a known value leaves the code of g out of the node of the code that runs with
  the task (one view of that code: one W0405, not two; question Q6 of the design review
  of Z9c), and the task runs of a closure component do not go into the summary of B, so
  the summary has one view of the task. Each refusal of part 2 stays, and part 3 adds
  three: R-NKNOWN (`transfer::quiet_value`: a known value that runs a function value,
  starts a task in a scope of a maker, performs an operation of an effect other than
  `Async`, waits, resumes more than once, pins its task, or puts a reference, a function
  value or a new whole value into a place of the caller), R-NONCE (a `once` known value
  whose local gets its value from another statement than the literal of the closure,
  `transfer::literal_only`) and R-NUNKNOWN (a value of the callee from a capture of g). In
  Z9d R-NREF of the locals (`plain_bodies`) refused most known values: a method call of a
  `Vec` makes a reference temporary (`w.len()`, `w.push(2)`), in the value, in g or in B.
  A value that the node knows and that a slot refuses keeps `NESTED_TASK_RUN`.
- The narrow R-NREF of the locals for a known value (plan stage R0z NREF). For a value
  that the node knows, from a capture of g, a local of B (and of a body inside B) can hold
  a reference or an `rc` handle (`transfer::known_refs`). The value has places of B, so
  its footprint is at the start node of the slot, and a reference of B that lives across
  the node sees it (W0301). The code of g is at `Ret`, after the slot nodes, so only the
  closure body of g orders the code of g against the task. The rule refuses (the call
  keeps `NESTED_TASK_RUN`): a terminator of the node that is not a call, or an operand or
  a destination that is not `ref_free` (R-NKARG); a `ByMove` capture of the value
  (R-NKMOVE); a capture of g, other than the value, whose source local can hold a
  reference, an `rc` handle or a function value (R-NKUSE: a loan that g uses only before
  its task would be used at `Ret`, after the changes of the task, a false W0301); a capture
  of the value whose source local can hold such a value (R-NKVAL: the footprint of the
  task is in cells of locals of B); a call in g, in the value or in a body inside them
  that can run a function value of its arguments as a task (a task entry in the part
  `runs` of the summary of an item callee, or a value callee with a function-value
  operand) and has a function-value callee, or gets an operand or a destination that is
  not `ref_free`, or has an item callee whose locals are not plain (R-NKINNER: the facts do
  not check a callee that holds a reference from an argument or from its own frame across
  its task, issue #78); an app of the node that is a
  value of the interface of B (R-NKIFACE) or that gives a captured local a whole new value
  that can hold a reference or a function value (R-NKSTORE, issue #104). R-NKIFACE and
  R-NKSTORE are guards behind R-NKUSE. A parameter of B and a value of the callee keep the
  full rule. Each refusal of Z9c-C and Z9d stays (R-AGAIN refuses row 29 of tier 2: g runs
  a capture of g through an item callee, so the summary of g has a plain run of a capture
  and the task run, two keys).
- As built (plan stage R0z R29): a precise R-AGAIN for two keys (`transfer::r29_alone`).
  The two keys do not make the task run `many` if each run of another key is a plain run
  that happens one time, not while the task runs (not in `TaskHow::with`), of quiet
  closures that are not values of the task run (no runs, no tasks, no waits, no `multi`,
  only `Async`). The closure body of g in the component checks the order of that plain run
  and the task. Row 29 of tier 2 and `fixes/r0znref/n16_struct_fn_call_h_ok` are in scope;
  `n16_struct_fn_call_h_bad` (the plain run while the task runs) keeps the reason. The old
  pipeline gave a false W0312 on row 29, and the guard R-NKAGREE kept the fallback: plan
  stage R0z AGGT fixes the old pipeline (`docs/plan/core-ir.md`, "AGGT and R29 as built").
- A run of a value of the interface in a value that code of a caller runs (part 4 of the
  design of Z9c, c10: `fn y(f: fn(fn())) { f(|| y(f)) }`) keeps `NESTED_TASK_RUN`. The
  build of Z9c-C took such a run on the path of `Unknown` (fix (b) and a form for c10);
  review round 1 of Z9c-C found a lost race of the code of the caller (H1: the worst way
  has no changes of that code, and a slot in the closure gives the value an exact how)
  and a lost W0502 (H2: the path skipped rule E), so part 4 is out.
- As built (plan stage R0z C10): the self form (`analysis::reentry`). Only one form of
  part 4 has no note: a function item `Y` gives the code of its parameter `i` a closure
  `g`, and `g` calls `Y` again with the same value (`transfer::apply_value`, branch
  `Param(i)`; `reentry::self_code`). The conditions: no handler of the program can resume
  more than once, and the bodies of `Y` have no `handle` (R-SELF-NOHANDLER; before issue
  #165 the program had to have no `handle`) and the program has no `once` closure (R-SELF-ONCE: the facts do not bound the
  runs of a `once` value in each form, so the form of two levels of issue #78 elsewhere
  in the program keeps the pending note and the W0502 of main; stage ONCE, which counts
  the runs of each value, can remove the condition); the node is in the root body of `Y`, not in a cycle (R-SELF-ROOT);
  `i` has a function type with no reference, each other parameter and the result are plain
  data, `Y` has no type parameter (R-SELF-PLAIN); the code is exactly `Param(i)`, its one
  argument exactly `g`, `g` is not `once`, its literal goes into one local whose one read is
  the node, and the argument of the node is that local itself, with no projection
  (R-SELF-ONE, `reentry::direct_arg`; review round 1 of the stage: a closure that goes to the
  node through a field or an element of a `Vec` keeps the note of main); each capture of `g` is `Kept`, one holds the local of `i`, the
  others are plain data (R-SELF-CAP); the body of `g` has no inner body, no cycle, and one
  call: `Y` with a copy of that capture as argument `i`, the only use of the capture
  (R-SELF-CALL); `g` writes, borrows and moves no place of its environment, and its summary
  rebinds, moves or changes no capture (R-SELF-RO); the summaries of `g` and of `Y` start
  no task in a scope of a maker, perform and give tasks only `Async`, wait at no operation
  and resume at most once, and `g` has one run (R-SELF-QUIET). Then the node notes the
  marker `clause::SELF_FORM` in place of `NESTED_TASK_RUN`, and `i` goes into the summary
  part `reentry` of `Y` (6.7).
  - The use side (`reentry::reentry_args`, in `transfer::call_out`): a call of `Y` is the
    self call of a closure of a self form that a node of the same fixpoint found (rule A),
    or argument `i` reaches only inert values (rule B); else it notes `NESTED_TASK_RUN`
    (R-SELF-VALUE). In a program with a `handle`, rule B is rule P (issue #165,
    `reentry::plain_value`): each value runs as plain code at the node. The run of `i` in
    the summary of `Y` is no task, or `Run::self_via` with no `Run::after`; the value is a
    closure that is not `once` and holds no continuation, or a function item with a body and
    no `reentry`; its summary runs its arguments as plain code (`transfer::plain_code`),
    resumes at most once and runs only code that it knows. So no task runs in the
    recursion, and a clause of a handler runs on the task of the call, which the facts of
    the caller check as for each plain run (`fixes/r0zrm-nohandler`). An inert value (`reentry::inert_value`, fail-closed) is a closure with
    no capture (in each mode) that is not `once`, or a function item with a body and no
    `reentry`, whose summary changes, lends, puts, stores, rebinds and moves nothing, starts
    no task in a scope of a maker, performs only `Async`, waits at none, resumes at most
    once, runs no code that it does not know, reads only its own parameters or a caller,
    and runs only its own parameters, as code that it knows. A value with no summary, a
    closure that a callee made, a value of a parameter and an unknown value are not inert.
    Each use of `Y` as a value (a `Const::Fn` operand anywhere, an `on abort` action) notes
    `NESTED_TASK_RUN` (R-SELF-ESCAPE, a scan of the IR at the end of the fixpoint), so each
    run of `Y` is a direct call.
  - R-SELF-ALONE: the marker counts only if the program has no other reason. Each reader
    of the notes gets the list of main (`clause::take_pending`: the marker is
    `NESTED_TASK_RUN`), but the decision after a first emit with no failed body in
    `factgen::run`, its twins in `factgen::reasons` and `factgen::components` (the fact
    oracle), and `infer_rows` (it puts the notes back): there a list of markers only is
    empty (`clause::alone`). So a program with a self form and another reason (a captured
    continuation, a perform whose rest the facts do not find, the copies of a callee) keeps
    each note and each view of main.
  - R-SELF-AGREE (review round 1 of the stage): a program whose only notes are markers
    gets a pending record with the reason of main and `Pending::markers_only`
    (`clause::only_markers`). The check (`weft_check::driver::check_pending`) treats it
    as each pending program, with one more rule: if the `ir` facts find no error, they
    check the program only if the old pipeline accepts it too. Else the program keeps the
    fallback of main, with the text `driver::SELF_ACCEPTS`, and `check --reasons` gives
    an `R-SELF-AGREE` line. So an in-scope miss of the `ir` facts in another body of the
    program (a hole of main, for example W0312 of `f02c`) cannot replace an error of the old
    pipeline because the self form puts the program into scope (`h01` to `h04`).
    Update (plan stage R0zrm): the Phase R removal closed those holes in the `ir` facts,
    and R-SELF-AGREE is gone: the check of the `ir` facts of a program with only markers
    decides, as for each program in scope.
    Plan stage R0z NREF uses the same guard (R-NKAGREE): a nested slot that only the narrow
    R-NREF of the locals gives (`transfer::known_refs`) notes the marker `clause::NREF_FORM`,
    and `Pending::markers_only` (the field of both stages) covers a program whose only notes
    are markers of either form (`fixes/r0znref/h01` to `h04`).
  - Why the facts of main are sound for the self form: an activation of `g` runs only while
    the activation of `Y` that made it waits at the node (the value is inert: it keeps
    nothing, and its tasks end before it returns); each other activation of `Y` is the self
    call of a `g`; `g` only reads plain `Kept` cells, which `Y` can write only when it does
    not wait at the node; no clause of a user handler runs (no `handle`). So two
    activations share only cells that they read, and the facts of the node of `Y` (the
    worst way of the code of a caller) and of an inert caller have no access that the
    re-entry can change. Rule E stays as on main: a `once` value is never inert, so its
    call keeps the pending note and the W0502 of rule E.
- A closure that spawns a value of its interface on a scope of its maker (part `tasks`)
  runs the value in that task, after the call of the closure. Before R0f its summary
  had a plain run of the value only: the task did not have the places of the value, and
  a write of the maker after the call (`fixes/r0f/c29d_closure_maker_write.wf`, the old
  pipeline gives W0405) or an operation of a local handler (`c29f`, W0314) was a hole,
  and both pipelines missed a reader (`c26c`, `c29g`). Now the summary has the spawn site in
  `TaskHow::tasks` of the run (`Em::maker_site`, `Em::maker_runs`), and a run node that
  applies the value gives the changes and the reads of the value at the node to that
  task too (`task_writes`, `task_reads`, W0314: `templates::maker_task_runs`). A value
  that a callee gives to code of a caller that is such a closure gets the sites of the
  code (`transfer::via_tasks`), also where the value runs in a task of the call (stage
  R0f fix: `maker_task_runs` runs for a value at a task node too).
- A slot of `call_tasks` for a value that the node runs as plain code
  (`transfer::via_plain`) has no values: the call starts no task for it, and the plain
  places of the value stay for the `with` of the other slots (stage R0f fix, B2 of the
  review of R0f: `mid(g, f, h) { g(f, h) }` with a `g` that spawns `x` and runs `y`).
- Open: a value that code of a caller keeps in a place (`copy(src, dst)` as the code of
  `apply(k, a, b) { k(a, b) }`) has no values at the run node of the summary of the code
  (`Given::Opaque`): a later run of the place runs `Unknown` (`r0f/p/c17_cc_store_ref.wf`,
  a hole since C3 that the old pipeline catches; `c26b`, `c26d`: the code of a caller is a
  closure that spawns on a scope of main, through an item, both pipelines miss them). A
  run as a task of a known value at depth > 0 (E7), a task that runs a value more than once
  (E2), a task that runs a variable that gets a new value (E4), and a task of code that the
  body does not follow (E5) stay with the old pipeline. From plan stage R0j these forms,
  and a function value that runs a value of its arguments as a task, are pending (the
  rule of stage R0g, below): the facts keep the run at the spawn node and the code of a
  caller as a plain run, and the program is in scope only if the `ir` pipeline rejects
  it. A function value that code of a caller can run on another thread and that changes
  places or holds a nonportable value (`transfer::TASK_RUN`) stays with the old
  pipeline: with the weak facts the worst way of a foreign task gives W0403 at the call
  of a clean program (`fixes/r0j/j07_run_ok.wf`).
  From plan stage R0k-d2 a task that runs a shared variable (a `Kept` or `ByRef` capture,
  also through the environment of the makers) is late (E4) only if a write of the variable
  can run while the task can run (`templates::late_write`): the cell is the variable that
  the capture names (`instantiate::cell_of`); for a spawn on the scope of its own body,
  or a `fork`, the bodies above it wait, so their writes do not count, and in the body
  itself a write counts if a path from the terminator reaches it (for a spawn, up to a
  `join` of its handle; a `fork` waits for its branches); each other write counts. With
  no write in that window the value of the variable for the whole task is its value at
  the spawn, which the state of the spawn node has, so the run at the spawn node applies
  each value that the task can run, and the program is in scope.
  From plan stage R0z Z9b a spawn in a body inside a scope body, on the scope of that
  body (a closure, a task or a clause that spawns through a capture of the scope
  capability), has a window too (`templates::outer_window`): the task can outlive the body
  of the spawn, up to the end of the scope. The function or test body around the scope
  waits at the scope, so its writes before the scope do not count. Each other write
  counts: in the scope body (the closure can run after it), in a body inside the scope
  body, in another body, and in the function around the scope on a path from the end of
  the scope (a closure can go out of the scope and spawn there; the task can then run
  after the scope). The task is late only if the rule of plan stage R0j also finds it
  late (more than one whole write): each rule alone is sound. A scope whose parent is not a
  function or a test body (a closure, a clause, a task, a handled body, or a `sim.run` or
  `with_timeout` block), or a scope with more than one `scope` terminator, keeps the rule
  of plan stage R0j: such a body around the scope can run again while the task runs.
  The rule of plan stage R0j stays too if a function value can leave the function around
  the scope (R-ESCAPE, `templates::can_leave`): its result or a parameter has a type that
  can hold a function value, is nonportable (a scope capability, an `Rc`) or has a type
  parameter, or the function performs an effect that is not a standard effect. A closure
  that holds the scope capability can then spawn after the function returns, and the task
  runs in the caller, where the facts of the function do not follow it.
  From plan stage R0z Z5 the window of a task of a scope in a clause includes the region
  of a `resume` in the scope body (6.5, "As built (plan stage R0z Z5)"): the task runs
  while the rest of the handled body runs, up to the end of the scope. The facts give this
  at the `resume` (it reads, changes and frees what the region does), not at the nodes of
  the region. A task of a clause that runs a function value that a callee gives to the
  operation (`TASK_CODE`, code of a caller for the clause) gets the copy of the callee at
  its call (R0k-a, `factgen::copy_reasons`): the copy makes the perform a perform of the
  local handler, and the task runs the closure of the copy, with its places. The copies
  apply if `TASK_CODE`, `REST_NOT_FOUND` and `SCOPE_RESUME_AGAIN` are the only pending
  reasons and the copies have full facts.
  From plan stage R0z Z9a a spawn whose task runs a value more than once (E2: a run of
  the summary of the task with `again` and not `order`; code of a caller `g(f)` with `g`
  a parameter, a loop in the task body, `twice(f)`, `run_both(f1, f1)`) has a second
  node of the run: a node of phase `Task(1)` after `Main` of the `Spawn`
  (`nodes::NodeTable::again_nodes`; its kind is `spawn task`). The analysis finds these
  spawns (`Handlers::again_spawns`, `tasks::spawn`), so the fact generator makes the node
  after the last run of the analysis, on each edge from `Main`, as it makes the re-entry
  edges. The run of the task body happens at `Main` and again at the second node, as a
  call runs such a value at `Main` and at `Ret` (`emit_apps`): a `once` value moves at
  `Main` and the second run uses it (W0502), and a change of the first run ends the
  references that the second run reads (W0301). The value of the task moves at the second
  node, and the task starts there (`spawned_at`): the code of the spawn is no code that
  runs while the task runs, so the writes of the runs do not conflict with their own task.
  The writes and the reads of both nodes are the footprint of the task. No code of a local
  handler runs at the nodes of the spawn (`CallNodes::local_code` is false). Two forms keep
  the rule of plan stage R0j (pending, `TASK_AGAIN`): a branch of a `fork` (R-FORK: a
  `fork` has no second node), and a run that starts a task in a scope of a maker (part
  `tasks`, R-INNER: a task that the run at `Main` starts would not start at the node of
  the task of the spawn, and the end of the task of the spawn would end its writes,
  `task_ends`). A spawn that the analysis finds but whose runs are not again (or a
  refusal) keeps one run at `Main`; the value moves and the task starts at the second
  node. The fact oracle checks such a task with the task cover (8.5).
  Review round 1 of Z9a added two rules. (B1) A callee whose task runs a value of its
  interface more than once, one run after the other (`Run::many` of the part `runs`;
  for code of a caller only if the node knows that the code runs it again,
  `Applied::via_twice`), gives the caller a task run of the parameter. The caller applies
  that run at the first `Task` node of the slot and again at the second one
  (`templates::call_tasks`, `CallNodes::ret`), and the task of the call starts at the
  second node, after both runs (with `TaskHow::twice` it starts at both nodes, as
  before). Before, the caller applied one run, so a reference that the first run ends
  and the second run reads gave no W0301 (`fixes/r0z9a/g01` to `g06`; also two tasks of
  the parameter, one after the other, `g06_seq_tasks_ref_bad`, a hole that main has too).
  (B2, R-ONCE) A run again of a `once` closure whose move does not reach the facts (the
  app has no part `once` and no `once_args`: a value that the task body reads out of a
  container, as `let g = fs[0]; g()`) keeps the rule of plan stage R0j: the summary of the
  first run does not move the element, so the second node gives no W0302 and no W0502
  (`g07_stored_once_bad`, `g08_stored_once_twice_bad`). A local closure that reads such an
  element two times has the same gap, with no task (an old hole).
  Review round 2 of Z9a: the part `runs` counts the runs of exclusive paths together
  (`Run::many`), so both rules gave false W0301 and W0502 to a value that runs one time on
  each path (`if c { scope { s => s.spawn(|| f()) } } else { f() }`; a `match` in the task
  with a `once` closure in each arm). Now `Run::seq` says that one path of the body runs
  the value more than once: a run node that runs it again on one path (`RunOf::seq`,
  from `Applied::seq`), or two run nodes of the value on one path
  (`summarize::one_path`: the innermost body around both nodes, a scope body or a handled
  body at the block of its `scope` or `handle`, and a path from one block to the other;
  a node whose place the function does not find counts as on one path). `Run::task_seq`
  is the same for the runs in a task of the body (`RunOf::in_task`), or a run in a task
  and another run on one path (a task, then a plain run: old holes of main that round 1
  closed, `z9arev2/p/h34_a_bad`, `h35_a_bad`, `h46_a_bad`), and `TaskOf::seq` gives it to
  the caller. `Applied::seq` is false only for an app that is `again` because
  the callee runs the value on exclusive paths (`Run::many` with no `Run::seq`); each
  other `again` is `seq`. The second node of a spawn needs an app with `again`, not
  `order`, and `seq`; with no such app one run at `Main` is exact. A call applies a task
  run two times only for `Run::task_seq` (with `via_twice` only for a value that the
  callee only gives to code of a caller, or with `task_seq`: the count of `via_twice`
  adds exclusive paths too). R-REBIND keeps the rule of R0j for a `once` closure that the
  task runs again while a run gives a capture that can hold a function value a new whole
  value (`h04_reassign_loop_ok`: the second run runs the new closure).
  Review round 3 of Z9a added three refusals that give back the verdict of main. R-CODE: a
  run again of code of a caller that gets a value of the body (`Run::via`, `via_only`,
  `via_twice`; `g(f)` in the task): the run node of the parameter in the body of such code
  has no accesses of the value that the callee gives (an old gap), so the second run does
  not see a reference that the code holds across the first one. R-ORDER: an app with
  `again` and `order` (a value that runs one time, in either order with a run again): the
  run node applies it at both nodes, and its own change at the first node ends a reference
  that it reads at the second one. R-MULTI: `Cycles::rows_at` marks each block of the
  bodies that splice into the body of a `multi` perform as cyclic, also the blocks before
  the perform, so `Run::seq_loop` (with `RunOf::seq_loop`, `Applied::seq_loop`) leaves out
  a cycle that only such a re-entry makes (`summarize::in_loop`), `task_seq` uses it (one
  task run at a call, as main), and a spawn whose runs again come only from such a cycle
  keeps the rule of R0j. The value of the task is read at `Main` and moves at the second
  node (`operand_move_only`), and the `Ret` parts of an app that runs once go to `Main`.

As built (stage RCODE-P1, issue #101): the instantiated facts of a closure body start a
  parameter of function type with the interface value and with the values of its one run
  site (`Handlers::param_seeds`, `factgen::seeds`): S-direct, the closure is the callee of
  one call of the function body, and its facts start from the state before that call;
  S-via, a closure with no captures is one argument of one call, and the callee gives it
  the values of its `Run::via` entries. The run node of the parameter then applies those
  values. A closure body that records a seed for a closure that was already emitted makes
  the program pending (R-SEED-ORDER). The summaries come from the emit with no seed.

As built (#78 item 2, Phase R removal; probes `tests/gate/probes/fixes/r0zrm-78i2/`,
  corpus `tests/programs/235_issue78_item2.wf`):

- S-via with captures. A closure with captures that is one argument of one call gets an
  S-via seed too, if it is plain (as for S-direct) and no capture comes from a local that
  gets more than one value (`seeds::sites`). Its facts start from the join of the states
  of the maker, as with no seed, so the seed adds only the run of the value at the run
  node of the parameter. `mid(|x| { let r = &w[0]; x(); print(r) }, || w.push(3))`
  (`fo12`) is W0301 in scope. For S-via, a capture from a local of plain data (no
  reference and no function value in its type, and a component that is not generic)
  that gets a new value does not count: such a local keeps its places
  (`seeds::plain_data`). The one use of the closure can also go through a copy into an
  operand temporary (`let c = |x| ..; mid(c, || ..)`). The plain-data test comes
  before the upvar test, so a maker that is a scope body (the capture is an upvar local
  there) gets the seed too.
- S-multi (`seeds::Sites::multi`). A closure with more than one use, each one the callee
  of a call or one argument of a call, also through an upvar local of a body inside the
  maker (`scope { s => c(f) }`; `seeds::all_uses`), gets seeds from each run site (the
  S-direct arm of `apply_value`) and each `via` entry (the S-via rule for captures). Its
  facts start from the join of the states of the maker, as S-via, so the run node of the
  parameter applies the join of the values of each site
  (`tests/gate/probes/fixes/r0zrm-78i2b/`). Only a closure with at most one parameter
  that can hold a function value is S-multi: with two, the join pairs values that no one
  site gives together (a false W0405 of the review), unless the closure has one use
  left after the site copies (below). A site in a clause body or in a nested closure
  body gives no value to the seed; the parameter keeps its interface value, so that run
  stays code of a caller, as on main (a gap).
- Site copies (issue #175; probes `tests/gate/probes/fixes/r0zrm-175/`). A closure with
  two or more parameters that can hold function values and more than one use, with at
  least one use that is the callee of a call in the maker (`seeds::site_closures`), gets
  a copy of its body at each run (`instantiate::instantiate_sites`): a static copy (as
  R0k-a2) at a run in the maker, and a copy region (as R0k-b1', with its extent and
  agreement rules) at a run in a scope body or a handled body inside the maker. No
  served operation is needed. The copy binds the parameters to the operands of that
  run, so the facts see the values of each run apart. The fact generator takes the
  program with the copies only if its facts are full (`factgen::site_view`), and `run`,
  `components_built` and `reasons` make the same choice, so the fact oracle runs that
  program. A use that gets no copy (one argument of a call) stays. If it is the one use
  left, it gets an S-via or an S-multi seed: with one use, the join is the values of that
  use. The callee temporary of a copied call keeps its copy and a `Mention` and has no
  use, so `seeds::uses_in` lets it pass. A diagnostic in the copied code points into the
  closure body, not at the call.
- Argument splits (issue #184; probes `tests/gate/probes/fixes/issue184/`). Two or more
  uses that are arguments of calls (`mid(c, f); mid(c, g)`) get no copy, and the S-multi
  seed would pair values that no one call gives. `seeds::split_arg_uses` gives each
  argument use but one (each one if a use is a run, which gets a site copy) a new
  closure: a copy of the declaration and of the body, made again at the use from the
  operands of the literal (`&x` again, or a copy). Then each closure has one use and
  gets an S-via seed with the values of its one call. The use still copies the old
  value into a callee temporary that nothing uses, so a stale capture is still a use
  there. Only a plain closure with no body inside it, and only `ByRef` and `Cap`
  captures. `factgen::site_view` takes the split program (with its site copies) only if
  its facts are full.
- Copies into a user local (issue #205; probes `tests/gate/probes/fixes/issue205/`). A
  user local whose one write is a copy of the closure local (`let d = c`, also a chain
  `let e = d`) is an alias: `seeds::uses_from` counts its uses as uses of the closure.
  The site copies, the seeds and the argument splits (`split_plan` reads the alias at
  the use) then see each use. An alias with an upvar local, a copy region, or a second
  write gives no seed, as before.
- The upvar test of the seeds (`seeds::upvar_names`) looks only at the bodies whose parent
  is the maker. An upvar local is the cell of a local of the parent body, so a body
  deeper in the maker names the local through a body with the maker as parent. Before,
  an upvar local of another function with the same local id took the seed away.
- A value that a callee runs as a task and also as plain code (`Run::task` with a
  `Run::during`). A caller applies such a run at the task nodes of the call only, so
  `during_check` did not see the part `during`. `summarize::apply_during` now also adds
  the places of `during` to `Run::how` of such a run: the value runs while the tasks
  change or read them (`t = s.spawn(|| f()); t.join(); s.spawn(|| v.clear()); f()`).

As built (plan stage R0g: continuations and capabilities in closures):

- A program that the facts do not model whole. Some constructs have no complete
  template yet: a `resume` in a closure or in a body inside the clause (no resume point
  of the clause; from plan stage R0z Z5 a `resume` in a scope body of the clause through
  scope bodies only is a resume point, 6.5), a `multi` operation of a handler of a caller in a clause and a `multi`
  resume of a node in a clause or a closure inside the handled body (no re-entry of a
  clause frame, the design note of plan stage R0d), and a run of a closure whose
  captured capability left its handler where no W0313 of that handler is found. The fact
  generator notes each one (`analysis::clause::note_pending`) and goes on with a weak
  form: the `resume` moves its argument, uses the continuation and gives a plain value;
  the clause has no re-entry; the run applies no clause. The scope of the program then
  has `Scope::pending`, and the analysis keeps the facts of both pipelines.
  `weft_check::check_analysis` checks the facts of the `ir` pipeline first. If they give
  an error, the `ir` pipeline rejects the program, and its result is final. A rejected
  program does not run, so the facts that are not whole cannot let a fault through
  (the errors that they show can be fewer or more than the old pipeline shows; the gate
  counts them). If they give no error, the old pipeline checks the program, with the
  reason of the first construct as the note of the fallback. So the facts that do not
  model a program never accept it.
- A closure that a clause gives to the handled body (through `resume` or a place of the
  site) or to the site (the value of the clause): the states where it runs have no
  values of the locals of the clause, so σ of its run takes the environment from the
  closure value, as for a closure that a callee made (`apply::closure_sigma` calls
  `made_sigma`; C4). A `ByRef` capture of a local of the clause points into the cell of
  that local, so a run after the end of the clause is W0301.
- The fix of R0g (review round 1, B1): a scope body runs in the frame of its site, as a
  handled body and a clause do. `made_sigma` finds the variable of a `Kept` or `ByRef`
  capture through the makers in the body of the run or in a body whose frame that body
  runs in (`apply::frame_capture_source`: a scope body, a handled body, a clause), and
  `apply::other_maker` walks up from a scope body too. So a closure whose value holds
  its environment (a closure that a clause gives, a closure that a closure made) changes
  the variables of that environment when it runs in a scope body or as a task of the
  scope: the task gets them in `task_writes` and `task_reads`. Before the fix, σ there
  named only the place of the closure value, which is the task's own.
- A captured capability of a closure that a callee or a closure made (`made_sigma`, C6):
  σ maps the capture to the capability of the handler that the capture names through the
  makers (`clause::capture_handler`), if the handled body of the handler runs at the node
  (the state has its `Cap` local; `apply::live_cap`), else to nothing. A run with no
  capability is a run outside the handler (`transfer::check_cap_apps`): W0313 of that
  handler must reject the program (also a W0313 of another function, for a closure that a
  callee made, `factgen::emit`), else the program is pending (above). A run of a closure
  whose handler runs but whose clause the node does not run (a task runs the closure)
  needs that W0313 or a W0314 (D4).
- An abort to a local handler `g` outside handler `h` leaves the locals outside the
  handled body of `g` with their values at the abort (`clause::note_past`, at each abort
  edge with a destination of `frames::destinations`): a closure there that performs
  through `h` leaves `h` (W0313, "the local `f` keeps it"), as the old lowering checks
  on the abort paths (`check_local_keeps`).
- W0313 for a continuation (`clause::check_kont_escape`, `Escape::Kont`): a closure that
  can resume the continuation of a clause (it captures it, through the makers, or holds
  such a closure in a capture, `clause::resumes_kont`) leaves the clause if it is in the
  value of the clause, in a local outside the `handle` or in a heap slot where the
  clause ends (also after its `resume`), or in the argument of a `resume` of the clause.
  The span is the clause, and the texts are those of the old lowering
  (`check_cont_escape`, `cont_to_body`).

As built (plan stage R0k-d1: a clause run outside its handled body, and the strong update
after a `resume`):

- A run of a clause that maps to no node of the handled body (the reason A, "a perform
  whose rest of the handled body the facts do not find"): a closure that captures the
  capability of a local handler runs after the handled body ends (an escape), so the
  perform finds no handler there, or another one. The resume of such a run has no region
  of the rest of the handled body (`handlers::Region::of` gives none): the facts of the
  resume get no change and no free of that region, so they can only miss an error, never
  add one. The construct is pending (`handlers::REST_NOT_FOUND`, the rule of R0g above):
  the `ir` pipeline checks the program first, and its error is final; else the old
  pipeline checks it. Each A program of the tiers is rejected by the old pipeline (W0313,
  W0314, W0503), because an A form is a run outside the handler.
- The strong update after a `resume` (D4). After the `resume` of a `once` continuation
  returns, the rest of the handled body has run once to its end, so a local of the site
  that the rest of the handled body gives a whole value (an `Assign` of its upvar local
  in the handled body) on each path after each node that runs a clause of the handler has
  only its value at the end of the handled body: the value that the clause put there
  before the `resume` is gone (`clause::must_written`, `State::join_values_but_keys`).
  Else (a `multi` continuation, a write on some paths only, a body inside the handled
  body that is not a closure body and that runs a clause of the handler) each local of the
  site joins its value at the resume point, as before (the weak update). The strong update
  lets the escape check see that a closure that performs through the handler does not
  stay in the local (`fixes/r0g/d4_reassigned_ok`).
- As built (plan stage R0z Z8): the strong update applies to a `multi` continuation too.
  Each run of the rest (also a re-entry) starts after a node that runs a clause and ends
  at the end of the handled body, and a re-entry copies the frames of the handled body and
  of its callees, not the cell of a local of the site. A `multi` continuation in a program
  with another handler (any handler of the program) keeps the weak update (the clause oracle A5, issue #95).

As built (plan stage R0h: function values and references across operations):

- A function value in an argument of an operation of a handler of a caller (C2,
  `templates::perform`). The body does not know the clause, so the clause is code of a
  caller that gets the arguments: the perform node applies `FnVal::Unknown` with
  `Given::Args` and the types of the operation (`transfer::op_value_out`, `OpTy`; no row,
  no environment, `multi` only for a `multi` operation). So each value of the arguments
  runs more than once, also after the other ones, and a value that can race
  (`task_unsafe`) is a task of the node in the worst way (W0401, W0403, W0405), as for a
  call of a function value. A perform to a caller gets task nodes for each argument that
  can hold a function value (`frames::perform_to_caller`, `nodes::phases_with`). The
  result of the operation joins the result of the code (the clause can resume with one
  of the values). The facts of the perform itself do not change. `templates::value_run`
  is the part of `call_value` that both use.
- A value that the code of a caller can keep and run after a change that the facts do
  not see stays with the old pipeline: a closure that does not race and that has a
  capture whose type holds a reference or a function value (`transfer::kept_value_risk`).
  The facts of code of a caller have no part for a value that it keeps (plan stage R0f,
  open item 1). A value that races is no risk: the worst way rejects it. A perform
  through a captured capability of a local handler keeps the reason too (its clause runs
  in the closure, `clause_run_in_closure`, with no function values).
- A clause of a local handler that a call runs (D3, `clause::call_clauses`; before,
  `clause::given_ops` sent each such call to the old pipeline):
  - a parameter of the operation that holds a function value: the value is a value of
    the callee. In the clause it is code of a caller whose environment is the places that
    the call gives (`clause::Given::values`): a run of it lends them. The callee checks
    its own value as the code of a caller of its perform (C2).
  - a reference result: σ(`Caller`) of the call also names the places that the clauses
    can give to `resume` (`clause::back_places`, kept in `Handlers::back` by run node):
    the wildcard places of each local of the site that a clause names, what their
    references point into, their `rc` groups, the places that the call gives, and what
    the values of the clauses at `resume` pointed into in the runs so far
    (`Handlers::back_refs`, also a local of a clause). The summary part `caller_muts`
    (the body changes a place of a caller) changes each such place at the call, the call
    reads them (`handlers::call_clauses`), and the result of the call can point into
    them (`transfer::back_ret`): a signature cannot name such a place. A call in a closure
    body whose clause names a local of another frame keeps the reason.
  - a function value result: the call runs each value that a clause gives to `resume`
    as code of a caller runs a value that it gets (`transfer::given_back_apps`): at
    `Main` and at `Ret`, on some paths only, with the places that the call gives, and the
    result of the call can be one of them (`Handlers::given_back`,
    `templates::given_back_runs`). A closure of a clause has no operand at the call: its
    environment is what the values point into (`Handlers::given_refs`, `made_sigma`). A
    value that can race, that the callee could keep with a reference in it, or that is
    `once` keeps the reason: the call has no task nodes for the worst way, no part for a
    kept value, and no operand that a second run uses. Only a call that can perform the
    operation counts (`clause::call_performs`: a known closure or item whose summary does
    not perform the effect and runs no value gives the clause nothing).
- As built (plan stage R0z P-OP, `core-ir.md` "P-OP as built"). A call runs only the
  clauses of the operations that the callee can perform to the handlers of the caller
  (`frames::call_row_ops`, `clause::call_op_clauses`), in the facts (`handlers::call_clauses`)
  and in the analysis (`clause::call_clauses`, `call_landings`). The operations come from a
  walk of the callee (`item_row_ops`): a perform through the row, a perform that a local
  handler of the callee passes on, and an operation of a callee that no local handler at
  its call serves. A run of a parameter of the callee that no code writes, takes a
  reference to or captures (`stable_param`) adds the operations of the argument
  (`operand_row_ops`). A recursive call that gives each function value parameter its own
  value again adds nothing (`same_params`; `same_as_top` through callees). A callee that
  gets such a parameter is walked with the values of its arguments (`passes_param`), and a
  local whose each write is a copy of the parameter counts as the parameter. A run node whose
  applied value performs each `multi` operation to a local handler that serves it gets no
  re-entry edges of a caller (`transfer::multi_served_here`). If the walk does not know (a run of another
  function value, a task, a captured capability), or if it has no entry for the effect of
  the handler, each clause runs. The relations, `escapes_at` and `performs_at` do not
  change.
- The stub of the fallback tests (`scope.rs`, `cli.rs`) is now a clause that gives the
  callee a closure that can race.
- The fix of R0h (review round 1). A value of the interface of the body (a parameter, its
  result, a capture) or a value that the analysis does not know, in an argument of an
  operation of a caller (C2) or given back by a clause (D3 form F), is code of a caller:
  the code that gets it can keep it in a place, and the summaries say that the place
  holds code of a caller (`put_values` gives `FnVal::Unknown`), so a later run of the
  place does not apply the value (`f32_param_back_keep`: the callee keeps the parameter
  `k` of the site in a field that the site gives back). Such a program keeps the old
  pipeline (`transfer::op_fn_args`, `clause::call_clauses`: only a closure or an item
  goes on). A call whose callee changes a place of a caller (`caller_muts`) and gets a
  place in an argument keeps the old pipeline too (`transfer::callee_caller_muts`): the
  callee can hold a reference into the argument while it changes the same place through
  the reference of the clause, and its own facts do not see that the two places are one
  (`r39_two_level_param`). A body passes `caller_muts` of a callee on to its own summary
  (`Handlers::caller_muts_at`, `Emitted::caller_muts`), so a change in a callee of the
  callee is a change at the call (`r01_two_level_mut`). A function with no body has
  `caller_muts` only for an effect with an operation whose result holds a reference.

As built (plan stage F4, `factgen/templates.rs`, `kernel.rs`, `decls.rs` and
`factgen::emit`):

- `emit` writes the facts of a body of group A with no `Call`, `Perform` or `Resume`, no
  loop and no `OnAbort` action. Another construct gives `Unsupported`, and the old pipeline
  checks the program. `factgen::preview` gives the facts of one body.
- With no group on (the default until stage F8; from F8 group A is on, from F10 the groups A and B, from F13 the groups A, B and C, from F17.1 the groups A to D, from F19 the groups A to E), no program is in scope, also a program
  whose bodies have no IR and so use no group. `weft check|facts|agree|lint|run|test`
  take `--groups=LETTERS` to turn groups on.
- A node `entry` before the entry block binds the parameters: `rebound_at`, `points_into`
  and `empty_at` of each parameter and of its `H` and `U` variables. The `Param` root of a
  reference parameter has the text of the parameter (as the old lowering), and the `Held`
  root has the text `*p`.
- A `move` of a value of a plain-data type is a copy: no `moved_at` (the builder writes
  `move` for a temporary of any type, for example `switch move _2`).
- `Consume` is not a use: the parts of the value moved before it. A part gives
  `moved_part` and `rest_linear`, as a `move` of a part.
- `rest_linear` holds if the type of another part can hold a linear value and the state
  says that the rest of the value can hold one (a part that moved before holds nothing).
- The binds of one pattern move the value once. A bind is an `Assign` of a part to a whole
  local with the origin of that local (the name in the pattern). A later bind of the same
  pattern does not use `S(l)` (the old lowering moves the whole value at a destructure).
  Two `let` statements stay a use after a move (W0302 keeps its meaning).
- A value built in place: an `in_place` local, or a temporary that gets an aggregate
  (`into` writes it into its destination, 5.36). Its `immovable` flag is off. A move of
  it into a move path does not read its place fields: each `U` variable of the
  destination at its place fields gets `unset_at` if the place field can have no value
  (its `rebound_at` goes away). A move of a `!Move` value (W0604) and a move into `_0` do
  not read the place fields either.
- A reference in a place field points into the place that the struct states for the
  field: α of `(*(*f).cur)` is `f.buf[]`.
- W0605 (`ref_at`, `ref_in` of a place field, and `ref_at` of a struct literal) and the
  stated returned places of `Return` use a node with no edges (label `field` or `return`)
  and a `RefSite`, as the old lowering. A returned reference into a local, a temporary or
  a by-value parameter has no `ref_at`: `error(_0, Return)` gives W0301 for it until
  `diagnose.rs` maps it to W0204 (6.9).
- `sim_run_at` holds at a node with an operand `Const::Fn` of `sim.run`.
- `uniq(S(l))` is the meet of the `@ uniq` modes of the values that `l` gets.
- The state of 6.6 also has holes: the move paths that a move or an `Uninit` leaves with
  no value below a path that must hold a value. A move of a whole local gives its holes to
  the destination.

As built (plan stage F5, `factgen/templates.rs` `call`, `crate::analysis::apply`):

- A `Call` of a function item whose summary comes from a signature (6.7: an extern
  function of the prelude or of the program, or a function with a stated row) has the
  nodes `Main`, `Ret` and `FrameEnd`, and `FrameEnd` on the path of an abort. A call of a
  function with no stated row (stage F6), of a function value, of `sim.run` or
  `with_timeout`, a `perform` and a `resume` stay `Unsupported`.
- `Main`: the operands, then the summary: `reads_at` of the places of each argument;
  `call_arg` of each place that an argument reaches, also the places behind a reference
  argument (R3RT3); `mutates_at` and `call_mut` of the part `muts`; `lends_mut` and
  `call_mut` of the places of each argument if an operation of an effect of the row takes
  a reference; `escapes_at` of each effect of the row (group A has no local handler);
  `may_abort` if the summary can abort (an effect of the row, or `raises`); `multi_at`;
  `param_in`, `arg_at` and the argument sites of a stated `in` place; `uniq_param` and
  `arg_aliased`. `writes_via(n, S(r))` at a method call whose callee changes only places
  below `self` (`only_self`), if the receiver reaches through a local `r` of type `&X`
  with no reference in `X` and each change of the node is at or below a place of `r`.
  `X` can hold references if the callee changes and lends only places below `self`
  (no `Held(0)` place), the receiver is `r` or a borrow of `(*r).q` with no other
  dereference, and no reference in `X` can point into a value of `X`
  (`props::ir_refs_apart`; track P, "The places of a callback result as built").
- The callee frame root `F(n)` (a `Local` root, the text `a local of f`) binds at `Main`
  if the part `ret` names the frame; it ends at `FrameEnd`, on each path. A linear type
  argument of a type parameter in `drops` gets a variable of kind `Dropped` that binds at
  `Main` and ends at `Ret` (W0601), and that the abort path unwinds.
- `Ret`: the result binds to `dest` as the destination of an `Assign`. An argument whose
  parameter names a type parameter in `holds` moves here, not at `Main`: a linear value
  is live at the abort edge of `Main` (W0602). The values that go behind a reference
  argument that the call changes (part `stores`) are a weak definition of the variable of
  the place (no `rebound_at`); a place that a caller keeps gets the W0204 store check.
- An access uses the variables of the move path of each pointer place on its path (the
  pointer locals of the rule above). A read or a borrow through a pointer of a place
  whose type can hold a reference uses the variables of the move paths of its places
  (R3RT2): a copy of a reference out of `o` through `p` uses `o`.
- A temporary that gets the result of a call is built in place (5.17): a move of it
  gives its place fields to the destination. A value built in place that a call takes as
  a whole argument keeps `immovable`, unless the builder builds it in place for the
  callee (`in_place`, `Box.new`): `v.push(Frame { .. })` is W0604, as in the old lowering.
- A place field of a boxed value is a path through `Deref(Box)` (5.8): a `U` variable
  overlaps an access by the path that the local owns, with the dereferences of a `Box`.
  A store into such a path gives the `U` variables at or below it a value.
- The W0204 store check (6.9): a reference whose root is a local, a temporary or a
  by-value parameter, that an `Assign` through a reference or the part `stores` of a call
  puts behind a reference parameter or into an `rc` object, is W0204 at the span of the
  node, with the text of the old lowering. The fact generator gives these diagnostics
  (`Input::diags`).

### 6.5 Frames in the facts

**The splice of a once-run frame.** For a `Handle` of handler `h` at node `n` in body
`B`, with handled body `H`, and a suspending node `P` inside `H` (or inside a frame that
`H` splices):

```text
n.Main ──► entry of H
Return of H ──► n.Exit ──► n.Post ──► first node of next                    (normal end)
P.Main ──► P.AbortValue(h) ──► [P.FrameEnd(h)] ──► cleanup copies from P up to H for h ──► n.Landing ──► next
P.Main ──► [P.FrameEnd(d)] ──► cleanup copies from P up to H for d ──► the cleanup copy of n's unwind block for d   (d past h)
```

- At `n.Exit`, `dest` binds: the value of the body exists, and `_0` of `H` is used, so a
  reference in it into a local or a temporary of `H` is W0301 (O3-2).
- At `n.Post` the clauses run their code after their first resume point (6.7). A change
  there invalidates a reference in the value (M1) and a reference that the body kept in
  a site local (J1). Then the clause frames end (`K(h)`).
- At `P.AbortValue(h)`, `dest` binds to the value of the clause, with σ of `P`, before
  the unwinding. One such node exists for each suspending node and each local handler
  that it can abort to, because the cleanup chain that follows depends on `P`. The
  cleanup chain of `H` then frees the locals of `H`, so a reference in the clause value
  into a local of `H` is invalid after the landing (M3). This is the order of the
  machine: the clause returns, `drop_now` unwinds the continuation, then `deliver` gives
  the value to the frame below (`machine/effects.rs:132`).
- `P.FrameEnd(d)` ends the callee frame `F(P)` of a call on its abort path (M4).
- A `Scope` is the same with no `AbortValue`, no `Post` and no `Landing`: no clause stops
  an abort there. `ScopeWait` and the scope body locals end before `Exit`. On an abort
  path the chain of the scope body cancels and joins its tasks (`UnwindValue` of the
  `ScopeCap` local: `joined_at` of each task of the scope, V084).

**Abort destinations.** Each node `P` with `can_abort()` has a set of destinations:

- a perform through the capability of a local handler `h` aborts to `h` if a clause of
  the operation can end with no resume point, and past `h` to each destination of the
  clause summary (`aborts` part);
- a perform through `Row(E)` aborts past the function;
- a call or a resume aborts to each local handler `h` that its summary performs through
  (after the resolution of `CapArgs`) whose clause can end with no resume point, and
  past the function if its summary performs through `Row`, can fail, can be cancelled, or
  has an `assert`;
- `Join`, `ScopeWait`, `Fork`, `Scope` and `Assert` abort past the function when the task
  is cancelled: a cancel ends the task, and no handler stops it.
- A child failure at `Join`, `Fork` or `ScopeWait` is `Fail.fail`, raised through a
  capability environment: the environment at the node for `Join` and `Fork`, the
  environment of the `Scope` site for `ScopeWait` (the interpreter raises it with the
  `henv` of the scope record, `scope_fail_unwind`). So its destination is the local `Fail`
  handler of that environment, with its `AbortValue` (a clause of `fail` cannot resume,
  W0504), or past the function through `Row(Fail)`. A failure in the body of
  `with_timeout` and a timeout resolve `Fail` the same way at the call (5.31). The old
  lowering has this rule in `raise_here`.
- A child failure also stops the code of its scope at each other node that can wait: an
  operation of the runtime (`sleep`), or a call of code that can wait (ADR 0010). The
  destination is that of `ScopeWait` of the scope. Each scope with a task around the node
  counts, up to the function or the closure (`frames::open_scopes`, hole hunt round 43).
- The clause of `Fail` for a child failure runs after the code of the scope unwinds: its uses are also uses at the last
  node of the unwinding of the scope body (`Handlers::stop_uses`, hole hunt round 46) or, if the scope is in
  a callee, at the first node of the cleanup code after the call (round 47). A `fork` is as a call here: its abort path
  has a `FrameEnd` node, where the frames of the branches end (round 48).

The fact generator makes one copy of the cleanup chain of each frame between `P` and a
destination for that destination (`NodeKey::dest`). An abort to `h` never reaches the
cleanup of the frames outside the handled body of `h`. Then:

- `unwound_at(V, Q)` holds exactly on the cleanup nodes of the frames that the abort
  leaves;
- `spared_at(V, P)` holds for each variable `V` live at `P` that no cleanup chain of a
  destination of `P` finishes. This is the meaning that ADR 0005 states, as a fact of
  the CFG (OR4, OL-R2c-1, V116, V074, V084, V086, V088, V089).

An abort edge that the summary says cannot occur is not emitted. The IR keeps the block
(the builder writes every edge that a kind of terminator can have).

As built (plan stage F7, `crates/weft-sema/src/factgen/frames.rs`, `nodes.rs`):

- `frames::destinations` gives the destinations of each terminator: `Dest::Past` or
  `Dest::Handler { handler, value }` (node destination id `2 + handler`). A `Call` of a
  function item takes them from the `aborts` part of the summary of the callee: an effect
  through `Row` resolves in the capability environment of `CapArgs::Lexical` (the first
  environment of the chain that adds the effect; a handled body that opens it names its
  handler), `raises` resolves `Fail` there, `assert` goes past; `CapArgs::Root` goes past.
  A call of an intrinsic, of a function value or of a function with no summary goes past
  and to the `Fail` handler. `Join` and `Fork` go past (a cancel) and to the `Fail`
  handler of the environment of the body (a child failure); `ScopeWait` the same with the
  environment of the `Scope` site. A `perform` through a local capability goes to the
  handler of its effect in the environment of the body. `Assert`, `Scope`, `Handle`,
  `Resume` and a `perform` through `Row` go past.
- A capability of a closure environment counts as one of a caller (past the function)
  until stage F11. A `perform` through a local handler counts as an abort with a value
  until stage F15 finds the clauses that can end with no resume point.
- A terminator with no destination has no abort edge: a call of a function whose
  summary cannot abort keeps its cleanup block in the IR, but the facts have no path to
  it. `may_abort(n)` holds exactly when the node has a destination.
- The node table copies each cleanup block once for each destination whose abort reaches
  it, and makes the abort phases of each terminator for each of its destinations
  (`AbortValue` for a destination with a value, then `FrameEnd(d)` for a call). The
  templates run on each copy with the state of the block.
- The summary part `aborts` has `Abort::Assert` for a body with an `assert` or a call of
  a callee with one (`sig::Inferred::assert`; the `EffectSig` of today has no part for
  it, so `weft-gate sigdiff` does not see it).
- Not yet: the splices to the site (F14, F18), `Landing` and the template of
  `AbortValue` (F15), and `spared_at` (F15). With only `Past` in group A, no variable is
  spared, so `spared_at` is empty, which is sound (it only removes errors).

**Re-entry edges (`multi`).** Let `P` be a node with `multi_at(P)`. Its continuation
holds the frames from `P` up to its destination. For each such `P` the fact generator
adds:

```text
end of the copied region ──► P.Copy ──► P.Ret
```

The end of the copied region is `n.Post` of the `Handle` of a local handler `h` (after the
clause code between two resume points), or the `Return` of the function for a capability
of a caller (OL-R2a). `P.Copy` emits `rebound_at` and `empty_at` for each variable whose
places are all in the roots of the copied frames: the copy of the machine
(`copy_frames`). A variable that points outside keeps its state, so a reference that the
first run invalidates is invalid in the second run (ADR 0005; J4 stays rejected). A tail
move of an upvar local is on the cycle (O3-14). One-place instances are off on each node
of a cycle, re-entry edges included (V097).

**The entry of a component, and instantiation.** A closure or a clause component starts
at the entry of its body. Its parameters, its environment and its continuation bind
there (`rebound_at`). A linear capture by move is a field of the environment, so a new
value of it inside the closure is `overwritten` (S002). The interface roots of the
component (`Arg` roots of its environment fields and reference parameters) are made
concrete when its facts are emitted: each `Arg` root stands for the union of its actual
places over all run nodes of the body, and for `a place of a caller` if the body can run
where the analysis cannot see (a returned or stored closure, an unknown callee). So the
spec sees the real aliasing between two captures or two parameters inside the closure.
The summary (6.7) stays in interface terms.

As built (plan stage F11, `factgen/mod.rs` `emit_parts`, `closure_summary`,
`emit_closure`; group C was a preview with `--groups ABC` until stage F13 puts it in
the default set):

- A closure body is a component of the `FnFacts` of its function: a node `closure entry`
  (its parameters and the `E` variables of its `ByMove` captures bind there, `rebound_at`,
  `empty_at`, `points_into`), then the nodes of its blocks, with its own abort
  destinations. No edge joins it to the function: its effects reach each run node through
  its summary.
- The fact generator makes each component twice. First the summary of each closure (an
  inner closure first: a maker has a lower id), from facts of the body alone in a scratch
  table, in the terms of its interface: a `Kept` capture `env.k` is the `Arg` root
  `Capture(k)`, a `ByRef` capture `env.k` points into it, a `ByMove` capture is a part of
  the environment root `env`, and the references in the value of a capture point into
  `CaptureHeld(k)` (one level) and `CaptureDeep(k)` (each deeper level, a wildcard), as
  `Param(i)` and `Held(i)` do for a parameter. The parameters after the environment have
  `Param` roots. A capture or a by-value parameter of the type of a type parameter has these
  roots too, because the type can be a reference; it is no function value of the closure. Then the function body, with the closure summaries at its calls. Then
  each closure body, *instantiated*, into the tables of the function: a `Kept` capture is
  the place of the variable of the maker (α of the source of the capture, through the
  makers), a `ByRef` capture points into the value root of its variable, and the analysis
  starts from the join of the states of the maker before each terminator and before each
  closure literal (the values that the maker has where the closure can run: at a call of
  it, or after the return of a closure that leaves). So a change of one capture and a
  reference into another capture of the same variable are visible in the body (the alias
  test), and the variables of the maker (`S(x)`) carry the uses. No edge reaches the
  component from `n0`, so the `bound_before_use` lint of the proof link does not read it.
- The parameters of an instantiated closure keep their `Param` roots: the call checks its
  arguments against the places that the closure changes (`call_mut` with the root
  `STORED` for a capture, W0312), as for an item.
- A whole new value of a `Kept` capture in an instantiated body is a new value of the
  variable of the maker (a strong update, `rebound_at` of `S(x)`): `|| { r = grow(w) }`
  does not use the old `r`.
- The `E(c, k)` variable of a `ByMove` capture `k` (`vars.rs`) has the flags of the type
  of the capture (also `immovable`: a move of a `!Move` capture in the body is W0604); a move of the capture moves it (`moved_at`, `moved_part` and
  `rest_linear` for a part), so the captures are apart. The environment local has no `S`
  variable.
- The summary of the function body reads only the nodes of the function component (the
  closure components come after them, `Emitted::entry_nodes`), and the aborts (a failure,
  an `assert`) of the closure summaries that it applies at its calls.
- A view of an environment in a nested body (`u.k`, 5.1.7) and a capture of a capability
  or a continuation are groups D and E: `Later`.
- The `E` variables of a closure body end at its `Return` (`scope_end`: a linear
  capture that a path does not consume is W0601 there, F11-L1) and at its
  `UnwindExit` (`unwound_at`: the unwinder finishes the owned cells).
- The parameters of a closure body have `Arg` roots (not `Param`): W0703 checks the
  places of the function, and a change through a parameter of a closure is a change of
  a place of its caller, checked at the call (F11-P1).
- The borrow `t := &x` of a `ByRef` capture reads no place field of `x`: the call
  uses the `U` variable of each place field that the closure reads (part `reads`),
  because the closure component does not see where the maker gives the field a value
  (F11-U1).
- A capture that the closure rebinds (part `rebinds`) gets its new value at the `Ret`
  node of the call: the change of the capture at `Main` is no `overwrites` of it.
  The changes and lends that the body makes after a rebind, on some path (part
  `late_muts`, the nodes after the rebind nodes of the component), are at `Ret`
  too, for each place that overlaps a place of a new value: `|| { r = &v[0];
  v.push(3) }` makes `r` invalid after the call (hole H1 of the review of the ABC
  preview, F12-fix). A change before the rebind stays at `Main` only.
- A function with a function value in its signature and no stated row has no summary
  until stage F12 (`callgraph::summary_of`). W0701 took the row of the old inference
  for it (`Inference::old_rows`), which adds the effects of the closures that the
  function makes. A function that returns a closure inside a struct has a summary with
  no row for the closure: its W0701 waits for F12. From plan stage R0i each function
  with IR has a summary (`summary_of` fails only for a function with no signature), so
  `old_rows` is gone.

As built (plan stage F14, `crates/weft-sema/src/analysis/clause.rs`,
`factgen/handlers.rs`; group D is a preview with `--groups ABCD` until stage F17
puts it in the default set):

- The splice. The handled body of a `handle` is part of the component of its site
  (`handlers::spliced`, `NodeTable::splice`): an edge from `Main` of the `handle` to
  the entry of the handled body, from each `Return` of the handled body to `Exit`,
  then `Post` and the next block. The end of the cleanup chain of the handled body
  for a destination past the handler goes to the copy of the cleanup block of the
  `handle` for that destination; a `handle` takes the destinations of its handled
  body that are not its own handler (`Frames::of_bodies`). The end of the cleanup
  chain for its own handler goes to the `Landing` node, then to the next block.
- The analysis runs the handled body in the transfer of the `handle`
  (`clause::handle_run`), from the state before the `handle` and the capability. A
  perform through the capability of a local handler runs the clause of its
  operation up to its resume points (`clause::perform_run`), with the parameters
  bound to the values of the arguments: the state after the perform is the join of
  the states at the resume points, and the result is the join of the values that
  the clause gives to `resume`. When the handled body returns, the code of each
  clause after its resume points runs from the state at the end of the handled
  body (the locals of the clause from the state at the resume point), with the
  value of the handled body (and of a clause that resumed) as the result of
  `resume`. The state after the `handle` is the join of the end of the handled
  body, the ends of the clauses after a resume, and the ends of the clauses with
  no `resume` (the abort to the handler). The value of the `handle` is the join of
  `_0` of the handled body and of the values of the clauses.
- The clauses in the facts. Each clause body is a component of the facts of its
  function (node `clause entry`), as a closure body is: its parameters have `Param`
  roots of the `Arg` kind (`decls::clause_params`), and its upvar locals are the
  places of the site (the tables are shared). Its analysis starts from the join of
  the states at the performs that run it (`clause::Info::seeds`); a `Resume` there
  gives back the value of the handled body, and the other locals get the state at
  the end of the handled body (`clause::resume`).
- The `pre` and `post` parts are projections of the facts of the nodes of the
  clause, in the terms of the site (`handlers::project`), not summaries in the
  terms of an interface (deviation from 6.7: a clause runs only at nodes of its
  component, and its upvars are places of the site). The nodes of a clause from
  its entry up to and with its resume points are the `pre` part; the nodes after
  them are the `post` part. Each perform gets the facts of the `pre` part with σ of
  the perform (a place below a parameter of the clause is a place below the
  argument; a place of a local of the clause stays in the clause): `uses`,
  `moved_at`, `moved_part`, `rest_linear`, `overwrites` (also for a new value of a
  local of the site: the clause need not give it on each path), `unset_at`,
  `mutates_at`, `lends_mut`, `reads_at`, `releases_at`, `performs_at`,
  `escapes_at`, `may_abort`, `multi_at`. A change gets `call_mut` with the root of
  the parameter, or the root of the clauses of the capability for a place of the
  site, against the `call_arg` of each argument (W0312, as a call, F3 and V035). A
  run node in a clause is projected before the runs of that clause. `Post` gets the
  facts of the `post` part with the join of σ of the performs. A variable outside
  the clause that points into a parameter of the clause points into the places of
  the arguments too (`keep = x`). The W0204 store check maps the places of the
  parameters of a clause the same way (`handlers::map_stored`).
- `resume`. A `Resume` of a clause uses its continuation (and moves a `once`
  one, W0501) and has `resumes_at`. Until the continuation summary of stage F16,
  the rest of the handled body at a `Resume` is the set of the nodes of the handled
  body that a perform of the clause reaches, with `Exit` and `Post`: the `Resume`
  lends each place that they change and frees each place that they free; a change
  or a free of a place that a parameter of the clause points into (or of the
  handle of an `rc` object that the argument depends on) is a change or a free of
  the parameter (a change above it across an unstable step frees it). `Handle`
  gives `body_multi` if a node of the handled body has `multi_at`. As built (plan
  stage R0c): a run of the clause in the body of a task that W0314 rejects runs on
  another task, so it starts no part of the region (6.9, W0314).
- Handlers in closure bodies (plan stage R0d). The bodies of a closure are the closure
  body and each handled body, clause and scope body whose root is the closure body
  (`alpha::unit_root`: the parent chain up to a function, a test or a closure body;
  `factgen::closure_units`). A handled body splices into the closure body as into a
  function body: the facts of the summary of the closure (`closure_summary`) and the
  instantiated facts in the component of the function (`emit_closure`) add the nodes of
  each body that splices into the closure body and the splice edges, with the abort
  destinations of `Frames::of_bodies` of the bodies of the closure. The analysis of the
  closure body runs each `handle` as in a function body (`clause::handle_run`), with the
  re-entry edges of the rows of each spliced body and the cycles of the handlers of the
  closure (`Cycles::add_handlers`). Then the facts of each clause of the closure come
  (`emit_clause`, from the states that the analysis of the closure body found), and the
  passes over the clauses run on them: `project`, the owners of the roots,
  `continuations` and `late_uses` in the facts of the summary; in the component of the
  function the tables of the handlers of the closure go into the tables of the function
  (`merge_handlers`: runs, resumes, ids, `Exit` and `Post` nodes, landings, wait tasks,
  W0314 bodies), so the passes of the function cover them. A closure that a clause of
  the closure makes starts from the states of that clause. A nested body names the
  environment of the closure through an upvar local: `alpha::env_capture` follows the
  upvar chain to the environment local, and the tests of the instantiation
  (`kept_whole`, `place_value`, `in_interface`) read the root of the body. The function
  facts do not frame or emit a body of a closure (`framed` and the clauses of the
  function skip them). A run of a clause of an inner handler in a closure body maps to
  the node that runs the closure (`Region::starts`).
- What the summary of such a closure carries, in the terms of its interface: the
  changes, reads and lends of the code of each clause at the nodes that run it (the
  `pre` part at the perform, the `post` part at `Post`), with σ of each perform; the
  effects that leave the closure (`escapes_at` of the facts, also of the clauses); a
  perform through a captured capability (part `performs`, `Cap(k)`), also from a
  handled body or a clause of the closure; the aborts of the nested bodies
  (`summarize::nested_aborts`: an `assert`, and a failure of a callee unless the `Fail`
  handler of the call is a handler of the closure, whose clause cannot resume, W0504);
  part `multi` from the `multi_at` rows (5.20); the runs of the values of the interface
  in a clause, each `many`; a reference into a local of a nested body as a place of the
  frame (`closure_place`). W0313 of a handler in the closure body comes from the
  instantiated facts, as in a function body (`clause::Escape`).
- A captured capability in a closure that a closure makes (plan stage R0d, the reason
  "a capability or a continuation in a closure"). α of a `Cap` field of an environment
  is the place of the field (a part of the environment root, as for a `ByMove`
  capture), and its value holds that place as a capability value (`factgen::env_value`).
  A run node in the closure body that applies a summary with `Cap(k)` whose σ is such a
  field (`clause::env_cap_of`) is a perform through the capture of the closure body
  itself: the summary of the closure body gets `Cap(j)` (`apply::main`), and the node
  that runs it runs the clause; in the instantiated facts the run node runs the clauses
  of the handler of the capture (`captured_calls`, also for a late run at `Ret`). A run
  of a function value in a closure body is a row of `add_captured` (E2) when a closure
  that the body makes captures a capability of a `multi` handler again
  (`frames::recaptures_multi`). A perform through a captured capability reads its field.
  A `Kont` capture stays with the old pipeline (stage R0g).
- Covers and a sparing rule of plan stage R0d. (1) A handled body or a clause that moves
  a value out of the environment of its closure lends that place at the node: the
  machine takes the value out of a frame below (A3 of the summary oracle). (2) A `Kept`
  source of a closure literal through a reference (`*env.k`) reads the reference, also
  in a program with tasks. (3) The timeout of `with_timeout` unwinds the frame of the
  block first, then the clause of the local `Fail` handler runs: the reads and the
  changes of the clause are at the `UnwindExit` nodes of the block too
  (`handlers::timeout_unwind_nodes`). (4) `Post` of a `multi` handler runs the rest of
  the handled body again; if no node of the handled body (or of a body that splices into
  it, before the projection of the clauses: a node that runs a clause of another handler
  counts) can abort in the facts, the values outside the handled body are spared at
  `Post`, as at a perform of the handler (ADR 0005; `handlers::quiet_reruns`, issue
  #57). The static destinations count each run of a function value as an abort past
  the function; the facts have the summary of the value. The `resume` itself still can
  abort (ADR 0005), so a value inside the handled body that is live across it stays
  W0602.
- The frames of the clauses end at `Post` and at `Landing`: `releases_at` of the
  roots of the locals of the clauses (`K(h)` of 6.3 in this form).
- Parts of stage F15 in a first form: the value of the `handle` binds at the
  `AbortValue` node of an abort to its handler (the value of the clause where it
  ends with no `resume`, with the values of the arguments of that perform); the
  `Landing` edge; `spared_at` of each variable outside the handled bodies at a
  perform whose aborts all go to local handlers, if no node of the `pre` part can
  abort (other than a `resume`). As built (plan stage R0z Z3, fix 1): a function value
  is a candidate too, not only a linear or `!Move` one. A `once` closure outside the
  handled body of a local `multi` handler is not copied by its resume (no W0503), and
  each run of it moves it, so a second run of the rest of the handled body moves a moved
  value (W0502). Its flag `once` comes after this pass (`not_many`), so each function
  value is a candidate, and `prune` keeps the rows of the variables that a rule reads. A
  continuation and a value that holds a `once` value in another way (an `Rc` handle)
  are no candidates: the facts do not see a second `resume` or a second run through a
  handle in the second run of the rest, so W0503 stays for them.
- A call in a handled body that performs through a local handler (or fails to a
  local `Fail` handler) runs the clauses of the handler: the analysis runs each
  clause up to its resume points with plain parameters, and the call node gets the
  `pre` part with no σ, `performs_at`, and no `escapes_at` of the effect. This
  needs operations with no reference in their parameters and results
  (`clause::plain_ops`); else the program is not in scope. A call of a function
  value does not run a local clause: the effects of a function value resolve where
  it was made (the interpreter agrees, a run prints the outer handler).
- A parameter of an operation with an `in` place (R3RT7): the op gives the place
  (`OpDef::places`, resolved after the signatures, with no diagnostic: the old lowering
  does not use it). At a perform through a local handler, the argument of such a
  parameter has the root of the parameter of its place in `call_arg`, and a change
  through it in the clause has that root in `call_mut` (`ClauseRun::ins`): an aliased
  argument inside the place is no W0312, as for a function. `param_in` and `arg_at`
  give W0203 for an argument outside the place (`handlers::check_in_places`, the
  checks of a call). O3-7 (a function value that an operation gives to a local
  handler) is not done: the program is not in scope (stage F16, with the closures of
  the clauses).
- A clause that aborts past its handler (to a handler outside the clause, or past
  the function; a `fail` in a clause) aborts at the node of the handled body that
  runs it: that node gets the destinations of the clause, and the frames of the
  handled body unwind too (`Frames::clause_aborts`). The cleanup chain of the
  handled body then goes on in the cleanup chain of the site, as for its own aborts.
  The analysis gives the edge the state at the perform, not the state of the clause
  at its abort; the facts of the `pre` part are at the node, so a reference that the
  clause stores into a place of the site before it fails is in the facts (a later
  change of its referent is W0301). Stage F15 gives the edge the state of the clause.
- The fact oracle (8.5) follows the frames of the handled bodies and the clauses:
  each is a component of its site (`FactInput` gives their entry nodes). A frame
  that waits at a `handle`, or a clause frame that waits at a `resume`, checks the
  accesses of a callee (A3) and an abort that unwinds it (D4) with the nodes of the
  frame above it (the handled body). Above a clause frame, the nodes are the node
  of the handled body that ran the clause (the nodes of a clause are in the terms of
  its parameters). When the oracle does not know them (a clause that a callee of
  the handled body runs), it counts the check as not made
  (`FactReport::summary_skipped`, `abort_skipped`).
- `handler(H, E)` and the capability id come at `Main` of the first `handle` of a
  handler; `clause_performs(H, E)` for each effect that a clause lets leave the
  function. `footprint` is not given: the `pre` part gives the changes of each
  perform with its own σ (the rule of the spec would apply the changes of each
  perform at every perform, and the `post` part at the perform too).
- Not in scope until a later stage (the old pipeline checks the program): a
  handler of an effect with a `multi` operation, a perform through a captured
  capability, a `resume` of a captured continuation or in a body inside the clause,
  a handler in a closure body, a closure that a clause makes, a function value that
  an operation gives to a local handler, a call that runs a clause whose operation
  has a reference.

As built (plan stage F15, `factgen/frames.rs`, `analysis/clause.rs`,
`factgen/handlers.rs`; group D stays a preview with `--groups ABCD` until stage F17):

- Abort destinations. A clause *lands* if a path from its entry reaches a `Return`
  with no `Resume` on the way (`clause::lands`). A `perform` through a local
  capability aborts to its handler only if the clause of its operation lands; a call
  (or a child failure) only if a clause of the handler lands
  (`frames::destinations`). The handlers whose clauses a node runs are a separate
  list (`frames::clause_handlers`, `Frames::runs`): the clauses run there also when no
  abort goes to the handler, and their aborts past the handler go to the node
  (`clause_aborts`). So a clause that resumes on each path gives no `AbortValue`, no
  cleanup copy for the handler and no path to `Landing`. The node still has
  `may_abort` from the clause (its `resume`): each named effect can abort (ADR 0005),
  so W0602 holds there for the values of the handled body, and the values outside
  it are spared (`handlers::spares` takes the handled bodies of `clause_handlers`).
- The state of an abort edge. The analysis gives the `unwind` edge of a terminator
  that runs a clause the state of the clause where it aborts (`clause::AbortEdge`,
  taken in `analysis::edges`): the states at the ends of the clause with no `resume`
  and at its `UnwindExit` (`Ends::unwinds`), with no local of the clause. A `perform`
  through a local capability takes them alone; a call joins them with the state
  before it (the callee can abort too).
- Calls that run clauses whose operations take references (F3-2, M4). A parameter of
  the clause that can hold a reference points into the places that the call gives
  (`clause::given`): the wildcard places of the arguments (their places, the places
  that their references point into, the places behind those, the `rc` groups that
  their types reach) and the callee frame root `F(n)` if the summary of the callee
  says that it can give a place of its frame to an operation of a caller
  (`Summary::gives_frame`: a node that lets an effect leave the body gives a code of a
  caller a local, or a callee that gives its frame performs an effect that leaves the
  body, or the body runs a function value). The frame root then ends at `FrameEnd`
  and at each `FrameEnd(d)`. The frame root has a heap slot with the given places
  while the clauses run (a reference that the callee keeps in a local); the states
  that leave the runs do not have it. A change through a parameter of such a clause
  has, in `call_mut`, the callee root of the argument whose given place it is below
  (none for the frame or a group; W0312 as for a call). A call whose effects of the
  row all go to local handlers runs the clauses itself, so the operations lend no
  place there (`Sigma::local_ops`): only the lends of code of a caller other than an
  operation stay (`Summary::code_lends`, the inferred `lends`). At a `resume` of such a
  clause, a change or a free of a place at or below the base of a given wildcard place
  frees the parameter (the argument can be below the changed place,
  `handlers::through_param`). A closure literal of the component that runs no function
  value, performs only through captured capabilities and gives no reference to its
  caller (no result with a reference, no store) gives a parameter with no function part
  only the exact places that its performs read, not the wildcard places of its
  environment (`Given::exact`, `clause::sealed_run`, corpus program 376). This holds
  for a call of the closure and for a call of a callee that does not perform through
  its row and gets the closure as an argument. A store of such a clause of a reference
  into the callee frame root behind a reference parameter or into an `rc` object is
  W0204 (the local of
  the callee ends at the end of the call; `Stored::clause`). Not in scope (stage
  F16, `clause::GIVES_BACK`): an operation with a function value or a value of a type
  parameter, and a result with a reference whose clause can resume (the continuation
  summary).
- The parameters of a clause in its own facts point into their roots and into the
  places of the arguments of the nodes that run it (`Info::params`). So a version of a
  part of a local of the site that the clause writes (`h.0 = r`) is current after the
  perform (F15-PART, an old hole of F14). A row of a change at a place of an argument
  at a node that also changes the root of that parameter is the same change: the row
  of the parameter maps it (no W0312 of the clause against its own argument).
- A clause that can run more than once in one run of the handled body (two nodes run
  it, one node in a cycle, also through the `handle`s on the way, or in a clause of
  another handler that can run more than once: `Frames::runs_twice`) runs its code
  after `resume` once for each run: `Post` and `PostAgain` both get the `post` part,
  and the frames of the clauses end at each (F15-TWICE: a move there is a second move).
  Stage F16 replaces `PostAgain` with a cycle `Post` → `Copy` → `Post`.
- An abort to a local handler: each local of the body of the terminator that a closure
  captures (`Kept`, `ByRef`), that can hold a reference, and that no path from the entry
  to the terminator assigns binds at the `AbortValue` node (`rebound_at`, `empty_at`;
  `handlers::unbound_at_aborts`; as built C1.4b, the prune puts these rows on one chain
  of nodes for the aborts that lead to one node, 6.2). The analysis joins the values of a closure local of
  the site over the paths, so after the `Landing` a run of a closure that the handled
  body made later used a local that the path never bound (D-NEWFP of the F14 preview:
  `s5r/p/scale400.wf`, `S5a/x/p/scale_ops.wf`). The same class with no handler (a
  closure made in a branch or a loop, run after it: `let f = ..; while .. { let r = &v[0];
  f = || print(r) }; f()`) is a false positive of group C in the default pipeline too;
  stage F15 does not change it.
- A closure that the handled body makes keeps the values of the locals of the handled
  body that it captures after the `handle` (`clause::captured_locals`,
  `State::keep_value`): a run of it after the `handle` reads their places (the summary
  oracle failed on `sf1`).
- Not yet: the `gen_kill` lint holds on the M3 and F3-2 facts
  (`crates/weft-check/tests/ir_handlers.rs`), but a version of a part or of a heap slot
  binds at each node where it is not current, also at a node that invalidates it (also
  in the default pipeline: `h.0 = &v[0]; h.0 = &w[0]; v.clear()`).

As built (plan stage F16, `analysis/clause.rs`, `analysis/mod.rs`,
`factgen/frames.rs`, `factgen/nodes.rs`, `factgen/handlers.rs`; group D stays a
preview with `--groups ABCD` until stage F17):

- `multi` handlers. A clause *resumes twice* if its continuation is `multi` and a
  path from its entry passes two `Resume`s (or one in a cycle), or a body inside the
  clause can resume (`clause::resumes_twice`); a handler of such a clause is
  `clause::multi_twice`. `Handle` `Main` gives `clause_multi` of its capability, so
  each node that runs the clause is a `multi` point (W0503 by the rule of the spec).
  A `Perform` of a `once` operation through a local handler gives `performs_once_at`
  of the capability at its `Main` node: the clause of the operation has a `once`
  continuation, so the node is not a `multi` point and has no re-entry edge
  (`clause::runs_twice_at`). A call or a run of a function value gets no such row: it
  can perform each operation, so it stays a `multi` point.
- Re-entry edges of a local handler. The nodes of the handled body (and of the
  handled bodies that splice into it) that run such a clause
  (`Frames::reentries`) get a `Copy` node: `Post` → `P.Copy` → `P.Ret`. The clause
  code between two `resume`s runs at `Post` (the `post` part), then the rest of the
  handled body runs again. A node in a closure inside the handled body is not in
  scope; a node in a clause inside it is (stage R0k-c2, below).
- Re-entry edges of a handler of a caller (OL-R2a). A node that can wait at a
  `multi` operation of a caller (`frames::row_multi`: a perform of a `multi`
  operation through the row; a call whose summary performs one through the row that
  no local handler handles, or runs a function value, or is `multi` for another
  reason; a call of a function value that can perform the effects of the caller)
  gets a `Copy` node with an edge from each `Return` of the function (or closure)
  body: `Return` → `P.Copy` → `P.Ret`. Only in a program that declares a `multi`
  operation and a handler: with no handler (group D off) the facts do not change.
  A perform in a closure through a captured capability of a handler that can resume more
  than once is such a node too (`frames::captured_multi`), and so is a run of such a
  closure in a closure (`frames::captures_multi_again`).
  A node in a clause has the re-entry of stage R0k-c2 (below).
- The `Copy` rule (`handlers::copy_node`). The copied frames are the frames of the
  handled body (local handler) or of the function (handler of a caller), with the
  handled bodies that splice into them, and the callee frame of a call. Each variable
  of a local of these frames whose value before the node points only into them
  (or that has no value there) gets `rebound_at` and `empty_at` at `Copy`; a linear
  value gets no `empty_at` (its copy is linear, W0503 at the node). The variables of the
  captures of a closure get `rebound_at` too. A variable that
  points outside keeps its state (J4), and a second variable has its value at the
  operation (D-COPY-REFS, below). At the `Copy` node of a call the changes and
  the frees of the call apply again (the callee runs its code after the perform
  again), and the linear value that the first run gave to the destination of the
  `handle` ends (`moved_at`): it went to the `resume` of the clause. `Exit` moves a
  linear `_0` of the handled body.
- A clause that runs more than once in one run of the handled body (F15-TWICE) runs
  its code after `resume` at `Post` once for each run: a cycle `Post` → `Copy` (of
  the `handle`) → `Post`, in place of the two-run node `PostAgain`.
- The analysis runs the handled body again from the block after each such node
  (`clause::handle_run`): the locals of the handled body get their values at the
  node, the locals of the site the values at a later `resume` of the clause code
  after its first resume point, and the destination of a perform the values of the
  later `resume`s too; the runs go on until these states do not change
  (`MULTI_ROUNDS`; a node in a handled body inside the handled body gets its seed
  through `Handlers::extra`). The analysis of a function or closure body runs the
  code after a node of `row_multi` again from the state of the node and the heap
  slots of the `Return`s (`analysis::run`). The state of each re-entry goes to the
  `Copy` node, and to `Ret` and `FrameEnd` of the node (joined with the state of
  the first run), for the versions of the part holders.
- One-place instances are off on the cycles of the re-entry edges
  (`Cycles::add_handlers`, `Cycles::add_rows`; V097).
- Captured capabilities. A closure that captures the capability of a local handler
  (`CaptureMode::Cap`) and performs through it: in the closure body the perform is an
  operation of a handler outside the closure (the template of a perform through the
  row, with no `escapes_at`), and the node also runs the code of the clause before
  its resume points (a `ClauseRun` at the node, so a reference of the closure across
  the perform sees the changes of the clause). The summary of the closure performs
  through `Cap(k)` (`FnParts::cap_performs`): no `escapes_at` and no `multi` at a run
  node; σ of the capture is the capability root. A node of the handled body (or of a
  handled body that splices into it) that can run a function value
  (`frames::runs_values`) runs the clauses of each handler whose capability a closure
  captures (`clause::captured_handlers`): its destinations and `clause_handlers` have
  the handler, and `clause::call_clauses` runs the clauses there, with the places that
  the arguments and the value reach and the frame root of the run node
  (`clause::given_value`). The clause also gets the places below a parameter of the
  closure that the closure gives to the operation (part `Summary::gives`, exact places:
  `let f = |p| { put(p) }`), or each place that the arguments reach if the closure gives a
  place of its frame, or if the value is code of a caller. The clauses also get the places that the summaries of
  these closures read or change at the node (`clause::cap_given`: a capture by
  reference gives a place of the variable), also at a call of a callee that runs the
  closure. The closure gives its frame (`Summary::gives_frame`) only if a perform
  through a captured capability gives a place that is not a place of its interface.
  These places are exact places (not wildcards): the perform lends them, so a
  reference that the clause keeps into one of them stays valid at the lend. A
  closure that captures a capability or a continuation is nonportable: code of a
  caller that can run it on another thread is stage F18 (W0314). A run
  of such a closure at a node that does not run the clauses of its handler (the
  capability left its handler, W0313) is not in scope until stage F17, and so is a
  closure that captures the capability and leaves the `handle` (in its value, in a
  local of the site or in a heap slot).
- Closures that a clause makes. The clause bodies come before the closure bodies in
  the facts of a component (`emit_parts`), and a closure that a clause makes starts
  from the join of the states of the clause before its literals and terminators. A run
  of such a closure at a node outside the clause (a closure that the clause gives to
  the handled body through `resume` or a place of the site) is not in scope
  (`clause::runs_with_maker`).
- A function value that a perform gives to a local handler (O3-7). The parameter of
  the clause holds the function values of the arguments of the performs
  (`Info::params`, with the linear flag at the entry node of the clause), so a run
  of it in the clause applies the closure there, and its changes reach the perform
  (before `resume`) or `Post` (after it) with the code of the clause. A change at a
  node of the clause that runs parameter `i` has the root of argument `i` of the
  perform (`fn_arg`), and the places that the environment of the value reaches are
  call arguments of the perform with that root: a change of the clause itself there
  is W0312, as for a call; the closure does not conflict with itself.
- The heap slot of a callee frame that a call gives to its clauses holds only while
  the clauses run: the records that outlive the runs of a clause (the seed of the
  facts of the clause, the states at its resume points for the code after them, its
  ends with no `resume`) do not have the slots of the frames of the calls in the
  handled body, also in a nested run of a clause of another handler
  (`Handlers::frames`).
- `body_multi` counts a node that runs a clause of a `clause_multi` capability as a
  `multi` point.
- A `resume` of a clause `X` of `h` is a `multi_at` node when the handled body runs
  a clause `Y` of `h` after a run of `X` (a run node of `Y` that a run node of `X`
  reaches, `ClauseRun`), and `Y` has a node that can resume a `multi` continuation of
  a handler outside `Y` (a `multi_at` node, or a perform of a `clause_multi`
  capability whose handled body is not inside `Y`; `copied_resumes`). The run of `X`
  waits in its `resume`, and the copy of the run of `Y` holds its frame too (W0503 at
  the `resume`, `270_rerun_clause_copy`). A clause that no later run runs does not
  count. The tables of the facts (`CopyCx`) are made one time for each function,
  and one search back from the run nodes of the waiting clauses finds the run nodes
  that a later run follows. So the work for each handler is linear in its handled
  body (the `handlers` shape of `scale.rs`).
- `Post` of a `multi` handler spares the variables outside the handled bodies that
  an abort of a re-run of the handled body unwinds (`Frames::rerun_spares`): a
  `resume` in the clause code after the first one runs the handled body again
  (OR4).
- The fact oracle does not follow a copied frame of a continuation (its frames have
  `uid` 0). The summary oracle does not check the clause frame directly below the
  copied frames (it resumes them again: the facts give the accesses of that run to
  the re-entry nodes), and a clause that an op of a copied frame runs has no known
  site.

As built (plan stage R0k-c2: the re-entry of a clause frame, D5 and C8; the design note
of the stage in `docs/plan/core-ir.md`):

- The forms. A clause (or a body that splices into it) performs a `multi` operation of a
  handler of a caller (D5), or a node of a clause inside the handled body of a local
  `multi` handler runs a clause of that handler that can resume more than once (C8). A
  later `resume` runs the rest of the clause again from a copy of the frames
  (`copy_frames` of the machine): each copy of a clause frame has a continuation record of
  its own, in its state at the row (E6).
- The rows of a clause (`frames::clause_rows`): the rows of the clause body and of the
  bodies that splice into it, where they run (before the first `resume`, `pre`, or after
  it, `post`). A node that runs a clause with a `pre` row waits at the operation too: it is
  a node of `frames::row_multi` (`frames::runs_row_clause`), with a `Copy` node and an edge
  from each `Return` of the function, and edges from its `Copy` node to the `FrameEnd`
  node of each abort destination (`NodeTable::copy_abort_edges`: the rest of the clause
  can end with no `resume` or abort). A `handle` with a `post` row gets a `Copy` node of
  copy `ROW` with an edge from each `Return` of the function and an edge to its `Post`
  node (`NodeTable::post_row_edges`).
- The facts of the clause (`emit_clause`): each row of the clause gets a `Copy` node with
  an edge from each `Return` of the function or closure that the clause runs below
  (`handlers::clause_chain`: the clause frames up to that body). For C8 each such node of
  the clause gets an edge from `Post` of the `handle` of the local handler
  (`NodeTable::clause_reentry_edges`, `handlers::local_chain`).
- The `Copy` rule (E5): the copied frames are the frames of the function (or of the
  handled body of the local handler) and the frames of the chain of clauses
  (`handlers::copy_node`, `chain`). A variable whose value points only into them gets
  `rebound_at` (and `empty_at` if it is not linear): its place is owned and copied, so a
  reference into it is valid as at the row. A variable that points into a shared place (an
  `rc` group, a place of a caller, a place of a frame above the handler) keeps its state,
  the state after the previous run. The `Copy` nodes of a clause are not code of the
  clause at the node that runs it (`clause_nodes`).
- The analysis. A row of a clause below a function body gets the heap slots of the
  `Return`s of the function (`clause::Handlers::row_heap`); its normal edge joins them
  (`analysis::edges`), in each run of the clause. The run of the facts of the clause
  runs again from the block after the row with the state of the row and these slots
  (`analysis::run_rows`, the second seed). A C8 node joins the values of the locals
  outside the handled body at the later `resume` and the heap
  (`clause::Handlers::row_join`).
- E7. A value that is not `many` and that is live across the row in the clause frame is
  W0503 at the row; in the frame of the function it is W0503 at the node that runs the
  clause (`multi_at`); a linear value gets no `empty_at` at the `Copy` node.
- The fact oracle (A4 of re-entries, `FactOracle::note_reentries`, `reentry_copy`): at a
  `multi` operation, each followed frame of the continuation keeps the references of its
  locals and the `Copy` nodes of the frames of its component. At each copy of the frames
  (each `resume`), a reference into a copied cell (the `map` of `copy_frames`) whose
  variable points only into places of the copied frames must be bound again at a `Copy`
  node, and at a later copy a reference into a shared cell that an access since the
  operation ended must not be.
- Open, older than the stage (the re-entry of a function body has them too; closed in
  plan stage R0z Z2, below, but for the clause form of the precision loss). A precision
  loss: a reference through an `Rc` handle of a copied frame is invalid at the re-entry
  after the end of the handle in the previous run (a false W0301). A gap: the variable
  "the copy of the frame" of a call (D-MULTI-MID) points only into the places below the
  references that the call uses, not into the `rc` groups that they reach, so a change of
  such a group by the code of the outer clause between two `resume`s does not reach the
  reference of the copied callee frame.

As built (plan stage R0k-c2 fix 1: a parameter of a clause at the re-entry of a clause
frame; the finding of the review of R0k-c2):

- The gap. A parameter of a clause (and each variable of the clause frame that points
  into it) points into the `Param` or `Held` place of the clause. The `Copy` rule keeps
  the state of such a variable: the place is shared. But the code of the previous run
  changes the argument at the node that runs the clause, not the `Param` place: only the
  run node and the `resume` map the two places. So a `clear` or a `push` of the argument
  between two copies left the parameter valid (a read of a freed cell in the next copy).
- The rule (`handlers::reentry_args`, from `project`; the form after the second review of
  the fix). For each `Copy` node whose copied frames have clause frames
  (`handlers::ClauseCopy`, noted by `copy_node`), each variable `V` of such a clause frame
  that the node does not bind again and that points into a `Param` or `Held` place of its
  clause gets a shadow variable (`handlers::shadow`, named "the argument of `V`",
  `arg_shadow_name`). The shadow variable points into the places of the argument (σ of
  each run of the clause that is not `Post`, through `Mapper`, with the handle places of
  the `Rc` handles on the way), but not into a place that the node copies (a local of a
  copied frame, or the callee frame of the run node): there the copy is valid. These
  places are on shadow roots (one for each root of an argument, kind `Arg`). Each change,
  lend, free or moved part of a place of such a root at a node that a node that runs the
  clause can reach (forward on the graph) is also a change of the same place of its
  shadow root; so is the end or the move of the owner of the root there. A change before
  the first run, or on a path with no run (a loop that runs 0 times, the other branch of
  an `if`), does not count. The shadow variable never gets a new value: a later run of
  the clause gives it no new state, so a change after an earlier run stays
  (`fixes/r0kc2c/n04_loop_rebind_bad`, `n05_two_runs_rebind_bad`). Its uses are the uses
  of `V` that a `Copy` node that keeps `V` reaches before a new value of `V`: W0301
  there if the change can reach the `Copy` node. `V` itself does not change. An argument
  that is a place of a parameter of an outer clause of the chain maps again through the
  runs of that clause. A linear or `!Move` variable gets no shadow variable (E7).
- The `rc` form (`RC_ACROSS_ROW`, in `reentry_args`). For a row of a handler of a caller
  (D5), a variable of a copied clause frame that keeps its state and points into an `rc`
  group, or whose argument is in an `rc` group (`n19_rc_param_arg_bad`), makes the
  program pending: the clause of the caller can change the group through another handle
  between two `resume`s, and its facts do not see the reference. The error of the `ir`
  pipeline is final; with no error the old pipeline checks the program. A variable of the
  frame of the function has the same gap (older than the stage, as above,
  `n18_rc_handled_frame_bad`): it stays open. (Plan stage R0z Z2 removes this rule: the
  facts of the caller see the change, below.)
- The fact oracle (A4 of re-entries). At a later copy, a reference of a clause frame
  into a shared cell whose target an access since the operation freed or moved, or whose
  `Vec` buffer the access wrote as a whole (an unstable step), must have a variable that
  is invalid at a `Copy` node, or whose shadow variable is (`invalid(V, P)`: the checker
  with a use of each variable at each `Copy` node, `copy_invalid`). Another write above
  the target only must not bind it again. In the frame of a function the change can come from a clause of a caller
  between two `resume`s: the facts of the caller check it (D-MULTI-MID), so there the
  rule of R0k-c2 stays.

As built (plan stage R0z Z2 and its fixes 1 and 2: the `rc` groups of a copied frame
across a row; `handlers::copy_node`, `note_row_refs`, `copy_group_vars`, `rc_shadows`;
the summary part `row_refs`):

- The summary part `row_refs` (`summary::RowRefs`, fixes 1 and 2). The `rc` groups that
  a reference of a frame of the body holds across a node that waits at a `multi`
  operation of a handler of a caller (`frames::row_multi`, or a row that the analysis
  finds), each one with the first step of the place below the group root (`RowStep`;
  `None` for the whole group): the group places in the references of the values of the
  locals and of the heap slots in the state before the node (`handlers::note_row_refs`),
  and the part of a callee that is a function item. The flag `twice` (fix 2): a run of
  the body can wait at such a node more than once (a node in a body that is not the body
  of the function, a path from the node to such a node again on the IR blocks, or a
  callee with the flag). A run node of a function value or an intrinsic, a group that is
  not a definition, a callee with no part, and the start of the fixpoint
  (`RowRefs::Unset`) give `Any`. The part grows in the fixpoint (`Inferred::join`).
- The copy of the frame of a call, for the groups (`copy_group_vars`). The groups of a
  call are the part `row_refs` of the summary of a callee that is a function item, if it
  names them; else each group that the `Main` node reads, changes, lends or frees
  (`call_groups`). Two variables stand for them, each one with a shadow root (kind
  `Arg`, the name of the group) for each group, a place below the first step of each
  place of the part (fix 2: a change of another field of the object does not reach it),
  and only these changes on it:
  - "the copy of the frame that `f` runs": a new value where the copy of the frame is new
    (`Ret`, and the `Return` nodes for a handler of a caller), a use at `Copy`; each
    change of the group at a node of the function. Only where no later copy can follow
    a change of a clause after its last `resume` (`post_filter`, the invariant below), a
    `Post` node of the handler `h` gives only the changes of the part of a clause after
    its first `resume` that can reach a later `resume` (`before_a_resume`). Else a later
    copy can follow such a change: the callee waits at the row again inside the
    `resume` of the outer run of the clause (`fixes/r0z2/z21` to `z24`, `z26`), an outer
    `multi` handler copies the frames (`z19`, `z20`, `z25`), or the code of the caller
    after the call waits at the handler again (`z31` to `z40`, fix 3);
  - "the frame that `f` runs while it waits": no new value, a use at each `Ret` node of
    the call; only the changes of the parts of the clauses before their first `resume`
    at the `Main` node of the call (the clause changes the object, then resumes the frame
    that holds the reference into it).

  So a change of such a group by a clause of a handler of the function (before the first
  `resume`, or between two `resume`s, or after the last `resume` where a later copy can
  follow), or by the code after the call, is W0301 at the call
  (`fixes/r0kc2c/p08_rc_between_param_bad`, `n18`, `n19`, `fixes/r0z2/z01`, `z02`, `z05`
  to `z10`, `z15`, `z16`, `z19` to `z26`, `z28`). A group that the callee frame does not
  hold a reference into across the operation, or another field of it, gives no error
  (`z11` to `z14`, `z17`, `z18`, `z27`, `z29`, `z30`).
- The invariant of the filter (fix 3). A change after the last `resume` of a run `I` of a
  clause of `h` reaches no copy of the callee frame only if, while that frame lives, no
  other run of a clause of `h` or of a handler around `h` can start after the change and
  then resume a copy of the frame. A run of a clause starts only at a perform of its
  effect. So `handlers::post_filter` gives `h` only if each of these holds, and else no
  filter:
  1. the callee is a function item whose part `row_refs` names the groups with no
     `twice`, whose summary performs only the effect of `h` and effects that no handler
     of the program handles, runs no function value and starts no task, and the call
     waits at no row of a caller: the frame itself starts no other run;
  2. `h` is the only handler whose clause the call runs, and it can resume more than
     once;
  3. the call is in the handled body of `h` (the same body), each terminator that a path
     from the call reaches in that body is safe (`safe_term`: a jump, a branch, the end
     of the body, an `assert`, or a call of a function item whose summary performs only
     effects that no handler of the program handles, runs no function value, starts no
     task and is not `multi`), and no such path reaches the call again (a loop): the
     code of the caller after the call starts no run;
  4. each terminator of each clause of `h` is safe or a `resume`: a run of a clause of
     `h` starts no run of a handler around `h` that could copy it, and the frame, again.

  After the end of the handled body of `h` the frame has returned, so a perform there
  gives no copy of it, and a run of a clause of `h` that starts before the call resumes
  a continuation that has no frame of the call yet. The handle of `h` must be in the
  function that makes the call (condition 3); else no filter.
- Group identity. A group is the type of its objects (`Roots::group`); the fields of the
  group are apart (fix 2). A change of another object of the same type counts (`r0z2rev/p/f03_clause_other_obj_ok`: a false W0301).
  The facts cannot tell the two objects apart: the one-function form
  (`f05_same_fn_other_obj_ok`) is W0301 in both pipelines.
- The pending rule `RC_ACROSS_ROW` of stage R0k-c2 fix 1 goes: an argument of a clause
  in an `rc` group is an argument as the others, and a variable of a copied frame that
  points into an `rc` group keeps its state as in stage R0k-c2.
- A reference through a copied `Rc` handle. A local of a copied frame whose value points
  only into the copied frames and into `rc` groups, with at least one place of the copied
  frames (a reference through an `Rc` handle of the frame), is valid in the copy: the copy
  holds its own copy of the handle (`copy_frames`), so the end or a new value of the
  handle in the previous run does not end the object. So the `Copy` node binds its
  variables again (`rebound_at`, `empty_at`; `Handlers::rc_splits`). Each such variable
  `V` gets a shadow variable ("the `rc` object behind `V`", `rc_shadow_name`): it points
  into the group places of `V`, gets a new value where `V` gets one but not at these
  `Copy` nodes, has `writes_via` where `V` has it, and its uses are the uses of `V` that
  these `Copy` nodes reach before a new value of `V`. So the shadow variable is invalid
  only where `V` was invalid before the stage, and only for a change of the group: the
  split removes the errors of the end of a copied handle (and of a change of a place of
  the copied frames), and adds none. A change of the group by the code of a caller (before
  the first `resume`, between two `resume`s, or after the call) is in the facts of the
  caller (above): the part `row_refs` of the summary of the function has the group.
- Open: the clause form. For a reference through a handle that a clause makes before the
  row (`rc_clause_ok`, `fixes/r0kc2c/p04_struct_rc_field_ok`), the node that runs the
  clause carries the changes of the whole part of the clause before its first `resume`
  (`copy_part`): the `push` that fills the object before the row reaches the `Copy` node
  of the row through the edge from the `Return`. The shadow variable keeps that change
  (a false W0301, as before the stage). A fix needs the changes of the clause after the
  row apart from the changes before it at the node that runs the clause.
- Open: a plain operation (not `multi`). A clause of a caller that changes an `rc` object
  before its one `resume`, while a callee holds a reference into the object across the
  operation (`r0z/z2/t/once1.wf`, `r0z2rev/p/m04_own_once_bad`), is a hole of both
  pipelines that is older than the stage: the call of a plain operation has no copy of
  the frame.
- The fact oracle. A4 of the copies of frames (`wait_end`) names the target of a
  reference of the callee frame in the facts of the caller; a variable that points into
  a shadow root of the group of a target (the same name) points there. The `Copy` node
  of the call uses a variable that points there (`root_rc_fo`: an A4 failure on a clean
  program before the stage). Fix 1: for an access to an `rc` object that a frame of the
  facts of the caller made (`Wait::hits`), a variable that points there must be invalid
  at a `Copy` node of the call or at a `Ret` node after it (`copy_invalid`). A4 of
  re-entries accepts a variable that the `Copy` node binds again if its shadow variable
  of the group part points into a place and the node does not bind it again; in a clause
  frame the shadow variable can be the invalid one. The mutation tests (`weft-interp`
  `fact_oracle.rs`): with no group places in the copy of the frame, A4 fails on
  `fixes/r0z2/z01` and `z02`; with no places for the variable of the frame that waits,
  A4 fails on `z06_own_clear_first_bad`; with no places for the shadow variables, A4
  fails on `z03_root_handle_bad` and `fixes/r0kc2c/p04_struct_rc_field_bad`. A4 of copies
  does not name a handle that comes from an operation (`z05`) or a reference of a handled
  body of the callee (`n18`), and the strict rule does not see an access that a callee of
  the clause makes (`z07`). Fix 2: an access of an op of a copied frame (no `uid`) counts
  for the unit of the IR body of the op (`wait_events` gets the body), so a clause of an
  inner handler in a copy of the frames of an outer `multi` handler is code of the facts
  of the caller; with the filter of fix 1 at each `Post` node, A4 fails on `z20` and `z21`
  (the mutation test `a_change_of_a_clause_after_its_last_resume_before_another_copy_fails_a4`).
- Fix 3, A4: with the filter of fix 1 at each `Post` node, A4 fails on `z31` and `z32`
  (the code of the caller after the call), as on `z20`, `z21`. A4 cannot run on `z36`
  (`r0z2rev3/p/e18`: an outer `multi` handler that the caller performs after the call):
  A5 fails before, with the facts as the generator gives them (below).
- Open (older than the stage): A5 (the clause oracle) fails on `z19`, `z36` (and on
  `r0z/z2f3/held/z19_outer_multi_after_last_ok`, `z36_outer_pick_after_call_ok`, clean
  programs that the stage accepts and `main` rejected): the `resume` node of the clause of the inner handler `Choice` has no
  `performs_at` with the capability of the outer local handler `Pick`, whose clause runs
  while the clause of `Choice` waits at its `resume`. The clean twins are not probes of
  tier 1.

As built (plan stage F17 part 0, the findings of the independent review of group D;
`factgen/handlers.rs` `Region`): the region of the continuation of a `resume` is the
set of nodes that can run while the clause waits at it. A `Resume` lends and frees
what the nodes of the region change and free (also through the parameters of the
clause).

- D-CONT-RUN. A node that runs the clause and also runs code after the perform (a
  call that runs a clause, the run of a closure with a captured capability) is in
  the region itself, not only the nodes after it: the callee or the closure goes on
  after the perform. The changes of the callee before the perform count too (an
  over-approximation; the old pipeline does the same).
- D-CONT-NEST. A perform in a clause of an inner handler (or in a closure that such
  a clause makes) maps to the nodes that run that clause (`clause::enclosing_clause`),
  and these nodes are in the region with the nodes after them, also through more
  levels. A perform of the clause in a closure body with no clause maps to the run
  node of the closure in the handled body (a call that runs the clause). A run that
  maps to no node of the handled body is not in scope (`AlphaError::Later`).
- D-CONT-UNWIND. The region has the cleanup nodes of the bodies of the handled body
  whose abort lands in a handler inside the handled body (its `Landing` goes on in
  the handled body).
- D-COPY-WAIT. If a node of the region runs a clause of an outer `multi` handler `H`
  (the handle is inside the handled body of `H`), a copy of the frame of the clause
  waits while the rest of the handled body of `H` runs, and while the handled body
  of `H` runs again from the node. The region has the nodes after `Exit` and `Post`
  of the `handle` in the handled body of `H`, and `Exit` and `Post` of `H`. For a
  `multi` operation of a handler of a caller (`multi_at`) the region has the nodes of
  the function after `Post`.
- FP-OWN. The frame of the clause is alive while it waits at its `resume`: the region
  frees no root of a local of the clause or of a body inside it (the release of the
  clause frames at `Post` and `Landing` is for the clauses of the handlers inside the
  handled body).
- E-POST-ROUNDS. If the values of the clauses after their resume points do not reach
  a fixpoint in `POST_ROUNDS` rounds, the program is not in scope, as for
  `MULTI_ROUNDS`.

As built (plan stage R0z Z5, a `resume` in a scope body of a clause; `clause::resume_point`,
`clause::scope_resumes`, `handlers::continuations`):

- The resume point. A `resume` in a scope body of the clause is a resume point of the
  clause if the parent chain of the scope body up to the clause has only scope bodies,
  each `Resume` of these scope bodies resumes the continuation of the clause, and no other
  body inside them (a closure, a handled body) resumes it. Before Z5 such a `resume` was
  pending (`KONT_CAPTURED`, reason D1b of the census). Another form (a `resume` in a
  handled body inside the clause, in a closure) stays pending.
- The analysis. The run of the clause up to its resume points (`run_clause`) runs such a
  scope body up to its `Resume`s too (`Handlers::pre_stop`, `tasks::scope_run`): their
  states are resume points of the clause (`Handlers::pre_resumes`), and a `scope` whose
  scope body stops at a resume point on each path has no normal successor in that run
  (`Handlers::no_normal`). The code after such a resume point runs from the state at the
  end of the handled body (`post_seeds`), up to the end of the scope body; then the `scope`
  ends (`tasks::scope_after`) and the code of the clause goes on after it (`post_run`).
  `has_resume` and `lands` read a `scope` with a resume point as a resume point; such a
  `scope` lands only if its scope body can end with no resume point (`lands_in`).
- The parts of the facts. The `pre` part of the clause stops at a `scope` with a resume
  point, and the `post` part starts after it (`handlers::regions`); the scope body has
  parts of its own: a node before its `Resume` runs where the `Main` node of the `scope`
  runs, and a node after it, and `Exit` and `FrameEnd` of the `scope`, are in the `post`
  part (`handlers::clause_nodes`). The rows of the clause in `frames::clause_rows` count
  in both parts in such a scope body (a conservative result).
- The tasks of the scope. A task of the scope that runs at the `resume` (its spawn comes
  before the `resume` in the scope body or in a scope body around it, with no `join` on
  the way) runs while the clause waits there: at each node of the region, up to the end of
  the scope, which comes after the `resume` returns. The `resume` lends and frees what the
  region changes and frees (as for each `resume`), and it also reads what the region reads
  (`reads_at`, only for such a `resume`): a task that is active at the `Main` node of the
  `resume` conflicts with each change and each read of the rest of the handled body
  (W0405 at the `resume`, as the old pipeline gives it). A task that the clause joins before
  the `resume`, or starts after it, is not active there.
- The rows of the clause itself. The region has the nodes that run the clause (a call that
  runs the clause, D-CONT-RUN) and `Post`. The rows that only the clause gives there (its
  `pre` part at a run node, which runs before the `resume`, and its `post` part at `Post`,
  which runs after the `resume` returns, such as the end of the task at `ScopeWait`) do not
  count for such a `resume` (`handlers::LateUses::own_post`): a row that the node has
  before the projection, or that the projection of another clause gives there, still
  counts. Another run of the clause in its own region (a second perform of the operation,
  a loop) runs while the first run waits, so its rows would count: the facts keep the weak
  form, and the program is pending (`handlers::SCOPE_RESUME_AGAIN`). A node that runs the
  clause and code after the perform (a call of a callee that performs the operation,
  the run of a closure) can run the clause again, so it makes the program pending too;
  the copies of R0k-a then put the code of the callee at the call (the perform is a node of
  the handled body), and the facts of the copies apply if they are full.
- A `multi` continuation. Each `resume` of the scope body is a resume point with the
  region of its own, so each run of the rest of the handled body is in the facts of the
  `resume` that starts it, and a task that is active at the second `resume` conflicts with
  the second run.
- Open (precision, issue #79): a task whose handle the clause gives to the rest of the
  handled body (`resume(t)`) and that the rest joins is active in the whole region, so a
  change after the `join` is W0405 (`fixes/r0z5/e1_handle_given_ok`; the old pipeline gives
  the same W0405).

As built (plan stage R0z Z7, a run of a function value that can resume more than once in
a clause; `factgen::infer_rows`, `frames::ClauseDynRows`, `analysis::code_row`):

- The form. A run node of a clause (or of a body that splices into it) whose applied
  summary is `multi` (`clause::Handlers::dyn_rows`) is a row that only the analysis finds.
  The nodes that run the clause get their re-entry edges before the analysis (R0k-c2, from
  `frames::row_multi`). Before Z7 such a row was pending (`analysis::static_row`, the
  reason D5 of the census).
- A value that can resume more than once (the value performs a `multi` operation of a
  handler of a caller, through a callee too, or code of a caller that the function itself
  does not know). The run of the analysis that finds the row notes it
  (`frames::note_clause_dyn_row`), and the fixpoint of the summaries runs again with the
  node as a row of its clause before the analysis (`frames::ClauseDynRows`:
  `frames::clause_rows`, `frames::row_multi_nodes` and `analysis::static_row` read it).
  Then the node gets the re-entry of R0k-c2 as a static row: the node that runs the clause
  waits at the operation (a `pre` row: a `Copy` node with an edge from each `Return` of the
  function, and edges to the `FrameEnd` nodes of its aborts), or the `handle` gets the
  `ROW` copy (a `post` row); the row gets its `Copy` node from the `Return`s, and the run
  of the facts of the clause runs again from it with the heap of the `Return`s
  (`row_heap`). A run adds rows only. After `DYN_ROW_RUNS` (4) runs the last one stays,
  with its pending rows; a run with a body that the fact generator does not support stays
  too (the program leaves the scope, or goes to rule G, so the rows stay pending). The
  notes of a run that does not stay (the pending constructs, the errors of Z1, the
  escapes) go. Each emit has its own rows, by the body ids of its program (the program,
  and the program with the copies of R0k-a). The fact oracle makes the same runs
  (`components_of`), so its facts are the facts of the check.
- A run of a parameter of the clause (code of a caller for a value of the interface: the
  clause does not know the value, and `unknown::code_of_caller` is `multi` in a program
  with a `multi` operation). The run of the function runs the clause with the values that
  the nodes that run it give (`clause::run_clause`, `post_run`). If that run finds no row
  at the node (no `row_heap`, and no pending row there, `frames::clause_dyn_found`), no
  such value can resume more than once there: the node is no row of the clause
  (`analysis::run_rows`), and its `multi_at` of code of a caller goes
  (`templates::emit_apps`). A row that the facts know before the analysis, or a node where
  a summary that is not code of a caller for a value of the interface is `multi`
  (`real_rows`), stays. Before Z7 the `multi_at` of such a run at `Post` put the rest of
  the function into the region of the `resume` (D-COPY-WAIT with no handler), so the
  `resume` freed the locals of the function: a false W0301 (`fixes/r0z7/a1_between_ok`,
  `p1_param_ok`); and a `once` continuation or a linear local across such a run was a
  false W0503 (`r2/oracle/fp3/W0503_p345`).
- The copy of the frame of the value (review round 2 of Z7). The `Copy` node of a row of
  form a gets the variable "the copy of the frame that `g` runs" (D-ROW-MID,
  `handlers::copy_node`), as a run of a known closure does: it points into the places that
  the value uses at the run (its environment), binds at `Ret` and is used at `Copy`. So a
  change of the environment after the run (`v.clear()` after the `handle`) is W0301 at the
  re-entry (`fixes/r0z7/c4_capture_outer_bad`). Before, such a value that a clause gets
  from a perform and runs had no use at the re-entry: a HOLE.
- Refusal of review round 3 (`analysis::env_can_hold_refs`,
  `frames::refuse_clause_dyn_row`): a row of form a stays pending if a function value that
  the node runs, or gives to its callee, can hold references in its environment (a closure
  with a capture by reference, or of a type that holds a reference or a function value; a
  value that the analysis does not know). The copy of the frame of such a value at the
  re-entry points into each place below the references of the environment (a wildcard), so
  a change of such a place after the run is a false W0301
  (`fixes/r0z7/t3_capture_v_push_after_ok`, `s5_capture_known_ok`); main gives the same
  false W0301 for a row of a call of a known closure (issue #79). In the facts of a clause
  a parameter of the clause does not count: the run of the function decides with the
  values of the performs. The copy of the frame stays on the rows that stay (a safety
  net).
- Refusal of review round 4 (the same rule, `analysis::env_can_hold_refs`; the probes
  `fixes/r0z7/m1_clause_ref_arg_ok`, `m2_clause_local_ref_ok`, `m3_ret_ref_ok`): an
  argument of the run that can hold references (a reference, or a value whose type holds a
  reference or a function value) keeps the row pending too. The copy of the frame of the
  value holds the argument across the operation, and a change below it after the run was a
  false W0301 ("run : gets v[], and it can mutate through it"). The bad twins (`v.clear()`
  after the `handle`) fall back, as on main (open-old `R0z7-ARG-SHADOW`). A row that gives
  the callee a function value (`twice(g)` in `fixes/r0z7/r1_repeats_*`) falls back by this
  rule too.
- Refusal (the reviews of Z7, `factgen::arg_shadow_gap`): a row of form a stays pending if
  (a) it can hold references across the operation (a clause on the way has a parameter
  that holds a reference, or the node runs a function value or gives a function value or a
  value with references to a callee), and (b) the function (or a body that splices into
  it, not a clause) can wait at a `multi` operation of a handler of a caller by itself: at
  a node that the facts know before the analysis, or at a run of a function value (a local
  closure, a value). With the re-entry, the shadow variable of the parameter (R0k-c2 fix
  1) or the copy of the frame of the value gets the changes that the re-entry of the
  function runs again before the node that runs the clause: a false W0301
  (`fixes/r0z7/z1_reentry_assign_ok`, `z3_value_noreentry_ok`, `g1_splice_closure_ok`,
  `g3_closure_outside_ok`). Main gives the same false W0301 for a static row of the clause
  (issue #79), and keeps it.
- Open: a clause that gives the value to another clause whose handler is outside its own
  (`fixes/r0z7/o1_other_clause_*`): the facts of the first clause run the second clause and
  find its row, which is not in the chain of the first clause, so the program stays
  pending.

### 6.6 The analysis

The analysis gives the abstract values that the templates read. It replaces the abstract
values that `Lower` computes during its walk (`Val`, `LVal`, `Local`), the loop passes
and the post-passes.

**Domain.** At each point of a component, the state maps:

| Key | Abstract value |
| --- | --- |
| each move path (`S`, `H` variables) | `AbsVal { refs, cells, fns, inner, many, caps, tasks, linear, empty, uniq }`: the places that the value can point into; the places of these that only a `ByRef` capture of a closure gives (`cells`); the closures (with the abstract value of their environment), items with type arguments, function parameters and unknown values that it can be; which of them only a closure of the value owns (`inner`); whether it can hold more than one function value at the same time (`many`); the capabilities and continuations that it holds; the task sites that it can be a handle of; whether it can hold a linear value; whether it holds nothing linear (`None`); whether it is `@ uniq` |
| each heap slot | the same, for values stored behind a reference, in a `Box`, in a `Vec` or in an `rc` object; the slot is the fact place of the storage, cut at a fixed depth |
| each move path (may and must) | can hold a value, must hold a value (for an overwrite at `Assign`, for `drops`, `holds`, and W0304 notes) |
| each task | the move paths that can hold its handle (may) and the paths that must (must, for `joined_at`) |

**Transfer.** One function for each statement kind and each terminator kind. `Ref(q)`
gives `refs = α(q)` and the handle places of each `Deref(Rc)` on `q`. `Use(copy q)` gives
the value at `q`. An aggregate gives the union of its operands with the structure of the
move paths. A closure aggregate gives `fns = {Closure(c, env)}` and the cell roots of its
`ByRef` fields, the values of its `ByMove` fields, and the root of the variable of each
`Kept` field (the cell that the closure shares with its maker). A terminator that runs another body
applies its summary (6.7). The result of a perform through a local handler is the union
of the `resume` arguments of its clauses. The result of a `resume` is the value of `_0` of
the handled body (M2).

**Joins and widening.** A join is a union of the may parts and an intersection of the
must parts. At a loop head (the target of a back edge or of a re-entry edge) the analysis
widens with the rules of `loops.rs` today (RR1, QA4, QA7, S101, S102), applied to a
state: a place that goes deeper than the places at the head by more than 8 steps becomes
the wildcard place of the outermost new place; more than 16 places in one root become the
wildcard place of their common prefix (64 for a value outside a loop); a function set that
still changes after `locals + 16` visits becomes `Unknown`. The lattice has a finite
height after widening, so the fixpoint exists, and W0707 goes away.

**One-place instances.** A call result gets a one-place instance (`wild_one`) only if
the call node is in no cycle of the fact CFG (back edges and re-entry edges included), is
in the function component, and the result type is `&T` or `Option<&T>` with `T` holding
no reference (ADR 0003). A second result in one base widens to the shared wildcard place,
as `two_results` does today.

**Interprocedural order.** The analysis of a body reads the summaries of the bodies that
it runs. A graph links each body to each body whose summary it reads: a callee item, a
closure body, a clause, the continuation of a handled body, a task body, an `on abort`
function. Each strongly connected component runs to a fixpoint, callees first. A handled
body and its clauses are always in one component: the result of a perform comes from the
resume values of the clauses, and the result of a `resume` comes from `_0` of the handled
body. Each summary starts empty and only grows; a must part (`rebinds`, the joins of the
`tasks` part) starts empty too and holds only what each path guarantees with the parts
known so far, so it also only grows, and each step is sound; summary places are cut at 8 steps
(`SIG_PLACE_STEPS`). So the iteration is monotone and ends. The emit pass runs after all
summaries are final.

As built (plan stage F3, `crates/weft-sema/src/analysis/`): the state maps the key of each
local (the site local for an upvar) to a tree of its move paths (`Tree`: the `top` of a node
is the part of the value that no child names), and holds the move paths that can and must
hold a value. A local with no entry has no value: `AbsVal::none` (no places, `empty`,
`uniq`) is the identity of the join. A read of a place that is not a move path (through a
pointer, an element) gives the places that the references at α of the place point into,
and a linear part from its type. A reference stored in a place of the pointee of a
parameter points into the wildcard place of the `Held` root `*p` of that parameter (the
`Param` root of a reference parameter has the text of the parameter, as the old lowering).
A store through a pointer or into an element is a weak update of the move path that names
the place (or a move path above it), with no structure. `Live`, `Dead`, `Consume`,
`Uninit` and a `move` operand leave no value. A cleanup block gets the state before the
terminator that aborts. `uniq` holds for a copy of a `@ uniq` value only: a constant, a
borrow and an aggregate are not `@ uniq`. (Until stage F10 there was no widening: a block
that the driver visited more than 64 times was an error, and the fact generator refused a
back edge.)

As built (plan stage F8, cost): the maps of a state (values and the move-path sets) go
in chunks of 64 locals that the states share (`domain::Chunked`): a clone copies no
value, and a change copies one chunk. The driver keeps the state of each *join block*
only (the entry, a block with no edge in or more than one; each block of a body with a
back edge); the fact generator computes the state of another block from its one
predecessor, in reverse post-order (`analysis::edges`). Before this, a long chain of
calls, or a cleanup chain of a call after many `let`s (one block for each live local),
kept blocks times locals trees: tier 2 ran out of memory (9 GB for
`r2/quality/gen/si_4000.wf`, 12 GB for `verify/le_15000.wf`).

As built (plan stage F10a, `crates/weft-sema/src/analysis/widen.rs`; group B was a
preview in F10a, and stage F10b puts it in the default set): a *loop head* is the target of a back edge (an edge to a
block whose rank in reverse post-order is not higher, normal or `unwind`). The driver keeps
the first state at each head (the state before the loop). At each later join into a head
that changes the state, the joined state widens, with the rules of the loop passes of the
old lowering (`widen_deeper`, `widen_place`, `collapse_places`), for the places of each
local:

1. A place below a shared wildcard place `b..` becomes `b..`.
2. A new place below a place that an earlier visit added (a place of the local at the head
   before the join that the state before the loop did not have) becomes the wildcard place
   of the outermost such place. So a walk (`cur = &cur.next[0]`, also ten steps at a time)
   stops after two visits: this is the rule "deeper than the places at the head" with the
   depth of one visit, as the old lowering did it before its pass 8.
3. More than 16 places of one root in one value become the wildcard place of their common
   prefix.
4. After `locals + 16` visits of the head, a new place becomes the wildcard place of the
   deepest place of the local above it, or of its root. The roots are finite, so the head
   is stable after a finite number of visits; `2 (locals + 16) + 32` visits are a bug of
   the analysis (the program is out of scope: "a loop that the widening does not end").
5. As built (plan stage R0c): a part of the value of a local deeper than 8 steps
   (`widen::DEPTH_MAX`; a level of an enum is two steps, the variant and the field)
   becomes one *summary part*: the part at depth 8 is a leaf whose value is the join of
   the part and of each part below it (`Tree::limit_depth`). A loop that builds a value
   of a recursive type (`l = Cons(i, l)`, an inline recursive enum) gives a value one
   level deeper at each visit, so before R0c the head was never stable. A read below a
   summary part gets the summary (`Tree::get` joins the tops above the path), so it gets
   each reference, function value, capability and task of the parts that the summary
   replaces, and the must flags (`empty`, `uniq`) of the join: the widened value holds
   each value of the join (a sound result). The values of the parts at depth 8 and below
   lose their positions: a reference in the tenth element of a list is a reference of
   each element from the fifth on (`tests/programs/186_recursive_list_loop.wf`, `deep`).
   The parts above depth 8 keep their positions. A hole below depth 8 becomes a hole at
   depth 8: a loop that takes a list apart and then puts the list into a longer one
   (`match l { More(x, q) => .. }; l = More(r, l)`) gives a hole one level deeper at each
   visit. The other paths of the move-path sets do not grow in such a loop (the whole
   local moves and gets a new value). The fixpoints of the clauses of a handler and of the
   values that a call changes are no loops of the CFG. From their fourth round, their
   joins widen with the same rules (`widen::Rounds`).

A chain of locals that rotate their values (RR1) needs one visit for each local: rule 4
comes later. The function values of group B are items (a finite set); the function sets of
stage F12 add the `Unknown` rule. W0707 goes away: the ir pipeline drops it (`IR_DROPS`),
and nothing in the analysis can report it. A call in a block of a cycle (a strongly
connected part of the CFG with more than one block, or a block with an edge to itself,
`widen::Cycles`) gives its result no one-place instance (`Sigma::cyclic`): the result of
the iteration before can be inside the result of this one (`102_wild_instances.wf`,
`again`). The templates run once for each block, with the state of the fixpoint.

As built (plan stage F10a, heap slots): a store of references into a place that no local
of the component owns (behind a reference parameter, in a place of a caller: an `Assign`
through a pointer, the `stores` part of a callee, the destination of a run node) is a weak
update of the *heap slot* of that fact place (`State::store_behind`). `held_at` of a place
of a `Param`, `Held` or `Caller` root gives the wildcard place of the root and the places
of each heap slot whose place overlaps it (a place below a wildcard place counts as its
base). So a body that reads back what it put behind `out` (in the same run, or in the
next iteration of a loop) sees the places of the stored references (tier 2
`verify/s5/R2a: .../W3_store_behind.wf`, a lost fault of the preview; the straight-line
form was a lost fault of group A too). The heap slots join by union and widen at a loop
head with the rules above.

As built (plan stage F10.1, heap slot variables; hole H-A of the review of stage F10):
the heap slot gave the *read value* the places of the stored references, but no variable
held them, so the order "store, change the referent, read back" was accepted
(`out.push(&v[0]); v.clear(); print(out[0].hp)`, also through a callee that stores or
reads, an `Option` slot, `pop`, and the next iteration of a loop). Now each heap slot has
variables of its own (`factgen::holders`, as the versions of a part): the state before
each node gives the places that the slot can hold; the places that overlap make one
version (a variable named ``value in `p` ``) with `points_into` of them; a version is
current at a node where the slot can hold one of its places and gets `rebound_at` at each
other node (so a change before the store does not make it invalid). A read of a place
that no local owns uses the slots that overlap it (`owner_vars`: an access through the
place, a copy of a reference out of it, a read through a chain of references, and so each
argument of a call that reaches the slot). As in the old pipeline, a use of `out` that
reaches the slot after the change (`out.len()`, a call with `out`) is W0301 too.

As built (hole hunt round 12, place fields that no local owns): the caller of a body gives
each struct behind a parameter with a value in its place fields (`cur: &u8 in self.buf[]`).
So the place field is a heap slot that holds its stated place at each node from the entry
on (`alpha::param_fields`, `Holders::entry_slot`; also for the parameters of a closure and
of a clause, and for the `rc` groups that a parameter reaches). A change of the buffer in the
body then makes a later read of the field W0301. A store to the field is a strong update if
the place is one place: not an element, and not a place of a group. A read of a struct
above the field in the body, or by foreign code (`l.len()`), does not read the field.

A place field with no value can also be in an element of a list or in an `rc` object, where
no `U` variable follows it. One variable for each place field of each definition stands for
the field in all lists and all objects of the component (`factgen::unset`). It is unset after
a node that puts a struct with an empty field there (`[mk()]`, `Rc.new(mk())`). Each read uses
it (W0304), and so does each node that gives the list or the object to code of a caller, which
takes the field to have a value: a `Return`, a perform, a `resume`, a call of a function value.
A store gives it a value only if the component has one such node, not in a loop, and no
other source of a struct of the definition. Else the store can go to another struct.

A vector of closures is a vector of references for this rule (group C, F12-fix H4): a
closure that a loop pushes and that borrows a local of the iteration (a `ByRef` capture,
or a `ByMove` capture that holds `&v[0]`) makes the vector invalid at the end of the
iteration, so the next push and each later use of the vector is W0301, also when no
code runs the closures after the iteration (`while .. { let v = mk_v(); ks.push(|| print(v[0])) };
print(ks.len())`). The old pipeline accepts that program, and it rejects the same loop
with `rs.push(&v[0])`. This is stricter than the old pipeline by design (FP2 of the
second review of the ABC preview), not unsound.

As built (plan stage F13, function values in heap slots): a heap slot holds function
values too (`State::behind_fns`, joined by union, widened by `FNS_MAX` as a function set).
A store of a value with function values into a place that no local of the component owns
(an `Assign` through a pointer, `cb.f = || ..`; a callee that changes such a place and
gets a function argument, `keep(f, cb)`; the parts `put_fns` of a callee) puts the values
and the references of their environments into the slot of the place. Before F13 such a
program stayed with the old pipeline ("a function value stored behind a reference").

- A read of a place that no local owns gets the values of each slot that overlaps it
  (`transfer::fns_at`, `place_value`), with the references that the store put there. The
  references of the role of the place (the `Held` wildcard of a parameter) come only with
  a closure of the role, as before, so a value of a caller in the same place does not get
  the environment of a stored closure.
- A callee that reads a function value behind a parameter runs a value of the parameter
  (`FnVal::Param`, part `runs`); the caller applies each value that the argument reaches
  (`transfer::reach_fns`), and that is the values of the slots too. So a value that the
  body stored behind `cb` runs at `run_cb(cb)` (`reaches` of the old lowering is the part
  `runs` of a value inside or behind a parameter). Code of a caller runs each value that
  its arguments reach, also the values of a slot (OL-1a without a task).
- An `rc` object (`Rc<T>`): a place of the group root of `T` holds what a body stores
  through a handle (`h.f = ..`), and a read of such a place gets the function values of
  the handles on the way (`Rc.new` of a value with a closure gives the handle the closure:
  the result of a type parameter, F12), and of the slot. A callee whose argument type
  reaches an `Rc<T>` (`transfer::rc_inners`) reaches the slot of the group root of `T`
  (`rc_stored`). A reference in an `rc` object points into the wildcard place of the
  group and into the places of the slot (`held_at` of a `Group` root; before F13 the
  program stayed with the old pipeline). A reference in a local of a callee frame (a
  value that a closure put behind a reference) points into the wildcard place of the frame
  root (stage F14 before).
- Each slot keeps its variables (`factgen::holders`, F10.1): a stored closure with a
  `ByRef` capture holds the cell of the variable, so the end of the variable makes the
  slot invalid. A slot of an `rc` object is as a `Vec<&T>` local: after a change of the
  referent, each use of the container that reaches the slot is W0301
  (`tests/data/stored/rc.wf`, `main`; the old pipeline accepts a use that does not read
  the reference).
- A run node uses the variables of each heap slot that overlaps a place that the applied
  summary reads (part `reads`, `templates::slot_reads`; F13-fix, class AB-RC3 of the review
  of stage F13): a callee that reads `c.refs[0]` after a change of the group is W0301, as
  the same read in the body. Before, only an argument that reaches the slot through a
  reference (`deep_uses`) used it, and an `Rc` handle argument is no reference. The same
  rule holds for a closure run (`emit_apps`): a closure in a heap slot that keeps a
  reference into the group, or a made closure in a slot of a parameter, reads the slot
  (classes H-RC1 and H-S1). Not done: a callee whose caller filled the object, and that
  changes the group and then reads the references (`use_it` of
  `tests/gate/probes/fixes/f13b/ab_rc3/e17_read_in_param_fn_b.wf`): the body has no heap
  slot of its own for the references that the object holds at its entry (both pipelines
  miss it; ledger `open-old`).
- Stricter than the old pipeline by design (class FP-RC-strict of the review of stage F13):
  a use of the references of an `rc` object (in the body, or in a callee that reads them)
  after a callee whose row allows a change of the group is W0301, also when the callee
  does not change the group at run time (a loop that runs zero times).
- Stricter than the old pipeline by design (class AB-RC1-copy-strict of the final check of
  group C): a reference through a copy of a local `rc` handle that the facts do not follow
  (`let keep = h.clone()`, `let d = same(c.clone())`) that goes into the object of the
  handle is W0204, also when the copy is a handle of the same object at run time (6.9, the
  W0204 store forms).
- A reference in an `rc` object points into the wildcard place of each field of the group
  that its type can point into (`Roots::group_targets`; F13-fix, false positive FP-AB-RC):
  a `&u64` in `Cache.refs` points into `Cache.data..`, so `c.refs.push(c.refs[0])` changes no
  place that the copy points into (before: `Cache..`, W0312 and W0301). A generic struct
  keeps the wildcard place of the group.
- A heap slot holds the join of the values that each store puts there (a weak update):
  after a callee stores another value over a closure that an earlier callee stored there,
  the slot still holds the old closure, and a run of the slot applies its summary too.
  This is stricter than the old pipeline by design (class FP-S3 of the review of stage F13:
  `reg(cb, world); calm(cb); run_ref(cb)` is W0301 for a reference into `world`).
- A value of a caller and a closure in one value (a slot that holds both): the run of the
  value of the caller (code of a caller) gets no environment from the references of the
  value, which are the environment of the closure (F13-fix, false positive FP-S2:
  `s.o = Some(|| ..); let o = s.o; match o { Some(f) => f(), .. }` lent `world..`).
- A closure that another function made (its maker frame is gone) keeps the cell of each
  `Kept` and `ByRef` variable with it: σ of such a capture is the place of the closure
  value, not the places that the variable points into (`apply::other_maker`; F13-fix,
  false positive FP-K4: a returned closure that runs `r = &b.entities[0]` changed `b`).
- A callee that runs two function values runs them in each order (`Applied::again` with
  `order`): each run applies at `Main` or at `Ret`, but one time, so a `once` closure that
  it runs one time is no W0502 (`fn both(f, g) { f(); g() }`, finding (a) of stage
  F12-fix3). The same value that runs two times is W0502.
  As built (class H-ORD of the final check of group C): the order applies only to an
  app that runs one time. An app that a value already runs two times
  (`both(|| { h(); h() }, g)`, `|| twice(h)`, `|| each(2, h)`) keeps `again` without
  `order`. A value that the runs of two keys reach, also through the values that a value
  runs (`both(h, || h())`, `both(|| h(), || h())`), runs two times: `apply_value` writes
  each value that it is asked to apply into `Apps::reached`, also a value that it applied
  before, and `apply_runs` gives the app of such a value `again` without `order` (not for
  an item, which has no `once` part).
  As built (follow-up F19.2, class C1-ONCE): a closure that a callee made (`Made`)
  holds the values of its captures in its own value (`transfer::made_held`). A run of
  such a closure that runs a capture more than once (an entry of `runs` with `many`)
  runs a `once` value of the capture again. `apply_runs` (with `made`) gives the app of
  the `once` value the operand of the run node, which holds the made closure, in
  `once_args`: the run moves the value of the made closure, and the run again uses it
  (W0502; `fn wrap(f: fn()) -> fn() { || { f(); f() } }`, `let g = wrap(|| eat(b));
  g()`). Before, only a run of a parameter gave `once_args`, and the run of a capture of
  a `Made` closure moved nothing (the run faulted). A `once` value that an earlier run
  of the same node applied one time (`wrap(wrap1(|| eat(b)))`: `wrap1` runs it one
  time) gets the move too. The value of the made closure does not tell which capture
  holds which value. So a capture that runs more than once counts each `once` value of
  the made closure (`|| { f(); f(); h() }` with a `once` closure for `h` is W0502, as in
  the old pipeline), and two captures that run one time each are not a second run
  (`both(e, e)` of `fn both(f: fn(), h: fn()) -> fn() { || { f(); h() } }` is not
  W0502; the old pipeline does not see it either).
- A copy of a function value through a pointer is a copy of the references of its
  environment (`templates::copied_refs`; F13-fix, classes H-S1 and H-RC1): a read back of a
  closure from a heap slot (`let g = cb.f`, `let g = h.f`) uses the variables of the slot.
  A closure that an `rc` object holds and that points into the group can point into the
  object itself, so a copy of it out of the object depends on the handles on the way
  (`transfer::place_value`): `h.f = d.f; d = newh(); run_hook(h)` and a block value `d.f`
  after the end of `d` are W0301.
- A linear closure in a part of a local (`cb.f = || rollback(t)`), through a pointer, in a
  `Box`, or through an `rc` handle makes the local (or the local of the handle) linear
  (`templates::mark_fn_linear_in`; F13-fix, class H-LIN). The store gives `overwrites` of
  the variable, so a linear value there before is overwritten. The drop of an aggregate
  does not run the `on abort` functions of the captures of a closure in it, so such a
  variable has no `has_on_abort` (W0602 across an abort; the interpreter leaks the value).
  A callee that changes a part of a function type of a local that holds a linear closure
  (`calm(&cb)` with `cb.f = || print(2)`) overwrites it; a change of a container
  (`ks.pop()`) does not. This is as strict as the old pipeline, which rejects each such
  store at the closure ("it can go out of scope without a call").

**The post-passes of today**, and where each one goes:

| Today | In this design |
| --- | --- |
| `finish_values` (`apply_stored`, `finish_task_values`) | heap slots; the run node applies the summary of each stored value |
| `finish_aborts` | the `unwind` edges and the cleanup copies (6.5) |
| `finish_task_ends`, `finish_task_marks` | the templates of `Join`, `ScopeWait`, `Fork`, `Spawn` and the `tasks` part |
| `op_refs`, `finish_op_env` | the fixpoint of a handled body and its clauses; the caller frame root |
| `check_returns`, `check_stored_behind` | `error(_0, Return)` in the spec; the `stores` check over summaries (6.9) |
| `summary_to_sig` | the summary is the signature part (6.8) |
| `finish_resume_runs` | the continuation summary at each `Resume` (6.7) |
| `finish_spared` | `spared_at` from the destinations (6.5) |
| `check_int_lits`, `finish_int_ops` | `typeck` and the integer type of `Binary` |
| `settle_moves` | final types: no tentative move |
| `finish_via_calls` | the `writes_via` rule of the `Call` template |
| the flag pass | the props of each `LocalDecl` and the join of 6.3 |
| `dropped_params`, `held_params` | the `drops`, `holds` and `lost` queries |

### 6.7 Summaries

One procedure `summarize(body)` computes the summary of each body from the states of the
analysis at its nodes. One procedure `apply(Σ, σ, n, kind)` emits the facts of a summary
at a run node. Each part is a projection of the facts of the nodes of the body onto its
interface. The relation table `RELS` (`factgen/rels.rs`, sketch `rels.rs`) says for each
input relation of the spec which part carries it, or why it stays inside its body. A test
reads the input list from `spec/weft.dl` and destructures `FnFacts` field by field, so a
new relation cannot miss a row (minimal design; the machine sketch had a hard-coded list
that missed `rest_linear`). One row differs from the sketch: `rebound_at` goes to the
must part `rebinds` (a projection only of a capture or upvar that each path to `Return`
gives a whole new value). `joined_at` goes to the `tasks` part, as in the sketch, as its
must half.

**Interface roots.** `Param(i)` (what reference parameter `i` points into, or the value of
by-value parameter `i`), `Held(i)` (what the references behind parameter `i` point into),
`CaptureCell(k)` and `Capture(k)` (the cell, and the value, of capture or upvar `k`),
`Cap(j)` (a capability: an effect of the row, or a captured capability),
`OpResult(op)` (in a handled body: what a resume gives to an operation),
`ResumeResult` (in a clause: what `resume` gives back), `Frame` (a local of the frame of
the body that leaves it), `Caller` (a place of a caller), `Group(adt)`.

**Parts.**

| Part | Content (in interface terms) | Replaces today |
| --- | --- | --- |
| `muts` | places that the body changes, with the unstable steps | `Summary::muts`, the `mut` places of an inferred row, `footprint` sources |
| `reads` | places that the body reads | `Summary::reads` (OR10) |
| `frees` | places that the body frees: moves out of a by-move environment field or an upvar, frees through code of a caller, frees of the rest of a handled body (for `releases_at`) | `Summary::dropped`, `ContInfo::frees` |
| `lends` | places that the body gives to code that it does not know | `Summary::lends`, `lent` |
| `performs` | the operations and their capability interface, with their arguments | `performs`, `op_args`, `cap_runs`, `callee_ops` |
| `aborts` | the abort destinations (by capability interface), `assert`, failures (`raises`) | `abortive`, `abortive_local`, `raises` |
| `perform_after`, `perform_loose` | the order of the performs of different effects: the pairs `(e, f)` where the body can perform `f` after `e`, and the effects with no known order. A call that runs the clauses of two local handlers uses it: a use of a value by a run after the run that moves it is W0302 or W0502 (`Handlers::after_runs`; hole hunt round 20) | none (a hole before) |
| `multi` | the capability interfaces through which the body can resume more than once | `multi`, `reach_repeats` |
| `runs` | each function value of the interface that the body runs: once or many, as a task or not, with which places (and, for a task, the places that the body writes and reads while it runs), if the body can perform or abort after the run (`then`, follow-up F19.4), and the places that the tasks of the body write and read while it runs the value as plain code (`during`, stage R0e fix); for a value that the body only gives to code of a caller, the values and arguments of that code (`via_only`, `via`, stage R0e fix 3); for a closure, the spawn sites of a task of a scope of its maker that runs the value (`TaskHow::tasks`, stage R0f); a run of a function with no body (`TaskHow::no_body`, stage R0f); if the runs at one time get separate places (`TaskHow::apart`, ADR 0029 stage F4, 5.29) | `lent`, `repeats`, `task_runs`, `op_fns`, `held_run` |
| `waits` | for each effect: the places that the tasks that can run while the body waits at an operation of the effect for a handler of a caller change and read (follow-up F19.5, 6.4). A key with no places: such a task runs, but it touches no place of the interface | none (the old pipeline misses R3-1 and R3-2) |
| `tasks` | the footprints of the tasks that the body starts in a scope that it does not own, and the capabilities that they hold; the task handles of the interface (parameters, captures) that the body joins on each normal path (a must part: `joined_at` at the run node, O3-9), and those of them that it joins on each path of an abort too (`abort_joins`, a must part, follow-up F19.3: else `joined_at` at `Ret` of the run node) | `spawns`, `tasks`, `task_effects`, `pins` |
| `ret` | the abstract value of `_0`: places, closures (their environment in interface terms), capabilities, tasks (`ret.tasks`, follow-up F19.3: the spawn sites of the part `tasks` whose handle `_0` holds at each `Return`, and no other value), results of code of a caller | `ret`, `RetFn`, `ret_refs` |
| `stores` | the values that the body writes behind a reference parameter, into an environment field, or into an `rc` object | `stores`, `fn_stores`, `group_stores`, `stored_behind` |
| `stale` | the interface places of the references that the body leaves in a slot at its `Return` and that a change of the body after the store can make invalid. The caller changes them again at the last node of the call (`templates::stale_at_end`; hole hunt round 19) | none (a hole before) |
| `stale_again` | as `stale`, but a second run of the body makes the reference of the first run invalid (`b.e.push(1); b.refs.push(&b.e[0])`): a caller that can run the body more than once makes the change again | none (a hole before) |
| `self_read` | the places behind a parameter that the body changes before it reads the references that the caller has behind the same parameter. An argument with a reference to such a place is W0312 (`apply::self_reads`; hole hunt round 19) | none (a hole before) |
| `drops`, `holds` | the type parameters (and, for `holds`, each parameter) of values that the body drops, or holds across a node that can abort or resume more than once | `drops`, `holds` |
| `forks` | the type parameters of values that a `fork` branch of the body captures (plan stage F20, OL-NR-ptrfork): a nonportable type argument, or a closure in an argument of the type that holds a nonportable value, is W0401 at a call | none (the old pipeline misses OL-NR-ptrfork) |
| `uses`, `moves` | the environment fields and upvars that the body uses or moves when it runs | `late_join` uses, `moved_captures` |
| `rebinds` | the `ByRef` captures and upvars that the body gives a whole new value on each path to its `Return` (a must part). At the run node they get `rebound_at` at `Ret`, before the `points_into` of the new value from `stores`, so an old place does not stay (F3-11). A path that can abort has no `Ret`, so it needs no new value | none (F3-11 is open today) |
| `late_parts` | the captures of `rebinds` that can get a store into a part (`h.r = b`) after the last whole new value, on some path to a `Return`. The run node applies the stores of `puts` into such a part again after the new value (hole hunt round 57) |
| `uniq_needs` | interface places that the body gives to a `@ uniq` parameter | `uniq_needs` |
| `only_self` | each change of the body is below its first parameter (`writes_via` at a method call, QA6) | `note_via_call` |
| `held_results` | the results of runs of values of the interface that the body holds across code of a caller (plan stage R0z GENERIC, `factgen::gret`): the value whose result it holds, the values that run while it holds the result, and if other code of a caller runs then (an operation of a handler of a caller, a task). A result of a type that names a type parameter points into a root of its own (`Role::Gret`), which no node changes. The body holds it where a variable that points into the root is live, or after a call that gets it and changes a place behind a parameter (`s.push(k())`). A call whose type arguments make the result hold a reference gives a node of its own `call_arg` of what the value of the result gives back and `call_mut` of what the other values change (W0312). The summary of a closure has the part too: the node that runs a closure of another function checks it (`Applied::held`, hole hunt round 30). `threads` has what other tasks use while one task or the body changes such a result (hole hunt round 31): the values that read, the values whose results are read, and `twice` for two tasks with the result of one value | the W0312 of a function argument whose result points into a place that another function argument changes |
| `reentry` | the re-entrant parameters of a function item (plan stage R0z C10): a parameter whose value gets, at a run node of the root body, a closure that calls the function again with the same value (the self form, 6.4). A call must give it an inert value, else it notes `NESTED_TASK_RUN` | none |
| `pre`, `post` (clauses) | the parts above, split at the first resume point (below) | `run_handler` (the whole clause at the perform) |

**Resume points and the split of a clause.** A resume point of a clause is a `Resume`
node, or a run node whose applied summary resumes (a closure in the clause that calls
`resume`, `runs` of a callee that runs such a closure). The `pre` part is the projection of
the nodes on a path from the entry that passes no resume point. The `post` part is the
projection of the nodes that a resume point reaches, from its `Ret` on. A node on a cycle
through a resume point is in both. A clause with no resume point on some path to its
`Return` can end with no resume (an abort to its handler). This is the MIR definition
(soundness judge, H7: J2 resumes through a closure, and the machine text split only at
`Resume` nodes).

**The kinds of run node.** All use `apply`.

| Run node | Summary | σ maps |
| --- | --- | --- |
| `Call` of an item | the item, with its type arguments | parameters to the argument places; `Row(E)` through `CapArgs`; `Frame` to `F(n)` |
| `Call` of a closure value | the closure body | parameters to the arguments; `Capture(k)` of a `ByRef` field to the current value of the variable at `n` (RR7, V103); `CaptureCell(k)` to `C(x)`; `ByMove` fields to the environment value; `Capture(k)` of a `Kept` field to the root of the variable of the maker (the shared cell: a write of the closure is a write of the variable, `mutates_at` or `task_writes`, W0405) |
| `Call` of a function parameter or an unknown value | "code of a caller" (below) | the same |
| `Perform` through a local handler | the `pre` part of each clause of the operation | clause parameters to the argument places (F3, V035, S053); upvars to the site variables |
| `Perform` through `Row(E)` | "an operation of a caller" (below) | the same |
| `Handle` `Post` | the `post` part of each clause | as at the performs that ran it; `ResumeResult` to the places of `_0` of the handled body |
| `Resume` | the continuation of the handler: the facts of each node of the handled body from the `Ret` of a suspending node of the operation to the `Return` of the handled body; `ret` = `_0` of the handled body | site places as they are (shared tables); places of the handled body that the clause cannot name to `R(n)` |
| `Spawn`, a `Fork` branch | the task body | as a closure call; mutations and lends become `task_writes`, reads become `task_reads` |
| `UnwindValue` with `OnAbort(f)` | `f` | the parameter to the value; `CapArgs::Root` |
| a node of code that can run stored values (unknown code, an extern function, a `reaches` callee) | the summary of each function value in a heap slot that the arguments reach | as a closure call |

A callee that runs a function argument `Many` times gets the summary of that argument
applied at `Main` and again at `Ret`, so that a change of the first run invalidates what
the second run uses (OR3, V043, V106). A function argument that runs as a task gets
`spawned_at` at `Main` and `joined_at` at `Ret` (OR7, V126, V127, V132).

**Code of a caller.** A function parameter, a value that the analysis does not know, and
a function with no body and no stated summary. It lends the wildcard place of each
reference argument and of its held places, and `Caller..`; it reads them; its result
points into these wildcard places and into `Caller` (map N2: also with no reference
argument); it runs each stored value that its arguments reach (`reaches: Many`) and each
function argument (`Many`, as a task in the worst way); it performs its row (a stated row,
or the pass-through of ADR 0005); it can abort; it is `multi` if `may_be_multi` holds.

**An operation of a caller.** It lends and reads the places of the reference arguments
and `Caller..`; its result points into their wildcard places and into `Caller` (map N1), and in
the instantiated facts of a closure also into what the clause can name (`clause::captured_back`);
it can abort; it is `multi` if the operation is.

**Soundness of a summary** is a hypothesis, not a theorem: each part must contain each
effect of the body on its interface. The design reduces it to one procedure, `RELS`
guards its coverage, and the summary oracle tests it on runs (section 8.5).

As built (plan stage F5, `crates/weft-sema/src/analysis/`):

- `summary.rs`: `Summary` has the parts of the table above (`muts` with the callee root
  index of each place, `ret` with the stated places, the stated places of each part of a
  tuple, and the places that flow from the arguments), and the interface of each
  parameter (its name, its callee root index, its stated `in` place). `IPlace` is an
  interface root and its steps; `IPlace::cut` keeps `SIG_PLACE_STEPS` steps and a
  wildcard step. `Summary::has` matches each part of `RELS`. `Summaries` holds the summary
  of each function of the IR, or the reason why it has none yet.
- `sig.rs`: `from_signature` gives the summary of a function with a stated row (an
  extern function too). The parts that only the old inference has for a function with a
  body (`drops`, `holds`, `raises`) came from `Analysis::sigs` until stage F6; from plan
  stage R0i the declaration (`FnDef::sig`) gives the signature. A signature
  with a function value, a store into an `rc` object, a foreign change of an `rc` object,
  or a task gives a reason, and the program stays with the old pipeline. From plan stage
  R0b a function with no summary of its body uses `from_declaration` (6.8).
- `apply.rs`: `Sigma` maps `Param(i)` to the places of argument `i` (a reference
  argument, or a by-value argument whose parameter can hold references), `Held(i)` to
  the places that the references behind a reference argument point into (only if its
  pointee can hold a reference), `Group` to the group root, `Frame` to `F(n)`. Each run
  node has its own split ids and its own one-place instances. `transfer::call_out` gives
  the analysis and the templates one σ, one result and one list of stores.
- Rules that resolve this section (as the old lowering, `call_flows`): a result with no
  stated place for each reference can point anywhere inside each argument that can hold
  references (`Param(i)` wildcard); a result that names a type parameter gets the places
  of each by-value argument of a type parameter as they are; a reference argument gives
  the places behind it if its pointee can hold a reference. In a tuple result with stated
  places of its parts, the flows go only to the other parts. A one-place result (`&T` or
  `Option<&T>`, `T` with no reference) gets a one-place instance of each wildcard place
  (group A has no cycle).
- The part `stores` (R3RT6): a reference parameter whose pointee can hold a reference and
  whose root the call changes gets the references behind each other argument, a
  reference into another argument only if its pointee type can hold a reference to a
  part of the pointee of that argument, and the references of a by-value argument only if
  their types meet.
- `raises` is an abort of the summary (6.5), so the node gets `may_abort`; the old
  lowering gives none for `raises` alone.

As built (plan stage F6, `crates/weft-sema/src/analysis/`):

- `summarize.rs`: the summary of a function body is a projection of the facts of its
  component. `mutates_at` gives `muts`: each changed place whose root is a root of the
  interface (`Param`, `Held`, `Group`), cut at `SIG_PLACE_STEPS`; a change below a
  wildcard place is a change of its base; a covered place adds nothing. A change of a
  by-value parameter with no reference in its type is a `Param` place too, as the old
  inference says (W0701 asks for it; σ gives such a parameter no place, so a caller
  applies nothing). `escapes_at` gives `performs` and `aborts` through `Row`; a callee
  that `raises` gives `raises`; a callee that can resume more than once with no effect
  of its row (an unknown function value) gives `multi`. A body that the fact generator
  supports has no type parameter, so `drops` and `holds` are empty. As built (plan
  stage F20): a generic body is supported; its parts `drops`, `holds` and `forks` come
  from its facts with each type parameter linear (5.20, `factgen::generic`). `drops`:
  a value of a type parameter is live where its variable ends, gets a new value or is
  overwritten (`unconsumed`, `overwritten` of the spec). `holds`: such a value is live
  at a node that can abort or resume more than once (`abort_unhandled`, W0503), or it
  moves into a task; also a linear value whose `on abort` comes from a type argument (a
  `Task<T>` handle, OL-3a). At a call: a linear type argument in `drops` is a dropped
  value (also a linear closure in an argument of the type parameter, V056); a type
  argument in `holds` is a variable of a node of its own that can abort or resume more
  than once (an argument of the type parameter moves at `Main`, and the node gets the
  abort and the `multi` of `Main`; follow-up F20.2, 5.20); a nonportable type argument
  in `forks` is a `fork` branch of its own.
- The other parts of the summary of a function with no stated row come from its
  signature (`sig::build`): the parameters, the reads (the root of each parameter), the
  result (the stated places and the flows of 6.7 above), the stores and the `@ uniq`
  parameters. The part `ret` is not the value of `_0`: a reference into a local of the
  body at `Return` is `error(_0, Return)` at the callee, so the summary has no `Frame`
  place. This keeps the callers of the old pipeline; the value of `_0` is a later
  precision step. A function with a stated row has its stated row and the parts that
  its body gives (`raises`, `multi`, `drops`, `holds`).
- `unknown.rs`, an operation of a caller (map N1): the run node reads and lends the
  places of each reference argument (`call_arg` and `call_mut` with the root of the
  parameter, for W0312, as the old lowering), gives `call_arg` of the places of a
  by-value argument that holds references, and reads and lends `Caller..`. Its result
  points into the wildcard place of each reference argument, of the `Param` and `Held`
  roots of the parameters of the body (a place of a caller that the body can name: the
  root `Caller` stands only for the places that it cannot name), and into `Caller..`.
  The node has `escapes_at`, `may_abort`, and `multi_at` for a `multi` operation.
- The root `Caller` has the kind `Arg` and the text "a place of a caller". The
  references in a place of a caller point into `Caller..`. σ of `Caller` at a run node
  is the root `Caller` of the run node. A summary that performs an effect of its row
  also lends `Caller..` (the clause of a caller can change the places that a result of
  an operation points into), so a call of it makes such a reference invalid.
- A run node (a call, a perform) that changes a place of a local whose type can hold a
  linear value can put one there and keep the old value (`Vec.push`). The local then
  can hold a linear value: the state joins one, and the node gets `overwrites(S(l), n)`
  if the state says that the local holds none (`let v = []`), so W0601 holds at its end.
- A callee holds each reference argument until it returns: the `Ret` node uses each
  argument of plain data that holds a reference into a value that another argument
  moves (`both(&v[0], v)`). The move frees the value, so the reference is invalid
  (W0301 at the call).
- A stated place of the result in an `rc` group depends on the handles of the
  arguments (`Lower::group_arg_deps`): the handle places on the way to each argument,
  and the handle `h.*` of a reference argument to an `Rc` (or each handle below a
  reference argument whose pointee is `nonportable`).
- As built (plan stage C2, `analysis::apply::stated_places`): each part of a tuple
  result with stated places gets the same handles as a whole result. A stated place
  with a `Param(i)` root gets the handle places on the way to argument `i`; a stated
  place with a `Group` root gets the handles of the group. Before stage C2 a part got
  only the places of its stated place, so in `let (r, _) = pair_of(&a.items)` with
  `a: Rc<R>` and `pair_of(v: &Vec<u64>) -> (&u64 in v[], u64)`, a new value of `a` did
  not make `r` invalid. The fresh sweep found this hole (gen4, seed 1002955; probes
  `tests/gate/probes/sweep/c2_tuple_rc_*`). The old pipeline rejects these programs.

As built (plan stage F10.2, `analysis::apply::stores`; hole H-C of the second review of
stage F10): a callee can store a reference through a reference that its argument holds.
`put(v: &Vec<T>, out: &Vec<&Vec<&T>>) / mut(out..) { out[0].push(&v[0]) }` changes
`*out` (the part `muts` has `Held(1)`), and it also puts `&v[0]` into `*out[0]`. Before
this stage the part `stores` gave the stored places only to the argument (`out`), so
the referent (`inner` after `out.push(&inner)`) did not point into `v[]`, and
`v.clear(); print(inner[0].hp)` was accepted (a regression where the referent is
behind a parameter: a heap slot).

- The part `stores` reaches the referents of the references that the argument holds,
  with the reach of the part `muts`: each place of `σ(Held(j))` of a reference argument,
  and each place of `σ(Param(j))` of a by-value argument that holds references, whose
  root the node changes. Each such place gets the stored values as a weak update: a
  local joins them into its value (a variable of the local points into them), and a
  place that no local owns gets them in its heap slot (6.6, F10.1).
- The R3RT6 type rule holds for the referent too. The type of the referent is the type
  of the value of its root (a local, or the pointee of a reference parameter), or, if
  the node does not know it, any type that the references in the pointee of the
  argument can point to. A referent whose type cannot hold a reference gets nothing
  (`w: Entity`, held next to `h: H`), a held reference gets the references behind the
  other arguments, and a reference into another argument needs a type that can hold
  one (`can_hold_into`). A callee with `mut(out)` (no `..`) does not change `*out`, so
  it stores nothing through it (`q9_extend_fp` and `R3RT6_ref_arg_flow_fp` stay
  accepted).
- The summary of a body (`sig::build`) has a part `stores` for a by-value parameter
  that holds references too. A body that stores through a held reference changes a
  place of `Held(j)` (or `Param(j)` of a by-value parameter), and `summarize` projects
  that change into `muts`, so its callers apply the store.
- A callee that moves a reference from one referent of an argument to another one of
  the same argument (`out[0].push(out[1][0])`) is W0312 in the callee, so the part has
  no flow from an argument into itself.
- The programs are in `tests/gate/probes/fixes/f10/hc/` and
  `tests/programs/165_store_through_held_ref.wf` (claim F10-HC).

As built (plan stage F11, `analysis::transfer::value_out`, `apply::closure_sigma`,
`summarize::closure`; group C was a preview until stage F13 put it in the default set):

- The analysis gives a closure aggregate the value `fns = {Closure(c)}`, the cell root
  `x (cell)` of the variable of each `ByRef` capture (owned by `C(x)`: only `Dead(x)` and
  the unwinding of `x` end it, so a move and a new value of `x` keep the closure valid,
  O3-11; a capture of a capture of the maker gives the places that the reference of the
  maker points into), and the places and the linear part of each `ByMove` value. A `Kept`
  capture adds nothing: no reference points into the shared cell (V13), so a returned
  counter closure is valid (`d5_count.wf`), and a closure that borrows a captured local
  (`ByRef`) points into its cell, which the frame end ends (J5d, W0204).
- A `Call` of a function value applies the summary of each value that the callee can be:
  an item (as a `Call` of the item) or a closure of the component. A value that the
  analysis does not know (a parameter, a field, a result) is `Later` (stage F12). σ of a
  closure (`closure_sigma`): the parameters map to the arguments; `Capture(k)` of a `Kept`
  or a `ByRef` capture maps to α of the source of the capture in its maker, in the state
  at the run node, `CaptureHeld(k)` to what the value of the source points into now, and
  `CaptureDeep(k)` to what the references there point into (RR7, V103); `Capture(k)` of a
  `ByMove` capture maps to the place of the closure value, and `CaptureHeld(k)` to its
  references, without those that only a `ByRef` capture gives. So a closure that writes a `Kept` counter changes the root of the counter at
  each call (`mutates_at`; a task does so as `task_writes`, W0405, with stage F18).
- The parts of a closure summary (`summarize::closure`): `muts`, `reads` and `lends` are
  the places of `mutates_at`, `reads_at` and `lends_mut` with an interface root (callee
  root `STORED` for a capture, the root of the argument for a parameter); `performs` and
  `aborts` from `escapes_at` (each operation can abort), the failures and the `assert`s of
  the callees and of the body; `uses` are the `Kept` and `ByRef` captures (the body names
  each capture); `moves` the `ByMove` captures that a `move` or a `Consume` names;
  `rebinds` the `Kept` and `ByRef` captures that each normal path to a `Return` assigns
  as a whole (a forward must analysis on the IR); `puts` the references of each heap slot
  of an interface place at each `Return` (a store into a capture, into a part of it, or
  behind a reference), and the new references of each `ByMove` capture, with a reference
  into a local of the body as the `Frame` root, and the references that the body puts into
  the place that a result of an interface value points into (the root `Result`; the caller
  uses the places that its value gives back); `ret` the interface places of `_0`;
  `runs` each capture that the body calls (`Many` for two calls or a call in a cycle).
- At the run node: `Main` has the operands, a move of a callee whose local is `once`
  (`props.once`; a copy of the local moves it too, B12-fn-once, W0502), the parts that
  act at the call (`apply::main`), the uses of the variables of the sources of the `uses`
  captures (a new value of a captured reference that a change invalidates is W0301 at the
  call, RR7), and each value that the closure runs through a capture (`runs`): the value
  of the source of the capture at the run node applies its summary at the same node
  (V103, at most eight levels), and a source that holds a `once` closure moves. `Ret` has
  the result, the `puts` (a weak definition of the variable of each place), the new value
  of each `rebinds` capture (`rebound_at` of the variable and `points_into` of the stored
  places: F3-11 is valid, a new value on one path only is not), and a second application
  of a `Many` run. `FrameEnd` ends the frame root of a closure whose result or `puts`
  name its frame.
- A call of a function value keeps the abort edges of the IR, and gets `may_abort` only if
  a summary that it applies can abort. The part `multi` of a closure summary holds if a
  node of the body can resume more than once (F11-M1).
- A call moves the callee (`moved_at` of its variable) if a closure that the value can
  be is `once` (decision above; F11-O1, F11-C1). A call through a local that holds no
  value (it moved) applies no summary: the use of the local is W0302 or W0502.
- A closure that gives a linear capture a new value finishes the old value in its body
  (the drop pair, W0601 there); the call moves the variable at `Main` and gives it the
  new value at `Ret`, so the new value is no second overwrite.
- The calls of a capture in the summary of a closure body (in the terms of its interface)
  apply nothing there (their effects reach the run node of the closure through `runs`);
  a reference argument or a reference in the result of such a call is stage F12. In the
  instantiated facts the capture holds the values of the maker, so the call applies their
  summaries at its own node.

As built (plan stage F12, `analysis::transfer::value_out`, `apply_runs`, `unknown::code_of_caller`,
`summarize::runs_of`, `summarize::ret_fns_of`; group C was a preview until stage F13 put it
in the default set):

- Function sets (`domain::FnVal`): an item, a closure of the component, `Made(c, n)` (a closure that a
  callee made and gave back at run node `n`: the value holds its environment, so σ maps each capture to the place
  and the references of the value, `apply::made_sigma`), `Param(i)` (a value of parameter `i`, or a
  value inside it or behind it), `Capture(k)` (a value of a capture in the summary of a closure),
  and `Unknown`. A function parameter starts with `Param(i)`; a read through a pointer or of an
  element gives the values of the places (`transfer::fns_at`). A set with more than
  `domain::FNS_MAX` (1024, a limit of the resources; 32 before plan stage R0z WIDEN32) values
  drops its items for `Unknown` (the widening; the other values are finite). The widening can
  make the union smaller than the old set, so the join tells a change of the function set by
  the verified rule `weft_verified::widen::join_changed`, not by its size. A value with a function part that goes behind a reference (a heap slot) was stage F13:
  until F13 the program stayed with the old pipeline (heap slots of function values: 6.6).
- A closure aggregate holds the references of its `Kept` captures too (a closure that leaves its
  maker, or that a closure gives back, reads them). A call of a value that the analysis does not
  know (`Param`, `Capture`, `Unknown`) is code of a caller (map N2): it reads and lends the places
  of its reference arguments (not their wildcards: a stable place below them stays valid, as for
  the old lowering), the places behind them, the wildcard places of the references of the value
  (its environment) and `Caller..`; its result points into their wildcard places and into
  `Caller..`, and can be each function value of the arguments and the value of the parameter
  again; it can abort (`raises`), and it is `multi` if an effect of the row of its type has a
  `multi` operation (with no row: an effect of the program). It runs each function value that its
  arguments reach, more than once. As built (F13-fix): it also reads (`reads_at`, no `lends_mut`) the wildcard
  places of the parameters of the body and of the `rc` groups that their types reach
  (`transfer::caller_reads`): the value of a caller can point there, and the summary oracle
  found the reads (`let g = h.f; g()` reads `Hook.data[]`). A run in a task has no such reads (ADR
  0029, stage F4): the caller compares the places of the value with `TaskHow`. A change there through the value
  is not in the facts of the body: the caller applies the value that it gives, and its W0312
  check rejects a value that changes a place of another argument (map N2).
- Part `runs`: each run node of a `Param(i)` or `Capture(k)` value records a run with the places of
  its arguments (`transfer::RunOf`); `many` for two run nodes, a node in a cycle, or a run again.
  At a call of an item or a closure, `apply_runs` applies each value that the argument (or the
  source of the capture) reaches, and the values that their runs give back (four levels), with
  `Given::Opaque` (each parameter of the value gets the places of the run). A run is at `Ret`
  (`Applied::late`: the callee can change a place first, `clear_then`), at `Main` and `Ret` for
  `many` or for two runs (each order, `run_both`), and has no check of the arguments of the call
  against the value, only of its changes against its environment (`RunKind::Run`, W0312). A run
  again of a `once` closure is W0502. A value applies one time at a run node (Q3-2: a DAG of
  closures is linear), and the walk of each level is in a memo (plan stage R0z Z10, "As built"
  below); a chain deeper than 1024, or a run node of a chain deeper than 64 that asks for more
  than 4096 values, stays with the old pipeline (a limit of the resources; before Z10, a chain
  deeper than 64).
- Part `ret` (`Ret::fns`): the function values of `_0` at each `Return` in interface terms; a
  closure of the body goes out as `Made(c)`, with the places of its `Kept` captures (their values
  where the body makes the closure, `FnParts::made`). A caller maps `Param(i)` to the values that
  argument `i` reaches. A function that gives back a closure has the effects of the closure in its
  row (W0701, W0702 at a caller, as the old inference). The summary of each closure goes into
  `Summaries` for the callers.
- W0705 (ADR 0014, plan stage R0z W0705X): at each receiving position, at each depth of a
  declared type (a call argument, the stated result at `Return`, a field or a payload of a
  literal, a write into a place below a field or a parameter, a perform argument, a resume
  value), `factgen::flows` walks the declared type and the value tree together. A function type
  with a row gives `flow_effect` of the row and `fn_flow_effect` of the row performs of the
  values there (`param_effect` and `fn_arg_effect` for a function type at the top of a call
  argument). An item or a closure counts the `CapIface::Row` performs of its summary. A value
  of a parameter counts the declared row of the parameter at its path (the copies of the body
  give the path); a position with no row gives a row bound (`Summary::row_bounds`), and a call
  checks its argument against the bounds of the callee. A value that the body does not know
  counts the row of the declared field that it comes from, or each effect of the program. A
  position of a type parameter of the declaration is no receiving position, and the IR type of
  a local is not a promise (a join keeps the first row).
- A function with no body and a function value in its signature runs each function value of its
  parameters more than once and gives back `Unknown` and the values of its parameters
  (`sig::foreign_fn_parts`).
- Code of a caller performs the effects of the stated row of its function type (W0701 of
  `pub fn a(f: fn() / log) { f() }`); with no row its effects pass through.
- A linear closure that goes to a parameter of a type that is not linear, and that the
  callee does not run, is a value that the callee can drop (a `Dropped` variable: W0601).
- A place whose type has a function part (and cannot hold a linear value by its type)
  gets a linear value at a call of a function item only if an argument can hold one
  (`transfer::can_get_linear_with`): an item puts only the values of its arguments into
  a place of the caller, because a function value behind a reference stays with the old
  pipeline. A closure and code of a caller can make a linear closure, so their runs keep
  the rule of the type (false positive FP1 of the review of the ABC preview, F12-fix:
  `ffs.push(fs)` of a `Vec<fn()>` with plain closures was W0601). A run of a known closure
  with no unknown runs is an exception for a part of a function type: if the part `put_fns`
  of the closure gives the part only items and closures that own no linear value, the part
  gets only these values (`transfer::known_fn_slot`; corpus program 375: `j.f = || v.clear()`
  in a closure that captures `j` was W0601 for `j`).
- The places of a closure that a body gives back: its `Kept` captures, and the `Kept`
  captures of each closure that they hold, with the last value of each variable (the
  states before each `Dead`, `Em::last`).
- Code of a caller can run a function argument on another thread (ADR 0006): a closure
  that changes or lends a place, puts a reference, has a `ByRef` capture or a nonportable
  capture, and an item that changes a place, stay with the old pipeline when code of a
  caller can run them (the facts of tasks are stage F18; W0401, W0403, W0405).
- A place behind a parameter whose type cannot hold a function value gives no function
  value (`transfer::fns_at`): a closure that captures `world: &World` is no code of a
  caller where a callee runs it.
- A run checks the places that the value changes through its environment against the
  places that the callee gives to it and against the other arguments of the call
  (`Sigma::others`, W0312): the callee can keep references into them across the run. A
  change through a parameter of the value is a change of what the callee gives.
- A closure summary has no `lends` of code of a caller at the runs of its captures and
  parameters: a caller applies the values that it gives there. A closure that a callee
  made (`Made`) runs the values that it holds (follow-up F13.2, below).
- A function value carries the places that its environment points into wherever its
  values go (F12-fix, hole H2 of the review of the ABC preview): `store_fns` gives a
  place that a call changes the references of each function argument with its values
  (`fs.push(mk())`), a read of an element or a place behind a pointer of a type with a
  function part gives the references at the place (`place_value`), a result that is a
  value of an argument (`id(f)`, code of a caller) gets the references that the
  argument reaches (`transfer::reach_refs`), and σ of a `Made` closure maps a `ByRef`
  or `Kept` capture to each place that the value points into as well as to the value
  itself (`apply::made_sigma`): a closure that a closure gives back keeps the cell of
  its `ByRef` capture.
- Copies of a `Made` closure share its variables. A `Kept` capture whose variable a closure
  changes also maps to the root of the variable at run node `n` (`Role::State`,
  `apply::var_state`), or to the variable of the clause that made the closure. The heap slot of
  that root has the references that the runs put into the variable, and `CaptureHeld(k)` gets
  them too.
- A run of a parameter also gets values that `Run::args` cannot name: the arguments with the
  type of a type parameter that the value takes (`apply::generic_given`), and the results of the
  runs in `Run::from` (`f(h())`, `transfer::RunOrder`).
- The code of a caller can keep a reference that a run or an operation gives it, or have one of
  its own. So a summary says which of these places can be gone at a later run (`Run::lost`) or
  operation (`Summary::op_places`), and which places change before one.
  - A run or a change in a clause of the body is also at the nodes that run the clause
    (`changed_first`, `clause_sites`).
  - A clause at a run node sees the changes that come first after the uses of the node
    (`handlers::late_uses`): the changes of the callee, and the ends of the locals of the runs.
  - An abort path of a call has the changes of its late runs and tasks at `FrameEnd`
    (`templates::changes_before_abort`; program 398, test `runs_and_handlers.rs`).
- `Run::turns` of a function value has the other values of the interface that the body can run before
  it, and between two runs of it. A caller emits the task of each value alone, so it changes the
  places of the values in between before the next run (`Applied::between`; programs 458 and 461, test
  `callback_turns.rs`).
- The references that a value stores come into their places at `Ret`. `Applied::behind` has the places
  that other values change that the callee can run later: a task slot changes them at `Ret` too
  (program 463, test `callback_refs.rs`).
- A closure can start a task in a scope of its maker. `Summary::task_uses` has the places of the
  task, and `Run::follows` has the values that can run after the start (program 455).
- A function can keep a reference while code of its caller runs. A run gives this in `Run::kept`,
  an operation in `OpPlaces::kept` (with the effect of the operation). The caller compares these
  places with what the callback or the clause changes at the call: W0312 (`roots::KEPT`,
  `roots::KEPT_OP`; programs 380 and 381, test `kept_rc_refs.rs`).
  - A callee can change a place after it runs a value. If the value waits at a `multi` operation, a
    later `resume` continues a copy of its frame. So the summary has the changes after a run
    (`Run::later`), and the caller that knows the value compares them with `OpPlaces::kept`: W0312
    (`roots::KEPT_COPY`, `templates::rest_copies`; program 454, test `moved_calls.rs`).
  - The handles on the way to an argument (`Sigma::deps`) are kept places too: a new value of an
    `Rc` handle can free the object behind it (`apply::kept_places`).
  - The code around a clause waits while the clause runs. So a run or an operation in a clause
    also keeps the places of the code that performs (`factgen::Waiting`), and a parameter of the
    clause stands for the places of the arguments (`handlers::argument_places`).
  - A callee can give a clause a reference into an `rc` group, which is no argument of the call.
    The clause must not change that place in another way. `OpNodes::at` says which parts of the
    group the callee gives (`handlers::exact_places`).
  - The variables of D-COPY-REFS find the changes at a `multi` operation: W0301, and no W0312.
- A clause can move a part of a value: the payload of an enum in a `match`, or a field. A
  reference into the part is invalid after the move (W0312, also if the place of the reference is
  a wildcard). A reference to the whole value stays valid, but nobody can read the part through it
  until the part has a new value (program 382, test `enum_payload_refs.rs`):
  - The clause reads the part through its parameter on a path from the move with no new value of
    the part: W0312 at the node that runs the clause (`handlers::open_moves`,
    `handlers::moved_under_param`).
  - A function that waits at the operation reads the part after the operation, before it gives the
    part a new value (`OpPlaces::read`, `factgen::read_after`), and a path from the move reaches a
    `resume` with no new value of the part: W0312 at the call.
- A closure can give an operation of a captured capability a reference into its own frame
  (`Summary::gives_frame`). The frame is gone when the clause continues after its `resume`, so a
  read of the parameter there is W0301. A node of the closure gives such a place in two more ways
  (`Handlers::cap_given`; program 397, test `frame_refs.rs`):
  - The node runs another closure, whose environment is no argument of the call. The places that
    this closure gives are in `Summary::gives`, also those of its captures.
  - The node runs a closure or a function that gives a place of its own frame.
  A function item is a value too, and it performs through its row (program 408):
  - A callee runs it (`run(h)`): the item can give a place of its frame, or a place of the frame
    of the callee that it gets as an argument (`clause::cap_given`).
  - The body runs it (`let f = h; f(&y[0])`): the item can give each argument, and it lends only
    `code_lends`, as a call of the item does (`Sigma::local_ops`).
  - A function whose node runs such a value gives a place of a frame too (`gives_frame`).
  The end of a handler ends the frames of the callees of its clauses, as it ends the locals of
  the clauses (`Roots::frame_roots`).
- Code of a caller that a callee runs also gets the places behind its arguments (`Held`), but not
  if each parameter of the function value is a reference to plain data
  (`transfer::ref_to_plain`): such an argument leads to no other place.
- A `Kept` or `ByRef` capture of a `Made` closure whose variable is a variable of the
  body of the run node, through the `Kept` and `ByRef` captures of its makers
  (`let mk = || || { o = Some(first) }` in the same body), maps to that variable only,
  as for a closure of the component (`apply::made_capture_source`; hole H7 and false
  positive FP4 of the third review of the ABC preview). The closure changes and reads
  each captured variable at its own place, and a reference that it stores into one
  capture goes into the value of that variable (`Some(e)` points into the referent).
  Before, each such capture mapped to all the references of the value: a push into
  `rs` was a change of `w`, and the variable `o` did not get the reference. A capture
  whose variable is not in the body (a maker that a callee gives back) keeps the
  mapping to the value and its references.
- A run that a callee does late (at `Ret`, `Applied::late`) lends at `Main`: the callee
  runs the value before it returns, so the lend invalidates each reference that lives
  across the call, but not the result of the call. The body of the callee checks that a
  run leaves its result valid. A capture that the call rebinds at `Ret` keeps the lends
  at `Ret` (`templates::emit_apps`; false positive FP3 of the third review of the ABC
  preview: `fn g2(m) { let g = give(m); g() }` was W0301 at `g()`).
- The result of a run node whose type holds no reference and no function value (no
  type parameter) gets none (`transfer::typed_result`): the values of a run join their
  results, so the `()` result of a tail call `g()` pointed into the environment of a
  closure that a maker gives back (W0204 class of the third review of the ABC preview).
- The result of a run of a closure maker through a closure or a callee (`|| mk()`,
  `give(mk)`) points into the environment of the closure that the maker makes: the
  places of part `ret` of the maker with σ of the maker at the run node
  (`transfer::result_refs`, for a maker with no parameter, through `RESULT_DEPTH`
  captures that give back captures). Before, only the W0204 of a unit tail call caught
  a made closure that reads a reference that its maker took (`n1c/c05`).
- The closure-copy rule of a callee (`once_copied_out`, the copy-out at a run node)
  also holds for an argument of a type that holds references (an `Option`, a tuple,
  a `Vec` of references, `templates::through_ref`): the call moves the owners of each
  referent behind which a `once` closure can be (`templates::once_vars`, two levels),
  and the argument itself if it holds a `once` closure by value (old holes b14-agg of
  the third review of the ABC preview: `ro(Some(&fs))` two times).
- A callee that puts a closure with a linear capture into a place of its caller (part
  `put_fns`) makes the local of that place linear in the facts
  (`templates::put_linear`, as `fn_linear_args` for a closure argument): W0601 where
  the caller can drop it (`fn add(ks: &Vec<fn()>, t: Tx) { ks.push(|| rollback(t)) }`,
  a hole of stage F13 that the rerun of the review sets found).
- The result of a run of a value of a parameter is `FnVal::ParamResult(i)`, not the
  parameter again, and part `runs` keeps a run of the result apart from a run of the
  parameter (`Run::result`). A caller applies to a run of the result only the values
  that the runs of its values give back (`transfer::results_of`), and a run of a
  parameter and a run of its result are not two values that run in each order. So a
  `once` maker that `fn go(m) { let g = m(); g() }` runs one time runs once (the W0502
  class of the third review of the ABC preview); a maker that a callee runs two times is
  still W0502. Part `ret` gives back `RetFn::Param(i)` for a result, as before.
- Stricter than the old pipeline by design (map N2): a result of code of a caller
  (`let g = m()`) can point into `Caller..`, so a later run of code of a caller, or a
  `fail` operation through a callee, between `m()` and the use of `g` makes it invalid
  (W0301; `twice(m) { let g = m(); let h = m(); g(); h() }`). A `fail` operation does
  not resume, but its clause runs before the body unwinds and an `on abort` function can
  read a reference that the clause invalidated, so the lend stays on both edges: the
  facts have no node for effects of the abort edge only. Ledger `new-fp` (`stricter`).
- The result of a closure maker keeps its effects in a second closure and in a callee
  (F12-fix2, hole N1 of the second review of the ABC preview: `let mk2 = || mk()`,
  `|| run(mk())`, `fn go(m) { let g = m(); g() }`):
  - The result of a run of a function value of the interface (a parameter or a
    capture) is that value of the interface again (`FnVal::Param`, `FnVal::Capture`),
    with no `Unknown`. The caller knows the values that it gives, and it applies their
    results (`transfer::with_results`), also at a run of a capture.
  - A capture that a closure gives back (`RetFn::Capture`) carries the places that the
    environments of its values point into (`transfer::capture_refs`).
  - A cell root in the environment of a `Made` closure or of code of a caller also
    stands for the current value of its variable (`transfer::cell_values`): the
    closure changes the variable through the cell (6.3).
  - A `Made` closure that a run gives back is not in the place of the value that runs:
    σ maps its captures only to the places that the value points into.
- A callee whose result is a function value of a reference argument (`RetFn::Param` of
  `first(fs: &Vec<fn()>) -> fn() { fs[0] }`) copies the value out of the referent: when
  it can be a `once` closure, the `Ret` node moves the owners of the referent
  (`templates::once_copied_out`, the closure-copy rule of 5.22; old hole `b14` of the
  review of the ABC preview, F12-fix). A closure that gives back such a copy does the
  same at its call. A callee or a closure that runs a `once` closure that it copies out
  of a referent (`fn runfirst(fs: &Vec<fn()>) { let g = fs[0]; g() }`) moves the owners
  of the referent at the run node (`templates::emit_apps`, `once_args`), so a second
  run is W0302 (old holes b14-run of the second review of the ABC preview, F12-fix2).
- Part `dups` has the parameters whose function value the body can use two times, where
  one use at least is a copy that it gives back or stores (`(f, f)`, `f(); f`,
  `w.push(f); f`, `w.push(w[0])`). A `once` closure there is W0502, or W0302 for a value
  that a variable holds (`templates::dup_args`). `analysis::dups` finds the part: the
  uses come from the states at `Return`, and `dups::reads_twice` asks for a second read
  of the same place on one path. So `[f, g]` and `if b { (f, g) } else { (g, f) }` are
  no copies. A body that gives its parameter to such a callee has the part too.
- A run in part `runs` has `maybe` (`Run::maybe`, F12-fix H5): a normal path of the body
  from its entry to a `Return` passes no block whose terminator runs the value
  (`summarize::returns_without`). A linear closure that goes to such a parameter can go
  away with no run (`templates::dropped_fn_args`: a `Dropped` variable, W0601). A
  closure literal gives the `E` variable of a `ByMove` capture of a type with a function
  part the flags of a linear value when the captured value is a linear closure
  (`templates::linear_fn_captures`): a closure that runs it on some paths only is W0601
  at its `Return`. A run that a callee gives (part `runs` of its summary) is on some
  paths only at the run node when it is `maybe` in the callee, and a run that code of
  a caller can do is on some paths only (`RunOf::maybe`): the block of such a run node
  is not a block that runs the value (hole H5b of the second review of the ABC
  preview, F12-fix2: `fn outer(f, c) { maybe(f, c) }`).
  The search runs over the nodes of the function, with the nodes of its `scope` and
  handled bodies (`factgen::unsure_runs`, hole hunt round 18).
- A run in part `runs` also has `late` (`Run::late`): a path of the body reaches an abort
  before a sure run of the value. A linear closure that goes to such a parameter gets a
  held node at the call (`templates::held_closure`) with `may_abort`, so each captured
  linear value needs `on abort` (W0602). `caught` (`Run::caught`) says that a
  handler of the callee can catch such an abort: the node has `may_abort` then also if the
  call node has none. The part `lost` (`Summary::lost`) says the same for a type parameter
  of the part `holds` (hole hunt round 18, program 400).
  `Run::before` (track P) is about the value of the parameter in the frame of the callee, and
  counts an operation of a caller too. The two parts came from two branches, and both stay.
- A closure maker whose result is linear (`Ret::linear` of one of its values, also
  through a maker of makers, `templates::gives_linear`) that goes to a callee is
  W0601 at the call, also when the callee runs the maker: the callee does not know
  that the result is linear, so it can drop it (hole H3b of the second review of the
  ABC preview, F12-fix2: `fn go(m) { let g = m() }`). The old pipeline rejects each
  of these programs too.
- A run node in a cycle that changes a local whose type has a function part (and cannot
  be linear by its type) gives it `overwrites` (`templates::gets_linear_but`) also when
  the state joins a linear value of the back edge: the local starts empty
  (`Vec.new()`), so on the first run of the node it holds none (F12-fix H6: linear
  closures pushed in a loop; the push of the next iteration is W0601, as in the old
  pipeline).
- A container that gets a closure holds its places (F12-fix H4): at the `Ret` node of a
  call that changes a place whose local can hold a function value, the holder of the
  place (its `S` variable or heap slot, `templates::store`) gets the places that the
  environments of the closures of the arguments point into (`templates::fn_stores`, the
  facts of `transfer::store_fns`). So the end of a `ByRef` capture or a change below a
  reference of a `ByMove` capture makes the `Vec` invalid; in a loop the next `push` is
  the first use.
- Part `ret` has `linear` (`Ret::linear`, F12-fix H3): `_0` can hold a linear value at a
  `Return` and its type has a function part (no type parameter, not linear by its
  type), so a linear closure that the body gives back (also in a `Vec`, a field or an
  `Option`) makes the result of a call linear (`apply::ret_value`). A caller that drops
  it is W0601; the old pipeline reports the maker (R3RT5 W0204).
- The results of a run (`transfer::with_results`): a closure of the body that gives back a
  capture gives the values of the capture, also through a chain of closures that give
  back closures (16 levels; a longer chain stays with the old pipeline).
- A linear closure that goes to a function value can go away there (a `Dropped`
  variable, W0601): code of a caller can drop it, and an item or a closure that does not
  run it drops it (`templates::dropped_fn_args`). Code of a caller that can run a `once`
  argument runs it again (W0502). A function value that an operation gives to a handler
  stays with the old pipeline (stage F14).
- `Dead(l)` keeps the value of a variable that a closure keeps (`Kept`): a closure that a
  loop makes from a local of the loop body runs its last value after the loop.
- A pattern that binds a part that can be a `once` closure moves the part only: the other
  parts of the same pattern are no use of a moved value.
- A run argument that points into a local of the body (`f(&x)`) is the frame root of the
  run node (`IRoot::Frame`): a closure that keeps it outside the call holds a place that
  goes out of scope at the `FrameEnd` of the call (F3-2, W0301).
- The old lowering stays in the `ir` pipeline (the checks of `typeck`). Its property query
  `Lower::closure_has` looks at each closure summary one time (a visited set), so the
  Q3-2 repros check in less than 50 ms (`Work::closure_queries`).
- A function item as a value whose summary drops or holds a linear type argument stays
  with the old pipeline (`factgen::checks::item_value`, `check_item_value` of the old
  lowering; the facts have no node for it).
- Not done: a run as a task (W0405 of code of a caller, stage F18), the environment of a
  `Made` closure capture by capture (a wildcard environment can give a W0703 that the old
  pipeline does not give, `44_returned_fns`).

As built (plan stage F13, `analysis::summarize::stored_parts_of`, `transfer::put_values`;
group C stayed off until the review of the C shapes passed, and F13 part 2 put it in the
default set):

- Part `stores` of a function body has two halves. The signature gives the references
  that go behind a reference parameter (R3RT6, F10.2, as before). The body gives the
  heap slots of the interface places at its `Return` (`Summary::puts`, `put_fns`): a slot
  of an `rc` object (its references), and each slot with function values (the values in
  interface terms, `RetFn`, with the places of their environments, as part `ret`). A
  closure summary gets `put_fns` for its slots too. A function that stores a closure has
  its effects in its row, as a function that gives one back (`summarize::made_effects`,
  W0701, W0703 as the old inference).
- At a run node (an item call, a value of an item, a closure) the caller maps `puts` and
  `put_fns` with σ: the references go with the part `stores` (a weak definition of the
  holder; the W0204 store check gets them), and the function values join the move path of
  the place, or its heap slot (`transfer::apply_put_fns`). `RetFn::Param(i)` gives the
  values that argument `i` reaches.
- A foreign function that changes an `rc` object can put each argument there
  (`sig::foreign_group_puts`, as `Lower::group_stores_of`); before F13 it stayed with the
  old pipeline, and so did a function whose old signature had `group_stores`.
- Part `reads` gets the reads of a place of an `rc` object (the summary oracle found that
  `run_hook(h)` read `Hook.f` with no `reads` place for it).
- `reaches` (a callee that can run a stored value that its arguments reach) is the part
  `runs` of a value inside or behind a parameter: the caller applies the values that the
  argument reaches, the heap slots included. Plan deviation: there is no
  `analysis/heap.rs`; the slots are in `domain::State` (F10a), cut by the widening of the
  places that α gives.

As built (plan stage R0z Z10: a chain of function values deeper than 64; `transfer::Apps`,
`Apps::reach`; `docs/plan/core-ir.md`, "Z10 as built"):

- A run node applies each value of a chain at its level (`apply_value`, `apply_runs`), and the
  facts are the facts of a walk with no bound. Before Z10 the end of each level walked the values
  of all the deeper levels again (the keys of the interface that a value reaches, `lifted`, and
  if one of them can resume more than once, `multi_keys`), so a chain of `n` closures cost about
  `n^4` (a chain of 200 took 160 s with no bound). Now:
  - `Apps::inner` has, for each value, only the values that its application asks for at the next
    depth (`Apps::kids`); a deeper value is a value of one of them, so the walk reaches the same
    values.
  - The walk from a value (`Apps::reach`: the keys of the interface, and if a value of the walk
    that is no value of the interface can resume more than once) is in a memo (`Apps::memo`).
    A walk stops at a value whose walk is in the memo, so each level costs one step.
  - The memo key is the value at the run node: the result of the walk depends only on `inner`
    (the values of each application of the value, each set of places) and on the app of each
    value (`seen`: its summary). A change of `inner` of a value, or a new app of a value with a
    new summary, clears the memo if a walk went through that value (`Apps::touch`,
    `Apps::note_app`). A new app of an item or a closure that has an app keeps the memo: the app
    has the summary of the value. The places, the handler environment, the task, the `once`,
    `multi` and repeat flags of an application are not in the memo: each application still
    makes its own app with them; the memo has only the walk.
- The limits of the resources (fail-closed: the old pipeline checks the program):
  `RUN_DEPTH` (1024 levels), and `DEEP_ASKS` (4096 values) for a run node whose chain is
  deeper than 64 (`Apps::deep`). A chain of `once` closures captures each level by a move, so
  the value of each level holds all the deeper closures, and a level asks for each of them: such
  a chain deeper than 64 stays with the old pipeline, as before. A run node with no chain deeper
  than 64 has no new limit, so its facts are the facts of main.
- The old lowering (the checks of `typeck`, effect inference) is in the `ir` pipeline too. Its
  walk of a chain (`Lower::late_join`, `late_once`) compared lists for each level; it uses sets
  now (the same facts), so `closure_chain_800` takes about 10 s there in place of 20 s.
- A chain of closures that give back closures (`transfer::with_results`, 16 levels, stage F13)
  is another walk; Z10 does not change it.

### 6.8 Effect inference and signatures

Effect rows are a part of the summaries: the effects that a body performs through `Row`
capabilities, directly or through a callee whose capability resolves to `Row` at the call.
The fixpoint of 6.6 is the effect inference. It needs no re-lowering of a body. The parts
start empty and only grow, so `parts_limit` and W0704 go away; W0706 stays as a guard: a
row that grows past the height of its lattice shows a bug.

`analysis::sig::to_effect_sig` projects a summary onto the `EffectSig` of today, for its
users outside fact generation: W0701 (a public function states less than it infers),
`weft deps` (W0901, W0902), the `pins` part that the interpreter reads (ADR 0010). The gate
compares this projection with the `EffectSig` of the old pipeline for each function
(stage F6 of the plan), as a check of the inference.

As built (plan stage F6): `analysis/callgraph.rs` is the fixpoint of 6.6. The graph
links each function body to each function item that a `Call` in its component names
(stage F11 and later add closures, clauses, continuations, tasks and `on abort`
functions). Tarjan's algorithm gives the strongly connected components, callees first.
Each summary starts with the stated row (or an empty row) and empty inferred parts
(`sig::Inferred`). A round runs the fact generator on each body of the component with
the summaries of now and joins the projection of its facts into the inferred parts. The
first round with no growth is the fixpoint; a component of one function that does not
call itself needs one round. The emit pass takes the facts of the last round of each
body. W0706: a row that grows more often than `infer::growth_limit` (the height of its
lattice) stops the iteration of its component, and each function of it gets W0706; the
`ir` pipeline drops the W0706 of the old inference. As built (plan stage R0b): a body
with no IR (a type error, W0303) and a body that the fact generator does not support
give their callers the worst case of their declaration (`sig::from_declaration`); the
summary reads only the types, the stated places and the stated row, never the parts of
the old inference. With no stated row the body can change each place that a parameter
reaches and each `rc` object, and perform each effect of the program. It can abort,
resume more than once, give a place of its frame, and drop or hold each type parameter.
It runs each function value of a parameter many times, also as a task on another thread
(not `foreign`: the run node gives the accesses of the task, so a race is W0403 or
W0405 at the call). A program in scope with such a body always has an error for it
(`irbuild::Entry::reported`). For a body that the fact generator does not support the
program goes to the old pipeline, and the note names the reason of that body, not a
call of it. Before R0b these callees used the signature of the old inference, and a
part that a summary cannot carry (a function value that the callee keeps, a task) sent
the program to the old pipeline.

`sig::to_effect_sig` gives the changed places (a `Held` root is its parameter with a
first `Held` step; the text is the name of the parameter and the text of each step; a
place cut at 8 steps has the text `..` at the cut), the effects through `Row`,
`raises`, `multi` (only for an unknown function value), `drops` and `holds`. A
function with a stated row keeps its row. In the `ir` pipeline the signatures of the
analysis (`Analysis::sigs`, `BodyFacts::effects`) are these, so W0701, `weft deps` and
the interpreter read them; W0701 comes from them, with the text of the old lowering.
`weft-gate sigdiff` compares them with the old ones on each program in scope; each
difference needs a ledger entry of class `sig`.

Issue #187: an effect that a body has in its row only because a closure that it gives
back or stores performs it (`summarize::made_effects`) is a row-only effect
(`Inferred::performed`, `Summary::row_only`). The row and `to_effect_sig` keep it. But a
call of the function does not perform it: the summary has no abort and no `multi` for
it, and lends no place for it. At the call node `apply::main` gives `escapes_at` for the
row, and notes the node in `Handlers::row_only_at`. A local handler of the effect
handles it there for the row (`handlers::row_only_handled` removes the `escapes_at`), but
no clause runs at the node: the run node of the closure runs the clause. The summary of
the caller does not count such a node as a perform, so the effect stays row-only through
a function that gives the closure on.

The changes of such a closure are row-only in the same way (corpus 471). Through its
captures, a closure that a body gives back or stores changes places of the interface
(`summarize::made_effects`). These places go to `Inferred::row_muts` and
`Summary::row_muts`, not to `muts`. The row and `to_effect_sig` keep them (W0701). But a
call of the function does not change them: `apply::main` gives no `mutates_at` for them,
so a reference into such a place stays valid across the call of the maker. The run of
the closure changes them. Three checks stay at the call: the call gives `call_mut` for the places
(the closure can see two arguments as two places, W0312), and a `mutates_at` for a place
of a `@ shared` parameter (W0402) and for a place that the stated row of the body does
not name (W0703). A place of `row_muts` that the body also lends at a node of its own
(`lends_mut`) stays in `muts` too, so the summary covers each change of the body (the
summary check, gap 3). A closure body has the part too: `summarize::closure` takes the places of
`Handlers::row_muts_at`, and `made_effects` reads `row_muts` of each closure that the
body gives back. A node of a clause body changes the places (a `mutates_at`): the copy
of the clause at the node that runs it takes only `mutates_at`. `apply::main` notes the places at the node in
`Handlers::row_muts_at`, and the summary of the caller adds the places of the interface
to its own `row_muts`. So the changes stay row-only through a function that gives the
closure on. Code of a caller that gets a closure that a callee made (`FnVal::Made`)
runs it with the operand of the argument that holds it: the value of the closure holds
its environment. If two arguments hold one such closure, one operand does not give the
two environments, and the fact generator does not support the run (W0708). The values of
an argument include what their runs give back (`with_results`, `arg_all` in
`transfer::apply_value_at`). Each one gets the operand of the argument, and, when the
code runs values as tasks, the task of the argument (`task_run`, `task_how`). So the
changes of a closure that the code can get from a run of an argument are in the tasks of
the call (W0405). Only a value that the argument holds itself gets `via`: a caller that
knows the code keeps the worst way for the other runs.

As built (plan stage R0i, part a): the `ir` pipeline reads no part of the old inference
and no fact of the old lowering, but the exports of a body with no IR
(`factgen::exports::copy_old`; plan stage R3 removed it with the old lowering). The parts:

- The declaration of each body (`BodyDecl` in `Analysis::decls`: the function, the
  unit, the module, the name, `library()`, `started()`, `no_runtime()`) comes from the
  program and the options. It gives the first facts of a body (`factgen::seed`), the
  entries of the builder and the nodes of the call graph.
- The names that the diagnostics show for the user effects (`FnFacts::effect_names`,
  `hidden_effects`) come from the facts of the IR (`decls::effect_names`, with
  `std_effect`): the effects that escape, the stated effects, the effects that a clause
  performs, the handled effects and the effects of function arguments. Before, the
  seed took them from the old facts, so an effect that only the IR facts name showed
  its identity (`main.Note`) with the note of a private effect.
- A signature part of the declaration (the types, the parameters, the stated places,
  the stated row, `declared`) comes from `FnDef::sig`. The part `pins` of a function
  with a stated row comes from its body only (before: also from the old inference).
- `factgen::ir_sigs` gives `IrFacts::sigs`: the declaration of each function, with the
  row of the summary of each function with IR. A function whose body has no IR gets the
  row of the worst case of its declaration (`sig::from_declaration`, the summary that
  its callers apply; a stated row stays), so the authority of a dependency (`weft
  deps`, W0901) does not get weaker for it (R0i fix; part a gave it its declaration,
  and W0901 of `fixes/r0i/pkg1_deps_noir` went). `IrFacts::no_ir` names these
  functions, so `weft-gate sigdiff` does not compare them. A test body has an empty row
  (`BodyFacts::effects`): it has no signature and no summary.
- W0118: `checks::on_abort_rows` reads the summary, and the part `reaches` is the
  summary too (`checks::reaches`), only for a function with IR (the worst case runs
  each value of its parameter, and its other parts give W0118 already). It is a run of
  the part `runs` of a capture or of a parameter whose type has a function part (a call
  or a task: a local `Fail` handler around a scope catches the failure of the scope,
  so the task gives no other W0118; `fixes/r0i/r31_*`), or the new summary part
  `unknown_runs`: the body runs a function value that it does not know (code of a
  caller that is no value of the interface: a value from an `rc` object, an extern
  result), also through a callee (`Handlers::unknown_runs_at`), with no regard to the
  `multi` operations of the program (`unknown_multi` is `multi` of the program, and the
  worst case of a callee with no IR has it). A task of a value of a type parameter
  (`s.spawn(|| x)`, `verify/s5/R3x/p1/c14_task.wf`) does not count. An emit that gives
  no W0118 (a test hook) gets the rows of the summaries from `factgen::run`.
- `fip` (W1001 to W1004): `factgen::run` checks each `fip` function with the
  signatures of the `ir` pipeline; a function whose body has no IR takes its
  declaration there, not the worst case (the program has an error for the body).
- `irbuild::reported` counts no code of `OLD_INFERENCE_CODES` (W0118 and the `fip`
  codes, which `analyze` gives from the old signatures for the old pipeline).

As built (plan stage F13 part 2, group C on): `DEFAULT_GROUPS` is A, B and C, so the
`ir` pipeline checks closures, function values and stored function values by default.
The signature diff with the groups A to C has these classes (one `sig` entry each in
`tests/gate/ledger.toml`):

- The parts of the old inference for the function values of a body (`passthrough`,
  `lent`, `ret`, `stores`, `reaches`, `reach_given`, `reach_repeats`, `repeats`,
  `ret_refs`, `fn_stores`, `fn_store_refs`, `group_stores`, `tasks`, `task_runs`):
  `to_effect_sig` does not give them. The summary holds the same facts in its parts
  `runs`, `ret`, `puts` and `put_fns` (6.7), and the `ir` pipeline applies the summary
  at each call. This is most of the difference (1813 of 1841 functions on tier 1).
- `multi` of a run of a function value that the body reads from a field or a
  parameter: the summary has the run in `runs`, and the caller applies the `multi` of
  the value that it gives.
- `muts` of a maker of a maker (`|| || w.entities.clear()`): the old inference puts the
  change of the made closure into the maker; the summary keeps it in the made closure
  (more precise).
- `named` of the old hole RR7 (a rebind of a captured function value): the `ir` summary
  has the effect, the old one does not.
- `muts` of `Sigma::others` (a function parameter that runs with two reference
  arguments changes both): larger than the old place set, sound.
- The text of a place (a segment step, a cut place with `..`), and a wider place at the
  cut of the summary (generated probes of tier 2, groups A and B).

The diff also found two holes of group C (follow-up F13.2 of the plan): an unknown
function value that runs in a body (a capture of a made closure that holds a function
parameter of the maker, `mk_call(push1, world)()`; a function-value local that a
closure gives a new value, `let set = || { g = grow }; set(); g(world)`) was code of a
caller, and its `lends_mut` of the reference parameter and of `a place of a caller` did
not reach the summary of the body. A caller of the body then missed the change
(`verify/p/v06_ret_paths.wf` `ret_passthrough` and the mutant `m01258_43_loops.wf`
`item_later_pub` showed it in the diff; the summary oracle failed on a caller).

As built (follow-up F13.2): the root cause is that the summary of a function body had no
part for code that the body runs and that no caller gives. Code of a caller of a value
of a parameter is in the part `runs`, and the caller applies the value that it gives
there. Code of a caller of any other value (`FnVal::Unknown`) changed the places of the
body only. Two values were code of a caller with no reason:

- A capture of a closure that a callee made (`Made`). The closure holds the values that
  it runs in its own value (`summarize::fn_parts_of` puts the values of each `Kept`
  capture into the part `ret` of the maker). A run of a capture now runs each of these
  values with the places of the run (`transfer::made_held`, through `apply_runs`); a
  capture that is not `Kept`, or a value with no known values, adds code of a caller.
  A node applies each value one time for the arguments of the call and one time for
  each set of places that a run gives it (`Apps::modes`): `f = mk_call(push1, w)`
  holds `push1` and is not `push1`.
- A local that a closure of the body gives a whole new value (part `rebinds`): the new
  value is the value that the closure puts into the capture (part `put_fns`), not
  `Unknown`.

The summary of a function body has the part `lends` (`Inferred::lends`): the interface
places of each `lends_mut` of a summary that the body applies with no entry of `runs`
(`Em::own_lends`): code of a caller of a value that the body does not know, a callee
or a closure that lends. The caller applies it at each call (`apply::main`). A closure
summary keeps these lends at a run node of `run_nodes` too.

A value that a closure runs through a capture changes the places of the environment of
the closure through that environment (`Sigma::env`): the change has the root of the
environment (`STORED`), as the places of `cap_helds`. Before, a closure of the body that
a callee runs (`let f = || g(world); call0(f)`) got W0312 against its own environment
(a false positive of the `ir` pipeline).

Each of the 5 repros and `f13p2/t/rb.wf` is W0301 at the line of the old pipeline, and
the clean twins are clean (probes `tests/gate/probes/fixes/f13d/`, claim F13D-UR;
test `crates/weft-check/tests/data/fn_values/unknown_runs.wf`). The signature of
`ret_passthrough` and of `item_later_pub` now has the change of the old inference.
A value that a callee gives to a run of a maker parameter (`fn rp2(m, w) { let f =
m(push1, w); f() }`) stays code of a callee for a caller of `rp2`: the part `runs` has
places, not function values, so a caller of `rp2` with a maker `mk_call` changes `w`
through code that it does not know (stricter than the old pipeline, sound).

### 6.9 Checks in Rust, and diagnostics

These checks stay outside the spec in the migration (ADR 0002 lists why), but they read
the IR and the analysis, not a surface walk:

| Code | Check over the IR |
| --- | --- |
| W0313 (capability) | At the end of the capability root of handler `h` (the `Dead` of the `Cap` local at the frame end of the handled body, and on each cleanup copy of its chain), a value that holds that root leaves: `_0` of the handled body, the value of a clause, a variable of the site that has a cell, a heap slot that a site variable or a parameter reaches, or a `stores` entry. Each leak is W0313 at the span of the `handle` expression, as today. An `error(R, P)` of the spec whose evidence free is a capability root folds into that diagnostic as a note (its fact key goes into `Diagnostic::facts`). This keeps the escape rule of `codes.rs` and the 61 corpus markers (feasibility judge, 3.2). |
| W0313 (continuation) | The same at the end of the continuation root (the frame end of the clause): a value that holds the root leaves through an upvar, `_0` of the clause, a store, or an argument of `resume`. The span is the leaking statement, as today. |
| W0314 | A task (a `Spawn`, a `Fork` branch, or the `tasks` and `runs` parts at a run node) holds or uses a capability or a continuation of a handler that is on the stack of another task. A query over the `tasks` part and the abstract values. As built (F19, `templates::task_w0314`): an operation of the summaries that the task runs through a captured capability, an effect of the row that a local handler of the body handles, an effect that is not standard of a closure, or (with no runtime) any effect, except `Fail` and `Async`, is W0314 at the task; another effect goes to the summary part `task_effects`, and a call whose callee has a `task_effects` effect that a local handler handles is W0314 at the call. As built (plan stage R0c): the bodies of the closures of a task that W0314 rejects go into `Handlers::w0314_bodies`. A clause run at a node of such a body (or of a body inside it) is on another task, so the region of the `resume` of the clause (6.5, `Region::starts`) does not need a node of the handled body for it. Before R0c such a program went to the old pipeline ("a perform whose rest of the handled body the facts do not find"). The program has W0314, so the `ir` pipeline rejects it: the region of the `resume` loses only the runs of the clause that cannot run on this task. |
| W0204 (local forms) | Not a Rust check any more: `uses(S(_0), Return)` makes the spec derive `error(_0, Return)`. `diagnose.rs` reports an `error` of `_0` at a `Return` node as W0204 for a function or a closure, at the span of the `Return` origin (the returned expression, V18). In a handled body, a scope body or a clause, the same `error` is W0301 with the text "the value leaves after its place ends". |
| W0204 (store forms) | A `stores` entry of a reference into a root that ends at an exit, behind a reference parameter or into an `rc` object. A query over the summary of each body, also of closures and clauses (V087, V108, FD3). |
| W0204 (signature) | A returned reference must state its place. A signature check. |
| W0118 | A query over the summary of the `on abort` function `f`: its changes are below its parameter value (F3-1); its row holds only effects that the root handlers serve; its `raises` part is empty; its `drops` part holds no type parameter of its parameter type (F3-3, F3-4). As built (F7): `factgen::checks::on_abort_rows` projects the summary with `sig::to_effect_sig` and gives the texts of the old check (`program::on_abort_row`); a function with no summary keeps the row of the old inference. An emit that gives no rows keeps the W0118 of the old inference. |
| W0315 | a builder diagnostic (5.36) |
| W0303 | the old lowering; the body gets no IR (5.36) |
| W0604 | the spec rule `moved_immovable`; the fact generator sets the `immovable` flag (5.36, 6.3) |
| W0502 (into plain data) | `typeck`: a `once` closure goes into a place of plain data |

As built (follow-up F17.1, D-MULTI-MID and D-COPY-WAIT-CALL of the second review of
group D; `handlers::copy_node`): a `multi` `resume` runs a copy of the callee frame (or of
the frame of a closure that the node runs) again from its `multi` point. The copy holds
the references that it made into the places of its arguments. At the `Copy` node of a
call, a new variable `copy of the frame that f runs` points into the wildcard place under
each place that the variables that `Main` uses point into (a variable that the `Copy`
rule binds again, and a moved one, do not count; a capture of a closure by reference adds
the root of the local). It binds after the changes of the call itself, which the
callee checks across its own `multi` point (`handlers::new_at`, D-COPY-REFS), and is used
at `Copy`. So a change between
two `resume`s (at `Post`) or after the node in the caller (before the second run) is W0301
at the node. The old pipeline gives W0312 for the first shape and misses the second.
Only for a local handler: for a `multi` operation of a handler of a caller (the re-entry
edge from `Return`) the copied frames are the frames of the function, and the callee
checks its own references across its `multi` point (corpus 102 `bump` keeps no false
W0301).

As built (follow-up F17.2, the third review of group D):

- D-FNVAL-ROW (`frames::reach`, `value_effects`). A function item or a function
  parameter runs with the handlers of the call; a closure runs with the handlers where
  it was made. A call of a function value with the capability environment `e` now has
  the destinations of the effects that the value can perform through `e`: each effect
  of the stated row of its function type, or, for a type with no stated row, each effect
  of a handled body on the chain of `e` (not for a local that only a closure can give,
  `closure_only`: a new closure, or the result of a call whose summary gives only
  closures that call and perform nothing), and a failure through `e`. A local handler there gives
  `Dest::Handler`: the node runs the clauses of the handler (`call_clauses`,
  `performs_at`, no `escapes_at` of the effect), its abort edges and its re-entry
  edges. The past destination stays (a closure made outside the handled body). The
  clauses get the state before the call (`transfer::term`).
- As built (HENV-SHADOW fix, plan `core-ir.md` "HENV-SHADOW fix"). A closure runs with the
  handler environment of its maker, innermost first. A closure that a call made in the
  handled body of a local handler H, and that runs in the handled body of an inner local
  handler H2 of the same effect, performs to H, not to H2. Before the fix `reach` and
  `value_effects` resolved each effect only to the innermost local handler (`resolve`),
  so the clause of H was not in the facts of the run node (probes
  `fixes/henv/q02`, `q06`, `q08`: the interpreter reads a freed cell, the `ir` pipeline
  gave no error). Now a call whose handler environment is not known
  (`frames::henv_unknown`) resolves each effect of the value, and `Fail`, to each local
  handler on the chain of `e` and past the function (`frames::resolve_all`). The
  environment is known for a constant (a function item), a local that only closures of
  the function or inert closures can give (`closure_only`: such a closure captures the
  capability of each local handler that it performs through), and a parameter of a
  function or a closure that gets no other value (`entry_param`: its value existed
  before the frame). It is known too for a value that was made in this run of the handled
  body of the innermost local handler H2 of the effect at the run node (`made_under`,
  review of the fix, probes `fixes/henv/fp01` to `fp03`): the local belongs to a body
  that runs in each run of that handled body, and each whole write of it is a
  constant, a copy of such a local (also of a field or an element of it), an aggregate
  (also a new closure: its operands are its captures) whose operands with a function
  part have the same property, or the result of a call of a function item with an IR
  body whose environment sends the effect to H2 first and whose `ret.fns` is not empty
  and holds only closures that the callee makes and function items (a declaration such
  as `Vec.pop` or `Box.new` gives no `ret.fns`: round 2 of the review, `p13`, `p14`); no
  write of a part, no reference to the local, and no closure that shares the cell of the
  local and writes it (`shares_cell`: a `ByRef`, `Kept` or `Kont` capture that the
  closure body writes, takes a reference to, or captures again; `p07`, `p07d`). Such a
  value performs to H2 or past the function. A `closure_only` local is known only if its
  closures capture no function value other than such a local and no closure writes its
  cell (`plain_closures`); the same rule holds for the `closure_only` exception of
  `value_effects` (a closure made in H2 that captures a closure made in H runs it with
  H: `p30`). Each other value is not known: for example the result of a
  call in an outer handler (`q02`), a value that a clause gives, a value of a loop that
  outlives a run of H2, or a container that a callee can change through a reference. A
  known value keeps the innermost local handler and past the function: a function item
  runs with the handlers of the run node (the innermost), and a closure of a caller (an
  `entry_param` value) performs past the function. For a closure of a caller the
  innermost local handler is more than necessary but not wrong; the summary that the
  caller applies at its call checks the effect there. For a call of a function item
  the rule holds if the summary runs a value (`runs`, `unknown_runs`) and an argument
  holds such a value. `clause::note_cap_apps` gives a failure of such a value to each
  local `Fail` handler of the chain too. The check runs only if the chain has more than
  one local handler of the effect (`frames::run_dests`). The fact oracle (A5) now also
  fails if no node of the frames of the component above the `handle` runs a clause with
  a resume point (no `performs_at` with the capability of the handler and no
  `escapes_at`).
- A call in a closure body that gets the capability of an effect of its row from the
  environment of the closure (a captured capability, `handlers::captured_calls`) runs
  the clauses of the handler of the capture at the node, as a perform through the
  capture does. The summary of the closure performs through the capture
  (`cap_performs`), so no `escapes_at` stays in the function (class FP-W0805-FNVAL: a
  closure or a function item that runs in the handled body of `main` gave W0805).
- The copy of the callee frame (D-MULTI-MID) also counts a variable that the node moves
  at `Main` (an argument of a call of a function value). A node that runs a clause of a
  local `multi` handler and can also wait at a `multi` operation of a caller (a function
  value with a `multi` effect in its row) takes the copied frames of the local handler;
  the copy of the frame binds again at the `Return` nodes of the function (on that path
  each frame of the function is copied).
- D-ROW-MID (`factgen::emit`, `frames::runs_closure`). A re-entry through a handler of a
  caller at a call of a known function, of a function value with a `multi` effect in its
  stated row, or of a closure (`clause::Handlers::dyn_rows` with a local that only a
  closure can give) also gets the copy of the callee frame: the code of the function
  after the call runs before the second run of the copy, so a change there is W0301 at
  the call. An unknown function value with no stated row does not (corpus 102 `bump`).
- D-COPY-REFS (`handlers::replaced_refs`, `handlers::frame_vars`,
  `handlers::copy_group_vars`; programs 373 and 374, test `copied_refs.rs`). A copy of the
  frames has the references of the time of the operation. The first run can change a list
  and then give a new value to the reference into it, but the copy still has the old value.
  So each reference of the copied frames that is live after the operation, and that points
  into a place that the copies share, gets a second variable, "the copy of the frame that
  holds `r`". It points into the places of `r` at the operation and is used at `Copy`.
  It is made after the holders have their versions, so a field that gets its reference
  after the struct is made counts too.
  This variable and "the copy of the frame that `f` runs" get a new value only at a node
  that the operation does not reach (`new_at`): the start of the `handle`, the last nodes
  before the nodes that the operation reaches, and `Ret` if the operation does not reach
  itself. A second turn of a loop makes a new frame, but the copy of the first frame can
  still run. A path stops at the `Copy` node of another operation that the first one
  does not reach (`while_waiting`): the clause ends these runs before it resumes the first
  operation again. A re-entry through a handler of a caller copies all the frames of the
  function: the places in these frames are new at the `Return` nodes. The other
  places (behind a parameter, an `rc` group) are not, so they have a variable of
  their own.

As built (plan stage F17 part 2): the preview with group D on (`--groups ABCD`, the
default groups of the follow-up F17.1) found one more hole (class D-CLAUSE-RUNS): a
clause that runs a function value of the interface of its function (a parameter) gave
no entry to the part `runs` of the summary of the function, so a caller did not apply
the changes and the moves of the value that it gave. The runs of the clause bodies now
join the runs of the function, each one `many` (the clause runs at each perform of its
operation). The ledger has entries for the rows of the group-D classes (D-POST, D-TEMP,
D-C, D-FN, D-ABORT, D-R3RT7, D-MOVED, D-MULTI-DUP, F16-PROBE, D-DUP, D-W0313, D-GEN,
D-EFF, D-MORE, and one `new-fp` of the linear rules); they accept rows only when group D
is on. The claims O3-8 and map-N1 moved to the follow-ups F16.2 and F16.3 (a handler in
a closure body, and a clause whose operation gives a reference back to a call, are not
in scope). Group D went on in the follow-up F17.1, after the second independent review
of group D signed the twelve `lost-clean` rows: `DEFAULT_GROUPS` is A to D, `done` has
F14 to F17.1, and the `open-old` entries of the old holes that group D closes are gone
(also D-COPY-WAIT-CALL, which F17.1 closes).

As built (plan stage F17, W0313 for a capability; `analysis::clause::Escape`,
`factgen::checks::cap_escapes`): the analysis checks the escape at the end of each
`handle` (`clause::handle_run`), not at the `Dead` of the `Cap` local. A closure that
captures the capability of the handler leaves the `handle` if it is in the value of the
`handle` (the value of the handled body, of a clause, or of a landing), in a local of
the site or in a heap slot in the states where the handled body ends (its exit and the
landing of a clause that ends with no `resume`). The IR gives a closure of the handled
body each capability in scope, so a closure counts only if its summary performs through
the capture, runs a value of a capture that can (with the values of the locals where the
handled body ends; follow-up F17.1, FP-W0313-RUN of the second review), runs a parameter,
or gives a function value back or away (with no summary, each capture of the capability
counts; `clause::performs_cap`). The states of the code of a clause
after its `resume` are not used: there a local of the site has its value at the resume
point too. A run of a closure with a captured capability in a clause of the same
handler (V046: the perform gives the closure to its own handler) is an escape too
("the body gives it to code that can keep it"). Each escape is one W0313 at the span of
the `handle` terminator, with the texts of the old lowering (`check_cap_escape`). After
an escape, a run of a closure whose capability left its handler is not checked
(`transfer::check_cap_apps`), because W0313 rejects the program; with no escape such a
run is not in scope, as before. A closure that a callee runs (`late`) gives the local
that it rebinds a weak update (class D-REBIND of stage F17: `maybe(c, || { f = .. })`
kept only the new value of `f`, so a closure with the capability that `f` held was
lost). The facts have no capability root yet: no `error` of the spec has a capability
root as its evidence free, so nothing folds into the W0313 diagnostic. W0313 for a
continuation stayed with the old pipeline until plan stage R0g (6.4, "As built (plan
stage R0g)"): the analysis checks it at each end of a clause and at each `resume` of
the clause (`clause::check_kont_escape`). A program with a `resume` in a closure is in
scope only if the `ir` pipeline rejects it (`Scope::pending`).

As built (plan stage R0z Q01, rule D, form 3: a closure kept across the `resume`;
`factgen::kept`, `analysis::clause::kept_nodes`): the code of a clause after its `resume`
can run a closure that performs through the capability of a handler `h` whose handled
body ended in the rest of the handled body of the clause. The analysis only notes such a
run (a pending escape, stage R0g), because the value at the node can be an old value. At
the end of `factgen::emit_each` a pending escape of `h` that no diagnostic reports gets
the W0313 of a run before the `resume` ("the body gives it to code that can keep it", at
the `handle` of `h`) if each condition holds: the node is in a clause whose `handle` is
outside the handled body of `h`; each function value of its callee operand, over each
visit, is a closure that performs through a dead capability (R-KEPT-SOLE); a local of the
clause held the closure with a live capability at a resume point (R-KEPT-LIVE); and no
other handler can serve the perform (R-KEPT-RESCUE: a user effect, no other handler of
the effect in the program but those inside the handled body of `h`, a function of the
site that cannot run again while it runs, a binary; it goes in plan stage DEADCAP,
which makes a perform through a capability whose handler ended a fault of the run);
and no code of the program can abort the clause or the rest of the handled body of its
handler past that handler (R-KEPT-END: else the `resume` can never return).
Each pending escape that no
diagnostic reports must pass, else the rule gives nothing and the notes stay. A program
that main accepts in scope does not change; a program that the pending rule rejects in
scope can get the W0313 in addition to its codes (`docs/plan/core-ir.md`, "Q01 as
built").

As built (plan stage R0z, Z1: the conservative rejections; `factgen::rule_g`,
`factgen::checks`, `analysis::clause::note_error`): seven rules give an error at a
construct with no full facts or in a body whose analysis stops (a `Later`). Each error
is a rule of the language that the old lowering applies too, with its text. The errors
of the rules are apart from the diagnostics of the facts (`IrFacts::z1`), and they are
used only for a program that goes to the old pipeline without them (below). No rule
adds a relation.

- A (W0314): a task that holds a continuation. In `templates::task_w0314` (the captures
  of a task, the values of a field that it runs, the tasks of a callee at a run node) a
  closure with a `Kont` capture is a capability of the handler of its clause; the spawn
  also follows the values of the captures of the closure in the state
  (`templates::task_holds_kont`). Code of a caller that runs a value in the worst way
  (`TaskHow::foreign`) is no task that holds it. The structural form
  (`checks::task_konts`) runs on the bodies of rule G that have no facts: a spawn or a
  fork branch whose closure, on the static way of the body (the one value of a local,
  also in a captured closure or an aggregate), has a `Kont` capture, or a `Cap` capture
  of a handler that is not a `Fail` handler. For the closure of the task itself a `Cap`
  capture counts only if its code uses it (`checks::cap_used`: a perform through it, a
  call of a function whose stated row has the effect, or a closure with the capture,
  or the result of a call whose function type has the effect in its row, that the
  code reads or writes into a local outside it), as the old pipeline reads the
  operations of the summary of the task.
- B (W0314): a task that runs the result of a perform of an operation of a user effect
  through the row (`checks::op_result`): code of a caller, which can perform through each
  handler on the stack of this task (`TASK_CODE`).
- C (W0314): at the `Later(TASK_RUN)` of `transfer::apply_runs`, a value with a `Kont`
  capture or a `Cap` capture of a handler that is not a `Fail` handler
  (`transfer::task_run_w0314`). The analysis of the body stops there; rule G keeps the
  error if no callee of the body reaches a body that stops.
- D (W0313): the structural forms of "a clause runs outside its own handler" and "not
  through a local outside it" on the bodies of rule G that have no facts. A closure with
  a `Cap` capture of H that a perform of an operation of H gets
  (`checks::own_op_escapes`). A write of a local outside the handled body of H, in a body
  inside it with no closure body between them, of a closure with a `Cap` capture of H, of
  the result of a call whose result is a closure that performs an effect that H serves at
  the call, or of the parameter of a clause whose operation gets such a closure; the local
  has one write inside the handled body (`checks::local_escapes`).
- E (W0502): at the pending note of `NESTED_TASK_RUN`, a run that can happen more than
  once (the run itself, `run.many`, or a run around it that can happen more than once:
  `transfer::OuterMany`; two runs of two values run each value once) of a `once` value; a parameter of the function there goes to
  `NESTED_ONCE`, and a caller that gives a `once` value to it gets W0502 at its call.
- F (W0501): two `resume`s of a `once` continuation on a path of a body that is not the
  clause body (a scope body, a handled body, a closure; `checks::twice_resumed`).
- G: if a body stops with a `Later`, the fact generator goes on (`factgen::emit_each`):
  that body gets the worst case of its declaration for its callers (R0b), and each body
  that does not reach it (through a call, a function item as a value or an `on abort`
  function) keeps its facts. A body that reaches it gets the facts of its declaration
  only. The errors of the facts of the other bodies, of `typeck` and of the item checks,
  of the builder, and of the rules above, reject the program (`Scope::fallback` and
  `Scope::pending` both hold until the check, which clears the fallback for an error).

The two rules of the check (the reviews of Z1; `weft_check::check_pending`):

1. The rules of Z1 change only a program that goes to the old pipeline without them. No
   rule changes the analysis or a diagnostic of a body: each error of a rule goes to
   `clause::note_error`, the fixpoint keeps it apart (`callgraph::Inference::z1`,
   `Inference::later`), and `IrFacts::z1` holds it next to `IrFacts::diags`. The check of
   the `ir` facts and of the copies reads `IrFacts::diags` only, so a program that is in
   scope without Z1 (an error of that check, or the copies) gets the result that it gets
   without Z1. A program of rule G (`Pending::rule_g`) goes to the old pipeline without
   Z1, so each error of its view is an error of Z1.
2. An error of Z1 is an item of its own list, never a diagnostic of the check with the
   same code, span and text. For a program of rule 1, the errors of Z1 (with rule G, also
   the errors of the view) reject the program only if the old pipeline rejects it too
   (the safety net, `z1_rejects`); else the program keeps its fallback.
   Update (plan stage R0zrm): the safety net is gone. An error of Z1 (and, with rule G,
   an error of the view) rejects the program. The rows that it changes on tier 1 are
   rules of ADR 0006 and ADR 0012 (map N2) that are stricter than the old pipeline, and one
   loss of precision (issue #165, `r0zc10/r16_local_handler_value`).

`clause::set_z1` turns Z1 off for a test: `ir_z1_inert.rs` shows that programs in scope
with notes of Z1 get the same diagnostics with Z1 on and off.

`weft check --reasons` (Z0, `factgen::reasons`) lists each reason of a fallback: each
body that stops (the fact generator goes on as for rule G), each construct with no full
facts, and the same with the copies of the callees.

The `error` of the spec for a returned reference into a by-value parameter that the
signature states has the W0204 of the signature check: the diagnosis gives a fold
diagnostic (`diagnose::FOLD`), and the driver moves its fact keys into that W0204
(`driver::fold`), so `each_violation_has_one_diagnostic` holds in IR mode too.

As built (plan stage F13, the W0204 store forms): the check (`factgen::stored_behind`)
reads the stores of each body of the component, also of the instantiated closure bodies,
and the stores that a run node applies (parts `stores`, `puts`, `put_fns` of a callee or a
closure). A reference into the cell of a local that a closure captures `ByRef` counts as a
reference into the local ("puts a closure that captures `v`"). A handle place `h.*` of the
handle of the store itself is no local: the reference goes away with the object
(`fill_self` of `tests/programs/116_rc_stores.wf`, as `check_stored_behind`).

As built (F13-fix, classes AB-RC1 and AB-RC2 of the review of stage F13): the template of
the store gives the handle places through which the store reaches the object (`al.handles`
of the destination, the handles `σ.deps` of the argument of a callee;
`templates::rc_handles`), and the check skips only those. A handle in a local `Vec`, struct
or tuple (`hs[0].data[0]`) is no handle of the object: W0204, as the old lowering (F13 part 1
skipped each handle of the same `rc` type, a regression). A whole local handle of another
object (`let d = newc()`, an `Option` payload, a second by-value handle parameter) is W0204
too: the old lowering skips each whole local handle of the same type and misses the dangling
reference. This is stricter than the old pipeline when the other handle is a handle of a
living object (`other(c, d)` with `d` a handle that the caller keeps; two local objects of
`main` that point into each other). A whole local handle whose value can come from the same
local or parameter as a handle of the store (`let d = c.clone()`, `transfer` gives the clone
the place of `c`) can be a handle of the same object: the facts cannot tell. Until plan
stage R0c the program went to the old pipeline ("a reference through a copy of an `rc`
handle"). From R0c the check decides it (`templates::rc_handles`):

- The objects are the same (no W0204) if the store reaches the object through one whole
  handle parameter `c` only, and the local handle `d` is a copy of it that is sure to stay
  a copy (`templates::same_object`, a must alias from the IR, not from the may values of
  the analysis): `d` gets its value at one place of the frame only (`d = Rc.clone(&c)` or
  `d = c`), `c` never gets a new value, no reference to the whole handle of `d` or of `c`
  exists (other than the receiver of an `Rc.clone`), and no closure captures `d` or `c`
  by reference (`ByRef`, `Kept`). The upvar locals of nested bodies are the same cells,
  so the rule reads each body of the frame. A change through a handle (`d.data.push(1)`)
  changes the object, not the handle. So at the store `d` holds a copy of the value that
  `c` had at the copy, and `c` still has it: one object.
- Else W0204, as for a handle of another object (`Stored::maybe_same`; the text adds "the
  checker cannot tell if `d` is a handle of that object"). This is sound: the object of
  the local handle can be another object that goes away at the return. Examples: a store
  handle in an `rc` object (`c: Rc<Rc<Cache>>` with `let d = newc()`: the old pipeline
  misses the dangling reference, issue #41), a second value of `d` (`if b { d = newc() }`),
  a copy of a local handle, a chain of copies. It is a false positive when the copy is a
  handle of the same object at run time.

`tests/programs/184_rc_handle_copy.wf` has both sides. No program of tier 2 has this
form, and the 2 programs of tier 1 come into scope (`k01_clone_of_param.wf` is clean,
`a13_nested_rc_rc_b.wf` is W0204, `fixed`). As built (class
AB-RC1-join of the final check of group C): a handle of the store is the handle of the object
only if each other handle of the store is a handle of the same local. A store through a
reference that can reach the object of the caller and a local object (`let x = if b { &c }
else { &d }; x.refs.push(&d.data[0])`, the same through an `Option` or a loop) is W0204
when the sources of the other handle and of `d` are disjoint, and goes to the old pipeline
when they share one (from R0c: W0204, as above). Stricter than the old pipeline by design (class AB-RC1-copy-strict of
the final check of group C): a copy of a local handle that the facts do not follow to the
store (`let keep = h.clone()` and then a store into `h` of a reference through `keep`; `let d
= same(c.clone())` through a callee) is a handle of another object, so W0204, also when it
is a handle of the same object at run time. A store with no
known handle (the `puts` of a callee with a by-value handle argument, a closure) keeps the
rule of the old lowering; such a callee also gets W0312 for an argument that points into the
group. The references of the part `puts` flow from the values of the arguments with their
handle places (`apply::vplaces`), as the part `stores`. A new
check, `factgen::kept_escapes`, gives the late values of `Kept` captures: a closure that
the function gives back or puts into a heap slot of an interface place sees the value of
each variable that it keeps at the `Return`, and a reference there into a local is W0204
(at the returned expression, or at the closure literal for a store). The value of the
closure keeps the references of the variable where the closure is made only (class K3 of
stage F12), so the facts alone did not see `r = &w.entities[0]` after `let f = || print(r.hp)`
(`fixes/f13/kept_rebind_ret.wf`, a hole of ABC before F13).

As built (F13-fix, class K3-Made of the review of stage F13): the check and the summary
part `ret` follow a closure that a closure of the body makes (`FnVal::Made`) and a capture
of a capture (`env.j`): `apply::made_capture_source` gives the variable of the body that the
capture shares through the `Kept` and `ByRef` captures of the makers, and its value at the
`Return` counts (`kept_escapes`, `summarize::fn_parts_of`). So `let m = || || print(r.hp);
let g = m(); r = &w.entities[0]; g` is W0204, and with `r = &b.entities[0]` (a parameter) the
result points into `b.entities[]` too: a caller that clears `b` before the run is W0301
(the run of the result read the late value, and the summary oracle failed on the clean
twins).

As built (hole hunt round 29): the check also reads the `Return` of each closure body. There a
closure leaves the body in a captured variable of the maker too. A `Kept` capture can share a
variable of a handled body, a scope body or a clause of the body. A variable of a clause has the
value of the `Return` of the clause (`Handlers::clause_returns`; program 464, test
`moved_bodies.rs`).

As built (plan stage F8a): `_0` has the variable kind `Result` (`weft-facts`), and its
name tells the frame: `the result` (a function or a test), `the closure result`,
`handled body value`, `scope body value`, `clause value`. An `error` of `_0` at the
`return` node whose cause is the end of a local is W0204 for the first two (the text of
the old lowering; a by-value parameter that the signature states as a returned place has
only the W0204 of the signature check, so `ret` keeps the node of the stated places also
when each returned reference is into a local), and W0301 "the value leaves after its
place ends" for the others. The `Dead` of a parameter of a function or a test has the
span of the function, as the end of the parameters of the old lowering: W0601 of a
parameter is at its declaration.

As built (plan stage F8): group A is on by default (`weft_sema::DEFAULT_GROUPS`, plan
§2.6). The review of the `lost-clean` programs found three holes, fixed in F8:

- H1: two operands of one call or aggregate on one local. The builder gives the moved
  operand a temporary (5.1.1). In `emit`, a bind of a part (a `Temp` or a local whose
  origin is the statement) keeps its `uses` of `S(l)` if its path overlaps a part that an
  earlier bind of the same run moved: `_3 = move s.items; _4 = &s.items` is W0302.
- H2: the tail place of a discarded block moves (5.4).
- H3: a read through a value that can hold a reference to a value that holds a
  reference (`**r` with `r = &t.1` and `t.1: &u64`) uses the variables of the owners
  of the places that the value points into (`templates::deep_uses`): at `print` and
  at each argument of a call. So the end of `b[]` in
  `let t = (5, &b[0]); let r = &t.1; b.clear(); print(r)` makes the read W0301 (both
  pipelines accepted it before).

As built (plan stage F8c): the second review of F8 found that H3 went down one level
only, and only at `print` and at call arguments. Both pipelines accepted the programs
(open for the old pipeline).

- N1: `deep_uses` follows the chain of references to a fixpoint. It starts at the
  places that the value of the operand points into. For each place it reads the places
  that the references in that place point into (`transfer::held_at`, the state before
  the node), and visits each place one time (a visited set; the cost is linear in the
  places of the chain). Each place on the chain that holds a reference gives `uses` of
  the variables of its owner (`S` and the `H` and `U` variables on its path). The last
  place (the data that the read gets, `b[]`) gives no `uses`: no reference of it is
  followed. A chain of more than 4096 places is `Later` (the old pipeline checks the
  program). So `t = (5, &b[0]); u = (6, &t); r = &u.1; b.clear(); print(r)` is W0301
  (`r -> u.1 -> t -> t.1 -> b[]`), also with `Option` or `Vec` between two references
  and in a callee that reads `x.1`.
- N2: a read of the whole value through its references (`templates::read_through`:
  `reads_at` of the places of the value and `deep_uses`) is at each `print` operand, at
  each part of an interpolation (`Concat`, 5.16), and at each operand of a `Binary`
  (a comparison of values that hold references, `u == u`, reads through them; a
  scalar operand holds no reference and gives nothing). A call argument and a `perform`
  argument get `deep_uses` (the callee or the handler can read through them).

As built (follow-up F16.4, class C-RR of the self-attack of stage F16): a run of a
closure can read through a capture too. `transfer::Applied::deep` holds σ(`CaptureHeld(k)`)
of each capture whose value can hold a reference to a value that holds a reference
(`kr: &Vec<&i64>`). The run node (`templates::emit_apps`: a direct call, a run in a
callee, a stored or a made closure, a run in a clause) follows the chain from these
places as `deep_uses` does (`templates::deep_chain`). So
`keep.push(&v[0]); let kr = &keep; let g = || print(kr[0] + 1); v.clear(); g()` is
W0301 at the run (before, both pipelines accepted the shape through a callee or a
returned closure, and the `ir` pipeline accepted the direct run). The type test
(`templates::refs_to_refs`) also looks into the fields of a struct and the payloads of
an enum (`enum E { A(&Vec<&i64>) }`), for a call argument too.

The entry node of a component is node `n0`, as in the old lowering: the hypothesis
`bound_before_use` of the proof link starts there.

Tier 2 of stage F8 found two false positives of the facts of group A, fixed in F8:

- The `Consume` of a part (a variant with no payload in a pattern) is a moved part of
  the run of the pattern, so a later bind of another part does not use `S(l)`
  (`(None, Some(b)) => ..` gave W0302).
- `rest_linear` of a part move leaves out the parts that moved before (the holes of the
  state) and the moved part, by type: `let (a, b) = p` ends `p` at the move of `p.1`
  (it gave W0601, because the top of the value of a parameter keeps the whole value). A
  move of an element (`a[0]`) leaves the other elements.

As built (follow-up F19.3, the review of group E): W0405 of a task whose handle goes to
a callee or a closure that joins it. The `join` of the callee ends the task at the
`Main` node of the call only if the callee joins the handle on each path where an abort
leaves it (part `abort_joins`); else at `Ret` (6.4). So a callee that can fail, perform
an operation whose clause does not resume, or fail in its own scope before its `join`
leaves the task running on the abort edge, and the code after a `handle` of the caller
that stops the abort is W0405 (E-1; the old pipeline rejects these programs, and the
`ir` pipeline of stage F19 accepted them). A callee that joins first and then aborts
still ends the task at `Main`. A closure that joins two handles ends both at `Ret` if
an abort can come between the two joins (one `abort_joins` test for the closure value;
a precision loss that the old pipeline has too). A closure that gives back the handle
of a task that it starts (part `ret.tasks`, 6.7) gives the handle its task site: a
`join` of it ends the task (E-3; before, W0405 after the `join`). A task that a closure
starts, where a callee runs the closure at `Ret`, does not conflict with the run node
itself (E-2, 6.4).

As built (follow-up F19.4): a task that a callee or a closure starts at a call
conflicts with the code of a clause of a local handler that the call runs after the
start (the callee performs, fails, or calls code that does, after the run of the
closure; R2-1), and a handle that a callee joins only on the normal path is lost after a
clause that ends the callee (R2-2): both gave no W0405 before.

As built (follow-up F19.5): a task of a callee that runs while the callee waits at an
operation, and a task that a closure starts before a callee of the scope function
performs, conflict with the clause of a handler of a caller (part `waits`, 6.4; R3-1 and
R3-2, which the old pipeline misses too). The error is at the call of the caller. A
task of a late run does not conflict with its own run node when the call runs a clause
of a local handler (R3-3), and does not start on a branch before the call (R3-4). Known
precision losses: the part `waits` of a run takes each task of a value that performs,
also when the value performs before its spawn (the facts of a closure body in the
summary pass have no task); and the tasks of a call stand for each task of the call,
for each local handler of the call.

`diagnose.rs` names a variable by its local and a temporary by its kind and origin
("the temporary of `mk_v()` at line 3"). The corpus markers keep their lines: the spans
come from `Origin`. Where a marker moves (a hidden variable of today becomes a temporary
with the span of its source operand), the ledger of the gate records the reason.

### 6.10 Worked traces

**M3** (section 5.37). The perform `P` in `bb2` of the handled body aborts to `h`,
because the clause of `pick` has no resume point.

```text
P.Main        performs_at(P, cap_h); call_arg(P, w, param0); may_abort(P)
              (clause pre: reads (*v)[] -> reads_at(P, w[]))
P ──► P.AbortValue(h) = a
              rebound_at(r, a); points_into(r, w[])        (clause value &v[0], v -> &w)
a ──► cleanup copy for h:  Dead(_5) ; UnwindValue(_2 = w, Drop) ; Dead(w) = c
              unwound_at(w, c); owner(w, S(w)) -> frees_at(c, w) -> invalidated_at(r, c)
c ──► ... ──► n.Landing ──► main.bb1:  Print(copy r)   uses(r, q)  -> error(r, q): W0301
```

Today the checker accepts this program, and the oracle faults. The soundness judge
checked this trace with `spec/weft.dl` (`ir/judge_sound/m3_machine.dl`).

**M1 and J1.** The clause is `let x = resume(()); v.clear(); x` (M1), or `resume(());
v.clear()` with the body keeping `keep = &v[0]` in a site local (J1). At `Exit`, `r`
binds to `v[]` (the body value). At `Post`, the post part applies: `v.clear()` changes `v`
below an unstable step, so `mutates_at(post, v)` invalidates `r` (M1) and `keep` (J1).
The uses after the `handle` are W0301. In M1 the clause component also has the error:
`x` gets the places of `_0` (`ResumeResult`), the clear invalidates it, and `_0 = move x`
uses it (`ir/judge_sound/j1_machine.dl`).

**J3.** The clause is `let x = resume(()); &u[0]`. `Exit` binds `r` to the places of `_0`
and of the clause value (`u[]`). A later `u.clear()` invalidates `r`: W0301.

**O3-14 and J4.** A `multi` handled body ends with `_0 = move u` of an upvar local `u`.
The re-entry edge goes from `Post` through `P.Copy` to `P.Ret`. `u` is a site local,
outside the copied frame, so `Copy` does not rebind it, and the second `move u` sees
`moved`: W0302. In J4, `r = &o[0]` of a site place: `Copy` does not rebind `r` (its places
are outside the copied frames), so the clear of the first run invalidates it for the
second run (`ir/judge_sound/j4_machine.dl`).

**J5d.** `make` returns `|| print(norm(&p))`. Rule CAPTURE gives `ByRef`, so the closure
value points into the cell root of `p`. The frame end of `make` ends `p`
(`scope_end(C(p))`), and `Return` uses `_0`: `error(_0, Return)`, W0204.

**F3-2.** `fn apply(f: fn(&u64)) { let x = 5; f(&x) }; apply(|r| last = r); print(last)`.
The summary of `apply` runs `Param(0)` with the place `Frame` (its local `x`). At the call
node `n` in `main`, σ maps `Frame` to `F(n)`. The closure assigns `last` (a `ByRef`
capture) the argument places, so `last` gets `points_into(last, a local of apply)` at
`n.Ret`. `n.FrameEnd` ends `F(n)`, so `print(last)` is W0301, with no node that binds and
frees `last` at once (`ir/judge_sound/f32_machine.dl`).

**O3-2.** `let r = handle Note { .. } in { first(&mk_v()) }; print(r + 1)`. The temporary
of `mk_v()` ends at the frame end of the handled body, after `_0` got the value and
before `Return`; `Exit` uses `_0`: W0301 (`ir/judge_sound/o32_machine.dl`).

---
## 7. The invariants and how each one holds

The invariants are those of `docs/plan/core-ir-inputs/map_lowering.md` section 5. "Construction" means: the IR
has no form for the violation; the verifier and one template give the invariant. "One
rule" means: one function of the analysis or of the summary procedure gives it, so no
construct can forget it; the function itself can still be wrong, and the oracles of 8.5
and the claims test aim at it. "Spec" means: a rule of `spec/weft.dl` gives it.

| Invariant | Status | How |
| --- | --- | --- |
| A1 path cover | construction (abort and re-run edges of a call: one rule) | the CFG of the IR is the code that the interpreter runs (section 8); `unwind` edges, splices and re-entry edges are explicit; trace conformance tests it on runs (8.5) |
| A2 components | construction | one component for each body that can run at many nodes; once-run frames are spliced (V15) |
| A3 run-node cover | one rule | `apply` at each run node (6.7); each part is a projection of all relations, and `RELS` has a row for each input relation |
| A4 order inside a node | construction | one instruction for each node; the phases in a fixed order (6.2) |
| A5 `no_gen_kill` | construction | a right side cannot change memory; a result binds at `Ret` and its frame ends at `FrameEnd`; `Exit` binds and `Post` changes; `AbortValue` binds and the cleanup copy frees; a drop pair binds at `Drop` and ends at the next node |
| A6 `bound_before_use` | construction | V4 for each component: each use has a cell on each path; each component binds its parameters, environment and continuation at its entry |
| B1 interned tree | construction | the place interner (unchanged) |
| B2 typed stability | construction | α takes the stability from the type of each projection (V8) |
| B3 root truth | construction | the roots of 6.3; the caller, callee, clause and handled-body frame roots name the frames that a body cannot see |
| B4 wildcards | one rule | the widening of the analysis and the cut of summary places |
| B5 split ids | construction | `SplitId` in the projection |
| B6 handle places | construction | `Deref(Rc)` in the path; α adds `h.*` |
| C1 points-into cover | one rule | the transfer functions; the `ret` and `stores` parts; the caller frame rule (N1, N2); instantiation of component roots (6.5) |
| C2 holder cover | construction | each value in transit is in a local with storage (V12); a frame value is in `_0` until `Ret` or `Exit` |
| C3 rebind hygiene | construction | a value binds where it exists: `Ret` before `FrameEnd`, `AbortValue` before the cleanup, `Exit` before `Post` (M1, M3, M4, O3-2, O3-3) |
| C4 free cover | construction | each free is a `Dead` (always `scope_end`, V6), a move, a `Consume`, an `UnwindValue` or a cleanup `Dead`, a summary `frees` part, or the end of a frame root at `FrameEnd`, `Post`, `Landing` (F3-2, M4) |
| C5 change cover | one rule | `Assign` through `Deref`; summaries; `lends_mut` of code of a caller |
| C6 `writes_via` exactness | one rule | the `Assign` and `Call` rule of 6.4 (`only_self`) |
| C7 part moves | spec | the R3a rule of `invalidated_at` (F3-5); the IR gives `moved_part` for each part move |
| C8 references behind references | construction | a second `Deref` in the place; `call_arg` of each place that an argument reaches (R3RT2, R3RT3) |
| D1 move cover | construction | `Move` operands; tails are moves; `Consume` |
| D2 new values | construction | `Assign`, `Ret`, `Exit`, `AbortValue`, `Copy`, the entry of a component |
| D3 normal ends | construction | `Dead` on each normal path out of each scope (V6) |
| D4 suspension cover | construction | each terminator with `can_abort()` has its `unwind` (V10): `Assert`, `ScopeWait`, `Join`, `Fork` included (N4, F3-7); the abort bit of a call comes from its summary (one rule) |
| D5 linear holders | construction | each linear value is in a local with the `linear` flag; task results with no handle are `TaskResult` locals (O3-4) |
| D6 flags | construction for the IR; a type rule for `Task<T>` and `on abort` | props from the final type; I3-1 and F3-6 stay type rules |
| D7 unset values | construction | `Uninit` of each place field from the full type, keyed by the full type (Q3-1, V062) |
| E1 `multi` cover | one rule | `multi_at` from the operation, the summary and the clauses (resume points on the CFG) |
| E2 re-runs | construction | re-entry edges for each `multi` node, for local handlers and handlers of a caller (OL-R2a) |
| E3 `spared_at` | construction | the abort destinations and the cleanup copies (6.5) |
| E4 `once_var` | construction | props |
| F1 `spawned_at` | construction | `Spawn`, `Fork`, the `tasks` and `runs` parts at run nodes |
| F2 `joined_at` must | one rule | the must part of the task state |
| F3 task footprints | one rule | the task body summary; heap slots for stored values (O3-5); the handle in the path (O3-6) |
| F4 parent accesses | construction | operands, `ptr` reads and destinations |
| F5 `kept` | construction | `Kept` captures only, and V13: no reference into a kept cell |
| F6 pinning facts | one rule | the environment fields and the `tasks` part |
| G1 effects | one rule | capability resolution through `CapArgs` |
| G2 call roots | construction | one `call_arg` rule for every call form |
| G3 caller changes | construction | α roots `Param` and `Group` |
| G4 call checks | construction | the `Call` and `Perform` templates (R3RT7: an operation parameter with `in` gets `param_in`) |

The hypotheses of the proof link (`proofs/link/README.md`) map to these invariants:
`facts_ok` (`cfg_wf`: A1, A2, V1 to V3; `instr_groups_ok`: C1, C3 and, after reference
versions, one group for each variable), `bound_before_use` (A6), `no_gen_kill` (A5),
`typed_by` and `alias_exact` (B2). Section 9 gives the link steps.

---

## 8. The interpreter and the run-time semantics

### 8.1 The interpreter compiles the IR

The interpreter keeps `machine/` (frames, handlers, continuations, the unwinder, the
scheduler, the oracle). A new module `crates/weft-interp/src/compile_ir.rs` translates
each body to one `Code` unit of the stack code of today. It replaces `compile.rs` (1 544
lines) at the end of the migration. Plan stage R4 removed `compile.rs`: see "As built
(R4)" at the end of this section.

| IR | Stack code |
| --- | --- |
| `Body` of kind `Fn`, `Test`, `Closure`, `Clause`, `Handled`, `Scope` | `Code` of kind `Fn`, `Test`, `Closure`, `Clause`, `HandleBody`, `ScopeBody` |
| a local | a user local, a parameter and `_0`: a slot; `Live(l)` is `BindEmpty(slot)`; `Dead(l)` is `DropSlots([slot])`. A temporary: a temporary cell of the frame (the `temps` list of `CodeFrame`); `Live(t)` pushes it, `Dead(t)` ends it (a new op `EndTemp`). So before stage I6 `frame_values` unwinds the temporaries newest first and then the slots, as today |
| an upvar local | `Var(Cap(k))`: the captured cell; `Handle` and `Scope` capture the cells of the upvar locals of their bodies |
| `Assign(p, rv)` | the ops of `rv`, the ops of the place `p`, `Store` (it drops the old value) |
| `Drop(p)` | a new op `DropPlace`: drop the value at the place and leave `Moved` |
| `copy p`, `move p` | the place ops, `Read` |
| `Ref(p)`, `Ref(p[])` | the place ops, `Borrow`, `BorrowAll` |
| `Deref(_)` | the place ops follow the pointer (`Field` and `Index` already do; a new op `Deref` for a bare dereference) |
| `(*env.k)` and `env.k` in a closure | `env.k` is `Var(Cap(k))`: the owned cell of a `ByMove` or a `ByRef` field, or the cell that a `Kept` field shares with the maker. A `ByRef` field holds the reference that its operand `&x` made, so `(*env.k)` adds `Deref`, and the oracle checks each read through it after the end of `x` (rule CAPTURE, 8.3) |
| `Binary(op, ty, a, b)` | `a`, `b`, `Bin(op)`, `CheckInt(ty)` |
| an aggregate | `Tuple`, `MakeVec`, `MakeStruct`, `MakeEnum`; a closure is `MakeClosureIr` with the shared cells of its `Kept` operands and cells of its own for its `ByMove` operands (the moved values, in the `owned` list) and its `ByRef` operands (the references) |
| `Uninit(l)`, `Uninit(t.f)` | nothing for a whole local after `BindEmpty`; `MakeStruct` leaves `Moved` in a place field that the literal does not give, as today; nothing for the place field paths of a parameter at the entry (the path can name a variant that the value does not have) |
| `Unary(op, ty, a)` | `a`, `Neg` or `Not`, `CheckInt(ty)` |
| `Concat(ops)` | each operand, `ToStr`, then `Concat` |
| `Iter(Elems(p))`, `Iter(Range(a, b))` | the place ops and `ElemIter`; `a`, `b` and `RangeIter` |
| `Len`, `Discriminant` | new ops `Len` and `Tag` |
| `ClosureIs(p, cs)` | the place ops and `ClosureIs` with the code unit of each closure (plan stage R0z Z6) |
| `Switch` | `JumpIfFalse` for a `bool`; a new `JumpTable` for an integer or a tag |
| `Call`, `Perform`, `Resume` | `Call`, `CallValue`, `Perform`; `Resume` is `CallValue` of the continuation |
| `Handle`, `Scope`, `ScopeWait`, `Fork`, `Assert`, `IterNext`, `Print` | the ops of the same name |
| `Spawn`, `Join`, `Detach` | the natives of today, with the arguments as operands |
| `Bounds` | a new op `Bounds` (today `Index` checks the bounds) |
| `Consume` | a new op `Consume`: end the linear record of the value (today inside `Unstruct`) |
| `Mention` | the place ops, `Pop` |
| a back edge | `Jump` and `BackEdge` (the preemption point of the scheduler) |

What goes away at the end: the span-keyed exports `FnFacts::by_value`, `arg_order` and
`int_ops` (they are in the IR); `StmtBegin` and `StmtEnd` (each temporary ends at its
`Dead`); the operand stack holds values only inside one IR instruction.

Each compiled op carries its IR location (`BodyId`, `BlockId`, statement index) for the
trace conformance and the fact oracle.

As built (plan stage I1, `compile_ir.rs`):

- The parameters get the first slots (the frame puts the arguments there), then `_0`
  (`BindEmpty` at the entry), then the variables and the iterators, then the
  temporaries. A slot of a temporary holds a temporary cell: `Live(t)` is `LiveTemp`,
  which also puts the cell on the temporary list of the frame, and `Dead(t)` is
  `EndTemp`. `Code::temp_slots` tells the unwinder and the frame end to find these
  cells on the temporary list and not with the slots. So before I6 the unwinder sees
  the temporaries newest first, then the variables from the highest slot, then `_0`,
  then the parameters.
- A `Field` or `Variant` step of a place is the new op `Part` (the index of the part
  of a struct, a tuple or a payload): `Field` of the AST compiler finds a field by name
  and follows pointers, and a payload has no name. The `Unreachable` of a failed test of
  a payload place (`o.Some`, 5.8) faults with "this value is another variant"; each
  other `Unreachable` faults with the message of a `match` with no arm.
- As built (F8d): a `Variant(v)` step of a place is the op `Variant(v)`. It checks the
  tag of the value at the place again and keeps the place; another variant stops the
  run with "this value is another variant: it has no such field" (the text of the
  failed `o.Some` test). Before F8d the step added no op, because the `Switch` before
  it tested the tag. But an operand can run between the test and the access: the
  receiver place of a method call is tested before the arguments and read after them
  (5.19). An argument that gave the base another variant made the engine read or write
  the payload of the other variant as the wrong type (third review of F8, R1:
  `e.A.plus({ e = Two.B(..); 0 })` printed a field of `Two.B`). The checker rejects
  these programs (6.3, `W` variables); the op is a second guard. It logs no read, as
  `Part` logs none.
- `move p` is the new op `Take`: it moves the value out also when the value is a copy
  value at run time (`Read` copies it). `Return` takes `_0`. So a `move` of a large
  plain value (a deep enum of integers) does not copy it.
- `Uninit` adds no op. The fields that a struct literal does not give (the `Uninit`
  statements after its aggregate) get no value in `MakeStruct`, as with the AST
  compiler.
- A `Switch` on a `bool` local with one arm for 0 or 1 is `JumpIfFalse` or
  `JumpIfTrue`; each other `Switch` is a `JumpTable` (a `bool` value is 0 or 1). An
  edge to a block at or before its own block in the reverse post-order is a back
  edge: `BackEdge`, then `Jump`.
- The cleanup blocks are not compiled before I6. A call (`Call` with the function of
  the analysis), a perform through the row (`Perform`), `IterNext` and `Assert` store
  their result into the place of their destination with `Store`.
- A program whose IR has a handler or a task, or a body with no IR, falls back to the
  AST compiler; `RunOutcome::fallback` (and the note of `weft run --engine=ir`) names
  the construct and the plan stage (I3 or I4).

As built (plan stage I2, closures and function values):

- A closure body is a `Code` of kind `Closure`. Its environment local `_1` gets no
  slot and no argument: the parameters after it get the first slots. A place
  `env.k` is `Var(Cap(k))`, the captured cell `k` of the frame, and the steps after
  `env.k` are the place ops (`(*env.k)` adds `Deref`). The environment as a whole is
  never a place.
- A closure value is the new op `MakeClosureIr`. The compiler reads the mode of each
  capture from the `ClosureDecl` (no `FnFacts::by_value`), and pushes one operand for
  each field: for a `Kept` capture the place of its operand `copy x` (no `Read`), so
  the closure shares the cell of `x` (or the cell that `(*env.j)` names); for a
  `ByMove` capture the moved value; for a `ByRef` capture the reference that `&x`
  made. The op puts each value into a new cell of the closure. Only the cells of the
  `ByMove` captures are in the `owned` list of the closure value: a call takes their
  values (a `once` closure, as with the AST compiler), and the unwinder finishes
  their linear values. The cell of a `ByRef` capture is not in `owned`, so each call
  reads through the reference, and the oracle sees a read after the end of `x`
  (J5d).
- A closure value is a copy value at run time: a `copy f` shares the closure (the
  same cells), it does not clone it. So a `Kept` capture of a local that holds a
  closure calls the closure that the local has at the call (B12 probe
  `late_once_capture`).
- `Const::Fn(f, _)` is `FnValue(f)`. A call of a function value is the callee
  operand, the arguments, then `CallValue`; the result goes to the destination as
  for `Call`. A function item that is an intrinsic (`sim.run`, `with_timeout`) is a
  construct of stage I4.
- A `Cap` or `Kont` capture was a construct of stage I3 (see below). An
  environment view (an upvar local of the environment, 5.1.7) is only in a
  handled body, a clause or a scope body.

As built (plan stage I3, handlers and continuations):

- A handled body is a `Code` of kind `HandleBody`, and a clause is a `Code` of
  kind `Clause` (the names are the names of the AST compiler: "handled
  computation" and "handler `op`"). The capability local `_1` of a handled body
  is its one parameter: the `Handle` op gives the new value `Cap::Handler`
  (the effect and the handler instance) when `HandleSpec::cap` is set. The
  parameters of a clause are the operation arguments, then its `Kont` local:
  the perform gives the continuation value after the arguments.
- An upvar local has no slot. It is a captured cell `Var(Cap(i))` of the frame:
  the upvar locals of a body, in the order of their ids, get the captured cells
  in order. An environment view gets one captured cell for each field of the
  environment, so `u.k` is `Var(Cap(i + k))` and `(*u.k)` adds `Deref`. The
  `Handle` op of the site gives the frame of the handled body and of each clause
  the cells of the site locals: the slot of a local, or a captured cell of the
  site when the site local is an upvar local or a field of the environment. A
  read, a write, a borrow or a move of an upvar local is one of the site
  local. The upvar locals have no `Live` and no `Dead`.
- A `multi` resume copies the frames of the continuation as before: the slots,
  the temporaries and the owned cells of the handled body get new cells, and
  the captured cells (the cells of the site) stay shared (probe J4).
- As built (issue #94): the cell that a closure value has for a `ByRef`, a `Cap`
  or a `Kont` capture of a `multi` operation (`CapHold::Ref`, `CapHold::Copied`)
  is a capture cell (`SlotKind::Capture`). It is a part of the closure value:
  nothing writes it after `MakeClosureIr`, and nothing ends it. A `multi` resume
  copies each capture cell that the copied frames reach: the cells of each closure
  value in a copied cell (also in a `Vec`, a `Box`, a struct, a tuple or a
  payload) or on an operand stack, and the capture cells that a copied frame or
  a copied handler mark names (the frame of a closure body, and a handled body,
  a clause or a scope body in a closure body: no cell holds the closure value
  of the block of `with_timeout` or `sim.run` while it runs). The reference in
  the new cell points into the copy, and the continuation in it is the record of
  the copy. So `(*env.k)` in a copy names the cell that the AST engine names
  there, and a closure in a copied clause frame resumes the continuation of that
  copy. Before the fix the capture cells stayed shared: a closure of a copy read
  and wrote the frame before the copy (the next resume then started from a
  changed state), and it resumed the continuation record of the frame before
  the copy. The copies share each other cell, on both engines: the cell of a
  `ByMove` capture and of a `Kont` capture of a `once` operation (W0503 rejects a
  `once` closure that is live across a `multi` operation), an `Rc` object, and a
  kept cell that no copied frame owns, with the closure values in it (the cell of
  a local or a parameter of a frame that ended: `let g = { let f = || ..; || f() }`,
  `mk(f)` with `fn mk(f) { || f() }`). In that last form a closure in the kept
  cell keeps its reference, or its continuation, of the frame before the copy;
  the two engines are equal there, and both differ from the copy of the handled
  body that ADR 0005 states (`docs/plan/core-ir.md`, "I94 as built").
- A perform through a capability place is the new op `PerformCap`: the place
  ops and `Read` push the capability, then the arguments. The machine finds the
  handler in the lexical handlers of the frame, as for a perform through the
  row, with the effect of the capability. In a debug build an assertion checks
  that the handler is the handler of the capability, if the mark of that
  handler is on the stack of the task and has a clause for the operation.
  As built (plan stage DEADCAP, ADR 0017): for a user effect, if the mark of
  the handler of the capability is not on the stack of the task, the run stops
  with a fault ("a capability left its handler"). Before, the machine used the
  next handler of the effect in the lexical handlers of the frame (an outer
  handler, a handler of a caller, or the runtime). A standard effect and a
  perform in a body of a copy of the fact generator (`Program::first_copy`,
  the flag `strict` of `PerformCap`) keep that lookup.
- `Resume(kont, arg)` is the place of `kont`, `Read`, the argument, then
  `CallValue(1)`: a call of the continuation value. The result goes to the
  destination as for a call.
- A closure holds a `Cap` capture or a `Kont` capture of a `multi` operation
  (`copy`) in a cell of its own (`CapHold::Copied`): a call does not take it.
  A `Kont` capture of a `once` operation (`move`) moves into an owned cell
  (`CapHold::Moved`): a call takes it, so the closure runs once.
- The `Handle` terminator stores the value of the handled body, or of a clause
  that does not resume, into its destination, as a call does.
- After stage I3 only a program with a task, `sim.run` or `with_timeout` (I4),
  or with a body that has no IR, falls back to the AST compiler.

As built (plan stage I4, tasks, `sim.run` and `with_timeout`):

- A scope body is a `Code` of kind `ScopeBody` (the name of the AST compiler:
  "scope"). Its `ScopeCap` local `_1` is its one parameter: the `Scope` op
  makes the scope and gives the value `Scope`. The `Scope` op gives the frame
  of the scope body the cells of its upvar locals, as `Handle` does for a
  handled body (the slot of a site local, or a captured cell of the site,
  also for an environment view). `ScopeWait(_1)` is the op `ScopeWait` with
  the slot of `_1`. The `Scope` terminator stores the value of the scope
  body into its destination, as a call does.
- A `TaskResult` local gets a slot (`BindEmpty` at its `Live`), but it gets
  no value at run time: the scope keeps the result of the task, as with the
  AST compiler, and the frame end drops the empty slot.
- `Spawn`, `Join` and `Detach` are the native methods of the AST compiler
  (`CallMethod` with the names `spawn`, `join` and `detach`): the place of
  the receiver operand (`copy s` or `move h`), then the task operand of a
  spawn. The native method reads the scope capability or moves the handle,
  and a `join` that waits runs the op again. A spawn with no destination
  and a `detach` drop the value of the method (`Pop`): the scope keeps the
  task. The span of the task is the origin of the `SpawnDecl` (5.29), so the
  `stealable` mark of the checker is the same as with the AST compiler.
- `Fork` is the op `Fork`: the branch operands, and the origin of the
  `SpawnDecl` of each branch as its span.
- `sim.run` and `with_timeout` are calls of their functions (`Call`): the
  machine runs their native code. A missing `workers` of `sim.run` is the
  constant argument 4 of the IR (5.30).
- After stage I4 the IR compiler compiles each construct. A program with a
  body that has no IR (a type error, an error in a declaration, W0303 a move
  through a reference) still falls back to the AST compiler, and
  `RunOutcome::fallback` and the note of `weft run --engine=ir` name the body
  and the reason. DECISION: `--engine=ir` does not refuse these programs. The
  checker rejects each of them, so their verdict does not depend on the
  engine; with the fallback, `weft run --unchecked --engine=ir` and the
  engine differential (plan stage I5) still run them, and they show as
  "fallback", not as a difference. Plan stage R4 changed this decision: see
  "As built (R4)".
- The preemption points of the scheduler are the same (`BackEdge`), but the
  IR engine runs more ops between them, so a quantum ends at another point.
  The output of a program whose output does not depend on the schedule is the
  same; the trace (`Run`, `Preempt`, `Steal`) can be different.

**As built (R4).** Plan stage R4 removed `crates/weft-interp/src/compile.rs`,
`Engine` (`Engine::Ast`), `RunOptions::engine`, `RunOutcome::fallback` and the
`--engine` option of `weft run` and `weft test`. The interpreter compiles only the IR.
The IR compiler gives `compile_ir::NoIr` for a program with a body that has no IR (a
type error, an error in a declaration, W0303); then the program does not run, and the
run gives the error kind `ErrorKind::NoIr` ("not run: the program has no IR: ...").
`run_tests` and `run_analysis_tests` give this error before a test runs. The checker
rejects each of these programs, so no program that `weft check` accepts changes. The
oracle of the gate gives such a program the verdict `not-runnable`. The span-keyed
exports `FnFacts::by_value`, `arg_order` and `int_ops` have no user in the interpreter
now; plan stage R5 removed them, with `factgen/exports.rs`.

### 8.2 Landing pads

Today the unwinder finds the values of a frame at run time (`frame_values`,
`extract_linear`). With landing pads, each `Code` has a table from the pc of each op with
an `unwind` block to that block. The unwinder runs the `UnwindValue`, `UnwindKont` and
`Dead` ops of the block in unwind mode (root handlers only, as today), then leaves the
frame at `UnwindExit`. So the order and the content of an unwinding come from the IR. The
scan of today stays as an oracle check: after the chain of a frame, no live linear value
is left in its cells (it also finds the closure cells of I3-2).

As built (plan stage I6):

- `compile_ir` puts the cleanup blocks and the `UnwindExit` block of a body after the
  blocks of the normal paths. `UnwindValue(p, a)` is the op `UnwindValue` with the slot
  of the local of `p` and the steps of `p` (`Part`, `Variant`, `Deref` of a `Box`,
  `Elems`); `UnwindKont(k)` is the op `UnwindKont` with the slot of `k`; `Dead` is
  `DropSlots` or `EndTemp`, as on a normal path; a `Goto` is a `Jump` (a chain has no
  back edge, so no preemption point); `UnwindExit` is the op `UnwindExit`.
- `Code::pads` is the landing-pad table: for each terminator with an `unwind` block, the
  op of the terminator that can abort the frame (`Call`, `CallValue`, `CallMethod`,
  `Perform`, `PerformCap`, `Handle`, `Scope`, `ScopeWait`, `Fork`, `Assert`) and the
  first op of its cleanup block. The code of the AST compiler has no table.
- When the unwinder gets to a frame of the IR, the aborting op is the op before `pc` (a
  call with a frame above it, an `Assert`) or the op at `pc` (a `ScopeWait` or a `join`
  that waits: they run again when the task wakes). If the op has a landing pad, the frame
  goes back on top of the task stack in unwind mode, at the first op of the chain, and
  the machine runs the chain as code. Else the unwinder scans the frame, as before.
- `UnwindValue` takes the live linear values out of the value at the place
  (`extract_linear`, so the action of the IR and the action of the run time agree: a
  linear value with no `on abort` is the fault of today) and runs their `on abort` in an
  inner unwinding above the frame, before the next op of the chain. So an `on abort` of
  `_0` runs while the locals of the frame still have their values. A place that names no
  value (a moved value, another variant, a `Deref` of a value that is not a `Box`) does
  nothing. `UnwindValue` of the `ScopeCap` local and of a `TaskResult` local finds
  nothing: the `Scope` mark below the frame cancels and joins the tasks, as before.
- `UnwindKont` aborts the continuation in the slot if it is fresh: its frames unwind in
  an inner unwinding, before the rest of the chain of the clause. The `Clause` mark below
  the frame of the clause then finds the continuation dropped and does nothing.
- A value on the operand stack of the frame at the abort is the result of the aborting
  op on its way to its destination: a handler gave it, and an interrupt that the
  unwinding deferred (a deadline, a cancel) aborts the frame before the store. The
  unwinder finishes it first, as the AST engine does with its operand stack.
- `UnwindExit` takes the frame off the stack. The scan of today (`frame_values`) stays as
  a check: it looks at the cells that the chain did not end and at the closures in the
  cells that it ended. With the oracle on, a live linear value there is the fault
  "oracle: a live linear value is left after the cleanup chain of `f`". The unwinder
  then finishes the value, as before. The captures that the first frame of a task owns
  are not locals of the IR: the unwinder finishes them at `UnwindExit` (no fault).
- The engine differential (plan stage I5) sees two new kinds of difference, and the
  ledger has them: the order of a clause (p20, class `unwind-order`), and a chain that
  runs an `on abort` before the fault at a linear value with no `on abort` (W0602
  programs: the AST engine finds that value first; class `unwind-order`). The fault "has
  no `on abort`" now has the line of the op that aborted the frame (class `fault-text`).
  The frame scan finds nothing on tiers 1 and 2.

### 8.3 Run-time decisions

| Decision | What changes at run time | Programs that see it |
| --- | --- | --- |
| an operand is read where it is written (choice A, 5.1.1) | the interpreter reads a place operand of a binary operator, of `print` and the base of an index at the operand | `x + { x = 5; 1 }` gives 2, not 6 (p1); a program that read through a dangling reference late (p2, p9, p10) reads before the change |
| the tail temporaries of a loop body end at each iteration (5.1.2) | earlier frees | `Weak.upgrade` of a tail temporary of a loop body (p24) |
| the tail place of the branch of an `if` with no `else` and of a loop body moves and drops (5.4, ADR 0003; stage F8) | the value goes away at the end of the branch | `if c { v }; print(v.len())` faults "used after it was moved" on both engines (before F8 the IR engine gave a `Mention` and ran it) |
| the temporaries of a branch of `if` or `match` end before the join (5.12) | earlier frees | `show(if c { first(&mk_v()) } else { &u })` reads a freed temporary: the oracle of the IR engine faults where the AST engine runs; the old checker accepts these programs (stage I5: 24 programs of tier 2, `r3/oracle/sweep1/*__tmp_*__arg.wf`, `R3a_diff/sweep/*ref_temp*`), so the `ir` pipeline must reject them |
| unwind order in a frame: `_0`, then temporaries newest first, then slots from the highest (5.1.6) | none: the AST engine unwinds the operand stack (the value of the frame and the operands on their way) first, then the temporary cells, then the slots. Before stage I6 the IR engine unwound `_0` with the slots, after the locals; from stage I6 the chain finishes `_0` first, as the AST engine does | the effects model changes `max_slot` |
| a clause unwinds its fresh continuation first (5.1.6) | the IR engine runs the chain of the clause, which starts with `UnwindKont` (stage I6); the AST engine unwinds the clause frame first. The engine differential ledgers this (class `unwind-order`) | p20: `rollback 1` (the continuation) prints before `rollback 2` (the clause frame) |
| rule CAPTURE (5.1.7) | a borrowed plain capture is `ByRef`: its cell ends with the variable | the oracle sees a dangling cell where today's kept cell stayed readable; the checker rejects these programs (J5, J5d) |
| `Dead` of a fresh continuation at a clause end | none (the interpreter drops it at the clause return today) | |
| a borrowed temporary of plain data ends at the frame exit (5.10) | none: a temporary cell of plain data keeps its value after its end on both engines, and the oracle does not mark it | `let r = &1; print(r)` |
| `&r` of a local `r` of reference type is a reborrow `&(*r)` (2.1, the THIR adjustment of a reference local used as a place) | `rr = &r` points where `r` points, not to the local `r`, so a later `r = &v[0]` does not change what `rr` reads | `let r = &u; let rr = &r; r = &v[0]; v.clear(); print(rr.hp)` (`probe/p3.wf` of the second review of stage F10): the IR engine prints the value of `u`; the AST engine reads `v[0]` through the local `r`, a freed cell. Both checkers accept the program (the old lowering takes the reborrow too). Stage F10.2: no program of tier 1 or tier 2 has the shape (the engine differential shows no such difference), so no ledger class is needed yet; a program with the shape needs one (or a change of the AST engine) |
| the unwind order of a frame: the slots from the highest (5.1.6) | while a frame unwinds, the IR engine runs the `on abort` function of a value before it frees an older local; the AST engine frees the older local first | `let l = L { o: Some(&v[0]) }; risky(1)` where the `on abort` function of `L` reads `v[0]` (`a/a91`, `a/a92` of the second review of stage F10): the IR engine runs clean, the AST engine reads a freed cell. Both checkers accept a91; the old pipeline rejects a92 (W0301, a false positive under the IR order). Stage F10.2: no program of the tiers has the shape (no such difference). The shape of the class `unwind-order` does not fit it (only one engine faults), so a program with the shape needs a new class (or a change of the AST engine) |

`docs/design.md` states the order of evaluation, the end of temporaries and the unwind
order (plan stage C3). ADR 0010 states that the interpreter runs the IR (plan stage C3).

### 8.4 New machine ops

`Deref`, `Len`, `Tag`, `JumpTable`, `Bounds`, `DropPlace`, `Consume`, `EndTemp`, and the
unwind-mode ops `UnwindValue`, `UnwindKont`, `UnwindExit`. Stage I1 adds three more
(8.1): `Part` (a part of a value by index), `Take` (`move p`) and `LiveTemp` (`Live` of
a temporary). Stage I2 adds `MakeClosureIr` (a closure with the modes of the IR).
Stage I3 adds `PerformCap` (a perform through a capability value).
Stage I6 adds the unwind-mode ops `UnwindValue`, `UnwindKont` and `UnwindExit`.
Stage F8d adds `Variant` (the tag check of a variant step, 8.1).
Stage R0k-b1' adds `PushHenv` and `PopHenv` (6.1, "As built (plan stage R0k-b1')"): the
entry of a copy region takes the handler environment of the closure value in a cell (not a
read of the cell for the oracles), and each exit of the region, also on a cleanup chain,
gives the frame its own handlers back. The frame keeps the saved environments
(`CodeFrame::saved_henv`), so a copy of the frames for a continuation keeps them too.
Stage R0k-b2 adds `EnvCell(k)` (6.1, "As built (plan stage R0k-b2)"): the cell of capture
`k` of the closure value at the place on the stack, for a field of the environment local
of a copy region. It takes the cell, not the value, so it is not a read of the place for
the oracles. `PushHenv` names the code of the copied closure: with the fact oracle on, the
closure value at the entry of the region must run that code (8.5), or the code of a
closure of `CopyRegion::also` (plan stage R0z Z3).
Plan stage R0z Z6 adds `ClosureIs(codes)` (6.1, "As built (plan stage R0z Z6)"): the test
of a dispatch takes the place of a closure value and gives `true` if the value is a
closure whose code is one of `codes` (another value gives `false`). It reads the place.
The miss block of a dispatch faults with "fact oracle (dispatch)".
Each one has a unit test in `crates/weft-interp/tests/semantics.rs`.

### 8.5 Differential tests and oracles

| Check | Stage | What it compares |
| --- | --- | --- |
| D0 types | T3, R2 | the THIR tables against the types of the old lowering (T3: no inference variable, each callee resolved; R2: standalone `typeck` against the recorded tables). Plan stage R3 removed part 2 with the old lowering; part 1 checks the tables against the syntax tree and the final types |
| D1 exports (removed at R3) | I5 to R3 | the capture modes of the IR against `FnFacts::by_value` (expected differences: rule CAPTURE), the argument order against `arg_order`, the integer types against `int_ops` |
| engine differential (removed at R4) | I5 to R4 | `--engine=ast` and `--engine=ir` on each program with `main` or tests, with `--oracle`, the six configurations of the harness (seeds and workers (1,1), (2,4), (3,2), (7,4), (11,1), (42,3)): the output, the exit status, the kind and line of each fault. Each difference must be in the ledger (choice A, loop temporaries, unwind order, captures) |
| trace conformance (A1) | F9 on | with `--ir-trace`, the machine records the IR location of each step. A checker tests that each two steps of one frame follow a `cfg_edge` of the facts of the component, also a splice, an abort path (the copy for the destination that the run took) and a re-entry |
| fact oracle (B6 hypotheses on runs) | F9 on | the machine maps each cell to a fact root (a slot to the root of its local; a slot of a frame that the component does not hold to `F(n)`, `K(h)`, `R(n)` or the caller root; a heap cell to the place on its ownership path; an `Rc` object to its group root). At each step: each free of a cell has `frees_at` at the node for a covering place (C4); each pointer that a used variable holds is inside a place of `points_into` of the variable (C1); each read and write of a cell has `reads_at` or `mutates_at`, `lends_mut` or a footprint at the node (C5, F4); each move has `moved_at` or `moved_part` (D1); each suspension with a live linear value in a frame that the abort can unwind has `may_abort` (D4) |
| summary oracle (A3) | F13 on | at each call of a body, the machine records the cells that the body changes, frees and reads, and the pointers in its result; a checker maps them through σ of the run node and tests that each one is inside the applied summary |
| agreement and lints | each F stage | `weft agree` on the IR facts; `proofs/link/lints/gen_kill.dl` and `unbound_use.dl` on each component (V4 makes the second one hold for closure and clause components too) |

**As built (I5).** D1 is `crates/weft-sema/tests/exports_parity.rs`, on each file of
tier 1. The `ByMove` captures of the IR, and a `Kont` capture of a `once` continuation
(operand `move`), equal `by_value`. One more difference is expected (class
`closure-copy`): the old analysis moves a capture that holds a function value when the
closure body reads the function value (a read of a function value is a move there:
`let g = fs[0]; let h = fs[0]` is W0302), and the IR copies it (B12b: a function value
is plain data in the IR). The test lists the 13 programs of tier 1 with such a capture;
all of them are programs that the checker rejects. `arg_order` is the order of the
parameters: the IR evaluates the arguments of each call in the order of the parameters,
and binds the arguments that `arg_order` names. The type of each `Binary` and `Unary` of
the IR is the type of `int_ops`; the key of a compound assignment is the span of its
value. D1 found no bug in the builder or in the exports.

The engine differential is `weft-gate engines --tier N` (`crates/weft-gate/src/engines.rs`).
It runs each program with `main` or test blocks in child processes (`oracle-run
--engine ast|ir --observe`), with the oracle and the six configurations, and stops the
runs of an engine after a fault, as the oracle cache does. It compares the runs
configuration by configuration: the output (standard output and `Log` output), the
status (how the run ends), the message and the line of a run-time error; the output of a
run that does not end is not compared. A program with a time limit on one side runs
again, alone. The checker results come from the baseline of the tier. Each difference
needs a ledger entry of class `engine` (`tests/gate/ledger.toml`): the entry names a
difference class, and the shape of the class must hold for the difference. A rule with
`checker = "rejects"` accepts a class on each program that the checker rejects; a
difference on a program that the checker accepts needs an entry that names the program.
The classes are those of 8.3 (`choice-a`, `loop-temps`, `branch-temps`, `unwind-order`,
`capture`) and the
ones that stages I1 to I5 found: `w0315`, `receiver`, `leak-at-dead`, `static-type-read`,
`race-before-dangling`, `race-read-first`, `schedule`, `dangling-moved`, `read-order`,
`mention`, `moved-read`, `moved-closure`, `closure-copy`, `fault-text` and `timeout`.
Stage F8e adds `variant-place`: the AST engine faults at each payload place of a
variant (`e.A`, `o.Some`), and the IR engine reads the payload (8.1).
From stage I5 the gate classifies the programs with the oracle of the `ir` engine
(`tests/gate/oracle-ir.tsv`).

**As built (R4).** Plan stage R4 removed the AST engine, so the engine differential
(`weft-gate engines`, `engines.rs`), its ledger class `engine` (29 entries) and the
cache `tests/gate/oracle-ast.tsv` are gone. The oracle cache has no engine column now
(`hash`, `verdict`, `detail`, `path`). The hash of the interpreter sources is on one line
above the rows (`interp`, then the hash), so a change of the interpreter does not change
each row. A program with a body that has no IR
is `not-runnable` in the cache.

**As built (F8e): references into an enum payload.** The payload of an enum value is in
place, as the fields of a struct are, but its layout depends on the variant. So the oracle
(`crates/weft-interp/src/oracle.rs`, `heap.rs`) ends each reference into the parts of an
enum value when the enum gets a new value: a write of the enum, or of a place above it,
also with the same variant. A write of a part of the payload does not give the enum a new
value, so a reference to another part stays valid (the rule for a struct). A reference to
the enum value itself also stays valid. A read or a write through an ended reference is a
fault: "a read of a part of an enum value that got a new value (a dangling reference)".
This is the rule of the facts: a variant step is unstable (6.3). The machine does it with
two marks. Each new enum value gets an identity (`EnumVal::id`; a copy and a move keep
it). Each new reference (`Borrow`, a pattern bind, a receiver, a part of a tuple or a
struct behind a reference) records the identity of each enum value that its path goes into
(`EnumMark`). Each read and each write through the place compares the marks with the
values there. The oracle is the same for both engines. Before F8e a reference into a
payload read the payload of the new variant as the old type with no fault (third review of
F8, `a15`, `b07`: the checker rejects them; the gate did not see the class).

**As built (F9): the fact oracle and trace conformance.** `RunOptions::fact_oracle`
(`weft run --fact-oracle`) runs the program on the IR engine and checks each frame of the
entry body of a component (`crates/weft-interp/src/oracle/facts.rs`). The input is
`weft_sema::factgen::components`: the facts of each component, made again with the
summaries of the fixpoint, so they are the facts that the checker reads (a test compares
them on the corpus), and the tables that map the IR to them (`factgen::Emitted`: the node
table, the roots, the variables, the versions of the parts, the entry node).
`RunOptions::ir_trace` (`--ir-trace`) records the IR location of each step of each frame.

- Trace conformance: when the location of the next op of a frame changes, the oracle
  keeps the nodes of the new location that a `cfg_edge` path reaches from the nodes of the
  old one. The path can go through the later phases of the old terminator and through
  nodes whose location has no op (a `Goto` that falls through, an `Uninit`, the entry
  node). An abort path goes from the terminator through its abort phases to the cleanup
  copy of its destination.
- The cell-to-root map: a slot is its local; a cell that a value of the frame owns (a
  `Box`, the buffer of a `Vec`, an `Rc` object) is the place of its owner with the step of
  the handle; the target of a reference in a parameter at the entry of the frame is the
  `Param` root of the parameter, a target behind it the `Held` root. α of the IR place
  gives the fact places; each IR place that reaches a cell gives its places. A place with
  no name is counted, not checked. In a frame of a closure body (F12-fix), captured cell
  `k` is `env.k` and the targets of the references in it are `(*env.k)` and below: α of
  the instantiated body names `env.k` with the places of the maker (the cell root of a
  `ByRef` capture, the place of the variable of a `Kept` capture), so C1, C5 and D1
  check the captured cells too (a move of a whole `ByMove` capture is a move of its `E`
  variable). A place through a `ByRef` capture (`(*env.k).f`) is the place of the
  source of the capture in the maker (`x.f`, `oracle::facts::through_env`), through
  each closure that makes the closure, and a place below a parameter of a function
  body starts at its `Param` root. Before F12-fix2 such a place had no name: a change
  or a read of a `ByRef` capture in a closure body was not checked (second review of
  the ABC preview, 5; tests `a_missing_*_of_a_borrowed_*` of `fact_oracle.rs`). A
  place behind a reference that a `ByMove` or `Kept` capture holds (`(*env.k).f` for a
  capture of a reference `x`) is `(*x).f` in the maker (F12-fix3, gap FO-G1 of the third
  review of the ABC preview: `fn go(w: &W) { let f = || w.items.push(10); f() }` was not
  checked): a parameter starts at its `Param` root, and a local of the maker names the
  `points_into` places of its variable (`Comp::s_any`; tests
  `a_missing_mutates_at_behind_a_captured_reference_*`). A deeper reference with no
  parameter still has no name (counted, not checked). The oracle reads the heap with `Heap::peek`: a look at a freed cell does not
  flag the memory oracle.
- C1: at the entry of each node, each reference that a used `S(l)` (the value of `l`
  outside the parts with variables of their own) or a used version of a part holds is
  inside a `points_into` place of the variable (at or below it by stable steps, or below
  the base of a wildcard place; a side of a split counts as the element step, as in the
  coarse embedding of the proof link). C2 (holder cover): when the run follows a
  reference that a local of the frame holds (a `Deref` of a place), the node uses a
  variable of the local. C4: the end of the cell of a local with a root (`Dead`,
  also in a cleanup chain) has `frees_at` of the root. C5: a write of a place that has a
  value has `mutates_at` or `lends_mut` at or above it, and a read has a `reads_at` that
  overlaps it. D1: a `move` operand of a value that is not plain data (by its IR type)
  has `moved_at` of the variable of its local, and a part also `moved_part`. D4: an abort
  that unwinds a frame with a live linear value has `may_abort` at the aborting node. The
  checks of a node take the facts of each phase of its location.
- C6 (fault cover, `oracle/facts/fault.rs`): a read of a cell that an earlier op freed
  (a dangling reference; also a cell whose life ended while its slot stays: a local
  with a copy value after its scope, or an `Rc` object that only a weak handle keeps)
  needs an error of memory safety (W0301 and the others) in the
  facts of a frame that was alive at the free (the frame of the read, a frame below it,
  or a frame of the continuation of a clause), at a node of its path from the free to
  the read. For a rejected program, an error at a node that the run went through, or a
  rejection by another check, is sufficient. The message names the fact that is missing
  or wrong: no `invalidated_at` at the free, a `rebound_at` that ends the invalidation,
  or no `uses` of the invalid variable. The memory oracle frees the old buffer of a
  `Vec` whose length changes, and the log of the fact oracle gets that free.
- Rules of the oracle: the read of `_0` at `Return` and a whole write of a temporary or of
  `_0` need no fact (the value goes to the caller; the facts rebind the variable); the
  read of the buffer handle of an array (the machine keeps the elements of an array in a
  buffer cell) is not a read of the facts; a cell that the op frees (the old buffer that
  the memory oracle moves) is changed by the write of its owner; a take inside a native
  function or a `Drop` is a write; a frame in unwind mode gets trace conformance and C4
  only.
- Defects that it found and that F9 fixed (`tests/gate/probes/fixes/f9/`): an access of an
  element of a `Vec` did not read the handle of the buffer (`elem_handle_read.wf`), a read
  through a chain of references read only the first place of the chain
  (`deep_chain_read.wf`), and a `Mention` did not read the pointers and the index locals
  of its place (`mention_index_read.wf`, a variant of the first review of F8). Each is a
  `reads_at` fact, an input of W0405 only (group E): no diagnostic of group A changes.
- `weft-gate fact-oracle --tier N` runs it on each program of the tier with `main` or
  test blocks that the `ir` pipeline checks and accepts, in the six configurations, with
  the memory oracle, and writes `target/gate/fact-oracle-tier<N>.md`. A failure of the
  fact oracle or of trace conformance fails the command.
- As built (F10a, loops): `weft-gate fact-oracle --groups LETTERS` checks the scope of
  more groups (the child processes get `--groups`), for the preview of a stage. Trace
  conformance needs no rule of its own for a back edge: the facts have a `cfg_edge` to
  the first node of the loop head, and `reach` follows it as any other edge (no trace
  failure on the loops of tier 1 with the groups A and B). A place below a wildcard
  place (`(head.next[]..).next`, after a walk widens) is anywhere inside the base of its
  outermost wildcard step, as `wild_at` of the spec says: C1 and C5 use that base. A promoted temporary in a loop gets a new cell at each `LiveTemp`, and the
  references of the earlier iterations stay in the old cells (5.10): the oracle keeps the
  old cell of each temporary that gets a new one (`FactOracle::retire`) and names it as
  the local, so C1 checks those references too (before, they were places with no name).

**As built (F13): the summary oracle (A3).** It runs with the fact oracle
(`RunOptions::fact_oracle`, `oracle::facts::FactOracle::check_summary`). An access of an
op of a frame is an access of each frame below it on the stack (at most
`SUMMARY_DEPTH` = 16 frames) that waits at a run node: the frame names the concrete place
with its own map (its slots, the cells that its values own, the targets of its parameters
and captures: that is σ of the run node), and the facts of its current nodes (the phases of
the run node, where the applied summary is) must cover it: a change (a write of a place
that had a value, a take) a `mutates_at` or a `lends_mut` at or above it, a read a
`reads_at` that overlaps it. A place that the frame cannot name (a local of the callee) is
not checked; a cell that the op frees and the buffer handle of an array follow the rules of
the fact oracle. A failure is a fault "summary oracle (A3)" (`weft-gate fact-oracle`
class `summary-oracle`). The frees and the pointers of the result are not compared here:
C4 and C1 of the frame check them at its own nodes. Tests:
`crates/weft-interp/tests/summary_oracle.rs` (a `muts` place and a `reads` place of an
applied summary, and a `muts` place of a closure summary, removed by hand at the run node:
the run fails; stored function values pass). It found one defect: part `reads` had no
place of an `rc` object (fixed, 6.7).

**As built (F13-fix): what the summary oracle checks, and what it does not.** The review of
stage F13 found that A3 did not check the parts `puts` and `put_fns` (a missing
`points_into` of the value that a callee puts into a place of the caller passed:
`so02`, `so03`, `so04` of the review).

- Now each write of a callee (also a write of a new place, such as `push`) whose value
  holds references (in its parts, boxes, buffers, and the captured cells of its closures)
  is checked against each frame below that can name the place
  (`FactOracle::check_put`): each reference that the frame can name is inside a
  `points_into` place of a variable that holds the place (a variable of the local that owns
  it, or a version of the heap slot that overlaps it; `Emitted::slots`). A closure that
  captures a local by reference points into the cell root of the local in the facts, and
  the run gives the place of the local: the cell root covers it (review rows `fc/c20`,
  `fc/c21` of stage F12 failed the first form of the check). Tests:
  `crates/weft-interp/tests/summary_oracle.rs` (`a_missing_put_fns_place_*`,
  `a_missing_puts_place_of_an_rc_object_*`, each seen passing the broken facts before).
- The report counts what A3 does not check (`FactReport::summary_unnamed`,
  `summary_skipped`; the note of `weft run --fact-oracle`): an access or a reference that the
  frame below cannot name (a local of the callee, a place that no IR place of the frame
  reaches), a captured cell of a closure that a callee puts there (the cell itself is not
  named; the references in its value are), a place of another body of the component, and the
  frames that it
  does not follow: a frame below that unwinds or that is a copied frame of a continuation
  (`uid` 0, group D), and each op of such a frame. A clause frame that waits at a `resume`
  checks with the nodes of the frame above it, in the terms of the site: a name of the
  frame below a parameter of the clause (an anchor of the clause) is in the terms of the
  clause, so it does not count (plan stage F15; before, a run of the rest of the handled
  body that read the argument of the clause failed A3 with "a read of `r`").
- Limits that stay: at most `SUMMARY_DEPTH` = 16 frames below the callee (a write 18
  frames down is not checked); the frees and the pointers of the result are not compared
  (C4 and C1 of the frame check them at its own nodes); a fresh write is checked for the
  references that it puts, not for the change cover; a `Deref`, the read of the buffer
  handle of an array and an access of a cell that the op frees are skipped; only the frames
  of the current task are walked (a task that writes a place of its parent is not checked
  against the spawn node); only the IR engine has A3 (the AST engine has no facts).
- Code of a caller reads the places behind the parameters of the body and the `rc` groups
  that they reach (6.7, `transfer::caller_reads`): the four A3 failures of the review rows
  of stage F12-fix3 were reads there (`n1c/x08` passes now). A write there through the
  value of the caller is not in the facts of the body by design (map N2): `fc/c19`,
  `lcv/cr_h_vecref` and `h2w/w04` still fail A3, and the checker rejects all three (W0312
  or W0301 at the caller), so the gate does not run them.
- σ of a run of a closure behind a reference argument (`run_all(&fs)`) takes the places of
  the environment from the closures that the reference reaches, not the places that the
  reference itself points into: the facts had `reads_at` of `fs.entities`, a place that
  does not exist (`so04`).

**As built (F17 part 0): the resume cover (A4).** The review of group D found that no
oracle checked the summary of a `resume` (ORACLE-GAP): A3 checks a clause frame that waits
at its `resume` with the nodes of the frame above it, not with the `Resume` node. A4 does:

- When a clause frame calls its continuation, the oracle records the references that the
  locals of the frame (with variables in the facts) hold (`FactOracle::wait_begin`).
- Each access of an op of the same task while the frame waits (a write that is not a
  first value, a take, the end of a cell: `HeapEvent::Free`, which the heap logs when a
  buffer, a box or an `rc` object is freed and when the cell of a local ends) that
  reaches the target of such a reference (the same cell, and a place at, above or below
  the target) is a hit of the wait. The accesses of ops of copied frames, of unwind
  steps and of the end of a `handle` count too.
- When the frame goes on after its `resume`, each hit must be covered: a `lends_mut`, a
  `mutates_at` or a free at the `Resume` (`Main`) node of a place that overlaps a
  `points_into` place of a variable of the local. Else the run fails with "summary
  oracle (A4)". A local with no `points_into` place is counted, not checked
  (`FactReport::resume_unnamed`).
- A copy of a waiting clause frame in a `multi` continuation waits too, with the hits of
  the frame so far and the cells of the copy (`FactOracle::copy_wait`, the key in
  `CodeFrame::wait`). The original frame stays in the template of the continuation; its
  copies go on.

A4 failed on each hole program of the review (D-CONT-RUN, D-CONT-NEST, D-CONT-UNWIND,
D-COPY-WAIT) before the fix of the region, and on the clean twins whose write after the
perform the region did not have.

**As built (plan stage R0z Z4b): A4 at a runtime resume node.** The block of a call of
`sim.run` or `with_timeout` resumes in the frame of its closure, above the marker frame of
the call and the clause frame (6.1). At that `resume`, if the facts of the clause frame
have a `resumes_at` row at a `call` node of its location, `Machine::resume` checks that the
continuation is the continuation of that clause frame ("fact oracle (runtime resume)") and
starts the wait of the clause frame at that node (`FactOracle::runtime_wait_begin`), as for
a `Resume` of the clause. The test `a_runtime_resume_node_with_no_region_fails_a4`
(`fact_oracle.rs`) removes the region of the rest at the call node: A4 then fails on
`fixes/r0z4b/t01_ref_rest_frees_ok`. The summary oracle A3 takes the clause frame at such a
node as a frame that waits at a `resume` (`Comp::waits`).

**As built (plan stage R0z Z4 Part B): A4 at a resume point in a handled body inside the
clause.** The `resume` runs in the frame of the handled body, above the marks of the
`handle`s and the clause frame (6.1). At that `resume`, if the facts of the frame of the
handled body have a `resume` node with `resumes_at` at its location, `Machine::resume`
checks that the continuation is the continuation of the clause frame below ("fact oracle
(nested resume)"), and each code frame from the frame of the handled body down to the
clause frame waits at that node (`FactOracle::nested_wait_begin`); the waits of the frames
below end with the wait of the frame of the handled body. Before the stage the component of
a handled body is not a clause, so A4 checked no frame there. The test
`a_resume_in_a_handled_body_with_no_region_fails_a4` (`fact_oracle.rs`) removes the region
of the rest at the `resume` nodes: A4 then fails on `fixes/r0z4pb/a02_param_after_ok`; with
the hook off, A4 does not see the change (the test fails). The hook keys on the records of
the IR (`Program::resume_handles`, and `Program::resume_runs` of Z4b): the test
`a_record_with_no_resumes_at_fails_the_oracle` removes the `resumes_at` facts, and the
oracle fails at the `resume` (with the check of the records off, the test fails). The unit
tests of `machine::effects` (`the_chain_below_a_handled_body`,
`the_record_and_the_facts_must_agree`) check each branch of the decision: a record with no
`resumes_at`, a record with bad frames below it, and `resumes_at` with no record.

**As built (stage O96, issue #96): the site of a clause frame follows the resume event.**
The oracle keeps, for each clause frame, the nodes that name its code in the terms of the
site (`FrameFacts::site`): the nodes that run the clause (the `perform` and its phases)
before the resume points, and `Post` of the `handle` after them (plan stage F14). Three
readers use the site: A3 (`begin_summary` for the frames below the frame of an op, and
`check_summary` through `passed_down` for the frames below a clause frame that does not
wait), D4 (`check_abort` through `passed_down`: the frame below a clause frame that
unwinds) and `FactOracle::enter` (a clause that a clause frame starts gets the site of that
frame).

- The cause of issue #96. Before the stage, `FactOracle::step` changed the site to `Post`
  when the clause frame itself left a `handle`, a `resume` or a runtime resume node. That
  rule is static, and it is wrong in two forms. Form 1 (issue #96): the `resume` is an op
  of a scope body of the clause (Z5, a frame that the oracle does not follow), so the site
  stayed at the perform node, and A3 checked the code after the scope with that node.
  Form 2 (new): the clause frame leaves a nested `handle` whose handled body did not resume
  the continuation, so the site went to `Post` too early, and A3 checked code before the
  resume point with `Post`. The facts are correct in both forms: `handlers::regions` and
  `clause_nodes` put the code after a scope with a resume point at `Post`, and the code
  before a resume point at the perform node. Issue #96 named the facts as the cause. That
  is not correct: the access is after the rest of the handled body, and an access at the
  perform node would make clean programs a false W0301 (`SCOPE_POST_WRITE` of
  `summary_oracle.rs`: the clause clears `v` after a scope body that resumes a `once`
  continuation).
- The fix. `Machine::resume`, after `rec.k.resume()` is `Ok`, finds the clause frame of the
  continuation: the frame directly above the last mark `Frame::Clause { cont }` with that
  continuation on the stack of the task (`machine::effects::clause_owner`; each
  continuation has its own id, and a copied mark gets a new id). It calls
  `FactOracle::clause_resumed`, which sets the site to `Post`. The search does not depend on
  the frames above the clause frame: a direct `resume`, the block of `sim.run` or
  `with_timeout` (Z4b), a handled body (Z4 Part B) and a scope body (Z5) give the same
  frame. With no mark, a copied frame (`uid` 0), a frame of a scope body, or a frame that is
  not a clause frame, nothing changes and nothing fails. The change is monotone (a second
  `resume` of a `multi` continuation keeps `Post`). The report counts the events
  (`FactReport::site_flips`) and the events while the clause frame is at a node that is not
  a `handle`, a `resume`, a runtime resume node or a `scope` (`site_flips_other`). The note
  of `weft run --fact-oracle` prints both. The engine does not change: the hook runs only
  with the fact oracle.
- The border. For a direct `resume`, the clause frame runs only the end of the terminator
  (the store of the result) between the event and its step out of the location, and
  `clause_nodes` puts that part at `Post`. For a scope body, the code of the scope body after
  the event runs at `Post` too (an abort there is checked with `may_abort` of `Post`). The
  read of the operand of `resume` (stage R0k-a) is before the event and stays at the
  perform node.
- Tests (`crates/weft-interp/tests/summary_oracle.rs`, the mutations M1 to M13, and
  `fact_oracle.rs`, `the_probes_of_the_scope_resumes_pass_the_fact_oracle` on
  `fixes/r0z5` and `fixes/o96`; the unit test `the_clause_frame_of_a_continuation` of
  `machine::effects`).
- Gaps of the oracle that stay (each one has a probe, for its own stage). A clause frame
  whose perform comes from a frame of another component (a callee of the handled body) or
  from a scope body has no known site before the event, so A3 does not check its code there
  (`fixes/o96/n05_callee_perform_handle_before_ok`). A3 does not check the
  frames of a scope body or the frames below them (follow-up F19.3). A4 does not check a
  `resume` in a scope body: no wait starts there, because the frame on top is a frame that
  the oracle does not follow (Part 2 of the design of O96, deferred to the step that lifts
  R-MAKER for a scope body).

**As built (stage O97 part 1, issue #97): A5 walks the run of the handler.** Issue #97 has
three causes. Two are defects of A5, and this stage fixes them; the third is a gap of the
facts (cause B below).

- Cause A. A5 took each frame of the unit above the mark of the handler as a frame of the
  handled body. A frame of another run of the function (recursion, a function value, a
  closure that another run made) is a callee of the run of the handler, and its nodes are in
  the terms of that other run. The oracle now keeps a run line for each frame
  (`FactOracle::lines`): the frames of the function body and of the closure bodies whose
  code the frame is inside, the outermost first. A function body (or a test body) starts a
  line; a handled body and a scope body take the line of the frame of their site; a clause
  frame takes the line of the handled body of its handler (`FactOracle::clause_run` hands it
  to the next frame, and each clause run clears it first, `LineHandoff`); a closure frame
  takes the line of the frame that made the closure value (`ClosureVal::made_in`, set only
  with the fact oracle, kept by `Heap::remap`) and its own `uid`
  (`FactOracle::closure_frame`). A frame with an unknown site, or entered on another path,
  gets no line. The run of the handler is the last frame of the line of the handled body. A5
  checks no frame above the first frame of the unit that is outside the run: its line is
  known and does not hold the run, or its body is the function body of the unit or a closure
  body that holds the handled body (a rule with no state: the frame of that body for the run
  of the handler is below the mark). Such a frame and the frames above it are callees
  (`outer` of the task checks), as for a frame of another unit. The same test applies to a
  frame of a scope body, and to the site of a clause frame in `FactOracle::enter` (a
  performer outside the run gives no site). With the `handle` in a closure body, the run is
  the run of that closure, so a sibling closure that the function body made also ends the
  walk (`fixes/o97/a10_*`, `a11_*`).
- Cause C. A5 knew one capability of a handler. A closure body with its own table of
  handlers gives the handler another capability, and a perform of a closure body through a
  captured capability runs the clause with no `performs_at` at its node. `weft-sema` now
  gives each capability of each handler (`Emitted::handler_caps`, the capability of the
  table of the component first) and the nodes of such performs with the handlers whose
  clauses they can run (`Emitted::cap_runs`, from `clause::capture_handler` and
  `clause::serving_all`). Only the oracle reads them; no fact changes. A node with one of
  them is not a failure of the escape check (`FactReport::clause_covered`), but it does not
  give `ran`: only `performs_at` with the capability of the table of the component runs the
  clause, so the run node of the closure must still have it (HENV-SHADOW stays as strong:
  `fixes/o97/c05_henv_same_unit_ok` with no `performs_at` at the run node fails).
- Cause B (a gap of the facts, kept). A callee that runs a function value with the effect in
  its row (`apply(work, 1)` with `fn apply(f: fn(u64), n: u64)`): the facts send the effect
  past the function at the call and do not run the clause of the local handler there. A5
  fails, correctly; the test `a_function_value_that_a_callee_runs_still_fails_the_clause_cover`
  pins it. The bad form is a lost diagnostic in scope on main (stage O97B).
- Tests: `summary_oracle.rs` (the clean probes of `fixes/o97` pass; the mutations at the call
  node of the outer run, of two runs, of a sibling closure, of the run node of a closure,
  `no_cap_runs`, and the other capability; cause B), `fact_oracle.rs`
  (`the_probes_of_the_runs_of_a_handler_pass_the_fact_oracle`), and the unit test
  `a_clause_frame_never_takes_a_stale_run_line`.

**As built (stage O95, issue #95): A5 sees the copies of a `multi` continuation.** After a
`multi` operation each `resume` runs copies of the frames of the continuation (`uid` 0), and
the A5 hook gave the oracle only the frames with a `uid`. So the oracle read the handler
from a later tracked frame (class R: the handled body of the serving handler is a copy, and
the copy installed another `handle`), missed the node of a copy with `performs_at` (class F),
or checked nothing (class E: all frames above the mark are copies). The facts are right in
each shape (the `once` twin of each program passes the whole oracle).

- The hook (`Machine::perform`) gives each code frame above the mark
  (`oracle::facts::ClauseFrame`): its `uid` (0 for a copy), the IR location of the op that it
  waits at (`code.locs[pc - 1]`), and the frame directly above it (`Over`), and the body of
  the code of the clause.
- The handler comes from the mark: the first code frame above it is the handled body of the
  serving handler, a tracked frame or a copy. The code of the clause names the handler too
  (`BodyKind::Clause(h, _)`). If they do not agree, a tracked first frame keeps its handler
  (the check of main) and the report counts it (`FactReport::clause_handler_mismatch`); a
  copy gives no check.
- A copy has the view of a tracked frame that waits at the same place: the entry nodes of
  its location on the normal path (phase `Main` or `Overwrite`, `Comp::entry_at`) with the
  nodes of the same location that they reach. Never the union of the location: the `Post`
  nodes of a `handle` hold the code of a clause after its `resume` in the terms of the site,
  and their `escapes_at` gave false failures (`fixes/o95/a23`, `a27`); their `performs_at`
  masked a missing fact (`a28`). Under an unwinding or another mark frame, a copy gives only
  positive evidence (`ran`). A copy of another unit ends the walk (a callee); a copy whose
  body has no component ends it too (`break`). A copy (or a tracked frame) whose body is the
  function body of the unit, or a closure body that holds the handled body, starts another
  run and ends the walk (the joint rule with stage O97: `a26_rec_multi_blind_ok`,
  `fixes/o97/a05b`). Copies are not in the task start checks (a copy has no run); the task
  check of the call uses the last frame of the unit, also a copy.
- Test counters: `clause_copied` (the A5 frames that are copies), `clause_handler_mismatch`
  and `clause_loc_mismatch` (a tracked frame whose view differs from the view of a copy at
  its place); the note of `weft run --fact-oracle` prints the first two. `COPY_NEGATIVE` is
  the switch of the fallback (only positive evidence of copies).
- Gaps that stay, each for its own stage: A4 does not wait for a copied clause frame (stage
  O95b, built: below); the task start check does not see copies (`t1_task_template` of the
  review fails it on main).

**As built (stage O95b): A4 waits for a copied clause frame.** After a `multi` operation of
another handler, the clause frame of a `multi` clause is a copy (`uid` 0), and the oracle
does not follow a copy. Before the stage a copy waited at its `resume` only if its template
waited when the continuation was taken (`FactOracle::copy_wait`). A copy that ran its own
`resume` later did not wait, so A4 did not check the rest of the handled body across that
`resume`. This is the whole run of a kont region after a row of another handler (plan stage
R0z Z4C-a, 6.1).

- The hook (`Machine::resume`): if the top frame at a `resume` is a copy, the oracle starts
  its wait by the view of its IR location (`FactOracle::copy_wait_begin`): the clause
  component of the body of the op `code.locs[pc - 1]`, and the `resume` nodes of the entry
  nodes of that location (`copy_view`, the view of a tracked frame at the same place, as
  O95). The key is a fresh value of `copy_keys` (copies share `uid` 0). The key goes to
  `CodeFrame::wait`; the next op of the copy ends the wait and checks it
  (`FactOracle::wait_end`), as for a tracked frame. An old key of the frame (from its
  template) ends with no check: the frame went on since then.
- Not for a runtime resume node (the top frame is the frame of the block) or a resume point
  in a handled body (the top frame is the frame of the handled body): the component is not
  a clause, so no wait starts. Each keeps its own hook.
- Test counters: `copy_waits` (the waits of copies; the note of `weft run --fact-oracle`
  prints it) and `wait_loc_mismatch` (a tracked clause frame at its `resume` whose `resume`
  nodes differ from the view of a copy at its place: 0 on the probe sets).
- Tests (`fact_oracle.rs`): the probes of `fixes/r0zo95b` (a reference of the clause into a
  vector of an outer handled body, one or two rows before the `resume`, a copy that resumes
  two times) make waits of copies and pass; with no region at the `resume` nodes
  (`no_resume_region`) A4 fails at the copy. With the hook off both tests fail. The same
  mutation fails A4 on the kont regions of Z4C-a (`fixes/r0z4c/a01`, `a02`, `a03`).

**As built (F17.1): A4 of copies (ORACLE-GAP-2 of the second review of group D).** When a
`multi` operation takes frames into its continuation, each frame `g` of the continuation
that the frame `f` below it runs (a callee or a closure) gets a wait too
(`FactOracle::multi_frames`): the references of the locals of `g`, named in the terms of
`f` (or of the frame of the site of the handler, through the text of the place and its
nearest parent that the facts of `f` have), and the `Copy` nodes of the run node of `f`.
A copy of `g` waits with the hits so far. A write strictly above a target, a move at or
above it, and a free of its cell are hits; a write at or below a target keeps a
reference to it. When a copy of `g` goes on, each hit must be covered by a `uses` at a
`Copy` node of a variable whose `points_into` place overlaps the name. A4 of copies failed
on each hole of the review (D-MULTI-MID: v12, v14, v18, v20 to v23, v25; D-COPY-WAIT-CALL:
v07, v09, v10, v11) before the fix, and on no clean twin.

**As built (F17.2): the clause cover (A5, ORACLE-GAP-3 of the third review of group
D).** When a perform finds a local handler, the oracle looks at the code frames above
the `handle` that are of the component of the handled body, from the handled body up
(a frame of another component ends them). A frame whose current node has `escapes_at`
of the effect of the handler and no `performs_at` with the capability of the handler
(`Emitted::handler_caps`) is a failure: "clause oracle (A5)". The facts send the effect
past the function, so the clause does not run at the node. A5 failed on each hole of
D-FNVAL-ROW (d01, d02, d03, d06, d07, d08, d10, d11, d14, e02, k03, p01, s04, a02) and on
their clean twins before the fix, and on one program of the gate
(`probes/r2/interp/repro/holds/ip_lexical.wf`). A closure that runs from a callee (a
frame of another component) is not checked.

**As built (HENV-SHADOW fix): the clause cover with no node that runs the clause.** A5
passed on `fixes/henv/q02` with the facts before the fix: the run node of the closure
sent the effect to the inner handler H2 (no `escapes_at`), so no node failed, but no
node ran the clause of H either. Now A5 also fails if the frames of the component above
the `handle` have no node with `performs_at` with the capability of the handler and no
node with `escapes_at` of its effect ("no node of the frames of `f` above the `handle`
has `performs_at` with the capability of the handler"), if the clause of the operation
has a resume point. A clause with no resume point aborts to its handler, and trace
conformance checks the abort edge (a first form with no such limit failed on 31 correct
programs of tier 1: a `Fail` clause at the end of a scope). With the facts before the fix it
fails on each probe of `fixes/henv` (bad and clean twins); with the facts of the fix it
passes. Test: `summary_oracle.rs` `a_clause_that_no_node_runs_fails_the_clause_cover`.

**As built (plan stage R0z Z9a): the task cover.** A task runs on its own stack, so the
summary oracle (A3) does not check the facts of its spawn. For a task whose spawn has a
second node of the run (6.4, a node of kind `spawn task`), the oracle names each access
of the task with the frame of the run of the body of the spawn (`FactOracle::check_task`;
the machine finds that frame on the stack of the parent task). Each change of a place that
the frame can name must be in `task_writes(T, _)` or in the changes of the nodes of the
spawn (the runs stay there too), and each read in the accesses of `T` or of these nodes;
a move of the value of a local at these nodes covers a change of its cell. Else the run
fails with "fact oracle (task cover)". For a task that runs code of a caller
(`opaque(T)`), a place behind a parameter of the body does not count: the caller checks
the value that it gives as a task (part `runs`, F19), and the facts of the spawn do not
have the reads of that code (`j01_again_ok`, `c09_cc_during_ok`: the read of `w.k`). The
oracle names only places that the frame of the body owns or reaches: a local of a scope
body (a frame that the oracle follows only for the task check) has no name there. The
report counts the checks (`FactReport::task`, `task_unnamed`). Test: `fact_oracle.rs`
`a_missing_task_write_of_a_second_run_fails_the_task_cover`.

**As built (plan stage R0z Z9c-B): the task cover of a late slot.** A frame below the frame
of a spawn that waits at a call with late slots (a node of kind `call task late` with a
`spawned_at` in the group of the call) gives the task a cover too. The tasks of the cover are
the tasks that the late nodes of the call start (`TaskCover::tasks`), and the group is the
nodes of the call: each access of the task must be in the writes or reads of one of these
tasks, or in the accesses of the nodes of the call. A cover of a spawn with a second node of
the run (above) has one task. The innermost frame wins. The map `instances` keeps the rule of
one task, so the task start check and the wait check do not change. Tests: `fact_oracle.rs`
`a_missing_task_write_of_a_late_slot_fails_the_task_cover`,
`the_probes_of_the_capture_slots_pass_the_fact_oracle`.

**As built (plan stage R0z Z9c-C): the nested slots and the cover.** A nested slot (6.4)
uses the same late nodes, so a spawn of the closure of the slot below the frame of the
body gets the cover of the call (a node of kind `... task late`; the kind of the `Main`
node of an item call). The task of the slot runs a parameter of the body only: it is
`opaque`, and its accesses are places behind a parameter, so the cover checks little
there. The accesses of the value are checked in the caller of the body, at its item
slot, and the `with` check and the race oracle check the how of the summary. The fact
oracle passes on each probe of `fixes/r0z9cc` and on the rows that come into scope.

**As built (plan stage R0z Z9c-A, C7): the `with` check.** The summary of a body says
which other values of the interface run while a task runs a value of its interface (6.4,
`TaskHow::with`, `twice`). At the entry of a frame of a function body or of a closure
body whose summary runs a value as a task, the oracle names the closure values of the
interface: each parameter and capture that holds a closure (`FactOracle::iface_frame`;
the summary of a function is `factgen::Component::summary`). When the machine runs a
closure (`call_value`) or starts a task with one (`spawn_task`), the oracle walks the
stack from the top (`FactOracle::value_run`). For a frame whose interface holds the
closure (one entry only), each task of the frame that runs a value `j` of the interface
and is not done must let the new run of value `k` run at the same time: `k` in the `with`
of the run of `j` (for two tasks, of one of the two runs), `twice` for `k == j`, or the
run in the worst way (`foreign`). Else the run fails with "fact oracle (with)". The walk
stops at a frame that the oracle does not follow and at a clause frame (code of a caller,
or a clause at a call whose slot tasks the facts do not tell apart: `a10`). A run that the
task itself makes, a run of a capture beside a run of a parameter, and a function item do
not count. The report
counts the checks (`FactReport::with`). With the facts of main (the mutation
`RunOptions::no_slot_with`, `analysis::tasks::NoSlotWith`) it fails on `a01`, `a04` and
`a12`. Tests: `fact_oracle.rs` `a_summary_with_no_slot_with_fails_the_with_check`,
`the_probes_of_the_with_of_slot_tasks_pass_the_fact_oracle`.

**As built (R0k-b2): the closure of a copy region.** A copy region replaces a run of a
function value by the body of one closure (6.1), so its facts hold only for a run of that
closure. At the entry of each region (`PushHenv`) the oracle checks that the closure value
runs the code of the closure of the region; else the run fails with "fact oracle (copy)".
A copy of stage R0k-a2 in the body of the maker (no region) is not checked: its value is
the closure that the body makes. Test: `fact_oracle.rs`
`a_copy_region_that_names_another_closure_fails_the_fact_oracle` (the mutation
`RunOptions::wrong_closure_in_copies`: each region names another closure). From plan stage
R0z Z3 a region can name more closures (`CopyRegion::also`, copies of one closure with the
same code): the value must run the code of one of them; the mutation clears that list.

**As built (F19.3): the task check (ORACLE-GAP of the review of group E).** The oracle
records each task that a frame starts at a node with one `spawned_at(T, _)` as a task of
`T` of the run of the frame (a handled body and a scope body run in the run of their
site), and for each task of the run the tasks that it knows are done (a join, the end
of a scope or of a `fork`, an unwinding that waits for a child, and what its parent
knew at the spawn). When a frame leaves a node `n` of its own body on any edge, each
task of `T` of its run with `joined_at(T, n)` must be known done: "fact oracle (task
end)". The oracle follows the frames of scope bodies for this check only (`LIGHT`):
the other checks do not run there, as before. The task check failed on each E-1 hole of
the review (D0, D1, D2, D4, D9, L04 to L07, L09, L16, L17) and on the probes
`fixes/e1/*_b.wf` before the fix, and on no clean twin.

**As built (F19.4): the task start check (R2-5 of the second review of group E).** A
task of the run also belongs to the run of each frame below the frame of the spawn
whose nodes start it (a call that runs a closure that spawns, or a callee that runs a
value as a task). When a clause of a local handler runs, the frames of the component of
the handled body wait at their nodes; for each task of such a run that can still run (no
join ordered its end before), the innermost frame that has it must have the task active
(`active` of the spec over its facts) at the node that runs the clause, or at its
current nodes for a frame that does not run it: "fact oracle (task start)". The frames
of scope bodies count for this check. It failed on R04, R05, R07 and R08 of the review
and on the probes `fixes/e1/r1_*_b.wf` with the facts of follow-up F19.3, and on no
clean twin.

**As built (F19.5): the task start check for the tasks of a callee (R3-6 of the third
review of group E).** The check of F19.4 looked only at the frames of the component of
the handled body. Now the frames above them (the callees, other components) count too:
if a task of the run of such a frame can still run when the clause runs, the innermost
frame of the component of the handler must wait at a call with a `WaitTask` of the
handler (`Emitted::wait_tasks`, 6.4; its task must have `spawned_at`) at the node that
runs the clause: "fact oracle
(task start) ... the call has no task that stands for it". A `WaitTask` that stands for
a task `T` of the component also passes the check of F19.4 for `T`. The tasks of a
`WaitTask` are no tasks of a run. With the facts of follow-up F19.4 the check failed on
R3-1 (`P15`) and R3-2 (`P19`) of the review and on each bad probe
`fixes/f195/w*_b.wf`; with the facts of F19.5 it fails on no program of the review sets
and of tier 1.

The fact oracle and the summary oracle run with `weft run --fact-oracle` on each accepted
program of the gate. A failure is a defect of the fact generator with a concrete program
and a concrete step, found before a review finds it.

---

## 9. Proof alignment

Today the B6 link proves "exec core to model", and the facts of sema are hypotheses
(`proofs/link/README.md`). With the IR, the hypotheses become statements about the
builder and the fact generator, and some of them can become lemmas. None of this blocks
the migration: the proof work is plan track P, after the removal stages.

### 9.1 B1 (`proofs/borrowing/src/cfg.rs`, `model.rs`)

**Embedding.** Each fact node of a component is one B1 `Node`; its successors are the
`cfg_edge` successors.

| IR | B1 instruction |
| --- | --- |
| `r = &x` | `Borrow { dst: r, x }` |
| `r = &x.p`, `p` with steps into child groups (`&v[i]`, `&x.f[i]`) | `BorrowPath { dst: r, x, path }` (track P, fields) |
| `r = &(*s).f[i]` (an unstable step below `*s`) | `Child { dst: r, src: s, label }` |
| `r = &(*s).f`, `r = &*s` (inline steps only) | `Copy { dst: r, src: s }` |
| `r = copy s` (a reference) | `Copy { dst: r, src: s }` |
| a read or write of a scalar through `r` | `Read { src: r, field }`, `Write { src: r, field, val }` |
| `Call` `Main` | `Call { args: [(var, is_mut)], ret: None }`; `is_mut` from the `muts` part |
| `Call` `Main` with a result | `Call { args, ret: Some(Ret { dst: hid(n), arg, up, path }) }` (mirror `CallRet`): the result goes to a hidden variable of the node |
| `Call` `Ret` | `Copy { dst, src: hid(call) }` (mirror `Ret`); the group of `dst` is the group of `arg` plus `path` |
| a closure aggregate | `MkClosure { clo, caps }` with its `ByRef` fields |
| `Call` of a closure value, `Perform`, `Resume` | `Invoke { clo, args, ret, once }` (`perform` and `resume` of `model.rs`) |
| `Live` with a value, `Dead`, a move of an owner, `moved_part` | not in B1: the extension B1+ below |
| `Copy` (re-entry) | not in B1: left out of the link (a shared gap) |

The two-node call: B1 binds `ret` at the `Call` node, but the facts bind at `Ret`. So the
call node binds a hidden variable `hid(n)` and the return node copies it into the
destination (gap 2 as built). B1 resolves the result from an anchor `up` steps above the
argument, and `ret_ok` needs only the anchor group to survive, so the `in` form (ADR 0005)
is covered. A call node invalidates and binds its hidden variable, so the link uses the
fixpoint `lfp_e` (gen masked by the bindings) and `thm_w0301_no_ub_e`.

**B1+.** B1 has a fixed set of locals and no frees. The IR needs `Alloc { x }` (a `Live`
followed by a value; a local of a loop body starts again), `Free { x }` (a `Dead`, a move
of an owner) and `FreeSub { x, path }` (a `moved_part`). `Free` removes the tree of `x`,
and the checker kills each reference whose group has root `x`. The proof shape is the one
of `lemma_preserve` for a mutable call argument. B1+ also needs a lemma that the sets of
locals agree at a join (`sub_state` checks `a.locals == b.locals`); V4 to V6 give it, and
the link states it as a lemma of the verifier rules.

As built (track P stage P5, part 1): `Alloc { x }` and `Free { x }` are in
`model.rs`. `FreeSub` is not: a `moved_part` stays out of the fragment. `Free` is the
effect of a callee that gets the root of `x` as a mutable argument, then the root goes
away, so the proof reuses the frame lemma of a call.

As built (P5 part 2): the join lemma is a check, not a lemma of V4 to V6. The mirror
gives the locals at each node (`EmbedBody::live`), and `ir_embed::live_ok` checks that
each edge gives the locals after the instruction. `dataflow_link::thm_w0301_no_ub_l` is
L2 with `Alloc` and `Free` under this annotation. Part 3: the glue maps `Live` and
`Dead` to `Alloc` and `Free`; the re-entry edge of a `multi` resume makes the locals of a
join differ, so those bodies stay out.

As built (track P, fields): a group is the root and one label for each step into a
child group (an unstable `Elem` or `Deref`); a field, an element of an array and a
variant payload are inline and add no label. `proofs/borrowing/src/erase.rs` proves the
B1 CFG theorem for B3 places with the inline steps erased (`layout_cfg_no_uaf`, use
after free only; type confusion stays with B3).

**Kept cells.** A `Kept` capture is outside the reference fragment: V13 says that no
reference points into it, so its lifetime past the variable cannot make a dangling
reference. B1 does not need to model it.

### 9.2 B2 (closures)

B2 (`lemma_perform_is_call`) proves that an invoke is a call with the captured references
as extra arguments. The IR fragment with closures fits B1 with `Invoke` if the summary of
the closure body is inside the `is_mut` flags of its captured references (the summary
hypothesis). But B1 forbids copying, storing or passing closure values
(`proofs/borrowing/README.md`), and in the IR a closure aggregate is an ordinary value. So
L2-clo needs a B1 extension first: closure values as call arguments (a shared gap, ADR 0012).

As built (track P stage P8): B2+ adds `CopyClo` (a copy of a closure value) and
`CallClo { args, clos, ret }` (a call that gets closure values: the argument list is
`args`, then the captured pointers of each closure value) to `model.rs`, with
preservation, no UB and progress (`lemma_args_ok_clos`, `lemma_clos_live`) and B4.
`proofs/link/src/clo_link.rs` is L2-clo (`thm_w0301_no_ub_c`): the checker runs W0301
for each closure value too (gen: a captured group is invalidated; kill: `MkClosure`,
`CopyClo`; uses: `Invoke`, `CallClo`, `CopyClo`), and an `Invoke` and a `CallClo` are
calls with the captured groups. The mirror check has `MkClosure`, `CopyClo`, `Invoke`
and `CallClo` and the kind of each variable (`EmbedBody::clos`), and
`thm_ir_w0301_no_ub` uses L2-clo. An `Invoke` of the fragment is not one-shot, and an
`Invoke` and a `CallClo` have no result (the two-node call). After the merge with gap 2,
the `gen` of a reference in L2-clo is masked by its bindings (as `lfp_e`), so
`thm_ir_w0301_no_ub` with L2-clo also covers a `CallRet` and its `Ret` node. A closure value stays
second-class: it is not stored in the heap, not captured by another closure value and
not returned.

With multi-place references (P4 part 3, third step), each variable of the mirror has a
set of possible groups, and `thm_ir_w0301_no_ub` uses L2-multi (`multi_link.rs`), which
is L2-clo with group sets on B1m. The start state must give each reference parameter
one of its groups (`sel(ss0, embed_ms0(b))`).

### 9.3 B3 (`layout.rs`)

The projections are the steps of B3: `Field` is `Field(f)`; `Variant` after a `Switch` is
the B3 `Variant` instruction; `Index`, `Elems` and `Deref(Box)` are `Kid(label)`;
`Deref(Rc)` is a `Kid` of a group root; `Split` places make L1 (`thm_split_sound`) apply to
α with no change. B3 programs are straight-line; B3 needs the CFG lift of B1.

### 9.4 B4 (`tasks.rs`) and B4+ (`tasks_cfg.rs`)

B4 runs two straight-line programs at the same time and checks a stronger rule than W0405
(held groups, not accesses). B4+ (`proofs/borrowing/src/tasks_cfg.rs`) closes most of this
gap. `task_soundness` proves the access rule `separated_acc` for two tasks on CFGs that
`cfg_check` accepts. `task_soundness_spawn` lifts it to a parent CFG that starts a child task
at its spawn nodes and waits for it at its join nodes, with `active` any set closed under the
rules of `spec/weft.dl`, and the spawn as a mutation of the child writes (`spawn_kill`).
`rules.rs::tasks` calls the verified `task_conflict::task_conflicts` (`active` as a
`propagate` fixpoint, then the conflicts), and `proofs/link/src/tasks_link.rs` proves that a
result with no conflict gives the model rule `w0405` (`thm_w0405_no_race`).

Open: the facts are hypotheses (`tfacts_ok`: `reads_at`, `mutates_at`, `task_reads` and
`task_writes` cover the model accesses); the wildcard rules of `Ctx::overlaps`
(`ov_sound` is proved only for the core comparison); `spawn_kill` is not linked to the
W0301 facts; the model has one instance of a task, and no `Free` and no `lends_mut`; the cut
of an IR body into the parent CFG and the child CFG is not built.

### 9.5 The effects model (`proofs/effects/src/model.rs`)

| IR | Effects model |
| --- | --- |
| a body | a `Block` |
| the capability operands of a body: `Row(E)` for each `E` of its inferred row (in a fixed order), then the `Cap` local of a handled body | `Sig::caps` |
| the capabilities in the abstract value of `_0` that are parameters | `Sig::rets` |
| the continuation of a clause and its mode | `Sig::kmode` |
| a new value of a linear local (`Assign`, `Ret`) | `Acquire { slot, on_abort }` |
| `Consume`, a move of a linear value into a call | `Consume { slot }`; a move into a call is a `moves` entry of the `Call` (change 2) |
| `Call` with `CapArgs::Lexical(env)` | `Call { block, caps, moves }`; `caps[j]` is the index of the capability that `env` gives for the `j`-th effect of the callee row; `moves[j]` is the slot of the `j`-th linear argument |
| `Handle` | `Handle { eff, clauses, body }` |
| `Perform` with `Local` or `Row` | `Perform { cap: index, op }` |
| `Resume` | `Resume` |
| `Return` | `Return` |
| `UnwindValue(_, OnAbort)`, `UnwindKont`, `UnwindExit` | `step_unwind_abort`, `step_unwind_drop`, `step_unwind_pop` |

Changes of the model:

1. **The unwind order in a frame (N6).** `max_slot` takes the largest resource id (a
   dynamic order). The IR takes the highest slot (a static order that a chain can state).
   Change `max_slot` to compare slot numbers. The embedding numbers the slots of a frame
   in the order of the chain, from the top: `_0` gets the highest number, each temporary
   the next numbers in the order of its `LocalId` (temporaries are made in program order,
   so a higher id is a newer one), then the user locals by `LocalId`, and the parameters
   the lowest numbers. This numbering is fixed for the body, so it is a static order.
   The change touches `inv_b` (`own.rs`,
   `own_steps.rs`), L3 (`unwind_linked` in `proofs/link/src/lifecycle_link.rs`), the
   examples, and the mutation tables of `proofs/effects` and `proofs/link`.
   As built (track P stage P6): `max_slot(m, sl)` holds when `sl` is the highest key of
   `m`. No proof of `inv_b` used the old order; `progress` finds the highest slot.
2. **Moves of linear values into calls.** `Call` passes no slots. The extension
   `Call { block, caps, moves: Seq<Slot> }` moves each slot into the callee frame. `inv_b`
   holds with the move (one owner).
   As built (track P stage P6): `Sig::lins` gives the `on abort` flag of each linear
   parameter; slot `moves[j]` of the caller becomes slot `j` of the callee. The checker
   needs distinct moved slots, each live with the flag of its parameter, and removes
   them from `lin`. A handle body and a clause have no linear parameters. A move of an
   empty slot is `err_use_moved`. `lemma_b_split` proves that each resource keeps one
   owner.
3. **The CFG lift.** Blocks are straight-line. The checker state `SS` needs a join: `env`
   equal on each edge (it is static), `lin` equal on each edge (W0601 rejects a
   difference), `k` the conjunction (a `once` continuation that one path resumed is not
   usable after the join). The lift is the B1 argument (`lemma_inv_sub`).
   As built (track P stage P7, part 1): `Instr::Goto { targets }` gives a block a CFG.
   The checker states are an annotation (`ann_ok`): `entry` at pc 0, `post` (equal)
   after an instruction other than `Goto`, and `flows` on each edge of a `Goto`. The
   conjunction alone is not sound for the multi rule: after a join, a `once`
   continuation that one path did not resume is fresh on that path, and a `multi`
   operation then copies it. So `SS` has a fourth field `kmay` (the disjunction), and
   the multi rule uses it.

What does not change: the order of a clause frame and its fresh continuation. The IR
takes the order of the model (`UnwindKont` first, `step_unwind_drop` before
`step_unwind_abort`), and the interpreter changes to it when it runs landing pads
(plan stage I6). The machine design changed the model here; the proofs judge preferred
to keep the verified model and change the interpreter, because no user code depends on
this order.

### 9.6 Reference versions and the verified kernel (after the migration)

- **Versions** (MIR D8): one fact variable for each definition of a move path that can
  hold a reference. A use of a local uses the versions that reach it. A later definition
  makes an old version *unbound* from there (`unb` in the link), not rebound: the
  `rebound_at` of an old version at a new definition is the link's "unbound". Versions
  give the static group of one rvalue for each variable, which is the shape that
  `facts_ok` and `instr_groups_ok` need, and a flow-sensitive `points_into` with no spec
  change (OL-NR-flow, OL-R2b-holds, V069, R3RT10). They must keep the `Copy` rule of 6.5:
  a re-entry rebinds a version only if all its places are in the copied frames (J4; the
  MIR `Recopy` broke it).
  As built (track P stage P1, part 1): only a whole `&T` `User` local that is not
  linear, `once` or `uniq`, that no closure captures and that has no cell gets versions.
  A use uses the versions that reach it on the CFG; if none reaches it, all versions
  count. More than 8 versions of one local fold into one. Each version has the owner
  row of the local (`owner(root(l), V)`): the fact generator makes the owner rows of the
  locals before `Holders::finish`, which gives them to each version (before the fix,
  only the first version had one). The checker gives the same verdicts: the first
  version gets each `moved_at`, `scope_end` and `unwound_at` of the local, so
  `frees_at` does not change, and a `&T` local is not `immovable`, so
  `live_across_multi` does not change. The J3 variant
  `resume; u.clear(); &u[0]` stays a false positive: the `handle post` node has the
  effects of the clause with no order.
  As built (weak definitions of lists, corpus program 534): a whole `Vec` `User` local
  with the same conditions gets versions too. Before, the one variable of a list pointed
  into each stored place from its start, so `l.push(f())` was W0301 when the call of `f`
  can change a place of a caller, and `v.push(3); l.push(&v[0]); print(l[0])` was W0301
  too. Now the first store into a list that holds no reference (each new value of the
  list holds none) gets a version of its own (`Holders::first_stores`, `split_weak`): a
  copy of the stored reference at the store node. The node uses that reference, so an
  invalid one is an error there, and the version binds there. The later stores add their
  places to the version (a weak update). The old versions (with no place) end at the
  store. The borrowing mirror states the version as a `Copy` of the stored reference at
  the store node (`embed`, `first_binds`): the list holds no reference before the store,
  so after it the list holds a copy of the stored reference, and B1m invalidates the
  version at a change of any of its groups, so the places of the later stores count
  too. A list gets the version only where this is exact and where it changes a verdict:
  the store is the one store that a new value reaches first, no loop comes back to it,
  each edge into the nodes that it reaches comes from the store or from one of these
  nodes, each use of the list is at a node that a value reaches, the node before the
  store is the call that uses the stored reference (one reference with the stored
  places), and a node before the store can invalidate a stored place. Else the list
  keeps one variable, with the facts of before. Not closed (W0301 stays, the "Limit"
  cases of 534): a second store after a change of its referent, a store on one branch, a
  store in a loop, a store into an element, some stores of a callee, two new values of a
  list, `clear` (a change, not a new value), a list that a closure captures.
- **The verified kernel** (MIR 7.5): the templates of the reference fragment (`Borrow`,
  `Child`, `Copy`, `Read`, `Write`, `Call`, `MkClosure`, `Invoke`, `Alloc`, `Free`) move
  into `crates/weft-verified/src/factgen.rs`. The fact generator calls them; the link
  includes them with `#[path]`, and `cargo xtask check-copies` lists them. Then L2-IR is a theorem
  about the code that runs, as the link rule asks. `factgen/kernel.rs` keeps these
  templates as pure functions with a narrow interface from the start, so the move is
  mechanical.

### 9.7 The link, step by step

| Step | Statement | Hypothesis that it removes |
| --- | --- | --- |
| L0 | `ir_wf(body)`: a Verus spec of V1 to V7 and V12. The link can include only Verus code (`cargo xtask check-copies` lists files of `crates/weft-verified` and of the models). So the rules V1 to V7 and V12 move into `crates/weft-verified/src/ir_wf.rs` as exec Verus code over a small mirror of the body (blocks, successors, `Live`, `Dead`, uses), with the proof `ir_wf_check(body) == true ==> ir_wf(body)`; `weft_ir::verify` calls it, and the link includes it with `#[path]` (plan stage P3) | none; the base |
| L2-IR | for a body with `ir_wf`, the facts of the kernel for the B1 relations (`cfg_edge`, `rebound_at`, `uses`, `points_into` from `Ref`, `Copy` and the two-node call, the call rule of `invalidated_at`) are the link facts of `embed(body)` | `facts_ok` (with versions: the static-group part too), `bound_before_use` (from V4), `no_gen_kill` (from the phases) |
| L2-free | the same with B1+ for `frees_at`, with the join lemma | "the link definition has only the call rule" |
| L2-clo | the same with `MkClosure` and `Invoke`, after the B1 extension for closure values as arguments | "no closures in the link" |
| L4 | `ir_wf` and acceptance of W0601, W0602, W0501 and W0503 on the facts imply `check(embed_eff(program))` for the fragment with no tasks | the effects facts of sema (D4, D5, E1, G1) |
| (stays) | each summary contains the effects of its body; the analysis gives sound abstract values | A3, C1: tested by the oracles of 8.5, not proved |

### 9.8 Shared gaps (ADR 0012 records them)

1. B1 binds `ret` at the call; the IR binds at `Ret`. The two-node embedding of 9.1
   closes it.
2. B1 forbids copying, storing or passing closure values, so L2-clo needs a B1 extension.
   Closed for copies and call arguments (track P stage P8, B2+); a stored, captured or
   returned closure value stays out.
3. Re-entry (`Copy`) nodes have no B1 instruction; the link leaves them out, or B1 needs a
   frame copy step. E5 covers the linear part only.
4. A `Deref` of a local that two versions reach still gives two places at a join: B1 needs
   its multi-place extension, or the IR needs a phi with one group for each edge.
5. B1 plus `Free` needs the join lemma of the sets of locals (V4 to V6 give it).
6. Summary soundness. Gap 4 is proved in the model (`modular_soundness`,
   `proofs/borrowing/src/modular.rs`); gap 3 is a verified check of the
   code that runs (`weft_verified::summary_check`, called after the fixpoint
   of the summaries), joined to the model by `thm_summary_callee_effect`
   (`proofs/link/src/summary_link.rs`). The hypotheses `targets_in_rows` and
   `sum_flags` and the summaries of closure bodies stay tested.
7. The link includes only Verus code: the verifier rules of L0 move into
   `crates/weft-verified` first (9.7, plan stage P3).

---

## 10. Verdicts: what the IR removes and what stays

The counts use the 180 unsound findings and 53 false positives of `docs/plan/core-ir-inputs/root_causes.md`
(data: `SCRATCH/ir/work/findings.py`), with the verdicts of the machine design
(`docs/plan/core-ir-inputs/design_machine.md` section 5) corrected by the judge reports and by the grafts of this
document. The claims test of the gate (`tests/gate/claims.toml`, plan stage G7) holds a
repro for each verdict "construction" or "one rule" that has one, and each such repro must
be rejected (unsound) or accepted (false positive) by the new pipeline when its construct
group is on. A failure changes the code or the verdict.

### 10.1 By class

| Class | Verdict | Mechanism |
| --- | --- | --- |
| TEMP (9 U) | construction | temporaries are locals with `Live` and `Dead`; the frame end; values bind where they exist |
| TAIL (4 U, 1 FP) | construction | `into(e, dest)`; a discarded value gets a temporary and its `Dead` |
| DROP (8 U, 1 FP) | construction | `Dead` always drops; `UnwindValue` with the `on abort` summary |
| ORDER, ACCESS, DEREF (11 U, 1 FP) | construction | operands at one statement; `ptr` reads; `Deref` as a projection |
| CALLS (8 U, 3 FP) | construction | one `Call`, `Perform` and `Resume` template; `call_arg` of each reachable place |
| ENV (15 U, 5 FP) | construction | the closure aggregate; rule CAPTURE; cell roots; upvar locals; V13 (V125 and J5 now closed). The false positive F3-11 needs the `rebinds` part of the summary (6.7), so it is "one rule" |
| INNER (9 U, 3 FP) | construction | one body for each frame; splices and summaries |
| SUSP (5 U, 5 FP) | construction | `unwind` edges; cleanup copies for each destination; `spared_at` from the CFG |
| LOOP (3 U, 1 FP) | construction | back edges and one fixpoint with widening |
| VAL, POST, TYPES (7 U, 5 FP) | construction | one transfer for each right side; facts are a pure function; the builder runs after `typeck` |
| TWO (4 U) | construction | the interpreter runs the IR (stages I1 to I6) |
| MULTI (2 U) | construction | re-entry edges for local handlers and handlers of a caller; one-place instances off on cycles. The false positive OL-NR-multi stays: the re-run is path-insensitive, a precision choice of the spec |
| PART (V062, Q3-1: 2 U) | construction | `Uninit` from the full type |
| FNVAL (22 U, 2 FP) | one rule | set-valued closure analysis with heap slots; `ret` with closures in interface terms |
| SUM (13 U, 3 FP) | one rule | one summary procedure; parts as projections; `RELS` |
| STORE (8 of 9 U) | one rule | caller and callee frame roots; the `stores` check on every body |
| GEN (7 U, 1 FP) | one rule | `drops` and `holds` as queries; a summary with type arguments where an item value is made |
| STATE (3 U, 6 of 8 FP) | one rule | flow-sensitive state of the analysis; the must-set of task holders; `uniq` of a variable as the meet of its values |
| CAP (11 U, 2 FP) | one rule | capabilities and continuations as values with roots; the W0313 escape check over those roots; W0314 over the `tasks` part |
| PART (R3RT1: 1 U; V023: 1 FP), STORE (OL-R2b-prec: 1 U) | stays | a spec rule for each move path (R3RT1 has the R3a rule `rest_linear`, which the IR emits, so it stays closed); `rc` object identity |
| SPEC (13 U, 3 FP), TYPE (12 U, 4 FP), INF (1 U, 1 FP), NAMES (1 U, 2 FP) | stays | spec rules, type rules, inference bounds and names: causes outside the lowering |

Totals (primary cause; the counts of the machine design, which the judges checked): 87
unsound findings (48%) by construction, 64 (36%) by one rule, 29 (16%) stay. The grafts
close gaps inside these verdicts (V125 and F5 are now true by construction; H7 to H9 of
the soundness judge are closed); they move no unsound finding between the verdicts. For
false positives: 24, 15 and 14 (F3-11 moves from "construction" to "one rule": it needs
the must part `rebinds`). The STATE false positives OL-R2b-holds and OL-NR-flow go with
reference versions (after the migration).

### 10.2 New findings and how each closes

All are open at `b25faf0` (the judges re-ran them). Each goes into the curated gate set
(`tests/gate/probes/ir/`) and the claims file.

| Id | Probe (`SCRATCH/ir/...`) | Shape | Mechanism |
| --- | --- | --- | --- |
| M1 | `work/machine/m1_post_resume.wf`, `work/mir/postres.wf` | clause code after `resume` changes a place that the value of the handled body points into | `Exit` then `Post`; the resume result in the clause (6.10) |
| M2 | `work/machine/m6b_resume_result_ref.wf` | the result of `resume` does not point where the value of the handled body points | `ret` of the continuation summary |
| M3 | `work/machine/m8_abort_value_into_body.wf` | a clause with no resume returns a reference into a local of the handled body | `AbortValue` before the cleanup copy |
| M4 | `work/machine/m10_abort_value_callee_local.wf` | the same with a local of a callee that performs | the callee frame root, ended at `FrameEnd(d)` |
| J1 | `judge_sound/j1_post_resume_keep.wf` | a clause changes a place after `resume`; the body kept a reference in a site local | the `Post` node |
| J2 | `judge_sound/j2_post_resume_closure.wf` | the same with a resume through a closure | resume points include run nodes whose summary resumes |
| J3 | `judge_sound/j3_resuming_clause_value.wf` | a resuming clause returns another reference | `Exit` binds the union of `_0` and the clause values |
| J4 | `judge_sound/j4_multi_outer_ref.wf` | a `multi` re-run with a reference into a site place | the `Copy` rule (rejected today; must stay rejected) |
| J5, J5d | `judge_sound/j5_kept_borrow.wf`, `j5d_maker_borrow.wf` | a closure borrows a captured plain value after its scope | rule CAPTURE and V13 |
| J6 | `judge_sound/j6_resume_temp_keep.wf` | a resume value into a clause temporary, kept by the body | the clause frame root `K(h)` (R3a rejects it; must stay rejected) |
| map N1, N2 | `work/map/opres.wf`, `work/map/fnres2.wf` | the result of code of a caller has no places | the caller frame root |
| sem N1 to N3 | `probes/p2_late_operand_ref.wf`, `p9_print_late.wf`, `p10_index_late.wf` | a place operand is read later than the facts say | choice A |
| sem N4 | `probes/p25_assert_abort.wf`, `p27_assert_callee.wf` | `assert` aborts with no abort edge | the `Assert` terminator with `unwind`; the `aborts` part |

Controls that must stay accepted: `judge_sound/j5b_kept_write.wf` (a closure writes a
kept integer and leaves its scope), `judge_sound/j5c_kept_borrow_task.wf` (W0405 today; must
stay rejected), `work/judge/p/d5_count.wf` (a returned counter closure),
`work/machine/m6_resume_result_body_local.wf` and `m9_resume_twice_tail.wf` (correct
programs).

### 10.3 What stays

- **Spec and fact model:** part moves for each move path (V023, R3RT1, F3-5 has the R3a
  rule); a flow-sensitive `points_into` until reference versions land.
- **Types and signatures:** `props.rs`, `!Move`, exhaustiveness, the `on abort` parameter
  types (F3-4), `Task<T>` with a linear `T` (F3-6, I3-1), prelude signatures (RR8, OL-3b).
- **Inference bounds and names** (INF, NAMES).
- **`rc` object identity** (OL-R2b-prec): a language decision (ADR 0011).
- **Interpreter defects** other than the unwind order: the scheduler and oracle gaps of
  class I (I3-3, F3-8, ...). Landing pads close the closure-cell part of I3-2.

### 10.4 Trace of the round 2 and round 3 blockers

Each blocker of the reports of rounds 2 and 3, and each item that `SCRATCH/r3/issues.md`
gives to the IR (site `ir`), has a row. The repro paths are relative to `SCRATCH`; stage
G2 copies them to `tests/gate/probes/<same path>`. "Claim" is the stage that turns the
claim of the row on (plan §2.5); the claim must hold from that stage on. A row with
verdict "stays" is a claim that the IR pipeline keeps the result of today (the repro
stays rejected, or the rule stays where it is). Groups: A first-order, B loops, C
closures and function values, D handlers, E tasks, F generics. A spawn takes a closure, so
a repro of group E uses group C too; the claims file holds the set of groups that
`irbuild/scope.rs` computes for each repro (plan §2.5).

**Round 2 blockers** (`r2/*.md`; all closed in the old pipeline by stages R2a to R2e):

| Id | Class | Verdict | Mechanism | Repro | Group | Claim |
| --- | --- | --- | --- | --- | --- | --- |
| FD1 (= QA2) | DROP | construction | `UnwindValue(_, OnAbort(f))` applies the summary of `f` with `CapArgs::Root` (5.28, 6.4) | `r2/fidelity/repro/FD1_onabort_*.wf`, `r2/quality/repro/QA2_on_abort_effects.wf` | A | F7 |
| FD2 | interpreter | none (class I) | the engine differential and the interpreter tests | `r2/fidelity/repro/FD2_multi_nested_drop.wf` | D | I5 |
| FD3 | STORE | one rule | the `stores` part and the W0204 store check (6.7, 6.9) | `r2/fidelity/repro/FD3_rc_backchannel.wf` | C | F13 |
| IP1 | SPEC | stays | W0504 in `typeck`; the runtime raises a failure past a clause | `r2/interp/repro/ip_fail_resume_*.wf` | D, E | F19 |
| IP3 | SPEC | stays | the pinning rules; `spawns_in` and `opaque` from the `tasks` part (6.4) | `r2/interp/repro/ip_steal_shares_rc.wf` | E | F19 |
| IP6 | TWO | construction | `Fork` gives a tuple, also of units; the interpreter runs the IR | `r2/interp/repro/ip_fork_unit.wf`, `ip_fork_generic_unit.wf` | E, F | F20 |
| OR1 | FNVAL | one rule | `ret` with the environment in interface terms; σ maps `Param(i)` onto the argument (6.7) | `r2/oracle/repro/OR1_returned_closure.wf` | C | F12 |
| OR2 | ENV | construction | the `ByMove` operand of the closure aggregate; the interpreter reads it from the IR (5.1.7, 8.1) | `r2/oracle/repro/OR2_closure_move_timing.wf` | C | F11 |
| OR3 | SUM | one rule | `runs` = `Many`: a second `apply` at `Ret` (6.7) | `r2/oracle/repro/OR3_repeated_callback.wf` | C | F12 |
| OR5 | SPEC | stays | the R2d rule: `lends_mut` of the task writes at `Join` `Ret` and at `ScopeWait`; `Bounds` reads (6.4) | `r2/oracle/repro/OR5_borrow_during_task.wf` | E | F18 |
| OR6 | TWO | construction | a place statement is a `Mention` (5.4) | `r2/oracle/repro/OR6_expr_statement_move.wf` | A | F8 |
| OR7 | SUM | one rule | `runs` as a task: `spawned_at` at `Main`, `joined_at` at `Ret` (6.7) | `r2/oracle/repro/OR7_tasks_of_fn_params.wf` | C, E | F19 |
| OR8 | ACCESS | construction | an operand reads the root of a source local; an overwrite writes it (6.4) | `r2/oracle/repro/OR8_task_whole_local.wf` | E | F18 |
| OR9 | CAP | one rule | W0314 over continuations (6.9) | `r2/oracle/repro/OR9_resume_in_task.wf` | D, E | F19 |
| QA1 (= RR1) | LOOP | construction | see RR1 | `r2/quality/repro/QA1_loop_pass_cap.wf` | B | F10 |
| QA3 | TYPE | stays | `typeck`: the order of `in` places in a signature | `r2/quality/repro/QA3_param_place_order.wf` | A | F8 |
| RR1 | LOOP | construction | back edges, one fixpoint, widening (6.6) | `r2/redteam/repro/RR1_loop_chain.wf` | B | F10 |
| RR2 | FNVAL | one rule | sets of function values (6.6) | `r2/redteam/repro/RR2_one_summary.wf` | C | F12 |
| RR3 | CAP | one rule | the continuation root ends at the clause end; W0313 (6.3, 6.9) | `r2/redteam/repro/RR3_continuation_escape.wf` | C, D | F17 |
| RR4 | ENV | construction | the `ScopeCap` root; a capture points into it; it ends at the scope end (6.3, 6.4) | `r2/redteam/repro/RR4_scope_escape.wf` | C, E | F19 |
| RR5 | INNER | construction | the `frees` of the continuation summary at `Resume` (6.7) | `r2/redteam/repro/RR5_resume_free.wf` | D | F16 |
| RR6 | FNVAL | one rule | the result of a perform is the `resume` values of the clauses (6.6) | `r2/redteam/repro/RR6_resume_fn_value.wf` | C, D | F17 |
| RR7 | ENV | construction | σ maps a `ByRef` capture to the current value of the variable (6.7) | `r2/redteam/repro/RR7_late_capture.wf` | C | F11 |
| RR8 | TYPE | stays | the prelude signature of `Vec.clear` (`from_signature`, 6.7) | `r2/redteam/repro/RR8_vec_clear.wf` | A | F8 |
| RR9 | GEN | one rule | the summary of an item value with its type arguments (5.20, 5.35) | `r2/redteam/repro/RR9_generic_item_drops.wf` | C, F | F20 |
| RR10 | TWO | construction | the argument order of the THIR; the interpreter runs the IR (5.18, 8.1) | `r2/redteam/repro/RR10_named_args.wf` | A | F8 |

**Round 3 blockers** (`r3/*.md`):

| Id | Class | Verdict | Mechanism | Repro | Group | Claim |
| --- | --- | --- | --- | --- | --- | --- |
| F3-1 | DROP | construction | the `on abort` summary at `UnwindValue`; W0118 as a query (6.4, 6.9) | `r3/fidelity/repro/F3-1_on_abort_ref_in_value*.wf` | A | F7 |
| F3-2 | STORE | one rule | the callee frame root `F(n)` (6.3, 6.10) | `r3/fidelity/repro/F3-2_*.wf` | C, D | F15 |
| F3-3 | DROP | construction | W0118: the `drops` query of the `on abort` function (6.9) | `r3/fidelity/repro/F3-3_generic_on_abort_*.wf` | F | F20 |
| F3-4 | TYPE | stays | `typeck`: the `on abort` parameter with its type arguments | `r3/fidelity/repro/F3-4_on_abort_type_args*.wf` | F | F20 |
| F3-5 | SPEC | stays | the R3a spec rule; the IR emits `moved_part` (6.4) | `r3/fidelity/repro/F3-5_ref_above_moved_part*.wf` | A | F8 |
| F3-6 (I3-1) | TYPE | stays | the type rule for `Task<T>` with a linear `T`; `TaskResult` locals (5.29) | `r3/fidelity/repro/F3-6_*.wf`, `r3/interp/repro/i3_1_*.wf` | E | F18 |
| F3-7 | TEMP | construction | `_0` in the chain of `ScopeWait` (5.1.6) | `r3/fidelity/repro/F3-7_scope_value_across_end.wf` | E | F18 |
| F3-8 | SPEC | stays | a cancelled task drops its by-move linear capture: a rule of the spec and the interpreter | `r3/fidelity/repro/F3-8_*.wf` | C, E | F19 |
| O3-1 | TAIL | construction | `into` of the tail of a scope body; `Exit` (5.11, 5.29) | `r3/oracle/repro/O3-1_scope_tail_move.wf`, `r3/triage/O3-1b_scope_tail_move_value_task.wf` | E | F18 |
| O3-2 | TEMP | construction | the frame end; `Exit` uses `_0` (5.1.4, 6.10) | `r3/oracle/repro/O3-2_handled_body_temporary.wf` | D | F14 |
| O3-3 | TEMP | construction | the clause frame root `K(h)` (6.3) | `r3/oracle/repro/O3-3_clause_temporary.wf` | D | F15 |
| O3-4 | DROP | construction | the `TaskResult` local of a spawn statement (5.1.3, 5.29) | `r3/oracle/repro/O3-4_task_result_linear_leak.wf` | E | F18 |
| O3-5 | FNVAL | one rule | a heap slot of the field; the task applies the summary of each value in it (6.6, 6.7) | `r3/oracle/repro/O3-5_task_runs_field_closure.wf` | C, E | F19 |
| O3-6 | DEREF | construction | `Deref(Rc)` names the handle; `ptr` reads (5.8, 6.4) | `r3/oracle/repro/O3-6_task_rc_handle_move.wf` | C, E | F19 |
| O3-14 | TAIL | construction | the re-entry edge; the tail move of an upvar local is on the cycle (5.25, 6.5) | `r3/oracle/repro/O3-14_multi_tail_place.wf` | D | F16 |
| Q3-1 | PART | construction | `Uninit` from the full type (5.17) | `r3/quality/repro/Q3_unset_place_field_*.wf` | F | F20 |
| R3RT1 | PART | stays | the R3a spec rule `rest_linear`; the IR emits it (6.3) | `r3/redteam/repro/R3RT1_partial_linear_move.wf` | A | F8 |
| R3RT2 | DEREF | construction | a by-value binding of a reference payload copies the reference (5.13) | `r3/redteam/repro/R3RT2_match_through_ref.wf` | A | F8 |
| R3RT3 | CALLS | construction | `call_arg` of each place that an argument reaches (6.4) | `r3/redteam/repro/R3RT3_held_refs_at_call.wf` | A | F8 |
| R3RT4 | INNER | construction | resume points include run nodes whose summary resumes; σ maps the closure parameter to the places that each run node gives, or to `Caller` (6.7) | `r3/redteam/repro/R3RT4_resume_closure_param.wf` | C, D | F16 |

**Items of `r3/issues.md` with site `ir`** (not blockers; the IR must check them again):

| Id | Kind | Verdict | Mechanism | Repro | Group | Claim |
| --- | --- | --- | --- | --- | --- | --- |
| I3-8 | U (edge) | construction | the `TaskResult` local of a spawn statement is a once value from the `Spawn` on (5.29): W0503. Open (plan F19.1): the IR engine runs the copies of the scope clean, and W0503 there gives eight `new-fp` probes | `r3/interp/repro/i3_8_multi_scope_fail.wf` | D, E | F19.1 |
| R3RT5 | FP | construction | a `ByMove` field has no tie to the variable (5.1.7) | `r3/redteam/repro/R3RT5_byvalue_capture_scope.wf` | C | F11 |
| R3RT6 | FP | partly | `from_signature` gives a `mut` place only the held references of the other arguments whose types fit (F5); the flow before the call stays until reference versions (11) | `r3/redteam/repro/R3RT6_ref_arg_flow_fp.wf` | A | P1 |
| O3-7 | FP | one rule | `call_mut` with the root of the function argument that the change comes from (6.4) | `r3/oracle/repro/O3-7_fp_op_closure_w0312.wf` | C, D | F14 |
| O3-8 | FP | construction | a handled body inside a closure is spliced into the closure component; its performs do not leave the summary (6.1) | `r3/oracle/repro/O3-8_fp_closure_inner_multi.wf` | C, D | F16.2 |
| O3-9 | FP | one rule | task sets as abstract values; the must half of the `tasks` part (6.6, 6.7). Follow-up F19.3 (E-1 of the review of group E): a join of a callee or a closure ends the task at `Main` only if the callee also joins on each path of an abort (`abort_joins`), else at `Ret`; a closure that gives back a handle gives its task site (`ret.tasks`, E-3) | `r3/oracle/repro/O3-9_fp_join_not_seen.wf` | C, E | F18 |
| O3-10 | FP | construction | a `Spawn` has no `multi_at` (6.4) | `r3/oracle/repro/O3-10_fp_spawn_param_multi.wf` | C, E | F19 |
| O3-11 | FP | construction | the cell root `C(x)` (5.1.7) | `r3/oracle/repro/O3-11_fp_move_then_refill.wf` | C | F11 |
| O3-12 | FP | one rule | a clause reads only what its nodes read; a task that it starts has its own footprint (6.7) | `r3/oracle/repro/O3-12_fp_clause_spawn_self.wf` | D, E | F19 |
| F3-11 | FP | one rule | the `rebinds` part (6.7) | `r3/fidelity/repro/F3-11_closure_rebind.wf` | C | F11 |
| R3RT7 | FP | construction | `arg_at` and `param_in` for an operation parameter (6.4) | `r3/redteam/repro/R3RT7_op_in_param.wf` | D | F14 |
| R3RT10 | FP | one rule | a part with an `H` variable owns its places (6.3) | `r3/redteam/repro/R3RT10_part_refresh_fp.wf` | A | F8 |
| Q3-2 | speed | construction | each closure summary is computed once, in the order of the SCCs (6.6) | `r3/quality/repro/Q3_closure_*.wf` | C | F12 |
| N1 (issues) | message | construction | the drop pair of `Detach` ends at the next node (6.4) | `r3/fidelity/repro/F3-6_control_detach.wf` | E | F18 |

The stage verifiers of rounds 1 and 2 (V001 to V138) and the open lists (`OL-*`) have
their verdicts in `docs/plan/core-ir-inputs/design_machine.md` section 5 and in `docs/plan/core-ir-inputs/root_causes.md`
Appendix A. Their repros are in `SCRATCH/verify/`, `SCRATCH/fix/` and the other stage
directories; plan §2.1 and §2.2 put them in the gate, and stage G7 makes their claims.

---

## 11. Options after the migration

| Option | Classes | Note |
| --- | --- | --- |
| reference versions (9.6) | STATE false positives; `facts_ok` | plan track P, stage P1 |
| a variable for each move path for moves and linear values, with spec rules for each path | PART (V023, R3RT1) | a spec change through the checklist of ADR 0002 |
| W0313 and W0314 as spec rules: an input relation `stack_cap(Rt)` and a rule `foreign_cap(T, V) :- captures(T, V), points_into(V, Path), stack_cap(Rt), prefix(Rt, Path)`; an escape rule over capability roots | CAP | needs an escape relation that keeps the 61 W0313 markers |
| W0204 at `Return` as a sink of its own in the spec | none (clarity) | today `diagnose.rs` maps `error(_0, Return)` |
| monomorphization of generic bodies for checking, by the profile of the props of the type arguments | GEN | the IR stays generic in the migration |
| a whole-program closure analysis (0-CFA over the IR) | FNVAL | more precise for stored values |
| regions for function values, `rc` object identity | STORE | language decisions |
| a native back end | none | the IR has the shape it needs (frames, explicit drops, cleanup paths, capability passing) |
