# Track M: language soundness in Lean 4

Status: plan for ADR 0018 (accepted). Date: 2026-12-05. Base: `main` at `6906cdb`.

Read with: `docs/adr/0018-lean-language-soundness.md`, `docs/ir.md` (sections 3, 4, 8
and 9), `proofs/README.md` and `proofs/link/README.md`.

## 1. The question

Track P proves "the checker enforces the rules of the Verus models". Track M proves
"the rules make a Weft program safe": a program that the checker accepts cannot reach
an undefined state of the real dynamic semantics. ADR 0018 gives the reasons for Lean
and the three gaps (G-compose, G-values, G-adequacy).

## 2. The chain of trust

```mermaid
flowchart TB
    SRC["Weft source"] -->|"parse, typeck, build (tested: gate, engine differential)"| IR["Core IR"]
    IR -->|"fact generator (Track P: verified kernel, L2-IR, L4, L5; rest tested)"| F["Facts"]
    F -->|"weft-check = spec (agreement tests; Verus link for the exec core)"| OK["No violation"]

    subgraph TrackM["Track M (Lean 4)"]
        LIR["IR in Lean (from weft ir --json)"]
        SEM["Executable machine semantics"]
        GEN["Spec rules, generated from spec/weft.dl"]
        FO["FactsOf ir facts"]
        TY["Typing of values (typeck rules)"]
        SAFE["M-SAFE: no reachable UB state"]
        LIR --> SEM
        GEN --> SAFE
        FO --> SAFE
        TY --> SAFE
        SEM --> SAFE
    end

    IR -.->|"same program"| LIR
    F -.->|"decided on the corpus"| FO
    SEM -.->|"differential test"| INTERP["weft-interp (the dynamic semantics)"]
    SAFE -.->|"simulation proofs"| VM["Verus models: B1, B1m, B3, B4+, effects"]
```

Solid arrows are the pipeline. Dotted arrows are the ties that keep Track M in step
with the code.

After Track M, gate 1a reads: if the checker accepts the facts of a program, and the
facts describe its IR (`FactsOf`), then no run of the IR reaches UB. The parts that
stay only tested are the lowering (source to IR) and the glue that
`proofs/link/README.md` lists. Stage M-ELAB (section 7) is the option for the lowering.

## 3. What "go wrong" means

A state of the Lean machine is UB when the next step needs one of these and it does not
hold. Each one is a named predicate, as `error` is in `proofs/effects`.

| Predicate | Meaning | Rule today |
| --- | --- | --- |
| `ub_dangling` | a read, write or borrow through a reference whose allocation is gone or whose stamp changed | B1 to B3, W0301, W0312, W0204 |
| `ub_type` | an operand has a value of the wrong shape (an integer for a struct, a missing variant payload, a call of a non-closure) | typeck (W0102 to W0120) |
| `ub_uninit` | a read of a cell with no value, or of a moved place | V4 to V6, W0302, W0304 |
| `ub_unhandled` | a perform with no live handler for its capability | E1, E4, W0702, W0313 |
| `ub_kont` | a second resume of a `once` continuation, or a resume in a `fail` clause | E2, E5, W0501, W0504 |
| `ub_linear` | a linear value that is dropped, consumed twice, or aborted not exactly once | E3, W0601, W0602 |
| `ub_race` | two tasks touch overlapping groups and one of them writes | B4+, W0401, W0403, W0405 |
| `ub_immovable` | a `!Move` value moves after it is pinned | W0604 (ADR 0007) |
| `ub_rc` | a `Weak` upgrade or an `Rc` access that breaks the count invariant | RCTYPE |

| `ub_deadlock` | each task waits, no timer can wake one, and no outside input (a socket) is pending: the scheduler has nothing to run (`ErrorKind::Deadlock` of `weft-interp`) | none today: M10 proves it or finds the rule that is missing |

These are not UB (allowed stops): a panic, an `assert` failure, an integer overflow
check, a bounds check, a run that does not stop, a wait for outside input, and the
fault of a perform through a capability whose handler has ended (DEADCAP, a defined
run-time fault by decision of 2026-11-28).

A deadlock is UB (Mark, 2026-12-05): Weft must prevent deadlocks. The checker has no
rule for it today. The structure of Weft concurrency (scoped tasks, a task handle is a
value with one owner, `join` only of a handle that the joining task holds) should make
a wait cycle impossible, but nothing proves it. M10 proves it; each shape that the
checker accepts and that can deadlock becomes a GitHub issue and a new static rule.

**M-SAFE.** For each program `p`, facts `f` and start state `s0`: if `wf p` (V1 to V21),
`typed p`, `FactsOf p f` and `violations f = ∅`, then each state that `s0` reaches is
final, can step, or is an allowed stop. No reachable state is UB.

## 4. Design

### 4.1 Directory

```text
proofs/lean/
  lakefile.lean, lean-toolchain     the pinned toolchain (stage M0)
  Weft/IR/          Syntax.lean, Json.lean, Wf.lean (V1 to V21, decidable)
  Weft/Sem/         Value.lean, Heap.lean, Machine.lean, Unwind.lean, Sched.lean, Ub.lean
  Weft/Spec/        Gen.lean (generated), Datalog.lean (evaluator and its proof)
  Weft/Facts/       FactsOf.lean (templates of docs/ir.md 6)
  Weft/Typing/      Ty.lean, Values.lean, State.lean (typing of machine states)
  Weft/Safety/      Seq.lean, Borrow.lean, Linear.lean, Effects.lean, Tasks.lean, Main.lean
  Weft/Models/      B1.lean, B1m.lean, B3.lean, B4.lean, Eff.lean, Sim*.lean
  Weft/Examples/    vacuity guards
  tools/            spec2lean (Rust bin in crates/weft-check or a script), diff runner
  mutations/        the mutation table and run.sh (ADR 0008 form)
  MODELS.md         Lean definition to Verus definition, one row each
  README.md         theorems, status, gaps
```

Mathlib is allowed (Mark, 2026-12-05). A stage adds it when its proofs need finite
sets, maps or order theory. CI caches the build (`lake exe cache get`). M0 to M2 need
only the core library.

### 4.2 The semantics follows the interpreter, not the models

The Lean machine is a small-step machine over the IR, with the state of `docs/ir.md` 8:
a stack of frames (one body each), cells, a heap with allocation stamps (as the B1
`DState`), handler instances, continuations (frames, `multi`, `used`), the pending list
of the unwinder, and the task pool with a scheduler that takes its choices from a seed.
It is executable (`partial def run` with fuel), so it runs on the corpus. The proofs use
the step relation; a lemma shows that `run` follows the relation.

The differential test (`proofs/lean/tools/diff`) runs each corpus program that `weft run`
or `weft test` runs, with the same seed, on the two machines, and compares the printed
output, the result, the fault kind and the order of the `on abort` runs. The interpreter
compiles the IR to stack code (`docs/ir.md` 8.1), so the test compares what a run can
observe, not each step.

### 4.3 The static side: three parts

1. **The generated spec.** `spec2lean` reads `spec/weft.dl` and writes each rule as a
   value of a Lean syntax of Datalog (a deep embedding, `Weft/Spec/Gen.lean`), with the
   strata for the negation (`!same_one`) and the arities. The output is committed; the
   test `spec_lean` regenerates it and fails on a difference. The meaning of a stratum
   is the least interpretation that holds the lower relations and is closed under its
   rules (`Weft/Spec/Datalog.lean`); the evaluator is proved to compute it
   (`eval_correct`). Change of M3 against the first plan: the deep embedding replaces
   one `inductive` for each relation, because one generic evaluator and one proof then
   cover each rule. A stage that needs a relation as a predicate reads it from the
   model (`StratModel ... "error"`).
2. **`FactsOf p f`.** The templates of `docs/ir.md` 6 as a relation. The Verus kernel
   (`crates/weft-verified/src/factgen.rs`) states the same templates as `spec_*`
   functions; `MODELS.md` maps each one. The relation is decidable for a finite
   program, so a Lean executable checks it on the facts that `weft facts` prints for the
   corpus.
   As built (M4 part 2): the facts are of the program that the `ir` pipeline checks
   (with the copies of the callees), so `weft facts --frame` prints that IR with the
   facts and a frame: the node of each IR location, the owner local of each variable,
   the root place of each local and the blocks that the analysis reaches. The facts are
   the facts before `prune` (the rows that no rule reads stay); `prune` keeps the
   violations (its module comment), and a later stage proves it. The first templates
   are the operands (uses, reads, moves), `Dead` and the edges of a block; a template
   applies only to a block that the analysis reaches, and not to a local of a closure
   environment. Each other template comes with the stage whose proof needs it.
3. **`typed p`.** The value types of `docs/ir.md` 2.3: each local has a type, each rvalue
   and operand has the type of its destination, a `Switch` on a discriminant covers the
   variants, a generic call is at an instance (generics are instantiated at the call
   site, decision of 2026-11-28). The IR carries the final types, so this is a check, not
   inference.

### 4.4 The proof method

A typing of machine states `⊢ s : Σ`, where `Σ` is the abstract state of the checker at
each frame (the annotation of the facts at the pc). This is the `inv(s, ss)` of the B1
model, lifted to all parts of the state:

- heap typing: each allocation has a type and a group; each reference value has a group
  that the facts give its holder (`points_into`) and a live stamp;
- frame typing: each cell has its local type or is empty, as the init analysis says;
- effects typing: the handler and continuation invariant of `proofs/effects`
  (`inv_b`, `own.rs`), with linear ownership;
- task typing: the footprints of running tasks are separated (B4+).

Preservation: `⊢ s : Σ` and `s → s'` give `⊢ s' : Σ'`. Progress: `⊢ s : Σ` gives
final, a step, or an allowed stop. Each part gets its own lemmas; a stage proves one
part and leaves the rest as fields of an invariant that later stages fill.

As built (M5 parts 0 to 3):

- The machine is total. A proof cannot unfold a `partial def`, so each recursive
  function of `Weft/Sem/Machine.lean` takes fuel (`deepFuel`), and `verify.sh` rejects a
  `partial def` in `Weft/Sem`.
- Progress and preservation are Hoare triples of the machine monad
  (`Weft/Safety/Triple.lean`): `Safe m s Q` says that the run of `m` from `s` does not
  stop with UB, and that a value `a` and the state `s'` after it hold `Q a s'`. A fault,
  `unsupported` and the fuel are not UB. `safe_bind` composes them.
- The lemmas go from the leaves up: the run of `top`, `cellOf`, `evalPlace`, `load`
  and `readOperand` on a plain local (`Weft/Safety/Place.lean`), then the operators
  (`binary_int_safe`), the rvalues and the statements (`execStmt_assign_binary_safe`).
  Where the machine has a concrete shape, the kernel unfolds it (`safe_congr ... rfl`).
- The frame invariant (`Weft/Safety/Inv.lean`, `FrameInv`) ties the frame to the
  cell analysis of `Weft/IR/Wf.lean` and the init analysis of `Weft/IR/Init.lean`:
  each cell is a live allocation of its own, not kept, with a flat value; each local
  with a cell in the cell state has a cell; each local in the init state holds a value
  of its kind. The init analysis is in Lean (a check of its result, as for the cells),
  not the `moved` and `unset` tuples of the facts.
- `stmt_inv` (`Weft/Safety/Stmt.lean`) and `step_at` (`Weft/Safety/Block.lean`): in a
  body of the scalar fragment, each step of the machine has no UB and keeps the
  position invariant `At`, until the frame comes to a `Return` or a call. A frame of
  the fragment does not unwind, so the fragment skips the cleanup blocks.
- The stack (`Weft/Safety/Stack.lean`): `StackInv` says that the top frame is `At` a
  body of the fragment, that each frame below it waits at a call of the fragment
  (`Waits`), and that no two frames share a cell. `stack_step`: a step keeps it and has
  no UB (a step in the top frame, a call that pushes a frame at its entry with
  `entry_inv`, a `Return` that gives the result to the caller), but at the `Return` of
  the last frame. `progFragB` (`Weft/Safety/ProgCheck.lean`) checks a set of bodies
  closed under the calls of the fragment. `weftir frag` counts the bodies in the
  accepted programs of the corpus (part 2): 88 in the scalar fragment, 76 in the
  program fragment (8 with a call), of 1259.
- Values have shapes (part 3, `Weft/Safety/VTy.lean`). The plan said a typing `ValTy`
  for each `STy`. As built, `vtyOf` reads a finite shape `VTy` from an `STy` (an
  integer, a bool, the unit, a `String`, a `Duration`, a tuple, a struct with no
  linear record or an enum, with the shapes of its parts), and `ValOk k v` relates a
  shape to a value. Shapes are compared by equality, so the check needs no `STy.eqF`.
  A value of a shape is data: `dropVal` keeps the state (`run_dropVal_data`), so the
  frame invariant holds data values in place of flat values.
- Reads of `Field` and `Variant` places (`Weft/Safety/Path.lean`): a `Variant` step
  on another variant is a fault, so a read of a payload needs no proof that the
  `Switch` chose the variant. Literals of tuples, structs and enums, `Discriminant`,
  `Concat` and `print` (`Weft/Safety/Show.lean`: the text of a value of a shape) are
  in the fragment. The frame position `At` holds `env.tys = tys`, because a struct
  literal reads the table of the program. Count: 221 bodies in the scalar fragment,
  152 in the program fragment (15 with a call).
- Moves of whole locals (part 4, `Weft/Safety/RvMove.lean`). An rvalue reads its
  operands from left to right; each operand sees the init state after the operands
  before it, so `f(move a, copy a)` is out. A move writes `.moved` to the cell, which
  is data, and the init state takes the local out. `assign_gen` (`Inv.lean`) proves an
  assignment from any rvalue triple that keeps the frame invariant. Count: 237 bodies
  in the scalar fragment, 168 in the program fragment (20 with a call).
- The machine loops (part 4). Lean builds `repeat` and `while` on `repeatM`, whose
  implementation is partial, so a proof can not unfold them. The scheduler loops
  (`runQuantum`, `runAll`), `fireTimers` and `copyFrames` now use `for _ in [0:n]`
  with a bound, and `verify.sh` rejects `repeat` and `while` in `Weft/Sem`.
- The end of a task (part 5, `Weft/Safety/Task.lean`). `stack_last`: the `Return` of
  the last frame gives the result to no frame, so `endTask` ends the task; with no
  blocked task (`NoBlocked`), `wakeWaiters` wakes none. `task_step` puts it together
  with `stack_step`.
- A run of `main` (part 6, `Weft/Safety/Run.lean`). A step now also keeps the
  scheduler view of the state (`Calm`: the tasks, the queues, the timers, the scopes
  and the step count do not change, and the flow is the same or `preempt`), so the
  scheduler state stays known across a quantum. The scheduler is split into
  `quantumRound`, `runQuantum`, `schedRound` and `runAll`, each with a `Safe` lemma
  (`safe_forIn_loop` gives a bounded loop). With one task (`One`), the root task is
  always ready or ended at the start of a round, so `pick` finds it and the deadlock
  branch is not reached. `runMain_safe`: when `main` has no parameters and the program
  fragment holds its body, `runMain` does not stop with UB. Mutation m5s (a preempted
  task is not put back in its queue) breaks it.
- More of the fragment (part 7). A `Switch` on a moved local, and `Uninit` and
  `Mention`. `weftir why` gives, for each body out of the scalar fragment, each
  statement and terminator that the check refuses. Of the 407 bodies of accepted
  programs with one reason only, nearly all wait for a later stage: handlers 71,
  scopes 52, `perform` 47, `resume` 46, calls of function values 35, reads through
  references, closure fields, `Vec` and linear structs. Counts: 267 bodies in the
  scalar fragment, 198 in the program fragment (22 with a call).
- Next: moves in call arguments,
  `assert`, a write to a field, equality of aggregates, and a link from `stmtFrag`
  to the typing judgement. Most other bodies wait for M6 to M11 (references 112,
  function values 135, `Vec` 104, handlers and effects about 200, linear values 76).

### 4.4a M6 design, part 1: shared references to whole locals

Part 1 adds the smallest form of a reference: `&x` of a whole local `x` of a value
shape, kept in a whole local `r` of type `&T`, and reads through it (`*r`, a copy of
`(*r).f`). There is no write through a reference, no reference in an aggregate, no
reference as a result, and no reference into a `Vec`. Writes (`&mut`, rule 3 for
writes), groups and joins come in part 2 and part 3.

- **The kind of a local.** `lkindOf` gives `val k` (the `VTy` of today) or `ref k`
  (a local of type `&T` where `T` has the value shape `k`).
- **The targets.** `targets bd r` is the set of locals that reference local `r` can
  point to, flow-insensitive over the body: `r = &x` adds `x`, `r = copy r'` and
  `r = move r'` add the targets of `r'`. It is a function of the body, so the checks
  of the statements keep their form (`stmtFrag tys bd c i`).
- **The invariant.** The `init` field of `FrameInv` says, for each local `l` with a
  value: if `l` is of kind `val k`, its cell holds a value of shape `k` (as today); if
  `l` is of kind `ref k`, its cell holds `.ref ⟨b, []⟩` and cell `b` holds a value of
  shape `k`, where `b` is the cell of a target of `l` in this frame, or `b` is not a
  cell of this frame. A step of a frame changes only its own cells (`Foot`), so a
  target in a frame below stays good while the frames above it run.
- **Invalidation (rule 3 for reads, in the frame).** At each op that ends the value or
  the cell of a local `x` (a move of `x`, `Dead x`, `Live x`), the check asks that no
  reference local with a value can point to `x`: `∀ r ∈ refsTo bd x, ¬ i.has r`. The
  init state is flow-sensitive, so `Dead r` before `Dead x` is enough. A write of a
  whole value of the same shape to `x` keeps each reference good (the cell keeps a
  value of shape `k`), so it asks nothing.
- **Calls.** A reference argument points into the frame of the caller. The callee
  frees only its own cells, which are new, so the target stays alive. A reference
  result is out of part 1 (the destination must be of kind `val`).
- **The bridge to the checker.** As for `Weft.IR.Init`, `tools/ir-corpus.sh` runs the
  invalidation check on each body of the programs that `weft check` accepts: a body that the
  checker accepts and the loan check refuses is a precision gap of the Lean analysis,
  or a hole of the checker. Each one gets a line in the README. The formal link from
  the checker facts to the invalidation check (through `FactsOf`) is part of M6 part 3.

As built (M6 part 1, steps 1 to 3): `Weft/Safety/Targets.lean`, the `refs` field of
`FrameInv` (`RefAt`; in part 1 a reference points into its own frame, so `RefAt`
names the target local), `Weft/Safety/RefStmt.lean` (`ref_store_inv`, `ref_rv_step`,
`ref_assign_step`), `placeKind` with a dereference of a reference local
(`readOperand_deref` in `Weft/Safety/Path.lean`). The check of a move is in `opKindM`
(`freeOf` with the init state before the operand). Mutations m6a to m6c. Counts:
284 bodies in the scalar fragment, 215 in the program fragment (from 267 and 198).

### 4.4b M6 design, part 2: references as arguments

- **The second form of `RefAt`.** A reference local can also point to a cell `b` that
  is not a cell of its frame: the target of a reference argument. Then `b` holds a
  value of the target shape. A step of the frame keeps each cell that is not its own
  (`Foot`), so the target stays good while the frame runs.
- **The stack.** `StackInv` gets one more rule: each such target of a frame is a cell
  of a frame below it. The frames have no cell in common (`Disj`), so a step of the
  top frame keeps the targets of each waiting frame, and the `Return` of the top frame
  frees no target of a frame below.
- **The call.** `ArgsTyped` takes, for a parameter of type `&T`, a copy of a whole
  reference local of the caller with a value, of the same target shape. The target of
  the argument is a cell of the caller (part 1 form) or a cell of a frame below the
  caller (part 2 form), so it is a cell of a frame below the callee.
- **Not in part 2.** A reference result (it can point into the callee), writes through
  `&mut` (rule 3 for writes), references into parts of a value and into `Vec`.

As built (M6 part 2): the second form of `RefAt` names the frames below in the state
(`s.frames.tail`), so it is part of `FrameInv` and `StackInv` needs no new rule.
`inv_keep` and `inv_move` ask that the cells of the frames below keep their values.
`ArgsTyped` has a second case for a copy of a whole reference local (`refArg_safe`,
`refArgB`); `entry_inv` gives the new frame the second form for each reference
parameter. The corpus has no call with a scalar reference argument, so
`tests/programs/268_scalar_refs.wf` adds one. Mutation m6d. Counts: 288 bodies in
the scalar fragment, 219 in the program fragment (24 with a call).

### 4.4c M6 design, part 3: writes through references

- **The statement.** `(*r) = rv` where `r` is a whole reference local with a value,
  its target shape `k` is a scalar shape (`int`, `bool`, `unit`, `str`, `dur`), and
  `rv` gives a value of shape `k`. The corpus has these as `r += 1` on a `&u64`.
- **Shape-keeping writes.** The write changes the cell `b` of the target, which can be
  a cell of a frame below. The cell keeps a value of shape `k`. A scalar value has
  one shape only (`valOk_scalar_unique`), so each fact `ValOk k' (heap b)` of any frame
  stays true with the new value.
- **The footprint.** `Foot f s s'` lets a cell that is not a cell of `f` change, but
  only as a shape-keeping write (`Keeps`): it keeps its value, or it keeps a scalar
  value of one shape. A cell with a reference value is not a scalar, so it keeps its
  value. `inv_keep` and `chain_keep` take `Keeps` in place of the same value.
- **Not in part 3.** Writes to targets with an enum shape (an enum shape does not fix
  the variant list), references into fields and into `Vec`, reference results.

As built (M6 part 3): `Keeps` and the check take a unique shape (`VTy.uniq`: scalars,
and tuples and structs of unique shapes) in place of a scalar shape, so a write to a
field of a struct target, `(*r).1 = v`, is in the fragment (`valOk_set`: a write of a
part keeps the shape of the whole value). `Weft/Safety/RefWrite.lean`
(`deref_assign_step`); `inv_keep` moved to `Inv.lean`. Mutations m6e, m6f. Counts: 291
bodies in the scalar fragment, 222 in the program fragment. The corpus writes through
references mostly to structs with a `Vec` field; those wait for references into `Vec`.
A reborrow `r = &(*r')` is a copy of the reference in `r'` (`run_reborrow`; `targets`
follows it). Mutation m6g. `tests/programs/268_scalar_refs.wf` has each of these
forms.

Moves in call arguments: `ArgsTyped` reads the arguments from left to right and
threads the init state, so an argument can be a move of a whole local (a value, as in
`opKindM`, or a reference, `move_ref_inv`). A reference argument whose target is a cell
of the caller needs that cell to keep its value until the call: the targets of the
reference arguments so far (`prot`) are not moved by a later argument (`Pres`,
`mapM_read`). The caller waits with the init state after the arguments (`Waits`), so
`stack_return` needs no rule that the arguments only read. Mutations m6h, m6i.
Counts: 303 bodies in the scalar fragment, 232 in the program fragment (32 with a
call).

### 4.4d M6 design, part 4: `Vec` values and their buffers

The corpus uses `Vec` in most bodies that are still out of the fragment: 93 bodies
stop at a call that gives a `Vec`, and most refused references point to a struct with
a `Vec` field. A `Vec` value is `.vec a`: the address of a heap buffer that holds
`.list xs`. The buffer is not the cell of a local. So part 4 adds owned buffers to
the invariant.

- **The shape.** `VTy.vec k`. `ValOk (.vec k) v` says only that `v` is `.vec a`. It
  does not read the heap, so each lemma on `ValOk` keeps its form.
- **The buffers of a value.** `bufs h k v : Option (List Addr)` gives the buffers that
  value `v` of shape `k` owns in heap `h`: for a `Vec`, its buffer `a`, which holds
  `.list xs` with each element of shape `k`, and then the buffers of the elements. It
  is `none` if a buffer is missing. The recursion is on `k`, so it ends.
- **Tree values.** A cell holds a value that `dropVal` can run on with no fault: data,
  or a `Vec` and the data in it (`Tree`, in place of `Flat`). `dropVal` on a tree frees
  each buffer of `bufs` and changes no other cell.
- **The buffers of a frame.** `FrameInv` gets a field: the buffers of the values of the
  locals with a value (`frameBufs`) have no repeats, are in the heap, are not kept and
  are not a cell of a frame. `StackInv` gets the rule that the buffers of two frames
  are different.
- **The footprint.** `Foot f B s s'` takes the buffers `B` of frame `f` before the step:
  a cell that is not a cell of `f` and not in `B` keeps its value (`Keeps`). A step can
  free a buffer of `B` (a drop) or change it (a push), and can make new buffers.
- **The statements.** A move of a whole `Vec` local moves the ownership: the buffers
  stay the same set. `Drop x` of a whole local frees its buffers (`dropVal`). A copy of
  a `Vec` is not in the fragment (a `Vec` is not `Copy`).
- **The natives.** A call of `Vec.new` gives a new buffer. `Vec.push(&v, x)` and
  `Vec.len(&v)`, where `v` is a whole local of the frame, change or read the buffer of
  `v` only. A call of a native is one step of the frame (no new frame).
- **Calls.** A `Vec` argument moves its buffers from the caller to the callee, and a
  `Vec` result moves them back.
- **Not in part 4.** A write to a `Vec` through a reference parameter (`push` on a
  `&Vec` of the caller), references to elements (`Vec.get`, `v[i]`), slices, and
  `Box` and `Rc` (stage M11).

Steps: (A) the shape, `bufs` and `Tree`, with no new body in the fragment; (B) the
invariant and the footprint with buffers; (C) `Vec.new`, `Drop` and moves; (D) `push`
and `len`; (E) calls; (F) reads of elements.

As built (steps A to C3). `VTy.vec` and `VTy.flat` (a shape with no `Vec`) are in
`Weft/Safety/VTy.lean`; `vecOf` gives the element shape of a local of type `Vec<T>`.
`Weft/Safety/Bufs.lean` has `bufs` and `treeBufs`, and the invariant `OwnInv`: the
buffers that a cell owns (`bufsAt`) have no repeats, are in the heap, are not cells and
are not owned by two cells. `Weft/Safety/Own.lean` keeps `OwnInv` over stores, new cells
and freed cells. `Foot f O` takes the set `O` of buffers that a step can change: the
stack passes the buffers of the cells of `f`. `FrameInv.live` uses `CellVal` (a flat
value, or `.vec b` for a `Vec` local) and `FrameInv.vecs` says that a `Vec` local with
a value holds `.vec b`. `Weft/Safety/Drop.lean`: `Dead x` of any local and the end of a
frame free the buffers of the dropped cells (`dropState`, `endState`, `run_dead_drop`,
`run_endFrame`). `Weft/Safety/Native.lean`: a call of `Vec.new` with a whole `Vec`
local as destination is one step of the frame (`new_step`); `ProgCheck.newB` puts it in
the program fragment. Step C4 (`Weft/Safety/VecMove.lean`): `l = move x` of whole
`Vec` locals moves the buffer and kills `x` (`kill_inv`, `vec_assign_step`). Step D:
a receiver is a local of type `&Vec<T>` (`vrefOf`, with a flat `T`). `r = &x` stores a
reference to the cell of a `Vec` local `x` (`vref_assign_step`). `FrameInv.vrefs` says
that a receiver with a value points to one of its targets; the target can be dead, so
`Dead x` uses `freeOfR` and does not ask that a receiver of `x` has no value. A call of
`Vec.push` or `Vec.len` (`Weft/Safety/Push.lean`, `push_step`, `len_step`) moves the
receiver and asks that each target of the receiver has a value; `push` writes only the
buffer of the target (`inv_bufStore`, `foot_bufStore`). `ProgCheck.pushB` and `lenB` put
them in the program fragment. Mutations m6j, m6k. Step E1: a call of a body can give a
`Vec` result to a whole `Vec` local (`RetOk`, `ProgCheck.retB`). At the `Return`, the
callee's result cell holds `.vec b0`; its buffers go to the caller's cell, and the old
value of that cell is dropped (`return_drop`, `stack_return`). Mutation m6l. Step E2
(`Weft/Safety/Loose.lean`): a call argument can be a move of a whole `Vec` local for a
`Vec` parameter of the same element shape (`ArgsTyped`, `vecArg_safe`). While the
arguments are read, no cell owns the buffers of the values so far: `Loose` says that
they are all different, not cells, in the heap and not kept, and each read keeps this
(`loose_moveOut`). At the entry of the callee, each new cell owns the buffers of its
argument (`foldl_argStep_heap`, `own_extend_loose`). Mutations m6m, m6n. Counts: 333
bodies in the scalar fragment, 256 in the program fragment (53 with a call).

Step F moves to M11. A read of an element `copy v[t]` loads the path `[i]` of the
buffer, and the machine gives UB when `i` is out of range. The IR builder puts
`Bounds(v, copy t)` (a fault when `i` is out of range) just before the read, so the
proof needs a flow fact: "`t` is in the range of `v`" from the `Bounds` statement to
the read, and the element shapes in the buffer. M11 has `Bounds` and iterators, so the
reads of elements go there. No body of the corpus has a read of an element as its only
reason to be out of the fragment (2026-12-11).

### 4.4e M6 design, part 5: references to parts of a value

After part 4, the most frequent statement that is the only reason for a body to be out
of the fragment is `r = &x.ps` (a reference to a field path of a local, 18 bodies) and
`r = &(*r').ps` (a reference to a part through a reference, 11 bodies).

- **The value of a reference.** A reference is `.ref ⟨b, ps⟩`: cell `b` and the path
  `ps` of field indexes. `RefAt` gets the path: the value `w` of cell `b` has the root
  shape `k0`, `projKind k0 ps = some k` (field steps only, no `Variant` step), and
  `w.get? ps` is a value of shape `k`, the target shape of `r`. Part 1 to part 3 are
  the case `ps = []`.
- **Why the root shape.** A write to the root that keeps a value of shape `k0` keeps the
  path: with field steps only, `projKind` gives the part for each value of shape `k0`
  (`valOk_get`). So `Keeps` (a cell keeps its value, or a value of one unique shape)
  keeps each part reference into the cell, also into a frame below.
- **The statements.** `r = &x.ps` with `x` a whole local of shape `k0` with a value:
  `r` gets `.ref ⟨b, ps⟩`, and `x` is a target of `r` (`refEdges` adds the root of the
  place). `r = &(*r').ps` adds `ps` to the path of the value of `r'`. A read
  `copy (*r).qs` loads `ps ++ qs`. A write `(*r).qs = v` (part 3) writes the path
  `ps ++ qs`, and the root keeps its shape.
- **Invalidation.** It is on the root local, as in part 1: a move, a `Dead` or a `Live`
  of `x` asks that no reference with a value can point to `x` (`freeOf`).
- **Arguments.** `RefArg` gets the path, so a reference to a part can go to a reference
  parameter.
- **Writes and unique shapes.** A write `(*r).qs = v` sets the part at `ps ++ qs`. In
  the frame of `r`, the root keeps shape `k0` for each `k0` (`pathKind` has field steps
  only), so the other references into the root stay good. A cell of a frame below must
  keep its value or a value of one unique shape (`Keeps`), because an enum value has
  more than one shape. So `RefAt` for a cell of a frame below asks `ps = [] ∨
  k0.uniq`, and a reference argument whose targets can have a root that is not unique
  must point to the whole root (the check: each target `x` of `r` has
  `kindOf x = refKindOf r`, or a unique `kindOf x`).

Steps: (A) the path in `RefAt` and `RefArg`, with only `ps = []` made; (B) `r = &x.ps`;
(C) `r = &(*r').ps`; (D) reads and writes through a part reference.

As built (steps A to D):

- `RefAt` (`Inv.lean`) holds `.ref ⟨b, ps⟩`, a root shape `k0` with `ValOk k0 w`,
  `pathKind k0 ps = some k`, and `ps = [] ∨ (k0.uniq ∧ k0.flat)`. The last condition is
  for each non-empty path, not only for a cell of a frame below: it is simpler, and a
  local of the fragment has a flat shape (`kindOf`). `RefArg` (`Entry.lean`) carries
  the same facts (`PartOk`).
- `refRvOk` (`RefStmt.lean`) accepts `&x.ps` with `fieldPath` (`Field` steps only) and
  `&(*r').ps` with `derefPath`. A non-empty path asks for a unique root shape. The
  machine gives `.ref ⟨a, ps⟩` and `.ref ⟨b, qs ++ ps⟩` (`run_ref_path`,
  `run_reborrow_path`, `fields_loop`); `pathKind_append` gives the shape of the part.
  `refEdges` adds the root local, or the targets of `r'`.
- Reads `copy (*r).qs` and writes `(*r).qs = v` use the path `ps ++ qs` of the root
  (`readOperand_deref`, `deref_assign_step` with `valOk_set` on the root shape).
- Yield: `tests/programs/268_scalar_refs.wf` has the new forms (2 more bodies). Most
  other bodies with a reference to a part stay out for other reasons: the root is a
  struct with a `Vec` field (not flat), or the place is a field of a closure
  environment (`field.deref`, stage M9). `weftir why` now prints all projections of a
  reference rvalue.

### 4.4f M6 design, part 6: values of an owning shape

After part 5, a local whose type is a struct or a tuple with a `Vec` part is the most
frequent first reason for a body to be out of the fragment that is not a later stage
(about 15 bodies with no other reason, and a reason in about 110 more). `kindOf` gives
only flat shapes, and `vecOf` only a whole `Vec`.

- **The shape.** `ownOf l = some k`: the type of `l` gives a tuple or a struct `k` that
  is not flat, `k.depth ≤ flatDepth`, each `Vec` part of `k` has a flat element shape,
  and no enum of `k` has a `Vec` part (`k.ownOk`). The value of the cell has shape `k`
  (`ValOk k v`), and its buffers are the buffers of its `Vec` parts (`treeBufs`, part
  4). `OwnInv` does not change: it is about the buffers of each cell, of any shape.
- **The invariant.** `FrameInv.owns`: each local with a value and an owning shape `k`
  holds a value of shape `k`. `CellVal` gets a third form for these locals. `init`
  asks `ownOf l = none`, as it asks `vecOf l = none`.
- **The statements.**
  - A read `copy x.ps` of a flat part of an owning local: `readOperand_path` gives a
    value of the part shape, and a flat part has no buffer.
  - A struct or tuple literal into an owning local: each operand is a flat value, or
    a move of a whole `Vec` or owning local. The moved values are loose (`Loose`,
    part 4 E2); the store gives their buffers to the cell of the destination
    (`own_store`). The old value of the destination is dropped first
    (`run_dropVal_cell`).
  - `l = move x` of whole owning locals: as `vec_assign_step`, with `ValOk k`.
  - `Dead x` and the end of a frame free `treeBufs` of the cell (part 4, no change).
- **Calls.** `ArgV` and `RetOk` get the owning form, as the `Vec` form of part 4 E1
  and E2.
- **Not in this part.** A receiver into a `Vec` part (`&x.v` and `x.v.push(..)`), a
  write to a part of an owning local, and an enum with a `Vec` payload.

Steps: (A) `ownOf`, `CellVal`, `FrameInv.owns`, with no statement that makes an owning
value; (B) literals, field reads and moves; (C) call arguments and results.

As built (2026-12-12):

- Step A as planned (`OwnOf.lean`, `FrameInv.owns`, `init` asks `ownOf l = none`).
- Step B1: `placeKind` reads a part of a flat shape of an owning local
  (`opKind_safe`). One more body of the corpus is in the fragment.
- Step B2 (literals) is blocked by the fuel of `treeBufs`: a struct value at depth
  `treeDepth` has its parts at `treeDepth - 1`, but a moved `Vec` gives its buffers
  at `treeDepth` (`Loose`), and nothing bounds the depth of the elements in its
  buffer. The fix is a shape for the elements of each buffer (a heap-aware value
  shape: the buffer of a `Vec` part of shape `e` holds values of shape `e`). M11
  needs the same fact for reads of elements, so B2, B3 and C move to M11 with it.

### 4.4g M7 design, part 1: function values with no captures

After M6, `l = closure(..)` is the first reason for 148 bodies to be out of the
fragment, and a call of a value is the only reason for 37. Of the 1971 closures of the
corpus, 555 have no capture. Part 1 takes function values that carry no cell: a
function item (`.fnItem f`) and a closure with no capture (`.closure c [] [] h`).

- **The shape.** `fnOf l`: the type of `l` is a function type `fn(T..) -> R`. A value
  of such a local is a function value.
- **The sources.** `fnSrcs l`, a flow-insensitive analysis as `targets`: the items and
  the closures that the value of `l` can be. A source is a constant `Fn f`, a closure
  aggregate with no operand, or a copy or a move of another function local (its
  sources). A closure aggregate with an operand, or a function value from elsewhere (a
  call result, a field, a parameter), gives the source "any", and the check refuses a
  call of the local.
- **The invariant.** `FrameInv.fns`: a function local with a value holds `.fnItem f`
  with `f` in its sources, or `.closure c [] [] h` with `c` in its sources and no
  capture. A function value is data for `dropVal` (no buffer, no cell), so the flat
  rules of `CellVal` hold.
- **The call.** `Call (Value (copy l)) args dest`: each source of `l` is a body of the
  program fragment with parameters that take `args` (`ArgsTyped` for each source) and a
  result for `dest` (`RetOk`). The machine reads the callee, then the arguments, then
  calls `callFn` (an item) or `valueFrame` (a closure). The frame of a closure with no
  capture is the frame of a function item with an empty environment
  (`envCaps = []`), so `entry_inv` holds with `noEnv`.
- **Program fragment.** The closure bodies that a call can reach join the closed set of
  `progFragB`, with their parameter types from the closure declaration.

Steps: (A) `fnOf`, `fnSrcs`, `FrameInv.fns`, and the statements that make a function
value; (B) calls of a function local; (C) closure bodies in the program fragment.
Captures (`Kept`, `ByRef`, `ByMove`) are part 2: they need the frame invariant for an
environment (`views`) and the kept cells.

As built (step A, 2026-12-12): `Data` takes `.fnItem f` and `.closure c [] [] h`, so the
flat rules of `CellVal` and `dropVal` hold for function values. `FnOf.lean` gives `fnOf`,
`fnSrcs` (sources `item f` and `clo c`) and `FnVal`; the `init` field of the frame
invariant takes `fnOf l = false`, and the new field `fns` gives the value of each function
local with a value. `FnStmt.lean`: `fnRvOk` and `fn_assign_step`. A closure aggregate needs
a declaration with one capture for each operand (`CloOk`); `progFragB` checks it for each
body (`cloB`, `ProgFrag.clo`). Mutations m7a to m7d. The first refusal `assign closure`
goes from 148 to 79 bodies; the bodies come into the fragment with step B.
Step B needs one more change: `mkFrame` gives the frame of a closure body a view for its
`Env` local, also with no capture. So `noEnv` becomes: a local with a view has no cell
and is an `Env` local, and the fragment refuses `Live` of an `Env` local.

As built (step B1, 2026-12-12): `callFrag` takes `Call (Value (copy x))` of a whole function
local with a value. `ProgFrag.callv` (checked by `callB` and `itemCallB`): each source of
`x` is an item with a body of the fragment, `ArgsTyped` and `RetOk`. `call_step_value`: the
machine reads the item from the cell of `x` and then runs as a call of the item.
`Waits` keeps the callee (`CalleeOf`: the item, or a copy of a whole local) and the
`EntryOk` and `RetOk` of the body it waits for, so the return does not look at the
callee again. Mutations m7e to m7g. Counts: 356 bodies in the scalar fragment, 275 in the
program fragment (70 with a call).

As built (steps B2 and C, 2026-12-12): a function local can also hold a closure with no
capture cell. `ProgFrag.callv` takes each source to a body of the fragment (`SrcBody`: the
body of an item or of a closure). The machine reads the value, then calls the item
(`callFn`) or the closure (`callClosure`); `run_callMatch` gives the same state
(`callState`) for both, with the handlers of the closure value for a closure.
`Waits` no longer keeps the item. Two facts of the IR needed a change:
- The parameter list of a closure body starts with its `Env` local. `mkFrame` gives an
  argument only to the `Param` locals of the list (`parsOf`). `argCells`, `ArgsTyped`
  and `EntryOk` now use `parsOf`; `EntryOk` takes an `Env` local in the list, and the
  `Env` local is the only foreign local it takes.
- The cell analysis gives the `Env` local a cell at the entry (`entryLocals` has the
  foreign locals), but the frame has a view there. The program check uses the analyses
  with no `Env` local (`cellA`, `initA`, by `envClear`); `ProgFrag.envFree` records it,
  and the entry frame keeps the invariant with `entryC` and `entryI`. A body that uses its
  `Env` local fails the check (a closure with captures, part 2).
Mutations m7f (new: the maker body in place of the closure body), m7g (new line), m7h to
m7l. Counts: 356 bodies in the scalar fragment, 278 in the program fragment (73 with a
call).

### 4.4h M7 design, part 2: kept captures

Of the closures of the corpus programs (3694 in the IR of `tests/programs`), 998 have no
capture (part 1) and 1296 have only `Kept` captures. Then come `ByRef` (608), `Cap` (320,
M9), `ByMove` (226) and `Kont` (110, M9). Part 2 takes the `Kept` captures. `ByRef` and
`ByMove` come after it, with the reference typing of M6 and the `once` rule.

What the machine does (`mkClosure`, `endCell`, `endFrame`, `valueFrame`):
- `closure c(copy l)` with a `Kept` capture sets the `kept` flag of the cell of `l` and
  puts that cell in the closure value: `.closure c cells [] h`. The closure owns no cell.
- `endCell` and `endFrame` do not free a kept cell: `Dead l` takes the cell from the
  frame, and the cell stays with its value. So a kept cell is never freed, and a closure
  value never points to a free cell.
- `dropVal` of a closure value does nothing.
- A call of the closure gives the frame of the body a view `(env, cells)` for its `Env`
  local. A read of `copy env.i` reads cell `i` of the view.

The proof:
- **The value.** `FnVal` takes `.closure c cells [] h` with `clo c` in the sources, all
  captures of `c` `Kept` of a whole local `x_j` of the maker, and one cell for each
  capture: cell `j` is the cell of `x_j` in the frame, `x_j` has a value, and the kind of
  `x_j` is the kind of field `j` of the environment (`envKind`, from `tys.envs`). Step A
  takes captures of a flat kind (the kinds of M5), so a closure value is data for
  `dropVal` and `treeBufs`.
- **The kept local.** So the value of a kept cell has the kind of the field while a
  closure value can read it. A write to the cell of `x_j` comes from the frame: an
  assignment gives a value of the kind of `x_j`. The fragment refuses the steps that
  break it: a move of a kept local (`keptL`, it writes `.moved`), a borrow of a kept
  local, and `Dead x` while a local with a value can hold a closure that captures `x`
  (by the sources of `fnSrcs`). A kept cell that `Dead` takes from the frame is then a
  cell that no closure value of the frame names.
- **The invariant.** `FrameInv.fns` gives these facts. They are facts on the frame and
  the init state, not on the heap, because the values come from `FrameInv.init`. So the
  frames below keep them as they keep their cells (`chain_keep`).
- **The call.** `valueFrame` with `owned = []` moves no value; the frame of the body has
  the view `(env, cells)`. `EnvOk` becomes: the view of the `Env` local has one cell for
  each capture, with a value of the kind of the capture. The body reads `copy env.i` of a
  flat kind, and does not write, borrow or move an environment place (the check).
  A view is not a cell of the frame, so `Disj` and the footprint do not change: the
  callee reads the kept cells and does not write them.

Steps: (A) closure values with kept cells in the frame of the maker (`KeptCell`,
`keptLocals`, `assign closure` with `Kept` operands); (B) the call and the reads of an
environment place in the body; (C) counts and mutations.

As built (part 2):
- Step A0: the IR JSON (version 4) has `tys.envs`, the types of the environment fields
  of each closure (`env_tys` in `weft-sema`); `envSize` and `envKind` read it.
- Step A: `KeptOk` (in `FrameInv.fns`) gives the cells of a closure value: cell `j` is
  the cell of a captured local of the frame with a value of kind `envKind c j`. The
  check refuses a move of a kept local (`opKindM`), `Live` and `Dead` of a local that a
  closure value of an init function local captures (`capFree`), and an init annotation
  that loses a captured local of such a value (`keptClosed`, `Frag.closed`).
- Step B1: the call. `ViewsOk` holds for each frame of the stack (the top frame in
  `StackInv`, a waiting frame in `Waits.views`): each environment local has a view, the
  view has `envSizeB` cells, cell `j` holds a value of kind `envKindB j`, and each view
  cell is a cell of a frame below and not a cell of the frame. A step of a frame keeps
  it (`views_keep`): the step does not change the cells of the frames below. A call of
  a closure value gives the callee the cells of the value as its views (`views_entry`,
  `run_callClosure` with the capture cells); the check gives `cb.kind = .Closure c`
  (`CalleeEnv`), and the arguments move no kept local (`has_initOps`), so the cells
  keep their values. An item call needs a callee with no environment field.
- Step B2: the reads. `l = copy env.j` reads cell `j` of the view
  (`run_readOperand_view`); `opKindV` gives it the kind `envKindB j`, and `rvKindV`
  takes it in a use, a unary and a binary rvalue (`env_assign_step`). The frame has no
  cell and no value for the environment local, so the checks of the analyses in `Frag`
  (`CellsOkE`, `InitOkE`) skip the uses of the environment local at a statement
  (`envOps`); the terminators keep their uses.
- Counts after part 2: 359 bodies in the scalar fragment (356 before), 281 in the program
  fragment (278 before). Most closures of the corpus that `assign closure` still refuses
  have `ByMove` or `ByRef` captures; the next parts take them.

### 4.4i M7 design, part 3: captured references

What still stops closures after part 2 (the first refused closure of each body of the
corpus IR, `weftir why` with the env field types): a `Kept` capture of a reference local
(about 160 bodies), a `ByRef` capture (about 85), a `Kept` capture of a function value
(about 50), and `Cap` and `Kont` captures (M9). In the closure bodies the reads are
`copy (*env.j)` and `&(*env.j)` (`assign ref field.deref`, about 240 bodies).

Part 3a takes `Kept` captures of shared reference locals:
- **The field.** `envRefKind c j`: field `j` of the environment is a shared reference
  `&T` with `T` of a flat kind `k` (the kind that `refKindOf` gives a local of type
  `&T`). `KeptOk` takes a captured reference local `x` with `refKindOf x = envRefKind j`.
- **The maker.** A kept reference local stays a reference local of the frame: it keeps
  its value while a closure value can read it (`keptClosed`, `capFree`, no move of a
  kept local, also not as an argument), and its target keeps its value by the rules of
  M6 (`freeOf`: no write, move or end of a target while a reference local to it has a
  value). So `FrameInv.refs` gives `RefAt` for it when the closure is called.
- **The view.** For a reference field, cell `j` of the view holds `.ref ⟨b, ps⟩` with a
  value of kind `k` at the path, and `b` is a cell of a frame below the callee (the
  second form of `RefAt`). `ViewVals` gets this form; `views_keep` keeps it, because a
  step of the callee does not change the cells of the frames below.
- **The reads.** `copy (*env.j)` reads through the reference (`opKindV`). `r = &(*env.j)`
  gives a local reference `r` the same reference: `RefAt` with a target below the
  frame, as for a reference parameter (M6). A write through such a reference is out of
  the fragment (`derefAssignOk` takes only targets of the frame).

Part 3b takes `ByRef` captures: `mkClosure` puts a copy of the reference in a new
capture cell that no frame owns and nothing frees. The reference must stay good while
the closure value can be called, so a function local whose sources capture references
counts as a reference holder of their targets (`targets`), and `freeOf` refuses a write,
a move or an end of a target while such a local has a value. Part 3c takes `Kept`
captures of function values (sources of the env field from the maker).

**As built (part 3a).**
- The shape of a field is `EnvF` (`val k` or `ref k`, `envField`); `LocalFits x e` says
  that local `x` has that shape (`kindOf` or `refKindOf`). `KeptOk` and `cloOpsOk` use
  them. `kill_inv` takes a local with no field shape, or a local that is not kept.
- `ViewVals` gives each view cell a `FieldVal`: a value of the kind, or `.ref ⟨b, ps⟩`
  with `PartOk k ps` at `b`. `ViewsOk.refs` says that `b` is a cell of a frame below and
  not a cell of the frame. A statement step gets this as `ViewRefs` (with
  `s.frames.tail`), from `ViewsOk` and the frame list of the stack.
- `opKindV` reads `copy (*env.j).js` (`run_evalPlace_viewDeref`, `valOk_path`).
  `envRefOk` takes `r = &(*env.j).js` (`env_ref_rv_step`: the second form of `RefAt`);
  `ref_assign_of` is the part of `ref_assign_step` that both use.
- `refArgOf` refuses a move of a kept reference local (`move_ref_inv` needs
  `keptL r = false`, because a closure value can still read the cell).
- Yield: +2 bodies (361 scalar, 283 program). In the corpus most reference fields
  point to a `Vec` (205 reborrows) or to a struct that is not flat (72), and the largest
  group of refused captures is a `ByRef` capture of a `Vec` (238 operands). So the next
  step is `ByRef` captures, with a `Vec` target (a receiver form of the view).
- Mutations m7x-m7za.

**As built (part 3b, steps 1 and 2).**
- Step 1: `OwnInv` says that a capture cell (`s.capture`) is not a cell of a frame
  (`capC`) and not a buffer of a cell (`capB`), and that the capture table has a flag for
  each address (`csz`). Each step that changes the heap keeps these fields. Part 3b
  step 3 needs them, so that a step keeps the capture cells of a closure value.
- Step 2: a field of an environment can hold a reference to a `Vec` with flat elements
  (`EnvF.vref`, `envVRefKind`). Its `FieldVal` is `.ref ⟨b, []⟩` with a `Vec` at `b`.
  `ViewsOk.refs` and `ViewRefs` now take each field that holds a reference
  (`EnvF.isRef`). A kept capture of a receiver local fits such a field (`LocalFits`).
- A call of a function local asks a value in each target of each kept receiver
  (`ProgFrag.callv`, `callB`), so that the view cell points to a `Vec` at the call.
  `Vec.push` and `Vec.len` do not move a kept receiver (`pushB`, `lenB`).
- A receiver can point to a `Vec` cell of a frame below (`VRefBelow`, the second form of
  `FrameInv.vrefs`). The statement `r = &(*env.j)` makes such a receiver
  (`envVRefOk`, `env_vref_assign_step`). `vref_target` gives the target cell of a
  receiver of either form to `push_step` and `len_step`.
- `Vec.push` through such a receiver changes the buffer of a cell of a frame below. So
  the footprint of a step of the top frame (`stack_frame`) now lets the step change the
  buffers of every cell, not only the buffers of the cells of the frame. No invariant of
  a frame below reads the elements of its buffers (element reads are M11).
- Yield: 373 bodies in the scalar fragment, 293 in the program fragment (83 with a
  call), up from 361 and 283. Mutations m7zb-m7ze; m6j follows the new `pushB` line.

**As built (part 3b, step 3).**
- The IR makes a `ByRef` capture of a `Vec` as `_3 = &_1; _2 = closure c0(move _3)`.
  The machine puts the value of `_3` (the address of the `Vec`) in a new capture cell.
- A closure value keeps, for each `ByRef` field, a capture cell that holds the value of
  a receiver to the `Vec` (`CapOk`, the second form of each field in `KeptOk`). The
  receiver has the targets of the moved local, and they are targets of the function
  local. `CapOk` is kept by each step (`CapOk.keep`, `CapOk.storeCell`); `inv_keep`,
  `views_keep` and `chain_keep` now also keep the capture flags.
- `targets` now has edges into function locals: from the function local or the
  receivers that the assignment copies, moves or captures (`refEdges`). So `freeOf`
  refuses a `Live`, a `Dead` or a move of a target while the function local has a
  value, and a copy or a move of a function local must keep its targets.
- `cloOpsOk` takes a `Move` of a whole receiver for a `ByRef` field: the receiver has a
  value, is not kept, is free (`freeOf`), has the type of the field, and its targets are
  targets of the function local. The moved locals are distinct.
  `run_mkClosure_cap` and `inv_capFold` give the closure value and the invariant.
  `own_capAlloc` keeps `OwnInv` when a capture cell is made.
- A call of a function local asks a value in each target of the callee local (`callB`,
  `ProgFrag.callv`), so a `ByRef` capture cell points to a `Vec` at the call
  (`ViewsOk.cells` takes a capture cell).
- Yield: 376 bodies in the scalar fragment, 296 in the program fragment (86 with a
  call). Mutations m7zf-m7zk; m7c, m7d, m7p and m7zb follow the changed lines.

### 4.4j M7 design, part 4: function values as arguments

A function value goes to a function parameter of a callee (`run(f)` with
`fn run(f: fn()) { f() }`). The callee calls it as the value of a function local, so
the parameter needs sources.

- The sources of a parameter come from its function type: `Tys.pars` gives, for each
  function type, the sources that the calls of the program give to a parameter of the
  type. `withPars` computes it by rounds (the JSON form has no such field; the machine
  does not read it). The checks do not trust it: `fnEdges` gives each `Param` local of
  function type the sources of its type (`parEdges`), and a call checks that the
  sources of each function argument are sources of the parameter of the callee.
- Step 1: arguments with no capture cell. `ArgsTyped` gets a fourth form: a copy or a
  move of a whole function local whose sources are sources of the parameter, and whose
  closure sources have no environment field (`fnArgB`, `fnArg_safe`). The new frame
  holds a value of the sources of the parameter with no capture cell (`FnArg`, the
  fourth form of `ArgV`), so `FrameInv.fns` holds at the entry.
- Step 2: arguments with capture cells. The capture cells of such a value are cells of
  a frame below the callee, or capture cells; the callee does not change them. This
  needs a third form of a capture cell in `KeptOk` (`KeptBelow`), kept by each step of
  the top frame as `VRefBelow` is.

**As built (part 4, step 1).**
- `FnSrc` moves to `Weft/IR/Syntax.lean`; `Tys.pars` has a JSON form with no field
  (`ToJson Tys` leaves it out, so the round trip of `weftir read` holds).
- The scalar check takes function arguments (`fnArgOk` in `callFrag`).
- Yield: 408 bodies in the scalar fragment (up from 376), 296 in the program fragment
  (no change). The calls that the program check still refuses give closures with
  captures (step 2), or call a function with no body (a native function that runs its
  argument, such as a task), or call a body that is not in the fragment.
  Mutations m7zl-m7zp.

**As built (part 4, step 2).**
- `KeptBelow tys s f c j a`: cell `a` is not a cell of `f`; it is a cell of a frame
  below `f` or a capture cell; it holds a value of the shape of field `j`
  (`FieldVal`), and a reference field points to a cell of a frame below `f`. It is the
  first form of `CapOk`, so `KeptOk` in `FrameInv.fns` takes it with no new field.
  `KeptBelow.keep` keeps it when the step keeps each cell with a value of a frame below
  that is not a cell of the frame, and the capture cells. `CapOk.keep` now asks these
  facts (`htl`, `hc`, `hout`) in place of a `VRefBelow` keep, and a capture cell keeps
  its shape (`Keeps`), not only its value.
- A call of a function local reads `KeptBelow` cells as views (`stack_call_value`).
- A function argument with capture cells: `fnCaps` gives `ArgCapH` for each capture
  cell (a cell of a frame or a capture cell, with a value of the field shape, whose
  cells of the caller frame are cells of protected locals). The protected locals
  (`fnProt`) are the targets of the argument, each kept local and its targets; the
  later arguments of the call do not move them (`ArgsTyped` continues with
  `prot ++ fnProt`). `mapM_read` now says that a read keeps the capture flags, so
  `ArgCapH.pres` carries `ArgCapH` to the end of the reads. The new frame gets
  `KeptBelow` from `ArgCap` (`entry_inv`).
- The check (`fnArgB`) asks: the argument is not protected, the targets of the argument
  and of each kept receiver have values.
- Yield: 408 bodies in the scalar fragment, 298 in the program fragment (88 with a
  call). The function arguments of the corpus now pass the check; the calls that the
  program check still refuses call a body out of the fragment (a closure body with
  other features, a handled body) or a function with no body (a task or a test
  native). Mutations m7zl-m7zs (m7zl, m7zm and m7zp changed for step 2).

### 4.4k M7 design, part 5: closures that own a moved `Vec`

A `ByMove` capture moves a `Vec` into the closure value (`move || consume(v)`). The
closure value owns the buffer; the closure body moves it out of its environment in its
entry call.

- Step A: a closure value can own cells. `treeBufsO` gives the buffers of an owned cell
  that holds a `Vec`; `dropVal` frees them (`freeBufs`, `dropAt` in `Drop.lean`).
- Step B: `ByMove` captures. `EnvF.vec` is the field form of a moved `Vec`; `vecEnv`
  says that a closure source has such a field. The capture step allocates a cell with
  no capture flag; the cell is owned by the function local (`OwnLoose`). A copy of
  such a value, a function argument with it, and a call of a function local with it
  are refused (`fnRvOk`, `fnArgB`, `CalleeEnv`).
- Step C: the closure body. The machine (`valueFrame`) moves each owned cell to a new
  cell of the callee frame; the environment local views it. The entry block of a body
  with a `Vec` field has no statements and ends with a call whose first argument moves
  the field (`move env.j`) to a `Vec` parameter of the same element type.
- Step C4: the caller, `call (move f)()` of a function local that owns cells. Deferred:
  a trial check that takes `move f` as a callee (with no proof) adds no body to the
  scalar or the program fragment of the corpus. The bodies with such a call have other
  refused items (mostly kept function values, effects and tasks).

**As built (part 5, steps A to C3).**
- `StackInv` has a last conjunct `PreMove`: the top frame is not at its entry block, or
  each `Vec` field view of its environment is a loose `Vec` cell (`EntryLoose`,
  `VecLoose` in `EntryMove.lean`: not a cell of a frame, not a capture cell, in no
  buffer list of a cell, and `Loose` as a value).
- `Frag` has three new fields: no block jumps to the entry block (`entry`); a call
  destination is not an environment local (`dests`); the return local is not an
  environment local (`ret`). Terminator uses of environment locals leave the cell check
  (`envOps` filters them as it filters statement uses).
- `EntryArgs` is the second form of the arguments of a call in the program check: the
  entry call moves field `j` (`entryArgsB`, `envMove_safe`, `entryArgs_read`).
  `ProgFrag.vecEntry` (`vecEntryB`) gives the shape of the entry block. `callFrag`
  takes the move (`envVecArgOk`).
- `FieldVal .vec` is `True`; `KeptBelow`, `ArgCap` and `ArgCapH` ask that the field is
  not a `Vec`. `ViewsOk.cells` is per view: a `Vec` field, or a view of no frame cell.
- Limit: the unwinder (`UnwindExit`) drops the owned cells of a frame. After the entry
  call the cells hold `.moved`, so the drop frees nothing. Unwinding is not in the
  fragment (M8); M8 must keep this fact.
- Yield: 412 bodies in the scalar fragment (up from 408), 299 in the program fragment
  (89 with a call).
  205 theorems. Mutations m7zt-m7zw (step B) and m7zx-m7zzd (step C).

### 4.4l M7 design, part 6: captured values in more places

The single-reason refusals of the accepted corpus programs (`weftir why`) that are
closures or function values: calls of values (27 bodies), closure aggregates (24),
function fields of an environment as arguments (23), writes to environment fields (7),
`print` of environment fields (3).

- Step 1: `print` reads environment fields (`showOkV`: an operand of `opKindV` of a
  flat kind; `printV_safe` takes `ViewVals`).
- Step 2: kept function values. A field of function type gets the sources of the
  captured local (a table in `Tys`, computed by rounds and checked at each closure
  aggregate). Reads `l = copy env.j`, calls `call (copy env.j)(..)`, and function
  arguments `copy env.j`.
- Step 3: `call (move f)()` of a closure that owns no cell (a trial with no proof adds
  3 bodies).

**As built (part 6, step 1).** 413 bodies in the scalar fragment, 300 in the program
fragment (89 with a call); over all 420 corpus files (with the programs that the
checker rejects) the gain is 67 bodies in each fragment. Mutation m7zze.

**What M7 leaves (2026-12-12, single-reason refusals of the accepted programs).**
- A call result of function type (`let g = m(); g()`, 18 bodies). The returned
  closures capture cells of the frame that made them, so the kept cells outlive their
  frame. This needs a typing of kept cells that are not frame cells (a heap typing),
  which the M7 design kept out.
- Arguments that read an environment field: an integer field (3 bodies), a non-flat
  struct (8), a reference to a slice (10). The first needs `opKindV` in `ArgsTyped`
  (`mapM_read` takes `ViewVals`).
- `call (move f)()` of a closure that owns no cell (3 bodies).
- Closure aggregates that capture capabilities (13, M9), references to non-flat
  structs (8), or move a linear struct (2, M8).


**As built (part 7, 2026-12-24): flat environment fields as arguments.** A call
argument can be `copy env.j` of a field of a flat kind, when the kind of the field is the
kind of the parameter (a new case of `ArgsTyped`, `envArgB`). The read of an argument
must keep the values of the view cells, so `mapM_read` takes `EnvArgVals`: each
environment local has a view, and the view cell of a flat field holds a value of the
kind, is not a cell of the frame and is not in the set `O` of the step. A step with a
`Foot` keeps it (`EnvArgVals.keep`, with `keeps_valOk`). The stack gives it from
`ViewsOk` (`ViewsOk.envArg`); at the entry call of a closure body that moves a `Vec`
field first, the moved cell holds a `Vec`, so it is not a flat view cell. Yield on the
185 accepted programs: 968 scalar, 707 program bodies (257 with a call), was 959 and 700.
With the `Vec` element shapes (PR 396) on `main`: 1000 scalar, 732 program bodies (264 with
a call) on 187 programs, was 991 and 725.
Mutations me7a (`envArgB` with no kind check), me7b and me7c (`EnvArgVals` with no `O`
part or no cell part). The remaining refusals of this kind are arguments that move a
`ByMove` capture of an owning or linear value (22 bodies).

### 4.4m M8 design, part 1: linear structs in the sequential fragment

A struct of a linear type gets a linear id when it is made (`lins`, a table of states:
live, consumed, aborted). `Consume p` marks the id of the value at `p`.

- The machine as built gives a fault, not UB, for a consume of a value that is consumed
  or aborted, and `Safe` takes a fault as safe. So a proof of `Safe` says nothing about
  `ub_linear` (section 3). Part 1 adds an error class for the linear faults
  (`.linear msg`): `Safe` takes it as UB, and the differential runner takes it as the
  fault of the interpreter (the output does not change).
- Shapes: `VTy.lin a ks`, a linear struct with the shapes `ks` of its fields. It is not
  flat, so a copy of it is refused.
- Invariant `LinIds s`: each linear id in a value of the heap, of a frame or of an
  operand that a step holds is less than `s.lins.size`. The table only grows, and a new
  id is the old size.
- The state of an id (live or not) needs the facts of E3 (each linear value is consumed
  exactly once on each path). The Lean form: the init analysis of a linear local is
  the state of its id (live while the local has a value, consumed after `Consume`),
  as `Init.lean` does for values; a move hands the id to the new place.
- Step 1: make, move and read fields of linear structs (no `Consume`): only `LinIds`.
- Step 2: `Consume` of a linear local with a live id (the init state says the local has
  a value; each live id belongs to one place: `LinOwn`).
- Step 3: the unwinder and `on abort` (cleanup blocks, `UnwindExit`, `UnwindValue`),
  with the owned cells of a frame (part 5 of M7).

**As built (part 1, step 0).** No new `Stop` class: `linFault` gives UB with a message
that starts with `linearTag` (a new class changes each proof that splits on `Safe`).
`not_safe_linFault` says that `Safe` excludes it. The differential runner takes UB on a
rejected program as a match, so the comparison does not change (160 of 160 the same).
A leak of a live linear value is not a stop of the machine; E3 for leaks needs a
check at the end of the run (step 2). Mutation m8a.

**As built (part 1, steps 1a and 1b).**
- `VTy.lin a ks`: `ValOk` asks a linear id; `noVec` is false, so the shape is not flat
  and no copy reads it. `isAgg` and `ownOk` take it, so a linear local is an owning
  local (`FrameInv.owns` holds its shape). `linOf` asks that the fields have no `Vec`.
- A struct with a linear id is data (`Data`, `treeBufs`, `freeBufs`): `dropVal` frees
  nothing for it. The owning case of `CellVal` asks data (no owning local holds other
  values yet), so a store to an owning local drops data (`CellVal.flat'`).
- `l = T { ops }` (`linAssignOk` in `assignOk`): `linRv_safe` (the state changes only
  in `lins`), `inv_lins`, `storeOwn_inv`, `lin_assign_step`.
- Yield: 424 bodies in the scalar fragment (up from 413), 308 in the program fragment
  (90 with a call). 213 theorems. Mutations m8b, m8c.

**As built (part 1, step 1c).**
- `linOf` and its lemmas move to `OwnOf.lean`, so that `Entry.lean` can use them.
- Arguments: `ArgsTyped` gets a fifth form, a move of a whole linear local for a linear
  parameter of the same shape, with `freeOf` (no reference with a value points to the
  local). `ArgV` gets `LinArg`. `move_lin_inv` (from `FrameInv.owns` and `kill_inv`
  with `notFits_of_own`) and `linArg_safe` read it. At the entry, a linear parameter
  holds a value of its shape (`FrameInv.owns`).
- Results: `RetOk` gets a third form, a linear result into a linear local of the same
  shape. `stack_return` stores it with `storeOwn_inv`: the old value of the local is
  data, so the store frees nothing.
- `callFrag` takes linear arguments (`linArgOk`) and linear destinations.
- Not done: `l = move x` of a linear local. No accepted body needs it alone.
- Yield: 435 bodies in the scalar fragment, 309 in the program fragment (91 with a
  call). Most callees that take a linear value read its fields and `Consume` it (step
  2). 215 theorems. Mutations m8d, m8e, m8f.

**As built (part 1, step 2).**
- Ids in the ownership invariant: `OwnInv.lid` (the id in a cell has a record) and
  `OwnInv.luniq` (two cells do not hold the same id). A store takes `LinOk` (the id of
  the new value is in no other cell). The loose values of a call (`Loose`) hold distinct
  ids that no cell holds (`LooseIds`).
- Live ids: `FrameInv.owns` says that the id of an owning local with a value is live
  (`LinLive`). `Foot` gets a linear part, `LinFoot`: a live record stays live, or no
  cell of a frame below holds its id. `inv_keep` and `chain_keep` take `LinKeepAt` for
  the cells they keep (by default the linear table is the same); `linKeep_below` gives
  it from `LinFoot` for the frames below a step. A call reads its arguments with the
  same table (`mapM_read`), so a linear argument is live at the entry (`LinArg`).
- `Consume l` of a whole linear local with a value (`stmtFrag`): `consume_step`. The
  record is live, so there is no linear fault. The machine sets it to consumed and
  keeps the value in the cell. The init analysis kills the local (`StmtKind.initOps`),
  so a second `Consume` is not in the fragment. `kill_lin_inv`: no closure keeps a
  linear local. By `luniq`, the other cells keep live ids.
- Field reads: `projKind` reads the fields of a linear struct shape.
- Yield: 476 bodies in the scalar fragment (up from 435), 352 in the program fragment
  (95 with a call). 217 theorems. Mutations m8g, m8h, m8i.

### 4.4n M9 design, part 1: `handle`, `perform` and `resume` of `once` operations

The rest of M8 (the unwinder and `on abort`) moves to M9: in one task, only an effect
abort (a clause that ends with a fresh continuation), a failed task, a timeout or a
cancel starts an unwinding. A trial that takes `Handle` alone (the handled body in the
set, no upvar locals) adds 80 bodies to the scalar fragment and none to the program
fragment: each handled body, or a body that it calls, performs. So part 1 takes the
three terminators together.

Corpus (the 176 accepted files): 124 handlers (21 `multi`), 125 clauses (61 with a
`Resume`, 108 with no upvar local), 83 handled bodies with no upvar local.

The machine (section 8 of `docs/ir.md`, `Machine.lean`):
- `Handle h`: the site waits at the terminator; a `handle id clauses outer` mark goes
  on the stack, then the frame of the handled body, with `.cap e id` in its `Cap`
  local. The upvar locals of the handled body take the cells of the site (`bindsFor`).
- `Perform`: `findHandler` finds the mark of the innermost handler of the effect in the
  handlers of the frame. The frames from the top to the mark become continuation `k`
  (state fresh). A `clause k` mark and the frame of the clause go on the stack; the
  `Kont` local holds `.kont k`.
- `Resume`: the clause frame waits; the frames of `k` go back on top of it.
- A value that comes to a `handle` mark passes down (`deliver`). A value that comes to
  a `clause k` mark ends `k`: if `k` is fresh, the frames of `k` unwind (`.unwind`).

Invariant (`StackInv`, generalized):
- The stack is a sequence of segments. A segment is a code frame on top, the code
  frames that wait at a call below it, and at its bottom a `handle` mark over a site
  that waits at `Handle`, or a `clause k` mark over a site.
- `ContOk k`: a fresh continuation holds a segment whose top frame waits at `Perform`
  and whose bottom is the `handle` mark of the handler. Its cells are cells of the
  state: `IsCell` also reads the frames of the fresh continuations, so the ownership
  invariant (`OwnInv`) and `luniq` hold for them, and a step of the top frame keeps
  them (`Foot`, `LinFoot`).
- The clause of a fresh continuation `k` is on the stack over its `clause k` mark.

Steps:
- A. `IsCell` and `Chain` with marks and fresh continuations; `Handle` of a handled body
  with no upvar locals and no `perform` (the frame returns through the mark).
- B. `Perform` with arguments of the fragment that are data (no reference into a frame
  of the continuation), `Resume` with data. The clause body must resume on each path to
  its `Return`: `Resume` kills the `Kont` local (it is `once`), and `Return` needs the
  `Kont` local out of the init state. So no clause of the fragment ends with a fresh
  continuation, and no unwinding starts.
- C. Upvar locals: a site cell that an upvar local names is lent to the handled body
  (or the clause) while the site waits, as an argument by reference.
- D. Clauses that do not resume (the unwinder, cleanup chains, `UnwindValue`, `on
  abort`, the end of M8). E. `multi` (copies of frames, part 2).

As built (step A):
- A capability is data of shape `VTy.cap e` (`ValOk`: `.cap e id` with the effect `e`).
- `Chain` (`Stack.lean`) lets a `handle` mark stand between a frame and the frame that
  waits below it. The waiting frame is at a `Handle` with no arguments (`WTerm`); the
  `Return` of the handled body goes through the mark (`deliver_handle`, `stack_return`
  with a `MarkList` of at most one mark). A mark has no cell (`inv_marks`).
- `Handle.lean`: `run_handle` gives the state after a `handle` of a handled body of
  `HandledOk` (no parameter, one `Cap` local, no `Kont` local, no upvar local, no
  environment) whose clause bodies have no upvar local. `handle_entry` gives the frame
  invariant of the handled body at its entry: it reuses `entry_inv` on the body with
  no `Cap` local (`noCaps`), then `live_inv_st` and `store_inv` for the `Cap` local.
- `stack_handle`: a `handle` keeps `StackInv`. `ProgFrag.handle` is the condition on
  each `Handle` of the program fragment; `handleB` (`handleB_sound`) checks it.
- `TailSub` replaces the equality of the frames below the top frame in the keep
  lemmas of `Inv.lean`: a step can put a mark on the stack.
- Mutations m9a to m9c. Counts: 570 bodies in the scalar fragment (a `Handle` is a
  terminator of the fragment), 352 in the program fragment (each handled body performs,
  so no program body comes in before step B).

As built (step B.0): `IsCell` also reads the frames of the continuations (`contFrames`),
so `OwnInv` holds for them. `Calm` keeps the continuations; the tactic `conts_eq` is its
default proof. `StackInv` is `StackInv0` and "no frame in a continuation".

As built (step B.1): the shape `VTy.kont` is the shape of a continuation type. It is not
flat (`noVec` is false), so a statement does not read, move or write a continuation
local. A continuation value is data (`dropVal` frees nothing). `kontOf l` tells if `l`
is a continuation local. The new field `FrameInv.konts` (`KontsAt`): each continuation
local in the init state holds `.kont k` with `k < s.conts.size`. The field `init` does
not apply to continuation locals. `inv_keep` and `chain_keep` take the new autoParam
`s.conts.size ≤ s'.conts.size` (tactic `conts_le`). No change of the fragment counts.

Design of step B (decided 2026-12-12):
- The virtual stack: the frames of a fresh continuation `k` sit between the `clause k`
  mark and the frame below it. A parked frame keeps the frame invariant of the state
  with the virtual frames below it; a step of the clause keeps them (`Foot`: they are
  not cells of the clause frame, and the clause frame has no reference to them).
- A `resume` moves the parked frames on top of the clause frame: the frames below each
  parked frame only grow (`TailSub`).
- A `Kont` local holds `.kont k` (`VTy.kont`), and `k` is a continuation of the state
  (a new field of `FrameInv`: the continuations only grow). Only the `Kont` local of a
  clause body has the kind; no statement reads or writes it.
- At most one continuation is fresh: a clause body, and each body that it calls, has no
  `perform` and no `handle`. So a `resume` of a fresh continuation resumes the
  continuation of its own clause; a `resume` of another one is a fault.
- A clause resumes on each path to its `Return` (a check on the blocks: no block from
  which a `Return` is reachable with no `Resume` is the entry). At a block from which a
  `Return` is reachable with no `Resume`, the continuation of the clause was resumed. So
  the `Return` of a clause does not abort the continuation (no unwinding).
- The handlers of a frame (`henv`) and the `handle` marks agree: a mark with id `n` has
  the clauses of a handler of the fragment, each pair `(e, n)` of an `henv` names the
  effect of the handler of that mark, and each id is below `nextId`. So `findHandler`
  finds a clause of the fragment. With no mark, a `perform` of an effect that is not a
  standard effect is a fault.
- A `perform` gives data arguments (the shapes of the parameters of the clause) and
  waits for a value of the shape of its destination; the check compares each `perform`
  of `(e, op)` with each clause of `op` of each handler of `e`.

First cut of step B.2 (decided 2026-12-12). In the corpus, 2 programs have only clauses
that resume at the start of the clause, and 20 more have clauses with statements before
the `resume` in the entry block. So the first cut takes these clauses:
- The entry block of a clause body ends with `resume` of its `Kont` local. Its statements
  are statements of the fragment (no call: a call is a terminator). So while the
  continuation of the clause is fresh, the clause frame is the top frame, at its entry
  block, directly above its `clause` mark. The other continuations of the state hold no
  frame.
- The stack invariant has two forms: no fresh continuation (the chain of step A, with
  the rule for a `clause` mark of a continuation that has resumed), or one fresh
  continuation `k` whose parked frames `P` give the chain `P ++ fs` (the stack at the
  `perform`), with the clause frame on top of `.clause k :: fs`.
- A statement of the clause keeps the parked frames: their cells are cells of the state
  (`IsCell` reads `contFrames`) and not cells of the top frame.
- `perform` of a `once` operation of an effect that is not a standard effect, with data
  arguments; `findHandler` finds the clause from the chain (the ids of the marks go down
  and are below `nextId`).
- `resume` of the fresh continuation puts `P` on top of the clause frame, which waits at
  its `resume` for the result of the handled body (`WTerm`), above the resumed `clause`
  mark (`ClauseDone`).

As built (step B.2, parts 1 and 2):
- `Calm` keeps the next handler id from getting smaller, and keeps the continuations up
  to `ContsSame` (the same frames and kind; the state stays, or a continuation that is
  not fresh is dropped). The frame lemmas take `ContsSame` (tactic `conts_same`).
- `Chain` carries the handlers of each frame: a code frame has the handlers of the frame
  above it; a `handle` mark adds one handler (`MarkOk`: the mark is of a `handle` of the
  fragment, its id is below `nextId` and above the ids of the outer handlers). A closure
  keeps the handlers of the frame that made it (`KeptOk`, `FnArg`, `ValCall`), so a call
  keeps the rule.
- `Chain` has a rule for a `clause` mark of a continuation that has resumed and holds no
  frame (`ClauseDone`): the frame below waits at the `handle` for the clause body.
  `MarkList` has the clause mark; `deliver_clause` drops the continuation, and
  `stack_return` goes through the mark. `WTerm` has a frame that waits at a `resume` for
  the handled body.

As built (step B.2, part 3):
- `StackInv` has two forms: `StackInv0` with no fresh continuation (`NoFresh`: each
  continuation is resumed or dropped, holds no frame and is `once`), or `FreshInv`. In
  `FreshInv` the top frame is a clause frame at the entry block of its body, and the
  block ends with a `resume` whose argument has the shape `vk` (`ResumeAt`). Below it are
  the clause mark of continuation `k` and the frame that waits at the `handle`. `k` is
  the only fresh continuation; it holds the parked frames: the frame that waits at the
  `perform` (`Parked`, a value of shape `vk` goes to its destination), then the frames
  and the `handle` mark, which make a chain down to the frame at the `handle`. The frames
  of the stack and of the continuation have no cell in common.
- `LinFoot` keeps the live linear ids of the cells of the continuation frames too, and
  `stmt_at` (a statement step, split from `step_at`) keeps the frame at its block. So a
  statement of the clause keeps `FreshInv` (`stack_fresh_stmt`, `fresh_below`). The
  `resume` at the end of the block is not yet of the fragment, so `stack_step` has no
  other step in the fresh form.

As built (step B.2, part 4):
- `callFrag` takes a `resume` of a whole continuation local with a value, whose argument
  has a shape and whose destination is a whole local. `ProgFrag.handle` adds a check of
  each `resume` of a clause body (`resumesB`): its destination fits the result of the
  handled body (`RetOk`). `MarkOk` names the handled body of the mark, and `FreshInv`
  says that the clause body is a clause of the mark.
- A step of a task keeps `Steady` (the view of the scheduler and the flow), not `Calm`:
  a `resume` changes the continuations.
- `stack_resume`: the `resume` of the fresh continuation in the fresh form. The argument
  goes to the parked frame at the `perform` (`deliver_drop`), which goes on at its next
  block. The clause frame waits at its `resume` for the handled body, below the `handle`
  mark of the parked frames and above its resumed `clause` mark (`chain_ins`). After it
  no continuation is fresh (`noFresh_resume`). A `resume` of another continuation is a
  fault (`safe_resume_done`), and so is a `resume` with no fresh continuation
  (`stack_resume_done`).
- Mutations m9d (no `RetOk` check of a `resume`), m9e (no `Kont` shape of the
  continuation local), m9f (no value in the continuation local).
- Not done yet: the `perform` step (part 5). Until then, no program has a fresh
  continuation, and the yield does not change.

As built (step B.2, part 5):
- The machine finds the mark of a handler with the pure function `findH` (the old
  `findHandler` loop, with the same behavior; the differential runner sees no change).
  `findH_some`: the mark is the first mark with its id on the stack, of a handler of
  the effect in the handlers of the frame, and the clause is a clause of the mark.
- `chain_find`: in a chain, the first mark with an id of the handlers of the top frame
  is the mark of a handler of the effect (`MarkOk`, the ids of the handlers decrease).
  The frame below the mark waits for each clause body of the handler (part 5a).
- `Clause.lean`: `ClauseOk` (a clause body with parameters, no capability local, one
  continuation local `kl` of the continuation shape, plain locals, no reference to `kl`
  with a value at the entry), `run_mkFrameKont`, `clause_entry` (the frame invariant of
  the clause frame at its entry, with the cells `cEntryC` and the values `cEntryI`),
  `run_perform`.
- `ProgFrag.perform` (check `performB`): a `perform` through a whole capability local
  with a value, of a `once` operation of an effect that is not a standard effect, with
  arguments of shapes and a destination of a shape `vk`. Each clause of each handler of
  the effect for the operation has a body of the fragment of `ClauseOk`, with parameters
  of the shapes of the arguments, whose entry block ends with a `resume` of an argument
  of the shape `vk` (`ResumeAt`). `callFrag` takes the `perform`.
- `stack_perform` (`Perform.lean`): the step from `StackInv0` with no fresh
  continuation at a `perform`. With no mark, the operation goes to the root handlers:
  a fault for an effect that is not standard (`safe_rootOp`). A capability whose mark
  is not on the stack is a fault. Else the frames from the mark up become the fresh
  continuation (the parked frame `Parked`), and the clause frame goes on top of a clause
  mark: `FreshInv`. `stack_step` is in `Perform.lean` and takes the `perform` case
  first.
- Mutations m9h (a standard effect), m9i (a `multi` operation), m9j (a reference to the
  continuation local at the entry), m9k (no `resume` at the end of the entry block),
  m9l (arguments of other shapes).
- Counts: 629 bodies in the scalar fragment, 398 in the program fragment (98 with a
  call).
- What part 5 leaves: a clause body with a call or a branch before its `resume`, a
  `perform` with no capability local (`.Row`), `multi` operations, upvars of clause
  bodies (step C), and the unwinder (step D).

### As built (step B.2, part 6: a `perform` through an effect row)

- A `perform` can name its effect with an effect row (`CapOperand.Row e`), with no
  capability local. `capEff` (`Block.lean`) gives the effect of the operand: the row, or
  the effect of a whole capability local with a value. `CapAt` is its meaning, and
  `capEff_sound` proves it. `capOps` gives the cell operations of the operand.
  `callFrag`, `ProgFrag.perform` and `performB` use them.
- `performRest` takes the capability id as an `Option`, as the machine does: with no
  capability, there is no check of the mark. `run_perform_row` is the run of the
  terminator for a row. `stack_perform` does the two cases first, then goes on as before.
- Mutations m9m (a field of a capability local) and m9n (a result into a field).
- Counts: 664 bodies in the scalar fragment, 410 in the program fragment (103 with a
  call). `weftir why` now gives the `perform` reasons: 17 bodies first stop at a
  capability field.

### Plan of step D (the unwinder)

`weftir pwhy` (part 6) gives the first reason why a body of the scalar fragment is
out of the program fragment. The reasons of M9 are: `Fail.fail` with no handler (10
bodies), `multi` operations (10), `Log` and `Clock.now` (7), clause bodies that do not
resume at the end of their entry block (8). Each body of the corpus has a cleanup block
(the `UnwindExit` block), and 798 of 1268 bodies have a terminator with an unwind
successor. So each unwinding runs cleanup chains. Parts:

1. Cleanup blocks in the scalar fragment: a frame in chain mode (`chain = true`) at a
   cleanup block runs `Dead`, `Goto`, `UnwindValue` and `UnwindKont` of locals with no
   live linear value and no fresh continuation, and `UnwindExit` (the frame ends, its
   cells are freed, and nothing goes to the unwinding). The analyses already annotate
   the cleanup blocks: their edges are in `succs`.
2. The stack in an unwinding (`UnwInv`): an `.unwind fs [] after true []` frame whose
   frames `fs` are code frames that wait at a terminator of the fragment, with a chain
   down. `unwindStep` and `unwindFrame` keep it, and the last step does `after`.
3. `Fail.fail` with no handler (`rootOp`, `abortTask`), and the end of the task
   (`finishTask`).
4. Clauses that end with a fresh continuation (`dropNow`: its frames unwind).
5. Live linear values at an unwinding: `on abort` (`runOnAbort`), and the `linFault`
   UB is excluded by a check that each linear local live at an unwind successor has an
   `on abort` function.

### As built (step D, part 1)

- `CellVal` says more: the cell of a local that is not an owning local, a `Vec` local or a
  function local holds data with no linear id (`NoLin`). Only an owning local holds a
  linear id. So `extractLinear` takes nothing out of such a value
  (`run_extractLinear_noLin`).
- `UnwindValue` of a whole local of a flat shape with a value is in `stmtFrag`; it keeps
  the state (`run_unwindValue`).
- `Unwind.lean`: `CFrag` (the cleanup blocks of a body are of the fragment, and, as a first
  cut, the body has no `Vec`, owning or function local), `AtC` (a frame in chain mode at a
  cleanup block), `stmtC_at` and `gotoC_step` (the steps of such a frame; the statement
  step is `stmt_gen` in `Block.lean`, which `stmt_at` also uses), and `run_unwindExit`
  (`UnwindExit` ends the frame as a `Return` does, `popState`, and the unwinding below it
  gets no value).
- `weftir cwhy`: the cleanup blocks of the bodies of the program fragment. Of 410 bodies,
  355 have cleanup blocks of the fragment; 204 of them also have no `Vec`, owning or
  function local.
- Mutations m9o (an `UnwindValue` of a local with no value) and m9p (`NoLinD` with a
  linear id).
- Not yet: a check of `CFrag` in `progFragB` (it comes with part 2, with its mutations).

### Design of step D, part 2 (the light invariant of an unwinding)

`IsCell` reads the code frames of the stack and of the continuations. The frames of an
`.unwind fs ..` frame are neither, so after `abortTask` their cells are not cells of the
state, and `FrameInv` (with `OwnInv` and `RefAt`) does not hold for them. Part 2 does not
change `IsCell`. A cleanup block of the first cut has only `Dead` and `UnwindValue` of a
whole local, and ends with a `Goto` to a cleanup block or `UnwindExit`. These steps read
no reference and write no cell: they drop and free cells. So an unwinding needs a light
invariant (`UnwInv`), not `FrameInv`:

- The frames: `[.unwind fs [] after pre []]`, or `.code g :: [.unwind ...]` with `g` in
  chain mode at a cleanup block of the first cut. `W` is `g` (if there is one) then `fs`:
  code frames and `handle` marks.
- `OwnInv` of the state with the frames `W` (`{ s with frames := W }`), and
  `List.Pairwise Disj W`: the cells of all frames of `W` are trees, with disjoint buffers,
  and no two frames have a cell in common.
- Each cell of a code frame of `W` holds a value with no linear id (`NoLin`): the first
  cut takes bodies with no `Vec`, owning or function local (`CFrag.plain`).
- Each code frame of `fs` that waits at a terminator with an unwind successor `p` comes to
  a cleanup block `p` of the first cut. Each code frame of `W` owns no closure cell
  (`owned = []`).
- The task facts that `finishTask` needs (the current task, no blocked task).

Steps: `Dead` (`endCell`: drop and free a cell of `g`), `UnwindValue` (no change),
`Goto`, `UnwindExit` (`run_unwindExit`), and `unwindStep`: a code frame with a pad goes
on the stack in chain mode; a code frame with no pad frees its cells; a `handle` mark
does nothing; at the end, `after` runs (`finishTask` for an abort of the task). The
`StackInv` of the stack gets a third case, `UnwInv`. Part 3 enters it from `rootOp` of
`Fail` (`abortTask`), from a stack of `StackInv0 ∧ NoFresh` whose bodies are of the
first cut.

### As built (step D, part 2)

- `Weft/Safety/UnwindInv.lean`. `FramesU env s W`: `OwnInv` of the state with the frames
  `W` on the stack (`virt`), `List.Pairwise Disj W`, each frame a code frame of `FrameU`
  (a body with light cleanup blocks, `LightBody`; no copy region; `owned = []`; each cell
  holds a value with no linear id; no two locals with one cell) or a `handle` mark, and no
  continuation with frames. `FramesU` does not read `s.frames`, so a change of the stack
  keeps it.
- `UnwInv`: the stack is `[.unwind fs [] after pre []]` with `FramesU s fs`, or
  `[.code g, .unwind fs [] after true []]` with `g` in chain mode at a cleanup block
  (`ChainAt`) and `FramesU s (g :: fs)`.
- The steps: `dead_U` (`Dead` drops and frees the cell; the real state has `OwnInv`
  from the virtual one, `own_real`), `unwindValue_U` (no change), `run_goto_chain`,
  `run_unwindExit` with `framesU_pop` (the frames below keep `FramesU` after the own cells
  of the frame are dropped), `run_unwindStep_frame` (no child task:
  `run_childrenIn_nil`), `run_unwindFrame_pad` (a frame with a pad goes on the stack in
  chain mode, `chainOf`) and `run_unwindFrame_free` (a frame with no pad, `NoPad`, frees
  its own cells). `unw_stepA`, `unw_stepB` and `unw_step`: each step before the end of
  the unwinding (`UnwEnd`) has no UB, keeps `UnwInv` and is `Steady`.
- The Bool check `lightBodyB` (`lightBodyB_sound`). `weftir cwhy` marks the bodies:
  368 of the 410 bodies of the program fragment are light; the other 42 have
  `UnwindKont` (part 4).
- Mutations m9q (`lightBlockB` takes any terminator), m9r (`FramesU` with no `disj`) and
  m9s (`UnwindValue` of a field is light).
- A change of the design: `StackInv` gets its third case in part 3, with the entry of the
  unwinding (`rootOp` of `Fail`, `abortTask`) and its end (`finishTask`), because the end
  of the task needs the task facts and the scheduler proof (`Run.lean`) reads the stack
  (`stack_code`). Part 3 also checks that the cells of the stack hold no linear id at the
  entry (bodies with no owning, `Vec` or function local, or values with no linear id).

### As built (step D, part 3)

- The clause mark of a continuation that is not fresh is a mark of an unwinding
  (`MarkU`; `run_unwindFrame_clause`: the unwinder drops the continuation). Each frame of
  the stack owns no closure cell: `Waits`, `Parked`, `StackInv0` and `FreshInv` have
  `owned = []` (the frames of the fragment come from item calls and calls of closures
  with no owned cell).
- `UnwInv` is now `UnwInvA env after s`: the `after` of the unwinding is a parameter, and
  the steps keep it. `UnwF env s`: an unwinding that ends the task (`.finish r`).
- The entry (`Fail.lean`). `ProgFrag.perform` is a disjunction: a `once` operation of an
  effect that is not standard (as before), or `FailOk`: a `perform` of the standard
  effect `Fail` that no handler of the program takes, whose argument shapes have their
  definitions in the type table (`adtsInL`), in a program whose bodies are all
  `Abortable` (light cleanup blocks, and no `Vec`, owning or function local: `plainL`).
  The Bool checks are `performUserB`, `failB` and `abortB`. `safe_rootOp_fail`: the root
  handler makes the text of the argument (`showVal_safe`) and aborts the task.
  `chain_U` and `waits_U` give `FrameU` for the frames that wait, `frameInv_U` for the
  top frame, and `fail_framesU` gives `FramesU` for the whole stack. `stack_perform` now
  ends in `FreshInv` or `UnwF`.
- The end (`Task.lean`). `unwEnd_safe`: the last step of an unwinding with `.finish r`
  ends the task (`finishTask`, a task with no scope); `Ended` has any task result.
- `StackInv` (now in `Perform.lean`) has a third case, `UnwF`. `stack_step` takes the task
  facts and `¬ UnwEnd s`; `task_step` takes `t.scope = none` and does the end. In
  `Run.lean`, `stack_sim` and `stack_live` replace `stack_code` (an unwinding holds code
  frames and marks), and `Fin` and `InQ` accept each task result (`mainProg` faults on a
  failed task: no UB).
- Mutations m9t (`FailOk` with no `Abortable`), m9u (no `adtsInL`) and m9v (no check of
  the handlers); m9h, m9i and m9n now change `performUserB`.
- Yield: no new body yet. `weftir pwhy` gives the `Fail` reasons: 5 bodies perform `Fail`
  in a program that handles `Fail`, and 5 in a program with a body that is not
  `Abortable` (a `Vec`, owning or function local). Parts 4 and 5 (fresh continuations
  and linear values in an unwinding) make `Abortable` weaker.

### Design of step D, part 4 (an unwinding on top of a stack)

`weftir pwhy` gives only one body whose clause returns before a `resume`. The value of
part 4 is the general form of the unwinding: a part of the stack unwinds, and the frames
below it go on after it. A clause that ends with a fresh continuation, `with_timeout`
(`timeoutUnwind`), a cancel and the failure of a child scope (M10) all have this form.

- The state. `deliver` of the result of the clause frame to the clause mark of a fresh
  continuation `k` takes the parked frames (`takeFrames`), marks `k` dropped (`dropNow`)
  and pushes `.unwind W [] (.deliver v) false []` on `.code g :: fs`, where `g` waits at
  the `handle` and `W = f0 :: Q ++ [handle mark]`.
- The invariant `UnwInvR env after rest s`: `UnwInvA` with the frames `rest` below the
  unwinding (part 3 is the case `rest = []`). `FramesU` gets the frames of the whole
  stack: `FramesU env s (W ++ rest)`, so the ownership invariant and `Disj` cover the
  frames of the unwinding and the frames below together. A step of the unwinding keeps
  the cells of `rest` (`Keeps`), so `chain_keep` keeps the `Chain` of `rest`.
- The lemmas of part 2 take the frames of the virtual state apart from the frames of the
  unwinding (`virt s (.code f :: more ++ rest)`).
- The end: `unwindStep` with `fs = []` and `.deliver v` pops the unwinding and delivers
  `v` to `g` (`deliver_handle`/`deliver_code`): the stack is `StackInv0` again. Then
  `checkInterrupt` runs (no cancel, no timeout, no scope in the one-task run: the task
  facts of `task_step`).
- The check: the clause body ends its entry block with `Return` (`ReturnAt`), and the
  bodies of `B` are `Abortable` (as `FailOk`).

### As built (step D, part 4)

- Part 4a (`UnwindInv.lean`). `UnwInvR env after rest s` is the invariant of an
  unwinding on the frames `rest`; `UnwInvA` is the case `rest = []`. The lemmas of part 2
  take the frames below (`own_real`, `dead_U`, `run_unwindFrame_free`), and `unw_step`
  takes `rest`.
- Part 4b. A step of an unwinding keeps the frames below it (`RestKeep`): the values of
  their cells and of the capture cells, the heap size, the tables, the continuations up
  to `ContsSame` and the next handler id (`keep_endState`; `dead_U` gives the heap size).
- Part 4c (`ClauseRet.lean`). The check: `RetAbort` (Bool check `retAbortB`): the entry
  block of the clause body ends with `Return`, and each body of `B` is `Abortable`.
  `ProgFrag.perform` and `FreshInv` take `ResumeAt ∨ RetAbort`. `run_clause_return`: the
  `Return` of the clause frame moves the result out, ends the frame and gives the result
  to the clause mark; `deliver_clause_fresh`: `deliver` drops the fresh continuation and
  pushes the unwinding of its frames (`freshDrop`). `stack_clause_ret`: the state after it
  has the new case `UnwD` of `StackInv`: `UnwInvR` with the frame `g` at the `handle` and
  the frames below it, `Waits` and `Chain` for `g`, and the result fits the destination
  of `g`. `FramesU` of the new unwinding comes from `FramesU` with the clause frame on top
  (`framesU_pop`). `unwD_step`: a step of the unwinding keeps `UnwD` (`RestKeep`,
  `waits_keep`, `chain_keep`). `unwD_end`: the last step gives the result to `g`
  (`deliver_waits`), and `checkInterrupt` does nothing (`safe_checkInterrupt`: the task
  is not cancelled and no timeout expired); the stack is `StackInv0` again. `stack_step`
  and `task_step` take the task facts `t.cancel = false` and `s.expired = []`.
- Mutations m9w (`retAbortB` with no `Abortable` check), m9x (`isRetB`, now `retTermB`, takes any
  terminator), m9y (`RetAbort` with no `Abortable`), m9z (`unwD_end` with no cancel fact);
  m9k now changes the `resumeAtB || retAbortB` check.
- Yield: the corpus has one clause that returns before a `resume`
  (`clause_no_resume`), in a body with a `Vec` (not `Abortable`). The new interpreter
  program `clause_return_unwind` has a clause that returns while the handled body waits in
  a call: its 5 bodies are in the program fragment (now 669 scalar, 415 program, 105 with
  a call), and the differential test runs it (161 of 161 the same).

### As built (root handler of `Log` and `Clock.now`)

- The check: `RootOk` (Bool check `rootB`) is the third case of `ProgFrag.perform`. The
  effect is a standard effect, no handler of the program takes it, and the result goes to
  a whole local of the kind of the value of the root handler (`RootKind`: a unit for
  `Log`, a `Duration` for `Clock.now`).
- `Root.lean`: `safe_rootOp_root` (the root handler faults when there is no run time, or
  gives back a value of the kind) and `perform_tail` (the frame waits, the value goes to
  its destination, and the frame goes on at its next block; only the cell of the
  destination changes).
- `root_step` (`Perform.lean`): a step at a `perform` of `RootAt` keeps `StackInv0`
  (`stack_frame`). No handler of the chain takes the operation (`findH_noHandler`).
  `stack_step` takes `root_step` first; `stack_perform` takes `¬ RootAt`.
- Mutations m9ra (`RootKind` with any `Clock` operation), m9rb (`RootOk` with no check of
  the handlers), m9rc (`rootKindB` with no check of the name), m9rd (`rootB` with no
  `isStd` check); m9v now names the `FailOk` line.
- Yield: 669 scalar, 417 program (105 with a call); 3 bodies with a `Log` handler in the
  program stay out (`pwhy`: "std effect Log.info handled").

### 4.4o M10 design, part 1: `sleep` in a program with one task

`weftir pwhy` gives `call native sleep` as the first reason of 38 bodies, and a trial
check that takes each call of `sleep` puts 53 more bodies in the program fragment (412 to
465 on the accepted corpus). A `multi` operation (M9) needs a stack invariant with nested
handler segments (the copies of the frames run above the clause frame, and they can
perform again); it waits for its own design. So M10 starts with one task that sleeps.

The run of `sleep(d)` (`callFn`, native): `await dest next`, then a `perform` of
`Clock.sleep` if the program declares `Clock`, else `sleepFor`. With no handler of
`Clock` in the program, the `perform` goes to `rootOp`, which faults with no run time or
calls `sleepFor`. `sleepFor`: `checkInterrupt` (false: the task is not cancelled and no
timeout expired), `addTimer (now + ms) (.wake c seq .unit)`, `block .sleep`. The
scheduler: `quantumRound` ends the quantum at `.block`; `schedRound` finds no ready task
(`pick` gives none), so `advanceToNextTimer` moves the clock and `fireTimers` wakes the
task with the value `.unit` (`wake`: ready, `wake := some .unit`, `enqueue`). The next
quantum (`startQuantum`) gives the value to the top frame (`deliver`), which goes on at
its next block.

Parts:

1. The run queues in `Run.lean`, made precise: while the task runs, each queue is empty
   (`QEmpty`); a queued task is the only entry of one queue. (Today `QAll0` says only
   that each entry is task 0. With a blocked task, `pick` must find no task.)
   No timer in the states of today (`One.timers : s.timers = []`).
2. The check (`SleepCall`, Bool check in `callB`): a call of the native `sleep` with one
   argument of kind `Duration` or `Int`, a next block, and a whole local of kind unit as
   its destination; if the program declares `Clock`, it is a standard effect with an
   operation `sleep`, and no handler of the program takes it.
3. The step (`sleep_step`): from `StackInv0 ∧ NoFresh`, the step at such a call faults
   or blocks the task. After it: `Slept`: the top frame waits for a unit (`SleepAt`: its
   pending destination, and `FrameInv` of the frame at the init state after the
   arguments), the frames below it are as in `StackInv0`, the task is blocked with
   `wait = some .sleep`, and the only timer is `.wake 0 t.waitSeq .unit`.
4. The scheduler: `quantumRound` gives `Queued ∨ Fin ∨ Asleep` at the end of a quantum;
   `schedRound` from `Asleep` fires the timer (`Woken`: the task is queued with
   `wake = some .unit`); `startQuantum` from `Woken` gives the value to the frame
   (a tail as `perform_tail`) and the stack is `StackInv0` again.

Not in part 1: a `sleep` in a clause or with a fresh continuation, a handler of `Clock`
in the program, tasks other than the root task (`spawn`, `run`, `with_timeout`).

### As built (M10 part 1)

- Queues (`Run.lean`): `QEmpty`, `QOne`; `Queued := Ready ∧ QOne`; `InQ` holds `QEmpty`.
  `One.timers`: no timer while the task runs. `pick_one` gives the queue of the pick;
  `schedRound` shows that it is the queue `[0]`, so after the pick each queue is empty.
- The check (`Stack.lean`, `ProgCheck.lean`): `SleepEnv` (Bool check `sleepEnvB`) and
  `SleepCall` (Bool check `sleepB`), the fourth case of `NativeCall`. `AtSleep`: the top
  frame is at such a call. `stack_call` and `stack_step0` take `¬ AtSleep`. The part of
  `stack_frame` that keeps the chain, the disjoint frames and the views is now its own
  lemma, `frame_keep`.
- The step (`Sleep.lean`): `run_callFn_sleep`, `run_sleepFor`, `run_durArg`;
  `sleep_step`: the step faults (no run time) or gives `sleptState W seq ms` (the task
  blocked with `wait = some .sleep` and one timer `.wake cur seq .unit`) from a state `W`
  of `SleepInv` (the top frame waits at the call with its pending destination, the frames
  below it are as in `StackInv0`). `sleep_wake`: `deliver env .unit` from `SleepInv` gives
  `StackInv0 ∧ NoFresh` (`call_wait_tail`).
- Task step (`Task.lean`): `task_step` takes `s.timers = []` and gives a third result
  `Slept`; it tries the call of `sleep` first.
- The scheduler (`Run.lean`): `Asleep` (the state after the block), `WokenC`/`Woken` (the
  task is ready, suspended, with `wake = some .unit`, one queue `[0]`, no timer, and
  `SleepInv`). `quantumRound_safe` ends the quantum at `.block`. `sched_asleep`: from
  `Asleep`, `pick` finds no task, `advanceToNextTimer` moves the clock, and the timer wakes
  the task (`run_fireTimers_wake`, `woken_woke`), so the round has no UB and gives `Woken`
  (no deadlock). `startQuantum_woken`: the next quantum gives `()` to the frame, and the
  stack is `StackInv0` again. `SchedInv := Queued ∨ Fin ∨ Asleep ∨ Woken` is the
  invariant of `schedRound_safe` and `runAll_safe`.
- Mutations m10a (`sleepEnvB` with no check of the handlers of `Clock`), m10b (`sleepB`
  takes a `bool` argument), m10c (`sleepB` with no check of the kind of the destination),
  m10d (`fireTimers` with the wrong wait number: the task never wakes, a deadlock).
- Yield: 669 scalar, 470 program (157 with a call), from 417 (105). 313 theorems.

### 4.4p M10 design, part 2: tasks in a scope

`weftir why` gives `term scope` (55 bodies) and `term spawn` (53) as the largest
reasons why bodies are out of the scalar fragment. Part 2 adds more than one task: a
`scope` block, `spawn` of a function item or a closure in it, `join` of a handle, and
the wait of the scope for its children (`ScopeWait`).

**Separation of the stacks.** The cells of the frames of each task are cells of the
state. `IsCell` today holds the cells of `s.frames` and of the frames of the
continuations (`contFrames`). Part 2 adds the frames of each task other than the
current task (`taskFrames s`: the `frames` field of each task `t ≠ s.cur`; the field of
the current task is stale while it runs). `OwnInv` then holds for the cells of all
stacks, and two stacks share no cell. `ContsSame` also says that the current task and
the frames of the other tasks do not change; a step of the machine keeps them (`Calm`
keeps `s.tasks`). `switchTo` moves `s.frames` into the task and the frames of the
next task out of it: the set of cells does not change. A step of the current task
changes only cells of its top frame and new cells (`Foot`), so the stacks of the
other tasks keep their invariant (`chain_keep`, as for the frames below the top of a
stack).

**The invariant of a task that does not run** (`Parked`): its stack is a stack of the
fragment (`StackInv` of the state with its frames) with the facts that its state
needs:
- ready and new: one code frame at the entry of a body of the fragment (`spawnTask`:
  `valueFrame` of a function item or a closure with no arguments);
- ready after a preempt: `StackInv` as in part 1;
- blocked at a `Join` or a `ScopeWait`: the top frame is at the terminator, which runs
  again when the task wakes (no pending destination);
- asleep: `SleepInv` (part 1);
- done: no frame, a result of the kind of the body result (first cut: a scalar, so the
  result holds no buffer and no linear id).

**No deadlock.** A blocked task waits only on its children (first cut: a `Task`
handle stays in the frames of the task that spawned it: the check refuses a capture
or an argument of kind `Task`). A child has a larger task id than its parent. So the
task with the largest id among the tasks that are not done is not blocked on a task:
it is ready, or it sleeps with a timer. The scheduler always has a task to run or a
timer to fire.

**The check.** `Scope`: the scope body is of the fragment, with a scope local; the
destination is a whole local of kind unit. `Spawn`: the scope operand is the scope
local, the task operand is a function item or a closure value whose body is of the
fragment, with no parameters and a scalar result; the destination is a whole local
of kind `Task`. `Join`: the operand is a whole local of kind `Task` (moved), the
destination a whole local of the kind of the result. `ScopeWait`: on the scope local.
A failed child (`childFailed`) cancels its siblings and the owner fails: the first cut
asks for no `Fail` that leaves a child body (`FailOk` of M9 is for the root task
only), so `childFailed` is not reached; a later part adds it.

Parts:

1. `taskFrames` in `IsCell` and `ContsSame`; the old proofs go through with the new
   definitions (no yield change).
2. The scheduler with N tasks: `pick` of any ready task, `Parked` for each task that
   does not run, `switchTo`, the end of a quantum of one task while others wait.
3. `Scope`, `Spawn` (a new task with an entry frame), `Join` and `ScopeWait` (block
   and wake, `wakeWaiters`), the end of a child task (`endTask` with a scalar).
4. No deadlock: the measure of the largest task id that is not done.

Not in part 2: `Fork`, `Detach`, `with_timeout`, `sim.run`, cancel, failed children,
results with buffers or linear values, handles that move to other tasks.

**As built (M10 part 2, part 1).** `Bufs.lean`: `taskFrames s` (the frames of each task
other than `s.cur`), `parkFrames s := contFrames s ++ taskFrames s`. The second
disjunct of `IsCell` and the frames of `LinFoot` use `parkFrames`. `ContsSame` has a
third conjunct `taskFrames s' = taskFrames s`; `contsSame_of_eq` and
`ContsSame.eq_right` take it as a default argument (tactic `tasks_eq`, with rules in
`Bufs`, `Own`, `Drop`, `Return` and `Run`). `ContsSame.park` replaces
`ContsSame.frames` where the cells of the state are read. `IsCell.fr` takes
`parkFrames s = []`. The stack lemmas of M5..M9 read the cells of all parked frames:
they take `taskFrames s = []` (`stack_step`, `task_step`, the `stack_*` lemmas,
`stack_perform`, `stack_clause_ret`, `fail_framesU`), and `FramesU` has a field `nt`.
The scheduler gives it from `One` (`taskFrames_one`, `taskFrames_size_one`). Part 2
replaces this hypothesis with `Parked` for each other task. No yield change
(669 scalar / 470 program); 313 theorems.

**As built (M10 part 2, step 2a).** `Stack.lean`: `Others s` (each cell of another
task is an address of the heap and no cell of a frame of the stack or of a
continuation), `OthersKept s s'` (those cells keep their values, `kept` flags and live
linear ids), `CellsFrom s s'` (each cell of a frame after the step is an old cell or a
new address) and `OthersStep := OthersKept ∧ CellsFrom`. `Others.step'` gives `Others s'`
after a step. Each `stack_*` lemma takes `Others s` in place of `taskFrames s = []` and
gives `OthersStep` (`othersKept_of_foot`: `Foot` and `Others` give `Keeps`). `FramesU`
has the field `ot : Others (virt s W)` in place of `nt`; `RestKeep` keeps the cells of
the other tasks (`keep_endState_ot`, `dead_U`). `stack_step` and `task_step` take
`Others s` and give `OthersKept s s' ∧ Others s'`. 313 theorems, no yield change.

**Design of the rest of part 2.**
- *Where a quantum ends.* A quantum ends at a `preempt` (a back edge of a code frame
  that is not in chain mode), at a block or a yield of a native call, or at the end of
  the task. None of these is in a clause body before its `resume` or in an unwinding.
  So a task that does not run has the stack invariant of case 1 (`StackInv0` and no
  fresh continuation). To show it, `Calm` keeps the flow exactly; only `goto_post`
  gives the weaker relation with `preempt`, and its users give `StackInv0`.
  `stack_step` gives `s'.flow = s.flow ∨ (StackInv0 s' ∧ NoFresh s')`.
- *The state of a task that does not run* is the state after `switchTo i`
  (`swState s i`): the frames of the running task go to its task record. The cells of
  `swState s i` are the cells of `s`.
- *The frame rule for parked stacks.* `stack_step` gives the facts that `chain_keep`
  and `inv_keep` need for the frames of the other tasks: `OthersKept`, the capture cells
  keep, `OwnInv s'`, the sizes of `kept` and `conts`, `nextId`, and `ClauseDone`. Then
  `StackInv0 (swState s i)` gives `StackInv0 (swState s' i)`.
- *The scheduler invariant* at the start of a round: no fresh continuation; for each
  task that is not done its `Parked` facts (ready and in one run queue, blocked at a
  `Join` or a `ScopeWait`, or asleep); the stacks are pairwise disjoint (`Others`).

**As built (step 2c).** `BgKeep s s'` (the capture cells keep, `conts.size` and
`nextId` do not go down, a done clause stays done) is the third part of `OthersStep`
and of the posts of `stack_step` and `task_step` (`RestKeep.bg` for the unwinder
steps). `Switch.lean`: `swState s i` (the state after `switchTo i`, `run_switchTo`),
`isCell_sw` (the same cells as `s`), `own_sw`, and `stackInv0_sw`: a step of the
running task keeps `StackInv0 (swState s i)` of each other task `i`. The top frame of a
stack that does not run is not at the entry block of a body with a `Vec` field in its
environment (a goto never goes to the entry block, `hfe`), so `PreMove` keeps with no
look at the heap.

**Design of step 2d (the scheduler with N tasks).**
- *Views.* `StackOf s j` is `s.frames` for `j = s.cur` and the `frames` field of task
  `j` for the others. `TaskView s j` is `s` for `j = s.cur` and `swState s j` for the
  others: the state in which the stack of task `j` is on top.
- *Separation.* `Sep s`: the stacks of two tasks have no cell in common, and each cell
  of a stack that does not run is an address of the heap. `Sep s` gives `Others s`
  when no continuation holds frames. A step of the running task keeps `Sep`: the
  other stacks do not change, and `Others s'` is the rest.
- *The invariant of a task.* For each task `j` that does not run, by its state: ready
  (`StackInv0 (TaskView s j)`, the strong `PreMove`, `TaskOk`, and `j` is in the run
  queues once); done (a result, in no queue); asleep (`SleepInv` of its view and one
  timer `.wake j seq` with its `waitSeq`). Each entry of a run queue is a ready task.
- *A round.* `pick` gives an entry of a queue: a ready task. `switchTo` gives its view
  (`TaskView`), and the old running task gets its own view. The steps of the quantum
  keep the invariant of each other task (`stackInv0_sw` and a frame rule for
  `SleepInv`). The end of the quantum: preempt (ready, back in its queue), sleep
  (`addTimer` with the other timers in the list), or the end of the task (done).
- *Timers.* `fireTimers` wakes the tasks whose timers are due, in their order;
  `advanceToNextTimer` when no task is ready.
- *Parts.* 2d.1 `StackOf`, `TaskView`, `Sep` and their step and switch lemmas;
  2d.2 the invariant of a task and its frame rule; 2d.3 the round with N ready tasks;
  2d.4 the timers of N tasks; 2d.5 `runAll_safe` and the main theorem on the new
  invariant (the old single-task invariant is its case with one task).

**As built (steps 2d.4 and 2d.5).** `RunN.lean` has the scheduler with N tasks.
- *Between two rounds* `SchedN s`: the current task is a task, no simulation, no
  expired timeout, no fresh continuation, `Sep`, `OwnInv`, `TaskInv` of each task,
  the run queues (`QInv`: each entry is a ready task, no entry twice, each ready task
  is in a queue) and the timers (`TmInv`: each timer wakes a task with `()`, each
  asleep task has a timer with its `waitSeq`).
- *In a quantum* `RunInv s` (= `RunBase` and the stack of the running task): the other
  tasks keep `TaskInv` (`taskInv_step`), and the flow is `cont`, or `preempt` with
  `StackInv0`, `NoFresh` and `PreMoveS`. A step that changes the flow gives
  `PreMoveS` (step 2d.4a, `FlowPM`): a preempted task is not at a body entry.
- *States that differ only in the scheduler part* (`SchedEq`: the same heap and the
  same stack for each task) keep `TaskInv` (`taskInv_rec`, `viewEq`).
- *The round of a quantum* (`quantumRoundN`): a step (`run_after_step`), the end of the
  task (`sched_after_end`), a `sleep` (`sched_after_sleep`), or a preempt
  (`sched_preempt`). `QState` is the state of the loop (`quantumLoopN`).
- *The start of a quantum* (`startQuantumN`): `Popped S P c` is the state after the
  pick of task `c`. `switchTo c` gives `TaskView P c` (`run_switchTo_view`).
  `runBase_start` gives `RunBase` of the state after the changes of the record of `c`.
  A ready task can be suspended with no value (a new task: the record of the root task
  starts with `suspended := true`); a woken task gets `()` (`sleep_wake`).
- *The timers* (`fireTimers_safe`, `advance_safe`, `sched_wake`, `sched_timer`,
  `sched_advance`): a due timer wakes its task, which goes to a run queue.
- *No deadlock* (`SchedN.live`): while task 0 is not done it is ready (so in a queue)
  or asleep (so it has a timer). `schedRoundN` uses it at the `ub` of `schedRound`.
- *The main theorem* (`mainProg_safe`, `runMain_safe`) now uses `sched_start` (the
  `enqueue 0` of the root task gives `SchedN`) and `runAllN`. The single-task
  lemmas of `Run.lean` stay; the main theorem does not use them. 336 theorems; the
  yield does not change (a program can not start a second task yet: part 3).
  Mutations m10e (a preempted task is not put back in a queue), m10f (no
  `advanceToNextTimer` when the queues are empty) and m10g (`wake` does not enqueue
  the task).

**Design of part 3 (scopes, spawn, join).** The IR of a scope (`docs/ir.md` 5.29):
the parent frame runs `dest = scope s -> [next]`; the machine pushes a `.scope sid`
frame and the frame of the scope body, which gets the scope value `.scope sid` in its
`ScopeCap` local. The body spawns tasks (`spawn sp(copy scope, task) -> [next]`),
joins them (`join move h -> [next]`, which runs again after a block), waits for the
rest (`scope_wait scope -> [next]`, also again after a block) and returns; the return
pops the `.scope` frame and gives `()` to the parent. Steps:
- *3a. Values and shapes.* `VTy.scp` (the `Scope` type) and `VTy.tsk` (the `Task<T>`
  type with a scalar `T`). `ValOk`: `.scope sid` and `.task t`. A `Task` local is not
  data: a drop of a handle adds it to `droppedTasks` (`dropVal`), a copy is not in the
  fragment, and only `spawn` writes and `join` moves it. The check (`ProgCheck`) of the
  four terminators, with the limits of the first cut below.
- *3b. The scope table.* `ScopeInv s`: for each `.scope sid` frame of the stack of task
  `j`, `scopes[sid]` exists, its owner is `j`, it has no failure and is not propagated,
  and each child `c` of it is a task with `c > j`, `scope = some sid`, the handle
  `live` or `consumed`. The `.scope sid` frame goes into `Chain` (between the scope
  body frame and the frame that waits at the `Scope` terminator) and into `AllCode`;
  `checkInterrupt` finds no scope with a failure, so it does nothing.
- *3c. `Scope` and `ScopeWait` with all children done* (`stack_scope`,
  `stack_scopeWait`): a new scope with no child, the frame of the body at its entry
  (`at_entry`), and the return through the `.scope` frame.
- *3d. `Spawn` of a function item* with no parameters and a scalar result: a new task
  with an entry frame, ready, in a run queue (`TaskInv` case 1). `TaskOkN` allows
  `scope = some sid` (a child). The handle `.task t` goes to the destination.
- *3e. Blocks and the end of a child.* `TaskSt` gets a case for a task blocked at a
  `Join` or a `ScopeWait` (the stack is `StackInv0` at the terminator, no value
  waits; the terminator runs again after `wake`). `endTask` of a child gives its
  scalar result (`finishTask`); `wakeWaiters` wakes each task whose wait holds. The
  invariant: a blocked task waits for a child that is not done.
- *3f. `Join`* of a done child: the handle is consumed, the result goes to the
  destination (`joinDone`, `deliver`).
- *Part 4. No deadlock.* A task waits only for its children, and a child has a larger
  id. So the task with the largest id that is not done is ready or asleep: the run
  queues have a task or a timer can fire (`SchedN.live` with blocked tasks).
First cut: a `Scope` or a `Task` value stays in the frames of the task that made it
(the check refuses a capture, an argument or a result of these kinds); a spawned task
is a function item with no parameters or a closure with data captures only; no `Fail`
leaves a child body (no `childFailed`); no `Fork`, `Detach`, cancel or `with_timeout`.

**As built (step 3b).** `Chain` has a 4th case: `.scope sid :: .code g :: fs`, where
`g` waits at a `Scope` terminator (`AtScope`) and the scope body has the handlers of
`g`. `AllCode`, `chain_cases`, `chain_mem` and `MarkList` (`return_drop`) have a
`.scope` case; `deliver` pops a `.scope` frame (`deliver_scope`). `Abortable` also asks
`NoScopeTerm` (checked by `noScopeB` in `abortB`): a body that can abort has no `Scope`
terminator, so a `Fail` and a scope are never in one program of the first cut, and no
child fails. The scope table invariant of the first cut is only `ScopesOk s` (no scope
has a failure). It is a hypothesis of `safe_checkInterrupt`, `run_checkInterrupt_false`,
`stack_step`, `task_step` and `sleep_step`, and a field of `One`, `WokenC`, `SchedN` and
`RunBase`. A step that keeps the scheduler view keeps it (`ScopesOk.of_view`); the
tactic `scope_none` closes the `.scope` case of `checkInterrupt`. The other facts of
`ScopeInv` (owner, children) come with 3c and 3d, where the first scope is made.
Yield: 664 scalar / 465 program, the same.

**As built (step 3c.1).** A scope capability local is tracked like a continuation local.
`VTy.noVec .scp = false`, so a `.scp` local is not flat; `scpOf` (the type of the local
is `.scp`) has the same lemmas as `kontOf`. `FrameInv` has a last field `scps`
(`ScpsAt`): each initialized `.scp` local has a cell that holds `.scope sid` with
`sid < s.scopes.size`. The `init` field gets the premise `scpOf = false`, and a move
(`move_inv`) asks it too. `Keeps` keeps a `.scope` value (`keeps_scope`), so `ScpsAt`
is kept when the table of scopes does not get smaller (`ScpsAt.keep`). This fact is a
new argument of `inv_keep`, `inv_move`, `waits_keep`, `parked_keep`, `chain_keep`,
`stackInv0_keep`, `sleepInv0_keep` and the `_congr` lemmas (default tactic
`scopes_le`: `Calm`/`CalmP`/`Still.scopesLe`, or simp on the state). `BgKeep` has a 5th
conjunct (the scopes do not get fewer), `SchedEq` a field `scopes` (equal), and
`RestKeep.bg` takes the `Still` fact. ScopeWait needs `ScpsAt` (it reads the scope of
the capability and gives UB on a bad id). Yield: 664 / 465, the same; 336 theorems.

**As built (step 3c.2).** The `Scope` terminator is a step of the stack proof
(`stack_scope` in `Stack.lean`, like `stack_handle`). `Steady s s'` now lets the step push
scopes: the view of `s'` equals the view of `s` with another table `sc` of scopes, and
`ScopesUp s.scopes sc` (no fewer scopes, no new scope failure). `ProgFrag` has a field
`scope`: the scope body is a body of the fragment, `ScopeBodyOk` (new file `Scope.lean`:
one parameter, the scope capability local of kind `ScopeCap` and type `.scp`, all other
locals plain, no capabilities, no continuation, no environment), and its result fits the
destination (`RetOk`). `Frag` has a field `sdests` (the destination is not an environment
local). `EntryBase` is `EntryOk` without `plain`, so that `entry_inv` applies with a
`ScopeCap` local: `noPars` removes it from the parameters, and `store_scp_inv` then adds
its cell (`.scope sid`, `sid < size`). `WTerm` has a 4th case: a frame that waits at a
`Scope` terminator. The Bool checks are `scopeBodyB`/`scopeB` in `ProgCheck.lean`.
Yield: 698 scalar (a `Scope` terminator is now a leaf of the scalar fragment) / 465
program, the same: each scope body of the corpus spawns a task (step 3d). 336 theorems;
mutations m10j-m10l (scope destination, scope local kind, scope body in the fragment).

**As built (step 3c.3).** A `ScopeWait ⟨x, []⟩` terminator is a step inside the frame
(`termFrag`, `step_at`, `run_scopeWait_term` in `Block.lean`): `x` has a value and is a
scope capability local, so `ScpsAt` gives a cell with `.scope sid` and `sid < size`. In
the first cut each scope is clean (`ScopeClean`: no failure and no child task, since the
fragment has no `spawn`). `ScopesOk` (now in `Inv.lean`) says that all scopes are clean,
and `ScopesUp` keeps it. Then the wait does not block and goes to its next block.
`step_at`, `stack_inner` and `stack_step0` take `ScopesOk s`. Step 3d (spawn) changes
`ScopeClean` to allow children. Yield: 700 scalar / 466 program (156 with a call);
mutations m10m (clean scope with children), m10n (`ScopeWait` on a local that is not a
scope capability).

**Design of steps 3d to 3f (detail).** The corpus has no scope body without a `spawn`, so
the yield of part 3 comes only when 3d, 3e and 3f are all done. Each step still lands
green on its own. The invariants:
- *Scope table.* `ScopeClean sc` becomes `ScopeOk s sid sc`: no failure, and each child
  `c` is a task `c < tasks.size` with `sc.owner < c` and `scope = some sid`. A new scope
  has no child; `spawn` adds the new task (its id is the size of the table, so it is
  larger than the owner).
- *Task records.* `TaskOkN` allows `scope = some sid` when the task is a child of `sid`,
  and a handle that is `consumed` (after `join`).
- *Task handles.* A local of shape `tsk k` (`Task<T>`, `T` scalar) with a value holds
  `.task t` with `t < tasks.size` and `TaskRet s t k`: while `t` is not done, its root
  frame is a frame of a body whose result has shape `k`; when it is done, its result is
  `.ok v` with `ValOk k v`, or it was taken by a `join` (handle `consumed`). This is a
  `FrameInv` field like `scps` (`TsksAt`).
- *Spawn (3d).* A new step outcome `Spawned s s'` besides `Steady`: `tasks` gets one
  record (ready, in the run queue of the worker of the parent), the scope gets the
  child, and the new task has `TaskInv` (case `ready`: its stack is one frame at the
  entry of a function item with no parameter, `StackInv0` with an empty `Chain`).
  `run_after_spawn` (RunN) gives `RunInv` of the state after the step: `QInv` with the
  new entry, `TaskInv` of the new task, `Sep` and `Others` with the new frame.
- *Blocks (3e).* `TaskSt` gets a case `waiting`: `st = .blocked`, `wait = some (.scope
  sid)` or `some (.join c)`, `suspended`, no wake value, and the stack is `StackInv0`
  with the top frame at the terminator (it runs again after `wake`). Its wait does not
  hold: a child of `sid`, or `c`, is not done. `endTask` of a child calls `finishTask`
  and `wakeWaiters`, which wakes each waiting task whose wait holds now (the case
  goes to `ready`).
- *Join (3f).* A `Join` of a done child: `joinDone` consumes the handle and gives the
  result to the destination (`deliver`, like the return of a call).
- *No deadlock (part 4).* A waiting task waits for a child with a larger id that is not
  done. So the task with the largest id that is not done is not waiting: it is ready
  (in a run queue) or asleep (a timer can fire).

**As built (step 3d.1).** `AllAbort env tys B` (each body is `Abortable`) is the premise
that an unwinding can reach the end of a task. The 3rd case of `StackInv` is `UnwF ∧
AllAbort`. `TaskOkN` allows `scope = some _` only when `¬ AllAbort`: a child of a scope
does not fail (no `childFailed`). Mutation m10o.

**As built (step 3d.2a).** A scope capability local knows its owner: `ScpsAt` gives a
scope record with `owner = s.cur`. `ScopesKeep s s'` (size, current task and the owner of
each scope are kept) replaces the scope size argument of the frame rules.

**As built (step 3d.2b, a `ScopeWait` that blocks).**
- `ScopeOk sc`: no failure, and each child has a larger task number than the owner.
  `ScopesUp` appends only clean scopes.
- A `ScopeWait` on a scope with a child that is not done (`AtWaitB`) blocks the task
  (`Wait.lean`: `run_scopeWait_block`, `wait_step`, the outcome `Waited`). `step_at`
  takes `¬ AtWaitB`. `task_step` has a 4th outcome `Waited`.
- `TaskSt` has a 5th case: blocked on `.scope sid`, suspended, no wake value,
  `StackInv0` and `PreMoveS` (the terminator runs again after the wake).
- `SchedN` and `RunBase` have a field `held` (`WaitHeld`): a task that waits for a scope
  owns it, and a child of the scope is not done.
- `TmInv` has a field `fresh`: the wait number of a timer is not more than the wait
  number of its task, and equal only while the task sleeps. So a timer of an old
  `sleep` does not wake a task that waits for a scope (`sched_timer`). `cover` is only for
  sleeping tasks. `TmInv.mono` transports it over a change of task records (`TmStep`).
- The end of a task (`Task.lean`): `finishTask_safe` and `wakeWaiters_safe` compute the
  wakes. `readyList` is the list of the first loop of `wakeWaiters`, and `WakeRun` is the
  loop of the wakes. `Ended s s'` is now: a state `D` with the task done, no frame and
  the scheduler view of `s`, then `WakeRun D (readyList D)`, then flow `done`.
  `NoBlocked` (the premise of the end) is now: a blocked task is not the running task
  and has no simulation (`WakeOk`).
- `sched_after_end` (`RunN.lean`): `sched_done0` (the old proof, `SchedN0` = `SchedN`
  without `held`), `WakeRun.transport` (the wakes from the state with the final heap),
  `wake_sched0` (a woken task goes from case 5 to case `ready`), `wakeRun_sched0` and
  `wakeRun_blocked` (a task that still waits is not in `readyList`, so a child of its
  scope is not done). `sched_after_wait` gives `SchedN` after a `Waited` step.
- No deadlock (`SchedN.live`): by induction on `size - j`, a task that is not done is
  ready, asleep, or waits for a child with a larger number that is not done. So some
  task can run or a timer can fire.
- One task (`Run.lean`): `Waited` is not possible (a child would be a second task), and
  `Ended.solo` gives the old form of the end.
- 351 theorems. Mutations m10p (no `owner < c` in `ScopeOk`), m10q (a wake keeps the wait
  number). Yield: no change (no `spawn` yet).

**Design of step 3d.3 (a `spawn` of a closure with no capture).**
- *Scope of the first cut.* `Spawn site sc (move ⟨x, []⟩) dest n`: `sc` is a copy or a
  move of a whole scope capability local with a value (`ScpsAt`: `.scope sid`, owner the
  running task), `x` is a whole function local with a value whose sources are closures
  with no capture (`envSize = 0`, so the value is `.closure c [] [] h`) and whose bodies
  are of `B`, with no parameter. First `dest = none`; a task handle local (`tsk`) comes
  next. A trial of the Bool check on the corpus: +11 scalar bodies with `dest = none`,
  +29 with a destination. The program yield needs `join` (step 3f): 15 scope bodies stop
  at a `join`.
- *Machine (`Spawn.lean`).* The run of the terminator is: the move of `x` (`storeCell`),
  the allocation of the result cell of the new frame (`valueFrame`, `mkFrame` with no
  argument), the push of the task record, `enqueue`, the child in the scope, the drop of
  the handle (`droppedTasks`), then `goto n`. `goto` changes only the frames and the flow,
  so it commutes with the task changes: the state after the step is
  `spawnState P G sid pt` where `P` is the state after the move, the allocation and the
  `goto` with no new task.
- *Parent.* `P` is a step of the top frame (`stack_frame` with the post-state as a
  premise, `stack_framePost`): `kill_inv`, `inv_alloc`, `goto_at`. So `StackInv0 P`,
  `CalmP s P`, `OthersStep s P`, `FlowPM`.
- *Child.* The view of the new task is `mainState` of the state with no frame and the
  heap before the allocation (`start_inv`), so `FrameInv` and `StackInv0` of a stack of
  one frame at the entry (empty `Chain`). `OwnInv` of that state comes from `OwnInv` after
  the move: the cells are the same (the frames of the parent are now in its task record).
- *Outcome.* `Spawned s s'` is a 5th outcome of `task_step` (the spawn is taken before
  `stack_step`, as `AtWaitB`). `run_after_spawn` (RunN) gives `RunInv s'`: `QInv` with
  the new entry, `TmInv` (no timer of the new task), `ScopesOk` (the child is larger than
  the owner), `WaitHeld` (the owner of `sid` runs, so no task waits for `sid`), `Sep` and
  `Others` with the new frame (its cell is new), and `TaskInv` of the new task (case
  `ready`). `TaskOkN` of a child needs `¬ AllAbort`: `NoScopeTerm` also excludes `Spawn`.

**As built (step 3d.3, a `spawn` with no handle).**
- *Fragment.* `callFrag` accepts `Spawn _ (copy ⟨y, []⟩) (move ⟨x, []⟩) none n`: `y` is a
  scope capability local with a value, `x` a function local with a value, `x ≠ y`.
  `ProgFrag.spawn`: each source of `x` is a closure with no capture, no parameter and
  no `Vec` field, whose body is of `B`, and no reference holds `x` (`freeOf`). The Bool
  check is `spawnSrcB` and the `Spawn` case of `callB`.
- *Machine (`Spawn.lean`).* `run_spawn` gives the result of the terminator up to the
  `goto`: `spawnState Q G sid pt`, with `Q` the state after the move and the allocation
  of the result cell, and `G` the first frame of the closure body (`spawnFrame`).
  `gotoSt_spawn`: the `goto` commutes with the task changes.
- *Parent.* `spawn_step` proves the step with `kill_inv`, `inv_alloc`, `goto_at` and
  `stack_framePost` (the post-state form of `stack_frame`). The successor is not the
  entry block, so `PreMoveS` holds after the step.
- *Child.* `spawn_child`: `StackInv0` and `PreMoveS` of the view of the new task (the
  view with no frame and the heap before the allocation, then `start_inv`), and `OwnInv`
  of the state after the step.
- *Outcome.* `Spawned s s'` collects the facts. The spawn is not an outcome of
  `task_step`: `stack_step` and `task_step` take `¬ AtSpawn` and `quantumRoundN` tests
  `AtSpawn` before `task_step`. `Run.lean` (one task) takes `NoSpawn`.
  `runInv_spawn` (RunN) gives `RunInv` after the step: `run_after_step` for the parent
  state `P`, then the new task (case `ready`, in a run queue, a child of `sid` with a
  larger number than the owner). No task waits for `sid`, because its owner runs.
  `¬ AllAbort` (for `TaskOkN` of a child) comes from the function local: a function
  local is not `plainL`, so its body is not `Abortable`.
- 365 theorems. Mutations m10r (no `freeOf`), m10s (no `scpOf`), m10t (a closure with
  captures). Yield: 711 scalar (was 700), 466 program (no change: the scope bodies
  stop at a `join` or have upvars). Next: a handle destination (`tsk` local) and `join`.

**Design of step 3d.4 (a `spawn` into a task handle local).**
- *Machine.* With `dest = some ⟨l, []⟩` the step loads the cell of `l`, drops its old
  value (`dropVal`) and stores `.task t`. A later `Dead l` drops `.task t`: `dropVal`
  only puts `t` on `droppedTasks` (no field of the invariants reads it), then frees the
  cell.
- *Cells that hold a handle.* Today no cell holds `.task t`: `treeBufs` and `freeBufs`
  give `none` on it, so `OwnInv.tree` excludes it. The step adds:
  1. `treeBufs (.task _) = some []` (a handle owns no buffer). `freeBufs` stays `none`
     on a task, so the drop lemmas (`run_dropVal_tree`, `dropCell_free`) keep their
     form and get a premise `NoTask v` (no task in the value) where they come from
     `treeBufs`.
  2. `CellVal` gets a 5th case: `tskOf l ∧ ∃ t, v = .task t`. The other cases have no
     task (`NoLin`, `Flat`, `.vec`, closures with no task in their owned cells).
  3. `Dead l` of a handle cell: `run_dead_task` (the drop is `droppedTasks := t :: _`,
     then `free a`), and `dead_inv` takes the case.
  4. The end of a frame (`Return`, `return_drop`) drops each own cell with the tree
     model. The fragment asks that no handle local has a cell at a `Return` (`c.has l
     = false` for each `tskOf l`), so `return_drop` sees no task. A handle local is not
     an argument, a capture or a result (`tskOf` is not a kind of the fragment for
     those).
  5. `plainL` also asks `!tskOf l`. So a body with a handle local is not `Abortable`,
     and no unwinding of the first cut meets a live handle (the unwinder would cancel
     the task: `unwindLin` of `.task`).
- *Fragment.* `callFrag` accepts `dest = some ⟨l, []⟩` with `tskOf l`, `l ≠ x`, `l ≠
  y`, and `l` with a cell (`c.has l`). The init state after the terminator has `l`
  (`edgeOps` of `Spawn` gives `setOps l`), so the frame invariant needs `vals` of a
  handle local: `ValOk (.tsk k) (.task t)` (already `True`).
- *Later (join, step 3f).* The handle invariant: a handle local with a value holds
  `.task t` with `t` a child of a scope that the frame can reach, and the handle of
  `t` is live and not in `droppedTasks` (`HandleAt`). `join` needs it.

**As built (step 3d.4).** The design changed in these points:
- *Cells that hold a handle.* `freeBufs` and `NoTask` are not used. `OwnInv.tree` is a
  disjunction: the cell holds a tree of buffers (as before), or it holds `.task t` and
  owns no buffer. `own_store` takes this disjunction (`own_store_task`).
- *`CellVal`.* The 5th case is `tskOf l ∧ ∃ t, v = .task t`. `NoLin (.task t)` is false,
  so a handle is never in the other cases.
- *`FrameInv.tsks`* (`TsksAt`, a structure with three fields): `held` (a local with
  `tskOf` and a value holds `.task t`), `cell` (a cell that holds a task is a cell of a
  handle local of the frame), `val` (the cell of a handle local holds a flat value or a
  task). `TsksAt.cast` moves it over a step that keeps the locals and the cells.
- *Fragment.* Three new fields of `Frag`: `tret` (the result local is not a handle
  local), `tentry` (no entry local is a handle local; `entryC_noTsk`,
  `entryCRun_noTsk`), `tedges` (the cell annotation keeps the handle locals on each
  edge). `plainL` asks `!tskOf l`. `callFrag` accepts `dest = some ⟨l, []⟩` with
  `tskOf l`, `l ≠ x`, `l ≠ y` and `isEnvL l = false`.
- *Machine state.* `spawnState` takes the list `ds` of dropped handles
  (`droppedTasks := ds ++ _`): `[]` with no destination, the old task of the cell with
  a destination. `Spawned` has `∃ ds`.
- *The step.* `run_spawn_dest` runs a spawn with a destination in the order "run the
  task part, then store the handle" (`spawn_dest_comm`, `run_spawnTask`,
  `run_dropVal_ft`, `storeCell_alloc`). `store_tsk_inv` gives the frame invariant after
  the store. `spawn_step` proves both forms with one generic part after the store.
- *A bug of the check.* `Task` is a linear extern type, and `vtyOf` gave `none` for each
  linear extern before it looked at `lang = Task`. So `tskOf` was always false and the
  fragment had no handle local. `vtyOf` now looks at `Task` first.
- *Counts.* 377 theorems; mutations `m10u` to `m10z` (`m10s`, `m6n`, `m7zzc` changed).
  The yield on the accepted corpus is the same (711 scalar, 466 program): each program
  with a handle local also has a `join` (`weftir why`: "term join", 17 bodies), which is
  the next step (3f).

**Design of step 3f (`join`).** `join move h -> dest [next]` reads the handle `.task t`
of the local `h`. If task `t` is not done, the task blocks (`block (.join t)`) and the
terminator runs again after the wake. If `t` is done, `h` gets `.moved`, the frame waits
for `dest`, and `joinDone` consumes the handle and gives the result `v` to the frame
(`deliver`). A handle that is not live, or a result that is gone, is a fault (not UB).
The proof needs to know that `v` fits the shape `k` of `dest` (`ValOk k v`). The type of
`h` is `Task<T>`, and `T` has the shape `k`. The check of `spawn` asks that the result of
the spawned function has the type `T`. So the hard part is to know, at the `join`, which
body is the root frame of task `t`. The machine does not keep it: `finishTask` sets the
frames of the record to `[]`. The design:
1. *The root of a stack.* The base of `Chain` (the empty list below the bottom frame) is
   not `True` but `RootFits s b`: if the frames in the record of the current task end
   with a code frame `g` (`getLast?`), then `g.body = b`. The record of the running
   task keeps the frames of its last switch (or of its spawn), and its bottom frame does
   not change while the task runs. So `chain_bottom` gives: the bottom code frame of the
   stack has the same body as the bottom of the record. A step that keeps the task
   records and the current task keeps `RootFits` (a new default argument of `chain_keep`,
   like `ScopesKeep`). For task 0 the record has no frame, so `RootFits` holds.
2. *The handle invariant.* `FrameInv` has no `Env`, so the frame cannot say which body
   a task runs. `TsksAt` gets a 4th field `res` with no `Env`: a handle local that
   holds `.task t` has `s.cur < t` (a child has a larger id than its parent). This fact
   reads only `s.cur`, so a `spawn` keeps it in the views of the other tasks, and it
   holds in the state between the store of the handle and the push of the new record.
   (A first try said "the record of `t` is in a scope that the current task owns". That
   fact is false in that state, and a new record breaks it in the views of the other
   tasks.) `ScopesKeep` gets a 4th part `TasksOld`: each task record stays, with its
   scope. The facts with `Env` are in the task records (`TaskInv`):
   - `TaskOkN` of a child: if its record ends with a code frame of body `b`, the result
     local of `b` has each handle shape `K` of the fragment (`RetAll`), and a child that
     is not done has such a frame. The check of `spawn` asks `RetAll` of each target. In
     the first cut, this means that all task handles of a program have one shape.
   - `TaskSt` of a done child: its result is gone (a `join` took it) or `.ok v` with
     `ValOk K v` for each handle shape `K`.
3. *The end of a child.* `stack_last` gives the result `v` of the bottom body `b`;
   `RootFits` says that `b` is the bottom of the record, and `TaskOkN` gives `RetAll b`.
   So `v` fits each handle shape.
4. *The `join` steps.* `callFrag` accepts `join move h -> ⟨d, []⟩` with `tskOf h`, a
   destination of the shape `k` of `h`, and `d ≠ h`. A `join` of a task that is not done
   is a `Waited` outcome with `wait = some (.join t)`; `TaskSt` case 5 and `WaitHeld`
   allow it (the task waits for `t`, and `t > cur`). `wakeWaiters` already wakes it. A
   `join` of a done task is a step of the stack (`stack_join`), like the return of a call.
5. *Task records.* `TaskOkN` asks `handle ≠ .aborted` in place of `handle = .live` (a
   `join` sets the handle to `consumed`).
6. *No deadlock.* A task that waits at a `join` waits for a task with a larger number
   that is not done: the argument of 3d.2b (`SchedN.live`) applies with no change.

**As built (step 3f).** The design changed in these points:
- *The handle names a record.* `TsksAt.res` gives `ResT s t`: `s.cur < t`, and the
  record of `t` is in the task table with a scope (`x.scope ≠ none`). The machine reads
  the record of `t` at a `join` (`taskOf` of a missing task is UB), so the record must
  exist. The `spawn` step stores the handle before it pushes the record. So
  `spawn_step` reads the parent in a virtual state with the new record
  (`pushT P (vRec sid)`, `Spawn.lean`), and `runInv_spawn` takes `RunBase P`.
- *A `join` is a step of the scheduler, like `spawn`.* A `join` changes the record of
  another task (the handle becomes `consumed`, the result goes), so it is not `Calm`.
  `stack_step` and `task_step` take `¬ AtTask` (`AtSpawn ∨ AtJoin`), and
  `quantumRoundN` has a branch for each. `Join.lean`: `join_step` gives `Joined` (the
  frame state `Q` with the old task records, and `s' = {Q with tasks := joinT Q.tasks t}`)
  or `JWaited` (`jwaitState`, the joined task is not done, `s.cur < t`).
  `runInv_join` (`RunN.lean`) gives `RunInv` after `Joined`: the records change only by
  `RecMap` (state, wait and wait number stay), and the joined record stays done
  (`TaskSt` case 4 allows no result for a child).
- *`WaitHeld` is a structure.* Field `scope` is the old fact; field `join`: a task that
  waits for a `join` of `j` has `i < j`, and `j` is not done. `sched_after_blk` is the
  common proof of `sched_after_wait` and `sched_after_jwait`. `sched_after_end` keeps
  `join` (a join waiter that stays blocked after the wakes waits for a task that is not
  done). `SchedN.live` has a 6th case: a join waiter waits for a larger id.
- *Destinations.* `dest_tail` (`Push.lean`) is the common tail of a terminator that
  writes a whole destination local; `native_tail` uses it.
Counts: 395 theorems, 725 bodies in the scalar fragment, 477 in the program fragment
(157 with a call). Mutations m10ja-m10jd (183). Next by `pwhy`: `term scope` 24,
`call native run` 17, `call native with_timeout` 10.

**Next after step 3f: upvar locals (lent cells).** `weftir pwhy` now splits `term scope`:
17 scope bodies stop at an `Upvar` local, and 7 at a scope body that is out for another
reason. The same block (step C of M9) also keeps many handled bodies out (`handle:
handled body out`). A body that `Scope` or `Handle` starts gets, for each local of kind
`Upvar s`, the cell of local `s` of the site frame (`bindsFor`). So two frames share a
cell, and `List.Pairwise Disj s.frames` in `StackInv0` is false. In the corpus most
upvars are read only: capabilities (`Cap<Fail>`), integers, references.

Design (revised 2026-12-19; read-only lent cells). An earlier revision let the child
write its lent cells and gave the site an "unlent view" (steps D1-D5). That needs a
second `FrameInv` of the site, so it was replaced by this design:
1. *A ghost field on the child.* `Frame.lent : List LocalId` (default `[]`): the upvar
   locals that got a cell of the site. `mkFrame` sets it (`lentOf`). No step reads it,
   so the machine does the same steps (diff-run 164/164 same). Done (C1).
2. *Own cells.* `SFrame.ownCell` is the cell of a local that is not in `lent`.
   `Disj x y` (frame `x` above frame `y` in the list) reads the own cells of `x` against
   all cells of `y`: it is not symmetric. A lent cell of a child is a cell of a frame
   below it (`FrameInv.lent`: `LentOk`). Two frames of other tasks use `DisjR` (all
   cells against all cells).
3. *No write of an upvar local.* The checks refuse a write, a `Live`, a `Consume` and
   a move of a whole upvar local (`!upvarL` in `stmtFrag`, `opKindM`, the argument
   checks, `Vec.push`/`Vec.len`, `spawn`, `join`) and a destination that is an upvar
   local (`Frag.udests`, `Frag.uret`). `FrameInv.notLent` turns `upvarL = false` into
   `l ∉ f.lent`.
4. *Footprints on own cells.* `Foot`, `FootP` and `LinFoot` keep the cells of the
   frames below except the own cells of the top frame (`∀ l ∉ f.lent, ...`), so a lent
   cell keeps its value through each step of the child. `NewCells` keeps the lent part.
5. *Frame order.* A swap of frames (a `resume`, the return of a clause) uses
   `pairwise_swap3` with `OwnedIn` (each cell of the moved frames is an own cell of a
   frame of them or of a frame below both parts; from `LentIn`: `lentIn_head`,
   `waits_lentIn`, `chain_lentIn`). In `FreshInv` the parked frames are in `Disj` order
   below the clause frame and above the frame `g` at the `handle`, because a parked frame
   can have lent cells of `g`. So `perform` and the clause return need no swap.
6. *Frames of an unwinding.* `FrameU.lent`: only upvar locals hold lent cells;
   `FrameU.notLent`. `framesU_pop` and `keep_endState` take the body of the frame.
7. *Entry and return (next).* `Scope` gives the binds; the child `FrameInv` gets the
   values of the lent cells from the site invariant (`mkFrame` binds, the "all cells
   new" fact of `stack_scope` keeps only own cells). `endFrame` skips foreign locals, so
   the lent cells stay with the site.
Steps: C1 ghost field (done); C2a `FrameInv.lent` (done); R1 own-cell `Disj` and
footprints, no write of an upvar local (done, see "As built (R1)"); R2 scope entry with
lent cells; R3 scope bodies with upvars in the fragment; R4 handled bodies.

As built (R1, 2026-12-19): all of items 2-6. The checks of item 3 take 17 bodies out of
the scalar fragment (bodies that write or move an upvar local, or that capture one in a
closure: `cloOpsOk` asks `!upvarL` because the capture marks the cell kept). Mutations
m10ua, m10ub; 21 older mutation scripts follow the changed lines. Counts: 400 theorems,
708 bodies in the scalar fragment, 475 in the program fragment (157 with a call).
`weftir why` names a write of an upvar local.

As built (R2 and R3, 2026-12-19): a scope body can have upvar locals.
- `entryC` and `entryI` clear the upvar locals (`upClear`): an upvar local gets its cell
  from the site after `mkFrame`. The scope entry states `sEntryC` and `sEntryI` add a
  `live` of each upvar local (`upOps`) to `sEntryC0` and `sEntryI0`.
- `Lent.lean`: `lendCell`, `lendAll` and `bind_inv`, `bindAll_inv` (a lent cell of a
  frame below, with a value of the kind of the local and no `kept` mark, keeps
  `FrameInv`).
- `SiteBinds.lean`: the machine side. With `SiteOk` (each source local has a cell and no
  view), `bindsFor` gives `siteBinds` (`run_bindsFor`), and the loop of `mkFrame` gives
  the cells of `lendAll` with `sitePairs` (`cellStep_lendAll`); `lentOf` is the list of
  the upvar locals.
- `sFrame` is now `lendAll (sFrame0 ..) (sitePairs cb f)`. `scope_entry` takes
  `LendOk` (site conditions, distinct sources, values of the kind, no `kept` mark) and
  gives the cells of the frame as own new cells or lent cells of the site frame.
- `ViewVals.keys`: only an environment local has a view. `LendOk` comes from the site
  `FrameInv`, `ViewVals` and the checked `UpSite` (`lendOk_of_site`).
- Checks: `scopeBodyB` allows upvar locals (also as foreign locals) but not as the result
  local; `scopeB` takes the values at the terminator and asks `upSiteB`. Mutations
  m10uc-m10uf.
- Yield: 708 scalar, 476 program (157 with a call), 412 theorems. Most scope bodies with
  upvar locals stop at a closure (`s.spawn(|| ..)`, 17 bodies), before the upvar locals.
- R4 (handled bodies with upvar locals) is not done: `weftir upv` shows that each such
  handled body stops at another item first (callee out, closure, scope body), so R4
  gives no body now. (Done later: see "As built (H1 and
  H2)".)

#### As built (H1 and H2: upvar locals in handled bodies and clause bodies, 2026-12-22)

Trials with `sorry`: upvar locals in handled bodies +4 bodies, in clause bodies too +5.

- **H1, handled bodies.** `lend_site` (`SiteBinds.lean`) is the common part of a scope entry
  and a `handle`: a new frame with its own new cells takes the cells of the site frame for
  its upvar locals and keeps `FrameInv`. `hFrame` is now `lendAll (hFrame0 ..)
  (sitePairs cb f)`. `HandledOk` allows a plain or an upvar local, a foreign local must be
  an upvar local, and the result local and the capability local are not upvar locals.
  `ProgFrag.handle` has `UpSite` for the handled body, and `handleB` checks it (`upSiteB`)
  with the values at the terminator.
- **H2, clause bodies.** The machine stores the binds of a clause in the `handle` mark, and
  uses them at the `perform`. `siteClauses env hd g0` is the clause list that a `handle` in
  frame `g0` makes. `MarkOk` has `ClausesOk` in place of `c = plainClauses hd`: some frame
  `g0` made the clauses, its cells have good values for each clause body (`LendOk`), and
  they are cells of a frame `w` below the mark. The frame `w` is not always the frame
  directly below: a `resume` puts the mark on the frame of the clause, and the frame of the
  `handle` stays lower in the stack. `LendOk` is on cells, so each step that keeps the
  values of the frames below keeps it (`ClausesOk.keep`).
- `clause_entryL` gives the clause frame `cFrameL` (`cFrame` with lent cells). Each cell of
  the frame is an own new cell or a lent cell of a frame below. `stack_perform` uses both
  cases: a lent cell is in a frame that waits, and `Disj` looks at own cells only.
- `ClauseOk` allows upvar locals as `HandledOk` does; the continuation local is not one.
- **Limits.** Upvar locals are read only, as in scope bodies. A clause that takes the
  `fail` of a timeout or of a failed scope has no upvar local (`TmH`, `FailH`): the frame of that clause is
  built after an unwinding (`UnwTF`), with new cells only.
- Mutations: `m9ua` and `m9ub` (handled body: site, result local), `m9b` and `m9uc` (clause
  body: site, continuation local), `m9ud` (the clause of a timeout), `m9ue` (the frame of
  the `handle` is not below the mark). `mup` is moved to the new text.
- Yield: 607 bodies in the program fragment (225 with a call), 864 scalar, on the 179
  accepted programs of `cargo xtask ir-corpus`. The commit before has 602 (224) on the same
  programs; its note says 589 because it used an older set of 176 programs. H1 gives 4 and
  H2 gives 1. With U5g.7 part 3
  (13 more) the count is 620 (230 with a call). After the merge of main (PR 377 and PR 368) it is 669
  (247 with a call) on 180 programs.

#### Next after R3: spawned closures with captures (plan, 2026-12-19)

`weftir capm` on the 176 accepted programs: the closures of scope bodies capture upvar
locals as `Kept` (12 of a reference, 7 of data) or as `Cap` (11, a capability). A typical
body is `scope { s => let u = s.spawn(|| api.user(id)) ... }`: the closure captures `id`
(an upvar local of the scope body, `Kept`) and the capability of `net` (`Cap`). Today
the spawn check takes only closures with no capture (step 3d.3), and `CapPre` has no
`Cap` case. Facts from the machine:
- `mkClosure` with `Kept` sets the `kept` mark of the cell of the local, and the closure
  value holds that cell. With `Cap` it copies the value into a new cell with the
  `capture` mark. Only `Dead` (unbind, no free) and `ownCells` (not at the frame end)
  read the `kept` mark: a kept cell is left in the heap, which is not UB.
- A `Kept` capture of an upvar local marks a lent cell: a cell of a frame below, whose
  `FrameInv.live` says `kept = false ∨ keptL bd x` (`chain_keep` asks the `kept` marks of
  the frames below not to change).

Steps:
- K1. `FrameInv.live` allows a `kept` mark on a cell whose value has no linear id (the
  only effect is that the cell stays in the heap). The keep lemmas of the frames below
  allow a new `kept` mark on such a cell.
- K2. `cloOpsOk` takes a `Kept` copy of an upvar local of a flat kind.
- K3. `Cap` captures in `CapPre`: the closure owns a new cell with the `capture` mark.
- K4. A spawn of a closure with captures: the frame of the child task has views into
  lent cells of the parent task and into its own captured cells. No frame writes a lent
  cell while the scope lives (R1, the site frame waits under the scope), so the reads of
  the child task are safe. The task invariant gets the view cells of each child task.
The yield comes only with K4. A perform of the child task through a captured capability
needs a handler of another task (not in the first cut).

#### As built (K1a and K3, 2026-12-19)

- K1a. `FrameInv.live` says `kept = false ∨ keptL bd l ∨ plainL tys bd l` (`plainL` moved
  to `Inv.lean`): the value of a plain local has no linear id, so a kept cell of a plain
  local that stays in the heap is not a fault. An upvar local has a scalar kind, so it is
  plain (`plainL_of_kind`): `bind_inv`, `bindAll_inv` and `LendOk` do not need
  `kept = false`, and `UpSite`/`upSiteB` drop the `keptL` check of the source local
  (mutation m10uc removed). The keep lemmas of the frames below (`chain_keep`) still ask
  for the same `kept` marks: K2 must relax them.
- K3. `Cap` captures. `CloOk`/`stmtCloB`: a `Cap` capture copies a whole local, and a
  capture is `Cap` if and only if its field holds a capability (`fieldCap`, `capCap`).
  `cloOpsOk` takes a copy of a local (also an upvar local) for a capability field.
  `capStep` has a `Cap` case (a new cell with the copy and the `capture` mark, as the
  machine), `CapPre` and `CapCell` have a fourth case, `inv_capStep` proves it, and the
  closure value gets the cell as `KeptBelow` (a capture cell with a `FieldVal`).
  Mutations m10ka, m10kb. Yield: 716 scalar (+8 scope bodies) / 476 program.
- `weftir pwhy` gives the reason of a spawn. The next blocker: 7 spawned closure bodies
  perform through a capability field of the environment (`term perform: capability
  field`), then K4 (spawn of a closure with captures). These 7 bodies all `fail` through
  a captured `Fail` capability to a handler of the parent task (a cross-task abort):
  heavy, so it waits.
- String interpolation with moves: `rvKindM` takes a `Concat` whose operands are read
  from left to right with moves (`opsKindM`), each of a shape that `showVal` can show
  (`concat_step`, `safe_forIn_list`). Mutation m5ca. Yield: 752 scalar / 501 program
  (164 with a call).

#### As built (step T: task handle results, 2026-12-19)

A function or a scope body can return a task handle.

- `Frag` has no `tret` now. `tretE`: when the result local is a task handle local, it
  has a cell at the entry in the cell annotation (the cell holds `moved` there).
  `tentry` excepts the result. `Frag.noTskAtRet` excepts the result, and
  `ownList_noTask` takes the result cell: the `Return` moves the handle out of that
  cell first, so the end of the frame drops no handle.
- `RetOk` has a fourth case: the result local and the destination are task handle
  locals (`retB`). `callFrag` lets the destination of a call of an item or of a `Scope`
  be a task handle local.
- `stack_return`: the result is `.task t` with `ResT s t` (from `TsksAt` of the callee),
  and the store to the destination is `store_tsk_inv` (moved to `Return.lean`).
  `deliver_drop` now takes any old value: the drop of an old handle puts the task on
  `droppedTasks`, which no fact reads (`deliver_dropN` is the old form).
- `start_inv` has no `tret` argument: `ArgQ` says that the result cell holds `moved`.
  A task whose root body returns a handle is not a problem: `ChildRet` already asks a
  child task for a result of the shape of the handles.
- Mutations m10tra, m10trb; m10v updated; m10w removed (`tret` is gone). Yield: 785
  scalar / 512 program (164 with a call).

### 4.4q Design: owning values with `Vec` parts (stage O)

Part 6 of M6 (4.4f) made owning shapes, but an owning local can hold only data
(`CellVal`: `Flat v`), so no statement makes an owning value with a `Vec` part. Step B2
was blocked by the fuel of `treeBufs`: a moved `Vec` has its buffers at `treeDepth`, but
in a struct field it must have them at `treeDepth - 1`, and nothing bounds the depth of
the elements in its buffer.

Trials on the 176 accepted programs (2026-12-19, checks only): literals, moves, call
arguments and call results of owning shape give +7 scalar / +5 program. Then 39 bodies
stop at a reference to an owning local and 23 at a reference into a `Vec` field.

- **O1, the fuel.** `OwnInv.flat`: each buffer of a cell that holds a list holds `Flat`
  elements (a `Vec` has flat elements: `vecOf`, `VTy.ownOk`). `treeDepth :=
  2 * flatDepth + 2`. Then a value of an owning shape `k` (depth at most `flatDepth`)
  whose `Vec` parts point to such buffers has its buffers at `treeDepth`, whatever the
  depth of the place it came from (`tree_of_shape`). No new body.
- **O2, the values.** The owning case of `CellVal` takes a value of the shape (`ValOk
  k v`, with `Vec` parts). A store to an owning local drops the old tree
  (`dropBufs`). A struct or tuple literal into an owning local: each operand is a flat
  value of the field shape, or a move of a whole `Vec` or owning local of the field
  shape (`ownAssignOk`); the moved values are loose (`Loose`) and their buffers go to
  the cell. `l = move x` of whole owning locals.
- **O3, calls.** `ArgsTyped` and `RetOk` get the owning case, as the `Vec` case.
- **O4, references to an owning local.** `&x` and reads of flat parts through it.
- **O5, receivers into a `Vec` part.** `&x.v`, and `Vec.push` and `Vec.len` on it.

**As built (O1).** `OwnInv.flat` (Bufs.lean) and `treeDepth = 2 * flatDepth + 2`. The
loose values of a call carry the same fact for their buffers (`BufsFlat`, the last
part of `Loose` and of `OwnLoose`). Each store that writes a list to a buffer shows that
its elements are flat: the push of `Vec.push` takes `Flat x` (from `vrefOf`), a new
`Vec` has no elements. `tree_vec_flat` (Own.lean): a `Vec` whose buffer holds flat
elements has the buffers `[b]` at each depth above `flatDepth + 1`; `bufs_vec_flat`
(Push.lean): the `Vec` in a cell owns only its buffer. O1 adds no check, so it has no
mutation. 416 theorems; yield unchanged.

**As built (O2).** `CellVal` (Inv.lean): the owning case is `∃ k, ownOf l = some k ∧
(Flat v ∨ ValOk k v)`. `CellVal.flat'` takes `linOf l = some k` (a linear shape has no
`Vec` part). New file `OwnAgg.lean` (between `Linear` and `Stmt`; `Loose` moved there
too):
- `OwnD d v`: the parts of `v` to depth `d`, with a `Vec` as a part of depth 1.
  `ownD_tree`: a value of `OwnD d` whose buffers hold flat elements has the same
  buffers at each depth from `d + flatDepth + 1`. `ownD_of_valOk`: a value of an
  owning shape is `OwnD` of the depth of the shape.
- `OwnOp`/`OwnOps`: a part is a flat value of its shape, or a move of a whole `Vec`
  local or a whole owning local of its shape. `mapM_own` reads the parts; the values
  are `Loose`, and the buffers of each cell only get fewer (`BufsSub`).
- `OwnRv`: a tuple or a struct literal of such parts (`loose_agg`), or `l = move x` of a
  whole owning local that is not linear. `ownRv_step`, `store_own_inv` (the store after
  `dropBufs` of the old value), `own_assign_step`.
- Checks `ownOpB`, `ownOpsB`, `ownRvB`, `ownAssignOk` (a new case of `assignOk`).
  Mutations m10oa-m10od. 421 theorems. Yield: 790 scalar / 517 program (169 with a
  call), from 785 / 512.

**As built (O3).** The linear case of `ArgsTyped`, `LinArg` and `argsTypedB` uses
`ownOf` in place of `linOf`: a move of a whole owning local is an argument for an owning
parameter of the same shape (`linArg_safe` with `move_own_inv`; the new cells own the
loose buffers, `own_extend_loose`). `RetOk` has a 5th case: one owning shape that is not
linear (`retB`); `stack_return` stores the result with `store_own_inv`, as for a `Vec`.
`callFrag` and `linArgOk` take owning locals. Mutations m10oe, m10of; m8d, m8e, m10tra
updated. 422 theorems. Yield: 793 scalar / 519 program (171 with a call).

**As built (O5).** A receiver can refer to a `Vec` field of an owning local:
`r = &x.j`, where `x` has a value, `x` is a target of `r`, field `j` of the shape of
`x` is a `Vec` of the element shape of `r`, and no closure keeps `r` (`vrefRvOk`).
`VRefAt` now has a path `ps`: `VecPath x ps e` (a `Vec` local with `ps = []`, or an
owning local with `ps = [j]`) and `VecIn s b ps` (the value of cell `b` has a `Vec` at
`ps`). A kept receiver has an empty path (`ps = [] ∨ keptL bd r = false`), and a
`ByRef` capture needs targets with no owning shape (`cloOpsOk`, `CapPre`, `CapCell`,
`CapOk`): the view of a `vref` field of a closure stays a reference with an empty path.
`vrefs_storeCell` takes a store that keeps a `Vec` at each `Vec` path of the target
(`valOk_vecPath`). `vref_target` gives the cell, its value `w` with `OwnD flatDepth w`
and the `Vec` at the path; `get_vec_tree` finds the buffer of the `Vec` in the buffers
of the cell. `push` stores a longer list of flat elements in the buffer: the buffers of
each cell stay the same (`own_bufStore` with `ownD_tree_swap`, `SameOrFlat`).
Mutations m10og, m10oh, m10oi. 426 theorems. Yield: 816 scalar / 542 program (193
with a call).

**As built (O4).** O4 came after O5 and makes the receivers of O5 general. Before, a
receiver had the type `&Vec<e>`. Now a receiver has a type `&T` where `T` has a *heavy*
shape (`VTy.heavy`, Targets.lean): `.vec e` with flat elements, or an owning tuple,
struct or linear struct with a `Vec` part. `vrefOf` gives the target shape `k`, not the
element shape. A shape is either flat (`refKindOf`) or heavy (`vrefOf`), not both.

- **The invariant.** `VecIn s b ps k`: cell `b` holds a value of a heavy root shape
  `k0`, and `k0` has the part `k` at path `ps` (`heavyPath`: struct, tuple and linear
  struct fields; no enum step). `VecPath x ps k` says the same of the shape of a local.
  `VRefAt` and `VRefBelow` hold for each `k`. A kept receiver can now have a path: the
  condition `ps = [] ∨ keptL bd r = false` of O5 is gone. A `ByRef` capture still needs
  targets with no owning shape.
- **How to make one.** `vrefRvOk`: `r = &x.ps`, `r = &(*x).ps` of a receiver `x`, and a
  copy of a receiver. `envVRefOk`: `r = &(*env.j).ps`. In each case the part at `ps`
  has the target shape of `r`, and the targets of `x` are targets of `r`
  (`vref_part`, `vref_rv_step`, `vref_assign_of`).
- **Calls.** `ArgsTyped` and `ArgV` have a 6th case (`VRefArg`, `vrefArg_safe`,
  `vrefArgOf`): a copy or a move of a receiver, for a parameter of the same target
  shape. Each target of the receiver must have a value: `VRefAt` says nothing about a
  target with no value. The targets are protected from the later arguments. In the new
  frame the parameter is a `VRefBelow`, as a receiver from the environment
  (`entry_inv`).
- **Reads.** `placeKind` takes `(*r).ps` of a receiver `r` whose targets have a value,
  when the part has a flat shape (`vecIn_target`, `valOk_heavyPath`).
- **Not done.** A write `(*r).ps = v`: `Keeps` allows a changed value only when its root
  shape is flat. A trial with this check adds no body. The next limit is the
  elements of a `Vec` through a reference: `for e in (*r)` and the `Bounds` check of
  `(*r)[i]` are the first refused item of 41 bodies. The invariant knows no shape of the elements of a
  buffer, so this is a stage of its own.

Mutations m10ora-m10ord are new; m6j, m6k, m7ze, m10og and m10oh have new texts (m10og
tested the condition that is gone). 524 theorems. Yield on the
corpus of `ir-corpus`: 913 scalar / 626 program (237 with a call), from 864 / 615 (229).

**As built (O6).** O6 takes the parts of loops and bounds checks that need no fact about
the elements of a buffer.

- **`Unreachable`** (a `match` with no arm for the value) is a fault of the machine, not
  an undefined step. `termFrag` takes it with no condition.
- **`Bounds pl i` and `Len pl`.** `heavyPlace` gives the shape of a place `x.ps` or
  `(*r).ps` whose root has a heavy shape. When the shape is `.vec e`, the place holds a
  `Vec` whose buffer holds a list (`heavyPlace_safe`, `elems_safe`: the tree of `OwnInv`
  has the buffer). So the check of an integer index passes or is a fault (`bounds_safe`).
  Each target of `r` must have a value, as for a read (O4).
- **`for i in a..b`.** The shape `rng` is the shape of `.iter (.range a b)`. It is flat, so
  each rule for flat data holds for it. `vtyOf` gives it to `Iter<int>`. The type of an
  iterator over elements can also be `Iter<int>`: only a range literal makes a value of
  this shape, and the check refuses `.Iter (.Elems _)`.
- **`IterNext`** stores the next iterator and the counter, then goes to the body, or goes to
  the block after the loop (`iterNext_run`). It is the first terminator of `termFrag` whose
  edge gives a value to a local. So `step_at` now keeps the edge ops, and the check asks
  that the two successors are different.

Mutations m10osa-m10osh; m6e has a new text. 530 theorems. Yield on the corpus of
`ir-corpus`: 929 scalar / 640 program (237 with a call), from 913 / 626 (237).

**Design of the next step (elements of a `Vec`).** A trial of the checks shows the gain
of the rest: `v[i]` reads, `&v[i]`, `for e in v` and `Vec` literals give 959 scalar / 664
program (246 with a call). `Iter (.Elems _)` is the first refused item of most of these
bodies. The rest needs these facts, which the invariant does not have:

1. *The shape of the elements.* `ValOk (.vec e) (.vec b)` does not read the heap, and
   `OwnInv.nolin` only says that the elements have no linear id. An empty buffer has each
   element shape, so the heap does not give the shape. Choice: `Val.vec` gets a ghost tag
   (the element shape of the local that takes the new `Vec`), which the machine sets in
   `Vec.new` and in a literal and never reads. Then `ValOk` compares the tag, and `OwnInv`
   says that each buffer holds elements of its tag. Not chosen: a heap typing as an extra
   argument of each invariant.
2. *The index is in range.* A place step `Index` past the end is an undefined step. The
   `Bounds` statement stands directly before the use in most cases, so the position of the
   frame must carry its result. For `for e in v`, the iterator carries the range.
3. *A reference to an element.* `RefAt` needs a case for a buffer that a cell of a target
   owns. It must stay good when the callee pushes to the `Vec`: a buffer does not get
   shorter while it lives. Each frame rule must carry this fact.
4. *An assignment to a `Vec` local* must ask that no reference to an element of the old
   buffer has a value.

Step 1 changes `Val` and the machine, and about 200 places in the proofs. So it must not
run at the same time as other open work on the same files.

**As built (E1).** Steps 1 and 2 of the design: a read of `v[i]` after its bounds check.

- **The ghost tag.** `Val.vec buf tag` and `Val.list tag vs` hold the shape of the elements
  (`Option VTy`). `Vec.new` writes the tag: `destTag` takes the shape from the type of the
  local that gets the new `Vec` (`tagOf`). `push`, `pop` and `clear` keep the tag of the
  buffer. No step reads a tag, so the runs do not change (`diff-run`: 189 of 189 the same).
  The machine needs `VTy`, so its
  definition is now in `Sem/Shape.lean`.
- **The invariant.** `ValOk (.vec e) (.vec _ t)` is `t = some e`. `OwnInv.nolin` says that
  each element of a buffer with the tag `some e` has the shape `e`, and the tree of a cell
  says that the tag of a `Vec` is the tag of its buffer (`bufOf`).
- **The checked index.** `guardsAt blk n` is the list of the `Bounds` statements that stand
  directly before statement `n`, with a local as the index. `At` has a new field `guard`:
  each of these indexes is in range (`Guard`). A `Bounds` statement adds its index
  (`bounds_guard`), and each other statement empties the list, because it can change the
  index or the buffer. So a write through another reference is not a problem.
- **Other tasks.** Another task can change the heap while a task waits. A task waits only
  at the start of a block or at a terminator, and `guardsAt` is empty there. `PreMoveS`
  says this for the top frame (`NoGuard`), and `Moved` says that a terminator comes to the
  start of a block.
- **The statements.** `ixFrag` takes `l = v[i].ps`, `l = a op b` and `print` with operands of
  this form (`ixKind`, `index_safe`, `ix_step`). The `Vec` can be a part of a local or a part
  of the target of a reference (`heavyPlace`).
- **Not done.** `v[i]` as a call argument or in a literal, a write `v[i] = x`, and steps 3
  and 4 of the design (`&v[i]`, `for e in v`). Stage E2 below does the loops over scalars.

Mutations me1a-me1i; m10ja has a new text. 693 theorems. Yield on the corpus of
`ir-corpus`: 940 scalar / 690 program (251 with a call), from 933 / 683 (250).

**As built (E2).** A part of step 4 of the design: a loop `for x in v` over elements of a
scalar shape (integer, string, bool, unit, duration).

- **The machine.** The interpreter copies a scalar item of a loop, and the Lean machine kept a
  reference to the element. After `v = w` in the loop body the machine read a freed buffer,
  but the interpreter did not. The machine now copies a scalar item (`Val.isScalar`), and it
  reads the length of the buffer at each step, as the interpreter does. New program:
  `for_copy.wf`.
- **Iterator locals.** The type of an iterator does not show its source, so `iterElems` looks at
  the assignments: a local that gets `Iter (Elems _)` in some statement has no value shape.
  `itrOf` gives the shape of its elements (`ItrOf.lean`). The target analysis has an edge from
  such a local to the local of the `Vec`, or to the targets of the reference to it.
- **The invariant.** The new field `itrs` of `FrameInv`: an iterator local with a value holds
  an iterator over the buffer of a `Vec`, which is a part of the value of a cell `b` (`ItrAt`).
  `b` is the cell of a target in the frame, or a cell of a frame below. The value of `b` has a
  `Vec` part, so `Keeps` keeps it exactly. No fact says that the buffer keeps its length,
  because the machine reads the length at each step.
- **The frees.** A store to a whole `Vec` local or owning local frees the old buffers. Each such
  store asks `itrFree`: no iterator local with a value can point to the destination. This
  is a new check for `l = move x`, for a literal, and for the destination of a terminator
  (`Frag.idests`). A `push` to the `Vec` in the loop keeps the buffer, so it needs no check.
- **The loop.** `itrAssignOk` and `itr_assign_step` for the assignment, `iterNextOk` and
  `itrNext_run` for `IterNext`. An element of a buffer has the shape of the tag (stage E1), so
  the copy is a value of the local of the loop.
- **Not done.** `&v[i]` and a loop over elements that are not scalars: the item is a reference
  into the buffer. A trial shows only 4 more bodies in the program fragment. These need a
  buffer case of `RefAt`, and a two-state fact that a list does not get shorter.

Mutations me2a-me2j; m10osa-m10osd and m10v have a new text. 702 theorems. Yield on the corpus
of `ir-corpus`: 952 scalar / 704 program (254 with a call).

**As built (E3, 2026-12-25).** A call `Vec.clear(move r)` on a receiver whose result goes
to a whole local of kind `unit` (`ClearOk`, `ClearCall` in `NativeCall`, `clearB`). The machine
stores an empty list with the same tag in the buffer, then drops the old elements. The tag of
the buffer is the shape of the elements (E1), and the shape of a receiver to a `Vec` is flat
(`vrefOf_depth`), so each element is flat and its drop does nothing (`run_drop_flats`,
`run_native_clear`). The store of a new list to a buffer keeps the invariant when each
element of the list is of the tag (`own_bufSet`, `inv_bufSet`; `own_bufStore` and
`inv_bufStore` for `push` now use them). The buffer stays at its address, so an iterator over
it stays good: the machine reads the length at each step (E2). Mutations me3a-me3c. 713
theorems. Yield on the corpus of `ir-corpus`: 1000 scalar / 737 program (269 with a call),
from 1000 / 732 (264).

**As built (stage A, 2026-12-25).** An `assert` terminator whose condition is a bool
(`callFrag`, `assert_kind`). It is a leaf terminator: it pushes no frame. When the condition
is `true`, the step goes to the next block, as for a `goto` (`assert_true_step`, a step of
the frame through `stack_frame`). When it is `false`, the task aborts: the machine makes the
frames an unwinding that ends the task with a failure. This is the same state as a `fail`
that goes to the root, so `abort_ok` gives `UnwF` (`Assert.lean`: `stack_assert`). So a body
of `B` with an `assert` asks that each body of `B` can abort (`ProgFrag.assert`, the
`Assert` case of `callB` with `allAbortB`). Mutations ma1a-ma1c. 717 theorems. Yield on the
corpus of `ir-corpus`: 1011 scalar / 740 program (271 with a call), from 1000 / 737 (269).
The other bodies with an `assert` are in a program whose bodies can not all abort.

**As built (stage UL, 2026-12-25).** A body that can abort can have upvar locals (U5f.4c
had `LightBody.noUp`). The lent cells of a frame of an unwinding are cells of its site, and
the site can be below the unwinding: an unwinding to a `handle` mark holds the handled body,
whose upvar locals have cells of the frame of the `handle`. So an unwinding owns only the
own cells of the code frames inside it (`SFrame.ownCell`: `innerOwn`; `SFrame.cellOf` has
the own cells first, then the lent cells, `innerLent`). `LentIn` gets a clause for an
unwinding: a cell of it that it does not own is a cell of a frame below (`lentIn_cell`,
`lentIn_unwind`, `unwind_lentIn`, `code_unw_lentIn`). The machine does not end a lent cell
(`ownCells` skips foreign locals), and `Abortable` asks that an upvar local holds no linear
value (`unwL`), so the unwinder takes nothing out of a lent cell (`frameInv_U`). Two cases
keep "no lent cell" as a rule of the program: a clause frame at a late timeout is a new
frame (`late_fresh` takes `G.lent = []`), and a program where a clause calls `sleep` has no
upvar local (`NoKidsE`, `FrameU.lent_nil`), because the pad step reorders the frames
(`framesU_perm`). Mutations mul1-mul3; muu, m10i, mvp, mvs and mxi are retargeted. 730
theorems. Yield on the corpus of `ir-corpus`: 1011 scalar / 749 program (279 with a call),
from 1011 / 740 (271).

**As built (stage V, 2026-12-25).** A call of `sim.clock.advance` with one constant
`Duration` and a destination of kind unit (`AdvanceCall` in `ProgFrag`, `advanceB`). The
call moves the clock of the simulation and fires the due timers, so it changes other tasks:
it is a step of the scheduler, as `spawn` and `join` are (`AtAdvance` is a case of
`AtTask`; the branch in `quantumRoundN`). `RunN.lean` is now three files: `RunN.lean`,
`Advance.lean` and `RunQ.lean` (the quantum loop and the run of `main`). The proof of
`advanceClock` (`advanceClock_safe`) keeps `RunBase`: the split of the timers reads no
state (`safe_split_loop`), the skew of the simulation changes no invariant (`skew_core`),
and the firing of the due timers keeps `AdvJ`, an invariant of the other tasks while the
task runs (`fireTimers_all`). A wake timer wakes a blocked task that is not the running
task (`wake_coreU`, `wake_coreN`); a timeout timer adds its id to the expired ids, and the
running task sees it only at its next interrupt point. After the move, the unit goes to
the destination as after a call of a native function (`native_tail`, `stack_framePost`,
`advance_step`). Mutations mad1-mad3. 737 theorems. Yield on the corpus of `ir-corpus`:
1011 scalar / 765 program (292 with a call), from 1011 / 749 (279).

**As built (stage Q, 2026-12-25).** `==` and `!=` of two values of one flat shape: a tuple,
a struct or an enum of scalars, capabilities and range iterators (`binKind`). The machine
compares them with `valEq`, which reads no heap cell for such values (`EqD`: no reference,
no `Vec`, no box; `run_derefVal_eqD`). Values of two variants or of two lengths compare as
`false`, and other pairs stop the run as unsupported, which is not UB. So the comparison
has no UB and keeps the state (`valEq_go_safe`, by induction on the fuel; `safe_eqLoop`
for the loop over the parts). Mutations mq1-mq3. 741 theorems. Yield on the corpus of
`ir-corpus`: 1020 scalar / 765 program (292 with a call), from 1011 / 765.

**As built (stage SK, 2026-12-26).** A `spawn` of a closure whose captures are all copies
of capabilities (`capEnv`, in `spawnSrcB` and `ProgFrag.spawn`). The machine gives a copied
capability a new capture cell (`mkClosure`), and no step writes a capture cell
(`BgKeepG`), so the new task can read it while its parent runs. `KeptOk` now says that the
field of a kept capture is not a capability, and `KeptBelow`, `ArgCap` and `ArgCapH` say
the same for a cell of a frame below. So each capture cell of such a closure is a capture
cell with a capability (`keptOk_capEnv`). The first frame of the new task views these cells
(`entryFrame` with `caps`, `push_inv` and `start_inv` with `caps`; `run_valueFrame_clo`,
`spawn_child`). Mutations msk1-msk3; m10t is retargeted to `capEnv`. 743 theorems. Yield: +6
program bodies on the 187 programs of stage Q (1020 / 771); `ir-corpus` now has 188
programs: 1026 scalar / 772 program (294 with a call).

**As built (stage SR, 2026-12-27).** Each spawned task has the shape of its result. The
task record has a ghost field `shape`: `spawnTask` sets it to the shape of the result
local of the body of the first frame (`retShape`), and no other step changes it
(`TasksOld` keeps the scope and the shape of each record). A task handle in a local of
shape `tsk k` names a record of shape `k` (`ShapeT`, `ResTS`; `TsksAt.res`). The check of
a `spawn` asks that the task shape of the handle local is the result shape of each body
that the closure local can hold (`spawnDestB`, `spawnDestB_sound`), and a `Return` of a
handle asks one task shape for the result and the destination (`RetOk`, `retB`). The end
of a task gives a result of the shape of its own record (`ChildRet` has `ShapeT`;
`ResFits` and `ResFitsR` read `x.shape`), and a `join` reads that shape from the record of
the handle. So the first cut, one shape for all handles of the program (`RetAll` with
`HShape`), is gone: `RetAll` only asks a data result. Mutations msr1-msr3; m10r, m10t,
m10tra, msk1 and mxc are retargeted. 750 theorems. Yield on the 187 programs of stage Q:
1020 scalar / 775 program (+4); `ir-corpus` (188 programs): 1026 / 776 (294 with a call).

**The set search of `weftir` (2026-12-27).** `weftir frag` counts a set of bodies that
`progFragB` accepts (`progSet` in `Main.lean`). The check of a body reads the set:
`allAbortB` asks each body of the set to abort, and `innerOkB` asks the same of the whole
set. Thus the check is not monotone: a smaller set can accept a body that a larger set
refuses. The old search removed refused bodies until no body went, so a body that went
only because of a body that went later did not come back. Now the search starts again,
for some rounds, from the bodies that the last set accepts (`shrinkSet`), and keeps the
largest set that `progFragB` accepts. `progFragB_sound` holds for each set, so this
changes no proof. Yield on the 187 programs: 1020 scalar / 790 program (+15, 304 with a
call); `ir-corpus` (188 programs): 1026 / 791 (304 with a call).

Stage EL (references to the elements of a `Vec`, 2026-12-27) is parked. The full proof
was built (a reference to an element is free at each terminator that is not flat), but it
gives +0: each loop over struct elements in the corpus calls a function while the
reference to the element is live, or gives the reference to the callee. A gain needs
references to elements as call arguments and a frame rule for the callee (a callee
changes only the buffers that its arguments reach). `weftir rwhy` gives, for each body
out of the program fragment, the reason at the end of its chain of callees, handled
bodies, scope bodies and spawned bodies that are out.

Trials (checks only, 2026-12-25): a `spawn` of a closure whose captures are all `Cap`
captures gives +6 program bodies. It needs the capture mode in `KeptOk`: a field of a kept
capture is a cell of a frame of the parent, and a `Cap` field is a capture cell, but
`KeptOk` does not say which, and a child task can view only capture cells. A result shape
for each spawned body (not one shape for all handles, `RetAll`) gives +4 more.

Trials for the next steps (checks only, 2026-12-25): `assert` as a terminator gives at most
11 scalar / 4 program bodies (a false condition aborts the task, as a `fail` to the root,
so it needs `AllAbort`); `Vec` literals of flat elements give 4 scalar / 1 program (the
machine gives a literal no tag yet).

### 4.4r Plan: the general unwinder (stage U)

Trials on the 176 accepted programs (2026-12-19, checks changed, proofs not made) show
that `Fail`, `with_timeout` and cancel all stop at one limit: an abort (`FailOk`,
`RetAbort`) needs `AllAbort`, so each body of the program set must be `Abortable`
(light cleanup blocks, only plain locals, no `Scope` terminator). Upper bounds of the
program fragment (now 542):

| Change | Program fragment |
| --- | --- |
| `Abortable` with any locals (drop of `Vec`, owning, closure values in an unwinding) | 548 |
| also any cleanup blocks, and `perform` of `Fail` when the program has `Fail` handlers | 552 |
| also `Scope` terminators in bodies that can unwind (cancel of the children) | 577 |

Then `with_timeout` (22 bodies stop at it) and `sim.run` (18) build on this.

Steps:

- U1. Cells with `Vec`, owning and closure values in an unwinding. `unwindFrame` takes
  the linear parts out of each cell value (`extractLinear`), drops the rest and frees the
  cell. `FramesU` keeps `OwnInv` of the frames, so the drop of the buffers of a cell is
  the drop of `endFrame` at a `Return` (`own_store_drop`, `dropBufs`). `Abortable` does
  not need plain locals; a cell value has no linear id (task handles stay out).
- U2. Other statements in cleanup blocks (as the trials show they are needed).
- U3. `perform` of `Fail` with handlers of the program: as an operation of a user
  effect, each clause of `fail` is `ClauseOk` with `RetAbort`; when no handler takes it,
  the task aborts (`safe_rootOp_fail`). `FailOk` loses "no handler of `Fail`".
- U4. A `Scope` frame in an unwinding: `unwindStep` cancels the children of the scopes
  of the frames (prepass), and blocks until they are done (`block (.children ...)`);
  liveness as for `ScopeWait`.
- U5. `with_timeout`: a `timeout` mark in `Chain`, the timer of the deadline, `expired`,
  and `lateTimeout`, which starts an unwinding to the mark that ends with `failWith`
  (U3 from the frame below the mark).
- U6. Cancel of a task (`abortTask .cancelled`) and the failure of a child of a scope
  (`scopeFailUnwind`).

**As built (U1).** The cells of an unwinding can hold a `Vec`, an owning value with
`Vec` parts and a closure (`UnwindVal.lean`):

- `OwnInv.nolin` (was `flat`): the buffers of a cell hold elements with no linear id
  (`NoLin`, which gives `Flat`). Each store into a buffer already had this: an element
  of a `Vec` has a flat shape, and a flat shape has no `.lin` part.
- `CellVal`: the case of an owning local is `ValOk k v` only (the `Flat` alternative had
  one use, `storeOwn_inv`, which has `ValOk`).
- `NoLinT`: no linear id, a `Vec` and a closure are opaque. `CellsNoLin` of `FrameU`
  holds `NoLinT flatDepth`. `NoLinH h`: no linear id with the buffers and owned cells of
  heap `h`. `noLinH_of_noLinT` goes from `NoLinT` and `treeBufs` with `OwnInv.nolin` to
  `NoLinH`; `run_extractLinear_noLinH`: `extractLinear` stores each buffer and owned
  cell back and takes nothing out. `run_extractLinear_cell` packs this for a cell of
  `OwnInv`; `run_unwindFrame_free`, `run_unwindExit` and `unwindValue_U` use it.
- `Abortable`: each local is `unwL` (not a task handle local, and its owning shape has
  no linear struct, `VTy.linFree`; `cellVal_unw`), and no block ends with `Spawn`
  (`NoSpawnTerm`, `noSpawnB`: before U1 a spawned closure local was not plain, and
  `spawn_step` used that to show `¬ AllAbort`). `RetAbort` asks for a plain return local
  of the clause body (`ClauseRet.lean` reads its kind).
- Mutations mua-mue; m9w, m9y and m10i follow the new lines.

Counts: 431 theorems; 816 bodies in the scalar fragment, 545 in the program fragment
(194 with a call). The rest of the trial bound (548) is locals with a linear struct
part (part 5 of step D: `on abort`).

**Trials after U1 (2026-12-19).** From 545, with the checks changed and no proofs:

| Change | Program fragment |
| --- | --- |
| `Abortable` with `Scope` and `Spawn` terminators, any cleanup blocks, handled `Fail` | 547 |
| also linear locals (`on abort` in an unwinding) | 549 without handled `Fail` |
| also linear locals, with handled `Fail` | 557 |
| also task handle locals (the unwinder cancels the task of a live handle) | 575 |
| as the row above, but a `Fail` that no handler takes needs no `Scope` in the program | 575 |

So the gain is in programs that handle `Fail` (or return from a clause) around a scope
with tasks, and the root abort of a child (scope failure, U6) is not needed for it.
Each part alone gives little: the parts are steps to the 575 bound. Order:

- U3. `perform` of `Fail` when the program has `Fail` handlers: the handler search finds
  a handler (the clause is `ClauseOk`, with `ResumeAt` or `RetAbort`), or none (the root
  abort, `AllAbort`). `FailOk` loses "no handler of `Fail`".
- U4. Scope frames in an unwinding, and task handle locals. The first step of an
  unwinding (`pre = false`) cancels the children of the scopes of its frames
  (`childrenIn`) and blocks until they are done (`Wait.children`); `unwindFrame` of a
  `.scope` frame cancels the children that came later and blocks again, or drops the
  results of the done children (`doneResults`). A live task handle in a cell is a
  linear part (`extractLinear`): `unwindLin` marks it aborted and its `on abort` cancels
  the task. A cancelled task aborts at its next suspension point (`checkInterrupt`,
  `abortTask .cancelled`) and ends with `.cancelled`; a task with no suspension point
  ends as usual. `TaskOkN` allows `cancel = true` when `AllAbort`. Liveness: a task that
  waits for `.children ks` waits for tasks with larger numbers. A `Fail` that no handler
  takes stays in programs with no `Scope` (no child fails, so no scope failure).
- Part 5 of step D: linear values in an unwinding run their `on abort` (`runOnAbort`).
- U2. Any cleanup statements (2 bodies).

**As built (U3).** `FailRoot` (Stack.lean): a `perform` of `Fail` with an argument
text of data, in a program set where each body is `Abortable`. The user branch of
`ProgFrag.perform` takes `isStd env e = false ∨ FailRoot ...`: a handler that the search
finds takes the operation as for a user effect (the clause proof does not read
`isStd`), and with no handler on the stack the root handler aborts the task (the proof
of `FailOk` in `stack_perform`). `failRootB`; mutation muf; m9h and m9i follow the new
line. Yield +0 alone (the programs also need U4 and `on abort`).

**Design notes for the rest of stage U (2026-12-19).** Facts of the machine that the
next parts must take into account:

- `on abort` (part 5 of step D). `unwindFrame` takes the live linear structs out of the
  cells (`extractLinear`); `abortFound` marks each one `aborted` and keeps it in the
  list `ab` of the unwinding (a value with no `on abort` is a `linFault`, not UB).
  `unwindStep` with `ab = v :: more` runs `runOnAbort`: it pushes a frame of the
  `on abort` function with the argument `.strct a fs none` and no handlers; its result
  comes to the `.unwind` frame, which drops it. So: (1) `Chain` needs a base case for a
  `.unwind` frame below code frames (the code stack of an `on abort` function on an
  unwinding; about 12 chain lemmas in `Stack.lean`), and the `Return` of the last frame
  of that stack delivers to the unwinding; (2) the parameter of the `on abort` body has
  a linear type, but its value has no linear id, so `FrameInv.owns` (`ValOk (.lin ..)`,
  `LinLive`) does not hold for it: the body check must treat that parameter as a plain
  struct (a parameter that is only destructured, with `Consume` a no-op on a value with
  no id).
- Cancel (U4). A `.scope sid` mark is popped when the scope body returns; the children
  can still run until the `ScopeWait` of the parent. So an unwinding of the parent
  between the two does not cancel them through `childrenIn`: the task handle locals
  (`unwindLin` of a live handle: `aborted`, then `runOnAbort` cancels the task) and
  the `ScopeWait` in a cleanup block (U2) do it. A cancelled task aborts at its next
  `checkInterrupt` (in `sleepFor`, `yieldNow`, `blockingCall`, `forkStep`, `ScopeWait`,
  `Join`, `startQuantum` of a suspended task): each of these steps now takes
  `cancel = false` (15 places) and needs the case `abortTask .cancelled` (as the
  root abort of `Fail`, with `AllAbort`). A `join` of a cancelled task is a
  `failWith` (`joinDone`), so a live handle of a cancelled task must not be in a live
  frame (spawned closures have no captures, so the handles are only in frames of the
  owner).
- Scope failure (U6). A child of a scope has no handler marks of its parent on its stack
  (`findH` reads the frames of the task), so a `Fail` in a child goes to the root
  handler of the child: the child ends `.failed`, and `childFailed` cancels the siblings
  and makes the owner unwind (`scopeFailUnwind` in `checkInterrupt`), with
  `failWith` at the end. A program with handlers of `Fail` around a scope with tasks
  (the target programs of the trials) needs this, unless the `fail` runs in the owner.

**Decision for U4 (2026-12-19): no child fails.** A task of a scope that ends `.failed`
needs U6 (`childFailed`, `scopeFailUnwind`). To leave U6 for later, the abort of a task
by the root handler of `Fail` (`FailOk`, `FailRoot` with no handler on the stack) must
not run in a child of a scope. The check computes `ChildBodies`: the bodies that a
spawned closure body reaches by calls, closure calls, handled bodies, clause bodies and
scope bodies (a set closed under the edges of `ProgFrag`). A `perform` of `Fail` that can
go to the root is only in bodies outside `ChildBodies`. The invariant: each code frame of
a child task runs a body of `ChildBodies` (from `RootFits` of the child, a spawned
closure body, and `Chain`: each frame above a frame runs a callee of it). Then a child
ends `.ok` or `.cancelled`, `TaskOkN` loses `scope = none ∨ ¬ AllAbort`, and a cancelled
child aborts at its next `checkInterrupt` (U4a) with `AllAbort`.

Steps of U4: U4a `TaskOkN` with `cancel = true → AllAbort`, and the abort at each
`checkInterrupt` (6 places: `sleep_step`, `wait_step`, `join_step`, the start of a
quantum of a suspended task (2), the end of an unwinding); U4b `ChildBodies`; U4c scope
marks in an unwinding (`MarkU`), the first step of an unwinding (`childrenIn`, `cancel`,
`Wait.children`, liveness), `unwindFrame` of a scope mark (`doneResults`); U4d task
handle locals in an unwinding (`unwindLin` of a handle, `runOnAbort` cancels the task);
U4e `UnwindKont` and `ScopeWait` in cleanup blocks (U2).

**As built (U4a).** `Fail.lean`: `abortedState s r` is the state after `abortTask r`;
`abort_ok` gives `UnwF`, `Still` and `OthersStep` for an abort after a part of a step of
the top frame (the old proof of the root `Fail` in `stack_perform` now uses it);
`abort_here` and `abort_inv0` for an abort with no step before it;
`run_checkInterrupt_cancel` (a cancelled task with no unwinding on its stack aborts with
`.cancelled`). The steps at a `checkInterrupt` take `t.cancel = true → AllAbort` in place
of `t.cancel = false` and have one more outcome, the abort (`UnwF ∧ AllAbort`):
`sleep_step` (`run_sleepFor_cancel`), `wait_step` (`run_scopeWait_cancel`), `join_step`
(`run_join_cancel`) and `unwD_end` (`safe_checkInterrupt_cancel`). `stack_step` and
`task_step` take the new hypothesis. The flow part of `stack_step` and `task_step` has a
third case, `t.cancel = true ∧ UnwF ∧ AllAbort`: after the end of the unwinding of a
dropped continuation the flow can be `.preempt` (a back edge of `goto`), and then the
stack is an unwinding. Mutations m9z (changed), m10ca, m10cb, m10cc. 439 theorems.

Not in U4a: `TaskOkN` still has `t.cancel = false`, and the start of a quantum of a
suspended task still uses `run_checkInterrupt_false`. The change of `TaskOkN` needs the
scheduler to keep a task whose stack is an unwinding while it does not run (a preempt
after the case above, and in U4c the wait of an unwinding for the children of its
scopes): a `TaskSt` case for an unwinding and a frame rule for `FramesU` (as
`stackInv0_sw`). These go into U4c. Yield +0 (no task is cancelled before U4c).

**Order after U4a (trials, 2026-12-19).** From 545, a trial that takes each call of
`with_timeout` as of the fragment (no check of the block) gives 592 bodies; with
`sim.run` too, 617. U4b (no child fails) needs the target body of each call in `Waits`
(the call case of `WTerm` has no tie between the callee and the body of the frame
above), and a `join` of a cancelled task needs a fact that no live frame holds its
handle. So U5 (`with_timeout`) is next, before the rest of U4.

Trials with `with_timeout` taken only when each body is `Abortable` (the expiry
unwinds): 547. Then the parts of `Abortable` that each trial drops: the light cleanup
blocks 571, and any locals 588, and scopes and spawns 622 (all three). With no
`with_timeout`, the light cleanup blocks alone give +0. So the order is U5, then U2 (a
cleanup block with `UnwindKont` and other statements), then part 5 (`on abort`), then
the rest of U4.

**Plan of U5 (`with_timeout`).** The machine: the call pushes a `.timeout id henv` mark
and a frame of the block (`valueFrame`), and adds a timer `.timeout cur id`. A result
of the block that comes to the mark pops it and removes the timer (`deliver.go`). The
timer fires when the clock passes the deadline (`fireTimers`): the id goes into
`expired`, and a blocked task with a live mark of that id wakes with no value. At the
next `checkInterrupt` of the task, `lateTimeout` takes the outermost live mark whose id
expired and unwinds the frames up to it (`timeoutUnwind`, `after = .fail "timeout"
henv`); at the end of that unwinding, `failWith` performs `fail` of `Fail` from the
frame below the mark (the caller, which waits for the result of `with_timeout`).

- U5a. The mark in `Chain` (a case `.timeout id h :: .code g :: fs`, as `.scope`: `g`
  waits at a call of `with_timeout` whose block has the body above the mark). The step of
  the call (as a call of a closure value, `stack_callv`), with `Steady` that lets the
  step add a timer `.timeout cur id` (`TimersUp`). The `deliver` through the mark
  (`removeTimeout`). `TmInv` with timeout timers (`wake` becomes: a wake timer of a
  sleep, or a timeout timer of a task).
- U5b. `expired`: the hypothesis `s.expired = []` (in each step at a `checkInterrupt`)
  becomes `LateNone s`: no id of `expired` is the id of a live mark of the running
  task. `fireTimers` keeps an invariant for the tasks with a live mark: a timeout timer
  for each live mark (removed only at its pop). The case that `lateTimeout` fires: the
  frames up to the mark are an unwinding with `after = .fail` (`UnwInvR` with
  `.fail`, as `UnwD` with `.deliver`), when each body is `Abortable` (`AllAbort`).
- U5c. The end of that unwinding: `failWith` from a frame that waits at a call. With no
  handler of `Fail` on the stack: the root abort (`safe_rootOp_fail`, `AllAbort`). With
  a handler: `stack_perform` from a frame that waits (the continuation has a parked frame
  at a call, `Parked` with a second case), and the clause of `fail` returns
  (`RetAbort`).

**As built (U5a, parts 1 to 3).** `Timeout.lean` has the call step (`stack_timeout`:
the state after the call is `callState` with the mark and the timer, outcome `TimerAdd`)
and the `Return` through the mark (`stack_timeout_ret`, outcome `CalmP (tmDel s id) s'`).
`MarkList` has a fifth case (the mark), and `return_drop` and `stack_return` end in
`CalmP (tmDelM ms s) s'`. `ProgFrag` has no call of `with_timeout` yet, so
`Waits.notTimeout` makes the new cases of `Chain` absurd.

**Correction to U5b (2026-12-19).** `LateNone` (no expired id is the id of a live mark
of the running task) is not an invariant: a timer fires while its task is in a run
queue (not blocked), so the task does not wake, and it runs on with the expired mark
until its next `checkInterrupt`. So each step that runs `checkInterrupt` or
`lateTimeout` (sleep, `ScopeWait`, `join`, `resume`, the end of an unwinding, the
start of a quantum) gets a new outcome: the timeout fires, and the frames up to the
mark start an unwinding with `after = .fail "timeout" h` (`UnwT`, as `UnwD`). No
invariant on `expired` is needed for that: the ids of `expired` are free. A task that
a timeout timer wakes (with no value) has a live mark whose id is in `expired`: a new
case of `TaskSt`, and its quantum starts with that unwinding. The order of the work:

- U5b.1. `MarkU` has the mark, the unwinder steps over it (`removeTimeout`), and
  `Steady` lets a step remove the timer of a mark or add one (`TmUp`).
- U5b.2. `TmInv` with timeout timers, and `fireTimers` for them.
- U5b.3. `run_lateTimeout` (no change, or the unwinding), `UnwT` and its steps.
- U5c. The end of `UnwT`: `failWith` from the frame that waits at the call. With no
  handler of `Fail` in the program, the root abort (`UnwF`).
- U5d. The call of `with_timeout` in `ProgFrag` (a third case of `call`), the Bool
  check, and the steps of the call and of the return in the scheduler.

**As built (U5b.1, U5b.3, U5c).** `Inv.lean`: `tmDels s ids xs` (a removal of timers and
expired ids), `TmD` and `StillD` (`Still` up to such a removal); `Steady` allows it. The
unwinder steps over a mark (`MarkU` third case, `removeTimeout`). `Stack.lean`:
`LateFire s s'` (the frames up to the outermost live mark with an expired id become an
unwinding with `after = .fail "timeout" h`), `safe_lateTimeoutF`, `safe_checkInterruptF`
(no change, or `LateFire`). The `Chain` case of a mark carries `TmOk`: each body can
abort (`AllAbort`), and the effect `Fail` is the standard one with no handler in the
program. `Late.lean`: `UnwT` (the fifth case of `StackInv`), `late_ok`, `late_here`,
`late_inv0` (a fire gives `UnwT` and `StillD`), `unwT_step`, `unwT_end` (`failWith`
goes to the root handler: the task aborts, `UnwF`). `sleep_step`, `wait_step` and
`join_step` take no `expired = []`: each has a third outcome, the fire. `unwD_end`
has the fire too, but with `s.expired ≠ []`; `stack_step` and `stack_resume` took
`expired = []` until U5b.2a.

**Design of U5b.2 (2026-12-19).** The scheduler keeps `expired = []` (`SchedN`,
`RunBase`, `One`) while `ProgFrag` has no call of `with_timeout`: no timeout timer
exists (`TmInv.wake`). The scheduler work for U5d:

- U5b.2a. A task preempted in an unwinding. After the end of an unwinding to a frame
  that waits (`unwD_end`) or a `resume`, the value goes to the frame, which can go on
  at a back edge and preempt; then `checkInterrupt` runs and a timeout can fire. The
  task goes to its run queue with an unwinding on top. `TaskSt` gets a case `ready`,
  not suspended, with a stored form of `UnwT` (`FramesU` without `nf` and `ot`, which
  `SchedN` gives back from `nf` and `Sep` at the start of the quantum), a frame rule
  for it (as `stackInv0_sw`), and `sched_preempt` for it. Then `stack_step` drops
  `expired = []`. The problem: an `.unwind fs ...` frame has no `cellOf`, so the cells
  of `fs` are not cells of `taskFrames`, and `Others`, `OthersKept`, `Sep` and `IsCell`
  do not cover them for a task that does not run. The fix: `flatU` (an unwind frame
  gives its frames `fs` and then itself) in `taskFrames` and in `Sep` (over
  `flatU (StackOf s j)`); `stackInv_own` gives `OwnInv` of the state with the frames
  `flatU s.frames`. For stacks of code frames and marks, `flatU` is the identity. The
  same change lets a cancelled task (U4c) stop in an unwinding.
- U5b.2b. The ids of the marks: the ids of the timeout marks of all stacks are
  distinct and less than `nextId`, and the timer `.timeout j id` exists only for a mark
  `id` of task `j` (or for a task that is done). So a step of a task removes only its
  own ids (`TmD` of other tasks keeps their ids).
- U5b.2c. `TmInv` with timeout timers, `fireTimers` for them, and a `TaskSt` case for a
  task that a timeout woke: `ready`, suspended, `wake = none`, its stack as when it
  blocked (`SleepInv0`, or `StackInv0` at a `ScopeWait` or `join`), with a live mark
  whose id is in `expired` (kept by U5b.2b). Its quantum starts with the fire
  (`late_sleep` for `SleepInv0`, `late_inv0` for the others). A wake timer of a sleep
  that the timeout woke is old (`waitSeq`), as for a scope wait.

**As built (U5b.2a, 2026-12-19).** Part 1: `flatU` (`Bufs.lean`) in `taskFrames` and in
`Sep`; `IsCellF`, `OwnInvF` and `OthersF` (`Switch.lean`) are `IsCell`, `OwnInv` and
`Others` of the state with the frames `flatU s.frames`. `IsCell` itself does not change:
the running stack keeps its cells as before. Part 2: `Sched.lean` has `FramesUS`,
`UnwInvRS` and `UnwTS` (the stored form of `UnwT`: `FramesU` without `own`, `nf` and
`ot`), `UnwTS.toT` (it gives back those parts from `OwnInvF`, `NoFresh` and `OthersF`),
`unwTS_sw` (the frame rule), and the sixth case of `TaskSt` (`ready`, not suspended,
`wake = none`, `UnwTS`). `SchedN.own` is `OwnInvF`. `RunInv.fl` has a third case
(`preempt` with `UnwT`), `sched_preempt` takes a stack of either kind, and
`startQuantumN` starts the new case with `UnwT` (`checkInterrupt` does nothing with an
unwinding on top). `stack_resume` gives the state before `lateTimeout` and the fire;
`stack_step`, `stack_resume` and `task_step` take no `expired = []`: the flow conjunct
has a fourth case `UnwT`. Mutation `muh` (`UnwTS` without `TmOk`). The scheduler still
keeps `expired = []` in `SchedN` and `RunBase` until U5b.2c.

**As built (U5b.2b part 1, 2026-12-19).** `MarkFrom s s'` (`Stack.lean`) is the fourth
part of `OthersStep`: for each id `x < s.nextId`, a timeout mark `x` in
`flatU (s'.frames ++ contFrames s')` was a mark in the same list of `s`, and `x` leaves
`expired` only if it is a mark of `s`. So a step makes marks only with new ids and
takes out of `expired` only its own ids. Each stack step shows it with `markFrom_top`,
`markFrom_push`, `markFrom_push3`, `markFrom_mark` (the `with_timeout` call),
`markFrom_pop` (a step of an unwinding), `markFrom_sub`, `markFrom_flat` and
`markFrom_late` (a fire). `MarkFrom.trans` joins two steps. Mutation `mui` (a new mark
with an old id). `MarkFrom` also says that a new mark has an id less than `nextId`
after the step.

**As built (U5b.2b part 2, 2026-12-19).** `MarkSep s` (`Switch.lean`) is the third part
of `Sep`: each timeout mark of a stack or of a continuation has an id less than
`nextId`, two stacks have no id in common, and a stack that does not run has no id in
common with a continuation. `MarkSep.not_run`: after a step of the running task, a mark
of a stack that does not run is no mark of the running stack. `MarkSep.step` (in
`Sep.step`, which now takes `MarkFrom` and `nextId ≤`), `MarkSep.of_eq` (views),
`MarkSep.of_stacks` (a switch with no continuation), `MarkSep.of_new` (a spawn) and
`markSep_none` (the start: `sched_start` takes a stack with no mark). Mutation `muj`
(no bound on the ids). Next, U5b.2c uses `MarkSep.not_run` with `MarkFrom` to keep the
expired id of a task that a timeout woke.

**As built (U5b.2c part 1, 2026-12-19).** `SchedN`, `SchedN0` and `RunBase` do not hold
`expired = []`. At the start of a quantum of a suspended task (a new task, a woken
waiter, a woken sleeper), `checkInterrupt` can fire a timeout: `startQuantumN` uses
`safe_checkInterruptF`, and the fire gives `UnwT` (`late_inv0`, and `late_sleep` in
`Sleep.lean` for a sleeper). This found a bug in the machine and in `weft-interp`: when
an interrupt started an unwinding at the start of a quantum, the wake value stayed in
the task record, and a later wake with no value (a wake of a `join` or a scope wait)
gave that old value to the frame that waits. Program
`crates/weft-interp/tests/programs/stale_wake.wf`: a clock advance fires the timer of
a sleep and then the deadline; after the timeout, `c.join()` got the unit, and the
run stopped with "this value has no method `join`". The fix (both machines): the start
of a quantum takes the wake value before `checkInterrupt`. `diff-run` cannot run the
program (the Lean machine has no `sim.clock.advance`); the interpreter test runs it.
The case is a named test block of the file (not `main`, which the corpus tests do not
run when a file has tests), so the test fails if the old wake handling comes back.

**As built (U5b.2c part 2, 2026-12-19).** `SchedEq` has the field `expired`. The second
case of `TaskSt` (a ready sleeper) holds `WokeVal S t.wake` (`Sched.lean`): the unit of
its timer, or no value and an expired id of a mark of its stack (a timeout woke it).
`taskInv_step` takes `MarkFrom` and `MarkSep` and keeps the expired id
(`MarkSep.keep_exp`). `safe_lateTimeoutF` and `safe_checkInterruptF` give `NoLate s` when
nothing fires; `noLate_absurd` shows that a sleeper that a timeout woke fires at the
start of its quantum. Mutation `mul` (`WokeVal` with no expired id). Next (part 3):
timeout timers in `TmInv` and the timeout branch of `fireTimers` (it makes the second
case for a sleeper, and the first case for a task at a scope wait or a `join`).

**As built (U5b.2c part 3, 2026-12-19).** `TmInv.wake` allows timeout timers.
`fireTimers_safe` and `advance_safe` take a second step rule `hto` for a timeout timer
(the task is gone or done; or the id goes into `expired` and the task wakes with no
value when it is blocked with a live mark of the id; or the id goes into `expired`
only). `sched_timeout` proves the rule for `SchedN`: `SchedN.dropTimeout` (a timer of a
sleep is a wake timer, so it stays), `SchedN.exp` (more expired ids keep each
`TaskSt`: `taskSt_exp`, `taskView_exp`), and `sched_wakeN` (`run_wakeN`; a sleeper
becomes the second case with `WokeVal` none and the expired id of its live mark, a
waiter becomes the first case; `wake_sched0` takes `t.wait ≠ some .sleep ∨ WokeVal`).
`sched_advance` moved after `wakeRun_sched0`. Mutation `mum` (a fired timeout does not
add its id to `expired`). Next: U5d (with_timeout calls in `ProgFrag`).

**As built (U5d, 2026-12-19).** `ProgFrag.call` has a third case, `TimeoutCall`
(`Stack.lean`): the deadline is a `Duration` or an integer, the body is a moved closure
local whose closures have no parameter, a body in `B` and a result that fits the
destination, and `TmOk` holds. `Abortable` does not hold `NoTimeoutTerm` (the unwinder
steps over a timeout mark since U5b.1), and `Waits.notTimeout` is gone. `stack_step0`
takes `¬ AtTimeoutC` and `¬ AtTimeoutRet`; `stack_step` runs `stack_timeout_ret` (moved
to `Perform.lean`; `CalmP.del_steady`); `task_step` runs `timeout_step` (`Timeout.lean`)
and has a fifth outcome `Timed` (the step adds a timeout timer, `TimerAdd`). `RunN.lean`:
`VStep` (the parts of the view that the other tasks read; `Steady.vstep`,
`TimerAdd.vstep`), `runBase_after_vstep` and `run_after_vstep`. `Run.lean` (one task)
takes `NoSpawn`, which now also forbids a call of `with_timeout`
(`NoSpawn.not_timeout`). The check: `timeoutB`, `tmoSrcB`, `tmOkB` in `callB`
(`timeoutB_sound`). Mutations `mun` (no `tmOkB`) and `muo` (no `tmoSrcB`). Yield: no
change (545 bodies). `weftir pwhy` gives the reasons of the 22 calls: 13 have a body that
can not abort (`TmOk` needs `AllAbort`), 9 have a closure body out of the fragment. Next:
make `TmOk` local (only the bodies that can be on the stack of a task that calls
`with_timeout` must abort), or a handler of `Fail` that takes the timeout.

**Measure after U5d (2026-12-19).** `weftir pwhy` now gives the first body that can not
abort and its reason, and says if a handler of the program takes `Fail`. Of the 22
calls, 19 are in programs with a handler of `Fail` (each test program catches the
`fail("timeout")`). 10 calls also have a local that the unwinder can not drop (a
linear struct with `on abort`), 2 have a body that is not light, and 7 have a closure
body out of the fragment. So the next two parts are needed together for a yield:

- U5e. A handler of `Fail` takes the fail of a timeout.
- U5f. `on abort` in an unwinding (part 5 of step D, design notes above).

**Design of U5e (2026-12-19).** At the end of the unwinding of a timeout
(`unwT_end`) the machine runs `failWith "timeout" g.henv` on the frames `.code g :: fs`,
where `g` waits at the call of `with_timeout` (`AtTimeout`). If the search finds a
handler, `perform` makes a fresh continuation of the frames from `g` to the `handle`
mark and runs the clause. Parts:

1. `TmOk` allows handlers of `Fail`: each clause of the `fail` operation of a handler
   of `Fail` is a body of `B` with `ClauseOk`, one parameter of the kind of a text, and
   `RetAbort` (its entry block ends with `Return`, so it can not `resume`: the frame
   `g` waits for the result of the call, not for a value of `fail`).
2. `UnwTH` (Late.lean): the unwinding of a timeout with the full invariant of the
   frames below it, as `UnwD`: `Waits` of `g`, `AtTimeout g`, `Chain` of `fs`, ids of
   `g.henv` less than `nextId`. `late_ok` gives `UnwT` (no handler) or `UnwTH` (a
   handler), from the `Chain` case of the mark. `unwTH_step` is a copy of `unwD_step`
   (`waits_keep`, `chain_keep` by `RestKeep`). `StackInv` gets a sixth case.
3. `FreshInv` with a timeout frame: the conjunct `Parked ... f0 ...` becomes
   `Parked ... ∨ (∃ b, Waits ... f0 ... b) ∧ AtTimeout env f0 ∧ RetAbort env tys B bd`.
   `stack_resume` refutes the second case (the clause entry ends with `Return`, not
   `Resume`); `stack_clause_ret` gets `FrameU` of `f0` from `waits_U`; the keep
   lemmas use `waits_keep`.
4. `unwTH_end`: the run of `failWith` with a handler (`findH_some`, `run_perform`), and
   `FreshInv` of the new state, as the user branch of `stack_perform`.
5. The scheduler: a task preempted in `UnwTH` (as `UnwTS` of U5b.2a): a stored form
   with the frame rule for `Waits` and `Chain` of the frames below the unwinding.

**As built (U5e parts 1 and 2, 2026-12-19).** Part 1: `UnwTH` and `unwTH_step`
(`Late.lean`); `chain_mark` also gives `Waits` and `AtTimeout`; the parked frame of
`FreshInv` is `Parked` or a timeout frame (`parkedT_inv`). Part 2: after `failWith` the
machine runs `checkInterrupt` on the clause frame, and an outer mark with a passed
deadline would fire there. `lateTimeout` took the outermost live mark with an expired
id, but then unwound at the topmost mark with that id (`splitAt`): with two marks of one
id, the frames below the unwinding could hold an expired mark. The ids of the marks are
distinct in each run, but no invariant says so. Both machines now unwind at the mark
that the search found (Lean `outerMark`, interpreter `timeout_unwind` takes the index):
the same runs when the ids are distinct (`diff-run` 164/164). `LateFire` has the new
fact: no mark of the live frames below the unwinding has an expired id
(`outerMark_some`, `outerMark_none`).

**As built (U5e part 3, 2026-12-19).** `unwTH_end` (`Perform.lean`): with no handler
of the `fail` on the frames, it is `unwT_end`. With a handler, `failWith` runs the
clause (`run_perform`, `clause_entry`), and the new state has `FreshInv` with the
timeout case of the parked frame. The `checkInterrupt` after `failWith` can not fire:
`UnwTH` has a last conjunct (no mark with an expired id in the live frames below the
unwinding; `unwTH_step` keeps it by `StillD.exp`), and `LateFire` would need such a
mark. `TmH` (`Stack.lean`) is the condition on the clauses of the `fail` operation
(`failOp`): a body of `B` with `ClauseOk`, one parameter of the kind of a text, and
`RetAbort`. `UnwT` and `UnwTS` say "no handler of the `fail` operation" with `failOp`.
Not yet used: part 4 adds the `StackInv` case and the fire sites.

**As built (U5e part 4, 2026-12-19).** `StackInv` has a 6th case `UnwTH`, and
`stack_step` runs `unwTH_end` or `unwTH_step` for it. Each fire site (`late_ok`, so
`sleep`, `wait`, `join`, the end of `UnwD` and `stack_resume`) gives `UnwT` (no handler
of the `fail` on the frames) or `UnwTH` (a handler takes it). For `UnwTH` the `Waits`
and the `Chain` of the frames below the mark move through the foot of the step, as in
`stack_perform`. The ids of the handler marks of the parked frame are now part of the
`Parked` case of `FreshInv`, so `UnwTH` needs no fact on them.

A preempt in the unwinding of `UnwTH` is possible, so `TaskSt` has a 7th case:
`UnwTHS` (`Sched.lean`) keeps `UnwInvRS` for the unwinding, and `Waits` and `Chain` of
the frames below it in the state with only these frames (`atG`). `wc_move` moves them
between states with the same heap; `unwTHS_sw` is the frame rule. The last conjunct of
`UnwTH` (no expired mark in the live frames) must hold while the task waits in its
queue. A step of another task deletes ids only (`VStep.exp`, `TmD.sub`, a new argument
of `taskInv_step`). The timers fire only when no task is ready (`pick` gives none): the
new fact `SusRd` (each ready task is suspended; the task of `UnwTHS` is not) holds then,
and each wake keeps it, so `SchedN.exp` can refute the 7th case.

`TmOk` is now `AllAbort`, the `fail` of a timeout is the standard `Fail`, and `TmH`:
the check `tmOkB` asks that `fail` is not `multi` and that each clause of it in a
handler of the program passes `tmClauseB` (`ClauseOk`, one text parameter,
`retAbortB`). Mutation `mup`. Yield: unchanged. Of the 22 `with_timeout` calls of the
corpus, 13 have a body that can not abort (10 of them for linear locals: they need
`on abort`, U5f) and 9 a closure body out of the fragment.

**Design of U5f (2026-12-19).** `on abort` in an unwinding. The machine facts are in
the design notes for the rest of stage U above. Steps:

- U5f.1 (done). The argument of an `on abort` function is `.strct a fs none`: a value of
  the linear shape with no id. `ValOk (.lin a ks)` does not ask for an id. Only two
  lemmas read the id: the kind uniqueness (`valOk_uniq_unique` now takes both shapes
  unique; `valOk_uniq_to` moves a value of a unique shape to the other shape) and
  `consume_step` (a `Consume` of a struct with no id does nothing).
- U5f.2. A `Chain` base for an unwinding: `.unwind fs ab after pre kids :: rest` under
  code frames is the base of the code stack of an `on abort` function. The base holds
  the invariant of the unwinding in the state with only its frames (as `atG` of
  `UnwTHS`), and the body of the bottom frame is the `on abort` body (its result is the
  unit, which `deliver` drops at the unwinding). `chain_keep` and the frame rules must
  keep the cells of the frames inside the unwinding: their keep hypotheses go over
  `flatU` of the frames (the same list for code frames).
- U5f.3. The `Return` of the bottom frame of that stack: `deliver` drops the unit at the
  unwinding, and the state has `UnwInvR` again (a new outcome of `stack_return` and
  `stack_last`). Interrupts do not fire on that stack (`defers`), so `sleep` and the
  other fire sites have no fire outcome there.
- U5f.4. The producer. `FramesU.each` allows a cell with a live linear struct with
  data fields whose type has an `on abort` function of the fragment (`OnAbOk`).
  `unwindFrame` takes it out (`extractLinear`), marks it aborted (`abortFound`) and adds
  it to the list `ab` of the unwinding; `AbOk` is the invariant of that list (aborted
  id, `OnAbOk`, data fields). `unwindStep` with `ab = v :: more` runs `runOnAbort`: a
  new code frame of the `on abort` body with the argument with no id, on the base of
  U5f.2.
- U5f.5. Checks: `onAbB` (the `on abort` body is in `bs`, one parameter of the linear
  shape, the result is the unit), `unwL` allows a linear local whose type passes it.
  Mutations for each check.

**As built (U5f.2a, cells of an unwinding).** A first try (commit b82f49ab, reverted)
added the frames inside unwindings to the parked frames (`hidFrames`). It was not enough:
`Disj`, `Others` and the keep hypotheses of `chain_keep` read only the frames of the stack,
so each of them needed the frames inside the unwindings too. The change that went in is
smaller: an unwinding frame has the cells of the code frames inside it
(`SFrame.cellOf (.unwind W ..) l` is the `l`-th cell of `W.flatMap innerCells`), and it owns
each of them (`ownCell` is the same). So `IsCell`, `OwnInv`, `Disj`, `Others`, `Foot` and
`chain_keep` count these cells with no new hypotheses. `cellOf_unwind_mem` and
`cellOf_unwind_of_mem` go between a cell of the unwinding and a cell of a frame inside it.
The lent cells of the frames inside an unwinding are cells of frames inside it too (an
unwinding starts at a call or a mark, not at a scope body), so the unwinding can own all
of them.

**Design of U5f.2b (2026-12-19, with the cells of an unwinding above).** `Chain` gets an
unwinding base. Its body refers to
`Chain` again only on a suffix (structural recursion). The keeps of the frames inside the
unwinding come from `chain_keep` as for any other frame of the chain:

- `.unwind W [] after true [] :: .code g :: fs`: the base of an `on abort` code stack on
  an unwinding of `UnwD` or `UnwTH` kind. It holds `OnAbBase` (below) and `Waits g fs`,
  `Chain g.body g.henv fs` and the facts of the kind (`AtTimeout g` and the rest of
  `UnwTH`, or the pending result of `UnwD`).
- `.unwind W [] after true [] :: rest`: the base on an unwinding of `UnwF` or `UnwT` kind
  (the frames `rest` are light). It holds `OnAbBase` and the facts of the kind.

`OnAbBase` has no `Chain`: the henv is `[]`, the body `b` is an `on abort` body of the
fragment (one parameter of a linear shape with no id, result unit, no perform of `Fail`),
and `FramesUS` of the frames `W ++ rest` in the virtual state with the unwinding on top
(`atU`, as `atG` of `UnwTHS`). The keep of `FramesUS` under the keeps of a step is the
frame rule of `unwTHS_sw`. The first cut has an empty abort list `[]` on the unwinding
(one value for each `runOnAbort`); U5f.4 adds the list. `AllCode` gets the unwinding
frame as a sixth case only through the base: the lemmas that read `AllCode` for
"no unwinding on the stack" get the stack above the base.

**As built (U5f.2b and U5f.3, 2026-12-19).** The design above with these changes:

- The body of an `on abort` function is a leaf (`LeafB`): each terminator is a `Goto`, a
  `Switch`, a `Return`, an `UnwindExit` or `Unreachable` (`LeafT`), and the result has a
  flat shape. So the frame of the function is the only frame above the unwinding
  (`chain_code`: `AllCode` or the unwinding under the top frame; `OnAbShape`), it never
  waits (`Waits.not_leaf`), and no interrupt, `fail` or suspension comes while it runs.
  A frame that waits, calls or blocks is not a leaf, so the chain below it is `AllCode`
  (`chain_code_nl`, `chain_noU_of_term`). With `OnAbShape` the cells of the frames of the
  unwinding are cells of the unwinding frame (`UnwFlat`, `OwnInvF.of_own'`,
  `Others.toF'`, `UnwFlat.cell`).
- `OnAbBase` = no handler marks, no more values to abort, `pre`, no child tasks, `B b`,
  `FramesUS (W ++ rest)`, `LentIn rest`, `BotFits rest` and `LeafB b`. The two kinds are
  `UnwKindL` (`UnwF` or `UnwT`) and `UnwKindH` (`UnwD` or `UnwTH`, with `Waits` and
  `Chain` of the frame `g` below).
- The `UnwTH` kind keeps its fact "no expired id is a mark of the live frames". So
  `chain_keep`, `stackInv0_keep` and `stackInv0_congr` take `hexp`: when the chain has an
  unwinding frame, the step adds no expired id. A step of a quantum adds none
  (`StillD.exp`, `Calm.expired`); the timers fire only when each ready task is suspended
  (`SusRd`), and `TaskSt` now says that a suspended ready or blocked task has no
  unwinding (`taskSt_exp`). A task that blocks at a `ScopeWait` or a `join` has none
  (`Waited`, `JWaited`). `FreshInv` says that the frames between the clause and the
  handle are no unwinding.
- U5f.3 (`OnAbRet.lean`): `run_onab_return` (the `Return` of the top frame pops it and
  the unwinding drops the flat result with no change of state), `stack_onab_ret` (the
  unwinding goes on with `UnwF`, `UnwT`, `UnwD` or `UnwTH`: the frames `W ++ rest` get
  `FramesU` from `FramesUS`, `OwnInv` after the pop, `NoFresh` and `Others`).
  `stack_step` takes this case before `stack_step0`, which takes `¬ AtOnAbRet`.
- At the start of a quantum `checkInterrupt` reads only the frames above the first
  unwinding (`safe_checkInterruptL`), so a task preempted in its `on abort` code starts
  again with no change.
- Mutations muq (`TaskSt` suspended fact), mur (`LeafT`), mus (flat result). 451
  theorems. No producer yet (U5f.4): no state of the run has an `on abort` frame yet.

**Design of U5f.4 (2026-12-19): the producer of `on abort` frames.** The machine gets a
live linear value to an `on abort` frame in three ways. All three take the value out of a
cell of a frame of the unwinding (`extractLinear`), mark its record aborted (`abortFound`,
`unwindLin`) and put it in an abort list:

1. A cleanup statement `UnwindValue(l)` of a frame `g` in chain mode pushes a new
   unwinding `.unwind [] [v] (.deliver ()) true []` on `g`. This is the usual path: the IR
   builder puts `UnwindValue` in the cleanup chain of each linear local.
2. `UnwindExit` of `g` adds the linear values of the cells of `g` to the abort list of the
   unwinding below it.
3. `unwindFrame` of a code frame with no cleanup pad adds the linear values of its cells to
   the abort list of the unwinding.

Then `unwindStep` with the abort list `v :: more` runs `runOnAbort v`: the frame of the
`on abort` function (argument `.strct a fs none`) goes on the unwinding with the list
`more`. When the list is empty, the unwinding goes on as before; the unwinding of path 1
pops and gives `()` to `g`, which goes on with its cleanup chain.

`unwindLin` is UB (`linFault`) for a live value whose record has the flag "no `on abort`".
The flag is set when the struct is made (`lins.push (.live, d.on_abort.isSome)`), and no
step changes it after. The steps:

- **U5f.4a (the flag):** `OwnInv` gets a field `lflag`: the linear id in a cell has a
  record with the flag `true`. The fragment gets a check: a struct aggregate of a linear
  type needs an `on abort` function (only 3 of the 176 accepted programs have a linear
  type with no `on abort`). The lemmas that keep `lid` with `s.lins.size ≤ s'.lins.size`
  take `LinsUp s s'` (the records keep their flags) in its place.
- **U5f.4b (linear cells in an unwinding):** `FrameU.cells` allows `OnAbV s v`: a struct
  `.strct a fs (some n)` with `Flat` fields (no buffers, so the value in an abort list owns
  no address), a live record with the flag `true`, and an `on abort` function of `a` with a
  checked body (`B`, `LeafB`, one parameter of shape `.lin a ks`). `UnwInvR` gets abort
  lists (values `OnAbA`: as `OnAbV`, with an aborted record) in its two cases, and a third
  case for path 1 (`.unwind [] ab (.deliver ()) true [] :: .code g :: .unwind fs ab' after
  true [] :: rest`, `ChainAt g`). `dead_U` drops an `OnAbV` value as a value with no id
  (`dropVal` does not read the id). `unwindValue_U`, `run_unwindExit` and `unw_stepA` give
  the abort lists. `RestKeep` loses `s'.lins = s.lins`: the step keeps the live records of
  the frames `rest` and of the other tasks (`LinKeepAt`) and the flags (`LinsUp`); the
  record that changes is the record of a value of the top frame (`luniq`).
- **U5f.4c (the `on abort` frame):** `OnAbBase` gets the abort list `more` and the third
  case of `UnwInvR` as a third kind `UnwKindC` (the frame `g` in chain mode below the
  unwinding of path 1). The entry lemma `run_onab_entry` (`runOnAbort` finds the function,
  `mkFrame` with one argument of `ValOk (.lin a ks)` with no id, U5f.1) gives `StackInv0`
  with the new frame. `stack_onab_ret` goes back to the `UnwInvR` case with the list
  `more`.
- **U5f.4d (Abortable):** `unwL` allows a linear local whose type is `.lin a ks` with flat
  fields and an `on abort` function with a checked body. The lemmas that make `FrameU`
  from `FrameInv` at the start of an unwinding (`chain_U`, `fail_framesU`, `abort_here`,
  `late_ok`) give `OnAbV` for such a local: `FrameInv.owns` gives `ValOk` and a live
  record (`LinLive`), `OwnInv.lflag` gives the flag.
- **U5f.5:** Bool checks (`onAbB`), mutations, yield, docs.

**As built (U5f.4a to U5f.4c, 2026-12-19).** The unwinder runs `on abort` functions:

- U5f.4a: `OwnInv.lflag` (the linear id in a cell has a record with the flag "has
  `on abort`"); `LinsUp s s'` (the records keep their flags) replaces the size of `lins` in
  the `own_*` lemmas.
- U5f.4b: `FrameU.cells` allows `LinV` (a flat struct with a live linear record of a type
  of `OnAbGood`); `UnwAt` (three cases: an unwinding with an abort list, a frame `g` in
  chain mode on an unwinding, and the inner unwinding of `UnwindValue` on `g`) is the shape
  of `UnwInvR`. `UnwindLin.lean`: `run_unwindExitL` and `run_unwindValue_lin` (the linear
  values go to an abort list, their records become aborted: `abortPop`, `abortCell`).
  `RestKeep` keeps the live records of the frames below (`LinKeepAt`) and the flags.
- U5f.4c: `unw_onab` (`OnAbRet.lean`): a step of an unwinding with the abort list
  `v :: more` pushes the frame of the `on abort` function of `v` (`run_onab_push`), and the
  stack has `StackInv0` (`stack_onab_push`). The entry lemma is `push_inv` (`Entry.lean`: a
  new frame with no caller frame, whose arguments are flat values with no linear id; the
  frame of `main` is its case with no argument). `chain_of_unwind` makes the chain below
  the new frame from the kind of the unwinding. Three new facts:
  - `LightBody.noUp`: a body of an unwinding has no upvar local, so a frame of an unwinding
    holds no lent cell (`FrameU.lent_nil`), and the unwinding frame owns each cell inside
    it (`pairwise_unwind`). The yield does not change (545).
  - `ProgFrag.onAb`: the body of each `on abort` function of `OnAbGood` is a body of `B`.
    The check is `onAbsB` (the function is in the set, or its body is not a leaf body with
    one flat linear parameter, `onAbLikeB`).
  - `ProgFrag.tyEq` (`env.tys = tys`): `UnwF` and `UnwT` do not hold it, and the new frame
    needs it (`At`). `UnwT` also holds `BotFits rest`.
  Mutations `muu` (`lightBodyB` does not check upvar locals) and `muv` (`onAbsB` does not
  need the function in the set).

**As built (U5f.4d, 2026-12-19).** `Abortable` allows a linear local of `LinAbL`: its
shape is `.lin a ks`, the shape `.strct a ks` is flat, it is not a task handle local, and
type `a` has an `on abort` function of `OnAbGood`. The check is `linAbB` with `onAbGoodB`
(`ProgCheck.lean`).

- A consumed linear value stays in its cell: `Consume` marks the record and does not
  change the cell, and the init state forgets the local, so `FrameInv` says nothing about
  the record. The unwinder drops such a value (`extractLinear` does not take a struct whose
  record is not live). So `CellsU` has a third case `DeadV` (a struct with a record that
  is not live, whose fields have no linear id), and `foundAt` reads the record state
  (`run_extractLinear_dead`, `cell_extract_drop`, `liveIds_found`).
- `frameInv_U` splits on the record that `OwnInv.lflag` gives: live gives `LinV`, not live
  gives `DeadV`; a value with no id gives `NoLinT`.
- `DeadV` must stay true over the steps of the frames above. So `LinKeepAt` and `LinFoot`
  now keep each record of a cell (any state, not only live ones). The proofs did not
  change: a step changes only the record of a value of its own frame (`Consume`, abort)
  or adds a record.
- Mutations: `muw` (`linAbB` does not check flat fields), `mux` (`onAbGoodB` does not check
  a leaf body), `muy` (`foundAt` finds a consumed value).
- Yield: unchanged (816 / 545). The 9 `with_timeout` calls that stop at a linear local
  now stop at its `on abort` function: each of them performs (`Clock.now`) and most
  sleep, so the body is not a leaf (`weftir pwhy`: "on abort not leaf (term perform)").
  A trial that skips `LeafB` gives 553. These are the programs of the interrupt tests,
  which test deferral while an `on abort` function waits. Next (U5f.6): an `on abort`
  frame that is not a leaf, i.e. a frame of `B` that waits on top of an unwinding.

**Design of U5f.6 (2026-12-19): `on abort` functions that perform and sleep.** The
`on abort` functions of the corpus (the interrupt tests of ADR 0010) read `Clock.now`
and call `sleep`. They make no call of a function with a body, so the frame of the
function stays the only frame above the unwinding (`OnAbShape` does not change). Facts
of the machine:

- The frame of an `on abort` function has no handler (`OnAbBase`: `h = []`), so a
  `perform` in it goes to the root handler (`findH` gives none).
- `checkInterrupt` defers while an unwinding is on the stack (`defers`,
  `run_checkInterrupt_codeU`): the `sleep` blocks the task with one timer, and the start
  of the quantum after the wake delivers the unit.
- A fired timeout timer wakes a blocked task only if its mark is in the live frames
  (`liveFrames`: the frames above the outermost unwinding). The frame of an `on abort`
  function has no timeout mark, so a timeout does not wake it. The wake value is always
  the unit of its own timer.

Steps:

- U5f.6a (check): `LeafB` becomes `OnAbB`: each terminator is of `LeafT`, a `perform`
  that the root handler takes (`RootOk`, as `RootAt`), or a call of the native `sleep`
  (as `AtSleep`). `Waits.not_leaf` stays true: a frame that waits is at a call of a
  function with a body, a `handle`, a clause `perform`, a scope or a timeout call.
- U5f.6b (steps): `root_step` and `sleep_step` accept a top frame on `OnAbShape`. In
  `sleep_step`, `checkInterrupt` gives `false` with no change (`run_checkInterrupt_codeU`),
  so the outcome is the slept state.
- U5f.6c (scheduler): `SleepInv0` already allows the `Chain` base `.unwind`. The woken
  case of `TaskSt` (`WokeVal`) gets the fact that a stack with an unwinding has the wake
  value `some unit`: a timeout mark of `expired` is not in the live frames
  (`MarkSep`, `liveFrames`). `stack_resume` on such a stack: `checkInterrupt` defers, and
  the unit goes to the frame (`deliver`). The facts on `expired` in `chain_keep` with an
  unwinding (`hexp`) must hold over the sleep.
- U5f.6d: Bool check (`onAbB` in `onAbGoodB` and `onAbLikeB`), mutations, yield. The
  target is the 9 `with_timeout` calls; some of the interrupt tests also need cancel
  (U4b) or a scope failure (U6).

**As built (U5f.6a, 2026-12-19).** `LeafB` now asks each terminator to be of `OnAbT`: a
leaf terminator (`LeafT`) or a `perform` of `RootT` (an operation of a standard effect
other than `Fail`, by its static capability effect `capE`). The root handler takes it, as
for `RootAt`: the frame has no handler, so no frame goes above it. `Waits.not_leaf` stays
true (a frame that waits is not at a `RootT` perform). `stack_perform` refutes a `perform`
of `Fail` in such a body (`not_onAbT_fail`), because the root `Fail` would start a second
unwinding. `CalleeOf` of a native callee now says that the callee is an intrinsic, so a
later step can tell a frame at a call of `sleep` from a frame that waits. `safe_sleepFor`
and `safe_sleepRest` already take a top frame on an unwinding (`OnUnw`; `checkInterrupt`
defers). The call of `sleep` itself (`SleepT`, `sleepTB`) is defined but not yet part of
`OnAbT`: the scheduler facts of U5f.6c come first. The facts that block it: `SleepInv0`
gives `AllCode` of the frames (10 uses in `Run.lean`, `RunN.lean` and `Sched.lean`), and
the timeout case of `UnwKindH` and `UnwTH` says that no expired id is a mark in the live
frames, which a sleep in an unwinding breaks (an outer timeout can expire while the
function sleeps). Bool check `onAbTB` (with `rootTB`), mutation muz (`RootT` without the
name check). Counts: 553 bodies in the program fragment (197 with a call), up from 545; 467
theorems.

**Design of U5f.6c (2026-12-19): a `sleep` in an `on abort` function.** A `sleep` blocks
the task while an unwinding is on its stack. Facts:

- `checkInterrupt` defers (`defers`; `outerMark` stops at the first `.unwind` frame), so
  the start of the next quantum gives the unit to the frame. The stack of a task that
  sleeps is `AllCode` or `OnAbShape` (`sleepInv0_code`), and the facts of the scheduler
  read the frames through `flatU` (`sleepInv0_ltF`, `Others.toF'`, `OwnInvF.of_own'`).
- A timer of a timeout mark below the unwinding can fire while the task sleeps: its id
  goes to `expired`, and it does not wake the task (`liveFrames`). So the facts on
  `expired` in `UnwKindH` and `UnwTH` (no expired id is a mark of the live frames) can
  not hold over a sleep. They go, with the `hexp` arguments of `chain_keep`,
  `stackInv0_keep` and the other frame rules. `WokeVal` reads the live frames only.
- Then the `checkInterrupt` after the `fail` at the end of a `UnwTH` unwinding can fire
  (the test `interrupt_timeout_on_abort.wf`): the frames are the clause frame `f` of the
  handler of `Fail`, its clause mark `.clause k` (a fresh continuation `k` with the
  frames from the frame that waits at the inner `with_timeout` to the `handle` mark) and
  the frames below, with the outer mark. The new unwinding takes the clause frame and
  the clause mark. Its first step frees the cells of `f` (the clause is at its entry
  block, which ends with `Return` (`RetAbort`), so no cleanup chain runs). Its second
  step drops `k`, which is fresh, and adds the frames of `k` to the unwinding
  (`takeFrames`, `dropNow`, `addToUnwind`). No step between them suspends the task.
- So the proof has a new case of `StackInv`, `UnwTF`: the stack of the unwinding before
  one of these two steps, with the full facts of `f` and of the frames of `k` in a
  virtual state `V` (the state after the drop of `k`). `V` has `UnwT` or `UnwTH`. The
  second step gives `V`. `late_fresh` builds `UnwTF` from the fire in the state after
  the `fail` (as `late_ok`, with the frames of `k` in the unwinding). `FramesU` keeps
  `NoFresh`.
- The machine is not changed: ADR 0010 says that the task handles a deferred interrupt
  after it performs the failure of the unwinding.

**As built (U5f.6c, 2026-12-19).** `SleepT` is in `OnAbT`, and `sleepTB` in `onAbTB`.
`sleepInv0_code` gives `AllCode` or `OnAbShape`. `UnwKindH`, `UnwTH` and `UnwTHS` have
no fact on `expired`, and the frame rules have no `hexp` argument. `WokeVal` reads the
live frames (`takeWhile`), and `noLate_live` refutes a fire there. The new file
`Weft/Safety/LateFresh.lean` has the rest:

- `inlK s k r fr`: the state `s` with the frames `fr` and the record `k` dropped with no
  frames. `vOf` is the virtual state of `UnwTF`: the frames of `k` in the unwinding in
  place of `.clause k`. `UnwTF` (the 7th case of `StackInv`): the frames are
  `.unwind (X ++ .clause k :: W1) [] (.fail "timeout" h) pre [] :: rest`, `k` is fresh,
  `X` is empty (and `pre` is true) or the clause frame `G` (`DropG`: no pad, no owned
  closure, its own cells hold values with no linear part), and `vOf` has `UnwT` or
  `UnwTH`.
- `late_fresh`: the fire after the `fail` gives `UnwTF` (`unwTH_end` has the third
  outcome `UnwTF ∧ StillD`). `dropG_clause` gives `DropG` for the clause frame at its
  entry.
- `unwTF_stepG`: the step that drops `G` frees its own cells (`abortPop_inlK`); the
  same step of the virtual state keeps `UnwT` or `UnwTH` (`unwT_step`, `unwTH_step`), so
  the result is `UnwTF` with `X = []`. `unwTF_stepK`: the step that drops `.clause k`
  (`run_unwindStep_clauseK`, `run_childrenIn_k`) gives the virtual state, which has
  `UnwT` or `UnwTH`.
- The facts of the scheduler come from the virtual state, which has the same cells
  (`clW_vOf`): `unwTF_own`, `unwTF_others`, `unwTF_congr`, `unwTF_not_end`, and in
  `Run.lean` `unwTF_ownF`, `unwTF_othersF`, `unwTF_sim`. A step of an unwinding does not
  preempt, so the scheduler stores no `UnwTF` stack (no new case of `TaskSt`).

Mutation mul is updated (the new `WokeVal`). A mutation that drops the name check of
`SleepT` is not caught, and that is correct: `ProgFrag` accepts a call of a native
function with no intrinsic only for `sleep` (`AtSleep`). Counts: 553 bodies in the
program fragment (197 with a call), unchanged: the 6 bodies of `with_timeout` with a
`sleep` in an `on abort` function now stop at the next blocker, a cleanup statement
`UnwindKont` (7 bodies); 473 theorems.

**Design of U5g (2026-12-19): clauses that run past their entry while their continuation
is fresh.** Trials on the 176 accepted programs: `lightStmt` with `UnwindKont` gives 553 to
554; that and a `RetAbort` with no `Return` at the entry (a clause that does not resume
runs any code of the fragment) give 570 (204 with a call). The 5 `with_timeout` calls with
"a Fail clause can not take the timeout" and the bodies "clause entry ends with perform"
or "call" need it. Facts:

- Now a fresh continuation exists only in `FreshInv`: the clause frame runs its entry
  block, and the next step resumes or returns. Each other invariant has `NoFresh`, and
  many lemmas use its corollary `contFrames s = []`.
- A clause body that sleeps or calls a function holds its fresh continuation `k` across
  steps, frames of callees and task switches. While it holds `k`, the parked frames of
  `k` are in `s.conts`, not in a stack.
- The unwinder meets a held fresh continuation in two ways. The clause frame unwinds with
  no pad: then the clause mark `.clause k` adds the parked frames to the unwinding (as
  `UnwTF`). Or its pad runs `UnwindKont` on its kont local: the parked frames unwind in
  an inner unwinding on the clause frame (`.unwind K [] (.deliver ()) false []`), then the
  pad goes on. When no continuation is fresh, `UnwindKont` only reads (`dropNow` gives
  false), but it needs `k < s.conts.size` for each `.kont k` in a cell of an unwinding.

Plan (each step keeps the build green and the yield, the last one adds the bodies):

1. U5g.1, the logical stack: `inl s ws` puts the parked frames of each fresh `.clause k`
   of `ws` below its mark (the `Disj` order of `FreshInv`). `FreshHeld s` replaces
   `NoFresh` where a stack is in use: each fresh continuation has frames, `multi =
   false`, and its mark is in exactly one stack (running or stored). The facts on
   cells (`Others`, `Sep`, `MarkSep`, `taskFrames`) read logical stacks. With no fresh
   continuation, `inl s ws = ws`, so the old lemmas stay as special cases.
2. U5g.2, a fresh clause in a chain: `Chain` gets a case `.clause k :: .code g :: fs`
   with `k` fresh (the parked part of `FreshInv`: `Parked` or the timeout case, the
   chain of the parked frames to `g`), and the frame above the mark holds `.kont k` in
   its kont local (or a moved value). `FreshInv` becomes `StackInv0` with such a chain.
   The steps of the clause frame are the usual steps; `resume` and the `Return` of the
   clause frame use the new case.
3. U5g.3, suspension: a task that sleeps, waits or is preempted holds its fresh
   continuations; the scheduler facts take logical stacks (`TaskSt`, `Sep`).
4. U5g.4, unwinding: `FramesU` takes logical frames; a code frame of an unwinding keeps
   the bound on its `.kont` values; the drop of a clause frame with no pad and of the
   clause mark (general `UnwTF`), and `UnwindKont` with a fresh continuation (an inner
   unwinding on a chain frame: the third case of `UnwAt` with frames and `pre = false`).
5. U5g.5, the checks: `lightStmt` takes `UnwindKont` of a kont local, `retAbortB` without
   `isRetB`; mutations; yield.

**As built (U5g.1, 2026-12-19).** `OwnInv` gets the field `kont`: a cell that holds
`.kont k` names a continuation of the state (`k < conts.size`). Each constructor of
`OwnInv` proves it: a write takes `KontV` of the new value (`own_store`; the tactic
`kont_ok` proves it for a value that is not a continuation, `kontV_of_valOk`,
`kontV_of_own`), and the lemmas that change the cells take a table of continuations that
does not get shorter (`own_cz`). Arguments are not continuations (`ArgV.kontV`,
`ArgK.notKont`). With no fresh continuation, `UnwindKont` only reads the record and
changes nothing (`run_unwindKont_nf`), so `lightStmt` takes it (`unw_stepB`). Mutation
`mva`. Yield: 816 scalar, 554 program (197 with a call). The plan steps above keep their
names; this step is a part of U5g.4 that the yield needed first.

**As built (U5g.5 lite, 2026-12-19).** A clause body of `RetAbort` can run past its entry
block while its continuation is fresh. `RetT` replaces `isRetB`: each block that is not a
cleanup block ends with `Return` or with a `perform` that the root handler takes, whose
next block comes after the block (`RootFwd`); an entry block with no statement has no
unwind successor (a frame at its start unwinds with no pad, `DropG`). The forward edge
keeps the flow: the `goto` to the next block does not end the quantum (`goto_post`,
`deliver_dropN` and `perform_tail` give `f.block < n → s'.flow = s.flow`), so the task
is not preempted while its continuation is fresh. `FreshInv` holds `(f.block = bd.entry ∧
ResumeAt ..) ∨ RetAbort ..`. The root `perform` of the clause frame is `stack_fresh_root`:
the handler search skips the clause frame and the clause mark (`findH_cons_none`), and
the run is the run of `root_step` (`root_frame`, now shared by both). Checks: `retTB`,
`retTermB`, `retTB_sound`. Mutations `mvb` (`b ≤ n`), `mvc` (no entry check); `m9w`,
`m9x`, `mue` follow the new check. Yield: 816 scalar, 562 program (203 with a call). The
full plan steps above (a fresh clause in a chain, suspension) stay open.

**As built (U5g.2, 2027-01-01).** The full `Chain` case of step 2 is not built. A smaller
case covers the calls that a clause makes before its `resume`: a callee frame `c` of a
plain body (`PlainB`: only forward `Goto` and `Switch`, `Return` and `Unreachable` in its
blocks that are not cleanup blocks, so no call and no `perform`) is on top of the clause
frame `f`, `f` waits at the call in its pre region, and the mark of the fresh record is
below `f` (`FreshCall`, the 9th case of `StackInv`). A clause frame in its pre region is
not in its after region, so `f` has the facts of `Waits` with no `kont` field (`WaitsN`).
The steps: a call of a plain body under `FreshInv` gives `FreshCall` (`fresh_call_entry`);
the statements and jumps of `c` keep it (`stack_freshCall_stmt`, `stack_freshCall_jump`);
the `Return` of `c` gives `FreshInv` again, with the frames of the continuation below
(`stack_returnC`, `fresh_call_return`). `PreRes` gets the case `CallFwd` (the next block
comes after the block, the destination is no task handle, the program has no `multi`
operation), and the check is `callFwdB` with `plainBB`. Mutations `mu5a` to `mu5d`. The
acc4 corpus has no clause that calls a user body before its `resume` (the 18 calls are
calls of the native `sleep`), so its yield does not change; the new program
`clause_call_pre.wf` adds 5 bodies. Yield: 1301 scalar, 999 program (378 with a call), on
201 programs.

**As built (U5g.3 parts A and B1, 2027-01-01).** A survey of the 18 acc4 bodies that
U5g.2 left out shows that each one is a clause that calls `sleep` and then returns
without a `resume`, so it drops its continuation. Part A gives the facts for more than one
task, part B1 gives the sleep in such a clause.

- Part A, the records of a task that is not running. Each record has a ghost owner, the
  task that made it (`ContRec.owner`; `perform` sets `s.cur`). `NoFresh` is relative to
  the running task: a record that is not fresh, or whose owner is the running task, is
  `Settled`. The last conjunct of `BgKeepG` is `KMineAll`: a step makes fresh records only
  for the running task, it does not change a fresh record of another task (`HeldSame`),
  and it keeps `Settled` records (`SettledUp`). The fresh records of task `j` are
  `recsOf s j`, and its frames are `TaskFr s j = flatU (StackOf s j) ++ recsOf s j`: the
  separation facts (`Sep`, `MarkSep`, `SepT`) read these frames, so they stay at a switch
  (`Sep.sw`, `Sep.step`). The task invariant has one more conjunct: a task that holds a
  fresh record sleeps in a clause of `SleepF` (`HasFresh`, `TaskInv`, `sleepF_sw`,
  `sleepF_keep`). `OthFree` (the last field of `RunBase`, `SchedN` and `SchedN0`) says that
  the owner of each fresh record is a task and that each other record is `Settled`.
  `FreshSl` no longer needs one task.
- Part B1, a clause of `RetAbort` can call `sleep`. `RetTS` is `RetT` with one more case:
  in a program with no `multi` operation, a block can end with a call of `sleep` of
  `SleepPre` whose next block comes after the block. `RetAbort` takes the annotation of
  the init cells and holds `RetTS` (a clause of the `fail` of a timeout uses the empty
  annotation, so it has no such call: `RetAbort.anyIa`). `SleepF` holds `PreRes` or
  `RetAbort`, so `sleep_fresh_pre` and `sleep_wakeF` cover the sleep of such a clause. The
  checks are `retTermSB` and `retTSB`. Mutations `mu5e` to `mu5g`. The new program
  `clause_sleep_abort.wf` adds 4 bodies. Yield: 1305 scalar, 1003 program (381 with a call), on 202 programs.

The 18 bodies are still out. `SleepPre` still asks for a program with no `spawn` and no
scope (`NoKidsE`). In `interrupt_clause_value.wf` and `interrupt_wait_clause_value.wf` the
clause returns a linear value (`plainL` fails): the value must stay live through the
unwinding of the continuation, and an outer timeout can interrupt that unwinding (part
B2, a local trial gives +9 bodies). In `child_fail_dropped.wf` the continuation holds a
scope with a child task (U5g.4), and its clause installs a handler.

**As built (U5g.3 part A4, 2027-01-01).** The interrupts of a task that sleeps in a clause
of `SleepF` are one lemma, and the first step of their unwinding can wait.

- The end of the unwinding is any `after` but a delivery (`UnwTF0`, `UnwTP`, `vOf`). The
  virtual state of `UnwTF0` holds `UnwV`: `UnwT`, `UnwTH`, or `UnwF` (the cancel) with
  `AllAbort` (`unwFA_step`, `StackInv.ofV`).
- `sleepF_unw` is the common part of an interrupt: the fire unwinds the clause frame, the
  clause mark and the frames down to a mark. `sleepF_fire` gives `UnwTF0` for the fire of a
  timeout mark or of a scope mark (`int_sleepF`, with `ScopesOk`); `abort_sleepF` gives it
  for a cancel at the start of a quantum.
- `FreshW` is the state before the first step of that unwinding. The step can wait for the
  children of the scopes of the unwinding, and the task can then stop. `FreshW` keeps
  `SleepF` of the stack before the unwinding, so the frame rule of `SleepF` keeps it while
  other tasks run (`freshW_sw`, `FreshW.seq`, `FreshW.exp`). `FreshW.unw` gives back
  `UnwTF0`. The task states 6 and 7 (ready or blocked in an unwinding) hold `UnwS` or
  `FreshW` (`UnwSW`), and the task invariant holds `SleepF` or `FreshW` (`SleepFW`,
  `FreshSl`). A task record whose stack is one unwinding has no bottom body, so
  `sleepF_congr` and `fresh_below` take a root fact with a third case (`rootFits_re3`).
- Mutations `mu5h` to `mu5j`. No change of the checker, so the counts stay.

- P6, part 1: the first step of the unwinding of `FreshW` can wait for children.
  `UnwTF0` is `UnwTF0G KidsQ`: before its first step, no frame below the clause mark is a
  scope mark, or the children of the scopes are done (`NoPend`; `noPend_congr`: `childrenIn`
  reads only the scopes and the records). `childrenIn` of the unwinding finds only children
  of scopes of the running task (`KidsIn`, `unwTF0G_kids`). The third case of `QState` is a
  task at the start of such an unwinding (`RunBase`, `FreshW`); if a child is not done, the
  step cancels the children and blocks the task (`quantumRoundW`, `wait_childrenF`;
  `sched_blk` takes `NoFresh` or `FreshW`). The sleep in a fresh clause no longer needs a
  program with no `spawn`: a cancel or the failure of a child at the call gives `FreshW`
  (`sleep_fresh_step`, `FreshSt` in `task_step`; `othersStep_int`, `othersStep_aborted`).
  Mutations `mu6a` and `mu6b`.

- P6, part 2: a clause can sleep in a program that spawns and makes scopes. `KidsQ` covers
  the frames of the fresh record too (`childrenIn` of a clause mark reads the frames of its
  record), so `UnwTF0` has no separate scope field. An interrupt or a cancel of the sleep
  (`sleepF_unw`) keeps the scope and fork marks of the frames as marks of the virtual state
  (`ScopesKeep`); its result is `UnwTF0G` with no fact about children, and
  `FreshW.unwN` adds `KidsQ` from `NoPend` at the start of the quantum. The pad path needs
  no new wait: after `UnwindKont` the stack is a plain unwinding (`UnwV`), and the general
  unwinding proof waits at its first step. `SleepF`, `SleepPre`, `PadG` and `UnwTP` take
  `NoUpE` (no body has an upvar local, checker `noUpEB`) in place of `NoKidsE`. Program
  `clause_sleep_spawn.wf`. Mutations `mu6c`; `mvp`, `mxi`, `mul2` and `mvo` retargeted.

- D5: a clause can sleep in a program with upvar locals. The lent cells of the frames that an
  interrupt of the sleep unwinds are cells of lower frames: the frame invariants of the clause
  frame and of the parked frame, and the chain below (`chain_lentIn`) give `LentIn` of the
  virtual frames (`sleepF_unw`). The pad step moves the clause frame below the frames of the
  record; the lent cells of the clause frame are cells of the frames below the clause mark
  (`LentBelow`, a field of `PadG` and `UnwTP`), so the frames stay disjoint and `LentIn`
  holds (`framesU_padMove`, `lentIn_insert`). `SleepF` and `SleepPre` have no program rule
  now. Program `clause_sleep_upvar.wf`. Mutations `mul2` and `mu6c` retargeted.

- U5g.4 needs no stage of its own: with P6 and D5, a clause that sleeps and drops a
  continuation that holds a scope with a child that fails is in the program fragment (the
  `dropped` body of `child_fail_dropped.wf`). That program stays out because another body
  has a clause that installs a handler before its `resume`.

### Stage NB: nested buffers

Goal: programs with `Vec<Vec<T>>` and `Vec<P>`, where `P` is a struct that owns a `Vec<T>`
and `T` is flat. Before NB, each element of a buffer was flat (`OwnInv.nolin`), and a local
of such a type had no shape class.

- NB part 1: the elements of a buffer can be heavy values. `ElemOk` has a second case: the
  tag of the buffer is a heavy element shape (`VTy.elemH`: no linear part, `Vec` parts with
  flat elements) and the element has that shape. The buffers of a heavy element are in the
  tree of the cell that owns the outer `Vec`. `ElemF` is the flat case. A proof that needs
  flat elements gets the fact that the buffers of a cell have flat tags (`TagsFlat`) from the
  shape of the cell (`OwnInv.tagsFlat`, `tagsFlat_tree`, `OwnInv.tagsFlat_clo`). A closure
  owns only `Vec`s with flat tags (`treeBufsO`). A read that moves a value out of a cell
  keeps `TagsFlat` of the cell (`MoveOut`). The unwinder finds no linear value in a heavy
  element (`noLinH_vec`, `heavyLinDepth`). No step makes a heavy element yet, so the counts
  do not change. Mutations `mnb1` to `mnb3`; `m6n` retargeted.

- NB part 2: a `Vec` local can have heavy elements. `vecOf` gives a shape `k` with
  `k.flat ∨ k.elemH` (`vecOf_spec`), so no new shape class is necessary: moves and drops of
  the local use the old proofs. A store to a `Vec` cell takes `BufsOk` (`ElemOk` for each
  element) in place of `BufsFlat`. The steps that put a `Vec` into a loose value or into a
  closure still need flat elements, and the checks ask for them: a `ByMove` capture
  (`vecFlatL`, `envField_vec_flat`), a `Vec` argument (`ArgsTyped`) and a part of an
  owning literal (`OwnOp`). Counts do not change.
- NB part 3: `Vec` literals of heavy elements, and of flat tuples and structs. The ghost
  tag of a literal is the shape that its first element shows (`litTag`, `valTag`). A
  literal is in the fragment if its element shape shows itself (`VTy.litH`) and each
  operand is a part of an owning literal (`OwnOps`): a scalar, or a move of a whole `Vec`
  or owning local. The new `Vec` owns the new buffer and the buffers of the elements
  (`vec_lit_step`, `valTag_of`). Program `vec_lit_heavy.wf`. Mutations `mnb4` to `mnb9`;
  `m10oc`, `mva`, `mvl1` to `mvl3` retargeted. The program fragment has 990 bodies (5
  more) and the scalar fragment 1252 (5 more).

- NB part 4a: a receiver can refer to a `Vec` of heavy elements (`VTy.heavy` has a case
  for a `Vec` with `elemH` elements), so `v.len()` of a `Vec<Vec<T>>` is in the fragment.
  `vref_target` gives `ownOk` of the target shape only for flat elements; `Vec.push`,
  `Vec.clear` and `Vec.append` ask for flat elements (`PushOk`, `ClearOk`, `AppendOk`).
  Mutations `mnb10` to `mnb13`; `m6j`, `me3b`, `me3c`, `mvap2` retargeted. The scalar
  fragment has 1256 bodies (4 more).

Next: NB part 4b, references to heavy elements: `&v[i]`, and the item references of
parallel chains over a slice of heavy elements (the
`&(*env.0)` of a fan item closure reads an `&[T]` with a heavy `T`). A literal with no
element has no tag, so an empty literal of a `Vec` is also for later.

**Design of U5g.6 (2026-12-22): `Fail` from a clause with a fresh continuation.** A trial
with `retTB` always true gives 570 programs (8 bodies more than 562), in 2 programs:
`clause_abort.wf` (3 bodies: a clause performs `Fail`, which no handler takes) and
`perform_local.wf` (5 bodies: a clause performs an operation that an outer handler takes).
The second needs nested continuations (U5g.2, later). This design is the first.

The run: the root `Fail` aborts the task, so the unwinding holds `code f :: clause k :: W1`
with `k` fresh. The frame `f` is at the `perform` block, and that block has a pad. The pad
frame `f'` (`chain = true`) goes on top, and its first statement is `UnwindKont kl`: it
drops `k` and pushes `.unwind P [] (.deliver ()) false []` with the parked frames `P` of
`k`. After that step no continuation is fresh. The inner unwinding unwinds `P` (each frame
of `P` can push its own pad, and that pad can push its own inner unwinding), gives a unit
to `f'`, `f'` ends its cleanup (`UnwindExit`), and the outer unwinding goes on with the
clause mark of the dropped `k` (`unwindFrame` ends it) and `W1`.

Steps:
1. U5g.6a, nested unwindings: `UnwAt` becomes a list of levels. A level is a chain frame
   `g` (a pad) with an unwinding on top of it that gives a unit back to `g`, of any depth.
   The logical frames `W` are the frames of each level, from the top, in order. The cases
   of today are the depths 0 and 1. Each step lemma of `UnwindInv.lean` takes the top
   level. An inner unwinding can hold frames (`pre = false`, abort list empty).
2. U5g.6b, the pad of a fresh clause: `UnwTF` gets the case of the pad frame on top of the
   unwinding of `clause k :: W1` before its first statement. The `UnwindKont` step goes to
   `UnwInvR` with two levels (`k` is now dropped). The check: the first statement of the
   pad of each block of a clause body that can abort is `UnwindKont` of the kont local
   (`padKontB`).
3. U5g.6c, the source: `RetT` takes a block that performs `Fail` with `FailRoot`.
   `stack_fresh_fail`: the abort from `FreshInv` gives `UnwTF` with the kind `.finish r`
   (the virtual state then has `UnwF`).
4. Mutations, yield (target 565), docs.

**Pause of U5g.6 (2026-12-22).** Step U5g.6a is in progress: `UnwCtx` (nested unwindings
of any depth) compiles in `UnwindInv.lean`. The on-abort functions, the case `.unwind`
of `Chain`, the one-level view `flatU` and the shape lemmas of the scheduler still take
the depth 1 only. The 3 bodies of `clause_abort.wf` need on abort at depth 2. That is
several days of work for 3 bodies, so stage S (below) comes first. The work in progress
is in the project files (`track-m/u5g6a-nested-unw-wip.patch`).

**As built (U5g.6a, 2026-12-22).** Unwindings nest to any depth:
- `UnwAt` has 2 cases on `UnwCtx` (`base`, and `inner`: a frame `g` in chain mode on an
  inner unwinding with frames). `unwInvR_top`, `unwInvR_chain` and `unwInvR_inner` make
  it. `UnwCtx.memU`, `UnwCtx.unwIn`, `UnwAt.memU`, `UnwCtx.cells`, `UnwCtx.disj` and
  `UnwCtx.unwList` are its facts.
- The case `.unwind` of `Chain` on a frame `g` in chain mode lost `W = []` and
  `NoU rest0`: the chain below `g` is again a chain on an unwinding, so the depth has no
  bound.
- `CodeNest` (code frames and marks, or a code frame on an inner unwinding on such frames)
  is the shape of the frames below the unwinding of `OnAbShape`. `chain_unwind_code`
  gives it (induction on the length of the frames). `simIn_flat` replaces the fixed fuel
  steps of `simIn_shape` and `unwAt_sim`.
- `chain_nest` (from a chain to `UnwCtx` and the kind of the outermost unwinding) and
  `chain_of_ctx` (the converse) let `stack_onab_ret` and `unw_onab` run an `on abort`
  function at any depth.
- The yield does not change (578): the `Bool` checks are the same. U5g.6b and U5g.6c
  use this.

**Deferral of U5g.6b and U5g.6c (2026-12-22).** These steps are deferred, not dropped. They
give 3 bodies (`clause_abort.wf`) for several days of work: the abort of the task while
`k` is still fresh needs its own invariant (like `UnwTF`, but with the kind `.finish r`),
with a case for each step before the `UnwindKont` of the pad. An inner unwinding always
has `pre = true` (a pad goes on only after the first step of the unwinding), so `UnwCtx`
needs no change for them. The next stage is the `perform` through a capability that a
closure captures (about 7 bodies).

**As built (captured capability, 2026-12-22).** A `perform` can go through a capability
field `env.j` of the environment local of a closure body (a `Cap` capture). `CapAt` has a
3rd case, `capEff` and `capE` read the effect of the field (`envCapB`), and
`perform_cap_run` loads the capability from view cell `j` (`ViewVals`,
`run_perform_env`). `root_frame` takes the `ViewVals` of the frame. Mutations `mvi` (the
check reads field 0) and `mvj` (the field is not of the environment local). Yield: 832
bodies in the scalar fragment (was 816) and 580 in the program fragment (was 578). The
`spawn` bodies of these closures now stop at "spawn: env (captures)" (9): a `spawn` takes
only a closure with no capture. The next stage is a `spawn` of a closure whose captures
are all `Cap` captures.

**Correction and as built (standard effects with handlers, 2026-12-22).** A trial of the
`spawn` of a closure with `Cap` captures gave no body: those children fail into the
handlers of their parent scope (a `fail` of a child, ADR 0010), and the clauses of these
handlers and the abort of a body with a scope are not done. So that stage waits. Trials of
other stages: the abort of a body with a scope, a spawn or a simulation (`abortB`), +1; a
`perform` of a standard effect that a handler of the program can take, +6. The second one
is done. `ProgFrag.perform` has a 3rd case for the user path: a standard effect whose root
handler gives a value of the kind of the result (`RootKind`). If a handler on the stack
takes the operation, the clause runs as for a user effect. If not, the step is a step of
`root_step`: `RootAt` now holds the run-time fact that `findH` finds no handler
(`findH_code`), and `RootD` (`RootOk` without the check of the handlers of the program).
`RootT` (a root `perform` in a fresh clause or an `on abort` function) now needs that no
handler of the program takes the effect, because there a clause can not run. Mutations
`mvk` (no `RootKind`) and `mvl` (`RootT` with no check of the handlers); `m9h`, `m9i` and
`muz` are moved to the new text. Yield: 586 bodies in the program fragment (was 580).

**Design and as built (U5g.7 part 1, clauses that resume after some blocks, 2026-12-22).**
Trials: a clause that resumes after blocks with forward edges and no calls, +8 (5 of them
in `perform_local.wf`, which performs a user operation from the clause: nested
continuations, not done); with calls of functions of the fragment, +21. Part 1 is done.
`ResumeIn` is `ResumeAt` at any block. `PreRes P` says that each block of `P` ends with a
`resume` (`ResumeIn`), or is not a cleanup block and ends with a `Goto`, a `Switch` or a
root `perform` (`RootFwd`) whose next blocks come after it and are in `P`. `ProgFrag` takes
`ResumeR` (the entry block is in such a `P`) in place of `ResumeAt`, and `FreshInv` has
`∃ P, P f.block ∧ PreRes ... P` in place of `f.block = entry ∧ ResumeAt`. `jump_at` is the
step of a forward jump (the flow does not change). `stack_fresh_fwd` (was
`stack_fresh_root`) does the root `perform` and the jump. `stack_resume` takes the `resume`
at any block of `P`, and `stack_clause_ret` refutes a `Return` in `P`. The check
`resumeRB` computes the blocks before the `resume` (`preRegion`) and tests that the list is
closed. Mutations `mvm` (a back edge) and `mvn` (the target is not in `P`); `m9k` is moved.
Yield: 589 (was 586). Part 2: calls of functions of the fragment from the clause (a chain
on top of a clause frame with a fresh continuation).

**Design of U5g.7 part 2 (2026-12-22): a clause that sleeps before it resumes.** A trial
that lets a block of `PreRes` end with a call gives 602 (13 bodies more than 589). All 13
come from calls of the native `sleep` (`timeout_continuation.wf`, `timeout_advance.wf`,
`interrupt_clause_value.wf`, `interrupt_wait_clause_value.wf`): the clause sleeps while
its continuation is fresh, and resumes after the sleep. So part 2 is a task that sleeps
while its continuation is fresh. No callee frame goes on the stack, but the task blocks, so
the scheduler sees a fresh continuation. Today `SchedN.nf` says that between two rounds no
continuation is fresh.

The first cut:
1. `PreRes` gets a case for a block that calls `sleep` (`SleepCall`) with a next block
   after it and in `P`. The case also needs: the block has no pad (`unwindSucc = none`),
   each local of the body is `unwL` (so an outer timeout that fires during the sleep can
   drop the clause frame, `DropG`), and no body of the program has a `Spawn` terminator
   (`NoSpawnE`: the program has one task).
2. `SleepF`: the stack of the task while it sleeps in the clause (the facts of
   `SleepInv0` for the top frame, and the facts of `FreshInv` for the clause mark, the
   handler frame and the parked frames). `sleep_fresh`: the step at the call gives
   `SleepF` and blocks the task, or an outer timeout fires (`UnwTF` with the clause frame
   as `G`, `late_sleepF`). `sleep_wakeF`: the unit goes to the clause frame, and the
   stack has `FreshInv` at the next block.
3. The scheduler: `SchedN.nf` becomes `NoFresh s ∨ FreshSl s` (one task, and it is
   asleep or woken in the clause: two new cases of `TaskSt`). The scheduler lemmas keep
   it (timers, wakes, the clock); `startQuantumN` starts the woken task with
   `sleep_wakeF` or with a late fire (`late_sleepF`). `RunBase` gets
   `NoSpawnE env → s.tasks.size = 1`.
4. The checks (`preBlockB`), mutations, yield (target 600), docs.

**As built (U5g.7 part 2, 2026-12-22).** As in the design. `PreRes` has a 4th case
`SleepPre` (`Stack.lean`); its check is `sleepPreB` in `preBlockB` (`ProgCheck.lean`,
`sleepPreB_sound`, `noSpawnEB`, `allUnwLB`). `SleepFresh.lean` has `SleepF`, the step at
the call (`sleep_fresh_pre`, `sleep_fresh_step`), the wake (`sleep_wakeF`: the stack has
`FreshInv` and the flow does not change, because the next block is after the call block)
and a late fire during the sleep (`late_sleepF`: `UnwTF` with the clause frame as `G`).
The scheduler: `SleepAny0`/`SleepAny` (`SleepInv0 ∨ SleepF`) in the sleeper cases of
`TaskSt` and in `Asleep`/`WokenC`; `OneTask` (`NoSpawnE env → s.tasks.size = 1`) in
`SchedN`, `SchedN0` and `RunBase`; `SchedN.nf` is `NoFresh s ∨ FreshSl s`.
`runBase_start` gives `NoFresh X ∨ FreshSl X`; the cases of `startQuantumN` that are not
a sleeper refute `FreshSl` (`not_stackInv0_sleepF`, `not_unwS_sleepF`). Mutations `mvo`, `mvp`.

Yield: 589, no change. Each of the 13 calls of `sleep` in the trial has a pad: the
cleanup block runs `UnwindKont` on the continuation local, then `Dead`s, then
`UnwindExit`. The trial did not check the pad. So the next step (part 3) is the pad of a
clause frame whose continuation is fresh: when an outer timeout fires during the sleep,
the unwinder enters the pad, `UnwindKont` drops the continuation and pushes an inner
unwinding of its frames on top of the pad frame (an `UnwCtx` level), and after
`UnwindExit` the clause mark has a dropped continuation with no frames. This is the
work that U5g.6b deferred. A body of `interrupt_clause_value.wf` also has a local that
is not `unwL`.

**Design of U5g.7 part 3 (2026-12-22): the pad of a clause that sleeps.** Each of the
13 calls has the pad `[UnwindKont kl, Dead kl]`, then `Dead`s and `UnwindExit` (`kl` is
the continuation local of the clause). The sleep is in the entry block (block 0), after
`Live` statements only. When an outer timeout fires during the sleep:
1. `unwindFrame` of the clause frame `G` pushes `G1` (chain mode, the pad block, statement
   0) on the unwinding `.unwind (.clause k :: W1)`. A new shape `UnwTP` keeps the virtual
   state of `UnwTF` with `G1` in place of `G`. `UnwTF` becomes `UnwTF0 ∨ UnwTP`.
2. `UnwindKont kl` reads `.kont k`, drops `k` and pushes `.unwind r.frames [] (.deliver ())
   false []` on `G1`. After this step no continuation is fresh, and the stack is an
   unwinding of `UnwT` or `UnwTH` with an inner level (`UnwCtx.inner`). The rest of the
   pad, the inner unwinding and the clause mark (now dropped, with no frames) are steps
   of the present proof.
3. Step 2 needs the fact that the cell of `kl` holds `.kont k` (`KontCell`). No present
   invariant says which continuation the cell names. `FreshInv` gets a conjunct: at the
   entry block 0, after `Live` statements of other locals only, `KontCell` holds. The
   clause entry gives it; a `Live` step keeps it; other steps leave block 0 forward or
   stay out of it, so the premise is false. `SleepF` carries `KontCell`.
4. `SleepPre` gets a second form: block 0 is the entry, its statements are `Live`s of
   other locals, and the pad block starts with `UnwindKont kl`. No `unwL` condition: the
   frame `G1` is a frame of `FrameU` (`TmOk` gives `Abortable` for each body), and its
   linear cells go to the abort list at `UnwindExit` as in other pads.
5. Checks, mutations, yield (target 602), docs.

**As built (U5g.7 part 3, 2026-12-22).** As in the design, with these changes. The
second form of `SleepPre` is `SleepPad` (`Stack.lean`): the call ends block 0, the
statements of the block are `Live` statements of other locals, the arguments are
constants (so the read of the arguments does not change the cell of the continuation
local, `safe_mapM_const`), and the pad starts with `UnwindKont` of the continuation
local. Its check is `sleepPadB` in `sleepPreB`. `FreshInv` has the conjunct
`LivePre bd f → KontCell bd s f k` (`fresh_live_kont` for the `Live` step; the clause
entry gives it, `clause_entry`). `fresh_tail` gives `KontFresh` (the cell holds each
fresh continuation), and `SleepF` keeps it in `PadS`. `PadFresh.lean`: `UnwTF0` (the old
`UnwTF`) has `DropG ∨ PadG` for the frame `G`; `unwTF_stepP` takes `G` to its pad
(`UnwTP`, with the virtual state `vP`); `unwTP_step` runs `UnwindKont`
(`run_unwindKont_fresh`) and gives `UnwT` or `UnwTH` with an inner level
(`UnwCtx.inner`): the frames of the virtual state go in another order with the clause
mark (`framesU_perm`). `UnwTF` is `UnwTF0 ∨ UnwTP`. Mutations `mvq` to `mvt`; `mvo`
and `mvp` have new texts. Yield: 602 (223 with a call), 13 more.

### 4.4t Design: `multi` continuations (stage MM, 2026-12-22)

**Why now.** After U5g.7, the largest first reason in the Track M lane is
`perform: multi op` (11 bodies). A trial that accepts a `perform` of a `multi`
operation (no proof) moves the program fragment from 602 to 618 bodies. The other
reasons are smaller or in the lanes of other threads (upvar locals, aborts through
scopes, the clock of a simulation).

**The machine.** A `perform` of a `multi` operation pushes a record with
`multi := true`. A `resume` of a fresh `multi` continuation sets its state to
`resumed`, but keeps its frames (the *template*), and pushes a copy
(`copyFrames`): each cell that a template frame owns gets a new cell with a copy of
its value; a lent cell is shared. A later `resume` copies the template again. When the
clause ends (`deliver` through `.clause k`) or unwinds (`unwindFrame` of
`.clause k`), the continuation is not fresh, so the machine calls `endCont` and
`dropFrames` on the template: each code frame of it frees its own cells.

**The proof problem.** Each proof after a clause entry uses `NoFresh`: no
continuation is fresh and none holds frames (`contFrames s = []`). With a template,
a continuation that is not fresh holds frames. The steps of the copy and of the
clause must keep the cells of the template, and the template must again give a
`Parked` frame and a chain at each later `resume`.

**First cut.**

- MM1. `NoFresh` allows templates. A record that is not fresh holds no frame, or it
  is a `multi` record in state `resumed` whose frames satisfy `TemplOk`:
  `.code f0 :: (Q ++ [.handle i c o])`, the code frames have no lent cell, own no
  closure cell, hold flat values only (no buffer, no closure, no continuation), and
  `Q` has only code frames. Their own cells are live cells of the heap, and no frame
  of a stack (of any task) and no other template has one of them (`Others` and
  `OthersKept` range over the own cells of the templates too). `ClauseDone` gets the
  second case `TemplAt s k`. Each existing step lemma keeps this, because a step
  writes only cells of the stack and new cells (`othersKept_of_footP`).
- MM2. The drop of a template (`dropFrames` of flat code frames and a `handle`
  mark): `run_dropFrames_templ`. Its cells are no cells of a stack, so the stack
  invariant holds after it.
- MM3. The `resume` of a `multi` continuation (`copyFrames` of a flat template,
  `run_copyFrames_flat`: the copy has new cells with the same values, and
  `remapVal` keeps a flat value). The copy is `Parked` on the clause frame, as for
  a `once` continuation (`stack_resume`). The first `resume` comes from `FreshInv`;
  a later one comes from `StackInv0` with `TemplAt s k` at the clause mark of the
  top frame.
- MM4. `ProgFrag.perform` accepts a `multi` operation when each body that can be in
  its template is of the flat kind (a Bool check over the handled bodies and the
  bodies that can perform the operation), mutations, yield, docs.

**Refined design (2026-12-22, after MM1 part 1).**

- The yield of the trial (+16) comes from 5 programs: `multi_choose.wf` (4),
  `17_multi.wf` (2), `timeout_continuation.wf` (5, a template with a timeout mark),
  `multi_closure_caps.wf` (3) and `multi_nested_drop.wf` (2). A first cut with flat
  templates gets about 4 of them. The infrastructure is the same for all.
- MM1 part 1 (done): `contFrames` has the frames of fresh records only.
  `taskFrames` also has the frames of the other records (the templates), so
  `Others` and `OthersKept` cover the template cells, and `BgKeep` keeps the
  templates.
- A template with a lent cell (a handled body with an upvar) breaks `Others`: the lent
  cell is a cell of a live frame. A later step gives `taskFrames` only the own part of
  a template frame.
- `Settled r` replaces the facts of `NoFresh` for one record: not fresh, and no
  frames (with `multi = false` or state `dropped`), or `multi` with a template of
  the shape `.code f0 :: (Q ++ [.handle i c o])` (code frames in `Q`). `NoFresh`,
  `ClauseDone` and the other records of `FreshInv` use `Settled`. These facts read
  only the record, so `ContsSame` keeps them.
- `TemplsOk s` is a separate invariant: each template has the facts of a parked
  continuation (`Parked` of `f0`, the chain of `Q`, the static facts of the mark),
  read in a state with the template as its frames. A step keeps it with
  `OthersKept` and `BgKeep` (the cells of a template are cells of another task).
- Bottom-up order: the machine lemmas first (`run_copyFrames` of a flat template,
  `run_dropFrames` of a template), then the transport of `FrameInv` to a copy (new
  cells with the same values and flags), then the change of the definitions.

**Design of MM-d (2026-12-22, after MM-b and MM-c).** Three gaps came out of the first
change of `NoFresh` to `Settled`:

1. Which frame resumes a template. A `resume` reads the continuation local of the top
   frame and copies the template of that record. The proof needs the frame to be the
   clause frame of that record: the copy goes on it, and `MarkOk` of the copied mark
   needs the handlers of the frame below. Today only `KontCell` at the entry block
   (`LivePre`) ties the cell of the continuation local to the clause mark. The fix:
   a static rule (a local of kind `kont` is the continuation local of its body, and no
   statement names it, only the `resume` terminator), and `KontCell` for the whole
   life of a clause frame whose mark has a template: a conjunct of `StackInv0` for the
   top frame and a field of `Waits` for a clause frame that waits. The cell does not
   change: no statement names it, and a frame that waits keeps its cells.
2. `Others` with one task. The old one-task path (`quantumRound_safe` in `Run.lean`)
   computes `Others` from "no template" (`others_one`). With templates, `Others` must
   be carried: the separation of template cells from the stack comes from `FreshInv`
   at the first `resume`, and `OthersStep` keeps it. `Sep` gets the same fact for
   templates (`Sep.others`).
3. The end of a clause with a template frees the template cells (`dropFrames`).
   `OthersKept` (all cells of `taskFrames` keep their values) does not hold for that
   step. The step gets its own outcome: the template leaves `templFrames`, and the
   other frames of `taskFrames` keep their cells.

The route for gap 1 (chosen after a look at the other routes). A fact on the heap
(each cell that holds `.kont k` is the cell of the frame above `.clause k`) needs
proofs at each store and at each change of the frame lists. A field of `FrameInv` needs
proofs in each statement lemma. The chosen route needs neither:

- `MultiProg env`: the program has a `multi` operation. All the new facts have this
  guard, so a program with no `multi` operation keeps its proofs as they are. (Not
  built: see "As built (MM-d1)".)
- The static rule (`kontRuleB`, a field of `ProgFrag` under the guard): no operand and
  no place names a local of kind `kont`, except the `resume` terminator, `Dead` and
  `UnwindKont`. In a clause body, each block that can come to a `resume` (the resume
  region) has only `Live` and `Dead` statements of other locals, and its terminator is
  `Goto`, `SwitchInt` or `resume`. So a clause frame waits in its resume region only at
  a `resume`, below a `handle` mark (a copy runs) or a `clause` mark (a clause of the
  copied mark runs).
- `KontIf bd s f k`: if frame `f` of body `bd` is in its resume region, the cell of its
  continuation local holds `.kont k`.
- `TopKont`: a conjunct of `StackInv0` and `FreshInv` for the top frame when it is above
  `.clause k`. `Chain` gets `KontIf` in its `handle` and `clause` cases for the frame
  below the mark when that frame is above `.clause k`. `chain_keep` keeps it (the cell
  is a cell of a frame that waits, and `Keeps` keeps a `kont` value as it is).
- A statement step in the region is `Live` or `Dead`: its run is known, and the cell
  does not change. A `Goto` or a `SwitchInt` changes no cell. A return into a clause
  frame in its region comes through a mark, so `Chain` gives `KontIf`.

Then a `resume` of a template by the top frame `f` reads `.kont k` for the `.clause k`
below `f`: the copy goes on the clause frame of the record.

Order: the static rule and `KontCell` first (no yield, no change of behaviour), then
`Others` with templates, then the `resume` of a template (copy, MM-b), then the end of
a clause (drop, MM-c), then the checks.

Not in the first cut: templates with upvar locals (lent cells), `Vec` buffers,
closures, nested handler marks, clause marks and timeout marks
(`multi_clause_caps.wf`, `multi_closure_caps.wf`, `multi_nested_drop.wf`,
`timeout_continuation.wf`).

#### As built (MM-d1)

The route above changed in two places after yield trials.

- No program guard. A guard "the program has a `multi` operation" needs a new
  invariant (a `multi` record exists only in such a program) that no relation without
  `env` can carry. The rule is a check of each body of the fragment instead
  (`ProgFrag.kontR`, `kontRuleB` in `bodyProgB`). `KontIf` takes the rule of the body
  of the frame.
- The rule is only for the code after a first `resume`. Before it, the continuation
  is fresh and `FreshInv` covers the frame. With the rule for the whole resume region,
  the yield goes from 602 to 551 (each body that fails is a `once` clause that prints,
  assigns or calls before its `resume`). With the rule only after a first `resume`, no
  body fails, and a trial that also accepts `multi` operations gives 618.

The rule (`KontRule`, `KontRule.lean`):

- `resumeRegion bd` (R): the blocks from which a `resume` is reachable. It is closed: a
  block with a successor in R is in R.
- `afterRegion bd` (F): the blocks that are reachable from the next block of a
  `resume`. It is closed under the successors, and the next block of each `resume` is
  in F.
- A block in R and in F is not a cleanup block, has only `Live` and `Dead` statements of
  other locals, and ends with `Goto` or `resume`.
- A `resume` reads the continuation local and does not move it. No terminator that
  waits (`waitDest`: call, `perform`, `handle`, `resume`, `Scope`) writes the
  continuation local.

The facts:

- `KontIf env s f k`: if the body of `f` keeps the rule and `f` is in R, then `f` is in
  F and the cell of its continuation local holds `.kont k`.
- `TopKont env s f ws`: `KontIf` for the `.clause k` right below `f`. It is the last
  conjunct of `StackInv0` (no fresh record there, so the frame is after its first
  `resume`).
- `Waits.kont` and `Parked.kont`: `TopKont` for `waitTop g`, the frame at the block
  where it goes on (`pendNext`), not at its own block. After its first `resume`, a
  clause frame waits at a block that can be out of F.
- `SleepInv0` has the static fact "out of R" for a frame that sleeps.
- `notRegion_of_term`: a frame with `TopKont` at a block whose terminator is not a jump
  or a `resume` is not in R. The producers of `Waits` (call, `handle`, `Scope`,
  `with_timeout`, `sim.run`) and of `Parked` (`perform`) get `TopKont` for the next
  block from it (`topKont_term`).

#### Design of MM-e (2026-12-23): where the facts of a template live

The first try put the facts of a template into the clause case of `Chain`. Then
`chain_keep` must keep the cells of the template, but its callers give `Keeps` only for
the cells of the frames of the chain. About 50 callers would need a new argument. Also
a `resume` of a `multi` record copies the template even at the first `resume`, so the
fresh path changes too.

The design splits the facts in three parts:

- `Settled r` (record only, no heap): not fresh, and no frames, or a `multi` record
  that is dropped or holds a template. `ContsSame` keeps it.
- `ClauseOk env tys B ann s k h` replaces `ClauseDone s k` in the clause case of
  `Chain` (with `h` the handlers of the frame below the mark). The record is settled.
  If it holds a template, the template has the shape `.code f0 :: (Q ++ [.handle i c
  o])` with code frames in `Q`, `o = h`, and the static facts that link the frames:
  the position of each frame (a `perform` for `f0`, a call for each frame of `Q`), the
  body that each frame waits for, the handlers of each frame, and the static part of
  `MarkOk`. These facts read no cell, so `ContsSame` keeps them.
- `TemplsOk env tys B ann s` (a global invariant, like the invariants of the other
  tasks): each code frame of `templFrames s` is flat (no lent cell, no view, no owned
  closure cell), and each local with a value at its position has a cell with a flat
  value of its kind. `OthersKept` and `BgKeep` (the templates stay the same) keep it.
  It is a field of `SchedN` and `SchedN0`, and the step lemmas that change a record
  (`perform`, `resume`, the end of a clause) give it back.

Steps:

1. MM-e1: `Settled`, `ClauseOk` and `TemplsOk`. First `TemplsOk` says only that no
   record is `multi` (the fragment has no `multi` operation yet). The plumbing is the
   same as for the full fact.
2. MM-e2: the cells of a template are apart from the other tasks and the other templates
   (`Sep`), and the one-task path carries `Others`.
3. MM-e3: the `resume` of a `multi` record. The copy (`run_copyFrames_flat`) has new
   cells with the values of the template, so `FrameInv` of each copy frame comes from
   `TemplsOk` (later `resume`) or from `Parked` and the chain of `FreshInv` (first
   `resume`). The chain of the copy comes from `ClauseOk` and `chain_ins`.
4. MM-e4: the end of a clause with a template (`run_dropFrames_flat`). The template
   leaves `templFrames`, and the other cells keep their values.
5. MM-f: `ProgFrag.perform` accepts a `multi` operation with a flat template.

#### Status of MM (2026-12-23)

Done: MM-e1 (`Settled`, `TemplDrop`, `TemplsOk` carried by the step lemmas and the
scheduler) and MM-e2 (`TemplRec`: the copy shape, the copied cells are all different,
and the cells that a drop can free hold values with no address; `TemplsOk.keep` with
`OthersKept`, `addrFree_of_flat`). `CopyInv.lean` has `FrameInv.copy`: the frame
invariant of a frame of a flat body (`FlatBody`) goes to its copy (`cp_cell`,
`cp_inj`).

Two gaps stop MM-e3. Each is a large step:

1. The values of the cells of a captured frame. `run_copyFrames_flat` and
   `run_dropFrames_flat` need values with no address (`AddrFree`). `FrameInv` gives
   the shape of a value only for a local with a value (`init`). For the other cells it
   gives `CellVal`, which permits a reference. So `FrameInv` needs a new field: each
   cell of a local of a flat shape holds a value with no address (`.moved` holes are
   permitted). Each store lemma must then prove it. The field `tsks` was such a change
   (15 files).
2. The bodies of the captured frames. The fragment must know that each body in a
   template is flat. The chain gives this with no new invariant: the frame above a
   `multi` mark is the handled body of the mark (`MarkOk`), and each frame above a
   frame of the chain is a callee or a handled body of the frame below (`WTerm`). A
   static check closes the flat bodies under these edges.

Then the first `resume` needs a copy of the proof of the `once` case (about 500 lines)
with the copied frames, and a later `resume` needs the `Parked` facts of the template
in `TemplsOk`. The estimate is two weeks for 4 bodies (flat templates) to 16 bodies.
A new survey found no cheaper stage (the open buckets are as hard, or other threads
work on them), so MM goes on.

Gap 1 is closed: `FrameInv.flatv` says that each cell of a local of a flat shape holds
a value with no address (`FlatV`). `flatv_storeCell` and `flatv_keep` give it after a
store and after a step that keeps the cells. The change touched 16 files.

#### As built (MM-e4, the end of a clause with a template, 2026-12-23)

The end of a clause drops the record and its template in two paths, and both are
general now:

- The unwind of the clause mark (`unw_stepA`, `run_unwindFrame_clauseT`).
- The `Return` of the clause frame through the mark (`ReturnT.lean`:
  `deliver_clauseT`, `return_dropT`, `stack_returnT`). `stack_step_eq` takes this path
  for `AtClauseRet`. The proof is a copy of `stack_return` with the state `T` after the
  drop. `T` has the heap of the state after the pop, but the cells of the template can
  be free.

The relaxed contracts: `OthersKept` and `RestKeep` keep only the frames of the other
tasks and the templates that stay. `ContsSameD` allows a record that becomes dropped
with no frames. `BgKeepS` allows the templates to become a sublist. `ClauseDone` only
says that the record is not fresh. `TemplFacts` gives the facts that a drop needs: the
copy shape, the values with no address, and the templates have no cell in common with
each other and with the other tasks.

#### Design of MM-e4b (the `resume` of a `multi` record)

1. `TemplO s k h` in the clause case of `Chain`: if record `k` holds a template, it is
   `.code f0 :: (Q ++ [.handle i c h])`, with `h` the handlers of the frame above the
   mark. It reads only the record, so `ContsSameD` keeps it. A later `resume` needs it
   for `MarkOk` of the copied mark.
2. A fourth part of `TemplsOk`: each template has the facts of the parked frames
   (`Parked` for `f0` and the chain of `Q` up to the mark) in a virtual state whose
   frames are the template. `OthersKept`, `BgKeep` and `OwnInv` keep it.
3. `stack_resume_multi`: the first `resume` of a fresh `multi` record. It takes the
   facts of the parked frames and of the clause frame, not all of `FreshInv`. The copy
   gets `FrameInv` from `FrameInv.copy` and its chain from `chain_ins`.
4. A later `resume`: the run is the same as the run from the state where the record is
   fresh again, so it uses step 3 with the facts of step 2.
5. Remove the first-cut `templFrames s = []` from `TemplDrop`.

As built (step 3f, the guard for a `resume` of the wrong record). After a template
exists, a `resume` of a fresh clause frame must read its own record `k`: the record of
another `.kont` value can be a template, and a `resume` of it copies the template on top
of the wrong frame. So the cell of the continuation local must hold `k` until the
`resume`. The guard is in `PreRes`: in a program with a `multi` operation (`HasMulti`),
each block of `P` is `KStrict` (its statements are `Live` or `Dead` of other locals, and
it ends with the `resume` or with a call with constant arguments and another result
local). `FreshInv` gets the conjunct `HasMulti env → RetT env bd ∨ KontCell bd s f k`
(`fresh_strict_kont` for a statement, `fresh_ret` for a jump or a root `perform`), and
`SleepF` carries `KontFresh` and the result local across a `sleep`
(`call_wait_tail` now says that only the cell of the result local changes). A first try
(a per-program rule: a clause resumes at its entry or never) lost 15 proved bodies in
`timeout_continuation.wf` (clauses that sleep before the `resume`); this guard loses none.
Mutations `mmk1`, `mmk2`.

#### As built (MM-e4b, steps 3 to 5, 2026-12-23)

- `KontTop` (the first part of `TopKont`): a frame of a body with a continuation local
  runs with its `.clause` frame on top. `FlatOk` says that a body of the flat set has no
  continuation local, so a copied frame keeps `KontTop`.
- `TemplFor` in the clause case of `Chain`: the template is the frames of a `perform`
  and a `handle` mark with the outer handlers, the record belongs to a clause of the
  mark, and the clause body resumes with values of the kind of the parked frame
  (`ResumeAll`).
- A later `resume` (`stack_reresume` in `ResumeMulti.lean`): the copy of the template
  runs as the first `resume` of a fresh record (`run_resume_again`, `copy_runs`,
  `copy_resume`, `ChainT.markOk`).
- The first `resume` of a fresh `multi` record (`stack_resume_multi`): the template
  stays, its copy goes on top of the clause frame, and `TemplsOk` gets the template.
  `FreshInv` has the conjunct `r.multi = false ∨ FreshMulti ..` (`FreshMulti`: a program
  with a `multi` operation, a flat template, `ResumeAll`, and code frames between the
  top frame and the mark). `stack_step` takes this path before `stack_step_eq`.
- The `deliver` of a value to a parked frame (`deliver_parked`, `DelivOut`).

No producer makes a fresh `multi` record yet: `ProgFrag.perform` still says
`od.multi = false`. Mutations `mmt1` to `mmt3`.

#### Yield trials of the `multi` perform rule (MM-f, 2026-12-23)

A trial accepts a `multi` `perform` when the flat set holds the handled body of each
handler of the effect, and each clause of the operation resumes with values of the kind
of the result (`ResumeAll`). It gives 0 bodies: the handled bodies of the corpus are
not flat. Most push to a `Vec` of the site through an upvar local (`out.push(pick())` in
`multi_choose.wf` and `17_multi.wf`), or they capture closures (`multi_closure_caps.wf`)
or have a timeout mark (`timeout_continuation.wf`). A second trial checks only the
handlers whose handled body can reach the `perform` (calls, `handle`, `scope`; a call of
`with_timeout` or `sim.run` can reach each body). It gives 2 bodies.

So the yield of MM needs templates with lent cells: a copy of a frame of a handled body
shares the upvar cells of the site with the template. The template is parked, so it does
not use the lent cells while the copy runs. This changes `FlatTempl` (views), `TParked`
and `Others` over the templates. The estimate is several days for about 9 bodies.


#### Design of MM-g (templates with lent cells, 2026-12-23)

A trial on top of the upvars stage (PR #369) lets the flat set have upvar locals and
receiver locals: 607 to 613 bodies (`multi_choose.wf`, `17_multi.wf`). The handled body
`out.push(pick())` has the upvar local `out` (a lent cell of the site frame) and a
receiver local that refers to it. The steps:

1. Copy and drop (G1). A cell of the template can hold a reference to a cell that the
   template does not own (`CopyVal`). `remapVal` keeps it, `ownedCells` adds no cell,
   and `dropVal` does nothing.
2. The flat set (G2). A local of a body of the set is flat, an upvar local, or a
   receiver whose targets are upvar locals. The cells of the template that count for
   `Others` and `TemplFacts` are its own cells (`ownedOf`), not its lent cells: the lent
   cells are cells of the site frame.
3. The copy (G3). The clause case of `Chain` says that each lent cell of the template
   is a cell of the site frame `g` below the clause mark. The site frame is in the stack
   while the clause frame runs, so a copy gets `LentOk`, and the values of its lent
   cells and its receivers come from the facts of `g` (`lend_site`).

#### As built (MM-g2a and MM-f, 2026-12-23)

MM-g2a. Two lists of frames describe the templates. `templRs s` holds the frames of each
record that is not fresh, with their lent cells. `templFrames s` holds the same frames
after `stripF`, which removes the lent cells (`cellOf_stripF`: the cells of a stripped
frame are its own cells). `templFrames` is the footprint of the templates in
`taskFrames`, so `Others` and `OthersKept` see only own cells of a template. The facts
that a copy or a drop reads are on the real frames: `TemplRec` (in `TemplFacts` and
`TemplsOk`), `TemplsP`, `TemplBack`, `TemplEq` and `TemplSub` use `templR` and
`templRs`. `CopyShape` says that each lent cell of a code frame is the cell of a foreign
local. So a cell that a copy copies or that a drop can free is an own cell
(`copyOwn_own`, `mem_dropCells_own`), and the keep lemmas need only own cells
(`ownedOf_keep`, `TemplRec.keep`). `ParkedF` and `WaitsF` still have `lent = []`, so
each template had no lent cell yet (MM-g2b removes this limit).

MM-f. `ProgFrag.perform` has a case for a `multi` operation of an effect that is not a
standard effect. It needs `MultiOk`: each handler with a clause body of the operation
(`MultiClause`) has a handled body of a flat set and clause bodies with no upvar local,
and each `resume` of such a clause body gives a value of the kind of the result
(`ResumeAll`). The `perform` makes a fresh record with the `multi` flag
(`performState`, `run_perform` with the flag `m`). `stack_perform` gives `FreshMulti`
for it: `chain_flat` gives the flat frames up to the mark, and the clauses of the mark
have no binds (`siteBinds_noUp`). The check is `multiOkB` (`multiOkB_sound`) in
`performUserB`. Yield: 607, the same as before. The `multi` handled bodies of the corpus
have an upvar `Vec` local and a receiver local, so MM-g2b and MM-g3 are next.

#### As built (MM-g2b and MM-g3, templates with lent cells, 2026-12-23)

A handled body of a flat set can have upvar locals (foreign locals that are lent cells of
the site frame), receiver locals and calls of native functions that push no frame.

- The receiver invariant: `CellVal` of a receiver local that is not live is `.moved` or
  a reference (`cellVal_of`, `cellVal_moved`, `cellVal_ref`). So an own receiver cell of a
  template holds a value that `cpV` can copy (`RefOrFree`).
- `FlatOk` has the local cases above and `WaitsAt`: where a frame of the body waits at a
  `perform` or a call, each foreign local has a value and no receiver local has one
  (`WaitI`). `flatOkB` checks it.
- `UpLent` is the third part of `EnvOk`: a cell of an upvar local is a lent cell. So a
  foreign cell of a template frame is lent (`TFr.foreignLent`), and not a cell that the
  copy copies (`TParked.notOwned`).
- `FrameF` has the own-cell parts of the frame invariant (with guards for foreign
  locals), and `LentCell` has the facts of one lent cell. `FrameF.copy` gives the whole
  frame invariant of a copy: own cells hold the old values through `cpV`, and lent cells
  keep their address (`cpA_not`).
- The facts of the lent cells of a template are in the clause case of `Chain`
  (`LentV`): each lent cell has `LentCell` and is a cell of a frame below the clause
  mark. `chain_keep` keeps them through `ClauseDone` (`LentV.keepC`).
- Only the frame right above the `handle` mark can have lent cells: each other frame of
  a template runs the callee of a call, which is not a handled body (`waits_notHB`,
  `notHB_foreign`, `chain_lentG`). The first `resume` makes `LentV` from the frame
  invariants of the parked frames (`Parked.lentCell`, `Waits.lentCell`).
- Two frames of a template have `DisjO`: no own cell of one is a cell of the other
  (`pairwise_disjO`). A lent cell can be a cell of two frames.
- `TemplFrom` lets a template frame have only cells of a frame of a fresh continuation
  (the frame after `stripF`).

Yield: 613 (multi_choose and 17_multi). New mutations: mga1 to mga4. Lean: 597 theorems.

### 4.4u Design: a fresh clause that performs (stage N, 2026-12-23)

**Yield trial.** A trial that accepts each clause of `ClauseOk` gives 631 programs (was
613), in 5 programs: `perform_local.wf` (5), `nested_handle.wf` (3), `clause_abort.wf`
(3, an abort of the task while the continuation is fresh: U5g.6b and U5g.6c),
`interrupt_clause_value.wf` (4) and `interrupt_wait_clause_value.wf` (3, a clause that
sleeps and then returns a linear value). Stage N takes the first two (8 bodies). They
have a clause that performs an operation of an outer handler before its `resume`. The
same structure is in `multi_nested_drop.wf` (9 bodies, later, with `multi`).

**The run.** The top frame `f` is the frame of a clause with a fresh continuation `k`:
`code f :: clause k :: code g :: fs`. It performs an operation of a handler `H'` whose
mark is in `fs`. The new record `k'` holds `code f :: clause k :: code g :: ...` up to
the mark of `H'`, and the clause of `H'` runs above `clause k'`. Now two records are
fresh, and the clause mark of `k` is in the frames of `k'`. When the clause of `H'`
resumes `k'`, `f` is on top again, at the block after the `perform`, and `k` is the
fresh record of the top clause again.

**Static rule.** A block of the pre region of a clause (`PreRes`) can end with a
`perform` of an operation of an effect that is not a standard effect (`NestFwd`): the
next block comes after the block and is in the region, the operation is not `multi`, and
each clause body of the operation in each handler of the effect (`NestOp`) has a
`resume` that is not in a cleanup block (so it is not `RetT`), calls no `sleep`
(`NoSleepT`), and has only `RegionStmt` statements in its resume region. `NestOp` does
not name `PreRes`, so the definitions are not circular: `ProgFrag.perform` gives
`ResumeR` of these bodies, and their own `perform` blocks have `NestFwd` again. In a
program with a `multi` operation, a block of the pre region is `KStrict`, which has no
`perform`, so stage N is only for programs with no `multi` operation.

So while a record is nested (its clause mark is in the frames of another fresh record),
the top clause resumes, does not sleep, abort or return through a fresh mark, and keeps
its continuation local (`KontCell`): its statements before the `resume` do not name the
local, and no wait writes it (`KontRule.dest`). With no nested record, a `resume` of
another fresh continuation can not occur, because each other record is `Settled`.

**Invariant.**
- `Parked.kont` gets the case of a fresh mark: `TopKont`, or the frames below start with
  `.clause j` and `j` is fresh (`FreshK`). So `Parked` fits the clause frame `f` of `k`
  that waits at its `perform`. With `NoFresh`, the new case does not occur
  (`NoFresh.topKont`).
- `Chain` does not change. `FreshInv` and `NestW` hold `ChainF` for the frames below a
  parked frame: `Chain`, or the frames start with a fresh mark `clause j :: code g :: _`
  with the facts of the clause case of `Chain` and `FreshK` in place of `ClauseDone`.
  So a stack of another task (`StackInv0`) and its keep lemmas do not change.
- `FreshInv` gets the nested frames `N` and the facts `NestW n s r.frames N ids`.
  `contFrames s = N ++ r.frames` (a nested record has a smaller index). `NestW` is by
  recursion on the depth `n`: `N = []` and `ids = []`, or
  `r.frames = code f1 :: clause j :: Q1`, `j` is fresh with frames
  `code f0 :: Q0 ++ [handle i c o]`, `N = N' ++ r_j.frames`, `ids = j :: ids'`,
  `NestW n' s r_j.frames N' ids'`, and the facts that `FreshInv` has for `j` and that
  do not read the top of the stack (the pre facts at the next block of `f1`, `Disj`,
  `Parked` of `f0` and the `ChainF` of its frames, the clause of `c` with the body of
  `f1`, `Q0.head? ≠ some (.clause j)`, and if `N' ≠ []`: `KontCell` of `f1`,
  `NestBody`, and the block of `f1` in the pre region).
- A record that is not `k` and not in `ids` is `Settled`. `Q.head? ≠ some (.clause k)`
  (a new record has a new index, and the head mark of a chain names a record:
  `chain_clause_rec`). So the fresh case of `ChainF` and of `Parked.kont` names a record
  of `ids`.
- `N ≠ []` gives `KontCell` of the top frame, `NestBody` of its body, and its block in
  the syntactic pre region (`preRegion`). `NestBody` says that the statements of these
  blocks are `RegionStmt` and that the next blocks of each block that does not
  `resume` are in the region. So a statement keeps `KontCell` (`fresh_nest_kont`), and
  a step of the top frame keeps the cells of `contFrames`, so it keeps `NestW`
  (`NestW.keep`, induction on `n`; `NestW.lt` gives the heap bound).
- As built in N2, `FreshInv` had a last conjunct `N = []` (interim). `FreshInv.toO`
  gives the form before stage N (`FreshInvO`), and `FreshInvO.toN` gives `FreshInv`
  back. The users that do not keep the state use them. `stack_fresh_stmt` is general
  in `N`. N3 removed the interim conjunct.

**Steps.**
1. N1: the static rule (`NestOk`, `nestOkB`) and the yield trial with it.
2. N2: `Parked` with a fresh mark, `ChainF`, `NestW`, `FreshInv` with `N`. All users
   of `FreshInv` take `N` (most through `FreshInvO`, with `N = []`).
3. N3: `stack_fresh_perform`: a `perform` from a fresh clause gives `FreshInv` of the
   new record with `N = r_k.frames ++ N_k`.
4. N4: the `resume` of a record whose frames have a fresh clause mark gives `FreshInv`
   of that mark (`stack_resume` gets this case).
5. N5: checks, mutations, yield (target 621), docs.

### As built (stage N, steps N3 to N5)

- **Static rule.** `NestTerm` is the terminator of a block of the pre region of a
  `NestBody` body that does not `resume`: `Goto`, `Return`, or a `perform` of an effect
  that is not a standard effect. The arguments of the `perform` do not move the
  continuation local, and its result does not go to the continuation local (`nestTermB`
  checks both). `NestFwd` also needs `¬ HasMulti env` and `NoTmFn env` (no function of
  the program is `with_timeout`, `noTmFnB`). The two yield programs have no timeout.
- **`FreshInv`.** The ids of the nested records are smaller than `k` (`∀ j ∈ ids,
  j < k`), and `N ≠ []` gives `¬ HasMulti env` and `NoTmFn env` too. `NestW` stores
  `∀ x ∈ ids', x < j`, `f1.block < pendNext f1` (so the value of the `resume` keeps
  `flow`, `deliver_dropN`), and a head fact: if `Q0` starts with `clause x`, then `x` is
  in `ids'` or its record is not fresh (`chain_clause_nf`). The interim `N = []` is gone.
- **N3, `stack_fresh_perform` (Perform).** The `perform` of the top clause frame `f`
  makes the new record `k'` with the frames of `f` up to the mark of the handler. The
  new `FreshInv` has `N' = contFrames s`, `ids' = k :: ids` and the second case of
  `NestW`. The arguments keep `KontCell` (`opsKindM_keepCell`), and `pairwise_disj_move`
  gives `Disj` with `f` in its new place.
- **N4, `stack_resume_nest` (new file `ResumeNest.lean`).** With `Nested s`, `N ≠ []`,
  so `NestW` is in its second case: the parked frame `f0` of `k` is the clause frame of
  `j`, `Q = clause j :: code gj :: Qv`, and `ChainF` of `Q` is in its fresh case. The
  continuation local holds `k` (`KontCell`), so the `resume` is of `k`. After it,
  `contFrames = N` (`contFrames_resume_nest`: the records after `k` are settled), and
  the frame `f1` of the clause of `k` and its mark go below the mark `handle i c o` of
  `Qv`: `chain_ins`, `chainF_ins`, `parked_mono` and `NestW.ins` put them in the chains
  and lists of each level. `NestW.keepOn` keeps `NestW` with `ContsGrowOn s s' ids`:
  the `resume` changes record `k`, so only the records of `ids` and the records that are
  not fresh stay the same (the head fact of `NestW` gives that a fresh head mark is in
  `ids`). The value goes to `f0`, which is the new top frame of the clause of `j`, at its
  next block in the pre region (`NestBody`). The new `FreshInv` is for `j`, with
  `N'`, `ids'` and the depth `n - 1`. No timeout fires after the value: with `NoTmFn`, a
  chain has no timeout mark before its first unwinding (`chain_noTm`).
- **Mutations.** `mn1` (`NestTerm` result in the continuation local), `mn2` (`NoTmFn`),
  `mn3` (`NestW` head fact), `mn4` (`NestW` ids smaller than `j`), `mn5` (`nestTermB`
  result check).

**Design of stage X (2026-12-22): an abort through scopes, spawns and `sim.run`.** This is
the rest of U4 and U6. `Abortable` now forbids a `Scope` terminator, a `Spawn` and a call
of `sim.run`. So one scope in a program takes away each `Fail`, each `with_timeout` and
each clause that can return with a fresh continuation. Stage X removes the three limits.

Trials on the 179 accepted programs (from 602 bodies in the program fragment, with the
checks changed and no proofs):

| `Abortable` allows | Program fragment |
| --- | --- |
| `sim.run` | 602 |
| `Scope` and `Spawn` | 603 |
| `Scope`, `Spawn` and task handle locals | 620 |
| all of these | 624 |
| all of these, with the check `InnerOk` below | 622 |

So the task handle locals (U4d) give the yield. The programs that gain have a child that
fails (`cancel_sibling`, `task_fail_embedded`, `abort_task_captures`,
`abort_cancelled_start`) or an owner that fails (`scope_abort`). So the static rule of U4b
("no child fails") is not useful: it refuses most of the gain. Stage X replaces it with
the failure of a child (U6).

The facts of the machine that the proof must model:

- The first step of an unwinding (`pre = false`) takes the children of each scope mark in
  its frames, cancels those that run, and blocks on `.children pending`. A wake runs the
  step again. The list `kids` of the mark does not become empty after that.
- `unwindFrame` of a scope mark looks at the children again (a child can come after the
  first step, from a cleanup block). If one runs, it cancels it, puts the mark back and
  blocks. If not, it takes the results that no `join` can take.
- A live task handle in a cell is a linear part of the cell. The unwinder sets it to
  `aborted`, then it cancels the task or takes its result.
- A child that fails sets `failure` of its scope and cancels its siblings. The owner
  sees it at a `join` (`failWith` in the live frame), at a `ScopeWait` (the same), or at a
  `checkInterrupt` (`scopeFailUnwind`: an unwinding up to the scope mark, then
  `fail(msg)` with the handlers of the scope).
- The unwinding of a stack defers all interrupts. Its end does `checkInterrupt`.

*The hard case, and `InnerOk`.* At the end of an unwinding with `.fail m h`, `failWith`
can start a clause of a `Fail` handler. That clause has a fresh continuation. The
`checkInterrupt` that comes next can start one more unwinding, over the clause mark. This
is `UnwTF` (`LateFresh.lean`), and it is proved for timeout marks. With a scope mark in its
frames, this unwinding would block while a continuation is fresh. The scheduler invariant
has no such state (`SchedN.nf`: no continuation is fresh between quanta), and a change of
that touches each lemma on other tasks.

So the first cut refuses the programs where this can occur. `Inner` is the least set of
bodies that holds each scope body, each body that a `Spawn` starts and the body of each
closure given to `with_timeout`, and that is closed under the calls, handled bodies,
clauses and scope bodies. `InnerOk`: a program set with a `Scope` has no `Handle` of `Fail` in a body of
`Inner`. Then the frame that waits at a `Handle` of `Fail` has no scope mark and no timeout
mark below it, and it is not in a child task. So no interrupt can come there: no mark
below can fail or time out, and the root task has no cancel. The rule costs 2 bodies. A program set with
no `Scope` keeps `UnwTF` as it is.

*Steps.* Each step keeps `lean-verify` green, and is a commit or more.

- X1. `sim.run`: a `.sim` mark in the frames of an unwinding (`MarkU`). `unwindFrame`
  writes `simWorker`, which is always 0 (stage S), so the write changes nothing.
  `Abortable` loses `NoSimTerm`. The simulation of a task is not an invariant of an
  unwinding any more: `simIn` of its frames can be `some si` with `si < sims.size`
  (`SimTo`), so the queue lemmas of an unwinding take the bound in place of `none`.
- X2. Scope marks. `MarkU` gets the case `.scope sid`, with the owner of `sid` = the task.
  `UnwAt` and `UnwCtx` take any list `kids` (not only `[]`), whose tasks have larger
  numbers than the task. New outcome of a step: the unwinding blocks (`.children`), like
  the wait of a `ScopeWait` (`Waited`). New case of `TaskSt`: a task that waits with an
  unwinding on its stack, with the static facts of its frames (`FramesUS`) for each of the
  kinds `UnwF`, `UnwD`, `UnwT` and `UnwTH`. `cancel` of a child: `cancel = true` only with
  `AllAbort`; a wake of a blocked child with no unwinding. Liveness: a task that waits for
  `.children ks` waits for a task with a larger number, as for `ScopeWait` and `join`.
- X3. Task handle locals in an unwinding (U4d). `CellsU` gets the case of a live or used
  handle. `extractLinear`, `unwindLin` and `runOnAbort` of a `.task t`. A task whose handle
  is `aborted` can end (`endTask` with `extractLinear` of its result).
- X4. The failure of a child (U6). `TaskOkN` loses `scope = none ∨ ¬ AllAbort`. `ScopesOk`
  allows a `failure`. `childFailed` in `finishTask`; `join` and `ScopeWait` with a failure
  or a cancelled child (`failWith` in the live frame, as the `Fail` of `stack_perform`);
  `scopeFailUnwind` (as `late_ok`, with the scope mark in place of the timeout mark).
  `UnwT` and `UnwTH` take any message, not only `"timeout"`.
- X5. The checks (`abortB` with scopes, spawns, `sim.run` and task handles; `innerB`), the
  mutations and the yield.

`Abortable` in the check loses a limit only when the step that proves it is done.

**As built (X1, 2026-12-22).** `MarkU` has the case `.sim si 0` with `si < sims.size`, and
`Abortable` lost `NoSimTerm`. The step of the unwinder at a `sim` mark writes the worker 0
to a record that has the worker 0 (`unw_stepA`, which now takes `simWorker = 0`). The
simulation that `simIn` finds in an unwinding is a simulation of the state
(`unwInvR_simB`); before, it found none. The frame rules of the frames of an
unwinding take `sims.size ≤ sims'.size`. Mutations mxa (new) and muc (changed). Yield +0, as
in the trials: 602 bodies.

**As built (X2, 2026-12-22).** A child of a scope can be cancelled while it runs, sleeps,
waits or unwinds, and an unwinding goes through the marks of the scopes of its task.

- *No list of children in the machine.* The interpreter keeps the children to wait for in
  the unwinding (`kids`). The Lean machine keeps the unwinding as it is while the task
  waits (`waitChildren`), and looks at the scopes again when it wakes (`restartUnwind`
  after a wait at a scope mark). It finds the same children, because only the owner of a
  scope adds a child to it, and a second cancel does nothing. `kids` is always empty, so
  the invariant needs no fact about it. `cargo xtask diff-run` gives the same results.
- *Marks.* `MarkU` has the case `.scope sid` with the owner of `sid` = the running task.
  `ScopeCur` in `Chain` gives this fact at the start of an unwinding (`chain_U`). The marks
  keep over a step with `MarksLe`.
- *Two kinds of steps.* `NoWait` says that the unwinding on top has no child to wait for and
  that its next frame is not a scope mark. The steps with `NoWait` change no other task;
  they stay in `task_step`. The other steps are in `kids_step` (`RunN.lean`), because they
  change the records of other tasks: `wait_children` cancels the children and blocks, and
  `runInv_clr` drops the results of the children that are done.
- *A cancel* (`cancel_core`, `cancels_core`) sets the flag of a child, and wakes it if it is
  blocked with no unwinding on its stack. A child that has an unwinding goes on with it.
  `Canc` says what a cancel changes. `KidsOk` (in `WaitHeld`): each child of a scope has a
  record with a scope, so a cancel never flags the root task.
- *A task that waits in an unwinding* is the 7th case of `TaskSt` (`UnwS`, the unwinding of a
  task that does not run). It waits for a task with a larger number, so there is no deadlock.
- *Results.* The result of a child has no linear value (`RetAll` asks for a data result,
  `ResFits`), so `doneResults` finds nothing to abort (`run_doneResults`).
- *Fresh continuations.* `UnwTF` says that no frame of its unwinding is a scope mark. A
  program with `AllAbort` has no scope at this stage (`chain_noScope`); X5 gets this fact from
  `InnerOk`.
- The proof of the scheduler for one task (`Run.lean`) is deleted: the main theorem uses
  only the proof for N tasks (`RunN.lean`).

With U5g.7 part 2: a program with no `spawn` has no child (`TaskOkN`), so the task that
sleeps in a clause (`SleepF`) has no cancel.

Mutations mxb (an unwinding waits also when it has no child to wait for: a deadlock) and
mxc (the check of the result of a child). Yield +0: `Abortable` still forbids a scope.

**As built (X3, 2026-12-22).** A body that can abort can have task handle locals.

- *Values.* A cell of an unwinding (`CellU`) can hold a task handle (`TskV`), and the abort
  list can hold one (`AbV`). The handle names a child of a scope with a number larger than
  the running task (`ResT`).
- *The handle.* The unwinder takes a live handle out of its cell and sets the handle in the
  record of the child to `aborted`. So a step of a task now changes one field of the records
  of other tasks. `HdlAb` says that nothing else changes, and `Steady` and `VStep` contain it
  in place of the equality of the task tables. No case of `TaskSt` reads the handle.
- *The next value of the abort list is a handle* (`abort_task_step`, in `kids_step`, because it
  changes another task). If the child is done, its result goes (`runInv_clr`). If not, the
  child gets a cancel (`cancel_core`). `NoWait` excludes this step from `task_step`.
- *The end of a task with an aborted handle* (`endTask_safe`). `TaskOkN` says that only a child
  has such a handle. The result of a child has no linear value, so `extractLinear` finds
  nothing, and the task ends as usual.

Mutations mxd (`TaskOkN` without this fact) and mxe (`ResT` can name the running task).

**As built (X4a to X4c, 2026-12-22).** The owner of a scope can see that a child failed.
No step sets a failure yet (that is X4d), so these cases are proved but not reached.

- *Any message (X4a).* `UnwT` and `UnwTH` take any message, and the mark on which the
  unwinding starts is a timeout mark or a scope mark (`AtMark`).
- *An interrupt (X4b).* `ScopeOk` allows a failure if each body can abort and the program has
  a scope and a spawn. `checkInterrupt` starts an unwinding for a timeout or for a failed
  scope (`IntFire`, `safe_scopeFailUnwind`). The mark is one of `IntMark`, so `chain_mark`
  gives the same facts for the two kinds. `InnerOk` keeps a clause of `Fail` out of these
  bodies.
- *The table of scopes.* A step can set `propagated` of a scope (`ScopesUp`, `StillD`). The
  scope record keeps the handlers of its owner (`ScpsAt`: `sc.henv = f.henv`), because
  `ScopeWait` runs `fail` with them.
- *`fail` in a live frame (X4b, X4c).* At a `ScopeWait` of a failed scope, and at a `join` of a
  child that failed or was cancelled, `failWith` runs in the frame itself (`fail_live`).
  With no handler the task aborts. With a handler, a clause runs with a fresh continuation
  that holds the frame. This frame never runs again, so the invariant of the fresh
  continuation asks only for its cells (`DropT`), not for its terminator.
- *The result of a child (X4c).* `ResFits` and `ResFitsR` allow a failure or a cancel, if each
  body can abort and the program has a scope. The facts of the `join` are relative to the
  state in which the result is already taken (`JFailed`), so `runInv_join` applies first.

**As built (X4d, 2026-12-22).** The end of a child that failed marks its scope and cancels
the other children.

- *The step* (`fail_end` in `RunN.lean`). `finishTask` of a child that failed runs
  `childFailed`: it sets `failure` of the scope if there is none, cancels each other child
  (`childFailed_run`, `cancels_ne_core`), and wakes the owner (`sched0_fail`, `sched_wakes`).
  Then the end of the task goes on as the end of any other task. A cancel can wake a task,
  so this step changes more than one record, and it is a case of the scheduler, not of
  `task_step`.
- *The result of an unwinding.* An unwinding with `After.finish r` never has `r = .ok v`
  (`EndR`), so a child that aborts ends with a failure or a cancel (`unwEnd_facts`).
- *The owner* of a scope is a task of the state (`KidsOk`), so the wake finds a record.
- *No deadlock.* A cancel and a failure only make tasks ready, or leave a task that waits for
  a task with a larger number (`WaitPre`, `waitPre_done`).

**As built (X5, 2026-12-22).** The checks are on. A body that can abort can have a `Scope`
terminator, a `spawn` and a call of `sim.run`.

- *`Abortable`* has only the light cleanup blocks and the condition on the locals.
  `allAbortB` also checks `InnerOk` (`innerOkB`): the program has no scope and no `spawn`
  (`noScopesB`), or no clause of a handler of `Fail` is of `Inner`, and `FailH` holds
  (`failHB`).
- *`Inner`.* `innerSet` computes a list of bodies from the roots (`rootsB`: the bodies of
  scopes, timeouts and spawns) along the edges (`edgesB`: calls, handlers, resumes, scopes).
  The proof does not use how the list is made: `innerClosedB` checks that the list is closed,
  and `innerClosedB_sound` shows that it has each body of `Inner`.
- *A fresh continuation holds no scope mark in an unwinding.* At the end of `UnwTH` the outer
  timeout mark is below the clause of `Fail`, so this clause would be of `Inner`. Thus the
  program has no scope (`late_fresh` takes `NoScopes`). For a `sleep` in a clause of any
  effect, `SleepPre` now asks that no body of the program spawns or makes a scope
  (`NoKidsE`). This refuses no more bodies of the corpus.
- *Limit.* A handler of `Fail` in the body of a scope, a `spawn` or a timeout is refused if
  the program has a scope. This costs 2 bodies of the corpus.
- *Yield*: 639 bodies in the program fragment (238 with a call), was 619 (231) after the
  merge of U5g.7 part 3. With stages O4 and O6 on `main`: 933 scalar,
  664 program (246 with a call), was 640 (237).

Mutations: mxf (a handle of a child of another task), mxg (`InnerOk` with no rule for `Inner`),
mxh (`FailH` with no `RetT`), mxi (a sleep in a clause of a program with a scope), mxj (a
failure in a program whose bodies cannot abort), mxk (a list for `Inner` that is not
closed). m10i, m10jc, muc, mvo and mvp have new texts.

Next: the spawn of closures with capability captures (the children can fail into the scope).

### 4.4s Plan: `sim.run` (stage S)

A trial that accepts each `sim.run` call whose body is a closure of the fragment gives
578 programs (16 bodies more than 562), in 6 programs: `sim_workers.wf`,
`sim_run.wf` (IR golden), `sim_tasks.wf`, `sim_lexical.wf`, `sim.wf` and
`timeout_advance.wf`. The bodies spawn tasks in the simulation, sleep, read
`Clock.now`, and run a simulation in a spawned task. Two simulations can run at one time.

The machine: `sim.run(seed, workers, body)` pushes a new record on `sims` (empty queues,
one queue for each worker, 1 to 1024), sets `simWorker := 0` on the current task, and
pushes `.sim si outer` and the code frame of the body. A return through the mark pops it
and sets back `simWorker := outer` (`deliver`). An unwinding does the same
(`unwindFrame`). A task is in a simulation when a `.sim si` frame is on its stack, or
when its record has `sim = some si` (a task that a body in the simulation spawns).
`enqueue` puts a task of a simulation in a queue of that simulation. `pick` chooses
among the global queues and each simulation that has a ready task, and then a queue of
that simulation by its own seed. `schedRound` takes the task out of that queue. Since
2026-12-22 `pick` can give each entry of a queue, not only the head (`candidates`,
`dequeue`; ADR 0010). `QInv` does not use the order of a queue, so the proof needed only
`perm_modify_dequeue` in place of the lemma for the head (mutation mwa).

Each simulation has its own clock (`SimSt.skew`, `State.skew`, `advanceClock`; ADR
0010). `timeoutSims` names the clock of each `with_timeout` block. `advanceClock` is only
in `sim.clock.advance`, which the program fragment does not have, so no invariant is
about it yet. `diff-run` compares it with the interpreter (`sim_clocks.wf`).

Today `SchedN` has `sims = #[]`, `TaskOkN` has `t.sim = none`, the lemmas of `enqueue`
take `simIn (StackOf s j) = none`, and `Chain` has no case for a `.sim` frame.

Steps:
1. S1, the queues of the simulations (no change of the machine). `qAll` holds the
   entries of the global queues and of the queues of each simulation. `SchedN.sims`
   becomes `SimsOk`: each simulation has at least one queue. Each task names only
   simulations that exist: `t.sim = some si → si < sims.size`, and the same for the
   `.sim` frames of its stack (`SimIds`). `run_enqueue` takes the simulation case:
   the task goes into a queue of the simulation, and `QInv` stays. `pick_safe` and the
   removal of the head take the simulation case. A step keeps `SimsOk` and `SimIds`
   when it keeps `sims` or only adds records with queues.
2. S2, the frame. `Chain` gets the case `.sim si outer :: .code g` (like the timeout
   mark: `g` waits for the result at the call of `sim.run`, `si < sims.size`). The
   steps: the call (`stack_sim`), the return through the mark (`stack_sim_ret`), and the
   unwinding through the mark. The outcome of the call and of the return changes the
   task record (`simWorker`) and `sims` (a new record): a new outcome `SimStep`, which
   the scheduler takes like `TimerAdd`.
3. S3, the tasks of a simulation: `spawnTask` sets `sim := simOf parent`; the root
   handler of `Clock.now` reads the start of the simulation.
4. S4, the check: `ProgFrag.call` gets a 4th case `SimCall` (constant `Int` seed and
   workers, a closure of the fragment with no parameters, like `TimeoutCall` without
   `TmOk`); `simB`, `simB_sound`; mutations; yield (target 578); docs.

**Design of S2 (2026-12-22).** The field `simWorker` of a task record is 0 in each state
that a run reaches: the first task has 0, a spawned task takes the value of its parent,
`enqueue` writes `simWorker % n` (0 again), `sim.run` saves the value in its mark
(`outer = 0`) and writes 0, and the end of the mark writes `outer` back. So the writes of
`sim.run` and of the end of its mark change no task record, and the steps keep `Steady`
(but the call adds a record to `sims`). The invariant: `TaskOkN` gets `t.simWorker = 0`,
`RecEq` keeps `simWorker`, and the mark cases (`Chain`, `MarkList`, `MarkU`) have
`outer = 0` and `si < sims.size`. The step lemmas get `t.simWorker = 0` for the record of
the running task from `task_step`. Parts: S2a the field in `TaskOkN` and `RecEq`; S2b the
mark cases and `chain_keep` (`sims.size` does not get smaller); S2c the call
(`Sim.lean`, outcome `SimAdd`, the scheduler takes it like `TimerAdd`); S2d the end of
the mark by a return and by an unwinding.

**As built (stage S, 2026-12-22).**
- S1: `qAll` holds the entries of the global queues and of the queues of each
  simulation (`simQ`); `SchedN.sims` is `SimsOk`; `pick_safe` has the simulation case.
  `enqState`, `run_enqueueS` and `enqS_qAll` are the general `enqueue`; `enqG` is the old
  global case.
- S2: `TaskOkN` has `t.simWorker = 0`. `Chain` has the case `.sim si 0 :: .code g` (`g`
  waits at a call of `sim.run`, `si < sims.size`), `MarkList` has the `sim` case, and
  `chain_keep` takes `sims.size ≤` (the tactic `sims_le`). `Sim.lean` has the call:
  `call_step_sim`, `stack_sim_call`, `sim_step` (outcome `SimAdd`, which the scheduler takes
  like `TimerAdd`: `SimsGrow`, `SimAdd.vstep`). `deliver_sim` is the return through the
  mark.
- S3: the key of `enqueue` (`enqKey`) is the simulation of the nearest `sim` mark of the
  stack, else the simulation of the record. Each `sim` mark of a stack names a simulation
  (`SimBD`, `simIn_lt`), and each record names no simulation or one of the first
  `sims.size` (`TaskOkN env tys B n t` has `SimTo n t.sim`). A preempt, a wake by a timer
  and the wakes at the end of a task use `enqState` (`SimLt`, `WakeOk`, `NoBlocked`). A
  `spawn` gives the new record the simulation of the parent (`pSim`, `run_simOf`); the
  new task goes into the queue of that simulation (`spawn_key`, `spawnState_fr`).
  `Clock.now` in a simulation needed no change: `safe_rootOp_root` takes any result of
  `simOf`.
- S4: `ProgFrag.call` has a 4th case `SimCall`; `simB` and `simB_sound`; `stack_step0`
  takes `¬ AtSimC` (`task_step` takes the call first). The first-cut facts
  `Waits.notSim` and the `ProgFrag` part of `chain_noSim` are gone. Mutations `mvd`
  (no bound on `t.sim`), `mve`, `mvf` (a `Bool` seed or number of workers), `mvg` (`simB`
  with no check of the closures), `mvh` (the world of one task with `sim.run`); `m10o`
  updated. Yield: 578 bodies in the program fragment (213 with a call), was 562.
- Not yet: an unwinding through a `sim` mark (`Abortable` keeps `NoSimTerm`, so a body
  that can abort does not call `sim.run`).

**Machine change (late timeout at a resume, 2026-12-22).** Track P found a hole: at a
`resume` the interpreter timed out an expired block anywhere in the live stack, also a
block below a local handler whose clause only resumes. Its unwinding aborted a linear value
that the checker spares (`spared_at`). Now a resume times out only a block that it puts
back (ADR 0010; interpreter `late_timeout_from`). The Lean machine has the same change:
`resume` calls `lateTimeoutFrom back`, where `back` is the number of frames before the
resume. It searches only the top frames. `checkInterrupt` and the end of an unwinding keep
`lateTimeout`. `LateFire` lost the conjunct "no expired mark below the fired mark", because
a mark below the resumed frames can now be expired. No proof used that conjunct.
`safe_lateTimeoutFromF` is the safety lemma of the resume. `diff-run` cannot run the
program of the hole (`timeout_local_resume.wf`), because it uses the native `advance`.

**Machine change (a resume is no check, 2026-12-28).** The hole hunt found a second hole:
a resume that put back an expired block timed it out before the block got the value of
the operation, so a linear value with no `on abort` in that value was lost
(`h03_twin_s01d_late_linear_bad.wf`, issue #78). The new rule (ADR 0010): a resume is no
check. The block gets the value, and the deadline holds at the next check of the task, as
for a deadline that passes while the task runs. The Lean machine loses `lateTimeoutFrom`:
`resume` ends with `deliver`. Its proofs get shorter (`run_resume_fresh`,
`run_resume_multi`, `run_resume_again` and `deliver_parked` end at `deliver`;
`safe_lateTimeoutFromF` is gone). The post-conditions keep their `LateFire` case, which no
resume makes now.

### 4.5 Keeping the two models in step

| Tie | How | When it fails |
| --- | --- | --- |
| Lean machine vs interpreter | the differential test on the corpus, in CI | a change of `weft-interp` or `docs/ir.md` 8 |
| Lean spec vs `spec/weft.dl` | generated, CI regenerates | a rule change (ADR 0002 gets item 10) |
| Lean evaluator vs `weft-check` | the three checkers on the corpus facts | a checker bug or a generator bug |
| `FactsOf` vs the fact generator | the decision procedure on the facts of the corpus | a factgen change that leaves the templates |
| Lean models vs Verus models | `MODELS.md`, the simulation proofs, and the Verus vacuity examples exported as JSON and run on both | a change of a Verus model |
| IR syntax | `weft ir --json` and a JSON schema test in Rust and in Lean | a change of `docs/ir.md` 3 |

### 4.4v Stage F3: parallel chains (ADR 0029, 2026-12-28)

A chain `v.par_iter().map(f).collect()` is a `Fork` whose `SpawnDecl`s have a `Fan`
(`docs/ir.md` 5.29). The checker sees a `fork` of two branches over a split of the source.
The machine runs one task for each item.

**F3a, the machine.** The Lean machine now runs a chain as the interpreter does
(`Machine.lean`): the natives `Vec.par_iter`, `Vec.par_chunks`, `Vec.par_range`,
`Vec.par_any`, `Vec.par_item` and `Vec.append`; a `Fork` with a `Fan` takes the closure of
the last branch and starts one task for each item (`fanItems`, `copyClosure`, `setCapture`,
`startFork`). The scope record of the `fork` holds the join (`ScopeRec.fan`, `FanWait`):
`Unit` gives a pair of units, `List` joins the lists of the tasks in the order of the
items, and `Tree` runs the levels of a `reduce` (`treeLevel`). Two new interpreter
programs run chains from `main`, so that the differential test runs them:
`parallel_runs.wf` (each join, `zip`, `enumerate`, ranges, chunks, a chain in a chain, a
`fail` in an item and in the function of `reduce`, tasks that sleep in `sim.run`) and
`parallel_fault.wf` (two sources with other numbers of items). `diff-run`: 242 of 242 the
same. The program fragment has no `fork`, so the safety proofs change only where they write
all fields of a scope record (`Wait.lean`).

**F3b, the claim.** `Weft/Sem/Fan.lean`. Item `i` is `itemRange lo hi size i`, and there are
`itemCount lo hi size` items; the machine uses these two functions. The proofs:

- the items are not empty, lie in `[lo, hi)`, are disjoint, and cover `[lo, hi)`
  (`itemRange_sub`, `itemRange_disjoint`, `itemRange_cover`);
- for items `i < k ≤ j`, the split point `lo + k * size` has item `i` on its low side and
  item `j` on its high side (`split_sides`, `split_between`);
- a race of the `n` tasks is a race of two of them (`ChainRace`). If no item of the low side
  conflicts with an item of the high side, in either order, for each split point
  (`SplitsOk`), then no two tasks race (`no_race_of_splits`). The facts of the `fork` do
  not read the split point, so they give `SplitsOk`;
- the same holds for each level of the tree of a `reduce` (`treePairs`, `no_race_tree`),
  and the tree ends (`treeNext_lt`).

The access function `acc` is a hypothesis: the accesses of a task depend only on its item
index. This is the second point of ADR 0029: each task runs a copy of the closure of the
last branch, and only its slice captures and its index change (`setCapture`). Mutations
mfn1-mfn3. A link of `acc` to the steps of the machine, and of `SplitsOk` to the facts of
the checker, needs a model of races in the machine, which it does not have yet.

### 4.4w Stage C1: a task keeps the buffers of the other tasks (2026-12-29)

The goal is to put the branch bodies of parallel chains in the fragment (stages C1 to C4).
A branch body reads or writes an item of a buffer that the parent task owns. Before C1 the
footprint of a step was each buffer of each cell (`IsCell`, which includes the frames of
the other tasks), so after a step of any task the proof knew nothing about a buffer of the
parent.

As built:

- `IsCellS` (`Bufs.lean`) is a cell of the stack or of a continuation of the running
  task. The footprint `O` of a step is now the buffers of the cells of `IsCellS`.
- `OthersKept` (`Stack.lean`) has a fourth conjunct: each buffer of a cell of another task
  keeps its value. `TaskBuf` names these buffers. `notTaskBuf_of_own` shows from `Others`
  and `OwnInv.disj` that such a buffer is not in the footprint, and
  `othersKept_of_footP` takes the new facts `hOB` and `holdB`.
- The steps that free cells without `Foot` (the `Return` of a frame, the `Return` through
  a clause mark, `Dead` and the pop in an unwinding, the drop of a template) show the fact
  directly: a buffer of another task is not a cell, and it is not a buffer of a freed cell
  (`OwnInv.out`, `OwnInv.disj`). `RestKeep` and `dead_U` (`UnwindInv.lean`) carry it, and
  `keep_endState_otB` is the fact for the pop of the own cells of a frame.

No body comes into the fragment (1159 and 909 on 193 programs): C2 uses the fact. Mutations
mc1a-mc1d.

### 4.4x Stage VL: a `Vec` literal of scalar elements (2026-12-29)

A `Vec` literal `l = [o1, ..., on]` stopped 53 bodies of the chain programs and other
bodies of the corpus. Before VL the machine gave the new `Vec` no tag, and the invariant of
a `Vec` local asks for the tag of its element shape.

As built:

- The machine (`evalRvalue`, `litTag` in `Machine.lean`) gives the new `Vec` and its buffer
  the shape of the first element as a ghost tag, if that element is a scalar (an integer, a
  bool, the unit, a string or a duration). No step reads the tag. `cargo xtask diff-run`
  shows the same output as the Rust interpreter (248 of 248).
- `vecLitOk` (`VecLit.lean`) accepts a literal with at least one element for a whole `Vec`
  local with elements of a scalar shape `e`, where each operand has shape `e`.
- `vec_lit_step` reads the operands (`mapM_own`), puts them in a new buffer, and stores
  the `Vec` in the cell of `l` after the drop of its old value (`store_vec_inv`).
  `inv_alloc` and `foot_alloc` moved to `VecLit.lean`.

Yield: +44 bodies in the scalar fragment and +7 in the program fragment on the 193 programs
of the C1 survey (1203 and 916). On the corpus of `cargo xtask ir-corpus` (195 programs):
1231 and 926. A trial that accepts each `Vec` literal gives only one body more. Mutations
mvl1-mvl3.

### 4.4y Stage PA: the first value of a `reduce` (2026-12-29)

A `reduce` of a parallel chain takes its first value with the native `Vec.par_any(move r)`
(ADR 0029). The machine takes the first element out of the buffer of the `Vec`, and an empty
`Vec` gives a fault. After VL this call stopped 34 bodies of the program fragment.

As built:

- `anyB` and `AnyOk`: the receiver `r` is a reference to a `Vec` with elements of shape `e`,
  with the conditions of `Vec.clear` (stage E3), and the destination is a whole local of
  shape `e`.
- `any_step` (`Push.lean`): the move of the receiver, then `run_native_any` (the first
  element goes to the destination, the rest stays in the buffer, `inv_bufSet`) or
  `run_native_any_nil` (a fault). `AnyCall` is the last case of `NativeCall`.

No change to the machine. Yield: +34 bodies in the program fragment on the 193 programs of
the C1 survey (950). On the corpus of `cargo xtask ir-corpus` (195 programs): 1231 and 960
(343 with a call). Mutations mpa1-mpa3.

### 4.4z Stage FK: a `fork` with branches that give units (2026-12-30)

The program fragment now has the `Fork` terminator with no `Fan`. Each branch is a `move`
of a whole function local with a closure of no parameters. The task starts one task for
each branch, waits at the fork mark, and gets the tuple of the results.

Decision: stage FK accepts only a `fork` whose branches give the unit (`forkB`: each part
of the tuple shape of the destination is the unit). A branch that gives a value needs an
invariant on the results of the other tasks at the fork mark. That is stage FK-v.

As built:

- The checker: `forkB` and `forkB_sound` (`ProgCheck.lean`), `forkFrag` and
  `forkFrag_sound` (`Block.lean`). The bodies of the branches are inner roots.
- The start (`ForkStep.lean`): `fork_step`. The new tasks are children of the scope of the
  fork (`ForkKids`), and the task waits at the mark with `ForkTop` (`ForkInv.lean`).
- `ForkTop` and `NoFresh` are the 8th case of `StackInv`. A task that is not the running
  task can be ready or blocked on the scope at its fork mark (cases 8 and 9 of `TaskSt`).
- The wait (`ForkWait.lean`): `fork_wait_step`. A task that is not done makes the task
  block on the scope, or a cancel aborts the task (`fork_abort`), or an interrupt fires
  (`fork_late`).
- The end (`RunQ.lean`): `fork_done_step`. A failure of the scope that the task did not
  see starts the unwinding of `fail` after the results go (`fork_fail_mid`). Else the loop
  over the results gives a unit for each task (`run_forkStep_ok`, `run_forkVals`), and
  the tuple goes to the frame below the mark (`deliver_fork` in `Stack.lean`,
  `othersStep_forkDeliv`).

No change to the machine. Yield: +1 body in the program fragment and +6 in the scalar
fragment on the 193 programs of the C1 survey (951 and 1209). On the corpus of `cargo xtask ir-corpus` (195 programs): 1237 and 961 (343 with a call). A trial that accepts each
`fork` without a `Fan` gives +5 more bodies (stage FK-v). Mutations mfk1-mfk3.

### Stage C2, part 1: the cells of a parent at its fork mark (2026-12-30)

A child of a `fork` reads its item through a reference into a buffer of its parent. The
reference stays valid only while the parent cannot go past its fork mark. Part 1 proves
this fact. It does not add a form to the fragment.

As built:

- `ForkTopP t sid fs` (`Inv.lean`): the stack `fs` of a parent waits at the fork mark of
  scope `sid`, and `t` is a task of the fork. It has two shapes only: the mark on top, or
  an unwinding with the mark first, no abort value, before its first pass and with no
  list of children. A parent with a child that is not done only waits, and an interrupt
  gives the second shape.
- `ForkHeld s b`: cell `b` is a cell of such a parent of the running task. It also says
  that the running task is a child of the scope of the fork (`sc.children`). `ScopesKeep`
  does not keep the children, so `ScopesGrow` (the owner stays, the children only grow)
  keeps this fact.
- `OthersHoldB`: a step keeps each `ForkHeld` cell and its buffers (`Keeps`, `BufKeep`).
  `inv_keepTG` and `stackInv0_keep` take it.
- The switch rules: `ParKeep` and `ParKeepAll` (`Switch.lean`) say that a step of a parent
  at its fork mark keeps that shape, its cells and the heap below its size, while the
  child is not done. `othersHoldB_sw` gives `OthersHoldB` to the view of each task that
  does not run. `taskInv_step` and `run_after_step` take `ParKeepAll`. The proofs come
  from `parKeepAll_of_code` (a stack with a code frame on top),
  `parKeepAll_of_not` with `noForkTopP_of`, `parKeepAll_aborted`, `parKeepAll_intFire` and
  `parKeepAll_of_tsDone` (at the end of a fork, each task of the fork is done).
- The program rule of stage EL (`ProgFrag.eref`: no `spawn` or no element reference
  local) is gone. `RunBase` has no `eref` field.

No change to the machine. Yield: unchanged (951 and 1209 on the 193 programs of the C1
survey). Part 2 lets item references go to calls. Mutations mc2a-mc2c.

### Stage C2, part 2: item references in the bodies of a parallel chain (2026-12-31)

The body of an item of a chain gets a slice of the buffer of its parent through its
environment, calls `Slice.par_item` on it, and gives the item reference to a step
closure that reads it. Part 2 puts these bodies in the fragment.

As built:

- `irefL` (`Targets.lean`): a local that can hold an item reference. It is the result
  local of a call of a function item, or a parameter, and the body does not write
  through it or reborrow it. `ERefAt` accepts such a local, and `ELocI` says that the
  cell of its reference is a cell of a parent at its fork mark (`ForkHeld`), not a cell of
  the frame.
- `srefOf` and `SRefsAt` (`FrameInv.srefs`): a local that holds a reference to a
  capture cell with a slice of a buffer of such a parent cell (`SliceC`). `EnvF.sref` is a
  slice field of a closure environment; a read `&(*env.j)` of it gives a slice reference
  local (`SRefStmt.lean`: `env_sref_rv_step`, `env_sref_assign_step`).
- The facts of a slice live in each frame (`FieldVal .sref`), so the keep lemmas of a
  waiting frame take `OthersHoldB` (`views_keep`, `waits_keepP`, `dropT_keep`,
  `inv_keepB`).
- A call `Slice.par_item(move t)` of a slice reference local `t` gives an item reference
  to an `irefL` local (`ItemCall.lean`: `run_native_item`, `item_step`; `ItemCall` in
  `NativeCall`, `itemB`).
- A frame can wait at a call of a closure while it holds an item reference
  (`erefFreeL`: only element references that are not item references count).
- A copy of an `irefL` local can be an argument for a parameter that is `irefL` in the
  callee (the 8th case of `ArgsTyped`, `IRefArg` in `ArgV`). No later argument moves the
  local (`ArgsTyped.has`), so the facts of the reference come from the frame invariant
  after the last argument. The new frame gets an `ERefAt` for the parameter
  (`entry_inv`).

No change to the machine. Yield: 951 to 973 in the program fragment, 1209 to 1247 in the
scalar fragment (on the 193 programs of the C1 survey). The bodies that write through an
item reference wait for stage C4. Mutations mc2d-mc2i.

### Stage AP: `Vec.append` (2026-12-31)

A `reduce` of a parallel chain that joins lists calls `a.append(b)`: a receiver of a `Vec`
and a move of a whole `Vec` local. After the survey that followed C2, this was the best
next step: a trial of C4 (writes through item references) gave only 4 bodies, and it needs
facts about writes of other tasks.

As built (`Append.lean`):

- `run_native_append`: the buffer of the moved `Vec` gets an empty list, and the buffer of
  the receiver gets the elements of both lists.
- `append_step`: the moves of the receiver and of the `Vec`, then the two stores. After the
  move, no cell owns the buffer of the moved `Vec` (`inv_storeFree`). The check asks that
  no live reference can point to the moved `Vec` (`freeOf`), so the receiver points to
  another cell (`vref_target_ne`) and the two buffers are different.
- `AppendCall` is the last case of `NativeCall`; `appendB` is its check.

No change to the machine. Yield: 973 to 983 in the program fragment (on the 193 programs of
the C1 survey); 984 to 994 in `ir-corpus` (200 programs). Mutations mvap1-mvap3.

## 5. Stages

Each stage is one or more PRs with the rules of `CLAUDE.md`: TDD, the gates, ASD-STE100.
For Lean: no `sorry`, `admit`, new `axiom`, or `native_decide` in a proof; the axiom check
passes; each theorem has vacuity guards and mutation rows.

| Id | Title | Work | Exit | Size |
| --- | --- | --- | --- | --- |
| M0 | Lake project and CI | `proofs/lean`, pinned toolchain, CI job with cache, `axioms.sh` (`#print axioms` on each main theorem), mutation `run.sh`. `verify-all.sh` runs `lake build`. | CI green; a mutation row that adds `sorry` fails the check | 1 PR |
| M1 | IR in Lean | `weft ir --json` (Rust, with tests); `Weft/IR/Syntax.lean`, the JSON reader, `Wf.lean`: V1 to V7, V10 and V17 with a check and a proof for each. The other rules (V8, V9, V11 to V16, V18 to V21) come with the stage whose proof needs them. | each corpus IR reads in Lean with no loss and keeps the rules; a change that breaks a rule is rejected | 2 PRs |
| M2 | The machine | `Weft/Sem`: values, heap with stamps, frames, cleanup chains and the unwinder, handlers and continuations, the scheduler with a seed; `Ub.lean` with the predicates of section 3. The differential runner. | the differential test passes on the corpus that `weft run`/`weft test` runs; each UB predicate has a program that reaches it | 3 to 4 PRs (sequential, effects, tasks) |
| M3 | The generated spec and the evaluator | `spec2lean`; `Gen.lean`; `Datalog.lean` with the proof that the evaluator computes the stratified model. Item 10 in the rule-change list of `CLAUDE.md` and ADR 0002. | CI regenerates with no difference; the three checkers agree on the corpus facts | 1 PR (done) |
| M4 | `FactsOf` and `typed` | the templates of `docs/ir.md` 6 as a relation with a decision procedure; the value typing. | each corpus program that `weft check` accepts meets both; a dropped fact on each program is found | 2 to 3 PRs |
| M5 | Sequential safety, no references | values, aggregates, `match`, calls of items, cells, init: progress and preservation; `ub_type` and `ub_uninit` excluded. | theorem for the fragment; vacuity guards; mutation rows | 2 PRs |
| M6 | References and groups | places, projections, groups, invalidation (rule 3), joins, the reference typing of the heap; `ub_dangling` excluded. Simulation to B1, B1m and B3 (`Weft/Models`). | theorem for the fragment with references; simulations proved | 3 to 4 PRs |
| M7 | Closures and function values | captures (`ByRef`, `ByMove`, `Kept`), environments, dispatch (V20), calls of values; B2. | the M6 theorem with closures | 2 PRs |
| M8 | Linear values and the unwinder | `Consume`, `on abort`, cleanup chains, `UnwindValue`, the order of the unwinder; `ub_linear` (E3) excluded. | theorem with linear values | 2 PRs |
| M9 | Effects and handlers | capabilities, `Handle`, `Perform`, `Resume`, `once`/`multi`/`fail`, `multi` copies of frames that hold references, cancel; `ub_unhandled` and `ub_kont` excluded. Simulation to the effects model; E1 to E5 as corollaries. | theorem with effects; simulation proved | 3 to 4 PRs |
| M10 | Tasks | `Scope`, `Spawn`, `Join`, `Detach`, `Fork`, `sim.run`, `with_timeout`, the scheduler; `ub_race` and `ub_deadlock` excluded (the scheduler always has a task to run, a timer, or a wait for outside input). Simulation to B4+. Decision point: if the syntactic proof of separation is too large, ask Mark about a semantic (logical relation) proof for this part. | theorem with tasks | 3 PRs |
| M11 | The rest of the language | `Rc`, `Box`, `Weak`, `!Move` values, generics at their instances, iterators, `Bounds`; `ub_rc` and `ub_immovable` excluded. | theorem for all IR forms | 2 to 3 PRs |
| M12 | M-SAFE | the composed theorem of section 3; `proofs/lean/README.md`, `README.md` (gate 1a), ADR 0018 accepted. | `#print axioms` clean; the gap list of the README updated | 1 PR |

Total: 13 stages, about 28 to 36 PRs, and (from the size of the Verus models) about
15 000 to 25 000 lines of Lean.

```mermaid
flowchart LR
    M0 --> M1 --> M2
    M1 --> M3 --> M4
    M2 --> M5
    M4 --> M5 --> M6 --> M7 --> M8 --> M9 --> M10 --> M11 --> M12
    M6 -. "simulations" .-> VB["Verus B models"]
    M9 -. "simulation" .-> VE["Verus effects model"]
```

M2 and M3/M4 can run in parallel. From M5 on, each stage extends the invariant of the
one before, so they are in order. Inside a stage, the simulations and the vacuity
examples can run next to the main proof.

## 6. Effort and risk

The estimate uses the pace of Track P (about 30 merged PRs from 2026-12-04 to
2026-12-05, with up to 20 workers). Lean metatheory is slower per line than Verus glue,
and the stages after M5 are in order, so parallel work helps less.

| Part | Estimate | Risk |
| --- | --- | --- |
| M0 to M4 (tools, semantics, spec, facts) | 1 to 2 weeks | low: mostly engineering; the differential test will find interpreter edge cases that need a decision |
| M5 to M8 (sequential, references, closures, linear) | 2 to 3 weeks | medium: the B models give the proof shape |
| M9 (effects) | 1 to 2 weeks | high: `multi` copies of frames that hold borrows and linear values are where review rounds found most bugs; the proof can find real holes |
| M10 (tasks) | 1 to 2 weeks | high: the possible switch to a semantic proof |
| M11 and M12 | 1 week | medium |

Total: about 6 to 10 weeks of calendar time. This is an estimate with no precedent in
this repository. We will check it at the end of M5 and correct it.

Expected yield: M2 and M4 will find disagreements between the interpreter, the facts and
the spec before any proof runs. M6 to M11 can find soundness holes that the Verus models
cannot show because each model sees only one part. Each hole becomes a GitHub issue with
a repro program, as in Track P.

## 7. Where it slots in the roadmap

```mermaid
flowchart LR
    R["Phase R (done 2026-12-04)"] --> P["Track P: implementation links (now)"]
    P --> M["Track M: language soundness (Lean)"]
    P --> N["Phase 2: native compiler"]
    M -. "reference semantics for compiler differential tests" .-> N
    N --> G["Phase 3: GC tier"]
    M --> E["Later: M-ELAB (lowering), Rust interop boundary"]
    P --> V["Track V: verification for users (proposed, ADR 0021)"]
    M --> V
    V -. "contract design before the IR is fixed" .-> N
```

- M0 to M2 start now, next to Track P (Mark, 2026-12-05). They touch no Rust code
  except `weft ir --json`. M3 and later go on next to Track P too (2026-12-06: Mark's
  standing rule to keep going when work finishes). A stage of Track M that needs a link
  of Track P that is still open states it as a hypothesis and names the gap.
- Phase 2 does not wait for Track M. When both run, the Lean machine is a second
  reference for the compiler tests.
- **M-ELAB (later).** The lowering from the typed tree to the IR. Two options: a proof
  over a Lean model of the THIR, or translation validation per program (a Lean check that
  the IR of a program is a lowering of its THIR). We choose when M12 is done.
- **Rust interop (later).** The `rust!{...}` blocks of the future ideas list need a
  boundary contract. M-SAFE gives the statement that the contract must keep.

## 8. Decisions of Mark (2026-12-05)

1. M0 to M2 start now, next to Track P.
2. A deadlock is UB. Weft must prevent deadlocks (section 3, stage M10).
3. Mathlib is allowed.
