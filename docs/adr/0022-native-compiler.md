# ADR 0022: The native compiler (Phase 2)

Status: proposed. Date: 2026-12-22. Plan: `docs/plan/native-compiler.md`.

This is a design only. No stage starts before gate 1a of Phase 1 passes. The section
"Decided by Mark" lists his choices of 2026-12-22.

## Context

Phase 2 ends when a real HTTP service and its simulation tests run on `std.rt`
(`docs/design.md`). These points are settled already:

- The core IR is the input. It has frames, explicit drops, cleanup paths and capability
  passing (`docs/ir.md` 11).
- Handlers are lexical. Continuations are one-shot by default (ADR 0005).
- A task has its own stack in virtual memory. Shallow tasks can become stackless later.
  Stacks do not move, because references point into them (`docs/design.md`).
- The interpreter and the Lean machine give the meaning of a program (ADR 0010, ADR
  0018).

So the open questions are how handlers compile, how the memory of a value looks, and how
we know that the compiled program does what the proofs talk about.

### What we measured

We read the IR of 311 programs (`tests/programs`, the interpreter programs,
`examples`). The checker accepts 80 of them. The accepted programs have 109 handler
clauses:

| Shape of the clause | `once` | `multi` |
| --- | --- | --- |
| never resumes (it aborts) | 65 | 0 |
| resumes once, as its last action | 30 | 2 |
| does more after `resume`, or a closure or an inner body resumes | 1 | 11 |

In the rejected programs, 637 of 761 `once` clauses have one of the first two shapes. The
count reads the shape of the control flow only, not each condition of section 2. The
corpus tests rules, so it is not a sample of real programs. It does show that a compiler
should make the first two shapes cheap.

We also ran small programs on the checker and the interpreter. Each one is accepted, and
each one breaks a simple way to compile Weft:

| # | Program | Result today | What it means for the compiler |
| --- | --- | --- | --- |
| T1 | `apply(f)` installs a handler of `Ask` and calls `f`. `f` is the item `item`. | The handler of `apply` serves `item`. For the closure `\|\| item()`, the handler outside `apply` serves it. | An item that is used as a value takes the handlers of the place that calls it. |
| T2 | `apply(f)` only calls `f`, and its row does not name `Ask`. | The handler of the caller serves `item`. | `apply` must pass on handlers that its row does not show. |
| T3 | A clause ends with `resume(&v[0])`, and `v` is a local of the clause. | The body reads `v[0]`. | A `resume` in last position is not always a plain return. |
| T4 | A clause sleeps past the deadline of a `with_timeout` in the handled body. | The clause finishes. The block times out at the `resume`. | A clause that runs on top of the body must hold back the interrupts of the body. |
| T5 | A `multi` clause resumes twice. The body has a `Vec` and a reference into it. | Each run changes its own copy, and the reference points into that copy. | A copy of a frame must also correct its references. |
| T6 | A closure `f` gives `f` a new value while it runs. | The run finishes with the old closure. | A call must keep the environment of the closure alive. |
| T7 | A closure that counts is copied with `let g = f`. | `f` and `g` share the counter. | Closures are plain data, but they own shared cells. |
| T8 | A `u64` over 2^63 - 1. | The run stops with an overflow. | The interpreter does not have the full `u64`. The compiler must not copy this. |
| T9 | `rec<T>` calls `rec<Option<T>>`. | It runs. | One copy of the code for each type never ends. |
| T10 | One of two tasks reads past the end of a `Vec`. | The whole program stops. | Mark keeps this for now. |

## Decision

### 1. The shape of the compiler

```mermaid
flowchart LR
    SRC["source"] --> IR["core IR"]
    IR --> CHK["checker"]
    CHK -- "accepted" --> LOW["lowering"]
    IR --> LOW
    LOW --> LIR["LIR"]
    LIR --> BE["LLVM"]
    BE --> OBJ["object file"]
    RT["weft-rt"] --> LINK["linker"]
    OBJ --> LINK
    LINK --> EXE["program"]
    IR -.-> V["validator (Lean)"]
    LIR -.-> V
    IR -.-> INT["interpreter, Lean machine"]
    EXE -. "same output?" .-> INT
```

- **LIR** is a new, small IR. All that is special to Weft ends there. It has concrete
  types with a size and a layout, plain calls and branches, and calls of the runtime. It
  has no handler, no continuation and no implicit drop.
- The compiler lowers the IR **as the builder makes it**. It does not lower the copies
  that the fact generator adds for the checker. That the copies do not change a run is
  tested today (`run_main_copied`), and it is an assumption of this design.
- `weft build` refuses a program that the checker refuses. There is no `--unchecked`: the
  compiled code leaves out checks that only accepted programs can do without.
- Three crates: `weft-lir` (the types, the lowering, a verifier), `weft-codegen` (LIR to
  an object file) and `weft-rt` (the runtime).

### 2. Handlers

**Most clauses are a call.** A clause is *in place* if each path through it does one of
these:

- It never resumes. The clause runs, gives its value to the `handle`, and the handled
  body unwinds.
- It resumes once as its last action. The `resume` is then a return to the `perform`.

For the second case, the compiler also needs all of these. Else the clause is general:

- The `Resume` is in the clause body itself, not in a closure or an inner body.
- After it, only plain data ends, and the value of the `resume` is the value of the
  clause.
- The cleanup chain of the `Resume` runs no `on abort`.
- The argument holds no reference into the frame of the clause (T3).

An in-place clause is a function. The `perform` calls it on top of the current stack.
There is no search, no allocation and no stack switch. If the compiler knows the handler
at the `perform`, it can inline the clause.

While an in-place clause runs, the frames between the `handle` and the `perform` count as
suspended. A deadline or a failure for one of these frames waits until the clause returns
(T4, ADR 0010).

**The other `once` clauses use a second stack.** The compiler sees at the `handle` that a
clause is general, because the clauses are written there. Then the handled body runs on
a stack of its own. A `perform` switches to the stack of the `handle` and runs the clause
there. `resume` switches back. The continuation is a pointer to the parked stack. The
checker proves that it is used once (E2), so a run needs no flag for this. This is the
method of [Lexa](https://cs.uwaterloo.ca/~yizhou/papers/lexa-oopsla2024.pdf), which
handles the in-place shapes the same way.

**`multi` clauses need frames that can be copied.** A raw stack cannot be copied: its
references point into the old copy (T5), and the back end puts pointers in places that we
do not know. So code that can be suspended by a `multi` operation gets a second
version, where each frame is a struct with one field for each IR local. A copy walks the
fields by type, copies each `Vec` and `Box`, shares each `Rc`, and corrects each reference
into something that it copied. We need this same form for stackless tasks and for
WebAssembly. So it is one stage, and it comes late. Until then, `weft build` reports a
`multi` handler as not supported and names it.

[Effekt](https://pl.cs.uni-tuebingen.de/publications/muhcu2025multiple.pdf) solves this
with references of the form (stack, offset). Weft references also point into heap
buffers and go to foreign code, so they stay plain pointers.

### 3. How a `perform` finds its handler

T1 and T2 show that a row does not name each handler that a call needs. So each function
that can perform, call a function value or start a task gets one hidden argument: a
pointer to its **handler environment**.

- The environment is a linked list of the active handlers. A `handle` puts its own record
  in front. The record is on the stack, so this costs no allocation.
- A closure stores the environment of the place that makes it.
- An item that is used as a value stores none. It takes the environment of its caller.
- An empty environment means the runtime. A standard effect then goes straight to
  `std.rt`.

This is the rule of the interpreter and of the Lean machine, so it is the form that we
can prove. A second step then makes it fast: a function gets the handler of each effect in
its row as a direct argument, and it uses the list only for a call of an unknown function
value. The lookup is then one load for almost each `perform`.

[Zero-overhead handlers](https://cs.uwaterloo.ca/~yizhou/papers/zero-oopsla2025.pdf) pass
nothing and walk the stack at the `perform`. Their own numbers show programs that perform
often getting much slower. Weft performs often (each I/O is an effect), so we do not take
this.

### 4. Aborts and cancellation

The IR already has a cleanup edge at each terminator that can abort. We compile it as an
ordinary branch:

- A call that can abort gives back a status next to its value. The caller tests it and
  goes to the cleanup block of the IR.
- The analysis knows which bodies can abort. A call of a body that cannot has no test.
- To cancel a parked task or to drop a continuation, the runtime resumes it with the
  status "abort". It then unwinds itself.

So there is one mechanism for `fail`, for a handler that aborts, for a timeout and for a
cancel. It needs no unwind tables, it works in each back end, and its paths are the paths
that the checker and the proofs see. The cost is a test after some calls. Unwind tables
would move that cost to the abort path. We can add them later without a change of the
meaning.

### 5. Values in memory

| Weft | Native form |
| --- | --- |
| integers, `bool` | their real width. `u64` has its full range (T8). |
| struct, tuple | fields in place. The compiler can reorder them, but not in a type marked for foreign code. |
| enum | a tag and the payload in place |
| `&T`, slice | a pointer; a pointer and a length |
| `Vec`, `Box` | an owned heap buffer |
| `Rc`, `Weak` | a buffer with a count. The count is not atomic: `Rc` is `nonportable`, so the tasks that share it stay on one worker. |
| `String` | a pointer and a length, with an atomic count. Literals have no count. |
| closure | a code pointer and an environment. The environment is on the stack if the closure cannot leave the frame, else it is counted (T7). |

- `String` and closures are plain data in Weft, so the IR copies them freely. The
  lowering adds the count at each `Copy` and takes it away at each `Dead`. A call of a
  closure holds a count for the whole call (T6). Two closures that hold each other can
  leak, as two `Rc` can.
- Generic code is compiled once for each set of types. A program with no end of types (T9)
  gets an error with the chain of calls. This is a new error of `weft build`, not of
  `weft check`.
- Overflow, bounds and division by zero are always checked. A check goes away only if the
  compiler shows that it cannot fail. A `proved` contract (ADR 0021) does not count for
  this.

### 6. The runtime

- `weft-rt` is a Rust crate, linked as a static library. It has the stacks, the scheduler,
  timers, the poller (io_uring, kqueue, IOCP), the pool for `blocking` calls and the
  allocator interface.
- **It needs `unsafe`.** Switching stacks is not possible without it. The rule "no
  `unsafe`" stays for each other crate. In `weft-rt`, `unsafe` stays in small modules with
  a stated contract, and Miri and a stress test run on them where they can.
- Each task has a stack in virtual memory with a guard page. A stack overflow is a stop
  with a message, as a failed bounds check is. Stacks go back to a pool.
- The scheduler reads `stealable(T)` from the checker, as the interpreter does.
- Compiled loops test a flag at each back edge, so a long loop can be preempted.
- **The scheduler policy is one crate for the interpreter and the runtime.** In a
  simulation it counts back edges and performs, not machine steps. Then a seed gives the
  same schedule in the interpreter and in the compiled program, and we can compare them.
  Today the interpreter counts its own operations, so this must change first.

### 7. How the compiled program keeps what we proved

M-SAFE of Track M says: no run of an accepted IR program reaches UB. Its fragment still
grows. The compiler must not lose this. There are three links:

| Link | Statement | How we know |
| --- | --- | --- |
| IR to LIR | Each behavior of the LIR program is a behavior of the IR program. | Lean: see below |
| LIR to machine code | The machine code keeps the meaning of the LIR. | first: LLVM is trusted, and tested. The goal: a proof |
| the runtime | `weft-rt` does what the scheduler and the handlers of the Lean machine do. | first: the policy in Verus, the rest trusted, and tested. The goal: a proof |

**The goal is a proof down to the machine code** (Mark, 2026-12-22). We get there with a
code generator of our own that is proved in Lean. It is a large project, and LLVM comes
first. So the way has three steps, and each one is useful alone:

1. **The compiler ships with LLVM.** The first link is proved, as below. LLVM and most of
   the runtime are trusted.
2. **We check what LLVM made.** This is the recommended cover for the time in between. A
   checker compares the machine code of each function with its LIR.
   [The seL4 project](https://www.cl.cam.ac.uk/~mom22/pldi13.pdf) did this for a kernel
   compiled by an unmodified gcc: at `-O1`, 234 of 260 functions passed and none failed,
   and at `-O2`, 145 of 225. A function that does not pass is not wrong. It is reported as
   "LLVM trusted". This step starts as an experiment.
3. **Our own generator.** It reads the same LIR and writes simple code, with few
   optimizations. `weft build --proved` (a working name) uses it. The LLVM build stays the
   fast one. The generator can be written in Lean, or in Rust with a check of each output,
   as for the first link. Stage NV7 decides this.

The last step needs a model of the processor in Lean. The Sail project has an official
model of RISC-V that translates to Lean. For x86-64 there is only a model that others
wrote from the manual. [SafeJIT](https://arxiv.org/pdf/2611.28436) used both to prove in
Lean that the machine code of a small JavaScript engine never gets stuck. That took about
485 000 lines of Lean for 6 500 lines of C, and it proves safety only, not that the
output is right.

Even at the end, this stays trusted: the Lean kernel, the model of the processor, the
loader, the operating system, the hardware, and foreign code.

**The first link is checked for each program.** We do not prove the Rust code of the
lowering. The lowering writes its output and a map from LIR points to IR points. A
validator in Lean reads both and accepts or rejects. We prove one theorem about the
validator: if it accepts, the behavior is kept. So a bug in the lowering is a rejected
build, not a wrong program. This fits the pipeline that we have, because Lean already
reads `weft ir --json`. It also avoids the gap between a model and the real code.

All the Weft-specific work (sections 2 to 5) is in this link: in-place clauses, handler
environments, abort branches, drops and counts. This is why the LIR exists.

**What the theorem must say.** The machine of M-SAFE has no limit on memory or on
the stack. A real program can run out of both. So "out of memory" and "stack overflow"
become allowed stops, next to a failed `assert`.

**Tests carry the rest.** Each program of the corpus and of the generated sets
(`clause_values`, `ref_values`) that the checker accepts runs in the interpreter and as
native code. Output, exit code and the order of `on abort` must be equal. A test build of the
runtime fills freed memory with a pattern, never reuses it at once, and counts what is
left at the end. It finds a wrong drop that prints the right output.

### 8. The back end: LLVM

Mark decided this on 2026-12-22. Compiled code is fast from the first version. The price
is a large C++ dependency and slower builds.

- `weft-codegen` writes LLVM IR as text and runs `clang` on it. `clang` also calls the
  linker. So our crates link no C++ code and need no `unsafe`. The user installs LLVM, and
  `weft build` checks its version and says what is missing.
- A development build uses `-O0`, a release build `-O2`.
- LLVM has UB of its own, and Weft allows things that Rust forbids. So the output has
  these rules:
  - No `noalias` on a reference, unless its mode is `uniq`: Weft code can change a value
    through two references.
  - Arithmetic uses the operations that report an overflow. No `nsw`, `nuw` or
    `inbounds`, unless a check comes before it.
  - No `mustprogress`: an endless loop is a legal Weft program.
  - Compiled code gets thread-local data only through a call into `weft-rt` that LLVM
    cannot inline. A task can wake on another worker, and LLVM would keep the old address.
- The LIR stays between Weft and LLVM. The proof of the first link ends there, and our
  own generator starts there. So the LIR has nothing in it that only LLVM understands.

### 9. Foreign code

This keeps the Rust interop design possible (ADR 0023 is in work). It does not decide it.

- `extern fn` is a call with the C ABI. A type marked for foreign code has the C layout.
- The lowering can ask for the size, the alignment and the drop function of an opaque type
  before it lays out a Weft type that holds it.
- Foreign frames are never captured, copied or cut away. A Weft function that foreign code
  calls must have no effect that can suspend or abort across that frame. The checker must
  enforce this, so it needs a rule.
- A foreign call runs on a full stack: that of the task if the task has one, or that of a
  worker.
- `weft-rt` and other Rust code must be in one static library, because two would each
  bring their own `std`.

## Decided by Mark (2026-12-22)

1. **The back end:** LLVM from the start (section 8).
2. **The proof:** everything, down to the machine code. This and choice 1 pull against each
   other, because nobody has proved LLVM. We read them together as: LLVM is the first back
   end, and a proved generator of our own is the long-term goal (section 7).
3. **A failed check** (overflow, bad index) stops the whole program, with no cleanup, as
   today (T10). We decide again before the HTTP stage (N7), because one bad request
   would stop a server. The other option then is that a fault aborts its task and runs
   `on abort`. Each arithmetic operation could then abort, so W0602 would ask for
   `on abort` in many more places.

These follow from the design, and we do them unless Mark says no: `unsafe` in `weft-rt`
only; Linux x86-64 first, then Windows x86-64, then ARM.

## Options that we did not take

- **Cranelift first, LLVM later.** This was the recommendation. Cranelift is a set of Rust
  crates, so a user installs nothing more, and it compiles fast. Its code is slower: a 2020
  study found about a factor of two on some programs
  ([LWN](https://lwn.net/Articles/964735)). Mark chose LLVM from the start.
- **LLVM as a library.** The bindings would put C++ and `unsafe` into the compiler, and
  tie each build of `weft` to one LLVM. Text is slower to write and parse. We can change
  this later without a change of the LIR.
- **Compile to C or to Rust.** C needs a C compiler on each machine, and signed overflow
  and aliasing are UB there, so each operation needs care. Rust would reject our
  aliasing references or need raw pointers everywhere, and it compiles slowly.
- **Continuation-passing style for all code.** It makes `multi` simple. But each call
  pays, the back ends optimize it badly, and a debugger shows no stack.
- **WebAssembly first.** The [stack switching
  proposal](https://docs.wasmtime.dev/stability-wasm-proposals.html) is not finished.
  With stage N8 we do not need it.
- **A proof of the lowering in Verus.** The Lean machine is the reference for the
  composed language. A second copy of it in Verus would have to stay in step.

## Consequences

- The interpreter changes before the compiler starts: the full `u64`, and a scheduler that
  counts back edges. The Lean machine follows (T8 is in `intTyRange` and `checkInt`).
- A new IR form needs a lowering rule and a validator case. `weft build` refuses a
  form that it does not know, as W0708 does for the facts.
- A program can pass `weft check` and fail `weft build`: no end of types (T9), and `multi`
  handlers until stage N8.
- The trust base grows by LLVM, the linker, `weft-rt` and the operating system. Steps 2
  and 3 of section 7 take the first three away again.
- `weft-rt` stays small, because in the end each line of it needs a proof.
- ADR 0021 wants its contract design to end before the LIR is fixed, so that contracts
  can go through it or be removed on purpose.
