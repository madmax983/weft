# Phase 2: the native compiler

Status: proposed (ADR 0022). Date: 2026-12-22. No stage has started. Stage N1 waits for
gate 1a of Phase 1.

## 1. Stages

| Stage | Output | Done when | Needs |
| --- | --- | --- | --- |
| N0 | Changes of the interpreter and the Lean machine: the full `u64`; the scheduler policy in a crate of its own, with a quantum that counts back edges and performs | The corpus, the fact oracle and the Lean differential test are green | Mark accepts ADR 0022 |
| N1 | `weft-lir`: types with layouts, one copy of the code for each set of types, the drop code, a verifier, a printer, the JSON form | Each accepted corpus program with no handler and no task lowers and passes the verifier. T9 gives an error. | gate 1a, N0 |
| N2 | `weft-codegen` (LLVM IR as text, then `clang`) and `weft build`: scalars, structs, enums, `Vec`, `Box`, `Rc`, `String`, closures, checks, `print` | Each program of N1 gives the output and the exit code of the interpreter. No freed memory is read and nothing is left at the end. | N1 |
| N3 | Handler environments, in-place clauses, abort branches, `on abort` | The accepted `clause_values` programs with only in-place clauses agree. T1 to T3 agree. | N2 |
| N4 | `weft-rt`: stacks, one worker, tasks, scopes, `fork`, timers, cancel; general `once` clauses | The rest of the accepted `once` programs agree. T4 agrees. | N3, ADR 0025 settled |
| N5 | Many workers: stealing, pinned tasks, preemption, the pool for `blocking` calls | A stress test under a race detector is clean. A pinned task never moves. | N4 |
| N6 | `sim.run` in native code | Interpreter and native code give the same trace for the same seed | N4 |
| N7 | I/O: io_uring, then IOCP and kqueue; HTTP/1.1; the simulated network | **The Phase 2 gate:** an HTTP service runs, and its simulation tests pass | N5, N6 |
| N8 | Frames that can be copied: `multi` handlers, then stackless tasks | T5 agrees. The memory of a shallow parked task is measured before and after. | N4 |
| N9 | Speed: direct handler arguments, unique closures on the stack, fewer checks | `examples/ecs` against its Rust controls, with the numbers in the repository | N5 |

N7 also needs a new decision on failed checks (ADR 0022, "Decided by Mark", item 3).
It needs the final interface of the root handlers. ADR 0025 (proposed, PR 364) would change
`Clock`, add `Zones` and make `Duration` signed nanoseconds. It must be settled before N4
builds the timers.

ADR 0028 (proposed) asks N1 to put a vector type and a mask type into the LIR, with their layout.
Their CPU lowering comes after N2. A GPU target is not a part of this plan.

HTTP/2, HTTP/3, TLS, the SQL interface and the profiler come after the Phase 2 gate and get
a plan of their own.

## 2. The proof track

It runs next to the stages. A stage can merge before its proof. The README then says
which constructs the validator covers.

| Stage | Output | After |
| --- | --- | --- |
| NV0 | The LIR machine in Lean, as an executable definition, and a differential test against native code | N1 |
| NV1 | The validator for code with no handler: layouts, moves, drops, counts. Its theorem. | N2 |
| NV2 | Handler environments, in-place clauses and aborts. The main lemma: an in-place clause and a captured continuation give the same behavior. | N3 |
| NV3 | Stacks and tasks: a second stack is the frame list of the Lean machine | N4 |
| NV4 | The scheduler policy crate verified in Verus | N5 |
| NV5 | Frames that can be copied | N8 |
| NV6 | An experiment: compare the machine code that LLVM makes with the LIR, function by function. The report says which functions pass. | N2, NV1 |
| NV7 | The design of our own generator: its processor model, its language (Lean, or Rust with a check of each output), the first processor. An ADR. | NV1, NV6 |
| NV8 | The generator and its proof for code with no handler and no task | NV7 |
| NV9 | The generator and its proof for handlers, stacks and tasks, with the machine code of `weft-rt` | NV3, NV4, NV8 |

NV9 is the goal that Mark set: a proof down to the machine code. NV8 and NV9 are large, and
the compiler does not wait for them. NV6 tells us how much LLVM stays trusted until then.

Two things to settle in NV0:

- **The end-to-end claim has the size of the smaller proof.** M-SAFE covers a fragment of
  the IR that Track M still extends. The validator can cover more, but "no UB" follows
  only for programs in both.
- **Out of memory and stack overflow** become allowed stops of the LIR machine.

## 3. Tests

- **Traps first.** Each row T1 to T10 of the ADR becomes a program before the code that
  could break it.
- **Differential.** The compiler builds many programs into one binary, so the generated
  sets (about 25 000 and 53 000 programs) stay affordable. CI runs a fixed sample on each
  change and the full sets each night.
- **Forced general.** A test option compiles each in-place clause as a general one. The
  two must agree. This tests the conditions of section 2 of the ADR.
- **Test heap.** Freed memory is filled and kept for a while. The end of the program counts
  live buffers.
- **Mutants (ADR 0020).** Leave out a count, a drop, an abort test or one condition of an
  in-place clause. The validator or a test must find each one.

## 4. Risks

| Risk | What we do |
| --- | --- |
| The in-place conditions miss a case. Then a clause frees something that the body still reads. | The forced-general test, T3, and NV2 |
| A drop is lost or runs twice, with the right output | The test heap, and the count in the validator |
| Stack switching on Windows: the thread keeps stack limits of its own, and its stacks grow in another way | A prototype in N4, before the interface of the stacks is fixed |
| The worker of a task changes at a suspension, and compiled code keeps the old one | Compiled code never holds a pointer to a worker across a call that can suspend |
| LLVM uses a promise that Weft does not keep (aliasing, overflow, thread-local data) | The rules of section 8 of the ADR, a test for each one, and each differential test at `-O0` and `-O2` |
| LLVM is hard to install, above all on Windows, or its version changes the text form | `weft build` checks the version. CI tests each version that we support. |
| The proof down to the machine code takes years, or never ends | Each step of section 7 of the ADR is useful alone, and the report of a build says which links are proved |
| Builds are slow | Measure in N2. One object file for each module, and a cache. |
| The size of a program grows with one copy for each set of types | Measure in N1. Share the copies whose layouts are equal. |
| A stack for each task costs too much memory | Measure in N4. N8 has the answer. |
