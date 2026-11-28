# I94 design: the IR engine copies the capture cells of a closure at a `multi` resume

Stage: the engine fix of issue madmax983/weft#94. Main is 565a57e. Design only: no file of
the repository is changed. Work files: `/home/user/weft-work/i94/` (`p/` the probe drafts,
`t1-cand.tsv`, `t1-cand-run.tsv`, `t1-cand-inscope.list`, `t2-sample*.tsv` the scans).

## 1. The cause (two forms, one root)

`MakeClosureIr` (`crates/weft-interp/src/machine/exec.rs:772`) gives a closure value of the
IR engine a cell of its own for each capture that is not `Kept`:

- `CapHold::Ref` (a `ByRef` capture): a new `SlotKind::Local` cell that holds
  `Value::Ref(Place::root(cell of x))`.
- `CapHold::Copied` (a `Cap` capture, or a `Kont` capture of a `multi` continuation): a new
  `SlotKind::Local` cell that holds `Value::Cap(..)` or `Value::Cont(k)`.
- `CapHold::Moved` (a `ByMove` capture, a `Kont` capture of a `once` continuation): a new
  cell, also in `ClosureVal::owned`.

The AST engine has no such cells: a capture by reference is the cell of the variable
itself (`Op::MakeClosure`, `exec.rs:738`), so a closure that names `resume` holds the slot
of the `resume` parameter of the clause frame.

`copy_frames` (`machine/effects.rs:1216`) makes the cell map from: the slots, the
temporaries and `CodeFrame::owned` of each code frame of the continuation (and of each
nested continuation of a `Clause` mark), and `Heap::owned_cells` of their values and
operand stacks. `Heap::owned_cells` (`heap.rs:597`) follows only `Vec` and `Box`. So the
cells that a closure value holds are never in the map. Then:

- Form A (stale reference). `Heap::remap` (`heap.rs:572`) makes a new closure value only if
  one of `c.cells` is in the map. A closure with only cells of its own stays shared, and its
  `Ref` cell still points into the cell of the frame before the copy (the template). A copy
  reads the template, and a write through the capture changes the template: the next
  resume starts from a changed state.
- Form B (stale continuation record). The `Cont(k)` in a `Copied` cell is not in a cell of
  the map, so `remap_conts` (`effects.rs:1511`) never sees it. The copy of the clause frame
  has `Frame::Clause { cont: k' }` (the copy of the record), but its closure resumes `k`,
  the record of the template. Then the clause of the copy ends with `k'` not resumed:
  `deliver` (`effects.rs:349`) takes it as "returned with no resume" and unwinds the frames
  of `k'`. With the fact oracle, `resume` (`effects.rs:168`) faults with "fact oracle (kont
  region): a clause frame resumes a continuation that is not the continuation of its
  activation". This is the cause of R-ROW-K (and a part of R-SITE) of Z4.
- Form C (a frame that runs). A frame gets `caps = c.cells` at the call
  (`take_captures`, `exec.rs:1685`), and `Op::Handle` and `Op::Scope` give the cells of an
  environment view to the frames and the handler mark inside a closure body. `copy_list`
  maps `caps` and the clause cells with the map, but the cells of the closure are not in
  it. The closure value can be in no cell at all: `_0 = call with_timeout<()>(const 1000ms,
  move _3)` moves it into the native. So a fix that walks only values is not enough.

The issue text names form A (`e02`) and form B (`e01`). Form C is new in this design.

### Evidence (main binary, `run --unchecked --oracle --seed 1`, both engines)

| Program (`i94/p`) | Form | checker | `--engine=ast` | `--engine=ir` |
| --- | --- | --- | --- | --- |
| `e02_engine_ref_capture` (the issue) | A | in scope, 0 errors | `1 1` | `0 0` |
| `e01_engine_kont_record` | B | fallback (F16), 0 errors | `[1] [5] [5, 10]` | `[1] [1, 5] [1, 5, 10]` |
| `b2_timeout` (block of `with_timeout`) | C | in scope, 0 errors | `1 1` | `1 2` |
| `b2s_sim` (block of `sim.run`) | C | in scope, 0 errors | `1 1` | `1 2` |
| `b3_arg` (`apply(|| { c(); .. })`) | C | in scope, 0 errors | `1 1` | `1 2` |
| `b8_trailing` | A + C | in scope, 0 errors | `2 2` | `2 4` |
| `b4_nested` (a closure in a closure) | A | in scope, 0 errors | `1 1` | `0 0` |
| `b5_handle_in_closure` (environment view) | C | in scope, 0 errors | `2 2` | `2 4` |
| `b6_vec`, `b7_struct`, `m7_box` | A | in scope, 0 errors | `1 1` | `0 0` |
| `x3_loop` | A | in scope, 0 errors | `1 2 2 1 2 2` | `0 0 0 0 0 0` |
| `x4_rec` (recursive frames) | A | in scope, 0 errors | `3 3` | `0 0` |
| `m6_callee_frame` | A | in scope, 0 errors | `2 1` | `0 0` |
| `x1_escape_value` | A | W0301 | fault at 5:20 (moved) | `0`, then fault at 5:20 (dangling) |
| `x2_task` | A | W0503 and others | `2 1 2`, fault | `1 1 1`, the same fault |
| `m4_outer_shared` | A | W0301 | `2 3 [1, 1]` | `2 4 [1, 1]` |
| controls: `m1_bymove`, `m2_once_kont` | Moved | W0503 | fault "used after it was moved" | the same fault |
| controls: `m3_cap_capture` | Cap | 0 errors | `[3] [3]` | `[3] [3]` |
| controls: `m5_closure_before` (site variable) | A, outside | 0 errors | `1 2` | `1 2` |
| `fd2_v2`, `fd2_v3` (rows 86, 87) | B | fallback | `[0, 32, 32]`, `[0, 11, 11]` | the same output, wrong record inside |

The fact oracle of main passes on all the in-scope programs above
(`run --unchecked --fact-oracle --oracle`): it checks a wrong run and sees nothing.

`fd2_v2` prints the same on both engines, but the IR engine resumes the record of the
template and then drops the record of the copy as "not resumed". The output is equal only
because the body has no state.

## 2. Which engine is right

The AST engine.

- `docs/plan/core-ir-inputs/semantics.md` 8.4: "References, places, slices, iterators and
  closures that point into a copied cell point into the copy." 8.4 also says that each
  continuation of a `Clause` mark inside gets a new record.
- ADR 0005: "The locals of the body get a copy of their values at that node: the
  interpreter copies the frames of the continuation, and a reference into a copied local
  points into the copy."
- `docs/design.md` (Continuations): the resume copies the values of the handled body.
- The facts follow this model: the `Copy` node binds each local of the body again
  (`rebound_at`). A run that changes the template (`b2`: `1 2`) has no node in the facts.
- The comment of `copy_frames`: "each resume starts from the captured state", "each copy
  resumes or drops its own continuation". The IR engine breaks both.
- `docs/ir.md` 8.1 (I3) says only that the slots, temporaries and owned cells get new cells.
  The cells of a closure value were forgotten there: it is a gap of stage I2/I3, not a
  decision. `docs/ir.md` 8.3 has no run-time decision for it.

## 3. The fix

One new heap cell kind. A capture cell is a part of the closure value, so a copy of a
frame copies it, as it copies a `Vec` buffer.

1. `crates/weft-interp/src/heap.rs`
   - `SlotKind::Capture`: "a cell of a closure value of the IR engine for a `ByRef`, `Cap`
     or `Kont` capture that a call does not take. Nothing writes it after the closure is
     made."
   - `Heap::owned_cells`: for `Value::Closure(c)`, each cell of `c.cells` whose kind is
     `Capture` goes to `out` (and its value to the work list). Defensive: a `Value::Ref`
     or `Value::Loc` whose cell is a `Capture` cell goes to `out` too (the `Loc` that
     `Op::EnvCell` pushes lives only inside one instruction).
   - `Heap::is_capture(c)`.
   - `oracle_access`: `Capture` has the name "local", so no message text can change.
2. `crates/weft-interp/src/machine/exec.rs`, `Op::MakeClosureIr`: `CapHold::Ref` and
   `CapHold::Copied` allocate `SlotKind::Capture`. `CapHold::Moved` stays `Local`.
   `Op::MakeClosure` (the AST engine) does not change.
3. `crates/weft-interp/src/machine/effects.rs`, `copy_frames`: for each frame of `lists`
   (the frames and each nested continuation), add to `owned` the `Capture` cells of
   `cf.caps` (form C) and of the clause cells of each `Frame::Handle` mark. The rest of the
   function does not change: the new cell gets `remap_conts(heap.remap(v, &map), &kmap)`,
   so its reference points into the copy and its continuation is the record of the copy;
   `copy_list` already maps `caps`, the clause cells and (through `Heap::remap`) the cells
   of each closure value.

About 30 lines of code. No change in the IR, the builder, the analysis, the fact
generator, the checker, the verifier, the spec, or the verified code. No new W code. No
program changes its pipeline: R-ROW-K stays in `weft-sema` until Z4 Part C removes it.

### What stays the same on purpose

- `CapHold::Moved` cells (and the `owned` cells of the AST engine) stay shared between the
  copies, on both engines. semantics.md 8.4 states it ("The owned cells of a closure are not
  copied either"). W0503 rejects a `once` closure that is live across a `multi` operation
  (`m1`, `m2`, tier 1 `rev_b09_g_multi_bymove_ok`), and the second use faults on both
  engines. A copy of them is a change of both engines and is not needed for #94.
- A closure in an `Rc` object stays shared (ADR 0005: such an `Rc` is not `many`, W0503).
- A capture cell reached from the copied frames is always copied, also when its content
  does not change (a `Cap`, a reference to a site variable). The cell is never written, so
  the copy has the same meaning. I do not add a test "does the content change": one rule,
  no second classification that can be wrong.

### Rejected alternatives

- A list `held` in `ClosureVal` and a walk of the values only: it misses form C (`b2`,
  `b2s`, `b5`), where no cell holds the closure value.
- A field in `CodeFrame` and `HandleMark` for the cells of the closure: more state to keep
  equal in `Op::Handle`, `Op::Scope`, `take_captures`, `copy_list`, the HTTP frames.
- A `ByRef` capture that shares the cell of the variable (the AST form): it removes the
  reference that the oracle follows after the end of the variable (J5d, rule CAPTURE).

## 4. Why the fix is right

Claim: after the fix, for each structure of a copy that names a cell (a slot, `caps`, a
clause cell of a mark, `ClosureVal::cells`, a `Ref`), the IR engine and the AST engine
name cells with the same content.

- AST: `caps` and `cells` are variable cells; `m` maps a cell iff the copied frames own it.
- IR, `Kept`: the same cell as AST.
- IR, `ByRef`: `P` holds `Ref(x)`. If a copied structure reaches `P`, then `P` is in the
  map (collection covers each structure that can name a cell: values in owned cells and on
  operand stacks through tuples, structs, enums, `Vec`, `Box`; `caps`; clause cells), and
  `P'` holds `Ref(m(x))`. So `(*env.k)` in the copy is `m(x)`: the AST cell.
- IR, `Kont(multi)`: AST reads the slot of `resume` of the clause frame, whose value is
  `remap_conts`-mapped. `P'` holds `remap_conts(Cont(k))`: the same record.
- IR, `Cap`: the content does not depend on the map.
- A value outside the copied frames is not walked on either engine (a site local, an `Rc`
  object, a `Moved` cell): equal, stale on both.
- The template: nothing in the copy names a cell of the template that the copied frames
  own, so a copy cannot change the template (the state of the next resume).

AST behaviour is bit-identical: no AST cell has the kind `Capture`.

A run of the IR engine changes only if: a `multi` resume runs, a `Capture` cell is
reachable from the copied frames, and its content maps (the reference target is a copied
cell, or the continuation is a nested record). Else only cell numbers change, and no
output or message depends on a cell number.

### Adversarial variants

| Variant | After the fix | Probe |
| --- | --- | --- |
| two resumes, a perform between make and run | each copy has its own cell; the template is not changed | `e02`, `x3` |
| the closure runs at the perform, value moved away (`with_timeout`, `sim.run`, an argument) | `caps` cells of kind `Capture` are copied | `b2`, `b2s`, `b3`, `b8` |
| `handle` or `scope` inside the closure body (environment view, clause cells of the mark) | copied through `caps` and the clause cells | `b5` |
| value in a `Vec`, a `Box`, a struct, a tuple, an enum, on the operand stack | `owned_cells` walk | `b6`, `b7`, `m7`, `fd2_v3` |
| a closure in a closure: `Kept` (variable cell), `ByRef` (reference to the variable cell) | the variable cell is a slot of a copied frame, its value is walked | `b4` |
| a closure in a `ByMove` cell or in an `Rc` | shared on both engines; W0503 | `m1`, `m2` |
| loops, recursion, a frame of a callee in the continuation | each code frame of the continuation is walked | `x3`, `x4`, `m6` |
| a `Kont` capture, a clause frame in the copied rest (R-ROW-K) | `Cont(k')`: the copy resumes its own record; the "kont region" check of the fact oracle holds in a copy; no false abort at the clause end | `e01`, `fd2_v2`, tier 1 `rev_r01`, `r02`, `r04`, `r05`, `r06`, `rev1_r03`, `rev_b06` |
| a `Kont` capture of the handler's own `multi` operation, no copy of the clause frame | no change (`q3`) | tier 1 `rev_q3_own_multi_ok` |
| a closure made outside the body, a reference to a site variable | the new cell has the same reference: the site cell stays shared (ADR 0005, spared) | `m5`, `m4` |
| a task that runs the closure at the perform | the stack of the task is not copied: the task keeps its cells; the value in the frame gets new cells (AST: `2 1 2`) | `x2` (W0503) |
| abort and unwind of a copy | capture cells hold no linear value; the unwinder reads only `owned` | `m1` |
| `with_timeout` deadline, a `Timeout` frame in the copy | new timeout id as today; the block frame gets its cells | `b2` |
| `sim.run`, `sim.clock.advance` | the `Sim` frame is shared as today; the clock is not in a cell | `b2s` |
| the caller runs the value again (the closure is the value of the body) | the reference points into the copy, which ended: the oracle faults at the first call | `x1` (W0301) |
| a reference to a function value (`&f`) | `Ref(slot of f)` maps as today; the value in the slot gets new cells | `b4` |

## 5. What else the fix changes

- **Oracle caches.** `interp_hash` is the hash of `crates/weft-interp/src`, so each row of
  `tests/gate/oracle-ir.tsv` and `oracle-ast.tsv` gets a new `interp` column, and both
  tier-1 caches and the tier-2 `ir` cache run again (tier 2: about 4 core-hours; there is
  no tier-2 cache on this machine now, `target/gate` holds only the probes). The AST rows
  keep verdict and detail by construction.
- **Tier 1 programs whose run can change** (form: the file has a `multi` handler, and the
  IR has a closure with a `ByRef` or `Kont` capture; `weft ir` on the 393 files with
  `multi fn` and closure syntax): 90 programs, `i94/t1-cand.tsv` (65 in scope,
  `t1-cand-inscope.list`; 25 in the fallback). By directory: `fixes/r0z4` 35, `verify/s5/R2c:
  ...` 12, `tests/programs` 6 (`63`, `71`, `122`, `187`, `189`, `195`), `fixes/r0kc` 6,
  `fixes/r0k` 4, `verify/s5/R2c/p` 3, `r3/oracle/probes` 3, `fixes/r0z9a` 3, and 18 more.
  One run of both engines on each (seed 1): 80 agree; 10 differ. Of the 10, three are other
  classes on rejected programs (`rev_b09_g_multi_bymove_ok`, `d1_resume_closure_twice`,
  `R2c/p/o4`: a fault at another column or line, they do not change). Seven are this bug,
  all `clean` on both engines, all in the fallback, 0 errors:
  `fixes/r0z4/rev1_r03_recursive_rest_ok`, `rev_b06_g_multi_after_ok`,
  `rev_r01_clause_multi_ok`, `rev_r02_rest_multi_ok`, `rev_r04_rest_callee_row_ok`,
  `rev_r05_cap_closure_multi_ok`, `rev_r06_same_effect_outer_ok`. Their output goes to the
  AST output; their verdict stays `clean`. Expected: no verdict or detail column of tier 1
  changes. The builder must diff the old and the new TSV without the `interp` column.
- **Tier 2.** 30,507 files have `multi fn` and closure syntax (most are generated with one
  prelude). In a sample of 916, 66 have the form and none differs by this bug (4 differ by
  other classes, all rejected, both fault). Expected: few or no verdict changes. A change
  is possible in both directions: `clean` to `fault` (a use of an invalid value through a
  closure in a copy that the template hid), `fault` to `clean` (a fault that only the
  changed template or the wrong record made).
- **Engine differential.** `weft-gate engines --tier 1` is not in `gates-t1.sh`, and the
  test is `#[ignore]`. On main the seven programs above are differences with no ledger
  entry on programs that the checker accepts. After the fix they are gone. No ledger entry
  is added or removed for them.
- **Fact oracle hooks.** No code change. `reentry_copy` and `copy_wait` get a map with more
  keys; a reference target is never a capture cell (`refs_of` does not go into a closure,
  no `Ref` points at a capture cell). The copied frames have `uid` 0 as before. A frame
  that a copy starts gets its anchors from the new cells (`enter`). The `with` check uses
  the pointer of the closure value; its walk stops at the first frame with `uid` 0, so a
  new pointer in a copy is not seen from a frame below. Heap events of a copy now land on
  the cells of the copy, not on the template: A4 waits of a copy (`copy_wait`) see the hits
  that they missed before. The 65 in-scope candidates and the new in-scope probes must pass
  `fo.sh` and `fact-oracle --tier 1`.
- **Trace conformance.** No change of the trace code. A run that takes another branch
  after the fix must still follow the edges.
- **Baseline, manifest, census.** The checker results do not change. New probes add rows
  to `manifest-tier1.tsv`, both oracle caches and `baseline-tier1.jsonl`.

## 6. Tests first (they fail on main)

1. `crates/weft-interp/tests/compile_ir.rs`:
   `a_multi_resume_copies_the_capture_cells_of_a_closure_value` (form A: `e02`, `b4`, `b6`,
   `b7`, `m7`, `x3`, `x4`, `m6`: the output of `Engine::Ir` equals `Engine::Ast` and the
   expected text), `a_frame_that_runs_a_closure_gets_its_cells_in_each_copy` (form C: `b2`,
   `b2s`, `b3`, `b5`), `a_closure_in_a_copied_clause_frame_resumes_the_copy_of_its_continuation`
   (form B: `e01`, and `fd2_v2` with the fact-oracle text absent), and
   `a_moved_capture_stays_shared_between_the_copies` (`m1`, `m2`: both engines fault the same
   way: pins what does not change).
2. `crates/weft-interp/tests/programs/multi_closure_caps.wf` and `.out` (forms A, B and C in
   one `main`): `each_interpreter_program_gives_its_output_with_the_ir_engine` and
   `programs.rs`.
3. `crates/weft-gate/tests/engines.rs`:
   `a_closure_in_a_copied_frame_runs_the_same_on_both_engines` with
   `tests/data/engines_multi_capture.wf` (`engines::compare` is `None` in all six
   configurations). This is the test that the issue asks for.
4. `crates/weft-interp/tests/fact_oracle.rs`: the in-scope probes of `fixes/i94` pass.
5. Gate probes `tests/gate/probes/fixes/i94/`: `e01_engine_kont_record_ok`,
   `e02_engine_ref_capture_ok`, `b2_timeout_block_ok`, `b2s_sim_block_ok`,
   `b3_arg_running_ok`, `b4_nested_closure_ok`, `b5_handle_in_closure_ok`, `b6_vec_ok`,
   `b7_struct_ok`, `m7_box_ok`, `x3_loop_ok`, `x4_rec_ok`, `m6_callee_frame_ok`,
   `m3_cap_capture_ok`, `m5_site_shared_ok`; rejected programs that fault on both engines:
   `m1_bymove_bad`, `m2_once_kont_bad`, `x1_escape_value_bad`. Not in the gate set:
   `x5_containers`, `m4_outer_shared` (W0301 with a clean run: an old precision gap, not of
   this stage), `x2_task`.

## 7. Gates of the build

- `cargo fmt`, `clippy -D warnings`, `cargo doc`, `cargo test --workspace`.
- `gates-t1.sh` (both caches run again), then a diff of the verdict and detail columns
  against main.
- `weft-gate engines --tier 1` with main and with the stage, alone (about 15 minutes each):
  each difference of main that goes away is one of the seven; no new difference. Other
  differences with no entry, if main has some, are not of this stage: report them.
- `ev.sh` on the 90 candidates and the new probes with both binaries, `evcmp.py`; `fo.sh`
  on the 65 in-scope candidates and the in-scope new probes with both binaries.
- `gates-t2.sh`, alone. The class counts must equal the counts of main ("Z4 Part B as
  built"); if not, each changed row needs its cause.
- An experiment that is not committed: remove R-ROW-K locally and run the fact oracle on
  `rev_r01`, `r02`, `r04`, `r05`, `r06`, `t02_multi_row_ok`: the "kont region" fault must be gone.
  It tells Z4 Part C that the fix is enough.

## 8. Documents

`docs/ir.md` 8.1 (the I2 and I3 "as built" bullets: the capture cells are copied; the moved
cells are not), ADR 0010 (one sentence in the C3 section), `docs/plan/core-ir.md` ("I94 as
built", and the notes of R-ROW-K and R-SITE: the engine cause is gone, the refusals stay
until Z4 Part C), `docs/plan/handoff.md` (#94), `docs/plan/r0z-census.md` (rows 86, 87).
semantics.md is an input document and stays.
