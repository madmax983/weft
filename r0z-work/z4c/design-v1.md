# R0z Z4 Part C: design (rows 86, 87)

Stage dir: `/home/user/weft-work/z4c/`. Binary of main: `main/bin/weft-main` (565a57e).
Probe drafts: `z4c/p/` (the forms with a closure), `z4c/d/` (the direct twins and the A5
shapes). This is a design. No file of the repository changed.

## 1. The rows and the real cause

Row 86 `fd2_v2_closure_resume.wf`, row 87 `fd2_v3_vec_of_closures.wf` (tier 1 and the same
files in tier 2). `check --reasons` gives one reason for each:

```
note: --facts=ir: the old pipeline checks the program: ... group D: a `resume` of a captured continuation (stage F16)
note: --reasons: pending: ... group D: a `resume` of a captured continuation (stage F16)
```

The reason is `KONT_CAPTURED` only. So each program goes into the mode of R0k-c1
(`instantiate_kont`), and `Inst::kont_region_with` gives no region. The census line names one
cause (R-ROW-K) and Z3 part b. The code has more causes. In the order of
`kont_region_with` (`crates/weft-sema/src/factgen/instantiate.rs` 3660 to 3762):

| Cause | fd2_v2 | fd2_v3 | Where |
| --- | --- | --- | --- |
| R-WAY: the way of the value has a heap slot (`_7 = copy _2[_8]`, the value came through `Vec.push`) | no | yes | `walk_from` (1978) |
| R-A5: the continuation of `Pick` is `multi`, and the program has another handler (`Choice`) | yes | yes | 3720 |
| R-ROW-K: a handler other than `Pick` has a `multi` operation (`Choice.choose`) | yes | yes | 3723 |
| R-SITE: `Pick` has a `multi` operation and its `handle` is in `run`, not in `main` | yes | yes | 3731, `once_site` |

So each row has three gates (four for row 87), not one. R-A5 and R-SITE are not in the
census line. The plan must open all of them, each by its cause.

Evidence for each gate, with the binary of main:

- Issue #94 (R-ROW-K). The engines differ on the refusal probes of R-ROW-K:
  `rev_r01`, `rev_r02`, `rev_r04`, `rev_r06`, `rev1_r03` of `fixes/r0z4` (`run --unchecked
  --oracle --engine=ast|ir`: other lines). They agree on `fd2_v2` (`[0, 32, 32]`) and
  `fd2_v3` (`[0, 11, 11]`), because a `multi` record gives the same result from the old
  record. But the check "fact oracle (kont region)" (`machine/effects.rs` 168) compares the
  continuation of `Frame::Clause` of the copy with the continuation in the cell of the
  closure: the old record is another id, so the oracle fails on both rows without the fix.
- The cause in the engine (`heap.rs` 572, `effects.rs` 1235 to 1256): `copy_frames` takes
  the slots, the temporaries and the owned buffers of the frames into `map`. A closure value
  gets new cells only for a cell that is in `map`. The capture cells that the IR engine
  makes for the closure (the `Kont` capture) are not in `map`, so the copy keeps the old
  cell and the old `Value::Cont`.
- Issue #95 (R-A5). `z4c/d/a1_nest_main.wf` (the program of the issue) and `d9_j2_direct`
  fail A5 on main. The cause in `FactOracle::clause_run` (`oracle/facts.rs` 2391): a copied
  frame has `uid` 0 and is not followed. If the rest of a `multi` continuation performs an
  operation of a local handler H, and the frames of the component of H above its mark are
  the handled body of H at a `handle` node and the clause frame at its `resume` node, no
  followed frame has `performs_at`. The failure needs this nest: the `handle` of a handler
  with a `multi` operation is inside the handled body of H in the same component, and a
  clause of H has a resume point. Measured with direct forms on main (`z4c/d/`): `a1` (nest
  in `main`) fails; `a5` (nest through a clause of a handler inside the handled body) fails;
  `a2` (the `multi` handler in a callee) passes; `a3` (H is `Fail`, no `resume`) passes; `a4`
  (the nest goes through a closure body) passes; `a6` (the `multi` handler is the outer one)
  passes. `fd2_v2` and `fd2_v3` have no nest: `Pick` is in `run`, `Choice` in `main`.
- R-SITE. It is there because R-ROW-K and R-A5 compare static handlers. Its two failures
  were #94 (the copy of the clause frame of an inner instance) and the A4 gap of the
  recursive form (`z4c/d/d8_r1r04_direct.wf` fails A4 on main: an old gap). R-REC covers the
  recursion. So with the fix of #94 and a rule by cause for #95, R-SITE needs only "no second
  instance of the handler on one stack".
- The facts of the direct forms hold. Each direct twin is in scope on main, and the fact
  oracle passes in the configurations (1,1), (2,4), (3,2): `d1` (fd2_v2), `d2` (fd2_v3), `d3`
  to `d7` (the R-ROW-K probes `r01`, `r02`, `r04`, `r06`, `t02`), `dd_c01`, `dd_c02`,
  `dd_c03` (bad twins rejected in scope with W0301, clean twins with no error),
  `dd_c09` (a loop), `dd_c10` (an abort in the copy). So the re-entry facts of R0k-c2 (the
  `Copy` nodes of a row of a clause, and of a node that runs the clause) are right for a
  `resume` after or around a row. A kont region puts the same `Resume` in the clause.
- The kont region itself holds with no frame copy. In scope on main, oracle passes:
  `z4c/d/o1_once_between` (a perform of an outer handler between the make and the run, the
  `handle` in a callee, `once`), `o2_own_multi_between`, `o3_field_once`.

## 2. The design

No new language rule. No new code. No new relation. No new IR record. The stage opens the
gates of `kont_region_with` by cause, and takes the heap slot step of Z3b for the way.

### 2.1 R-ROW-K goes

After the fix of #94 a copy of a frame maps the cells of each closure value in the frame,
and the `Value::Cont` in a cell goes to the record of the copy. Then the closure of a copied
clause frame holds the continuation of the copy. The condition `others.any(|d| d.multi)`
goes. The cases that it covered:

- (a) a row in the clause (D5: the clause performs a `multi` operation of a handler of a
  caller, before or between the runs): rows 86 and 87, `t02`, `rev_r01`;
- (b) a row in the rest of the handled body while the clause waits at the `Resume` of the
  region (`rev_r02`, `rev_r04`, `rev_r05`, `rev_r06`);
- (c) a callee, a field or a `Vec` on the way with a row between (`z4c/p/v05`, `v15`, row 87).

Each one has the facts of the direct form (section 1).

### 2.2 R-A5 by cause

Old: a `multi` continuation and another handler in the program. New (`Inst::a5_nest`, one
value for the program): the program has a handler `g` with a `multi` operation whose
`handle` site is inside the handled body of another handler H of the same component (the
parent chain of the site up to the body of a function or of a closure has a body
`Handled(H)`, through handled bodies, scope bodies and clause bodies), and a clause of H can
resume (a `Resume` in the clause body or in a body inside it). Then no kont region in the
program. It is a rule of the program, not of the clause of the region: without R-ROW-K the
nest can be in any other part of a program that comes into scope.

Why it is enough: the A5 failure of #95 needs a followed frame of the component of H at a
`resume` node of a `multi` clause, above the mark of H. A clause frame of that component
above the mark of H is a clause of a handler whose `handle` ran in the handled body of H:
the nest. A frame of the component at a call node has `performs_at` from the row or from
the function value (the measurements `a2`, `d4`, `d5`, `d6`).

Issue #95 stays open. If the oracle gets a fix (a decision of the issue), R-A5 goes.

### 2.3 R-SITE by cause

Old: a handler with a `multi` operation gets a region only if its `handle` is in `main` of a
binary. New: if a handler of the program has a `multi` operation (the handler `h` of the
clause or another one), then:

- the program is a binary (`Inst::binary`, as now);
- the site of `h` is in a function body through scope bodies and handled bodies only;
- `Inst::single_live(f)` for the function `f` of the site: `f` is `main` (the rule of
  `once_site`), or: `f` is not `reentrant` (R-REC), no value names `f`, each call of `f` is in
  a function body, a handled body or a scope body (not in a clause body, not in a closure
  body), and the function of each call site is `single_live` (a cycle gives false).

Then one activation of `f` is on a stack at a time: a second run of a call site needs a
second live activation of its function, up to `main`. A frame copy of a `multi` resume is
not a second live activation: the frames that the perform took are in the record, not on
the stack, and the copy runs with its own mark, its own record and (after #94) its own
closure cells. The rule refuses the re-entry through a clause of a caller (follow-up 1 of
the Part B reviews) and each library.

A program with no `multi` operation keeps the rule of main (R-REC only).

### 2.4 The class that is new in scope gets the late-timeout refusals

A program that the old gates refused (R-ROW-K, R-A5 or R-SITE of main was true) gets a
region only if it has no extern function `advance` and no `on abort` function that can wait
(the predicates of R-RT-CLOCK and R-RT-UNWIND, `unwind_can_wait`). Name: R-PC-CLOCK,
R-PC-UNWIND. Reason: the late-timeout class (#78) is an old trace conformance gap of the
plain forms. Part B found that new programs in scope show it. A program that main has in
scope keeps its region (the gates are monotone: section 2.6).

### 2.5 The heap slot (row 87): R-SLOT

The way of `k` in `fd2_v3`: `_7 = copy _2[_8]`, `_2` a local `Vec<fn>` of the clause, one
write of a slot `Vec.push(move _5, move _4)` with `_5 = &_2` and `_4 = closure c0(copy _1)`.
`kont_region_with` calls the heap slot step of Z3b when `walk_from` refuses (or `walk_from`
has the step). The kont rules on top of the rules of Z3b:

- S1: the slot local is a plain local of the run body `b` (no upvar, no parameter).
- S2: each value that a write puts in a slot is the closure `c`, and `c` is made in `b`
  (`decl.maker == b`, the R-MAKER test as now).
- S3: no body inside `b` names the slot local (`nested_uses`).
- S4 (from Z3b): no other write of a slot, no move of the `Vec`, no `&` of it that goes to a
  callee, a field or a closure.

So each value in a slot was put there by this activation (a local of a clause frame is new
for each activation), and it holds the continuation of this activation. `CopyRegion::value`
is the whole local `k` as now; `e.i` reads the cell of that value (`EnvCell`). A `once`
continuation cannot be in a slot: W0502 of both pipelines (`z4c/p/v01_once_vec`).

### 2.6 The gates are monotone

For a program with no `multi` operation: no change. For a handler with a `multi` operation
and no other handler: `single_live` is true where `once_site` is true, `a5_nest` is false.
So each region of main stays. The check takes the facts without the copies first (R0k-c1),
so no program in scope on main changes.

### 2.7 What changes, by part

- IR (`weft-ir`): nothing. `CopyRegion::kont` and V21 stay.
- Verifier: nothing.
- Fact generator: `factgen/instantiate.rs`: `kont_region_with` (the gates), new
  `Inst::a5_nest`, `Inst::single_live` (in place of `once_site`), the call of the slot step,
  the doc comments of `kont_region`. `sole_runs(.., kont)`: a slot write is no run (with Z3b).
- Analysis and templates: no change is planned. The build measures first (section 5, step 0).
- Interpreter: nothing in this stage (the fix is I94).
- Fact oracle: no new hook. The check "fact oracle (kont region)" stays; it runs in copied
  frames too (it reads the frame list, not `uid`). New tests only.
- Docs: `docs/ir.md` 6.1 ("As built (plan stage R0z Z4 Part C)") and the R-ROW-K, R-A5,
  R-SITE text of Z4; `docs/plan/core-ir.md` ("Z4 Part C as built", the R0z rows);
  `docs/plan/r0z-census.md`; the handoff.

### 2.8 Refusals that stay or that are held in reserve

Stay: R-WAY, R-MAKER (scope bodies, #96), R-NESTED, R-REC, R-AFTER, R-A5 (narrow), R-SITE
(narrow), R-PB-MULTI (Part B), R-RT-MULTI (Z4b), no dispatch in the kont mode, a `Box` or
`Rc` slot unless Z3b gives it. In reserve, if step 0 finds a failure (each one keeps rows
86 and 87 closed):

- R-ROW-REST: no region if the handled body of `h` (or code that it runs: a callee with a
  `multi` effect in `Needs::row` or with `Needs::unknown`, a function value) can wait at a
  `multi` operation of another handler (case (b) of 2.1; the scan of `Inst::row_refused` of
  Z6). Rows 86 and 87 are case (a).
- R-ROW-ONCE: no region for a `once` continuation in a program with a `multi` operation of
  another handler (the old R-ROW-K for `once`).

## 3. Why it is sound

1. The program with the region runs the same code as the program (Z4): the make stays, and
   the region reads the cells of the value. After #94 the IR engine is equal to the AST
   engine on a copied frame, so this holds across a `multi` resume too.
2. `e.i` is the continuation of the activation that runs the region. The value was made by
   this clause frame (R-WAY, R-MAKER, R-SLOT, no step through a parameter of a clause, no
   write from a body inside). A frame copy maps the frame, the cells of the value and the
   record together, so the property holds in each copy. With the fact oracle the machine
   checks it at each `resume` of a clause frame, also in a copy.
3. So `Resume { kont: e.i }` is a resume point of the clause, and the facts are those of a
   direct `resume` there: the `pre` and `post` parts, the region of the rest, the rows of
   the clause (`frames::clause_rows`), the `Copy` nodes (`handlers::copy_node`: a variable
   that points only into the copied frames is bound again, a shared place keeps its state).
   The closure variable has no place for its `Kont` capture (`transfer.rs` 953), so the
   copy rule takes it by its other captures. Main has these facts in scope for the direct
   forms, and the fact oracle passes there.
4. Each refusal is fail-closed: with no region the run applies the summary of the closure,
   which notes `KONT_CAPTURED`, and the old pipeline checks the program.
5. A `once` closure that is live across a `multi` row is W0503 in both pipelines
   (`z4c/p/c05`); the build checks that the kont view gives it (else R-ROW-ONCE).

## 4. Adversarial variants

Result today = the main binary. "after" = the design.

| Variant | Probe (`z4c/p`) | Main today | After | Why sound |
| --- | --- | --- | --- | --- |
| a row in the clause between make and run, a reference into a shared `Vec` | `c01` bad/ok | fallback; old W0301; both engines fault / clean | in scope: W0301 / no error | facts of `dd_c01` |
| two runs after the row, the rest pushes to a `Vec` of the function | `c02` bad/ok | old W0301; AST faults, IR prints (issue #94) | in scope: W0301 / no error | `dd_c02`; needs I94 to show the fault in the IR engine |
| a row in the rest while the clause waits at the region | `c03` bad/ok, `rev_r02`, `r04`, `r06` | fallback | in scope (or R-ROW-REST) | `dd_c03`, `d4` to `d6` |
| the closure in a `Vec` of the clause | `c04` bad/ok, row 87, `rev_w01` | fallback | in scope: W0301 / no error | R-SLOT |
| a `ByRef` capture of a clause local, a row between two runs | `c08` | engines differ (#94) | in scope, no error | I94; the region borrows the source again at its entry |
| the `Vec` closure captures a clause local by reference | `c11` bad/ok | AST faults, IR does not (#94) | in scope: W0301 / no error | I94 for a closure in an owned buffer |
| a `once` continuation in a closure across the row | `c05` | old W0503, run faults | W0503 in scope (or fallback) | E7 of R0k-c2 |
| a `once` closure into a `Vec` | `v01` | W0502 both | same | language rule |
| a loop with a row and a run in each turn | `c09` | fallback, clean | in scope | `dd_c09` |
| the rest of the second copy fails to a `Fail` handler | `c10` | fallback, clean | in scope (H has no `resume`) | `dd_c10`, `a3` |
| the same closure pushed in a loop, a variable index | `c12` | fallback, clean | in scope if Z3b takes it | one origin, S1 to S4 |
| a `Vec` with closures of two origins | `c06` | fallback, clean | fallback (R-WAY) | no one closure |
| the `Vec` is a local of the function; a later activation runs an old closure | `c07` | old W0313; the run does not end | fallback, W0313 | S1 |
| the `Vec` goes to a callee that runs a slot | `c13` | fallback, clean | fallback (S4) | the run is not in the clause |
| a slot write of another closure; a callee pushes; the `Vec` moves | `v11`, `v14`, `v17` | fallback, clean | fallback (S4, Z3b) | fail-closed |
| a callee runs the value, a row between | `v05` | fallback, clean | in scope (copy of R0k-a, then the region) | as Z4 |
| the value in a field, a row between | `v15` | fallback, clean | in scope | form 3 of R0k-b2 |
| #95 nest | `rev_j2`, twin of `a1` | fallback | fallback (R-A5) | measured |
| recursion, a function value of the site function | `rev1_r03`, `r04`, `rev4_*` | fallback | fallback (R-REC) | old gaps #97, A4 |
| re-entry through a clause of a caller | new `r08` | fallback | fallback (R-SITE: a call in a clause body) | fail-closed |
| a library | `rev2_l01` | fallback | fallback | code outside can run it again |
| a task or a scope body with the run or the make | `rev2_oc09`, `oc10`, `sc_k` | fallback / W0314 | same (R-MAKER, rule A) | #96 |
| `with_timeout` or `sim.run` in the rest, with a second `multi` handler | new probes (the forms `s06`, `s07` of the Z4 review are not in tier 1) | fallback | in scope; with `advance` or a waiting `on abort`: fallback (R-PC-CLOCK, R-PC-UNWIND) | 2.4 |
| a runtime resume node, a nested handled body with `multi` | `k01`, `rev_b06`, `rev_r03` | fallback | fallback (R-RT-MULTI, R-PB-MULTI) | not this stage |
| a shared borrow of the function value (`&k`) on the way | `rev_a06`, `rev_a07` of `fixes/r0z4` | W0105 for a run through the reference | same | a reference cannot run or change the value; the walk takes the borrow as no write (Z4) |
| two closures at the run (dispatch) | `rev_w03` | fallback | fallback | no dispatch in the kont mode |
| a `multi` continuation, the reference points into the handled body (an owned copy) | `d/a7` | W0301 both, no fault | W0301 both (`same`) | old precision gap, no new FP |

## 5. The build (after I94 and Z3b)

Step 0 (measure, before the gates are final): a build with the three gates open and no
reserve refusal. Run `check --reasons`, ev.sh and fo.sh (3 configurations) on: rows 86 and
87, the 92 tier-1 files with `KONT_CAPTURED` on main (`main/census/t1-fb.tsv`), the probes
below, the tier-2 fallbacks. Decide R-ROW-REST and R-ROW-ONCE from the result.

Probes first (`tests/gate/probes/fixes/r0z4c/`), bad and clean twins:

- `a01_row_ref`, `a02_two_runs_shared`, `a03_rest_row`, `a04_vec_ref`, `a09_vec_byref`,
  `a11_callee_row`, `a13_first_false` (the first, followed run goes through the region
  after the row: `resume(false); resume(true)`), `a15_rc_shared` (the `m7` form);
- clean only: `a06_byref_row_ok`, `a07_loop_row_ok`, `a08_abort_in_copy_ok`,
  `a10_vec_loop_push_ok`, `a12_field_row_ok`, `a14_owned_ok` (the `m3` form);
- rejected: `a05_once_across_row_bad` (W0503);
- refusal probes: `r01_vec_two_origins_ok`, `r02_vec_outer_bad`, `r03_vec_callee_ok`,
  `r04_slot_write_ok`, `r05_callee_push_ok`, `r06_vec_moved_ok`, `r07_a5_nest_ok`,
  `r08_site_clause_call_ok`, `r09_site_fnval_ok`, `r10_library_ok`, `r11_advance_late`
  (bad/ok), `r12_onabort_sleep` (bad/ok).

Rule for the probes (follow-up 3, the `choice-a` label): no expression `x + k(n)` where `x`
is a local that the rest can change; write `let t = k(n)` first. Rows 86 and 87 do not have
the shape (`k(10) + k(20)`, `pick() + 1`).

Tests: `analysis_units` `r0z4c::` (the regions of the rows, each refusal, the monotone
gates), the `r0z4::` refusal test (3392) and `kont_copies::` change for `t02`, `rev_r01`,
`r02`, `r04`, `r05`, `r06`, `rev_w01`; `fact_oracle.rs`: the probes pass; the mutation
`no_resume_region` fails A4 on `a13_first_false_ok`; with the switch of I94 off, "fact oracle
(kont region)" fails on `fd2_v2`; the two mutations of R0k-c2 (`rebound_at`) on `a14` and
`a15`. A corpus program `tests/programs/2xx_kont_rows.wf` and its IR text.

## 6. What the design needs from the other stages

From I94 (the engine fix):

1. At `copy_frames`, each closure value that a copied frame reaches gets its capture cells
   mapped: in a slot, a temporary, the operand stack, a part of a struct, a tuple or a
   variant, an owned buffer (`Vec`, `Box`: row 87, `c11`), a cell of another copied closure.
   The value in a new cell goes through `heap.remap` and `remap_conts`, so a `Value::Cont` of
   `kmap` is the record of the copy.
2. The same for the frames of the nested continuation records and the clause cells of a
   copied `Frame::Handle`.
3. Two values of one closure in the copied frames share the new cells.
4. `EnvCell(k)` on a copied value reads the new cell.
5. Both engines print the same on `rev_r01`, `rev_r02`, `rev_r04`, `rev_r06`, `rev1_r03`,
   `z4c/p/c02` (both fault), `c08`, `c11` (both fault).
6. A4 of re-entries (`reentry_copy`) accepts the new cells of `map`: no new failure on a
   program in scope with a closure across a row.
7. Wanted: a test switch (`RunOptions`) that turns the map off, for the mutation test.

Checked against `i94/design.md` (04:36): items 1 to 6 are in it (`SlotKind::Capture` for the
`ByRef`, `Cap` and `Kont` cells, the `owned_cells` walk through `Vec` and `Box`, the clause
cells). It has no switch (item 7). One point for this stage: a `CapHold::Moved` cell stays
shared between the copies, so the closure of a `once` continuation in a copied frame keeps
the old record. That is right only because W0503 rejects a `once` closure that is live
across a `multi` row. So step 0 must show W0503 in the kont view for `a05`; if not, the
refusal R-ROW-ONCE is a rule, not a reserve.

From Z3b (the heap slot):

1. A step of the static way for `k = copy v[i]`, `v` a local `Vec<fn>`: the one closure of
   the values that `Vec.push` writes, as `Source::Made`, usable in the first sweep (the kont
   mode has no second sweep), with the links of the way for `nested_writes_but` and
   `sole_runs`.
2. No refusal for a run in a clause body, for a program with a `multi` operation, or for a
   row between the push and the read (the R-ROW rule of Z6 would keep row 87 out).
3. The refusals S4 (another slot write, a move, a borrow that leaves).
4. The value of `e.k` for a value from a slot (the references of the slot).

Issues: #94 (needed), #95 (open; R-A5 by cause), #96 (R-MAKER stays), #97 (R-REC stays),
#78 (late timeout: R-PC-CLOCK, R-PC-UNWIND), #79 (not in these rows). #76 and #77 are about
the count of a row operation after a local `multi` resume and about the pass-on rules; the
direct forms have the same facts, and no rule of this stage reads them.

## 7. The three follow-ups of the Part B reviews

1. R-REC misses a re-entry through a clause of a caller: it touches R-SITE. `single_live`
   refuses a call of the site function in a clause body, so the new class does not rest on
   R-REC there.
2. V23 checks the form only: no touch. The stage has no new record and V21 does not change.
3. The `choice-a` label: no touch on the rows; a rule for the new probes (section 5).

## 8. Files

`crates/weft-sema/src/factgen/instantiate.rs`; `crates/weft-sema/tests/analysis_units.rs`;
`crates/weft-interp/tests/fact_oracle.rs`; `tests/gate/probes/fixes/r0z4c/` (new) and the
comments of the refusal probes of `fixes/r0z4` that come into scope; `tests/programs/` (one
corpus program) and `crates/weft-sema/tests/ir_corpus`; `tests/gate/ledger.toml`,
`oracle-ir.tsv`, `oracle-ast.tsv`, `baseline-tier1.jsonl`, `manifest-tier1.tsv`;
`docs/ir.md`, `docs/plan/core-ir.md`, `docs/plan/r0z-census.md`, `docs/plan/handoff.md`.
Only if step 0 finds a gap: `factgen/handlers.rs` (`copy_node`), `analysis/clause.rs`.

Order: I94, then Z3b, then Z4C. Z4C and Z3b both change the walks of `instantiate.rs`;
Z6C can change the same file (the dispatch walks).

## 9. Size, risks, decisions

Size: S-M after I94 and Z3b (the gates, about 35 probes, the tests, the gates of the tiers).
M if step 0 finds a facts gap.

Risks:

- No kont region of main ever had its clause frame copied. The facts are those of the
  direct forms, but only the build shows it. Step 0 and the reserve refusals answer this.
- In `fd2_v2` and `fd2_v3` the followed run takes `b = true`, so the region runs only in
  copied frames, which the oracle does not follow. The twins `a13` put the region on the
  followed run.
- R-A5 by cause rests on the reading of `clause_run` and six measurements. A reviewer will
  try other nests.
- Z3b can refuse a run in a clause or a program with `multi` (then row 87 stays).
- I94 must take a closure in an owned buffer (then `c11` and row 87 pass the kont check).

Decisions of the user: none is necessary. One is possible: fix #95 in the oracle in place of
the narrow R-A5.

## 10. Rows

Close: 86 and 87 in both tiers (clean, in scope with no error). Also expected in scope (not
census rows): `t02`, `rev_r01`, `rev_r02`, `rev_r04`, `rev_r05` (bad: W0301 as the old
pipeline; ok), `rev_r06`, `rev_w01` of `fixes/r0z4`. Stay in the fallback by a named refusal:
the other `KONT_CAPTURED` files of tier 1 (R-REC, R-MAKER, R-NESTED, R-A5, R-SITE for a
library, R-PB-*, R-RT-*, the dispatch).
