# Stage C16 design (rows 102, 103: `c16_c2_nested_bad`, `c16_c2_nested_ok`)

Base: main 565a57e, binary `/home/user/weft-work/main/bin/weft-main`.
Scratch: `/home/user/weft-work/c16/` (`p/` cause probes X1 to X8, `v/` variant pairs
v1 to v17, `ok-inst.txt` the copied IR of `c16_c2_nested_ok`).
No file of the repository is changed. No cargo ran.

## 1. The real cause

`check --reasons` (both rows give the same notes):

```
`mk_cap`: group C: a function value that an operation gives to a handler (stage F14)
with the copies of the callees: pending: group A: a perform whose rest of the handled body the facts do not find (stage F17)
with the copies of the callees: pending: group C: a function value that runs a value of its arguments as a task
```

The census names one reason (C2>VT). There are two, and they are independent. The
census text ("VALUE_TASKS in the facts of the maker", R-VCODE) is right only in part.

The copied program (`WEFT_INST_PRINT=1`, `ok-inst.txt`) is complete at the site:
- `mk_cap` is copied into the handled body of H (b4): `_8 = closure c3(copy _9, copy _1)`.
- The run `c()` in the handled body of H2 (b7) is a copy region r0 (env e1, `sole`,
  env local `_6`). In the region, `k = closure c5(copy _6.0, copy _7)`, then the run
  `k()` is a static closure copy (R0k-a2): `perform Local(_7).run(copy _6.0)`.
So the site has no call of a function value left. The two pending notes come from
code that never runs.

### Cause 1 (VALUE_TASKS): the body of the original `mk_cap` that the copy leaves

The copy does not delete the callee. The original bodies stay in the program, and
they get facts with the weak form of the perform through the row (`WeakRowOps`):
- b1 (closure c0 of `mk_cap`): `_2 = closure c1(copy _1.0)`, `call (copy _2)() / e0`.
- b2 (closure c1): `perform Row(main.Run).run(copy _1.0)`.

In b2 the perform is full (the weak form: the clause is code of a caller,
`transfer::op_value_out`, the value `h` runs as a task in the worst way at the task
nodes of the perform). In b1 the call `k()` applies the summary of c1: the app of
capture 0 is `task_run` with `callee_capture`, and its value is a value of the
interface of c0 (the parameter `h` of `mk_cap`). `transfer::capture_slots` refuses the
slot: R-VIFACE fires first on main today (`Applied::run` is `Some`), and R-VCODE
(`via_twice`) would refuse it too. So `templates::value_run` notes `VALUE_TASKS`.

Evidence (the `p/` probes, main binary):

| Probe | Form | With the copies |
| --- | --- | --- |
| x1 | the nested closure in the site, no maker | no reason |
| x2 | c16 with one handler | pending VALUE_TASKS only |
| x5 | `fn give(h) / Run { let k = \|\| run(h); k() }`, called in H | pending VALUE_TASKS only |
| x7 | `give` (nested) is NOT called; another flat callee gets the copy | pending VALUE_TASKS |
| x7b | x7 with a flat `give` (`run(h)`) | no reason |
| c10 (tier 1) | c16 with no nested closure | no reason |

x7 against x7b is the proof: the function with the nested closure is not called at
all, and the program is still pending. The flat form of the same body is full.

### Cause 2 (REST_NOT_FOUND): a closure whose only run is a static copy

c5 (the copy of the inner closure that the region makes) never runs: its only run
is the static copy. Its body b12 stays, with `perform Local(_1.1).run(copy _1.0)`
(a `Cap` capture of H). `handlers::Region::starts` finds that run of the clause of H
in b12. b12 is not a node of the handled body, `Program::never_runs(b12)` is false
(c5 is not the closure of a `sole` region), b12 is in no clause. Then the test
`some && !in_body` is true: there is a `given` run of the clause of H that is not a
node of the handled body. It is the call `g()` in the clause of H2 (its environment
e1 sends `Run` to H, and `g` has no known value). So `starts` gives `None`.

Evidence:

| Probe | Form | With the copies |
| --- | --- | --- |
| x6 | x1 with the run in the handled body of an inner H2 (no maker) | pending REST_NOT_FOUND only |
| x6a | x6, the clause of H2 does not run `g` | no reason |
| x6b | x6 with an inner handler of another effect | no reason |
| x6c | x6 with no nested closure (the n01 form) | no reason |

So rows 102 and 103 = cause 1 (the maker) + cause 2 (two handlers of one effect and
a nested closure). x6a_bad is W0301 in scope and x6a_ok passes the fact oracle on
both engines: the rest of the form is full on main.

### Not the cause

- R-VCODE as a property of the site. The site copy has no run of the inner closure.
- Tasks. The program has no task. The "task" is the worst way of code of a caller.

## 2. The design

No new W code, no new fact relation, no rule of `spec/weft.dl`, no proof.
Two small parts, both behind a third view, so no program in scope on main changes.

### M1: the static copy of a closure run in the weak form ("weak run copy")

`instantiate::Inst::served` decides if a run of a closure needs a copy of the
closure body. Today it is true for a perform through a captured capability, for a
perform through the row that the run environment binds (regions only), and for a
call of a function whose row performs are bound.

New (only with the new mode flag `Inst::weak_runs`, and only for a static copy,
`region == false`): `served` is also true if the code of the closure (its body and
the bodies inside it)
- performs an operation through the row with a function value or a reference
  (`risky_op(..).0`) that the run environment does not bind, or
- calls a function `g` with `needs.any[g]` not empty for an effect that the
  environment of the call does not bind (v6).

Then `plan_run` makes the static closure copy of R0k-a2 with all its refusals (one
value of the local, the closure is made in the body of the run, no move or borrow
of the local, not `once`, no `ByMove` or `Kont` capture, a `Kept` or `ByRef` source
that does not end or get a new cell, only fields of the environment, no inner body
that names the environment, the block bound). The result in b1 of `mk_cap`:

```
_2 = closure c1(copy _1.0)
Mention(_2)
_3 = perform Row(main.Run).run(copy _1.0)      // the flat form: c10, x7b
```

The perform is a node of the body of the run now. Its facts are the facts of the
flat form: the weak form with the argument slot of the perform. No capture slot is
necessary, so R-VIFACE and R-VCODE do not apply. The sweep sees the new blocks, so
three levels (`k` runs `j`, `j` performs) become flat too.

Named refusals (the node keeps `VALUE_TASKS`, the program keeps the fallback):
- R-WREGION: the run is not in the maker body (a scope body, a handled body, the
  block of `sim.run` or `with_timeout`: v9, v11), the closure is `once`, or a
  capture needs the environment local. A region with the pass-on form of the row is
  possible later (n06 is that form), with its own probes.
- R-WVALUE: the local has more than one value (v13), or the closure goes to a
  helper (`apply(k)`: `NESTED_TASK_RUN`, v7), a field, a `Vec`, a task (v8: W0314).
- Each refusal of `closure_copy` of R0k-a2.

### M2: a closure whose only runs are static copies never runs

`Inst::copy` records, for each static closure copy (not a region), the closure and
the chain of its way (`RunPlan::chain`). `finish_inst` calls the existing
`sole_runs(p, tys, c, chain, false)` for each such closure. If it is true (each use
of a local of the way is a step of the way, a `Mention`, `Live`, `Dead` or a
cleanup value, and no terminator names it), the closure goes into the new field
`weft_ir::Program::unrun: Vec<ClosureId>`. `Program::never_runs` is true for the body
of such a closure and for each body inside it. The only reader is
`handlers::Region::starts` (the `continue` that `sole` has today).

Named refusal R-WLIVE: a closure with another use (a second call with no copy, an
argument, a capture of another closure, a field, a spawn) is not `unrun`:
`REST_NOT_FOUND` stays, as on main.

### The third view (the gate)

`instantiate::instantiate_weak_runs(built)`: `instantiate` with `weak_runs` on (M1
in `served`, M2 in `finish_inst`). `factgen::run`:

1. First emit. `Err(u)` and `wanted(u)`: the copies (as today).
2. Second emit on the copies. If it is full: as today (the program of main).
3. New: if the second emit is not full (a pending note or an `Err`), and
   `instantiate_weak_runs` has one weak run copy or one `unrun` closure or more:
   a third emit on that program (with `WeakRowOps` if `weak_ok`). It is taken only if
   it is `Ok` with no pending note and no pending escape. Else the result of step 2
   stays, with the same note text (`rule_g`).

The same order in `components_built` (the fact oracle and `run --engine=ir` run the
program of the view that the check uses) and in `reasons` (a new line "with the
copies of the closure runs: ..."). A program with "no copy" in step 1 (x4) does not
get step 3.

Why a view and not "always on": a program in scope on main with a nested closure in
the weak form and a known value (x7c, x7d) would get other facts at the run. The
view makes the stage zero-change for each program in scope today (the rule of
R0k-a: "no program that was in scope changes").

### What changes where

- IR (`weft-ir`): `Program::unrun`, `never_runs`, the printer (`unrun [c5]`), the
  verifier (the ids are closures of the program). The builder makes none.
- Copies (`factgen/instantiate.rs`): the mode flag, `served`, the record of the
  static chains, `unrun` in `finish_inst`, `instantiate_weak_runs`.
- Orchestration (`factgen/mod.rs`): `run`, `components_built`, `reasons`.
- Analysis, templates, summaries: no change. `handlers.rs`: no change (it reads
  `never_runs`).
- Interpreter: no change of the semantics (a static copy is IR that both engines
  run; the AST engine runs the source). `run_main_copied` gets a twin for the third
  view (`copies.rs`).
- Fact oracle: one new check, "fact oracle (copy): the body of a closure that
  never runs ran" (a trap at the entry of each body with `never_runs`, for `sole`
  and `unrun`; today nothing checks `sole`). A mutation option marks a closure that
  runs as `unrun`, and the check must fail (`fact_oracle.rs`).
- Verifier of the proofs (`weft-verified`): no change.

## 3. Soundness

M1. (a) The static copy keeps the meaning of the program: it is the copy of
R0k-a2 with the same refusals; `copies.rs` runs each probe with and without the
copies; the fact oracle runs the copied program. The only new thing is the
trigger. A perform through the row in the copy keeps the row of the body of the
run (the closure is made in that body, so both have one environment). (b) The
facts of the result are the facts of the flat form, which main has in scope today
(c10, x7b, the `v/*_flat` files). M1 adds no fact form. (c) The invariant of the
weak form (`weak_ok`, `note_weak_call`, `weak_values_stay`) is checked on the
program of the third view as on the copies. (d) The copy puts the statements of
the closure body before the perform into the CFG of the body, so the order of a
store and the perform is exact (better than the summary at `Ret`, #104).

M2. A closure in `unrun` has one make statement, and each use of each local of
its way is checked by `sole_runs` (fail-closed). No terminator runs the value. So
its body never runs, and a perform in it runs no clause. The new oracle check
tests this at run time on each program in scope.

The view. A program gets the third view only if it is a fallback on main. So the
only verdict changes are fallback to in scope, with full facts.

Variant pairs (`v/`, main binary): `*_nested` is the form that M1 makes flat (a
fallback on main, the old pipeline decides), `*_flat` is the hand-made flat form
(in scope on main). After M1 the nested form gets the facts of the flat form.

| Variant | nested on main (old) | flat on main (ir) | run | After the stage |
| --- | --- | --- | --- | --- |
| c16 bad / ok (two handlers) | W0301 / clean | c10: W0301 / clean | fault / no | full facts: W0301 / clean |
| v1 two runs `k(); k()` bad / ok | W0301 / clean | W0301 / clean | fault / no | full, same |
| v2 a loop runs `k` | clean | clean | no | full |
| v3 a reference of the maker closure across `k()` | clean | clean | no | full |
| v4 `k` clears a local, then a read of a reference | W0301 | W0301 | fault | full, W0301 |
| v5 three levels bad / ok | W0301 / clean (3 pending notes) | W0301 / clean | fault / no | full only if the two notes of the site go too (risk 3), else fallback |
| v6 `k` calls `give(h)` (a row callee) | W0301 / clean | W0301 / clean | fault / no | full, same |
| v14 the clause runs `g` two times (code of a caller runs the value again) | W0301 / clean | W0301 / clean | fault / no | full, same |
| v15 a `multi` operation, two `resume`s | W0301 / clean | W0301 / clean | fault / no | full, same |
| v16 a clause with no `resume` (abort, unwind) | clean | clean | no | full |
| v17 `resume`, then `v.clear()`, then `g()` | W0301 (old FP) | clean | no | clean: fb-reject to nofault |
| v7 `apply(k)` | clean, NESTED pending | clean | no | refusal R-WVALUE (fallback) |
| v8 `s.spawn(k)` | W0314 (C2, no copy) | W0314 | fault | fallback, as main |
| v9 run in a scope body, v11 in a handled body | W0301 / clean | W0301 / clean | fault / no | refusal R-WREGION (fallback) |
| v10 a `once` value, two runs | W0502 x2 | W0502 x2 (fallback too) | fault | fallback (the site stays pending) |
| v13 two closures on two paths | clean | clean | no | refusal R-WVALUE |
| recursion (a recursive maker) | C2, no copy | | | fallback, as main |
| a field, a `Vec`, an `rc` handle on the way of `k` | | | | refusal (`walk_value`: region or no way) |
| `sim.run`, `with_timeout` block runs `k` | | | | refusal R-WREGION |
| `sim.clock.advance` | | | | no part in the form (#78 class stays) |
| `k` stored or captured too (M2) | | | | R-WLIVE: REST_NOT_FOUND stays |

No pair has a diagnostic of the old pipeline that the flat form does not have,
but v17: an old-only W0301 with no fault (the flat form is in scope on main with
no error today). That class is `lost-clean` if such a file is in a tier. The two
census rows are not of that class.

## 4. Probes first (`tests/gate/probes/fixes/r0zc16/`)

Bad and clean twins:
- `a01_maker_nested_{bad,ok}` (x2: one handler, M1).
- `a02_fn_nested_{bad,ok}` (x5: a function that makes and runs the closure).
- `a03_leftover_uncalled_{bad,ok}` (x7; bad: v4 in the function that no code calls,
  the W0301 of dead code must stay).
- `a04_two_runs_{bad,ok}`, `a05_loop_{bad,ok}`, `a06_own_ref_ok`,
  `a07_own_write_{bad,ok}`, `a08_call_row_{bad,ok}`, `a09_clause_twice_{bad,ok}`,
  `a10_multi_{bad,ok}`.
- `b01_two_handlers_local_{bad,ok}` (x6: M2 alone).
- `b02_three_levels_{bad,ok}` (v5).
- Refusal probes (each keeps its note): `r01_apply`, `r02_scope_run`,
  `r03_handled_run`, `r04_two_closures`, `r05_once_twice_bad`, `r06_spawn_bad`,
  `r07_stored_too` (R-WLIVE), `r08_source_rewritten` (the `Kept` source gets a new
  value between the make and the run).
- The census rows `fixes/r0kb1/c16_c2_nested_{bad,ok}`: the comment changes.
- Corpus: one program `tests/programs/2NN_weak_run_copies.wf` with `//~ W0301`
  and a clean case (ADR 0002 step 7 only).
Tests: `analysis_units` `copies::` (the weak run copy, its refusals, `unrun`, the
third view is not used for a program in scope), `copies.rs` (the third view runs
with the same output), `fact_oracle.rs` (the probes pass; the `unrun` mutation
fails), `weft-ir` `verify.rs`.

## 5. Files

`crates/weft-sema/src/factgen/instantiate.rs`, `crates/weft-sema/src/factgen/mod.rs`,
`crates/weft-ir/src/decl.rs`, `print.rs`, `verify.rs`, each place that builds a
`Program` (`crates/weft-sema/src/irbuild/`), `crates/weft-interp/src/lib.rs`,
`compile_ir.rs`, `machine/exec.rs` (the trap), tests `analysis_units.rs`,
`copies.rs`, `fact_oracle.rs`, the probes, the corpus program, `tests/gate/*`
(manifest, oracle caches, baseline, ledger), `docs/ir.md` 6.1, `docs/plan/core-ir.md`,
`docs/plan/r0z-census.md`, `docs/plan/handoff.md`.

## 6. Dependencies

- None on the other stages for the function. Text conflicts: `instantiate.rs`
  (Z6C, Z3b, Z4C can change it) and `factgen::run` / `components_built` (each stage
  with a view). The corpus program number.
- RCODE: no shared mechanism (section 7).
- #104: M1 does not need it (the copy gives the order). #78: no new entry planned.
- #94 (I94): no relation.

## 7. RCODE (rows 93, 94) and R-VCODE

R-CODE (Z9a) and R-VCODE (Z9c-B) are twins: a value of the body that the body
gives to code of a caller (`Run::via`), which can run it again, at the second node
of a spawn (R-CODE) or at a late capture slot (R-VCODE). One mechanism could lift
both: the accesses of the given value at the run node of the parameter in that
code. But c16 does not need it:
- the real cause of c16 is not a run again; it is a run of a closure in the weak
  form in a body that the copy leaves, and a dead closure;
- with M1 the node is a perform of the body, with no capture slot;
- if RCODE lifts R-VCODE too, c16 is still refused by R-VIFACE (the value is a
  value of the interface; the W0312 gap of #78).
In the other direction, M1 does nothing for c09 and j01: there the closure is the
body of a spawn (`s.spawn(|| g(f))`), `g` is a parameter and not a clause, and no
run can get a copy. So: two stages, two mechanisms.

## 8. Size, risks, decisions

Size M: `instantiate.rs` S-M, the third view S-M (three places that must agree),
the IR field S, the oracle check S, tests and probes M.

Risks:
1. A third reason behind the two notes. The notes list each pending construct of
   an emit that ended, and x2 (cause 1 alone), x6 (cause 2 alone), x6a and c10
   (full) cover the parts. No build proves the sum.
2. The three places of the view must choose one program (check, fact oracle,
   `--reasons`). A test compares them.
3. v5 (three levels with a maker) has two more pending notes, and both come from
   the site copy, not from the body that the copy leaves (x9, three levels in a
   function that no code calls, has only `VALUE_TASKS`): a pending escape and
   `NESTED_TASK_RUN`. M2 can remove the escape (the R-DEAD arm of `starts` comes
   after `never_runs`), or not. If a note stays, v5 stays a fallback (not a row).
4. The `lost-clean` class of v17 for a program of tier 2 (none known).

Decisions for the user or the coordinator:
- D1: the third view (zero change in scope, the proposal) or M1 and M2 always on
  in `instantiate` (smaller code; the gates must then show that no program in
  scope changes its verdict).
- D2: R-WREGION stays a refusal in this stage (the proposal), or the region form
  comes too (v9, v11; not census rows).

A finding outside the rows: a function that gives a function parameter to an
operation of its row falls back on main when no call of the program gets a copy
("with the copies of the callees: no copy"): x4b, x4c (not called), x4d (a
library), x4e (called only with no local handler), x3b (the handler is two calls
up: `main` and `mk_cap` keep C2). The weak form is on only when one copy or more
exists. No census row has the form, but it is a fallback that R3 must not meet.

## 9. Rows

Close: 102 (`c16_c2_nested_bad`: W0301 in scope, both engines fault) and 103
(`c16_c2_nested_ok`: in scope, no error). Tier 1: 2 rows. Tier 2: none.
Stay: none of this stage.
