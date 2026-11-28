# Stage RCODE (R0z): design

Rows: tier 1, 93 `fixes/r0f/c09_cc_during_ok.wf` and 94 `fixes/r0j/j01_again_ok.wf`.
Base: main 565a57e, binary `/home/user/weft-work/main/bin/weft-main`.
Scratch: `/home/user/weft-work/rcode/` (`p/`, `bat/`: probe drafts; `cls.sh`: one verdict
line for each file with the main binary).

## 1. The real cause

`check --reasons` gives one reason for each row, and it is the reason of the census:

```
c09_cc_during_ok.wf: 0 error(s)
note: --facts=ir: the old pipeline checks the program: ... group E: a task that runs a callback more than once
note: --reasons: pending: ... group E: a task that runs a callback more than once
j01_again_ok.wf: the same two notes
```

The note comes from `templates::task_start` (`pending(Group::E, TASK_AGAIN)`,
templates.rs 7587) because `templates::two_runs` returns false at its R-CODE test
(templates.rs 7808 to 7823). The spawn is `s.spawn(|| g(f))` in `mid`. In `mid` the
code `g` is a parameter, so the run of `f` is the worst way (`again`, `via_twice`).
The test does not look at the callers. It fires for each program that has such a spawn.

So the cause of the plan is the real cause. No second reason exists (the rows were in
scope in the first build of Z9a).

## 2. What R-CODE protects (measured with the main binary)

R-CODE keeps the program pending. The `ir` pipeline then decides only if it finds an
error. If it finds none, the old pipeline decides. The old pipeline rejects each program
of this form where `f` changes a place (W0312, W0403, W0405: its worst way of an item
with two function arguments). So a bad program is `held` today only if the old pipeline
rejects it.

I made the bad programs again (the review directory `z9arev3/p` is not on this
machine). `cls.sh` gives: scope, the codes that `check` shows, the codes of
`--facts=old`, the run with the oracle.

| Program (in `rcode/p`, `rcode/bat`) | The `ir` facts find an error | Old | Run | Class |
| --- | --- | --- | --- | --- |
| `fo11` = `i01_code_ref_across_param_bad`: `g = \|x\| { let r = &w[0]; x(); print(r) }`, `f = \|\| w.push(3)` | no | W0312 W0403 W0405 | dangling | P1 |
| `b6_t`: `g = \|x\| { a = Some(&w[0]); x(); match a {..} }`, `f` pushes | no (the plain form `b6_n` gives W0301) | W0312 W0403 W0405 | dangling | P2 |
| `v3`: two values, `g(f, h)`, `g = \|x, y\| { x(); y(); x() }` | no | W0301 W0312 W0403 W0405 | dangling | P3 |
| `a12_item_value_bad`: `let m = mid; m(g, f)` with the `g` of `fo11` | no | W0312 W0403 W0405 | dangling | P1 + P4 |
| `a12c_outer_bad`: `outer(g, f) { mid(g, f) }` with the `g` of `fo11` | no | W0312 W0403 W0405 | dangling | P1 + P4 |
| `a14_two_sites_bad`: one call with `\|x\| x()`, one call with the `g` of `fo11` | no | W0312 W0403 W0405 | dangling | P1 |

The classes:

- P1 (issue #101, the hole of review round 3: `fo11`, `fo14`, `l4`, `l7`). The code of
  the caller holds a reference of its own frame across the run of its parameter. The
  reference is in a local, a temporary, the result of an operation, or the frame of a
  callee that gets the parameter. The run node `x()` in the body of `g` has no accesses of
  the value `f`. The facts of `main` do not see the reference.
- P2 (new in this scout; the same root, another face). The caller applies `g` and `f` in
  two slots, one after the other (`t0` for `g`: `spawned_at n26`, `joined_at n27`; `t1`
  for `f`: `spawned_at n28, n29`, `joined_at n30`; `facts b6_t.wf main`). No edge goes
  from a change of `f` to a use of `g`. A plain call applies both at `Main` and `Ret`, so
  the plain form is rejected. The task form is not.
- P3. Two values through one code: the slots are in the order of the parameters, so the
  order `x(); y(); x()` is lost (the item form `v1`, `v2` is refused by R-ORDER).
- P4. The node that gets the code does not know it (a parameter that goes on, `mid` as a
  value). No summary part gives the obligation to the next caller (`transfer::apply_value`
  makes a `RunOf` with no `via` for a value of the interface, transfer.rs 6198, 6218).

Each P1 to P4 program has code `g` that has captures, or more than one value, or code
that the call site does not know.

The other bad programs of the form that I tried are rejected by the `ir` facts
themselves, with the code as `|x| x()` or `|x| { x(); x() }` (`bat/`): a `once` value
(W0502), a value that stores a reference and then pushes (W0301), a reference of `main`
across the call (W0301), a moved value (W0302), an `rc` handle (W0301), another task of
`main` (W0405), a write of `mid` while the task runs (W0405: `c09_cc_during`,
`j01_again_bad`), a value that performs through a handler of `main` (W0314), a value
that `mid` also runs itself (W0502, W0405), two tasks of `mid` (W0405), a reference of
the task closure of `mid` into a parameter (W0312).

Issue #101 says more: the plain forms `fo12`, `l8` are HOLE on main (no task). And the
direct form `let g = |x: fn()| { let r = &w[0]; x(); print(r) }; g(|| w.push(3))`
(`p/e1b`, `p/e1c`) is accepted by BOTH pipelines and faults. So the root is a gap of the
language check, not only of the IR facts.

## 3. The design: R-CODE', transparent code at each call site

### 3.1 The idea

The hole needs code `g` that has state that `f` can change or that `g` reads after `f`.
Code that has no captures, holds no reference, performs nothing, starts no task and
only calls its function parameters has no such state. Call it transparent code. With
transparent code, `g(f)` on the task is the same as an item that runs `f` some times on
the task (`s.spawn(|| twice(f))`), and that form is in scope since Z9a (`e02`, `g01`).

`mid` does not know its callers, but the IR program does. So the R-CODE test of the
spawn asks: is each use of `mid` in the program a direct call whose code argument is a
literal of transparent code? If yes, the spawn has full facts (the second node of Z9a).
If no, R-CODE stays (pending, `TASK_AGAIN`, the facts of main). The test reads only the
IR program, so it is the same in each run of the fixpoint and in each emit context.

No summary part is new. No fact relation is new. No rule of the language is new.

### 3.2 The conditions

R-CODE (templates.rs 7814) matches an app `a` with `a.again && !a.order` and
(`a.via_twice`, or `a.run` with `via_only` or a `via` entry). Today it returns false.
New: it returns false unless `code_clear` holds. `code_clear` needs all of these.

Spawn side (in `task_start`, the body with the spawn):

- S1. The value of the spawn operand is one closure `c0` of the body (`FnVal::Closure`).
- S2. The summary of `c0` has exactly two entries in `runs`: the code (capture `kg`, no
  `via`, not `via_only`, no `result`) and the value (capture `kf`, `via_only`, one `via`
  entry that names `kg`, `after` empty). So the task gives one value to one code, and
  does not run the value itself (issue #78 item 1 stays behind R-CODE).
- S3. The value of capture `kg` at the node is exactly `{FnVal::Param(pg)}`: one
  parameter of a function item `F`. The body of the spawn is the root body of `F` or a
  scope body in it (through scope bodies only). `F` has no type parameter.
- S4. Each app that R-CODE matches is the app of that value. (An app with `via_twice`
  whose code the body knows itself, `mid3(f) { s.spawn(|| inner(|x| {..}, f)) }`, keeps
  R-CODE.)
- The other refusals of `two_runs` do not change: R-MULTI, R-ORDER, R-ONCE, R-REBIND,
  R-INNER, and R-FORK.

Site side (`code_sites::clear(p, tys, F, pg, arg)`, a walk of the IR program):

- C1. Each mention of `F` in the program is the callee of a `Call` terminator
  (`Callee::Fn(F, _)`). A `Const::Fn(F, _)` operand (the item as a value), or `F` in an
  `OnAbort`, is not clear.
- C2. At each such call the operand of parameter `pg` is `move t`, and `t` is a
  `Temp` local of the body whose only assignment in the body is `t = closure cK()` with
  no operands (the test of `transfer::literal_only`), or the operand is
  `Const::Fn(G, [])`.
- C3. Closure `cK` is transparent, or item `G` is transparent.

Transparent code (`code_sites::transparent`):

- T1. A closure with `captures.is_empty()` (a closure in a handled body that passes a
  capability has a `Cap` capture, so it is not transparent: `bat/c_item_row2_bad`,
  `captures [Cap _1]`). Or a function item with a body, no type parameter, and a
  signature with no effect.
- T2. No body is inside its body (no scope, handle, clause, closure, `sim.run` or
  `with_timeout` block): `instantiate::inner_bodies` is empty.
- T3. Each parameter has a function type whose parameters and result are plain data, or
  a plain data type. Plain data is `transfer::ref_free` and `!props::ir_has_fns`.
  The parameter at index `arg` (the one that gets the value) has a function type.
- T4. Each other local (not `Return`, `Env`, a parameter) has a plain data type.
- T5. Each terminator is `Goto`, `Switch`, `Return`, `UnwindExit`, `Unreachable`, or a
  `Call` whose callee is `Callee::Value(copy p)` with `p` a parameter of function type
  and whose arguments are constants or plain data locals. No `Perform`, `Resume`,
  `Spawn`, `Scope`, `Handle`, `Join`, no call of an item, no runtime call.
- T6. No statement mentions a parameter of function type but `Live`, `Dead` and the
  unwind statements. No `Rvalue::Ref`. No `Aggregate(Closure)`. No use of the `Env` local.

So transparent code can do this only: plain arithmetic, `print`, branches, loops with
plain counters, and calls of its function parameters with plain arguments. It can
abort (an arithmetic fault).

Part 2 (optional, a later review can cut it): the operand of C2 can also be
`t = copy u` with `u` a `User` local with one literal assignment, no borrow, no capture
and no upvar local that names it. The rows do not need it. I leave it out of the first
build: a scope body can write a `User` local through an upvar local, and a `ByRef`
capture can too.

### 3.3 Where in the code

- `crates/weft-sema/src/factgen/code_sites.rs` (new, about 200 lines): `clear`,
  `transparent`, `literal_arg`, `fn_uses`.
- `crates/weft-sema/src/factgen/templates.rs`: `two_runs` gets the context of the spawn
  (`em.p`, `em.tys`, `em.sums`, the body, the state, the values of the operand) and
  calls `code_clear` in place of the plain `return false` of R-CODE. `task_start` gives
  it. About 40 lines. The doc comments of both.
- `crates/weft-sema/src/factgen/mod.rs`: `mod code_sites;`.
- `transfer::ref_free` and `transfer::literal_only`: `literal_only` becomes
  `pub(crate)` (one word), or `code_sites` has its own copy.

No change: the IR (`weft-ir`), the verifier, the analysis (`transfer.rs`, `summary.rs`,
`summarize.rs`, `sig.rs`), the interpreter, the fact oracle, `spec/weft.dl`,
`weft-check`, `weft-facts`, `weft-verified`. The caller side stays as it is: the task
run of `f` at the slot of the call, two runs if `via_twice` (the summary of the code:
`transfer::arg_runs`), the worst way of a foreign task (`fork_task`, two starts).

The facts of `mid` now depend on the uses of `mid` in the program. This is the same
kind of choice as the other refusals of `two_runs` (a refused spawn keeps the facts of
main), but the input is the whole IR program and not only the apps. The result is a
pure function of the program.

## 4. Soundness

Claim: with S1 to S4 and C1 to C3, the facts of the program are full.

1. The value of parameter `pg` of `F` at run time is always one of the literal closures
   or items of the call sites: C1 says that each activation of `F` comes from a direct
   call in the program, C2 says what its code argument is (a temporary with one literal
   assignment holds that literal), S3 says that the task runs that parameter.
2. Transparent code has no captures (T1), so its frame names no place of another frame.
   It gets no reference: its parameters and the results of its parameters are plain (T3),
   it performs nothing and calls no item (T5), it makes no reference (T6). It does not
   keep, give on, give back or spawn the value (T5, T6, T3: unit or plain result). So the
   state of the code that `f` can change, or that the code reads after `f`, is empty: P1
   and P2 cannot occur. The body of the code is checked by its own facts, and these are
   complete because nothing outside can reach its locals.
3. So the run of the task is: `f` runs n times, one after the other, on the task, with
   plain code between. This is the item form `s.spawn(|| twice(f))`. In `mid`: the two
   nodes of the spawn (Z9a) with both apps in the worst way. In the caller: the slot of
   `g` has no accesses, and the slot of `f` has one run, or two runs if the summary of the
   code runs its parameter more than once (`via_twice`: B1 of review round 1 of Z9a),
   in the worst way of a foreign task. These facts are more strict than the facts of the
   item form (the same nodes, with `fork_task` and two starts). S2 keeps one value (no
   P3). C1 keeps each caller known (no P4).
4. The fact oracle. A3 at `x()` in the code: the frame of the code names no place of
   `f`, so nothing is left to cover (`p/n1`: passes on main). A3 at `g(f)` in the task
   closure: the app of code of a caller has `caller_reads`. The task cover of Z9a leaves
   `opaque(T)` out for a place behind a parameter. The rows passed `fo.sh` in the first
   build of Z9a.

What I cannot prove at the desk: that the facts of the caller do not change when the
spawn of `mid` gets its second node (the summary of `mid`: `Run::task_seq`). The first
build of Z9a had this state and its gates passed on both rows. The build must run each
bad twin of section 6 again: each must be rejected in scope.

## 5. Adversarial variants

| Variant | Result | Why |
| --- | --- | --- |
| Two runs, a loop in the code (`\|x\| { x(); x() }`, `while`) | full facts | `via_twice`: two runs at the slot; W0502 and W0301 found (`bat/f6_g2`, `f2_g2`, `f5_g2`) |
| A `for` loop in the code | refusal | an `Iterator` local is not plain (T4); can be added later |
| The code holds a reference across the run (`fo11`, `i01`) | refusal | captures (T1) |
| The code reads or writes a capture around the run (`b6_t`, `t3`, `i01_ok`) | refusal | T1 |
| The code gets a reference from an operation (`bat/a13`) | refusal | `Cap` capture (T1), `Perform` (T5), local not plain (T4) |
| A perform in the code, a perform between two runs | refusal | T5 |
| A perform of the value through a handler of `main` (`bat/a09`, `c_item_row*`) | rejected | W0314, as today |
| A `multi` resume: the spawn after a `multi` perform | refusal | R-MULTI, not changed |
| The call of `mid` in a `multi` handled body | full facts | the re-entry of a call node, as for each call |
| Tasks and scopes in the code | refusal | T2, T5 |
| Two tasks of `mid`, a spawn in a loop | full facts | `TaskHow::twice`; W0405 (`bat/m_g_two_tasks_bad`) |
| Another task of `main` that writes the place (`bat/a04`) | rejected | W0405 |
| `mid` writes while the task runs (`c09_cc_during`, `j01_again_bad`) | rejected | W0405, as today |
| A reference or an `rc` handle of `main` into what `f` changes (`bat/f4`, `f11`, `f13`) | rejected | W0301 |
| A reference of the task closure of `mid` into a parameter (`bat/m_a`) | rejected | W0312 at `main` |
| Recursion: `mid` calls itself | refusal | the site in `mid` has a parameter as code (C2) |
| A recursive item as code | refusal | T5 (a call of an item) |
| The code from a field, a `Vec`, a result, a variable | refusal | C2 |
| `mid` as a value, `mid` given to another function (`bat/a12`, `a12b`) | refusal | C1 |
| A caller that gives its own parameter on (`bat/a12c`) | refusal | C2 |
| Two call sites, one with captures (`bat/a14`) | refusal | C3 at the second site |
| Two values `g(f, h)` (`p/v3`) | refusal | S2 |
| The task also runs the value itself (`bat/a15`) | refusal | S2 (`via_only` is false) |
| Abort and unwind in the code or in the value | full facts | the code of a caller in `mid` is the worst way (`may_abort`); a linear value into the task is the form `e11_linear` |
| `with_timeout`, `sim.run`, `sim.clock.advance` in the code | refusal | T2, T5 |
| The same in the value `f` | as today | the value is a normal app; the late-timeout class of #78 is not new |
| A `fork` branch | refusal | R-FORK |
| The spawn in a closure body or a clause of `mid` | refusal | S3 |
| A generic `mid`, a generic item as code | refusal | S3, T1 |
| A library: a `pub` `mid` with callers in another package | as today | the check of the other program reads its own call sites; with no body of `mid` it has the worst way of a foreign function, as today |

## 6. Probes to write first (`tests/gate/probes/fixes/r0zrcode/`)

In scope with the stage (the bad twin is rejected in scope, the clean twin has no
error and passes `fo.sh`):

- `k01_code_once_ok`, `k01_code_once_bad` (`|x| x()`; the bad twin: `mid` writes while
  the task runs, W0405).
- `k02_code_twice_ok`, `k02_code_twice_bad` (`|x| { x(); x() }`; a `once` value, W0502).
- `k03_code_loop_ok`, `k03_code_loop_bad` (a `while` loop; the first run ends a
  reference that the second run reads, W0301).
- `k04_item_code_ok`, `k04_item_code_bad` (`mid(twice, f)`; W0502).
- `k05_value_writes_ok`, `k05_value_writes_bad` (`f` pushes; the old pipeline rejects
  the clean twin, W0403 and W0405: `lost-clean`; the bad twin: a reference of `main`
  across the call, W0301).
- `k06_two_sites_ok` (two transparent sites).
- `k07_other_task_ok`, `k07_other_task_bad` (a task of `main`; W0405).
- `k08_two_tasks_ok`, `k08_two_tasks_bad` (two spawns in `mid`; W0405).

Refusal probes (the stage keeps `TASK_AGAIN`; each bad twin faults and the old pipeline
rejects it):

- `r01_code_capture_use_ok`, `r01_code_capture_use_bad` (P2, `b6_t`).
- `r02_code_variable_ok` (`let g = ...; mid(g, f)`, part 2).
- `r03_item_value_ok`, `r03_item_value_bad` (`let m = mid`).
- `r04_pass_on_ok`, `r04_pass_on_bad` (`outer`).
- `r05_two_sites_bad` (one site with captures).
- `r06_two_values_ok`, `r06_two_values_bad` (P3).
- `r07_also_direct_ok` (the task also runs `f`).
- `r08_code_for_ok` (a `for` loop), `r09_code_nested_ok` (`|x| { let k = || x(); k() }`).
- The existing `i01_code_ref_across_param_bad`, `_ok` stay refusal probes (P1).

A corpus program `tests/programs/2NN_code_on_task.wf` with `//~` markers (a clean case
and a bad case of `k02`), and its IR text.

## 7. Files that change

- `crates/weft-sema/src/factgen/code_sites.rs` (new), `factgen/mod.rs` (one line),
  `factgen/templates.rs` (`two_runs`, `task_start`: lines 7534 to 7870),
  `analysis/transfer.rs` (`literal_only` visibility only).
- Tests: `crates/weft-sema/tests/analysis_units.rs` (`r0z9a::` test at 4536, new
  `rcode::`), `crates/weft-sema/tests/scope.rs` (930 to 942: `j01_again_ok` is the example
  of R-CODE there; take `i01_code_ref_across_param_ok`), `crates/weft-interp/tests/fact_oracle.rs`.
- Probes and corpus: `tests/gate/probes/fixes/r0zrcode/`, the comments of
  `r0f/c09_cc_during_ok.wf`, `r0j/j01_again_ok.wf`, `r0z9a/e03_param_g_ok.wf`,
  `r0z9a/g05_param_code_ref_ok.wf`; `tests/programs/2NN_code_on_task.wf`,
  `crates/weft-sema/tests/ir_corpus/`.
- Gate: `tests/gate/ledger.toml`, `manifest-tier1.tsv`, `oracle-ir.tsv`,
  `oracle-ast.tsv`, `baseline-tier1.jsonl`.
- Docs: `docs/ir.md` 6.4 (the Z9a paragraph), `docs/plan/core-ir.md`,
  `docs/plan/r0z-census.md`, `docs/plan/handoff.md`.

## 8. The other way: the root fix of #101 (not this stage)

Full facts for code with captures need two things.

- (a) The frame state of the code across a run of its parameter. Either a new summary
  part `Run::held` (the interface places that a live reference of the frame points into
  across the run node of the value; it needs a liveness pass and a synthetic reference
  variable at the node of the caller, so that the Datalog rules give W0301), or the
  values of a closure parameter at its run node (the fix that #101 names; it needs the
  value sets of the parameters of a closure of the component, through `Run::via` of the
  callees). The second form also satisfies A3; the first form needs a change of the
  summary oracle.
- (b) The order of the code and the value in a task: the caller must apply both apps at
  the two task nodes of one slot (as `Main` and `Ret` of a plain call), not in two slots.

This is size L with a design review. It changes facts of programs in scope on main
(each closure that runs a function parameter), in both tiers. It also rejects
`p/e1b`, which the old pipeline accepts and which faults. Stage C16 (R-VCODE) has the
same root. I do not propose it here.

## 9. Size, risks, decisions

Size: S to M.

Risks:

- The facts of the caller with the second node in `mid` (section 4, last paragraph).
- An emit context whose IR program does not have each body (a copy, a probe run): the
  walk then sees fewer uses. The build must check that `em.p` is the whole program in
  each context of `task_start`.
- The gate pins of four probes change (comments).
- Three review rounds of Z9a found faults in this form. The reviewers will attack T1 to
  T6 and C1, C2.

Decisions of the user:

- D1. This design keeps #101 open and keeps R-CODE for code with captures
  (`i01_code_ref_across_param_ok` keeps the fallback). Is that enough for the stage, or
  is the root fix of section 8 wanted first?
- D2. `k05_value_writes_ok` and its kind go from `fb-reject` to in scope with no error
  (old W0403, W0405 on a clean program). They need `lost-clean` ledger entries with the
  signature of a reviewer.

## 10. Rows

Close: 93, 94. Also out of the fallback: `fixes/r0z9a/e03_param_g_ok`,
`g05_param_code_ref_ok` (not census rows). Stay: `i01_code_ref_across_param_ok`
(R-CODE: captures), and each refusal probe of section 6.
