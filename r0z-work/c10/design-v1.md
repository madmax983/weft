# Stage C10: the re-entrant parameter of a recursive higher-order function

Row 105 of tier 1 (`tests/gate/probes/verify/review_core/Core_S2/probes/crash/c10.wf`) and
its copy in tier 2. Main is 565a57e. The binary: `/home/user/weft-work/main/bin/weft-main`.
The probe drafts: `/home/user/weft-work/c10/p/` (`r_*`: the recursive form with a counter,
`u_*`: the same caller with the form of two levels, no recursion; `v_*`: shapes; `x_*`: checks).

```
fn y(f: fn(fn())) { f(|| y(f)) }
fn z() { y(|g| g()) }
```

## 1. The real cause

`check --reasons`: one note, `pending: ... a function value that a function value of a
callee runs as a task, with no nested slot ...` (`NESTED_TASK_RUN`). `y` alone gives it
(`p/y_only.wf`); `z` adds no reason.

The census says "the worst case of a recursive callee". That is close, but the mechanism is
this (from `analysis/transfer.rs`, `apply_value` and `apply_runs`, and `callgraph::infer`):

1. The fixpoint starts at the empty summary, not at a worst case (`callgraph::infer`, "the
   start: the stated row, or an empty row").
2. Round 1. At the node `f(c0)` (`c0 = || y(f)`) the callee is `FnVal::Param(0)`: code of a
   caller with `Given::Args`. The loop over `reach` (the function values that the arguments
   reach: `c0`, and `Param(0)` through the capture of `c0`) gives `Param(0)` a second app
   with `RunOf { task: true, maybe: true, via_only: true }`: the code can run each value that
   it gets, in the worst way. `summarize::apply_hows` makes it `foreign`. So `S1(y).runs[0]`
   = the direct plain run, joined with a task run in the worst way.
3. Round 2. The call `y(f)` in `c0` applies `S1`: an item slot (R0f) for the capture `f`.
   The summary of `c0` then has `Run { capture 0, task: true }`. (`y` gives a closure to
   code of a caller, so its summary has `lends` or `puts`, `c0` is `task_unsafe`, and the
   node makes `c0` a task of the value slot too. The design does not depend on that.)
4. At the node `f(c0)`, `apply_runs` at depth 1 sees a task run of `{Param(0)}`:
   `task && depth > 0 && nested_now.is_none() && fns.iter().any(|f| !Unknown || busy)`.
   `Param(0)` is not `Unknown`, so the node notes `NESTED_TASK_RUN`. `nested_how` gives no
   slot: the callee is a function value, not an item (R-NODE).

So the task is not in the source. It is the slot of the recursive call in the closure that
the code gets, and the slot comes from the worst way that the same node gives the same
parameter. Evidence that recursion is only one way to get there:

| Probe | Form | Main |
| --- | --- | --- |
| `p/norec.wf` | `f(\|\| w(f))`, `w` runs nothing | no reason |
| `p/norec2.wf` | `f(\|\| f(\|\| print(1)))` (a plain run in the closure) | no reason |
| `p/v_1_nonrec_callee.wf` | `f(\|\| w(f))`, `w(f) { f(\|\| f(\|\| ())) }` (the summary of `w` has the worst way) | NESTED |
| `p/v_12_plain_rec.wf` | `f(\|\| ()); y(n - 1, f)` (recursion outside the closure) | no reason |
| `p/y_only.wf` | `f(\|\| y(f))` | NESTED |

No second reason: `--reasons` lists each note, and a skipped note changes no state of the
analysis.

## 2. What review round 1 of Z9c-C found, and the lesson

Part 4 of the first build took "a quiet task run of a value of the interface in a value
that code of a caller runs" on the path of `Unknown` (no note). That class is much larger
than c10.

- H1 (`h1_w16`, `w30`, `w32`, `w33`, `w35`, `w37`, `w38`, `w40`, `w41`; clean `w38_ok`,
  `w39`): `mid(f, k) { f(|| one(k)) }`. The closure runs ANOTHER parameter `k` as a real
  task (`one` spawns it). The summary of `mid` has `f` as a plain run, so no guard stops a
  caller whose `f` has a writer task of its own. The summary lost the race of the code with
  the task.
- H2 (`h2_g06`, `f03`, `f03d`, `f03f`, `f03h`, `f03i`, `f03l`, `g02`; clean `f03c`, `g05`):
  the note went away, and rule E with it. An error of rule E is in `IrFacts::z1`, and
  `weft-check::driver::check_pending` is the only place that reads `z1`. A program with no
  pending note never gets the W0502 of rule E.

Two lessons shape this design:

- L1. Do not trust the precision of the worst way. `apply_hows` says it: "Two tasks of one
  value and the changes of the code itself are not in the facts". The design must be sound
  with no use of the how.
- L2. A W0502 of rule E exists only while the program is pending. Each `once` value on the
  path must keep a pending note.

New facts from the main binary that the design must respect (the form of two levels,
`fn y(n, f) { f(|| f(|| print(n))) }`, is in scope on main, so it shows what the summary
"direct run + worst way" gives a caller):

| Probe (`p/`) | Caller value | Main, two levels | Main, recursive |
| --- | --- | --- | --- |
| `u_b6_once_bad` | `\|g\| { take(v); g() }` (`once`) | HOLE (no W0502, the oracle faults) | both-reject (rule E) |
| `u_c5_wrap_once_bad` | a wrapper of a `once` closure | HOLE | both-reject |
| `u_c6_value_once_bad` | `let yy = y; yy(2, ..)` | HOLE | both-reject |
| `u_c1_kept_reader_ok` | `\|g\| { print(k); g() }` (`Kept` capture) | nofault, but the FACT ORACLE FAILS (summary oracle A3: in `main` at `g()`, "a callee makes a read of `k`, and the run node has no `reads_at`") | fallback |
| `u_a1`, `u_c2`, `u_c8`, `u_d2`, `u_d4`, `u_d5`, `u_d6` | a closure with no capture | nofault, fact oracle ok | fallback |
| `u_a2`, `u_b5`, `u_b7`, `u_b8` | a `ByRef` capture | fallback `TASK_RUN` | fallback |

The three HOLE rows and the A3 failure are old gaps of main in the form of two levels
(issues #78 and #101). They are not in a census row. They show that the summary alone does
not protect a caller: a value that the callee runs again from inside its own argument
(re-entry) loses a W0502, and its reads are not at the node `g()` of the value. So a plain
"skip the note" makes the recursive form a HOLE (`r_b6`) and a fact-oracle failure
(`r_c1`). The design below has a rule on each side.

## 3. The design

Name: the re-entrant parameter (R-SELF). No new language rule, no new fact relation, no
rule of `spec/weft.dl`, no IR change, no change of the interpreter, the fact oracle or
`weft-verified`.

### 3.1 The summary part `reentry`

`Summary::reentry` and `Inferred::reentry`: `BTreeSet<u32>`, the parameters of a function
item whose value the body gives a closure that calls the function again with the same
value (the self form). The join is the union (as `forks`, `drops`, `holds`:
`sig.rs` near line 727, `summary_of` near 1130, `callgraph.rs` 180, 250 and 550). A growth
of the part is a growth of the summary, so the worklist runs the callers of the component
again. `to_effect_sig` does not read it (no change of a signature).

Why a summary part and not a thread-local set as `NESTED_ONCE`: a caller in the same
component can run before the node sets the mark, and nothing runs it again. The part is
monotone, and the fixpoint handles the order.

### 3.2 The definition side: no note at the self form

In `apply_value`, branch `FnVal::Param(i)` with `Given::Args` at depth 0 and no `op`: before
the loop over `reach`, `self_code(cx, r, i, args, callee)` gives `Some((g, k))` for the self
form. The loop sets `apps.self_code = Some(SelfCode { param: i, closure: g, capture: k })`
only around `apply_value(Closure(g), .., depth + 1, ..)`.

In `apply_runs` at the note site (transfer.rs 5567): rule E stays as it is (`nested_once`
when `run_many || OUTER_MANY > 0`). Then, if `depth == 1`, `apps.self_code` is set, the run
is `capture k`, and `fns == {Param(i)}`: no `note_pending`; `note_reentry(i)` (a
thread-local, taken in `callgraph::infer` after `emit_parts`, beside `take_errors`). Else
the note of main.

`self_code` (all conditions; each one is structural or a value set of the state, none is a
how):

- R-SELF-ROOT: the node is in the root body of a function item `Y` (`BodyKind::Fn`), not in
  a cycle of that body (`cx.cycles.has`). So no scope body, no `sim.run` or `with_timeout`
  block, no handled body, no clause, no branch of a `fork`: no task of `Y` is active at the
  node, and no local handler is on the stack.
- R-SELF-PLAIN: parameter `i` has a function type that is `plain_param` (`ref_free`, and
  its result has no function type). Each other parameter and the result of `Y` are
  `ref_free` with no function type (`!ir_has_fns`). So `Y` gets no reference, no `rc`
  handle, no scope, no type parameter and no second function value.
- R-SELF-ONE: the values of the callee operand are exactly `{Param(i)}`. The node has one
  argument, and its values are exactly `{Closure(g)}` with `maker(g) == r.body`, `g` not
  `once`. `one_flow(p, r.body, g, None)`: the literal of `g` goes into one local, and the
  node is its only read.
- R-SELF-CAP: capture `k` of `g` is `Kept`, its source is the local of parameter `i` with
  no projection. Each other capture of `g` is `Kept`, of a `ref_free` type with no function
  type.
- R-SELF-CALL: the body of `g` has no body inside it (`inner_bodies` is empty) and no cycle.
  Its only terminator outside the cleanup blocks that is not `Goto`, `Switch`, `Return` or
  `Unreachable` is one `Call` with `Callee::Fn(Y, _)`. Argument `i` of that call is
  `Copy(env.k)`, and it is the only read of `env.k` in the body.
- R-SELF-QUIET (the summary of `g`, which holds the summary of `Y`): `runs.len() == 1`,
  `tasks` empty, each `performs` is of `Async`, `waits` empty, not `multi`, not
  `unknown_multi`.

The facts of `Y` do not change: they are the facts that main makes for the pending program
(the run of the code and of the closure at the node).

### 3.3 The use side: only an inert value

`inert_value(cx, v)`: `FnVal::Closure(c)` with no capture, not `once`, or `FnVal::Item`
whose summary has an empty `reentry`; and for the summary: not `task_unsafe` (no `muts`,
`lends`, `puts`), not `local_reads` (no `reads`), `tasks` empty, each `performs` of
`Async`, `waits` empty, not `multi`, not `unknown_multi`, not `pins`, `put_fns` and `stores`
empty. Each other value is not inert (`Made`, `Param`, `ParamResult`, `Capture`, `Unknown`,
an empty set).

In `call_out`, before `apply_runs`, for each `i` of `summary.reentry`
(`reentry_args(cx, r, f, &summary, args)`):

- (A) the self call: the node is the call of R-SELF-CALL in the body of the closure of
  `self_code` (a check of the form only, no value set). No note.
- (B) each value of `reach_fns(args[i])` is inert. No note.
- Else `note_pending(NESTED_TASK_RUN)`: R-SELF-VALUE. Rule E (`once_to_nested`) and the
  `Later(TASK_RUN)` of `apply_runs` stay as on main, so the output of main does not change.

R-SELF-ESCAPE: an operand `Const::Fn(Y, _)` of a function with a non-empty `reentry` (the
item as a value: `let yy = y`, an argument, a field) notes `NESTED_TASK_RUN` where
`transfer::operand` makes the value. So each use of the summary of `Y` is a direct call, and
`FnVal::Unknown` never stands for `Y`.

The text of `NESTED_TASK_RUN` does not change ("... or another refused form").

## 4. Soundness

### 4.1 The worst case of the recursion, and the fixpoint

Let `T` be one round of the component of `Y` and `S0` the empty summary. With main:

- `S1 = T(S0)`: `runs[i]` = the direct plain run of the node, joined with the worst way of
  code of a caller for each value that the argument reaches (step 2 of section 1). This
  entry does not depend on the summary of `g`.
- `S2 = S1 ⊔ T(S1)`: the self call in `g` has a slot for `env.k`, so `g` runs the capture as
  a task. At the node, the apps of `g` and of `Param(i)` are the same apps as in round 1
  (the task flag of the inner run only makes the note). If `g` is `task_unsafe` now, the
  apps are in the value slot of the argument, and `runs[i]` also gets the how of that window
  (`thread`, `twice`). Each part only grows, by the join.
- `S3 = S2 ⊔ T(S2) = S2`: the parts are finite, and the next round adds nothing.

The design changes two things in this sequence: the note is not made, and `reentry` gets
`i` in the first round where `g` runs the capture as a task (one more growth, one more
round). A note is not a part of the state, so the least fixpoint of the other parts is the
fixpoint of main, and the iteration ends as on main. The worst case of the recursion is
thus exactly: "`Y` runs `f` one time as plain code, and each run of `f` can run `f` again,
from inside its own argument, as often as `f` runs that argument, on the stack or task
where `f` runs it".

The proof does not use the how of that summary (lesson L1). It uses an invariant of the
activation tree, which holds at each depth of the recursion:

- I1. An activation of `g` starts only while the activation of `Y` that made it waits at the
  node. Reason: `g` goes only to the node (R-SELF-ONE), and the value that gets it is inert:
  it has no capture and no `puts`, so no place holds `g` after the call; its tasks are on
  its own scopes, `sim.run` or `with_timeout` (a scope of a maker needs a scope capture, and
  it has no capture), so they end before it returns.
- I2. An activation of `Y` other than the first is the callee of the self call of an
  activation of `g` (R-SELF-ESCAPE, and rule (A) is the only use with a value that is not
  inert).
- I3. The places of an activation: `Y` touches its own frame and its plain arguments by
  value (R-SELF-PLAIN, R-SELF-ROOT); `g` reads the `Kept` cells of its maker frame, which
  nothing writes after the capture, and its own frame (R-SELF-CAP, R-SELF-CALL); the value
  touches its own frame only (inert).
- I4. No activation performs an operation of an effect other than `Async` (R-SELF-QUIET
  for `Y` and `g`, inert for the value), so no clause of a caller runs in the tree.

Induction over the depth of the tree: by I3 two activations share a place only if it is a
`Kept` cell that several activations of one `g` read, and by I1 its frame is live. Reads do
not race, no reference dangles, nothing moves twice (`g` is not `once`, the value is not
`once`). The claim holds for each depth with the same proof, so it holds for the least
fixpoint (the Kleene limit over the depths). So: (a) the facts of `Y` are complete for `Y`:
no place of `Y` can conflict at the node, whatever the how of the inner task is; (b) at a
call with an inert value, the caller has no place that the callee or the value can reach,
so each how of the slot is sound; (c) each other value keeps the pending rule of main.

### 4.2 The two findings of review round 1

- H1 (the lost race; `fixes/r0z9cc/h1_w16`, `h1_w30`, `h1_w32`, `h1_w33`, `h1_w35`,
  `h1_w37`, `h1_w38_lib_style_bad`, `h1_w40`, `h1_w41`; clean `h1_w38_lib_style_ok`,
  `h1_w39`). Each one has `mid(f, k) { f(|| one(k)) }`: the task value is `Param(1)`, the
  code is `Param(0)` (R-SELF-ONE and the test `fns == {Param(i)}` fail), `mid` has a second
  function parameter (R-SELF-PLAIN fails), and the call in the closure is not a call of
  `mid` (R-SELF-CALL fails). The node keeps `NESTED_TASK_RUN`. `c08_rec_ref_*` and
  `c09_code_spawns_*` of the first build: the closure has a scope and spawns `k`
  (R-SELF-CALL, R-SELF-PLAIN): the same. The class inside the self form (the code has a
  task or a write of its own while the value runs again: `p/r_b1`, `r_b2`, `r_b3`, `r_b5`,
  `r_b9`) has a value with a capture: not inert, R-SELF-VALUE, and main's `TASK_RUN` too.
- H2 (the lost W0502; `h2_g06`, `h2_f03`, `h2_f03d`, `h2_f03f`, `h2_f03h`, `h2_f03i`,
  `h2_f03l`, `h2_g02`; clean `h2_f03c`, `h2_g05`). The node that had the note is a call of
  the item `run1`, `sim.run` or `with_timeout` (not `FnVal::Param` with `Given::Args` at
  depth 0), or it is in a block body (R-SELF-ROOT); the task value is not the code. The node
  keeps the note and rule E. The class inside the self form (`p/r_b6`, `r_c4`, `r_c5`,
  `r_c6`): a `once` closure has a capture, so it is not inert, the caller keeps the pending
  note, `check_pending` reads `z1`, and the W0502 of `once_to_nested` rejects as on main
  (lesson L2). The code of rule E does not change.

The unit test `the_probes_of_review_round_1_keep_the_reason_of_main` stays as it is.

### 4.3 Adversarial variants

"Main" = the verdict of `ev.sh` with the main binary on the recursive form (`p/r_*`).

| Variant | Probe (`p/`) | Main | Design | Why |
| --- | --- | --- | --- | --- |
| c10, no `main` | `c10.wf` | fallback, clean | full facts, clean | the self form; `z` gives an inert closure |
| the value runs `g` one time, two times | `r_a1`, `r_d5` | fallback, nofault | full facts | inert |
| the value spawns `g` two times | `r_c2`, `r_d6` | fallback, nofault | full facts | inert; I1 |
| `sim.run` around the call, `with_timeout` around it | `r_c8`, `r_d4` | fallback, nofault | full facts | inert |
| abort in the value | `r_d2` | fallback, nofault | full facts | no place to unwind over |
| a `once` value | `r_b6` | both-reject W0502 | the same | R-SELF-VALUE + rule E |
| `once` through a pass-on function | `r_c4` | both-reject | the same | the value of `mid` is `Param`: not inert at `y(2, f)` |
| a wrapper of a `once` closure | `r_c5` | both-reject | the same | capture: not inert |
| the item as a value | `r_c6`, `v_10` | both-reject, fallback | the same | R-SELF-ESCAPE |
| a reader (`Kept` capture) | `r_c1` | fallback, nofault | fallback | R-SELF-VALUE (A3, #101) |
| a `ByRef` reader, a reference across `g()` | `r_a2`, `r_b5_ok`, `r_b5_bad` | fallback, held | the same | R-SELF-VALUE and `TASK_RUN` |
| the value writes while it spawns `g`; a writer task and `g()` | `r_b1`, `r_b2` | held (old W0405, W0403) | the same | the same |
| a task of a scope of the maker | `r_b3` | held (old W0401) | the same | a scope capture |
| a task of the caller writes, the value reads | `r_b9` | held (old W0405) | the same | capture |
| a perform to a local handler, `multi` | `r_d1` | W0314 by both | the same | a `Cap` capture: not inert, pending |
| `sim.clock.advance` in the value | `r_d3` | fallback (`TASK_RUN`) | the same | `task_unsafe` |
| the closure runs another callee with the worst way | `v_1` | NESTED | NESTED | R-SELF-CALL |
| mutual recursion | `v_2` | NESTED | NESTED | R-SELF-CALL |
| a second run in the closure | `v_3` | NESTED | NESTED | R-SELF-CALL (two reads) |
| two closures | `v_4` | NESTED | NESTED | R-SELF-ONE |
| a second function parameter | `v_5` | NESTED | NESTED | R-SELF-PLAIN |
| the node in `sim.run` | `v_6` | NESTED | NESTED | R-SELF-ROOT |
| the node in a loop | `v_9` | NESTED | NESTED | R-SELF-ROOT (cycle) |
| the recursion gets a wrapper `\|h\| f(h)` | `v_11` | NESTED | NESTED | R-SELF-CALL |
| a reference or `rc` parameter of `Y`, a struct with the function | to write | NESTED | NESTED | R-SELF-PLAIN, R-SELF-CAP |
| `Y` performs a user effect | to write | NESTED | NESTED | R-SELF-QUIET |
| a `Vec` of values, a value of an operation | to write | fallback | fallback | not inert (`Unknown`) |

No row goes to HOLE and no row goes from nofault to FP-IR: each row that comes into scope
has an inert value, and the form of two levels with the same caller is in scope on main
with no error and no fact-oracle failure (`u_a1`, `u_c2`, `u_c8`, `u_d2`, `u_d4`, `u_d5`,
`u_d6`).

## 5. Probes to write first (`tests/gate/probes/fixes/r0zc10/`)

In scope, clean: `s01_counter_ok` (`r_a1`), `s02_spawn_twice_ok`, `s03_sim_ok`,
`s04_timeout_ok`, `s05_loop_caller_ok`, `s06_caller_task_ok`, `s07_abort_ok`,
`s08_pure_row_ok` (c10 with `fn main() { y(|g| ()) }`), `s09_closure_param_ok`
(`f(|m| y(m, f))`).

Use side, refused (R-SELF-VALUE, R-SELF-ESCAPE): `r01_once_bad` / `r01_once_one_run`
(`r_c9`: W0502 by both pipelines on main too), `r02_ref_across_bad` / `_ok`,
`r03_writer_task_bad` / `r03_reader_ok`, `r04_spawn_g_write_bad` / `_read_ok`,
`r05_maker_scope_bad`, `r06_pass_on_once_bad` / `r06_pass_on_ok`, `r07_wrap_once_bad`,
`r08_item_value_once_bad` / `_ok`, `r09_cap_multi_bad`, `r10_caller_task_bad`,
`r11_vec_of_values_ok`.

Definition side, refused (the note stays in `Y`): `n01_other_callee_ok`, `n02_mutual_ok`,
`n03_extra_run_ok`, `n04_two_closures_ok`, `n05_two_fn_params_bad` / `_ok` (the H1 form
with the recursion), `n06_sim_node_ok`, `n07_loop_node_ok`, `n08_wrapper_rec_ok`,
`n09_ref_param_bad` / `_ok`, `n10_closure_also_called_ok`, `n11_user_effect_bad` / `_ok`,
`n12_root_also_recurses_ok`, `n13_byref_capture_bad`.

Unit tests (`analysis_units`, `r0zc10::`): c10 has no reason (fails with the fix off);
the summary of `y` has `reentry == {0}`; each refusal probe keeps `NESTED_TASK_RUN`;
`r01` has the W0502 of rule E. `scope.rs`: c10 has full facts.

## 6. Files

`crates/weft-sema/src/analysis/transfer.rs` (`apply_value`, `apply_runs`, `call_out`,
`operand`; new `self_code`, `inert_value`, `reentry_args`, `note_reentry`/`take_reentry`),
`analysis/summary.rs`, `analysis/sig.rs`, `analysis/callgraph.rs`, perhaps
`factgen/mod.rs` (the other callers of `emit_parts` drain the thread-local),
`crates/weft-sema/tests/analysis_units.rs`, `tests/scope.rs`, the probes, the pins of the
gate (`manifest-tier1.tsv`, the oracle caches, the baseline), `tests/gate/ledger.toml` if
sigdiff asks for a `sig` entry, `docs/ir.md` (6.4, the paragraph of part 4, and 6.7),
`docs/plan/core-ir.md` ("C10 as built"), `docs/plan/r0z-census.md`, `docs/plan/handoff.md`.

## 7. Risks

- The fact oracle on the probes `s01` to `s09` (c10 itself has no `main`). The evidence is
  the form of two levels only. The closure body has an item slot for a capture that is a
  value of the interface; no program in scope on main has that with a run.
- Sigdiff for `y` and `z` when c10 comes into scope: a `sig` entry can be necessary.
- R-SELF-QUIET reads `multi` of the closure. A program with a `multi` operation makes code
  of a caller `multi` (`sig::fn_multi`), so `Y` keeps the note there. c10 has no effect.
- A declared row: `stated` (`callgraph.rs` 180, 250) must copy `reentry`.

## 8. Old gaps of main found here (not in scope of the stage)

- #78, item 1 (the same root: `sig::join_via` sets `via_only` to false when one run is
  direct, and the O2 rule drops `many` of a foreign run): `p/u_b6_once_bad.wf`,
  `u_c5_wrap_once_bad.wf`, `u_c6_value_once_bad.wf`. A function that runs `f` and gives `f`
  a closure that runs `f` again (no recursion) loses the W0502 of a `once` value. HOLE on
  main. This form is not in the issue text: a comment there can name it.
- #101 (the A3 gap of a run node of a parameter in code of a caller):
  `p/u_c1_kept_reader_ok.wf`: summary oracle A3 at the node `g()` of the value that the
  callee runs again. A fix of #101 lets R-SELF-VALUE take a value that only reads.
