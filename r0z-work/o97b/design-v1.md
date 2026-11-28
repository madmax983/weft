# O97B design: the row of a function value that a callee runs has no destination (cause B)

Base: main 565a57e, binary `/home/user/weft-work/main/bin/weft-main`. Design only: no file of
the repository changed, cargo did not run. Probe drafts: `o97b/p/` (cause B and the precision
side), `o97b/pf/` (the aggregate forms: struct field, enum, Option, Vec, ...). Scans:
`o97b/scan/` (`form.py`, `twin.py`, `esc.py`, `irscan3.py` and their outputs). Some drafts in
`o97b/p/` (`va_*` to `vz_*`, `so_*` to `ss_*`, `row.sh`) come from the earlier scout; I ran
them again on main (section 1.3). Scope change of the coordinator: the struct-field form is
part of this work (section 1.4, result: the same root, so it is part of O97B; no O97C).

## 0. The answer in short

- One root for every variant. At a call in the handled body of a local handler of effect E,
  the callee runs a function value (an argument, or a value inside an argument) that
  performs E with the handlers of the run node (a function item, or code of a caller). The
  analysis knows the value and applies its summary at the call (`RunKind::Run`), but the
  facts have no destination for the row of that value. `apply::main` pushes
  `escapes_at(ret, E)`, and no clause of the local handler runs at the node. For code of a
  caller with no stated row the analysis gives no fact at all at the node.
- The fix has two parts that must ship together:
  (a) destinations: `frames::reach` (both arms, `Callee::Fn` and `Callee::Value`, and the
  intrinsic `with_timeout`) gets the local handlers of the effects that an argument can
  perform with the handlers of the run node; `clause::note_cap_apps` makes such a handler
  active when an applied run summary performs its effect through the row (or is code of a
  caller with an open row);
  (b) precision: a new must part `Run::handled` (the effects that a local handler of the
  callee serves around each run of the value). Without (b), clean programs that main
  accepts get a new false W0301 (`q1_callee_handles`, `s6`, `s8`, `s10`, `s12`, `s14`,
  `s17`, `f14`).
- Blast radius on the tiers: the form is almost absent. Tier 1: 0 clean in-scope programs
  get an active new destination; 1 rejected program has the form (`f3_indirect`, stays
  rejected). Tier 2 (sample of 300 of the 460 files with the form): 0. So no `fixed` row and
  no new false positive is predicted in the tiers; the evidence of the fix is the probe set.
- Cause B is NOT #101 seen from the callee side (section 6).
- Size L (one stage, two steps, one PR). Decisions of the user: section 7.

## 1. The exact gap

### 1.1 The smallest program, and its facts

`o97/p/nr2_bad.wf` (in the brief). `check`: 0 errors, `--reasons`: no reason. `--facts=old`:
W0301 at line 12. Run: a read of a freed cell on both engines.

`weft-main facts nr2_bad.wf outer`, the facts of the handled body (IR: `_6 = const work`,
`_5 = call apply(move _6, const 1u64) / e1`; `_6: fn(u64) -> () / main.Tick`):

```
cfg_edge(n29, n34).  cfg_edge(n34, n19).  cfg_edge(n34, n35).  cfg_edge(n35, n40).
escapes_at(n35, "main.Tick").     // n35 = Ret node of the call `apply`
may_abort(n34).
handler(h0, "main.Tick").
// no performs_at at n34, no clause run of h0 at n34
```

The twins on main:

| Twin | Facts at the call | Verdict |
| --- | --- | --- |
| `p/tw_direct_bad.wf` (`work(1)`) | `performs_at(n26, c0)` | W0301 |
| `p/tw_closure_bad.wf` (`apply(\|n\| work(n), 1)`) | `performs_at(n34, c0)`, `mutates_at(n34, p0)` (clause footprint), no escape | W0301 |
| `nr2_bad.wf` (`apply(work, 1)`) | `escapes_at(n35, Tick)` only | 0 errors (hole) |

Missing facts at the call node n34 of the fixed form: `performs_at(n34, c0)`, the clause run
of h0 (its footprint: `mutates_at(n34, p0)` for `v.clear()`), and no `escapes_at(n35, Tick)`.

The accesses of the value itself are there: `p/e_acc_bad.wf` (`apply_r(clr, &v)`, `clr`
clears its argument) has `mutates_at(n25, p0)` and `call_mut` at the call, and W0301. So the
value is followed; only the destination of its row is missing.

### 1.2 Where the code loses it

1. `analysis/transfer.rs` `apply_runs` (5459; `a.kind = RunKind::Run` at 5730): the callee
   summary of `apply` has `runs[0]`; `of()` maps it to the argument value `Item(work)`;
   the summary of `work` is applied at the call.
2. `analysis/apply.rs` `main` (1265), line 1411:
   `CapIface::Row => cx.facts.escapes_at.push((n, pf.effect.clone()))`. Called from
   `factgen/templates.rs` 5311 at `nodes.ret` (the run is `late`).
3. `factgen/frames.rs` `reach` (956), arm `Callee::Fn`: for a callee with `sum.runs` it gives
   `Dest::Past`, `through(FAIL)` (full only), and the aborts of the callee summary. The
   summary of `apply` has no perform of `Tick` (its parameter type `fn(u64)` has no row: the
   effects of the value pass through, ADR 0005, `unknown::code_of_caller`). So no
   `Dest::Handler` for `Tick`. `runs_values` + `captured_handlers` (1100) adds only handlers
   whose capability a closure captures; no closure captures h0.
4. `analysis/clause.rs` `run_handlers` (3035) = handlers of the full `reach` that are in the
   non-full `reach` or in `Handlers::cap_active`. `note_cap_apps` (3050) fills
   `cap_active` only for `captured_handlers` and for the local `Fail` handler.
5. `factgen/handlers.rs` `call_clauses` (752): no handler in `run_handlers`, so no
   `performs_at`, no `ClauseRun`, and the escape stays.

The arm `Callee::Value` has `value_effects` (1146, D-FNVAL-ROW): it reads only the row of
the CALLEE value. In `review/rt/bw3_alias_callee.wf` (`let a = apply; a(work, 1)`) the
callee local `_7: fn(fn(u64) -> (), u64) -> () / ()` states an empty row, so nothing goes to
h0 although the callee runs `work` (`_8: fn(u64) -> () / main.Tick`). Same hole.

Code of a caller with no stated row (`o97b/p/c1_param_norow_bad.wf`: `outer(g: fn(u64))`,
`apply(g, 1)` under h0, `main` gives `work`): `code_of_caller` has no perform, so the facts
of `outer` have nothing at the call (`may_abort(n34)` only). `main` applies `work` at its
call of `outer`, outside h0: `escapes_at` in `main` past the local handler of `main`, a false
W0805. The real fault (h0 clears `v` while `r` lives) is not seen. The old pipeline gives 0
errors here too (an old hole). The direct twin `g(1)` (`c1_param_norow_direct_bad.wf`) has
`performs_at(n34, c0)` and W0301 (value_effects: no row, so each local effect).

### 1.3 One root for all variants

`scan/esc.py` (a function with `handler(h, E)` and `escapes_at(n, E)`) on the 44 variant
files: every hole variant has the signature in the function that holds the handler. On main:

| Variant (file) | ir | old | run |
| --- | --- | --- | --- |
| item to `apply` (`nr2_bad`, `vz_fail_bad`) | 0 | W0301 | fault |
| recursion (`h2_bad`, `rt/r2a_bad`) | 0 | W0301 | fault |
| `let g = work; apply(g, 1)` (`v5_bad`), `apply` runs `let g = f; g(n)` (`v7_bad`) | 0 | W0301 | fault |
| parameter with a row given on (`b3_param_bad`) | 0 | W0301 | fault |
| parameter with no row given on (`o97b/p/c1_param_norow_bad`) | W0805 (false reason) | 0 | fault |
| alias callee `let a = apply` (`rt/bw3`) | 0 | W0301 | fault |
| operation that returns a value (`rt/bw2_get_op`) | 0 | W0301 | fault |
| `multi` operation (`rt/bw4_multi`, `o97b/p/s8b_multi_bad`) | 0 | W0301 | fault |
| loop with push (`rt/bw5`), loop (`b3_loop`, `vi_loop_bad`), twice (`b_v1`, `vn_twice_bad`) | 0 | W0301 | fault |
| two-level helper (`b1`, `w1`, `vg_two_levels_bad`), generic (`b2`, `b_v8`, `vh_generic_bad`), method (`b7`), cond (`b_v6`) | 0 | W0301 | fault |
| run inside a `scope` of the callee (`vk_scope_bad`), run after return value (`vm_after_ret_bad`, `w2_ret`) | 0 | W0301 | fault |
| `with_timeout(10.ms, report)` (`o97b/p/s16_timeout_bad`, `so_timeout_item_bad`) | 0 | W0301 | fault |
| callee runs it in a closure made before its own `handle` (`s1_closure_before_bad`) | 0 | W0301 | fault |
| callee handles on one path only (`s4`), after its `handle` too (`s18`), a callee handler with no clause for the op (`s5`), helper outside the `handle` (`s6b`), recursive callee (`s10b`) | 0 | W0301 | fault |
| `handle` in `main` (`nr_ok`, `s2_item_direct`, `s1_closure_before_handle`) | W0805 (false) | 0 | clean |
| stated row of `outer` (`o97b/p/nr3_row_ok`) | W0702 (false) | 0 | clean |
| aggregates (section 1.4) | 0 | 0 | fault |

Rejected correctly on main (not cause B): a closure that captures the capability
(`v6_bad`, `s15`, `vc`, `vd`, `vx`, `vy`), a stated row on the parameter of the callee
(`v1`, `v2`, `vb`, `s14` clean), a block of `with_timeout` / `sim.run` (`s16b`, `sp`, `sr`),
a task (`s7`, `vj`, `ss`: W0314, the task cannot reach the handler; keep as is), a closure
made outside the handler (`ve`: goes past, clean, correct).

So yes: one root (no destination for the row of a value that a callee runs), with one extra
face for code with an open row (no fact at all at the node).

### 1.4 The struct-field form (scope change): the same root in the `ir` pipeline

Probes `o97b/pf/fNN_*_{bad,ok}.wf`: the bad one clears `v` in the clause, the ok one reads
`v.len()`. `row.sh` on main (scope; ir codes; old codes; run seed 1; fact oracle):

| Form | ir | old | run (bad) | fact oracle (ok twin) |
| --- | --- | --- | --- | --- |
| f01 struct, callee `let g = s.f; g(1)` (`b4_struct`, `w3`, `vt`) | 0 | 0 | fault | A5 fails |
| f02 `apply(s.f, 1)` (`b_v5_field`) | 0 | 0 | fault | A5 fails |
| f03 `let g = s.f; g(1)` in the handled body itself | W0301 | 0 | (rejected) | passes |
| f04 tuple `runs_t((work, 1))` | fallback (group C, F18 refusal) | 0 | fault | - |
| f05 enum payload | 0 | 0 | fault | A5 fails |
| f06 `Option` | 0 | 0 | fault | A5 fails |
| f07 `Vec` element (`w4_vec`) | 0 | 0 | fault | A5 fails |
| f08 field of a field | 0 | 0 | fault | A5 fails |
| f09 field through `&S` | 0 | 0 | fault | A5 fails |
| f10 field written after the make (`s.f = work`) | 0 | 0 | fault | A5 fails |
| f11 struct returned by a callee, given to a runner | 0 | 0 | fault | A5 fails |
| f12 struct returned by a callee, run in the handled body | W0301 | 0 | (rejected) | passes |
| f14 callee handles `Tick` around the run (clean) | 0 | 0 | clean | passes |
| f15 method `s.go()` that runs `self.f` | 0 | 0 | fault | A5 fails |
| f16 `Rc<S>` | 0 | 0 | fault | A5 fails |

Every in-scope hole has the cause-B signature (`esc.py`): `escapes_at(n37, Tick)` at the Ret
node of the runner call in `outer`, `handler(h0, Tick)`, no `performs_at`. So the analysis
follows the value into the field (the escape exists only because the summary of `work` is
applied at the call). The direct forms f03 and f12 have `performs_at(n39, c0)` and W0301:
the `ir` pipeline already follows fields for a direct run. So, in the `ir` pipeline, the
struct-field hole is cause B with the value inside an aggregate argument. It is not "the
field is not followed", and it is not W0705.

The old pipeline misses all of them (also f03, f12): it follows only a bare item argument.
That is a separate weakness of the old pipeline; it matters only for programs in the
fallback. f04 (tuple) is in the fallback today (group C refusal), so it stays a hole of the
old pipeline after O97B. The fix must still cover tuples, so that the hole does not come
back when that refusal goes.

W0705 through an aggregate (`z4c/review2/t_row2.wf`: a closure that performs `Choice` in a
field `fn() / Aux`): ir gives W0705 only for the direct argument `call(id(c))`; the struct,
enum and tuple forms get no W0705. That is a different root (the row check of an argument,
an effect-type rule), not a memory hole of this form. Not part of O97B; it needs its own
issue or the Z4C record (decision 7.4).

## 2. The fix in the facts

No new relation, no rule of `spec/weft.dl`, no W code, no IR change, no interpreter change,
no change of `weft-verified`. The errors are existing codes (W0301, W0302, W0312, W0503).

### 2.1 Part (a): the destinations

A value runs "with the handlers of the run node" if it is a function item, or code of a
caller (a parameter value). A closure runs with the handlers where it was made (`s3`,
`s1`): its effects keep today's rules (captured capabilities, HENV-SHADOW, past the function).

(a1) `frames.rs`: a new function `arg_effects(p, tys, sums, body, op, env) -> Vec<String>`:
the effects of `local_effects(env)` that the operand `op` can perform with the handlers of the
run node. It walks the type of the operand (as `props::ir_has_fns` does: fields of structs and
enums with their type arguments, tuples, `Option`, `Vec`, `Box`, `Rc`, references): for each
function type in it, a stated row gives `row ∩ local`; no row gives `local`, except when the
whole operand is a local that only holds closures of this function that capture no function
value (`closure_only && plain_closures`, as `value_effects`). A `Const` item operand gives the
row of the item.

(a2) `reach`, arm `Callee::Fn`, non-intrinsic, summary known, with `full`: for each entry `r`
of `sum.runs` with `!r.task`, for each effect `E` of `arg_effects(args[r.param])` with
`E ∉ r.handled` (part (b)): `out.extend(through(E))` (`run_dests`: HENV-SHADOW stays). The
intrinsic `with_timeout`: the same with `through = resolve` (one handler; the block runs with
the handlers of the call: `s16`, `so`). `sim.run` takes only a block (`sq`: W0103), no
change. Spawns and scopes of tasks: no change (W0314).

(a3) `reach`, arm `Callee::Value`, with `full`: for each argument, `arg_effects` → `to(E)`.
(The callee summaries are not known in `frames`; the activation below decides.)

`served_dests` then maps each handler that passes an operation on (stage R0d).

(a4) `clause.rs` `note_cap_apps`: for each app `a` with `a.kind == RunKind::Run` (and the
nested apps that `apply_runs` marks `Run`), `a.task_run.is_none()`, `a.nested.is_none()`,
`a.task_how.is_none()`, and `a.closure.is_none()`:
the effects are the `CapIface::Row` performs of `a.summary`, or, for `a.code` with an open row
(new field `Applied::open_row`, set in the code branch of `apply_value` from `row.is_none()`),
each effect of `local_effects(env)`. For each such `E ∉ a.handled`: each `Dest::Handler` of
`run_dests(p, tys, sums, (body, t), env, E)`, mapped through `serving_paths` to the serving
local handler(s), goes into `cap_active`. Then `run_handlers` keeps it and `call_clauses` adds
`performs_at`, the `ClauseRun` and removes the escape (existing code).

### 2.2 Part (b): the summary part `Run::handled`

`Run::handled: BTreeSet<String>` (summary.rs, `Run`, 172): the identities of the effects that a
local handler of the body serves around EACH run of the value, for a value that runs with the
handlers of the run node. A must part.

- Built at each run node (`RunOf::handled`, transfer.rs):
  - a direct run of an interface value (`apply_value`, code branch, `Given::Args`, depth 0;
    `Callee::Value` in the body): `served_at(body, block, t)`;
  - a run by a callee (`apply_runs`): `run.handled` of the callee entry, united with
    `served_at` of the call node if the callee runs the value in its own frame (a function
    item; `with_timeout`; a callee value whose values are all items), and for depth > 0
    united with the `handled` of the outer app only if the value between is an item;
  - a run through a closure of this function (the closure runs the value through a capture):
    `served_at` counts only the local handlers `h` for which the closure operand was made in
    this run of the handled body of `h` (`frames::made_under`); else nothing (`s1` faults, `s1b`
    is clean).
  - `served_at(body, block, t)` = the effects `E` of `local_effects(env)` where
    `resolve(env, E)` is a local handler whose `serving_paths` are all `Served::Local`, and the
    node is not in a task.
- `summarize::runs_of` (609): the intersection over the `RunOf` of one key.
- `sig::join_run` (852): `x.handled ∩= r.handled`, and `handled` is in the `before` tuple (a
  shrink is a change: the worklist runs the callers again). The values only shrink after an
  entry exists, so the fixpoint ends; the result is a fixpoint of the must equation, and every
  real run has a finite chain of run nodes, so the result is sound (each real run is under at
  least these handlers).
- Worst cases: `sig::from_signature`, `from_declaration`, `foreign_fn_parts`,
  `body_worst_case`, `intrinsic`: `handled` empty.
- `callgraph::summary_of`, declared-row branch (220): `sum.runs.clone_from(&inf.runs)` keeps it;
  `callgraph::stated` (168): `out.runs.clone_from(&body.runs)` keeps it. No change needed.
- `Applied::handled` (transfer.rs 2416): set in `apply_runs` from the rules above.
- `templates.rs` (the run-node loop, 5311): after `apply::main` with kind `Run`/`RunShared`,
  remove the `escapes_at` that it added at `n` for the effects of `app.handled`.
- `reach` (a2) skips `E ∈ r.handled` (static), so the edges match.

Exported signatures: `to_effect_sig` (sig.rs 1224) does not read `runs`, so `Run::handled` is
not in an `EffectSig`. sigdiff changes only through `named`: a body whose escape goes away no
longer names E. For cause B that moves the `ir` toward the old inference (the old pipeline
routes the item to the local handler). For a callee that handles E itself (`q1`,
`nr4_callee_row_ok`) the `ir` drops E and the old inference keeps it (old has no per-run
part): a `sig` ledger entry (part `named`) where such a program is in a tier. The scans found
none.

## 3. The blast radius (measured with main)

### 3.1 Twin method and its validity

- Closure twin (`work` → `|n| work(n)`): the closure captures the capability of the local
  handler, so it always performs to that handler. It is the facts of the fixed form only when
  the callee does NOT handle E around the run (`s15` vs `q1`/`s2`). Not valid for the
  precision side.
- Direct twin (inline the run: `work(1)`, `g(1)`, `let g = s.f; g(1)`): valid when the callee
  runs the value in its own frame with no local handler of E (f03, f12, tw_direct,
  c1_param_norow_direct are rejected on main as the fixed forms must be).
- The escape signature (`esc.py`) finds the active form with an item that performs E today.
  The open-row code face has no fact today; `irscan3.py` (IR types) finds it statically.

### 3.2 Tier 1 (6478 files, 6126 in scope by the census of main)

- `form.py` (a function item used as a value, file with `handle` and `effect`): 364 files.
  Closure twin on the in-scope rows (`twin.py`): 233 rows differ, 207+ of them are broken
  twins (a `let` pattern or `on abort = NAME`); the 25 semantic differences are task forms
  (W0314/W0702) and type errors of the twin (W0104). No twin predicts a new W03xx.
- `esc.py` on 1419 files (handle + `fn(`, plus the form files): 42 in-scope files. Exactly
  one has the cause-B form: `verify/review_core/Core_S2/probes/f3_indirect.wf`,
  `via_item_hof` (`apply_v(bumps, &v)`): already W0301 at line 35 (from the lend of the
  operation argument), both pipelines. After the fix: new `performs_at` at that node, the same
  W0301. Class `same`. The other 41 are legit escapes: closures made where no handler is
  (`r0k3/h0*`, `r0kb1/*`), pass-on handlers (`r0d/pi_*`, `pj_*`), clauses, tasks
  (`61_task_paths`, `r12d`, `c1_tasks`, `t03_items`: W0314, excluded by `!task`), `http.serve`.
- `irscan3.py` on the 1130 in-scope files with `handle` and `fn(`: calls under a local handler
  of E with an argument that can carry E: 71 rows with a function type (27 with a row that has
  E, 44 open), 219 rows with an aggregate that holds function types (100 files). By callee:
  a stated row on the parameter (`k`, `with_buffer`, `calls_value`, `call_it`, `run`, `call`,
  `h04 apply`): the callee summary already routes E, no change; task starters (`sp*`, `start_*`,
  `go`, `worker_vec`, `spawn_param`): excluded; callees that keep or copy but do not run
  (`take_v`, `eat`, `commit`, `keep`, `copy_*`, `gcopy`, `first`): `sum.runs` empty, no change;
  callees that run a closure from a field (`run_it`, `run_once`, `run_cb`, `hof`, `via`,
  `apply` in `s5/diff`, `S5a`): the closures capture the capability, so `captured_handlers`
  already makes the same handler a static destination and the closure is not activated by the
  new rule. Open-row runners under a handler with no capturing closure: `c15_res_made_b`,
  `c5_rc6`, `e3_stored_multi`, `l6a_stored_abort_vec` (all rejected on main).
- Prediction: 0 clean in-scope tier-1 programs get a new error; at most a handful of rejected
  programs get new static destinations (more abort or re-entry edges) and maybe more codes;
  0 `fixed` rows (no tier-1 probe of the hole is accepted today).

### 3.3 Tier 2 (`target/gate/probes-tier2`, 57393 files)

- 25981 files with `handle` and `effect`; `form.py` + the filter (no `let` pattern, no
  `on abort`): 460 files with an item used as a value. Sample: 300 of them (seed 97,
  `scan/t2.sample`).
- `esc.py` on the sample: 20 files, 0 with the cause-B form (task spawners, `http.serve`
  `k1_http_user_effect`, and `r3/oracle/runs/m3a|m3b` with 3 W0805 at a `fork` with a `handle`
  in a branch: another false positive of the `ir` pipeline, already rejected with W0102; a side
  finding).
- `irscan3.py` on the sample: 105 rows: 82 `calls_value` (stated row), 17 task starters, 5
  non-running, 1 `call_it` (stated row). 0 active new destinations.
- Prediction for tier 2: 0 changed verdicts in the sample.

### 3.4 What changes from rejected to accepted (question 4)

The false W0805 class (`handle` in `main`, `nr_ok`, `s2_item_direct`,
`s1_closure_before_handle`) and the false W0702 class (`nr3_row_ok`, `nr4_callee_row_ok`): no
tier row. In the tier-1 scan the W0805 rows with the escape signature (`r0k3/h01`,
`r3/oracle/probes/p9`, `k1`) are real (closure made outside the handler, task). Each probe of
the class is clean: `run --unchecked --oracle` on both engines, seeds 1/1 and 2/4, no fault
(`nr_ok`, `s2`, `s1_closure_before_handle`, `nr3_row_ok`, `nr4_callee_row_ok`, `q1`, `nr2_ok`,
`h2_helper_norow`). `nr4_callee_row_ok` is W0702 in the old pipeline too: after the fix it is a
`lost-clean` row against the old pipeline (old false positive), needs a signed entry if it goes
into a tier; also `q1` (old W0301, false).

## 4. The fact oracle (question 5)

- Today A5 fails, correctly, on the clean twins: `nr2_ok`, `h2_helper_norow`, `va`, `vg`, `vh`,
  `vi`, `vk`, `vm`, `vn`, `vt`, `vz`, `so_timeout_item_ok`, `s6_two_level_ok` (in `quiet`: "no
  node of the frames of `quiet` above the `handle` has `performs_at`", the open-row face), and
  the aggregate twins f01, f02, f05 to f11, f15, f16. After the fix each must pass in the three
  configurations (seed/workers 1/1, 2/4, 3/2).
- `h2_helper_norow` is recursive and its clause forwards `tick()`: the trigger of cause A of
  O97. It passes after O97B only together with O97 part 1 (the walk ends at a frame of another
  run). `nr2_ok` and the non-recursive twins pass with O97B alone.
- Mutation tests (`crates/weft-interp/tests/summary_oracle.rs`, beside
  `a_clause_run_from_a_node_that_sends_the_effect_past_fails_the_clause_cover` and
  `a_clause_that_no_node_runs_fails_the_clause_cover`):
  - M1 `no_clause_runs`-style on the fixed `nr2_ok` (performs_at at the `apply` node replaced
    by `escapes_at(Tick)`): A5 fails "has `escapes_at` ... and no `performs_at`" (= main today).
  - M2 drop `performs_at` at the `apply` node, no escape: A5 fails "no node of the frames".
  - M3 the precision guard: `s1_closure_before_handle` after the fix has `performs_at` of the
    handler of `main` at `quiet(report)` (the callee runs the item in a closure made before
    its own `handle`, so `handled` is empty). Drop it (= a wrong `handled`): A5 fails.
  - M4 `s6_two_level_ok`: drop `performs_at` at the `apply` node in `quiet`: A5 fails.
  - M5 `f01_struct_callee_ok`: drop `performs_at` at `runs(..)`: A5 fails.
  - Too large a destination (a clause that does not run) is not an A5 failure (an
    over-approximation); the oracle cannot see a too small `handled` except through M3-type
    programs, so those probes are needed.

## 5. Adversarial variants

| Variant | After O97B | Why |
| --- | --- | --- |
| two runs, loop, twice (`bw5`, `vn`, `vi`) | full facts, W0301 | each run applies the summary; the clause runs at the node (again at Ret with `again`) |
| perform between, op returns a value (`bw2`) | full facts | the same clause run |
| `multi` op (`bw4`, `s8b`) | full facts | `call_clauses` re-entry (`rerun`, `dyn_rows`); `Frames::runs` has the handler statically |
| `multi` handler in the callee (`s8_multi_ok`) | clean | `handled` |
| tasks and scopes: `spawn(item)` (`s7`, `ss`, `vj`) | unchanged, W0314 | `!task` excludes them |
| a run inside a `scope` body of the callee, no task (`vk`) | full facts | not a task run |
| references and `rc` handles into the value (`f09`, `f16`) | full facts | `arg_effects` walks `&` and `Rc` |
| recursion (`r2a`, `h2_bad`, `s10b`; clean `s10`) | full facts / clean | `handled` is a must fixpoint (2.2) |
| aliases through fields and `Vec` (f01 to f16, `w4`) | full facts | 1.4 |
| abort and unwind (`vz`, a clause with no resume) | full facts | `destinations` gives the landing edge |
| `with_timeout(d, item)` (`s16`, `so`) | full facts | (a2) intrinsic case |
| `sim.run` | unchanged | only a block; the block is a closure |
| `sim.clock.advance` | unchanged | no function value |
| callee handles E itself (`q1`, `s2`, `s12`, `s14`, `s17`, `f14`) | clean | `handled` |
| callee handles on one path, or also after (`s4`, `s18`) | W0301 | intersection |
| callee handler with no clause for the op (`s5`) | W0301 | `serving_paths` not all local |
| callee runs it in a closure made outside its `handle` (`s1`) | W0301 | no `made_under` |
| the same, closure made inside (`s1b`) | clean | `made_under` |
| callee handler serves only another op of E (`s5b_passon_other_ok`) | NEW W0301 (false) | effect-level summaries; the direct twin `s5c` is W0301 on main too. Decision 7.2 |
| code of a caller that runs the value again (main gives an item to `outer(g)`) | full facts | `Run::handled` of `outer` reaches `main` (`c1`) |
| closure made where no handler is (`ve`), made by a callee (`h02`, `r0kb1`) | unchanged | `a.closure` is skipped; HENV rules |

## 6. Interplay with C10, NREF, Q01 and P101 (question 6)

- C10 (`transfer.rs` `apply_value` Param branch, `apply_runs` note site, `call_out`, a summary
  part `reentry`): textual overlap in `apply_value`/`apply_runs` and in the summary join code
  (`Inferred::join` vs `join_run`). No semantic overlap: every C10 form has no user handler
  (R-SELF-NOHANDLER), so `handled` is empty and no new destination exists there.
- NREF (`transfer.rs` `nested_how`, `nested_slots`): nested slots are task runs; (a4) skips
  apps with `nested`/`task_how`. Overlap only in the `Apps` code.
- Q01 (`clause.rs` `check_cap_apps`, `Handlers::kept`; `note_multi_apps` gets the callee
  values): `note_cap_apps` is called next to `check_cap_apps` in `note_multi_apps`; a merge
  of that function. No semantic overlap.
- P101 P1 (parameter seeds in instantiated closure bodies). Different root. #101: the run node
  of a PARAMETER inside an instantiated closure body has no value, so the island misses the
  accesses of the value (`mutates_at(n60, w)` at `x()` in `e1c`); fix: seeds. Cause B: at a
  call node in the CALLER the value is known and its accesses ARE there (`e_acc_bad`:
  `mutates_at(n25, p0)`, W0301); what is missing is the destination of the effects of its row
  (the clause of a local handler of the caller). The callee side of cause B (`apply`: `f(n)`
  has no value) is by design for a function item: it is checked against its interface and has
  no place and no handler of the caller. The two meet in one form only: a closure body that
  gives its parameter `x` to an item callee under a local handler of the island. There, before
  P1, `x` is code with an open row, and (a4) already makes the handler active; after P1 the
  seed gives the item, and (a4) routes its row. Either order is sound; build O97B after P1 and
  run the P1 probes again.
- O97 part 1 (the oracle): needed for `h2_helper_norow` (4). O95: no dependency.

## 7. Size, steps, risks, decisions

Size L. One stage, two steps in one PR (step (a) alone gives false W0301 on `q1`, `s6`, `s8`,
`s10`, `s12`, `s14`, `s17`, `f14`: clean programs that main accepts):
1. `Run::handled` + `RunOf::handled` + `Applied::{handled, open_row}` + the joins and worst
   cases + `served_at`; unit tests of the summary (q1, s4, s5, s6, s10, s18, s1, s1b).
2. `arg_effects`, `reach` (three cases), `note_cap_apps`, the escape skip in `templates.rs`;
   the probes; the mutation tests; ADR 0002: a corpus program in `tests/programs` with
   `//~ W0301` (nr2_bad form, f01 form) and the clean `q1` form; the agreement tests.

Files: `factgen/frames.rs`, `analysis/clause.rs`, `analysis/transfer.rs`,
`analysis/summary.rs`, `analysis/summarize.rs`, `analysis/sig.rs`, `factgen/templates.rs`,
`crates/weft-interp/tests/summary_oracle.rs`, `tests/gate/probes/fixes/o97b/`, `tests/programs/`,
gate files, `docs/ir.md` 6.7 (part `runs`) and 6.5, `docs/plan/core-ir.md`, `handoff.md`.

Probes (target `tests/gate/probes/fixes/o97b/`): bad: nr2_bad, bw2, bw3, bw4, bw5, b1, b2, b7,
b_v6, r2a, v5, v7, b3_param, c1_param_norow, s16_timeout, s1_closure_before, s4, s5, s6b, s10b,
s18, f01, f02, f05 to f11, f15, f16; clean: nr2_ok, h2_helper_norow (with O97 part 1), q1, nr_ok,
s2, s1_closure_before_handle, s1b, s6, s8, s10, s12, s14, s17, f14, nr3_row_ok,
nr4_callee_row_ok, va/vg/vh/vi/vk/vm/vn/vt/vz/so ok twins, f01..f16 ok twins; unchanged: s7, ve,
f3_indirect, f03, f12. The hole probes go into tier 1 only with the fix (else each is a
`lost-fault` row).

Risks:
- Static destinations in `reach` are an over-approximation used for edges (abort landings,
  re-entry of `multi` handlers, spares). For an open-row argument under a handler with no
  capturing closure, new edges appear even if no value performs E. The scans found only
  rejected programs of that kind in tier 1; the build must run gates-t1 (gate, sigdiff, fact
  oracle, checker snapshot) and the tier-2 gate.
- `made_under` for closure runs: if the builder drops it, `s1b` gets a false W0301; if it is
  too wide, `s1` stays a hole (M3 guards).
- `handled` through `Callee::Value` with mixed values (an item and a closure): intersection of
  the values, closures give no local part.

Decisions of the user:
1. The fix closes a lost diagnostic in scope (the old pipeline gives W0301) and the aggregate
  hole of both pipelines (in scope); it also removes false W0805/W0702 that main gives. No new
  language rule. Approve O97B as one stage of size L.
2. Precision limit `s5b`: a callee handler that serves only some operations of E counts as not
  handling E (the summaries name effects, not operations). New false W0301 on such a program,
  equal to the verdict of its direct twin on main. Accept, or ask for per-operation performs
  (a larger change of the summaries).
3. f04 (a tuple with a function value) stays a hole in the fallback (old pipeline) until its
  group-C refusal goes; O97B covers it in the `ir` facts already. Record it on the issue.
4. W0705 through an aggregate (`t_row2`) is a different root: its own issue or the Z4C record.
5. Side finding: `r3/oracle/runs/m3a|m3b` tier-2 files get 3 W0805 at a `fork` with a
  `handle` in a branch (the old pipeline does not); already rejected by W0102. Record only.
6. `lost-clean` entries against the old pipeline for `q1`-type and `nr4`-type probes (old false
  positives).
