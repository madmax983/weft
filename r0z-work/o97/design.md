# O97 design: the clause oracle A5 and a second run of the function of a handler (issue #97)

Stage: issue madmax983/weft#97. Main is 565a57e. Design only: no file of the repository is
changed, and cargo did not run. Work files: `/home/user/weft-work/o97/p/` (the programs of
this note, and `fo.sh`: `check --reasons`, then `run --unchecked --fact-oracle --oracle` in the
configurations seed/workers 1/1, 2/4, 3/2). Each result below is the same in the three
configurations.

## 0. The answer in short

Issue #97 has THREE causes behind one message. Two are defects of the oracle. One is a
defect of the facts, and it is a soundness hole on main that needs no recursion.

| Cause | Where | What | Needs recursion |
| --- | --- | --- | --- |
| A | oracle | A5 takes each frame of the same UNIT above the `handle` as a frame of the handled body. A frame of another run of the same function is a callee | yes (a function that runs again while it runs) |
| C | oracle | A5 knows one capability of a handler. A closure body that performs through a captured capability has another capability id (or no `performs_at`), so its node counts as "does not run the clause" | no |
| B | facts | A function item or a function parameter with the effect in its row, given to a callee that runs it: the facts send the effect past the function (`escapes_at` at `call ret`) and do not run the clause of the local handler around the call. A5 is right | no |

The common trigger of A and C is not the depth of the recursion. It is a clause that performs
the effect of its own handler (it forwards the operation to the next handler). Then each node
that runs the clause has `escapes_at` of the effect, with correct facts. The title of the
issue ("two or more levels deep") is an artifact of the guard `if n > 0 { tick() }`:
`fwd4.wf` (the clause always forwards) fails at depth 1.

## 1. The cause, with the evidence

### 1.1 What A5 compares

`Machine::perform` (`crates/weft-interp/src/machine/effects.rs:26`) finds the mark of the
handler, takes the frames from the mark up, and gives the numbers of the code frames with
`uid != 0` to `FactOracle::clause_run` (`oracle/facts.rs:2391`). The oracle takes the first
tracked frame, which must be a handled body `Handled(h)`, and its unit (the component of the
facts of the function: the function body, its closure bodies, handled bodies and clauses
share it). Then it walks the frames up:

- a frame of ANOTHER UNIT ends the walk (`beyond`: the rest are callees, `outer`);
- a frame of the unit whose current nodes have `performs_at(n, cap(h))` runs the clause
  (`ran`);
- a frame of the unit with no such node is `silent`, and if one of its nodes has
  `escapes_at(n, effect(h))` the run fails: "the node has `escapes_at` ... and no
  `performs_at` with the capability of the handler";
- with no `ran` and no escape, the run fails for a clause with a resume point (HENV-SHADOW).

`cap(h)` is ONE id: the entry of `Emitted::handler_caps` for `h`.

### 1.2 Cause A: frames of another run of the same function (the oracle is wrong)

`d97.wf` (the program of the issue). The clause of the instance of `run(1)` performs `tick`.
It goes to the instance of `run(2)`. The frames above that mark are: the handled body of
`run(2)` at the call `run(n - 1)` (n68), the entry frame of `run(1)` at its `handle`, the
clause frame of `run(1)` at its `tick()` (n115).

The facts of `run`: `performs_at(n68, c0)`, `performs_at(n88, c0)`, `escapes_at(n68)`,
`escapes_at(n88)`, `escapes_at(n115)`. They are right:

- In the terms of `run(2)`, the clause runs at the call node n68 (`performs_at`), and the
  clause itself sends `Tick` on (`escapes_at(n68)`).
- In the terms of `run(1)`, the perform n115 of the clause leaves the function
  (`escapes_at(n115)`): its caller handles it. That caller is n68.

The oracle walks into the frames of `run(1)`, because they have the same unit, and reads
`escapes_at(n115)` as a statement about `run(2)`. So it mixes two activations.

Evidence that only the walk is wrong:

| Program | Form | main |
| --- | --- | --- |
| `d97.wf` | the issue, depth 2 | A5 fails at n115 |
| `d97_n1.wf` | depth 1, the guard `if n > 0` | passes (the inner clause does not perform) |
| `fwd4.wf` | depth 1, the clause always forwards | A5 fails at the clause perform |
| `d97_fnval.wf` | `let g = run; g(n - 1)` | A5 fails (the same) |
| `d97_helper.wf` | `apply(run, n - 1)`, `apply(f: fn(u64) / Tick, ..) / Tick` | PASSES: the frame of `apply` is another unit and ends the walk |
| `t_d97_n3.wf`, `t_fwd4.wf`, `t_multi.wf`, `t_task.wf` | `tramp(n - 1)` with `fn tramp(n) { run(n) }` in place of `run(n - 1)` | each PASSES every check (A3, A4, A5, task start, trace) |
| `d_multi.wf` | `t_multi` with the direct call (a `multi` operation, two resumes) | A5 fails |
| `d_task.wf` | `t_task` with the direct call (a spawn in a scope of the handled body) | "fact oracle (task start): ... a clause of a local handler runs at n13 `handle` ..., and task 2 of `t0` can run at the same time, but `t0` is not active there" |
| `x1_ret_closure.wf` | `run(0)` gives back `\|\| tick()`; the handled body of `run(1)` runs it | A5 fails at the perform of the closure body (depth 1) |
| `d_bad.wf`, `g_bad.wf`, `x1_bad.wf`, `rr_bad.wf` | bad twins (the clause clears `v`, the handled body holds `&v[0]` across the call) | rejected in scope: W0301 (W0312 for `rr_bad`) |

The trampoline is the proof: the same program with one frame of another unit between the
two runs passes each check. `d_task.wf` shows that the same mix also breaks
`check_started` (the task start check), with another message.

No faulty program was found for cause A. The facts treat the inner run as a callee with the
effect in its row, as for a call of another function. `rr_bad.wf` gives a reference into `v`
of the outer run to the inner run; the checker rejects it at the call (W0312).

### 1.3 Cause C: a captured capability (the oracle is wrong, no recursion)

`fwd2.wf` has no recursion:

```weft
effect Tick { fn tick() }
fn outer() {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() { tick()
            resume(())
            let z = v.len() } } in {
        let c = || tick()
        c()
    }
}
fn main() { handle Tick { fn tick() { resume(()) } } in { outer() } }
```

In scope on main ("no reason"). A5 fails at the perform of the closure body (n80). The facts:
`performs_at(n27, c0)` (the run node `c()`), `escapes_at(n27)`, `escapes_at(n45)` (the perform
of the clause), `escapes_at(n80)` and no `performs_at` at n80. The node n80 runs the clause
through the captured capability (`templates::perform`, `clause_run_in_closure`,
`Handlers::cap_performs`), and the code of the clause that runs there forwards `Tick`. The
facts are right; the oracle has no way to see that n80 runs the clause.

`fwd1.wf` (`let c = || work()`, a call of a row function in the closure) and
`c3_closure_calls.wf` (`let c = || run(n - 1)`, the probe `rev4_v3`) have
`performs_at(n166, c1)`: `handlers::captured_calls` asks `ids(em, h)` with the handler table
of the closure body, which gives the same static handler a second pair (`h1`, `c1`).
`Emitted::handler_caps` has only `c0` (`factgen/mod.rs:1384`; `merge_handlers` keeps the id of
the function). `t_c3.wf` (the trampoline inside the closure) still fails at the closure node:
cause C alone. `fwd2_nofwd.wf` (the clause does not forward) passes: with no `escapes_at` the
closure frame is only `silent`.

Bad twins `fwd2_bad.wf`, `c3_bad.wf`: rejected in scope (W0301). No hole.

The second id does not weaken the checker: `cm1.wf` (a `multi` handler, a `once` closure live
across the call in the closure body) is W0503 through `multi_at`.

### 1.4 Cause B: a function value that a callee runs (the FACTS are wrong; a hole on main)

`h2_helper_norow.wf` is the direct twin of the probe `rev4_v2_helper_ok`:
`apply(run, n - 1)` with `fn apply(f: fn(u64), n: u64) { f(n) }` (no row on the parameter
type). A5 fails at `n71 apply (call ret, b1 bb1)`: the FIRST frame, the handled body of the
outer run. The facts have `escapes_at(n71, Tick)` and no `performs_at` at the call. Here A5
is right, and recursion is not needed:

```weft
effect Tick { fn tick() }
fn work(n: u64) { tick() }
fn outer() {
    let v = Vec.new()
    v.push(1)
    handle Tick { fn tick() { v.clear()
            resume(()) } } in {
        let r = &v[0]
        apply(work, 1)
        print(r + 0)
    }
}
fn main() { handle Tick { fn tick() { resume(()) } } in { outer() } }
fn apply(f: fn(u64), n: u64) { f(n) }
```

`nr2_bad.wf`: `check` gives 0 errors, "no reason" (the `ir` pipeline decides);
`check --facts=old` gives W0301 at line 10; `run --oracle` faults ("a read of a freed cell")
in the three configurations and with `--engine=ast`. So it is a lost diagnostic in scope on
main. The gate does not see it because no probe of a tier has the form.

| Program | Form | `ir` (main) | old | run |
| --- | --- | --- | --- | --- |
| `nr2_bad.wf` | item `work` to `apply`, the `handle` in `outer` | 0 errors | W0301 | dangling read |
| `h2_bad.wf` | the same with `run` itself (recursion) | 0 errors | W0301 | dangling read |
| `v5_bad.wf` | `let g = work; apply(g, 1)` | 0 errors | W0301 | fault |
| `v7_bad.wf` | `apply` runs `let g = f; g(n)` | 0 errors | W0301 | fault |
| `b3_param_bad.wf` | `outer(g: fn(u64) / Tick)` gives its parameter to `apply` | 0 errors | W0301 | dangling read |
| `v1_bad.wf`, `v2_bad.wf` | the parameter type of `apply` states `/ Tick` | W0301 | W0301 | |
| `v6_bad.wf` | `apply(\|n\| work(n), 1)` (a closure, a captured capability) | W0301 | W0301 | |
| `nr_bad.wf`, `nr_ok.wf` | the `handle` in `main` | W0805 (false on the clean twin) | W0301 / 0 errors | |
| `q1_callee_handles.wf` | `quiet(report)`: the callee handles the effect itself; clean | 0 errors (correct) | W0301 (false) | clean |

The mechanism: `apply::main` with `RunKind::Run` applies the summary of the value at the
`Ret` node and pushes `escapes_at` for each `CapIface::Row` perform (`analysis/apply.rs:1411`).
`handlers::call_clauses` removes it and adds `performs_at` only for the handlers of
`clause::run_handlers`. `frames::reach` (`factgen/frames.rs:956`), arm `Callee::Fn`, gives for
a callee with `sum.runs` only `Dest::Past`, the `Fail` handler and the captured handlers. It
has no destination for the row of the VALUE (the arm `Callee::Value` has it:
`value_effects`, D-FNVAL-ROW). Issue #48 lists the precision side only ("d15_c (W0805) ... a
`fn()` parameter with no row that gets a function item"). The soundness side is new.

So the comment of #97 ("a fix must also cover ... `apply(run, n - 1)`") cannot be met in the
oracle. The oracle must keep that failure.

### 1.5 Side findings (not of this stage)

- `a4_nr.wf`: "the old A4 gap of `r04d`" (R-SITE, `rev1_r04`) needs no recursion. A clause
  with a reference parameter, performed through a closure with a captured capability that a
  callee runs with a reference to its own local. A4 fails at the `resume`. A4 is right:
  `a4_nr_bad.wf` (the clause reads `r` after its `resume`) has 0 errors in BOTH pipelines and
  a dangling read. An old hole of both pipelines (the family of issue #60). `a4_nr2.wf`
  (the perform through the row) passes.
- `h2_post_bad.wf` (the direct twin of `rev4_v2_helper_bad`): `ir` W0301, old 0 errors, the
  run faults. The `ir` pipeline is right (class `fixed`).

## 2. The fix

Two parts. Part 1 (the oracle: causes A and C) is this stage. Part 2 (the facts: cause B) is
a facts stage of its own; I recommend a new issue (section 2.3). A decision of the user.

### 2.1 Part 1a (cause A): the run of each frame

A new relation in the oracle, beside `activation` (which the task checks key on and which
stays as it is: there a clause frame is a run of its own).

The **run line** of a frame: the frames of the function body and of the closure bodies whose
code the frame is lexically inside, the outermost first.

- Entry frame of a function: `[uid]`.
- Frame of a handled body or a scope body: the line of the frame of its site (the frame of
  the last op, as `enter` finds it for `activation`).
- Clause frame: the line of the frame of the handled body of its handler instance
  (`clause_run` knows it and keeps it for the `enter` that follows).
- Frame of a closure body: the line of the frame that MADE the closure value, and `uid`.
- Not known (a closure that a frame with `uid` 0 made, a clause whose handled body is a
  copy, the AST engine): no line.

The run of a frame is the last element of its line. Frame `f` is INSIDE run `R` if the line
of `f` holds `R`. The depth of a line is the lexical depth of closures: small and static.
The line of a closure is kept in the closure value, so it is right after the run of its
maker ended (a map by frame would lose it), and `uid`s are never used again.

`clause_run`, new rule of the walk: let `R` be the run of the first frame (the handled
body). A frame of the unit whose line is known and does not hold `R` ends the walk, as a
frame of another unit does (`beyond`, and the frame goes to `outer`). A frame with no line,
or a first frame with no line, keeps the rule of today (the unit). The same test in the
branch of the scope-body frames (`!tracked`).

Why this is the right set. The facts of a unit state each node in the terms of ONE run of the
function body, with its closures made in that run. A frame of another run of the function
(recursion), or of a closure that another run made (`x1`), is code that the run of the
handler reached through a call or a run node: a callee. A5 already does not check callees.

Effects on the programs above: `d97`, `fwd4`, `d97_fnval`, `d_multi`, `d97_n3` (the walk
ends at the entry frame of the inner run; `ran` comes from n68), `d_task` (the frames of the
inner run go to `outer`, and `check_waits` checks the call as for `t_task`), `x1` (the line of
the closure is `[run(0), c]`, which does not hold `run(1)`).

Also in `enter`: the `site` of a clause frame (`self.last.and_then(site_of)`, filtered by the
unit) gets the same test: the frame that performed must be inside `R`. Else `None`, as for a
performer of another unit today. On main the clause frame of the outer instance gets the
site of the clause frame of the inner one (nodes of another run).

Files and functions:

1. `crates/weft-interp/src/value.rs`: `ClosureVal::made_in: Option<Rc<[u64]>>` ("with the fact
   oracle: the run line of the frame that made the closure"). `None` with no fact oracle.
2. `crates/weft-interp/src/heap.rs`, `Heap::remap`: the copy of a closure value keeps
   `made_in`. (I94 changes `owned_cells` and no constructor: a one-line merge.)
3. `crates/weft-interp/src/machine/exec.rs`: `Op::MakeClosureIr` (and `Op::MakeClosure`, with
   `None`): `made_in = fo.line_of(self.fr()?.uid)`. `call_value` (closure arm) and
   `task_frame` (closure arm), and `http.rs` `task_frame_args`: after `code_frame`,
   `fo.closure_frame(f.uid, c.made_in.clone())`.
4. `crates/weft-interp/src/oracle/facts.rs`: `FactOracle::lines: HashMap<u64, Rc<[u64]>>`,
   `clause_line: Option<Rc<[u64]>>`; `line_of`, `closure_frame`, `inside`; `enter` (the line
   of each new frame; the test of `site`); `leave` (removes the line); `clause_run` (the
   rule of the walk, and `clause_line`); the module text (A5) and `FactReport` stay.
5. `machine/effects.rs`: no change of `perform` for part 1a.

An alternative with no change of `value.rs` and `heap.rs`: a map in the oracle from the
address of the closure value (with a weak handle, as `IfaceFrame::vals`) to the line. A copy
of a closure (`Heap::remap`, more of them after I94) then has no line and keeps the rule of
today. I prefer the field: it is exact and it has no clean-up.

### 2.2 Part 1b (cause C): each capability of the handler

`weft-sema` gives the oracle two tables. No fact changes.

1. `crates/weft-sema/src/analysis/clause.rs`, `Handlers`: `all_caps: Vec<(HandlerId, CapId)>`
   and `cap_runs: Vec<(NodeId, HandlerId)>`.
2. `crates/weft-sema/src/factgen/handlers.rs`, `ids`: push the new pair to `all_caps`.
3. `crates/weft-sema/src/factgen/mod.rs`, `emit_closure` (before the tables of the closure
   body go away; `merge_handlers` runs only for `nested`): append `all_caps` to the tables
   of the function, always. For each `(n, k, _)` of `cap_performs` of the closure body:
   `clause::capture_handler(p, c, k)`, then `clause::serving_all(p, tys, h).0`, and push
   `(n, h')` to `cap_runs`. `Emitted::handler_caps` gets each pair of `all_caps` (its doc
   text: "each capability"); new `Emitted::cap_runs`.
4. `oracle/facts.rs`, `clause_run`: `caps` is each capability of `h`. A node runs the
   clause if `performs_at(n, c)` for a `c` of `caps`, or `(n, h)` is in `cap_runs`.

`fwd2`: n80 is in `cap_runs`. `fwd1`, `c3`, `t_c3`: `c1` is a capability of `h`. The escape
check on a closure frame stays for each node with neither: the hole D-FNVAL-ROW of a closure
(`fixes/f17/fnval_row/c1_closure_in_hb_calls_rowfn_holds_ref`) is still found.

An oracle-only alternative (the handlers of the facts with the same span and effect as
`h`, and the IR terminator for a perform through a captured capability) repeats logic of the
generator in the oracle. I do not recommend it.

### 2.3 Part 2 (cause B): the facts, a stage of its own (decision)

The sound rule (D-FNVAL-ROW for an argument): a call of a known callee whose summary runs a
function value performs each effect of the row of that value through the handlers of the
call, unless the callee handles the effect around the run.

- `factgen/frames.rs`, `reach`, arm `Callee::Fn`, `sum.runs` not empty, with `full`: for each
  effect of `local_effects(env)`, `through(effect)` (`run_dests`: each local handler of the
  chain for a value whose handler environment is not known).
- `analysis/clause.rs`, `note_cap_apps`: `cap_active` also for a local handler of the chain
  of the call whose effect an applied summary performs through the row (`CapIface::Row`), or
  for `a.code`. Today the loop is over `captured_handlers` only.
- Precision, needed so that `q1_callee_handles.wf` stays accepted (main accepts it; a naive
  fix gives a new false W0301): the field that issue #48 asks for. `Summary::runs[i]` gets
  the effects that a local handler of the callee serves around each run of the value (the
  intersection over the runs; through a nested callee, the union with the local effects of
  the call node). `apply::main` (`RunKind::Run`) gives no `escapes_at` for such an effect,
  and `note_cap_apps` does not make its handler active. This also ends the false W0805 of
  `nr_ok.wf` and of `d15_c`.

Programs in scope on main that change: each call in the handled body of a local handler
whose callee runs an argument with the effect of the handler in its row. A bad one gets the
error of the old pipeline (W0301, W0312, W0302). A clean one in `main` loses a false W0805.
Gate: `new-fp` rows of this class go to `same`; no `lost-fault` row exists today (the gate
has no such probe), so the hole probes can only go into tier 1 WITH the fix (else each is a
`lost-fault` blocker). Size M, with its own review. It does not touch the interpreter.

## 3. The oracle does not get weaker

- A frame leaves the walk only if its line is known and is outside the run of the handler.
  With one run of each function (each program that passes today with frames of one run),
  the walk is the same.
- It gets STRONGER for `ran`: on main a node of the inner run can satisfy HENV-SHADOW for
  the outer instance. `m2_cap_down.wf` (`run(n - 1, || tick())`, and the inner run calls
  `f()` in its handled body; facts `performs_at(n39, c0)` at the call `run`, and
  `performs_at(n53, c0)` at `f()`): with `performs_at(n39, c0)` removed, the oracle of main
  passes (the frame of the inner handled body at n53 gives `ran`); the new oracle fails with
  "no node of the frames ... has `performs_at`".
- Part 1b adds ids of the SAME handler only, and nodes of `cap_runs` of the same handler.

Tests (first, red on main): in `crates/weft-interp/tests/summary_oracle.rs` (it has
`run_main_with_facts`) and `fact_oracle.rs`.

1. `a_clause_of_an_outer_run_passes_the_clause_cover`: `d97`, `fwd4`, `d97_fnval`, `d_multi`,
   `d_task`, `x1` pass (red on main).
2. Mutation, the outer call node: `d97` with `performs_at` removed at the `call` nodes of
   `run` (as `no_clause_runs`): A5 fails and the message names `run` (call), not `tick`
   (perform, b2).
3. Mutation, two activations: `m2_cap_down` with `performs_at` removed at the `call` nodes
   of `run` only: "no node of the frames" (the test notes that the oracle of main passes it).
4. Cause C: `fwd2`, `fwd1`, `c3` pass (red on main). Mutation: `c3` with
   `performs_at(_, c1)` removed fails at the closure node. `RunOptions::no_cap_runs` (the
   oracle does not read `cap_runs`, as `site_henv_in_copies` is a mutation flag): `fwd2`
   fails as on main.
5. `h2_helper_norow` and `nr2_ok` FAIL A5 at `apply` (call ret) with the facts of the
   generator: the oracle keeps the failure of cause B. With part 2 the test turns: they pass.
6. The tests that pin A5 today must pass with no change:
   `summary_oracle.rs`: `a_clause_run_from_a_node_that_sends_the_effect_past_fails_the_clause_cover`
   (FNVAL_ROW with `no_clause_runs`), `a_clause_that_no_node_runs_fails_the_clause_cover`
   (HENV_SHADOW); `fact_oracle.rs`:
   `a_copy_region_that_runs_with_the_handlers_of_the_run_node_fails_a5` (`n01`, `n06`),
   `the_probes_of_the_copy_regions_pass_the_fact_oracle` (r0kb1, r0k3, r0kb2, r0z6, r0kc,
   r0z4), `the_probes_of_the_handler_environment_leftovers_...` (r0z8), `..._window_of_an_outer_scope_...`
   (r0z9b), `..._runs_a_value_again_...` (r0z9a); `weft-gate/tests/oracle.rs:467` (the class
   of the message).

## 4. Adversarial variants

| Variant | Result with part 1 | Why sound | Tried on main |
| --- | --- | --- | --- |
| depth 1, 2, 3 | pass | the walk ends at the entry frame of the inner run | `fwd4`, `d97`, `d97_n3`: fail; with `tramp`: pass |
| a function value (`let g = run; g()`) | pass | the same frames | `d97_fnval` fails |
| a helper with a stated row | pass, as today | the frame of the helper ends the walk | `d97_helper` passes |
| a helper with no row (cause B) | A5 FAILS, correctly | the facts miss the clause | `h2_helper_norow`, `nr2_*` |
| a closure body calls the function | pass (A and C) | `c1` is a capability of `h`; then the entry frame | `c3` fails; `c3_bad` W0301 |
| a closure of another run in the handled body | pass | its line is outside the run | `x1` fails; `x1_bad` W0301 |
| a closure of the outer run given to the inner run | pass; the chain is `[handled body]` | `performs_at` at the call | `m2_cap_down` passes |
| a `multi` operation, two resumes | pass; copied frames have `uid` 0 and no line: the rule of today | O95 owns the copies | `d_multi` fails; `t_multi` passes |
| a task in a scope of the handled body | pass | inner frames are `outer`; `check_waits` at the call | `d_task` fails; `t_task` passes |
| a `handle` in a closure body that runs again while it runs | pass, as today | a closure runs with the handlers where it was made: the second run is not in the handler environment of the first | `cl1_closure_site_direct` passes on main |
| mutual recursion, nested installs through function values | as today | another unit between | the issue says: pass |
| a reference of the outer run in the inner run | rejected | W0312 at the call | `rr_bad` |
| abort and unwind, `with_timeout`, `sim.run` | no change | A5 runs at a perform only; markers are not code frames | not run |
| re-entry through a clause of a caller | no cross-instance perform | section 6 | reasoned |

## 5. Shared with O95 and O96

- O95 (#95): another cause (the first tracked frame is not the handled body when it is a
  copy with `uid` 0). The same function `clause_run` and the same hook in `perform`. If O95
  gives copies a `uid`, a copy of a frame must get a line (the line with the copied runs
  renamed). O95 and O97 must be built one after the other, or by one builder.
- O96 (#96): another cause (when `FrameFacts::site` goes to `Post`). It changes `step`; this
  stage adds a test where `enter` sets `site`. A small textual conflict.
- The same class in other places (not changed without a probe; the builder writes
  recursion probes with `multi` and `rc` for them): `wait_events` `own` (`facts.rs:3076`,
  A4 of copies, "a frame of the unit made the access") and the `site` of `multi_frames`
  (`facts.rs:2641`).

## 6. Which refusals can go (a second step, after the fix)

R-REC has three sites in `crates/weft-sema/src/factgen/instantiate.rs`: the kont regions of
Z4 (3746), the runtime resume nodes of Z4b (3915) and the records of Part B (4084). All use
`Inst::reentrant` (4219), which has three arms.

| Step | Change | Needs | Tier 1 files that leave the fallback |
| --- | --- | --- | --- |
| 2a | `reentrant` without the arm `Needs::recursive` and without the arm "a closure body calls" | part 1 | `rev3_o03` (ok, bad), `rev3_o06_n2` (ok, bad), `rev3_o09_ok`, `rev4_v3_closure_ok`: 6 |
| 2b | `reentrant` without the arm "a function value names it" (R-REC is gone) | part 2 (cause B) | `rev4_v1` (ok, bad), `rev4_v2` (ok, bad): 4 |
| 2c | Z4b and Part B without `in_closure(site)` | part 1 and their own checks | `a16_sim_around` (ok, bad), and the form `e8` |

- 2b cannot come before part 2: `rev4_v2_helper_ok` would come into scope and fail A5 for
  cause B (correctly). `rev4_v1` (`let g = run; g(n - 1)`) is cause A only, but the arm does
  not tell it from `apply(run, ..)`. A narrow rule (the item is only the callee of a run in
  the same body) is possible in 2a; I do not recommend a second hand-made walk.
- The checks of each step: `fo.sh` (three configurations) on each file that leaves the
  fallback and on `z4rev3/p`, `z4rev1/p` (`o07b`, `o07c`: nested installs); `ev.sh`: each bad
  twin is rejected in scope at the line of the old pipeline (W0301), no new FP-IR; both
  engines agree. The kont forms cannot be run on main (R-REC also refuses the trampoline
  form), so a new failure of A3 or A4 there is possible and is found only at this step.
- R-REC is not uniform (`in_closure`). For the cause of #97 the rule of Z4 is the right
  one: a closure runs with the handlers where it was made, so a second run of a closure
  body is not inside the handler environment of the first; only a function that runs again
  gives the cross-instance perform (`cl1_closure_site_direct.wf` passes on main). Whether the
  records need `in_closure` for another reason is a check of 2c.
- R-SITE: no part goes with this stage alone. `rev1_r03` needs I94, R-ROW-K and R-A5 by
  instance (#95) and R-REC; `rev1_r04` needs the hole of `a4_nr_bad` closed (A4 is right
  there); `rev2_l01` is the runner.
- "R-REC misses re-entry through a clause in a caller" (the follow-up of the reviews of
  Part B): only a missed refusal, as the handoff says. While the clause of the caller runs
  the function again, the first run is in the continuation: its mark is not on the stack,
  and the second run has the handler environment of the clause (outside the handler of the
  caller), which does not hold the first instance. So no clause of one instance runs from
  code of the other. (I could not make a kont-region probe of it in scope on main: the base
  form falls back for another reason.)

## 7. The gate

- Part 1 changes `crates/weft-interp/src` (`oracle/facts.rs`, `machine/exec.rs`,
  `machine/http.rs`, `value.rs`, `heap.rs`) and `crates/weft-sema/src` (two tables of
  `Emitted`, no fact). Each oracle row gets a new `interp` hash: both tier-1 caches and the
  tier-2 `ir` cache run again (about 16 minutes here). Expected: no verdict or detail column
  changes (the memory oracle does not read the fact oracle; the new field is `None` with no
  fact oracle). The builder diffs the TSV without the `interp` column.
- I94 lands first. O95, O96 and O97 each change `crates/weft-interp/src`: land the three on
  one head and run the caches one time.
- The fact oracle of tier 1 must stay at 0 failures. A new HENV-SHADOW failure on a
  recursive program of a tier is possible (the stronger `ran`): it would be a real gap of
  the facts in the outer run, and a finding.
- No checker result changes in part 1. Part 2 changes checker results (section 2.3).

## 8. Probes (target `tests/gate/probes/fixes/o97/`; drafts in `o97/p`)

Part 1 (in scope on main; each clean twin fails the fact oracle on main):
`a01_direct_n2` (ok = `d97`, bad = `d_bad`), `a02_direct_always_n1_ok` (`fwd4`),
`a03_fnval` (ok = `d97_fnval`, bad = `g_bad`), `a04_n3_ok`, `a05_multi_ok` (`d_multi`),
`a06_task_ok` (`d_task`), `a07_ret_closure` (ok = `x1`, bad = `x1_bad`), `a08_cap_down_ok`
(`m2_cap_down`), `a09_ref_down` (ok = `rr_ok`, bad = `rr_bad`), `c01_fwd_closure_perform`
(ok = `fwd2`, bad = `fwd2_bad`), `c02_fwd_closure_call_ok` (`fwd1`), `c03_closure_calls`
(ok = `c3`, bad = `c3_bad`), `c04_closure_site_ok` (`cl1`).

Part 2 (only with the facts fix): `b01_item_arg` (ok, bad = `nr2`), `b02_item_arg_rec`
(`h2`), `b03_param_arg_bad`, `b04_local_item_bad` (`v5`), `b05_callee_runs_copy_bad` (`v7`),
`b06_callee_handles_ok` (`q1`), `b07_main_ok` (`nr_ok`).

## 9. Size, risks, decisions

- Size: part 1 S to M (about 150 lines in `facts.rs`, 25 in the machine, 20 in `weft-sema`,
  the tests and 20 probes). Part 2 M.
- Risks: a new A3 or A4 failure behind A5 on the kont forms (seen only at step 2a); the
  line of a copy (with O95); the stronger `ran` on tier-2 programs.
- Decisions of the user: (1) cause B is a hole on main with no recursion: a new issue and
  its own stage (my recommendation), or part of O97; (2) the oracle field in `ClosureVal`
  or the weak map; (3) one cache run for O95, O96 and O97; (4) the old hole `a4_nr_bad`
  (both pipelines) needs an issue.
