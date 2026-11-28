# O95 design: the clause oracle A5 and the copied frames of a `multi` continuation

Stage: issue madmax983/weft#95. Main is 565a57e. Design only: no file of the repository
is changed, no cargo. Work files: `/home/user/weft-work/o95/` (`p/` the probe drafts,
`p/one/` and `p/once/` the twins, `fo1.sh`, `pf.sh` the two measure scripts).
All measurements: `/home/user/weft-work/main/bin/weft-main`.

Words: a *copy* is a code frame with `uid` 0 that `copy_list` made
(`machine/effects.rs:1369`). A *tracked* frame is a frame that the oracle follows
(`oracle/facts.rs:628`). The *serving handler* H is the handler whose mark
`find_handler` returns (`effects.rs:91`). The *once twin* of a program is the same text
with `multi fn` changed to `fn`.

## 1. The cause

### 1.1 The code

`Machine::perform` (`effects.rs:26`) splits the stack at the mark of H and gives the oracle
only the `uid`s of the code frames that are not 0 (`effects.rs:46` to `52`).
`FactOracle::clause_run` (`oracle/facts.rs:2391`) then

1. takes the handler from the first tracked frame of that list (`find(tracked)`, line
   2392), and returns with no check if the body of that frame is not a handled body;
2. walks the tracked frames only. A copy is not in the list, so it has no node.

`Machine::resume` copies the frames on each resume of a `multi` continuation, the first
one too (`effects.rs:300` to `303`). So all code that runs after a `multi` operation
returns runs in copies. A frame that a copy starts (a call, a `handle`, a `scope`) is a
new tracked frame (`machine/mod.rs:553`).

### 1.2 Three effects of the one root

The root is one: a copy has no identity in the oracle. It shows in three ways. The two
failing ways need two different changes, so they are two causes for the fix.

- **Class R (the handler is read wrong).** The handled-body frame of H is a copy, and a
  copy installed a new `handle M` after the resume. The first tracked frame is the
  handled body of M. The oracle checks the capability of M and the clause of M with the
  operation index of the perform. The message names M.
- **Class F (the performing node is hidden).** The handled-body frame of H is tracked (H
  is below the mark of the `multi` handler), so the handler is right. But the node that
  has `performs_at` with the capability of H is the node of a copy: the copy that
  performs, or the copy that waits at the call of the callee or closure that performs. No
  visible frame has the fact. The message names the innermost visible frame of the
  component: the `resume` node of the `multi` clause, or a closure frame.
- **Class E (no check).** No tracked frame is above the mark, or the first tracked frame
  is not a handled body. `clause_run` returns `Ok` with no check and no count. Not a
  failure, but a hole of the oracle: see `c2_deadcap_multi` below.

### 1.3 The proof for each shape

For each program: the message of main (the handler and the node that the oracle
checks), the serving handler (the capability operand of the `perform` in `weft ir`, or
the row), the fact of `weft-main facts`, and the run of the twin that has the same frames
but no copy. All programs have 0 errors and are in scope on main (`check --reasons`: no
fallback note), and fail in the three configurations (1,1), (2,4), (3,2) where measured
(`fo.sh`). `c0`, `c1` are the capabilities of `h0`, `h1` of the function.

Class R. The oracle is wrong; the facts are right.

| Program | Oracle checks (message of main) | Serving handler | Fact that describes the run |
| --- | --- | --- | --- |
| `review/x1d_rev_nest_direct`, `x1_rev_nest` | `main.Mid` at `look` n26 (`x1`: n22) | `main.Look` | `performs_at(n26, c1)` (`x1`: n22), c1 = Look |
| `review/x1k_rev_nest_kont_tick`, `x1k_..._look` (R0k-c1 copy) | `main.Mid` at `look` | `main.Look` | `performs_at(n26, c1)` |
| `review/x5d_rev_nest_two_runs` | `main.Mid` at `look` n29 | `main.Look` | `performs_at(n29, c1)` |
| `review/x2_rev_nest_callee` (in `inner`) | `main.Mid` at `look` n25 | `main.Look` (h0 of `inner`) | `performs_at(n25, c0)` |
| `review/n1_outer_multi_inner_handle` | `main.Other` at `look` n22 | `main.Look` | `performs_at(n22, c1)` |
| `review/n5_two_handlers`, `n5c_r0kc1_copy` | `main.Other` at `tick` n32 | `main.Tick` (the `multi` handler itself) | `performs_at(n32, c0)` |
| `review/x4d_log_after_choose` (in `run`) | `main.Log` at `pick` n26 | `main.Pick` | `performs_at(n26, c0)` |
| `review/t4d_two_handlers_row_twice` (in `run`) | `main.Pick` at `choose` n16 | `main.Choice` (of `main`, through the row) | `run`: `escapes_at(n16, "main.Choice")`; `main`: `performs_at(n19, c0)` at the call of `run` |
| `review/n6_callee_handle` (in `helper`) | `main.Other` at `look` n20 | `main.Look` (of `main`) | `helper`: `escapes_at(n20, "main.Look")`; `main`: `performs_at(n16, c1)` |
| `review/n7_three_callee` (in `work`) | `main.Mid` at `look` n15 | `main.Look` (of `main`) | `work`: `escapes_at(n15, "main.Look")`; `main`: `performs_at(n16, c1)` |
| `review/n7d_fd2_like_direct` (in `body`) | `main.Log` at `choose` n21 | `main.Choice` (of `main`) | `body`: `escapes_at(n21, ..)`; `run`: `escapes_at(n9, ..)`; `main`: `performs_at(n19, c0)` |
| `o95/p/a10_scope_copy` (a copied scope body between) | `main.Mid` at `look` n45 | `main.Look` | `performs_at(n45, c1)` |
| `o95/p/a15_rev_abort` (the clause of H has no `resume`) | `main.Mid` at `stop` n41 | `main.Stop` | `performs_at(n41, c1)` |
| `o95/p/a17_task` (a task lives while the clause runs) | `main.Mid` at `look` n96 | `main.Look` | `performs_at(n96, c1)` |

Frames of `x1d` when `look()` runs (bottom first): mark Look, handled body of Look
(copy, waits at `handle Mid`), mark Mid, handled body of Mid (new, tracked, at `look`).
The list of the machine is `[body of Mid]`. `t4d`: mark Choice, handled body of Choice
(copy, at the call of `run`), `run` (copy, at `handle Pick`), mark Pick, handled body of
Pick (new, tracked, at `choose`).

Class F. The oracle is wrong; the facts are right.

| Program | Message of main (handler is right) | Hidden frame and its node | Fact |
| --- | --- | --- | --- |
| `o95/p/i95` (the issue) | `main.Look`, `resume` n33 | copy of the body of Tick at `look` | `performs_at(n16, c0)` |
| `o95/p/j2d` (direct twin of `rev_j2`) | `main.Look`, `resume` n76 | copy of the body of Tick at `look(&w[0])` | `performs_at(n34, c0)` |
| `review/n2_a5_multi_mid` | `main.Look`, `resume` n59 | copy of the body of Tick at `look` | `performs_at(n52, c0)` |
| `review/n3_nest_scope` | `main.Look`, `resume` n47 | copy at `look` (a scope body below) | `performs_at(n29, c0)` |
| `review/n4_callee_nest` | `main.Look`, `resume` n32 | copy of the body of Tick at the call of `inner` | `main`: `performs_at(n12, c0)`; `inner`: `escapes_at(n5, ..)` |
| `o95/p/r01_one` (census `r01_one`, R-ROW/N1) | `main.Run`, `resume` n156 | copy of the body of Pick at the run of `k` | `performs_at(n90, c0)` |
| `o95/p/a13_timeout` | `main.Look`, `look` n123 (the block closure) | copy of the body of Tick at the call of `with_timeout` | `performs_at(n42, c0)` |
| `r0z8/b09_nested_bad` (rejected, W0313) | `main.P`, `resume` n94 | copy of the body of Log at `pick` | `performs_at(n46, c0)` |

Frames of `i95` when `look()` runs: mark Look, handled body of Look (tracked, at `handle
Tick`), clause of Tick (tracked, at `resume`), mark Tick, handled body of Tick (copy, at
`look`). The list is `[body of Look, clause of Tick]`.

The twin evidence (measured):

- For each program with one `resume` in each clause (`i95`, `x1d`, `x1`, `x2`, `n7`,
  `n3_nest_scope`, `a10`, `a15`, `a13` with one resume, `a17`) the once twin passes the
  whole fact oracle on main (`p/once/`, `p/a13_timeout_once`, `p/a17_task_once`). Its run
  has the same frames, all tracked.
- For each program with two resumes (`n5`, `t4d`, `x4d`, `n6`, `n7d`, `n1`, `n4`, `n2`,
  `x5d`, `j2d`) the form with only the first `resume` fails with the same message, and
  its once twin passes (`p/one/`).
- The facts `performs_at` and `escapes_at` of the `multi` form and of the once twin are
  equal line by line (`pf.sh`; `n2` differs only in node numbers, `n7d` has one more
  `escapes_at` at the `Copy` node n10 of the call n9).

So in each shape the run is right, the facts describe it, and only the view of the
oracle is wrong. The suggestion of the issue (a `performs_at` at the `resume` node of a
`multi` clause) is not needed: in the once twin the `resume` node has no such fact
either, and A5 passes because the node of the rest has it.

Class E, measured: `review/n8_two_handlers_rev`, `review/x3_a2_one`,
`review/n1_nest_callee_copy`, `o95/p/a16_all_copies` pass with no A5 check at the
perform of the copy. `review/n9_mid_fail` passes by accident: the oracle checks the
`Fail` handler M, whose clause has no resume point.

### 1.4 Where A5 is right to report

- The second form of the issue (the comment: a closure keeps the capability of an inner
  handler and runs after that `handle`, an outer handler of the same effect serves).
  `o95/p/c1_deadcap`: W0313 in both pipelines; A5 fails on main, and this is correct: the
  facts name the inner capability and the run uses the outer handler. No copy is there.
  This form must still fail after the fix.
- `o95/p/c2_deadcap_multi` (the same closure, but it runs in a copy after a `multi`
  resume; W0313): main **passes** the fact oracle (class E, the output is `outer 7`). Its
  once twin fails A5. So today the copies hide a real disagreement. After the fix A5
  fails here: the oracle gets stronger.
- Issue #97 is another cause: see section 7.

No clean program was found where the facts miss something.

## 2. The fix of the oracle

### 2.1 Mechanism

Two changes, both in the A5 hook. No state is added to a frame.

**(a) The handler comes from the mark.** `perform` knows the clause code that it runs
(`find_handler` returns it) and the first code frame above the mark is the handled body
of H (`Op::Handle`, `exec.rs:821` to `837`, pushes the mark and then that frame;
`copy_list` keeps the order). `clause_run` takes `h` from the body of that frame
(`BodyKind::Handled(h)`), tracked or not, and cross-checks it with the body of the
clause code (`BodyKind::Clause(h, op)`). If the frame has no component, or the two do
not agree: no check, as today for "the first tracked frame is not a handled body".

**(b) A copy has the nodes of its IR location.** Each code frame, also a copy, has its
`Code` and `pc`. Each frame of the list waits at the op `pc - 1` (`step` adds 1 before
`exec`; `copy_list` copies `pc`), and `code.locs[pc - 1]` is its IR location (body,
block, statement). The oracle already has the nodes of each location
(`Comp::at_loc`, `facts.rs:275`) and the component of each body (`by_body`). So a copy
gets: component = `by_body[loc.body]`, nodes = `at_loc[(block, at)]` with `at` as in
`step` (`TERM` for the terminator). The node facts do not depend on which copy runs:
`performs_at` and `escapes_at` are facts of the node.

`at_loc` holds all nodes of the location (each phase, each abort destination). The
group of a tracked frame (`Comp::group`) is the subset that the entry phase reaches. A
`Copy` node can have `escapes_at` (measured: n10 of `run` in `n7d`), but only where
`Main` has it. The check takes `performs_at` over all nodes of the location first, so a
larger set can only help the frame, as it helps a tracked frame.

The new hook (`effects.rs:44` to `56`):

```rust
// One entry for each code frame above the mark, the bottom first: the uid
// (0 for a copy) and the IR location of the op that the frame waits at.
let above: Vec<(u64, Option<IrLoc>)> = frames.iter().filter_map(|f| match f {
    Frame::Code(cf) => Some((cf.uid, cf.pc.checked_sub(1).and_then(|p| cf.code.locs.get(p)).copied())),
    _ => None,
}).collect();
let clause = self.rt.compiled.codes.get(code).and_then(|c| c.locs.first()).map(|l| l.body);
fo.clause_run(&above, clause, self.cur, op)
```

`clause_run(frames, clause, task, op)`:

1. `h`, `unit`, `effect`, `cap` from the first frame (its `FrameFacts` if tracked, else
   its location), as today from the first tracked frame.
2. The walk, the bottom first. The view of a frame:
   - tracked with `FrameFacts`: `group(cur)` (today's code, no change);
   - a frame of a scope body with `FrameFacts` (`LIGHT`): today's code, no change;
   - `uid` 0, a location, and the body is in `by_body` (a copy of a followed frame):
     the nodes of the location. A scope body: as the `LIGHT` branch (only `ran`). Another
     unit: `beyond = true`. The unit of H: `runs`, `ran`, `silent`, the `escapes_at`
     test and the `break`, exactly as for a tracked frame;
   - other (`uid` 0 and no component: a frame that the oracle never follows; a `uid`
     with no record): today's code, no change (skip, or `break`).
3. `starts` and `outer` (the task start checks F19.4 and F19.5 need the run of a frame)
   hold tracked frames only, as today. `check_waits` gets "the last frame of the unit"
   as a pair (component, nodes) that a copy can give too (today `starts.last()`).
4. The two failures and their messages: no change.
5. A new counter `FactReport::clause_copied`: the A5 checks that used the nodes of a
   copy. It is not in the note of the CLI (no output changes). The tests use it.

Rule: **on a run with copies, A5 does what it does on the run of the once twin**, but
for the task start checks of a task that a copy started (a copy has no run identity; as
today).

### 2.2 What changes, and what stops

On a run where no copy is above the mark, nothing changes: the list has the same
frames, `h` is the handler of the first frame as before, and the `uid` 0 branch is not
taken. Each test that passes today is on such a run, or has only added checks.

| Change | Runs | Checks that stop | Why nothing real is lost |
| --- | --- | --- | --- |
| (a) handler from the mark | the handled body of H is a copy and a later tracked frame is a handled body of M | the A5 check of M (capability of M, clause of M with the operation index of H) | M does not serve the perform. A pass is an accident (`n9_mid_fail`), a failure is #95. The check of H replaces it. |
| (a) | the handled body of H is a copy, the first tracked frame is no handled body, or none is tracked | none (no check today) | A check is added (class E). |
| (b) a copy of another unit sets `beyond` | a callee copy is between frames of the unit | the `silent` / `escapes_at` test, and the F19.4 entry, of a frame of the unit above a callee | In the once twin these frames are callee frames (`outer`) by design ("a frame of another component ends them"). They go to `outer`, so F19.5 sees them. |
| (b) `check_waits` uses the last frame of the unit, also a copy | the last frame of the unit is a copy | the `WaitTask` test at the nodes of a lower frame | That frame does not wait at the call. The test now runs at the nodes of the right frame. |

Everything else is added cover: `ran`, `silent` and `escapes_at` of the copies.

### 2.3 Tests

Existing tests that pin A5 (all must pass with no edit):

- `fact_oracle.rs`: `a_copy_region_that_runs_with_the_handlers_of_the_run_node_fails_a5`
  (the engine mutation `site_henv_in_copies` on `r0kb1/n01`, `n06`);
  `a_task_that_runs_with_a_clause_must_be_active_at_its_node` (F19.4, through
  `clause_run`); `a_task_of_a_callee_that_runs_with_a_clause_must_have_a_task_of_the_call`
  (F19.5); the six probe-set tests that assert no `clause oracle` message
  (`the_probes_of_the_copy_regions_pass_the_fact_oracle` and the others, lines 1462 to
  1580); the corpus tests.
- `summary_oracle.rs`: `a_clause_run_from_a_node_that_sends_the_effect_past_fails_the_clause_cover`
  (`FNVAL_ROW`, the mutation `no_clause_runs`); `a_clause_that_no_node_runs_fails_the_clause_cover`
  (`HENV_SHADOW`).

New tests in `crates/weft-interp/tests/fact_oracle.rs` (written first; each fails on
main). The mutations use `run_main_with_facts`.

| Test | Program | What it shows |
| --- | --- | --- |
| `the_clean_programs_of_issue_95_pass_the_fact_oracle` | each `fixes/o95/*_ok.wf` | accepted, in scope, no failure, `report.clause > 0`; `clause_copied > 0` for the listed ones |
| `a_perform_of_a_copied_frame_is_checked_at_the_node_of_its_location` | `a01` (`i95`) | mutation: no `performs_at` at the nodes with label `look`. The run fails A5 with `main.Look` and "no node of the frames". The node is reached only in a copy. |
| `a_clause_run_above_a_copied_handled_body_checks_the_handler_of_the_mark` | `a02` (`x1d`) | the run passes; with the mutation (no `performs_at` at `look`) the message names `main.Look`, not `main.Mid` |
| `a_copied_handled_body_with_no_performs_at_at_its_call_fails_a5` | `a20` (`n8`) | mutation in `main`: at the call of `work` remove the `performs_at` of the capability of Look only. The first perform (`tick`, tracked frames) passes; `look` from the copies fails A5. On main the mutated facts pass: the test fails first. |
| `a_copied_frame_that_sends_the_effect_past_fails_a5` | `a12` (`n4`) | mutation `no_clause_runs` form: `escapes_at` in place of `performs_at` at the call of `inner`; A5 fails with the `escapes_at` message at the node of the copy |
| `a_dead_capability_that_runs_in_a_copied_frame_fails_a5` | `c2_deadcap_multi` (test data, W0313) | no mutation: A5 fails with `main.N`; on main the run passes. The form with no copy (`c1_deadcap`) fails as on main. |
| `a_copy_region_in_a_copied_frame_with_the_handlers_of_the_run_node_fails_a5` | `r0kb1/n01` after a `multi` resume, if the IR keeps the region there (builder: check `--reasons`) | the engine mutation `site_henv_in_copies` is seen in a copy |
| `the_runs_that_pass_today_keep_their_checks` | `a21` (`a11_copy_of_copy`), `a22` (`a14_abort_clause`) | pass on main and after; `report.clause` does not go down |

### 2.4 Adversarial variants

"After" is by the rule of 2.1 and the measured once twin; it is a prediction until the
build. "Main" is measured.

| Variant | Main | After | Probe |
| --- | --- | --- | --- |
| one resume, a perform of an outer handler (the issue) | fails (F) | pass, checked at the node of the copy | `a01` |
| two resumes | fails (F, R) | pass; each copy has the same location | `a03`, `a04`, `a09`, `a19` |
| a `handle` that a copy installs; H outer, H the `multi` handler itself, H in a caller | fails (R) | pass | `a02`, `a03`, `a04`, `a05`, `a06`, `a07`, `a08` |
| a copy of a copy (two `multi` handlers) | passes | pass (stateless: each copy has a location) | `a21` |
| a scope body between, tracked or copied | fails (F, R) | pass; a copied scope body gives only `ran` | `a10`, `a11` |
| a task that lives while the clause runs | fails (R) | pass; F19.4 runs on the tracked frames as in the once twin (`a17_task_once` passes) | `a14` |
| a callee copy performs through the row | fails (F) | pass at the call node of the copy | `a12` |
| a closure or a copy region runs in a copy | fails (F) | pass at the run node of the copy | `a18` |
| the block of `with_timeout` in a copy | fails (F) | pass at the call node of the copy | `a13` |
| `sim.run`, `sim.clock.advance` | not measured | the marker frame is no code frame; the block is a new tracked frame, the caller a copy with a location: as `a13` | builder: one twin of `a13` with `sim.run` |
| a clause of H with no resume point (abort) | fails (R) / passes | pass; the "no node" failure is only for a clause with a resume point, as today | `a15`, `a22` |
| abort and unwind: an `on abort` function performs | no change | `Frame::Unwind` is no code frame, as today; a copy in a cleanup block has the nodes of that block | none |
| all frames above the mark are copies | no check (E) | checked | `a20`, `a16` |
| the kont forms (R0k-c1 copy) | fails (R) | pass | `a16k`, `a17k` |
| a capability that left its handler, in a copy (W0313) | passes (hole of the oracle) | A5 fails: correct | `c2_deadcap_multi` |
| recursion, the handler in a function at depth 2 or more | fails (#97), also with `multi` (`p/i97_multi`) | fails as its once twin: issue #97, not this stage. A `multi` form that is blind today can fail after the fix | builder: step 0 of the gate |
| references, `rc`, aliases in fields and `Vec` | no relation: A5 reads node facts only | no change | none |
| code of a caller that runs a value again | the value runs in a new tracked frame | no change | none |
| a frame with no IR location or no component | skipped | skipped, as today | none |
| `--ir-trace` with a frame that has a `uid` and no record | `break` | `break`, as today | none |

## 3. The larger option: an oracle that follows copies

Today after a `multi` row the oracle has: the A4 checks at the copy (`reentry_copy`,
`multi_frames`, `copy_wait`), the frame-list checks of Z4, and nothing for the ops of
the copies (no A1, C1 to C5, D1, D4, A3, no A4 wait of a copied clause frame).

What full following takes:

1. `copy_list` gives each copy of a tracked frame a new `uid` and calls a new
   `FactOracle::enter_copy(new, old, map)`: a clone of `FrameFacts` (`cur`, `at`), with
   `anchors` and `retired` mapped by the cell map. `CodeFrame` gets a flag `copied`.
2. Each place that reads "`uid` 0" as "a copy" must read the flag: the A3 rule "the
   clause frame directly below the copied frames is not checked" (`exec.rs:410`), the
   `with` check, `multi_frames`, `note_reentries` (else a copy of a copy gets new A4
   records), `check_abort`, the wait key of `copy_list`.
3. The run identity (`activation`) of a copy for the task checks: the tasks that the
   template started before the operation, and a `Frame::Scope` that two copies share.
4. Then each check runs on code that no check has seen: all code after each `multi`
   operation of each program. Each new failure needs a decision: oracle model or fact
   generator. A fact change needs the full gates.

Size: the code is M (about 200 lines in `effects.rs`, `exec.rs`, `facts.rs`). The
fallout cannot be bounded in one stage: L, in steps (A1 only; then C1 to D1; then A3 and
A4).

Stateless steps that give real cover first:

- **Step 1, in this stage: A5 by location** (section 2). It is the part of "follow the
  copies" that needs no state.
- **Step 2, a small next stage (O95b), not in this stage: the A4 wait of a copied
  clause frame, by location.** `wait_begin_at` needs only the component, the `resume`
  nodes and the references of the slots; the non-`names` branch of `wait_end` needs
  only these. The key goes to `CodeFrame::wait`, which the step of a copy already ends
  (`exec.rs:268`) and `copy_list` already carries. About 40 lines. It gives the code
  after a row the A4 cover that the Z4C review says is missing (the mutation
  `no_resume_region` then works on a copy). It adds A4 checks on old in-scope programs
  (D5 and C8 forms), so it needs its own gate run and can show old gaps (as `r04d`).
  This is why I keep it out of the first stage.

## 4. The refusals (a second step, not in this stage)

The first stage changes only the oracle. No program changes its pipeline.

| Refusal | Code | Tier-1 files | After O95 | Checks for the removal |
| --- | --- | --- | --- | --- |
| R-A5-MULTI (Z8) | `analysis/clause.rs:2596` (`multi && p.handlers.len() > 1`) | `r0z8/b09_nested_ok` (1) | Can go. The A5 failure of `b09` is class F at `pick`. | `fo.sh` on `r0z8`; `ev.sh` on `r0z8` and the Z8 review sets; `b09_nested_bad` keeps W0313; the strong update changes facts of each `multi` program with two handlers: both tier gates, sigdiff, `agree` |
| R-A5 (Z4) | `instantiate.rs:3720` (`multi && others.peek().is_some()`) | `r0z4/rev_j2_rest_ref_outer_op_ok` (1, the only file with R-A5 alone: the `handle` is in `main`, Look is `once`); it is also on the 7 files of R-ROW-K and on rows 86, 87 | Can go, with I94. `j2d` is class F. | the kont form has the facts of the direct form; `fo.sh` on `rev_j2`, `o01`, `d_j2`; the kont twins of the Z4C review (`t4k`, `x4k`, `x5k`, `n1k`, `n5k`, `n6k`, `n7k`) pass in scope |
| R-A5' (Z4C design, not built) | none | none | Not needed: build Z4C with no static A5 rule | the same kont twins |
| R-ROW-K, R-SITE (Z4) | `instantiate.rs:3723`, `3731` | 7 and 3 | No change by O95 alone: their cause is #94 (I94) and the instance view. With I94, O95 and Z4C: `rev_r01`, `r02`, `r04`, `r05` (2), `r06`, `t02`, rows 86 and 87 (87 also Z3b). The two recursive files keep R-REC (#97). | Z4C |
| R-ROW/N1 (Z6) | `instantiate.rs:2767` (the second arm of `row_refused`) | `r0z6/rev1_r01` to `r05`, `r11`, `r13`, `r14`, both twins (16) | The oracle cause goes (`r01_one` is class F). Removal is UNSURE: each bad twin must be rejected in scope (the old pipeline does not see the fault of `r11`, `r13`, `r14`); `DISPATCH_ROW` must not fire, or stays the fail-closed check | a build with the arm off: `ev.sh` and `fo.sh` on the 16 files and on `n1_keep`; then the gates |
| R-RT-MULTI (Z4b), R-PB-MULTI (Part B) | `instantiate.rs:3788`, `3940` | not counted here | They name #94 and #95, but they also need re-entry facts for a runtime resume node and for a nested resume point. Not opened by O95. | own design |

Plan text that names these as waiting for #95 (to update in the stage, the refusals
stay): `docs/plan/core-ir.md` 6085 to 6090, 6115, 6137, 6201 to 6204, 6260 to 6264, 6376,
6390, 6412, 6420; `docs/ir.md` 2746 to 2748, 2796, 2872, 4071, 4789 to 4793;
`docs/plan/handoff.md` 77; the comments at `instantiate.rs` 3607, 3712, 3789, 3942 and
`clause.rs` 2590 (comments only in step 2, not in this stage: this stage does not touch
`weft-sema`).

Tier-1 files that can leave the fallback after the second step: 1 (`b09_nested_ok`) +
1 (`rev_j2`) from the refusals that have only #95 as cause; up to 16 more (R-ROW/N1) if
the measurement holds; 9 more need I94 and Z4C.

Caution: A5 is the first failure of each program of section 1. A later check (A3, A4)
on the same run was never reached. The builder must run the whole oracle on each
program after the fix, and each direct twin of a file of the second step.

## 5. The gate

- The change is in `crates/weft-interp/src`: `interp_hash` changes, so each row of
  `tests/gate/oracle-ir.tsv` and `oracle-ast.tsv` runs again (tier 1 both engines, tier
  2 `ir`, about 16 minutes).
- The change is behind `self.facts` (the fact oracle). The oracle caches run with no
  fact oracle. So the verdict and detail columns must be equal to the rows after I94,
  byte for byte, without the `interp` column. The builder diffs them. Only the rows of
  the new probes are new.
- `gates-t1.sh`: 0 blockers, sigdiff 0 rows with no entry, fact oracle 0 failures. The
  fact-oracle gate is the gate that can turn red: A5 now checks the code after each
  `multi` operation of each accepted in-scope program (679 tier-1 files have `multi
  fn`). Step 0 of the build: `weft-gate fact-oracle --tier 1` with the stage binary,
  before the other gates. A new failure is: the #97 class (order with O97), a real gap
  of the facts (an issue and, if a refusal exists for it, no change), or a defect of
  the location rule (fix it).
- `gates-t2.sh`, alone. Tier 2 has no fact-oracle gate. Not a gate, to measure: `fo.sh`
  with main and with the stage on a sample of the tier-2 files with `multi fn` and two
  `handle`s; report each row that changes.
- `fo.sh` with both binaries on `z4c/review/` (the A5 programs) and `o95/p/`: main
  fails, the stage passes.
- I94: no collision. I94 changes `heap.rs`, `exec.rs` (`MakeClosureIr`) and
  `copy_frames` (`effects.rs:1216` and below). O95 changes `perform` (`effects.rs:44` to
  `56`) and `oracle/facts.rs`, which I94 does not touch. Both add tests at the end of
  `fact_oracle.rs` and rows to the gate files: O95 rebases on I94 and makes the gate
  files again.
- Cost: O95, O96 and O97 each change `interp_hash`. One merged gate run for the three
  saves two tier-2 oracle runs (a decision of the user).

## 6. Files

- `crates/weft-interp/src/machine/effects.rs`: the hook in `perform`.
- `crates/weft-interp/src/oracle/facts.rs`: `clause_run` (signature and walk), a helper
  `loc_nodes`, `FactReport::clause_copied`, the module text of A5.
- `crates/weft-interp/tests/fact_oracle.rs`: the tests of 2.3;
  `crates/weft-interp/tests/a5_copies/` (`c1_deadcap.wf`, `c2_deadcap_multi.wf`).
- `tests/gate/probes/fixes/o95/` (below), `tests/gate/manifest-tier1.tsv`,
  `oracle-ir.tsv`, `oracle-ast.tsv`, `baseline-tier1.jsonl`.
- `docs/ir.md` (8.5 A5; the F16 bullet at 4789), `docs/plan/core-ir.md` ("O95 as
  built"), `docs/plan/handoff.md`, `docs/plan/r0z-census.md`.
- Not changed: `weft-sema`, `weft-check`, `weft-facts`, the spec, the verified code.

Probes `tests/gate/probes/fixes/o95/` (all clean, 0 errors, in scope on main):

| Probe | Source | Main |
| --- | --- | --- |
| `a01_issue_ok` | `p/i95` | fails F |
| `a02_rev_nest_ok` | `review/x1d` | fails R |
| `a03_two_handlers_ok` | `review/n5` | fails R |
| `a04_row_twice_ok` | `review/t4d` | fails R |
| `a05_callee_handle_ok` | `review/n6` | fails R |
| `a06_three_callee_ok` | `review/n7` | fails R |
| `a07_fd2_log_ok` | `review/n7d` | fails R |
| `a08_log_after_choose_ok` | `review/x4d` | fails R |
| `a09_rev_two_runs_ok` | `review/x5d` | fails R |
| `a10_scope_copy_ok` | `p/a10` | fails R |
| `a11_nest_scope_ok` | `review/n3_nest_scope` | fails F |
| `a12_callee_nest_ok` | `review/n4` | fails F |
| `a13_timeout_ok` | `p/a13` | fails F |
| `a14_task_ok` | `p/a17` | fails R |
| `a15_rev_abort_ok` | `p/a15` | fails R |
| `a16k_kont_copy_ok`, `a17k_kont_copy_two_ok` | `review/x1k_..._tick`, `n5c` | fail R |
| `a18_run_in_copy_ok` | `p/r01_one` | fails F |
| `a19_ref_outer_op_ok` | `p/j2d` | fails F |
| `a20_all_copies_ok`, `a16_all_copies_two_ok` | `review/n8`, `p/a16` | pass, no check (E) |
| `a21_copy_of_copy_ok`, `a22_abort_clause_ok` | `p/a11`, `p/a14` | pass |

This stage has no bad twins in the gate sense: the checker does not change. The "bad"
side is the mutation tests of 2.3 and `c2_deadcap_multi` (rejected, W0313; its run has
no memory fault, so it is test data of the crate, not a gate probe).

## 7. The sibling stages

- **O97 (#97): not the same cause.** Its repro has a `once` handler and no copy. The
  clause of the inner instance performs to the outer instance of the same static
  handler; `clause_run` takes each frame of the same `unit` as a frame of the component,
  also a frame of another activation of the function (a recursive callee), and finds the
  `escapes_at` of its node. #95 loses frames; #97 takes too many. But both change the
  walk of `clause_run`. Order: O95 first (it changes the signature and the frame view),
  then O97, whose rule for "another activation" must also read a copy (the body kind of
  a copy is known from its location). After O95 a `multi` form of #97 that is blind
  today can fail as its once form does.
- **O96 (#96): not the same cause.** The `once` form fails the same way, with no copy.
  It is the A3 site of a clause frame whose `resume` is in a scope body. It does not
  touch `clause_run`.

## 8. Size, risks, decisions

Size: S to M (about 130 lines of code, 300 lines of tests, 24 probes, the documents).

Risks:

1. The tier-1 fact-oracle gate: A5 now checks code that it never saw. I expect few or no
   new failures (the facts of the node do not depend on `multi`; the twins of 16 shapes
   agree), but it is not measured. Plan B, if a failure class is no real gap and cannot
   be fixed in the stage: a copy gives only positive evidence (`ran`), and its
   `silent` / `escapes_at` do not fail. It keeps both fixes and loses the two mutation
   tests on copies.
2. A later check (A3, A4) can fail on a program of section 1 once A5 passes.
3. The #97 class in `multi` programs.

Decisions of the user:

1. A5 by location on copies (recommended: the oracle gets stronger and `c2_deadcap_multi`
   is caught), or the minimal rule of the Z4C review (no A5 check when the handled body
   or the performer is a copy: no risk, no cover).
2. One gate run for O95, O96 and O97, or one each.
3. The A4 wait of a copied clause frame by location (O95b) before Z4C or not; the full
   following of copies as later stages.
4. The order of the removals of section 4.
5. The comment on issue #95: it is wider than its text (class R), the facts are right,
   the dead-capability form of the first comment stays a correct failure.
