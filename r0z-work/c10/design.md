# Stage C10, design version 2: the re-entrant parameter of a recursive higher-order function

Version 1 is `design-v1.md`. The review is `design-review.json` (two reviewers,
GO-WITH-CHANGES). This version has each required change. Sections 1 (the cause) and 2 (the
findings of review round 1 of Z9c-C, and the table of the form of two levels) of version 1
stay as they are; read them there. The corrections of the review to those sections:

- `--reasons` sorts the notes and removes equal texts, and `note_pending` drops a second
  note with the same text. So `--reasons` does not show that `z` adds no note. The claim is
  true from the code: the run in `z` is at depth 0.
- The facts of the recursive form are NOT the facts of the form of two levels. `y` of
  `p/r_a1_plain_ok.wf` has two tasks (the value slot of the node, and the item slot of the
  capture in the closure, `spawns_in`, `opaque`, `fork_task`), places, `kept` and
  `task_reads`. No program in scope on main has an item slot of a capture in a closure that
  code of a caller runs. So the form of two levels is no evidence for the fact oracle.
  Step 0 of the build runs the fact oracle on the self form before all other work.

## 3. The design

No new language rule, no new fact relation, no rule of `spec/weft.dl`, no IR change, no
change of the interpreter, the fact oracle or `weft-verified`. The facts of each body are
the facts of main.

### 3.1 The summary part `reentry`

`Summary::reentry` and `Inferred::reentry` (`BTreeSet<u32>`): the parameters of a function
item whose value gets a closure that calls the function again with the same value. Each
path of the summary carries it: `Inferred::join` (the union; it returns true when the part
grows, so the worklist runs the callers again), `sig::build`, the declared branch of
`callgraph::summary_of`, and `callgraph::stated`. `to_effect_sig` does not read it.

The analysis notes a skip with `note_reentry(function, parameter)`: a thread-local set,
keyed by the function. `callgraph::infer` clears it at its start and before each
`emit_parts`, and takes the entries of the function of the node after `emit_parts`. Each
run of `infer_rows` starts with a clear (the start of `infer`). An entry of another
function never goes into a summary.

### 3.2 The definition side: the self form

In `apply_value`, branch `FnVal::Param(i)`, `Given::Args`, depth 0, no `op`: a new function
`self_code(cx, r, i, args, callee)` gives `Some(SelfCode { param, closure, capture })`. The
loop over `reach` sets `Apps::self_code` only around the application of `Closure(g)`. At
the note site of `apply_runs` (depth 1): rule E stays as it is; if `self_code` is set, the
run is the run of capture `k`, and `fns == {Param(i)}`, the node notes the marker of
R-SELF-ALONE (3.4) in place of `NESTED_TASK_RUN` and calls `note_reentry`. Else the note of
main. The conditions of `self_code` (new functions, no edit in the middle of `nested_how`):

- R-SELF-NOHANDLER (new in version 2): the program has no user handler
  (`Program::handlers` is empty; `sim.run` and `with_timeout` make none). So no clause of a
  caller exists, no continuation is captured, and no copy of stage R0k (the kont view, the
  rest view, the R0k-a copies) applies to a program with the self form. This makes I4 of
  the proof true as a condition, not through a fact rule.
- R-SELF-ROOT: the node is in the root body of a function item `Y`, not in a cycle.
- R-SELF-PLAIN: parameter `i` is a function type that is `plain_param`; each other
  parameter and the result of `Y` are `ref_free` with no function type; `Y` has no type
  parameter (`FnDecl::generics == 0`).
- R-SELF-ONE: the values of the callee operand are exactly `{Param(i)}`; one argument, its
  values exactly `{Closure(g)}`, `maker(g)` is the body of the node, `g` is not `once`;
  `one_flow(p, body, g, None)`.
- R-SELF-CAP: capture `k` of `g` is `Kept`, its source is the local of parameter `i` with
  no projection; each other capture is `Kept`, of a `ref_free` type with no function type.
- R-SELF-CALL: the body of `g` has no body inside it and no cycle. Its only terminator
  outside the cleanup blocks that is not `Goto`, `Switch`, `Return` or `Unreachable` is one
  `Call` with `Callee::Fn(Y, _)`; argument `i` of that call is `Copy(env.k)`, the only read
  of `env.k` in the body.
- R-SELF-RO (new, change 2 of both reviews): `g` writes no place of its environment. No
  statement of the body of `g` is an `Assign`, `Drop`, `Consume`, `Uninit` or `UnwindValue`
  of a place whose local is the `Env` local, no operand moves such a place, and no
  terminator has such a destination. The summary of `g` has no `rebinds`, `moves` and
  `late_muts`, and its `muts`, `puts`, `put_fns` and `stores` have a root below capture `k`
  only (the environment of the value `f` itself, which `Y` gives to its own code; step 0
  prints these parts for c10 and fixes the exact test).
- R-SELF-QUIET: the summary of `g` and the summary of `Y` of now: `tasks` empty, each
  `performs` of `Async`, `waits` empty, not `multi`, not `unknown_multi`; `g` has one run.

### 3.3 The use side: only an inert value

`inert_value(cx, v)` (fail-closed: each case that is not in the list is not inert):

- `FnVal::Closure(c)`: the declaration has NO capture (the test reads
  `ClosureDecl::captures`, so each mode, also `Cap` and `Kont`, makes it not inert), it is
  not `once`, and `sums.closure(c)` is there.
- `FnVal::Item(f, _)`: the function has a body in the IR (not extern, not an intrinsic),
  `sums.get(f)` is there, and its `reentry` is empty.
- `FnVal::Made`, `Param`, `ParamResult`, `Capture`, `Unknown`, and an empty value set: not
  inert.
- The summary: `muts`, `lends`, `puts`, `put_fns`, `stores`, `rebinds`, `late_muts`,
  `tasks`, `waits`, `task_effects` empty; each `performs` of `Async`; not `multi`,
  `unknown_multi`, `unknown_runs`, `caller_muts`, `pins`; each `reads` has a root of its own
  parameters (`Param`, `Held`) or `Caller`. `transfer::local_reads` is NOT used: it is true
  for `|g| g()`, the value of `z` in c10.

Why the test is fail-closed: a closure with no capture has no environment, so its code
names only its own frame, its parameters and the items that it calls. The summary test
removes each way to reach a place of a caller through an item or a row (`muts`, `lends`,
`caller_muts`, a perform to a handler), each way to keep the argument (`puts`, `put_fns`,
`stores`, a task of a scope of a maker), and each code that the analysis does not know
(`unknown_runs`, `multi`). The reads with a root of its own parameters are the reads of the
argument that it runs: the closure of `Y`, which is code of the callee.

In `call_out`, before `apply_runs`, `reentry_args(cx, r, f, &summary, args)`: for each `i`
of `summary.reentry`: (A) the self call (the node is the call of R-SELF-CALL in the body of
the closure of the self form of `Y`: a check of the form only); or (B) each value of
`reach_fns(args[i])` is inert and the set is not empty; else
`note_pending(NESTED_TASK_RUN)` (R-SELF-VALUE). Rule E and `TASK_RUN` stay as on main.

R-SELF-ESCAPE is a scan of the IR at the end of `callgraph::infer`: for each function `Y`
with a non-empty `reentry`, each `Const::Fn(Y, _)` operand in a statement, in the arguments
or the callee value of a terminator, and each `UnwindAction::OnAbort(Y)`, in any body, notes
`NESTED_TASK_RUN`. It does not depend on the order of the components or on
`transfer::operand`.

### 3.4 R-SELF-ALONE

The skip counts only if the program has no other reason. The node notes a marker
(`clause::SELF_FORM`, an internal reason text) in the list of the pending notes, at the
place of the note of main. `clause::take_pending` gives each reader the list of main (the
marker becomes `NESTED_TASK_RUN`, equal texts removed, the order kept). Only two readers
take the raw list: `infer_rows` (it puts the notes back), and the decision of
`factgen::run` after a first emit with no failed body, with its twin in
`factgen::reasons`: if each note of the list is the marker, the list is empty and the
program is in scope; else the marker is the note of main. So after a failed first emit
(the R0k-a copies), in the kont view and in the rest view the note is there as on main
(`review/q2.wf`: NESTED and KONT_CAPTURED, the fallback of main). `review/q4.wf` has a user
handler: R-SELF-NOHANDLER keeps its note.

The use-side note and the definition-side note have the same text. The unit tests tell
them apart with the part `reentry` and with a counter of each refusal
(`transfer::self_counts`, a thread-local that the tests read).

## 4. Soundness

### 4.1 The fixpoint, and what the proof rests on

The transfer of each round is the transfer of main: a note is no part of the state, and
`reentry` only adds notes at callers. So the least fixpoint of each other part is the
fixpoint of main, and the iteration ends as on main (one more growth for `reentry`). The
notes add up over all rounds: a condition that holds in one round and fails in a later
round gives the note of main, so each condition is fail-closed in each round.

The worst case of the recursion: "`Y` runs `f` one time as plain code, and each run of `f`
can run `f` again from inside its own argument, as often and on each task where `f` runs
that argument". The summary of main has it from round 1 (the `reach` rule of the node); the
later rounds only add the how of the slots. The proof does not use that how. It rests on
exactly these bases:

- B1 (conditions of the definition side, each one a test of the IR or of a value set):
  R-SELF-NOHANDLER, -ROOT, -PLAIN, -ONE, -CAP, -CALL, -RO, -QUIET.
- B2 (the use side): each value that reaches a `reentry` parameter is inert, or the node is
  the self call, or the program is pending as on main (R-SELF-VALUE, R-SELF-ESCAPE).
- B3 (R-SELF-ALONE): a program with another reason keeps each note of main.
- B4 (the facts of main, the second guard only): the worst way of code of a caller at the
  node of `Y` (ADR 0006: a closure with `muts` is a task of the value slot, W0403 and
  W0405, `review/h1.wf`) and the W0314 of the part `task_effects`. B1 makes both cases
  impossible in scope; the probes pin that their verdicts do not change.

Invariants of the activation tree (the same proof at each depth of the recursion, so it
holds for the Kleene limit):

- I1. An activation of `g` runs only while the activation of `Y` that made it waits at the
  node: `g` goes only to the node (R-SELF-ONE); the value is inert, so no place keeps `g`,
  and its tasks are on its own scopes, `sim.run` or `with_timeout`, which end before it
  returns.
- I2. An activation of `Y` other than the first is the callee of the self call of an
  activation of `g` (R-SELF-ESCAPE; rule (A) is the only use with a value that is not
  inert).
- I3 (corrected). `g` writes no cell of its environment (R-SELF-RO) and reads `Kept` cells
  of plain data (R-SELF-CAP). The maker `Y` can write such a cell, but only when it does
  not wait at the node: before the node, or after the call returns (`review/a2.wf`,
  `g/g02.wf`). By I1 no activation of `g` runs then. A task of `Y` that writes the cell
  cannot be active at the node: the node is in the root body (R-SELF-ROOT), and each task
  of a scope ends at the end of its scope body.
- I4 (now a condition). No clause of a handler of the user runs: the program has none
  (R-SELF-NOHANDLER). `Y`, `g` and the value perform only `Async` (R-SELF-QUIET, inert),
  which the runtime handles.
- I5. The places: `Y` touches its own frame and its plain arguments by value; `g` reads
  the cells of I3 and its own frame; the value touches its own frame only.

By I5 two activations share a place only if it is a `Kept` cell that several activations
of one `g` read while their `Y` waits (I1, I3): reads do not race, the frame is live,
nothing moves twice (`g` and the value are not `once`). So (a) the facts of `Y` are
complete for `Y`; (b) a caller with an inert value has no place that the callee or the
value can reach; (c) each other value, and each program with another reason, keeps the
result of main.

### 4.2 The two findings of review round 1 of Z9c-C

As version 1, section 4.2 (no change): each H1 probe and each H2 probe fails R-SELF-ONE,
R-SELF-PLAIN or R-SELF-CALL, or the note is at a call of an item or in a block body. The
`once` class inside the self form keeps a pending note, so `check_pending` reads `z1` and
the W0502 of rule E rejects as on main. The unit test
`the_probes_of_review_round_1_keep_the_reason_of_main` stays.

### 4.3 Step 0 and the evidence

Step 0: the smallest change that skips the note (the value test `fns == {Param(i)}` under
the code `Param(i)` only), a release build, and `fo.sh` with more seeds and 1 to 4 workers
on s01 to s09 and on `review/` a2, a3, a4, a5, a6, a7, g5, g8, g9, h2, h3, k2. A failure of
the fact oracle stops the stage: no change of the oracle, no refusal that hides it.

Then `ev.sh` with both binaries on all of `p/` and `review/` (each sub-directory): no row
from `held` to `HOLE`, no row from `nofault` to `FP-IR`. A program with a self form and an
old hole of #78 or #101 in another place can leave the fallback: that is listed, not a
blocker; the nested twin of a hole blocks.

## 5. Probes (`tests/gate/probes/fixes/r0zc10/`)

The lists of version 1 (s01 to s09, r01 to r11, n01 to n13), and from the reviews:
`s10_runs_g_ok`; `n15_g_writes_kept_bad` (h1, g12, h01 to h06), `n16_maker_writes_kept_after_ok`
(a2, g02), `n14_kept_write_seq_ok`; `r12_once_pure_row_bad`; `r13_escape_*` (a local, an
argument, a field, a `Vec`, a result, an operation argument, a spawn wrapper; each with a
`once` twin that keeps W0502); `r14_async_handler_*` (e1r, e2r, e3r, c1_r, d1_rp, d2_rp);
`n19_user_effect_bad` (e5r), `n20_clock_bad` (e6r); `r15_extern_item_value`;
`r16_local_handler_value`; `n17_mutual_caller` (both orders, inert and `once`);
`n18_method_ref_self` (g09: main rejects it today, the verdict stays); `c01_kont_view`
(q2), `c02_fn_op_under_handler` (q4), `c03_rest_view`; `r17_dead_call`; `r18_test_block_once`;
`n21_two_self_nodes`, `n22_self_node_and_spawned_closure`; `s11_with_old_hole` (the self
form and `u_b6` in one file: recorded, the hole of #78); `r19_value_local_once_ok` (g5,
g9), `r20_value_ref_across_g_bad` (g7).

## 6. Files

As version 1, and `crates/weft-sema/src/analysis/clause.rs` (the marker,
`take_pending`), `crates/weft-sema/src/factgen/mod.rs` (`run`, `reasons`). New functions
in `transfer.rs`, no edit in the middle of `nested_how`, `nested_slots`, `check_cap_apps`
or `call_value` (stages NREF and Q01).

## 7. Deviations from the review decisions

- R-SELF-NOHANDLER is new. It is the condition form of the I4 decision, and it keeps
  `q4.wf` (the note is its only reason on main, and it has a handler whose operation takes
  a function value) with the result of main, which R-SELF-ALONE alone does not.
- R-SELF-RO reads the summary of `g` with roots: the summary of `g` holds the summary of
  `Y`, which has the parts of the code `f` on its own environment. Step 0 fixes the test.
