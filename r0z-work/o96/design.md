# O96 design: the site of a clause frame in the summary oracle (issue #96)

Stage: the fact oracle fix of issue madmax983/weft#96. Main is 565a57e. Design only: no
file of the repository is changed, no cargo. Work files: `/home/user/weft-work/o96/`
(`p/` the probe drafts, `t1-scope-resume.list`, `t2-scope-resume.list`, `t2-sample.list`,
`t2-sample-fo.txt`). All runs below are runs of `/home/user/weft-work/main/bin/weft-main`.

## 1. The cause

### 1.1 The answer in short

The ORACLE is wrong. The summary (the facts) is right, and the run is right. No fact is
missing, so the stage is an oracle fix and has no soundness side in the checker.

- The access that A3 reports: an access of the clause frame itself (or of a callee of
  it) AFTER the `scope` of the clause ended. In the issue program it is the read of `v`
  by `v.len()` at 9:19 (clause body `b2`, block `bb1`).
- The frame that A3 checks: the frame of `main` (`b0`), which waits at `handle h0`.
- The node that A3 uses: `n32 tick (perform, b1 bb0)`, `n33 tick (perform ret, b1 bb0)`.
  These are the nodes that run the clause up to its resume points (the `pre` part of the
  clause, plan stage F14). The oracle keeps them as the "site" of the clause frame.
- The node where the facts have the access: `n15 handle post (b0 bb2)`, the `Post` node of
  the `handle`. `weft-main facts i96.wf main` gives `reads_at(n15, p0)` (`p0` is `v`) and
  the edges `n32 -> n36 -> n15 -> n17`, `n15 -> n36` (the second `resume` runs the rest
  again). The perform node `n32` has `performs_at`, `escapes_at`, `may_abort` and no read
  of `v`. This is correct: `handlers::regions` and `clause_nodes`
  (`crates/weft-sema/src/factgen/handlers.rs:2711`, `2777`) put each node after a `scope`
  with a resume point into the `post` part of the clause ("Z5 as built").
- The checker uses that fact: each bad twin is W0301 with the line `handle post : mut(v)`.

### 1.2 The mechanism in the code

`FrameFacts::site` (`crates/weft-interp/src/oracle/facts.rs:435`) is, for a clause frame,
"the nodes of the site that run the code of the clause now". `FactOracle::enter` sets it
to the nodes of the perform. One place changes it, `FactOracle::step` (line 3349):

```rust
if comp.clause && comp.waits(&fr.cur) {
    fr.site = Some((comp.unit, comp.post.clone()));
}
```

`Comp::waits` (line 657) is true for a node of kind `handle`, `resume`, or a call with
`resumes_at`. So the site goes to `Post` when the CLAUSE FRAME ITSELF leaves such a node.
This is a static rule about the node that the clause frame leaves. The true condition is
dynamic: "the continuation of this activation of the clause was resumed". The two differ
in two forms:

- Form 1 (issue #96): the `resume` is an op of a scope body frame (a light frame,
  `LIGHT`), not of the clause frame. The clause frame leaves a `scope` node, `waits` is
  false, the site stays at the perform nodes. `check_summary` (line 3784) then checks the
  frame of `main` with `self.above` = the perform nodes.
- Form 2 (new, the mirror; not in any issue): the clause frame leaves a nested `handle`
  whose handled body did NOT resume the continuation of the clause. `waits` is true for
  each `handle`, so the site goes to `Post` too early. A3 then checks code of the `pre`
  part with the `Post` node. The facts have that access at the perform node (correct).

The scope body frame is light: `Machine::step` (`machine/exec.rs:235`) takes the path of a
frame that the oracle does not follow, so no `wait_begin` (A4) and no A3 runs for its ops.
`Machine::resume` (`machine/effects.rs:162`) has hooks for a clause frame on top, for a
runtime resume node (Z4b) and for a handled body with a record (Part B). It has no hook
for a scope body. The comment of `nested_check` says so: "a scope body of Z5 is a light
frame that the oracle does not follow".

### 1.3 Evidence (3 configurations each: seed/workers 1/1, 2/4, 3/2; the same result in each)

All programs are in `o96/p`. "in scope" = no note `--facts=ir: the old pipeline checks`.

| Program | Form | check | fact oracle on main |
| --- | --- | --- | --- |
| `i96` (the issue, `multi`) | 1 | 0 errors, in scope | A3 at `n32`, `n33`, read of `v`, 9:19 |
| `once` (one `resume` in the scope) | 1 | 0 errors | A3 at `n32`, `n33`, read of `v` |
| `b3_once_clear_ok` (`v.clear()` after the scope, `once`: the rest ended) | 1 | 0 errors | A3, write of `v` |
| `dest_scope` (`total = scope { s => resume(1) }`) | 1 | 0 errors | A3, write of `total` |
| `b7ok_nested` (two scopes) | 1 | 0 errors | A3 at the read after the outer scope; the read inside it is not checked |
| `b9ok_loop` (scope in a `while`) | 1 | 0 errors | A3 |
| `s09_post_callee_ok` (`show(&v)` after the scope) | 1 | 0 errors | A3 (a callee of the clause) |
| `s10_callee_handle_ok` (the `handle` in `fn run`) | 1 | 0 errors | A3 in `run` at `n12`, `n13` |
| `v2_post_perform_ok` (`log()` of an outer handler after the scope) | 1 | 0 errors | A3, read of the capability `Log` |
| `v3_task_ok` (a task in the scope, write after the scope) | 1 | 0 errors | A3, write of `v` |
| `d_rev2_oc09`, `d_rev2_oc10`, `d_rev2_sc_k` `_ok` (direct twins of the R-MAKER probes) | 1 | 0 errors | A3 with the text of #96 |
| `nh_pre` (a nested `handle Log` with no `resume` of `tick`, then `print(v.len())`, then `resume`) | 2 | 0 errors | A3 at `n15 handle post`, read of `v` |
| `v8_nh_noperform_ok` (the nested body performs nothing) | 2 | 0 errors | A3 at `handle post` |
| `v7_nh_write_ok` (`v.push(2)` after the nested `handle`) | 2 | 0 errors | A3 at `handle post`, write of `v` |
| `n04_fail_before_ok` (`handle fail {..} in { prep(v[0]) }`, `v.push(x)`, `resume(x)`: a natural form) | 2 | 0 errors | A3 at `n16 handle post`, write of `v` |
| `direct` (no scope), `before` (read before the scope) | - | 0 errors | pass |
| `inside` (read inside the scope after the `resume`) | - | 0 errors | pass: not checked (light frame) |
| `b8ok_branch`, `b8ok2_branch` (`if c { resume(()) }` in the scope) | 1 | 0 errors | pass: `regions` puts the code after such a scope in `pre` AND `post` |
| `a4_clause_ref_dead_ok` (the clause reads `v` before the scope too) | 1 | 0 errors | pass by luck: the perform node has a read of `v` of the `pre` part |
| tier 1 `r0z5/p1_post_after_scope_ok` | 1 | 0 errors | pass by luck: the perform node reads `st.count` for the argument closure |

Facts of form 2 (`nh_pre`): `reads_at(n26, p0)` at the perform node `n26`
(`performs_at(n26, c0)`), and no read at `n15`. Correct: the read is before the resume
point.

The two rows "pass by luck" show the second face of the bug: today A3 compares the wrong
node, so it can also ACCEPT wrong facts (an access that is at the perform node but not at
`Post`). The fix makes the check correct in both ways.

### 1.4 The soundness side (bad twins on main)

No hole. Each program that faults is rejected in scope, and the diagnostic names the node
that the oracle ignores:

| Program | Fault | main |
| --- | --- | --- |
| `b1_clear_then_resume` (`multi`: scope, `v.clear()`, `resume`) | dangling `r` | W0301, `handle post : mut(v)` |
| `b4_push_then_resume` | dangling `r` | W0301, `handle post` |
| `b5_inside_clear` (the clear inside the scope after the `resume`) | dangling `r` | W0301, `handle post` |
| `b7_nested` (clear in the outer scope after the inner one) | dangling `r` | W0301, `handle post` |
| `b8_branch` (resume on one path) | dangling `r` | W0301, `handle post` |
| `b9_loop` | dangling `r` | W0301, `handle post` |
| `v1_clause_ref_bad` (the clause holds `q = &v[0]` across the scope, the rest clears `v`) | dangling `q` | W0301, `resume : gets v, and it can mutate through it` |
| `v2_post_perform_bad` (an outer clause clears `v` after the scope, then `resume`) | dangling `r` | W0301, `handle post` |
| `v7_nh_write_bad` (form 2: `v.clear()` before the `resume`) | dangling `r` | W0301, `tick : mut(v), the footprint of the handler` (the perform node) |
| `d_rev2_oc09`, `d_rev2_oc10`, `d_rev2_sc_k` `_bad` | dangling | W0301, `handle post` |

Clean twins are accepted (`b3_once_clear_ok`, `v1_clause_ref_ok`, `v3_task_ok`,
`v7_nh_write_ok`): no false positive.

### 1.5 Why the gate of main is green

`weft-gate fact-oracle --tier 1` on main: 1861 pass, 0 failures
(`main/gates/t1/fact-oracle-t1.md`). No tier-1 program has form 1 or 2 with an access that
only one of the two nodes has. The direct twins of the Z4 review were kept out of tier 1
for this reason ("Z4 as built": `d_once_scope_resume_ok`, `sc_d_scope_then_run_ok`).
Tier 2 has no fact-oracle gate (`gates-t2.sh` runs `oracle` and `run` only). A sample of
62 of the 14194 tier-2 files with `resume(` and `scope {` passes `fo.sh` on main
(`t2-sample-fo.txt`).

### 1.6 Shared with #95 or #97?

No. #95 and #97 are failures of A5 in `FactOracle::clause_run` (which frame and node of
the handled body "runs the clause" at a perform: a copied frame with `uid` 0, a second
instance of the same static handler). #96 is A3, in the state `FrameFacts::site` that
`step` and `check_summary` use. The three share the files (`oracle/facts.rs`,
`machine/effects.rs`) and the area "the node of the site for a clause frame", not the
cause. One contact point with O95: if O95 gives a copied frame a state in the oracle, it
must copy `FrameFacts::site` with it (the design below keeps the new state in that field,
so a clone of `FrameFacts` is sufficient).

## 2. The fix (oracle only)

### 2.1 Part 1: the site of a clause frame follows the resume event (closes #96)

Rule: a clause frame names its code with the nodes that run the clause until the
continuation of ITS activation is resumed for the first time. From that event on it names
its code with `Post` of the `handle`.

1. `crates/weft-interp/src/oracle/facts.rs`
   - `FactOracle::step`: remove the static change of `fr.site` (lines 3343 to 3351).
   - New `pub fn clause_resumed(&mut self, uid: u64)`: if frame `uid` is a clause frame
     (`comp.clause`), `fr.site = Some((comp.unit, comp.post.clone()))`. The same value as
     today. Idempotent (a second `resume` of a `multi` continuation).
   - The module text (A3) and the comment of `Comp::waits` (it stays for `check_summary`,
     where "the frame waits, so it checks with the nodes of the frame above" is correct).
2. `crates/weft-interp/src/machine/effects.rs`, `Machine::resume`, after `rec.k.resume()`
   is `Ok` and before the frames of the continuation go on the stack:
   - Find the clause frame of continuation `k`: the last `Frame::Clause { cont }` of the
     current task with `cont == k`; the frame directly above it is the clause frame
     (`perform` pushes the mark, then the frame). If it is `Frame::Code(cf)` and
     `tracked(cf.uid)`: `fo.clause_resumed(cf.uid)`.
   - A pure helper `clause_owner(frames: impl DoubleEndedIterator<Item = Below>, k) ->
     Option<u64>` beside `nested_chain`, with unit tests in `mod tests`.

About 40 lines. The search by `k` is exact for each form of a resume point:

| Who runs the `Resume` op | Stack from the mark up | Today | After |
| --- | --- | --- | --- |
| the clause frame (direct `resume`, a kont region of Z4, a copy of R0k-c1) | `Clause{k}`, clause | flip when the frame leaves the `resume` | flip at the event |
| the block of `sim.run` or `with_timeout` (Z4b) | `Clause{k}`, clause, `Timeout` or `Sim`, block | flip when the frame leaves the call | flip at the event |
| a handled body with a record (Part B) | `Clause{k}`, clause, (`Handle`, body)+ | flip when the frame leaves the `handle` | flip at the event |
| a scope body (Z5) | `Clause{k}`, clause, (`Scope`, light body)+ | NO flip (#96) | flip at the event |
| a nested `handle`, no resume of `k` (also: a clause of the nested handler resumes its own `k2`) | - | WRONG flip (form 2) | no flip |

The moment of the flip moves from "the frame leaves the location" to "the event". Between
the two the clause frame runs only the end of the terminator (the write of the result).
`clause_nodes` puts each node of a resume point that is not its `Main` node into `post`
(`after = point && at == TERM && phase != Phase::Main`), so the event is the exact border.
The read of the operand (`resume(k)` of a site local, stage R0k-a) is before the event:
it stays at the perform node. The builder gives the result to a temporary or `_0` (checked:
`dest.wf`, `dest_scope.wf`), so no program changes at that point.

### 2.2 Part 2 (recommended, a decision): A4 at a resume in a scope body

Today no A4 wait starts at a resume in a scope body (`wait_begin` needs a followed frame
on top). So the oracle does not check that the `resume` node of the scope body lends or
frees what the rest changes while the clause frame holds a reference. The facts have the
rows (`lends_mut(n81, p0)`, `resumes_at(n81, c0)` in `a4_clause_ref_dead_ok`), and the
checker uses them (`v1_clause_ref_bad` is W0301). This is not a failure, it is a blind
spot. Step 2 of section 4 (a kont region in a scope body) needs it: "Z4 as built" says "A4
checks the clause frame across the region", and in a scope body the `Resume` of a region
is an op of a light frame.

- `machine/effects.rs`: `scope_chain(frames)`: from the top, only light code frames and
  `Frame::Scope` marks, then the clause frame above its `Frame::Clause { cont }`. If
  `cont != k`: fault "fact oracle (scope resume): a scope body of a clause resumes a
  continuation that is not the continuation of the clause frame below it" (as Z4, Z4b,
  Part B). Else `fo.scope_wait_begin(top light uid, clause frame, heap, task)`.
- `oracle/facts.rs`: `scope_wait_begin`: the nodes are the `resume` nodes of the current
  location of the light frame that have `resumes_at`; the wait is of the clause frame
  (its component, its references), with the key of the light frame. If the light frame is
  not followed any more, or no node has `resumes_at`: no wait, and a new counter of the
  report counts it (no failure in this stage).
- `machine/exec.rs`, the path of a frame that the oracle does not follow in `step`:
  `fo.wait_end(uid)` for a light `uid` before `light_step`; and the wait is dropped when
  the frame ends or unwinds.

About 80 lines. It adds checks on programs in scope (the 41 probes of `fixes/r0z5` and
tier 2), so a failure there is possible. A failure would be a real gap of the facts of
Z5: stop and report it, do not hide it. Build Part 2 as a second commit, after Part 1
passes the tier-1 fact oracle.

### 2.3 What does not change

- No change in `weft-sema`, `weft-check`, `weft-facts`, the spec, the IR, the verifier,
  the verified code. No program changes its pipeline, its facts or its verdict. ADR 0002
  does not apply.
- The engine does not change: the hook runs only with the fact oracle. A run without
  `--fact-oracle` is bit-identical.
- A3 still does not check an access that a scope body frame makes, nor the frames below
  a scope body (light frames, follow-up F19.3). `inside.wf` passes because nothing checks
  it. This limit is old and stays; it is not #96.

### 2.4 The oracle does not get weaker

In each form where today's rule and the new rule agree, A3 compares the same nodes. In
form 1 and form 2 A3 compared a wrong node; the new node is the one that `clause_nodes`
defines. Tests that pin it (tests first; "fails on main" is the red state):

New, in `crates/weft-interp/tests/summary_oracle.rs`:

1. `a_clause_that_resumes_in_a_scope_body_names_its_later_code_at_post`: `once` and `i96`
   pass with the facts of the generator (fails on main, the text of #96). Mutation M1:
   `reads_at(Post, v)` removed: A3, the text names `handle post`. Mutation M2: the read
   moved from `Post` to the perform nodes: A3 still fails (main accepts this wrong
   summary).
2. `a_clause_with_a_handle_before_its_resume_names_its_code_at_the_perform_node`: `nh_pre`
   and `v7_nh_write_ok` pass (fail on main at `handle post`). Mutation M3: the read or
   the change at the perform node removed: A3 names the perform node.
3. `a_handled_body_that_does_not_resume_keeps_the_clause_before_its_resume`: tier 1
   `r0z4pb/a22_branch_ok` (`ask(false)`): passes on both. Mutation M8: `reads_at(perform,
   v)` removed: A3 fails (on main it passes: the oracle looks at `Post`).
4. Pins of the forms that do not change (green on main and after): M5 the direct form
   (the second program of `the_frames_of_a_handled_body_and_of_a_clause_are_followed`)
   with `reads_at(Post, v)` removed fails A3; M6 Part B `r0z4pb/a01b_post_read_ok` with
   the read at `Post` removed fails A3; M7 Z4b `r0z4b/p01_post_part_ok` (or a variant
   with a site read after the call) with the read at `Post` removed fails A3.

Existing tests that pin A3 and must stay green with no edit:

- `summary_oracle.rs`: `a_missing_muts_place_of_an_applied_summary_fails_the_summary_oracle`,
  `a_missing_reads_place_of_an_applied_summary_fails_the_summary_oracle`,
  `a_missing_muts_place_of_a_closure_summary_fails_the_summary_oracle`,
  `a_missing_put_fns_place_of_a_closure_in_a_field_fails_the_summary_oracle`,
  `a_missing_puts_place_of_an_rc_object_fails_the_summary_oracle`,
  `a_missing_put_fns_place_of_a_closure_in_a_vec_fails_the_summary_oracle`,
  `a_closure_that_captures_a_local_by_reference_and_that_a_callee_stores_passes`,
  `a_clause_that_resumes_with_a_site_local_reads_it_at_the_perform_node` (the test of the
  border "operand before the resume point").
- `fact_oracle.rs`: `the_frames_of_a_handled_body_and_of_a_clause_are_followed` (`pre` at
  the perform, `post` at `Post`, `summary_skipped == 0`), the corpus tests, and the probe
  sets `the_probes_of_the_handled_resumes_pass_the_fact_oracle` (Part B),
  `the_probes_of_the_runtime_resumes_pass_the_fact_oracle` (Z4b), the kont regions
  (`fixes/r0kc`, `fixes/r0z4`), `the_probes_of_the_reentry_of_a_clause_pass_the_fact_oracle`,
  `resumes_at_with_no_record_fails_the_oracle`, `a_record_with_no_resumes_at_fails_the_oracle`.

New in `fact_oracle.rs`: `the_probes_of_the_scope_resumes_pass_the_fact_oracle` (the
accepted in-scope programs of `fixes/r0z5` and `fixes/o96`; no test runs `fixes/r0z5`
today). Part 2: `a_resume_in_a_scope_body_with_no_region_fails_a4` (`lends_mut` and
`releases_at` of the `resume` node of the scope body removed on `a4_clause_ref_dead_ok`
with the rest that clears `v`).

Unit tests of `clause_owner` (`machine/effects.rs`): direct; a scope chain (one and two
scopes); a handled body; a `Timeout` and a `Sim` marker; two activations (`Clause{k1}`,
clause, `Clause{k2}`, clause: `k2` gives the upper frame, `k1` the lower one); no mark
(a `resume` on the stack of a task): `None`.

## 3. Adversarial variants of the mechanism

| Variant | Result | Why |
| --- | --- | --- |
| two resumes (`multi`): one in the scope, one after | flip at the first; the second is a direct `resume` with A4 as today | `i96` |
| a perform of the same operation in the rest (a second activation) | each clause frame has its own state; the search is by `k` | scope form: `SCOPE_RESUME_AGAIN`, the fallback (`x1_runs_again_ok`); direct form: as today |
| a clause of a nested handler resumes its own continuation | only that frame flips | `nh_pre` |
| a nested `handle` with no resume, or with a resume on one path | flip only on the path that resumes | `a22_branch_ok`, `b8ok*` |
| loops | once `post`, always `post`; a block in a loop is in `pre` and `post` in the facts, the event selects the correct one | `b9ok_loop`, `l1_loop_ok` |
| nested scopes | the chain has light frames and `Scope` marks only | `b7ok_nested`, `n1_nested_ok` |
| a `multi` resume of an OUTER handler copies the clause frame | the copy has `uid` 0: no state, no check, as today | O95 decides if copies get a state |
| a `resume` in a task or in a closure that another body runs | no mark with `k` on the stack of the task: no flip, no fault | such a program is in the fallback |
| recursion (the `handle` in a recursive function) | one mark and one `uid` for each activation | A5 of #97 is another check |
| abort and unwind of the rest, a clause that ends with no resume | the frame is in unwind mode (trace conformance and C4 only), or never flips | as today |
| `with_timeout`, `sim.run`, a late deadline | the block frame is above the marker of the call; the mark with `k` is below the clause frame | equal to today |
| a callee of the clause after the scope, a perform of an outer handler after the scope | `passed_down` gives `Post` to the frames below; a clause frame that the perform starts gets `Post` as its site | `s09_post_callee_ok`, `v2_post_perform_ok` (the direct form `v2d` passes on main) |
| the site was `None` at `enter` (the perform came from a frame of another component) | after the event the site is `Post`, as today | unchanged |
| code of a caller that runs the value again | the fallback | not in scope |

## 4. After the fix: which refusals can go (a second step, not in this stage)

Step 1 (this stage) moves no program: the refusals are in `weft-sema`.

1. R-MAKER, the scope-body form (`Inst::kont_region`, `kont_region_with`,
   `crates/weft-sema/src/factgen/instantiate.rs:3626`, `3681`). Tier 1, 6 files:
   `fixes/r0z4/rev2_oc09_scope_run_ok` and `_bad`, `rev2_oc10_scope_make_ok` and `_bad`,
   `rev2_sc_k_scope_then_run_ok` and `_bad`. Each has only this refusal (by reading the
   programs against R-ROW-K, R-A5, R-SITE, R-REC, R-AFTER, and census A; not by a build). The 3 clean files leave the fallback with no
   error; the 3 bad files become W0301 in scope (the old pipeline rejects them today).
   Their direct twins fail only A3 on main (`d_rev2_*` above).
   The work: `cb` of a `Scope` body is `clause::scope_chain_clause`; the maker can be the
   clause body or a scope body of the chain while the run node is in a scope body
   (`rev2_oc09`, `rev2_sc_k`: the maker is the clause, the run is in the scope: the
   condition `m != b` refuses them too; "Z4 as built" says that the first build of Z4 took
   them, and review round 2 found the A3 failure with them).
   Checks that it needs: Part 2 of this design (A4 across a resume in a scope body); the
   check "a clause frame resumes only the continuation of its activation" for a scope
   chain; the rules of Z5 for the region (a task of the scope across the rest, `reads_at`
   at the `resume`, `SCOPE_RESUME_AGAIN`); V21 for `e.i` in a scope body; `fo.sh` on the
   3 clean files and the mutation `no_resume_region` on one of them; a design review with
   the variants "a spawn before the run", "the run two times", "the value to a task".
2. R-PB-CHAIN (`fixes/r0z4pb/a23_scope_around_ok`, `a23_scope_inside_ok`, 2 clean files).
   Answer to census B: #96 does not block it after this stage (the search by `k` does not
   depend on the kind of the chain). It still needs its own stage: one chain of scope
   bodies and handled bodies in `clause::scope_chain_clause` with the task facts of Z5;
   `nested_chain` (`machine/effects.rs:1602`) must take a `Frame::Scope` mark and a light
   frame (today `Below::Other`: a record with such a chain is the fault
   `NESTED_BAD_FRAMES`); `nested_record` and `at_nested_resume` read `self.frames` only
   (a light frame on top gives `Skip`). Part 2 is written so that the mixed chain is a
   small extension.
3. Not tied to #96: R-MAKER of `a20_make_outside` (a clause local to its upvar in a
   handled body of a record), R-MAKER form 2 (`rev_m01`, `kont_chain`), each other
   refusal of census A and B. This stage does not help them and does not block them.

Sum for tier 1 after both later steps: 8 files (6 + 2). Tier 2: no known row.

## 5. The gate

- The stage changes `crates/weft-interp/src` (`oracle/facts.rs`, `machine/effects.rs`,
  and `machine/exec.rs` for Part 2). So `interp_hash` changes: both tier-1 oracle caches
  and the tier-2 `ir` cache run again. Expected: no verdict and no detail column changes
  (the engine is the same without the fact oracle). The builder diffs the old and the new
  TSV without the `interp` column: 0 rows.
- `weft-gate fact-oracle --tier 1` (about 11 minutes): 0 failures; the pass count grows by
  the clean probes of `fixes/o96`. This is the gate that decides the stage.
- Before the full gate: `fo.sh` with both binaries on (a) `fixes/r0z5`, `fixes/r0z4`,
  `fixes/r0z4b`, `fixes/r0z4pb`, `fixes/o96`; (b) the 499 tier-1 files of
  `o96/t1-scope-resume.list`; (c) a tier-2 sample of files with `resume(` and `scope {`,
  and of files with a `handle` inside a clause (tier 2 has no fact-oracle gate).
- I94 lands first. It changes `heap.rs`, `MakeClosureIr` in `exec.rs` and `copy_frames`
  in `effects.rs`; this stage changes `Machine::resume` and the helpers at the end of
  `effects.rs`. No shared function. I94 keeps `uid` 0 for a copied frame, so the hook
  sees the same stacks. To pay the oracle run one time, build O96 on the I94 commit and
  run the caches once for both; the same holds for O95 and O97 (the same two files): one
  order, O96 first (the smallest), then one cache run for the group.

## 6. Probes (drafts in `o96/p`; the target is `tests/gate/probes/fixes/o96/`)

Clean, in scope, fail the fact oracle on main, must pass after Part 1:
`s01_scope_post_read_once_ok` (`once`), `s02_scope_post_read_multi_ok` (`i96`),
`s03_scope_post_write_once_ok` (`b3_once_clear_ok`), `s04_scope_result_ok` (`dest_scope`),
`s05_nested_scopes_ok` (`b7ok_nested`), `s06_scope_loop_ok` (`b9ok_loop`),
`s07_scope_post_callee_ok` (`s09_post_callee_ok`), `s08_scope_post_perform_ok`
(`v2_post_perform_ok`), `s09_scope_task_post_write_ok` (`v3_task_ok`),
`s10_scope_in_callee_ok` (`s10_callee_handle_ok`), `d_once_scope_resume_ok`
(`d_rev2_oc09_scope_run_ok`), `d_scope_make_ok` (`d_rev2_oc10`), `sc_d_scope_then_run_ok`
(`d_rev2_sc_k`), `n01_handle_before_read_ok` (`nh_pre`), `n02_handle_before_write_ok`
(`v7_nh_write_ok`), `n03_quiet_handle_before_read_ok` (`v8_nh_noperform_ok`),
`n04_fail_handler_before_write_ok` (`n04_fail_before_ok`).

Clean, pass on main, pin the border: `s11_branch_no_resume_ok` (`b8ok_branch`),
`s11_branch_resume_ok` (`b8ok2_branch`), `s12_clause_ref_ok` (`v1_clause_ref_ok`),
`s13_clause_ref_dead_ok` (`a4_clause_ref_dead_ok`, the A4 probe of Part 2).

Bad twins (rejected in scope on main and after, W0301): `s02_scope_post_clear_multi_bad`
(`b1`), `s05_nested_scopes_bad` (`b7`), `s06_scope_loop_bad` (`b9`), `s08_scope_post_perform_bad`
(`v2_post_perform_bad`), `s11_branch_bad` (`b8`), `s12_clause_ref_bad` (`v1_clause_ref_bad`),
`n02_handle_before_write_bad` (`v7_nh_write_bad`), and the three `d_*_bad` twins.

A program that fails today with #96 can have a second failure behind the first one. Only
the build shows it. A draft that still fails after the fix does not go into tier 1: it is
a new finding, with its message, for the user.

## 7. Files that change

- `crates/weft-interp/src/oracle/facts.rs` (`step`, new `clause_resumed`, the module
  text; Part 2: `scope_wait_begin`, the report counter).
- `crates/weft-interp/src/machine/effects.rs` (`resume`, `clause_owner`, unit tests;
  Part 2: `scope_chain`).
- `crates/weft-interp/src/machine/exec.rs` (Part 2 only: the end of a wait of a light
  frame).
- `crates/weft-interp/tests/summary_oracle.rs`, `crates/weft-interp/tests/fact_oracle.rs`.
- `tests/gate/probes/fixes/o96/*.wf`, `tests/gate/manifest-tier1.tsv`,
  `tests/gate/oracle-ir.tsv`, `oracle-ast.tsv`, `baseline-tier1.jsonl`.
- `docs/ir.md` (8.5: the site of a clause frame; 6.1: the note of R-MAKER),
  `docs/plan/core-ir.md` ("O96 as built"; the notes of R-MAKER and R-PB-CHAIN),
  `docs/plan/handoff.md` (#96), `docs/plan/r0z-census.md` (no row closes in this stage).
- Not changed: `crates/weft-sema`, `weft-check`, `weft-facts`, `weft-verified`, `spec/`.
  The comment of R-MAKER in `instantiate.rs` ("the summary oracle A3 fails there, issue
  #96") changes with step 2, not here.

## 8. Size, risks, decisions

Size: S for Part 1 (about 40 lines of code, the tests and the probes); S to M with Part 2.

Risks:

1. A program in scope passes today only because A3 compares the wrong node, and the
   facts do not have the access at the correct node. Then the fix shows a real gap of the
   facts (`pre` or `post` part). Tier 1 decides (1861 programs); tier 2 has no
   fact-oracle gate, so the sample of section 5 (c) is the only evidence there.
2. A second failure behind #96 in one of the new probes (section 6).
3. Part 2 adds A4 checks on the programs of Z5.
4. Textual conflicts with O95 and O97 in `Machine::resume` and `oracle/facts.rs`.

Decisions of the user:

- D1: Part 2 in this stage (my advice: yes, as a second commit, the same cache run), or
  with the step that lifts R-MAKER.
- D2: form 2 (a nested `handle` with no resume before the `resume` of the clause, for
  example a local `fail` handler in a clause) is a new finding on main. A comment on #96
  or a new issue. I wrote nothing to GitHub.
- D3: one cache run for I94, O95, O96, O97, or one for each.
- D4: when to schedule step 2 (R-MAKER, 6 files) and the stage of R-PB-CHAIN (2 files).

## 9. Notes for the work

- `check --reasons` prints `--reasons: pending: ...` also for a program that is in scope
  through a record (for example `r0z4pb/a01_direct_ok`). The fallback is the note
  `--facts=ir: the old pipeline checks the program`. `fo.sh` uses that note.
- The CLI `facts` output of `dest_scope.wf` has no row for the plain `u64` local `total`,
  and the oracle still names `total` (it reads the facts of `factgen::components`). I
  think the CLI prints a pruned set; I did not check the code. Use a `Vec` in a probe to
  see the rows.
- M7 and M8 are checked against the facts of main: `r0z4b/p01_post_part_ok` clears `w`
  after the call of `with_timeout`; `r0z4pb/a22_branch_ok` has the read of `v` at the
  perform node `n60` and at `Post` (`n20`).
