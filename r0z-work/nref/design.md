# Stage NREF (R0z): a narrower R-NREF of the locals for a value that the run node knows

Design only. Base: main 565a57e, binary `/home/user/weft-work/main/bin/weft-main`.
Scratch: `/home/user/weft-work/nref/` (`cores/`, `p/`, `k/`, `*.tsv`, `edge/`).

## 1. The rows and the real cause

Rows of tier 2 (`target/gate/probes-tier2/`):

| Row | File | Old | Fault | `check --reasons` with main |
|---|---|---|---|---|
| 28 | `r3/oracle/runs/g4p/p25005.wf` | W0405 (line 113) | none | one reason: `pending: ... NESTED_TASK_RUN` |
| 29 | `r3/oracle/runs/t3/p148.wf` | W0312 (line 92) | none | one reason: `pending: ... NESTED_TASK_RUN` |
| 31 | `r3/oracle/seeds3/gen3_18180.wf` | clean | none | one reason: `pending: ... NESTED_TASK_RUN` |

Each row has only this reason (`--reasons` gives each reason, not only the first one).
The text is "... with no nested slot: a local that can hold a reference or an `rc`
handle, a value that runs other values, or another refused form".

The node and the value of each row (found by reduction, `cores/`):

- Row 31: `apply(|| { ...; scope { s3 => s3.spawn(|| print(r2())) }; print(0) })`. The
  callee `apply` runs the closure g as plain code. A task of g runs the capture `r2`
  (`let r2 = || v1[0]`, a closure of `main`): a value that the node knows, from a capture
  of g (part 3 of Z9c, stage Z9d).
- Row 29: the same form, `r3 = || two2.b[0]`.
- Row 28: `with_timeout(50.s) { spawn_join(|| print(r6())) }`. The block is g, the item
  slot of `spawn_join` in g runs `r6 = || w5.ns[0]` (the form of `fixes/r0z9d/p07`). The
  first statement of `main` (`apply(|| { scope { ... pt4 ... t4.join(); v1.get(0) } })`)
  is NOT a nested run: alone (`cores/r28_p25005_head.wf`) it is in scope with main, and
  the `ir` pipeline gives no error. The old W0405 of the row comes from that part (the old
  pipeline does not see the join through the tuple pattern).

The cause is R-NREF of the locals (`transfer::plain_bodies` in `transfer::nested_how`).
The evidence: for each row, a twin with the same structure and only plain types is in
scope with main and passes the fact oracle (`p/t31.wf`, `p/t29.wf`, `p/a3.wf`: "no
reason"; `fo.sh`: ok in the three configurations). So no other refusal of `nested_how`
or `nested_slots` refuses the structure of a row.

The smallest trigger is not one of the forms that the census names. It is the temporary
of a by-reference capture:

```
fn apply(f: fn()) { f() }
fn main() {
    let v1 = [1, 2, 3]
    let r2 = || v1[0]          // captures [ByRef _1]:  _3 = &_1; _2 = closure c0(move _3)
    apply(|| { scope { s3 => s3.spawn(|| print(r2())) }; print(0) })
}
```

`_3: &Vec<i64> (Temp(Operand))` is a local of `main`, so `plain_bodies(main)` is false
(`cores/r31_gen3_18180_core.wf`: NESTED_TASK_RUN; `p/g1a.wf`, the same program with
`struct C { k: u64 }` and `|| c.k`, has a `Kept` capture and is in scope). So on main
EACH nested slot of a known value is a program whose closures have only `Kept` captures
of plain data. Each closure that captures a `Vec`, a `String`, a struct with a `Vec`
(a `ByRef` capture) is refused. This is the real width of the rule.

All the locals that `plain_local` refuses in the rows:

- Row 31: the `&Vec` capture temporaries in `main`; in the local closure `h3` of g the
  `&Vec` temporaries of `clear_v(&v1)` and `v1.push(4)`; after the node `rc5: Rc<R>` (from
  `mk_r()`), `r6: &Vec<u64>`, and the temporaries of `rc5.items.pop()` and `r6.len()`.
- Row 29: the capture temporaries; in g the struct `hhh4: H` (a function field,
  `ir_has_fns`) and the `&H` temporary of `call_h(&hhh4)`; the temporaries of `push`.
- Row 28: the `&W` capture temporary of `r6`, the `&Vec` capture temporary of the first
  closure; in the first closure (a body inside `main`, not a part of the nested run)
  `pt4: (Task<()>, i64)` (a task in a tuple), the `Option<&i64>` of `v1.get(0)`, and the
  temporaries of `push` and `get`.

## 2. Which programs R-NREF protects (the hole)

R-NREF has three parts in `nested_how`:

- (P) each parameter of the item B is `plain_param`;
- (L-B) each local of B and of each body inside B is `plain_local` (`plain_bodies(B)`);
- (L-F) each local of the body of the callee F is `plain_local`, and the tasks of F that
  run while F runs g touch no mapped place (`Nest::during_writes`, `during_reads` empty).

The hole is a hole of a value that B does NOT know (part 2: a parameter h of B; and the
value that the callee gives to g). B has no footprint of h. The slot in B has no places
of h. The caller of B applies the footprint at its item slot of B. So:

1. A reference or an `rc` handle that B, g or F holds, and that points into a place that
   h changes, is checked by no one. The alias rule W0312 does not see the writes of a
   slot task (issue #78). The item slot of the caller sees only the references of the
   caller. Probes (all with h a parameter of `par`): `b1_v16` (B holds `r = &c.n[0]`
   across the node, `c` from an operation: dangling), `b1_u13`, `u17`, `u18`, `u19`,
   `v04`, `v15` (g changes or reads the `rc` object while the task of h changes it: a
   race), `b1_v18` (a task of the callee changes it), `n01` to `n04` (a reference
   parameter, a type parameter, a getter, an `rc` handle).
2. The task cover of the fact oracle fails on the clean twins (`b1_v02`, `v03`, `v05`,
   `v17`): the write of h to the `rc` object is not behind a parameter of B, so the facts
   of the task of the slot in B do not have it.
3. A reference from an operation with the worst way of a slot of a value of the interface
   gives a false W0301 (`b1_e01_ok`), a new false positive.

For a value that B KNOWS (part 3: `FnVal::Closure`, `Made`, `Item`, from a capture of g)
none of 1 to 3 applies in that form: the apps of h have the places of B, and they go to
the start node of the slot (`mutates_at`, `reads_at`, `task_writes`, `task_reads`,
`captures`, `mut_through`, `kept` at the slot start; facts of `fixes/r0z9d/p04`:
`mutates_at(n52, p2)`, `task_writes(t0, p2)`, `call_mut(n52, p2, ...)`). The `rc` places
of a body are type places (`R.items`): each handle of the body is the same place.

What (L-B) still does for a known value, as a side effect of the types:

- a. It refuses each `ByRef` capture (the `&` temporary), so no closure of B holds a
  reference. So a store into a by-reference capture before the task (issue #104) cannot
  be in scope.
- b. It refuses each reference argument of the call (`apply2(g, &w[0])`: the `&`
  temporary). W0312 for the writes of a slot task is the old gap (#78).
- c. It refuses each local that holds an alias of the value in data (`H { f: h }`,
  `[h]`). R-NONE (`one_flow`) refuses these too: it counts each statement that names the
  local (`local_reads`), a borrow `&h` too.

## 3. The design: the rule of the capture slots for a known value

The claim. For a value that the node knows, the nested slot at `F(g)` is the capture slot
of Z9c-B at `g()` with a plain callee between. The capture slots have NO rule on the
locals of the body. They are in scope on main with references, `ByRef` captures and `rc`
handles in the body, after four review rounds (R-VIFACE, R-VSTORE, R-VREF, R-VMOVE stand
for the rule there). Both slots use the same late slot nodes and `templates::call_tasks`.

Evidence with main (section 5): each adversarial program in the capture form (`k/v_*`)
has the correct verdict in scope and passes the fact oracle; each one in the nested form
(`k/n_*`) is rejected by the `ir` pipeline today (the pending rule) or is clean in the
fallback. So the stage must only keep these verdicts.

### 3.1 The new condition

In `nested_how` (`crates/weft-sema/src/analysis/transfer.rs`, about line 5322):

```
R-NREF (P)      as main: each parameter of the item is plain_param.
R-NREF (L-F)    as main: plain_bodies(callee body), Nest::during_* empty.
R-NREF (L-B)    plain_bodies(B)                               (the rule of main)
             OR known value AND run.capture AND R-NKARG AND R-NKMOVE,
                and the node then asks nested_slots for R-NKIFACE and R-NKSTORE.
```

`known`: the one value is `FnVal::Closure`, `Made` or `Item`. A parameter of B
(`FnVal::Param`, part 2) and a value of the callee (`FnVal::Unknown`) keep the full rule
of main. So each probe `b1_*`, `n01` to `n04` of `fixes/r0z9cc` keeps NESTED_TASK_RUN.

The four conditions of the new path (each one keeps NESTED_TASK_RUN, the rule of main):

- R-NKARG (as R-VREF): each operand of the terminator of the node and its destination
  has a `ref_free` type (`transfer::ref_free`, the whitelist of Z9c-B). The terminator is
  a `TermKind::Call` (`with_timeout` and `sim.run` are calls of extern items in the IR:
  `call with_timeout<()>(const 50000ms, move _5)`); each other kind is refused. The
  type of g is an operand too: `fn(&u64)` and `fn() -> &u64` are not ref-free. (For an
  item callee, (L-F) gives this already: the parameter locals of F are plain. R-NKARG
  makes it explicit, and it covers the terminators with no callee body.)
- R-NKMOVE (as R-VMOVE): the capture of g that holds the value (`run.param`) is not a
  `ByMove` capture. (R-NMULTI refuses it in practice today, `fixes/r0z9d/n12`.)
- R-NKIFACE (as R-VIFACE), in `transfer::nested_slots`: no app of the node is a value of
  the interface of B (`Applied::run`), and no run of a capture reaches one
  (`Applied::cap_reach`). With R-NKNOWN (the value runs no value) no value of the
  interface runs in the task or in g.
- R-NKSTORE (the third clause of R-VSTORE), in `nested_slots`: no app gives a captured
  local a whole new value whose type is not ref-free or has a function type in it
  (`Applied::rebinds`). The first two clauses are R-NSTORE of main (`stores`, `put_fns`
  of the call and of each app), and R-NKNOWN has the same for the value (`stores`, `puts`,
  `put_fns`, `rebinds` of its summary).

The flag from `nested_how` to `nested_slots`: a field `refs: bool` beside each entry of
`Apps::nested` (the slot came through the new path). `nested_slots` checks R-NKIFACE and
R-NKSTORE only then. So a program that has a slot on main (plain bodies) keeps it with
the same conditions: no regression is possible there.

Each other refusal stays: R-DEEP, R-NODE, R-OUTER-TASK, R-AGAIN, R-MAKER, R-NMULTI,
R-NITEM, R-NBUSY, R-NSLOT, R-NCLAUSE, R-NSTORE, R-NONE, R-NKNOWN, R-NONCE, R-NUNKNOWN.

### 3.2 What changes, by part

- IR (`weft-ir`), IR verifier: no change.
- Analysis: `transfer::nested_how` (the split of R-NREF, R-NKARG, R-NKMOVE),
  `transfer::nested_slots` (R-NKIFACE, R-NKSTORE), `Apps::nested` (the flag), the text of
  `NESTED_TASK_RUN` (the words "a local that can hold a reference" stay true for part 2).
- Fact generator: no change planned (`templates::nested_slots`, `call_tasks` as built).
  The closure body of g in the component is the view that checks the code of g with the
  task (Z9d, "one view"); it is the view that rejects the bad `n_*` probes today.
- Summary of B: no change planned. To verify in the build: the changes of the task of a
  known value stay in the part `muts` of the summary of B (probes `k22`, `k23`).
- Interpreter, fact oracle, `weft-verified`, `spec/weft.dl`, `rules.rs`: no change. No
  fact relation, no rule, no W code. ADR 0002 asks only for a corpus program.
- Docs: `docs/ir.md` 6.4 (the rule), `docs/plan/core-ir.md` ("NREF as built"),
  `docs/plan/r0z-census.md` (rows 28, 29, 31), `docs/plan/handoff.md`.

### 3.3 Why not a rule of liveness (the other design)

"A local that can hold a reference is not live at the node" looks smaller, but it is not:
the `&` temporary of a `ByRef` capture is dead after the closure literal, and the
reference lives on in the value of the closure across the node. So the rule would let
closures with references in, with an argument about temporaries that does not hold. Row
28 also needs the locals of a closure that is no part of the run (`pt4`, `Option<&i64>`),
and row 31 a user reference and an `rc` handle after the node. A list of exceptions for
each of these forms has the same risk and no common proof. The transfer of a call has no
liveness of loans (the note of Z9c-B, R-VREF).

## 4. Soundness argument

For a known value h from a capture of g, with F(g) in the root body of the item B:

1. No task of B is active at the node (R-NITEM: the root body; a task needs a scope
   body). The task of h ends before g returns. So the only code that runs with the task is
   code of g in its scope (and tasks of g), and tasks of F (L-F: none on a mapped place;
   the locals of F are plain, so F holds no reference and no `rc` handle).
2. Code of g against the task: the closure body of g in the component has the spawn with
   the footprint of h. This view does not depend on the slot. It rejects each bad probe
   today (`n_k03`, `n_k04`, `n_k06`, `n_k11`, `n_k13`, `n_k21`, `n_k26`, `n_k32`: the `ir`
   pipeline, pending rule).
3. Code of B against the task: nothing of B runs in the window. A reference of B that is
   live across the node: the slot start has `mutates_at` of each change of the task, as
   `Main` has for a plain run, so W0301 stays (`n_k01`, `n_k07`, `n_k09`, `n_k25`,
   `n_k30`; the capture form: `v_k01`, `v_k07`, `v_k09`).
4. A store of a reference before the task (#104): R-NSTORE, R-NKSTORE, R-NKNOWN refuse
   (`n_k05`, `n_k12`).
5. A reference that F or g gets as an argument or gives back: R-NKARG, (L-F) (`n_k08`).
6. Values of the interface: R-NKIFACE, R-NKNOWN, R-NBUSY. The alias gap of #78 needs a
   value whose footprint B does not know; the new path has none.
7. `rc`: the `rc` places of B are type places, so each handle of B, of g and of h is one
   place (`n_k06`, `n_k07`, `n_k21`). A caller of B sees the change in the summary of B
   (`n_k22`, `n_k23`: to verify; the capture form `v_k22` is correct on main).
8. `once`: no change (R-NONCE, R-NMULTI, R-NONE; a known `once` value moves where g runs).

What is NOT proven here and must be shown by the build (I cannot run a changed binary in
the design phase): that the facts of the late slot of a nested known value with a `ByRef`
capture and with an `rc` place are the facts of the capture form (the task cover of the
fact oracle on each clean `n_*` twin), and item 7 for the summary.

## 5. Adversarial variants (main today; the stage must keep the verdict)

Files: `k/` (`n_*` nested form, `v_*` the capture form `let g = ..; g()`); verdicts of
`ev.sh` with main in `k-main.tsv`, `k2-main.tsv`, `k3-main.tsv`, `k4-main.tsv`.

| Variant | Probe | Main (nested) | With the stage |
|---|---|---|---|
| reference of B across the node, h pushes | `k01`, `k25` (sim), `k30` (2 calls) | both-reject (ir W0301) | full facts, rejected W0301 |
| the same, h only reads | `k02`, `k25_ok`, `k30_ok` | fallback, clean | full facts, clean |
| g holds a reference in the scope / before | `k03_bad` / `k03_ok` | both-reject / fallback clean | rejected (closure body) / clean |
| g captures a reference of B, uses it in the scope | `k04` | both-reject W0301, W0405 | rejected / clean twin clean |
| g stores a reference into a capture, then the task (#104) | `k05` | both-reject / fallback | refusal R-NSTORE (both twins) |
| h stores a reference | `k12` | both-reject | refusal R-NKNOWN |
| `rc`: g reads through a second handle in the scope / after | `k06` | both-reject W0405 / fallback | rejected / clean |
| `rc`: a reference of B into the object across the node | `k07` | both-reject W0301 | rejected / clean twin clean |
| a closure of B with a reference in its environment, run after | `k09` | both-reject | rejected |
| h reads through a captured reference, g pushes in the scope | `k11` | both-reject W0405 | rejected / clean twin clean |
| g pushes after the scope / in the scope (row 31 form) | `k13`, `k38` | fallback clean / both-reject | clean / rejected |
| a `once` value two times | `k14`, `k27` | both-reject | as main (R-NMULTI, R-NONE) |
| a reference argument of the call | `k08` | both-reject W0312 / fallback | refusal R-NKARG, (L-F) |
| a value of the interface runs in g (B has `k: fn()`) | `k20` | both-reject / fallback | refusal R-NKIFACE |
| `rc` handle from an operation in B, known h | `k21` | both-reject W0405 | rejected |
| the caller holds a reference / has a task on the object | `k22`, `k23` | both-reject | rejected by the summary of B (to verify) |
| a reference from an operation in B | `k24` | FP-IR on main (old and ir W0301) | as main |
| the node in a loop | `k29` | both-reject | refusal R-AGAIN (cycle) |
| recursion of B | `k33` | both-reject / fallback | full facts or R-AGAIN (`sigma.cyclic`); verdict kept |
| `with_timeout`: task and block | `k26` | both-reject / fallback | rejected / clean |
| `sim.clock.advance` in g | `k34` | fallback clean | refusal R-NBUSY (a perform that is not `Async`) or clean |
| a perform between (`ask()` in g) | `k35` | fallback clean | refusal R-NBUSY |
| a `multi` resume around the node | `k36` | both-reject | refusal R-NITEM (handled body) |
| the callee runs g two times (`twice`) | `k37` | both-reject / fallback | refusal R-AGAIN |
| h fails (unwind) | `k31` | FP-IR on main | refusal R-NKNOWN (`Fail`) |
| an alias of h in a struct or a `Vec` | `k27`, `k28` | rejected (W0502) | refusal R-NONE |
| h a parameter of B (part 2), all `b1_*`, `n01`-`n04` | `fixes/r0z9cc` | NESTED_TASK_RUN | no change (the full rule) |

## 6. The probes to write first (`tests/gate/probes/fixes/r0znref/`)

Twins (bad, ok) from `k/`: `a01_ref_across`, `a02_g_ref_scope`, `a03_g_cap_ref`,
`a04_rc_second_handle`, `a05_rc_ref_across`, `a06_env_ref_after`, `a07_h_env_ref`,
`a08_push_in_scope`, `a09_sim`, `a10_timeout_item_slot` (row 28), `a11_struct_fn_call_h`
(row 29), `a12_local_closure_then_task` (row 31), `a13_rc_summary_caller_ref`,
`a14_rc_summary_caller_task`, `a15_two_calls`. Refusal probes (keep the reason):
`n01_store_capture` (#104), `n02_h_stores`, `n03_arg_ref`, `n04_iface_in_g`,
`n05_rebind_fn_capture`, `n06_bymove`, `n07_param_value_ref_local` (part 2 with a
reference local: the full rule), `n08_unknown_value_ref_local`, `n09_callee_rc_local`,
`n10_loop`, `n11_handled_body`. The three cores `r28`, `r29`, `r31`. The corpus program
`2xx_nested_known_refs` with `//~` markers. Unit tests `analysis_units` `r0znref::`.
Also a conversion set (as `z9cc/conv`): each probe of `fixes/r0z9cb` with `f()` of a
local closure as `apply(f-literal)`, compared with main by `ev.sh` and `evcmp.py`.

## 7. Files that change

`crates/weft-sema/src/analysis/transfer.rs` (`nested_how`, `nested_slots`, `Apps`,
`NESTED_TASK_RUN`), `crates/weft-sema/src/tests/` or `tests/analysis_units` (`r0znref::`),
`crates/weft-sema/.../scope.rs` test lists, `tests/gate/probes/fixes/r0znref/`,
`tests/programs/2xx_nested_known_refs.wf`, `tests/gate/ledger.toml` (two `lost-clean`
entries, signed by a reviewer), `tests/gate/manifest-tier1.tsv`, `oracle-*.tsv`,
`baseline-tier1.jsonl`, `docs/ir.md` 6.4, `docs/plan/core-ir.md`, `r0z-census.md`,
`handoff.md`. No change in `weft-ir`, `weft-facts`, `weft-check`, `weft-verified`, `spec/`.

## 8. Rows

- Row 31: full facts, clean (expected).
- Row 29: full facts, no error; the old W0312 is an old-pipeline-only diagnostic of the
  part `call_h(&hhh4)` (`p/r29_notask.wf`, the row with no task, is in scope with main:
  "only the old pipeline gives error[W0312]"; no fault). A signed `lost-clean` entry.
- Row 28: full facts, no error; the old W0405 is an old-pipeline-only diagnostic of the
  first part (`cores/r28_p25005_head.wf` is in scope with main, no error, no fault). A
  signed `lost-clean` entry.

## 9. The edge time-outs of tier 2 (`tools/gate/work/census-t2-fb.txt`)

The list has 29 rows. Six are fallbacks with main (rows 28, 29, 31; the copy of `c10`;
the copies of `fd2_v2`, `fd2_v3`). The time-outs are among the 7 large files: scale
tests, not rows of a missing construct.

| File | Lines | What | Measured or from the docs |
|---|---|---|---|
| `r3/quality/gen3/stored_vec_800.wf` | 2404 | one function, 800 closures in a `Vec<fn()>` | this stage: 287 s (load 3.2), `0 error(s)`, `--reasons: no reason` (the ir pipeline decides) |
| `verify/s5/S5c_diff/scale/c8000.wf` | 16002 | scale test | this stage: 179 s (load 6.7), `0 error(s)`, `no reason` |
| `verify/s5/S5c_diff/scale/h8000.wf` | 8003 | scale test, no closure | core-ir.md 6034: 164 s with main, in scope |
| `r3/quality/gen3/ring_effects_2000.wf` | 10000 | scale test | core-ir.md 6034: 87 s with main, in scope (over the limit only under load) |
| `r3/quality/big/all_2.wf` | 25916 | two copies of the corpus; `typeck` errors W01xx, 50 codes | core-ir.md 5999, 5783: 181 s quiet; in scope by rule G (Z1-G, census row 17) |
| `r3/quality/big/all_4.wf`, `all_8.wf` | 51832, 103664 | four and eight copies | not run; not in the docs with a time |

Not run here: `all_2`, `all_4`, `all_8`, `ring_effects_2000`, `h8000` (the brief: at
most two).

What a time-out is in the tools:

- `census.sh`: `timeout 150`; the row is `TIMEOUT`, not a fallback note. It tells
  nothing about the pipeline.
- The gate (`snapshot.rs`, limit 60 s for both pipelines): two records of kind `timeout`,
  "the program is out of scope"; `classify.rs`: two time-outs are `same`, no blocker. A
  time-out of `ir` only is `crash` (a blocker).
- The baseline (`baseline.rs`, "The rule for a timeout"): a program with a `timeout`
  record on one side is "unknown"; the comparison skips it and lists it; more than 1 %
  unknown fails.

So a time-out is not a fallback for the count, but it is not "in scope" either: it is
unknown. For "0 fallbacks" each of the 7 files needs one run with no limit, alone, that
shows `no reason` (2 of 7 shown here, 3 from the docs, `all_4` and `all_8` open). For the
R0z baseline: the records of these files must not be `timeout` records written by chance
of the load. Either write them with a limit that each one meets alone (`--limit`), or
list them as known-unknown rows of the baseline (the rule of `baseline.rs` then skips
them in R3, and they have no cover). This is a decision of the user.
