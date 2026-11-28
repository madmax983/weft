# Stage LENDS: design (scout, main a52814d, on top of C10 dc4f80c)

Scratch: `/home/user/weft-work/lends/` (`p/` the probes of C10, `x/` the experiments,
`probes/` the probe set of this design). Binaries: main `main2/bin/weft-main`, C10
`c10/bin/weft-c10`. All verdicts below were made with these binaries.

## 1. The real cause (the cause in the README is not correct)

### 1.1 `effect_lends` is not the cause

The README (and `c10/gaps.md`) say: `sig::effect_lends(Async)` is true, so `sig::build`
gives `lends` = each parameter. That is false. `effect Async { fn suspend() }`
(`std/prelude.wf:13`) has no operation with a parameter, so `effect_lends("Async")` is
false. Evidence:

- `x/l1_async_lend.wf` (`fn s(v: &Vec<u64>) / async {}`; `let r = w.get(0); s(&w); print(r)`):
  clean. A param lend there would give W0301 (compare `x/l4_push_baseline.wf`: W0301).
- `x/l5_log_lend.wf` (`/ log`, `Log.info(msg: String)`): clean.
- `x/e1_log.wf` (n09 with `/ log`) and `x/e4_inferred.wf` (n09 with no stated row, but a
  call of an `async` function): the same three errors as n09. So any effect of the row
  (stated or inferred) triggers it, also one whose operations take no reference.

What the row adds is the lend of `Caller..` (`sig.rs:1098-1100`, `build`; the declared
branch `callgraph.rs:220-258` goes through `from_signature` -> `build` too): "a clause of a
caller can change a place that a result of an operation points into".

### 1.2 Mechanism M: code of a caller at depth >= 1 lends the environment of the values it gets

`transfer.rs:6098-6137` (`apply_value`, branch `FnVal::Unknown | Param | ParamResult |
Capture`, case `Given::Opaque`): code of a caller that runs with the places of a run
(`Given::Opaque(places)`) gets `code_of_caller(&[&()])` (`unknown.rs:165`): one
parameter that stands for all `places`, and it **lends** that parameter. `places` is
σ(`Run::args`) (`transfer.rs:5585-5597`, `apply_runs`), and `Run::args` is
`given_places` of all arguments (`transfer.rs:6188`, `2821`; `summarize.rs:631`): also the
places that only the environment of a closure argument reaches.

At depth 0 the same code does not do this: `code_of_caller` with `Given::Args` lends only
the reference arguments (a closure argument has a function type: no lend), and the worst
way of a task (`transfer.rs:6299-6320`) writes only `data_places` ("a place that only the
environment of a value reaches is no place that the code can change by itself"). So the
two depths disagree. The old pipeline agrees with depth 0.

When a value that `task_unsafe` (`transfer.rs:4427-4458`) marks runs as a task of code of
a caller (`as_tasks`, `transfer.rs:6339`), the lends of the nested runs of code of a
caller inside it become `task_writes` of the task (`templates.rs:4640-4642`,
`places_since`), and the node reads them (`twice`): W0405 against the node, W0403 for the
fork task.

Evidence that M is the cause and that recursion and rows are not needed (all clean at run
time, old pipeline 0 errors, main in scope with "no reason"):

| probe | form | main |
|---|---|---|
| `probes/k10_byref_depth1_ok.wf` | `let c = [0]; f(\|\| { print(c.len()); f(\|\| print(v.len())) })`, no row | W0405, W0403 in scope |
| `probes/k09_byref_nested_ok.wf` | the same with a callee `z` that runs `f`, no row | W0405, W0403 in scope |
| `probes/k13_method_nested_ok.wf` | methods with `self`, no recursion | W0405, W0403 in scope |
| `x/m3_flat_byref.wf` | the task-unsafe closure reads `v` directly (depth 0) | only the true `c` errors |

### 1.3 Seed I1 for n09 and n18 (why the self form needs a row)

In the self form the closure `c0 = || y(n - 1, v, f)` is task-unsafe only because of the
`Caller..` lend of `y`. In a flat form (`p/f4.wf`, `x/f7*.wf`) the same lend is not a
lend of the closure: `summarize.rs:1579-1592` drops the lends at a run node of a value of
the interface (`fv.run_nodes`, the node gives `f` to a callee that runs it). That needs
the part `runs` of the callee. In the self form the callee is `y` itself, and in round 1
of the fixpoint of the component (`callgraph.rs:10-15`) its summary has no `runs`. So the
node is no run node, the `Caller..` lend stays, `c0` is task-unsafe (`!s.lends.is_empty()`,
`transfer.rs:4457`), M makes the task write `*v`, and the inferred parts only grow
(`Inferred::join`), so the later rounds keep it.

Evidence: `x/w3_recur_noeff.wf`, `p/g1.wf`, `x/k1_norow_coderun.wf` (no row, recursion):
the `ir` facts accept (pending, fallback). With a row (`p/g2.wf`, `x/e1_log.wf`,
`x/e4_inferred.wf`, mutual `x/v7_mutual.wf`, `x/v8_mutual_direct.wf`): rejected. With a
task-unsafe closure for another reason and recursion but no row (`x/m5_norow_readcap.wf`,
read-only `ByRef` capture): rejected too. With no reference parameter (`x/m6`): clean. So
the error needs (a) a task-unsafe value and (b) M; the row only gives (a) in the self form.

I1 alone gives no error (every rejected probe also needs M). This is a hypothesis from the
binary only: step 0 of the build confirms it with a debug count (section 7).

### 1.4 What `lends` protects (it must stay)

`lends_mut` feeds `invalidated_at` (`spec/weft.dl:196-204`: "A function value can mutate
through each reference that it gets") and `task_conflict` (`spec/weft.dl:362`). The parts:

1. Param lends of a row with a reference-taking operation (`sig.rs:1093-1096`,
   `Lower::effect_lends` `fnval.rs:861`, `perform_at` `fnval.rs:826`): a clause of a
   handler of a caller gets the reference and can change through it.
   `tests/programs/104_resume_frees.wf`, `x/l3_refeff_lend_clause_mut.wf` (W0301),
   `probes/l05_clause_changes_bad.wf`.
2. The `Caller..` lend of a performing row (`sig.rs:1098-1100`): a clause can change a
   place that an operation result points into. `tests/programs/86_op_refs.wf`
   `caller_clears` (W0301), `probes/l06_op_result_bad.wf`.
3. Code of a caller lends what it gets (`unknown.rs:150-205`): `x/u1_data_live_ref.wf`
   (W0301), `probes/l07_data_depth_bad.wf`.
4. The lends of the code that a body runs and that no caller applies again
   (`own_lends`, `templates.rs:5400-5407`).

A local handler is known at the fact level (`Sigma::local_ops`, `apply.rs:132` and
`1378`: only `code_lends` hold). A handler of a caller is not: a summary must hold for each
caller. Can a handler that the program does not show run a clause? The root handlers
(Async, Clock, Log, ..., the handlers of `sim.run`, `with_timeout`, `spawn`) are in the
runtime (`extern`, `std/prelude.wf:122-129`; the prelude has no `handle`), and they change
no place of a caller (`apply.rs:1374`). But with `--lib`, and for a function of a package
that another package calls, any caller can put a `handle` around the call. So parts 1 and
2 are modular facts and stay.

## 2. Options

- (a) Drop the effect-row lends where no clause of a user can run. Rejected. It aims at
  `effect_lends`, which is not the cause; to work it must drop the `Caller..` lend, which
  is part 2 above (needed for `86_op_refs` in each program with a handler, and sound to
  drop only for a `--bin` program with no `handle` in it and in its packages). It makes a
  summary depend on the whole program, it changes the summaries of 1499 of the 6656
  tier-1 probe files (a row, no `handle`: `grep` count), and it does not close k09, k10,
  k13, m5 (no row).
- (b) A narrower rule for the lends that a known closure gets from a callee summary in the
  self form. Rejected: an exception for one form; it does not close the in-scope flat FPs
  (k09, k10, k13) and it does not touch M.
- (d) `task_unsafe` ignores `Caller..` lends. Rejected as the fix: a `Caller..` lend also
  comes from code of a caller that a callee runs (a stored function value,
  `x/s1_stored_fn_race_bad.wf`: two tasks push to `c`; the `ir` pipeline rejects it, the
  old pipeline misses it), so a task-unsafe value with only a `Caller..` lend can race. It
  is also not needed when M is fixed.
- (c) **Chosen: "what code of a caller can change by itself"**, the same rule at each
  depth. Code of a caller changes by itself only (i) the places that it gets as data (the
  references of an argument with no function value), (ii) `Caller..`, and (iii) the places
  that a value that it gets can **give back** to it (the result, `puts`, `put_fns`). What a
  value changes when the code runs it is the summary of that value (part `runs`,
  `own_lends`), not a lend of the code. Part C1 makes depth >= 1 use this rule (closes the
  FPs). Part C2 adds (iii) at depth 0, where it is missing today (closes two holes; a
  decision of the user, section 5).

### 2.1 The holes found (in scope on main; the old pipeline has them too)

| probe | what | main | old | run |
|---|---|---|---|---|
| `x/t3_result_flow_depth0_bad.wf` | `y` spawns a task that reads `v` and gives `f` the closure `\|\| v`; `f` pushes through the result | 0 errors, in scope | 0 | data race (oracle, 3 seeds) |
| `x/u3_ret_live_ref_bad.wf` | `let a = v.get(0); f(\|\| v); print(a)`; `f` clears through the result | 0 errors, in scope | 0 | read of a freed cell |
| `x/t2_result_flow_nested_bad.wf` | t3 one level down (`z` gives `f` the closure) | W0405, W0403 (only through M) | 0 | data race |

t2 is the reason why C1 must keep (iii): a plain "lend only data places" at depth >= 1
loses t2 (a new hole). Clean twins: `x/u2_ret_live_ref.wf` (`f` only reads the result:
main clean), `x/t4_result_flow_nested_ok.wf` (t2 with a reader `f`: main FP W0405, W0403;
after C1 it stays rejected because the value exposes `*v`: that is the consistent
conservative verdict, as `x/u1_data_live_ref.wf` for data).

### 2.2 The other FPs found that LENDS does not close (record them)

- `c10/review/g/k01.wf`, `k03.wf`, `k04.wf`: `fn t(v, k) { k(v, |g| g()) }` with
  `main: t(&v, |x, h| h(|| print(x.len())))`: W0405 "gives `v` to a function value that can
  mutate it while a task reads `v..`", in scope; the old pipeline accepts k01 (k03: 1 error,
  k04 not run). Cause: code of a caller gets `v` as data (a true lend) and the task of the
  value `|g| g()` reads the places that the code can give it. Both sides are code of the
  caller (`main` checks them). A separate precision stage.
- `c10/review/g/h03.wf`, `k1.wf`: a `Kept` cell that the closure writes, run twice in the
  worst way: true worst-way errors (the old pipeline rejects too). Not a gap.

## 3. The design (C1, and C2 if the user approves)

### 3.1 The rule

For a run of code of a caller with arguments `args` (depth 0) or with the places of a run
(depth >= 1), the **exposed places** E are:

- the references of each argument that reaches no function value (the `data_places` of
  `transfer.rs:6310-6320`);
- for each function value `g` that an argument reaches (`reach_fns`), the places that its
  environment points into (`reach_refs` of that argument) if `g` can give a reference
  back: `g` is not a known `Closure`/`Made`/`Item`; or its summary is not there
  (`cx.sums.closure(c).ok()` is `None`); or its result type can hold a reference, an `rc`
  handle or a function value (`ir_props(ret).holds_refs`, `ir_has_fns`, `nonportable`); or
  its summary has `puts`, `put_fns` or `ret.places` / `ret.flows`. Else nothing of its
  environment.

The code reads all the places (as today) and lends E and `Caller..` (not all the places).
This is coarse on purpose: a value that can give one reference back exposes its whole
environment. It is sound: a reference that code of a caller holds comes from data, from
`Caller..`, or from a value that gives it back (result, `puts`); a perform with a reference
argument inside `g` is a lend of `g` itself (part 1 of 1.4, `perform_at`), which its own
summary applies where the code runs it.

### 3.2 C1 (depth >= 1): the code points

1. `crates/weft-sema/src/analysis/summary.rs:172` `Run`: new part
   `exposed: Vec<IPlace>` ("the interface places of `args` that code of a caller can change
   by itself: data and the places that a value gives back"). Always a subset of `args`.
2. `crates/weft-sema/src/analysis/transfer.rs:2342` `RunOf`: new field
   `exposed: Vec<PlaceId>`. Fill it in both constructions:
   - `transfer.rs:6184` (`Given::Args`): `exposed_places(cx, body, st, args)` (new
     function next to `given_places`, `transfer.rs:2821`), the rule of 3.1;
   - `transfer.rs:6204` (`Given::Opaque(ps, _)`): the exposed places that the `Given`
     carries (point 3).
3. `transfer.rs:2319` `Given::Opaque(&[PlaceId], bool)` becomes
   `Opaque { places, exposed, multi }` (or a third tuple field). Sites:
   - `transfer.rs:5585-5597` (`apply_runs`): `exposed` = σ(`run.exposed`) with the same
     `iplaces`; the places of a nested slot (`n.args`, `5591-5594`) count as exposed (code
     of the callee, conservative);
   - `transfer.rs:5707`: pass it;
   - `transfer.rs:6299-6306` and `6381` (the values that code of a caller gets):
     `exposed` = `data_places` ∪ the exposed places of the other values ∪ `Caller..`;
   - `transfer.rs:3677` (`given_back_apps`, values that a clause gives back): `exposed` =
     `places` (no change: conservative);
   - `transfer.rs:2334` `Given::places`, `4120`, `4184`, `6168`, `6908`: read only, no change.
4. `transfer.rs:6125-6137` (the `Opaque` case of code of a caller): build
   `unknown::code_of_caller_opaque(tys, fn_ret, row)` (new, `unknown.rs` next to
   `code_of_caller`): parameter 0 = all places (reads, `ret.flows`), parameter 1 = exposed
   (reads and lends), `Caller..` read and lent. Today's summary with the lend of parameter 0
   removed, and parameter 1 added.
5. `crates/weft-sema/src/analysis/apply.rs:294` `opaque_sigma`: takes `exposed`; the
   parameters of `code_of_caller_opaque` get (places, exposed); a value of the program
   (closure) under `Opaque` keeps today's σ (all places for each parameter) (sites
   `apply.rs:424`, `523`).
6. `crates/weft-sema/src/analysis/summarize.rs:631`: `Run::exposed` from `r.exposed`
   with the same `place` map as `args`.
7. `crates/weft-sema/src/analysis/sig.rs:852` `join_run` and `941` `join_via`: join
   `exposed` (union), as `args`. Each `Run { .. }` literal gets the field (grep `Run {`).
8. `Summary::has` / `RELS` (summary oracle coverage, `docs/ir.md` 8.5): `exposed` is a part
   of `runs`; the summary oracle needs no new check (it is a subset of `args`, which it
   checks today). The fact oracle: the lends of code of a caller at a node of depth >= 1
   are fewer. The runs that it checks (A3 accesses at run nodes of code of a caller)
   check the trace against the facts: a change by code of a caller of a place that is not
   exposed cannot happen in a program that the caller accepts (the caller's W0312 checks
   the footprint of its own value against the arguments: `x/q1_caller_alias_bad.wf`,
   `probes/l08_caller_alias_bad.wf`). Step 0 runs `fo.sh` on the probes to confirm.
9. No change in the IR, the interpreter, the verifier, `spec/weft.dl`, `rules.rs`,
   `diagnose.rs` or `codes.rs` (no new relation, no new code). `docs/ir.md`: the
   paragraph "Code of a caller" (line ~5584) and `unknown.rs` (map N2): "it lends the places
   that it can change by itself (3.1), it reads all". `docs/plan/core-ir.md`: an "LENDS as
   built" paragraph; `docs/plan/r0z-census.md`: the rows.

### 3.3 C2 (depth 0): the code points (needs the decision of section 5)

`transfer.rs:6098-6170` (`Given::Args`): after `code_of_caller`, the run node also lends
the exposed places of the function values of the arguments (3.1, second bullet): add them
to `Applied::lends` (the vector that is today only `env`, `transfer.rs:6150-6166`;
`templates.rs:5371-5374` gives `lends_mut` and `reads_at` at the node). They become
`own_lends` (`templates.rs:5402-5407`) where no entry of `runs` gives the value again, so
the summary of the body gets the part `lends` (as for F13.2). The worst way of the task
(`transfer.rs:6339-6420`): `all_places` = `data_places` ∪ these exposed places.

## 4. Adversarial variants

| variant | probe | main now | after C1 | after C1+C2 | why sound |
|---|---|---|---|---|---|
| self form, reads `v` (n09) | `probes/k01_n09_ref_param_ok.wf` | FP W0405x2 W0403 (pending) | clean (pending, fallback; old clean) | same | `c0` returns `()`, no puts: nothing exposed |
| method self (n18) | `probes/k02_n18_method_self_ok.wf` | FP W0405 | clean | same | as above |
| self form, no read | `probes/k03_self_noread_ok.wf` | FP | clean | same | |
| other rows | `probes/k04_log_row_ok.wf`, `k05_inferred_row_ok.wf` | FP | clean | same | |
| mutual recursion | `probes/k06_mutual_ok.wf`, `k07_mutual_direct_ok.wf` | FP | clean | same | |
| value spawns two tasks | `probes/k14_self_spawn_twice_ok.wf` | FP | clean | same | the tasks only read |
| temp and two refs | `probes/k11_temp_arg_ok.wf`, `k12_two_refs_ok.wf` | FP | clean | same | |
| flat, no row, in scope | `probes/k08`, `k09`, `k10`, `k13` | FP-IR in scope (k09, k10, k13) | clean in scope | same | M only |
| bad twin of C10 | `weft-wt/c10/.../n09_ref_param_bad.wf` | W0405x2 W0403 | same | same | `c0` changes `*v` (row `mut(v)`): its own `muts` |
| flat / nested / method / mutual bad | `probes/l01`-`l04` | rejected | same | same | the value's own `muts` and `lends` |
| clause changes the lent value | `probes/l05_clause_changes_bad.wf` | W0301 (+W0314, W0405) | W0301 stays | same | part 1 of 1.4 (perform lend), untouched |
| op result across a perform | `probes/l06_op_result_bad.wf` | W0301 | W0301 | same | part 2, untouched |
| data at depth 2 | `probes/l07_data_depth_bad.wf` | rejected | rejected | same | data is exposed |
| caller alias | `probes/l08_caller_alias_bad.wf` | W0312 + | W0312 stays (the `v` task errors go) | same | the caller checks its own value |
| stored fn race | `probes/l09_stored_fn_race_bad.wf` | W0312, W0405 (old: none) | same | same | lends of the item `k` (unknown run), not M |
| `rc` handle in the env | `probes/l10_env_rc_bad.wf` | W0401x3 W0405 | same | same | nonportable capture; group change through a data `Rc` argument |
| result flow, depth 1 | `x/t2_result_flow_nested_bad.wf` | W0405 W0403 | stays | same | `\|\| v` returns a reference: exposed |
| result flow, depth 0 | `x/t3_result_flow_depth0_bad.wf` | HOLE | HOLE | W0405 | C2 |
| result flow, live ref | `x/u3_ret_live_ref_bad.wf` | HOLE | HOLE | W0301 | C2 |
| reader twins | `x/u2_ret_live_ref.wf` / `x/t4_result_flow_nested_ok.wf` | clean / FP | clean / FP | FP / FP | conservative, as `x/u1_data_live_ref.wf` |
| `puts` instead of result | (to write) `t6`: `f(\|out: &Vec<&Vec<u64>>\| out.push(v))`, `f` pushes through it | ? | must be rejected | rejected | `puts` exposes |
| a result that is a closure | (to write) `t7`: `f(\|\| (\|\| v))` | ? | rejected | rejected | `ir_has_fns(ret)` exposes |
| generic pass-through | (to write) `t5`: `fn ap<T>(x: T, k: fn(T))` with `T` = a ref-returning closure | ? | as today for data | | a by-value `T` argument is data if it holds references (`byval_refs`) |
| `multi` resume, abort, `with_timeout`, `sim.run` around the self form | (to write) `k15`-`k17` from k01 | ? | clean / same errors | | no change in the multi, abort or root-handler parts |

## 5. The decision for the user

C2 closes two holes (t3: a data race; u3: a read of a freed cell; both pipelines accept
both, in scope on main). With the language of today (a function type with no row says
nothing about what code of a caller changes) the only sound closure also rejects the
reader twin u2, which main and the old pipeline accept: the same verdict that the
language gives today for a data argument (u1 is rejected). It is not a new W code; it
applies the rule "a function value can mutate through each reference that it gets"
(`spec/weft.dl:196`) to the references that it gets back from a value. No tier-1 probe has
the type form (`grep 'fn(fn(...) -> &|Option<&|Rc|fn'`: 0 files), so the gate does not
move for C2; generic forms are possible (probe t5). Recommendation: approve C2 in this
stage (one more Applied part, ~30 lines), or a follow-up stage LENDS-R with its own review.
C1 does not depend on C2.

## 6. Expected ledger and census effect

- C10 FP rows: `n09_ref_param_ok` and `n18_method_self` (also `c10/p-out/n09_ref_param_ok.wf`,
  `c10/review/g/g09.wf`): FP-IR -> nofault. They stay pending (`NESTED_TASK_RUN`, and C10's
  refusal R-SELF-PLAIN), so the `ir` facts accept and the old pipeline decides (clean).
  The fallback count does not change.
- In scope on main: k09, k10, k13 (new probes): FP-IR -> nofault in scope.
- Sample (131 tier-1 files with a type `fn(fn(`): 18 rows with "a task mutates" errors on
  main, all both-reject (the old pipeline rejects too), 0 nofault. These are the rows whose
  diagnostic lines can change (fewer `v` task errors); none should change verdict. Scaled
  to the 547 files with a function-typed parameter: about 40 to 75 rows with changed
  diagnostic lines, no verdict change expected. Option (a) would change the summaries of
  1499 files (22 % of tier 1).
- Tier 2: run the sigdiff gate; expect a few changed signatures (`lends` parts of bodies
  that give closures to code of a caller at depth >= 1 get smaller).

## 7. Tests and order (TDD)

0. Step 0 (builder, before code): confirm 1.2 and 1.3 with a debug count: in n09, the
   `lends_mut` rows at the nodes of the task come from the `Opaque` code-of-caller
   summary (`transfer.rs:6125`). If not, stop and report.
1. Probes: `tests/gate/probes/fixes/r0zlends/` with the k01-k14 clean twins, l01-l10 bad
   twins, t2/t3/u3 (bad) and u2/t4 (clean twins), t5-t7, k15-k17. Each with the C10
   header style; `//~ CODE` markers where a file goes into `tests/programs`.
2. `tests/programs`: one program `NNN_code_lends_exposed.wf` with a bad and a clean case
   (l07 bad, k10 clean; with C2 also u3 bad, u2 marked as the stated conservative verdict).
3. Unit tests in `crates/weft-sema/src/tests.rs`: `exposed_places` on a closure that
   returns `()`, one that returns a reference, an `Item`, a parameter value; the summary of
   `z` in k09 has `runs[0].exposed` empty and `args` = `[*v]`.
4. `cargo test -p weft-check --test programs`, `--test agreement_random` (no new input
   relation: no generator change), the gates (`tools/gate/work/gates-t1.sh`), `ev.sh` with
   `evcmp.py` on the sample and on `tests/gate/probes/fixes/r0zc10`, `fo.sh` on all new
   probes (fact oracle, summary oracle) with 3 configurations.

## 8. Files that change

C1: `crates/weft-sema/src/analysis/{transfer.rs, apply.rs, unknown.rs, summary.rs,
summarize.rs, sig.rs}`, `crates/weft-sema/src/tests.rs`, `docs/ir.md`,
`docs/plan/core-ir.md`, `docs/plan/r0z-census.md`, new probes. C2: also
`crates/weft-sema/src/factgen/templates.rs` (only if `Applied::lends` needs a new mark).
Overlaps: C10 (`transfer.rs` self-form code), NREF (`transfer.rs` code of a caller),
RCODE (`unknown.rs`, issue #101). Build after C10 merges.

## 9. Size and risks

Size M (C1 about 120 lines with the summary part; C2 about 30).

- R1: I1 stays (round-1 seed of a self form). After C1 it gives no error, but other
  joined parts of round 1 (`runs[].how`, `task`) can stay too wide. Check the summaries of
  y in k01 with and without the fix (step 0).
- R2: a lost diagnostic in a both-reject row where the only `v` error came through M and
  the program is bad for that reason. Each changed row of `evcmp.py` must keep a
  diagnostic, and a bad row must keep its fault-related error.
- R3: the coarse rule of 3.1 keeps some FPs (t4: a value that returns a reference exposes
  its whole environment). Correctness first: accepted.
- R4: the fact oracle at run nodes of code of a caller of depth >= 1: fewer `lends_mut`
  rows; a trace where code of a caller changes a place that is not exposed must not occur
  in an accepted program. `fo.sh` on the probes and the tier-1 fact-oracle gate.
- R5: `Run` is in each summary: the sigdiff gate shows each changed `runs` part.

## 10. Probe files (copies in `probes/`)

`probes/k01`-`k14` (clean twins), `probes/l01`-`l10` (bad twins), `probes/h01` = x/t2,
`h02` = x/t3, `h03` = x/u3 (holes / must reject), `h04` = x/u2, `h05` = x/t4, `h06` = x/u1
(the conservative reader twins). The experiments that found the cause are in `x/`.
