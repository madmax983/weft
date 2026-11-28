# O97B design, version 2: the row of a function value that a callee runs has no destination

Version 1 is `design-v1.md`; the review of it is `design-review.json` (two reviewers,
GO-WITH-CHANGES, 10 blockers). This version answers each blocker, change and wrong claim of both
reviews, and the decisions of the coordinator and the user (section 9 maps them).
Base: main 565a57e, `/home/user/weft-work/main/bin/weft-main`. Design only: no repository file
changed, cargo did not run. Probe drafts: `o97b/p/`, `o97b/pf/` (aggregates), `o97b/review/`
(the reviewers' programs), `o97b/v2/` (new in this version). Verdicts on main of all review
programs: `o97b/scan/review-main.txt`. Scans: `o97b/scan/`.

Sections 1.1 to 1.4 of version 1 (the gap, the code path, the variant table, the aggregate
forms) and its measurements stay true. Section 1 here gives the corrections.

## 0. The answer in short

The root, confirmed again on 22 more holes of the review (`esc.py`: each has `escapes_at(n, E)`
at the call node, a local `handler(h, E)`, and no `performs_at`): at a run of a KNOWN function
value (by the node itself or by a callee, also through a field, a result, a value that the callee
gives on to other code, or a closure that a callee made), the analysis applies the summary of the
value and pushes `escapes_at`, but the facts give no local handler as the destination of its
row. One more face: a stated row of a function type is trusted where the value is not known, and
nothing checks that the row is true.

The stage has three commits, in this order:

| Commit | What | Closes | New rejections of clean programs |
| --- | --- | --- | --- |
| Part 0 (rule) | W0705 at every place where a function value goes into a place whose type states a row (user decision); row bounds for parameters with no row (0b) | r23, r23b, x2, x3b, x1 (a row that lies) | only programs with a false stated row; tiers: 0 predicted |
| Part 1 (precision, sound alone) | `Run::handled` / `RunOf::handled`; escape and `multi_at` removal only for item and code apps, only of their own entries; the made-site rule (a5) | the false W0805/W0702 (nr_ok, s2, d2, d3, r19b, nr3, nr4) and the false W0301 of a5 | none |
| Part 2 (destinations) | value-aware `arg_effects`; `reach` for runs, via runs, result runs, Callee::Value, the direct run of a known value; activation in `note_cap_apps` for item, code and callee-made closure apps | every hole of section 7 | U1 (an open-row parameter given to a runner, as its direct run already is on main), s5b and r09 (both as the old pipeline): signed `lost-clean` entries |

Part 1 can ship alone (review 1: it is precision only). Part 2 needs part 1. Part 0 is first
because part 2 trusts the stated rows of unknown values.

## 1. Corrections to version 1

- Version 1 left these holes of the same root open (all in scope on main, ir 0 errors, the run
  faults, A5 fails on the clean twin): a2, a3 (a closure that a callee made under h0, run by a
  callee or a runner), r05, r25, r25b (a value that the callee gives on to code of a caller: its
  run entry has `task`, `via_only`, `maybe` set at transfer.rs 6425 to 6431, and (a2) skipped
  `r.task`), r16 (a result run of an item maker: the maker's row is empty), r16c, r26b (a closure
  that a callee made in the frame of the run), r12 (a field written by a callee), r23, r23b (a
  false stated row in a field; the direct run has the signature `escapes_at(n49, Tick)` in r23b:
  the value is known there too). All are in this version.
- The escape removal of version 1 (by `app.handled`, by node and effect) was wrong in three ways:
  it covered closure apps (b1: a new hole), it could take the caller's own `served_at` (nr2: the
  fix cancels itself), and a removal by (node, effect) can take a forwarded perform of the callee
  itself (r10). Fixed in 3.2.
- The static destinations of (a3) and of the type-only `arg_effects` gave new landing edges on
  clean programs that main accepts (g1_alias_landing_ok, g2_struct_landing_ok: new W0302). Fixed
  in 4.1 and 4.2: the static side is value-aware and respects `handled`.
- "The scans found only rejected programs" measured only active destinations; the static-edge
  risk and the refusal risk are in 4.3, with the consumer list of review 1.
- W0705 through an aggregate is a memory hole (r23, r23b), not only an effect-type rule. User
  decision: part 0.
- s5b: the old pipeline also rejects it (W0301). It is a lost-clean row against main only.

## 2. Part 0: W0705 for every place that holds a function value with a stated row

User decision: the row of a function type must be true wherever a value of that type is made or
stored. Today W0705 (`arg_effect_outside`, `spec/weft.dl` 306) checks only a function argument
of a parameter whose type states a row (`templates::fn_arg_effects` 5540; the old lowering
`body/call.rs` `check_fn_arg_effects` 1859).

### 2.1 Where it misses today (main; `o97b/v2/w*.wf`, `review/r23*`, `v2/x*`)

| Site | ir W0705 | old W0705 |
| --- | --- | --- |
| struct field `S { f: work }` with `f: fn(u64) / Aux` (r23; the direct run r23b) | no | no |
| enum payload `E.A(work)`; `Some(work)` into `Option<fn(u64) / Aux>` (w8, w2) | no | no |
| tuple `(work, 1)` into `(fn(u64) / Aux, u64)` (w3) | no | no |
| `let g: fn(u64) / Aux = work` (w4) | no | no |
| result `fn mk() -> fn(u64) / Aux { work }` (w5) | no | no |
| field write `s.f = work` (w6) | no | no |
| generic result `let g: fn(u64) / Aux = id(work)` (w7) | no | no |
| `Vec.push(work)` into `Vec<fn(u64) / Aux>` (w1), a closure parameter `k(work)` (w9) | yes | no |
| an open-row parameter into a rowed place: `fn st(g: fn(u64)) -> S { S { f: g } }` (x2, x3b) | no | no |
| an open-row parameter given to a rowed parameter: `fn pass(g: fn(u64)) { call(g, 1) }` (x1) | no | no |

x3b (`v2/x3b_code_row_lie_local_bad.wf`) is the form that parts 1 and 2 cannot close alone:
`inner(s: S)` runs `s.f` (code, row Aux) under its own `handle Tick`, and `main` gives
`st(work)`. inner trusts Aux (no clause run at `g(1)`), and `Run::handled` of inner says that
inner serves Tick there, so main does not route it either. On main it is W0805 (the cause-B
false W0805 in main); after parts 1 and 2 alone it would be accepted, and the run faults. x1
and x2 are closed by part 2 too (the value is known at outer), but part 0b also rejects them at
the call, which is where the row lies.

### 2.2 The rule (ADR 0002 steps 1 to 8)

0a. The store sites:

1. `spec/weft.dl`, beside W0705:
   ```
   //   fn_store_effect(P, K, E)  the function value that node P puts into store site K performs
   //                             E, and the type of the place of K states a row.
   //   store_effect(P, K, E)     the row of the type of the place of site K at P allows E
   //                             (closed under implication).
   store_effect_outside(P, K, E) :- fn_store_effect(P, K, E), !store_effect(P, K, E).
   ```
2. `crates/weft-check/src/rules.rs`: the same rule (next to `arg_effect_outside`, 1323).
3. `crates/weft-facts`: inputs `fn_store_effect`, `store_effect`; sink
   `Violations::store_effect_outside`; `FnFacts::store_sites` (node, index, span, what) for the
   diagnostic (not a relation, as `arg_sites`).
4. `crates/weft-check/src/bridge.rs`: `each_fact` for the two inputs; `violations()` and
   `VIOLATION_RELATIONS` for the sink. `factgen/prune.rs` keeps their nodes.
5. `diagnose.rs`: W0705 at the site: "this function value performs `E`, which the type of its
   place does not allow" (the field, the element, the variable, the result).
6. `codes.rs`: W0705 text "A function value performs an effect that the type of its parameter
   or of its place does not allow." Rules: both relations.
7. `tests/programs/2NN_row_stores.wf`: each site of 2.1 with `//~ W0705`, and a clean case of
   each (a value whose effects the row allows; a closure that performs through a captured
   capability an effect of the row).
8. `crates/weft-check/tests/agreement_random.rs`: generators for `fn_store_effect` and
   `store_effect`.

The ir facts (`factgen/templates.rs`, a new `fn_store_effects` beside `fn_arg_effects`, with the
same `performed` set: the summaries of `Closure`, `Made` and `Item` values (all their performs,
as W0705 counts today), and the stated row of the type of a value of a caller): at each
`Aggregate` operand whose instantiated field or element type is a function type with a row
(struct, enum variant, tuple, array); at each `Assign` of a `Use` into a place whose type is such
a function type (a `let` with a type, a field write, a write through a reference, the assignment
to `_0` of a body whose stated result type is one); at the destination of a `Call` whose type is
one (a generic result). A type that holds such a function type deeper (`Option<S>`) is checked
where its inner value is made, so one level is enough. The old lowering (`body/`): the struct
literal, the enum constructor, the tuple, the `let` with a type and the field write, with the
item values that it knows, so that the fallback does not keep the hole.

0b. Row bounds for parameters with no row (x1, x2, x3b):

- A new summary part `Summary::row_bounds: BTreeMap<u32, BTreeSet<String>>`: each parameter
  whose value (or a closure that runs it) the body puts into a place whose type states a row,
  or gives to a parameter of a callee whose type states a row or has a bound, with the allowed
  effects (the intersection over the sites). Built in `summarize.rs` from the sites of 0a and the
  argument sites of `fn_arg_effects` whose value is `FnVal::Param(i)` with no stated row, or a
  closure that runs such a parameter (the case `r0kb2/e04`: `|| run(h)` into `fn() / Run`).
  Joined by intersection per key and union of the keys (`Inferred::join`: `grew` on a change;
  finite, so the fixpoint ends); copied by `sig::build`, the declared-row branch of
  `callgraph::summary_of` and `callgraph::stated`. Worst cases: empty (no bound). `to_effect_sig`
  does not read it (no sigdiff change).
- At a call, a bound of parameter `i` acts as a stated row of that parameter: the existing facts
  `fn_arg_effect(P, i, E)` and `param_effect(P, i, E)`. No new rule: W0705 of the argument. So
  `st(work)` (x2, x3b) and `pass(work)` (x1) are W0705.

### 2.3 Blast radius of part 0

It rejects only a value that performs an effect outside a stated row or bound: a false row.

- Tier 1 (`scan/rowstore.py` on the 6126 in-scope files): 174 files have a function type with a
  row in a store place (150 a result type, 22 a field, 5 a type argument, 1 a `let`). I read the
  field, type-argument and `let` files (`henv/h03`, `c31`, `p14`, `r0kb2/e04`, `e04b`, `e05`,
  `r0z3/g4`, `c2`, `r0z2/z38`, `b2_call_fp`, `e1_call_multi`, `d4_field_fn`, `d4b`, `fd1_v1`,
  `ip7_e`, `a1`, `200_copy_steps`, `39_multi_params`, `henv/fp02`, `h01_vec_*`): each stored
  value performs inside the row. The 150 result-type files return closures that are written with
  the row. Predicted: 0 new rejections. The bound case to watch: `r0kb2/e04` `mk_box(h: fn())`
  gives `h` the bound `{Run}`; its callers give values that perform nothing.
- Tier 2: 3000 random files (`scan/t2.r3000`): 2 with such a type (`b2_call_fp`, one result
  type); 0 predicted.
- The build runs the full gate; each new W0705 row must fault or have a false row (the user's
  decision accepts the second kind; a ledger entry `changed` names the false row).
- Review programs: r23, r23b, x1, x2, x3, x3b get W0705 (each faults); r23c keeps W0705; x4
  (clean, a bound that holds) stays 0 errors.

## 3. Part 1: `Run::handled` (precision; sound alone)

### 3.1 The part

`Run::handled: BTreeSet<String>` (summary.rs `Run`): the identities of the effects that a local
handler of the body serves around EACH run of the value. It holds only for a value that runs
with the handlers of the run node: a function item, or code of a caller that is an item. A must
part.

Two values, never mixed (review 2, blocker 1):

- `Applied::handled` (callee-internal; read by the activation 4.4 and by the removal 3.2) = the
  `handled` of the callee entry that runs the value, with the nested rule of 3.3. Never the
  `served_at` of the caller's own call node.
- `RunOf::handled` (the summary of the caller, for ITS callers) = `Applied::handled` ∪
  `served_at(caller node)` when the run goes on in a frame that has the caller's handlers (3.3).

`Applied::handled` is empty for: an app with `a.closure` set (a closure of the component or a
`Made` closure: a closure runs with the handlers where it was made), a task run (`task_run`,
`task_how`, `nested`), and a value that the callee gives on to code of a caller whose code value
is not an item (3.3).

`served_at(body, block, t)` = the effects E of `local_effects(env)` for which `resolve(env, E)`
is a local handler whose `serving_paths` for E are all `Served::Local`, at a node that is not in
a task (a node in a clause has the env of the clause, outside its handler: r21). `made_under`
becomes `pub(crate)`.

### 3.2 The removal (review 1 change 1, review 2 blocker 2)

In `factgen/templates.rs` (the run-node loop, 5311): save `escapes_at.len()` and
`multi_at.len()` before `apply::main` for the app. If it is an item app or a code app with a
non-empty `Applied::handled`, remove from the NEW range only the `escapes_at` entries whose
effect is in `Applied::handled`, and the `multi_at` entries that the app added when each `multi`
effect that the value performs through its row is in `Applied::handled` (d3_item_multi_ok: main
keeps `multi_at(n35)`; the code already truncates `multi_at` this way for a task). Never by node
and effect (r10). A closure app keeps each escape (b1, b2, b3, r17, r18, r18b, r24 stay W0301).

### 3.3 Where `RunOf::handled` is built

- A direct run of an interface value (`apply_value`, code branch, `Given::Args`, depth 0):
  `served_at(node)`.
- A run by a callee (`apply_runs`), callee entry `run`: `Applied::handled = run.handled`;
  `RunOf::handled = run.handled ∪ served_at(node)` when the callee runs the value in its own
  frame (a function item, `with_timeout`, a callee value whose values are all items); else
  `run.handled`.
- Depth > 0 (a value g that runs the value): through an item g, `Applied::handled =
  g.runs[j].handled ∪ Applied::handled(of g)`; through a closure g, `g.runs[j].handled`.
- A value that the callee gives on to code of a caller (`Given::Opaque`, `via_only`; r05, r25,
  r25b, r04c): in the callee's own summary `RunOf::handled` is empty (the code can be a closure
  with its own handlers). At the caller the via app gets `Applied::handled` from the code value:
  an item runner `k`: `k.runs[g].handled ∪ run(k).handled` (the handled of the runner entry in
  the callee: r04c gets {Log}, clean); a closure or unknown runner: empty (r05: `rn` is made by
  `mkr` in outer under h0 and runs `g` with h0).
- A run through a closure of this function: `served_at` counts a local handler h only if the
  closure operand was made in this run of the handled body of h (`made_under`) (s1 faults, s1b
  is clean).
- `summarize::runs_of` (609): intersection over the `RunOf` of one key. `sig::join_run` (852):
  `x.handled ∩= r.handled`, and `handled` in the `before` tuple. `Run` constructors (sig.rs 239,
  440; summarize.rs 658) and the worst cases (`from_signature`, `from_declaration`,
  `foreign_fn_parts`, `body_worst_case`, `intrinsic`): empty. The declared branch of
  `callgraph::summary_of` and `callgraph::stated` copy `runs`. Both reviews confirmed the must
  fixpoint (an entry starts at its first run node and only shrinks; a real run has a finite chain
  of run nodes).

### 3.4 The made-site rule (a5, leftover of review 1)

Root of the false W0301 of main on a5_mk_outside_direct_ok: `value_effects` takes a local that
holds a `Made` closure as "each local effect", also when the call that made it ran outside the
handled body of the local handler. The closure then runs with the handlers of its maker (outside
h), and the make node already has the escape (`escapes_at(n14, Log)` at `mk()` in
`v2/a5_nomain_handler.wf`; with no handler in main it is W0805, correct). New, in `value_effects`
and in the activation of 4.4: a local handler h is no destination of a `Made` value if each maker
node of the value (the writer scan of `made_under`) is in a body that is not inside the handled
body of h. Guards: `r0kb1/q01_mk_row_plain_ok` and `n02_row_pass_on_ok` (tier 1, clean; their
make-node escape stays), a5 (accepted after), a4_mk_closure_direct_bad (stays W0301: made under
h0).

### 3.5 What part 1 changes alone

Only fewer escapes and `multi_at`, and fewer destinations of `Made` values made outside a
handler. Accepted after part 1: nr_ok, s2_item_direct, s1_closure_before_handle, nr3_row_ok,
nr4_callee_row_ok, d2_item_multi_ok, d2_alias_multi_ok, d3_item_multi_ok, d3_alias_multi_ok,
r19b_multi_apply_local_item_picker, a5 (each rejected on main, clean at run time). Rows of the
tiers: none found (the tier escape rows are tasks, closures and pass-on handlers).

## 4. Part 2: the destinations

### 4.1 `arg_effects`, value-aware (review 1 change 2; g2, r16)

`frames::arg_effects(p, tys, sums, body, op, env, result) -> (Vec<String>, made: bool)`: the
effects of `local_effects(env)` that the values of operand `op` can perform with the handlers of
the run node, by the writer scan of `closure_only`/`made_under` on the local (fail-closed: an
unknown writer is open):

- a `Const` item: its Row performs; with `result` (a result entry, or a type that gives back
  function types): ∪ the effects of its `ret.fns`, or each local effect if `ret.fns` has `Param`
  or `Unknown` (r16: `mk` gives `work`);
- a local whose writers are aggregates or copies: recurse into their operands (g2:
  `S { f: calm }` gives nothing);
- a closure of this function that captures no function value (`closure_only && plain_closures`):
  nothing (it performs through captured capabilities or past the function);
- a value that can be a `Made` closure, a call result, a field of a parameter, or a parameter:
  the stated row of its type ∩ local, or each local effect with no row; `made = true` if it can
  be a closure that a callee made (4.2: the `handled` skip does not apply then).

Part 0 makes the trusted stated rows true.

### 4.2 `reach` (frames.rs 956)

- (a2) `Callee::Fn`, not an intrinsic, summary known, `full`: for each entry `r` of `sum.runs`
  that is not a task run, OR is `task && how.foreign && via_only` (a value given on to code of a
  caller; `via_plain` can make it plain: r05, r25, r25b): for each argument whose values can
  reach that run (`args[r.param]`; for a `via` entry also the arguments of `r.via[*].value`; for
  `r.result` with `result = true`), each E of `arg_effects` with `E ∉ r.handled` or `made`:
  `out.extend(through(E))` (`run_dests`, HENV-SHADOW).
- `with_timeout`: the same with `through = resolve` (s16, so, r07).
- (a3) `Callee::Value` (review 1 change 3; g1): if the callee local can hold only function items
  (the same scan), (a2) for each item with its own `sum.runs` and `r.handled`; only for a callee
  value that is not known: `to(E)` for each `arg_effects` of each argument.
- The direct run of a known value (r23b): `value_effects` uses the Row performs of the summaries
  of the known item values in place of the stated row of the local's type; an unknown value keeps
  the stated row (true after part 0).

### 4.3 The readers of the full reach (review 1 change 5)

`destinations` (landing edges: `Frames::of_body`/`add` frames.rs 1934, 2049; spares
handlers.rs 721; `note_past` clause.rs 2197; `raises` summarize.rs 312, 1705); `clause_handlers`
(`Frames::runs` and the re-entry of `multi` handlers frames.rs 1974, 2045; `call_handlers` /
`run_handlers` clause.rs 3036, 3564, 3920, 4049; transfer.rs 1635, 2242; `must_written` clause.rs
2635; R-NCLAUSE transfer.rs 1805; R-VCLAUSE transfer.rs 3370; `inner_call_clauses` transfer.rs
3127; `local_code` factgen/mod.rs 3783). With 4.1 and 4.2 a new destination appears only where a
value can perform E with the handlers of the run node and the callee does not serve E around the
run. There each reader gets what the direct twin of the program gets on main (the landing edge,
the re-entry, the refusal), which is what the run does. The risk that stays: R-NCLAUSE and
R-VCLAUSE send a program to the fallback when a call with nested slots runs clauses. A program
that main checks in scope and that moves into the fallback, where the old pipeline misses the
fault, is a new hole. The build reports the refusal delta on tier 1 and tier 2 (main vs build,
`census.sh`); each moved program must be one that the old pipeline rejects; else the build stops
and the coordinator decides.

### 4.4 The activation (`note_cap_apps`, clause.rs 3050)

For each app `a` of the node with `a.kind == RunKind::Run` (also nested and via apps that became
plain) and no task (`task_run`, `task_how`, `nested` empty):

- an item app or a code app: the Row performs of `a.summary`, or for code with an open row
  (`Applied::open_row`, from `row.is_none()` in the code branch of `apply_value`) each effect of
  `local_effects(env)`; each E ∉ `Applied::handled`;
- a `Made` closure app (review 1 change 4; a2, a3, r16c, r26b): its Row performs, `handled`
  ignored, minus the local handlers that the made-site rule (3.4) removes. Sound: a callee-made
  closure has the dynamic handlers of its maker, which include the handlers of the call node when
  the maker ran during the call (r16c) or in this handled body (a2); a callee handler that is
  live there makes this an over-approximation only;
- a closure of this function: skipped;

each `Dest::Handler` of `run_dests(env, E)`, mapped through `serving_paths` to the serving local
handlers, goes into `cap_active`. `run_handlers` keeps it (4.2 put it in the full reach);
`call_clauses` adds `performs_at` and the `ClauseRun` and removes the escape as today. A direct
`Callee::Value` node whose value is known (r23b) gets its destination through `own` once
`value_effects` reads the summaries (4.2).

### 4.5 Blast radius of part 2

- Holes that close (class `fixed` once the probes go into tier 1): each bad probe of section 7.
  Tier 1 and the tier-2 sample have no row of the form (version 1, 3.2 and 3.3): no tier row
  changes to `fixed`.
- U1 (decision 5): an open-row parameter given to a runner under a local handler with a
  footprint is rejected, as its direct run already is on main (D-FNVAL-ROW):
  h1_param_norow_calm_ok. Tier rows (`scan/t1.ir5`, an argument that is a parameter or an upvar
  of one, open row, under a local handler): 19 rows in tier 1, all task runs (`sp*` of `r0z9c`,
  `r0z4pb`, `209_slot_task_with`; `go` of `r0i/r38`; `work` of `c27` spawns `job`), a callee that
  keeps and does not run (`122_cont_escape` `hold`), or an `on abort` form (`fd1_v15`): 0 U1
  rows. Tier-2 sample (`scan/t2.ir5`): 0. Each U1 row that the build finds gets a signed
  `lost-clean` entry.
- s5b (a callee handler that serves only another operation of E) and r09_rec_handled_above_ok
  (the base run is reached only through the handle, by the value n=2; the analysis is
  path-insensitive): new W0301 against main, the same as the old pipeline, and s5b as its direct
  twin s5c on main. Accepted as `lost-clean` entries for a reviewer to sign; no refusal
  (decision 4). P-OP (section 8) fixes s5b and s5c.
- Static edges: with 4.1 to 4.3, g1_alias_landing_ok, g1_item_landing_ok, g2_struct_landing_ok
  stay 0 errors (probes). Tier 1: the IR-scan rows with an aggregate or an open value and a
  running callee are closures that capture the capability (already a destination through
  `captured_handlers`) or rejected programs (`c15_res_made_b`, `c5_rc6`, `e3_stored_multi`,
  `l6a`). Predicted: 0 new errors on clean tier-1 files. The build measures it with gates-t1
  (gate, sigdiff, fact oracle, checker snapshot), the tier-2 gate, and the refusal delta.

## 5. The fact oracle

- After part 2, A5 passes on each clean twin that fails today: nr2_ok, va, vg, vh, vi, vk, vm,
  vn, vt, vz, so, s6, the f*_ok twins (f01, f02, f05 to f11, f15, f16), r07b, r15b, r05c, r09
  (A5 passes; its W0301 is the lost-clean row), and a2/a3 ok twins (to write). h2_helper_norow
  also needs O97 part 1 (approved, in build in /home/user/weft-wt/oracle).
- Mutation tests (`crates/weft-interp/tests/summary_oracle.rs`): M1 to M5 of version 1; M6
  (review 2): on r05c give the via app `handled = {Log}`: A5 fails; M7: on a clean twin of b1,
  remove the escape of the closure app in mid (a removal that covers closure apps): A5 fails at
  top; M8: on a clean twin of a2, remove `performs_at` at `quiet(c)`: A5 fails.

## 6. Interplay, order, leftovers

- Build order: after O97 part 1, Q01 (it changes the apps that `note_multi_apps` gets: merge,
  then run the O97B probes again), C10 (text only: `apply_value`, `apply_runs`, the joins) and
  NREF (nested slots are task runs: skipped). RCODE (on hold) adds `Run::held`: the same
  constructors and `join_run`. P101: a different root (version 1, section 6); either order is
  sound; run the P101 probes again after O97B.
- The false W0805 of tier-2 `r3/oracle/runs/m3a|m3b`: NOT the fork. The root is a body with a
  type error (W0102 in `handles_nested`): it has no IR, so its callers get the worst case of its
  declaration, which performs each effect. `v2/k2_fork_typeerr.wf` (a W0102 body) gets W0805;
  `v2/k1_fork_handle_ok.wf` (the same fork, no type error) is clean in both pipelines. It is the
  class of the ledger entry at line 150. No stage is needed (the program is rejected by its W01xx
  error). Optional: the worst case of a body with a type error names no effect.
- The false W0301 of main on a5 (a direct run of a callee-made closure made outside the
  handler): part 1, 3.4.
- f04 (a tuple with a function value): the fallback reason is the group-C refusal of stage F18
  ("a function value that changes places or holds a nonportable value, and that code of a caller
  can run on another thread", the note of `outer`), set off by the tuple argument
  `(fn(u64), u64)` given to code that can run it as a task. That refusal is about tasks (F18
  threads), not about destinations, so O97B does not lift it. arg_effects already walks tuples,
  so the destinations are ready when the refusal goes. The stage that removes the group-C F18
  refusal for value aggregates (its R0z census row) closes f04; until then the old pipeline
  decides it (part 0 in the old lowering does not reach it: no stated row in f04).

## 7. Probes (target `tests/gate/probes/fixes/o97b/`)

- Part 0: r23_row_lie_struct_bad, r23b_row_lie_direct_bad, v2/w1 to w9 with clean twins,
  x1_pass_open_to_row_bad, x2_store_open_bad, x3b_code_row_lie_local_bad, x4_bound_ok (clean),
  r23c (keeps W0705), `tests/programs/2NN_row_stores.wf`.
- Part 1, accepted after: nr_ok, s2_item_direct, s1_closure_before_handle, nr3_row_ok,
  nr4_callee_row_ok, d2_item_multi_ok, d2_alias_multi_ok, d3_item_multi_ok, d3_alias_multi_ok,
  r19b_multi_apply_local_item_picker, a5_mk_outside_direct_ok. Guards that keep W0301:
  b1_row_closure_bad, b2, b3 (to write), r17, r17b, r18, r18b, r24, r10, a4. Tier-1 guards that
  stay clean: q01_mk_row_plain_ok, n02_row_pass_on_ok.
- Part 2, W0301 after: nr2_bad, bw2 to bw5, b1, b2, b7, b_v1, b_v6, r2a, v5, v7, b3_param,
  c1_param_norow, s1, s4, s5, s6b, s8b, s10b, s16, s18, f01, f02, f05 to f11, f15, f16, a2, a3,
  r05, r07, r08, r09b, r11, r12, r13, r14, r15, r16, r16c, r21, r22, r25, r25b, r26b;
  g1_direct_landing_bad stays W0302. Clean after (0 errors, A5 passes): nr2_ok, q1, s1b, s6,
  s8, s10, s12, s14, s17, f14, the f*_ok twins, va..vz ok twins, so_ok, r04c, r05c, r07b, r15b,
  r16_result_run_item_ok, g1_alias_landing_ok, g1_item_landing_ok, g2_struct_landing_ok;
  r19*, r20* keep their codes. Lost-clean (signed): s5b, r09_rec_handled_above_ok,
  h1_param_norow_calm_ok. Unchanged: the task forms s7, vj, ss, r06, r27, e1; f04 (fallback).
- Mutations M1 to M8. A corpus program with `//~ W0301` for nr2 and f01 and the clean q1
  (no rule change in parts 1 and 2, but the corpus keeps the forms).

## 8. P-OP: per-operation performs and handled (the follow-up precision stage)

Why: summaries name effects, not operations, and `call_clauses` runs each clause of an active
handler. So s5c (a direct call of an item that performs only `other`, under a handler whose
`log` clause clears `v`) is a false W0301 on main today, and s5b (the same through a callee that
handles only `other`) becomes one after O97B. Both reviews agree that this is not a small
extension.

- `Perform { effect, cap, ops: Option<BTreeSet<OpId>> }` (None = each operation), the same in
  `Abort::Perform`; join: union of the ops (None absorbs). Built at each perform node (one op),
  through callees and runs; `code_of_caller` and the worst cases: None.
- `Run::handled` becomes `BTreeSet<(String, OpId)>`; `served_at` reads `serving_paths` per
  operation.
- `call_clauses` (handlers.rs 752) and `reach` run only the clauses of the operations that the
  node can perform (one `ClauseRun` per handler and operation); `apply::main` escapes per
  operation where the handler passes an operation on.
- `to_effect_sig` unchanged (named effects), so no sigdiff change.
- Files: summary.rs, sig.rs (each constructor), summarize.rs, apply.rs, transfer.rs (the code
  branch), clause.rs (`serving_paths` per operation, `call_clauses`), handlers.rs, frames.rs,
  templates.rs. Size M to L.
- Probes: s5c_direct_other_ok and s5b_passon_other_ok (clean after), their bad twins (the value
  performs `log`), a value that performs both operations, a forwarded operation, a `multi`
  operation of a two-operation effect, a task.
- Schedule: right after O97B.

## 9. The review items, one by one

| Item | Where |
| --- | --- |
| R1 B1 closure apps in the removal (b1) | 3.1, 3.2 |
| R1 B2 (a3) ignores handled (g1) | 4.2 (a3) |
| R1 B3 type-only arg_effects (g2) | 4.1 |
| R1 changes: removal of the pushed range; value-aware arg_effects; (a3) per item; Made activation; reader list; multi_at; made_under pub(crate) and Run constructors; (b) first; ship order | 3.2, 4.1, 4.2, 4.4, 4.3, 3.2, 3.1/3.3, 0, 6 |
| R2 B1 served_at of the caller's node | 3.1 |
| R2 B2 removal kind and range (r17, r10) | 3.2 |
| R2 B3 via_only (r05, r25, r25b) | 3.3, 4.2 |
| R2 B4 result run (r16) | 4.1 |
| R2 B5 callee-made closure (r16c, r26b; a2, a3) | 4.4, 3.4 |
| R2 B6 false stated row (r23, r23b) | 2 (part 0), 4.2 (direct run) |
| R2 B7 lost-clean rows (s5b, r09) | 4.5, 8 |
| U1 h1, U2 s5b, U3 g1 | 4.5, 8, 4.2 |
| leftovers: f04, W0705, m3a W0805, a5 | 6, 2, 6, 3.4 |
| O97 part 1 order | 6 |

## 10. Size, risks, open points

Size L: three commits (part 0, part 1, part 2) in one PR, or part 1 as its own PR first. Files:

- Part 0: `spec/weft.dl`, `crates/weft-check/src/{rules,bridge,diagnose,codes}.rs`,
  `crates/weft-facts`, `crates/weft-check/tests/agreement_random.rs`,
  `tests/programs/2NN_row_stores.wf`, `factgen/templates.rs`, `factgen/prune.rs`, `body/` (the
  old lowering), `analysis/{summary,summarize,sig,callgraph}.rs` (row bounds), an ADR note of the
  W0705 extension.
- Parts 1 and 2: `factgen/frames.rs`, `analysis/{clause,transfer,summary,summarize,sig}.rs`,
  `factgen/templates.rs`, `crates/weft-interp/tests/summary_oracle.rs`.
- Docs: `docs/ir.md` 6.5, 6.7, 6.9; `docs/plan/core-ir.md`; `handoff.md`;
  `tests/gate/ledger.toml`.

Risks: the refusal delta (4.3); the writer scan of 4.1 must be fail-closed; the row bounds
through callees (0b) must be complete (a parameter given to a callee's bounded parameter carries
the bound); part 0 in the old lowering must agree with the ir where both see the site.

Open points:
1. The exact W0705 count of part 0 on the tiers needs the build (prediction: 0 in tier 1, 0 in
   the tier-2 sample).
2. The refusal delta of part 2 needs the build.
3. f04 waits for the group-C F18 refusal stage.
4. Signatures for the lost-clean entries: s5b, r09, and each U1 row that the build finds.
5. P-OP is designed in outline only (section 8).
