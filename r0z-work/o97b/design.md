# O97B design, version 3 (with stage W0705X): the row of a function value that a callee runs has no destination

Version 2 is `design-v2.md` (its review: `design-review-v2.json`, NO-GO and GO-WITH-CHANGES);
version 1 is `design-v1.md`. This version follows the final user decisions on W0705 and the
coordinator's decisions 1 to 9 (section 11 maps every review item). Base: main 565a57e. Design
only: no repository change, no cargo. Programs: `o97b/p`, `pf`, `review`, `review2` (main
verdicts: `scan/review-main.txt`, `scan/review2-main.txt`), `v2`, `v3`.

## 0. The answer in short

Two stages, in this order, each its own PR:

1. **W0705X** (a language rule in both pipelines, ADR 0002 steps 1 to 8). A row of a function
   type is a promise about the ROW performs of the value (what it asks of the handlers where it
   runs). W0705 checks it at every receiving position, at every depth, as a type flow in IR
   terms. A parameter or capture position with no row gets a row bound from the runs of the
   value. The existing W0705 at a direct argument counts Row performs only too. Section 2.
2. **O97B** (facts only), two commits: part 1 `Run::handled` (precision) and part 2 the
   destinations (value-precise, from the apps of the analysis, with a second analysis run as
   for `multi` rows). Part 1 does NOT land before W0705X (s1, s4, s5, s6, x3b: main rejects them
   only through the cause-B false W0805, and part 1 removes it). Sections 3 to 6.

Then **P-OP** (per-operation performs and handled): `design-pop.md`, right after O97B.

Every hole that the reviews name has a stage (section 9): W0705X, O97B part 2, F18T (f04, new).

## 1. What version 2 got wrong (both reviews)

- Part 0 was defined on IR place types, but the IR types a value by its TRUE row: `(work, 1)`
  is `(fn(u64) -> () / main.Tick, u64)`, `Some(work)` builds `Option<fn/Tick>`, `W { f: work }`
  builds `W<fn/Tick>`, `id(work)` calls `id<fn/Tick>`, and a `let` annotation is not kept
  (`let g: fn(u64)/Aux = work` gives `g: fn/Tick`). So the lie shows only where a DECLARED type
  receives the value, at any depth. "One level is enough" was false (s1 to s6, p0a to p0f).
- Part 0 did not list perform arguments and resume values (p0i, p0j), and its bound was keyed by
  the whole parameter (b1, b2 open). Its bound from `|| run(h)` was over-strict (e1, bd2): the
  closure gives `h` to an operation; it does not run it.
- "Part 1 can ship alone" was false (see 0). nr_ok, nr3_row_ok and r19b are fixed by part 2, not
  part 1 (the callee has no handler).
- "Code app" covered `FnVal::Unknown` (rc objects): t4, t5, t6 stayed open, and removal by
  `handled` there could be unsound.
- The made-site rule had the polarity of `made_under` (a may-scan) where a must-scan is needed
  (m1); it also covered an Item that a maker returns (m1, m2).
- The static defaults of `arg_effects` (a call result, a field of an unknown value, a local with
  an unknown writer, a Vec filled through its receiver, a Made closure) gave new landing edges on
  clean programs (fp1, fp2, fp3, m4).
- The refusal delta checked one direction and did not compare diagnostics; the tier-2 census
  list held only the current fallbacks.
- f04 has no census row and no stage.

## 2. Stage W0705X: the row of a function type is a promise, at every depth

### 2.1 The definition (user decisions)

At each IR flow of a value from a SOURCE into a RECEIVING position whose type is declared, walk
the declared receiving type `D` and the IR type `S` of the operand in parallel, at every depth
(function types, tuples, `Option` and every enum payload, `Vec` and every type argument of a
struct or enum, references, `Rc`). At each position where `D` is a function type that states a
row `R`:

- performed = the ROW performs of the values at that position: for a function item, the row of
  its IR type (an item's IR type carries its inferred row); for a closure or a `Made` closure,
  the `CapIface::Row` performs of its summary (a perform through a captured capability is not
  counted: W0313 checks that the handler is still there); for a value of a caller (a parameter,
  a capture, an unknown value) with a row `R'` in `S` at that position, `R'`; with no row, a row
  bound (2.3);
- the rule: each performed effect is in `R` (closed under implication).

The receiving positions (user decision: all of them):

| Flow | Declared receiving type |
| --- | --- |
| call argument (items, methods, intrinsics such as `Vec.push`, a call of a function value) | the declared parameter type, instantiated with the type arguments of the call, every depth |
| `_0 = ...` in a body with a stated result type | the declared result type |
| aggregate operand of a struct or an enum variant | the declared field or payload type (its rowed function positions; a position that is a type parameter is typed by the operand) |
| field write `s.f = v`, write through a reference | the declared field type |
| perform argument `give(work)` | the parameter type of the operation |
| resume value `resume(work)` | the result type of the operation |

Not receiving positions: a `let` with a type (the IR does not keep it; nothing in ir trusts it;
the old lowering must not check it either), an assignment to an inferred local, a generic result
(`id(work)` is `id<fn/Tick>`). These are not lies in the IR: the type there is the true row.

The values come from the abstract state at the node (`transfer::operand`, the value tree at the
path), so a local whose first write fixed a smaller row (`let g = calm; g = work`: `g: fn/()`)
still gives `work`'s row at the flow into a declared position.

### 2.2 ADR 0002 steps

1. `spec/weft.dl`:
   ```
   //   fn_flow_effect(P, K, E)  at node P, the function value at receiving position K performs
   //                            E through its row (a declared receiving type at any depth, or a
   //                            row bound).
   //   flow_effect(P, K, E)     the row of receiving position K at P allows E (closed under
   //                            implication).
   flow_effect_outside(P, K, E) :- fn_flow_effect(P, K, E), !flow_effect(P, K, E).
   ```
   The existing `arg_effect_outside` stays for a top-level function-type argument; its
   `fn_arg_effect` counts Row performs only (user decision).
2. `crates/weft-check/src/rules.rs`: the rule.
3. `crates/weft-facts`: the two inputs, `Violations::flow_effect_outside`, and
   `FnFacts::flow_sites` (node, index, span, what: "the argument", "the field `f` of the
   argument", "the result", "the argument of `give`", "the resume value").
4. `crates/weft-check/src/bridge.rs`: `each_fact`, `violations()`, `VIOLATION_RELATIONS`;
   `factgen/prune.rs` keeps the nodes.
5. `diagnose.rs`: W0705 "this function value performs `E`, which the type of WHAT does not
   allow".
6. `codes.rs`: W0705 "A function value performs an effect, through its row, that the type of
   the place that gets it does not allow: a parameter, a result, a field, a payload, an element,
   an operation argument or a resume value."
7. `tests/programs/2NN_row_flows.wf`: one `//~ W0705` case and one clean case for each flow of
   2.1 and each depth form (tuple, Option, Vec, generic struct, nested Option result, perform
   argument, resume value, a bound of a struct field and of a Vec element), plus the captured
   capability clean case (c2) and the `let`-annotation non-site.
8. `crates/weft-check/tests/agreement_random.rs`: generators for `fn_flow_effect` and
   `flow_effect`.

ir facts: `factgen/templates.rs`, a new `fn_flow_effects(em, n, st, decl_ty, op, what)` called
at each flow of 2.1 (call arguments in `call_args` beside `fn_arg_effects` 3228 and 4989;
aggregates and assignments in the statement templates; `_0` at `Return`; perform and resume
terminators). The old lowering (`body/`): the same flows for the values that it knows (items at
call arguments, struct and enum literals, field writes, returns, performs and resumes, with the
declared types it has); it does not check a `let` annotation, so both pipelines agree.

### 2.3 Row bounds (0b), from runs only

`Summary::row_bounds: BTreeMap<(u32, Vec<PathStep>), BTreeSet<String>>`: for a parameter and a
path inside it (fields, payloads, elements, references), the allowed effects. A bound comes from:

- a flow of the value at that path into a declared rowed position (a store, an argument, a
  result, an operation argument), as a source with no row; or
- a closure that RUNS that value (its summary has a `runs` entry for the capture) flowing into a
  declared rowed position: the closure's row then includes the runs of the capture;
- a call that gives the value to a callee parameter with a bound: the callee's bound at the
  composed path.

NOT from a closure that only gives the captured value to an operation (`|| run(h)`: e1, bd1,
bd2 stay accepted): the operation's clause runs it with its own handlers, which is the business
of the clause and of W0313. A capture of a closure body gets no bound of its own (captures are
values of the maker; the instantiated emit of the maker checks them).

Join: intersection per key, union of the keys (`Inferred::join`, `grew` on a change; finite).
Copied by `sig::build`, the declared branch of `callgraph::summary_of`, `callgraph::stated`.
Worst cases: empty. At a call, each bound `(i, path, R)` is a receiving position of 2.1 for
argument `i` at `path`. `to_effect_sig` does not read it.

### 2.4 Predictions from the `weft ir` types (main verdict, then W0705X)

| Program | IR at the flow | W0705X |
| --- | --- | --- |
| v2/w1 `fs.push(work)` into `Vec<fn/Aux>` (`fs` typed from `Vec.new()` with its annotation) | `Vec.push<fn/Aux>` | W0705 (as main) |
| v2/w2 `let o: Option<fn/Aux> = Some(work); runo(o)` | `o: Option<fn/Tick>` into param `Option<fn/Aux>` | W0705 at `runo(o)` |
| v2/w3 `runt((work, 1))` | `(fn/Tick, u64)` into `(fn/Aux, u64)` | W0705 |
| v2/w4 `let g: fn/Aux = work; g(1)` | `g: fn/Tick`; no receiving position | none (not a site) |
| v2/w5 `fn mk() -> fn/Aux { work }` | `_0` | W0705 |
| v2/w6 `s.f = work`, `f: fn/Aux` | field write | W0705 |
| v2/w7 `let g: fn/Aux = id(work)` | `id<fn/Tick>` | none (not a site) |
| v2/w8 `E.A(work)`, payload `fn/Aux` | aggregate, declared payload | W0705 |
| v2/w9 `k(work)` into `\|g: fn/Aux\|` | call of a value, declared param | W0705 (as main) |
| v2/x1 `pass(work)`, `pass(g: fn(u64)) { call(g, 1) }`, `call(f: fn/Aux)` | bound `(0, [])` = Aux | W0705 at `pass(work)` |
| v2/x2, x3, x3b `st(work)`, `st(g) -> S { S { f: g } }` | bound `(0, [])` = Aux | W0705 at `st(work)` |
| v2/x4 `st(helper)`, helper performs Aux | bound holds | none (clean) |
| review2/rt/s1 `let t = (work, 1); inner(t)` | `(fn/Tick, u64)` into `(fn/Aux, u64)` | W0705 |
| s2 `let o: Option<fn/Aux> = Some(work); inner(o)` | `Option<fn/Tick>` | W0705 |
| s3 `some<T>(work)` into `Option<fn/Aux>` param | `Option<fn/Tick>` | W0705 |
| s4 `inner(Some(work))` | `Option<fn/Tick>` | W0705 |
| s5 `fn mk() -> Option<fn/Aux> { Some(work) }` | `_0 = Option<fn/Tick>::Some(..)` vs declared result | W0705 at the result |
| s6 `Bx { x: work }` into `Bx<fn/Aux>` param | `Bx<fn/Tick>` | W0705 |
| p0a to p0f (tuple, Option, generic wrap, nested Option result, Vec, generic struct) | deep positions | W0705 each |
| p0g `fn ... -> fn/Aux { work }` | `_0` | W0705 |
| p0i `give(work)`, op param `fn/Aux` | perform argument | W0705 |
| p0j `resume(work)`, op result `fn/Aux` | resume value | W0705 |
| b1 `st(p: P) -> S { S { f: p.g } }`, `P.g: fn(u64)` | bound `(0, [.g])` = Aux | W0705 at `st(P { g: work })` |
| b2 a `Vec<fn(u64)>` parameter stored into `S.f: fn/Aux` | bound `(0, [elem])` | W0705 at the call |
| rt/c2 `S { f: \|n\| tick() }`, tick through a captured local handler | closure Row performs = {} | none (stays accepted) |
| rt/e1, bd1, bd2 (`\|\| run(h)` into `fn() / Run`) | no run of `h` | none (stay accepted) |
| b0_c15b, c15_g_row_fwd_b (tier 1, bad file) | bound | new W0705 (a `changed` row) |

### 2.5 What W0705X newly rejects, exactly

- Faulty programs (holes that close): s1 to s6 (main: the cause-B false W0805 only), p0a to
  p0g, p0i, p0j, b1, b2, x1, x2, x3, x3b, r23, r23b, w2, w3, w5, w6, w8 (clean at run time but
  false rows: they are rejected on main by the cause-B W0805 anyway).
- Clean programs that main accepts (the cost of the user's rule: a false row that does not hurt
  at run time): v3/cost1_false_row_never_run_ok (`S { f: work }` with `f: fn/Aux`, never run;
  main and old accept); review2/t_types (`runt((work2, 1))`, `runt((work3, 1))`: Tick rows into
  `fn/Aux`, every effect handled; main accepts, old W0805). In the tiers: tier 1 (`rowstore.py`,
  174 in-scope files with a rowed function type in a store position; the reviewers and I read 30
  of them): 0 found; tier-2 random 3000: 0. The 0b surface (89 tier-1 files with rowed
  function parameters, 36 with open ones too) gives one known new W0705 on a bad file
  (c15_g_row_fwd_b). The exact list needs the build; each new row is a `changed` entry naming the
  false row, or the build stops if a row is clean and not a false row.
- Programs that the Row-only change ACCEPTS more (the existing W0705 at a direct argument
  stopped counting captured capabilities): the build lists them; the old lowering changes the
  same way, so the pipelines agree.

## 3. O97B part 1: `Run::handled` (precision)

As version 2, section 3, with these changes.

- Order: after W0705X (without it, part 1 accepts s1, s4, s5, s6, x3b, which fault).
- `Applied::handled` is NON-EMPTY only for an app whose value is `FnVal::Item`, or `FnVal::Param`
  (an interface value whose caller applies the entry again through `runs`). It is EMPTY for
  `FnVal::Unknown` (a value from an rc object, a place of a caller or of a callee frame;
  `apply_value` 6097: `code = true`, `closure = None`, `run = None`), `ParamResult`, `Capture`,
  closure and `Made` apps, task runs (`task_run`, `task_how`, `nested`), and a via app whose run
  `k.runs[g]` is a task, nested or foreign (`how.foreign`), or whose runner `k` is not an item.
- `RunOf::handled` and the removal as version 2 (3.2, 3.3): only the entries that this app's
  `apply::main` pushed. `multi_at`: remove the app's entries only when the set of its Row-perform
  effects that have a `multi` operation is NON-EMPTY and a subset of `Applied::handled`
  (`apply::main` pushes `multi_at` from the boolean `sum.multi`).
- The made-site rule (decision 3) is its own MUST scan, fail-closed (`frames::made_outside`):
  a local handler `h` is dropped as a destination of the value of local `l` only if EVERY writer
  of `l`, followed through copies and aggregates up to `COPY_DEPTH`, is a call node that gives
  back a `Made` closure (not an Item: m1, m2), and every such node is outside the handled body of
  `h` (`in_run_of` over parent chains: a clause body of a handler nested inside `h` counts as
  inside), and the scan sees no `Ref` of the owner or of any part of it, no projection write, no
  `shares_cell`, no `put_fns` or reference-argument writer, and no writer in another body
  (clause, closure, task, scope). Any other case keeps `h`. Used by `value_effects`, the
  activation (4.4) and the value destinations (4.2). Probes: rt/m1 (W0301 stays: a borrow writer
  inside `h`), rt/m2, rt/m3 (stay W0301), a5 (accepted), m4_mk_outside_routed_landing_ok and
  rt/m4_made_in_inner_clause_bad (W0301 after: the maker is in the clause of an inner handler,
  inside `h`).
- Accepted after part 1 (each clean at run time, rejected on main): s2_item_direct,
  s1_closure_before_handle, nr4_callee_row_ok, d2_item_multi_ok, d2_alias_multi_ok,
  d3_item_multi_ok, d3_alias_multi_ok, a5. nr_ok, nr3_row_ok and r19b stay as on main after part
  1 (the callee has no handler) and are fixed by part 2.

## 4. O97B part 2: the destinations, value-precise

### 4.1 No static defaults: the destinations come from the apps

Version 2 gave new destinations in the static `reach`, from types. Both reviews showed new false
landing edges from that (g1, g2, fp1 to fp3, m4). Version 3 takes the new destinations from the
apps of the analysis, as the code does today for re-entry edges of `multi` rows
(`factgen/mod.rs` 964 to 985: the analysis runs, `new_rows` gives the new run nodes, the table
gets their edges, and the analysis runs again).

- `Handlers::value_dests: BTreeMap<(BodyId, BlockId), BTreeSet<HandlerId>>`: filled by the
  activation (4.4) in each run of the analysis.
- `frames::reach(full)` gains no type-level case. Its readers get `value_dests` through a new
  argument (an `Option<&ValueDests>`, or a `Frames` field set before the next run):
  `destinations` (landing edges `Frames::of_body`/`add` 1934, 2049; spares handlers.rs 721;
  `note_past` clause.rs 2197; `raises` summarize.rs 312, 1705) and `clause_handlers` (the re-entry
  of `multi` handlers 1974, 2045; `run_handlers`; `must_written` clause.rs 2635; R-NCLAUSE
  transfer.rs 1805; R-VCLAUSE 3370; `inner_call_clauses` 3127; `local_code` mod.rs 3783).
- The loop of `factgen/mod.rs` 964: after a run, if `value_dests` grew, add the landing edges
  and the re-entry edges of the new (node, handler) pairs to the table and run the analysis
  again (`fresh_handlers` keeps `value_dests`). It grows monotonically and is finite.
- So a destination appears only at a node where an app of a known value (or an Unknown value)
  performs E through its row and is not served by the callee: fp1, fp2, fp3, g1, g2, m4 get no
  edge (their values perform nothing, or m4's made-site rule applies).

### 4.2 Values: the same as the apps

The activation reads the apps of the node, so its values are the analysis values
(`transfer::operand`, `reach_fns`, the trees of the abstract state). Fail-closed cases (decision
4), each with its probe:

| Case | What the analysis gives | Result |
| --- | --- | --- |
| a borrow of the local or a part, written through it (rt/w1 `p = &s; p.f = work`) | the store through `p` (`st.store_behind`) | the app of `work`; W0301 after |
| a write by a callee through a reference (rt/w3, review/r12 `fill(&s)`) | the callee's `put_fns` (Z6C) | the app; W0301 after |
| a write in a clause body (rt/w2) | the clause's writes at the perform node | the app; W0301 after |
| a closure that shares the cell (`shares_cell`), a task or scope body, an rc object | `FnVal::Unknown` where not followed | an Unknown app: each local effect, or the row of its type |

The test that the analysis really gives the value: each of these programs has the cause-B
signature on main (`esc.py`: `escapes_at` at the call, no `performs_at`), which apply::main
pushes only from an applied summary. rt/w1, rt/w2, rt/w3, rt/t4 to t6, u1, u2, rt/m4, rt/m5,
p0a, p0j: all have it.

### 4.3 The direct run of a known value (r23b, m5)

`value_effects` (non-full reach, `own`) trusts the row of the local's type. m5 (a clause writes
the item `noisy` into `c: fn() / ()`; then `c()`): the analysis gives `noisy` at `c()`
(`escapes_at(n50, Log)`), the type says `()`. Part 2: a direct `Callee::Value` node also gets its
destinations from the activation of its apps (the Row performs of the known values), so the type
row is no longer the bound. r23b (a false row in a field) is closed by W0705X too.

### 4.4 The activation (`note_cap_apps`)

For each app with `kind == RunKind::Run` (also nested and via apps that became plain), or of a
direct `Callee::Value` node, with no task:

- an Item or Param app: its Row performs (code with an open row: each local effect), each
  E ∉ `Applied::handled`;
- an Unknown app (t4, t5, t6): the row of its type ∩ local, or each local effect with no row;
  `handled` ignored;
- a `Made` app (a2, a3, r16c, r26b, u1, u2): its Row performs, `handled` ignored, minus the
  handlers that the made-site rule (3) drops;
- a closure of this function: skipped (it performs through captured capabilities, or past the
  function, with its make-node escape);

each `Dest::Handler` of `run_dests(env, E)`, mapped through `serving_paths`, goes into
`cap_active` and `value_dests`. `call_clauses` then adds `performs_at`, the clause run, and
removes the escape (today's code).

### 4.5 Blast radius of part 2

- Holes that close: section 8. No tier row of the form exists, so no tier row changes to `fixed`.
- nr_ok, nr3_row_ok, r19b: accepted (the activation routes to the local handler).
- U1 (an open-row parameter given to a runner under a local handler with a footprint): rejected,
  as its direct run is on main. Tier rows: 0 (version 2, 4.5: the 19 tier-1 candidates are task
  runs, non-running callees or an `on abort` form; tier-2 sample 0). h1_param_norow_calm_ok is a
  signed `lost-clean` probe.
- The rc-field Unknown class (decision 7: an item in an rc field given to a callee that handles
  the effect gets W0301; its direct twin is rejected on main): tier 1 has 29 in-scope files with
  an rc object of a struct with a function field and a `handle`; in none does a callee handle an
  effect around a run of a function parameter (the one textual match, `r2/redteam/p/t_cap.wf`
  `reg`, is an operation, not a callee). Tier-2 random 3000: 0 such files. Count 0, so it is a
  `lost-clean` class with a signed probe (v3: `t4` clean twin with an item in the rc field).
- s5b, r09_rec_handled_above_ok: `lost-clean`, signed (as the old pipeline). P-OP fixes s5b; r09
  stays (path-insensitive: the base run is reached only by the value `n`), U1 stays (inherent to a
  modular check of open rows).
- fp1, fp2, fp3, fp4, g1, g2, m3, m4, p1b (an item runner that runs the value in a closure made
  in its own frame inside the callee's handler): stay 0 errors.

## 5. The refusal delta, both directions (decision 6)

Run `tools/gate/work/census.sh` with main and with the build on the FULL tier-1 manifest
(`cut -f2 tests/gate/manifest-tier1.tsv`) and the FULL tier-2 list (the 57393 files of
`main/census/t2-all.tsv`, 31 minutes), and on every probe and review program of both stages.

- (a) A program that moves INTO the fallback (R-NCLAUSE, R-VCLAUSE, R-VCODE of C16, or any
  reason): its old-pipeline result must hold every diagnostic of main's ir result, with the
  same code and line; else it is a lost diagnostic and the build stops. `ev.sh` and `evcmp.py`
  must show no new `fb-miss`.
- (b) A program that moves OUT of the fallback (part 1 removes escapes and destinations, so a
  refusal can stop): it must pass the fact oracle (`fo.sh`, three configurations) and keep each
  diagnostic of the old pipeline, unless its run is clean; then a `lost-clean` entry for a
  reviewer to sign.

## 6. Fact oracle, gates, interplay

- A5 after part 2 passes on each clean twin that fails today (version 2, section 5, plus u1/u2,
  t4 to t6, w1 to w3, m4 clean twins). h2_helper_norow needs O97 part 1 (in build).
- Mutations M1 to M8 (version 2), and M9: on a clean twin of t4, give the Unknown app
  `handled = {Log}`: A5 must fail.
- Parts 1 and 2 change `escapes_at`, so `performs`/`named` and `to_effect_sig` change: plan
  `sig` ledger entries for the probes that go into tier 1, and rebuild the oracle caches. Run the
  d2/d3 `multi` probes with both engines (they print 1 on main with ir and ast; I94 is open).
- Order: O97 part 1, Q01, C10, NREF land first; then W0705X; then O97B. Interplay: C16 (R-VCODE
  next to R-VCLAUSE: the refusal delta depends on it), Z3b (Vec values: u1, fp3, p0e), Z6C
  (`put_fns`: r12, w3), I94 (d2/d3), RCODE (`Run::held` beside `Run::handled`), P101 (different
  root; either order).

## 7. Sizes

- W0705X: L (both pipelines, every flow, positional bounds, ADR 0002 steps 1 to 8). Own PR and
  review.
- O97B: L (part 1 M, part 2 M to L with the second analysis run). Own PR.
- P-OP: L (`design-pop.md`).

## 8. Probes

W0705X (`tests/gate/probes/fixes/w0705x/`): every row of 2.4 (bad: W0705; clean: c2, e1, bd1,
bd2, x4, w4, w7 stay 0 errors), cost1 and t_types (newly rejected, recorded), c15_g_row_fwd_b
(`changed`), `tests/programs/2NN_row_flows.wf`.

O97B (`tests/gate/probes/fixes/o97b/`):

- part 1, accepted after: s2_item_direct, s1_closure_before_handle, nr4, d2_item, d2_alias,
  d3_item, d3_alias, a5; guards that keep W0301: b1_row_closure_bad, r17, r17b, r18, r18b, r24,
  r10, a4, rt/m1, rt/m2, rt/m3, m1_mk_item_or_closure_outside_bad, m2_mk_item_outside_bad,
  t3_rc_unknown_closure_bad, t7_rc_direct_run_bad, t8; tier-1 guards q01_mk_row_plain_ok,
  n02_row_pass_on_ok.
- part 2, W0301 after: the version-2 list (section 7 of v2: nr2_bad, bw2 to bw5, b1, b2, b7,
  b_v1, b_v6, r2a, v5, v7, b3_param, c1_param_norow, s1, s4, s5, s6b, s8b, s10b, s16, s18, f01,
  f02, f05 to f11, f15, f16, a2, a3, r05, r07, r08, r09b, r11, r12, r13, r14, r15, r16, r16c, r21,
  r22, r25, r25b, r26b), and rt/w1, rt/w2, rt/w3, rt/t4, rt/t5, rt/t6, u1, u2, rt/m4, rt/m5.
- part 2, clean after: nr_ok, nr3_row_ok, r19b, nr2_ok, q1, s1b, s6, s8, s10, s12, s14, s17,
  f14, the f*_ok, va..vz_ok, so_ok, r04c, r05c, r07b, r15b, r16_ok, g1_alias, g1_item, g2_struct,
  fp1 to fp4, m3_mk_outside_routed_ok, m4_mk_outside_routed_landing_ok, p1b.
- lost-clean (signed): s5b, r09_rec_handled_above_ok, h1_param_norow_calm_ok, the rc-item probe.
- unchanged: the task forms s7, vj, ss, r06, r27, e1_runner_param, p1a, t1.
- mutations M1 to M9; the refusal-delta run of section 5.

## 9. Every leftover hole, with its stage

| Hole (in scope on main, 0 errors, the run faults, unless said) | Program | Stage |
| --- | --- | --- |
| false row at a deep position, result, operation argument, resume value | review2/p0a..p0j, rt/s1..s6, b1, b2, v2/x1..x3b, review/r23, r23b | W0705X |
| a value that a callee runs, every route (item, param, via, result, alias, field, Vec, rc Unknown, callee-made closure, writes through borrows, callees and clauses) | section 8 part-2 list | O97B part 2 |
| a direct run of a known value whose local type has a smaller row (clause write) | rt/m5 | O97B part 2 (4.3) |
| the tuple form, in the fallback (old: 0 errors) | pf/f04_tuple_bad.wf | F18T (new) |
| a callee handler that serves another operation of E (false W0301, not a hole) | p/s5b, s5c | P-OP |
| s7_resume_value_bad (in the fallback today; main ir W0805, old 0, faults) | review2/rt/s7 | W0705X (resume value) |

F18T (new stage, sketch): f04's note is the group-C refusal of stage F18 for `outer` ("a function
value that changes places or holds a nonportable value, and that code of a caller can run on
another thread"). It fires because `runs_t(t: (fn(u64), u64))` gets a tuple that holds a function
value, and the summary of `runs_t` is not exact for such a value as a task. No census row owns
it (the F18 rows 16 to 20 and 101 are closed). F18T: lift that refusal for a function value in a
tuple (and other value aggregates) given to a callee whose summary only runs it as plain code
(no task run, no `put_fns`, no store), with the destinations of O97B part 2. Size S to M. Probes:
pf/f04 bad and ok, a tuple with a task run (keeps the refusal), a tuple stored by the callee.

## 10. Open points

1. The exact W0705X rows on the tiers (prediction: 0 clean rejections; c15_g_row_fwd_b
   `changed`), and the list of programs that the Row-only count accepts more.
2. The refusal delta of section 5.
3. The signatures of the lost-clean entries: s5b, r09, h1 (U1), the rc-item probe.
4. Whether `value_dests` as an argument of `reach` reaches every reader in the analysis before
   the second run (the builder checks `note_past` and R-NCLAUSE in the first run: they must see
   the destinations of the previous run, and the loop must run until no new pair appears).

## 11. The review-2 items, one by one

| Item | Where |
| --- | --- |
| R1 B1 part 0 on true IR types; part 1 not alone | 2.1, 3 (order) |
| R1 B2 made-site polarity (m1) | 3 (must scan) |
| R1 changes: type-flow part 0; s1..s7 probes; Row-only; bounds from runs (e1); Unknown handled empty; made-site must scan; writer scan cases (w1..w3); via task runs; refusal delta both ways; leftovers t4..t6, m5, f04 | 2.1, 2.4, 2.1, 2.3, 3, 3, 4.2, 3, 5, 9 |
| R2 B1 IR types carry the operand's row (p0a..p0g) | 2.1, 2.4 |
| R2 B2 perform args, resume values, positional bounds (p0i, p0j, b1, b2) | 2.1, 2.3 |
| R2 B3 static defaults (fp1..fp3, m4) | 4.1 |
| R2 changes: every coercion site; `let` and generic results not sites; positional bound, no bound via an op; 0b surface, e04 in fallback; 3.5 correction; multi_at; code app = Param only; made-site Items; Unknown activation; full census; sig entries, both engines; C16/Z3b/Z6C/I94; F18T; sizes and order | 2.1, 2.1, 2.3, 2.5, 3, 3, 3, 3, 4.4, 5, 6, 6, 9, 7 |
| wrong claims (w4/w7 sites, one level, part 1 alone, code app, e04 bound, f04 stage, rc signature) | 1 |
