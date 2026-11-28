# Stage ALIASRUN: W0312 at the caller for the runs of its own known values (design)

Scout: the LENDS scout. Base: main a52814d, on top of C10 dc4f80c. Merge order: ALIASRUN,
then LENDS (C1), then GENERIC, then C2P with the RCODE root fix.

The probes are in `aliasrun/p/` (copies of the review programs and new ones). Main's
verdicts are in `aliasrun/main-verdicts.tsv`: the ir errors, the old errors, `--reasons`,
and the oracle fault at seed 1 (made with `lends/x/rev.sh`).

## 1. The gap

`templates.rs` `during_check` (main :3911, its doc text at :3890-3910) says: "The places
that the callee gives to the run (its arguments) are the places of the callee: its body
checks them." A body cannot see that two of its parameters alias at the call site. So when
the **caller's own known value** (a closure or an item that the caller gives) changes a
place that the callee gives to it, no rule compares that change with the other arguments
of the call.

The main facts of rt07 show it:

    fn y(v: &Vec<u64>, u: &Vec<u64>, k: fn(&Vec<u64>)) { let a = v.get(0); k(u); print(a) }
    main: y(&w, &w, |r| r.clear())

- `call_mut(n10, p0, 0)` and `call_arg(n10, p0, 0)` are at the run node n10, with the
  value's own root.
- The call node n9 has only `call_arg(n9, p0, 0)` and `call_arg(n9, p0, 1)`.
- So `alias_conflict(P, M, A) :- call_mut(P, M, I), call_arg(P, A, J), I != J, overlaps(M, A)`
  (`spec/weft.dl:341`) never matches.

Main: 0 errors, in scope. Old: W0312. The run reads a freed cell.

### The holes and verdicts on main

All of these fault at run time, except a01, which runs clean.

| probe | form | main ir | old |
|---|---|---|---|
| rt07 | two aliased parameters; the caller's closure clears one | 0 | W0312 |
| a09_passup_bad | rt07 one level up (`m` gives its own parameter value to `y`) | 0 | W0312 |
| a01_alias_nolive | rt07 with no live reference (clean at run time) | 0 | W0312 |
| rt04 | held: `s = [&w]`, `k(s)`, the value clears `sl[0]` | 0 | 0 |
| rt06 | rt04 with a fn item `clr` | 0 | 0 |
| rt03n | rt04 through an item `ap(s, k)` | 0 | 0 |
| m3 | held at depth 1 (`h(\|\| f(slot))`) | 0 | W0403, W0405 |
| m5 | give-back of a held place at depth 1 (`f(\|\| slot)`, `g()[0].clear()`) | 0 | 0 |
| rt09 | an item `z` gives `h(u, \|\| print(v.len()))`; v and u alias | W0301 (through M only) | W0312 |
| rt09h | rt09 with a held place | W0301 (through M only) | 0 |
| a08_task_alias_bad | rt07 with the run in a task | W0405 | W0312, W0405 |

## 2. The rule (no new W code, no new relation)

A change that a known value of the call node makes, through a place that the callee gives
to it, is a change of the callee through the parameter that gave that place. For example,
`k(u)` in `y` gives the value the places of `y`'s parameter `u`. So when the value clears
`r`, that is `y` changing `u`. The call node then gets
`call_mut(call node, q, root of that callee parameter)`, and the existing W0312 rule
compares it with the `call_arg` rows of the other arguments.

This is the meaning that W0312 already has for a direct change. a01d
(`fn y(v, u) / mut(u) { u.clear() }; y(&w, &w)`) gives W0312 on main and on old, and
a02d (the direct held change) gives W0312 on main. The old pipeline also gives W0312
for rt07, rt09, a01 and a09.

### Provenance for each callee parameter

Each place must keep the callee parameter (the interface root) that gave it, and the
position of the run argument that carries it. Today `opaque_sigma` gives each parameter
of the value all the places of the run (`apply.rs:294-322`). Then a change through `r`
(position 0, `u`) would also map to the environment places at position 1 (`v` in rt09).
That is a false W0312 (probe a07_pos_distinct_ok).

## 3. The soundness argument

1. A known value V that the callee runs is code that the caller wrote. Its summary is exact
   up to the summary oracle (A3). The callee applies V's summary nowhere: it does not know
   V. So the only place where V's changes through the places that the callee gives it can
   be compared with the other arguments is the call node.
2. V can reach a place q of the callee in only two ways:
   - through a parameter of V, where the callee gives q at that position (the part `runs`,
     `Run::args`, with the held places);
   - through a result that the callee's values give back (C2P / C1).

   Its own environment is checked today through the environment W0312 (a06, rt02).
3. The callee may hold references into each of its other parameters across the run (y
   holds `a`). W0312 is the rule that forbids a call where the callee changes a place that
   another argument points into. With the change of V counted as a change of the callee
   through parameter j, the rule covers each such pair.
4. A value that the caller does not know (code of the caller's own caller) passes the
   obligation up. The caller's own `Run` for that parameter carries σ(the callee's
   `Run::by_arg`), and the next caller applies its real value (a09). A stored value that a
   later call runs is checked at that call's node. The places that its runs give come from
   that callee's `runs`.
5. Changes through a result (`g()[0].clear()` in m5): V's summary records them only as
   `caller_muts` (`summarize.rs:240`, a change through a reference whose root is `Caller`).
   Fail closed: if V has `caller_muts`, V changes **every** place of every position of the
   run. C2P makes this precise later (`result_muts`).

## 4. The code points (main lines; on C10, transfer.rs is +3 to +15 lines)

1. `analysis/summary.rs:172` `Run`: add `by_arg: Option<Vec<Vec<IPlace>>>`. This is the
   interface places of each position of the run's call, with the **held places** of each
   data reference whose pointee holds references (`apply::pointee_refs`). `None` means the
   positions are not known.
   - The 3 production `Run` literals (`sig.rs:239` foreign_fn_parts, `sig.rs:440`,
     `summarize.rs:658`) set `None`.
   - The flat `args` stays as it is. M (at depth >= 1) reads only `args`, so ALIASRUN does
     not change M; LENDS changes M.
2. `sig.rs:852` `join_run` and `:941` `join_via`: join `by_arg` position by position (a
   union). If the lengths differ, or one side is `None`, the result is `None`. Add
   `by_arg` to the change test (the `before` tuple).
3. `transfer.rs:2342` `RunOf`: add `by_arg: Vec<Vec<PlaceId>>`. Fill it at `:6184`
   (`Given::Args(args)`): for each position, `given_places(a)` ∪ `held_at` of each ref
   whose type has a pointee that holds references. At `:6204` (`Given::Opaque`), fill it
   from the `Given` (point 5).
4. `summarize.rs:631`: map each position with the same `place` map and the same
   `IPlace::cut`. A held place maps to `IRoot::Held(i)`.
5. `transfer.rs:2319` `Given::Opaque`: add `by_arg: Option<&[Vec<PlaceId>]>` and
   `prov: &[(PlaceId, u32)]` (each place with the root of the callee parameter that gave
   it).
   - `apply_runs` (`5585-5597`): for each position, σ of `run.by_arg[i]` through
     `apply::iplaces`. Record the provenance from the root of each `IPlace`:
     - `Param(j)` and `Held(j)` give `sum.params[j].root`;
     - `Capture`, `Caller` and `Frame` give no provenance.
   - The site at `5707` passes them on. The other `Given::Opaque` sites (`3677`, `6299`,
     `6381`) pass `None` and an empty `prov` (no change).
6. `apply.rs:294` `opaque_sigma`, and the `Given::Opaque` arms of `closure_sigma` and
   `made_sigma` (`apply.rs:424`, `:523`): if `by_arg` is `Some` and has the arity of the
   value, map parameter i to `by_arg[i]` (args, values and helds). Else map every place to
   every parameter, as today.
7. `transfer.rs:2416` `Applied`: add `prov: Vec<(PlaceId, u32)>`, copied from the `Given`
   in `apply_value` for a `Closure`, a `Made` or an `Item` value (not for code of a caller).
8. `factgen/templates.rs`, at the call of `during_check` (main about `:5394-5397`, in the
   `emit_apps` loop): add a new function `own_value_alias(em, main, app, marks)`.
   - It acts only if `!app.code`, `app.prov` is not empty, and `em.in_task.is_none()`.
     (A task's facts already go to `task_*` and `during_check`. A task run also gets W0312
     at the call, so a08 gets the W0312 of old.)
   - `(writes, _) = places_since(em.facts, marks, |_| true)`: the `mutates_at` and the
     `lends_mut` of the value's run.
   - For each written place w, and each `(q, root)` in `app.prov` with
     `at_or_below(w, q)` or `at_or_below(q, w)`: emit `call_mut(main, w, root)`.
   - If `app.summary.caller_muts` is set: emit `call_mut(main, q, root)` for each
     `(q, root)` in `app.prov` (fail closed, point 5 of section 3).
   - The `call_arg` rows of the call node exist today (`apply::main`, `RunKind::Item`),
     including the held places of each argument (a02d shows `call_arg(n12, p0, 1)` for the
     held place).
9. `diagnose.rs` W0312: add a note for a `call_mut` that this function made: "`y` gives
   `u` to the function value that you pass, and it changes it". This needs a marker. Keep
   the rows in an `Em` side table (`em.alias_runs`), and let `diagnose` find the node.
   This is only a text, so ADR 0002 item 5 applies; no new relation.
10. No change to `spec/weft.dl`, `rules.rs`, `bridge.rs` or `codes.rs`. The tests are
    `tests/programs/NNN_alias_runs.wf` (rt07 bad, a03 clean, rt04 bad, a04 clean) and
    the agreement tests (no new input relation).

## 5. The probes (`aliasrun/p/`)

**Must become rejected, with W0312 at the call node.** On main they are accepted and they
fault:

- rt07;
- a09_passup_bad (main accepts it; old gives W0312);
- rt04, rt06, rt03n (held);
- m3, m5 (depth 1).

**Must stay rejected:**

- rt09 and rt09h: today W0301 through M; after ALIASRUN also W0312 at main. LENDS then
  removes the M part, and W0312 stays.
- rt08: W0301, W0312, W0403 and W0405.
- rt02: an environment alias at depth 1. Its errors that name `w` stay.
- a06 (an environment alias, W0312).
- a08: W0405, and it gets W0312 as old does.

**The reader twins. They must be clean, or keep main's verdict.**

- a03 (rt07 reader), a04 (rt04 reader), rt06r (item reader) and m5r: clean.
- rt09b and rt08b: main FP-IR rows through M. ALIASRUN adds no error to them. LENDS later
  removes the M part.
- a05_same_param: the value changes the place of the parameter that it gets, and nothing
  aliases. It must stay clean.
- a07_pos_distinct_ok (the position provenance): today W0301 through M. ALIASRUN must
  add no W0312 to it.
- m3b: main is clean and old rejects. It must stay clean in ALIASRUN, because the value
  only reads.

**Clean programs that ALIASRUN rejects (said plainly):**

- a01_alias_nolive: `fn y(v, u, k) { k(u); print(v.len()) }; y(&w, &w, |r| r.clear())`.
  It runs clean. Main accepts it, and **old rejects it with W0312**. The direct twin a01d
  is W0312 on both pipelines. So ALIASRUN gives old's verdict and the meaning that W0312
  has.
- a02_held_nolive (rt04 with no live reference): it runs clean, and **main and old both
  accept it**. ALIASRUN gives W0312. Main's own direct twin a02d gives W0312 on main
  (old accepts a02d). This is the rule that main already applies to a direct held change,
  now applied to a run. It is a new rejection against old, so the user must sign it. It
  cannot be avoided: W0312 is a rule of the call that does not look at liveness, and rt04
  (the same program with a live reference) faults. A liveness-precise rule would be
  C2P/RCODE `Run::held` work.

## 6. The evcmp plan for the new W0312 rows

1. Build. Run `ev.sh` with main and with ALIASRUN on all of tier 1 and all of tier 2. Run
   `evcmp.py`.
2. For each new W0312 line, a helper `w0312new.sh` (in scratch) gives:
   - (a) whether old gives W0312 at the same call line;
   - (b) whether the run faults (`run --unchecked --oracle`, seeds 1 to 3, workers 1 and 4);
   - (c) whether the call has a direct twin that main rejects (by hand, only for the rows
     that are not (a) and not (b)).
3. The classes:
   - (a): "matches old".
   - not (a) and (b): "closes a hole".
   - not (a), not (b), (c): "stricter, as main's direct form", to sign.
   - Each other row blocks.
4. No lost diagnostic is possible: ALIASRUN only adds `call_mut` rows. Still run lostdiag
   on each changed row.
5. A census diff, and `fo.sh` on the new probes. The summary oracle gets no new check,
   because `by_arg` is a refinement of `args`. Add a unit test that each `by_arg` place is
   in `args`.

## 7. Size and risks

Size: **L-**. About 250 lines:

- `by_arg` and its joins (about 50);
- the position σ (about 60);
- the provenance (about 40);
- `own_value_alias` (about 50);
- the diagnostic note (about 20);
- about 25 probes, unit tests, and the full evcmp of tier 1 and tier 2.

Risks:

- More W0312 rows of the a02 class. The evcmp measures them, and the user signs the
  class.
- Position mapping: the arity of a value under `Opaque` must match the positions. Else
  fall back to all places.
- The `caller_muts` fallback can be wide (m5r stays clean only because a reader has no
  `caller_muts`).
- It overlaps LENDS (`Run`, `Given::Opaque`, `apply_runs`) and RCODE (`Run::held`). The
  merge order is fixed, and each new `Run` part gets its conservative default at the 3
  literals.
