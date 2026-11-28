# Stage LENDS: design v3 (C1 only; it builds on ALIASRUN)

v1 is in `design-v1.md`, and v2 is in `design-v2.md`. This v3 applies design review 2
(`design-review-v2.json`) and the section "After design review 2" of `decisions/lends.md`.

- The merge order is: ALIASRUN, then LENDS, then GENERIC, then C2P together with the RCODE
  root fix.
- C0 moves to the stage GENERIC (`generic/design.md`).
- C2 moves to C2P (`design-c2p.md`).
- Main's verdicts are in `x/review-main.tsv` and `x/review2-main.tsv`.

## 0. What v3 changes: the wrong claims of v2

| # | wrong claim in v2 | v3 |
|---|---|---|
| X1 | 2.5: "a value in the component of the body gives back". But each closure is in the component of its maker (`callgraph.rs:8`, `factgen/mod.rs:859-883`). So nothing narrows, and n09, n18 and the k rows would stay FPs. | The clause is removed. The test uses the summary of the round. It is sound through the monotone union join and the worklist (2.4). `Err` (no summary) still gives back. A unit test checks that `exposed` is empty for k01/n09 at the fixpoint. |
| X2 | 2.6.8, depth-0 `data_places` by type, "closes the oldmiss a3". Main already rejects a3, in main's closure (W0405 at 5:87). The change would reject v2_d0tup_ok, which main and old accept. | 2.6.8 is dropped. v2_d0tup_ok must stay clean. v2_d0tup_bad stays rejected (in main's closure). |
| X3 | 3 and 9: "m3, m4 and m5 close in LENDS". For m3 and m5 this is false: the held root `Held(slot)` is not `Param(v)`, so a lend in `y` cannot invalidate `a`. | Only **m4** closes in LENDS: its slot is a local, so its held place is `*v` of `y`. m3, m5, rt04, rt06, rt03n and rt07 close in **ALIASRUN**. |
| X4 | 2.1: "the caller applies that summary separately (W0312)". On main, W0312 does not see a change that the caller's own value makes through a place that the callee gives it (rt07). | LENDS is built on ALIASRUN. Section 3 shows that rt09 and rt09h stay rejected. |
| X5 | 2.5: "a Param or Capture value gives back (fail closed)". For a function parameter value, `reach_refs` in the callee is empty, so this exposes nothing (rt10n). | The claim is withdrawn. rt10 and rt10n (a value forwarded through a callee) go to C2P, through `Run::via` at the caller. LENDS does not change them; both pipelines accept them today. |
| X6 | 2.6.1: "about 23 Run literals". | There are 3 production literals: `sig.rs:239`, `sig.rs:440` and `summarize.rs:658`. Each gets `exposed = args`, and ALIASRUN's `by_arg = None`. |
| X7 | Size M+. | Size L (section 6). |

## 1. The cause (as in v2, now confirmed)

M is at `transfer.rs:6125-6137` (C10 `:6146`). At depth >= 1, code of a caller under
`Given::Opaque` lends one parameter that stands for all of σ(`Run::args`), and `Run::args`
also holds environment places.

I1, the round-1 `Caller..` seed of the self form, is a gap of precision and of scope.
Record it on #78. In step 0, check that `runs[].how` and `task` of `y` in k01 are the same
with and without the fix.

## 2. C1

### 2.1 The rule

At depth >= 1, code of a caller lends only these places:

- (i) data places, decided by type, with their held places;
- (ii) `Caller..`;
- (iii) rc-group places;
- (iv) the environments of the values that give back.

It still reads all places, as today.

Two other stages cover the rest:

- ALIASRUN covers a change that the caller's own value makes, at the call node, through a
  place that the callee gives to it.
- C2P covers the references that the callee keeps across the run.

### 2.2 Exposed by type (as in v2 2.2)

Add `exposed_places` next to `given_places` (`transfer.rs:2821`, C10 `:2824`). For each
argument:

- If its type is a **pure function type** (`Ty::Fn` at the top), apply the give-back test
  (2.4) to each value of `reach_fns(a)`. A value that gives back exposes `reach_refs(a)` and
  the held places. A value that does not give back exposes nothing.
- If its type is **any other type** (a tuple, an `Option`, a struct, `&T`, `Rc`, a type
  parameter), expose all of `given_places(a)` and the held places, also when the value
  holds a function value. This keeps r04, r08, r15, e1, i2 and r02_mixed_tuple rejected.
- A place whose root has the role `Group` is always exposed (rule iii). So n1 keeps its
  W0301.

The exposed places get the same `IPlace::cut` (`SIG_PLACE_STEPS`) as `args`.
`crate::infer::growth_limit` must count `exposed`; else a long ring can get a new W0706.
Add a unit test for this.

### 2.3 The held places (m4)

The held places of each data reference go into `exposed`: `held_at` of a reference whose
type has a pointee that holds references. ALIASRUN already puts them into `Run::by_arg`, and
`exposed` is built from the same per-position places.

In m4, the slot is a local of `y`, so its held place is `*v`. `y` lends that place, so `a`
becomes invalid (W0301). m3 and m5 are ALIASRUN rows.

### 2.4 The give-back test and the monotone argument (X1)

A value `g` that an argument of a pure function type reaches gives back if one of these
holds:

- `g` is not a `Closure`, a `Made` or an `Item`;
- its summary is `Err` (there is no summary at all);
- its result type can hold references, function values or an rc handle, or it names a type
  parameter (fail closed here; GENERIC makes it precise with `exposed_if`);
- its summary of the **current round** has `puts`, `put_fns`, `ret.places`, `ret.flows`, or
  `stores` into a parameter that can hold references.

**Soundness.** Each condition is monotone in the summary of `g`: when a part grows, the test
can only change from "no" to "yes".

1. `exposed` is computed again in each round of the component's fixpoint, and it is joined
   as a union (`join_run`).
2. Closures are summarized inner-first in the same emit, from the summaries of that round
   (`factgen/mod.rs:859-884`).
3. If the summary of `g` grows in round k, the body that holds the `Run` runs again. That
   body is in the same component, or it is a caller in a later component. Its `exposed`
   then grows, its `Inferred` grows, and the worklist runs its callers.
4. The parts are finite (`IPlace` sets cut at `SIG_PLACE_STEPS`), so the fixpoint ends.
5. At the fixpoint, `exposed` covers the give-back of the final summaries.
6. A seed from `Err` stays in the union for good. That is conservative, so it is acceptable.

Unit tests:

- In k01 and n09, `runs[f].exposed` of `y` is empty at the fixpoint.
- In rp1, `exposed` holds `*v` after round 2.
- `join_run` returns true when only `exposed` grows. Its `before` tuple includes `exposed`.

### 2.5 The memo key (rt11)

`Apps::modes` (`transfer.rs:2851`) and the `fresh` test in `apply_runs`
(`transfer.rs:5667`) use the key (value, places). Add the exposed places to the key:
`(FnVal, Option<Vec<PlaceId>>, Option<Vec<PlaceId>>)`. Without them, a second run of the
same value with a larger `exposed` is skipped. In rt11, `z` runs `h1` with a value that
gives nothing back and `h2` with a `puts` value, and `y` passes one `h` to both.

### 2.6 The code points (main lines; C10 lines where measured)

1. `summary.rs:172`, `Run`: add `exposed: Vec<IPlace>`. The 3 literals (X6) set
   `exposed = args.clone()`.
2. `sig.rs:852` `join_run` (C10 `:859`) and `:941` `join_via`: join `exposed` as a union,
   and include it in the change test.
3. `transfer.rs:2342` `RunOf` (C10 `:2345`): add `exposed`. At `:6184`, fill it with
   `exposed_places` (by position: ALIASRUN's `by_arg`). At `:6204`, fill it from the
   `Given`.
4. `Given::Opaque` (`transfer.rs:2319`): add the exposed places next to ALIASRUN's
   `by_arg` and `prov`.
   - In `apply_runs` (`5585-5597`): exposed = σ(`run.exposed`). The places of a nested slot
     count as exposed.
   - At `6299-6306` and `6381`: exposed = the data places by type ∪ the give-back
     environments ∪ the group places ∪ `Caller..`.
   - At `3677`: exposed = places.
5. `transfer.rs:6125-6137`: the new `unknown::code_of_caller_opaque`. Parameter 0 is all
   places: read, and `ret.flows`. Parameter 1 is the exposed places: read and lent.
   `Caller..` is read and lent.
6. `apply.rs:294`, `opaque_sigma`: (places, exposed) for the two parameters of
   `code_of_caller_opaque`. Known values keep ALIASRUN's mapping by position.
7. `summarize.rs:631`: map `exposed` in the same way as `args`.
8. ~~2.6.8~~ is dropped (X2).
9. No change to `spec/weft.dl`, `rules.rs`, `bridge.rs`, `diagnose.rs` or `codes.rs`.
10. Docs: `docs/ir.md` ("Code of a caller", and map N2), `docs/plan/core-ir.md` ("LENDS as
    built"), and the rows in `docs/plan/r0z-census.md`.

The order with the other `Run` parts: the RCODE `Run::held` part (#101) and the O97B
`Run::handled` part touch the same literals and `join_run`. Each stage sets its own
conservative default at the 3 literals. The merge order is fixed in `STATE.md`.

## 3. rt09 and rt09h stay rejected (because of ALIASRUN)

**rt09.** The program: `z(u, v, h) { h(u, || print(v.len())) }`; `y` has
`a = v.get(0); z(u, v, h)`; `main` calls `y(&w, &w, |r, g| { g(); r.clear() })`.

- Before C1, `y` has one error: W0301 through M. The code of the caller under `Opaque`
  lends all of `[*u, *v]`.
- With C1, the run of `h` has two positions:
  - position 0 is `u`, data, so it is exposed;
  - position 1 is a pure function value that gives nothing back, so nothing is exposed.

  `y` then lends only `*u`, and the W0301 on `a` (which points into `v`) goes away.
- At `main`, ALIASRUN maps the change of `r` by the closure to `call_mut(call node, w, 1)`.
  The change is at position 0, and its provenance is `y`'s parameter `u` (root 1). With
  `call_arg(call node, w, 0)` from `v`, W0312 fires.
- So rt09 is rejected. The old pipeline gives W0312, and the run faults.

**rt09h** (the held form, `s = [&w]`, `sl[0].clear()`).

- With C1, `y` lends `s` and `Held(s)`, and there is no W0301 on `a`.
- At `main`, ALIASRUN maps the change of `sl[0]` to `call_mut(call node, w, 1)`: position
  0, held, provenance root 1. With `call_arg(call node, w, 0)`, W0312 fires.
- So rt09h is rejected. The old pipeline accepts it, and the run faults.

**The reader twins** (rt09b, a07_pos_distinct_ok). Main gives a W0301 FP through M. After
C1 they are clean. ALIASRUN adds nothing, because the value only reads, or it changes an
argument that nothing aliases.

**rt08 and the task forms** keep W0312, W0403 and W0405, through ALIASRUN, the existing
during check, and the data exposure.

## 4. Which hole closes in which stage

| program | closes in | through |
|---|---|---|
| m4 | LENDS | held places in `exposed` (a local slot) |
| k01-k14, n09, n18, r10c, a07, rt09b, rt16n | LENDS | the FPs of M go away |
| m3, m5, rt04, rt06, rt03n, rt07, a09 | ALIASRUN | W0312 at the call node |
| rt09, rt09h | stay rejected | ALIASRUN's W0312 replaces M's W0301 |
| g3, g4, r06, r06d, r07, r14, rt14, rt15, gr1, ex1, gret, op1, rc1, g10, rt03, fk3 | GENERIC | `generic/design.md` |
| t3, u3, rt12, rt10, rt10n | C2P | `design-c2p.md` |
| n3 | RC | — |
| t4, r15b (its extra W0405), c10 review k01/k03/k04, v2_tp1g_ok | CALLERREAD | — |

## 5. The probes and the checks

**Must stay rejected**, each with an error related to its fault:

- the C10 bad twin, and `probes/l01`-`l10`;
- r15, r04, r08, r02_mixed_tuple, r12 (an oldmiss), and l09/s1 (an oldmiss; find the source
  of its W0312 in step 0);
- e1, i2, a2 (at 3:5 and 3:7), l08 (at 3:26 and 3:35);
- j1, j2, k1, k2, r11, b1, g5, h01 (= t2);
- rt11 (the memo key), rt01, rt02, rt08, rt13 (the task-safe caller race keeps its W0403);
- v2_d0tup_bad (in main's closure), n1 (W0301, rule iii), rp1;
- rt09 and rt09h (section 3).

**Must be clean after LENDS:** k01-k14, r10c, rt09b, a07_pos_distinct_ok, rt16n, and
v2_d0tup_ok (it is clean today and must stay clean). The unit tests are in 2.4.

**Stated limits** (a ledger class, to sign):

- m3b: main is clean and the old pipeline rejects it. LENDS does not change it, because the
  value only reads, so it stays clean. This corrects v2.
- e1b, a2b, r03b and r02b keep main's verdict.
- r15b drops to W0301 only.
- n1g stays rejected (rule iii).
- rp1b stays rejected.

**The checks:**

- evcmp on all of tier 1 and all of tier 2.
- `lostdiag.sh` on each changed row (as v2 5.2). A row that faults and keeps no error
  related to the fault is LOST, and it blocks the stage.
- For each row that **newly enters scope**, compare the ir errors of LENDS with the errors
  of the **old** pipeline. A row that old rejects and LENDS accepts is a new hole.
- A census diff, and `fo.sh` on the files that newly enter scope. Expect "ok" only on
  accepted programs.
- A summary dump replaces sigdiff for `Run`.

## 6. Size and risks

Size: **L**.

- Production code is about 220 lines:
  - `exposed_places` with the type tests: about 60;
  - `code_of_caller_opaque` and `opaque_sigma`: about 40;
  - `Run::exposed`, the joins and the literals: about 30;
  - the memo key: about 15;
  - the summarize mapping: about 15;
  - the `Given` sites: about 40;
  - the growth limit: about 10.
- There are about 30 unit tests and about 45 probe files.
- The full measurement (evcmp, lostdiag, census and fo on tier 1 and tier 2) is the larger
  part of the work.

Risks:

- Lost diagnostics: rows where M was the only source of a true error. lostdiag and the
  oldmiss list cover them.
- Changes of task safety and scope: fewer lends can make a value task-safe.
- The coarse give-back and group rules keep some FPs. They are recorded for CALLERREAD and
  RC.
- The interplay with ALIASRUN: `exposed` must be built from the same positions as
  `by_arg`.
