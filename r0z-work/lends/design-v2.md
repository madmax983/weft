# Stage LENDS: design v2 (scout; main a52814d; builds on C10 dc4f80c)

v1 is kept in `design-v1.md`. This v2 applies both reviews (`design-review.json`, both
GO-WITH-CHANGES) and the decisions in `/home/user/weft-work/decisions/lends.md`. Where the
two differ, the decisions win.

Directories: `p/` holds the C10 probes, `x/` the v1 experiments, `probes/` the v1 probes,
`review/` the 73 programs of the reviewers, and `probes2/` the new v2 probes. Binaries:
`main2/bin/weft-main` and `c10/bin/weft-c10`. `x/review-main.tsv` has main's verdict on
each review program and each v2 probe (ir errors, old errors, `--reasons`, the oracle
fault at seed 1), made by `x/rev.sh`.

## 0. The wrong claims of v1 and how v2 fixes each

| # | wrong claim of v1 | v2 |
|---|---|---|
| W1 | 3.1, "it is sound". An argument counts as data only if it reaches no function value. So a mixed argument loses its data places: a tuple `(fn(), &Vec)`, a `&S` with a `fn` field, or an `Option` of such a tuple (r04, r08, r15, e1, i2). These would be new holes against main. | Data is defined **by type** (2.2). Only an argument of a pure function type gets the give-back test. Each other argument exposes all its places and their held places. |
| W2 | 1.2, "M lends all the places of a run". σ(`Run::args`) has no held pointees, so M misses m3, m4 and m5 (holes of main; the old pipeline rejects m3 and m4). | The held places go into `Run::args` and `Run::exposed` (2.3). m3, m4 and m5 close. m3b becomes rejected (the old pipeline rejects it too: ledger class "stricter"). |
| W3 | Section 4, row t5, "a by-value T is data if it holds references (byval_refs)". `byval_refs(T)` is false. g3, g4, r06, r06d, r07 and r14 are holes of both pipelines. | Part C0 (2.4, the decision of the user): T is instantiated exactly at the call site. Where T is not known, the rule fails closed. |
| W4 | Section 6, "40 to 75 changed rows". The count came only from `fn(fn(` types and from lines that say "a task mutates". M also gives W0301 and W0312 at item calls (r04, r12). | No estimate is the measure. Section 5 uses evcmp on all of tier 1 and tier 2, with a check for a lost diagnostic on each changed row. |
| W5 | Section 9, R5, "sigdiff shows each changed `runs` part". sigdiff compares the lowered old signatures. | A summary dump and unit tests (6.3). |
| W6 | Section 5, "C2 is not a new rule". C2 rejects u2, which the old pipeline accepts, so it is a new rule. | C2 is not in LENDS. The user chose the precise caller-side C2' (stage C2P, `design-c2p.md`). |
| W7 | Section 6, "the fallback count does not change". That was only a prediction. Fewer lends can make a value task-safe, and that changes the paths of TASK_RUN and NESTED_TASK_RUN. | A census diff, and `fo.sh` on each file that newly comes into scope (5.3). |

## 1. The cause (as in v1; both reviews confirm it)

- `effect_lends(Async)` is false. The `Caller..` lend of the row (`sig.rs:1098-1100` on
  main, `:1105-1107` on C10) makes the closure `task_unsafe` only in round 1 of the
  fixpoint of the self form. This is seed I1: in that round `summarize.rs:1579-1592` has
  no `runs` part of the callee.
- The mechanism M is at `transfer.rs:6125-6137` (`:6140` on C10), in the arm
  `Given::Opaque` of `apply_value`. There, code of a caller at depth >= 1 gets
  `code_of_caller(&[&()])`, which lends its one parameter. That parameter stands for all
  of σ(`Run::args`). `Run::args` is the `given_places` of all the arguments
  (`transfer.rs:2821`, `:2824` on C10; `summarize.rs:631`), and that includes places that
  only the environment of a closure reaches. At depth 0 the code does not lend these
  places (`unknown.rs:183`, `transfer.rs:6299-6320`).
- I1 is a gap of precision and of scope, but it is not unsound (review 2). Record it on
  issue #78. In step 0, check that `runs[].how` and `task` of `y` in k01 are the same with
  and without the fix.

## 2. The design: C1 + C0 (LENDS)

### 2.1 The rule

Code of a caller can change, by itself, only these places:

- (i) the places of the arguments that it gets as data;
- (ii) the held places behind those places;
- (iii) `Caller..`;
- (iv) the rc-group places that it reaches;
- (v) the places that a function value it gets can give back.

The code reads all the places, as it does today. What a value changes when the code runs
it is the summary of that value (`runs`, `own_lends`). The caller applies that summary
separately.

### 2.2 Data by type (W1)

Add `exposed_places(cx, body, st, args, tys)` next to `given_places` (`transfer.rs:2821`,
`:2824` on C10). For each argument `a` with the declared type `t`:

- If `t` is a pure function type (`Ty::Fn` at the top), apply the give-back test (2.5) to
  each value `g` of `reach_fns(a)`. If a value gives back, expose `reach_refs(a)` (the refs
  of the operand) and their held places. Else expose nothing of the environment.
- For each other type, expose all of `given_places(a)` and the held places of each one
  (`transfer::held_at`, as `sigma_of` does at `apply.rs:355-361`). This includes a tuple,
  an `Option`, a `Vec`, a struct, an enum, `&T`, `Rc` and a type parameter, also when the
  value holds a function value. Depth 0 does the same (`code_of_caller`:
  `is_ref || byval_refs`).
- Always expose a place whose root has the role `Group` (rule iv). Code of a caller can
  have its own handle to the group (review n1 and n3). This keeps the true W0301 of n1
  (5.1). The depth-0 form n3 is for the stage RC.

### 2.3 The held places (W2)

- `RunOf.places` (built at `transfer.rs:6184`, about `:6199` on C10) also gets the held
  places of each data reference: `held_at` of each ref whose type has a pointee that holds
  refs (`apply::pointee_refs`). Then the lends at depth >= 1 are the same as at depth 0
  (`Held(k)`).
- The same applies to `exposed`, and to the environment refs of a value that gives back.
  In m5, `|| slot` gives back `slot`, and the code clears `slot[0]`, which is `*w`.
- In summarize (`summarize.rs:631`), the held places map to `IRoot::Held(i)` through
  `interface_place`, as they do for the other parts.

### 2.4 C0: the exact instantiation of a generic T (W3, the decision of the user)

The rule: T = `&Vec` acts as `&Vec`, and T = `u64` lends nothing. The verdict of each
generic form is the verdict of its concrete twin. Where T is not known at the call site,
the rule fails closed. The code points are these (line numbers of main; of C10 where they
differ).

1. **The body of a generic function.** A by-value parameter whose type names a type
   parameter gets its `Param` root (fail closed: it can hold references). In
   `factgen/decls.rs:93` (`params`) and `factgen/decls.rs:205` (`closure_params`), write
   `if !fnv && (ir_props(tys, d.ty).holds_refs || tys.mentions_param(d.ty))`. Then `x: T`
   gets the refs `[Param(0)..]`. So `given_places(x)`, `RunOf.places`, `Run::args` and
   `exposed` name `Param(0)`. Add the helper
   `sig::may_hold_refs(tys, t) = byval_refs(tys, t) || (tys.mentions_param(t) && !is_fn(t))`.
   The points below use it.
2. **`code_of_caller`** (`unknown.rs:183`, and `caller_reads` at `unknown.rs:135`). Lend and
   read a parameter of the function type if `is_ref || may_hold_refs`. Then `k(x)` in `ap`
   lends the places of `x`. These lends are at a run node of the interface value `k`, so
   the caller applies them through `runs`.
3. **σ at the call site** (`apply.rs:353`, `sigma_of`). Write
   `placed = is_ref(ty) || byval_refs(ty) || tys.mentions_param(ty)`, with `ty` the
   instantiated type. The pair `(declared, ty)` comes from `apply::sigma`
   (`apply.rs:252-269`): `subst(cx.tys, declared, targs)`, with the `Callee::Fn(f, targs)`
   of the call. Today the test is `byval_refs(declared)`, and that is false for T. The
   cases:
   - T = `&Vec`: `is_ref` holds, so σ gives the refs of the argument, as today.
   - T = `(fn(), &Vec)`: `byval_refs(ty)` holds, so σ gives the refs (r07).
   - T = `u64`: σ gives nothing (g9 stays clean).
   - T = `U`, a type parameter of the function around the call: `mentions_param(ty)`
     holds, so σ goes to the `Param` root of that function's own parameter. This fails
     closed, and the next call site makes it exact (g10).
   - `targs` empty, or a type that `subst` cannot resolve (it gives `t` back): the type
     still names a parameter, so σ places it (fail closed).
4. **`opaque_sigma`** (`apply.rs:294`) needs no instantiated test. Its parameters are code
   of a caller, and they always get the places.
5. **The give-back test for a result type that names T.** In the generic body, a result
   type that names a type parameter gives back (fail closed at the RunOf site). `Run` keeps
   these entries apart: `exposed_if: Vec<(IPlace, TyId)>`, the place and the result type of
   the value in the terms of the callee. `Sigma` gets `targs: Vec<TyId>`, filled in
   `apply::sigma`. In `apply_runs` (`transfer.rs:5587`, `:5602` on C10), an entry is
   exposed if `subst(ret, &sigma.targs)` can hold refs, function values or an rc handle,
   or still names a type parameter. So `z<T>` with `f(|| x)` exposes `x` for T = `&Vec`
   (g1, g5, r13) and nothing for T = `u64`.
6. **The stores of `sig::build`** (`sig.rs:1112-1127`) already handle `mentions_param`
   (`Flow::Value`). No change.
7. **A type that is not found** (`fn_type` gives `(vec![], None, None)`, `transfer.rs:4081`):
   all the arguments are exposed as data (fail closed).

### 2.5 The give-back test

A function value `g` that an argument of a pure function type reaches gives back (it
exposes the environment of that argument) if one of these holds:

- `g` is not `Closure`, `Made` or `Item`. It is `Param`, `ParamResult`, `Capture` or
  `Unknown`.
- Its summary is not there, or it is part of the component of the body that the fixpoint
  runs now: `cx.sums.closure(c)` or `cx.sums.get(f)` gives `Err`, or the value is in the
  component of the body.
- Its result type can hold refs, function values or an rc handle (`ir_props(ret).holds_refs`,
  `ir_has_fns`, `nonportable`), or it names a type parameter (2.4, item 5).
- Its summary has `puts`, `put_fns`, `ret.places` or `ret.flows`.
- A parameter type of `g` can hold refs, and the summary has `stores` into that parameter.

`exposed` only grows, and it is joined in the fixpoint (2.6). So a `puts` that comes only in
round 2 or later (a recursive item or closure) still makes `exposed` grow (probe
`probes2/rp1`).

### 2.6 The summary part and the code points

1. `analysis/summary.rs:172`, `Run`: add `exposed: Vec<IPlace>` and
   `exposed_if: Vec<(IPlace, TyId)>`. Each `Run { .. }` literal outside the RunOf path
   (about 23 sites: `sig::build`, `from_signature`, the declared and extern summaries,
   `foreign_fn_parts`, the joins, the tests) sets **`exposed = args.clone()`**, never
   `Vec::new()` (conservative).
2. `sig.rs:852`, `join_run` (`:859` on C10), and `:941`, `join_via`: join both parts as a
   union. `join_run` must return `true` when only `exposed` grows. `Inferred` equality
   includes `Run` (derive), so the fixpoint sees the change. Add a unit test.
3. `transfer.rs:2342`, `RunOf` (`:2345` on C10): add `exposed: Vec<PlaceId>` and
   `exposed_if: Vec<(PlaceId, TyId)>`. Fill them at `:6184` (`Given::Args`, with
   `exposed_places`, 2.2 to 2.5) and at `:6204` (`Given::Opaque`, from the `Given`).
4. `transfer.rs:2319`, `Given::Opaque`: add `exposed: &[PlaceId]`. The sites:
   - `apply_runs` (`5585-5597`): exposed = σ(`run.exposed`) ∪ the entries of
     `exposed_if` that apply (2.4, item 5), with their held places. The places of a nested
     slot (`n.args`) count as exposed.
   - `5707`: pass it.
   - `6299-6306` and `6381` (a value that code of a caller gets): exposed = the
     `data_places` by type ∪ the give-back environments of the other values ∪ the group
     places ∪ `Caller..`.
   - `3677` (`given_back_apps`): exposed = places, as today.
   - The read-only sites `2334`, `4120`, `4184`, `6168` and `6908` do not change.
5. `transfer.rs:6125-6137` (`:6140` on C10): add `unknown::code_of_caller_opaque`.
   Parameter 0 holds all the places (read, `ret.flows`). Parameter 1 holds the exposed
   places (read and lent). `Caller..` is read and lent.
6. `apply.rs:294`, `opaque_sigma`: (places, exposed) for the two parameters of
   `code_of_caller_opaque`. A closure under `Opaque` keeps the σ of today.
7. `summarize.rs:631`: map `r.exposed` and `r.exposed_if` with the same `place` map as
   `args`.
8. The worst way at depth 0 (`transfer.rs:6310-6320`, `data_places`) uses the same test by
   type. Today it keeps an argument only if `reach_fns` is empty: that is W1 at depth 0.
   This closes the oldmiss a3 at depth 0, and i2 keeps its error.
9. C0: `decls.rs:93` and `:205`, `unknown.rs:135` and `:183`, `apply.rs:353`,
   `Sigma::targs`, and `sig::may_hold_refs` (2.4).
10. No change to `spec/weft.dl`, `rules.rs`, `bridge.rs`, `diagnose.rs` or `codes.rs`:
    there is no new relation and no new code. No change to the interpreter or the verifier.
11. Docs: in `docs/ir.md`, the paragraph "Code of a caller" (about line 5584) and the map
    N2 of `unknown.rs`; in `docs/plan/core-ir.md`, "LENDS as built"; in
    `docs/plan/r0z-census.md`, the rows.

The line numbers are those of main. On C10, these parts of `transfer.rs` move by 3 to 15
lines, and `sig.rs` by 7 lines. The builder finds each point again by the text quoted
here.

## 3. The probes (each probe that the reviews ask for, and the new ones)

**Must stay rejected**, with an error that is related to the fault. The source of each
probe is in brackets. The verdicts of main are in `x/review-main.tsv`.

- The bad twin of C10, `n09_ref_param_bad`, and `probes/l01` to `l10`.
- [review 1] r15 (W0301), r04 (W0301), r08 (W0301), r02_mixed_tuple (W0405 and W0403),
  and r12 (an oldmiss: W0301, the t7 form).
- [review 1] l09 and `x/s1` (an oldmiss: W0312). Step 0 finds where its W0312 comes from.
- [review 2] e1 (W0301) and i2 (W0405).
- [review 2] a2: the W0405 at 3:5 and the W0403 at 3:7 of `y` stay.
- [review 2] l08: the W0405 at 3:26 and the W0403 at 3:35 stay.
- [review 2] j1, j2, k2 (an oldmiss: W0301), r11, k1, b1 and g5.
- `probes/h01` = `x/t2` (an oldmiss; give-back keeps it).

**Holes that LENDS closes.** Today both pipelines give 0 errors, and each program faults
at run time:

- the held places: m3, m4 and m5;
- the generic T: g3, g4, r06, r06d, r07, r14, and `probes2/g10` (a nested generic: fail
  closed).

g1, g2 and r13 keep their W0502 and also get a W0301, as the concrete twin r12 does.

**The rc group.**

- n1 keeps its W0301 (rule iv).
- n2 keeps its errors.
- n3 is recorded as a hole for the stage RC.

**Round 2.** `probes2/rp1` is an oldmiss today (main rejects it, the old pipeline does
not). It must keep a W0301.

**Must be clean after LENDS:**

- `probes/k01` to `k14` (k01 = n09_ref_param_ok, k02 = n18; k09, k10 and k13 are in
  scope);
- [review 1] r10c, n09 as a library (today an FP-IR, pending; it must become clean in the
  `ir` facts);
- r06e (a generic reader, clean on main) and `probes2/g9` (T = u64) stay clean.

**Verdict recorded as a stated limit.** These are stricter: the old pipeline, or main at
depth 0, already rejects the same form.

- m3b: main clean, old rejects, becomes rejected. It goes in the ledger as new-fp,
  reason_class "stricter", signed by the reviewers.
- m1b: main already rejects it at depth 0.
- `probes2/g4r`: the reader twin of g4. Today both pipelines accept it. After C0 it is
  rejected, the same as its concrete twin `probes2/g4n`, which main and old both reject
  with W0301.
- `probes2/g10e`: the same rule as g4r. Rejected after C0.
- e1b, a2b, r03b and r02b: main rejects them today, and the verdict must not change.
- r15b: today main gives W0301 and an extra W0405 FP-IR. After LENDS it gives only the
  W0301, as the old pipeline does.
- `probes2/n1g`: an rc reader. main gives W0301, and it stays (rule iv is coarse).
- `probes2/rp1b`: main rejects it.
- `probes2/g8` and `g8n` (T = a closure value): rejected today through escape. No change.

**Not in LENDS** (stage CALLERREAD): t4 (in `x/`), the extra W0405 of r15b, and
`c10/review/g/k01`, `k03` and `k04`.

## 4. Adversarial variants (added to the table of v1)

| variant | probe | after LENDS | why |
|---|---|---|---|
| a mixed tuple, a struct with a fn field, an `Option` | r04, r08, r15, e1, i2 | rejected | data by type |
| a held place behind a reference argument, depth >= 1 | m3, m4 | rejected | the held places are in `args` and `exposed` |
| a give-back of a held place | m5 | rejected | the exposed environment includes its held places |
| T = `&Vec`, depth 0 and depth 1 | r06d, r14, g4, g3, r06 | rejected | C0: σ of the instantiated type |
| T = a tuple | r07 | rejected | `byval_refs(ty)` on the instantiated type |
| T = `u64` | g9 | clean | nothing is placed |
| T of the generic function around the call | g10 / g10e | rejected / rejected | fail closed; exact at the outer call |
| T = a closure value | g8, g8n | rejected, as today (escape) | no change |
| the result type T | g1, g5, r13 | rejected (W0301 added) | `exposed_if`, instantiated |
| a `puts` that comes only in round 2 | rp1 | rejected | `exposed` is joined in the fixpoint |
| an rc group through the caller's own handle | n1 (depth 1) / n3 (depth 0) | rejected / a hole for stage RC | rule iv |
| a value that becomes task-safe because it lends less | the k series | in scope and clean | census diff and `fo.sh` (5.3) |

## 5. No lost diagnostic: the plan (decision 4)

### 5.1 n1

On main, the only error of n1 that is related to the fault is a W0301 that comes through
M. The environment of the inner closure holds the `Rc` handle `r`, so it reaches the group
place `B.xs`. v1 would lose this error. In v2, rule (iv) of 2.2 always exposes group
places. So the `Opaque` code of a caller still lends `B.xs`, and the W0301 stays. The probe
n1 must keep the W0301 at its line. Its reader twin n1g stays rejected: that is coarse, but
it is not new.

### 5.2 Each changed row

1. Make one build. Run `ev.sh` with main and with LENDS on **all of tier 1** (the list of
   the manifest) and on **all of tier 2** (`target/gate/probes-tier2`: run it alone, with
   2 workers). Then run `evcmp.py`. Do not use the estimate of 40 to 75 rows.
2. For each row whose error lines (code:line:col) change, run a helper in scratch,
   `lostdiag.sh` (not in the gate). It gives these columns:
   - (a) the dropped lines;
   - (b) whether the old pipeline gives the same code on the same line;
   - (c) whether the program faults (`run --unchecked --oracle`, seeds 1 to 3, workers 1
     and 4);
   - (d) whether an error that stays names the variable or the place of the fault.
3. The rules:
   - A row that faults (c), and that keeps no error related to the fault (d), is LOST.
     The stage stops.
   - A dropped line that the old pipeline gives (b), in a row that faults, is LOST, unless
     an equal error stays at the same place.
   - A dropped line in a row with no fault is a false positive that the stage removes. The
     ledger counts it.
4. The oldmiss rows, where only the `ir` pipeline rejects: r12, t2/h01, k1, k2, b1, g5,
   m1, r11, l09/s1, c2, j2 and rp1, and each such row of tier 1 and tier 2. Each one must
   stay rejected, with an error related to the fault. The helper takes them from the TSV
   of main (`old[]` together with `ir` errors).
5. A row that is rejected for another reason (W0401, W0314) but loses its error related to
   the fault is LOST, as in the n1 model.

### 5.3 Scope and the oracles

- The census diff: `tools/gate/work/census.sh` with both binaries, on the tier-1 list and
  on the tier-2 fallback list. Fewer lends can make a value task-safe (`transfer.rs:4457`),
  and that changes the paths of TASK_RUN and NESTED_TASK_RUN. Run `fo.sh` (3
  configurations) on each file that newly comes into scope.
- `fo.sh` must say "ok" only on the probes that are **accepted**. On a rejected program, an
  A3 failure at a node of code of a caller is expected (`x/q1` on main). Count those apart.
  The A3 failure of main on m3 must go: m3 is then rejected, and A3 must cover it.

## 6. The tests and the order of the work

0. Step 0, before any code:
   - Confirm M on n09 with a debug count.
   - Find the source of the W0312 of l09.
   - Record the `runs` of `y` in k01 (for I1).
   - Find each code point again in C10.
1. Probes in `tests/gate/probes/fixes/r0zlends/`: all the programs of section 3. Copy the
   review programs with their names, and the files of `probes2/`.
2. `tests/programs/NNN_code_lends_exposed.wf`, with `//~` markers, a bad case and a clean
   case for each part:
   - data by type: r04 (bad);
   - held: m3 (bad);
   - generic: r06d (bad), r06e (clean), g9 (clean);
   - give-back at depth 1: h01 (bad), k10 (clean).
3. Unit tests in `crates/weft-sema/src/tests.rs`. They replace sigdiff for `Run` (W5).
   - `exposed_places` on each of these: a pure-fn closure that gives `()`, a closure that
     gives a `&`, an `Item`, a `Param` value, a tuple `(fn(), &Vec)`, a `&S` with a fn
     field, and a group place.
   - `join_run` grows when only `exposed` grows.
   - σ of `ap::<&Vec>`, of `ap::<u64>` and of `ap::<U>`.
   - A summary dump of `z` in k09: `runs[0].exposed` is empty, and `args` = `[*v]`.
4. The gates:
   - `cargo test -p weft-check --test programs`;
   - `cargo test -p weft-check --test agreement_random` (there is no new input relation);
   - `gates-t1.sh` and `gates-t2.sh`;
   - the checks of 5.2 and 5.3.

## 7. The files that change

- `crates/weft-sema/src/analysis/{transfer.rs, apply.rs, unknown.rs, summary.rs, summarize.rs, sig.rs}`;
- `crates/weft-sema/src/factgen/decls.rs` (C0);
- `crates/weft-sema/src/tests.rs`;
- the docs and the probes.

Overlaps: C10 (`transfer.rs`), NREF (code of a caller in `transfer.rs`), and RCODE
(`unknown.rs`, #101). Build after C10 merges.

## 8. Size and risks

Size: M+. C1 is about 160 lines, C0 about 60 lines, and there are about 40 test and probe
files.

- **R1.** C0 changes the facts of each generic function that has a by-value T parameter:
  it gets a `Param` root, with reads and possibly lends of it. At a call site where T holds
  no references, σ maps that root to nothing, so the summaries of non-generic callers do
  not change. evcmp on all the rows (5.2) is the measure. Inside a generic body, a T
  parameter can now hold references. That can add a W0301 or a W0312 where the body keeps
  a reference into `x` across a run of code of a caller. The concrete twin with `&Vec`
  gives the same verdict, which is the rule of the user.
- **R2.** I1 stays: the parts of round 1 of a self form can stay too wide. Check it in
  step 0, and record it on #78.
- **R3.** The give-back rule and the group rule are coarse. The FPs of t4, n1g and of the
  r15b class stay. They are recorded for the stages CALLERREAD and RC.
- **R4.** Task safety and scope can change (5.3).
- **R5.** The `Run` literals: each one must default to `exposed = args`. A literal that is
  missed is a hole. Unit tests on `from_signature` and on the extern summaries check this.

## 9. Holes and false positives to record (issue #78; there is no "pre-existing" class)

- Closed here:
  - the held places: m3, m4, m5;
  - the generic T: g3, g4, r06, r06d, r07, r14, g10;
  - the false positives of M: the k series, n09, n18, r10c.
- Stage C2P: t3 (`probes/h02`) and u3 (`probes/h03`). u2 stays clean (`design-c2p.md`).
- Stage RC: n3 (`review/n3_rc_group_caller_handle_bad.wf`). Both pipelines accept it, it
  is in scope, and it reads a freed cell.
- Stage CALLERREAD (false positives of main): t4, the extra W0405 of r15b, and
  `c10/review/g/k01`, `k03` and `k04`.
- I1: the round-1 `Caller..` seed of a self form (precision and scope).
- The old pipeline misses s1/l09, r12, k1, k2, b1, g5, m1, r11 and rp1. Only the `ir`
  pipeline catches them, and they stay rejected.
