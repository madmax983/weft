# Stage GENERIC: exact instantiation of a generic T at the call site (design)

This stage is C0 of LENDS v2 without its point 2, plus the forms that design review 2 found.
It is a decision of the user: T = `&Vec` acts as `&Vec`, and T = `u64` lends nothing. The
verdict of each generic form is the verdict of its concrete twin. Where T is not known, the
check fails closed.

- Order: after LENDS. Points 1 to 4 do not depend on LENDS. Point 5 (`exposed_if`) extends
  LENDS's `Run::exposed`. Point 7 (gret) uses ALIASRUN's `call_mut` at the call node.
- Probes: `generic/p/`. Main verdicts: `generic/main-verdicts.tsv`.

## 1. The holes on main (both pipelines unless stated; each faults at run time)

| probe | form | main ir | old |
|---|---|---|---|
| r06d, r14 | `fn ap<T>(x: T, k: fn(T)) { k(x) }`, T = `&Vec`, the value clears; with a closure / with a fn item | 0 | 0 |
| g4, g3, r06 | the same through `y`, at depth 0 / depth 1 | 0 | 0 |
| r07, v2_op1 | T = a tuple `(fn(), &Vec)` / T = `Option<&Vec>` | 0 | 0 |
| v2_rc1 | a recursive generic with the same T | 0 | 0 |
| g10 (from probes2) | a nested generic: `mid<U>` calls `ap(x, k)`, T = U | 0 | 0 |
| v2_gr1 | `k: fn(&T)`, `k(&x)`: T behind a reference (held) | 0 | 0 |
| v2_ex1 | `extern fn ap<T>(x: T, k: fn(T))` | 0 | W0301, W0405 |
| rt14 | `impl<T> Wrap<T>`: `run(self, k: fn(T))` destructures `self` | 0 | 0 |
| rt15, rt15s (new) | method generic `U` on `impl<T>`; the order of the targs | 0 | 0 |
| rt03 | a held place through a generic `ap(s, k)` | 0 | 0 |
| v2_gret, gret2 (new) | a result T of code of a caller held across another run (`let r = k(); h(); u(r)`) | 0 | W0312 |
| fk3 (new) | a generic fork: one branch runs `k(x)` and pushes, while another value reads `w` | 0 | 0 |

The concrete twins are rejected on main: r06n, r14n, rt14n, rt03n (rt03n only after ALIASRUN),
v2_ex1n, v2_gretn (W0301), fk3n (W0403, W0405).

Must stay clean (the guards): v2_fk1g, v2_gt3g_u64, v2_sg1g, v2_sg2g, r06e, g9 (T = u64),
gret_u64_ok, rt14u_impl_u64_ok, and fk2u / fk5 (see 4).

## 2. The design

The design does not lend a T root in the body of a generic function. Body facts are never
instantiated, so a body-level lend of a T parameter would reject T = `u64` (v2_fk1g gets the
W0403 of its `&Vec` twin). So all instantiation is on the **summary side**: the body gives its
T parameters interface places, and σ at the call site maps them with the instantiated type.

1. **The T roots of the body** (`factgen/decls.rs:93` in `params`, `:205` in
   `closure_params`): a by-value parameter whose type names a type parameter (not a function
   type) gets its `Param` root. The condition is
   `!fnv && (holds_refs || tys.mentions_param(d.ty))`.
   - These roots are read and flow into `given_places`, `RunOf.places`, ALIASRUN `by_arg`,
     LENDS `exposed`, and the stores and ret flows.
   - **`code_of_caller` does not change** (`unknown.rs:135`, `:183`: no `mentions_param`).
     The decision drops point 2.
   - Guard: no body rule may fire from a T root alone. v2_fk1g, v2_gt3g_u64 and v2_sg2g must
     stay clean. Unit test: the facts of `ap<T>` in v2_fk1g have no `mutates_at`, `lends_mut`
     or `task_writes` of the T root.
2. **σ at the call site** (`apply.rs:353`, `sigma_of`): set
   `placed = is_ref(ty) || byval_refs(ty) || tys.mentions_param(ty)`, where `ty` is the
   instantiated type. `apply::sigma` (`apply.rs:252-269`) computes it with
   `subst(declared, targs)` from `Callee::Fn(f, targs)`.
   - T = `&Vec`, a tuple, or an `Option` of a reference: placed (r06d, r07, v2_op1).
   - T = `u64`: not placed (g9).
   - T = a type parameter of the caller: placed, so the caller's own T root receives it. That
     fails closed, and it becomes exact at the outer call site (g10, v2_rc1).
   - Methods: the targs are the impl parameters first, then the method parameters. `ir` of
     rt15 shows `Wrap.run2<i64, &Vec<u64>>` with `self: Wrap<T0>` and `u: T1`, which is the
     order of `Ty::Param(i)`. Unit tests on rt15 and rt15s pin this order.
3. **Held places behind a T** (v2_gr1, rt03): add `sig::may_hold_refs(tys, t)` =
   `byval_refs(tys, t) || (tys.mentions_param(t) && !is_fn(t))`.
   - Use it **on the summary side only**: the held places of `RunOf` / `by_arg`, and
     `pointee_refs` where ALIASRUN's `by_arg` and `exposed` take held places.
   - Also use it for `decls` `Held` roots of a `&T` parameter (summary roots, read only).
   - Do not use it in `code_of_caller`'s `Held(k)` lend in the body.
   - In v2_gr1, `k(&x)` gives the run `&x`. Its held place is the T root of `x`. σ maps it to
     `w`, and main's closure clears it, so W0301 is at main.
4. **Extern generic functions** (v2_ex1): `sig::foreign_fn_parts` (`sig.rs:196`; its type
   test is at about `:200`, `is_ref || byval_refs`) uses `may_hold_refs`. The worst-case runs
   of an extern then give its T parameters to each function parameter. σ instantiates them.
5. **`exposed_if` for a result type that names T** (g1, g5, r13, rt16):
   - `Run` gets `exposed_if: Vec<(IPlace, TyId)>`, the places that a value gives back if its
     result type (in the callee's terms) can hold references.
   - `Sigma` gets `targs`.
   - In `apply_runs` (`transfer.rs:5587`), compute `t' = subst(ty, sigma.targs)`:
     - if `t'` names **no** type parameter of the caller: expose the place if `t'` can hold
       references, function values or an rc handle;
     - if `t'` **still names a type parameter of the caller**: keep the entry as `exposed_if`
       with `t'` in the caller's own `Run` (pass up). Do not turn it into `exposed`.
   - Then rt16 (T = U, then `u64` at the top) is clean, and g1 / r13 with T = `&Vec` are
     rejected.
   - A type that cannot be resolved (`subst` gives it back unchanged at the top) is exposed
     (fail closed).
   - LENDS's 2.4 gives back on "the result type names a type parameter". GENERIC replaces that
     fail-closed bullet with `exposed_if`.
6. **Recursion** (v2_rc1): `ap(n - 1, x, k)` in `ap<T>` has T := T, which is placed by
   point 2. The fixpoint of `ap`'s component joins the T root into `Run::args`, and main
   instantiates `&w`. A unit test runs it.
7. **The deferred check of a held result T** (v2_gret, gret2): a new summary part,
   `Summary::held_results: Vec<HeldResult { from: RunKey, across: BTreeSet<RunKey>, ty: TyId }>`.
   - Meaning: the body keeps the result of the run `from` (a type that names T) live across
     the runs `across`.
   - The body computes it in summarize, from the liveness of the local that holds a run's
     result (`uses` after the `across` run nodes). This follows the `holds` pattern of F20.
   - The body itself gives no error for it.
   - At the call node, if `subst(ty, targs)` can hold references, the caller takes the value
     V_from that it gives for `from`. Its `ret` places under σ (here `w` from `|| w.get(0)`)
     become `call_arg(call node, p, root of from)`. The writes of each V_across
     (`|| w.clear()`) become `call_mut(call node, q, root of across)`. W0312 fires, as on the
     old pipeline.
   - When a value is not known (`Param` of the caller), the part passes up: the caller's own
     `held_results` get the entry with `ty` substituted (gret2).
   - T = `u64`: nothing (gret_u64_ok stays clean).
   - Code points: `summary.rs` (new part, its join and the 3 literals: empty), `summarize.rs`
     (compute it), `templates.rs` (next to ALIASRUN's `own_value_alias`), `sig.rs` join.

## 3. Impl methods

- rt14: `self: Wrap<T>` holds refs once instantiated. Point 1 gives `self` a T root through
  `mentions_param(Wrap<T0>)`, and `let Wrap(x) = self` keeps it in `x`. So `k(x)` gives the
  run `Param(0)`. σ of `Wrap<&Vec>` is placed, so W0301 is at `y`, the same as rt14n.
- rt14u (T = `u64`): clean.
- rt15 / rt15s: the targs order (2.2); W0301 at `y`.
- v2_im1 (`c.run(|r| r.clear())` with `Cell1<&Vec>`): today W0303 and W0405, old W0303. It must
  keep its errors.

## 4. The fork question (answered with real programs on main)

The question: a generic fork with T = `&Vec`, where both branches run `k(x)`. Is it a real
race? The probes (`generic/p/fk*`) answer it in three parts.

- **By-value T in both branches is not possible.** In fk2, fk2r and fk2u, `fork(|| k(x), || k(x))`
  with `x: T` gets W0302 (a moved value is used) on main and on old, for each T. The
  interpreter faults in the same way. Weft has no `Copy` bound, so T is moved. Its concrete
  twin fk2n (`x: &Vec`) gets W0403 and W0405 and faults as a race.
- **With `x: &T`, both branches** (fk4: main W0403 and W0405, old the same, faults): the body
  is rejected in the generic form already, because `&T` is a reference. The reader twin fk4r
  is rejected too, as is its concrete twin. Nothing to do.
- **One branch runs `k(x)` with T = `&Vec`, and another value reads `w`** (fk3): main and old
  accept it, and it faults on 4 of 4 seeds. **It is a hole.** Its concrete twin fk3n gets
  W0403 and W0405 (old: W0312, W0403, W0405). GENERIC closes it at the instantiation:
  - Point 1 puts the T root into the `Run` of `k`, which runs as a task of the fork.
  - Main applies the real value `|r| r.push(2)` at the task nodes with σ = `w`.
  - The task of `j` (`|| print(w.len())`) reads `w`.
  - The prediction is W0405 at main. The stage must check this probe and give W0405 at the
    instantiation. It does not give W0403.
- **One writer and no conflict** (fk5: generic, no fault; main and old accept it). Its
  concrete twin fk5n gets W0403 ("a fork branch mutates through x, a shared-mutable
  reference"), on main and on old. This is the portability rule of the body, and it cannot
  fire at the instantiation without a new call-site check. Record it as a **precision note**:
  "a generic fork branch with T = `&Vec` gets no W0403; there is no fault". A W0403 at the
  instantiation is a possible follow-up, and it is the user's decision. GENERIC does not
  reject fk5.

## 5. v2_tp1g_ok

On main this program gets W0301, while old accepts it and it runs clean. The concrete
**u64** twin `tp1u_concrete_u64` (`fn ap(p: (u64, u64), g: fn(&u64) -> &u64, k: fn(u64))`)
gets the **same W0301** on main, while old accepts it. So the FP is not generic. The cause:
`r = g(&a)` (a result of code of a caller) points into `Caller..`, and `k(b)` (code of a
caller) lends `Caller..`. That belongs to the precision stage CALLERREAD. GENERIC must add no
error to v2_tp1g_ok. Its verdict stays equal to the verdict of its concrete u64 twin (W0301)
until CALLERREAD.

## 6. The ledger and the checks

- **Closes:** r06d, r14, g4, g3, r06, r07, v2_op1, v2_rc1, g10, v2_gr1, v2_ex1, rt14, rt15,
  rt15s, rt03 (with ALIASRUN), v2_gret, gret2, fk3.
- **New rejections of clean programs, signed under the user's decision ("stricter-generic"):**
  - g4r and g10e: generic readers that `y` cannot see. Main and old accept them. Their concrete
    twin g4n is W0301 on both.
- **Must stay clean:** the guards of section 1, and rt03r (the generic held reader). Main and old
  accept rt03r. rt03 is rejected only through ALIASRUN's W0312, and a reader does not trigger
  W0312. rt16 keeps only the W0502 of old.
- **Checks:**
  - evcmp on tier 1 and tier 2. Every generic function's facts gain T roots, so many rows can
    move.
  - lostdiag, census diff, and fo on the files that newly come into scope.
  - Count the rows with `<T>` in tier 1 first (a grep) to scope the work.

## 7. Size and risks

Size: **L**, about 300 lines.

- points 1 to 4: about 60
- `exposed_if` and the `Sigma::targs` pass-up: about 70
- `held_results` (summarize liveness, the join, the call-node check, the pass-up): about 150
- tests: about 20

There are about 40 probes, plus the measurement.

Risks:

- The T roots change the facts of each generic body. The guards and evcmp must show that no
  body rule fires from them.
- `held_results` needs exact liveness. It is close to RCODE `Run::held` and C2P `Run::kept`,
  so it can be part of the joint C2P/RCODE design (keep the code shared).
- The order of the method targs.
- The precision note of fk5 needs a decision of the user.
