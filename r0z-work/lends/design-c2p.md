# Stage C2P: outline (the precise caller-side C2'; the choice of the user)

This stage comes after LENDS and before R3. It closes two holes, t3 and u3, and u2 stays
clean. Both pipelines have these holes today, they are in scope on main, and each one
faults at run time.

- t3 (`lends/probes/h02_result_flow_depth0_bad.wf`): a data race.

      fn y(v, f: fn(fn() -> &Vec<u64>)) / async {
          scope { s => s.spawn(|| print(v.len())); f(|| v) }
      }
      main: y(&w, |g| { let r = g(); r.push(2) })

- u3 (`lends/probes/h03_ret_live_ref_bad.wf`): a read of a freed cell.

      fn y(v, f) { let a = v.get(0); f(|| v); print(a) }
      main: y(&w, |g| { let r = g(); r.clear() })

- u2 (`lends/probes/h04_ret_live_ref_ok.wf`): the same as u3, but `f` only reads. It must
  stay clean.

## Why the check is on the caller side

`y` cannot know what `f` does with the result of `|| v`. The caller (here `main`) knows
its own value `f`. But it does not know that `y` gives `f` a value that returns a
reference into `w`. It also does not know that `y` keeps a reference into `w` across the
run (u3), or that `y` reads `w` in a task during the run (t3). So the callee states these
facts in its summary, and the caller checks its own value against them. The path is the
existing W0312 path (`call_mut` and `call_arg`, and `Run::during`).

## The new summary parts

1. In the **callee** summary, `Run` gets two parts:
   - `gives: Vec<IPlace>`: the interface places that the values of this run can give back
     to the code. These are the result places, `puts`, and `ret.flows` of each value of a
     pure function type that the run gets. It uses the same test as `exposed` of LENDS
     (2.5 of `design.md`), but it lists the places themselves. For u3 it is `[Param(0)]`
     (`*v`).
   - `kept: Vec<IPlace>`: the interface places that a reference of the body holds across
     the run node. This is a reference that is live before the node and used after it:
     `points_into` together with liveness at the node. For u3 it is `[Param(0)..]` (`a`
     points into `v[..]`).

   `Run::during` already holds what tasks of the body read and change during the run. For
   t3 it is `reads = [Param(0)]`.
2. In the **value** summary (the closure or item that the caller gives), add
   `result_muts: Vec<(RunKey, IPlace)>`: the changes through a reference that the result
   of a run of the value's own parameter `k` gives (`ParamResult(k)` steps). Today
   summarize folds these into `caller_muts` (`summarize.rs:240`, `Role::Caller`). The new
   part keeps the run key and the steps. Do the same for `result_reads`, which are needed
   only for precision.

## The check (no new W code)

At a call node of the caller, `templates::emit_apps` applies the callee's `runs` with the
values that the caller gives. For each `Run` R and each known value F of R:

- Let M = σ(R.gives) restricted by F.`result_muts` for the run of F's parameter that gets
  R's value. This is a coarse match: any change through the result, steps cut by
  `IPlace::cut`.
- If M overlaps σ(R.kept): emit `call_mut(n, m, root_of_result)` and
  `call_arg(n, k, KEPT)` with a new root constant `roots::KEPT` ("a reference of the
  callee"). The existing W0312 then fires: "`y` mutates `w` while another argument points
  into `w`". The diagnostic in `diagnose.rs` gets a new text for the root KEPT. That is
  only a text, not a new code, but rule 5 of ADR 0002 applies.
- If M overlaps σ(R.during.reads ∪ R.during.writes): use the same path as the existing
  during check (`templates.rs` `during_check`, stage R0e, OR7). That gives W0312 or W0405,
  as today for a task of the callee.
- Fail closed:
  - If F is not known at the caller (F is code of the caller's own caller: `Param`,
    `Capture`, `Unknown`), the caller passes the obligation up. Its own `Run` for that
    parameter gets σ(R.gives), σ(R.kept) and the during places (they join).
  - At `main`, or with no further caller (the `--lib` profile: an exported function), the
    obligation becomes the conservative lend of C2 v1 at the node. This is the u2 FP, but
    only for an exported library function whose callers are not in the program. That is a
    stated limit, and the user should confirm it.
  - A stored function value that the caller runs later (j1, j2): apply the lend at the
    node (conservative).

## What changes

- Summary: `Run::gives`, `Run::kept`, `Summary::result_muts` and `result_reads`. Their
  joins and the fixpoint follow the pattern of `exposed`.
- Facts: no new relation. `call_mut` and `call_arg` get rows with the root KEPT, and the
  during rows.
- The summary oracle: A3 must check `kept`. A trace reference that is live across a run
  node must be in `Run::kept`. Add the check to the summary-oracle coverage (`RELS`).
- `rules.rs` and `spec/weft.dl` do not change. Still check `bridge.rs`: the root KEPT is a
  new value of an existing column.
- Option: C2P can also replace part (v) of LENDS (the give-back lend at depth >= 1) with
  this check. That would make t4 clean (a stage CALLERREAD row). Decide this in the review
  of C2P.

## The probes

- Bad, must reject:
  - t3 and u3 (depth 0);
  - t2/h01 (depth 1: it must keep its error after LENDS and after C2P);
  - a `puts` form (`f(|o| o.push(v))`, where the code clears through `o[0]`);
  - a closure result form (`f(|| (|| v))`, the r12 shape at depth 0);
  - a generic result `z<T>` with T = `&Vec` (r13 at depth 0);
  - a pass-up: `y` calls `z`, which gives `f(|| v)`, and `y`'s caller gives the clearing
    value;
  - a value stored and run later (j2 at depth 0);
  - a library form (`--lib`, no main): rejected by the conservative lend, the stated limit.
- Clean, must accept:
  - u2;
  - t3 with a reader `f`;
  - the pass-up form with a reader;
  - T = `u64`;
  - a give-back whose place `y` does not keep (`f(|| v)` with no live `a` and no task).
- Stays as today: t4 at depth 1 (rejected by LENDS part (v), unless the option above is
  taken).

## Size and risks

Size: L. That is about 250 to 350 lines: three summary parts, the check in
`templates.rs`, the pass-up, the oracle check, and about 15 probes.

Risks:

- The liveness of a kept reference across a run node in the summary. It needs the
  liveness that the W0301 rules use (`invalid`/`uses`). It must be exact, or the check
  rejects too much.
- The match between `result_muts` keys and a nested run (`ParamResult` of a result of a
  result).
- Library mode: the stated limit above.
- It depends on LENDS (the `exposed` and `Run` code) and on the RC stage only for groups.

## Update after design review 2 (coordinator decision)

- C2P will be **one joint design with the RCODE root fix** (#101 P1..P5). C2P's
  `Run::kept` and RCODE's `Run::held` are the same part: the references that the body keeps
  live across a run node, with liveness. GENERIC's `held_results` (a result T held across
  another run) is also close to it, so share the liveness code. That joint design is not
  written here.
- `--lib`: treat it like the other caller obligations. The summary carries the parts, and
  the client's check sees them. There is no extra lend, so this is **not** a new rule. The
  design review must confirm that the client side is sound for an exported function. The
  "conservative lend for `--lib`" above is withdrawn.
- `result_muts` must fail closed when the known value F does any of these with the result:
  - stores it (`puts` / `put_fns`);
  - gives it to a task or to code of its own caller;
  - returns it.
- New probes:
  - `review/rt12_giveback_local_depth0_bad.wf` / `rt12b`: a give-back of a **frame place**.
    `y` keeps `a` into its own local `mine` and gives `f(|| &mine)`. Both pipelines accept it,
    in scope, and it faults. `gives` and `kept` with only interface places cannot express it,
    so they need a `Frame` marker: a local lend in `y` when a value that gives back exposes a
    frame place that a live reference points into.
  - `review/rt10n_concrete_fnret_bad.wf` / `rt10_generic_fnret_bad.wf`: a give-back value
    **forwarded** through a callee (`ap(x, k) { k(x) }` with `x = || v`). Both pipelines accept
    it, and it faults. The fix is at the caller: `y` knows `x` through `Run::via` (the value
    that `ap` gives to `k` is `y`'s own argument), so `y`'s `gives` includes `x`'s give-back.
    rt10 (the generic form) also needs GENERIC point 1.
- Holes on the list for C2P: t3, u3, rt12, rt10, rt10n. u2 and rt12b stay clean.
