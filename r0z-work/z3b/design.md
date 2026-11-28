# Z3b design: a heap slot whose values are all one closure (Z3 part b)

Stage dir: `/home/user/weft-work/z3b/`. Main: 565a57e, binary `weft-work/main/bin/weft-main`.
Test programs of this note: `z3b/t/` (analogs, run with main), `z3b/p/` (probe drafts).
This is a design. No file of the repo is changed.

## 1. The rows and their real cause

Rows 47 and 48: `tests/gate/probes/fixes/r0kb2/a02_vec_same_id_bad.wf` (oldmiss) and
`a02_vec_same_id_ok.wf` (clean).

`check --reasons` (both twins, the same text):

```
note: --facts=ir: the old pipeline checks the program: ... group C: a function value that an operation gives to a handler (stage F14)
note: --reasons: `mk`: ... group C: a function value that an operation gives to a handler (stage F14)
note: --reasons: with the copies of the callees: `main`: ... group C: a function value that an operation gives to a handler (stage F14)
```

`check --facts=old`: 0 errors for both. `run --unchecked --oracle`: the bad twin faults (a
read of a freed cell, line 8), the clean twin prints 1, 2.

The copied program (`WEFT_INST_PRINT=1`) shows what is done and what is left:

- Each call of `mk` in the handled body `b4` has a call-site copy: `_23 = move _5` (`r`),
  `_22 = closure c2(copy _23, copy _1)` (captures `[Kept _23, Cap _1]`), `Dead(_23)`,
  `_4 = move _22`; the same with `_25`, `_24`, `c4`, `_10`. `c2` and `c4` have the origin
  `c0`.
- `_8 = &_2; _3 = call Vec.push<fn() / Run>(move _8, move _4)`, and the same for `_10`.
- The runs stay calls: `_15 = copy _2[_16]; _17 = call (copy _15)()` and
  `_18 = copy _2[_19]; _20 = call (copy _18)()`. No copy region.

So there are three causes, in this order. The census names only the first one.

1. The way of the value. `_15 = copy _2[_16]` is not a step of `Inst::walk_from`
   (`single_value_but_borrow` takes a copy of a part only for `Field` and `Variant` steps),
   of `walk_multi` (a write must be a whole `move` or `copy` of a local) or of `walk_set`.
   The run gets no region, it is a call of a closure whose summary has the weak form, and
   the guard `transfer::note_weak_call` gives `OP_KEPT` for `main`. The same text shows for
   `fixes/r0z3/a5_second_run_ok`, a run that the copies refuse.
2. The refusal of Z3 fix 2. With a slot step, the region of each run has two closures
   (`also`), and its code gives a function value to `run`, whose clause runs at two nodes.
   `Inst::one_clause_node` (called by `also_ok`) refuses that region. The measurement of
   Z3 ("Z3 as built", part b) was made before fix 2, so it did not meet this refusal.
3. The false W0301 of the clean twin. This is the cause that "Z3 as built" names. I
   reproduced it with main on the form with two locals (`z3b/t/cj_late_make_ok.wf`, in
   scope on main):

   ```
   let f0 = mk(&a[0]); f0(); let f1 = mk(&b[0]); f1(); b.clear()
   error[W0301]: `f1` used after it was invalidated
     f1 : captures b[] (line 13); push : mut(b) (line 8); used at line 3
   derivation: uses(`f1`, run@line3); invalidated_at(`f1`, push@line8);
               no rebound_at(`f1`, ..) on the path from line 8 to the first run
   ```

   The node `run@line3` is the perform of the copy region of the FIRST run. `f1` has no
   value there. The row `uses(f1, N1)` comes from `factgen/handlers.rs`, `project` and
   `copy_part`: `new.uses = vars(&part.uses)` copies each use of a variable that is not a
   variable of the clause from the nodes of the clause to EACH node that runs the clause.
   The facts of the clause are made one time, from the join of the parameter values over
   its nodes (`clause::Info::params`, `run_clause`). The value of `g` at the second node
   is the closure that the second region makes with `copy e.0`; α of `e.0` has the
   variable of the value local of that region (`f1`). So the run `g()` of the clause uses
   `f1` at both nodes. `points_into` has no node, so the `push` of line 8 "invalidates"
   `f1` before its make, and no `rebound_at` comes before the first run.

   Controls with main (all in scope, `z3b/t/`):
   - `cj_two_locals_ok` (both makes before the first run): clean. `cj_two_locals_bad`:
     W0301. So the join of the places alone gives no false error here; the row of the
     variable with no value does.
   - `j3_inner_inval_ok` (a change of `b` in the handled body before the makes): the same
     false W0301. So a `rebound_at` at the entry of the frame would not be enough.
   - `j1_stale_first_ok` (`f0(); a.clear(); f1()`): false W0301 of `f0` at the second
     node. `j2_other_node_ok` (a direct `run(..)` with another closure, then a change of
     its referent, then the run of `f0`): false W0301 of `rx` and `f0`. These are the same
     join with a variable that has a value. They show which forms must stay refused.
   - `l1_loop_run_ok`, `l2_loop_make_ok` (one run node in a loop, a clause that only runs
     its parameter): clean on main.

The proof link has the hypothesis for cause 3: `bound_before_use`
(`proofs/link/lints/unbound_use.dl`, B6): no node uses a reference where it can be
unbound. A row `uses(f1, N1)` breaks it. The row is a defect of the fact generation, not
a property of the program.

## 2. The decision on the hard point

The brief gives two ways: remove the cause of the false W0301, or find a form of part b
that does not hit it.

- No form of part b closes row 48 without a change of the facts. The clean twin reads the
  second element after the first run (`let f0 = fs[0]; f0(); let f1 = fs[1]; f1()`), so
  the value local of the second region has no value at the first node. A dispatch of Z6
  does not help: its arms are regions with the same value locals, the closures of one
  origin are one group, and the clause then runs at four nodes (R-JOIN refuses).
- The general removal of the cause is a per-node projection: each node that runs a clause
  gets only the uses (and the other variable rows) of its own arguments. That needs the
  values of each node in `ClauseRun`, a mark on the rows of the clause that come from a
  parameter, or one emit of the clause for each node. It changes the facts of programs
  that are in scope on main (it removes the false errors of `cj_late_make_ok`, `j1`, `j2`,
  `q06`, `q07`), and it does not cover the other variable rows (`overwrites` of a clause
  that keeps its parameter, `n1_two_runs_keep`). It needs its own stage with a soundness
  review of each relation and the full tier-2 gate. Issue #79. Not in this stage.
- This stage removes the cause for the form of part b only, with an exact rule:

  **The slot filter (M4).** At a node that runs a clause and that is in a copy region of a
  slot `v`, `project` does not copy a use of the value local (or of the environment
  local) of ANOTHER copy region of the same slot.

  It is exact, not a heuristic, under the refusal R-SLOT-JOIN below: the clause only runs
  its parameter before its `resume`, and each node that can run the clause is the perform
  of a copy region of the same slot. Then the argument at the node of region `j` is made
  by the code of region `j`, which reads the cells of its own value through `e_j`. The
  code of a region is a copy of a closure body: it cannot name a local of the body of the
  run. So no value at node `j` comes from the value local of region `i`.

  It reads only regions with a slot, which main does not make. No program in scope on
  main changes its facts.

- And it keeps each other form of the join out of scope (R-SLOT-JOIN), so a clean
  program that main accepts through the fallback does not meet `j1`, `j2` or `n1`.

Safe? Yes, with the conditions of section 4. The filter only removes rows that the proof
hypothesis B6 forbids or that name a value that the node cannot reach. The fact oracle
checks C1 only for used variables, so a removed row cannot make it fail; it also cannot
show that the row was needed. The argument of 5.3 does that.

## 3. The mechanisms

### M1. The slot walk (`factgen/instantiate.rs`)

New: `One::Elem(LocalId)` in `single_value_but_borrow` for the one write
`l = copy v[i]` (an operand `Copy` of a place with the one step `Proj::Index`, `v != l`).
`walk_from` returns `None` for it, as today (no caller of `walk_from` changes).

New: `Inst::slot_ways(o, v) -> Option<Vec<Walk>>`, the ways of the values of the slot.
All of these must hold (else `None`: R-SLOT-FORM, R-SLOT-WAY, R-SLOT-LOOP):

- S1a. `v` is a `User` or `Temp` local of body `o`. Its type is `Vec<F>` of the prelude
  (the extern type with an unstable element step), and `F` is a function type.
- S1b. One write of `v`: the destination of one terminator `call Vec.new<F>()` (an extern
  function with no body, no intrinsic, name `Vec.new`).
- S1c. Each borrow of `v` is `t = &v` (the whole local) into a `Temp(Receiver)` local
  with this one write, and the one other mention of `t` is `move t`, the first argument of
  the terminator of the same block, `call Vec.push<F>(move t, x)` (extern, no body, name
  `Vec.push`, parameters `&Vec<T0>`, `T0`). `x` is `move y` or `copy y` of a whole local.
- S1d. Each other mention of `v` is `Live`, `Dead`, `UnwindValue(v, _)`, `Bounds(v, i)`,
  or the operand `copy v[i]` of an `Assign` to a whole local. No `clear`, `pop`, `len`,
  `get`, `split`, no index assignment, no move of `v`, no iterator, no `&v[i]`.
- S1e. No body inside `o` names `v` (no upvar local of `v`, no capture whose source has
  the root `v`).
- S1f. At least one push. For each push, `walk_from(o, y, except)` gives `Source::Made`
  with the make in `o`, `bodies == [o]`, not `jumped` (the copies of the makers are done:
  the first sweep).
- R-SLOT-LOOP. The block of `Vec.new`, the block of each push, the block of each make
  and of each step of each way are on no cycle of `o`.
- R-SLOT-ORDER. The block of each push dominates each block of `o` that reads an element
  (`copy v[i]`): each path from the entry of `o` to the read goes through the push.

New: `Inst::walk_slot((b, k), l, except) -> Option<(Walk, Vec<ClosureId>)>`. From the
callee local `l` of the run it follows whole-local steps `One::Copy` and `One::Moved` in
`b` (with `nested_writes_but`, as `walk_from`) to `One::Elem(v)`, with `v` a local of `b`
(not an upvar local: the first cut). Then `slot_ways(b, v)`. The closures of the ways
must have one origin (`Inst::origin`) of a function with no type parameters, as
`walk_multi`. The result is the way of the first closure with `Walk::slot = Some(v)` (a
new field), `bodies = [b]`, the chain (the locals, `v`, and the chains of the ways), and
`also` (the other closures; empty if each push gives the same closure).

`Inst::closure_copy` (the C2 mode only; `inst.kont` is false there):

```
walk_from            -> the plan of today
else walk_multi      (second sweep)  -> the plan of Z3 part a
else walk_slot       -> a slot plan: `also` empty in each sweep, `also` not empty only
                        in the second sweep (`inst.multi`)
```

In the second sweep, the branch for the old blocks keeps a plan with `also` or with a
slot.

### M2. The region of a slot (`plan_run`, `copy_code`, `weft-ir`)

With `w.slot`:

- The run is `call (copy l)()`; a `move` run and a `once` closure refuse.
- The copy is always a copy region, and it reads each capture but `Cap` through its
  environment local (as a region with `also` and an arm of a dispatch). `env_fns` is
  empty. `env_capture_ok`, `direct_capture` for `Cap`, `served`, `extent_ok`, `agrees`,
  and `also_ok` (the capture modes, the same `Cap` source, the environments, the extent
  rule for each closure) apply with no change.
- In place of `one_clause_node`: `Inst::slot_join_ok` (M3), also for one closure.
- R-SLOT-MULTI: no slot region if a handler of the program has a `multi` operation.
- R-SLOT-OWNER: no slot region if the body of the run is a closure body or a clause
  body, or is inside one.
- `weft_ir::CopyRegion` gets `slot: Option<LocalId>`: the `Vec` local of the body of the
  region whose elements the value is a copy of. The printer shows it only if it is set
  (no IR text of today changes). A region with a slot is never `sole`
  (`finish_inst`: `r.sole = ... && r.also.is_empty() && r.slot.is_none()`).
- Verifier V22 (new, small): a region with a slot has an environment local; its value is
  a whole local of a function type; the slot local is a local of the body of the region
  of a type `Vec<F>`.

### M3. R-SLOT-JOIN (`Inst::slot_join_ok`)

For each perform of an operation with a function value or a reference (an argument or
the result, `risky_op`) in the body of the closure or in a body inside it:

- The perform is in the closure body itself, through a `Cap` capture of a local handler
  H. An operation through the row, or in a body inside the closure, refuses.
- The result type of the operation holds no function value and no reference.
- The clause of the operation only runs its parameters (`Inst::clause_runs_only`): each
  parameter whose type holds a function value or a reference is named only as the callee
  `copy g` (the whole local) of a `Call` of the clause body, or in `Live`, `Dead` and the
  cleanup; no body inside the clause names it; no path from a `Resume` of the clause
  reaches such a call.
- No other node can run the clause, by the scan of R-JOIN of Z6
  (`Inst::arm_join_refused`: a perform of the operation through the capability of H in
  any body; in the handled body of H and the bodies inside it, a perform of the effect
  through the row, a call of a callee whose row has the effect or that gets a function
  value of the site, a run of a function value), with one exemption: a node of the same
  slot. That is (i) a `Call` in body `b` whose callee local has the way of `walk_slot`
  to the same `v`, or (ii) a block of a copy region of `b` with `slot == Some(v)`.

A refusal gives no region. The run stays a call of a closure with the weak form, the
guard gives `OP_KEPT`, and the program keeps the fallback.

### M4. The slot filter (`factgen/handlers.rs`, `project`)

After `copy_part` for a run `r` with `!r.post`: if the block of `r.node` (from the node
table) is in a copy region `R` of body `r.at` with `R.slot == Some(v)`, remove from
`new.uses` each row `(V, r.node)` where `V` is `S(r.at, x)` and `x` is the value local or
the environment local of another copy region of `r.at` with the same slot and another
value local. The filter runs before `late.uses` and `add_rows`. If the build shows a use
of another local that only the blocks of that other region name, it joins the set (the
same argument holds for it).

### What does not change

- The analysis (`transfer.rs`, `clause.rs`): no change. The value of `copy v[i]` is the
  join of the slot. `copy_env_value_of` joins the captures of the closures that the value
  can be.
- The interpreter and the fact oracle: no change. `EnvCell(k)` reads the cell of the
  value local. `PushHenv` accepts each closure of the region and fails for another one,
  so a run checks the completeness of the set.
- No rule, input relation, sink or code text changes (ADR 0002 does not apply; step 7, a
  corpus program, applies). No change in `weft-verified`.

## 4. The refusals (each keeps the fallback, as main)

| Name | Refuses | Why |
| --- | --- | --- |
| R-SLOT-FORM | S1a to S1e fail: another write or borrow of the `Vec`, a body inside that names it, a field or a parameter | the set of the closures of the slot is not complete |
| R-SLOT-WAY | a push whose value has no exact way to a closure made in the body; two origins; a generic maker; a `once` closure; a `move` run | the code of the run is not one closure body (two origins: a dispatch, later) |
| R-SLOT-LOOP | `Vec.new`, a push or a make on a cycle | two instances of one closure id in the slot: the state has the cell of the last one only |
| R-SLOT-ORDER | a push that does not dominate each read of an element | a capture variable with no value on a path to a run (the join gives a false W0301) |
| R-SLOT-MULTI | a `multi` operation in the program | a `multi` resume copies the frame; the IR engine keeps the old capture cells (issue #94) |
| R-SLOT-OWNER | the run in or inside a closure body or a clause body | the rules of a frame that code of a caller or a re-entry can run again |
| R-SLOT-JOIN | a clause that keeps or gives away its parameter, or runs it after `resume`; a result with a reference or a function value; another node that runs the clause and is not of the same slot | the join of the facts of the clause over its nodes (issue #79; `j1`, `j2`, `n1`) |

## 5. Soundness

### 5.1 The set of the slot is complete (S1)

The only writes of the buffer of `v` are `Vec.new` (an empty buffer) and the pushes: each
borrow of `v` is the receiver of one push, no other code gets `v` or a reference to it,
and no body inside names it. Each push gives a value with an exact way to a closure of
the set. So each element is a closure of the set, on each path, with loops, re-entries
and aborts (the argument counts no runs). The fact oracle checks it at each `PushHenv`.

### 5.2 The code and the captures of the region

The closures have one origin and the same capture modes; the region reads each capture
but `Cap` through `e`, the cell of the value that runs. So the code of the region is the
code of the run for each closure of the set, as in Z3 part a.

The value of `e.k` in the analysis is the join over the closures of the set of the value
of the variable of the capture (if the state has it), with the references of the whole
value (the join of the slot). This needs one instance for each closure id: with two
instances the state has the cell of the last one only. R-SLOT-LOOP and R-SLOT-MULTI give
it: each make and each push runs at most one time in one activation of the frame, the
`Vec` is made in the same activation, and `cell_constant` gives each capture cell one
value. This is the assumption of the walks of main for a local with one write.

### 5.3 The slot filter

Take a row `uses(S(l_i), N_j)` that the filter removes; `N_j` is the perform of region
`j`, `l_i` the value local of region `i` of the same slot, `l_i != l_j`.

- The row comes from the facts of the clause C of the perform (only the projection makes
  rows at `N_j` from the nodes of C).
- C can name a local of the body of the run only through a value: the parent of C is the
  site of H, and the body of the run is inside the handled body of H (`direct_capture`
  for the `Cap` capture).
- By R-SLOT-JOIN, C uses its function-typed and reference-typed parameters only as the
  callee of a run before its `resume`, and each activation of C comes from a perform of
  a region of the slot. So the only value that C reaches at `N_j` is the argument of
  `N_j`.
- The code of region `j` makes that argument. It is a copy of a closure body: it names
  its own locals, `e_j` and the capability. It cannot name `l_i`. `env_capture_ok` gives
  only whole copies of the captures, so the closure body stores nothing into a place of
  the site that C could read.

So the run at `N_j` reaches no value through `l_i`. Each reference that it reaches is in
the value of `l_j` or in a capture variable of a closure of the set, and their rows stay.
R-SLOT-ORDER makes each capture variable assigned on each path to each run.

### 5.4 No lost diagnostic and no hole against main

A program gets slot regions only if it falls back with C2 today. The old pipeline misses
the captures of a closure that a callee gives back (`z3b/t/e3_vec_mk`, `e6`: old 0
errors), so each bad form is an old miss today; none is rejected by the old pipeline for
the slot. In scope, a bad twin is rejected by the `Vec` rule: a use of the `Vec` (a read
of an element, a push) or of an element copy after a change of a referent is W0301
(`e3_vec_mk` on main: W0301 of `fs` at the read).

### 5.5 New false positives

- The join over the nodes of a clause: the slot filter removes the rows of the other
  value locals; the stale rows (`j1`) give no error that the `Vec` rule does not give
  (if a change comes after the copy of `l_i`, then either a later read of `v` uses the
  `Vec`, whose value points into the changed place, or each element copy is older than
  the change and is invalid itself). Each other form is refused.
- The `Vec` rule itself. The slot is one summary value, so a program that is clean only
  for the index of a read is rejected: `z3b/t/e4_a02_clear_other.wf` (`f0(); a.clear();
  let f1 = fs[1]; f1()`), clean at run time, 0 errors on main through the fallback. The
  `ir` pipeline of main gives the same rejection in scope for the same program with no
  handler (`e3_vec_mk`: `ir` W0301, old 0 errors, clean run; `e6`), and both pipelines
  give it for a `Vec` of references (`e1`, `e5`). It is a rejection that is clean only for
  a run-time value (the index). It must not be a probe of tier 1 (it would be a `new-fp`
  row). A DECISION of the user is asked: section 9.

## 6. Adversarial variants

"fb" means: no region, the fallback, the verdict of main. Main today: each variant below
falls back with the reason of a02; the old pipeline gives 0 errors for each one that I ran
(`z3b/t/v01` to `v11`, `z3b/p/`).

| Variant | Result | Why it is sound |
| --- | --- | --- |
| two runs of two elements (a02) | full facts; bad W0301, clean none | 5.1 to 5.3 |
| one push, one run (`s01`) | full facts (first sweep, no `also`) | 5.1, 5.2 |
| one run node in a loop over the elements (`s04`) | full facts | one node; the pushes are outside the cycle |
| the element through a second local (`s05`) | full facts | whole-local steps of the way |
| a change in the frame before the pushes (`s03`) | full facts, clean | the slot filter (not an entry rebind) |
| three pushes, three runs | full facts | as a02 |
| a clause that lands on one path (no `resume`) | full facts | the abort edge of a region, as main |
| a clause that runs `g` two times | full facts | run-only |
| a push in a loop (`r01`) | fb | R-SLOT-LOOP |
| a push after a run, or on one branch (`v01`) | fb | R-SLOT-ORDER |
| a perform of `run` between the runs (`r02`); a callee or a function value that can perform the effect | fb | R-SLOT-JOIN |
| a clause that keeps `g` (a local, a field, a `Vec`), gives it to a callee, runs it after `resume` | fb | R-SLOT-JOIN |
| a `multi` operation in the program (also a `multi` resume of another handler) | fb | R-SLOT-MULTI |
| a task or a scope body that names the `Vec`; a spawn of an element | fb, or W0314 as main (rule A of Z1) | S1e; a spawn is no `Call`, the weak guard stays |
| `&fs` in a local, `fs.clear()`, `pop`, `len`, `fs[0] = x`, a move of `fs`, `for f in fs` (`r05`) | fb | S1c, S1d |
| an `Rc` or a `Box` around the `Vec`, a field `h.fs`, a parameter | fb | S1a, S1b |
| a `Vec` of structs with a function field, a `Vec` of `Vec`s | fb | S1a, the one `Index` step |
| a recursive function with the `Vec` | full facts or the refusals of a region of main | each activation has its own `Vec`; a recursive maker gets no copy (R-SLOT-WAY) |
| two closures of two origins (`t13_vec`) | fb | R-SLOT-WAY (a dispatch over a slot: later) |
| the same closure value pushed two times | full facts with one closure, or fb by the walk of the operand | one instance |
| a `once` closure in the `Vec` | fb | R-SLOT-WAY |
| the run in a nested handler of the same effect | fb | the `Vec` is an upvar local there (`walk_slot`), or S1e |
| two `Vec`s, runs of both | fb | R-SLOT-JOIN (another slot) |
| the value local with two writes (`f = fs[0]; f(); f = fs[1]; f()`) | fb | `walk_slot` needs one write |
| abort and unwind in the region | full facts | the cleanup of a region, as main; the `Vec` ends with `UnwindValue` |
| `with_timeout`, `sim.run` with the `Vec` in the block | fb | R-SLOT-OWNER (a closure body) |
| `with_timeout`, `sim.run`, `sim.clock.advance` around the handled body | as a local region of main (the late timeout class is in #78) | no new mechanism there |
| code of a caller that runs the value again (a return, a store outside) | fb, or W0313 as main | S1; the extent rule |
| a change of the referent of the other element between the runs (`e4`) | rejected (W0301 of `fs`), clean run | the `Vec` rule; section 9 |

## 7. Probes and tests

Probes `tests/gate/probes/fixes/r0z3b/` (drafts in `z3b/p/`; bad and clean twins):

- In scope: `s01_one_push`, `s03_change_before`, `s04_loop_run`, `s05_copy_on`,
  `s06_clause_lands`, `s07_clause_runs_twice`, `s08_three`.
- Refusals (the fallback; the bad twins are old misses, one open-old entry
  `R0z3b-STAYS`): `r01_loop_push`, `r02_perform_between`, `r03_clause_keeps`,
  `r04_multi`, `r05_borrow` (clean only), `r06_scope_names` (clean only),
  `r07_push_after_run`, `r08_branch_push`, `r09_two_vecs`.
- `a02_vec_same_id_bad`, `_ok`: the comments change (the run gets a copy region).
- Not in tier 1 (held, `z3b/t/`): `e4_a02_clear_other` (section 9).
- A corpus program `tests/programs/2NN_vec_slot.wf` with `//~ W0301` and its IR text.

Tests:

- `analysis_units` `r0z3b::`: the regions of a02 name two closures and the slot; one
  region with no `also` for `s01`; no region for each refusal; V22; the facts of
  `a02_ok` have no error, and with the filter off (a test switch) they have the W0301 of
  `f1` (the cause, as a mutation).
- `copy_env::a_capture_cell_that_can_change_or_an_unknown_closure_gets_no_copy` loses
  `a02` (stage Z6C changes the same list for `a03`).
- `weft-ir` `print.rs` (the slot of a region). `weft-interp` `copies.rs` (each probe of
  `fixes/r0z3b` with and without the copies, the same output), `fact_oracle.rs` (the
  probes pass; `wrong_closure_in_copies` fails on `a02_ok`).
- Gates: tier 1, fact oracle, sigdiff, tier 2 alone; the census of both tiers; `ev.sh`
  and `fo.sh` on each row that changes.

## 8. Files, order, dependencies

- `crates/weft-sema/src/factgen/instantiate.rs`: `One::Elem`, `Walk::slot`, `slot_ways`,
  `walk_slot`, `closure_copy`, `plan_run`, `slot_join_ok`, `clause_runs_only`, the second
  sweep, `finish_inst`, `copy_code` (the slot of the region).
- `crates/weft-sema/src/factgen/handlers.rs`: `project` (the slot filter).
- `crates/weft-ir/src/decl.rs` (`CopyRegion::slot`), `print.rs`, `verify.rs` (V22).
- Tests: `crates/weft-sema/tests/analysis_units.rs`, `crates/weft-interp/tests/copies.rs`,
  `fact_oracle.rs`, `crates/weft-ir` tests.
- `tests/gate/probes/fixes/r0z3b/`, `tests/programs/`, `tests/gate/ledger.toml`
  (`R0z3-HEAP-SLOT` goes; `R0z3b-STAYS`; a `sig` entry), the manifest, baseline and oracle
  files of tier 1.
- `docs/ir.md` 6.1, `docs/plan/core-ir.md`, `docs/plan/r0z-census.md`,
  `docs/plan/handoff.md`.

No dependency on another stage or on an open issue. Shared files: `instantiate.rs` with
Z6C (`walk_set`), Z4C (`kont_region_with`) and Q01; the test
`copy_env::a_capture_cell...` with Z6C. These are text merges.

### What `fd2_v3_vec_of_closures` (Z4C) needs from this stage

`fd2_v3`: `v.push(|x| resume(x)); let b = choose(); let k = v[0]; if b { 0 } else { k(10) }`
in a clause of a `multi` handler; reason today `KONT_CAPTURED`.

- It needs M1 only: `Inst::walk_slot` with one push (one closure, no `also`). Z4C calls
  it in `kont_region_with` when `walk_from` gives nothing. Its result has the form that
  the kont region needs: `Source::Made`, the maker is the body of the run (R-MAKER
  holds), not `jumped`, and the region reads each capture through `e` (a kont region
  does that already). `fd2_v3` passes S1, R-SLOT-LOOP and R-SLOT-ORDER.
- This stage does not call `walk_slot` in the kont mode, so no kont program changes
  before Z4C. R-SLOT-MULTI, R-SLOT-OWNER, R-SLOT-JOIN and the slot filter are rules of
  the C2 path (`closure_copy`); Z4C does not need them and must not take them (`fd2_v3`
  has `multi` operations and a clause body).
- What Z4C must decide itself: (1) the checks of the kont mode that read each use of the
  value (`kont_region_ok`, `nested_uses`, `sole_runs` with `kont`) must take the slot
  steps (`&v` and the push, `Bounds`, the element copy); (2) the analysis of a push of a
  closure with a `Kont` capture (`check_kont_escape`, the weak guard at the call of
  `Vec.push`); (3) the `multi` re-entry: the fix of issue #94 must map the capture cells
  and the continuation record of a closure value in the BUFFER of a `Vec` of a copied
  frame, not only in a local (in `fd2_v3` the perform `choose()` is between the push and
  the read, so each run of the rest reads `v[0]` of a copied frame); (4) R-SLOT-LOOP is
  needed there too (one instance).
- Order: Z3b, then I94, then Z4C.

## 9. Points for the user

1. The `Vec` rule on a `Vec` of closures of a callee (`e4_a02_clear_other`). With the
   stage, a clean program whose `Vec` holds a closure with a stale reference, and that
   uses the `Vec` or an element after that, is W0301. Main accepts it through the
   fallback; the `ir` pipeline of main rejects the same form with no handler in scope
   (`e3_vec_mk`, `e6`), and both pipelines reject it for a `Vec` of references. I take it
   as a correct rejection (clean only for a run-time value, the index), not as a blocker.
   No refusal can keep such a program in the fallback without the refusal of the target
   rows. If the user wants no such row, part b cannot ship, and rows 47 and 48 stay.
2. The slot filter reads only slot regions. A general form (each node that runs a
   clause; each local of the frame that has no value at the node) removes false errors of
   programs in scope on main (`cj_late_make_ok`, `j3`); it changes main's verdicts and
   needs the tier-2 gate. Not in this stage unless the user asks (issue #79).
3. No new language rule and no new W code.

## 10. Size and risks

Size M (about 300 lines in `instantiate.rs`, 40 in `handlers.rs`, the IR field, the
probes and the tests).

Risks:

- The full facts of a02 are not measured (no build in this phase). The evidence: the
  build of Z3 before fix 2 got the copies and one false W0301; the regions with `also`
  and two runs had full facts then (`a3`, `a5` were `fixed` in the first gates of Z3);
  the form with two locals is in scope on main today. A hidden second reason is possible
  (`REST_NOT_FOUND`: the copies of Z3 part f cover it).
- The slot filter must name each variable of the other region that the join brings (the
  value local for sure; the environment local or a local of the copy if the facts show
  one). The test with the filter off shows the exact rows.
- The identity of `Vec.new` and `Vec.push`: the IR declaration has the name and no mark
  of the prelude. The check uses the name, no body, no intrinsic, the parameter types and
  the type of `v` (only the prelude `Vec` has an unstable `Index` step). A test must show
  that a user extern function does not match.
- New `open` rows: each bad twin of a refusal probe is an old miss with the fallback
  (one open-old entry). `e4` must not go into a tier.
- The reviewers will look for a clean program that the join rejects: the forms that I
  know are refused (R-SLOT-JOIN, R-SLOT-ORDER) or are the `Vec` rule (point 1).

## 11. Rows

- Close: 47 (`a02_vec_same_id_bad`: `open` to `fixed`, W0301 in scope) and 48
  (`a02_vec_same_id_ok`: in scope, no error). The ledger entry `R0z3-HEAP-SLOT` goes.
- Stay: none of this stage. `fixes/r0z6/t13_vec` (two origins in a `Vec`) keeps its
  refusal: a dispatch over the leaves of a slot (`walk_set`) is a later step. Row 87
  (`fd2_v3`) is of Z4C.
