# Z6C design: a write through a reference into a local of the way

Stage: R0z, Z6 Part C. Rows (tier 1): 72 `fixes/r0kb2/a03_put_fns_bad.wf`, 73
`fixes/r0kb2/a03_put_fns_ok.wf`. Base: main 565a57e, `weft-work/main/bin/weft-main`.
Scratch: `weft-work/z6c/` (`t/` first tests, `p/` probe drafts, `ev-main.tsv` the rows of
`ev.sh` with main, `found/` an old false positive of main).

This is a design only. No file of the repo changed. No cargo ran.

## 1. The real cause

`check --reasons` (main), both rows:

```
note: --reasons: `outer`: ... group C: a function value that an operation gives to a handler (stage F14)
note: --reasons: with the copies of the callees: `outer`: ... (stage F14)      [the same reason, OP_KEPT]
```

One reason only, in both views. The census cause is correct, but it is not the whole
picture. The IR with the copies (`WEFT_INST_PRINT=1`) shows what happens:

```
body b5: handled h0 (the handled body of H in `outer`)
  bb0:  _2 = call mk_box()                  // `b`: the first value of b.f is closure c0 of mk_box
  bb1:  _4 = &_2                            // the borrow of the local of the way
        _5 = closure c1(copy _1)            // || run(noop), with the capability of H
        Goto(bb12)                          // the call of put_fns HAS a copy already
  bb12: _11 = move _4 ; _12 = move _5       // the parameters of the copy (Z3 part g, `weak_arg`)
  bb13: _13 = copy _12
        (*_11).0 = move _13                 // the write through the reference
body b8: handled h1
  bb0:  _2 = copy _3.0                      // c = b.f   (_3 is Upvar(_2 of b5))
        _0 = call (copy _2)()               // the run: no copy region, no dispatch
```

- The call of `put_fns` gets a call-site copy today (`Inst::weak_arg`, Z3 part g). So the
  write is a statement of the site: `(*_11).0 = move _13`, where `_11 = move _4` and
  `_4 = &_2`.
- The run gets no copy: `walk_from` stops at `b` (`call_value_of` and `single_value`
  refuse the borrow `_4 = &_2`), `walk_multi` and `walk_set` refuse the write of `c`
  (`c = copy b.f` is not a copy of a whole local: `cell_writes_of`).
- With no copy region, closure c1 is not `sole`, and a closure that gives a function value
  to an operation through a captured capability keeps OP_KEPT. Evidence: `t/k1_never_run.wf`
  (such a closure that no code runs) keeps the fallback with the same reason.
- The same program with no write (`t/v4_nowrite_{bad,ok}.wf`: `let b = Bx { f: || run(noop) }`)
  is in scope with the copies on main ("with the copies of the callees: no reason"; the bad
  twin W0301). So the handlers, the region in the inner handled body and `sole` all work.
  The only gap is the walk.
- A direct write with no reference (`t/v1_direct_*.wf`: `b.f = || run(noop)`) has "no
  copy" too. It is a different form (a strong update, see 2.6).

What the analysis does with the write (measured on main, programs in scope):

- `t/q1_inline_ref_write.wf`: `let p = &b; p.f = || v.clear(); let c = b.f; c(); print(r)`
  gives W0301. The value of `b.f` holds the closure of the write through the reference.
- `t/q2_inline_ref_write_first.wf`: the first value clears `v`, the write through `p` gives
  a harmless closure: W0301 again. So a write through a reference is a WEAK update
  (`transfer::assign`: a place with a `Deref` has no move path, `st.add`). The value at the
  run is {first value, written value}.
- `t/q3_direct_write_first.wf`: the same with `b.f = ...`: no error. A direct write is a
  STRONG update (`st.write` on the move path).
- The old pipeline joins all the values of the field too: `t/w1_first_clears_ok.wf` and
  `t/w2_first_clears_direct_ok.wf` (the first value is bad and is always replaced) are
  rejected by the old pipeline (W0301, no fault).

So at the run of `a03` the value in the state is {`Made(c0)`, `Closure(c1)`}. One closure
is not enough: the run needs a dispatch (Z6) over the two values. A region with one value
(c1) would need a proof that the write through the reference always kills c0, and the
analysis has no such proof (it would be a new must-alias claim with no second check).

## 2. The design

### 2.1 In one paragraph

`Inst::walk_set` (the value set of Z6) gets one new step: a write of the cell of the run
`c = copy l.path` (a field path of a local) gives the value set of the PART CELL
`(l, path)`. The part cell takes its leaves from the whole writes of `l`, from the direct
writes of `l.path`, and from the writes through a reference whose one value is `&l`. The
run then gets the dispatch of Z6 with no change of its form: a plain arm for the closure
that needs no copy (c0 of `mk_box`), and a copy arm for c1. No kill is claimed for a part
cell: the analysis must find each arm live, else `DISPATCH_MISS` (the program keeps its
fallback). `sole_runs` learns the new steps of the way. Nothing changes in the IR, the
analysis, the interpreter, the fact oracle or the verifier.

### 2.2 The part cell (`Inst::part_set`, new, in `factgen/instantiate.rs`)

Input: the run `(b, run)`, a body `x`, a place `l.path` that a write of a cell of the
walk copies. Output: the leaves (as `Leaf`), the bodies, the chain; or `None`.

Conditions (each one is a named refusal; a refusal gives `None`, so no dispatch, so the
program keeps what it has today):

- R-PC-PATH. The write is `Use(Copy(l.path))` (not a `move`), `path` is not empty and
  each step is `Proj::Field`. No variant, no `Deref`, no index. The type of the place is a
  function type.
- R-PC-OWNER. `l`, through upvar locals (`has_upvars`), is a `User` or `Temp` local of a
  body `o` (the owner). A parameter refuses (its first value is a value of a caller).
- R-PC-WHOLE. Each whole write of the local in `o`:
  - a statement `l = Aggregate(Struct | Tuple, ops)`: the operand at `path`
    (`agg_operand`, the rest of the path must be empty) is a whole `move` or `copy` of a
    local with an exact way to a closure that the program makes (`walk_from`,
    `Source::Made`); or
  - the destination of ONE KIND of terminator: a call of a function item, whole, not
    generic, not recursive, with `ret_closure(f, path) = c` (a "call leaf",
    `Source::Call`). See R-PC-CALLARM.
  - Each other whole write (a copy of another struct, a call of a function value, a
    perform, a `resume`, a `handle`) refuses.
- R-PC-PART. A direct write `l.q = v` in `o`: `q == path` is a leaf (`v` is a whole `move`
  or `copy` of a local with an exact way, as above); `q` and `path` differ at a `Field`
  step with two indexes: not a write of the cell; each other `q` (a prefix, a `Deref`
  step) refuses.
- R-PC-REF. A borrow `t = &l.q` in `o`: `q` field-disjoint from `path`: not a use;
  `q` empty: `t` is a reference local of the cell; each other `q` refuses. The set R of
  the reference locals is closed under a whole `move` or `copy` into a `User` or `Temp`
  local. Each local of R has exactly one write (that statement). Each other use of a
  local `r` of R is `Live(r)`, `Dead(r)`, or the base of the target of an assignment
  `(*r).q = v`, with the rule of R-PC-PART for `q`. Any other use refuses: an argument of
  a call that has no copy, an operand of an aggregate or of a closure, an argument of a
  perform or a `resume`, a read `copy (*r).q`, a borrow or a reborrow of `r`, a
  destination. No body inside `o` names a local of R (no upvar local of it).
- R-PC-NESTED. No body inside `o` writes, moves or borrows the local or a part of it
  (`body_writes_but` with `cell_of`, as `nested_writes_but`). A body inside can read it
  (the read of the run in `a03` is in the inner handled body).
- R-PC-MOVE. No statement or terminator of `o` moves the local or a part of it; no
  `Drop`, `Uninit`, `Consume` of it; no `Iter(Elems)` of it.
- R-PC-TRIGGER (the narrow trigger). At least one leaf is a write through a reference.
  Without it the old refusal stays (`t12_field`, `t13_vec`, a struct with two aggregate
  values): the probes and the tests of Z6 for these forms do not change.
- R-PC-DEPTH. A part cell is one level of the four levels of `walk_set`.

The leaf of a write through a reference is the way of its value: in `a03`,
`walk_from(b5, _13, except = the write)` gives `_13 <- _12 <- _5 <- closure c1`
(`Source::Made` in b5). The chain of the part cell holds `Link::Local` for the local and
each upvar local of it, a new `Link::Ref(body, local)` for each local of R, and a new
`Link::Other(body, block)` for the terminator of each call leaf (2.4).

Hook in `walk_set`: `cell_writes_of` accepts `Use(Copy(t))` with a field path as a write
of the top cell, and the leaf loop calls `part_set` for it (in place of `walk_from`). The
leaves keep `write` = the write of the top cell, as the sub-sets of Z6 do. `walk_multi`
does not change.

### 2.3 The dispatch (`Inst::dispatch_plan`)

- R-PC-CALLARM. A group whose leaves are call leaves has only call leaves of one
  closure, and it is a PLAIN arm: the code of the closure (its body and the bodies inside
  it) uses no handler (no perform through the row or a capability, no task terminator, no
  call of a function value, no call of a function item with a row or an unknown row:
  `closure_uses` is empty) and its `once` flag is the `move` of the run. No copy arm from a
  call leaf. Reason: the form `h1` of the review of Z6 (one
  closure id from two calls under two handler environments). A closure that uses no
  handler runs the same under each environment. `plan_run` is not called for it.
- R-PC-NEED. If a leaf comes from a part cell, one copy arm at least holds a closure that
  performs an operation with a function value or a reference through a captured capability
  (the test of `weak_arg` on the closure body). This gives the invariant of 3.3: no program
  that is in scope on main gets a new dispatch.
- `killable` is computed on the writes of the top cell, as today. All the leaves of a part
  cell share one top write, so no arm of them is killable by a write of the part cell. If
  the analysis finds such an arm dead (a direct strong write after the first value, a put
  after the read), `dispatch_checks` notes `DISPATCH_MISS`: the fallback stays.
- Each other rule of Z6 applies with no change: two to four groups, R-ROW, R-JOIN
  (`arm_join_refused`), R-LOOP, no dispatch in a copy region or a closure body, the extent
  and agreement rules of each copy arm, the bounds, `DISPATCH_ROW`, `DISPATCH_MISS`.
- `dispatch_plan` reads the closure of a leaf with a helper (it matches `Source::Made`
  only today, three places).

For `a03` (both twins): groups [c0: call leaf, plain arm] and [c1: `Source::Made` in b5,
copy arm]. The way of c1: bodies [b8, b5], all inside the handled body of H (extent rule
holds). `arm_join_refused`: the only other value call under H is `g()` in the clause of
the inner handler (bad twin); no node can run that clause
(`clause_param_runs_nowhere`, with the fix of 2.5), so it does not count.

### 2.4 `sole_runs`

c1 must be `sole` (else its body can run at an unknown node and the program keeps a
pending reason, as `e04b` before Z3 part c). Three new rules, all keyed by the new links,
so no chain of main changes its result:

- `Link::Ref(b, t)`: `t` is a reference name. A statement that names `t` is accepted only
  in these forms: `Live`, `Dead`; `t = &l` with `l` a whole local of the way; `t = move t2`
  or `t = copy t2` with `t2` a reference name; `(*t).fields = move x` or `copy x` where `x`
  is a whole local of the way (a step) or names no local of the way. Each other statement
  or terminator that names `t` (any projection), and each upvar local of `t`, gives "not
  sole". The accepted forms prove that `t` points only at a whole local of the way, so the
  write puts the value into a local of the way.
- `Link::Other(b, k)`: the terminator of block `k` is a call of a function item whose
  destination is a whole local of the way and that names no other name of the way. It is
  a write, not a read. The link is only in the chains of the groups of `Source::Made`
  closures (the call gives back a closure of another origin). The chain of a
  `Source::Call` region of main has no such link, so such a region is never `sole`, as
  today (this is the guard against a second call of the maker elsewhere).
- A borrow `&l` of a local of the way that is not a `Link::Ref` step, a read of `l` whole
  (a copy of the struct), and a read of `l.path` that is not a step stay "not sole" by the
  rules of main.

### 2.5 `clause_param_runs_nowhere`

It drops a `Source::Call` leaf of `walk_set` today (dead code on main: `walk_set` never
gives one). With call leaves that would be a hole (a closure of a callee that performs
through its row can run the clause). Fix: a call leaf goes through `performs` as a made
closure does. `arm_join_refused` keeps its rule N3 (a call leaf at ANOTHER run refuses the
dispatch).

### 2.6 What is not built (each keeps the fallback, by a refusal above)

- A direct second write with no reference (`b.f = k`, `t/v1_direct`): R-PC-TRIGGER. With
  the trigger off it would end in `DISPATCH_MISS` anyway (a strong update kills the first
  value, and no kill is claimed for a part cell). A kill rule for part cells is a later,
  separate step.
- One group (the same closure by an aggregate and by a put): the rule "two groups" of Z6.
- A reference that goes into a call with no copy, a struct, a closure, a perform; a read
  through the reference in the callee (`swap_run`); a borrow in a scope body, a handled
  body, a clause or a task; a parameter of the owner; a variant on the path; a `Vec`, a
  `Box`, an `Rc` (Z3 part b).

### 2.7 What changes where

| Part | Change |
| --- | --- |
| IR (`weft-ir`) | none (the `Dispatch` record, `ClosureIs`, V20 are those of Z6) |
| Analysis | none (`dispatch_known`, `dispatch_cut` take `Made(c)` already) |
| Fact generator | `factgen/instantiate.rs` only: `part_set` (new), `walk_set`, `cell_writes_of`, `dispatch_plan`, `sole_runs`, `clause_param_runs_nowhere`, `Link::Ref`, `Link::Other` |
| Interpreter, fact oracle | none (no oracle cache run) |
| Verifier | none |
| Rules, spec, proofs | none (ADR 0002 does not apply: no rule, no relation) |

## 3. Soundness

### 3.1 The dispatch

The facts of a dispatch are sound if (a) the value at the test is always a closure of the
static set, and (b) each copy arm obeys the rules of R0k-b1' to Z6. (b) is the code of
main. For (a) there are two independent checks, as in Z6:

1. The static set is complete by construction. The set is not path-sensitive: it is each
   value that any enumerated write can put into the part cell. A write can reach the
   storage of `l.path` only (i) by a place of `l` in `o` (whole or part: enumerated or
   refused), (ii) by a place of `l` in a body inside `o` through an upvar local or a
   capture (`cell_of`: refused), (iii) through a reference. A reference to `l` starts at a
   borrow statement of `l` (in `o`: tracked; in a body inside: refused; a `ByRef` capture is
   a borrow statement whose reference goes into a closure aggregate: refused). A tracked
   reference never leaves the locals of R, so each write through it is a statement of `o`
   with a local of R as its base. Later copies add no write: a closure body that writes
   `l` is a body inside `o` already, and a callee that writes through a parameter got the
   reference as an argument (refused).
2. The analysis checks the set again: `dispatch_known` at the first test notes
   `DISPATCH_MISS` for a value that is not a closure of the set, and a dead arm that is not
   killable is `DISPATCH_MISS` too. So a wrong static set cannot give wrong facts unless
   the analysis is wrong in the same way; the facts of main trust the analysis already.

No order of the writes is used. So two runs, loops, a `multi` re-entry that puts back an
old frame, a perform between the write and the run cannot make the set wrong: an old value
is the value of an enumerated write.

### 3.2 `sole`

The new trust of this stage is in `sole_runs`: if c1 were `sole` and other code ran it,
the facts would miss a run. The rules of 2.4 keep the set of the locals of the way closed:
a value of the way moves only into a local of the way (a whole step, a part read into a
local of the way, a write through a reference that provably points at a local of the way).
Each other read of a name of the way, of a function-typed part of it, or of a reference
name is "not sole". The check runs on the final program, over each body, so it does not
depend on what `part_set` saw.

### 3.3 No program in scope on main changes

- `instantiate` runs only if the first facts have OP_KEPT or GIVES_BACK, or only
  REST_NOT_FOUND (`factgen::components_built`, `rest_view`). A program with no such reason
  never sees the change.
- A program that is in scope with the copies has each closure that gives a function value
  or a reference to an operation through a captured capability covered by `sole` regions
  (else OP_KEPT stays: `t/k1_never_run.wf`). So no call of a value that can be such a
  closure is left in it. R-PC-NEED asks for such a closure in a copy arm. So a new dispatch
  of this stage is only in a program that keeps the fallback on main.
- Stronger: on main a closure whose value goes through a write `(*r).f = move x` is never
  `sole` (`sole_runs` takes that statement as a use of `x`), so each program of the new
  form keeps the fallback on main.
- `arm_join_refused` and `clause_param_runs_nowhere` call `walk_set` for the other runs.
  A new set there can only take a refusal away in a program that has the new form, so it
  is a fallback program too.
- The new rules of `sole_runs` need the new links, which only `part_set` makes. The mode of
  the kont copies makes no dispatch and no such link.

### 3.4 Lost diagnostics and false positives

- A program that comes into scope had the verdict of the old pipeline. The old pipeline
  joins all the values of a field (`w1`, `w2`), as the weak update does. So a program that
  the old pipeline accepts and that the dispatch rejects because the first value is "live"
  is not expected; `ev.sh` on the probes of the stage must show it (a new FP-IR from
  `nofault` is a blocker).
- The clause-join class (issue #79) is refused as in Z6 (R-JOIN, R-LOOP,
  `one_clause_node`).
- W0313 (a capability closure that leaves its handler): the borrow of a local outside the
  handled body is in a body inside the owner (R-PC-NESTED), and a closure made under an
  inner handler fails the extent rule. Both keep today's result (`t/h02_escapes_handler.wf`:
  W0313 on main, in scope with the copies; not touched).

### 3.5 Adversarial variants

"full" = full facts in scope; "refusal" = no dispatch or a pending reason, the program
keeps the fallback; the column "main" is the verdict of `ev.sh` with main
(`ev-main.tsv`; FB = fallback).

| # | Variant | Result | Why it is sound | main today |
| --- | --- | --- | --- | --- |
| 1 | a put under a condition (`c01`) | full, both arms live | the set is not path-sensitive | FB; bad W0301 fault, ok clean |
| 2 | two puts, two closures (`c02`) | full, three arms | each put is a leaf; one node for the clause (the arms of one dispatch) | FB; same |
| 3 | `let p = &b; put_fns(p, k)` (`c03`) | full | R is closed under `copy` | FB; same |
| 4 | a put through two callees (`c04`) | full if both calls have a copy (`weak_arg` gives both) | the reference moves through locals of R only | FB; same |
| 5 | the first value by an aggregate (`c06`) | full | an aggregate operand with an exact way | FB; same |
| 6 | `let p = &b; p.f = k` in the source (`c07`) | full | the same statements with no callee | FB; same |
| 7 | the closure keeps a reference and the clause keeps `g` (`c05`) | full: W0301 at the late run | the rules of `e.k` of Z3 and Z6 | FB; bad W0301 fault, ok clean |
| 8 | two runs of `b.f` (`r01`) | refusal R-JOIN | another node runs the clause (N3: a call leaf at another run) | FB |
| 9 | a perform of `run` between the put and the run | refusal R-JOIN | a perform through the capability of H | FB |
| 10 | a `multi` operation: the run in its handled body, in a clause, or a closure that can perform it (`r06`) | refusal R-ROW, `DISPATCH_ROW` | Z6; the set stays complete under a frame copy | FB |
| 11 | the run in a loop (`r05`) | refusal R-LOOP | Z6 (issue #79) | FB |
| 12 | the put in a loop, the run after it | full | no order is used | - |
| 13 | the put in a scope body, a task, a clause, a handled body (`r04`) | refusal R-PC-NESTED | the borrow is in a body inside the owner | FB |
| 14 | a task that writes `b.f` | refusal R-PC-NESTED | a closure body inside the owner writes the cell | - |
| 15 | the callee reads or runs the old value through the reference (`r02`) | refusal R-PC-REF | a read through a reference local | FB |
| 16 | the reference in a struct, a `Vec`, a capture, a perform | refusal R-PC-REF | the reference leaves R | (my probe `r03` has W0605) |
| 17 | `Rc<Bx>`, `Box<Bx>`, `Vec<Bx>` | refusal R-PC-PATH | a `Deref` or an index on the path (Z3 part b) | - |
| 18 | a recursive owner | full; each activation has its own `b` and R never leaves the frame | the check is static for each activation | - |
| 19 | a recursive `put` callee | refusal: no copy of the callee, so the reference goes into a call | `can_copy` | - |
| 20 | a copy of the struct that code runs later (`r15`) | refusal: the second run has no set (R-JOIN), and c1 is not `sole` | a read of the whole local | FB |
| 21 | the value given to a caller, an operation, a field (code of a caller runs it again) | refusal: not `sole` | 3.2 | - |
| 22 | a direct write, then a put (`r07`); a put after the read (`r12`) | refusal `DISPATCH_MISS` | an arm that the analysis finds dead and no kill is claimed | FB |
| 23 | the first value of the callee performs through its row (`r09`) | refusal R-PC-CALLARM | the form `h1` (two environments, one id) | FB |
| 24 | the owner gets the struct as a parameter (`r08`) | refusal R-PC-OWNER | the first value is a value of a caller | FB (W0313) |
| 25 | abort or unwind in the clause of H | full | the region of the copy arm has the cleanup path of Z3 d; no write on it | - |
| 26 | the run in the block of `sim.run` or `with_timeout` | refusal: a dispatch in a closure body (Z6) | - | - |
| 27 | `sim.clock.advance`, the late time-out class | not specific to this stage (issue #78) | - | - |
| 28 | the value leaves the handler (`h02`) | W0313 as main | R-PC-NESTED, then the rule D2 of main | W0313 (in scope with the copies) |
| 29 | a first value that is bad and always replaced (`w1`) | rejected in scope (the plain arm is live) | the weak update; the old pipeline rejects it too | fb-reject |
| 30 | a closure with a plain operation (`t/n1_plain_op`) | no change: the call of `put_fns` has no copy; the summary path of main | 3.3 | in scope, correct |

## 4. Probes to write first (`tests/gate/probes/fixes/r0z6c/`)

Drafts are in `weft-work/z6c/p/` (all checked with main: `ev-main.tsv`). Each has a bad
twin (W0301 of the old pipeline, a fault) and a clean twin, but where noted.

In scope after the stage (bad: W0301 in scope; ok: no error):

- `c01_cond_put_{bad,ok}`, `c02_two_puts_{bad,ok}`, `c03_local_ref_{bad,ok}`,
  `c04_two_levels_{bad,ok}`, `c05_kept_{bad,ok}`, `c06_agg_first_{bad,ok}`,
  `c07_inline_ref_{bad,ok}`, and a new `c09_run_in_site_{bad,ok}` (the run in the handled
  body of H itself, no inner handler), `c10_plain_arm_runs_{bad,ok}` (a put under a
  condition that is false at run time: the plain arm runs under the fact oracle).

Refusal probes (they keep the fallback):

- `r01_two_runs`, `r02_reads_old`, `r04_scope_put`, `r05_loop_run`, `r06_multi`,
  `r07_direct_then_put`, `r09_first_performs`, `r12_put_after_read`, `r15_struct_copy`,
  `r16_direct_only` (`t/v1_direct`), `r17_one_closure`. Drafts `r06`, `r08`, `r12` have a
  clean twin that the old pipeline rejects (W0503, W0313): the builder writes them again
  with a clean twin that is clean.

The rows: `a03_put_fns_{bad,ok}` change their comments (the hash changes: manifest, oracle
caches, baseline rows of the two files).

## 5. Tests

- `analysis_units` `r0z6c::`: the dispatch of `a03` (two arms, one plain with the closure
  of `mk_box`, one region that is `sole`), full facts; each refusal by name; `sole` is
  false with a second borrow or a read through the reference (by hand); a call leaf in
  `clause_param_runs_nowhere`.
- `copy_env::a_capture_cell_that_can_change_or_an_unknown_closure_gets_no_copy`: `a03`
  leaves its list (its comment changes).
- `weft-interp` `copies.rs` and `fact_oracle.rs`: `fixes/r0z6c` (each probe runs with and
  without the copies with the same output; the fact oracle passes; the mutation
  `wrong_arm_in_dispatch` fails on one probe of the stage).
- The Z6 tests `r0z6::a_dispatch_is_refused_for_the_forms_that_the_walk_does_not_take`
  (`t12`, `t13`) must pass with no change (R-PC-TRIGGER).

## 6. Build order (TDD)

1. Probes, then the unit test of the dispatch of `a03` (fails).
2. `part_set`, the hook in `walk_set` and `cell_writes_of`, `dispatch_plan` (call leaf).
   Check with `WEFT_INST_PRINT=1 WEFT_INST_DEBUG=1`: a dispatch in b8 of `a03`.
3. `sole_runs` (`Link::Ref`, `Link::Other`), `clause_param_runs_nowhere`.
4. `check --reasons` on the rows. If a reason is left, find it before any other change
   (first candidates: `DISPATCH_MISS` if the value at the test is not {`Made(c0)`,
   `Closure(c1)`}; c1 not `sole`).
5. ev (main against the stage), fo in 3 configurations on each file newly in scope, the
   tier-1 gates, the census of both tiers, the tier-2 gate alone.

## 7. Files

- `crates/weft-sema/src/factgen/instantiate.rs` (the only source file)
- `crates/weft-sema/tests/analysis_units.rs`
- `crates/weft-interp/tests/copies.rs`, `crates/weft-interp/tests/fact_oracle.rs`
- `tests/gate/probes/fixes/r0z6c/*.wf` (new), `tests/gate/probes/fixes/r0kb2/a03_put_fns_{bad,ok}.wf` (comments)
- `tests/gate/manifest-tier1.tsv`, `oracle-ir.tsv`, `oracle-ast.tsv`, `baseline-tier1.jsonl`, `ledger.toml` (a `sig` entry is possible)
- `docs/ir.md` (6.1, a part "As built (plan stage R0z Z6 Part C)"), `docs/plan/core-ir.md`,
  `docs/plan/r0z-census.md`, `docs/plan/handoff.md`

## 8. Dependencies

- Z3b (rows 47, 48) edits the same functions (`walk_set`, `cell_writes_of`, `sole_runs`,
  maybe `Link`): a text conflict, no logic dependency. Put the two in order.
- Each stage edits the gate files and the plan documents: merge in order.
- No dependency on #94, #95, #96, #97. Issue #79 stays the reason of R-JOIN and R-LOOP.

## 9. Size, risks, decisions

Size: M (about 350 lines in one source file, about 25 probes, tests, documents). No IR or
interpreter change, so no oracle cache run.

Risks:

1. The design is from the code and from runs of main, not from a build. The first check of
   the build is step 4 of section 6. A second reason behind OP_KEPT is possible; the
   nearest forms in scope (`v4_nowrite`, `t16_two_instances`) say that the rest works.
2. `sole_runs` is the one place with new trust (3.2).
3. A plain arm with a `Made` closure is new for a dispatch (calls of `Made` closures are
   common; `dispatch_cut` knows `Made`).
4. A clean program that comes into scope and gets an error from a live first value: not
   expected (3.4); ev decides.

Decisions of the user: none. No new language rule, no new code, no change of a rule.

## 10. Rows

- Expected to close: 72 (`a03_put_fns_bad`: W0301 in scope, as the old pipeline) and 73
  (`a03_put_fns_ok`: in scope, no error).
- No other census row is touched.

## 11. A finding outside the stage (main, older than this work)

`found/c08_callee_makes_ok.wf`: `fn put_default(b: &Bx) / mut(b), Run { b.f = || run(noop) }`
and a clean run of `b.f`. It is IN SCOPE on main (no reason), the old pipeline accepts it,
it does not fault, and the `ir` pipeline gives W0312 at the call `put_default(&b)` ("mutates
`b..` while another argument points into `b`"): an FP-IR of main. The bad twin is an
oldmiss (the old pipeline gives no error and the run faults; the `ir` pipeline gives W0301
in scope). Not caused by this stage and not changed by it (the program never runs
`instantiate`). It is a precision gap for #79 or #91.
