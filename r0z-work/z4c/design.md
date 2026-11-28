# R0z Z4 Part C: design, version 2 (rows 86, 87)

Version 1 is `design-v1.md`. This version has the changes of the design review
(`design-review.json`, two reviews, both GO-WITH-CHANGES) and the decisions of the
coordinator. It is a design: no file of the repository changed, no cargo ran.

Stage dir `/home/user/weft-work/z4c/`: `p/` (probe drafts with a closure), `d/` (direct
twins), `review/` (the programs of the reviewers), `gen/` (the gate matrix: `mk.py`,
`run.sh`, `d/res.tsv`, `k/res.tsv`). Binary of main: `main/bin/weft-main` (565a57e).

## 0. What changed against version 1

1. `Inst::a5_nest` is out. It missed a second A5 class. The static rule R-A5' (section 3.2)
   is in its place, in one function and one test, so that a later stage (O95, the fix of
   issue #95 in the oracle) removes it with one small change. R-ROW-REST is a part of R-A5'.
2. Each program-wide predicate (R-A5', `single_live`, "the program has a `multi`
   operation", the late-timeout predicates) reads the SOURCE program (`Inst::orig`), one
   time, before the first sweep. `single_live` is a chain rule; a call from a test body
   gives false; a function with no call gives false.
3. The claim about `a13` and the followed run is out. Section 5 says what A4 covers, what
   it does not cover, and which evidence is in place of it.
4. The five cross-copy twins (xa to xe) are probes. Their W0301 must stay at the line of
   main.
5. R-ROW-ONCE is a rule: the new class has no region of a `once` continuation.
6. The stage is two stages. Z4C-a closes row 86 after I94. Z4C-b closes row 87 after I94
   and Z3b, against the Z3b design that now exists (`z3b/design.md`).
7. The new rules apply only to the class that the gates of main refuse (the gates of main
   stay in the code as the test of the class). So each region of main stays.
8. The wrong claims are corrected (section 10). Size: M for each of the two stages.
9. Section 4 is written against Z3b as it builds after its review
   (`z3b/design-review.json`): `slot_ways` and `walk_slot` have no rule of the C2 path, and
   the kont mode takes no M3 (R-SLOT-JOIN) and no M4 (the slot filter).

## 1. The rows and the real cause

Row 86 `fd2_v2_closure_resume.wf` and row 87 `fd2_v3_vec_of_closures.wf` (tier 1, the same
files in tier 2). `check --reasons` gives, for each:

```
note: --facts=ir: the old pipeline checks the program: ... group D: a `resume` of a captured continuation (stage F16)
note: --reasons: pending: ... group D: a `resume` of a captured continuation (stage F16)
```

The first note is the test of the fallback. The line `--reasons: pending` alone is not: a
program with only that line is in scope through the copies (`review/v05s`, `v15s`,
`o1_once_rest_multi`, `x1k`). Both rows have the first note.

The only reason is `KONT_CAPTURED`, so the mode of R0k-c1 runs (`instantiate_kont`), and
`Inst::kont_region_with` (`crates/weft-sema/src/factgen/instantiate.rs` 3660 to 3762) gives
no region. The gates that refuse, in the order of the code:

| Gate of main | fd2_v2 | fd2_v3 | Line |
| --- | --- | --- | --- |
| R-WAY: `_7 = copy _2[_8]` is no step of `walk_from` | no | yes | 1978 |
| R-A5: a `multi` continuation and another handler | yes | yes | 3720 |
| R-ROW-K: another handler has a `multi` operation | yes | yes | 3723 |
| R-SITE: `Pick` has a `multi` operation, its `handle` is in `run`, not in `main` | yes | yes | 3731 |

The census names R-ROW-K and Z3 part b only. R-A5 and R-SITE are also causes.

Facts about main that the design rests on (measured, or read in the code):

- Issue #94. `copy_frames` gives a closure value new cells only for a cell that is in
  `map` (`heap.rs` 572). The capture cells of the IR engine are not in `map`. So a closure
  in a copied frame keeps the old cell and the old `Value::Cont`. The engines differ on
  `rev_r01`, `r02`, `r04`, `r05`, `r06`, `rev1_r03`; they agree on the rows and on `t02`.
- The check "fact oracle (kont region)" (`machine/effects.rs` 168) reads the frame list
  (`[.., Frame::Clause { cont }, Frame::Code]`), not `uid`. It runs in a copied frame. It
  fails on both rows without the fix of #94.
- Each `resume` of a `multi` continuation copies the frames (`effects.rs` 300 to 303), the
  first `resume` too, and each copied frame has `uid` 0 (1369). The fact oracle follows no
  copied frame. A frame that a copy starts (a call, a `handle`, a clause) is new and is
  followed.
- Issue #95, two classes. `FactOracle::clause_run` (`oracle/facts.rs` 2391) takes the
  handler from the first followed frame above the mark (`frames.iter().find(tracked)`).
  Class 1 (the text of the issue): the handled body of H is followed and waits at a
  `handle`, a `multi` clause of the same component waits at its `resume`, and a copy
  performs an operation of H: no followed frame has `performs_at` (`d/a1`). Class 2 (the
  reviews): the handled body of H is a copy, a new handled body of another handler M is
  above it, and code in the handled body of M performs an operation of H: the oracle checks
  M (`review/t4d`, `x4d`, `x5d`, `n5`, `n6`, `n7`, `n7d`, `x2`: in scope on main, A5
  fails). Class 2 needs no nest, and H can be the `multi` handler.
- Both classes have one static form: code in the handled extent of a handler M performs an
  operation of another handler. The gate matrix (`gen/`, 152 direct programs, all in scope
  on main, the fact oracle in the configurations (1,1) and (3,2)): the 36 programs that
  R-A5' accepts all pass; of the 116 that it refuses, 37 fail A5 (32 with `choose` before
  the `handle` and in the handled body, 5 with a handler around and an operation of it in
  the rest) and 79 pass. The 152 kont twins are all in the fallback on main.
- The copies of R0k-c1 (`Inst::kont_copy`) have no gate on main. `review/o1`, `x1k` and
  `n5c` are in scope on main through such a copy; `x1k` and `n5c` fail A5 today. This is
  old (#95). This stage does not change it.
- The facts of the direct forms. Each direct twin of the forms that R-A5' accepts is in
  scope on main (`d/d1`, `d2`, `d3`, `d7`, `dd_c01`, `dd_c02`; `review/xa_d`, `xb_d`, `xc_d`,
  `xd_d`): a bad twin gets W0301, a clean twin gets no error.

## 2. The model

A kont region of Z4 puts `Resume { kont: e.i }` in the clause body, where `e` is the view of
the closure value. It is a resume point of the clause if the cell `e.i` holds the
continuation of the activation that runs the region. On main this is true only if no frame
copy can hold the value: R-ROW-K, R-A5 and R-SITE keep each such program out. After I94 a
frame copy maps the frame, the capture cells of each closure value in it and the
continuation record together. Then the property holds in each copy, and the gates can open
by cause.

The class of this stage ("the new class"): a clause for which a gate of main (R-A5,
R-ROW-K or R-SITE, as the code of main computes them) refuses the region. For each other
clause the code of main decides, with no change.

## 3. Z4C-a: the gates (row 86)

No new language rule, no new W code, no relation, no IR record, no verifier rule.

### 3.1 The code form

`instantiate_mode` computes one value before the first sweep, from `orig`, `needs`, the
types and `binary`:

```
struct PartC { multi_any, closed: bool /* R-A5' */, live: BTreeSet<FnId> /* single_live */,
               clock: bool, unwind: bool }
```

`kont_region_with` keeps the three tests of main in one function `old_gates(h, multi)`. If
it gives "no refusal", the code goes on as main. If it gives a refusal, the new class:

```
if !self.binary                       -> None   // R-SITE (a library)
if h.index() >= orig.handlers.len()   -> None   // R-SITE-COPY: a handler of a callee copy
if !site_ok(orig, h) || !pc.live(f)   -> None   // R-SITE
if !multi                             -> None   // R-ROW-ONCE
if !pc.closed                         -> None   // R-A5'  (the one line that O95 removes)
if pc.clock || pc.unwind              -> None   // R-PC-CLOCK, R-PC-UNWIND
```

Then R-REC, R-AFTER and `plan_run` as main. `Inst::reentrant` reads `orig` in the new class.

### 3.2 R-A5' (the static rule of the review, option B)

`closed_extents(orig, needs, tys)`: true if, for each handler M of the source program, no
code in the handled extent of M can perform an operation of another handler. For M with
the handled body `hb`: X is the set of the effects of the other handlers. If the effect of
M is in X (two handlers of one effect), the result is false. Each terminator of a block
that is not a cleanup block, in `hb` and in each body inside it (`inner_bodies`: scope
bodies, closure bodies, handled bodies and clause bodies of handlers inside), must be:

- a jump, a branch, a return, `Assert`, `IterNext`, a `Resume`, a `Handle`;
- a perform through a capability whose handler is M (`clause::cap_handler`);
- a perform through the row of an effect that no handler of the program handles;
- a call of a function with a body: not in `Needs::unknown`; `Needs::row` of the callee has
  no effect of X; each extern function that it reaches through `Needs::calls` has a stated
  row with no effect of X; and if `Fail` is in X, the call is a refusal;
- a call of an extern function: no intrinsic; a stated row with no effect of X; if `Fail`
  is in X, an empty stated row.

A call of a function value, and a terminator that starts or ends a task or a scope, give
false. This is the form of `Inst::quiet_term` of Part B (R-INNER) with one difference that
the rows need: the row of a callee is the row that leaves the callee (`Needs::row` of the
direct callee), not the row of each function that the callee reaches. `quiet_term` as it
is would refuse row 86: the handled body of `Choice` calls `run`, and `run` reaches `body`,
whose row has `Pick`; but `run` handles `Pick`, and `Needs::row` of `run` is `Choice` only.

Rows 86 and 87: the handled body of `Pick` is `call body()` (row `Pick`); the handled body
of `Choice` is `call run()` (row `Choice`) and `Vec.push` (an empty row). Both closed. The
clause of `Pick` performs `choose`; a clause body is not in the handled extent of its own
handler, and it is in the extent of `Choice` through the row of `run`.

Why it is enough for both classes of #95. A failure needs a followed frame of a component
of a handled body of M as the first followed frame above the mark of H (class 2), or a
followed `multi` clause frame at its `resume` under which a copy performs an operation of H
(class 1). In both, code that runs in the handled body of some handler M other than H (or
in code that it calls) performs an operation of H. If the first followed frame is a frame
of a function body, `clause_run` makes no check. The gate matrix agrees (section 1).

R-A5' refuses each case (b) of version 1 (the rest of the handled body performs the
operation of another handler while the clause waits at the region): `rev_r02`, `rev_r04`,
`rev_r05`, `rev_r06`. They stay in the fallback until O95.

### 3.3 R-SITE (`site_ok`, `single_live`), on the source program

`site_ok(h)`: the site of `h` is the body of a function, or, for `main` only, a scope body
of `main` through scope bodies (the rule of main). A site in a scope body of another
function, in a handled body, a clause body or a closure body is a refusal. (A `Scope`
frame in a copied continuation is not measured; `review/s1k` keeps the fallback.)

`single_live(f)`, with a visited set (a cycle gives false):

- `f` is `main`, with no parameter, no call of it and no value of it (`once_site`); or
- `f` is not `reentrant`; no operand names `f` as a value; `f` has one call or more; and
  for EACH call of `f`: the chain from the body of the call up to a function body has only
  scope bodies and handled bodies (the body of the call can be the function body itself);
  the chain ends at the body of a function `g`; and `single_live(g)`. A chain that meets a
  clause body or a closure body, or that ends at a test body, gives false.

Then one activation of `f` is on a stack at a time. A frame copy is not a second live
activation: the frames that a perform took are in the record, and the copy runs with its
own mark, record and closure cells. The copies of the kont mode only repeat call paths of
the source program, so the source program is the right input.

### 3.4 R-ROW-ONCE, R-PC-CLOCK, R-PC-UNWIND

- R-ROW-ONCE: no region of a `once` continuation in the new class. On main no region of a
  `once` continuation was in a program with a `multi` operation of another handler. I94
  keeps a `CapHold::Moved` cell shared between the copies, so a `once` closure in a copied
  frame holds the old record; W0503 (from the facts without the copies) rejects each
  program that runs such a closure after the row (`review/o2` to `o5`, `w1` to `w8`).
  `review/w10` (the closure is dropped, not run, in each copy) is clean and keeps the
  fallback here; it is a probe of I94.
- R-PC-CLOCK, R-PC-UNWIND: the predicates of R-RT-CLOCK and R-RT-UNWIND of Z4b (an extern
  function `advance`; an `on abort` function that can wait). The late-timeout class (#78)
  is an old trace conformance gap that a new program in scope shows.

### 3.5 What changes in Z4C-a

- Fact generator: `factgen/instantiate.rs` only (`PartC`, `closed_extents`, `site_ok`,
  `single_live`, `old_gates`, the new branch of `kont_region_with`, `reentrant` on `orig`).
- IR, verifier, analysis, templates, interpreter: nothing. Fact oracle: no new hook.
- If I94 gives no test switch for its fix: one test switch in `weft-interp` (`RunOptions`,
  `machine/effects.rs`) for the mutation test of section 5.
- Docs: `docs/ir.md` 6.1 and 8.5, `docs/plan/core-ir.md`, `docs/plan/r0z-census.md`,
  `docs/plan/handoff.md`.

## 4. Z4C-b: the heap slot (row 87), against the Z3b design

The way of row 87: `_2 = call Vec.new()`, `_4 = closure c0(copy _1)`, `_5 = &_2`,
`call Vec.push(move _5, move _4)`, `perform choose`, `Bounds(_2, copy _8)`,
`_7 = copy _2[_8]`, `call (copy _7)(10)`.

Z3b does not change `walk_from`. It adds `Inst::slot_ways`, `Inst::walk_slot`,
`Walk::slot`, `CopyRegion::slot` and a verifier rule (V24 after its review). After its
review, the walk and the C2 rules are two parts:

- In `slot_ways` and `walk_slot` (the kont mode takes these): the form of the slot (S1),
  the identity of `Vec.new` and `Vec.push` by `Lang::Vec` of the type table, R-SLOT-LOOP,
  R-SLOT-ORDER (the block of each push dominates the block of each read; in one block, the
  push comes first), and the chain with no upvar local: each local from the callee to the
  element copy is a `User` or `Temp` local of the body of the run with one write over all
  bodies.
- Only on the C2 path (`closure_copy`; the kont mode does not take these): the weak form
  of the closure, R-SLOT-MULTI (the program declares a `multi` operation), R-SLOT-OWNER
  (a clause body or a closure body), M3 (R-SLOT-JOIN) and M4 (the slot filter of
  `handlers::project`).

Row 87 has a `multi` operation and a clause body, so it can get a region only through the
kont mode. Z4C-b changes more than version 1 said.

### 4.1 The mechanism

`kont_region_with`: if `walk_from` gives nothing, call `walk_slot((b, k), l, except)`. The
result must have: `Walk::slot == Some(v)`, `Source::Made` with the make in `b`, not
`jumped`, and an empty `also` (one closure id). Then the gates of section 3 (or of main),
then `plan_run` with the slot walk, with the rules of each kont region (a `copy` run, no
`once` closure, each capture through `e`) and with no rule of the C2 path. The region has
`kont = Some(i)` and `slot = Some(v)`. It is not a region of M3: it does not get the mark
(or the test `kont.is_none()`) that M4 reads, so the slot filter drops no row for it.

The rules of Z3b that the walk gives, value by value (each write of a slot, each path):

- S1b: one write of `v`, the destination of `Vec.new`. S1c: each borrow of `v` is the
  receiver of one `Vec.push(move t, x)` in the same block. S1d: each other mention is
  `Live`, `Dead`, `UnwindValue`, `Bounds` or `copy v[i]` into a whole local (no `clear`,
  `pop`, `len`, index write, move, iterator, `&v[i]`). S1e: no body inside names `v`.
  So the only writes of the buffer are the pushes.
- S1f: the value of each push has an exact way (`walk_from`) to a closure that `b` makes.
- R-SLOT-LOOP: `Vec.new`, each push and each make are on no cycle of `b`. So each one runs
  at most one time in one activation, and one instance of the closure id is in the slot.
- R-SLOT-ORDER: each push dominates each read of an element.
- The chain has no upvar local and no parameter, so the `Vec`, the element copy and the
  callee local are locals of the clause body `b` (this is R-MAKER for the way).

The rules of the kont mode on top (in place of M3 and M4, which the kont mode does not
take):

- R-KSLOT-ONE: `also` is empty (the kont mode has no second sweep, and `region_kont` reads
  one closure).
- R-KSLOT-CAPS: the closure has one capture, the `Kont` capture. So the region reads no
  capture value through `e` but the continuation, which `clause::region_kont` gives with no
  value of the analysis. A closure in a slot with a `ByRef` or `Kept` capture (`p/c11`)
  keeps the fallback in this stage.
- R-KSLOT-QUIET: the code of the closure (its body and the bodies inside) performs no
  operation with a function value or a reference in an argument or in the result
  (`risky_op`), calls no function value, and calls no function that can perform such an
  operation (`Needs::any`) or that is in `Needs::unknown`. M3 and M4 exist because the
  facts of a clause join the values of its parameters over its nodes (issue #79), and the
  join brings the locals of another region of the slot. With this rule no region of a slot
  gives such a value to a clause, so two regions of one slot (`let k0 = v[0]; let k1 =
  v[0]`) have no join, and no filter is necessary. Row 87 (`resume(x)` only) passes.
- R-MAKER as now: `decl.maker == b`, and `b` is the clause body (or a handled body of a
  record of Part B).

### 4.2 Why the kont mode does not need R-SLOT-MULTI and R-SLOT-OWNER

These are rules of the C2 path now. The kont mode needs its own argument for the two
things that they protect.

- R-SLOT-OWNER (a frame that code of a caller or a re-entry can run again). A clause frame
  is a new frame for each activation: its locals are new, `Vec.new` runs one time in it
  (R-SLOT-LOOP), and no other code gets the `Vec` (S1). A re-entry does not run the frame
  again from its entry: it runs a copy of the frame from the row, with a copy of the buffer
  (an owned cell of the frame). The argument of Z3b 5.1 counts no runs, so the set of the
  slot is complete in each copy.
- R-SLOT-MULTI (issue #94, and one instance for each closure id). I94 maps the capture
  cells of a closure value in the buffer of a `Vec` of a copied frame (its design names
  `owned_cells` through `Vec` and `Box`, and row 87). Each frame copy has one instance.
  The analysis reads no capture cell (R-KSLOT-CAPS).
- So in each copy each element of `v` is the closure `c` that this frame (or the frame
  that it is a copy of) made, and its `Kont` cell is the record of the copy: `e.i` is the
  continuation of the activation that runs the region. The frame-list check of the oracle
  tests it at each run.

### 4.3 The analysis and the facts (to measure in step 0 of Z4C-b)

Evidence from main: row 87, `rev_w01`, `review/va`, `vb`, `vd` have 0 errors and the one
reason `KONT_CAPTURED` (`--reasons` gives each reason). So the first view has no W0313 of
`check_kont_escape` (`clause.rs` 447: a closure in a heap slot at the end of the clause),
no note of the weak guard at `Vec.push`, and no other pending construct. `va`, `vc`, `vd`
show where the note comes from when no run has a region: the body of the closure
(`handlers::resume`, `note_kont_pending`), which `KontCovered` covers when a run has a
region, and `apply::made_sigma` at a run, which the region replaces. To measure with the
build: (1) the push leaves no pending reason in the kont view; (2) the `Copy` node of the
row binds the `Vec` variable again (a value with no reference); (3) a region with a slot is
never `sole` (Z3b), so the closure body can run in the facts: the cover must hold;
(4) `sole_runs(.., kont)` and `nested_writes_but` take the links of the slot; (5) with two
regions of one slot in a clause, the facts have no row of a local of the other region at
a node of a region, and the M4 filter drops nothing (a unit test).

### 4.4 What Z3b must expose (exact list)

1. `Inst::slot_ways` and `Inst::walk_slot((b, k), l, except) -> Option<(Walk,
   Vec<ClosureId>)>` with S1, `Lang::Vec`, R-SLOT-LOOP, R-SLOT-ORDER and the chain with no
   upvar local inside them, and with no rule of the C2 path (the weak form, R-SLOT-MULTI,
   R-SLOT-OWNER, R-SLOT-JOIN). Usable in the first sweep with `inst.kont` true and
   `inst.multi` false; the `walk_from` of each push runs with the flag `kont_region` as
   the caller set it.
2. `Walk::slot: Option<LocalId>`, and the chain of the walk with the links of `v`, of the
   receiver local and of each way of a push, so that `nested_writes_but` and `sole_runs`
   work on it with no change in Z4C-b.
3. The rules of the C2 path in `closure_copy` (or in a branch of `plan_run` that
   `kont_region_with` does not reach). A plan with `Walk::slot` from `kont_region_with`
   passes `plan_run` with the rules of a kont region only.
4. `copy_code` sets `CopyRegion::slot` for each plan with `Walk::slot`, also with `kont`.
5. The verifier rule of the slot (V24) accepts a region with `slot` and `kont`.
6. M4 reads only the regions that the C2 path made under M3 (`kont.is_none()`, or the
   separate mark of change 3 of the review). A kont region with a slot never gets it.
7. `finish_inst`: `sole` is false for a region with a slot, and the closure of the plan
   still goes into `inst.covered`.

### 4.5 What changes in Z4C-b

`factgen/instantiate.rs` (`kont_region_with` calls `walk_slot`; R-KSLOT-ONE, R-KSLOT-CAPS,
R-KSLOT-QUIET); `weft-ir/src/verify.rs` only if point 5 is not in Z3b; no change in
`handlers.rs` (no M4 for a kont region). No change of the
analysis is planned; step 0 decides. Row 87 is in the new class, so each gate of section 3
applies to it. `rev_w01` is not in the new class (one handler, in `main`): it needs only
the slot walk.

## 5. The fact oracle: what A4 covers, what it does not, and the evidence

No cover: a region that runs after a row of another `multi` handler in the same activation
of the clause. After the row each frame is a copy with `uid` 0, for each order of the
`resume` values. This is the whole run of the regions of rows 86 and 87 (the region comes
after `choose()`). The direct forms on main have the same status. The mutation
`no_resume_region` shows nothing there, and the fact-oracle pass of the rows is not
evidence for the facts of the region.

The evidence in place of A4 for that class:

1. The frame-list check "fact oracle (kont region)" at each `resume`, also in a copy: the
   cell holds the continuation of the frame that runs the region. Mutation: with the fix
   of I94 off, the check fails on row 86.
2. Bad twins that the kont view must reject (the facts without the copies accept them on
   main, the old pipeline rejects them): `a01`, `a02`, `a11`, and for Z4C-b `b01`, `b02`.
   Each one faults in the memory oracle on both engines after I94.
3. The cross-copy twins `a16` to `a20` (xa to xe): the fault needs two copies of the clause
   frame. The bad twins are rejected by the facts without the copies on main (W0301 at
   `xa` 12:28, `xb` 11:31, `xc` 21:43, `xd` 11:34, `xe` 12:28; the old pipeline misses
   `xb`, `xd`, `xe`); the stage must keep each W0301 at that line. The clean twins come
   into scope and must get no error.
4. A facts-twin test: for each kont probe of this class and its direct twin, the rows of
   the clause at the `Copy` nodes, the `resume` nodes and the row node (`rebound_at`,
   `empty_at`, `resumes_at`, `multi_at`, `uses`, `moved_at`, the `cfg_edge` rows of the
   re-entry) are equal but for the rows of the environment local and of the closure value.

A4 cover that exists (the mutation `no_resume_region` goes there; each is in the new
class, so its region is a region of this stage):

- `a22_row_not_taken`: the row of the other handler is on a branch that the run does not
  take. The clause frame stays followed, the facts hold the re-entry of the row, and the
  regions wait under A4.
- `a23_fresh_after_copy`: `main` performs `choose` before `run()`. Each copy starts `run`
  again, so the clause frame is new and followed, and its regions wait under A4 (the
  matrix forms with `mpre`). Measured on the direct form with main: `gen/d/g_0000010_l0` has
  11 followed frames and 53 steps, the form with no `choose` in `main` has 6 and 39. The
  mutation test must show that A4 has checks there; if it does not fail, `a22` and `a13`
  are the cover.
- `a13_run_then_row` (the form of `rev_r01`): the first run of `k` is before the row.

Case (b) (the clause waits at the region while the rest performs the operation of another
handler) has no twin in scope: R-A5' refuses it.

## 6. Soundness, in short

1. The region runs the same code as the program: the make stays, the region reads the cells
   of the value; after I94 both engines agree on a copied frame.
2. `e.i` is the continuation of the running activation: the value is made by this clause
   frame (R-WAY, R-MAKER; for a slot S1, R-SLOT-LOOP, R-KSLOT-ONE), and a copy maps frame,
   cells and record together. The oracle tests it in each frame.
3. So the `Resume` of the region is a resume point of the clause, with the facts of the
   direct form: the rows of the clause (`frames::clause_rows`; `resume_term` takes the
   `Resume` of a region), the `Copy` nodes (`handlers::copy_node`). A `Kont` capture gives
   the closure value no place (`transfer.rs` 953), so the copy rule sees the closure by
   its other captures.
4. Each refusal keeps the summary of the closure at the run, which notes `KONT_CAPTURED`:
   the old pipeline checks the program. The facts without the copies come first, so no
   program in scope on main changes, and the new rules apply only where main refuses.

## 7. The refusal set

Of main, no change: R-WAY, R-MAKER, R-NESTED, R-REC, R-AFTER, the rules of a copy region,
R-PB-* (Part B), R-RT-* (Z4b), no dispatch in the kont mode. The tests R-A5, R-ROW-K and
R-SITE of main stay as the test of the new class.

New class (Z4C-a): R-SITE (a binary; a source handler; `site_ok`; `single_live`),
R-ROW-ONCE, R-A5' (until O95), R-PC-CLOCK, R-PC-UNWIND.

Slot (Z4C-b): the rules of the walk of Z3b (R-SLOT-FORM with `Lang::Vec`, R-SLOT-WAY,
R-SLOT-LOOP, R-SLOT-ORDER, the chain with no upvar local), and R-KSLOT-ONE, R-KSLOT-CAPS,
R-KSLOT-QUIET. Not taken: the weak form, R-SLOT-MULTI, R-SLOT-OWNER, R-SLOT-JOIN (M3), the
slot filter (M4): they are rules of the C2 path.

## 8. Adversarial variants

| Variant | Program | Main today | After | Why |
| --- | --- | --- | --- | --- |
| a row in the clause between make and run | row 86, `t02`, `p/c01` | fallback | in scope; bad W0301 | sections 3, 6 |
| a run, a row, a run | `rev_r01`, `p/c08` (a `ByRef` capture) | fallback; engines differ | in scope | I94; the region borrows the source at its entry |
| two runs, a shared `Vec` of the function | `p/c02` | fallback; old W0301 | in scope: W0301 / clean | I94 shows the fault in the IR engine |
| a fault across two copies | `review/xa` to `xe` | W0301 (first view) / fallback | W0301 at the same line / in scope clean | section 5 |
| `run` two times; `choose` in `main` before `run` | `review/t1`, matrix `mpre`, `twice` | fallback | in scope | a new clause frame in a copy; first followed frame is a function body |
| a third handler with a closed handled body | matrix `l1` | fallback | in scope | R-A5' true; direct twins pass |
| the rest performs the operation of the other handler | `rev_r02`, `r04`, `r05`, `r06`, `p/c03`, `review/t4k`, `t5k` | fallback | fallback (R-A5') | #95 class 2 |
| a third handler in the rest or in a callee | `review/x4k`, `x5k`, `n1k`, `n5k`, `n6k`, `n7k` | fallback | fallback (R-A5') | #95 |
| the nest of #95 | `rev_j2`, twin of `d/a1` | fallback | fallback (R-A5') | #95 class 1 |
| a `once` closure across or next to the row | `p/c05`, `review/o2` to `o5`, `w1` to `w8` | W0503 or W0502, both pipelines | same | facts without the copies |
| a `once` closure dropped in each copy | `review/w10` | fallback, clean | fallback (R-ROW-ONCE) | a probe of I94 |
| a `once` region whose rest performs the `multi` operation | `review/o1`, `o4` | in scope (copy of R0k-c1) | same | not this stage |
| the site in a scope body, a handled body | `review/s1k`, `p/c10` | fallback | fallback (R-SITE) | not measured |
| a call of the site function in a clause, in a handled body in a clause, in a scope body in a closure, in a test | new `r08` to `r08d` | fallback | fallback (R-SITE, the chain) | fail-closed |
| recursion, a function value, a library | `rev1_r03`, `r04`, `rev4_*`, `rev2_l01` | fallback | fallback (R-REC, R-SITE) | #97, A4 gap |
| `with_timeout`, `sim.run` in the rest | new probes | fallback | in scope; with `advance` or a waiting `on abort`: fallback | R-PC |
| a task or a scope body with the make or the run | `rev2_oc09`, `oc10`, `sc_k` | fallback / W0314 | same | R-MAKER, rule A |
| a callee runs the value, or a field holds it, a row between | `p/v05`, `v15` | fallback | in scope | the ways of Z4 |
| the closure in a `Vec` of the clause | row 87, `rev_w01`, `p/c04` | fallback | Z4C-b: in scope; bad W0301 | section 4 |
| the `Vec` closure has a `ByRef` capture | `p/c11` | fallback; old W0301 on the bad twin | fallback (R-KSLOT-CAPS) | first cut |
| a push in a loop; a push after a read | `p/c12` | fallback | fallback (R-SLOT-LOOP, R-SLOT-ORDER) | one instance |
| two origins; the `Vec` of the function; the `Vec` to a callee; a slot write; a callee pushes; the `Vec` moves | `p/c06`, `c07`, `c13`, `v11`, `v14`, `v17` | fallback (`c07`: W0313) | same | R-SLOT-WAY, R-SLOT-FORM |
| a push or a make with no run | `review/va`, `vb`, `vc`, `vd` | fallback | fallback | no region, the body of the closure notes the reason |
| two closure ids of one origin in the slot | new | fallback | fallback (R-KSLOT-ONE) | no second sweep |
| two element copies of one slot, two runs | new `b02` | fallback | in scope, no filter | R-KSLOT-QUIET: no value of a region goes to a clause |
| the slot closure performs an operation with a function value or a reference, or calls a function value | new `s12` | fallback | fallback (R-KSLOT-QUIET) | the join of #79; no M4 in the kont mode |
| the element copy goes into an upvar local, or the `Vec` is an upvar local | new `s13` | fallback | fallback (the chain of `walk_slot`) | another activation |
| a user extern type named `Vec` | `z3b/review/m1_user_extern_vec` form | fallback | fallback (`Lang::Vec`) | the identity of the slot |

## 9. The build

### Z4C-a (after I94)

Step 0, measure before the gates are final:

1. With main (done in the design phase, `gen/d/res.tsv`): the direct twins of the matrix.
   Extend `gen/mk.py` before the build: three handlers with each site in `main`, a callee,
   a handled body; the `multi` operation before a `handle`, in a handled body, in a clause,
   two times. Run the fact oracle on the direct twins with main first.
2. With the build: the kont twins of the matrix (`gen/k/`): each one that R-A5' accepts is
   in scope and passes fo in three configurations; each other one keeps the fallback.
3. `check --reasons`, ev.sh and fo.sh on rows 86 and 87, the 92 tier-1 files with
   `KONT_CAPTURED` on main (`main/census/t1-fb.tsv`), the probes, the tier-2 fallbacks.

Probes first (`tests/gate/probes/fixes/r0z4c/`):

- In scope, bad and clean twins: `a01_row_ref`, `a02_two_runs_shared`, `a11_callee_row`,
  `a13_run_then_row`, `a15_rc_shared`, `a16_cross_clause_clear` (xa), `a17_cross_rest_clear`
  (xd), `a18_cross_after_handle` (xb), `a19_cross_outer_clause_clear` (xc),
  `a20_cross_captured_ref` (xe), `a22_row_not_taken`, `a23_fresh_after_copy`,
  `a24_run_twice`.
- In scope, clean: `a06_byref_row_ok`, `a07_loop_row_ok`, `a12_field_row_ok`,
  `a14_owned_ok`, `a21_closed_third_handler_ok`.
- Rejected at the lines of main: `a05_once_across_row_bad`, `r17_once_row_in_closure_bad`
  (w7), `r18_once_row_in_arg_bad` (w8), `r19_once_fnval_row_bad` (w1),
  `r20_once_callee_row_bad` (w6).
- The fallback: `r07_a5_nest_ok`, `r13_a5_row_twice_ok` (t4k), `r14_a5_third_handler_ok`
  (x4k), `r15_a5_rev_nest_main_ok` (x5k), `r16_a5_third_in_callee_ok` (n7), `r21_a5_copy_handle_ok`
  (n5k), `r22_a5_outer_multi_ok` (n1k), `r23_a5_callee_handle_ok` (n6k), `r24_a5_fd2_log_ok`
  (n7k), `r25_rest_row` (bad/ok), `r08_site_clause_call_ok`, `r08b`, `r08c`, `r08d`,
  `r09_site_fnval_ok`, `r10_library_ok`, `r26_site_scope_ok` (s1k), `r27_site_in_handled_ok`,
  `r11_advance_late` (bad/ok), `r12_onabort_sleep` (bad/ok), `r29_once_dropped_ok` (w10).

Rule for the probes (the `choice-a` label): no `x + k(n)` with a local `x` that the rest
can change; `let t = k(n)` first.

Tests: `analysis_units` `r0z4c::` (the region of row 86; each refusal; `closed_extents`
and `single_live` on the source of a program with a callee copy; no region of main is
lost); the `r0z4::` refusal test and `kont_copies::` change for `t02` and `rev_r01`;
`fact_oracle.rs` (the probes pass; `no_resume_region` fails A4 on `a22_row_not_taken_ok`
and `a23_fresh_after_copy_ok`; the I94 switch off fails the kont-region check on row 86);
the facts-twin test; a corpus program `tests/programs/2xx_kont_rows.wf` with its IR text.

### Z4C-b (after I94 and Z3b)

Step 0: the four measurements of 4.3 on row 87, `rev_w01` and the probes.

Probes (`fixes/r0z4c/`): in scope `b01_vec_ref` (bad/ok), `b02_vec_two_runs` (bad/ok),
`b04_vec_row_not_taken` (bad/ok, the A4 target of a slot region), `b05_vec_one_handler_ok`;
the fallback `s01_vec_byref` (bad/ok), `s02_vec_loop_push_ok`, `s03_vec_two_origins_ok`,
`s04_vec_outer_bad`, `s05_vec_callee_ok`, `s06_slot_write_ok`, `s07_callee_push_ok`,
`s08_vec_moved_ok`, `s09_push_no_run_ok`, `s10_two_ids_ok`, `s11_push_after_read_ok`,
`s12_slot_closure_risky_op_ok`, `s13_elem_in_upvar_ok`, `s14_user_vec_ok`.

Tests: `r0z4cb::` (the region of row 87 has `kont` and `slot` and verifies; each refusal;
with two regions of one slot the M4 filter drops no row and the facts have no error),
`fact_oracle.rs` (the probes; `wrong_closure_in_copies`; `no_resume_region` on `b04`).

## 10. Corrections of version 1

- 2.2 "the A5 failure needs the nest": wrong. A second class needs no nest (section 1).
  `d/a5` is a rejected program (W0503); the clean form `review/n2` fails A5.
- 5 and 9 "`a13` puts the region on the followed run", and "the followed run of the rows
  takes `b = true`": wrong. Each `multi` resume copies; no frame after `choose()` is
  followed. `review/a13d`: fewer steps and checks, not more.
- 1 "the re-entry facts are right" from `dd_c01`, `dd_c02`, `dd_c03`: those fault inside
  one copy (the vector is a local of `run`, which the outer resume copies). The cross-copy
  twins xa to xe show the claim.
- 3 "the machine checks it at each resume, also in a copy": true for the frame-list check
  only. A4 and the facts of the region are not checked in a copy.
- 2.7 "IR: nothing, verifier: nothing" and section 6 "a step of `walk_from`" for row 87:
  not as the Z3b design is (`walk_slot`, `Walk::slot`, `CopyRegion::slot`, the verifier
  rule V24; the C2 rules R-SLOT-MULTI and R-SLOT-OWNER are outside the walk after the
  review of Z3b).
- 4, `c12` (a push in a loop) "in scope if Z3b takes it": Z3b refuses it (R-SLOT-LOOP), and
  the kont mode needs that rule too.
- 4 and 10 "`rev_r02`, `r04`, `r05`, `r06` come into scope": no, R-A5' refuses them.
  `p/c10` (the site in a handled body of `Fail`) keeps the fallback (R-SITE).
- 9 "no decision of the user is necessary": issue #95 needed one. It is made: the static
  rule now, the oracle fix in stage O95.
- Size "S-M": M for each of the two stages.
- `--reasons: pending` alone is not the test of the fallback (section 1).

## 11. Dependencies

- I94 (for Z4C-a and Z4C-b). Its design has what the stage needs: `SlotKind::Capture`
  cells for `ByRef`, `Cap` and `Kont` captures, copied with the frame, also through `Vec`
  and `Box` buffers, nested records and clause cells. Asked of I94: a test switch that
  turns the fix off; the probe `w10` (a `once` closure that each copy drops: one shared
  `Moved` cell, N drops; engines agree, an `on abort` of the rest runs as on the AST
  engine).
- Z3b (for Z4C-b): the list of 4.4. Its review is in (`z3b/design-review.json`): the walk
  is free of the C2 rules (change 11 of review 2), the filter is for C2 regions only
  (change 3 of review 1), the verifier rule is V24, the identity is `Lang::Vec`.
- O95 (later): removes R-A5' (one line and one function). Then `rev_r02`, `r04`, `r05`,
  `r06` and the #95 probes can come into scope.
- Issues: #94 (needed), #95 (R-A5'; both classes and `n5c`, `x1k` go to the issue), #96
  (R-MAKER), #97 (R-REC), #78 (R-PC), #79 (the join over the nodes of a clause: R-KSLOT-QUIET here, M3 and M4 on the C2 path of Z3b).
- Part B follow-ups: (1) R-REC and a clause of a caller: `single_live` refuses a call in a
  clause body, by the chain. (2) V23: no touch. (3) `choice-a`: a rule for the probes.

## 12. Files

Z4C-a: `crates/weft-sema/src/factgen/instantiate.rs`;
`crates/weft-sema/tests/analysis_units.rs`; `crates/weft-interp/tests/fact_oracle.rs`
(and `crates/weft-interp/src/lib.rs`, `machine/effects.rs` only for a test switch that I94
does not give); `tests/gate/probes/fixes/r0z4c/`; the comments of `t02` and `rev_r01` of
`fixes/r0z4`; one corpus program and `crates/weft-sema/tests/ir_corpus`;
`tests/gate/ledger.toml`, `oracle-ir.tsv`, `oracle-ast.tsv`, `baseline-tier1.jsonl`,
`manifest-tier1.tsv`; `docs/ir.md`, `docs/plan/core-ir.md`, `docs/plan/r0z-census.md`,
`docs/plan/handoff.md`.

Z4C-b: `instantiate.rs` again (the same functions as Z3b: `plan_run`, the walks),
`crates/weft-ir/src/verify.rs` if the slot rule does not take `kont`, the same test and
gate files, the comment of `rev_w01`.

Order: I94, Z4C-a; Z3b, Z4C-b. `instantiate.rs` is shared with Z3b, Z6C and Q01.

## 13. Rows, size, open points

- Z4C-a closes row 86 (both tiers). Also in scope: `t02_multi_row_ok`,
  `rev_r01_clause_multi_ok` of `fixes/r0z4`, the clean twins of xa to xe, the 36 kont
  twins of the matrix that R-A5' accepts. Size M.
- Z4C-b closes row 87 (both tiers). Also in scope: `rev_w01_vec_ok`. Size M.
- Stay in the fallback: each other `KONT_CAPTURED` file of tier 1, by a named refusal.

Open points:

1. R-A5' cannot call `quiet_term` as it is (it would refuse the rows). The rule of 3.2
   uses the row that leaves the direct callee. The matrix supports it on direct forms; the
   kont twins need the build.
2. The region after a row has no A4 cover (section 5). To accept, or an oracle that
   follows copies (a larger stage).
3. The facts-twin test: how exact the comparison of the rows can be is not known before
   the build.
4. I94 has no test switch for its fix.
5. Z3b builds with the changes of its review. Z4C-b rests on the points of 4.4 as built;
   read the as-built text before the build. If `walk_slot` cannot run in the first sweep,
   row 87 stays. R-KSLOT-QUIET is the answer of the kont mode to the join of #79 with no
   M3 and no M4; it is not measured.
6. The gates of main stay in the code as the test of the new class. They read `self.p`
   during the pass, as on main; the new predicates read the source.
7. The ungated copies of R0k-c1 (`o1`, `x1k`, `n5c`) are in scope on main and two of them
   fail A5 today: for issue #95 and O95, not for this stage.
