# ADR 0026: Four new rules for precision (proposal)

Status: Accepted (Mark, 2026-12-22): groups 1, 2 and 3 rejected as proposed; group 4 accepted. Date: 2026-12-22. Decider: Mark.

## Context

The differential test `crates/weft-cli/tests/ref_values.rs` runs each case with the
oracle of the interpreter. A false positive (FP) is a case that the checker rejects
and whose runs have no fault. On `main` 53a5fd38 the test had 3977 FPs in 41490
programs. Most are by design (`/mut(v)` is the contract of a callee, a task
that is clean only by its schedule, a handle that must be joined on each path). Four
groups are not by design, but a precision fix of the fact generator cannot remove
them: each one needs a new language rule. This ADR gives a proposal for each group,
so that Mark can accept or reject each one.

How we count. `REF_VALUES_FP=1 cargo test -p weft-cli --test ref_values each_fault --
--nocapture` prints each FP with its codes. A case that a rule can make clean must be
clean when we remove the action that the rule is about. So we count an FP of a group
only if its twin case is not an FP: the twin is the same case with the action `none`
(groups 1 and 3) or with the action `givenew` (group 2, `GIVE; NEW` with no closure,
which the checker accepts since V023). Group 4 is in
`crates/weft-cli/tests/clause_values.rs`. The counts are on `main` d35d82a8, with
`REF_VALUES_ONLY` set to the action of each group (`swap`, which also selects
`clauseswap`, `keep`, `clonew`) and to the twins (`_none_`, `givenew`). No rule is
built: a count is the number of FPs that the rule can remove, an upper bound. We also
give the frame of the action: a frame in the site code (`plain`, `if`, `else`, `match`,
`loop`, `loopif`, `block`, `break`, `return`, `body`, `multi`), a frame in a clause or a
closure (`clause`, `postresume`, `apply`, `hold`, `twice`, `task`, `join`, `fork`, and
each `clauseswap`), and a frame where a task runs while the site reads (`race`, `racer`,
`forkrace`, `joinif`).

The cost of a rule change (ADR 0002, ADR 0018, ADR 0020) has these parts:

- the rule in `spec/weft.dl` and in `crates/weft-check/src/rules.rs`, the bridge, the
  diagnostic, the code text, a corpus program with a bad and a clean case, the random
  generator, and for a new input relation a template and a `RELS` row;
- `Gen.lean`: `cargo run -p weft-check --bin spec2lean` and `cargo xtask spec-agree`;
- the verified copies of the rules in `crates/weft-verified` (`w0301.rs` copies each
  rule of `invalidated_at`; `flows_moves.rs` and `eff_refine.rs` decide W0302;
  `flows_linear.rs` and `eff_refine.rs` decide W0601) and the fact copies
  (`copies.rs`, `tables.rs`, `input_facts.rs`);
- the link theorems of `proofs/link` and the models of `proofs/borrowing` and
  `proofs/effects`: a body that the checker accepts and that no proof covers is in the
  soundness gap, and the gap of `ref_values` and `clause_values` must not grow;
- the mutation tests (ADR 0020): `cargo xtask spec-mutants` makes a mutant of each new
  or changed rule, and each one must change the markers of a corpus program or have a
  reason in `spec/mutants.txt`; the Verus mutants of the changed verified functions
  (`cargo xtask proof-mutants`, `proofs/link/mutations`);
- Track M (ADR 0018): the Lean model proves the language rules. A rule that accepts
  more programs needs a new lemma in the stage that covers it.

## Group 1: a move of the owner that the value survives (swap)

### Programs

A reference into memory that a value owns out of line (the buffer of a `Vec`, the
object of a `Box` or an `Rc`) stays valid when the value moves into a local. A move
copies the inline part of the value. The out-of-line memory keeps its address. The
reference then points into the new local.

```weft
fn a() {
    let v = [1, 2]
    let r = &v[0]
    let y = v          // today: W0301 at `print(r)`; proposed: clean
    v = y
    print(r)
}
fn b() {
    let s = S { a: [1, 2], b: [3, 4] }
    let r = &s.a[0]
    let y = s.a        // a part moves into a local
    print(r)           // proposed: clean, `r` points into `y[]`
    y.push(9)
    print(r)           // still W0301: `y.push` invalidates `r`
}
fn c() {
    let v = [1, 2]
    let r = &v         // a reference to the inline part
    let y = v
    v = y
    print(r.len())     // still W0301: the inline part moved
}
```

A move into a call argument, a closure, a container, a field of a literal, a task or a
return is not a relocation: the callee or the new owner can free the value.

### Rule

New input relations:

```
//   out_of_line(P)        the step into P leaves the memory of its parent: the buffer of
//                         a `Vec`, the object of a `Box` or an `Rc`. A move of the parent
//                         does not move that memory. An extern type declares it.
//   relocated_at(M, P)    node P moves the value at place M (a whole local or a part) into
//                         a local of the body, with no call between.
//   relocated(Pm, Py)     place Py of the new local is place Pm after the move.
```

New and changed rules:

```
// The places that move with M: M, and each stable inline step below it. An enum
// payload is inline but unstable (the oracle frees its old parts, docs/ir.md 8.5).
inline_of(M, P)      :- alias(M, P).
inline_of(M, P)      :- parent(P, Q), inline_of(M, Q), !out_of_line(P), !unstable(P).
behind(M, Path)      :- parent(Path, Q), inline_of(M, Q), out_of_line(Path).
behind(M, Path)      :- parent(Path, Q), behind(M, Q).

// A reference into the value points into the new local too.
points_into(R, Py)   :- points_into(R, Pm), relocated(Pm, Py).

// A relocation is not a free.
frees_at(P, Rt)      :- owner(Rt, V), moved_at(V, P), !part_moved_at(V, P), !relocated_at(Rt, P).
frees_at(P, M)       :- moved_part(M, P), !relocated_at(M, P).

// A relocation invalidates each reference into the inline part, and each reference
// above it. A reference behind an out-of-line step stays valid.
invalidated_at(R, P) :- points_into(R, Path), relocated_at(M, P), overlaps(M, Path),
                        !behind(M, Path).
invalidated_at(R, P) :- points_into(R, Path), wild_at(Path, B), relocated_at(M, P),
                        overlaps(M, B).
// W0405 keeps its verdict: a relocation conflicts with a task as a free does.
task_conflict(T, P)  :- active(T, P), task_accesses(T, A), relocated_at(M, P), overlaps(M, A),
                        !kept(T, M).
```

The second form of the rule is for a clause or a closure that moves a captured place
into its own local and moves it back on each path (`clauseswap`, the `clo` frames). The
run node gets `relocated_at(M, P)` and `relocated(Pm, Pm)` for each place below M. The
facts of the clause body check the clause body as above.

The fact generator already gives no mutation for a new value of a local that has no
value (`v = y` after `let y = v` in example `a` has `rebound_at` and no `mutates_at`),
and no `scope_end` for a moved local. So the rule needs no other change there.

### Soundness

1. A move copies the inline memory of the value to the cell of the new local. The
   out-of-line memory is reached through a pointer in the inline part, so the move does
   not change its address or its contents. This is an invariant of the layout (I-OOL):
   no type of Phase 1 or Phase 2 moves its out-of-line memory on a move. A `Vec` with
   inline storage for small sizes, or a string with a small-string optimization,
   breaks I-OOL, so such a type cannot declare `out_of_line`.
2. A reference behind M points into memory that the value owns through its inline
   part. After the move the new local owns that memory at the place of `relocated`.
   The derived `points_into` gives the reference the places of the new local, so each
   later change, move or end of the new local is checked by rules 3 to 5 and by the
   free rules.
3. A reference into the inline part, or above it, is invalid as before.
4. Only a move into a local of the body is a relocation. A move to a callee, a closure,
   a container, a task or a return gives the value to code that can free it: that is
   still a free.

### Risks and interactions

- Layout. I-OOL binds the Phase 2 compiler: no small-buffer optimization for `Vec`,
  `Box`, `Rc` and `String`. This is a lasting language decision, not a checker detail.
- Rust. Rust rejects examples `a` and `b` (E0505). Weft would accept more than Rust.
  This is not a problem by itself, but there is no prior art for the proofs.
- Effects. A `multi` resume copies the frames. A copy is not a relocation, and
  `live_across_multi` reads `points_into`, so the derived places only add errors.
- Tasks. W0405 keeps its verdict (the new `task_conflict` rule). A task that captures
  the new local gets the places of `relocated`.
- Closures. A closure value is a reference holder, so it gets the derived places too.
- `Rc`. A move of a handle into a local relocates the handle. The reference keeps the
  group root place. B1rc has no move of a handle (`rc_moves_ok` puts such a body
  outside the proofs), so these bodies go into the gap until B1rc has a move.

### Cost

- Spec: 4 derived relations, 2 changed rules, 3 new rules, 3 input relations.
- `rules.rs`: the W0301 gen sets (`invalidated_at`, `frees_at`) and `task_conflict`.
  `points_into` becomes a derived relation: each user of it in the checker must use
  the closure.
- Fact generation: a template for each new relation, and an extern type property
  `elem: unstable, out_of_line` (W0108 lists the properties).
- Verified copies: `w0301.rs` (a spec function for each new rule, the theorem
  `thm_gen_set`), `task_conflict.rs`, `copies.rs`, `tables.rs`, `input_facts.rs`, and
  `glue.rs` / `ir_refine.rs` (the mirror must hold the new relations).
- Models: B1 has `Free { x }` for a move of the owner. It needs a new instruction
  `Move { x, y }` that keeps the out-of-line allocations and renames their groups, with
  a preservation lemma. B3 (inline layout) must prove that a move keeps the kids of
  the moved allocation. B1rc needs a move of a handle. This is the largest part.
- Link and mutations: `embed_link`, `refine_link`, `copies_link`, `rc_link`; about 10
  new spec mutants (each negated literal, each new rule) and the mutants of the new
  Verus functions.
- Track M: `Gen.lean` changes. M6 has no reference into a `Vec` yet, and `invalOk`
  refuses a reference to a moved local. The M6 plan must add references into buffers
  by the address of the buffer and a lemma that a move keeps the buffers
  (`VecMove.lean` has the move; the reference part is new). New Lean proofs: yes.

### Count

| | FPs |
| --- | --- |
| FPs of `swap` and `clauseswap` | 940 |
| the twin is an FP too (other errors: W0503, W0601, W0312) | 24 |
| removed by the first form (the action in the site code) | 232 |
| removed by the second form (the action in a clause or a closure) | 612 |
| not removed: a task runs while the site reads (W0405 keeps its verdict) | 72 |
| **removed, both forms** | **844** |

### Recommendation

Reject for Phase 1. Record "a move of the owner invalidates each reference into the
value" as by design (ADR 0003) and mark the `swap` and `clauseswap` FPs as such. The
rule gives many FPs back, but the cases are a pattern of the test (a move and a move
back while a reference is live), not of real code, and Rust rejects them too. The cost
is the largest of the four groups (a new instruction in B1, B3 and B1rc), and I-OOL is a
lasting constraint on the Phase 2 layout. Look at it again when Phase 2 fixes the
layout of `Vec` and `String`.

## Group 2: a closure that gives a moved part a new value (clonew)

### Programs

A closure that only writes a moved part of a captured value, with no read of the part
before the write, does not use the value where it is made. A node that runs the
closure for sure (a direct call `f()`) gives the part its value again.

```weft
fn a() {
    let x = S { a: [1, 2], b: [3, 4] }
    give(x.a)
    let f = || x.a = [5, 6]    // today: W0302 here and at each later use
    f()
    give(x.a)                  // proposed: clean
}
fn b() {
    let x = S { a: [1, 2], b: [3, 4] }
    give(x.a)
    let f = || x.a = [5, 6]
    hold(f)                    // the callee can run `f` zero times
    give(x.a)                  // still W0302
}
fn c() {
    let x: u64                 // the same rule for W0304, if Mark wants it
    let f = || x = 5
    f()
    print(x)                   // proposed: clean
}
```

### Rule

ADR 0002 states the current rule: "A closure uses what it captures where it is made
... So an assignment inside a closure does not give `x` a value for the code after the
closure." The proposal changes this rule.

New input relations:

```
//   fill_capture(P, V)    node P makes a closure that captures V, and each part of V that
//                         can be moved or unset there is only written by the closure, as a
//                         whole, before any read of it.
//   runs_fill(V, P)       node P runs, one time on each path through P, a closure that
//                         gives each moved or unset part of V a new value.
```

Changed rules:

```
use_after_move(V, P) :- uses(V, P), moved(V, P), !fill_capture(P, V).
moved(V, Q)          :- moved(V, P), cfg_edge(P, Q), !rebound_at(V, P), !runs_fill(V, P).
use_before_set(V, P) :- uses(V, P), unset(V, P), !fill_capture(P, V).
unset(V, Q)          :- unset(V, P), cfg_edge(P, Q), !rebound_at(V, P), !runs_fill(V, P).
```

A smaller form needs no spec change: the fact generator gives `rebound_at(V, P)` at a
direct call of such a closure and no `uses(V, P)` where it is made, as V023 does for
`x.a = [5, 6]`. The facts then say less than the IR (T-USE of `docs/ir.md` 6.4), so
the Lean `FactsOf` templates must change. We prefer the spec form: the derivation in
`weft check --explain` names the closure.

### Soundness

1. Between the move and the run, the closure holds a reference to a value with a hole.
   The closure does not read the hole, and the rest of the body cannot use the moved
   part (it is still `moved` there). So nothing reads the hole.
2. `runs_fill` holds only where the closure runs exactly once on each path through the
   node (a direct call). A callee that takes the closure (`apply`, `hold`, `twice`)
   can run it zero times, so the part stays moved after it: no hole is read after it.
   A spawn runs the closure later: it is not `runs_fill`.
3. A second run of the closure writes the part again. The write drops the old value
   of the part, which is the value of the first run: this is a plain overwrite. For a
   linear part it is `overwrites(V, P)`, and W0601 checks it as today.
4. An abort in the closure before the write leaves the part moved. The node has no
   normal successor on that path, and the unwinder drops only the parts that hold a
   value (drop flags, ADR 0010).

### Risks and interactions

- Rust rejects example `a` (E0382, a borrow of a moved value).
- W0304 and W0302 share the form. Mark decides if example `c` is in scope.
- Effects. A `multi` resume inside the closure runs the write again: a plain overwrite.
  A linear part across a `multi` is W0503 as today.
- Tasks. A spawned closure is not `runs_fill`, and its capture of a moved part is
  still a use (no `fill_capture` for a task closure).
- The verified checks of W0302 (`eff_refine::eff_moves`, `flows_moves.rs`) decide the
  rules on the facts: they need the two new literals.

### Cost

- Spec: 4 changed rules, 2 input relations. `rules.rs`: the move and unset flows.
- Fact generation: a closure summary of the written and read parts (the closure
  summaries of `analysis/` have the reads and writes), and the run nodes.
- Verified copies: `flows_moves.rs`, `eff_refine.rs` (`eff_moves`, `eff_moves_rest`),
  `copies.rs`, `tables.rs`. The effects mirror has no closure values, so the mirror
  does not change; `affine_link` and `eff_refine_link` need the new literals.
- Mutations: 4 spec mutants and the mutants of the changed Verus functions.
- Track M: `Gen.lean` changes. M7 (closures) must prove that a capture with a hole is
  safe: `ByRef` captures today need a value in each target (`CapOk`). New Lean proofs:
  yes, in M7 part 3.

### Count

| | FPs |
| --- | --- |
| FPs of `clonew` | 398 |
| the twin `givenew` is an FP too (W0302, with W0601, W0602 or W0401) | 28 |
| removed, the action in the site code | 253 |
| removed if the fact generator also gives the facts in a clause or a closure body | 95 |
| not removed: a task runs while the site reads | 22 |
| **removed** | **253 to 348** |

### Recommendation

Reject. The pattern is rare in real code: the fix for the user is to write
`x.a = [5, 6]` outside the closure. The rule reverses a stated decision of ADR 0002,
and it needs a new form of capture in M7. Keep the FPs as by design.

## Group 3: an `Rc` clone keeps the object alive (rc keep)

### Programs

A reference into an object through handle `a` stays valid when `a` gets a new value,
a move or an end, if another handle `b` of the same object holds it on each path.

```weft
fn a() / mut(Cell2) {
    let a = mkrc()
    let r = &a.items[0]
    let b = a.clone()
    a = mkrc()          // today: W0301 at `print(r)`; proposed: clean
    print(r)
    print(b.n)
}
fn b() / mut(Cell2) {
    let a = mkrc()
    let r = &a.items[0]
    let b = a.clone()
    a = mkrc()
    b = mkrc()          // the last handle goes: the object can go away
    print(r)            // still W0301
}
fn c(d: bool) / mut(Cell2) {
    let a = mkrc()
    let r = &a.items[0]
    let b = a.clone()
    if d { give_rc(b) } // `b` does not hold the object on each path
    a = mkrc()
    print(r)            // still W0301
}
```

### Rule

New input relations:

```
//   rc_gets(H, O, P)      node P gives handle variable H a handle of object O: `Rc.new`
//                         (a new O), or a clone or a move of a handle of O.
//   rc_ref(R, O)          the reference R can point into object O.
//   entry(P)              P is the entry node of the body.
```

Derived and changed rules:

```
// H can hold O at Q, and H can miss O at Q (a must analysis by negation).
drops_handle(H, P)   :- rebound_at(H, P).
drops_handle(H, P)   :- moved_at(H, P).
drops_handle(H, P)   :- scope_end(H, P).
drops_handle(H, P)   :- unwound_at(H, P).
holds(H, O, Q)       :- rc_gets(H, O, P), cfg_edge(P, Q).
holds(H, O, Q)       :- holds(H, O, P), cfg_edge(P, Q), !drops_handle(H, P).
misses(H, O, Q)      :- entry(Q), rc_gets(H, O, _).
misses(H, O, Q)      :- misses(H, O, P), cfg_edge(P, Q), !rc_gets(H, O, P).
misses(H, O, Q)      :- holds(H, O, P), drops_handle(H, P), cfg_edge(P, Q), !rc_gets(H, O, P).
// Another handle holds O on each path to P, and after P.
kept_alive(O, H, P)  :- holds(K, O, P), K != H, !misses(K, O, P), !drops_handle(K, P).
// Each object that H can hold at P is kept alive by another handle.
lost(H, P)           :- holds(H, O, P), !kept_alive(O, H, P).
spared(R, P, M)      :- owner(M, H), drops_handle(H, P), rc_ref(R, O), holds(H, O, P), !lost(H, P).

// Rule 3 and the free rule do not apply to the handle place of a spared handle.
invalidated_at(R, P) :- points_into(R, Path), mutates_at(P, M),
                        strict_prefix(M, Path), crosses_unstable(M, Path), !writes_via(P, R),
                        !spared(R, P, M).
invalidated_at(R, P) :- points_into(R, Path), frees_at(P, M), prefix(M, Path), !spared(R, P, M).
```

The fact generator also gives the reference the handle places of each clone
(`points_into(r, b.*)` after `b = a.clone()`), so that a later drop of `b` is checked
against `r` when `a` no longer holds the object.

### Soundness

1. The strong count of O is at least the number of handle variables that hold O. A
   handle that `misses` O on no path to P holds O on each path to P.
2. At P, the object goes away only if its count goes to 0. If another handle K holds
   O on each path to P and K does not drop at P, the count after P is at least 1.
3. The reference also has the handle places of K. So when K drops later, rule 3 or
   the free rule invalidates the reference, unless a third handle keeps O.
4. A `Weak` handle does not count: an upgrade is a `rc_gets` with an object that no
   other fact names, so it keeps nothing alive.

### Risks and interactions

- The must analysis needs `entry(P)` and a product of handles and objects. The facts
  of a body with many handles get larger.
- Object identity is per allocation site and per clone chain. A handle that comes
  from a callee, a field or a container is a new object with no other holder: this
  keeps today's verdict.
- Tasks. A pinned task can hold a clone. A capture by move is `moved_at`, so a drop.
  A stealable task cannot reach an `Rc` (W0401).
- Effects. An abort is `unwound_at`, so a drop. A `multi` copy of a frame copies the
  handles and raises the count: the rule stays sound.
- Closures. A closure that drops a handle where it runs gives `rebound_at` or
  `moved_at` at the run node, as today.
- B1rc. Today a reference has the groups of its handles, and the drop of any one of
  them kills it (`lemma_removed`). The rule needs a group of the object that a set of
  handles keeps, with the count in the model (`gc` frees an object with count 0).
  This is a change of the B1rc invariant (`rc_inv`), not only a new lemma.

### Cost

- Spec: 7 derived relations, 2 changed rules, 3 input relations. `rules.rs`: a new
  must analysis for the handles, and the two W0301 rules.
- Fact generation: the identities of the objects (`analysis/`), `entry`, and the
  handle places of clones in `points_into`.
- Verified copies: `w0301.rs` (two rules change, new spec functions), `ir_rc.rs`
  (`rc_ok`, `rc_moves_ok`), `copies.rs`, `tables.rs`, `input_facts.rs`.
- Models: B1rc gets object groups and strong counts; `rc_link` changes.
- Mutations: about 10 spec mutants, the Verus mutants of `ir_rc`.
- Track M: `Gen.lean` changes. The Lean machine has strong counts (`Machine.lean`),
  but G-values (`Rc` invariants) has no proof yet. New Lean proofs: yes, a count
  invariant for `Rc` objects, which M6 (groups) does not plan.

### Count

| | FPs |
| --- | --- |
| FPs of `keep` | 63 |
| the twin is an FP too (W0601) | 1 |
| removed, the action in the site code or in a closure | 34 |
| not removed: a task runs while the site reads (the handle is in a task) | 28 |
| **removed** | **34** |

### Recommendation

Reject for now. The FPs are few, the cost is high (a must analysis, a new B1rc
invariant, an `Rc` count invariant in Lean), and the fix for the user is simple: take
the reference through `b`, or drop `a` after the last use of `r`. Look at it again
with a later ADR on `Rc` and `Weak`.

## Group 4: a clause that moves a value and then gives it a new value (renew)

### Programs

A handler clause that moves a linear value of the site and then gives it a new value,
on each path, runs at the node of the call that performs. If the callee performs more
than once, the node has an edge to itself, and the facts lose the order of the move
and the new value inside one run.

```weft
fn a(c: bool, d: bool) {
    let t: Option<Tx> = None
    handle Ops {
        fn one() { print(0); resume(()) }
        fn two() { eat(t); t = Some(begin(2)); resume(()) }
    } in { seq2() }          // one(); two(); two(): today W0601 here
    eat(t)                   // and W0302 here; proposed: clean
}
fn b(c: bool, d: bool) {
    let t: Option<Tx> = None
    handle Ops {
        fn one() { print(0); resume(()) }
        fn two() { eat(t); if d { t = Some(begin(2)) }; resume(()) }
    } in { seq2() }          // still W0302: on one path `t` stays moved
    eat(t)
}
fn c(c: bool, d: bool) {
    let t = Some(begin(1))
    handle Ops {
        fn one() { t = Some(begin(3)); resume(()) }   // no move first
        fn two() { eat(t); t = Some(begin(2)); resume(()) }
    } in { seq2() }          // still W0601: `one` overwrites a live value
    eat(t)
}
```

Today `factgen::handlers::renew` removes the move and the overwrite at the node only
if the value is live before the node on each path. In example `a` the value is `None`
(no linear part) before the node, so the facts keep `moved_at` and `overwrites`.

### Rule

New input relation:

```
//   renews_at(V, P)       each run at node P of a clause that changes V moves V and then
//                         gives it a new value, on each path of the clause.
```

Changed rules:

```
moved(V, Q)          :- moved_at(V, P), cfg_edge(P, Q), !renews_at(V, P).
overwritten(V, P)    :- live_linear(V, P), overwrites(V, P), !renews_at(V, P).
```

The other rules do not change. `moved` from a node before P still goes through P (a
callee can perform zero times). `ends_linear` at P still ends the value that comes in,
and `overwrites` at P still makes the new value live after P.

### Soundness

1. In each run at P, the clause first moves V. If V has no value there, the move is a
   use after a move: `uses(V, P)` and `moved(V, P)` give W0302 as today, from a move
   before P or from an earlier run at P that left V moved. A run that renews V leaves a
   value, so an earlier run at P leaves V moved only if a clause moves V with no new
   value. Then `renews_at(V, P)` does not hold.
2. The move consumes the value that the run finds (the value from before P, or the
   new value of an earlier run). Then the clause gives V a new value. So no run drops
   a live value: `overwritten` has nothing to report.
3. After P, V holds the new value of the last run (`overwrites` makes it live), or,
   with zero runs, the value from before P (`moved` and `live_linear` from before P go
   through P). So the state after P is covered on each path.
4. An abort in a run after the move and before the new value leaves V moved. The
   unwinder skips a moved value (ADR 0005). An abort after the new value finds a live
   value: `abort_unhandled` checks it as today (`may_abort(P)`).

### Risks and interactions

- Two clauses at one node. `renews_at` needs each clause at P that changes V to renew
  it. Example `c` keeps its error.
- `multi`. A linear V across a `multi` resume is W0503 as today.
- Tasks and closures. A closure that renews V gives the same fact at its run node only
  where it runs once on each path. A spawned closure does not.
- The effects mirror. `eff_refine` maps a node to one step of the effects model. A
  node of `renews_at` is two steps (a consume, then a bind). The mirror can split the
  node, as it already does for `releases_at`.

### Cost

- Spec: 2 changed rules, 1 input relation. `rules.rs`: the move flow and the W0601
  sink.
- Fact generation: `factgen::handlers::renew` already finds the clauses that renew
  (`renews`). It gives `renews_at` where the value is not live before the node, in
  place of no fact. A `RELS` row.
- Verified copies: `flows_moves.rs`, `flows_linear.rs`, `eff_refine.rs`
  (`eff_moves`, the linear check), `copies.rs`, `tables.rs`.
- Models: the effects model E1 to E5 has a consume and a bind. A node with both is a
  sequence of the two, so the model needs no new instruction; `eff_refine_link` needs
  the split.
- Mutations: 2 spec mutants, the Verus mutants of the changed functions.
- Track M: `Gen.lean` changes. M8 (linear values) is not linked to the facts yet; the
  link must cover `renews_at` when it comes. New Lean proofs: no new invariant, a case
  in the link of M8.

### Count

In `clause_values` with `CLAUSE_VALUES_ONLY=renew` (6424 programs, each with a clause
that renews the value), 779 FPs. Most of them are by design: 542 have a reference
that the site takes before the `handle` (W0301, the clause moves the value), and 71
are W0602 at a `resume` (ADR 0005). 166 have only W0302 or W0601. Of these:

| | FPs |
| --- | --- |
| the value is `None` or live before the node, and each clause that changes it moves it first | 140 |
| a clause gives a value with no move first (`over`), or on one branch only (`branch`): not `renews_at` | 24 |
| the clause changes the value after its `resume` (`post`) | 2 |
| **removed** | **about 140** |

Example `a` is `none_seq2_none_renew_consume`. The 24 cases where the first run fills
a moved value and a later run uses it need another rule ("a fill before a use at one
node"), which needs the order of the operations of the callee. We do not propose it.

### Recommendation

Accept. The cost is the smallest of the four, the fact generator already computes the
information, the effects model needs no new instruction, and the pattern is real: a
handler that replaces a resource (`close(conn); conn = open()`) under a callee that
performs more than once.

## Summary

| Group | FPs removed | Spec change | Proof change | Lean | Recommendation |
| --- | --- | --- | --- | --- | --- |
| 1 swap | up to 844 (232 with the first form only) | 3 inputs, 4 derived relations, 5 rules | B1 `Move`, B3, B1rc move of a handle, `w0301.rs` | new proofs (references into buffers, M6) | reject |
| 2 clonew | 253 to 348 | 2 inputs, 4 changed rules | `flows_moves.rs`, `eff_moves` | new proofs (captures with a hole, M7) | reject |
| 3 rc keep | 34 | 3 inputs, 7 derived relations, 2 changed rules | B1rc invariant with counts, `ir_rc.rs`, `w0301.rs` | new proofs (`Rc` counts) | reject |
| 4 renew | about 140 (clause_values) | 1 input, 2 changed rules | `flows_moves.rs`, `flows_linear.rs`, `eff_refine.rs` | a case of the M8 link | accept |

## Decision

None yet. Mark decides each group. For an accepted group, the work follows the list
of ADR 0002 and the TDD order of `CLAUDE.md`: the spec rule, the proof, a failing
test, the implementation.
