# ADR 0020: Mutation tests of the spec and of the proofs

Status: accepted (Mark, 2026-12-20: "We also need mutation tests on the formal
verification, and a way to test that we are actually specifying what we mean to from
the datalog spec"). Date: 2026-12-20.

## Context

Two questions had no test:

1. **Does `spec/weft.dl` say what we mean?** The corpus (`tests/programs`) says what
   we mean: each `//~ CODE` marker is an error that we want, and each line with no
   marker is a line with no error. The agreement tests show that the checker agrees
   with the spec, and `tests/programs` shows that each rule fires. But a rule can fire
   and still have a premise that no program needs. Such a premise is not pinned by
   any example: we do not know if it says what we mean.
2. **Do the proofs see the mistakes that matter?** The hand-written mutation tables
   (ADR 0008, `proofs/*/mutations`, `proofs/lean/mutations`) show that each theorem
   fails for the mistakes that its author thought of. They do not show which other
   changes the proofs miss: an exec line that no `ensures` pins, or a part of a model
   that no proof reads.

## Decision

### 1. Mutation test of the spec (`cargo xtask spec-mutants`)

- `crates/weft-check/src/spec_mutants.rs` makes the mutants of the spec. For each rule:
  `drop` (remove the rule), `delN` (remove body literal N), `negN` (negate atom N),
  `flipN` (`=` and `!=`), `freeN.K` (argument K of atom N to `_`, if the variable
  occurs again in the rule: a looser join, or a stronger negation). A mutant that is
  not valid Datalog (range restriction, stratification) does not count.
- A mutant is judged by the markers. A checker that follows the mutant gives its
  violations, with the evidence of the production checker for each W0301 and W0405
  that stays (a new violation gets an error from `driver::cover`). The full pipeline
  runs (`driver::check_analysis_with`, a new seam: the check of each body is a
  parameter). The mutant is killed if the error codes on some line, or the
  `stealable`/`pinned` marks, change. A program whose bodies all keep their
  violations under the mutant cannot change, so the run skips it.
- The corpus is `tests/programs` (strict: the spec must give its markers) and
  `crates/weft-check/tests/data` (lenient: a program whose test uses other options is
  left out).
- Each survivor needs a line in `spec/mutants.txt` with a reason: `equivalent:`,
  `facts:` (an invariant of the fact generator), or `UNTRIAGED:` (open work). The task
  fails on a survivor with no line, and on a line whose mutant is killed now or whose
  rule changed (the name of a mutant has a hash of the text of its rule).
- `--random N` helps the triage: it looks for small random input facts on which the
  mutant gives other violations than the spec, and makes them minimal. Facts like that
  show that the mutant is not equivalent as Datalog: then either a program is missing
  or the fact generator never makes such facts. `--write-ledger` adds the new
  survivors with this first reason.
- CI runs it in the job `rust` (4 to 7 minutes on 4 cores). A rule change (ADR 0002)
  now also needs step 11 of `CLAUDE.md`: its mutants are killed or explained.

### 2. Generated mutants of the proofs (`cargo xtask proof-mutants`)

- `xtask/src/proof_mutants.rs` reads the Verus sources (`crates/weft-verified`,
  `proofs/borrowing`, `proofs/effects`, `proofs/link`) and the Lean sources
  (`proofs/lean/Weft`) line by line. It changes only lines of exec functions and spec
  functions (Verus) or of `def`s (Lean). It never changes a `proof fn`, a `theorem`, a
  clause (`requires`, `ensures`, `invariant`, `decreases`), a `proof { }` block or an
  `assert`. Operators: `rel` (`<`/`<=`, `>`/`>=`), `eq`, `and` (`&&`/`||`), `bool`,
  `not`, `inc` (`+ 1` to `+ 0`), `stmt` (remove an exec statement), `conj` (remove a
  `&&&` or `|||` line of a spec function).
- A mutant of exec code that still verifies is a behavior that no `ensures` pins. A
  mutant of a spec function that still verifies is a part of a model or a property
  that no proof reads. Both are findings.
- Verus verifies an exec function alone (a caller reads only its `ensures`), so a
  mutant of exec code verifies only the module of its file (`--verify-module`, about
  25 s). A mutant of a spec function first verifies its module and the modules that
  name the function (in its crate, then in the link), then its crate, then the link
  (about 3 minutes when it survives). A killed mutant stops at the first error.
  `--jobs N` runs N mutants at the same time, each in its own copy. `--skip-base`
  does not verify the source with no mutant first. A Lean mutant runs `cargo xtask lean-verify` on a copy with the build.
  Killed: the prover gives errors. Invalid: the change does not compile (no error
  count); it does not count. Survived: the proofs pass.
- The names (`FILE:FN:OP@HASH`) do not change when other lines change. The ledger
  `proofs/mutants/survivors.txt` gives the reason of each known survivor.
- There are about 11 000 mutants, so they cannot run on each pull request. The
  workflow `proof-mutants` runs once a week: 40 mutants of each target, the seed is
  the number of the week, so each week samples other mutants. It fails on a survivor
  that the ledger does not explain. The job `rust` runs `proof-mutants check` (no
  prover): each mutant applies, names are unique, and each ledger line names a mutant
  that exists.

## Consequences

- The first run of the spec mutants: 813 valid mutants, 645 killed, 168 survive
  (79 % killed). It found a case with no program: a task and its parent that both
  write one place (`accesses(P, A) :- mutates_at(P, A)`), now
  `tests/programs/274_task_write_write.wf`. The other survivors are in
  `spec/mutants.txt` as `UNTRIAGED`. They are the work list of the question "does the
  spec say what we mean": each one gets a program, a simpler rule, or a reason.
  Programs 275 to 277 then killed 40 more (685 killed, 128 survive). Three rules
  never fire on generated facts; the ledger names the invariant (`facts:`), for
  example `mutates_at :- performs_at, footprint`: the `ir` pipeline makes no
  `footprint` facts.
- The triage of all survivors ended with programs 278 to 292: 754 of 813 mutants are
  killed, and each of the 59 survivors has a reason (`equivalent:` or `facts:`). No
  survivor is `UNTRIAGED`. The triage found no rule that is wrong. It found cases
  that no program had, for example a write through one one-place reference that
  invalidates another one, and a value that a clause ends with no move
  (`unwound_at`) beside another value that is still live at an abort.
- The first sample of the proof mutants (8 of `crates/weft-verified`) killed 7. The
  survivor strengthens `window::spec_slot`, a premise that no proof connects to the
  fact generator (the module says so). It is in the ledger.
- A run over the code of PRs #345 to #360 (kept slots, near capabilities, the `resume`
  at pc 0 of the link, `unwound_at`) ran 443 proof mutants: 401 killed, 10 invalid, 32
  survive. Of the 49 first survivors, the changes below kill 17. `eff_check` was
  proved sound only (a stricter check verified too); now its result is `Ok` exactly
  when `spec_eff_ok` holds, and `eff_refine::live_ok` and `scan` are complete too. Two
  theorem parts got a consumer (`e4_handle_before`, the `resume` examples of E2), and
  `releasable` got vacuity guards (`example_release_needs_kept`,
  `example_release_needs_stop`). The 32 survivors are in the ledger: 26 are equivalent
  (11 of them are the `near` flag of an example block, where it changes no rule and no
  step), and the others are two properties with no consumer, two stronger properties
  that are still true, a free choice of the model and a test object. The spec mutants
  gave the same result as before (754 of 813 killed, 59 in the ledger). No survivor
  showed a hole in the checker.
- The hand-written mutation tables stay. They document the mistakes that each theorem
  must catch, with the expected error count. The generated mutants measure what the
  tables do not.
- Limits: the Verus scanner follows the layout of `verusfmt` (clauses on their own
  lines, the `{` of a body alone on its line). The Lean scanner changes the lines of a
  `def` after `:=` or in its match arms, and skips lines with ` by `. A change in a
  line that the scanner takes for code can still be ghost code; Verus then gives an
  error or verifies, and both are fair results.
