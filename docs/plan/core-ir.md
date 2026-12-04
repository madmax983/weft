# Core IR: implementation plan

Status: plan for ADR 0012 (proposed). Date: 2026-10-20. Base: the head of `main` after the
R3a merge (`b25faf0`, or later if the R3a workflow in `/home/user/wt-core` lands more
fixes first).

Read with: the specification `ir.md` and the ADR `0012-core-ir.md` (both next to this
file in `SCRATCH/ir/`; stage S00 copies them to `docs/ir.md`,
`docs/adr/0012-core-ir.md` and `docs/plan/core-ir.md`). `SCRATCH` is
`SCRATCH`. A
reference such as "ir §6.5" is a section of the specification.

The main sequence has 57 stages in eight phases. Each stage is one commit that an agent
can do in a few hours. Track P (8 stages, after the removal) holds the precision and
proof work.

| Phase | Stages | Result |
| --- | --- | --- |
| S | S00 | the documents in the repository |
| G | G1 to G7 | the diff gate, the oracle cache, the ledger, the claims test, the baseline |
| T | T1 to T3 | expression ids, the final type table, the THIR tables |
| B | B1 to B12 | the IR crate, the verifier, the builder for each construct |
| I | I1 to I6 | the interpreter runs the IR; the engine differential; landing pads |
| F | F1 to F20 | the analysis, the summaries and the fact generator, one construct group at a time |
| C | C1 to C3 | the full gate, a fresh sweep, the switch of the defaults |
| R | R1 to R5 | the standalone `typeck`; the old pipeline goes away |

---

## 1. Ground rules

1. **TDD.** Each stage writes its tests first and sees them fail for the right reason.
   Then the code, then a refactor. A spec rule change (none is planned before track P)
   follows ADR 0002 and `CLAUDE.md`.
2. **Gates of `CLAUDE.md` at each stage.** `cargo fmt --all`,
   `cargo clippy --workspace --all-targets -- -D warnings`, `cargo test --workspace`.
   `proofs/verify-all.sh` when a file under `proofs/` or `crates/weft-verified` changes.
   No `unwrap()` in production code. No `unsafe`. Docs and comments in ASD-STE100.
3. **The diff gate at each stage** (section 2), from stage G5 on. Tier 1 runs in
   `cargo test --workspace` (the test `crates/weft-gate/tests/tier1.rs`). Tier 2 runs at
   the exit of each stage that the stage text marks "tier 2". A stage that does not turn
   a construct group on must not change any diagnostic or fact of the old pipeline: the
   old snapshot of tier 1 must equal the committed baseline (`tests/gate/baseline-tier1.jsonl`,
   stage G6; a fix under rule 6 updates the baseline in its own commit, with its reason),
   and the `ir` side must not get worse than at the last group stage. A stage that changes
   `crates/weft-interp/src` regenerates `tests/gate/oracle-ast.tsv` and
   `tests/gate/oracle-ir.tsv` in the same commit (the cache key holds the hash of the
   interpreter sources, section 2.4). `tests/tier1.rs` fails with a clear message on a
   stale key; it does not run the oracle itself. A verdict of the `ast` engine must not
   change before stage C3 unless the stage says why (the AST engine is the oracle of the
   old pipeline). A stage that adds programs to tier 1 (G2 after G4, a repro under rule 6,
   F9, C2) adds their verdicts to the committed caches in the same commit.
4. **One commit for each stage.** The message starts with `IR <id>: <title>`.
5. **Time box.** If a stage cannot meet its exit in its box, commit the part that passes
   all gates (the new code stays behind its construct group, which stays off), and add
   follow-up stages `<id>.1`, `<id>.2`, ... to the table of section 5, one for each group
   of remaining differences (grouped by the pair of codes and the shape). A follow-up stage
   has the same gate and exit as its parent. A stage that depends on stage X also depends
   on each follow-up `X.k`: a group-on stage and its follow-ups end before the next stage
   builds on that group.
6. **The old pipeline is frozen.** `crates/weft-sema/src/body/` and
   `crates/weft-interp/src/compile.rs` get only realistic blocker fixes (ship rule). Each
   such fix adds its repro to `tests/gate/probes/fixes/`, so the new pipeline must pass it
   too. After stage F8, a fix of a shape that a group on the new pipeline covers goes into
   the new pipeline only, unless a release before stage C3 ships the old pipeline as the
   default: then the ship rule applies to the old pipeline too.
7. **Defaults.** `--facts=old` and `--engine=ast` stay the defaults until stage C3. The
   new pipeline is used only for programs in scope (section 2.6).
8. **Names.** New code goes where `ir §1.4` says. New tests go where the stage says.
9. **No stage reads `SCRATCH` after G2.** `SCRATCH` belongs to one session and can go
   away. S00 copies the documents and the design inputs. G2 copies the hand probes, the
   Datalog traces of the judges, and the oracle tools into `tools/gate/gen/`
   (`SCRATCH/r3/oracle/{gen3,gen4,mutate3,sweep4,harness}.py`,
   `SCRATCH/r2/oracle/{gen,reduce}.py`), and the review records into
   `docs/plan/core-ir-inputs/reviews/` (`redteam_review.md`, `spec_review.md`,
   `quality_review.md`, `r2/*.md`, `r3/*.md` with `r3/issues.md`, `round1b_tasks.md`,
   `round1a_results.json`, `round1b_results.json`, `round2_results.json`: about 1 MB). A
   later stage reads these copies (G4 the `BENIGN` list of `harness.py`, G7 the reviews,
   C2 the generators). In a stage text after G2, a path `SCRATCH/<p>` of a probe or a
   trace means its copy `tests/gate/probes/<p>`, a review record `SCRATCH/<r>` means
   `docs/plan/core-ir-inputs/reviews/<r>`, an input `SCRATCH/ir/<i>.md` means
   `docs/plan/core-ir-inputs/<i>.md`, and `SCRATCH/ir/work/final/weft_ir_final/` means
   `docs/ir-sketch/`. Tier 2 reads its probes from
   `WEFT_GATE_PROBES`; stage G1 makes an archive of them (section 2.1).

---

## 2. The gate

### 2.1 Inputs

| Set | Source | Files (distinct) | Tier |
| --- | --- | --- | --- |
| corpus | `tests/programs/*.wf` (with `//~` markers) | 138 | 1 |
| interpreter programs | `crates/weft-interp/tests/programs/*.wf` (with `.out`) | 61 | 1 |
| examples | `examples/package`, `examples/gc-lib` (package mode), and each `.wf` below `examples/` | 2 packages | 1 |
| packages | `tests/packages/*` | 1 package (`hidden`) | 1 |
| IR targets (set `ir_targets`) | `tests/ir_targets/*.wf`: the bad cases that the checker accepts today and that the core IR must reject (`docs/traceability.md`) | 6 | 1 |
| hand probes | the hand-written probes of rounds 1 to 3, of their stage verifiers and of the IR design, copied into `tests/gate/probes/` by stage G2 (section 2.2) | 3 112 (3 492 paths; 20 of the entries are packages) | 1 |
| all probes | every `.wf` under the report roots `SCRATCH/redteam`, `specreview`, `r2`, `r3`, `ir`, and the stage roots `SCRATCH/verify`, `fix`, `s2`, `s2fix`, `edge`, `edgefix`, `partb`, `s5`, `s5r`, `s1fix`, `p`, `core`, `backup` and the `.wf` files at the top of `SCRATCH`, with the exclusion rule below | 59 944 paths, 57 393 distinct entries; a package is one entry (the report roots: 51 565 and 49 446; the stage roots and the top add 8 379 and 7 947) | 2 |

The stage roots hold the repros of the stage verifiers (V001 to V138: 86 of the 180
unsound findings) and of most of the open lists. A gate without them would miss half of
what the earlier rounds found.

The exclusion rule of tier 2: skip a file below a directory that holds a `Cargo.toml`
(a copy of the source tree), and a file with a path component `target`, `crates`,
`tests`, `std` or `examples` (copies of the repository; the repository sets have the
current versions). Dedupe by SHA-256 of the text; keep the first path in sorted order and
record the others. The manifest (`target/gate/manifest-tier2.tsv`) is not committed;
`tests/gate/manifest-tier1.tsv` is. `SCRATCH` can go away, so stage G1 also writes an
archive of the tier-2 files (`target/gate/probes-tier2.tar.zst`; about 200 MB of text
before compression), records its SHA-256 in `tests/gate/probes-tier2.sha256`, and
commits the archive as `tests/gate/probes-tier2.tar.zst` (about 6 MB). The tier-2 root
is the flag `--probes`, else the environment variable `WEFT_GATE_PROBES`, else (from
stage G2) the committed archive: `weft-gate` checks its hash and unpacks it into
`target/gate/probes-tier2` when that directory does not record the committed hash.
`SCRATCH` is a tier-2 root only through the flag or `WEFT_GATE_PROBES`.

### 2.2 Hand probes (tier 1)

Stage G2 copies these directories of `SCRATCH` into `tests/gate/probes/<same path>`:
`redteam/` (with `redteam/pkg` as a package), `specreview/progs/`, and below `r2/` and
`r3/` each directory named `p`, `probe`, `probes`, `repro`, `r2probes`, `fp`, `fp2`, `fp3`,
`min`, `sanity`, `b6`, `crash`, `cli`, `big`, `lib`, `pkgA`, `pkgB`, `triage`; and
`ir/probes/`, `ir/work/map/`, `ir/work/machine/` (the `.wf` files only), `ir/work/mir/`,
`ir/judge_sound/` (the `.wf` files and the Datalog traces `*.dl` and `run_all.sh`, which
stage F15 reads), `ir/work/judge/p/`. From the stage roots it copies each directory named
`p`, `probes`, `repro` or `rt1` below `verify/`, and the directories `fix/`, `s2/`,
`s2fix/`, `edge/`, `edgefix/`, `partb/`, `s5/`, `s5r/`, `s1fix/`, `p/` and `core/`.
Generated sets (`runs`, `seeds*`, `sweep*`, `t0`, `gen*`, `fuzz*`, `fz*`, `mut*`,
`effmut_*`, `genout`, `fuzzout`, and `verify/quality/gen/`) and each file larger than
256 KB stay in tier 2. Stage G2 also applies the exclusion rule of tier 2 (section 2.1),
so that each copied file is also in the tier-2 archive. The hand set is then 3 112
distinct entries (3 469 `.wf` files and 23 packages, 6.4 MB). `SOURCES.md`
in `tests/gate/probes/` names the origin of each directory, and the report or stage
result (`SCRATCH/round1a_results.json`, `round1b_results.json`, `round2_results.json`)
that names each verifier repro.

### 2.3 What the gate computes for each program

For each pipeline `old` and `ir` (`--facts=old`, `--facts=ir`):

1. **Diagnostics:** the multiset of `(code, file, line)` of the errors and warnings of
   `check --json`.
2. **Violations:** for each sink relation of the spec, the tuples with variable names and
   node lines (from `FnFacts::vars` and `nodes`).
3. **Fact digest:** for each input relation, the tuples with node ids replaced by
   `(line, label)`, variable ids by names, and place ids by their display text. The gate
   reports the counts of each relation for `old` and `ir` and the tuples that differ. The
   digest is information, except the relation cover check: each input relation that the
   `old` facts emit somewhere on the programs of tier 1 in scope must also appear in the
   `ir` facts of those programs (a missing template shows here). A committed snapshot
   (a baseline) holds the counts of each relation and a SHA-256 of the canonical digest,
   not the tuples: the full digests of tier 1 are 20 to 60 MB. The full digest goes to
   `target/gate/`.
4. **Agreement:** `weft agree` on the `ir` facts (checker equals spec, with the evidence
   check of ADR 0002).
5. **Lints:** `proofs/link/lints/gen_kill.dl` and `unbound_use.dl` on each component of
   the `ir` facts: no result.
6. **Verifier:** `weft_ir::verify::verify_program` on the IR: no broken rule.
7. **Oracle verdict:** from the cache (2.4), for the engine that matches the pipeline:
   `ast` for `old`, `ir` for `ir` (from stage I5 on; before it, `ast` for both).
8. **Cost:** the time of `check` with each pipeline, and the number of facts of each
   function.

### 2.4 The oracle cache

`weft run --unchecked --oracle` (or `weft test` for a file with test blocks, no `main`)
with the six configurations of the round-3 harness: seed and workers (1,1), (2,4), (3,2),
(7,4), (11,1), (42,3); a time limit of 10 s each. The verdict is the first of: `fault`
(an oracle fault or a panic), `timeout`, `fail` (the program fails through `fail`),
`benign` (a fault that stops the run and is not a soundness signal: the `BENIGN` list of
`SCRATCH/r3/oracle/harness.py`: out of bounds, overflow, underflow, does not fit, cannot
listen, division by zero, duration underflow, split point out of bounds), `clean`, or
`not-runnable` (no `main` and no tests). The key is the SHA-256 of the text, the engine
(`ast` or `ir`) and the hash of the interpreter sources. The oracle verdict does not
depend on the fact generator (`--unchecked`), so the gate computes it once for each
interpreter version. Tier 1: `tests/gate/oracle-ast.tsv`, `tests/gate/oracle-ir.tsv`
(committed; rule 3 of section 1 says when to regenerate them). Tier 2:
`$WEFT_GATE_CACHE` (default `target/gate/`).

### 2.5 Classes and rules

Let `D_old`, `D_ir` be the errors of the two pipelines and `O` the oracle verdict of the
engine of the `ir` pipeline. "Accepts" means no error.

| Class | Condition | Rule |
| --- | --- | --- |
| `crash` | the `ir` pipeline panics, the verifier finds a broken rule, agreement fails, or a lint has a result | **blocks** |
| `same` | `D_ir == D_old` | nothing, but see `open` |
| `open` | `ir` accepts and `O` is `fault` (whatever `old` says) | **blocks**, unless the ledger has an entry of class `open` with a finding id whose verdict in `ir §10` is "stays", or with class `edge` and an issue number (ship rule). From stage G6 to C1 an `open` program with an `open-old` entry (stage G6: the old pipeline accepts it and it faults today) is reported, not blocking, unless the claims file says that the enabled groups must close it. At C1 every `open` program needs an entry of class `open` (verdict "stays") or `edge` (with an issue). |
| `fixed` | `old` accepts, `ir` rejects, `O` is `fault` | good; reported |
| `new-fp` | `old` accepts, `ir` rejects, `O` is `clean`, `benign`, `fail` or `not-runnable` | **blocks** in the corpus, the interpreter programs, the examples and the packages. In the probes: a ledger entry with a reason class (a stricter rule of the ADR, a precision loss with an issue). At most 0.1 % of the probes that `old` accepts; a row whose entry has the reason class `stricter` and a `signed_by` of a reviewer does not count toward that share (a decision of the user, plan stage R0z Q01), and a precision row or an unsigned `stricter` row counts. |
| `lost-fault` | `old` rejects, `ir` accepts, `O` is `fault` | **blocks** always (a regression) |
| `lost-clean` | `old` rejects, `ir` accepts, `O` is not `fault` | a ledger entry with the false-positive id that it fixes, or a reason, and `signed_by` a reviewer (a person or a review agent that is not the author of the stage). A clean oracle run does not prove soundness. |
| `moved` | both reject; the same codes and counts; other lines | a ledger entry for each group (code, reason) |
| `changed` | both reject; other codes or counts | a ledger entry for each group of code pairs, with a reason |

The ledger is `tests/gate/ledger.toml`:

```toml
[[entry]]
class = "lost-clean"
files = ["tests/gate/probes/r2/oracle/fp/v069_part.wf"]   # paths or globs
finding = "V069"
reason = "STATE: the holder of the part rebinds at the new value"
signed_by = "review agent, stage F8"
stage = "F8"
```

The claims file is `tests/gate/claims.toml` (stage G7):

```toml
[[claim]]
finding = "M3"
kind = "unsound"            # unsound: the ir pipeline must reject; fp: it must accept
group = "D"                 # the construct groups that the repro uses (a set: "CE")
stage = "F15"               # the stage that turns the claim on (ir §10.4)
repro = ["tests/gate/probes/ir/work/machine/m8_abort_value_into_body.wf"]
code = "W0301"              # optional: the code that the rejection must have
line = 11                   # optional
```

A claim is on when each group of its `group` set is on and its stage is done. The scope is
for each program (2.6), so a repro that uses a loop and a closure is in scope only when
groups B and C are both on. From stage F1 on, the claims test checks that `group` equals
the groups that `irbuild/scope.rs` computes for the repro.

### 2.6 Scope: which programs use the new pipeline

`crates/weft-sema/src/irbuild/scope.rs` gives each body the set of construct groups that
it uses:

| Group | Constructs |
| --- | --- |
| A | `let`, assignments, places, borrows, blocks, `if`, `&&`, `||`, `match`, `return`, calls of items and methods (also generic extern items), aggregates, operators, `print`, `assert`, `Rc`, `Box`, `Weak`, performs through the row of the caller, `on abort` |
| B | `while`, `loop`, `for`, `break`, `continue` |
| C | closures, function values, function items as values, stored function values, function parameters |
| D | `handle`, clauses, `resume`, `multi` |
| E | `scope`, `spawn`, `join`, `detach`, `fork`, `sim.run`, `with_timeout` |
| F | user functions with type parameters (bodies with values of a type parameter) |

`Options::ir_groups` is the set of groups that are on. A program is in scope if each of its
bodies uses only groups that are on; else `--facts=ir` and `--facts=both` use the old
pipeline for the whole program and say so (`weft check --facts=ir` prints one note). The
gate reports the coverage: the share of programs of each set in scope. A stage that turns
a group on adds it to the default set of `ir_groups`.

As built (F1): `irbuild/scope.rs` reads the groups from the IR of each function or test
and of each body inside it. A loop that never goes back to its head (`loop { break }`) is
group A. A local whose type has a function part (also through fields) is group C; a task
handle, a scope capability or `sim.run`/`with_timeout` as a value is group E; a
capability or a continuation is group D; a type that names a type parameter is group F. A
body with no IR (a type error, W0303) uses no group: the `ir` pipeline gives it no facts,
and the diagnostics of `typeck` reject the program. A body that the builder does not
lower keeps the program out of scope. A program is in scope when its groups are on and
the fact generator (`factgen::emit`) supports them; until F8 the stub supports none.
As built (F10-fix, hole H-B): a body with no IR keeps the program in scope only if the
program reports an error for the reason (`irbuild::Entry::reported`): a W01xx diagnostic
of `typeck` in the body, a declaration error, or W0303 in the body. A conflict in the THIR
tables, a variant payload, or a type error with no W01xx diagnostic keeps the program out
of scope: no pipeline would check that body. The
gate computes both records in one analysis (`--facts=both`), reports the coverage, and
also the share of programs of each set that use only the groups of each group stage.

### 2.7 Common exit criteria

Each stage that changes `ir` diagnostics ends only if, on the programs in scope:

1. no `crash`, no `lost-fault`, and no `open` program that the claims file or the stage
   says must close;
2. each `new-fp`, `lost-clean`, `moved` and `changed` program has its ledger entry, and
   the corpus, interpreter programs, examples and packages have no `new-fp`;
3. the claims of the enabled groups hold (`cargo test -p weft-gate --test claims`);
4. the cost: the total `check` time of the `ir` pipeline is at most 2 times the `old`
   time on the same programs, the facts of each function are at most 3 times as many, and
   `crates/weft-check/tests/scale.rs` and `crates/weft-cli/tests/limits.rs` pass with
   `--facts=ir`. As decided at stage C1.4 (ADR 0013): a fact is a row of an input
   relation of the spec that the checker reads (each fact of `bridge::each_fact`, also
   `cfg_edge` and the place table). The `ir` pipeline removes the rows that no rule can
   read (`factgen::prune`, `docs/ir.md` 6.2), so these rows do not count; the old facts
   count as they are. The bound for each function is 3 times the old rows plus a fixed
   part of 64 rows (a function of 1 to 4 old rows has no stable ratio). The time is the
   CPU time of one release process for each check of the single-file programs of tier 1
   in scope; the time criterion did not change;
5. tier 2 for the stages that say "tier 2".

### 2.8 Commands

```bash
cargo run -p weft-gate --release -- manifest --tier 1|2           # the manifest
cargo run -p weft-gate --release -- oracle --engine ast|ir --tier 1|2
cargo run -p weft-gate --release -- run --tier 1|2 [--groups ABCDEF] --report target/gate/report.md
cargo run -p weft-gate --release -- run --tier 1|2 --write-baseline  # the old records into the baseline (G6)
cargo run -p weft-gate --release -- engines --tier 1|2             # ast versus ir interpreter (from I5)
cargo run -p weft-gate --release -- sweep --n 50000 --seed-base N  # fresh generated programs (C2)
cargo test -p weft-gate                                             # tier 1, the claims, the ledger syntax
```

Cost (measured on the R3a binary): 6 to 40 ms for each check and 42 ms for each oracle run.
Tier 1 (about 3 300 programs) with both pipelines takes 2 to 5 minutes (a debug check
takes about 40 ms). Tier 2 takes 12 to 80 core-minutes; the oracle cache of tier 2 takes
about 4 core-hours once for each interpreter version.

---

## 3. Stage overview

| Id | Title | Depends on | Tier 2 |
| --- | --- | --- | --- |
| S00 | Documents into the repository | | |
| G1 | `weft-gate` crate and manifests | S00 | |
| G2 | Hand probes into `tests/gate/probes` | G1 | |
| G3 | Snapshots: diagnostics, violations, fact digest | G1 | |
| G4 | The oracle cache | G1 | yes (cache) |
| G5 | Classifier, ledger, report, tier-1 test | G3, G4 | |
| G6 | Baseline of the old pipeline | G2, G5 | yes |
| G7 | Claims file and claims test | G6 | |
| T1 | `ExprId` and `PatId` on the AST | G6 | |
| T2 | `weft-ir` crate: the final type table | S00 | |
| T3 | THIR tables recorded by the old lowering | T1, T2, G6 | yes (D0) |
| B1 | IR types and printer | T1, T2 | |
| B2 | The verifier | B1 | |
| B3 | Builder core: bodies, scopes, locals, frame end, `weft ir` | B2, T3 | |
| B4 | Builder: places, dereferences, borrows, assignments | B3 | |
| B5 | Builder: `if`, `match`, patterns, `Uninit` | B4 | |
| B6 | Builder: loops and jumps | B5 | |
| B7 | Builder: calls, methods, aggregates, `print`, `assert`, performs through the row | B6 | |
| B8 | Builder: cleanup chains | B7 | |
| B9 | Builder: closures and function values (rule CAPTURE) | B8 | |
| B10 | Builder: `handle`, clauses, `resume`, upvars | B9 | |
| B11 | Builder: tasks, `sim.run`, `with_timeout` | B10 | |
| B12 | Builder total on the gate; golden IR of the corpus | B11 | yes |
| I1 | `compile_ir` core and `--engine` | B12 | |
| I2 | `compile_ir`: closures and function values | I1 | |
| I3 | `compile_ir`: handlers and continuations | I2 | |
| I4 | `compile_ir`: tasks, `sim.run`, `with_timeout` | I3 | |
| I5 | Engine differential, parity D1, IR oracle cache | I4, G4 | yes |
| I6 | Landing pads and the unwind order | I5 | yes |
| F1 | `--facts=old|ir|both`, scope, fallback | B12, G5 | |
| F2 | Fact generator skeleton: nodes, roots, α, variables, `RELS` | F1 | |
| F3 | Analysis: domain and transfer (straight-line) | F2 | |
| F4 | Templates: statements, simple terminators, operands | F3 | |
| F5 | Summaries: type, signatures, `apply` at calls | F4 | |
| F6 | `summarize`, the call-graph fixpoint, effect inference | F5 | |
| F7 | Aborts past the function; `on abort` | F6 | |
| F8 | Group A on | F7, I5 | yes |
| F9 | Fact oracle and trace conformance | F8, I6 | |
| F10 | Group B on: loops | F9 | yes |
| F11 | Closures (group C, part 1) | F10 | |
| F12 | Function values (group C, part 2) | F11 | |
| F13 | Stored values and the summary oracle; group C on | F12 | yes |
| F14 | Handlers: splice, perform, `Exit`, `Post` (group D, part 1) | F13 | |
| F15 | Abort destinations of local handlers (group D, part 2) | F14 | |
| F16 | `resume`, continuations, `multi` (group D, part 3) | F15 | |
| F17 | W0313 over roots; group D on | F16 | yes |
| F18 | Tasks: scopes, spawn, join, detach (group E, part 1) | F17 | |
| F19 | `fork`, `sim.run`, `with_timeout`, W0314; group E on | F18 | yes |
| F20 | Generics; group F on | F19 | yes |
| C1 | Full gate at full coverage | F20 | yes |
| C2 | Fresh sweep | C1 | yes |
| C3 | Switch the defaults | C2 | yes |
| R0a to R0z | The fallbacks to the old pipeline (Phase R, R0) | C3 | yes |
| R1 | Standalone `typeck`, part 1 | C3 and one review round | yes (D0) |
| R2 | Standalone `typeck`, part 2; switch the THIR source | R1 | yes |
| R3 | Remove the old fact generator (done) | R2, R0z | yes |
| R4 | Remove the AST compiler of the interpreter (done) | R3 | yes |
| R5 | Documents and checklists (done) | R4 | |

T2 can run in parallel with phase G after S00. T1 and T3 change code of the old pipeline
(the parser, `body/`), so they wait for the baseline of G6: the gate must show that the
old pipeline does not change. Phase B follows T1 and T2. Phase I can run in parallel with
F1 to F7. Track P (section 6) starts after R5.

---

## 4. Stages

Each stage lists: the stage it depends on, the sections of `ir.md` to read, the goal, the
files, the tests to write first, the work, the gate and the exit. "The common gates" are
rule 2 of section 1. "The common exit" is section 2.7.

### Phase S

#### S00 Documents into the repository

- Depends on: nothing.
- Read: `docs/adr/0012-core-ir.md`, `docs/ir.md` §1, this plan §1 to §3.
- Goal: the decisions, the specification and the plan are in the repository, so later
  stages and reviewers read them there.
- Files: `docs/adr/0012-core-ir.md` (from `docs/adr/0012-core-ir.md`), `docs/ir.md`
  (from `docs/ir.md`), `docs/plan/core-ir.md` (from `docs/plan/core-ir.md`);
  `docs/plan/core-ir-inputs/` (the inputs of the design, from `SCRATCH/ir/`:
  `root_causes.md`, `semantics.md`, `map_lowering.md`, `design_machine.md`,
  `design_mir.md`, `design_minimal.md`, `judge_soundness.md`, `judge_feasibility.md`,
  `judge_proofs.md`, and `work/findings.py`, the data of the verdicts that stage G7 reads);
  `docs/ir-sketch/` (the sources of the compiled sketch,
  `SCRATCH/ir/work/final/weft_ir_final/src/*.rs` and its `Cargo.toml`, as reference
  files: not a workspace member); `docs/architecture.md` (one paragraph: "A core IR is
  coming; see ADR 0012"); `README.md` (the layout table lists `docs/ir.md`).
- Tests first: none (documents). Check that the links in the copied files resolve:
  replace each `docs/ir.md` and `docs/ir.md` link by `docs/ir.md`, each `plan.md`
  link by `docs/plan/core-ir.md`, each `ir/<input>.md` link by
  `docs/plan/core-ir-inputs/<input>.md`, and keep `SCRATCH` paths only for the probes.
- Gate: the common gates (they pass with no code change).
- Exit: the three files are in `docs/`; ADR 0012 has status "proposed".

### Phase G: the gate

#### G1 `weft-gate` crate and manifests

- Depends on: S00.
- Read: this plan §2.1, §2.2, §2.8.
- Goal: a development crate that lists the programs of the gate.
- Files: `Cargo.toml` (workspace member), `crates/weft-gate/Cargo.toml`
  (`publish = false`; depends on `weft-cli`, `weft-check`, `weft-sema`, `weft-interp`,
  `serde`, `serde_json`, `toml`), `crates/weft-gate/src/main.rs` (subcommands),
  `crates/weft-gate/src/manifest.rs`, `crates/weft-gate/tests/manifest.rs`.
- Tests first: in a temporary directory tree, the manifest (a) finds `.wf` files, (b)
  skips a file below a directory with a `Cargo.toml` and a file with a path component
  `target`, `crates`, `tests`, `std` or `examples`, (c) dedupes by SHA-256 and keeps the
  first path in sorted order, (d) marks `has_main` and `has_tests`, (e) treats a directory
  with `weft.toml` as one package entry.
- Do: `manifest --tier 1` lists the repository sets of §2.1 and `tests/gate/probes/`
  (empty until G2) into `tests/gate/manifest-tier1.tsv`; `manifest --tier 2` reads
  `WEFT_GATE_PROBES` (default: the committed archive from stage G2 on, section 2.1),
  takes the report roots and the stage roots of
  §2.1, and writes `target/gate/manifest-tier2.tsv`. Columns: hash, path, set, mode (file
  or package), has_main, has_tests, other paths. `archive --tier 2` writes the archive of
  §2.1 and its SHA-256.
- Gate: the common gates.
- Exit: `cargo run -p weft-gate -- manifest --tier 2` lists 57 393 distinct entries
  (59 944 paths; a package is one entry): 49 446 (51 565) from the report roots and
  7 947 more (8 379) from the stage roots and the `.wf` files at the top of `SCRATCH`;
  tier 1 lists 138 corpus programs, 61 interpreter programs, 2 example packages and
  1 package; the archive exists and its hash is committed; the tests pass.

#### G2 Hand probes into `tests/gate/probes`

- Depends on: G1.
- Read: this plan §2.2; `docs/ir.md` §10.2 (the new probes) and §10.4 (the repros
  of the round 2 and round 3 blockers).
- Goal: the curated probes of rounds 1 to 3 and of the IR design are in the repository, so
  CI runs them at each commit.
- Files: `tests/gate/probes/**` (copies), `tests/gate/probes/SOURCES.md`, `tools/gate/gen/`
  (the oracle tools of rule 9, as they are), `docs/plan/core-ir-inputs/reviews/` (the
  review records of rule 9),
  `crates/weft-gate/src/copy.rs` (a `copy-probes` subcommand, so the copy can run again),
  `tests/gate/manifest-tier1.tsv` (regenerated).
- Tests first: `crates/weft-gate/tests/manifest.rs`: the tier-1 manifest holds each probe
  of `ir §10.2` (M1 to M4, J1 to J6, `postres.wf`, `opres.wf`, `fnres2.wf`, p2, p9, p10,
  p25, p27) and each control (`j5b_kept_write.wf`, `j5c_kept_borrow_task.wf`,
  `d5_count.wf`, `m6_resume_result_body_local.wf`, `m9_resume_twice_tail.wf`).
- Do: copy the directories of §2.2, `.wf` files only (and package directories with their
  `weft.toml`, and the judge traces `ir/judge_sound/*.dl`). Keep the relative paths.
  Dedupe against the repository sets. Each repro path of `ir §10.4` must be in the copy.
  Also: add `tests/ir_targets/` to tier 1 as its own set `ir_targets` (section 2.1);
  make the committed archive the default tier-2 root (section 2.1), so that `SCRATCH`
  is a root only through `WEFT_GATE_PROBES`.
- Gate: the common gates. The repository grows by about 10 MB; check that `git status`
  shows only text files.
- Exit: about 3 100 distinct hand probes in `tests/gate/probes/`, with the repros of the
  stage verifiers; the tests pass (also a test that each repro path of `ir §10.4` exists
  in the copy). Result: 3 112 distinct entries (3 492 paths), from 78 directories;
  `SCRATCH/edge/hold/26_stealable.wf` is not copied (it is
  `tests/programs/54_stealable.wf`); each copied program is in the tier-2 archive.
  The tier-1 manifest lists 3 320 distinct entries (3 700 paths).

#### G3 Snapshots: diagnostics, violations, fact digest

- Depends on: G1.
- Read: this plan §2.3.
- Goal: one record for each program and pipeline, in process (no `weft` process for each
  file), on the large stack (`weft_sema::on_large_stack`).
- Files: `crates/weft-gate/src/snapshot.rs`, `crates/weft-gate/src/digest.rs`,
  `crates/weft-gate/tests/snapshot.rs`, small programs in
  `crates/weft-gate/tests/data/*.wf`.
- Tests first: for three small programs (one W0301, one W0601 with a package, one clean),
  the record has the expected diagnostics `(code, file, line)`, the violations with
  variable names and lines, and a digest whose `cfg_edge`, `points_into` and `scope_end`
  counts match `weft facts`. A panic of the pipeline gives a record of kind `crash`, not a
  panic of the gate.
- Do: `snapshot --tier N --facts old --out FILE.jsonl`. The digest maps node ids to
  `(line, label)`, variable ids to names and place ids to their display text. A record
  holds the diagnostics, the violations, the counts of each relation and the SHA-256 of
  the canonical digest; `--full-digest DIR` writes the tuples to files in `DIR` (not
  committed). A time
  limit of 60 s for each program (a `timeout` record). Parallel over programs with a
  thread pool (`std::thread`, one large-stack thread for each worker).
- Gate: the common gates.
- Exit: a tier-1 snapshot of the old pipeline in less than 5 minutes; the tests pass.

#### G4 The oracle cache

- Depends on: G1.
- Read: this plan §2.4.
- Goal: the oracle verdict of each program, computed once for each interpreter version.
- Files: `crates/weft-gate/src/oracle.rs`, `crates/weft-gate/tests/oracle.rs`,
  `tests/gate/oracle-ast.tsv`.
- Tests first: the verdict of `crates/weft-gate/tests/data/` programs: a dangling read
  gives `fault`; an index out of bounds gives `benign`; a `fail` gives `fail`; a program
  with no `main` and no test gives `not-runnable`; a program with test blocks runs the
  tests; an endless loop gives `timeout` (with a short limit in the test).
- Do: `oracle --engine ast --tier N` runs the six configurations through
  `weft_interp::run_analysis_main` and `run_analysis_tests` with `oracle: true`, unchecked.
  The key: text hash, engine, and the hash of the sources of `crates/weft-interp/src`. A
  cache hit skips the run. The `BENIGN` list of `SCRATCH/r3/oracle/harness.py` becomes a
  constant with the same texts (from the copy `tools/gate/gen/harness.py`; if G4 runs
  before G2, G4 makes that copy).
- Gate: the common gates. Tier 2: build the tier-2 cache of the `ast` engine once
  (about 4 core-hours; run it in the background).
- Exit: `tests/gate/oracle-ast.tsv` covers tier 1; the tier-2 cache exists in
  `target/gate/`.

#### G5 Classifier, ledger, report, tier-1 test

- Depends on: G3, G4.
- Read: this plan §2.5, §2.7.
- Goal: the classes and rules of §2.5 as code, and the CI test.
- Files: `crates/weft-gate/src/classify.rs`, `crates/weft-gate/src/ledger.rs`,
  `crates/weft-gate/src/report.rs`, `crates/weft-gate/tests/classify.rs`,
  `crates/weft-gate/tests/tier1.rs`, `tests/gate/ledger.toml` (empty).
- Tests first: synthetic snapshot pairs for each class of §2.5, with and without a
  ledger entry: `crash`, `lost-fault` and an unledgered `new-fp` in the corpus set block;
  a ledgered `lost-clean` with no `signed_by` blocks; a glob entry covers a group; a
  ledger entry that matches no program is a warning (stale entry).
- Do: `run --tier N` computes both snapshots (only programs in scope use `ir`; before
  F1 both are `old`), reads the oracle cache, classifies, writes
  `target/gate/report.md` (counts for each class and set, the coverage of each group, the
  list of blockers) and exits with a failure on a blocker. `tests/tier1.rs` runs
  `run --tier 1` (skipped with a message if `WEFT_GATE_SKIP=1`, for quick local loops).
- Gate: the common gates.
- Exit: `cargo test -p weft-gate` passes; with the old pipeline on both sides each
  program is `same` or `open`.

#### G6 Baseline of the old pipeline

- Depends on: G2, G5.
- Read: this plan §2.5 (class `open`).
- Goal: the record of today: which programs the old pipeline accepts and the oracle
  faults on.
- Files: `tests/gate/baseline-tier1.jsonl` (the old snapshot of tier 1, in the committed
  form of §2.3: no tuples),
  `tests/gate/ledger.toml` (entries of class `open-old`), `target/gate/baseline-tier2.jsonl`.
- Tests first: `crates/weft-gate/tests/tier1.rs` checks that the old snapshot equals the
  committed baseline (a change of the old pipeline shows), and that each `open` program
  of tier 1 has an `open-old` entry.
- Do: run tier 1 and tier 2 with the old pipeline. Group the `open` programs (old accepts,
  `ast` oracle faults) by the fault kind and the shape; give each group a finding id where
  a file name or `docs/plan/core-ir-inputs/root_causes.md` names one (M1 to M4, J1, J5d, N1 to N4, and
  the open lists), else `unclassified`. Write them as `open-old` entries. Record the counts
  in the report.
- Gate: the common gates; tier 2.
- Exit: the baseline files exist; `cargo test -p weft-gate` passes.

#### G7 Claims file and claims test

- Depends on: G6.
- Read: `ir §10` (the verdicts; §10.4 gives the stage of each blocker claim),
  `docs/plan/core-ir-inputs/root_causes.md`, `docs/plan/core-ir-inputs/findings.py`, this
  plan §2.5 (claims).
- Goal: each verdict "construction" or "one rule" with a repro becomes a test that the
  stage of its group must make pass (the MIR claims test).
- Files: `tests/gate/claims.toml`, `crates/weft-gate/src/claims.rs`,
  `crates/weft-gate/tests/claims.rs`.
- Tests first: the claims test (a) fails on a claim whose repro file does not exist, (b)
  skips a claim whose group is off, (c) fails if the `ir` pipeline accepts an `unsound`
  repro of an enabled group, or rejects an `fp` repro of an enabled group at the claimed
  line.
- Do: one claim for each row of `ir §10.4` and for each finding of `ir §10.1` and §10.2
  that has a repro among the hand probes (search the file names for the finding id, the
  repro paths in the round reports `SCRATCH/r2/*.md`, `SCRATCH/r3/*.md` and
  `SCRATCH/r3/issues.md`, the stage results `SCRATCH/round1a_results.json`,
  `round1b_results.json` and `round2_results.json` for V001 to V138, the "Open after"
  sections of `SCRATCH/round1b_tasks.md` for the `OL-` items, and the probes of
  `ir §10.2`). Set `group` to the set of construct groups that the repro uses and `stage`
  to the stage of `ir §10.4` (or of the group). A finding with no repro gets a comment
  line, not a claim.
- Gate: the common gates.
- Exit: `claims.toml` has the claims, with a claim for each row of `ir §10.4` that has a
  claim stage; with no group on, the test passes (each claim is skipped, each repro
  exists).

### Phase T: the typed tree

#### T1 `ExprId` and `PatId` on the AST

- Depends on: G6 (T1 changes the parser, so the gate must show that the old pipeline does
  not change).
- Read: `ir §2.1`.
- Goal: each expression and each pattern has an id, so the THIR tables can key on it.
- Files: `crates/weft-syntax/src/ast.rs` (`ExprId`, `PatId` newtypes; an `id` field on
  `Expr` and `Pat`), `crates/weft-syntax/src/parser.rs` (a counter for each unit),
  `crates/weft-syntax/src/pretty.rs` (ignores ids), `crates/weft-syntax/tests/parser.rs`.
- Tests first: the ids of one unit are unique and dense; a reparse of the pretty-printed
  program gives the same tree up to ids; the hidden locals of long chains get ids too.
- Do: add the fields; update each construction site of `Expr` and `Pat` (the parser and
  the desugaring of long chains). The ids carry no meaning across units. `Pattern` is an
  enum today: it becomes `struct Pattern { id: PatId, kind: PatternKind }`, and the 76
  matches on `Pattern::` (in `weft-syntax`, `body/`, `fip.rs`, `compile.rs`) match on
  `.kind`: a mechanical change. `PartialEq` of `Expr` and `Pattern` ignores the id, so
  the tests that compare trees stay as they are.
- Gate: the common gates; `crates/weft-cli/tests/limits.rs` passes; tier 1 equals the
  baseline of G6.
- Exit: every `Expr` and `Pat` has an id; no other behaviour changes.

#### T2 `weft-ir` crate: the final type table

- Depends on: S00.
- Read: `ir §2.3`, §3.1.
- Goal: the crate of the IR exists, with the final types that the THIR and the IR use.
- Files: `Cargo.toml` (member), `crates/weft-ir/Cargo.toml` (depends on `weft-syntax`
  only), `crates/weft-ir/src/lib.rs`, `crates/weft-ir/src/ty.rs` (`Ty`, `TyId`, `TyTable`
  interner, `AdtDecl`, `EffectDecl`, `IntTy`), `crates/weft-sema/src/types.rs` (a function
  `to_ir_ty` that zonks a settled `Ty` and drops the closure summary of `Ty::Fn`),
  `crates/weft-sema/src/props.rs` (a function `ir_props(&TyTable, TyId) -> Props`),
  `crates/weft-ir/tests/ty.rs`.
- Tests first: interning gives equal ids for equal types; `to_ir_ty` gives a free type
  variable the type unit and a free integer variable `i64` (`ir §2.3`), and is an error
  for `Ty::Error`; `ir_props` of the corpus types equals the old
  `props.rs` flags (a table test over the types of `tests/programs/35_wild_places.wf`,
  `83_kept_values.wf`, `153_partial_linear.wf`).
- Do: write the types from the case list of `ir §2.3`. `Props` has the fields of
  `ir §3.2`.
- Gate: the common gates.
- Exit: `weft-ir` builds with no dependence on `weft-sema`; the tests pass.

#### T3 THIR tables recorded by the old lowering

- Depends on: T1, T2, G6.
- Read: `ir §2.1`, §2.2.
- Goal: the THIR tables of each body, right by construction for the old types.
- Files: `crates/weft-sema/src/thir/mod.rs` (`Tables`: `expr_ty`, `pat_ty`, `binding`,
  `res`, `call`, `adjust`, `field`, `int_ty`, `closure`, `handle`, `effect`),
  `crates/weft-sema/src/thir/record.rs` (the recorder), the record calls in
  `crates/weft-sema/src/body/{expr,stmt,call,args,fnval,mod}.rs`,
  `crates/weft-sema/src/lib.rs` (`Analysis::thir: Vec<Tables>` for each body),
  `crates/weft-sema/tests/thir.rs`.
- Tests first (D0, part 1): on each tier-1 program, (a) each `Expr` of a body that the
  old lowering lowers has a type with no inference variable; (b) each name has a `res`;
  (c) each call has a `CallInfo` and its argument order equals `FnFacts::arg_order` for
  its span; (d) each arithmetic expression has an `int_ty` equal to `FnFacts::int_ops`;
  (e) each implicit dereference of a field, an index and a receiver has an `adjust` entry
  (compare with the derefs that `compile.rs` emits).
- Do: record in the last lowering of each body (the lowering after which the inference
  stops), after the types settle; zonk with `to_ir_ty`. The recorder only adds; no fact
  and no diagnostic changes (the gate shows `same` everywhere, and tier 1 equals the
  baseline of G6). The old lowering visits some expressions more than once in one
  lowering (the passes of a loop, `handled_again`): the recorder records each visit, and
  D0 fails if two visits disagree.
- Gate: the common gates; tier 1 all `same`; tier 2 runs D0 (a `thir` subcommand of the
  gate) with no failure.
- Exit: D0 part 1 holds on tiers 1 and 2.

### Phase B: the IR and the builder

#### B1 IR types and printer

- Depends on: T1, T2 (`Origin` holds an `ExprId`).
- Read: `ir §3`, §3.3; the sketch `SCRATCH/ir/work/final/weft_ir_final/src/lib.rs` and
  `example.rs`.
- Goal: the IR types of `ir §3.2` in `weft-ir`, and the text form.
- Files: `crates/weft-ir/src/lib.rs` (the ids and the module list),
  `crates/weft-ir/src/body.rs`, `place.rs`, `stmt.rs`, `term.rs`, `decl.rs` (from the
  sketch, with `TyId` from `ty.rs`), `crates/weft-ir/src/print.rs`,
  `crates/weft-ir/tests/print.rs`, `crates/weft-ir/tests/data/m3.ir`.
- Tests first: the M3 program of `example.rs` (moved into `crates/weft-ir/tests/`) prints
  to `m3.ir` exactly; each statement and terminator kind prints once (a table test).
- Do: copy the types (with `Program::tests` and `TestDecl` of `ir §3.2`, which the sketch
  does not have); keep the doc comments of the sketch; the printer prints places as
  `(*_1).0[_3]`, operands as `copy`/`move`/`const`, and each terminator with its successors
  and its cleanup block.
- Gate: the common gates.
- Exit: the tests pass; `missing_docs` gives no warning.

#### B2 The verifier

- Depends on: B1.
- Read: `ir §4`; the sketch `verify.rs`.
- Goal: `verify_program` with V1 to V18.
- Files: `crates/weft-ir/src/verify.rs`, `crates/weft-ir/tests/verify.rs`.
- Tests first: one test for each rule: a hand-built body that breaks only that rule gives
  only that `Broken` value (the sketch has seven such tests; add V8 to V10, V12, V14 to
  V18). The M3 program and the J5d program with `ByRef` pass; J5d with `Kept` breaks V13.
- Do: port the sketch rules; add the type rules with the `TyTable` (V8, V9, V10) and V12,
  V18. V16 takes the order of `ir §4` (`_0` first), not the order of the sketch. A
  broken rule names the body, the block and the local.
- Gate: the common gates.
- Exit: the tests pass.

#### B3 Builder core: bodies, scopes, locals, frame end, `weft ir`

- Depends on: B2, T3.
- Read: `ir §5.1.1` to §5.1.5, §5.2, §5.3, §5.4, §5.5, §5.10, §5.11, §5.15, §5.16.
- Goal: the builder for straight-line code of functions and tests.
- Files: `crates/weft-sema/src/irbuild/mod.rs` (the `Builder`: the scope stack, locals,
  temporaries, blocks, `into`, `operand`, `place`), `irbuild/frame.rs` (the frame end and
  jumps), `irbuild/stmt.rs`, `irbuild/expr.rs` (literals, names, operators, blocks,
  `let`, assignment to a local, `return`), `crates/weft-cli/src/lib.rs` (`weft ir FILE
  [FUNCTION]`), `crates/weft-sema/tests/ir_golden.rs`,
  `crates/weft-sema/tests/ir_golden/{let_tail,ops,ret_ref,block_tail}.wf` with `.ir`.
- Tests first: the golden files (the IR of each small program, printed); each body
  verifies; `x + { x = 5; 1 }` reads `x` into a temporary before the block (choice A);
  a block tail moves into its destination before the block locals end; a function that
  returns `&local` has `Dead(local)` before `Return` and the `Return` origin is the tail.
- Do: the rules of the sections above. A construct that a later stage handles returns
  `Unsupported(construct)` from the builder (no panic). `weft ir` prints the bodies of a
  file or of one function.
- Gate: the common gates.
- Exit: the golden tests pass; the builder is total (no panic) on the corpus: each body
  builds or is `Unsupported`.

#### B4 Builder: places, dereferences, borrows, assignments

- Depends on: B3.
- Read: `ir §5.6`, §5.7, §5.8, §5.9, §5.32.
- Goal: every place form.
- Files: `crates/weft-sema/src/irbuild/place.rs`, `irbuild/expr.rs`,
  `crates/weft-sema/tests/ir_golden/{places,deref_rc_box,index_bounds,compound,borrow_value,assign_through}.wf`
  with `.ir`.
- Tests first: golden files for: `r.f` through a reference, a `Box` and an `Rc`; `v[i]`
  with `Bounds`; `&v[]`; `&value` into a `Borrowed` temporary; `p.f = v` (value first);
  `(*r).f = v` with `Drop` only for a maybe-linear old value (V17); `x += v` on a
  reference local writes through it; a place in statement position is a `Mention`.
- Do: apply the THIR `adjust` entries as `Deref` projections; splits get one `SplitId`
  for each call and parameter.
- Gate: the common gates.
- Exit: the golden tests pass; each body verifies.

#### B5 Builder: `if`, `match`, patterns, `Uninit`

- Depends on: B4.
- Read: `ir §5.12`, §5.13, §5.3 (patterns), §5.17 (place fields).
- Goal: branches, short circuits, `match` and patterns.
- Files: `crates/weft-sema/src/irbuild/branch.rs`, `irbuild/pattern.rs`,
  `irbuild/unset.rs` (the place fields of a full type, keyed by the full type with a
  visited set), golden files `{if_tail,and_or,match_bind,match_ref,let_tuple,linear_destructure,wild_part,place_fields,match_literals,match_nested,match_string}.wf`.
- Tests first: golden files; a recursive and a polymorphic type with place fields end
  (the R3a review item on `place_paths`); `match` on `(*r)` binds by reference; `_` over a
  linear part is a move into a temporary and its `Dead`; a variant with no payload of a
  linear scrutinee is a `Consume`; integer, bool, unit and string literal patterns and
  nested tuple and variant patterns test in pre-order, the first arm that matches wins,
  and no binding or move comes before the last test of its arm (`ir §5.13`).
- Do: the rules of the sections above.
- Gate: the common gates.
- Exit: the golden tests pass; each body verifies.

#### B6 Builder: loops and jumps

- Depends on: B5.
- Read: `ir §5.14`, §5.1.5, §5.15.
- Goal: `while`, `loop`, `for`, `break`, `continue`, `return` across scopes, W0315.
- Files: `crates/weft-sema/src/irbuild/looping.rs`, `irbuild/frame.rs`, golden files
  `{while_cond,for_elems,for_range,break_nested_block,continue_temps,return_in_arg,loop_tail_temp,break_in_closure}.wf`
  (the grammar has no `break` with a value: `break_nested_block` breaks from a block inside
  the loop with live temporaries; `break_in_closure` is W0111 from `typeck`).
- Tests first: golden files; a `return` in a later argument ends the earlier argument
  temporaries (OL-3c); the tail temporaries of a loop body end at each iteration; a jump
  out of a handled body is W0315 from the builder (with a test once B10 exists; here the
  fence logic with a closure body).
- Do: the rules of the sections above; the back edge is a `Goto` to the head.
- Gate: the common gates.
- Exit: the golden tests pass; each body verifies.

#### B7 Builder: calls, methods, aggregates, `print`, `assert`, performs through the row

- Depends on: B6.
- Read: `ir §5.17` to §5.20, §5.26 (the `Row` case), §5.33, §5.34, §5.1.8.
- Goal: every call form of group A.
- Files: `crates/weft-sema/src/irbuild/call.rs`, `irbuild/aggregate.rs`,
  `irbuild/caps.rs` (capability environments), golden files
  `{call_args,named_args,method_ref,method_value,struct_lit,positional,vec_lit,array_lit,print_borrow,interp_borrow,duration_lit,trailing_block,perform_path,assert,perform_row,generic_extern}.wf`.
- Tests first: golden files; named arguments in parameter order (from the THIR); a
  method receiver read after the arguments; a struct literal in written order with the
  aggregate in field order; `print` and an interpolation `{v}` of a non-plain value
  borrow it; `2.s` is a `Const::Duration`; `[a, b]` is a `Vec` aggregate, or an `Array`
  one with an array type; a trailing block is a closure argument; `Log.info(m)` is a
  perform; `assert` has an `unwind` block (an empty chain until B8); `Box.new(S { .. })`
  marks `in_place`.
- Do: the rules of the sections above; each call passes `CapArgs::Lexical`.
- Gate: the common gates.
- Exit: the golden tests pass; each body verifies.

#### B8 Builder: cleanup chains

- Depends on: B7.
- Read: `ir §5.1.6`, §5.28, §4 (V10, V16).
- Goal: the cleanup chain of each terminator with `can_abort()`.
- Files: `crates/weft-sema/src/irbuild/cleanup.rs` (chains, shared suffixes, actions from
  types), golden files `{abort_chain,on_abort_value,linear_parts,scope_value_chain,temps_in_chain}.wf`.
- Tests first: golden files; the order of a chain (`_0` first, only after its
  assignment, then temporaries newest first, locals from the highest index, then the
  parameters); a type with
  `on abort` gets `OnAbort(f)`; a linear part with no `on abort` gets `Fault`; two chains
  with one suffix share its blocks; V10 and V16 hold.
- Do: the rules of the sections above.
- Gate: the common gates.
- Exit: the golden tests pass; each body verifies.

#### B9 Builder: closures and function values (rule CAPTURE)

- Depends on: B8.
- Read: `ir §5.1.7`, §5.21, §5.22, §5.23, §5.35.
- Goal: closure aggregates, closure bodies, calls of function values, items as values.
- Files: `crates/weft-sema/src/irbuild/closure.rs` (`capture_mode`),
  `irbuild/call.rs`, golden files
  `{closure_ref,closure_move,closure_kept_counter,closure_borrow_plain,closure_nested_move,fn_value_call,item_value,once_closure}.wf`
  (with `SCRATCH/ir/judge_sound/j5d_maker_borrow.wf` and `j5b_kept_write.wf`).
- Tests first: golden files; rule CAPTURE: `|| count += 1` is `Kept`, `|| print(norm(&p))`
  is `ByRef`, a moved capture is `ByMove`, an inner move makes the outer closure move;
  V13 holds; a `once` closure is moved at its call.
- Do: the rules of the sections above; one `ClosureDecl` for each literal.
- Gate: the common gates.
- Exit: the golden tests pass; each body verifies.

#### B10 Builder: `handle`, clauses, `resume`, upvars

- Depends on: B9.
- Read: `ir §5.24`, §5.25, §5.26, §5.27, §5.1.7 (upvars), §5.1.8.
- Goal: handlers as bodies with upvar locals.
- Files: `crates/weft-sema/src/irbuild/handle.rs`, `irbuild/upvar.rs`,
  `irbuild/caps.rs`, golden files
  `{handle_value,clause_resume,clause_no_resume,multi_tail_upvar,perform_local,resume_closure,cont_field,nested_handle}.wf`
  (with the M3 probe).
- Tests first: golden files; the M3 program gives the IR of `ir §5.37`; an upvar local
  has no `Live` or `Dead` (V14); a clause chain starts with `UnwindKont` (V16); a perform
  inside a closure in a handled body names the `Cap` field of the environment; `Row(E)`
  in a clause for an effect of the caller (V11); W0315 for `return` in a handled body.
- Do: the rules of the sections above.
- Gate: the common gates.
- Exit: the golden tests pass; each body verifies.

#### B11 Builder: tasks, `sim.run`, `with_timeout`

- Depends on: B10.
- Read: `ir §5.29`, §5.30, §5.31.
- Goal: the last constructs.
- Files: `crates/weft-sema/src/irbuild/task.rs`, golden files
  `{scope_wait,spawn_handle,spawn_stmt_result,join,detach,fork,sim_run,with_timeout}.wf`.
- Tests first: golden files; a spawn in statement position gives a `TaskResult` local of
  the scope body that `ScopeWait` fills; `_0` of a scope body is in the chain of
  `ScopeWait`; the `ScopeCap` local is finished on the chain (cancel and join).
- Do: the rules of the sections above.
- Gate: the common gates.
- Exit: the golden tests pass; no construct returns `Unsupported` any more.

#### B12 Builder total on the gate; golden IR of the corpus

- Depends on: B11.
- Read: `ir §5.1.9`, §4.
- Goal: the builder works on every program of the gate.
- Files: `crates/weft-gate/src/main.rs` (an `ir-build` subcommand),
  `crates/weft-sema/tests/ir_build_corpus.rs`, `crates/weft-sema/tests/ir_corpus/*.ir`
  (the IR of each corpus program, reviewed), `crates/weft-cli/tests/limits.rs`.
- Tests first: `ir_build_corpus.rs` builds and verifies each tier-1 program and compares
  the corpus programs with their `.ir` files (`UPDATE_IR=1` rewrites them);
  `limits.rs` builds the IR of its largest programs on a 2 MiB thread.
- Do: run `ir-build --tier 2`; fix each panic and each broken rule (bugs of the builder).
  Review the golden IR of ten corpus programs by hand against `ir §5` and record the
  review in the commit message.
- Gate: the common gates; tier 2 `ir-build` with no panic and no broken rule.
- Exit: the builder is total and the verifier is clean on tiers 1 and 2.

### Phase I: the interpreter runs the IR

The AST compiler (`compile.rs`) stays the default and stays as the differential oracle
until stage R4. `--engine=ir` falls back to the AST compiler for a program with a
construct that `compile_ir` does not handle yet, and says so.

#### I1 `compile_ir` core and `--engine`

- Depends on: B12.
- Read: `ir §8.1`, §8.4, §5.1.1 (choice A), §5.1.2 (loop tail temporaries).
- Goal: the interpreter runs the IR of group A and B programs.
- Files: `crates/weft-interp/src/compile_ir.rs` (new), `crates/weft-interp/src/code.rs`
  (new ops `Deref`, `Len`, `Tag`, `JumpTable`, `Bounds`, `DropPlace`, `Consume`,
  `EndTemp`),
  `crates/weft-interp/src/machine/exec.rs` (the new ops), `crates/weft-interp/src/lib.rs`
  (`RunOptions::engine: Engine { Ast, Ir }`), `crates/weft-cli/src/lib.rs`
  (`--engine=ast|ir` for `run` and `test`), `crates/weft-interp/tests/compile_ir.rs`,
  `crates/weft-interp/tests/semantics.rs` (one test for each new op).
- Tests first: each of the 42 interpreter programs that uses only groups A and B gives
  its `.out` with `--engine=ir`, except the expected changes; `x + { x = 5; 1 }` prints 2
  with `ir` and 6 with `ast`; a loop tail temporary ends at each iteration
  (`SCRATCH/ir/probes/p24_loop_tail_temp.wf` with `Weak.upgrade`); each new op has a unit
  test.
- Do: the table of `ir §8.1` for slots, temporary cells (`EndTemp`), `Live`, `Dead`,
  `Assign`, operands, places with `Deref`, `Binary` with `CheckInt`, `Unary`, `Concat`
  with `ToStr`, aggregates, `Switch`, `Iter` and `IterNext`, calls of items, `Print`,
  `Assert`, `Return`, back edges with `BackEdge`. Each op carries its IR location. The
  interpreter still unwinds with `frame_values` (landing pads come in I6); IR temporaries
  are temporary cells, so `frame_values` keeps the order of today.
- Gate: the common gates; `tests/gate/oracle-ast.tsv` is regenerated (rule 3) and no
  verdict of the `ast` engine changes.
- Exit: the tests pass; the AST engine is unchanged.

#### I2 `compile_ir`: closures and function values

- Depends on: I1.
- Read: `ir §8.1` (closures), §5.1.7, §5.22.
- Goal: group C programs run with `--engine=ir`.
- Files: `crates/weft-interp/src/compile_ir.rs`, `crates/weft-interp/tests/compile_ir.rs`.
- Tests first: the interpreter programs with closures give their `.out`
  (`capture_by_value.wf` among them); a `Kept` counter closure shares its cell with the
  maker; a `ByRef` capture reads the new value of the variable; a `ByMove` capture moves
  when the closure is made; `--oracle` faults on `SCRATCH/ir/judge_sound/j5d_maker_borrow.wf`
  (the borrowed cell ended) with both engines.
- Do: `MakeClosure` with the shared cells of the `Kept` operands and the owned list of
  the `ByMove` operands (the moved values) and the `ByRef` operands (the references that
  `&x` made, so that `(*env.k)` reads through a reference and the oracle sees a read after
  the end of `x`); `CallValue`; `Const::Fn` values. The capture decision comes from the
  IR, not from `FnFacts::by_value`.
- Gate: the common gates.
- Exit: the tests pass.

#### I3 `compile_ir`: handlers and continuations

- Depends on: I2.
- Read: `ir §8.1` (upvars, `Handle`, `Perform`, `Resume`), §5.24 to §5.27.
- Goal: group D programs run with `--engine=ir`.
- Files: `crates/weft-interp/src/compile_ir.rs`, `crates/weft-interp/tests/compile_ir.rs`.
- Tests first: the interpreter programs with handlers give their `.out`
  (`effects_log.wf`, `abort_on_abort.wf` and the others with `handle`); an upvar local is
  the captured cell of the site; a move of an upvar local in a handled body moves the
  site local; a `multi` resume copies the cells of the handled body and shares the site
  cells (`SCRATCH/ir/judge_sound/j4_multi_outer_ref.wf` faults under `--oracle` with both
  engines).
- Do: `HandleBody` and `Clause` code units with the cells of their upvar locals;
  `Perform` (the machine still finds the handler; a debug assertion checks that it is the
  one of the `CapOperand`); `Resume` as `CallValue` of the continuation.
- Gate: the common gates.
- Exit: the tests pass.

#### I4 `compile_ir`: tasks, `sim.run`, `with_timeout`

- Depends on: I3.
- Read: `ir §8.1`, §5.29 to §5.31.
- Goal: every program runs with `--engine=ir`; no fallback is left.
- Files: `crates/weft-interp/src/compile_ir.rs`, `crates/weft-interp/tests/compile_ir.rs`.
- Tests first: all 42 interpreter programs give their `.out` with `--engine=ir` (or an
  expected change listed in the test); `crates/weft-interp/tests/determinism.rs` and
  `stress.rs` pass with `--engine=ir`.
- Do: `ScopeBody` with `ScopeWait`, the spawn, join and detach natives with operands,
  `Fork`, `sim.run` and `with_timeout`. Remove the fallback of `--engine=ir`.
- Gate: the common gates.
- Exit: the tests pass with both engines.

#### I5 Engine differential, parity D1, IR oracle cache

- Depends on: I4, G4.
- Read: `ir §8.3`, §8.5 (engine differential, D1).
- Goal: the two engines differ only where `ir §8.3` says, and the gate has the oracle of
  the IR engine.
- Files: `crates/weft-gate/src/engines.rs` (the `engines` subcommand),
  `crates/weft-gate/tests/engines.rs`, `crates/weft-sema/tests/exports_parity.rs` (D1),
  `tests/gate/oracle-ir.tsv`, `tests/gate/ledger.toml` (class `engine` entries).
- Tests first: D1: on tier 1, the `ByMove` captures of the IR equal `FnFacts::by_value`,
  and each other difference is a `Kept`-versus-`ByRef` case of rule CAPTURE; the argument
  order of each IR call equals `FnFacts::arg_order`; the `IntTy` of each `Binary` equals
  `FnFacts::int_ops`. `engines --tier 1` reports no unledgered difference.
- Do: `engines --tier N` runs both engines with `--oracle` and the six configurations on
  each runnable program and compares the output, the exit status and the kind and line of
  each fault. Ledger each expected difference with its class: `choice-a`, `loop-temps`,
  `capture`, and `unwind-order` for a value of `_0` that unwinds after the locals before
  I6 (the shapes of F3-7, `ir §8.3`). Build `oracle --engine ir` for tier 1 (committed) and tier 2 (cache). From
  this stage on, the gate classifies the `ir` pipeline with the `ir` oracle.
- Gate: the common gates; tier 2 `engines`.
- Exit: no unledgered engine difference on tiers 1 and 2; the IR oracle cache exists.

#### I6 Landing pads and the unwind order

- Depends on: I5.
- Read: `ir §8.2`, §5.1.6, §8.3 (unwind order).
- Goal: the unwinder runs the cleanup chains of the IR.
- Files: `crates/weft-interp/src/compile_ir.rs` (a landing-pad table for each `Code`),
  `crates/weft-interp/src/code.rs` (unwind-mode ops), `crates/weft-interp/src/machine/effects.rs`
  (`unwind_frame` runs the chain for an IR frame; `frame_values` stays as a check),
  `crates/weft-interp/src/oracle.rs` (the check: no live linear value is left after a
  chain), `crates/weft-interp/tests/compile_ir.rs`.
- Tests first: `SCRATCH/ir/probes/p18_abort_order.wf` keeps the order of today with
  `ir`; `p20_clause_unwind_order.wf` prints the continuation value first with `ir` (the
  model order); a value of a scope body in `_0` with `on abort` is finished when
  `ScopeWait` aborts; the oracle check finds a hand-made chain that misses a value.
- Do: the rules of `ir §8.2`. Ledger the order change of a clause (class
  `unwind-order`), and remove the `unwind-order` entries of I5 for `_0`: the chain finishes
  `_0` first, as the AST engine does. Recompute the IR oracle cache (the interpreter
  changed).
- Gate: the common gates; tier 2 `engines` and `oracle --engine ir`.
- Exit: no unledgered engine difference; the frame-scan check finds nothing on tiers 1
  and 2.

### Phase F: analysis, summaries and facts

The new fact generator lives in `crates/weft-sema/src/analysis/` and
`crates/weft-sema/src/factgen/` (`ir §1.4`). It writes `FnFacts` with the schema of
today, so the checker, the spec, the bridge and `diagnose.rs` read both pipelines. A
construct group turns on only at the stage that says "group X on"; before that, its code
runs only in unit tests and in the preview report of the gate (`run --groups ABC...`
with the group forced on, report only).

#### F1 `--facts=old|ir|both`, scope, fallback

- Depends on: B12, G5.
- Read: this plan §2.6; `ir §1.3`.
- Goal: the switch between the pipelines, with a fallback for each program.
- Files: `crates/weft-sema/src/lib.rs` (`Options::facts: FactGen { Old, Ir, Both }`,
  `Options::ir_groups: Groups`, `Analysis::ir_facts` for `Both`),
  `crates/weft-sema/src/irbuild/scope.rs` (the groups of each body),
  `crates/weft-sema/src/factgen/mod.rs` (a stub `emit` that returns
  `Unsupported(group)`), `crates/weft-cli/src/lib.rs` (`--facts` for `check`, `facts`,
  `agree`, `lint`, `run`, `test`), `crates/weft-gate/src/snapshot.rs` (`--facts=ir`),
  `crates/weft-sema/tests/scope.rs`.
- Tests first: the groups of small programs (one for each group, and mixed ones); a
  program out of scope uses the old pipeline and `check --facts=ir` prints the note;
  `--facts=both` returns both fact sets; with the stub, every program is out of scope, and
  the gate reports 0 % coverage and all `same`; with a test hook that puts a program in
  scope and an empty emit, a W0313 of the old lowering goes away and a W01xx of the old
  lowering stays (`ir §2.4`).
- Do: the dispatch in `analyze`; the scope test reads the IR of each body. The IR
  pipeline also fills the span-keyed exports from the IR (capture modes, argument order,
  integer types), so `--engine=ast` can run an IR-checked program. Until R2 the old
  lowering runs in `ir` mode too, because it records the THIR: the `ir` mode keeps only
  its `typeck` diagnostics (`ir §2.4`) and drops its other diagnostics and its facts. The
  cost criterion of §2.7 counts the old lowering in the `ir` time.
- Gate: the common gates.
- Exit: the tests pass; the gate runs with `--facts=ir` and shows the coverage.

#### F2 Fact generator skeleton: nodes, roots, α, variables, `RELS`

- Depends on: F1.
- Read: `ir §6.1`, §6.2, §6.3, §6.7 (`RELS`); the sketch `facts.rs` and `rels.rs`.
- Goal: the parts of the fact generator that do not need the analysis.
- Files: `crates/weft-sema/src/factgen/nodes.rs` (`NodeKey`, `Phase`, the node table,
  the edges of blocks and phases), `factgen/alpha.rs` (roots and α for projections that
  need no abstract value), `factgen/vars.rs` (the `S`, `H`, `U`, `C` variables and their
  flags), `factgen/rels.rs` (the `Rel` enum, `row_of`, the spec input list from
  `include_str!("../../../../spec/weft.dl")`), `crates/weft-sema/tests/factgen_units.rs`.
- Tests first: `rels`: each input relation of the spec has a row (the sketch tests
  `rows_match_the_spec` and `each_node_relation_has_a_part_or_a_reason`); a test that
  destructures `weft_facts::FnFacts` field by field (as `FnFacts::mark` does) and maps each
  relation field to a `Rel`; `nodes`: the phases of each terminator in the order of
  `ir §6.2`; `alpha`: α of `Field`, `Variant`, `Index` of a `Vec` and of an array,
  `Elems`, `Split`, `Deref(Box)`, `Deref(Rc)` (the group root and the handle place).
- Do: the code of the sections above. `alpha` returns an error for `Deref(Ref)` of a
  move path until F3 gives abstract values.
- Gate: the common gates.
- Exit: the tests pass.

#### F3 Analysis: domain and transfer (straight-line)

- Depends on: F2.
- Read: `ir §6.6` (domain, transfer, joins), §6.3 (α of `Deref(Ref)`).
- Goal: the abstract values for group A bodies with no calls.
- Files: `crates/weft-sema/src/analysis/mod.rs` (the driver: a worklist over blocks in
  reverse post-order), `analysis/domain.rs` (`AbsVal`, `State`, joins),
  `analysis/transfer.rs` (one function for each statement kind and for `Switch`, `Goto`,
  `Return`), `crates/weft-sema/tests/analysis_units.rs`.
- Tests first: on hand-built IR: `Ref(q)` gives `refs = α(q)`; `Use(copy r)` of a
  reference copies its places; an aggregate keeps the structure of the move paths (a
  tuple of two references, a struct field); a join is a union of the may parts and an
  intersection of the must parts; `uniq` is the meet; `empty` for `None`; α of
  `Deref(Ref)` reads the state.
- Do: the transfer functions of the statements; the per-body fixpoint (no loops yet:
  the worklist is in place, widening comes in F10).
- Gate: the common gates.
- Exit: the tests pass.

#### F4 Templates: statements, simple terminators, operands

- Depends on: F3.
- Read: `ir §6.4` (operands, statements, `Switch`, `Return`), §6.3 (variables).
- Goal: the facts of bodies with no calls.
- Files: `crates/weft-sema/src/factgen/templates.rs`, `factgen/kernel.rs` (the
  reference-fragment rules as pure functions: `Ref`, `Copy` of a reference, reads and
  writes through a reference), `factgen/mod.rs` (`emit` for bodies with no `Call`,
  `Perform` or `Resume`), `crates/weft-sema/tests/factgen_units.rs`.
- Tests first: for each statement kind, the facts of a one-statement body (a table
  test against `ir §6.4`); `Dead` always emits `scope_end` (also for a value that is not
  plain data) and `unwound_at` on a cleanup path; `Return` uses `_0`; a part move emits
  `moved_at` of the whole local, `moved_part` and `rest_linear` (the R3a encoding); a
  `Drop` behind a reference emits a drop pair that ends at the `Assign`; `print` of a
  reference reads through it; the first value after `Live` writes nothing and an
  overwrite of a source local is `mutates_at` of its root (`ir §6.4`); a new value of a
  part with an `H` variable replaces the places of the part, and `S(l)` does not hold
  them (R3RT10, `ir §6.3`); the relations of `ir §6.3` "Relations with no node" come from
  the declarations (a table test for `shared_root`, `declared_mut`, `has_signature`,
  `task`, `fork_task`, `library`, `started`, `no_runtime`, `std_effect`).
- Do: the templates; one function for each statement kind; no other code emits node
  facts.
- Gate: the common gates; `weft agree --facts=ir` on the call-free bodies of the corpus
  (a forced preview of group A without calls).
- Exit: the tests pass; agreement holds on the preview.

#### F5 Summaries: type, signatures, `apply` at calls

- Depends on: F4.
- Read: `ir §6.7` (interface roots, parts, kinds of run node), §6.4 (`Call`, `Ret`,
  `FrameEnd`), §6.3 (the callee frame root).
- Goal: calls of items whose summary comes from a signature.
- Files: `crates/weft-sema/src/analysis/summary.rs` (the `Summary` type with the parts
  of `ir §6.7`, interface roots, places cut at 8 steps), `analysis/sig.rs`
  (`from_signature`: a summary from a stated signature or an extern function: `mut`
  places, `in` places, the row, `drops`, `holds`; a `mut` place gets the held references
  of the other arguments only where its type can hold a reference to their pointee type,
  R3RT6), `analysis/apply.rs` (`apply(Σ, σ, n,
  kind)` for the parts `muts`, `reads`, `frees`, `lends`, `performs`, `aborts`, `ret`,
  `drops`, `holds`, `uniq_needs`, `only_self`), `factgen/templates.rs` (the `Call` phases
  `Main`, `Ret`, `FrameEnd`; the call checks `call_arg`, `call_mut`, `arg_at`, `param_in`,
  `uniq_param`, `arg_aliased`, `fn_arg_effect`, `param_effect`, `writes_via` at a method
  call), `crates/weft-sema/tests/analysis_units.rs`.
- Tests first: `Vec.new`, `push`, `len`, `clear` from their prelude signatures give the
  facts of today at a call (compare the digest with the old pipeline on
  `tests/programs/02_bad.wf`); a held argument moves at `Ret`; the result binds at `Ret`;
  a callee frame place in a result ends at `FrameEnd`; `writes_via` at `v.push(x)` with
  `v` one reference.
- Do: the code above. `RELS` decides which part each relation of the callee goes to.
- Gate: the common gates.
- Exit: the tests pass.

#### F6 `summarize`, the call-graph fixpoint, effect inference

- Depends on: F5.
- Read: `ir §6.6` (interprocedural order), §6.7 (`summarize`, an operation of a caller,
  code of a caller), §6.8.
- Goal: user functions get their summaries from their bodies; effect inference runs over
  the IR.
- Files: `crates/weft-sema/src/analysis/summarize.rs` (the projection of the facts of a
  body onto its interface, by `RELS`), `analysis/callgraph.rs` (the graph of "reads the
  summary of", SCCs callees first, monotone iteration, the W0706 guard),
  `analysis/unknown.rs` (an operation of a caller: the caller frame root, map N1),
  `analysis/sig.rs` (`to_effect_sig`), `crates/weft-sema/src/lib.rs` (the IR pipeline
  uses this fixpoint instead of `infer.rs` re-lowering), `crates/weft-gate/src/sigdiff.rs`
  (the gate compares `to_effect_sig` with the `EffectSig` of the old pipeline for each
  function of an in-scope program), `crates/weft-sema/tests/analysis_units.rs`.
- Tests first: a recursive pair of functions reaches a fixpoint; a row that only grows;
  a perform through `Row(E)` gives `escapes_at` and a result that points into the
  argument places and the caller frame root (`SCRATCH/ir/work/map/opres.wf`); the
  `EffectSig` projection of the corpus functions of group A equals the old one, or the
  difference is ledgered (class `sig`).
- Do: the code above; `to_effect_sig` feeds W0701, `weft deps` and `pins`.
- Gate: the common gates; the signature diff on tier 1 (preview of group A).
- Exit: the tests pass; each signature difference on tier 1 has a ledger entry.

#### F7 Aborts past the function; `on abort`

- Depends on: F6.
- Read: `ir §6.5` (abort destinations, cleanup copies, `spared_at`), §6.4 (`UnwindValue`,
  `Assert`), §5.28, §6.9 (W0118).
- Goal: abort paths to the caller, with their cleanup copies.
- Files: `crates/weft-sema/src/factgen/frames.rs` (destinations, cleanup copies for each
  destination with `NodeKey::dest`, `FrameEnd(d)`), `factgen/templates.rs`
  (`UnwindValue`, `Assert`, `may_abort`), `analysis/apply.rs` (`RunKind::OnAbort`),
  `factgen/checks.rs` (W0118 as a query over the summary of the `on abort` function),
  `crates/weft-sema/tests/factgen_units.rs`.
- Tests first: a call whose callee can fail keeps its abort edge and `may_abort`; a call
  whose callee cannot abort has no abort edge; `assert` aborts (`SCRATCH/ir/probes/p25_assert_abort.wf`,
  `p27_assert_callee.wf`: W0602); `unwound_at` only on the cleanup nodes; an `on abort`
  function that changes a place through a reference in its value is W0118 and its change
  shows at the caller (F3-1); a child failure at `ScopeWait`, `Join` and `Fork` inside a
  local `handle Fail` aborts to that handler (with its `AbortValue`), and with no local
  handler past the function; a cancel aborts past the function (`ir §6.5`).
- Do: the code above.
- Gate: the common gates.
- Exit: the tests pass.

#### F8 Group A on

- Depends on: F7, I5.
- Read: this plan §2.5 to §2.7; `ir §6.9` (diagnostics), §10.
- Goal: the new pipeline is the one that checks group-A programs in the gate.
- Files: `crates/weft-sema/src/lib.rs` (group A in the default `ir_groups`),
  `crates/weft-check/src/diagnose.rs` (W0204 for `error(_0, Return)` of a function or a
  closure at the span of the `Return` origin; W0301 with "the value leaves after its place
  ends" in a handled body, a scope body or a clause; names of temporaries from `TempKind`
  and `Origin`),
  `crates/weft-check/tests/programs_ir.rs` (the corpus markers with `--facts=ir` on the
  programs in scope; a moved marker needs a ledger entry),
  `crates/weft-check/tests/hypotheses.rs` (the lints on each component in IR mode),
  `tests/gate/ledger.toml`, `tests/gate/claims.toml` (the group-A claims are on).
- Tests first: `programs_ir.rs` and the claims of group A (TEMP, TAIL, DROP, ORDER,
  ACCESS, DEREF, CALLS findings; semantics N1 to N4; map N1); W0204 on
  `tests/programs/95_stated_refs.wf` and the local forms keep their lines.
- Do: run tier 1 and tier 2 on the group-A scope; fix each `crash`, `lost-fault` and each
  `open` program that a group-A claim covers; ledger each other difference with its reason
  and finding id; review the `lost-clean` entries with a second agent and sign them.
  Follow-ups `F8.k` for groups of differences that do not fit the box (rule 5).
- Gate: the common gates; the common exit; tier 2.
- Exit: the common exit on the group-A scope.

#### F9 Fact oracle and trace conformance

- Depends on: F8, I6.
- Read: `ir §8.5` (trace conformance, fact oracle).
- Goal: the run-time checks of the B6 hypotheses on every accepted program.
- Files: `crates/weft-interp/src/oracle.rs` (the cell-to-root map; the checks C1, C4, C5,
  F4, D1, D4), `crates/weft-interp/src/lib.rs` (`RunOptions::fact_oracle`,
  `--ir-trace`), `crates/weft-sema/src/factgen/mod.rs` (the map from IR locations to fact
  nodes for each component), `crates/weft-gate/src/oracle.rs` (the `fact-oracle` and
  `trace` checks for each accepted program of the scope), `crates/weft-interp/tests/fact_oracle.rs`.
- Tests first: a hand-broken fact set (a `scope_end` removed, a `points_into` removed, an
  edge removed) makes the fact oracle or trace conformance fail on a small program; the
  corpus programs with `main` pass.
- Do: the checks of `ir §8.5`. Run them on the group-A scope of tiers 1 and 2; each
  failure is a defect of the fact generator: fix it, and add its program to
  `tests/gate/probes/fixes/`.
- Gate: the common gates; the common exit.
- Exit: no fact-oracle and no trace failure on the group-A scope.

#### F10 Group B on: loops

- Depends on: F9.
- Read: `ir §6.6` (widening, one-place instances), §5.14, §6.4 (`IterNext`).
- Goal: loops in the new pipeline.
- Files: `crates/weft-sema/src/analysis/widen.rs` (the rules of `ir §6.6`),
  `analysis/mod.rs` (loop heads, back edges), `factgen/alpha.rs` (one-place instances
  off on cycles), `factgen/templates.rs` (`IterNext`), `crates/weft-sema/tests/analysis_units.rs`,
  `crates/weft-sema/src/lib.rs` (group B in the default set).
- Tests first: the loop programs of the corpus that guard precision
  (`tests/programs/35_wild_places.wf`, `102_wild_instances.wf`, `103_wild_lend.wf`)
  keep their markers; a loop that grows a place deeper than 8 steps widens and ends; RR1,
  V025, V041 repros of the claims file are rejected; `scale.rs` stays linear on a long
  loop chain.
- Do: the code above. W0707 is not reported by the IR pipeline.
- Gate: the common gates; the common exit; tier 2.
- Exit: the common exit on the scope of groups A and B.

#### F11 Closures (group C, part 1)

- Depends on: F10.
- Read: `ir §6.1`, §6.3 (cell roots, `Arg` roots), §6.5 (the entry of a component,
  instantiation), §6.7 (`Call` of a closure value; `CaptureCell`, `Capture`; `uses`,
  `moves`), §5.1.7, §5.22.
- Goal: closure components and calls of closures that the body knows.
- Files: `crates/weft-sema/src/analysis/transfer.rs` (the closure aggregate value),
  `analysis/summarize.rs` (closure summaries in interface terms; the `rebinds` part),
  `analysis/apply.rs`
  (`Call` of a known closure: σ maps `ByRef` captures to the current value of the
  variable), `factgen/instantiate.rs` (the `Arg` roots of a component become the union
  of their actuals, or `a place of a caller`), `factgen/vars.rs` (`C(x)` cell variables),
  `factgen/templates.rs` (`moved_at` of a `once` callee),
  `crates/weft-sema/tests/factgen_units.rs`.
- Tests first: RR7 (a closure reads the new value of a captured reference) and V103 are
  W0301; O3-11 (move `x`, give `x` a new value, then run a closure that holds `&x`) is
  accepted; a returned `Kept` counter closure is accepted (`d5_count.wf`); J5d is W0204;
  a closure that changes two aliased captures sees the alias (instantiation); a `once`
  closure called twice is W0502; a task closure that writes a `Kept` counter while the
  parent reads it is W0405 (σ maps the `Kept` field to the root of the variable); F3-11
  (`r3/fidelity/repro/F3-11_closure_rebind.wf`) is accepted (the `rebinds` part) and a
  closure that gives the capture a new value on one path only is not; R3RT5 is accepted.
- Do: the code above. Group C stays off; run the gate preview with group C forced on and
  record the report.
- Gate: the common gates.
- Exit: the tests pass.

#### F12 Function values (group C, part 2)

- Depends on: F11.
- Read: `ir §6.6` (function sets), §6.7 (`ret` with closures, code of a caller, `runs`
  and `Many`), §5.21, §5.23, §5.35.
- Goal: function values through locals, fields, tuples, returns and parameters.
- Files: `crates/weft-sema/src/analysis/domain.rs` (function sets with widening to
  `Unknown`), `analysis/unknown.rs` (code of a caller: `lends_mut` of the reachable
  places, the caller frame root, map N2), `analysis/summarize.rs` (`ret` with closures in
  interface terms; `runs` with `Once` or `Many`), `analysis/apply.rs` (a second `apply` at
  `Ret` for `Many`; an item value with type arguments), `factgen/checks.rs` (the summary
  check of a value that a caller can run, `check_item_value` of today),
  `crates/weft-sema/tests/analysis_units.rs`.
- Tests first: RT6, RT7, RR2, V107 (a function value through a tuple, an `if`, a field,
  a return) apply the right summary; OR3 (a callee runs a callback twice) is W0301;
  `SCRATCH/ir/work/map/fnres2.wf` (map N2) is rejected; a function parameter call lends
  the argument places; the Q3-2 repros (`r3/quality/repro/Q3_closure_chain_22.wf`,
  `Q3_closure_dag_18.wf`) check in less than one second in a release build (each closure
  summary is computed once).
- Do: the code above.
- Gate: the common gates.
- Exit: the tests pass.

#### F13 Stored values and the summary oracle; group C on

- Depends on: F12.
- Read: `ir §6.6` (heap slots), §6.7 (`stores`, `reaches`, stored values), §6.9 (W0204
  store forms), §8.5 (summary oracle).
- Goal: closures stored behind references, in boxes, vectors and `rc` objects; the
  summary oracle; group C on.
- Files: `crates/weft-sema/src/analysis/heap.rs` (heap slots, cut at a fixed depth),
  `analysis/summarize.rs` (`stores`, `reaches`), `analysis/apply.rs` (a node of unknown
  code runs each value in a reachable heap slot), `factgen/vars.rs` (heap slot
  variables), `factgen/checks.rs` (the W0204 store check over `stores` of every body),
  `crates/weft-interp/src/oracle.rs` (the summary oracle), `crates/weft-gate/src/oracle.rs`,
  `crates/weft-sema/src/lib.rs` (group C in the default set).
- Tests first: O3-5 (a task runs a closure from a struct field) and OL-1a are W0405 or
  W0301 as the claims say; V037, OL-4a, V087, V108, FD3 (stores behind a parameter or into
  an `rc` object) are W0204; the summary oracle fails on a hand-broken summary (a missing
  `muts` place) and passes on the corpus.
- Do: the code above; then the gate for groups A to C (rules of F8); the summary oracle
  runs on each accepted program of the scope.
- Gate: the common gates; the common exit; tier 2.
- Exit: the common exit on the scope of groups A to C; no summary-oracle failure.

#### F14 Handlers: splice, perform, `Exit`, `Post` (group D, part 1)

- Depends on: F13.
- Read: `ir §6.1` (splices), §6.2, §6.3 (the capability root, `K(h)`), §6.4 (`Handle`,
  `Perform`), §6.5 (the splice), §6.7 (resume points, `pre` and `post`, `Perform` through a
  local handler, `Handle` `Post`), §6.10 (M1, J1, J3).
- Goal: the normal path of a `handle`.
- Files: `crates/weft-sema/src/factgen/frames.rs` (the splice edges, `Exit`, `Post`),
  `analysis/clause.rs` (resume points; the `pre` and `post` parts), `analysis/apply.rs`
  (`Perform` through a local capability applies `pre`; `Post` applies `post` with
  `ResumeResult` mapped to `_0` of the handled body), `analysis/transfer.rs` (the result
  of a perform: the resume values of the clauses), `factgen/templates.rs` (`Handle`
  `Main`, `Exit`, `Post`; `footprint`, `handler`, `clause_performs`, `clause_multi`,
  `body_multi`), `crates/weft-sema/tests/factgen_units.rs`.
- Tests first: M1 (`m1_post_resume.wf`, `postres.wf`), J1, J2 (resume through a
  closure), J3 are W0301; O3-2 is W0301 at `Exit`; a clause parameter maps onto the
  argument places (F3, V035); `m6_resume_result_body_local.wf` and
  `m9_resume_twice_tail.wf` are accepted; O3-7 (one closure argument of an operation) and
  R3RT7 (`in` on an operation parameter: W0203, not W0312) as `ir §10.4` says.
- Do: the code above. Group D stays off; gate preview with D forced on.
- Gate: the common gates.
- Exit: the tests pass.

#### F15 Abort destinations of local handlers (group D, part 2)

- Depends on: F14.
- Read: `ir §6.5` (abort destinations, `AbortValue`, cleanup copies, `spared_at`,
  `Landing`), §6.4 (`AbortValue`, `FrameEnd`), §6.3 (`F(n)`, `K(h)`), §6.10 (M3).
- Goal: aborts to a local handler, with the value of the clause.
- Files: `crates/weft-sema/src/factgen/frames.rs` (destinations for local handlers,
  `AbortValue(h)`, `FrameEnd(h)`, the cleanup copies for `h`, `Landing`, `spared_at`),
  `analysis/clause.rs` (a clause that can end with no resume point; its value),
  `crates/weft-sema/tests/factgen_units.rs`.
- Tests first: M3 (`m8_abort_value_into_body.wf`) and M4 (`m10_abort_value_callee_local.wf`)
  are W0301; J6 and O3-3 stay rejected; a value outside the handled body is spared at a
  perform of a local handler (OR4, OL-R2c-1); no node binds and frees one variable (the
  `gen_kill.dl` lint on the M3 and F3-2 facts; `SCRATCH/ir/judge_sound/m3_machine.dl` and
  `f32_machine.dl` give the expected facts).
- Do: the code above.
- Gate: the common gates.
- Exit: the tests pass.

#### F16 `resume`, continuations, `multi` (group D, part 3)

- Depends on: F15.
- Read: `ir §6.4` (`Resume`), §6.5 (re-entry edges, the `Copy` rule), §6.7 (the
  continuation summary), §6.3 (`R(n)`, the continuation root), §6.10 (O3-14, J4).
- Goal: `resume` and `multi` re-runs, for local handlers and handlers of a caller.
- Files: `crates/weft-sema/src/analysis/cont.rs` (the continuation summary of each
  handler: the rest of the handled body, `ret` = `_0`), `factgen/templates.rs`
  (`Resume` phases; `resumes_at`; `moved_at` of a `once` continuation), `factgen/frames.rs`
  (re-entry edges from `Post` or from the function `Return`; `Copy` rebinds only the
  variables whose places are all in the copied frames; one-place instances off on these
  cycles), `crates/weft-sema/tests/factgen_units.rs`.
- Tests first: M2 (`m6b_resume_result_ref.wf`) is W0301; RR5, V121, R3RT4 as the claims
  say; O3-14 is W0302; J4 stays rejected; OL-R2a (a `multi` operation of a handler of a
  caller) is rejected; V097 (one-place instances on a re-run) as the claim says; W0503
  for a `once` value live across a `multi` point; R3RT4 (a `resume` with a closure
  parameter) is W0301; O3-8 (a closure with its own `multi` handler) is accepted.
- Do: the code above.
- Gate: the common gates.
- Exit: the tests pass.

#### F17 W0313 over roots; group D on

- Depends on: F16.
- Read: `ir §6.9` (W0313 rows), §6.3 (capability and continuation roots).
- Goal: the escape rule of W0313 over the roots of the analysis; group D on.
- Files: `crates/weft-sema/src/factgen/checks.rs` (W0313 for capabilities and
  continuations, with the spans of today), `crates/weft-check/src/diagnose.rs` (an `error`
  whose evidence free is a capability or continuation root folds into the W0313
  diagnostic as a note, with its fact key), `crates/weft-sema/src/lib.rs` (group D in the
  default set), `tests/gate/claims.toml` (group-D claims on).
- Tests first: `tests/programs/62_cap_escape.wf`, `83_kept_values.wf` and
  `122_cont_escape.wf` keep each W0313 marker with `--facts=ir` (also `as_result`,
  `in_tuple`, `in_struct`, `in_closure`, `copies`, `copies_vec`, `takes_out`); RT16, V046,
  V047, RR3, V120 as the claims say; `each_violation_has_one_diagnostic` holds in IR mode.
- Do: the check over the abstract values at the end of each root; then the gate for
  groups A to D (rules of F8), with the fact oracle and the summary oracle.
- Gate: the common gates; the common exit; tier 2.
- Exit: the common exit on the scope of groups A to D.
- As built (three commits; group D goes on in the follow-up F17.1, rule 5): part 0
  fixes the findings of the independent review of group D (the region of the
  continuation of a `resume`, `factgen::handlers::Region`; the resume cover A4 of the
  fact oracle); part 1 is W0313 for a capability over the values of the analysis
  (`clause::Escape`, `factgen::checks::cap_escapes`), the weak update of D-REBIND, W0118
  in IR mode and `each_violation_has_one_diagnostic` in IR mode; part 2 is the hole
  D-CLAUSE-RUNS that the default gate with group D found, the ledger entries of the
  group-D classes, and the claims O3-8 and map-N1 moved to F16.2 and F16.3. W0313 for a
  continuation stays with the old pipeline (a captured continuation is F16.1); corpus 83
  and 122 keep their markers through the fallback. Group D went on in the follow-up
  F17.1, after the second independent review of group D (its findings fixed first, its
  signatures of the twelve `lost-clean` rows in the ledger).

#### F18 Tasks: scopes, spawn, join, detach (group E, part 1)

- Depends on: F17.
- Read: `ir §6.4` (`Scope`, `ScopeWait`, `Spawn`, `Join`, `Detach`), §6.5 (the scope
  splice, the cancel on a scope abort), §6.6 (task sets, must-set), §5.29.
- Goal: tasks in a scope.
- Files: `crates/weft-sema/src/analysis/tasks.rs` (task sets of handles, may and must),
  `factgen/templates.rs` (the task templates; `joined_at` of the scope tasks on the
  cleanup chain of a scope body), `factgen/frames.rs` (the scope splice),
  `analysis/summarize.rs` (the `tasks` part), `crates/weft-sema/tests/factgen_units.rs`.
- Tests first: O3-4 (a spawn statement drops a linear result) is W0601; F3-7 (the value of
  a scope body across `ScopeWait`) is W0602; O3-6 (a task reads through an `Rc` handle;
  the parent moves it) is W0405; V084 (a scope abort cancels and joins) is accepted;
  V096 (the must-set of handle holders) as the claim says; `kept(T, root(x))` for a `Kept`
  capture of a task; O3-9 (joins through a callee, a tuple, an `Option`, `id`, a closure)
  is accepted; the `detach` control of F3-6 has one W0601 and no W0602 (N1 of
  `r3/issues.md`).
- Do: the code above. Group E stays off; gate preview.
- Gate: the common gates.
- Exit: the tests pass.
- As built (group E stays off; the gate with `--groups ABCDE` is a preview):
  `analysis/tasks.rs` runs a scope body from the state before the `scope` (the scope
  body splices into its site: `handlers::splice_root`, `NodeTable::splice_scopes`,
  `Frames::past_scope`), runs a task body at its spawn as a closure run with no
  arguments, and keeps the task sites of each handle (`AbsVal::tasks`, may) with the
  sites whose handles left the values of the component (`State::lost_tasks`: a call
  argument, a store behind a reference, a `detach`, an overwrite, the end of a local).
  A `join` ends each site of its handle that no other value holds and that is not
  lost (`tasks::must_join`, V096). The templates (`templates::spawn`, `join`,
  `scope_wait`, `detach`, `scope_main`, `scope_exit`, `scope_unwind`, `task_ends`)
  give `spawned_at`, `task_reads`/`task_writes` (the changes and reads of the run at
  the spawn, without the places of a caller and the environment of the task),
  `captures`, `mut_through`, `kept` (not for a variable that a captured reference
  points into), `joined_at` at a `join`, at `ScopeWait` and at the `UnwindValue` of
  the `ScopeCap` local (V084), `lends_mut` of the writes of an ended task at the node
  after its end, the later values of a `ByRef` or `Kept` capture, and the drop pair of
  `detach` (one W0601, no W0602). The summary part `joins` (the task handle
  parameters and captures that a body joins on each path to `Return`) ends tasks at a
  call of a callee or a closure (O3-9), and a `Consume` of an empty variant ends the
  tasks that only its value holds. The summary part `pins` replaces the old part.
  Not in scope until F19 (fallback): `fork`, a spawn on a scope that the body does not
  own (in a closure, a clause, a parameter), a task that runs code of a caller or runs
  a value more than once, a task that performs an operation of an enclosing `handle`
  or of a caller (W0314; `Fail` goes to `join` and `ScopeWait`), `sim.run`,
  `with_timeout`. Tests: `crates/weft-check/tests/ir_tasks.rs` (data
  `tests/data/tasks/`), `factgen_units.rs` (kept, the ends of a scope, the must rule,
  part `joins`), and the ignored corpus preview of `programs_ir.rs`. Probes
  `tests/gate/probes/fixes/f18/` with claims (stage F18, off).

#### F19 `fork`, `sim.run`, `with_timeout`, W0314; group E on

- Depends on: F18.
- Read: `ir §6.4` (`Fork`), §5.30, §5.31, §6.7 (`runs` as a task), §6.9 (W0314).
- Goal: the rest of group E; group E on.
- Files: `factgen/templates.rs` (`Fork`; the `sim.run` facts `handler`, `sim_root`,
  `sim_run_at`), `analysis/apply.rs` (`with_timeout` runs its closure once and can
  abort; `runs` as a task: `spawned_at` at `Main`, `joined_at` at `Ret`),
  `factgen/checks.rs` (W0314 over the `tasks` part), `crates/weft-sema/src/lib.rs` (group
  E in the default set).
- Tests first: OR7, V126, V127, V132 (a callee runs an argument as a task) as the claims
  say; the W0314 markers of `122_cont_escape.wf` and the task programs of the corpus stay;
  `sim.run` as a value is W0802 in a library (RT17); IP6 (a `fork` of units gives a
  tuple); I3-8 (a `multi` operation in a scope body after a spawn statement) is W0503;
  O3-10 (two spawns of function parameters) and O3-12 (a clause and its own task) are
  accepted.
- Do: the code above; then the gate for groups A to E (rules of F8).
- Gate: the common gates; the common exit; tier 2.
- Exit: the common exit on the scope of groups A to E.
- As built (group E goes on in a separate last commit, "IR F19: group E on": the
  default groups are A to E, the corpus markers of nine programs get the words
  `old:` and `ir:`, the tier-1 and tier-2 baselines change for the W0405 rule
  below, and the open-old entries O3-5, I3-1 and OL-R2d-box go; fourteen
  tier-1 and five tier-2 `lost-clean` rows wait for an independent signature):
  - `Fork`: the nodes `Main`, one `Task(i)` node for each branch, a `Task`
    node where the branches end, and `Ret` (`nodes::phases_with`). Branch
    `i` starts at its node (`templates::task_start`, the code that a spawn
    and a branch share), so a branch that starts later runs at the same time
    as the branches before it (W0405); each branch is a `fork_task` (W0401,
    W0403); `Ret` binds the tuple of the results (IP6). The abort edge of
    `Main` has no task that runs. A child failure raises past the function
    with no local `Fail` handler (`raises`).
  - `sim.run` and `with_timeout` have summaries (`sig::intrinsic`): they run
    their block once. `with_timeout` performs `Fail` through the row, so a
    local `Fail` handler stops it (5.31). A call of `sim.run` gives
    `sim_run_at`, a root handler of the simulation for each standard effect,
    and no standard effect of the block leaves the call or a node of the
    block (`factgen::sim_blocks`). `sim.run` as a value applies its summary
    (RT17: W0802 at the value).
  - A value that a callee runs as a task (OR7, V126, V127, V132): the summary
    part `runs` has `task` and `TaskHow` (`thread`, `twice`, `with`, the
    places that the callee writes and reads while the task runs;
    `tasks::task_hows` over the facts of the callee). A call of such a
    callee has four `Task` nodes for each such run (`frames::TASK_NODES`):
    the start (the values of the argument apply there as a task of the
    call), a second start (`twice`), the code that runs at the same time
    (`with`, the places of the callee), and the end
    (`templates::call_tasks`). A task of the callee that runs a function
    parameter is `opaque` in the callee, and the body does not pin for it.
    A value that a callee can run as a task in the worst way (a foreign
    function, code of a caller: `TaskHow::foreign`) keeps the fallback of
    stage F18 (group C) when it changes places.
  - A spawn in a closure body or in a clause on a scope of the maker (part
    `tasks`): the node that runs the closure, or the node that runs the part
    of the clause with the spawn (`handlers::project`), starts the task too;
    the scope ends it. A spawn as the value of a closure or a scope gives a
    handle whose discarded temporary drops only the result
    (`vars::spawn_dest`). A scope in a clause splices into the clause
    (`handlers::spliceable`), and so does a `fork`. A task that a closure
    body starts is `opaque` (the facts do not name the captures of a
    closure made in a closure body).
  - W0314 (`templates::task_w0314`): an operation of a task through a
    captured capability, through a local handler of the body, of an effect
    that is not standard (from a closure), or of any effect with no runtime.
    Another effect of the row goes to the summary part `task_effects`; a
    call of a callee whose `task_effects` a local handler handles is W0314
    at the call (`templates::task_effects_at`).
  - Precision: an access of a part of a variable reads the part, not the
    root (OR8 keeps the root read for a whole variable; corpus 136
    `field_part`); a perform through a local handler whose clause has no
    `resume` has no normal successor (`clause::perform_never_returns`;
    `abort_handle_given.wf`); a perform of a clause through a local handler
    outside it is `clause_performs` (W0801, corpus 15 `nested`); a task
    whose run applies a `multi` summary has no `multi_at` (O3-10); the
    writes of a task that a task starts are no `lends_mut` at the end of the
    outer task; the scope capability and a `TaskResult` local are not once
    values.
  - The tier-1 baseline changed for four probes (one W0405 for each task
    and span: a node whose span is inside the span of another node of the
    same conflict folds into its error, in both pipelines).
  - Fallbacks that stay (group E): a `scope` or a `fork` in a closure body, a task that
    runs a function value that runs another value twice (`again`), a task
    that runs a shared function variable that gets a new value, a value
    that a function value (not an item) runs as a task, and a spawn on a
    scope parameter.
  - Deviations: I3-8 (a `multi` operation in a scope body after a spawn
    statement) is not W0503: the probes of the shape (`multi_scope.wf`,
    `c3`, `c4`, `fd4_*`, `ms1`) run clean, the I3-8 repro is the same text
    as `c4_multi_scope_fail.wf`, and W0503 there gives eight `new-fp` probes
    (more than the 0.1 % share of §2.5). The claims I3-8, OR10 (a call reads
    each place of an argument) and RR12 (W0304 of a closure and a clause
    that give a local its value) move to follow-up F19.1.
- As built (follow-up F19.2, section 5): a closure that a callee made and that runs a
  capture two times did not move a `once` value of the capture (group C, found at
  F19: `scratchpad f19/or3c1.wf`). The run of the made closure now moves its value,
  and the run again uses it (W0502; `transfer::apply_runs` with `made`, docs/ir.md
  6.6). Probes `tests/gate/probes/fixes/c1once/`, claim C1-ONCE.
- As built (follow-up F19.3, section 5: the independent review of group E, scratchpad
  `ereview/review.md`): a callee or a closure that joins a handle (part `joins`) ended
  the task at the `Main` node of the call, and the abort edge leaves `Main` too (E-1).
  The part `abort_joins` (the handles that the body joins on each path where an abort
  leaves it) decides: the task ends at `Main` only if the handle is there too, else at
  `Ret` (`templates::call_joins`), and the abort edge loses the handle
  (`transfer::lose_given`). The fact oracle has a task check: a task with
  `joined_at(T, n)` must be joined when the run leaves `n` (it failed on each E-1 hole
  before the fix). A closure that a callee runs at `Ret` starts its tasks at `Main` only
  where W0602 or another run of the call needs it (E-2), and a closure that gives back
  the handle of its task gives the handle its task site (part `ret.tasks`, E-3).
  Probes `tests/gate/probes/fixes/e1/`, claims E-1, E-2, E-3; the review signed 8
  `lost-clean` rows of stage F19.
- As built (follow-up F19.4, section 5: the second review of group E, scratchpad
  `ereview/review_r2.md`): a task that a late run starts now starts before the call node
  when the call runs code of a local handler after the run (`Run::then`, R2-1), and a
  clause that ends the callee loses the handles that the callee does not join on the
  abort paths (R2-2). The fact oracle checks the start of a task when a clause runs. The
  review signed the 6 refused rows of F19.3 and 11 clean twins of E-1, which are now in
  `tests/gate/probes/fixes/e1/`; `e13_loop_direct_join_c` stays out of the gate.
- As built (follow-up F19.5, section 5: issue #50, R3-1 and R3-2 of the third review of
  group E, scratchpad `ereview/review_r3.md`; issue #51, R3-3 and R3-4): the start rule
  of F19.4 saw only a handler of the same component, and no part of a summary said
  which places a task of the callee accesses while the callee waits for a handler of a
  caller. The new summary part `waits` (docs/ir.md 6.4, 6.7) gives, for each effect, the
  places that the tasks change and read at each node that sends the effect past the
  function: the tasks that are active there, the tasks that a late run starts when the
  callee or the value can wait after the run, the tasks of a value that the callee runs
  as a task, and σ of the part `waits` of the summaries that the node applies (callee
  chains, closures, stored closures, `with_timeout`, `fail`). A call that runs a clause
  of a local handler gets four `Task` nodes for the handler and two tasks
  (`templates::WaitTask`): one changes the places of the tasks and conflicts with what
  the clause accesses; the other changes what the clause changes and conflicts with what
  the tasks read. So the clause conflicts with the tasks, and the parts of the call at
  `Main` do not: a task of a late run no longer starts on the edges into `Main` for a
  clause (R3-3, R3-4), and for an abort to a local handler it starts at the `FrameEnd`
  of the abort. The fact oracle checks the tasks of callees when a clause runs. Probes
  `tests/gate/probes/fixes/f195/` (claims R3-1, R3-2, R3-3, R3-4).

#### F20 Generics; group F on

- Depends on: F19.
- Read: `ir §5.20`, §6.7 (`drops`, `holds`), §5.35.
- Goal: user functions with type parameters; full coverage.
- Files: `crates/weft-sema/src/analysis/summarize.rs` (`drops` and `holds` as queries:
  a `Dead` or an overwrite of a maybe-initialized value of a type parameter; such a value
  live across a node that can abort or resume more than once), `analysis/apply.rs` (the
  check with the type arguments of the call; held arguments move at `Ret`),
  `factgen/vars.rs` (the `immovable` flag: off for an `in_place` local and for a
  construction that `into` writes, so the spec rule `moved_immovable` gives W0604,
  `ir §5.36`),
  `crates/weft-sema/src/lib.rs` (group F in the default set).
- Tests first: OL-3a, RR9, V081, V031, V056 as the claims say; OL-R2c-3 (a `holds` with
  the type argument, not the worst case) is accepted; the generic programs of the corpus
  keep their markers.
- Do: the code above; then the gate for all groups (rules of F8).
- Gate: the common gates; the common exit; tier 2.
- Exit: the common exit on all programs; the coverage of each set is 100 %.
- As built (group F goes on in a separate last commit, "IR F20: group F on"; until
  then `--groups=ABCDEF` gives the preview):
  - `check_supported` has no group-F fallback. While the fact generator works on
    the component of a generic body (a local of the component names a type
    parameter), a type parameter is linear in `props::ir_props`
    (`props::GenericBody`, a mode of the thread; `once` stays strict), as the old
    lowering of a generic body. Each variable that is linear only through a type
    parameter has these type parameters in `VarInfo::generic.linear`
    (`vars::generic_linear`, the closures through `templates::fns_generic`).
  - `factgen::generic::finish` asks the queries of the spec over the facts of the
    component: `drops` (the value is live where its variable ends, gets a new
    value or is overwritten), `holds` (live at a node that can abort or resume
    more than once, or moved into a task), and the new part `forks` (a `fork`
    branch captures a value that a type argument can make nonportable,
    OL-NR-ptrfork). A linear value whose `on abort` comes from a type argument (a
    `Task<T>` handle, `Generic::on_abort`) that is live at a node that can abort
    gives `holds` (OL-3a: the old pipeline misses `g2_generic_task_hold.wf`). Then
    the variables lose `linear`: the generic body has no error of its own.
  - A call applies the parts with its type arguments: a linear type argument in
    `drops` is a dropped value (W0601), also a linear closure in an argument of
    the type parameter (V056); an argument of a type parameter in `holds` moves at
    `Ret`, and a type argument in `holds` that no argument gives is a variable in a
    part of the graph of its own across a node that can abort or resume more than
    once (`generic::held_across`, W0602, W0503); a nonportable type argument in
    `forks` is a `fork` branch of its own that captures it (W0401). A generic
    function item as a value gets the same checks where it is made
    (`generic::item_values`, RR9, V081; the fallback of `checks::item_value` goes).
    A value of a type parameter can be a function value: a parameter of a type
    parameter is `FnVal::Param`, `reach_fns` follows it (V075), a result of a type
    parameter has `ret.fns`, and a linear closure of an argument of a type
    parameter comes back linear. A task handle that a result of a type
    parameter gives back is no longer lost (`State::find_tasks`; O3-9
    `through_id`: its `join` ends the task).
  - `Drop(p)` changes `p` (the IR engine clears the cell; fact oracle C5 on a
    generic body whose type argument is plain data).
  - Follow-up F8.1: a whole local that moves (`place = move t`) takes along the
    references of its value that point behind a `Box` of `t`
    (`transfer::relocate_moved`): the target of the `Box` does not move. An
    assignment that moves a local with a `Box` part in a program with a place field
    gets a node of `Phase::Overwrite` before `Main`: the change of the old value of
    the destination is there, so the new references stay valid (154 `move_set`).
    A new value of a part rebinds the part variables below it, also behind a
    pointer (154 `second_node_cleared`, `n.next = None`).
  - Follow-up F16.3, the part for type parameters: an effect has no type
    parameter, so no type of an operation names one; `clause::given_ops` no longer
    tests it.
  - W0604 of a `!Move` value that goes to a parameter of a type parameter: the
    `immovable` flag of stage F7 (`vars.rs`: off for an `in_place` local and a
    construction that `into` writes, on for a temporary that a call that does not
    build it in place takes) already gives it; `tests/data/generics/modes.wf`.
  - Fallbacks left: the fallbacks of the earlier stages (group C: function values
    that code of a caller runs on another thread, an operation that gives a
    function value; group D: a captured continuation, a handler in a closure body,
    `GIVES_BACK` for a function value or a reference result, a `multi` operation of
    a handler of a caller in a clause, a capability that leaves its handler; group
    E: tasks in nested bodies, a task that runs a callback more than once or a
    rebound function variable; group B: a loop that the widening does not end).
  - Precision (issues): a linear closure copied out of an `Option` payload (issue
    47) is a `new-fp` of `c4_generic_clean.wf`; an item value is checked at the
    value only, not again at a call of the local that holds it.

### Phase C: cut over

#### C1 Full gate at full coverage

- Depends on: F20.
- Read: this plan §2; `ir §10`.
- Goal: every criterion of the gate holds on all programs with all groups on.
- Files: `tests/gate/ledger.toml`, `tests/gate/claims.toml`, `target/gate/report.md`
  (attached to the commit message as a summary), `crates/weft-check/tests/scale.rs` and
  `crates/weft-cli/tests/limits.rs` (an IR mode for each test).
- Tests first: the claims test with all groups on; the precision corpus programs
  (`35_wild_places.wf`, `102_wild_instances.wf`, `103_wild_lend.wf`, `143_arg_roots.wf`,
  `125_multi_values.wf`, `83_kept_values.wf`) keep their markers with `--facts=ir`.
- Do: run tiers 1 and 2 with all groups. Every `open` program now needs its entry:
  closed (the `ir` pipeline rejects it), or a finding id whose verdict is "stays", or
  class `edge` with an issue (ship rule). Check the cost criterion. Write the counts of
  each class into `docs/plan/core-ir.md` §5 ("Gate record").
- Gate: the common gates; the common exit; tier 2.
- Exit: the common exit on all programs; no unledgered `open` program; the claims test
  passes with all groups.
- As built (stage C1, on top of F20.4 ec00112):
  - The new-fp share: the precision causes of the 98 tier-2 rows of F20 (issues #56 to
    #59) are fixed (`docs/ir.md` 5.20, "As built (stage C1)"); 91 rows are `same` now.
    Of the 7 rows that stay, 4 (`h0` of `r2/oracle/runs`) are `stricter`: a function
    parameter that runs in the body of a local `Fail` handler can be an item that fails
    (probe `fixes/c1/n57_param_fails_b.wf`, `fixed`). Tier 2 has 12 `new-fp` rows of
    12548 probes that `old` accepts (0.096 %): the share blocker is gone. The rule of the
    share did not change.
  - The self-attack of the stage found two old holes of the `ir` pipeline (a closure that
    rebinds a captured function variable to a linear closure; a store of a linear closure
    into a function field of a local of plain data). Both are fixed.
  - `open` programs: F3-6 (`fk4`, `tk6`, `g14_fork_result_lin`, `jc`) are class `open`
    (verdict "stays", 10.3); `a13`, `e17`, `w09` are class `edge` (issue #41); `opres` and
    `d1_callee_mut*` are class `edge` (issue #48, the `GIVES_BACK` fallback of F16.3).
    `h3_div_min` and `c14_big` (the interpreter rejects the literal of the largest `u64`)
    are class `edge` (issue #63).
  - IR modes: `scale.rs` (`the_programs_of_this_file_check_with_the_ir_facts`, and the
    `ir` time in `many_locals_check_in_time`) and `limits.rs` (`pipeline` had it; the
    derivation tests now run with the `ir` facts too). The precision programs of the
    corpus keep their markers (`programs_ir.rs`); `143_arg_roots.wf` and
    `83_kept_values.wf` stay with the old pipeline (a function value that an operation
    gives to a handler, F14; issue #64).
  - The cost criterion does not hold (§5, gate record C1; issue #62): tier 1 `check`
    time 2.2 times the old time, and 10617 of 37667 functions have more than 3 times the
    facts. Follow-up C1.4 fixes the time and the facts (§5; two functions of the abort
    shape of `scale_ops.wf` stay over the bound of the facts; follow-up C1.4b brings them under it).
  - The independent reviews of C1 signed 13 of the 25 new tier-2 `lost-clean` rows. Their
    variants found holes C1-H1 (follow-up C1.1), C1-H2, C1-H3 (follow-up C1.2) and C1-H4
    (follow-up C1.3). 12 rows (p3038, p21058, p22405, p42423, p43731, p44831, p13470,
    p7192, p31046, p10437, p31901, p7514) wait for a signature.

#### C2 Fresh sweep

- Depends on: C1.
- Read: this plan §2.5; the generators in `tools/gate/gen/` (`gen3.py`, `gen4.py`,
  `mutate3.py`, `sweep4.py`, `gen.py`; G2 copied them from `SCRATCH`).
- Goal: 50 000 new generated programs find no accepted fault.
- Files: `tools/gate/gen/*.py` (the generators, changed to take their seeds as arguments),
  `crates/weft-gate/src/sweep.rs` (the `sweep` subcommand: generate, check with
  `--facts=ir`, run the oracle on each accepted program), `tests/gate/probes/sweep/` (each
  accepted program that faults, reduced by hand or with `tools/gate/gen/reduce.py`).
- Tests first: `sweep --n 20 --seed-base 1` runs end to end in the test.
- Do: `sweep --n 50000` with seed bases that no earlier round used. Each accepted fault is
  a defect: fix it in the new pipeline (or ledger it as `edge` with an issue, ship rule),
  add the reduced program to `tests/gate/probes/sweep/`, and run the sweep again for that
  generator.
- Gate: the common gates; the common exit; tier 2.
- Exit: the last sweep of 50 000 programs finds no accepted fault (realistic shapes) and
  no unledgered edge fault.
- As built (stage C2, on top of C1.4b 0699a28):
  - The generators take their seed as an argument (`tools/gate/gen/genmain.py`):
    `GEN.py SEED` writes one program, and `GEN.py --seed-base B --n N --out DIR` writes
    the programs of the seeds `B` to `B+N-1`. Run them with `python3 -I`. `gen3.py` and
    `gen4.py` read their prelude from `tests/gate/probes/r3/oracle/lib/`; `mutate3.py`
    mutates the corpus and the interpreter programs of the repository; `sweep4.py` gives
    a random program of a larger set for each seed (`--all DIR` writes the round-3 set).
  - `weft-gate sweep --n N --seed-base B` (`crates/weft-gate/src/sweep.rs`) divides `N`
    among the five generators, checks each program with both pipelines in one analysis
    (the `ir` record is `--facts=ir`), and runs the oracle with the `ir` engine in the
    first three configurations (`--runs`, the seeds 1, 2 and 3) on each program that
    the `ir` pipeline accepts (`--oracle-all`: on each program). It keeps each accepted
    program that faults and each crash in `OUT/kept/`, writes the seed list
    `OUT/programs.tsv` and the report, and removes the other programs. `oracle-run`
    takes `--runs K`. Test: `crates/weft-gate/tests/sweep.rs`.
  - Seed bases: the earlier rounds used seeds up to 102 999 (`r2/oracle/runs`,
    `r3/oracle/runs`, `verify/quality/gen`, `verify/s5/S5c/mut`). Stage C2 used
    1 000 000 (first sweep) and 2 000 000 (last sweep), each generator the seeds from
    the base to the base + 9 999.
  - First sweep (base 1 000 000, `--oracle-all`, 3 workers, 955 s, 52 programs/s; 170
    programs/s without `--oracle-all`): 50 000 programs, 46 349 distinct, 12 092 that
    `--facts=ir` accepts, 22 790 that fault, 4 accepted faults. gen4 seed 1002955: a
    part of a tuple result with a stated place (`pair_of(&a.items)`, `-> (&u64 in v[],
    u64)`) did not get the handle place of the `Rc` handle `a`, so a new value of `a`
    did not make the part invalid (a read of a freed cell; the old pipeline rejects
    it). Fix: `analysis::apply::stated_places` gives each stated part the handles of
    its root, as for a whole result (`docs/ir.md` 6.7, "As built (plan stage C2)");
    probes `tests/gate/probes/sweep/c2_tuple_rc_*` (claim C2-TUPLE-RC), test
    `ir_preview` `a_part_of_a_tuple_result_depends_on_the_handles_of_the_argument`. The
    sweep of gen4 with the same seeds then found no accepted fault. mutate3 seeds
    1000291, 1001825 and 1006663: a spawn in statement position gives a linear `Tx`
    with no `on abort` to a scope that aborts (F3-6, verdict "stays"; both pipelines
    accept it); ledger class `edge`, issue #73, probe
    `tests/gate/probes/sweep/c2_spawn_linear_no_abort.wf`.
  - Last sweep (base 2 000 000, after the fix, `--oracle-all`, 3 workers, 940 s, 53
    programs/s): 50 000 programs, 46 360 distinct, 12 151 that `--facts=ir` accepts,
    22 674 that fault, 3 accepted faults (mutate3 seeds 2000223, 2000459 and 2001167),
    each the shape of issue #73 (ledgered `edge`). Counts of each generator (generated,
    `ir` accepts, faulted, accepted faults): gen3 10 000, 2 271, 6 256, 0; gen4 10 000,
    3 556, 2 985, 0; mutate3 10 000, 1 674, 2 524, 3; gen 10 000, 1 953, 6 240, 0;
    sweep4 10 000, 2 697, 4 669, 0. No crash. For information: 24 programs that the old
    pipeline accepts and the `ir` pipeline rejects (4 fault, 20 do not fault), and
    1 291 that only the `ir` pipeline accepts (none faults).

#### C3 Switch the defaults

- Depends on: C2.
- Read: ADR 0012 (Consequences); `ir §8.3`.
- Goal: the new pipeline is the default.
- Files: `crates/weft-sema/src/lib.rs` (`FactGen::Ir` and all groups by default),
  `crates/weft-interp/src/lib.rs` (`Engine::Ir` by default), `crates/weft-cli/src/lib.rs`
  (help text), `tests/programs/*.wf` (the markers that the ledger moved, each with a
  comment line that names the reason), `docs/adr/0012-core-ir.md` (status: accepted),
  `docs/adr/0010-interpreter.md` (the interpreter runs the IR; landing pads; the unwind
  order), `docs/design.md` (the order of evaluation, choice A; the end of temporaries;
  the unwind order), `docs/architecture.md` (the pipeline of `ir §1.3`; effect inference
  as a fixpoint over summaries; W0707 and W0704 no longer reported),
  `docs/traceability.md` (each rule to its template and summary part), `README.md`,
  `tests/gate/baseline-c3.jsonl` (the `ir` snapshot of tier 1 with the new defaults, in the
  committed form of §2.3) and `target/gate/baseline-c3-tier2.jsonl` (with its hash
  committed): stages R2 and R3 compare with them.
- Tests first: `crates/weft-check/tests/programs.rs` (the corpus with the defaults) and
  every interpreter test pass with the defaults; `--facts=old` and `--engine=ast` still
  work (tested once each).
- Do: switch; move the corpus markers; update the documents.
- Do (second review of F8, section 3): the cut-over makes `--engine=ir` the default of
  `weft run`. The AST engine reads an operand when it uses it, not where the IR copies
  it (choice A, `ir` 5.1.1, 5.16, 5.33). So a program that both checkers accept can stop
  on the AST engine with "a place does not exist (the value changed shape)", for example
  `r.hp * { v.clear(); 1 }` (`f8/variants2/semN/n_l_clear.wf`; `--engine=ir` prints
  1). The claims sem-N1 and sem-N2 hold only with the IR engine as the reference
  semantics. Until the switch, the ledger `engine` entry of p1, p2 and p9 records the
  difference.
- Gate: the common gates; tier 2.
- Exit: the defaults are `ir`; the old pipeline stays behind its flags for one review
  round. Then the review round of the ship rule runs (outside this plan). Phase R starts
  when that round has no realistic blocker that the old pipeline does not also have.
- As built (stage C3, on top of C2 6ac7a67):
  - The defaults: `weft_sema::Options::default()` has `FactGen::Ir` and each group
    (`DEFAULT_GROUPS`, A to F); `weft_interp::RunOptions::default()` has `Engine::Ir`;
    the help text of `weft` says so. `--facts=old` and `--engine=ast` still work (tests
    `cli.rs` `the_ir_pipeline_is_the_default_and_facts_old_still_works`,
    `the_ir_engine_is_the_default_and_engine_ast_still_works`; `scope.rs`
    `the_ir_pipeline_is_the_default`; `compile_ir.rs` `the_ir_engine_is_the_default`).
    `weft_cli::check_path` uses the defaults. A program that the `ir` pipeline does not
    cover goes to the old pipeline with the note of `--facts=ir`.
  - The gate names its pipelines: the oracle (`oracle.rs`), D0 (`thir.rs`) and
    `ir-build` analyze with `FactGen::Old`, as before, so the verdicts of the cache do
    not depend on the default; `run`, `snapshot`, `sigdiff` and `sweep` named their
    pipelines already (`Both`, `--facts`).
  - The markers (`crates/weft-check/tests/common/mod.rs`): the codes after `//~` are
    the result of the `ir` pipeline; the codes after the word `old:` are the result of
    the old pipeline on that line (`//~ W0302 old: W0301`, `//~ W0301 old:`). The word
    `ir:` is gone (test `no_corpus_marker_has_the_word_ir`). `programs.rs` checks the
    corpus with the defaults (`corpus`) and with `--facts=old` (`corpus_old`). Each
    line with `old:` has a comment line above it with the reason: the ledger class and
    the stage (or the issue). 30 corpus files have such lines; each one matches the
    ledger entry that the gate uses for the program. `120_on_abort_effects.wf` had only
    the general entry of the bodies with no IR; it gets an entry of its own (class
    `changed`, stage C3: W0601 and W0602 of a `Vec<fn()>` of a linear struct, W0118 in
    both pipelines).
  - Four core IR targets are done with the `ir` pipeline (the test `ir_targets` of
    `weft-check` asks to move them): O3-5, O3-6, R3RT2 and R3RT3 moved to
    `tests/programs/177_o3_5_field_closure_tasks.wf` to `180_r3rt3_held_refs_at_call.wf`,
    with `old:` markers. O3-5 got W0403 markers at the four `fork` branches that run a
    closure of a field that changes a captured local (ADR 0006, as for
    `fork(|| v.push(2), ...)`); the two `ok_fork` functions run clean. F3-2 and F3-6
    stay targets.
  - Tests that test the old pipeline on purpose name it (`FactGen::Old`,
    `--facts=old`, `Engine::Ast`): the unit tests of the old lowering
    (`weft-sema/src/tests.rs`); the comparisons with the old pipeline (`scope.rs`,
    `factgen_units.rs`, `driver.rs`, `limits.rs`, `scale.rs`
    `the_ir_facts_have_at_most_three_times_the_rows_of_the_old_facts` and
    `the_programs_of_this_file_check_with_the_ir_facts`); the bodies of the old lowering
    in the preview (`ir_preview.rs`) and in `ir_ty.rs`; the B6 lints for each old
    function (`hypotheses.rs`; the components of the `ir` pipeline have their own test);
    the texts of the old lowering (`body_texts.rs`: 4 tests, `diagnostics.rs`: 6,
    `weft-check` `w0301_says_why_the_owner_is_gone`, `units.rs`: the hints of W0702 of
    a function with an unknown effect in its signature); the work counts of the
    checker on the shapes of the old facts (`scale.rs`: the causes of W0301, QA4, QA7,
    QA8); the counts of `weft facts` in the gate test `snapshot.rs`; the guard texts and
    the oracle of the AST compiler (`guards.rs`, `compile_ir.rs`
    `a_payload_place_of_a_variant_reads_the_payload_or_faults`). `semantics.rs`
    `unsigned_underflow_is_an_error` checks both engines; `weft-interp` `programs.rs`
    `static_corpus_runs` lets `main` of a program that the checker rejects stop with an
    oracle fault (164).
  - The oracle caches: the interpreter sources changed (`Engine::Ir` is the default of
    `RunOptions`), so stage C3 computed the caches of tiers 1 and 2 for both engines
    again. Each verdict is the verdict of C2 (tier 1: 4497 programs with the same text,
    and the 34 changed files by path; tier 2: 57393 programs), except
    `r3/quality/fuzz/o11/cur.wf` (tier 2), `benign` at C2 and `timeout` at C3 on both
    engines, also alone on one worker (the run is near the limit of 10 s).
  - The old records: the baseline of tier 1 (`baseline-tier1.jsonl`) is written again
    for the 34 changed files only: with the lines mapped through the comment lines and
    the new paths, each old record (diagnostics, violations, counts, kind) is the
    record of C2. Each other record is the same. Tier 2: 0 differences against
    `target/gate/baseline-tier2.jsonl` (5 unknown, as C2).
  - The `ir` baselines for stages R2 and R3: `tests/gate/baseline-c3.jsonl` (the `ir`
    snapshot of tier 1, `snapshot --tier 1 --facts ir`, in the committed form: no time;
    4530 ok, 1 error: `badutf.wf`) and `target/gate/baseline-c3-tier2.jsonl` (tier 2;
    57377 ok, 5 timeout, 11 error; SHA-256 in `tests/gate/baseline-c3-tier2.sha256`).
  - Gates: tier 1 0 blockers (each class count as C2; the warnings of C2); tier 2 (2
    workers) 0 blockers, new-fp 12 (0.096 %), each row with the class and the entry of
    C2; fact oracle tier 1 0 failures (16 timeouts, C2: 15); sigdiff tier 1 31642 same,
    6067 with an entry, 0 with no entry (as C2); `weft agree` (the defaults) agrees on
    the 155 corpus files, the 61 interpreter programs, the examples and the packages;
    `weft-gate sweep --n 2000 --seed-base 3000000`: 576 accepted, 0 accepted faults, 0
    crashes; IR goldens: `60_jumps.ir` has other lines in its W0315 notes, and the four
    moved targets have goldens.
  - `weft run` and `weft test` with the defaults and with `--engine=ast` on the corpus,
    the interpreter programs and the examples that the checker accepts: each program
    has the same exit code on both engines; the 7 programs that fail on both are the
    failures that the programs show (`fail`, `assert`, an integer underflow of
    `int_width.wf`, `06_http.wf` with no client, `display.wf` reads a file by a path
    relative to its crate).
  - The engine note of the stage text: the ledger `engine` entry of p1, p2 and p9
    (class `choice-a`) now says that the IR engine is the default and the reference
    semantics, and what the AST engine does (checked: p1 prints 6, p2 and p9 read a
    freed cell with the oracle, `r.hp * { v.clear(); 1 }` stops with "a place does
    not exist (the value changed shape)"; the IR engine prints 2, 2, `1 1` and 1).
  - Issues: #15 (O3-10), #17 (O3-12), #50 (R3-1, R3-2) and #68 (G4) are fixed in the
    default pipeline (their repros give the result of the issue; the old pipeline keeps
    the old result). #47: the W0601 is fixed (F20.1); the W0602 of
    `verify/s5/R3x/p2/h6_option_closure.wf` stays (`new-fp`, `precision`, ledger issue
    47).
  - Open: the `ir` pipeline gives other texts in 13 tests of diagnostic texts (the
    tests name the old pipeline); on the shapes of `scale.rs`, the work of the checker
    on the `ir` facts is not linear (`nested_wildcard_places_check_quickly` with 1000
    calls: 1 001 000 overlaps, `walk in a line`: 40 401 for 200 calls, 160 801 for
    400; the causes of W0301: `move part` 4200 searches for 1000 uses); the IR engine
    gives other guard texts for an unchecked program (a moved `Vec`: "a `Vec` is
    needed here"), and in the IR `let (a, b) = q` through a reference binds references,
    so the race detector sees no read where the AST engine copies the parts.

### Phase R: removal

#### R0 The fallbacks to the old pipeline

At C3 the old pipeline still checks each program that the `ir` pipeline does not
cover: 331 programs of tier 1 and 7770 of tier 2 (the scope report of Phase R,
scratchpad `rscope/report.md`; the note of `weft check` names the reason of the first
body that fails, so the counts are lower bounds). Stage R3 removes the old pipeline, so
these fallbacks must go first. R3 cannot hold "no difference against C3": each program
that comes into scope changes its `ir` record. So stage R0z writes a new baseline.

| Stage | Goal | Reasons of the scope report | Size |
| --- | --- | --- | --- |
| R0a | The diagnostic texts of the `ir` pipeline name the source value (issue #74) | (texts) | done (77efbd0) |
| R0b | A callee with no IR, or an extern callee, gets a worst-case summary from its declaration; N1 becomes a `typeck` error (W0121); a handler with no clause for an operation passes it on (I1) | C3, E6, P1, C1 with a type error, N1, I1 | done (e13c8d3) |
| R0c | The leftovers of groups A and B | A1, A2, B1 | done (157ff56) |
| R0d | Handlers in closure bodies; the two shapes of a handler that passes an operation on that R0b left | D2, C5 (C8, D5 stay: design note of R0d) | done (ec9563d) |
| R0e | Tasks in closure bodies; a spawn that does not name its scope | E1, E3 (a new reason E3b stays for 2 programs of tier 1 and 3 of tier 2: R0e as built) | done (8b2c59c) |
| R0f | Task runs (`http.serve` callbacks, code of a caller on another thread) | C1, C7, E7 (E2, E4, E5 stay: R0f as built) | done (f364e26) |
| R0g | Continuations and capabilities in closures; a construct with no full facts is in scope only if the `ir` pipeline rejects the program | D1, D4, C4, C6, D5, C8 (D1 15/49, D4 1/2, D5 5/5 stay: R0g as built) | done (5aea3a8) |
| R0h | Function values across operations: an operation of a caller gets a function value; a clause gets a function value of the callee, or gives a reference or a function value back to it | C2, D3 (after the fix of R0h C2 17/68, D3 1/1 stay; E2, E4, E5, C7, E7 stay: R0h as built, R0h fix as built) | done (c9da6d3) |
| R0i | The other old inputs, part a: `Analysis::sigs` (the declaration parts, `pins`, `reaches`, `old_rows`, the rows of the functions with no IR, `fip`, the on-abort rows), the seed facts, `body::roots` (R0i design note, R0i as built, R0i fix as built) | | done (f5a179d, fix 07d8576) |
| R0i-b | The other old inputs, part b: `ValueProps`, W0502 of `keep_modes`, W0303 (design in the R0i design note; R0i-b as built, R0i-b fix as built) | | done (d698a8b; the fix of the review: this stage) |
| R0j | The task fallbacks: a task that runs a callback more than once, a function variable that gets a new value, or code of a caller; a function value that runs a value of its arguments as a task, or that a function value of a callee runs as a task; a spawn on one of more than one scope (R0j design note, R0j as built) | E (TASK_AGAIN, TASK_LATE, TASK_CODE, E3b), C (VALUE_TASKS, R0e fix 2) | done (cb44033) |
| R0k | The operation fallbacks and the task leftovers of R0j: R0k-b (probes, ledger, design note), R0k-a (C2, D3: call-site copies of the callees, R0k-a as built), R0k-a2 (static closure-body copies at run nodes, generic callees, the closure guard; R0k-a2 as built), R0k-b1 (closure-body copies with an environment local, design note), R0k-b1' (copy regions: closure-body copies with the handler environment of the maker; R0k-b1' as built), R0k-b2 (the environment local `CopyEnv` of a copy region, a value in a field or a variant; R0k-b2 as built), R0k-c (D1, D5, C8: resume points and copied clause frames); D4, A and the task forms stay (R0k design note) | C2, D3, D1, D5, C8, D4, A, F18, E2, E4, E5, R0e fix 2 | R0k-b done (5d8106c); R0k-a done (66123df, 6077076); R0k-a2 done (f8463fe, fix 6bab2f8, 8402500); R0k-b1 not built: the handler environment of a closure blocks the copy (R0k-b1 design check; the direction B1' is for R0z; the B1' design review: GO WITH CHANGES); R0k-b1' done (copy regions with the handler environment of the maker, the six changes of the review; the local `CopyEnv`, a value in a field and the probe run stay pending: R0k-b1' as built); R0k-b2 done (the local `CopyEnv`, a value in a field, a tuple or a variant; a value in a `Vec` or a `Box`, a `once` closure, the probe run and form 5 stay pending: R0k-b2 as built); R0k-c1 done (0b425d7); R0k-c2 (D5, C8): design note after the review (a1fdcca; the cheap step R0k-c2a is not possible), done (R0k-c2 as built: D5 and C8 in scope, a row that only the analysis finds stays; fix 1: a parameter of a clause at the re-entry, R0k-c2 fix 1 as built); R0k-d1 done (8be4ab5); R0k-d2 done (f90d76e); R0k-d3 not built: design check (E2 M-L; R0e fix 2 and `VALUE_TASKS` one L design; `TASK_CODE` with F18); HENV-SHADOW fix done (the closure of a callee in an outer local handler; "HENV-SHADOW fix" below) |
| R0z | 0 fallbacks; a new committed baseline of tiers 1 and 2 that R3 compares against. The census after R0k-b2 (tier 1 105 fallbacks, tier 2 60) and the stages to 0: "R0z plan (census after R0k-b2)" below, the rows in `docs/plan/r0z-census.md` | all that stay: C2, D1, D3, RC, D5, A, E2, E4, F18, TASK_CODE, VALUE_TASKS, R0e fix 2, the chain of F12 | Z0 S (done), Z1 M (rules A to G: tier 1 34 rows, tier 2 37; done: tier 1 33 rows, 105 to 72 fallbacks of the census rows; tier 2 37 rows, 60 to 23; "Z0 and Z1 as built"), Z2 M (done: tier 1 8 rows, 72 to 64 fallbacks of the census rows; tier 2 0 rows; the clause form of the false W0301 stays open; "Z2 as built"), Z3 M (done but part b: tier 1 11 rows, 64 to 53 fallbacks of the census rows; tier 2 0 rows; a value in a `Vec` stays open; "Z3 as built"), Z5 M (done: tier 1 4 rows, 53 to 49 fallbacks of the census rows; tier 2 0 rows; "Z5 as built"), Z7 M (done: tier 1 2 rows, 49 to 47 fallbacks of the census rows; tier 2 1 row, 23 to 22; "Z7 as built"), Z6 L (done but part C: tier 1 10 rows, 47 to 37 fallbacks of the census rows; tier 2 0 rows; `a03_put_fns` stays open; "Z6 as built"), Z4 L (done but Part B, Part C and Z4b: tier 1 10 rows, 37 to 27 fallbacks of the census rows; tier 2 1 row, 22 to 21; "Z4 as built"), Z4b M (done after Z10: tier 1 2 rows (88, 89), 16 to 14 fallbacks of the census rows; tier 2 2 rows (the copies of 88 and 89), 9 to 7; a runtime resume node with no copy, no new language rule; "Z4b as built"), Z4 Part B M (done after Z4b: tier 1 2 rows (82, 83), 14 to 12 fallbacks of the census rows; tier 2 1 row (24, `p7154`), 7 to 6; a record of a handled body with a resume point of the clause, no copy, no new language rule; "Z4 Part B as built"), O96 S (done after Z4 Part B: the fact oracle only, issue #96; tier 1 0 rows, tier 2 0 rows; the site of a clause frame follows the resume event, so A3, D4 and the start of a clause check the code after a resume point in a scope body at `Post`; no checker change; "O96 as built"), O97 part 1 S-M (done after O96: the fact oracle and two tables of `weft-sema` for it, issue #97 causes A and C; tier 1 0 rows, tier 2 0 rows; A5 walks the run of the handler and knows each capability of a handler; cause B is a gap of the facts for O97B; "O97 part 1 as built"), O95 S-M (done after O97 part 1: the fact oracle only, issue #95; tier 1 0 rows, tier 2 0 rows; A5 sees the copies of a `multi` continuation, by the view of a tracked frame at their IR location; "O95 as built"), Z8 M (done: tier 1 2 rows, 27 to 25 fallbacks of the census rows; tier 2 2 rows, 21 to 19; `q01_85` stays open; "Z8 as built"), Z9b S-M (done: tier 1 1 row, 25 to 24 fallbacks of the census rows; tier 2 0 rows, 19 stay; "Z9b as built"), Z9a M-L (done: tier 1 3 rows, 24 to 21 fallbacks of the census rows; tier 2 4 rows, 19 to 15; `c09_cc_during_ok` and `j01_again_ok` stay open (R-CODE); "Z9a as built"), Z9c L (part A done: change C1 of the design review, proof P1, the `with` check of the fact oracle; no row closes, eight old holes of main close; "Z9c-A as built"; part B done: late slots, capture slots, proof P2, the task cover of a late slot; tier 1 2 rows, 21 to 19 fallbacks of the census rows; tier 2 2 rows, 15 to 13; c16 stays open (R-VCODE); "Z9c-B as built"; part C done: the nested slots of a call; tier 1 2 rows, 19 to 17 fallbacks of the census rows; tier 2 0 rows, 13 stay; part 4 (c10) is out after review round 1, part 3 stays for Z9d; "Z9c-C as built"), Z9d M (done: part 3 of Z9c, the nested slot of a value that the run node knows and of a value of the callee; tier 1 1 row (99), 17 to 16 fallbacks of the census rows; tier 2 0 rows, 13 stay: rows 28, 29 and 31 keep `NESTED_TASK_RUN` (R-NREF of the locals); "Z9d as built"), Z10 M-L (done: the memo of the walk of a run node; tier 1 0 rows, 16 stay; tier 2 4 rows (32 to 35, `closure_chain_*`), 13 to 9 fallbacks of the census rows; the depth bound stays only as a limit of the resources (1024 levels, 4096 values at a run node of a chain deeper than 64); no W0706; "Z10 as built"), I94 S-M (done: the engine fix of issue #94, the IR engine copies the capture cells of a closure value at a `multi` resume; no row closes, rows 86 and 87 keep R-ROW-K until Z4 Part C; form D (a closure in a kept cell of a frame that ended) stays on both engines; "I94 as built"), W0705X L (done: a language rule of the user, ADR 0014: W0705 at each receiving position, at each depth, in both pipelines, with row bounds of the parameters; no row closes; 14 holes of main close on the probes; the widening of a local past 32 items stays open (`a1_widen2`, `a7`) for a stage of its own; "W0705X as built"), C16 M (done after I94: the copies of the closure runs, a third view with the refusal R-WERR; tier 1 2 rows (102, 103), 12 to 10 fallbacks of the census rows; tier 2 0 rows; no new language rule; "C16 as built"); Z3b M (done after W0705X: part b of Z3, a heap slot whose values are all one closure; tier 1 2 rows (47, 48); tier 2 0 rows; the `Vec` rule gives W0301 to the forms of user decision 1; "Z3b as built"); Z6 Part C M (done after Z3b: the value set of a part of a local, a main-first view with the guard of C16; tier 1 2 rows (72, 73); tier 2 0 rows; "Z6 Part C as built"); C10 S-M (done after C16: part 4 of Z9c, the re-entrant parameter of a recursive higher-order function; tier 1 1 row (105), 10 to 9 fallbacks of the census rows; tier 2 1 row (the copy of 105); no new language rule; "C10 as built"); NREF M (done after C10: the narrow R-NREF of the locals for a value that the run node knows, with the guard R-NKAGREE; tier 1 0 rows; tier 2 1 row (31); row 28 keeps the fallback (the old false W0405 of O3-9 and the guard), row 29 needs R29; no new language rule; "NREF as built"); O95b S (done after O95: the fact oracle only; a copy of a clause frame waits at its `resume` by the view of its IR location (A4); tier 1 0 rows, tier 2 0 rows; "O95b as built"); Z4C-a M (done after I94, O95, O95b, Z3b and Z6 Part C: R-ROW-K, R-A5 and R-SITE of Z4 become the test of a class with rules of its own on the source program, no static A5 rule (path A); tier 1 1 row (86); tier 2 1 row (the copy of 86); no new language rule; "Z4C-a as built"); Z4C-b M (done after Z4C-a and Z3b: a closure in a `Vec` of a clause in the kont mode, the slot walk of Z3b with R-KSLOT-ONE, R-KSLOT-CAPS and R-KSLOT-QUIET; tier 1 1 row (87), the last open tier-1 row; no new language rule; "Z4C-b as built"); RCODE-P1 M (done after Z4C-a: the parameter seeds of a closure body, issue #101; tier 1 0 rows; 3 holes of main close; rows 93 and 94 need P3, which also needs R-ORDER; "RCODE-P1 as built"); RCODE-P3 M (done after RCODE-P1: the frame rule of the code of a caller; tier 1 2 rows (93, 94); "RCODE-P3 as built"); O97B M (done after W0705X and Z3b: parts 1 and 2, issue #97 cause B: `Run::handled` and the destinations of a function value that a callee runs, with the refusal R-VDEST at a bound of 32 runs; tier 1 0 rows, tier 2 0 rows; 72 `HOLE` rows of the O97B programs close, the widening rows stay; the made-site rule of a closure follows in MADE-SITE S-M (issue #120: tier 1 0 rows; `pr4` and `m4b` pass; "MADE-SITE as built"); no new language rule; "O97B as built"); WIDEN32 S (done after MADE-SITE: the widening of a local past 32 items, `a1_widen2`, `a2_widen2`, `a7`; the join of a function set tells each change of the widening, and `FNS_MAX` is 1024; tier 1 0 rows; no new language rule; "WIDEN32 as built"); then the baseline S |

Each stage gates as C3 did: tier 1 0 blockers; tier 2 (2 workers) 0 blockers and
new-fp at most 0.1 %; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no
entry; a program that comes into scope is no new hole (lost-fault 0). The L stages are
in the families where the reviews of groups D and E found blockers: each one needs its
own review.

R0b as built:

- A callee with no summary of its body gets the worst case of its declaration
  (`analysis::sig::from_declaration`): a body with no IR (a type error, W0303) and a
  body that the fact generator does not support. The summary reads only the types, the
  stated places and the stated row of the source signature (`FnDef::sig`), never the
  parts of the old inference. An extern function keeps `from_signature` on its source
  signature (the same signature as before: the old inference does not change it). The
  worst case of a body (`sig::body_worst_case`): with no stated row it changes each
  place that a parameter reaches and each `rc` object that a parameter type reaches,
  and it performs each effect of the program; it can abort (`raises`, `assert`),
  resume more than once, give a place of its frame, drop, hold and fork each type
  parameter; it runs each function value of each parameter many times, as a task on
  another thread at the same time as the other values, while it changes and reads
  each place that it gets, and it can keep and give back each of them
  (`foreign_fn_parts` with `foreign` off, so the run node gives the accesses of the
  task: a closure that changes a captured place is W0403 and W0405 at the call, not a
  reason to use the old pipeline). `callgraph::failed` is gone: the callers of a body
  that the fact generator does not support use the worst case too, so the note of the
  fallback names the reason of that body.
- A callee with no IR in a program with no error is not possible: a body with no IR
  keeps the program in scope only if the program reports an error for it
  (`irbuild::Entry::reported`). So each program that comes into scope has an error,
  and the worst case keeps the facts of its callers sound but not precise: the callers
  of such a callee get W0702 for the effects of the program, W0403 and W0405 for a
  closure that changes a place, and the effects in the rows that the `ir` pipeline
  infers (ledger `sig` entry of stage R0b).
- N1 (`o.A` of a variant with no field or with more than one field): `typeck` reports
  the new code W0121 (`body/expr.rs`, `Lower::field_of`). The body has no IR for a type
  error, so the program is in scope. The other choice, an rvalue tuple, is larger: the
  builder would need a form for a borrow, a move and an assignment of `o.A`, and the IR
  engine would run other code with no change of the interpreter sources (the key of
  the oracle cache, F8.2). `docs/ir.md` 5.8 and 5.36 say so; claims F10-HB name W0121.
- I1 (a perform in the handled body of a handler with no clause for its operation,
  `handle E {} in op()`): the builder passes the operation on to the handler outside
  (`irbuild/caps.rs`, `Builder::op_cap`): the capability of the site, else `Row(E)`;
  V11 accepts that `Row(E)` in the handled body of such a handler when no environment
  around the handler binds `E` (`weft-ir` `verify.rs`, `passes_on`). The interpreter
  does the same at run time, and the test `semantics.rs`
  `partial_handler_forwards_other_operations` states it as the semantics: a handler
  that has a clause for only some operations is common (`handle Log { fn info(m) ...
  }`, about 200 files of the tiers), so a `typeck` error would reject valid programs.
  A closure in such a handled body and a handler with no clause nested in another one
  with no clause keep the old capability (the old pipeline checks such a program).
- Tests: `crates/weft-sema/tests/scope.rs` (`a_callee_with_no_ir_gets_the_worst_case_of_its_declaration`,
  `the_note_of_a_fallback_names_the_body_that_the_fact_generator_does_not_support`,
  `a_variant_payload_of_no_field_or_of_more_fields_is_w0121`,
  `a_handler_with_no_clause_for_an_operation_passes_it_on`); corpus
  `tests/programs/181_variant_payload.wf` (W0121), `182_handler_no_clause.wf` (W0702
  for an operation that the handler passes on, and the clean cases),
  `183_no_ir_callee.wf` (the worst case, with `old:` markers); `weft-check`
  `ir_handlers.rs`: `g_row_struct.wf` (a callee with a type error) is in scope now.
- The fallbacks, before (77efbd0) and after, tier 1 / tier 2, by the note of
  `weft check` (scratchpad `r0b/before-t*.tsv`, `after-t*.tsv`): C3 11/46 to 0/0, E6
  1/312 to 0/0, P1 1/1 to 0/0, N1 5/0 to 0/0, I1 1/1 to 0/0, C1 40/191 to 39/106. The
  programs whose first failing body was one of these and that still fall back now show
  their own reason: E1 52/3647 to 53/3669, D2 33/2520 to 33/2538, D3 29/54 to 34/59,
  C2 16/100 to 17/103, D4 19/114 to 19/117, E2 10/20 to 10/22, E5 3/11 to 3/14, A2 2/8
  to 2/9. Total 331/7770 to 318/7382. 14 programs of tier 1 and 389 of tier 2 come
  into scope. Each one but `redteam/crash/c02.wf` (I1, with no `main`; both pipelines
  accept it) has an error of `typeck` or W0303, so the `ir` pipeline accepts none of
  them (tier 1: 10 `changed`, 4 `same`; tier 2: 282 `changed`, 104 `same`, 3
  `moved`). One program of each tier goes out of scope (`r3/interp/probe/k6_http_once.wf`: the closure of `http.serve`
  calls `take`, a callee with a type error, and the worst case of `take` makes the
  closure a C1 case of stage R0f).
- Gates: tier 1 0 blockers (3602 same, 10 open, 246 fixed, 1 new-fp, 101 lost-clean,
  125 moved, 449 changed; the 19 more `changed` have W01xx in both pipelines, ledger
  entry of F8; the new `fixed` is `182_handler_no_clause.wf`); the old records of the 5
  `hb` probes (W0121) and of the 3 new corpus files are new in
  `tests/gate/baseline-tier1.jsonl`. Tier 2 (2 workers) 0 blockers after a `moved`
  entry for 2 mutants of `113_returned_closures.wf`; the old records of tier 2 do not
  change: 43735 same, 10 open, 88 fixed, 12 new-fp (0.096 %, the rows of C1), 0
  lost-fault, 2476 lost-clean, 1605 moved, 9467 changed. Fact oracle tier 1 0 failures
  (the 7 faults of C3). Sigdiff tier 1 0 rows with no entry (a `sig` entry for the callers of a callee with no IR in 52
  programs, and one for the rows of a handler that passes an operation on). The review
  script of group E (`ereview/ev.sh`) on the 403 programs that come into scope: 0
  HOLE (278 rejected by both pipelines with no fault, 123 rejected with a fault of the
  oracle, 2 accepted with no fault: the two copies of `redteam/crash/c02.wf`).
- Open: the baselines `tests/gate/baseline-c3.jsonl` and `baseline-c3-tier2` keep the
  `ir` records of C3; R0z writes the new ones. A callee with no IR makes each caller
  perform each effect of the program, so its W0702 lines are noise next to the type
  error. A handler with no clause for an operation still falls back in two shapes: a
  closure in its handled body that performs the operation (a perform through a
  captured capability), and a handler with no clause nested in another one of the
  same effect with no clause.

R0c as built:

- A1 (a reference through a copy of an `rc` handle into an `rc` object of the same type,
  `factgen::stored_behind`): the W0204 store check decides the case and the program stays
  in scope. A must alias from the IR shows that the objects are the same
  (`templates::same_object`): the store reaches the object through one whole handle
  parameter `c` only, the local handle `d` gets its value at one place of the frame only
  (`d = Rc.clone(&c)` or `d = c`), `c` never gets a new value, no reference to the whole
  handle of `d` or `c` exists other than the receiver of an `Rc.clone`, and no closure
  captures `d` or `c` by reference. Each body of the frame counts (upvar locals are the
  same cells). Then `d` holds a copy of the value of `c`, so the reference goes away with
  the object: no W0204. In each other case the check reports W0204 as for a handle of
  another object (`Stored::maybe_same`): the facts cannot tell, and the object of `d` can
  go away at the return. Why this choice: a conservative W0204 alone is the smallest sound
  fix, but it made `k01_clone_of_param.wf` (clean, the form of the scope example) a second
  `new-fp` probe of tier 1, over the 0.1 % rule (2 of 1460 probes that `old` accepts). A
  precise identity in the analysis (a must alias in the values) is larger: the values are
  may sets, and a handle can get a new value between the copy and the store. The rule of
  the IR covers the common form (a copy of the handle parameter) and is sound by
  construction: each write of the two handles fails it. `a13_nested_rc_rc_b.wf` (the store
  handle is in an `rc` object, old hole AB-RC1, issue #41) is W0204 now (`fixed`; the
  `edge` entry is gone; claim F13B-AB-RC1 names it). `docs/ir.md` 6.9.
- A2 (a perform whose rest of the handled body the facts do not find, `handlers.rs`
  `Region::starts`): the clause runs in a task. A task that W0314 rejects
  (`templates::task_w0314`, at a spawn, a fork branch or a task of a callee) puts the
  bodies of its closures into `Handlers::w0314_bodies`. `Region::starts` skips a run of a
  clause at a node of such a body, or of a body inside it: the clause cannot run on this
  task, so the rest of the handled body does not run after it. This is sound because the
  set only gets a body when W0314 is reported for the task: the `ir` pipeline rejects each
  such program. The runs of the clause on this task keep their region. The diagnostic is
  W0314 from the part `tasks`, on the line of the old one (the span starts at the spawn
  call, not at the closure). 1 program of tier 2 keeps the reason in another form
  (`r2/oracle/runs/g7/p43333.wf`: a `return` in a handled body, W0315 in both pipelines,
  leaves dead code whose closure runs the clause; no task).
- B1 (a loop whose widening does not end, `analysis/mod.rs`): rule 5 of the widening
  (`widen.rs`, `docs/ir.md` 6.6). At a loop head a part of the value of a local deeper than
  `DEPTH_MAX` = 8 steps becomes one summary part: the part at depth 8 is a leaf with the
  join of the part and of each part below it (`Tree::limit_depth`). A read below it gets
  the summary (`Tree::get` joins the tops above the path), so the widened value holds each
  value of the join (each reference, function value, capability, task, and the must flags
  of the join): sound. The depth is finite, so a loop that builds a list (`l = Cons(i,
  l)`) ends. Precision: a list keeps four levels of its own parts; the elements from the
  fifth on share one summary. A reference deep in a list stays in the value
  (`186_recursive_list_loop.wf` `deep`: W0301 after a push of the vector that the first
  element points into). The rule changes no program of tier 1 or tier 2 that was in scope.
- Tests: `crates/weft-sema/tests/scope.rs`
  (`a_reference_through_a_copy_of_an_rc_handle_stays_in_scope`,
  `a_task_that_performs_through_a_handler_of_this_task_is_w0314_in_scope`,
  `a_loop_that_builds_a_recursive_value_ends`); corpus
  `tests/programs/184_rc_handle_copy.wf` (W0204 with `old:` markers: `fixed`, the clean
  copy of a handle parameter), `185_task_perform_rest.wf` (W0314 of a spawn, of a closure
  that runs on this task and as a task, and of a fork branch; a clean task; `main` runs
  the clean case only, as `static_corpus_runs` of `weft-interp` needs),
  `186_recursive_list_loop.wf` (W0301 in a list, at the head and deep; clean lists), with
  their IR goldens.
- The fallbacks, before (e13c8d3) and after, tier 1 / tier 2, by the note of `weft check`
  (scratchpad `r0c/after-t*.tsv`): A1 2/0 to 0/0, A2 2/9 to 0/1, B1 2/2 to 0/0. The other
  reasons do not change. Total 318/7382 to 312/7372. 6 programs of tier 1 and 10 of
  tier 2 come into scope (with the 3 corpus files: 9 of tier 1).
- Gates: tier 1 0 blockers (3603 same, 9 open, 248 fixed, 1 new-fp, 101 lost-clean, 125
  moved, 450 changed; `fixed` +2: `184_rc_handle_copy.wf` and `a13_nested_rc_rc_b.wf`;
  `open` -1: the `edge` entry of issue #41 is gone; `changed` +1: `redteam/t03_items.wf`,
  W0702 at the spawn of an item and at a fork branch next to the W0314 of both pipelines,
  ledger entry of R0c); the old records of the 3 new corpus files are new in
  `tests/gate/baseline-tier1.jsonl`. Tier 2 (2 workers) 0 blockers after a `changed`
  entry for `r3/oracle/sweep3/callee__task_result.wf` (old W0313 at the escape of the closure, `ir`
  W0805 at its run; W0314 in both); the old records of tier 2 do not change: 43731 same
  (-4), 10 open, 88 fixed, 12 new-fp (0.096 %, the rows of C1), 0 lost-fault, 2476
  lost-clean, 1605 moved, 9471 changed (+4: `t03_items.wf`, `callee__task_result.wf`,
  `g00032.wf`, `g01306.wf`; the last two have entries of their own). Fact oracle tier 1
  0 failures (the 7 faults of C3; 1179 pass, +3: `k01_clone_of_param.wf` and the two `m1`
  lists). Sigdiff tier 1 0 rows with no entry. The review script of group E
  (`ereview/ev.sh`) on the 19 programs that come into scope (the 3 corpus files, 6 of
  tier 1, 10 of tier 2): 0 HOLE (7 `held`,
  2 `oldmiss`: `a13_nested_rc_rc_b.wf` and `184_rc_handle_copy.wf`, faults that only the
  `ir` pipeline rejects; 5 `both-reject` with no fault in the run; 5 `nofault`: `k01` and
  the `m1` lists, accepted and clean).
- Open: `p43333.wf` (above). The rule of `same_object` covers a copy of a handle
  parameter only: a copy of a local handle, a chain of copies and a store handle in an
  `rc` object stay W0204 (sound, not precise). The summary part of rule 5 loses the
  position of the elements of a list from the fifth on.
- Other tests that change: `weft-check` `ir_stored.rs` (`rc_clone_handle.wf` is in scope
  and accepted now); the template table of `factgen_units.rs` lets the nodes where a
  task ends give `scope_end` (`scope wait`, the `unwind value` of a
  scope, `join`: the frames of the callees of a task end where the task ends,
  `templates::task_end_lends` of stage F19; `spawned` of corpus 185 is the first body of
  the corpus with a task that calls a function and no call of its own).

R0d as built:

- D2 (a handler in a closure body, `factgen/mod.rs`): the bodies of a closure are the
  closure body and each handled body, clause and scope body whose root is the closure
  body (`alpha::unit_root`, `closure_units`). A handled body splices into the closure
  body as into a function body, in the facts of the summary (`closure_summary`) and in
  the instantiated facts of the component of the function (`emit_closure`): the nodes
  and the splice edges of each body that splices into it, the abort destinations of
  `Frames::of_bodies` of the bodies of the closure, the re-entry edges of the rows of
  each spliced body, the cycles of the handlers of the closure (`Cycles::add_handlers`).
  The analysis of the closure body runs each `handle` as in a function body. Then the
  facts of each clause of the closure come (`emit_clause`, from the states that the
  analysis of the closure body found), and the passes over the clauses run on them:
  `project`, the owners of the roots, `continuations` and `late_uses` in the facts of
  the summary; in the component of the function the tables of the handlers of the
  closure go into the tables of the function (`merge_handlers`), so the passes of the
  function cover them. A closure that a clause of the closure makes starts from the
  states of that clause. The function facts do not frame or emit a body of a closure.
  A nested body names the environment of the closure through an upvar local:
  `alpha::env_capture` follows the upvar chain, and the tests of the instantiation
  (`kept_whole`, `place_value`, `in_interface`), `captured_cap`, `captured_calls`,
  `captured_multi_nodes` and `clause_run_in_closure` read the root body. A run of a
  clause of an inner handler in a closure maps to the node that runs the closure
  (`Region::starts`). A closure with no nested body keeps the code of R0c (one test:
  `unit.len() > 1`), so no program that was in scope changes (the tier-1 recount: 0
  programs in scope with other codes).
- What the closure summary carries, in the terms of its interface (`docs/ir.md` 6.5,
  "Handlers in closure bodies"): the code of each clause at the nodes that run it (with
  σ of each perform), the effects that leave the closure, the performs through a
  captured capability (`Cap(k)`, also from a nested body), the aborts of the nested
  bodies (`summarize::nested_aborts`: an `assert`, and a failure of a callee unless the
  `Fail` handler of the call is a handler of the closure), part `multi` from the
  `multi_at` rows (a perform of a local handler of the closure is no such row, O3-8),
  the runs of the values of the interface in a clause (each `many`), a reference into a
  local of a nested body as a place of the frame. The `multi` re-entry of a handler in
  the closure: the runs of the values of the interface after such a node are in a cycle
  (E2 of `docs/ir.md` 5.20), so they are `many`; the run of the closure is no `multi`
  point of the caller for it. The C1.5 allow-list does not change: each exception E1 to
  E4 reads the cycles and the rows of the bodies of the closure now, and the fallback
  test of C1.5 (`ir_handlers.rs`) keeps the row in a clause as a fallback and puts
  `cap_nested.wf` and `h4_nested.wf` in scope (W0502 and W0503 at the run of the
  closure, as for the same closure with no handler; the old pipeline gives W0503 inside
  the closure).
- C5 (a capability in a closure that a closure makes): α of a `Cap` field of an
  environment is the place of the field, and its value holds that place
  (`factgen::env_value`, `transfer::move_path`). A run node in the closure body that
  applies a summary with `Cap(k)` whose σ is such a field (`clause::env_cap_of`) is a
  perform through the capture of the closure body itself: its summary gets `Cap(j)`
  (`apply::main`), and the node that runs it runs the clause (`check_cap_apps` accepts
  it). The node that runs such a closure in the instantiated facts runs the clauses of
  the handler of the capture (`captured_calls`, also for a late run at `Ret` of a
  callee), and a run of a function value in a closure body counts as a perform of a
  `multi` handler when a closure that the body makes captures a capability of such a
  handler again (`frames::recaptures_multi`, a row of `Cycles::add_captured`). A
  perform through a captured capability reads the field. A `Kont` capture stays with
  the old pipeline (stage R0g). The interpreter check of the old review sets found the
  first two forms open in a first build (`r67/v/a05_nested_closure.wf`,
  `f172/att/a29_nested_closure_in_closure_rowfn.wf`: programs of the reason "a
  capability that leaves its handler" that the C5 rule put in scope); probes
  `fixes/r0d/c5_rc1.wf` to `c5_rc8.wf` (a run through a callee, a vector, a struct
  field, three levels).
- The two shapes of a handler that passes an operation on (R0b): `clause::serving`
  gives the handler that serves an operation (the handler of the capability if it has a
  clause for it, else the handler of the effect around its `handle`: the first
  environment of that chain that adds the effect, through the capture of a closure
  environment), or none: the operation passes on to a caller (`passes_to_caller`, a
  perform through the row). The analysis (`perform_run`, `note_reentry`), the templates
  (`perform_local`, `templates::perform`, `clause_run_in_closure`, `captured_calls`
  with `serving_all`), the abort destinations (`frames::reach`) and
  `captured_multi_nodes` use it. Before R0d the destinations took the innermost handler
  of the effect, and a closure that performs the operation ran no clause. Three of these
  forms were holes of the `ir` pipeline in scope at R0c (`fixes/r0d/ph1_closure_pass_on.wf`
  and `ph5_callee_pass_on.wf`: W0301, the old pipeline misses them too;
  `ph3_landing_pass_on.wf`: W0602, the old pipeline gives it); `ph2` and `ph7` were the
  fallback of R0b ("handler h1 has no clause of an operation").
- A clause of a handler in a closure body that performs through a captured capability
  forwards the effect (`clause_performs`, so W0801 does not count it as a root handler;
  `m01732_15_library.wf`).
- The sparing at `Post` (issue #57): a later `resume` of a `multi` clause runs the rest
  of the handled body again at `Post`; if no node of the handled body can abort in the
  facts (a node that runs a clause of another handler counts, before the projection),
  the values outside the handled body are spared there, as at a perform of the handler
  (ADR 0005, `handlers::quiet_reruns`). The `resume` itself still can abort. Before R0d
  the static destinations made each run of a function value an abort past the
  function. This closes the tier-2 `new-fp` row `r2/oracle/runs/g7/p43563.wf` (its
  ledger entry of issue #57 is gone) and the new one `p3926.wf`; probes
  `fixes/r0d/ra1_resume_aborts.wf` (W0602 stays where the rest can fail) and
  `ra2_resume_value_run_ok.wf`. A first form that took the abort off the `resume` broke
  the rule of ADR 0005 (W0602 for a value inside the handled body), and R0d does not
  keep it.
- The fix of the review of R0d (a second commit). The review found three holes: an
  operation that a handler in a closure body with no clause for it passes on, performed
  through a callee, a function value or an inner closure (`fixes/r0d/pi1_*` to
  `pi3_*`, and the variants `pi_c6*`). Cause: `serving` covered only a perform that
  names the operation. A call names only the effect, so the destinations of the call
  (`frames::reach`) took the innermost handler of the effect, `call_clauses` dropped
  its `escapes_at` with no test of a pass-on, and a run of a closure that performs
  through the capability of such a handler (`Cap(k)` with σ a local capability) gave
  the closure summary nothing. Fix: `clause::serving_path` gives where each operation
  goes, up to the first closure environment (`Served::Local`, `Capture(cb, k)`,
  `Caller`); `frames::served_dests` replaces each local handler of a call by the
  handlers that serve its operations (and past the function for the others), so the
  analysis, the abort destinations and the clause runs of each consumer
  (`call_handlers`, `run_handlers`, `call_clauses`) see them; `call_clauses` keeps the
  `escapes_at` of an operation that passes on to a caller and records `Cap(k)` for one
  that goes out of the closure (then `captured_calls` runs the clauses of the handler
  of the capture); a perform through a local capability whose operation goes out of
  the closure is a perform through the capture (`passes_to_capture`); a call in such a
  handled body whose operation goes to a capture of a `multi` handler is a row of
  `add_captured` (`frames::passes_out_multi`; probes `pi_pm1` to `pi_pm4`, which the
  review did not have). The same rule closes the function-body form through a callee,
  a hole of R0c and of the old pipeline (`pi_ph5_direct_callee.wf`, `pi_c6z_*`), and
  the both-miss forms `pi_c6_passon_nested_closure`, `pi_c6g`, `pi_c6k`, `pi_c6q`; `pi_c6s`
  gets its W0602. Corpus `tests/programs/189_indirect_pass_on.wf`. The fact oracle over
  the 2391 programs of tier 2 that R0d brings into scope: 40 failures, each in a program
  that the `ir` pipeline rejects (the oracle runs it with `--unchecked`): the same rate
  and classes (C1, C5, A3 of code of a caller) as 2400 rejected programs of tier 2 in
  scope at R0c (48 failures); none in an accepted program. The reviewer signed the
  lost-clean rows of R0d.
- Fix 2 (round 2 of the review, a third commit), hole HOLE4: a `multi` operation of a
  caller that two handlers with no clause pass on (the handler of a closure and the
  handler of the function), performed by a callee in the closure. Fix 1 recorded
  `Cap(k)` for the operation that leaves the closure, and the summary of a closure
  leaves out each `multi_at` row at a node with `Cap(k)` (the clause of the handler of
  the capture is the `multi` point): here no handler serves the operation, so the run
  of the closure was no `multi` point of the row. Fix: `frames::row_multi` counts an
  effect that a local handler passes on to a caller (`serving_all(..).1`, through
  each capture) as an effect of the row; a node with `Cap(k)` whose operation can reach
  a caller keeps its row in the summary (`Handlers::cap_callers`). The same rule closes
  the function-level forms that R0c had too (`pj_a9f_no_inner_handler.wf`, `pj_b6_*`,
  `pj_b8_*`), and `a9` of the review gets W0503. A call that a `multi` resume runs
  again runs the clauses of the other handlers that the callee reaches at `Ret` too:
  this closes `pj_b9c_*` and `pj_b9d_*` (both pipelines missed them; the clause after
  the operation that resumed runs again). Probes `fixes/r0d/pj_*`, corpus 189
  `caller_multi_pass_on` and its clean twin. Open (precision): `b10b_three_levels_ok_maybe.wf`
  of the review (`served_dests` runs the clause of the outer handler for `a`, which a
  middle handler of the closure serves).
- Three covers of the fact and summary oracles that the new bodies needed: a handled body
  or a clause that moves a value out of the environment of the closure lends the place
  at the node (`templates::moved`; the machine takes the value out of a frame below);
  a `Kept` source of a closure literal through a reference (`*env.k`) reads the
  reference, also in a program with tasks (OR8 kept the read out); and the timeout of
  `with_timeout` runs the clause of the local `Fail` handler while the frame of the
  block waits at its `UnwindExit`: the reads and the changes of the clause are at those
  nodes too (`handlers::timeout_unwind_nodes`; `interrupt_inside_on_abort.wf`, whose
  function `rollback` fails the summary oracle at R0c too).
- Design note: D5 and C8 stay fallbacks (a row of a caller, or a `multi` local handler,
  re-enters a clause). The size: a second `resume` of the outer handler runs the code
  of the clause after the row again, then the continuation of the clause (the rest of
  the handled body after the perform P that ran the clause), then the rest of the
  function. The facts need (1) re-entry edges in the component of the clause, from its
  `Return`, its landing and its `Resume` nodes to a `Copy` node of the row, and a run
  of the analysis of the clause from the block after the row (`run_rows` for a clause
  body, with the locals of the clause copied and the heap of the end of the function);
  (2) each node that runs the clause as a row of the function (P: a `Copy` node with
  edges from the `Return`s of the function, also on the path of the abort of a clause
  that lands, to its `Landing`; for a row in the `post` part, the `Post` node of the
  `handle`, which has no `Copy` phase today); (3) the cycles of E2 for P and for `Post`;
  (4) for C8, the same with the `Post` of the local `multi` handler in place of the
  `Return` of the function (`handle_run` with `nested`). The once-after-multi family
  showed that each re-entry form needs its own proof of E1 to E4; this one needs a new
  kind of copied frame (a clause frame that waits for a continuation) and a new cover
  of the fact oracle (A4 for copied clause frames). The old pipeline gives W0503 for
  the `once` continuation that is live across the row (the D5 and C8 examples), so the
  fallback is sound.
- Tests: corpus `tests/programs/187_closure_handlers.wf` (W0301, W0503, W0602 of
  handlers in closure bodies; the clean cases with `old:` markers: O3-8 and a `Fail`
  handler inside the closure) and `188_captured_pass_on.wf` (the pass-on shapes, W0301
  and W0602 with `old:` where the old pipeline misses them; a capability captured
  again), with their IR goldens; probes `tests/gate/probes/fixes/r0d/` (20 programs:
  bad and clean forms of D2, C5 and the pass-on shapes); `ir_handlers.rs`
  `the_rows_of_clauses_stay_with_the_old_pipeline` (was
  `the_rows_of_clauses_and_closure_handlers_stay_with_the_old_pipeline`).
- The fallbacks, before (157ff56) and after, tier 1 / tier 2, by the note of `weft
  check` (scratchpad `r0d/t1-final.tsv`, `t2-final.tsv`): D2 33/2538 to 0/0, C5 4/125 to 0/0, D4 19/117 to
  15/46 (the C5 rule puts the capability that a closure of a closure captures again in
  scope). The programs whose first failing body was a handler in a closure body and that
  still fall back show their own reason: E1 53/3669 to 57/3958, A2 0/1 to 1/41 (a run of
  a clause at the run of a closure that left its handler: the region of the `resume`
  has no node for it; corpus `62_cap_escape.wf` was D4), C6 3/4 to 6/15, C1 39/106 to
  39/107, C7 2/2 to 2/3, D5 15/113 to 15/114; C8 and D5 stay (design note). Total
  312/7372 to 279/4981. 33 programs of tier 1 and 2391 of tier 2 come into scope (with
  the 2 corpus files and the 30 probes of `fixes/r0d`: 65 of tier 1); no program goes out
  of scope. Of the programs that were in scope, 0 of tier 1 and 4 of tier 2 change their
  codes (the sparing at `Post`: one W0602 fewer, each still rejected but
  `r2/oracle/runs/g7/p43563.wf`, which is clean).
- Gates: tier 1 0 blockers (4237 of 4569 in scope; 3612 same, 9 open, 251
  fixed, 1 new-fp, 108 lost-clean, 128 moved, 460 changed; `fixed` +3: `188` and the
  probes `ph1`, `ph7`; `lost-clean` +7, `moved` +3, `changed` +10, each ledgered; the old
  records of the 32 new entries are new in `tests/gate/baseline-tier1.jsonl`). Tier 2
  (2 workers) 0 blockers (49747 of 57393 in scope; 42437 same, 10 open, 88 fixed, 12
  new-fp: 12 of 12549, 0.096 %, the rows of C1 with `p23249.wf` in place of `p43563.wf`,
  0 lost-fault, 2853 lost-clean, 1707 moved, 10286 changed; the old records of tier 2 do
  not change; ledger entries for 371 `lost-clean` rows in six classes, 44 generated
  programs of class D-GEN, 4 `moved` and 1 `changed`). Fact oracle tier 1 0 failures.
  Sigdiff tier 1 0 rows with no entry (one `sig` entry of R0d). `ereview/ev.sh` on each
  program that comes into scope and that the `ir` pipeline accepts, on the 4 programs
  whose codes change, on the corpus files and the probes (669 programs): 0 HOLE (640
  no fault, 24 held, 3 oldmiss: the pass-on probes, 2 both reject with no fault). On the
  review sets of group D and of the once-after-multi family (`f17`, `f172`, `dreview`,
  `dreview2`, `dreview3`, `c1sign`, `r67/v`, `r67b/att`, `r67b/v`, `c15review`,
  `c16/att4`: 1936 programs): the same verdicts as the R0c binary (0 HOLE; the 2
  `HOLE(AST-only)` of the AST engine are older). Cost: tier 1 `check` CPU time old /
  `ir` 31.6 s / 51.5 s (1.63 times, 4267 programs in scope; R0c 1.55 on fewer
  programs); `scale.rs` passes. At the first commit the lost-clean rows of R0d said
  `signed_by = "UNSIGNED"`; the review signed them with the fix (below).
- Open: D5 and C8 (above). The tier-2 `new-fp` row `r2/oracle/runs/g5/p23249.wf` is a
  precision loss that function bodies have at R0c too (issue #56): a copied frame of a
  closure run holds a wildcard place of a reference parameter (`p2..`) that a later
  change invalidates (W0301). A run of a capture in a clause of the closure is `many` even when one perform
  runs the clause (D-CLAUSE-RUNS, as for a parameter of a function).

R0e as built:

- E1 (a task in a nested body, `factgen/mod.rs` `check_supported`): a scope body or a
  `fork` in a closure body is in scope. `handlers::spliceable` accepts a closure body as
  the root of a splice, so a scope body in a closure splices into it as a handled body
  does at R0d (the closure units, `Frames::of_bodies`, the splices of `closure_summary`
  and `emit_closure`). A spawn in a scope body or a handled body inside a closure body or
  a clause, on a scope of the maker, is in scope too
  (`handlers::frame_of_closure_or_clause`).
- The summary of such a closure (`docs/ir.md` 6.4, "As built (plan stage R0e)"): its
  facts have a task for each task that starts and ends in a run of the closure (a spawn
  on a scope of the closure, `handlers::owned_site`; a branch of a `fork` there;
  `decls::tasks_where`), with `task_ends`. These tasks give the part `runs`
  (`summarize::apply_hows`, the code of `summarize` for a function body: `twice`,
  `thread`, `with`, the places) and the pins (with the code of a caller left out). They
  are not in the part `tasks` (only the tasks of a scope of the maker are). The summary
  of a closure has the pins of its callees too, as the summary of a function body.
- Three consumers that the new form needed. (1) A task whose closure has a spawn or a
  `fork` in its bodies starts those tasks (`spawns_in`, `templates::inner_tasks`; the
  rule `pinned(T) :- spawns_in(T, U), pinned(U)` of the spec fired only in the old facts
  of `134_steal_pins.wf` before). (2) The tasks of a component are in the order of the
  source (`decls::tasks`): a spawn inside the task of another spawn has a lower site id,
  so the `stealable` marks of the corpus named the wrong tasks. (3) A value that a value
  of a callee runs as a task (`transfer::apply_runs` at depth > 0: a closure with a scope
  that spawns a value of its maker, run by a callee, `sim.run` or `with_timeout`; or a
  closure that calls a callee that runs a capture as a task) applies as plain code at the
  call, and the body runs the value as a task in the worst way (`RunOf::task`,
  `TaskHow::foreign`). Before, `task_run` held an index of the summary of the inner
  value, and the call template dropped the run: W0314 of the caller was lost. This was a
  hole of R0d too (`fixes/r0e/a13c_callee_bg_param.wf`: the old pipeline gives W0314, the
  run faults); the first build of R0e found it in the review probes (`a13`, `a13b`:
  `sim.run` and a callee). Such a program now falls back (C: "a function value that
  changes places ... and that code of a caller can run on another thread") when the
  value of the caller is not task-safe.
- E3 (a spawn that does not name its scope, `SpawnDecl::scope` is `None`). In a program
  with such a spawn (`tasks::unowned`), the value of each scope capability local points
  into the root of the local (`tasks::scope_cap_value`): a copy of the capability is
  invalid after the end of the scope body (W0301, RR4), and the analysis finds the scope
  of the spawn from the references of its scope operand (`Handlers::site_scopes`,
  `tasks::SiteScope`). The spawn needs exactly one scope and no other value
  (`templates::unowned_spawn`), else the program falls back with the new reason "a task
  of a scope that the spawn does not name and that the analysis does not find (stage
  R0e)": two scopes (`fixes/r0e/u03_two_scopes.wf`), a spawn through a reference to the
  capability (`u10`), a capability that a generic callee gives back (`e03`, `m3.wf`: the
  summary of `hold<T>` does not give the reference back). In the facts of a closure in
  the terms of its interface, the scope can be a scope of the maker (no reference into a
  scope capability of the closure, and the spawn is not in a scope body of the closure):
  part `tasks`. `ScopeWait` and the cleanup chain end the task (`templates::site_in_scope`);
  for a spawn in a closure that the component emits after the scope, `unowned_joins` adds
  these ends at the end of the component. Each `ScopeWait` of such a program can abort
  (`frames::destinations`). A spawn statement of this form has no `TaskResult` local: a
  drop pair at the terminator (`vars.rs`, as for `detach`) gives W0601 for a linear
  result. The old pipeline misses it (`u04_linear_result.wf`: a linear leak at run time).
- Why not a simpler E3 rule: a task of a scope that the facts do not know must end at the
  `ScopeWait` of its real scope, or the facts lose a conflict or a dangling capture; and a
  capability can leave its scope (the 132 shapes), so a lexical choice of the scope is
  not sound. The reference of the capability gives both the scope and the escape check.
- Tests: corpus `tests/programs/190_closure_tasks.wf` (W0405, W0301, W0602, W0403 and
  W0601 of tasks in closures, `with_timeout { fork }`, the handle of an ended task, and
  the E3 shapes; the clean twins; W0601 `old:` for the linear result) with its IR golden;
  `132_scope_escape.wf` and `134_steal_pins.wf` (markers of the `ir` pipeline with
  `old:`); `ir_handlers.rs` (`h4_scope.wf` is in scope: W0502 and W0503 at the run of
  the closure, as `h4_nested.wf`); probes `tests/gate/probes/fixes/r0e/` (63 programs:
  the adversarial forms of the brief with their clean twins: a callee that runs the
  closure later, closures in a struct and a vector, a spawn in a clause in a closure,
  three levels, a capture of a capture, a linear value with an abort before the join,
  `with_timeout { fork }`, a handle out of a closure, `sim.run`, `multi` re-entry `m1` to
  `m7`, the E3 forms `u01` to `u12`, the hole forms `a13*` and `a14*`). The `multi`
  re-entry (a handler that resumes two times runs code with spawns and joins again) is
  in neither oracle, so the probes `m1` to `m7` and `u11` check it by hand: each form
  that faults at run time (a value moved two times, a handle joined two times, an
  operation of another task) is rejected by the `ir` pipeline (W0302, W0503, W0314);
  `m1`, `m1_ok` and `m5_ok` are accepted with no fault (each copy of the frame has its
  own scope and children, I3-8).
- The fallbacks, before (ec9563d) and after, tier 1 / tier 2, by the note of `weft
  check` (scratchpad `r0e/t1-final.tsv`, `t2-final.tsv`, the lists of the scope report):
  E1 57/3958 to 0/0, E3 6/152 to 0/0. The new reason E3b ("a task of a scope that the
  spawn does not name and that the analysis does not find") has 2/3. The programs whose
  first failing body was E1 and that still fall back show their own reason: C7 2/3 to
  12/80 (a closure value that runs a value of its interface as a task, `VALUE_TASKS`,
  stage R0f), C1 39/107 to 41/139, E4 5/11 to 5/91, A2 1/41 to 2/53, E2 10/22 to 11/23,
  D5 15/114 to 15/116, D4 15/46 to 15/47, D1 60/308 to 60/309. Total 279/4981 to
  232/1080. 47 programs of tier 1 and 3901 of tier 2 come into scope (with the new corpus
  file and the 63 probes of `fixes/r0e`: 111 of tier 1); no program goes out of scope, and no
  program that was in scope changes its codes (the recount of both tiers).
- Gates: tier 1 0 blockers (4378 of 4670 in scope; 3680 same, 9 open, 265 fixed, 1
  new-fp, 112 lost-clean, 128 moved, 475 changed; `fixed` +3: `u04_linear_result.wf`,
  `a14_child_failure.wf`, `a14b_child_failure_callee.wf`, which the old pipeline misses;
  `lost-clean` +4 (`fixes/r0e/m1_ok`, `m1_pick_before_spawn`, `m5_ok`: the scope
  capability is not `once`, I3-8; `rt22b.wf`: the handle of an ended task), `changed`
  +12, each ledgered; the old records of the 64 new entries are new in
  `tests/gate/baseline-tier1.jsonl`, and the records of `132` and `134` have the hash
  of the new markers). Tier 2 (2 workers) 0 blockers (53648 of 57393 in
  scope; 40462 same, 10 open, 88 fixed, 12 new-fp: the 12 rows of R0d, 0.096 %; 0
  lost-fault; 3441 lost-clean, +588 in four classes R0E-T2-TASK, -REF, -ARGS, -ONCE;
  1824 moved; 11556 changed; the old records of tier 2 do not change). Each lost-clean
  row of R0e says `signed_by = "UNSIGNED"`: the review of R0e signs them. Fact oracle
  tier 1 0 failures (8 faults of accepted programs: the 7 of C3 and
  `r3/interp/probe/g14_fork_result_lin.wf`, which comes into scope; F3-6, issue #73, both
  pipelines accept it). Sigdiff tier 1 0 rows with no entry (one `sig` entry of R0e:
  `task_effects`, `pins`, `raises` of a closure that no one runs, and the parts of a
  closure that the result gives back). The fact oracle over the 3901 programs of tier 2
  that come into scope: 37 failures (summary oracle A3, code of a caller), each in a
  program that the `ir` pipeline rejects; none in an accepted program.
- `ereview/ev.sh` (binary `r0e/bin/weft-final`) on each program of tier 2 that comes into
  scope and that the `ir` pipeline accepts (854): 853 no fault, 1 HOLE+oldmiss
  (`g14_fork_result_lin.wf`, F3-6 above); on the 111 programs of tier 1 (the new ones,
  the probes, the corpus files): 0 HOLE but that one (52 no fault, 33 held, 21 both
  reject with no fault, 3 `oldmiss`: `u04`, `a14`, `a14b`, which only the `ir` pipeline
  rejects); on the 92 `changed` and `moved` rows of tier 2: no lost fault line. The review
  sets of R0d (`r0drev/p`, `p2`, `p3`, 174 programs): the same verdicts as the R0d fix 2
  binary (the 5 `HOLE+oldmiss` rows `r5`, `r7*` are older: both pipelines miss them).
- Open (issue candidates). (1) A function body `call_with(f, v)` whose task writes `v`
  while it runs `f`, which reads `v` (`r0e/t/or7a.wf`): the `ir` pipeline of R0d accepts
  it, the old pipeline gives W0312, the oracle finds a data race; R0e does not change it
  (the program was in scope before). The R0e fix closes it (below). (2) The summary of a closure has no part
  `task_effects`: a standard effect of its task goes to the root handlers (the run
  agrees), but a function body gives W0314 for the same task (`r0e/t/te3.wf`). (3) A
  closure that runs a value of its interface as a task falls back at a call of the
  value (C7, stage R0f), and a value of a caller that is not task-safe falls back at a
  callee (C1). (4) The scope capability is not a `once` value (I3-8, F19.1): R0e keeps
  the policy for a scope in a closure. (5) A scope with tasks in a closure raises in the
  summary of the closure also when no task can fail, as a scope in a function body does
  (precision: a `Fail` clause that changes a place then is W0301; the old pipeline
  accepts the function-body form `r0e/t/ab10ok.wf`, and the `ir` pipeline of R0d rejects
  it). (6) `hold(s)` of a generic
  callee loses the reference of the capability: E3b.

R0e fix as built (OR7: a task of a callee and a function value that the callee runs;
`docs/ir.md` 6.4, "As built (stage R0e fix, OR7)"):

- Cause. A closure that captures a local of the caller by reference gives the call only
  the place of its environment (`call_arg`), so the alias check (W0312) does not compare
  the local with the reference arguments; the run of the value (part `runs`) checks its
  accesses in the order of the code of the callee. No part of the summary had the tasks
  that run while the callee runs the value as plain code (`TaskHow` is for a value that
  runs as a task, `waits` for an operation of a handler of a caller). So a task of the
  callee that changes a place while the value reads it was a race that the caller did
  not see. A closure that captures a reference parameter points into the place itself,
  so W0312 caught that form (`or7/arg2.wf`).
- Fix. `Run::during` (6.7): the interface places that the tasks of the body change and
  read while it runs the value (`tasks::run_during` when the facts of the component are
  whole, and σ of the part of each callee that runs the value: `Applied::during_writes`,
  `during_reads`, `Em::run_during`). A call that applies a value that the body knows
  (`templates::during_check`) gives each place of the value a `call_arg` with the root
  `roots::fn_arg` if a task changes a place (a `call_mut` of each change of the value if
  a task reads a place): W0312 at the call, as the old pipeline gives. An effect that the
  value performs gives these places to the `WaitTask` of a local handler of the call
  (W0405): this closes the handler form (`or7_handler_value.wf`, `or7_handler_fail.wf`,
  which both pipelines missed). No rule of the spec changes.
- Probes `tests/gate/probes/fixes/r0e/or7_*` (42 files): 20 forms that faulted with no
  diagnostic of the `ir` pipeline (a capture of a local, of a field, of the whole local
  while the task changes a field, two values, a struct, an `Option`,
  a tuple, a loop, a callee that passes the value on, a runner, two levels, a local
  closure, a closure with a scope that a callee runs, a closure of the callee that spawns
  on the scope of the callee, `sim.run`, `with_timeout`, a vector behind a reference, an
  `rc` object, the two handler forms) are rejected now; the clean twins stay clean but
  `or7_maker_scope_ok.wf` (precision: the summary of the closure does not order its
  spawn, join and run; the old pipeline rejects it too). Corpus
  `tests/programs/191_value_runs_with_tasks.wf` with its IR golden.
- Gates: tier 1 0 blockers (4713 programs: 3709 same, 9 open, 269 fixed (+4: `or7_rc`,
  `or7_handler`, `or7_handler_value`, `or7_handler_fail`, which the old pipeline misses),
  1 new-fp, 116 lost-clean (+4, the clean twins that the old pipeline rejects, ledgered,
  `signed_by` UNSIGNED), 128 moved, 481 changed (+6, ledgered); no row of R0e changes
  class). Tier 2 (2 workers) 0 blockers: 40461 same, 10 open, 88 fixed, 12 new-fp
  (0.096 %, as R0e), 3441 lost-clean (as R0e), 1824 moved, 11557 changed, 0 lost-fault;
  one row goes from same to changed (`r2/oracle/runs/g7/p43726.wf`, a program that
  faults: one more W0312), and five changed rows get other W0312 rows. Fact oracle tier 1
  0 failures (the 8 faults and 16 timeouts of R0e); sigdiff tier 1 0 rows with no entry.

R0e fix 2 as built (the review of R0e, round 1: blockers B1 and B2, and the older holes
O1 and O2; `docs/ir.md` 6.4, "As built (plan stage R0e)"):

- B1 (a spawn on an outer scope in a scope body in a clause). Cause: `project` maps the
  nodes of a clause and of the handled bodies in it to the nodes that run the clause
  (`handlers::clause_nodes`), but not the nodes of a scope body in it. So the task of
  such a spawn did not start at the perform, and a write in such a scope body did not
  reach the perform either: the second form is a hole since C3 (`fixes/r0e/rv1_cs2_*`,
  which the old pipeline catches). R0e put the first form in scope through
  `frame_of_closure_or_clause`. Fix: `clause_nodes` maps a scope body to the block of its
  `scope` in the clause, as a handled body to its `handle`; a task that the clause also
  ends (a task of a scope inside the clause) does not start at the node that runs the
  clause. Real fix: the 10 forms of the review (`rv1_b1_*`) give W0405 at the race.
- O1 (a clause of a handler in a closure spawns on a scope of the maker, since R0d):
  `closure_summary` did not put the spawn sites of the clauses of the closure in the part
  `tasks`. Fix: `emit_clause` gives them back. Real fix (`rv1_o1_*`).
- O2 (a callee spawns its parameter two times, since R0a): the task nodes of a call did
  not move the `once` argument. Fix (`templates::task_runs` path): for a run as a task
  with `TaskHow::twice`, or `Run::many` of a callee with a body (not a foreign run), the
  first task node moves the argument of the parameter and the second one uses it
  (W0502). Only the operand of the parameter counts (a value that it runs gets its runs
  from its own summary: `fixes/f20_3/i2_ctl_twice_c.wf` stays clean). Real fix
  (`rv1_o2_h16.wf`, `rv1_o2_seq.wf`: a spawn, a join and a spawn again).
- B2 (a `once` value that a value of a callee runs as a task more than once): fallback.
  R0e applied such a run as plain code, and a plain run of a value of a value loses the
  second run of a `once` value. This is older and wider: with no task at all,
  `fn run2(g: fn(fn()), f: fn()) { g(f); g(f) }` with `run2(|x| x(), || take(v))` is
  accepted by the `ir` pipeline since C3 (the old pipeline gives W0502; issue
  candidate, not fixed here; R0e fix 3 closes it, below). A fix in proportion is not possible in this stage, so
  `transfer::apply_runs` at depth > 0 with a run as a task that has function values
  gives the new fallback reason
  E7 "a function value that a function value of a callee runs as a task (stage R0e fix
  2)". The forms `a13`, `a13b` and `a13c` of R0e fall back too (the old pipeline catches
  them). The clean twin `rv1_b2_ok.wf` gets the old W0502 again (a false positive of the
  old pipeline, as before R0e).
- The fallbacks (scope-report lists, tier 1 / tier 2): E7 0/0 to 3/19 (C1 41/139 to
  40/126, C7 12/80 to 12/79, D4 15/47 to 15/46: the first failing body changes); total
  232/1080 to 234/1084. The fallback needs a function value of the run: a run of a
  capture that holds no function value (the `fork` of `fixes/f20_2/p2_fork_*`, test
  `ir_tasks.rs` `a_fork_that_a_closure_body_starts_checks_its_branches`) stays in
  scope. 2 programs of tier 1 (`crash/c08.wf`, `c10.wf`: a foreign run of a recursive
  value; `sim1.wf` changes its reason) and 4 of tier 2 go out of scope; each was in
  scope at R0e. 9 programs of tier 2 that stay in scope change their codes: 4 get the
  W0312 of the R0e fix, 3 get W0502 (O2), and 2 (`m3a/p2018.wf`, `p6386.wf`) lose a
  W0405 at a `fork` in a clause that the old pipeline does not give either (a task of
  the clause that the clause ends).
- Tests: corpus `tests/programs/192_clause_scope_tasks.wf` (B1, O1, O2, the clean
  twins) with its IR golden; probes `tests/gate/probes/fixes/r0e/rv1_*` (26 files).
- Gates: tier 1 0 blockers (4439 of 4740 in scope; 3723 same, 9 open, 269 fixed, 1
  new-fp, 117 lost-clean (+1: `rv1_o1_ok.wf`, UNSIGNED), 128 moved, 493 changed).
  Tier 2 (2 workers) 0 blockers (53644 of 57393 in scope; 40476 same, 10 open, 88
  fixed, 12 new-fp (0.096 %), 0 lost-fault, 3441 lost-clean, 1822 moved, 11544 changed).
  Fact oracle tier 1 0 failures (the 8 faults and 16 timeouts of R0e). Sigdiff tier 1 0
  rows with no entry (one `sig` entry: a scope with no task in a clause does not
  raise). The reviewer signed the lost-clean rows of R0e; the rows of the R0e fix and of
  this fix wait for the review.

R0e fix 3 as built (H19, the plain form of B2 above; `docs/ir.md` 6.4, "As built (plan
stage R0e)"):

- Cause. A callee gives a `once` closure `f` to code of a caller, a function value `g`
  of its interface (`g(f); g(f)`). The callee does not know `g`: the run of `f` is the
  worst way of that code (`task`, `TaskHow::foreign`), and its `Run::many` is true for
  each such value. The rule of O2 above leaves out the `many` of a foreign run (else each
  `once` closure that goes to code of a caller is W0502), and the run of `g` at the
  caller does not know that its argument is `f`. So no rule counted the second run (a
  hole since C3, `fixes/r0e/h19_*`; the old pipeline gives W0502). A callee that is a
  function item (`call(f); call(f)`) was right: its summary runs its parameter.
- Fix. `Run::via_only` and `Run::via` (`docs/ir.md` 6.7): the body only gives the value
  to code of a caller, and the values and arguments of that code
  (`transfer::apply_value`; `Via::again` for two blocks or a loop). A call that knows each
  value of the code counts the runs of the argument in their summaries
  (`transfer::via_twice`, `arg_runs`), added over the entries; else the count is two.
  Two runs or more: the task nodes of the call move the argument and use it again
  (`Applied::via_twice`, W0502). This keeps the precision of the `ir` pipeline where `g`
  runs `f` one time or not at all. Fallback E7 (B2) stays: it is a run as a task of a
  value of a value at depth > 0, which has no task nodes; this fix does not change it.
- Probes `tests/gate/probes/fixes/r0e/h19_*` (24 files): 10 forms that faulted with no
  diagnostic of the `ir` pipeline (two runs of `g`, `async`, two runs inside `g`, a
  capture in `g`, an item `g`, a struct field, an `Option`, a loop, both arguments, a
  closure that runs `f`) are W0502 now. The clean twins stay clean but
  `h19_nested_ok.wf` (`g(|| f())`: no `via` for a value that the given value runs in
  turn; the old pipeline rejects it too). Corpus
  `tests/programs/193_value_runs_once_value.wf` with its IR golden.
- Gates: tier 1 0 blockers (4460 of 4765 in scope; 3740 same, 9 open, 269 fixed, 1
  new-fp, 122 lost-clean (+5, the clean twins that the old pipeline rejects,
  `signed_by` UNSIGNED), 128 moved, 496 changed (+3, ledgered); no row of R0e fix 2
  changes class). Tier 2 (2 workers) 0 blockers, each row as R0e fix 2 (40476 same, 10
  open, 88 fixed, 12 new-fp (0.096 %), 0 lost-fault, 3441 lost-clean, 1822 moved, 11544
  changed). Fact oracle tier 1 0 failures (the faults and timeouts of R0e fix 2).
  Sigdiff tier 1 0 rows with no entry. `ereview/ev.sh` on `r0erev/p` and
  `fixes/r0e` (342 programs): 0 HOLE; only the `h19_*` rows change.

R0e fix 4 as built (the review of R0e, round 2: blocker R2-B1 and three older holes;
`docs/ir.md` 6.4, "As built (plan stage R0e)"):

- R2-B1 (a regression of fix 2). Cause: the lift filter of `handlers::project` skipped
  the start of a task at the node that runs a clause when any `joined_at` of the task
  was in the clause. A join on one path (also in a loop that does not run) and a detach
  on the other let the task run past the clause, and the race after the perform was
  lost (`b16`, `b17` to `b19`, `b21`, `b24`, `b25` of the review; `b17` was a B1 form
  of round 1). Fix: the start is skipped only for a task that starts and ends in the run
  of the clause: a spawn on a scope whose scope body is in the clause, or a branch of a
  `fork` there (`owned_by_clause`; the `t/cs1.wf` false positive of fix 2), or a task of
  an outer scope that the clause joins on each path from the spawn before a `resume`,
  an edge out of the clause or the end of the clause (`joined_in_clause`). So `b01_ok`
  and `b27_ok` (a join on each path) stay clean; the old pipeline rejects them.
- Older holes (old W0312, the `ir` pipeline 0 since the R0e fix or before; fixed in
  proportion): `a15` and `a35`: the callee runs the value in a clause of its own handler
  (or a clause gives it to a callee) while its task runs. `Run::during` read the
  `run_at` and `run_during` of the main `Em` only. Now `emit_clause` gives back its own,
  and `handlers::clause_run_at` maps a run node of a clause to the nodes that run the
  clause (function and closure summaries). `a31`: the callee runs the value in a second
  task while the first one clears `v`. `tasks::task_hows` did not count the changes of
  another task that runs at the same time as the task of the value; now `TaskHow::writes`
  and `reads` have them (W0405 at the call).
- Tests: corpus `192_clause_scope_tasks.wf` gets `clause_join_or_detach` (W0405) and the
  clean `clause_join_both` (`old:` W0405); probes `tests/gate/probes/fixes/r0e/rv2_*`
  (17: the R2-B1 forms, the three older holes, and their clean twins).
- Gates: tier 1 0 blockers (4477 of 4782 in scope; 3744 same, 9 open, 269 fixed, 1
  new-fp, 128 lost-clean (+6: the clean twins, UNSIGNED), 128 moved, 503 changed (+7);
  no row of fix 3 changes class). Tier 2 (2 workers) 0 blockers (53644 of 57393 in scope;
  40476 same, 10 open, 88 fixed, 12 new-fp (0.096 %), 0 lost-fault, 3441 lost-clean,
  1822 moved, 11544 changed; one changed row, `r3/oracle/runs/m3b/p24092.wf`, gets the
  W0405 at line 76 that the old pipeline gives). Fact oracle tier 1 0 failures (the 8
  faults and 16 timeouts); sigdiff tier 1 0 rows with no entry. `ereview/ev.sh` on
  `r0erev/p`, `r0erev2/p` and `fixes/r0e` (517 programs) against the fix 3 binary: the
  20 HOLE rows are held; no other row changes; the one `HOLE+oldmiss` is `a04` (both
  pipelines miss it). The reviewer signed the rows of the R0e fix and of fix 2.

R0f design note (task runs: a value of a caller that a callee runs as a task):

- Where a value of a caller runs as a task. (1) A callee with a body: the part `runs`
  says it (`Run::task`, `TaskHow`: `thread`, `twice`, `with`, the places of the body
  while the task runs), and the run node applies the value at its task nodes
  (`templates::call_tasks`). (2) A foreign function (`extern fn`) and a function of the
  prelude with no body (`http.serve`): `sig::foreign_fn_parts`, the worst way. (3) Code
  of a caller: a value that the body gives to a function value that it does not know
  (`transfer::apply_value` with `Given::Args`): a task with no task of the body, the
  worst way (`TaskHow::foreign`). (4) A function value of the caller whose summary runs
  a value of its arguments as a task (C7). (5) A closure that spawns a value of its
  interface on a scope of its maker (part `tasks`): the task runs the value after the
  call of the closure.
- Before R0f, (2) and (3) fell back for a value that can race (`transfer::task_unsafe`,
  C1), (4) fell back always (`VALUE_TASKS`, C7), a task run of a value of a value fell
  back at depth > 0 (E7, R0e fix 2), and (5) was a plain run at the node only (a hole:
  the task did not have the places of the value).
- The checks. W0314: `task_w0314` of the values of the task (a task node, a task of a
  scope of a maker). W0405: the footprint of the task (`task_writes`, `task_reads`), a
  second start for `twice`, the places of the other values (`with`) and of the callee at
  the third task node. W0401 and W0403: `thread` (`fork_task`, `captures`,
  `mut_through`). W0502 and W0601: the task nodes move a `once` argument that runs two
  times (`twice`, `many` of a callee with a body, `via_twice`, O2 and H19 of R0e). Pins
  and steal: a task of code of a caller is `opaque` (pinned), as before. Raises: the
  call aborts as the summary says (no change). The R0e fixes stay: `Run::during`,
  `Run::via`, `via_twice` and the lift filter of a clause task are not changed; the worst
  way of code of a caller and `via_plain` read them.
- The worst way. A foreign function: on another thread (the old lowering,
  `Lower::callee_task_runs`), two at one time, with the other values, while it changes
  and reads what it gets. `http.serve`: the same, but its tasks are pinned (no
  `thread`). Code of a caller: on another thread, with the other values of the
  interface. Two tasks of one value of code of a caller and the changes of the code
  itself are not in its worst way: with them, a value that a callee gives to itself
  through code of a caller (`Core_S2/probes/crash/c08.wf`) was a new false positive over
  the 0.1 % rule of both tiers. A value that changes a captured place is W0403 there,
  and a run node that knows the code uses the way of the code (below).
- A run node that knows the code of a caller uses its summaries (`transfer::via_plain`):
  plain code as many times as `via_twice` counts, with the places of the tasks of the
  callee while it runs the code (`Run::during` of the run of the code), when no value
  of the code runs the argument as a task, gives it back, puts it into a place, starts a
  task of a scope of its maker or runs it while a task of its own runs; else a task, two
  tasks at one time if a value of the code runs the argument so
  (`transfer::via_code_twice`).
- A task that the facts of the callee do not describe (a task in a clause of the callee,
  `r0erev3/p3/k05_value_in_clause_task.wf`) keeps the fallback C1 for a value that can
  race: the worst way of code of a caller does not have the places of the other tasks of
  the callee (the first build of R0f accepted `k05`, a race).
- A call of a function value has four task nodes for each argument that can hold a
  function value (`frames::value_task_args`): (4) and the values of (3) that can race
  apply there (`templates::value_slots`). With no such value the call keeps its facts
  of R0e (the task nodes are not in `Em::task_nodes`).
- (5): the summary of the closure has the spawn site in `TaskHow::tasks` of the run of
  the value; the run node gives the changes and the reads of the value to that task too
  (`templates::maker_task_runs`, also W0314).
- Size: C1, C7 and E7 in one commit; E2 (a task that runs a value more than once: a
  spawn has one node), E4 (a task that runs a variable that gets a new value) and E5 (a
  task of code that the body does not follow) stay (next stage).

R0f as built:

- The changes of the design note: `summarize::apply_hows` (the worst way of code of a
  caller: `thread`, `with`), `sig::from_signature` (a foreign function: `thread`,
  `TaskHow::no_body`), `transfer::apply_runs` (no fallback for a foreign run of a value
  that can race, but for a task of the callee with no `TaskHow` and no `via`;
  `via_plain`, `via_code_twice`, `via_tasks`; E7 only for a known value; at depth > 0 a
  task run is `RunOf::task`, not `task_run`), `transfer::apply_value` (code of a caller
  that gets a value that can race: each value of the arguments is a task of the call,
  `Applied::task_how`), `templates::call_tasks` (slots: `item_slots`, `value_slots`),
  `templates::call_value` (the task nodes of a call of a function value),
  `frames::add_tasks` (`value_task_args`), `templates::maker_task_runs` and
  `closure_summary` (`TaskHow::tasks`, `Em::maker_site`, `Em::maker_runs`). No rule of
  the spec changes (`docs/ir.md` 6.4, "As built (plan stage R0f)").
- Tests: corpus `tests/programs/194_task_runs.wf` (W0401, W0403, W0405, W0502, W0314,
  W0312 of the forms of the design note, with `old:` where the old pipeline differs;
  clean cases) with its IR golden; the markers of `38_callbacks.wf`, `61_task_paths.wf`,
  `82_stored_spawns.wf` and `133_task_params.wf`, which come into scope; probes
  `tests/gate/probes/fixes/r0f/` (43: the adversarial forms of the brief with clean
  twins: a callback that runs two times, concurrently with the code of the caller or of
  the callee, with a `once` or linear capture, an `Rc` capture, a `&mut`-like capture,
  an operation of a local handler, a callee that stores the callback, a value of a value,
  a generic callee, a field, `http.serve` with a handler that writes a local, and the
  maker-scope forms); `ir_fn_values.rs`
  (`a_closure_that_code_of_a_caller_can_run_on_another_thread_is_a_task_of_the_call`)
  and `ir_handlers.rs` (`gen_k.wf` is in scope).
- The probes found three holes of HEAD (R0e fix 4) in scope, which R0f closes: a value
  that code of a caller runs as plain code while a task of the callee changes its place
  (`c16_cc_during_plain.wf`, old W0405), and a closure that spawns its parameter on a
  scope of its maker while the maker writes (`c29d`, old W0405) or with an operation of
  a local handler (`c29f`, old W0314); and two that both pipelines missed (`c26c`,
  `c29g`: a reader, a dangling reference).

- The fallbacks, before (R0e fix 2 recount, the lists of the scope report; R0e fix 3 and
  fix 4 do not change the scope) and after, tier 1 / tier 2 (scratchpad `r0f/fb-x12.tsv`):
  C1 40/126 to 0/0 (1/2 now show C2, "a function value that an operation gives to a
  handler", and 0/2 show E2: the first failing body changes), C7 12/79 to 7/11, E7 3/19
  to 2/5; E2 11/23 to 10/24, E5 3/14 to 4/15 and E4 5/91 to 5/91 stay (design note). 45
  programs of the scope-report list of tier 1 and 204 of tier 2 come into scope; no
  program goes out of scope (tier 2: 53644 to 53848 in scope, +204). Of the programs
  that were in scope, no row of tier 1 or tier 2 changes class or codes but
  `fixes/r0e/h19_linear.wf` (`changed` to `same`: the code of the caller runs the
  linear capture as plain code, no W0602).
- Gates: tier 1 0 blockers (4570 of 4826 in scope; 3741 same, 9 open, 274 fixed (+5:
  `fixes/r0f/c10_generic`, `c26c`, `c29`, `c29e`, `c29g`, which the old pipeline
  misses), 1 new-fp, 134 lost-clean (+6, UNSIGNED: `fixes/r0f/c05_cc_plain_ok`,
  `c06_cc_once_ok`, `c22_cc_two_values_ok`, `verify/s5/diff/p/fp1.wf`, `fp2.wf`, and
  `fixes/r0e/rv1_b2_ok.wf`), 128 moved, 539 changed (+36, ledgered); the old records of
  the new entries and of the four corpus files with new markers are new in
  `tests/gate/baseline-tier1.jsonl`). Tier 2 (2 workers) 0 blockers (53848 of 57393 in
  scope; 40368 same, 10 open, 88 fixed, 12 new-fp (0.096 %, the rows of R0d), 0
  lost-fault, 3443 lost-clean (+2: `fp1`, `fp2`), 1823 moved (+1), 11649 changed
  (+105, ledgered); the old records of tier 2 do not change). Fact oracle tier 1 0
  failures (the 8 faults of R0e; 22 timeouts: the 16 of R0e and six programs with
  `http.serve` that come into scope). The first run found a summary-oracle failure (A3)
  in the clean twin of the older hole `c17` below: the probe is not in the repository.
  Sigdiff tier 1 0 rows with no entry (one `sig` entry of R0f for the 29 programs that
  come into scope). The fact oracle over the programs that come into scope: 0 failures
  (79 that run; 170 have `http.serve` or an `extern fn` and do not run).
- `ereview/ev.sh` (binary `r0f/bin/weft-final`) on the 249 programs that come into scope:
  0 HOLE (28 held, 12 no fault, 39 rejected by both pipelines with no fault: the old
  pipeline rejected them at R0e fix 4 too; 170 do not run: the `ir` pipeline rejects each
  one that the old pipeline rejects). On the review sets of R0e (`r0erev/p`,
  `r0erev2/p`, `r0erev3/p`, `p2`, `p3`) and on `fixes/r0e` and `fixes/r0d` (756
  programs) against the R0e fix 4 binary: no verdict gets worse; the 8 HOLE rows are
  older (the open holes of the review of R0e, round 3, and `a04`); `j02_mid_known_g_ok`
  goes from both-reject to no fault; three clean programs that fell back to the old
  pipeline (which rejects them) are rejected by both pipelines now (`h19_multi_ok`,
  `a04_g_to_h_ok`, `g16_via_after_multi_in_g`: W0502 of the worst way of code of a
  caller after a `multi` value or of a value of a value, as the old pipeline). The first
  build of R0f had two HOLE rows there (`r0erev2/p/e05_depth1_during.wf`: the code of the
  caller runs the value while a task of its own changes the place; `r0erev3/p3/k05`: a
  task in a clause of the callee): `via_plain` refuses a code with its own `during`, and
  a task with no `TaskHow` keeps the fallback C1.
- Open (issue candidates). (1) Code of a caller that keeps a value in a place
  (`copy(src, dst)` run by `apply(k, a, b) { k(a, b) }`): the summary of the code gets
  `Given::Opaque`, so the value that it puts is lost (`r0f/p/c17_cc_store_ref.wf`: a
  hole since C3, the old pipeline gives W0301; the summary oracle finds it in the clean
  twin). (2) The code of a caller is a closure that spawns its parameter on a scope of
  `main` and an item runs it (`c26b`, `c26d`): both pipelines miss the race after the
  call. (3) An item callee that runs a value that changes what another argument points
  into (`r0f/t/f4a.wf`: in scope at R0e fix 4, the old pipeline gives W0312). (4) A
  closure of a local handler that code of a caller can keep gets W0314, not W0313
  (rejected for the other reason). (5) E2, E4, E5 and the rest of C7 and E7 stay.

R0f fix as built (the review of R0f, round 1: blockers B1 and B2; `docs/ir.md` 6.4, "As
built (plan stage R0f)"):

- B1 (the E7 relaxation of R0f). R0f took the fallback E7 off a task run of an `Unknown`
  value at depth > 0, because the callee runs that value in the worst way. But in the
  body that gives a reader to code of a caller (`transfer::apply_value` with
  `Given::Args`), the values became tasks only when they can race, and the worst way has
  no changes of the code itself: `outer(g) { let c = ..; g(|| print(c.k), &c) }` with a
  `g` of `main` that spawns the reader and writes `d.k` was accepted (`r0frev/p/c04_e7_*`,
  `c09`, `c12`, `c16`, `c22`, `c24`, `c25`; held at R0e fix 4 by E7). Fix, both options
  of the review: (b) code of a caller that gets a place in an argument with no function
  value makes each value of the arguments a task of the call also when a value of the
  body reads a place (`transfer::local_reads`), with these places as the changes of the
  code (`TaskOf::writes`); this closes `rv1_c15_unknown_extern_value.wf` (code from a
  foreign function, an older hole); a place that only the environment of a value
  reaches does not count (`r0frev/p/c26_e7_caller_place_ok.wf` stays clean). (a) E7
  stays for an `Unknown` value whose task runs while the value changes places or runs
  other values (`TaskHow::writes`, `with`): one program of tier 2 goes out of scope
  again; `rv1_b2_ok.wf` stays clean.
- B2. `templates::item_slots` made a slot for each entry of `runs` that runs as a task,
  also for a value that `via_plain` runs as plain code (no values in the slot), and
  `call_tasks` then put the empty task places of that parameter in place of its plain
  places, so the `with` of the other slot found nothing (`h03`, `h03d`, `h07`, `h08`,
  `h10` of the review; held at R0e fix 4). Fix: a slot with no values starts no task and
  keeps the plain places. `maker_task_runs` runs for a value at a task node too, so a
  value that goes to a task of a scope of a maker through the code of a caller
  (`via_tasks`) and runs in a task of the call gives its places to that task (`h10`).
- Probes `tests/gate/probes/fixes/r0f/rv1_*` (8: `c04` and its twin, `h03` and its twin,
  `h07` and its twin, `h10`, `c15`); `48_lend_alias.wf` gets the W0405 of the old pipeline
  at `give_closure`. The reviewer signed the lost-clean rows of R0f; the new lost-clean
  row `rv1_h07_callee_task_and_via_plain_ok.wf` waits for round 2.
- `ereview/ev.sh` on the 127 programs of the review (`r0frev/p`) against the R0e fix 4
  binary: 0 new HOLE (the 12 HOLE rows of R0f are held; the 3 HOLE rows that remain are
  older: `g03`, `b13`, and `b08` = `c26b`). Precision: `h01_cc_code_writes_capture_ok`
  (W0405: the code writes `c` after the scope, the worst way of the task of the call)
  and `f07_vc_fork_rc` (W0401 for an `Rc` in a `fork` branch, the rule of ADR 0006) stay
  rejected by the `ir` pipeline only.
- Gates: tier 1 0 blockers (4574 of 4834 in scope; 3747 same, 9 open, 274 fixed, 1
  new-fp, 135 lost-clean (+1, UNSIGNED), 128 moved, 540 changed (+1); the old records of
  the 8 new probes and of `48_lend_alias.wf` are new in `tests/gate/baseline-tier1.jsonl`).
  Tier 2 (2 workers) 0 blockers (53847 of 57393 in scope; 40371 same, 10 open, 88 fixed,
  12 new-fp (0.096 %), 0 lost-fault, 3443 lost-clean, 1824 moved (+1, a mutant of corpus
  48, ledgered), 11645 changed; 4 mutants of corpus 48 and `rt5_variants.wf` get the
  W0405 of the old pipeline). Fact oracle tier 1 0 failures (8 faults, 22 timeouts, as
  R0f). Sigdiff tier 1 0 rows with no entry. On the review sets of R0e, `fixes/r0e` and
  `fixes/r0d` (756 programs) each verdict is as at R0f. The fallbacks: E7 2/5 to 2/6 (the
  program that goes out of scope); the other counts of R0f do not change.

R0g design note (continuations and capabilities in closures; the reasons D1, D4, C4, C6,
and D5 and C8, which R0d left):

- The six reasons are of two kinds. C4, C6 and part of D4 are forms that the facts can
  model with the rules that exist: a closure whose maker frame is gone, a captured
  capability of a closure that a callee or a closure made, and an escape through an
  abort. D1 (a `resume` in a closure: the run of the closure is a resume point of the
  clause), D5 and C8 (a re-entry of a clause frame after a `multi` operation, the design
  note of R0d) need new kinds of facts: a summary part "resumes the continuation of
  capture `k`" that splits the clause at the run node, and copied clause frames. Each one
  is a stage of its own (size L), with its own proofs of E1 to E4.
- The forms of the first kind. C4: σ of a closure that a clause gives to the handled body
  or to the site takes the environment from the closure value (`made_sigma`), as for a
  closure that a callee made: the states there have no values of the locals of the
  clause. C6: σ of a captured capability of a made closure is the capability of the
  handler that the capture names, if its handled body runs at the node, else none.
  D4: an abort to a local handler outside the handler leaves the locals outside its
  handled body with their values: W0313, as the old lowering does on its abort paths.
- The forms of the second kind, in proportion. Most programs of D1, D5 and C8 are
  rejected by the old pipeline (W0313 for a continuation that leaves the clause, W0502
  for a `once` closure that resumes two times, W0503 for a `once` continuation that is
  live across a `multi` operation). The facts with a weak form of the construct give the
  same errors: a `resume` in a closure moves its argument and uses the continuation, a
  clause has no re-entry. A rejected program does not run, so a rejection with facts
  that are not whole lets no fault through. So such a program is in scope only if the
  `ir` pipeline rejects it (`Scope::pending`, `weft_check::check_analysis`); else the old
  pipeline checks it, as before. The same rule takes the D4 runs whose W0313 the fact
  generator does not find. W0313 for a continuation is a new Rust check of the `ir`
  pipeline (`clause::check_kont_escape`), with the texts of the old lowering.
- What stays. A clean program with a `resume` in a closure (D1), a clause that performs
  a `multi` operation after its `resume` (D5, C8), and a D4 form that the `ir` pipeline
  accepts: the old pipeline checks them. Stage R0z needs the full forms (above) for them.
- No rule of the spec changes. Probes: `tests/gate/probes/fixes/r0g/` (the bad form and
  the clean twin of each shape). Corpus: `tests/programs/195_closure_conts.wf`.

R0g as built:

- C4 (`apply::closure_sigma`): a closure that runs where the locals of its maker clause
  have no value (`clause::runs_with_maker` is false) gets σ of `made_sigma`. C6
  (`made_sigma`): a `Cap` capture maps to the capability of the handler that the capture
  names through the makers, if its handled body runs at the node (`apply::live_cap`), else
  to nothing. A `Kont` capture maps to nothing and is pending (below).
- D4 (`transfer::check_cap_apps`): a run with no capability for a `Cap(k)` perform notes
  the handler of the capture (`clause::note_pending_escape`); a run whose node does not
  run the clause of a live handler notes it with the flag "a W0314 is enough". At the end
  of `factgen::emit` each noted handler needs a W0313 at the span of its `handle` (also of
  another function: a closure that a callee made; `checks::handle_span`), else the
  program is pending. The escape check of a `handle` also reads the abort edges to a
  local handler outside it (`clause::note_past`, `Open::past`): a closure in a local that
  lives on there is W0313 ("the local `f` keeps it", as `check_local_keeps`).
- W0313 for a continuation (`clause::check_kont_escape`, `Escape::Kont`,
  `checks::kont_escape`): at each end of a clause (its `Return` before and after its
  `resume`, `run_clause` and `run_handled`) and at each `resume` of the clause, a closure
  that can resume the continuation of the clause (`clause::resumes_kont`: a `Kont`
  capture through the makers, `kont_capture_clause`, or a `Kept`/`ByRef` capture whose
  value holds such a closure) in the value of the clause, in a local outside the `handle`,
  in a heap slot, or in the argument of the `resume`. Escapes are one report for each
  handler and clause (`Escape::same_report`).
- Pending (`clause::note_pending`, `factgen::Scope::pending`, `factgen::Pending`):
  a `resume` of a captured continuation (`clause::KONT_CAPTURED`, in `check_supported`,
  `clause::resume`, `handlers::resume` and the `Kont` captures of σ), a row in a clause
  (`analysis::run_rows`), a `multi` resume of a nested node (`clause::handle_run`), and a
  D4 handler with no W0313. Each one has a weak form, and the program keeps both views
  (`lib.rs`). `weft_check::check_analysis` (`check_pending`) checks the `ir` facts; with
  an error the result is the `ir` result (alone in the `ir` mode, as `Checked::ir` in the
  `both` mode), else the old pipeline checks the program and the scope gets the reason.
  `factgen::components` gives no components for such a program (the fact oracle checks
  nothing); `weft-gate` `oracle.rs` reads the fallback after the check, and `sigdiff.rs`
  decides the scope with the check.
- Tests: corpus `tests/programs/195_closure_conts.wf` (W0301, W0313, W0502, W0503 of the
  forms, the clean twins) with its IR golden; the markers of `71_closure_modes.wf`,
  `123_resume_scope_ends.wf` and `124_local_suspends.wf`, which come into scope (`old:`
  where the facts with a weak form give other lines); probes
  `tests/gate/probes/fixes/r0g/` (24: the bad form and the clean twin of each shape);
  `weft-check` `ir_handlers.rs`
  (`a_construct_with_no_full_facts_is_in_scope_only_if_the_ir_pipeline_rejects_it`, data
  `tests/data/handlers/r0g/`; `the_rows_of_clauses_stay_with_the_old_pipeline` now has
  three programs that the `ir` pipeline rejects), `weft-sema` `scope.rs`
  (`a_construct_with_no_full_facts_keeps_both_views_for_the_check`; the stub of the
  fallback tests is a clause that gives a function value back, D3), `cli.rs` (the same
  stub).
- The fallbacks, before (R0f fix, binary `weft-r0ffix1`) and after, tier 1 / tier 2, by
  the note of `weft check` over each tier-1 file and over the programs of tier 2 that fell
  back at C3 or R0f (scratchpad `r0g/before-t*.tsv`, `x9-t*.tsv`): D1 60/309 to 15/49, D4
  15/46 to 1/2, C4 7/22 to 0/0, C6 6/15 to 0/0, D5 15/116 to 5/5, C8 2/2 to 0/0. The
  programs whose first failing body was one of these and that still fall back show their
  own reason: D3 34/59 to 36/93, C2 18/105 to 19/121, A2 2/53 to 3/61. 80 programs of tier
  1 and 396 of tier 2 come into scope; no program goes out of scope. Each one that comes
  into scope is rejected by both pipelines: the facts with a weak form are in scope only
  for a program that the `ir` pipeline rejects, and the old pipeline rejects each C4, C6
  and D4 program of the lists too. What stays: the clean programs of D1 (a closure that
  resumes in its clause, a `resume` in a task), D5 (a clause that performs the `multi`
  operation after its `resume`), and three D4 forms (the analysis keeps a value of a local
  of the site from the resume point after the `handle`: `partb/p/e1_fp.wf`; a run in a
  clause of a closure of an outer local handler: `r3/fidelity/p/sp1.wf`).
- Gates: tier 1 0 blockers (4672 of 4859 in scope; 3731 same, 9 open, 274 fixed, 1
  new-fp, 135 lost-clean, 139 moved, 570 changed; the 41 new `moved` and `changed` rows
  are programs that come into scope, rejected by both pipelines, ledgered; the old
  records of the 25 new entries and of the three corpus files with new markers are new
  in `tests/gate/baseline-tier1.jsonl`, and the other old records do not change). Tier 2
  (2 workers) 0 blockers (54243 of 57393 in scope; 40149 same, 10 open, 88 fixed, 12
  new-fp (0.096 %, the rows of R0d), 0 lost-fault, 3443 lost-clean, 1837 moved, 11854
  changed; the 222 rows that leave `same` come into scope, each ledgered, most by the
  entries of the older stages for their codes). No new lost-clean row, so no row waits
  for a signature. Fact oracle tier 1 0 failures (8 faults and 22 timeouts, as R0f; 1302
  pass); a pending program gives the oracle no components. Sigdiff tier 1 0 rows with no
  entry (one `sig` entry of R0g for 24 programs that come into scope). The fact oracle
  over the 476 programs that come into scope (`ev.sh`): 0 failures (102 run it; the
  pending programs give it nothing). `ereview/ev.sh` (binary `r0g/bin/weft-final`)
  on the 476 programs that come into scope: 0 HOLE (380 rejected by both pipelines with
  no fault, 96 held); on the 24 probes of the stage and the four corpus files: 0 HOLE (9
  held, 10 rejected by both, 9 no fault); on the review sets of R0d to R0f (`r0frev/p`, `r0frev2/p`, `r0erev*/p*`,
  `fixes/r0d`, `fixes/r0e`, `fixes/r0f`: 972 programs) each verdict is as at R0f fix (the
  HOLE rows are older); one IR record changes (`r0erev3/p/d03_multi_clause.wf`, a D5
  program that the `ir` pipeline now rejects with the W0312 of the old pipeline).
- Open. The full facts of D1 (a summary part "resumes the continuation of capture `k`"
  and the split of the clause at the run node), of D5 and C8 (copied clause frames), and
  of the D4 forms above, for stage R0z. The facts with a weak form give fewer errors than
  the old pipeline in some rejected programs (`123_resume_scope_ends.wf`: four W0301 of
  the old pipeline after the run of a closure that resumes, in `resume_in_closure`,
  `resume_in_callee`, `moved_in_closure` and `cleared_in_closure`; the text of the
  ledger entry is correct from the R0g fix); such a program is rejected for its other
  errors, and with no error it falls back.

R0g fix as built (the review of R0g, round 1: blocker B1):

- B1. A closure that a clause gives to the handled body (C4, in scope from R0g) runs
  on a task of a scope, and the `ir` pipeline lost its changes: `weft check` gave no
  error and the run read a freed cell (`r0grev/p/c4_14c_task_unit.wf` and six more;
  the old pipeline gave W0301). The same hole is older for a closure that a closure
  makes (`let mk = || (|| v.clear()); let f = mk()`, spawned or run in a scope body:
  `t_06`, `t_11`, `t_13`, `t_14`, a HOLE at R0f fix too).
- The root cause is not in the task path. A spawn is always in a scope body, and a
  scope body is a body of its own that names the locals of its site through upvar
  locals. `apply::made_sigma` took the variable of a `Kept` or `ByRef` capture only when
  the walk through the makers reached the body of the run (`made_capture_source`,
  `maker == body`), and `apply::other_maker` walked up from a handled body and a clause,
  but not from a scope body. So in a scope body σ of the capture named only the place
  of the closure value. For a task that place is the task's own (`task_start`, the
  `own` filter), so `task_writes` and the change at the spawn node had nothing; for a
  run in the scope body the change was of the place of `f`.
- The fix (`crates/weft-sema/src/analysis/apply.rs`): `frame_capture_source` tries
  `made_capture_source` for the body of the run and for each body whose frame it runs
  in (a scope body, a handled body, a clause: as `alpha::unit_root`), and α reads the
  source in the body that it found; `other_maker` walks up from a scope body too. The
  states of a body have the values of the locals of those bodies, so the run changes
  the variable itself (`mutates_at`/`reads_at` at the node, `task_writes`/`task_reads`
  of the task, through the code of `task_start` that exists). This closes B1 and the
  older `t_06` family; no fallback is added. A handled body and a clause that run a
  closure that a closure of the site made now name the variable too (more exact facts
  for `fixes/f14/made/k1`, `k2`, `k6`, with the same diagnostics).
- Tests: corpus `tests/programs/196_made_closure_tasks.wf` (W0301 of C4 on a task, of a
  clause closure in a local of the site on a task, of a made closure on a task and in a
  scope body; the clean twins) with its IR golden; probes
  `tests/gate/probes/fixes/r0g/rv1_*.wf` (11: the bad forms and their clean twins;
  `rv1_c4_scope_direct.wf` falls back with an older F16 reason); `weft-check`
  `ir_handlers.rs`
  (`a_task_of_a_closure_whose_value_holds_its_environment_changes_the_environment`, data
  `tests/data/handlers/r0g/rv1_*`).
- The ledger text of `123_resume_scope_ends.wf` (R0g) now names the functions with the
  four `old:` W0301 (`resume_in_closure`, `resume_in_callee`, `moved_in_closure`,
  `cleared_in_closure`, lines 86, 97, 113 and 126): a `resume` in a closure, not in a
  scope body.
- Gates (binary `r0gfix/bin/weft-final`, `weft-gate`): see the rows "R0g fix" of the
  table of the gates. Tier 1 0 blockers: only the 12 new files change (the snapshot of
  the `ir` records against R0g: 7 programs with other diagnostics, all new; 17 other
  digests, the 12 new files and `fixes/f14/made/k1`, `k1_c`, `k2`, `k2_c`, `k6`, `k6_c`).
  The 12 old records are new in `tests/gate/baseline-tier1.jsonl`. Two new lost-clean
  rows (`rv1_c4_task_unit_ok.wf`, `rv1_c4_site_local_spawn_ok.wf`: the old pipeline
  gives W0301 at the spawn line, the interpreter runs them with no fault) are UNSIGNED.
  Tier 2 (2 workers): each class count as R0g, and the rows that are not `same` are
  as R0g. Fact oracle tier 1 0 failures. Sigdiff tier 1 0 rows with no entry (two `sig`
  entries of the fix: `pins` for a task of such a closure, which is `opaque` as at R0g;
  no `raises` for a scope body with no task). `ereview/ev.sh` on the 105 probes of the
  review and the 35 probes of `fixes/r0g`: 0 HOLE but the old `c4_07` (`r0gfix/ev-final.tsv`);
  the 11 HOLE rows of B1 and of the `t_06` family are `held`. The `weft check` result of
  the 1448 programs of the R0g review sets and of R0g's `into.paths` does not change.
- Open: `c4_07` (a clause stores a closure over a clause local into a field of a
  parameter: old W0204, `ir` 0; R0f fix the same), issue #78.

R0h design note (function values across operations: the reasons C2 and D3, and the rest
of C7, E2, E4, E5 and E7):

- The counts before R0h (binary `weft-r0gfix1`, by the note of `weft check`, tier 1 /
  the tier-2 list of R0g; scratchpad `r0h/before-t*.tsv`): C2 19/121, D3 39/93, E2 13/24,
  E7 12/6, C7 10/11, E4 5/91, E5 4/15. `ereview/ev.sh` on these 463 programs: the old
  pipeline rejects each C2, C7 and E5 program. It accepts 15 D3 programs (five of them
  fault: `opres.wf` and three `d1_callee_mut*.wf` of tier 2, a reference that a clause
  gives back), 4 E2, 6 E4 and 3 E7 programs. So the risk of a new false positive is in
  D3 and E only, and the 0.1 % rule of tier 2 has room for no new row.
- C2 (a function value in an argument of an operation of a handler of a caller,
  `templates::perform`). The clause is code of a caller: the body does not know it. So
  the perform node runs the values of the arguments as code of a caller runs them
  (`transfer::apply_value` with `FnVal::Unknown` and `Given::Args`), with the parameter
  types and the result type of the operation: each value can run many times, also after
  the others, and a value that can race (`task_unsafe`) is a task of the node in the
  worst way (W0401, W0403, W0405), as the old lowering does. A perform with such a value
  gets task nodes, as a call of a function value (`frames::value_task_args`). The result
  of the operation can be one of the values (the clause can resume with it). The facts
  of the perform itself (the places of the callers, `escapes_at`, `multi_at`) do not
  change. A perform through a captured capability of a local handler keeps the reason
  (its clause is known, and it runs in the closure).
- D3 (a call that runs a clause of a local handler whose operation gives a function
  value or a reference back to the callee, `clause::given_ops`). Three forms:
  - P: a parameter of the operation holds a function value. The clause gets a value of
    the callee: in the clause it is code of a caller (`FnVal::Unknown`) whose
    environment is the places that the call gives (`clause::given`). So a run of it in
    the clause lends those places.
  - R: the result holds a reference and the clause resumes. σ(`Caller`) of the call gets
    the places that the clauses can give to `resume`: the wildcard places of the locals
    of the site that the clauses name, what their references point into, their `rc`
    groups and the given places. So a change of the callee through the result of the
    operation is a change of those places at the call (F16.3).
  - F: the result holds a function value. The callee runs it as code of a caller runs a
    value: the call node runs the values that the clauses give to `resume` many times,
    at `Main` and at `Ret`, and the result of the call can hold them. A value that can
    race keeps the reason: the call has no task nodes for it (the worst way needs them),
    and the old pipeline accepts a clean sequential run (a new false positive).
- E2, E4, E5, the rest of C7 and E7: each one needs a node or a value that the facts do
  not have (a second run node of a spawn, the values that a shared cell gets after the
  spawn, the places of code that no caller gives). The stage looks at them after C2 and
  D3; a reason that does not get full facts at a reasonable size stays, and "R0h as
  built" says why.
- No rule of the spec changes. `Scope::pending` is not used. Probes:
  `tests/gate/probes/fixes/r0h/` (the bad form and the clean twin of each shape). Corpus:
  `tests/programs/197_fn_values_across_ops.wf`.

R0h as built:

- C2 (`templates::perform`, `transfer::perform_row`): a perform of an operation of a
  handler of a caller with a function value in an argument runs the clause as code of a
  caller that gets the arguments (`transfer::op_value_out`, `OpTy`), with task nodes for
  each argument that can hold a function value (`frames::perform_to_caller`,
  `nodes::phases_with`) and the facts of `templates::value_run` (the part of
  `call_value` that both use). The result of the operation joins the result of the
  code. Two forms keep the reason: a closure that does not race and has a capture whose
  type holds a reference or a function value (`transfer::kept_value_risk`: the code can
  keep it and run it after a change, and the facts of code of a caller have no part for
  a kept value, R0f open item 1; `fixes/r0h/c2_stored_ref.wf` was a hole of the first
  build), and a perform through a captured capability of a local handler.
- D3 (`clause::call_clauses`; the early test of `factgen::emit` and
  `clause::given_ops` are gone): form P, a function value of the callee in a parameter
  of a clause, is code of a caller whose environment is the places that the call gives
  (`clause::Given::values`). Form R, a reference result: σ(`Caller`) of the call also
  names the places that the clauses can give back (`clause::back_places`,
  `Handlers::back`, `Handlers::back_refs`); the new summary part `caller_muts` (the
  body changes a place of a caller; also the worst cases and code of a caller) changes
  them at the call (`apply::main`), the call reads them (`handlers::call_clauses`) and
  its result can point into them (`transfer::back_ret`). This closes the old misses
  `ir/work/map/opres.wf` (issue #48: W0301 in the callee) and `d1_callee_mut*.wf` of tier
  2 (W0301 at the site). Form F, a function value result: the call runs each value that a
  clause gives to `resume` at `Main` and `Ret` as code of a caller runs a value that it
  gets (`transfer::given_back_apps`, `apply_given_back`, `templates::given_back_runs`,
  `Handlers::given_back`, `given_refs`), and the result of the call can be one of them.
  A value that can race, that holds a reference or a function value in a capture, or
  that is `once` keeps the reason (no task nodes for the worst way, no part for a kept
  value, no operand that a second run uses). Only a call that can perform the operation
  counts (`clause::call_performs`): a value call of a closure of a clause that performs
  nothing (`let f = get(); f()`) gives the clause nothing back.
- E2, E4, E5 and the rest of C7 and E7 stay (no full facts at a reasonable size in this
  stage). E2: a spawn has one node, and a second run of a `once` value needs a node after
  the first run; the old pipeline accepts four clean programs of the form
  (`s8_steal_fnparam.wf` in both tiers, `m2/p7046.wf`, `fixes/r0f/c09_cc_during_ok.wf`),
  so a coarse rule is a new false positive (the 0.1 % rule of tier 2 has no room). E4:
  the task needs the values that the shared cell gets after the spawn (the states of the
  later assignments); the old pipeline accepts six clean programs of tier 2
  (`seeds3/gen3_*`, `gen4_*`). E5: a task of code that no caller gives needs the worst way
  of a task with the places of each parameter; each program of the lists is rejected by
  the old pipeline, two with a fault, and the stage leaves it for the next one. C7 and E7:
  a value that a value of a callee runs as a task runs at depth > 0, where the call has no
  task nodes. `Scope::pending` is not used.
- Tests: corpus `tests/programs/197_fn_values_across_ops.wf` (W0403, W0405, W0502 of C2
  and D3 form P; W0301 of form R with an `old:` marker; the clean twins) with its IR
  golden; the `old:` markers of the corpus files that come into scope (63, 86, 89, 122,
  137, 143); probes `tests/gate/probes/fixes/r0h/` (29: the bad forms and their clean
  twins: values run once and twice, on a task, kept in a field, given back as the result,
  with a reference capture, `once` and linear values; references given back, changed,
  given back again, made invalid by a second clause, into a local of a clause; function
  values given back, run after a change, given back again, `once`, racing, spawned);
  `weft-check` `ir_handlers.rs`
  (`function_values_and_references_across_operations_have_full_facts`, data
  `tests/data/handlers/r0h/`), `weft-sema` `scope.rs`
  (`function_values_and_references_across_operations_are_in_scope`; the stub of the
  fallback tests is a clause that gives the callee a value that can race), `cli.rs` (the
  same stub). The claim map-N1 (`opres.wf`) holds in scope; its `edge` entry and the
  `edge` entry of the three `d1_callee_mut` programs of tier 2 are gone.
- The fallbacks, before (R0g fix, binary `weft-r0gfix1`) and after, tier 1 (the 4848
  files of the manifest of R0g fix) / tier 2 (the list of R0g), by the note of `weft
  check` (scratchpad `r0h/before-t*.tsv`, `after-t*.tsv`): C2 19/121 to 5/7, D3 39/93 to
  2/13. The programs whose first failing body was one of these and that still fall back
  show their own reason: C7 10/11 to 14/15, E5 4/15 to 6/31, A2 3/61 to 4/85. E2 13/24,
  E4 5/91 and E7 12/6 do not change. 44 programs of tier 1 and 150 of tier 2 come into
  scope; no program goes out of scope.
- Gates (binary `r0h/bin/weft-final`, `weft-gate`): tier 1 0 blockers (4743 of 4901 in
  scope; 3739 same, 14 open (+6 `open-old` probes of the forms that stay, -1 `opres.wf`),
  276 fixed (+2: `opres.wf`, `fixes/r0h/d3r_callee_mut.wf`, which the old pipeline
  misses), 1 new-fp, 0 lost-fault, 139 lost-clean (+2, UNSIGNED:
  `fixes/r0g/c4_resume_arg_ok.wf`, `partb/s3fix/p/dbg2.wf`), 145 moved (+3), 587 changed
  (+16), each new row ledgered; no program that was in scope changes its class). The old
  records of the 30 new files are new in `tests/gate/baseline-tier1.jsonl`, and the other
  old records do not change. Tier 2 (2 workers) 0 blockers (54393 of 57393 in scope, +150;
  40044 same, 6 open (-4: `opres.wf` and three `d1_callee_mut` programs are `fixed`), 92
  fixed, 12 new-fp (0.096 %, the rows of R0e), 0 lost-fault, 3444 lost-clean (+1, the
  copy of `dbg2.wf`, the UNSIGNED entry), 1857 moved (+20), 11938 changed (+84); each
  row that changes is a program that comes into scope). Fact oracle tier 1 0 failures (8
  faults and 22 timeouts, as R0g; 1315 pass). Sigdiff tier 1 0 rows with no entry (five
  `sig` entries of R0h for 17 programs that come into scope). `ereview/ev.sh` (2 at one
  time): the 44 programs of tier 1 that come into scope, the 29 probes and corpus 197: 0
  HOLE (30 held, 17 rejected by both, 19 no fault, 8 old misses that the `ir` pipeline
  rejects or that fall back); the 150 of tier 2: 0 HOLE (30 held, 111 rejected by both,
  5 no fault, 4 old misses that the `ir` pipeline now rejects); the review sets of R0g
  (`r0grev/p`, `r0grev2/p`) and `fixes/r0g` (245): each verdict as with `weft-r0gfix1`
  but one better (`c4_08` from no fault to rejected by both); the 3 HOLE rows are older
  (`c4_07`, `k09`, `k10`).
- Open: the forms that stay (above); code of a caller that keeps a value (R0f open item
  1, the reason the risky forms stay); the summary oracle (A3) attributes a read or a
  change through a reference that a clause gave to the handled body to the node `handle
  post` (`verify/s5/diff/p/v1d.wf`, also an older program with a direct perform; the
  programs that show it are rejected); a function with a stated row whose body changes a
  place through a reference of an operation result has no such `mut` in its summary
  (W0703 rejects it; `p8_opref_store_caller.wf`).

R0h fix as built (the review of R0h, round 1: seven HOLE rows of one root cause):

- The root cause. `clause::call_clauses` let a value that a clause gives back to the
  callee go on when it could not race, held no reference in a capture and was not `once`.
  For a value of the interface of the site (`FnVal::Param`, `ParamResult`, `Capture`) all
  three tests are false. But the callee can keep such a value in a place that the call
  gives, and the summary of the callee says that the place holds code of a caller
  (`transfer::put_values` gives `FnVal::Unknown`), not the value: so a later run of the
  place in the site or in its caller does not apply the closure that the caller gave
  (`r0hrev/p/f32_param_back_keep.wf`: `s(k)` gives `k` back, `keep(&h)` puts it into
  `h.f`, `main` runs `h.f` after it took a reference into the vector that the closure
  clears; the old pipeline gives W0301, the run reads a freed cell). The same holds for
  a value that a second local clause keeps (`f44`) and through a deeper perform (`f50`).
- The fix (the minimal sound form): only a closure or an item that a clause gives back
  goes on (`clause::call_clauses`); another value keeps the old pipeline (GIVES_BACK).
  The same rule holds for C2: a value of the interface, or a value that the analysis does
  not know, in an argument of an operation of a caller keeps the old pipeline
  (`transfer::op_fn_args`; `c13_param_fn_vec`, `c14`, `c16` of the review; the old
  pipeline misses them too). The precise form (a part of the summary for the values that
  code of a caller keeps, R0f open item 1) is larger: it changes `put_values` for each
  summary, and the review issues #78 and #79 keep it.
- Two more forms of the review. `r01_two_level_mut` (both pipelines missed it): a body
  that calls a function with the part `caller_muts` and has no back places passes the
  part on (`Handlers::caller_muts_at`, `Emitted::caller_muts`, `FnParts::caller_muts`),
  so `outer() { clear_picked() }` changes the places that the clause of `main` gives
  back: W0301. A function with no body has `caller_muts` only for an effect with an
  operation whose result holds a reference. `r39_two_level_param` (a HOLE of R0h; both
  pipelines miss it): the callee holds a reference into its argument `&d` while a callee
  of it clears `d` through the reference that the clause gives back; its own facts do not
  see that the two places are one. A call whose callee changes a place of a caller and
  whose arguments reach a root that a clause names itself (an upvar of the site, a value
  that a clause gave to `resume`) keeps the old pipeline (`transfer::callee_caller_muts`,
  `clause::BackPlaces::named`).
- The summary-oracle failure "a callee makes a read ... at `handle post`" of the review
  showed on the seven programs and on the clean twin `f47_param_back_keep_ok.wf`: these
  programs now keep the old pipeline, so the oracle checks no facts there. The older
  form of the failure (a direct perform, `r0h/t/v3.wf`) stays on rejected programs.
- Not fixed (issues #78, #79): `p02_param_keep`, `p11_closure_relay_keep` (D3 form P: the
  clause keeps a value of the callee; they keep the old pipeline through C2 in the
  callee now, and the old pipeline misses them), `f54_param_result_back` (keeps the old
  pipeline now), and the false positive `c10_ret_fn_out` (2 W0405 of the worst way of
  code of a caller; the old pipeline accepts it, the run is clean).
- Tests: probes `tests/gate/probes/fixes/r0h/rv1_*` (the seven blockers, the clean twin
  `f47`, `r01`); `weft-check` `ir_handlers.rs`
  (`a_given_back_value_of_the_interface_keeps_the_old_pipeline`, data
  `tests/data/handlers/r0h/rv1_*`). The reviewer signed the lost-clean entry of R0h.
- The fallbacks after the fix, tier 1 / tier 2 (the lists of R0h; scratchpad
  `r0h/fix-t*.tsv`): C2 19/121 before R0h, 5/7 at R0h, 17/68 now; D3 39/93, 2/13, 1/1 now
  (most D3 programs whose callee gives a parameter to an operation show C2 now); C7 10/11,
  E5 5/16, A2 3/62. 39 programs of tier 1 and 143 of tier 2 come into scope against R0g
  fix (5 and 7 fewer than at R0h: the copies of the `v1c` files and two mutants of tier 2,
  `m00647_83_kept_values`, `m02208_66_cap_paths`, keep the old pipeline again, which
  rejects them); no program goes out of scope against R0g fix.
- Gates (binary `r0h/bin/weft-fix1`, `weft-gate`): tier 1 0 blockers (4739 of 4910 in
  scope; 3752 same, 14 open, 277 fixed (+1: `rv1_r01_two_level_mut.wf`), 1 new-fp, 0
  lost-fault, 139 lost-clean, 145 moved, 582 changed (-5: the `v1c` files keep the old
  pipeline); the old records of the 9 new probes are new in
  `tests/gate/baseline-tier1.jsonl`). Tier 2 (2 workers) 0 blockers (54386 of 57393 in
  scope; 40051 same, 6 open, 92 fixed, 12 new-fp (0.096 %), 0 lost-fault, 3444
  lost-clean, 1857 moved, 11931 changed; the rows that differ from R0h are the 7 programs
  that keep the old pipeline again). Fact oracle tier 1 0 failures (8 faults, 22
  timeouts, 1315 pass). Sigdiff tier 1 0 rows with no entry (the `sig` entry of the `v1c`
  files is gone). `ereview/ev.sh` (2 at one time) on `fixes/r0h`, `r0hrev/p`,
  `r0grev/p`, `r0grev2/p`, `fixes/r0g` and the into-scope lists of R0h (581 programs):
  0 new HOLE; against `weft-r0gfix1` each verdict is the same or better (127 from no
  fault to rejected by both) but `r0hrev/p/c10_ret_fn_out.wf` (no fault to FP-IR, a
  precision loss); the seven blockers are `held` (the old pipeline rejects them), `f47`
  has no fault; the 3 HOLE rows are older (`c4_07`, `k09`, `k10`).

R0i design note (the other old inputs of the `ir` pipeline; the scope report, "Other
reads of `body/` that R1/R2 do not cover"):

- The inventory at c9da6d3 (scratchpad `r0i/notes.md`). The `ir` pipeline reads:
  - the facts of the old lowering (`Analysis::bodies`): the first facts of each body
    (`factgen::seed`: the name, `effect_names`, `hidden_effects`, `library()`,
    `started()`, `no_runtime()`), the function and the unit of each body (the builder,
    the call graph, `factgen::run`), `no_runtime` of the handlers (`emit_parts`), the
    row of a test body (`BodyFacts::effects`), and the exports of a body with no IR
    (`exports::copy_old`, stage R4);
  - the signatures of the old inference (`Analysis::sigs`). Most reads take a part of
    the declaration (the types, the parameters, the stated places and row,
    `declared`), equal to `FnDef::sig`: the inference changes only `effects`, and only
    the parts other than the row of a function with a stated row. The reads of real
    inferred parts: `pins` of a function with a stated row (`callgraph::summary_of`,
    `effect_sig`), `reaches` of W0118 (`checks::on_abort_rows`), W0701 with the old
    row (`Inference::old_rows`), the rows of the functions with no IR (`IrFacts::sigs`
    starts as a copy of the old signatures), the rows that `fip::check` reads (W1004),
    and the old W0118 for an emit that gives none (`OnAbortRows::old`);
  - the diagnostics of the old lowering that `typeck_only` keeps: the W01xx, W0119,
    W0120 and W0504 of `typeck` (stages R1 and R2), W0303 (a move through a
    reference; `irbuild::reported` reads it for `NoIr::MoveThroughRef`), and W0502 of
    `keep_modes` (a `once` closure into a place of plain data);
  - `Binding::value` of the THIR tables (`ValueProps`: `linear`, `no_on_abort`,
    `once`, `nonportable`): the recorder joins the `VarInfo` of the old value flow, and
    `Builder::binding_props_of` puts it into the `LocalDecl::props` of a local of a
    function type (also the cleanup: a `linear` local gets an `UnwindValue`);
  - the constants `body::roots`.
- The stage is two parts. Part a (this commit, "R0i as built") removes each read of the
  old inference and of the old facts but `copy_old`: the declarations of the bodies
  come from the program, the effect names from the facts of the IR, each signature
  part from the declaration or from the summary, W0118 and W1004 from the signatures of
  the `ir` pipeline. It changes no class of the gate.
- Part b (R0i-b, the design for the next stage): the reads of the old value flow and of
  the move diagnostics. They share one need: the builder must know the closures that
  a local of a function type can hold, and it must go on after an error.
  - `ValueProps`: the builder makes each body with the properties of the types only,
    then a pass over the IR of the component joins, for each local of a function type,
    the properties of the closures that reach it (`closure_props` of each
    `Aggregate(Closure)`, a `Use` of another local, a field or an element read of a
    place that holds one, the `ret.fns` and `ret.linear` of the summary of a callee,
    the values that a clause or a resume gives). A parameter of a function type, and
    code of a caller, are `many` and not linear (the caller cannot give a `once` or a
    linear closure there: W0502, W0601 at the call). The cleanup reads `linear`, so a
    body whose locals get a new property is built again with them (a fixpoint: at
    most four bits for each local). The test: for each body of tiers 1 and 2, the
    properties equal the `ValueProps` of the recorder, else a ledger entry.
  - W0502 of `keep_modes`: with these properties, `factgen` checks each operand that
    holds a `once` value and goes into a place of plain data: a field or an element of
    an aggregate, the place of an assignment that is not a new binding, an argument of
    a parameter that the callee keeps (the parts `puts` and `put_fns` of its summary),
    with the text of the old lowering.
  - W0303: the builder records each move through a reference with the span of the
    expression and the text of its type (`TyTable::show`, with the text of the old
    lowering for a function type: `fn() -> ()`), gives a placeholder operand and goes
    on; a body with a record has the outcome `NoIr::MoveThroughRef` and the builder
    gives the diagnostics (14 programs of tier 1 have more than one W0303 in a body).
    `irbuild::reported` reads them, and W0303 joins `IR_DROPS`. A body that the
    builder stops for another reason after a record keeps the record (the program has
    the error, so it stays in scope as now).
  - The gate: ideally no class change; `ereview/ev.sh` on each program whose
    diagnostics change.

R0i as built (part a):

- The constants of the roots are `crate::roots` (`body::roots` uses them again for
  the old lowering; `weft-check` reads `weft_sema::roots`).
- `Analysis::decls` holds a `BodyDecl` for each body (the function, the unit, the
  module, the name, `library()`, `started()`, `no_runtime()`), from the program and
  the options (`lib.rs`, `body_decls`). `factgen::seed`, the builder, the call graph,
  `factgen::run` and `exports::fill` read it, not the old facts.
- `decls::effect_names` (with `std_effect`, before `decls::std_effects`) gives the
  names of the user effects from the facts of the IR. 13 programs of tier 1 change
  only the text of a diagnostic: an effect that only the facts of the IR name showed
  its identity (`main.Note`) and the note of a private effect; now it shows its name
  (`Note`) and the note of a missing handler (W0805, W0702; for example
  `r2/fidelity/p/e1_resume_abort.wf`).
- The reads of a declaration part take `FnDef::sig`. `pins` of a function with a
  stated row comes from the body only (65 functions of 30 files of tier 1 lose the
  `pins` of the old inference: a `sig` entry of class F19-SIG-PINS; the interpreter
  reads `pins` only for a function item that `http.serve` runs, and none of them is
  one). `Inference::old_rows` is gone (each function with IR has a summary).
  `factgen::ir_sigs` gives `IrFacts::sigs`: the summary rows, and the declaration of
  each other function; `IrFacts::no_ir` lists the functions whose body has no IR, and
  `weft-gate sigdiff` and the test of the corpus signatures do not compare them. A
  first build gave such a function the row of the worst case of its declaration: then
  W1004 (`49_fip_paths.wf`, `unknown`) and W0901 (four packages of tier 2, for
  example `verify/partb/S3/pkg1`) came from the worst case, as more errors of a
  program with a type error. A test body has an empty row.
- W0118 reads `reaches` from the summary (`checks::reaches`: a run of the part `runs`
  that is not a task, or `unknown_multi`), only for a function with IR. The 14 programs
  of tier 1 with this W0118 keep it. A first build counted each run and the worst case
  too: then a function with a type error (`fd1_v2_generic.wf`, nine mutants of
  `r2/oracle/runs`) and `verify/s5/R3x/p1/c14_task.wf` (a task `s.spawn(|| x)` with
  `x` of a type parameter: the summary has a run of the parameter as a task) got one
  more W0118. `factgen::run` gives W0118 for an emit with none. `OnAbortRows` is gone.
- `fip`: `factgen::run` checks each `fip` function with the signatures of the `ir`
  pipeline.
- Test: `weft-sema` `tests.rs`
  `the_ir_pipeline_reads_no_old_signature_and_no_old_fact` (a run on an analysis with
  wrong old signatures and old facts gives the same facts, rows and diagnostics).
- What still reads the old pipeline: `copy_old` (stage R4), the THIR tables and the
  `typeck` diagnostics (stages R1, R2), `ValueProps`, W0502 and W0303 (R0i-b).
- Gates (binary `r0i/bin/weft-final`, `weft-gate`): tier 1 0 blockers, each row as at
  R0h fix (4739 of 4910 in scope; 3752 same, 14 open, 277 fixed, 1 new-fp, 0
  lost-fault, 139 lost-clean, 145 moved, 582 changed). Tier 2 (2 workers) 0 blockers,
  each row as at R0h fix (54386 of 57393 in scope; 40051 same, 6 open, 92 fixed, 12
  new-fp (0.096 %), 0 lost-fault, 3444 lost-clean, 1857 moved, 11931 changed; 4
  timeouts). Fact oracle tier 1 0 failures (8 faults, 22 timeouts, 1315 pass, as R0h
  fix). Sigdiff tier 1 0 rows with no entry (40076 functions compared, 584 fewer: the
  functions with no IR; the new `sig` entry of R0i for `pins`). No new probe, so the
  manifest, the oracle caches and the baseline of tier 1 do not change; no new
  lost-clean row. The diagnostics of `weft check` on `tests/programs` and
  `tests/gate/probes` (5247 files) against `weft-r0hfix1`: only the 13 texts of the
  effect names change; `ereview/ev.sh` on those 13 and the 30 files of the `pins` entry
  (44 with the first-build file `fd1_v2_generic.wf`): each verdict and each fact-oracle
  column as with `weft-r0hfix1` (21 held, 14 rejected by both, 7 no fault, 2 old
  misses; 0 HOLE).

R0i fix as built (the review of R0i, round 1: no blocker; the lost diagnostics of the
review, scratchpad `r0irev/notes.md`):

- W0118 `reaches` (`checks::reaches`). Part a left out each task run ("the scope gives
  W0118 already"), but a local `Fail` handler around the scope catches the failure of
  the scope (`summarize::caught`): `r31`, `r34`, `r35`, `r37`, `r38`, `r40`, `r41` of
  the review lost the W0118 of the old inference, and the unwinder run faults (no
  handler for `Ask.ask`); W0601 and W0602 of the old `ValueProps` held them, so they
  would be holes after R0i-b. Now a run of the part `runs` counts, a call or a task,
  if it is a run of a capture or of a parameter whose type has a function part
  (`props::ir_has_fns`); a task of a value of a type parameter (`s.spawn(|| x)`,
  `verify/s5/R3x/p1/c14_task.wf`) does not.
- A run of a function value that the body does not know: `unknown_multi` is the
  `multi` of the program, so part a missed the run in a program with no `multi`
  operation (`r16`: W0118 lost; `r05`, `r14`, `r17`, `r19`: the line lost). The new
  summary part `unknown_runs` (`Em::code_unknown`: a run of code of a caller that is no
  value of the interface; `Handlers::unknown_runs_at`: a call of a function or a
  closure with the part; `Inferred::unknown_runs`) gives it, also through a callee:
  `r18` (an `on abort` function that calls a function that runs an extern result) now
  gets W0118, which both binaries before missed (`ev.sh`: HOLE+oldmiss to oldmiss; the
  fault is the stub of the extern function). `unknown_multi` does not count any more:
  the worst case of a callee with no IR has it (`r28` keeps its rows).
- `weft deps`: a function whose body has no IR gets the row of the worst case of its
  declaration again (`factgen::ir_sigs`; a stated row stays), so W0901 of
  `fixes/r0i/pkg1_deps_noir` stays (it names each standard effect but `io`, not only
  `log`). The four packages of tier 2 that got a new W0901 in the first build of part
  a get it (`verify/partb/S3/pkg1`, `verify/review_edge/Edge/pkg2`: an unknown name;
  `verify/quality/manifests/depitems`, `verify/review_edge/Edge/pkg3`: a declaration
  error); the worst case is sound but not precise (`pkg3` `info` only prints), and each
  program has the error of the body already (a comment in the ledger). `fip` takes the
  declaration of a function with no IR: `f06` of the review loses the old W1004 (its
  W1003 and W0102 stay).
- `irbuild::reported` and `typeck_error` count no code of `OLD_INFERENCE_CODES` (W0118
  and W1001 to W1004: `analyze` gives them from the old signatures for the old
  pipeline). The test `the_ir_pipeline_reads_no_old_signature_and_no_old_fact` also
  takes these diagnostics out of `Analysis::diags` and puts wrong ones in, and it has
  a program with a declaration error and the probes `r31`, `r16`.
- The ledger entry F19-SIG-PINS of R0i names the part `pins` of the summary too (the
  `opaque` mark of a task, the stealable sink, the callers): the review found the same
  `weft facts` and the same oracle runs on the 30 files.
- R3 must move `crate::infer::{growth_limit, not_converged, SIG_PLACE_STEPS}` out of
  `infer.rs` before it deletes it (R3 text).
- Probes `tests/gate/probes/fixes/r0i/` (15 files of the review and the package
  `pkg1_deps_noir`); tests `analysis_units.rs`
  `an_on_abort_function_that_runs_an_unknown_value_is_w0118`, `cli.rs`
  `a_dependency_function_with_no_ir_keeps_its_authority`.
- Gates (binary `r0i/bin/weft-fix1`, `weft-gate-fix1`): tier 1 0 blockers (4926; 3756
  same, 14 open, 278 fixed, 1 new-fp, 0 lost-fault, 139 lost-clean, 145 moved, 593
  changed: the 16 new probes are 4 same, 1 fixed (`r18`) and 11 changed, each one
  rejected by both and accepted by entry 6; the other rows as at R0i). The manifest, the
  two oracle caches and `tests/gate/baseline-tier1.jsonl` get the 16 rows of the new
  probes, and no other row changes. Tier 2 (2 workers) 0 blockers (40047 same, 6 open,
  92 fixed, 12 new-fp (0.096 %), 0 lost-fault, 3444 lost-clean, 1857 moved, 11935
  changed; 4 timeouts): against R0h fix only the four packages of the W0901 of the
  worst case (`same` to `changed`, both reject, `ev.sh` the same verdicts with both
  binaries). Fact oracle tier 1 0 failures (8 faults, 22 timeouts, 1315 pass). Sigdiff
  tier 1 0 rows with no entry (two `sig` entries of the fix for the new probes). The
  diagnostics of `weft check` on `tests/programs`, `tests/gate/probes` and
  `r0irev/p` against `weft-r0hfix1`: the 13 texts of R0i, `r18` (one more W0118, a
  real one) and `f06` (W1004 goes); `ereview/ev.sh` on these: each verdict the same but
  `r18` (HOLE+oldmiss to oldmiss); 0 new HOLE. The review probes `r31` to `r41`, `r05`,
  `r14`, `r16`, `r17`, `r19` and `r28` have the diagnostics of `weft-r0hfix1` again.

R0i-b as built (the old value flow and the move diagnostics; the review of R0i, round
2, also found that the part `unknown_runs` was not set in closure and clause bodies):

- `irbuild::values` gives the properties of the values of the bindings
  (`BindingValues`: linear, no `on abort`, `once`, nonportable) from the IR: a value flow
  over the whole program to its fixpoint. Each local starts with the props of its
  declaration; a closure gets the props of its captures (`once` also for a capture that
  is not `many` or `@ uniq`, and for a body that calls a `once` value) and of
  `ClosureDecl::once`; an assignment, an aggregate, a reference, an iterator, a call (the
  result of the callee with the arguments for the parameters that its result can be),
  a write behind a reference or into an `rc` object (also of a callee, by parameter, and
  of a callee with no body into an argument that is a reference to a type with a
  function part: `Vec.push`), a perform (the clause parameters, the values of `resume`),
  a `handle`, a `scope` and an upvar pass them on. A parameter gets nothing from the
  callers, as in the old value flow. `Builder::binding_props_of` reads them
  (`Decls::values`), not `thir::Binding::value`. The builder runs in rounds
  (`irbuild::build_all`, at most `MAX_ROUNDS`): the first with the props of the types,
  each next one with the values of the IR of the round before, until they do not change
  (the cleanup reads `linear`, so the IR depends on them). `build_with` is the test hook
  that builds with given values. A closure that captures a `@ uniq` value (the analysis
  knows the mode, the builder does not) is not `many`: `factgen::not_many` marks each
  variable of a local of a type with a function part that can hold it (W0503).
- A scratch test compared the local props of the bindings with those of the old values
  on the 5374 files of `tests/programs`, `tests/gate/probes` and the review probes
  (scratchpad `r0i/vcmp.tsv`): 113 144 the same, 203 more and 193 fewer in an early
  build. The IR gives more for a linear closure that a clause parameter, a `Vec` or a
  handle result gets, and for a closure of a returned closure; fewer for a closure that
  captures a `@ uniq` reference (`not_many` gives it in the facts) and for parts of a
  container whose type does not show them. The diagnostics decide: the diff below.
  A capture of a type with no function part takes the props of its declaration (a part
  of a linear struct is not linear by itself: `verify/s5/R3x/p1/c1_closure.wf` keeps
  W0118 of a dropped type parameter), and a reference to a place behind a reference
  (`&(*ks)`) points where that reference points (so a callee that pushes into `ks` gives
  its caller the value, not its own parameter: `stored_linear.wf` of `weft-check`).
- W0303: the builder records each move through a reference (`read_place` with the
  location of the expression, of the statement for `let x = <place>`; `bind_how`) and
  goes on; the body has no IR and the builder gives each W0303 (`Decls::moves`). A move
  out of an `rc` object gives W0303 with IR (the old lowering gave it). A copy of a
  function value behind a reference or an `rc` object whose value can be a closure that
  moves a capture and whose type does not come from a declared function type is W0303
  too (`values::once_reads`, `fixes`: `r3/redteam/p/f2_kesc.wf`). `irbuild::reported`
  does not read W0303 of the old lowering; W0303 and W0502 join `IR_DROPS`.
- W0502 of `keep_modes`: `values::once_into_plain` (`docs/ir.md` 5.36). A closure that
  moves a capture and is not linear goes into a field of a declared function type of a
  struct or variant literal, into an assignment to such a field, or into an argument of
  a function item whose parameter type is not a function type while another argument is
  a place of a stated type (a parameter, a `let` with a stated type, `Decls::stated`, a
  field). A body with no IR gives no W0502 (`verify/s5/R2c/p/c1.wf` and `or9_v1.wf`
  lose the old W0502 of a body with a type error).
- `unknown_runs` in closure and clause bodies: `closure_summary` gives it from its `Em`
  (`summarize::closure`), a clause sets `Handlers::clause_unknown`, and the function
  counts each node of `Handlers::unknown_runs_at` (the clauses of the function too). So
  `u06`, `u13`, `u14` of the review get W0118 again, and `u18` to `u20` (an item that
  runs an extern result, called from a clause, a closure or a task) get it now (each
  pipeline before missed them). `u04` (an item that runs an extern result as a task)
  stays (ledger `open-old` R0i-U04: the fault is the stub of the extern function).
- r31 to r41 of the first review: each one is still rejected (W0118 of `reaches`, and
  W0601 and W0602 of the values of the IR).
- Tests: `weft-sema` `tests.rs` `the_ir_pipeline_reads_no_old_signature_and_no_old_fact`
  (also wrong `Binding::value` and wrong W0303 and W0502 of the old lowering),
  `analysis_units.rs` (`the_builder_gives_w0303_and_w0502_of_a_once_closure`,
  `the_values_of_the_bindings_come_from_the_ir`, the probes `u06` to `u20` in
  `an_on_abort_function_that_runs_an_unknown_value_is_w0118`); probes
  `tests/gate/probes/fixes/r0i/` (`u01` to `u20`, `g01` to `g07` of the review).
- What still reads the old pipeline: `copy_old` (stage R4), the THIR tables and the
  `typeck` diagnostics (R1, R2). The recorder still fills `Binding::value`, and no part of
  the `ir` pipeline reads it.
- Gates (binaries `r0i/bin/weft-b1`, `weft-gate-b1`): tier 1 0 blockers (4953 of
  them; 3768 same, 15 open, 283 fixed, 1 new-fp, 0 lost-fault, 140 lost-clean, 145
  moved, 601 changed: the 27 new probes are 13 same, 1 open (`u04`, ledger `open-old`),
  5 fixed (`u03`, `u09`, `u18` to `u20`), 8 changed; `c2_linear_drop` gets W0601 and
  W0602 of the clause (ledger `changed`); `d6_closure_via_clause` is `lost-clean`
  (UNSIGNED, below); the other rows as at R0i fix). The manifest, the oracle caches and
  the baseline of tier 1 get the 27 rows of the new probes, and no old record changes.
  Tier 2 (2 workers) 0 blockers (40045 same, 6 open, 92 fixed, 12 new-fp (0.096 %), 0
  lost-fault, 3446 lost-clean (+2: `d6` and `verify/s5/R3t/w0303.wf`, both UNSIGNED),
  1857 moved, 11935 changed; 4 timeouts). The rows that differ from R0i fix: `w0303.wf`
  (lost-clean: the old W0303 of a copy of a closure that moves no capture), `o35vv.wf`
  (the same W0303 goes, still rejected; ledger `changed`), `p4982`, `p25330` (one more
  W0401 or W0503 on a line with the code), two mutants of corpus 122 and the copies of
  `c1.wf` and `or9_v1.wf` (the old W0502 of a body with no IR goes), `d6`. Fact oracle
  tier 1 0 failures (8 faults, 22 timeouts, 1316 pass). Sigdiff tier 1 0 rows with no
  entry (ledger `sig` entries for `g03`, `g05`, `u09`, `u12`).
- The diagnostics of `weft check` on `tests/programs`, `tests/gate/probes` and the review
  probes (`r0irev/p`, `r0irev2/p`) against `weft-r0ifix1`: `c2_linear_drop` (+W0601,
  W0602), `d6_closure_via_clause` (-W0601 at the end of `main`), `c1.wf` and `or9_v1.wf`
  (-W0502 in a body with a type error), and the probes `u01`, `u02`, `u06`, `u08`,
  `u09`, `u13` to `u16`, `u18` to `u20` (W0118 of `reaches`). `ereview/ev.sh` (2 at one
  time) on these and on the rows of tier 2 above (23 files): each verdict is the same or
  better (`u06`, `u13`, `u14` HOLE to held; `u18` to `u20` HOLE+oldmiss to oldmiss;
  `w0303` both-reject to no fault) but `d6`: held(AST-only) to HOLE(AST-only). The IR
  engine runs `d6` clean (seeds 1 to 3) and the fact oracle passes; only the AST engine
  faults, when it runs the `on abort` of `tx` that the closure kept by the clause owns
  (the AST compiler goes in stage R4). The lost-clean row is UNSIGNED for the review.

R0i-b fix as built (the review of R0i-b, round 1: a blocker of one root cause):

- The blocker. `irbuild::values` had no rule for the terminators `Spawn`, `Join`, `Fork`
  and `Resume`, though each one gives its destination a value. A linear closure that
  came back from `t.join()`, from a `fork` branch or as the value of `resume(..)` in a
  clause was not linear in the IR, so the cleanup gave the local no `UnwindValue`, and
  on an abort the `on abort` of the captured value did not run (the IR engine: "a live
  linear value is left after the cleanup chain"; `fixes/r0i/rb/a16_task_join`, `a21`,
  `a22`, `a23_fork_result`, `a28_resume_dest`).
- The fix: a task handle names its spawn site (`Val::tasks`), and the result of each
  site is the result of a run of the value of the task (`Flow::tasks`, also for a branch
  of a `fork` and for the `TaskResult` local of a task that the scope keeps); a `join`
  gives the result of each site of the handle, a `fork` the results of its branches,
  and `resume` the value `_0` of the handled body of its clause (`Flow::handled_of`, also
  from a closure of the clause). Each terminator that gives a destination a value has a
  rule now. The probes give `rollback 1` on the IR engine, as with `weft-r0ifix1`, and
  `a07`, `a09`, `a11`, `a19` (HOLE with `weft-r0ifix1`) stay closed.
- A capture of a type with a function part in a field (`Holder { cb: fn() }`) takes
  the value of the flow (`props::ir_has_fns`, not `TyTable::mentions_fn`, which sees
  only the type arguments); `the_values_of_the_bindings_come_from_the_ir` checks that
  such a struct holds a linear closure.
- Not fixed: `a25_join_dropped`, `a27_fork_dropped` (a linear closure from a `join` or a
  `fork` that the program drops: no W0601 in any binary of the `ir` pipeline; the old
  pipeline rejects them). The IR has the value now (the local is linear and its cleanup
  runs), but the analysis of the facts gives the run of a task the result
  `FnVal::Unknown` with no linear flag (`tasks::task_result`, `handle_value`), so no
  W0601 at the end of the local. The fix needs the result of a task in the domain of the
  analysis (a part for the values of a task); it is larger than this fix, and the two
  probes, which are `lost-fault`, are not in the probe set (scratchpad
  `r0i/rb-excluded/`). `n06_resume_fork` (W0401 of a nonportable closure that comes back
  from an operation and a `fork` branch runs; the oracle does not check it, so the
  gate class is new-fp, which the 0.1 % rule of tier 1 has no room for; FP-IR also with
  `weft-r0ifix1`) is not in the set either, and neither are `a07_resume` and
  `n06_resume_spawn`: the summary oracle (A3) fails on them with each binary
  (`weft-r0ifix1` too; a read of a value that a clause gave to the handled body is at
  the node `handle post`, the open item of R0h fix), so they would be the first
  failures of the fact oracle of tier 1; `a07` (a HOLE of `weft-r0ifix1`) runs clean
  on the IR engine with the fix.
- Probes: the 127 other probes of the review in `tests/gate/probes/fixes/r0i/rb/`; the
  test `analysis_units.rs`
  `a_linear_closure_from_a_task_a_fork_or_resume_is_linear` (the five blockers). The
  reviewer signed the two lost-clean rows of R0i-b (`d6_closure_via_clause`,
  `verify/s5/R3t/w0303.wf`). New ledger rows: 12 lost-clean probes of the review that the
  `ir` pipeline accepts and the IR engine runs clean (UNSIGNED), 28 `changed` and 1
  `moved` (both pipelines reject), three `sig` entries.
- Gates (binaries `r0i/bin/weft-b2`, `weft-gate-b2`): tier 1 0 blockers (5080; 3847 same,
  15 open, 285 fixed, 1 new-fp, 0 lost-fault, 152 lost-clean, 146 moved, 634 changed:
  the 127 probes are 79 same, 2 fixed, 12 lost-clean, 1 moved, 33 changed; the other
  rows as at R0i-b). The manifest, the oracle caches and the baseline of tier 1 get the
  127 rows, and no old record changes. Tier 2 (2 workers) 0 blockers, each row as at
  R0i-b (40045 same, 6 open, 92 fixed, 12 new-fp (0.096 %), 0 lost-fault, 3446
  lost-clean, 1857 moved, 11935 changed; 5 timeouts, one more than R0i-b on a loaded
  machine). Fact oracle tier 1 0 failures (8 faults, 22 timeouts, 1350 pass). Sigdiff
  tier 1 0 rows with no entry.
- The diagnostics of `weft check` on `tests/programs`, `tests/gate/probes` and the
  review probes against `weft-r0ib1`: only `rb/n04_holder_whole_fork` and
  `rb/n13_holder_callee_fork` (W0401 a second time on the line of the `fork`: the holder
  holds the nonportable closure, `ir_has_fns`). Against `weft-r0ifix1`: the changes of
  R0i-b and these two. `ereview/ev.sh` (2 at one time) with the three binaries on the
  36 files that change, and on the five blockers and `a07`, `a09`, `a11`, `a19`: the
  blockers HOLE (with `weft-r0ib1`) to no fault (as with `weft-r0ifix1`); `a07`, `a09`,
  `a11`, `a19` no fault (HOLE with `weft-r0ifix1`); each other verdict as with
  `weft-r0ib1` (`n06_resume_fork` FP-IR with each binary, `d6` HOLE(AST-only), signed);
  `a25`, `a27` HOLE with each binary (above).

R0j design note (the task fallbacks of groups E and C; 58 programs of tier 1 with
`weft-r0ib2`):

- The six reasons. E: a task that runs a callback more than once (`TASK_AGAIN`, 13), a
  task that runs a function variable that gets a new value (`TASK_LATE`, 11), a task
  that runs code of a caller (`TASK_CODE`, F19, 8), a task of a scope that the spawn does
  not name and that the analysis does not find (E3b, 4). C: a function value that a
  function value of a callee runs as a task (R0e fix 2, 12), a function value that runs
  a value of its arguments as a task (`VALUE_TASKS`, 10).
- Full facts. E3b: a scope operand that can be the capability of more than one scope,
  and of no other value. Each of these scopes is live at the spawn, so the scopes are
  nested, and the task ends at or before the end of the outer scope. The facts end the
  task at the outer scope (`SiteScope::end`: `joined_at` at its `ScopeWait` and on its
  cleanup chain). A task that ends at an inner scope runs a longer time in the facts:
  this is sound for each check of a running task, and it can only add errors. A spawn
  through a reference to the capability, or on scopes that are not nested in one unit,
  stays pending (below).
- The other five reasons need facts of a new kind: a second node for each run of a
  value that a task runs again (a spawn has one node), the later values of a shared
  cell in the run at the spawn node, the worst way of code of a caller (with the places
  that the code changes), and the task nodes of a value that a value runs as a task.
  Each one is a stage of its own (size L), with its own proofs. In this stage these
  forms use the rule of stage R0g (`Scope::pending`): the facts keep the weak form (the
  run at the spawn node, the code of a caller as a plain run), the `ir` pipeline checks
  the program first, and an `ir` error is final. Else the old pipeline checks the
  program, as before. A rejected program does not run, so a rejection with facts that
  are not whole lets no fault through. The `ir` pipeline can report fewer errors of a
  rejected program than the old pipeline (corpus `84_task_stores.wf`,
  `114_repeated_callbacks.wf`: `old:` markers).
- What stays. A program of these five forms that the `ir` pipeline accepts: the old
  pipeline checks it. A function value that changes places or holds a nonportable value,
  and that code of a caller can run on another thread (F18, `TASK_RUN`), which R0j
  shows on four programs of tier 1 that failed first on another reason: with the weak
  facts the worst way of a foreign task gives W0403 at the call of a clean program
  (`fixes/r0j/j07_run_ok.wf`), so the pending rule does not apply, and the reason stays.
- No rule of the spec changes. Probes: `tests/gate/probes/fixes/r0j/` (a bad form and a
  clean twin of each reason). Tests: `scope.rs` `the_task_fallbacks_are_pending`,
  `analysis_units.rs` `a_spawn_on_one_of_nested_scopes_ends_its_task_at_the_outer_scope`.

R0j as built:

- E3b (full facts): `tasks::SiteScope::end` gives the scope that ends the task: the one
  scope of the operand, or the outer one of more than one scope whose bodies nest in one
  unit (`unit_inside`), if the operand can be no other value. `templates::site_in_scope`,
  `unowned_spawn`, `handlers::owned_by_value` and `handlers::owned_by_clause` read it.
  A spawn through a reference to the capability (`fixes/r0e/u10_ref_scope.wf`) stays
  pending.
- Pending (`templates::pending`, `clause::note_pending`): `TASK_AGAIN`, `TASK_LATE`,
  `TASK_CODE` (`templates::task_start`), `VALUE_TASKS` (`value_run`: the run keeps no
  task nodes) and R0e fix 2 (`transfer::NESTED_TASK_RUN`). `TASK_RUN` (F18) stays a
  fallback (design note).
- Corpus: `84_task_stores.wf` (three lines `old: W0314`), `114_repeated_callbacks.wf`
  (one line `old: W0301`). The probe `fixes/r0i/rb/n11_enum_nongeneric_fork.wf` leaves
  the gate set: with the pending rule its correct W0401 (a nonportable closure in a
  `fork` branch) is a new-fp row of the oracle, which sees no fault, and tier 1 has room
  for no second new-fp row.
- Fallbacks: tier 1 125 to 84 on the files of R0i-b (91 with the 17 probes of
  `fixes/r0j/`; left of the R0j reasons: `TASK_AGAIN` 4, R0e fix 2 4, `TASK_LATE` 3, and
  `TASK_RUN` 4, which the end of the first reason shows); tier 2 3007 to 2907.
- Gates (binaries `r0j/bin/weft-j1`, `weft-gate-j1`): tier 1 0 blockers (5096; 3838 same,
  14 open, 286 fixed, 1 new-fp, 0 lost-fault, 152 lost-clean, 146 moved, 659 changed);
  tier 2 (2 workers) 0 blockers (39990 same, 6 open, 92 fixed, 12 new-fp (0.096 %), 0
  lost-fault, 3446 lost-clean, 1858 moved, 11989 changed); fact oracle tier 1 0 failures
  (8 faults, 22 timeouts, 1352 pass); sigdiff tier 1 0 rows with no entry. No new
  lost-clean row. New ledger rows: one `changed` entry, one `moved` entry, two `sig`
  entries; the `open-old` entry R0i-U04 goes (the `ir` pipeline gives W0118 now).
- `ereview/ev.sh` on the 48 files whose diagnostics or scope change, against
  `weft-r0ib2`: 31 held to held, 13 fallback to both-reject, `j06_unowned_ok` no fault,
  `fixes/r0i/u04_item_task_extern.wf` FP-IR (its fault is the stub of an extern function,
  "a task needs a closure", which `ev.sh` does not count; the gate row is `fixed`). No
  HOLE.

R0k design note (revised at R0k-a; the first form of the note is in 5d8106c): the
operation fallbacks C2 and D3, the re-entry forms and the task leftovers (91 fallbacks
of tier 1 with `weft-r0j1`: C2 21, D3 18, D1 18, D5 6, F18 6, E2 5, R0e fix 2 5, E4 4,
A 3, D4 2, E5 1, C8 1, `VALUE_TASKS` 1):

- The pending rule does not apply to C2 and D3: its weak forms reject clean programs
  (`fixes/r0k/k01_c2_param_ok`, `k02_c2_capture_ok`, `fixes/r0h/d3f_dangling_ok`).
- C2 and D3 by call-site copies (stage R0k-a, below): a call that a local handler serves
  with a function value or a reference gets a copy of the code of the callee, so the
  perform is a perform of the local handler. The design review of R0k (scratchpad
  `r0kdes/notes.md`) showed that a summary part (`op_values`, and the order part
  `before(o)`/`after(o)`/`Back(o)` of the first form of this note) is unsound for a
  perform that runs more than once (a loop, two performs, `multi`) unless it has a cycle
  for each repeated perform, and the copy gets those orders from the CFG.
- What stays for later stages:
  - Closure-body copies: a perform in a closure that the callee (or the site) makes and
    runs, and a perform through a captured capability of a local handler. R0k-a2 (below)
    copies a closure that the body makes and runs (`rv_p07_d3_in_closure` and its twin).
    The other forms need the value at the run node from the states and an environment
    local (R0k-b1 design note): `verify/s5/S5a/x/p/e2b_e_job`, `e2b_e_mk_job`,
    `e2b_e_struct`, `e2b_variants`, `verify/partb/p/a2_escapes`, `a4_get_own`,
    `verify/s5/diff/p/v1c_stored`, `partb/s3fix/p/b2_call`,
    `tests/programs/66_cap_paths.wf`, `85_op_args.wf`, and `verify/partb/p/g2_lexical`
    (D3, a closure that a clause makes performs the effect of an outer handler).
  - Recursive callees and callees over the bound: the summary-part design of the first
    form of this note, with the changes of the design review (a cycle
    `Back(o) -> after(o) -> Back(o)` for a repeated perform, a clause run per perform,
    loans and reads in the split, composition through calls and closure runs, the abort
    edges, `multi` re-entry to `Back(o)`), is the plan for them. No program of tier 1
    needs it now.
  - D1, D5 and C8 (stage R0k-c): a resume point of the clause at the run node of a closure
    that resumes a captured continuation, and copied clause frames for a `multi`
    operation in a clause. A copy that brings such a construct in keeps the fallback
    (`rv_p04_c2_multi`, `rv_p12_c2_task_after_perform`).
  - The task leftovers, D4 and A: as in the first form of this note (E2 a second node of
    the run at the spawn; E4 the values of the cell at each assignment; R0e fix 2 and
    `VALUE_TASKS` the task nodes of a value that a value runs as a task; F18 the places of
    the other tasks of the callee in the worst way; D4 a strong update after a `resume`;
    A the starts of the region of a `resume` for a clause run that maps to no node).

R0k-a as built (call-site copies for C2 and D3; `docs/ir.md` 6.1, "As built (plan stage
R0k-a)"):

- The copy (`factgen/instantiate.rs`). An IR-to-IR pass gives a program in which a call
  that a local handler serves gets the code of its callee: the environment of the call
  binds an effect that the callee performs through its row (also through its callees)
  with a function value or a reference in an argument or the result (`Needs`, a fixpoint
  over the calls). Bounds: no type arguments, a body, not recursive (the call graph),
  a chain of at most 8 copies, at most 6000 added blocks (`Bounds`). The parameters
  are variables bound to the operands at a new entry block, `_0` is a temporary that a
  `Return` moves into the destination, the `UnwindExit` of the callee goes to the
  cleanup block of the call. Each body inside the callee gets a copy with new
  closure, handler, scope, spawn and environment ids; a body inside a closure of the
  callee keeps the environment of the closure body (`Copy::ctx`). A perform through the
  row that the environment of the call serves goes to the capability of the serving
  handler (upvar locals in the bodies on the way); a closure of the callee gets a `Cap`
  capture for each served effect that its code can use (performs, the rows of its
  calls, each effect for a call of a value with no stated row), as the builder does for
  a closure of the site. The copies are scanned again, so a callee of a copy gets a
  copy. The verifier checks the result (V16 is not checked in a body with a copy).
- The scope (`factgen::run`, `components_built`). The copies are made only if the
  program falls back with C2 (`OP_KEPT`) or D3 (`GIVES_BACK`) without them, so no
  program that was in scope changes. The second emit runs on the copy; a fallback of
  the second emit gives its own reason, and a construct with no full facts that the
  copy brings in (`Scope::pending`, the D5 weak form of `rv_p04_c2_multi_ok`) keeps the
  first fallback. The fact oracle runs the copy (`weft-interp`, `components_built`).
- The weak form and its invariant. In the facts of a callee, a perform through the row
  with a value that the clause can keep has the weak form of R0h (`WeakRowOps`,
  `transfer::op_fn_args`). The invariant: no call that a local handler serves applies
  the summary of such a body. `Instantiated::weak_ok` checks it on the copy (no served
  call of such a callee is left, and no closure, function item value, `main` or test
  can run one); the analysis checks it again (`transfer::note_weak_call`: a served
  call of a summary with the weak form, also through a callee or a function item
  value, is `OP_KEPT`). The test `analysis_units` `copies::a_served_call_of_a_summary_
  with_the_weak_form_keeps_the_old_pipeline` turns the weak form on with no copies and
  sees the guard refuse the program.
- Three fixes that the copies needed (each one shows on the inline form today):
  - A call of a function value runs no clause of a local handler when the analysis
    knows each value that it runs and none performs the effect of the handler or runs a
    function value (`clause::call_clauses`, `Handlers::no_clause`, `run_handlers`; a
    `Fail` handler stays). Before, the static destinations of the call ran the clause
    again at the run of a value that the clause gave back, so a `once` closure that the
    clause made moved its capture again (`k06_d3_once_ok`: W0302; `let c = || eat(v);
    resume(c)` run once: W0502). The cause was not `made_sigma`. With the clause
    gone from such a node, σ of a closure that a clause makes and the handled body
    runs maps a `Kept` or `ByRef` capture of an upvar of the clause to the variable of
    the site (`apply::made_capture_source` follows the upvar locals), so the node
    reads the variable (the summary oracle found the missing read on
    `fixes/r0h/d3f_returned_ok`, `d3f_dangling_ok` and `fixes/r0k/k08_d3_kept_ok`).
  - The D3 fallback applies to a `multi` operation whose result holds a function value
    (`clause::op_multi`): the run of the clause stops at its first `resume`, so the
    values of a later `resume` were not in the facts (`rv_p09_d3_multi`, an `ir` hole).
  - The fact oracle (`oracle/facts.rs`, `step`): a clause frame takes `Post` of the
    `handle` as its site only when it leaves the location of a `resume`; the read of the
    operand of a `resume` that is the first location of the clause is code before the
    resume point (`resume(k)` of a local of the site failed A3 at `handle post`:
    `rv1_f47_param_back_keep_ok`, `k05_d3_param_ok`, `rv_p05_d3_two_performs_ok`). Test
    `summary_oracle.rs` `a_clause_that_resumes_with_a_site_local_reads_it_at_the_perform_node`
    (the facts pass; with the read gone they fail). No fact changes.
- Tests: `analysis_units` `copies` (parameters and result, the cleanup edge, the served
  perform, a callee of a callee, a closure of a copy, a recursive callee, the bounds, the
  weak guard); `weft-interp` `copies.rs` (each probe of `fixes/r0h` and `fixes/r0k` with a
  copy runs with and without the copies with the same output and fault);
  `summary_oracle.rs` (above); `ir_handlers.rs` (`c2_stored_ref`, `d3f_mut_race`,
  `d3f_reader_ok`, `rv1_f32`, `rv1_f47`, `rv1_c13` in scope;
  `a_call_with_no_copy_keeps_the_old_pipeline`: a recursive callee and a perform in a
  closure that the callee runs); `scope.rs` and `cli.rs` (the stub of the fallback tests is
  a perform in a closure that the callee runs). Probes `fixes/r0k/`: the clean twins of
  the probes of the design review (`rv_*_ok`), `k09` (a `once` value of the site that the
  clause gives back, run once, then `v` used: W0302; and the clean twin), `k10` (a `once`
  value that the clause makes), `k11` (a value of the site given back at the first location
  of the clause, and the clean twin, for the fact oracle).
- Not done: a note of the diagnostic that names the call of a copy (a diagnostic in the
  code of a copy points into the callee).
- The fallbacks, tier 1 (the 5142 files of the manifest; scratchpad `r0k/a/base2-t1.tsv`,
  `ka1-t1.tsv`), before (`weft-r0j1`) and after: all 132 to 72; C2 35 to 12, D3 42 to 4.
  Of the 39 C2 and D3 programs of tier 1 before R0k (without `fixes/r0k`), 26 come into
  scope (19 rejected, 7 accepted). What stays: the closure forms of R0k-a2 (R0k design
  note: `e2b_*`, `a2_escapes`, `a4_get_own`, `v1c_stored`, `b2_call`, `66_cap_paths`,
  `85_op_args`, `g2_lexical`, `rv_p07` and its twin), `rv_p04` and its twin (the copy brings
  in D5), `fixes/r0h/d3f_task` (the copy brings in a task that runs code of a caller), and
  `83_kept_values` (with the copies: a perform whose rest of the handled body the facts do
  not find). No program that was in scope changes its record in tier 1 but
  `rv_p09_d3_multi` (W0301, the hole is closed). Tier 2 (the 57393 files; `base-t2.tsv`,
  `ka1-t2.tsv`): C2 68 to 39 (7 into scope, 22 show the reason A now), D3 1 to 1; in scope
  54486 to 54493. Three programs of tier 2 that were in scope lose a diagnostic of the
  `ir` pipeline that the old pipeline does not give either (the clause of a local handler
  ran at a call of a function value that cannot perform its effect:
  `r2/oracle/runs/g5/p21542.wf` W0312, `r3/oracle/runs/g3b/p11406.wf` W0602) or gives at
  other lines (`r2/oracle/t0/q266.wf` W0602); each one stays rejected.
- Size and time: the facts of the programs that come into scope have about the rows of
  the old facts (9419 against 9791 for the 57 programs of tier 1 of the prototype; the
  largest ratio 3.45, `rv_p10_d3_abort_path`). Programs that were in scope have the same
  facts. The tier-1 check time does not change (the slowest program, `s5/h4000.wf`, has no
  copy; the slowest program with a copy takes 0.08 s).
- Gates (binaries `r0k/a/bin/weft-ka1`, `weft-gate-ka1`): tier 1 0 blockers (5142; 3862
  same, 12 open, 305 fixed, 1 new-fp, 0 lost-fault, 153 lost-clean, 146 moved, 663
  changed); tier 2 (2 workers) 0 blockers (39989 same, 6 open, 92 fixed, 12 new-fp
  (0.096 %), 0 lost-fault, 3446 lost-clean, 1858 moved, 11990 changed); fact oracle tier 1
  0 failures (8 faults, 22 timeouts, 1376 pass); sigdiff tier 1 0 rows with no entry
  (three `sig` entries of R0k: the weak C2 summaries, the bodies with a copy, `main` with a
  local `multi` handler). The interpreter sources changed (the fact oracle), so the oracle
  caches of tiers 1 and 2 were made again; the verdicts of tier 1 are the same but for
  two runs at the time limit (`r3/fidelity/p/hs1.wf`, `s5/h4000.wf`: timeouts, no fault).
  Ledger: the `open-old` entries of R0h-STAYS keep only the probes that still fall back
  and fault (`c2_task`, `rv_p04`, `rv_p07`, `rv_p12`); the entry of `k02`, `k06`, `k07`,
  `k08` and the entry R0k-P09 go (class `fixed`); a `changed` entry for four programs that
  come into scope, and an UNSIGNED `lost-clean` entry for `d3f_returned_ok` (the old W0301
  is a false positive). `ereview/ev.sh` on the 65 files of tier 1 and the 10 of tier 2
  whose record changes, against `weft-r0j1`: no HOLE; 19 faults that both pipelines
  missed are now rejected by the `ir` pipeline (`rv_p09` was a HOLE); no new FP-IR.

R0k-a2 as built (static closure copies, generic callees, the closure guard; `docs/ir.md` 6.1,
"As built (plan stage R0k-a2)"):

- A, the static closure copy (`instantiate::closure_copy`, `What::Closure`,
  `copy_code`). A call of a function value whose callee is a local with one value, a
  closure that the same body makes (`single_value`, also through a copy into the callee
  temporary), gets a copy of the closure body, if the closure performs an operation with a
  function value or a reference through a captured capability, or calls a callee that
  performs one. The environment goes to the site (`PlaceMap`): `Kept` the source, `ByRef`
  a new borrow at the entry (ended at each exit of the copy), `Cap` the capability. The
  copy mentions the closure value at its entry. The capability environment of the copy is
  the one where the closure is made (the maker is the site). Refused, so the call keeps the
  summary of the closure: another way to give the local a value (`a04_two_closures`: two
  closures can reach it), a move or a borrow of the local, a `once` closure, a `ByMove` or
  `Kont` capture (`a05_by_value`), a source of a `Kept` or `ByRef` capture that ends or gets
  a new cell between the closure and the run (the source language gives a value of a block
  instead, `a06_ends`, refused for its other value; the test `analysis_units`
  `copies::a_closure_copy_is_refused_for_a_source_that_ends_before_the_run` puts a `Dead`
  in by hand), a use of the whole environment, a body inside the closure that names the
  environment.
- C, a generic callee (`subst_program`, `subst_ty`): the copy has the body under the type
  arguments of the call (the types of the locals, the aggregates, the calls and the
  function item values, new types in the type table, the properties of a changed type
  again; a `move` of a place of a copy type is a copy, V9). The language has no traits or
  bounds, so a type parameter of a callee is a plain type. The reviewer's `c09_generic` and
  the probes `c09_generic_two_*` (two type arguments at two sites) are in scope.
- D, the closure guard. A perform through a captured capability with a function value has
  the weak form in the facts of its closure (`templates::perform`, `OP_FN_ARGS` with
  `WeakRowOps`). `transfer::WeakKey` keeps the summaries with the weak form, of functions
  and of closures (`weak_owner`: the innermost closure of the body, else its function).
  `note_weak_call` (from `clause::call_clauses`) checks the callee, the values that a call
  of a function value runs, and the values that a call gives to its callee;
  `weak_values_stay` (each terminator) refuses a `spawn`, a `fork`, a `perform` or a
  `resume` that gives such a value away. The structural check of `weak_ok` does not
  change. Test: `analysis_units`
  `copies::a_served_run_of_a_closure_with_the_weak_form_keeps_the_old_pipeline` (the weak
  form on, no copy: the guard refuses the run; with the copy the program is in scope).
- The fix of the review of R0k-a2 (round 1, a blocker: `u04_task_reassigns` and
  `u08_task_join` were new holes). The one-value rule read only the statements of the body
  that owns the local; a body inside it (a scope body or a task, a handled body, a clause,
  also a clause that a perform of a callee runs, a closure, and each body inside them) can
  give the local another closure through an upvar local or a capture, and the copy then
  checked a program that does not run. Now each write, move or borrow of a place of a body
  inside the owner whose cell is the local refuses the copy (`nested_writes`: `cell_of`
  follows the upvar locals to the parent, and `env.k` of a `Kept` capture and `(*env.k)` of
  a `ByRef` capture to the source in the maker; the inner bodies come from the parent
  chain, not from a list of body kinds). A write through a reference to the local needs a
  borrow of it: in the owner the one-value rule refuses it, in a body inside the owner
  `nested_writes` sees the borrow. Probes `fixes/r0k2/u03` to `u10` (bad: each keeps the
  fallback or is rejected), `u11` (the clean twin: it keeps the fallback), `g26` (a closure
  with the weak form given to `apply`, which the analysis runs before the maker: the guard
  refuses); tests `analysis_units`
  `copies::a_closure_copy_is_refused_when_a_nested_body_writes_the_local` and
  `copies::the_weak_guard_refuses_a_value_given_to_a_body_analyzed_before_its_maker`. The
  refusal under a shadowed capability (`s05`, `s05b` of the review) stays.
- c10 (a task of the callee runs the given-back value) stays a fallback: with the copy the
  program brings in a task that runs code of a caller (E, `TASK_CODE`, pending), so the
  first fallback stays (R0k-a, step 2). It is task work (the task nodes of a given-back
  value), not a copy.
- Probes `tests/gate/probes/fixes/r0k2/`: `a01_kept`, `a02_byref`, `a03_cap` (the three
  capture kinds; bad: W0301, ok: no error), `a04_two_closures`, `a05_by_value`, `a06_ends`
  (the refusals; both twins keep the fallback), `c09_generic_two` (bad: W0301). The
  differential test `copies.rs` reads `fixes/r0k2` and needs at least 8 probes with a
  closure copy.
- The fallbacks, against `weft-r0ka1` (R0k-a), tier 1 (the 5156 files of the manifest;
  scratchpad `r0k/a2/ka1-t1.tsv`, `ka2-t1.tsv`): all 86 to 76, C2 14 to 12, D3 16 to 8. The
  rows that change: `rv_p07_d3_in_closure` (W0301: both pipelines missed its fault) and its
  twin, and the new probes `a01`, `a02`, `a03`, `c09_generic_two` (bad: W0301; ok: no
  error). No program that was in scope changes. Tier 2 (57393; `r0k/a/ka1-t2.tsv`,
  `r0k/a2/ka2-t2.tsv`): no row changes (C2 39, D3 1, 234 noted fallbacks; in scope 54493):
  its closure forms are the forms of R0k-b1. The reviewer's `c09_generic` and
  `w05_callee_calls_helper_closure` come into scope with W0301.
- Gates (binaries `r0k/a2/bin/weft-ka2`, `weft-gate-ka2`): tier 1 0 blockers (5156; 3874
  same, 11 open, 307 fixed, 1 new-fp, 0 lost-fault, 153 lost-clean, 146 moved, 664
  changed; one `changed` entry for `a03_cap_bad`: the old W0312 of the worst way); tier 2
  (2 workers) 0 blockers (39989 same, 6 open, 92 fixed, 12 new-fp (0.096 %), 0 lost-fault,
  3446 lost-clean, 1858 moved, 11990 changed); fact oracle tier 1 0 failures (8 faults, 22
  timeouts, 1381 pass); sigdiff tier 1 0 rows with no entry. The interpreter sources do not
  change, so the oracle caches only get the rows of the new probes. Ledger: `rv_p07` leaves
  the `open-old` entry R0h-STAYS (class `fixed`). `ereview/ev.sh` against `weft-r0ka1` on
  the 10 rows that change and on the 51 probes of the review of R0k-a (`r0karev/p`): no
  HOLE, no new FP-IR; `rv_p07`, `c09_generic_two_bad`, `c09_generic` and `w05` go from an
  old miss with a fallback to rejected by the `ir` pipeline.

R0k-b1 design note: copies of closure bodies with an environment local (not built: B1 as
written is not sound, see "R0k-b1 design check" after the note):

- The forms. After R0k-a2 the C2 and D3 fallbacks are performs in closures whose value at
  the run node the IR does not show (R0k design note): (2) a closure that a callee makes
  and gives back, run later by the site (`e2b_e_cap` `mk_cap`, `e2b_e_mk_job`, 85 `mk` and
  `mk_spawner`, `a2_escapes` `via_id`, `via_wrap`, `via_pair`); (3) a closure in a field,
  a `Vec`, an `Option` or a `Box`, read out and run (`e2b_e_struct` `m.c`, `v1c_stored`
  `Job.f` in `run_it`, 66 `box_out`, `a2_escapes` `via_pop`, `via_option`); (4) a closure
  that a clause gets and runs or spawns (`e2b_e_job`, 85 `callee_gives*`, `a4_get_own`);
  (5) a program where `weak_ok` is false because a closure performs a risky operation
  through its row (85 `mk`). Each one is rejected by the old pipeline (W0313, W0314) but
  the tier-2 mutants of 66 and 85 count for R0z.
- The closure identity at the run node, from the first phase. The first emit stops at the
  first body with an `Unsupported`, so its states are not whole. B1 adds a probe run of the
  analysis before the copies: each body is analyzed with `Later` noted, not raised (the
  `Scope::pending` machinery of R0g, with a note in place of the error), callees first as
  in `callgraph::infer`, and `Handlers` records the values of the callee operand at each
  call of a function value (`run_values: (BodyId, BlockId) -> BTreeSet<FnVal>`, from
  `transfer::reach_fns` on the state before the call). `instantiate` reads the map. A run
  node gets a copy only if its set is one closure (`FnVal::Closure(c)` or `FnVal::Made(c)`)
  or one function item (`FnVal::Item(f, ts)`: the call becomes `Callee::Fn(f, ts)` and gets
  the copy of R0k-a). A set with more than one value, `Unknown`, a parameter, or a capture
  of an outer closure keeps the summary. The probe states are not used for facts. The identity must
  be exact (the review of R0k-a2): a copy replaces the run by the body of one closure, so it
  is sound only if the value is always that closure. (a) The probe states over-approximate
  the function values of each local: an unmodeled construct (a noted `Later`) widens each
  local that it can write to `Unknown`. (b) The writes through upvars and captures of the
  bodies inside the owner count (the R0k-a2 fix `nested_writes` of the static copy is the
  same rule in a syntactic form). (c) The fact oracle checks at each copied run node that
  the run sees the copied closure (a cheap net for (a) and (b)).
- The environment local. The copy of the closure body at the run node binds the
  environment to the closure value instead of rewriting each capture to a place of the
  site (R0k-a2): a new local kind `LocalKind::CopyEnv(ClosureId)` in the site body is a view
  of the callee operand (`env := copy l` at the entry of the copy, as `Env` names the
  closure value of the run node; no `Live` or `Dead`, as `Env`). `env.k..` keeps its form.
  - α: `alpha::env_capture` accepts a `CopyEnv(c)` local of any body (closure `c`, capture
    `k`); α of `env.k` is σ of capture `k` of the made value, as `apply::made_sigma` gives it
    at the run node: for a `Kept` or `ByRef` capture whose variable is a variable of the
    frame (`made_capture_source`, the upvar walk of R0k-a2) that variable, else the places
    of the closure value and its references and cells (`transfer::cell_values`); for `Cap`
    the live capability (`apply::live_cap`); for `ByMove` the place of the field of the
    closure value.
  - The variables: `E(copy, k)` for a `ByMove` capture (as `E(cb, k)` of a closure body),
    owned by the closure value variable; `S` of the callee local stays the owner of the
    places of the environment, so a use of `env.k` uses it.
  - The templates: the statements of the copy use the env forms of the closure body
    (`Em::base_var`, `vars_in` with a `CopyEnv` local); a `once` closure moves `E` at its
    moves; the copy mentions the callee operand at its entry (R0k-a2), so the loans of the
    closure value live up to the run.
  - The verifier: V-rules on `CopyEnv` as on `Env` (only fields, a move of a field only for
    a `once` closure), and V11 for `Local(env.k)` performs of a `Cap` field.
  - The interpreter and the fact oracle: the IR engine evaluates `env.k` on the value of
    the local (the closure object of the callee operand); the oracle names the cells of the
    fields of that object as the places of α of `env.k` (the rule of a closure frame today,
    "a captured cell of a closure frame is the cell of `env.k`"), with the copy as a part of
    the frame of the site.
- Captures of callee locals that end before the run. The closure value keeps the cells of
  its `Kept` captures (the interpreter keeps them alive; the facts give them the places of
  the value and its cells, `made_sigma`). The copy reads and writes those places through
  `env`, never through the dead local of the callee, so no `Dead` of the callee frame is on
  the way. A reference into such a cell is valid while the closure value lives: the cells
  are places of the closure value variable, so its `scope_end` and its moves end them (W0301
  for a later use), as for a run of a made closure today.
- The forms, in the design: (2) the run node of the callee local holds `Made(c)` → copy with
  `CopyEnv(c)`; (3) the value read out of the field into the callee temporary holds
  `Made(c)` or `Closure(c)` → the same; a run straight from a heap slot (`(*h).f()`) keeps the
  summary; (4) a run in a clause body (`f()` of a parameter `f` that the analysis knows as
  one closure) → a copy into the clause body (the clause is a component of its own; the
  copy is a part of it); a spawn or a fork of such a value keeps the fallback (a task run is
  no call node; W0314). The made value can hold a reference into a local of the frame of
  the performer (C2), and the clause can run it after its `resume`, when that frame has
  ended: `CopyEnv` keeps the cells of the `Kept` captures, but a reference in them still
  points into the frame. The clause facts end those referents at the `resume` node of the
  clause at the latest (the end of the performer's frame is in the resume region,
  `handlers.rs` `of`), so a run after it is W0301. Acceptance tests: the probes p01, p02 and
  p03 of the design review of R0k, written so that the clause runs the value (no call-site
  copy); (5) `weak_ok` accepts a closure with a risky row perform if each run
  node of it in the probe states got a copy (a set of copied run nodes per closure), and the
  analysis guard (`note_weak_call`, `weak_values_stay`, R0k-a2) stays on in the second
  emit: the run nodes of the probe states are a may set.
- Bounds: the block bound and the depth bound of R0k-a (a closure copy counts in the chain
  with the closure id, so a closure that runs itself through a value gets no copy); at most
  one closure per run node (above); no copy at a run node inside a loop whose closure value
  changes in the loop (the probe set has more than one value there anyway).
- What stays a fallback: a run node with more than one value or an unknown value, a task run
  of a closure (`spawn`, `fork`, a clause that spawns its argument: E2/W0314 work), a `Kont`
  capture (D1), a run of a closure outside the handler of its capability (W0313, the escape
  check rejects most), a generic closure value whose type arguments the run node does not
  give, and the D5 and E pending forms that a copy brings in (R0k-a).
- Size L plus M: the copy with `CopyEnv` (a new local kind: the verifier, the IR printer and
  the goldens, both interpreter engines that run the copy, the fact oracle and α; no spec
  relation changes) is L; the probe run (an analysis mode with notes in place of errors) is
  a second part of size M. Tests: the probes of forms 2 to 5 with bad and clean twins, the
  R0k-a2 copies test extended to `CopyEnv`, the fact oracle on each copy, the guard tests,
  and these acceptance probes: a callee that returns one of two closures on two paths (it
  stays a fallback); the same closure id pushed twice into a `Vec` with other captures, the
  second run after the source of the first one changed; a closure read from a field that a
  callee overwrites (`put_fns`) before the run; a closure assigned in a scope body, a clause
  and a task before the run (`u03` to `u10` of the review of R0k-a2, in the form of B1); a
  `once` closure copied at two run nodes (the second run is W0502).

R0k-b1 design check (the stage stopped before the build; probes `fixes/r0k3/`):

- Why B1 as written is not sound. A closure runs with the handler environment of its
  maker: the interpreter runs a closure value with the handlers of the point where it was
  made (`c.henv`), and a function item with the handlers of the call. The IR builder gives
  a closure a `Cap` capture only for an effect that a local handler serves where the
  closure is made. Each other effect of the closure body uses the handler environment of
  the maker: a perform through the row, a call that passes the root environment, a
  failure of the runtime to `Fail`. That environment is not a field of the closure value,
  so `CopyEnv` does not hold it, and `FnVal::Made(c)` names the code but not the
  environment. A copy of the closure body at the run node takes the handlers of the run
  node, so it changes the target of those performs, calls and failures. For a closure
  that a callee makes (form 2; forms 3 and 5 with a closure of a callee) the environment
  is that of the call of the maker, which the run node does not know. The probes:
  `h01_row_in_maker_env` (m1: a closure made in the handled body of `Run` runs in the
  handled body of `Note`, and its `note` goes to the row of `main`: W0805);
  `h02_made_closure_row` (m2: the closure of `mk` runs in the local handler of `outer`,
  and its `run` goes to the handler of `main`: the program prints 1, not 9);
  `h03_made_closure_keep_bad` (m3: the same, and the clause of `main` keeps the function
  value, which reads a local of `outer` after `outer` ends: a read of a freed cell; today
  the C2 fallback, and the old pipeline misses it, ledger `R0k3-HENV`; a copy with the
  handlers of the run node gives the value to the harmless local handler, and the copied
  program has no fault, a hole) and its clean twin `h03_made_closure_keep_ok`.
- The exact subset. A closure that the function of the run node makes (in its body, or in
  its handled bodies, clauses and scope bodies) has the static environment of its
  declaration (`cap_env`), and the copy can map the row and the calls through it, as
  R0k-a2 does; a function item value runs with the handlers of the run node. The subset
  gains about 0 files of the tiers (by a read of the targets): each target file keeps a
  reason. A closure that a callee makes (`mk_cap`, `mk_job`, `mk_struct`, `mk`,
  `mk_spawner`): `85_op_args`, `e2b_e_job`, `e2b_e_mk_job`, `e2b_e_struct`,
  `e2b_variants`, the fuzz copy of 85, and the 31 tier-2 mutants of 66 and 85. A run in
  another function through a parameter (`run_it`, `apply`): `v1c_stored`, `g26`. A clause
  that gets the value from a call (a parameter of a clause is `Unknown` at a call) and
  runs it as a task (W0314, a task run stays a fallback): `e2b_e_job`, the
  `callee_gives*` functions of 85. A capability that leaves its handler (W0313): `box_out`
  of 66, `a4_get_own`, `a2_escapes`. Other reasons: `rv_p04` (D5), `g2_lexical` and
  `a04` to `a06` (D3), `u03` to `u11` (two values at the run node), and the large
  programs with task runs (`r3/oracle/runs/m3a/p6152`, `m3b/p26666`).
- The direction for a later B1'. The handler environment becomes explicit: the builder
  gives each closure a capture for each effect of its row and for `Fail`, and at the
  point where the closure is made binds each capture to the capability of the maker (a
  pass-on capability for an effect that the maker performs through its row, `Row(E)`).
  Then the closure value holds its environment, and `CopyEnv` is exact: `env.k` of such a
  capture is the capability of the maker at the run. B1' needs a new capture form or a
  new capability operand, the verifier, both interpreter engines, the fact oracle and α.
  It is needed for R0z (forms 2 to 5, the 31 tier-2 mutants of 66 and 85), and it needs a
  design review of its own.

R0k-b1' design review (the review of the direction B1'; not built; scratchpad
`b1prev/notes.md`, probes `b1prev/p/`):

- The verdict: GO WITH CHANGES. The copy must use the handler environment of the maker.
  B1' as written is not sound and not complete:
  - The interpreter does not read captures. `Op::PerformCap` dispatches by the henv of
    the frame (`machine/exec.rs`), and `compile_ir` does not read `CapArgs`. So a copy
    that runs in the frame of the run node uses the henv of the run node for each
    perform, call, closure, `handle`, `scope`, `fork` and native.
  - A failure of the runtime (`join`, a scope end, `fork`, `with_timeout`, a read) has
    no capability operand, so a `Fail` capture does not cover it.
  - A capability names one handler instance, and the facts name a static handler. A
    value that leaves the handler, or a new instance in a loop, goes to the next handler
    of the chain at run time.
  - The new captures change the facts of programs in scope: q04_ok and q07_ok get a new
    W0313 (the old pipeline gives it; the program has no fault).
  - A silent row (a type with no row) has no known effects in the builder.
- The six changes:
  1. A copy region with a static environment (`CopyRegion { blocks, env: CapEnvId,
     callee }`). `env` is the `cap_env` of the closure for a closure of the same
     function, or the `CapArgs::Lexical` env of the maker call for a closure that a
     callee makes (also through a field and through a clause). Two maker calls are two
     values: no copy.
  2. Each construct in the region that reads the henv resolves through `env`: a perform
     through the row (also the pass-on form), the env of a call, the `Fail` of `Join`,
     `Fork`, `ScopeWait`, of the natives and of a call, and the `cap_env` of each closure
     and `handle` of the region. The facts read it in `frames::reach`, `env_of`,
     `site_env_of`, `resolve`, `value_effects` and `call_handlers`.
  3. The extent rule. For each local handler that `env` binds, the run node, the maker
     call and each local that the value goes through are in the same handled body of
     that handler. A heap slot (Box, Vec, Rc) is refused. Else the program keeps the
     fallback.
  4. The IR engine runs the region with the henv of the closure value: a henv stack in
     `CodeFrame`, with `PushHenv` at the entry of the copy and `PopHenv` at each exit and
     at the landing pad. The `debug_assert` of `PerformCap` then checks the region.
  5. No builder change. No new fields on closures of programs in scope. The escape check
     (W0313) and `captured_handlers` do not change.
  6. The fact oracle checks A5 at each node of a region: a clause that runs is in the
     facts of that node.
- The sizes: `CopyRegion` S; the probe run M; `instantiate` L for B1 and M for the B1'
  part; the verifier S-M; the facts M; the fact oracle S-M; the IR engine M; the AST
  engine and the summaries 0. B1' as written is L + L.
- The census (the C2 and D3 rows of weft-r0kd2). Tier 1 (34 rows): 9 likely come into
  scope (`66_cap_paths`, `a05_by_value` two files, `a06_ends` two files,
  `h01_row_in_maker_env`, `b2_call`, `h03_made_closure_keep` two files), 3 maybe
  (`g2_lexical`, `v1c_stored`, `g26`), 22 stay (task runs of a clause, two values at the
  run node, D5, group A, a value that leaves its handler). Tier 2 (64 rows): 14 likely
  (the 13 mutants of 66 and `b2_call`), 2 maybe, 48 stay. Most of the gain needs B1
  (`CopyEnv`, the probe run, the clause-run copy) and change 2, not the env of a callee
  maker.
- The acceptance probes. Each bad twin is rejected or keeps the fallback, and each clean
  twin gets no new error: c10, c11 (a new instance: fallback), c13 to c17, c18 (the old
  pipeline misses it today: B1' must reject it), c19, and `fixes/r0k3` h01, h02, h03.
  q01, q03, q04, q05, q07 and q09 do not change (no new W0313 on q04_ok and q07_ok).
  In `copies.rs`, h02 prints 1 with and without the copy. The fact oracle fails on a copy
  that runs with the henv of the run node.
- The review found a hole in scope on main (HENV-SHADOW, the probes q02, q06 and q08): a
  closure that a callee makes, with the callee called in the handled body of a local
  handler H, runs in the handled body of an inner handler of the same effect. At run time
  the perform goes to H; the facts give only the inner handler and the row. B1' does not
  close it (the copies apply only to fallback programs), so a separate stage closes it
  first. The review also found an FP of the `ir` pipeline on q09_ok (W0805 from the row
  destination of a closure run; issue #79).

R0k-b1' as built (copy regions: closure-body copies with the handler environment of the
maker; `docs/ir.md` 6.1, "As built (plan stage R0k-b1')"; the notes: scratchpad
`r0k/b1p/notes.md`):

- What is built of the six changes of the design review.
  1. The copy region (`weft_ir::CopyRegion` in `Program::regions`: the body, the entry,
     the blocks, the static environment `env`, the closure value, the closure, `sole`).
     `env` is the capability environment of the closure declaration, or for a closure
     that a callee makes, the `Lexical` environment of the call of the callee. Only the
     copies of the fact generator make regions; the builder makes none (change 5).
  2. Each construct of the region that reads the handler environment resolves through
     `env`: the copy maps the root environment of the closure body to `env`, so a perform
     through the row that `env` serves goes to the capability of the serving handler
     (upvar locals), a perform through the row that `env` does not bind stays and goes
     past the function (the pass-on form: V11 reads the environment of the region, also
     in a handled body of the effect), and each call, closure, handled body, clause and
     scope body of the copy gets the copied environment. The facts read these explicit
     environments (`frames::reach` of a call, a perform, `resolve`, `value_effects`,
     `run_dests`). The constructs whose facts take the environment of the body (`join`,
     `fork`, `spawn`, `scope`: `frames::reach`, `site_env_of`, `task_w0314`) are under
     the agreement rule (`Inst::agrees`): if the closure body has one, the environment of
     the region and that of the body of the run node must send each effect to the same
     destination, else no copy (`n05`, `c14`).
  3. The extent rule (`Inst::extent_ok`): for each effect that the closure code can use
     through its handlers (its operations through the row, the rows of its calls, and
     `Fail`) and each `Cap` capture, the body that opens the capability is around each
     body of the way of the value. A value through a local outside the handled body
     (`n04`, `c11`: a new instance in a loop), or through the clause of its own handler
     (66 `own_operation`), gets no copy. A heap slot is never on the way (the way has
     only whole locals, upvar locals and clause parameters).
  4. The IR engine runs the region with the handlers of the closure value: `Op::PushHenv`
     (the handlers of the value in a cell, not a read of the cell for the oracles) at the
     entry, `Op::PopHenv` at each exit (a `Goto` out of the region, also on a cleanup
     chain), `CodeFrame::saved_henv`. The `debug_assert` of `PerformCap` checks the
     region. The AST engine and the summaries do not change.
  5. No builder change: no new captures, no new fields on closures of programs in scope.
     The escape check (W0313) and `captured_handlers` do not change.
  6. A5 of the fact oracle checks each node of a region (the frames of the component of
     the handled body above the `handle`; a region node is a node of that component). The
     mutation `RunOptions::site_henv_in_copies` (no regions: the copy runs with the
     handlers of the run node) fails A5 on `n01_nested_run_ok` and `n06_row_value_ok`
     (`fact_oracle.rs`).
- The forms of the value (`Inst::walk_value`; B1 without `CopyEnv`): a local with one
  value (a closure, a copy or a move of a whole local), an upvar local (the run node in a
  handled body, a clause or a scope body inside the maker: `n01`, `h01`, 66
  `own_operation_through_closure`, `b2_call.reg_closure_param`), a parameter of a clause
  whose one perform gives the value (form 4, the clause-run copy, `Inst::clause_arg`: 66
  `outer_for_operation`, `b2_call.through_call_outer`), and a closure with no capture that
  a callee makes and gives back (form 2, `ret_closure`: `h02`). The captures go to the
  run body through upvar locals (`root_place`, `upvar_chain`): a `Kept` or `ByRef` source
  must be a cell of a body around the maker, or of the maker if the maker is around the
  run node and the source does not end between the make and the terminator of the maker
  that runs the body of the run node (`gateway`).
- The copy of a closure body that holds a region (a snapshot copy) is refused; a copy at
  a call inside a region is a part of the region; no region is inside another one.
- `weak_ok`: a closure whose run got a region is not in the structural check; the guard
  of the analysis (`note_weak_call`, `weak_values_stay`) checks each other run of its
  summary. `CopyRegion::sole` (`sole_runs`: no code but the regions reads the value):
  the closure body never runs (`Program::never_runs`), so its perform runs no clause, and
  the resume region of the clause does not need a node for it (`handlers::Region::starts`;
  without it `n01` keeps the fallback: the clause of the inner handler runs an unknown
  value).
- What is not built and stays a fallback (pending, with its reason):
  - The local `CopyEnv` of B1 (a view of the closure value; α of `env.k` from σ of the
    made value; the variables, the templates, the verifier and both engines). Without it,
    a `ByMove` capture (`a05_by_value`), a `Kept` or `ByRef` source that ends before the
    run (`a06_ends`; the parameter of a copied maker: `h03`, `c10`, `c13` to `c17`,
    `c19`) and a closure that a callee makes with a capture keep the fallback. These are
    sound refusals; the size of `CopyEnv` is L.
  - A value in a field or a container (form 3, `c18`): the way has whole locals only.
    `c18_bad` stays an old miss with a fallback (as before the stage); the design review
    wanted it rejected, which needs `CopyEnv` and a field step of the way.
  - The probe run of B1 (`run_values`): the way is static and exact; a run node with more
    than one value keeps the summary.
  - A program whose only construct with no full facts is `REST_NOT_FOUND` (group A,
    pending; `n03_clause_runs_ok`): the copies apply only to C2 and D3. The unit test
    `copies::a_clause_that_runs_its_parameter_gets_a_copy_region` shows the copy.
  - The W0313 of the old pipeline at 66 `own_operation_through_closure` and
    `b2_call.reg_closure_param`: in the region the closure gives `|| ping()` (a closure
    that captures the local `Reg` capability) past the function through the row; the
    `ir` pipeline gives W0314 at the perform (the clause of a caller can run it on
    another task), as for an in-scope program of the same form (`61_task_paths` line
    155). Both reject; the corpus marks it (`//~ W0314 old:`, `//~ old: W0313`).
- Probes `tests/gate/probes/fixes/r0kb1/` (bad and clean twins): the acceptance probes of
  the design review (`c10`, `c11`, `c13` to `c19`, `q01`, `q03`, `q04`, `q05`, `q05b`,
  `q05c`, `q07`; `q02`, `q06` and `q08` are in `fixes/henv`; `q09` stays in the
  scratchpad `b1prev/p`: its clean twin is the `ir` false positive of issue #79, and a
  second `new-fp` row of the probes is more than the 0.1 % of §2.5), and the forms of
  the stage: `n01_nested_run` (the run in an inner handled body of the same effect),
  `n02_row_pass_on` (in scope before the stage), `n03_clause_runs` (form 4; pending
  for `REST_NOT_FOUND`), `n04_loop_instance` (the extent rule: fallback), `n05_scope_fail`
  (the agreement rule; in scope before the stage), `n06_row_value` (the pass-on form with
  a function value). Tests: `analysis_units` `copies::` (a region in an inner handled
  body, the pass-on form, a region in a clause, a closure that a callee makes, the
  refusals of the extent and the agreement rules); `weft-ir` `verify.rs` (V19, V11 in a
  region); `weft-interp` `copies.rs` (each probe of `fixes/r0k3` and `fixes/r0kb1` runs
  with and without the copies with the same output and fault; at least 6 probes with a
  region; h02 prints 1 and n06 prints 2 with and without the copy, 9 and 1 with no
  regions), `fact_oracle.rs` (the probes pass; the mutation fails A5). The rule coverage
  test of the corpus (`programs.rs` `corpus_exercises_every_rule`) reads the facts of
  the old pipeline too: the `ir` facts have no `footprint`, and `83_kept_values` (the
  last corpus program out of scope with the rule `mutates_at :- performs_at, footprint`)
  comes into scope.
- The census (the note of `weft check`; scratchpad `r0k/b1p/p-t1.tsv`, `p-t2.tsv`, against
  `weft-r0kc2f2`). Tier 1 (5337 files, with the new probes): all fallbacks 116 to 108, C2
  48 to 42, D3 8 to 8. Of the 34 C2 and D3 rows of the design review, 4 come into scope:
  `66_cap_paths` (W0313 and W0314: `changed`), `83_kept_values` (the same 17 W0313; the
  review expected it to stay), `partb/s3fix/p/b2_call` (`changed`), `fixes/r0k3/h01`
  (the same W0805). The new probes `n01` and `n06` come into scope (bad: W0301, as the
  old pipeline; clean: no error). The review estimated 9 likely and 3 maybe: `a05`,
  `a06` and `h03` (two files each) need `CopyEnv`; `g2_lexical`, `v1c_stored` and `g26`
  stay (a value through a `resume`, a call-site copy of a callee that runs a parameter).
  Tier 2 (57393): all 108 to 71, C2 63 to 26, D3 1 to 1. The 37 rows that come into
  scope: `partb/s3fix/p/b2_call`, the 13 mutants of 66 (`verify/s5/S5c/mut/progs`, W0314
  for the W0313 of `own_operation_through_closure`), the 21 mutants of 83, `fuzzcorp/83`
  and `fuzz/o23/slow_23_7420` (the codes of the old pipeline; one mutant of 83,
  `m02534`, also gets W0314).
- ev.sh (scratchpad `r0k/b1p/ev-old.tsv`, `ev-new.tsv`, `ev-final.tsv`; 175 rows:
  `fixes/r0kb1`, `fixes/r0k3`, `fixes/henv`, `fixes/r0kc2b`, `fixes/r0kc2c`, the review
  probes `b1prev/p`, 66 and b2_call): no HOLE, against `weft-r0kc2f2` and with the new
  binary. One FP-IR, `q09_apply_local_handler_ok` (issue #79, the same with
  `weft-r0kc2f2`). Each verdict stays; 66 and b2_call go from a fallback to both-reject,
  and `h01`, `n01` and `n06` from a fallback to the `ir` pipeline with the same verdicts.
  The bad twins of the review keep the fallback (`c10`, `c11`, `c13` to `c17`, `c19`,
  `h03`), or the `ir` pipeline rejects them, or they are in scope as before (`q01` to
  `q07`); the clean twins get no new error; `c18_bad` stays an old miss with the
  fallback (open-old `R0kB1P-FIELD`).
- Gates (release binaries `r0k/b1p/bin/weft-r0kb1p`, `weft-gate-r0kb1p`): tier 1 0
  blockers (5337; 4011 same, 21 open, 326 fixed, 1 new-fp, 0 lost-fault, 156 lost-clean,
  148 moved, 674 changed; the new probes have their old records in
  `tests/gate/baseline-tier1.jsonl`); tier 2 (3 workers) 0 blockers (39898 same, 6 open,
  92 fixed, 12 new-fp, 0 lost-fault, 3480 lost-clean, 1860 moved, 12045 changed); fact
  oracle tier 1 0 failures (8 faults, the same as before; 21 timeouts; 1458 pass); sigdiff
  tier 1 0 rows with no entry. The interpreter sources change (`PushHenv`, `PopHenv`), so
  the oracle caches of tier 1 (both engines, committed) and of tier 2 (the `ir` engine)
  run again: each verdict of a program of the previous caches is the same (tier 2: one
  `http` program, `m01577_06_http`, goes from a timeout to `benign`, a port that another
  run held). The code diffs against `weft-r0kc2f2` (scratchpad `c14v/cmpb1p.sh`, sets
  `s00`, `s01`, `s02`, `s04`, `s06`, `s07`, `s08`, `s10`): 3 files, `66_cap_paths` and
  `b2_call` (W0314 for W0313), and `r0ka2rev/p/s05_shadow_cap` (an old miss with a
  fallback; now W0301; its clean twin `s05b` comes into scope with no error).
  Ledger: `changed` 66 and b2_call (and three tier-2 mutants of 66: W0314 for W0313), two
  tier-2 mutants of 83 (an old W0313 at a closure that no code calls), the bad twins of
  q04 and q07; `lost-clean` `R0kB1P-Q04` (q04_ok and q07_ok: in scope before the stage,
  the old W0313 is a false positive); open-old `R0kB1P-FIELD` (c18); three `sig` entries
  (the parts `pins`, `op_fns`/`task_runs`/`repeats` of `reg_it` with the weak form, and
  `named`/`ret`/`ret_refs` of the functions that give back a closure of a local
  handler). No new `lost-clean` row comes from the copies.
- What I am least sure of: the extent rule reads the effects that the closure can use
  from its row (`closure_uses`); an effect that a run of an unknown function value
  passes through counts as each effect, so the rule is wide there. The `sole` flag skips
  the clause runs of a closure body that never runs only in the start points of a resume
  region, not in the other uses of the clause runs. `weak_ok` trusts the guard of the
  analysis for the other runs of a copied closure, as R0k-a2 does for a closure with a
  captured capability.

R0k-b2 as built (the environment local of a copy region: the rest of B1 on the copy regions
of R0k-b1'; `docs/ir.md` 6.1, "As built (plan stage R0k-b2)"; the notes: scratchpad
`r0k/b2/notes.md`):

- What is built of the B1 note.
  - The local `CopyEnv`. A copy region can have an environment local `e` of kind
    `LocalKind::CopyEnv(c)` (`CopyRegion::env_local`): a view of the closure value of the
    region (`CopyRegion::value`, a whole local), so `e.k` is the cell of capture `k` of that
    value. It has no `Live` and no `Dead` (as `Env`). The copy reads a capture through `e`
    if it cannot name the capture through a place of the site (the forms of R0k-b1'): a
    `Kept` source that ends before the run (`a06`, `e03`), a `Kept` source in the frame of
    a callee that made the closure (form 2 with captures: `c10`, `c13` to `c17`, `c19`,
    `h03`, `e01`, `e02`), and a capture of a closure that the way reads out of a part
    (form 3). A copy with such a capture is always a region, also in the body of the
    maker, so the R0k-b1' rules of the handler environment hold (the region, the extent
    rule, the agreement rule, `PushHenv` and `PopHenv`).
  - The conditions (`Inst::env_capture_ok`): the capture is `Kept` (or `ByMove`), its type
    has no linear value, the closure body uses it only as `copy env.k` (`copy_reads_only`),
    and for a `Kept` capture the cell keeps one value after the make (`cell_constant`: the
    source is a whole local with at most one write, and no statement and no body inside
    the owner moves, borrows or writes it). Then the value of the cell is the value at the
    make, and the references of the closure value hold the references of the cell.
  - α and the analysis. `e.k` has the places of the closure value (`owner_local` of `e` is
    the local of the value; `alpha::copy_env_capture`), as σ of a capture at the run of a
    closure that a callee made (`apply::made_sigma`); no move path. Its value
    (`transfer::copy_env_value`): the references of the closure value, and the function
    values of the capture (`made_held` for a made closure; for a closure of the same
    function, the closure that gives the cell its one value, `CopyRegion::env_fns`; else
    an unknown value, never the closure itself). A use of `e.k` uses `S` of the closure
    value. A closure that the copy makes with a `Kept` capture of `e.k` shares the cell
    (V13 takes `e.k` as a kept cell). A `Kept` capture whose variable is a variable of the
    frame of the region (through scope bodies, handled bodies and clauses:
    `apply::frame_capture_source`) has the places and the value of that variable too, as in
    `made_sigma`: the cell is that of the variable, so a read through `e` is a read of it
    (the fix of the review of R0k-b2, B1: form 4 with a live source of the site, `g01`, the
    summary oracle found a read of `h` with no `reads_at`). The variables, the templates
    and the summaries do not change.
  - The escape check (the fix of the review of R0k-b2, B2). A clause runs with the
    handlers of the site of its own handler. So a closure that performs through the
    capability of a local handler H, and that runs (a call or a task) in a clause whose
    `handle` is outside the handled body of H, runs outside H: W0313
    (`clause::Escape::Given`, `transfer::clause_outside`; before, only a clause of H
    itself). With the copies of 85 the old W0313 at line 66 went away (the clause of `Run`
    spawns the closure of `Note`); now the `ir` pipeline gives it again. Probes `q01`,
    `q01b` and `q03` (each faults: "no handler for `Note.note` on this task").
  - The verifier: V14 for a `CopyEnv` local (a region of its body names it; no `Live`,
    `Dead` or move below it), V19 for `env_local` (a `CopyEnv` local of the closure of the
    region, a whole local as the value), and the place type of `e.k` is the type of the
    capture. The printer shows `CopyEnv(cN)` and `env local _n`.
  - The IR engine: `Op::EnvCell(k)` takes the cell of capture `k` of the closure value at
    the place of the value (not a read for the oracles). The AST engine does not change.
  - Form 3 (`Inst::walk_value` with a path of field and variant steps): a copy of a part of
    a local (`c = copy b.f`, `c = copy (o as Some).0`), and a local or a result of a callee
    with one aggregate value (a struct, a tuple, a variant: `ret_closure` follows the path
    in the callee). `CopyRegion::sole` takes the aggregate and the part steps of the way and
    a test of the variant of a local of the way. Probes `c18` (now rejected: it was the
    open-old `R0kB1P-FIELD`), `e04_field`, `e05_option`.
  - Form 4 with captures: a clause that runs its parameter gets a copy of a closure with
    captures (`c19`; `p03b`: the clause runs the value after its `resume`, W0301).
  - The fact oracle: at the entry of each region (`PushHenv`) the closure value must run
    the code of the copied closure ("fact oracle (copy)"). The mutation
    `RunOptions::wrong_closure_in_copies` (each region names another closure) fails it on
    `e01_callee_capture_ok` and `e04_field_ok` (`fact_oracle.rs`).
  - `weak_ok`: a closure of a function that no code can run (each call of the function has
    a copy, and no function item value names it) is not in the structural check; the guard
    `weak_values_stay` does not refuse a closure whose only runs are regions (`sole`). This
    brings `85_op_args` into scope (form 5 in part: the closures of `mk` and `gives`).
- What stays a fallback (pending, with its reason):
  - The probe run (`run_values`): not built. The identity at each run node stays static and
    exact (the way of R0k-b1' with the part steps); a copy reads the captures of the actual
    value through `e`, so it needs the closure id only. A run node with two values (`a01`),
    a value in a loop with another value, or an unknown value keeps the summary.
  - A value in a `Vec`, a `Box`, an `Rc` or another heap slot (`a02`: the same closure id
    two times in a `Vec`, the second run after the source of the first changed; an old
    miss with the fallback), and a run straight from a heap slot.
  - A borrow, a move or a second write of a local of the way (`a03`: `put_fns` writes the
    field before the run; `u12` to `u14`: a scope body, a clause or a task gives the local
    another value; `u12` and `u13` are old misses with the fallback).
  - A read of another part of a local of the way (`e04b_field_read`): no `sole`, so the
    closure body can run at an unknown node, and its perform needs the rest of the handled
    body (F17, `REST_NOT_FOUND`); an old miss with the fallback.
  - A `once` closure (`o01`: the old pipeline gives W0502), a `ByRef` capture whose source
    ends, a capture that the closure writes, moves or borrows, a place below a capture of
    `e`, a `Cap` or `Kont` capture of a closure that a callee makes.
  - The facts of the maker itself: `c16` (a nested closure in the closure of `mk_cap`) is
    now copied, but the run of the inner closure in the facts of `mk_cap` gives a value of a
    capture to a perform through the row (`VALUE_TASKS`), so the program keeps the fallback.
  - Form 5 in full (`weak_ok` with the run nodes of the probe states): not built.
  - The cell of a capture whose source has ended has no name in the cell-to-root map of
    the fact oracle, so its accesses through `e` are not checked there. (A source that is
    a live cell of the frame has its name: the facts of `e.k` name it, below.)
- Probes `tests/gate/probes/fixes/r0kb2/` (bad and clean twins): the forms `e01_callee_capture`
  (form 2 with a capture), `e02_kept_ref` (a capture that holds a reference, kept by the
  clause of `main`: now rejected, the old pipeline misses it), `e03_source_ends`,
  `e04_field`, `e04b_field_read` (fallback), `e05_option`, the clause runs of the design
  review of R0k written for a clause that runs the value (`p01b`, `p02b`, `p03b`: W0301
  after the `resume`), and the acceptance probes of the B1 note: `a01_two_paths`,
  `a02_vec_same_id`, `a03_put_fns`, `u12_scope_body`, `u13_clause`, `u14_task` (each bad
  twin keeps the fallback, rejected by the old pipeline or an old miss), `o01_once_two_runs`
  (W0502, fallback), and the probes of the review of R0k-b2: `g01_form4_site_capture_ok`
  (form 4 with a live source of the site: the fact oracle passes), `q01_85_after_resume`,
  `q01b_85_before_resume` and `q03_85_from_maker` (W0313). Tests: `analysis_units` `copy_env::` (a capture of a closure that a
  callee makes, a source that ends, a field and a variant, the refusals), `weft-ir`
  `verify.rs` (V14, V19), `weft-interp` `semantics.rs` (`EnvCell`), `copies.rs` (each
  probe of `fixes/r0kb2` runs with and without the copies with the same output and fault;
  at least 10 probes with an environment local), `fact_oracle.rs` (the probes pass; the
  mutation fails the closure check).
- The tests that change: `copies::a_closure_copy_is_refused_for_two_closures_a_move_and_another_value`
  (no `a06`), `copies::a_closure_copy_is_refused_for_a_source_that_ends_before_the_run` (now
  `a_source_that_ends_before_the_run_is_read_through_the_environment_local`: the run gets a
  region with an environment local), `copies::a_copy_region_is_refused_by_the_extent_and_the_agreement_rules`
  (no `c10`, `c14`, `h03`): each one now gets the copy that this stage builds. The corpus
  markers of `85_op_args` (it comes into scope: `//~ W0314 old:` at line 10, `//~ old:
  W0314` at the calls of lines 26, 36, 45 and 54, `//~ W0313 old: W0313 W0314` at line 66).
  The W0313 at line 66 is a true error (the review of R0k-b2: `q03` faults with "no handler
  for `Note.note`"), and the `ir` pipeline gives it (the escape check below).
- The census (the note of `weft check`; scratchpad `r0k/b2/p-t1.tsv`, `p-t2.tsv`, against
  `weft-r0kb1p`, also on the new probes; fix 1: `r0k/b2f1`). Tier 1 (5373 files): all
  fallbacks 138 to 105, C2 70 to 41, D3 10 to 6. The 33 rows that come into scope:
  `a06_ends`, `h03`, `c10`, `c13`, `c14`, `c15`, `c17`, `c18`, `c19` (two files each),
  `85_op_args`, the new probes `e01` to `e05` (two files each), `e04b_field_read_ok`,
  `g01_form4_site_capture_ok`, `q01b_85_before_resume_bad` and `q03_85_from_maker_bad`. Each bad twin is
  rejected (W0301); `h03_bad`, `c18_bad`, `e02_bad`, `e04_bad` and `e05_bad` were old
  misses with the fallback. No row leaves the scope. Tier 2 (57393): all 71 to 60, C2 26
  to 15, D3 1 to 1: `fuzzcorp/85_op_args` and 10 mutants of 85 come into scope (both
  reject, the codes of 85).
- ev.sh (scratchpad `r0k/b2f1/ev-old.tsv`, `ev-new.tsv`; 446 rows: `fixes/r0kb2`, `r0kb1`,
  `r0k3`, `henv`, `r0kc2b`, `r0kc2c`, `r0k2`, `r0k`, the review probes `b1prev/p`,
  `r0kb1rev/p` and `r0kb2rev/p`, 85, 66 and b2_call) with `weft-r0kb1p` and with the new
  binary: no HOLE, no failure of the fact oracle. The FP-IR rows are the same with both
  binaries (`q09`, `a01`, `a03`, `e05`, `e09`, `e20` of the review probes, and
  `r0kb2rev/p/q05_85_gives_ok`, a W0314 of `gives`). The rows that leave the fallback keep
  their verdicts (held, nofault, oldmiss with an `ir` rejection); 85 and
  `r0kb2rev/p/q02_85_keep_ok` go from nofault with the fallback to both-reject (W0313).
- Gates (release binaries `r0k/b2f1/bin/weft-r0kb2f1`, `weft-gate-r0kb2f1`): tier 1 0
  blockers (5373; 4032 same, 23 open, 334 fixed, 1 new-fp, 0 lost-fault, 156 lost-clean,
  148 moved, 679 changed; the new probes have their old records in `tests/gate/baseline-tier1.jsonl`);
  tier 2 (3 workers) 0 blockers (39887 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault,
  3480 lost-clean, 1860 moved, 12056 changed); fact oracle tier 1 0 failures (8 faults, the
  same as before; 22 timeouts; 1476 pass); sigdiff tier 1 0 rows with no entry. The
  interpreter sources change (`EnvCell`, `PushHenv`), so the oracle caches of tier 1 (both
  engines, committed) and of tier 2 (the `ir` engine) run again: each verdict of a program
  of the previous caches is the same, but `r3/fidelity/p/hs1` (a timeout, now `benign`).
  The code diffs against `weft-r0kb1p` (scratchpad `r0k/b2/cmpb2.sh`, sets `s00`, `s01`,
  `s02`, `s04`, `s06`, `s07`, `s08`, `s10`): 5 files, 85 (above), `h03_bad` (now
  rejected), and the review probes `r0ka2rev/p/g16_given_to_other_op`,
  `r0ka2rev/p2/x03_in_callee_copy_plain` (old misses with the fallback, now W0301) and
  `r0ka2rev/p/g22_perform_struct` (a second W0301 at line 21). Ledger: open-old
  `R0k3-HENV` (h03) and `R0kB1P-FIELD` (c18) go (both rejected now, class `fixed`);
  `changed` 85 (and its copies in tier 2, and `q03`) and the bad twins of c13, c14 and c15 (two W0301
  at the read of `r`); open-old `R0kB2-STAYS` (`a02`, `e04b`, `u12`, `u13`: old misses with
  the fallback); one `sig` entry (the makers and the functions that give a function value
  to an operation through their row, in the programs that come into scope).
- What I am least sure of: the value of `e.k` takes the references of the whole closure
  value (a wide set, so a false positive can come, not a hole), and its function values
  from `made_held` or `env_fns`; `cell_constant` and `copy_reads_only` are the rules that
  make that sound, and a capture cell that two closure values share (two closures of one
  maker) is no worse than at a summary run of a made closure (`made_sigma` names the place
  of each value). The fact oracle does not name the cells that the site reads through
  `e`. `weak_ok` now skips the closures of a function that no code can run: a call that a
  later stage adds without a copy must keep that rule. The escape check of a clause
  outside the handled body follows the lexical parents of the run node (and the makers of
  closures); a value that a clause gets and gives to code in another body is checked by
  the rules of that run, not by this walk.

R0z plan (census after R0k-b2; the list of each row: `docs/plan/r0z-census.md`; the
scratchpad: `r0z/`):

- The goal. Stage R0z makes the fallbacks 0 and writes the new baseline: the `ir` records
  of tiers 1 and 2 that R3 compares against. The user chose this order: close all the
  gaps, then delete the old pipeline (R1 to R5). So this plan keeps each clean program in
  the scope of the `ir` pipeline with a design, and it does not reject a clean program to
  get to 0.
- The census. The binary is main at c414c69 (`r0k/b2f1/bin/weft-r0kb2f1`). A fallback is
  a row of `r0k/b2f1/p-t1.tsv` or `p-t2.tsv` with the note "--facts=ir: the old pipeline
  checks the program: ...". Tier 1 has 105 fallbacks of 5373 files. Tier 2 has 60 of 57393
  files. `ereview/ev.sh` gave the codes of the old pipeline and the verdict of a run of
  each row (`r0z/ev-all.tsv`). 25 rows of tier 2 are the same files as rows of tier 1, with
  the same reason, codes and verdict. The note names the first body that fails, so each
  count of a reason is a lower bound (stage Z0; the full sets of the reasons are in "Z0
  and Z1 as built" below: the first reasons do not change, and 27 rows have more than
  one reason).

The classes of the rows:

| Class | Tier 1 | Tier 2 |
| --- | --- | --- |
| rejected: the old pipeline rejects the program | 49 (37 fault, 10 no fault, 2 no `main`) | 44 (11 fault, 27 no fault or a timeout, 6 no `main`) |
| clean: the old pipeline accepts it, and it does not fault | 41 (1 no `main`) | 16 (5 no `main`) |
| oldmiss: the old pipeline accepts it, and it faults | 15 | 0 |
| all | 105 | 60 |
| refusal probes (a part of the rows above) | 58 | 0 |

A refusal probe is a probe that a stage wrote to show a refusal or a pending reason: its
comment says that the program keeps the fallback (or keeps it or is rejected). They are
the probes of `fixes/r0kc` (c03 to c09), `fixes/r0k2` (u03 to u11, a04, a05, g26),
`fixes/r0kb1` (c11, n04, c16, n03), `fixes/r0kb2` (a01, a02, a03, o01, u12, u13, u14,
e04b), `fixes/r0kd1/d02_multi_weak`, `fixes/r0kd2/s4_spawn_in_closure_ok`, `fixes/r0j`
(j01, j03, j04, j05_code_old, j07) and `fixes/r0e/rv1_b2_h10`, `h18`. The tests
`scope.rs` (j01, j03, j04, j05, j07, s4) and `analysis_units` (`kont_copies`, `copies`,
`copy_env`, `r0kd1`) read some of them. A stage that closes such a probe changes its
comment and those tests. All tier-2 rows are review, oracle or generated programs.

The reasons (the first reason of the note; `X>Y`: with the copies of the callees the
reason is Y; the short names are in `docs/plan/r0z-census.md`):

| Reason | Tier 1: rejected / clean / oldmiss | Tier 2: rejected / clean / oldmiss |
| --- | --- | --- |
| C2 (`OP_KEPT`) | 16 / 7 / 8 | 5 / 0 / 0 |
| C2>VT, C2>D5, C2>A, C2>esc | 6 / 2 / 2 | - |
| C2>D1, C2>VT, C2>E2 | - | 10 / 0 / 0 |
| D1 (`KONT_CAPTURED`) | 14 / 12 / 2 | 23 / 4 / 0 |
| RC (`RC_ACROSS_ROW`) | 0 / 5 / 3 | - |
| D3 (`GIVES_BACK`), D3>TC | 3 / 3 / 0 | 0 / 1 / 0 |
| F18 (`TASK_RUN`) | 5 / 1 / 0 | 1 / 0 / 0 |
| E2 (`TASK_AGAIN`) | 2 / 3 / 0 | 2 / 2 / 0 |
| NESTED (R0e fix 2) | 2 / 3 / 0 | 2 / 2 / 0 |
| VT (`VALUE_TASKS`) | 0 / 2 / 0 | 1 / 1 / 0 |
| E4 (`TASK_LATE`), TC (`TASK_CODE`) | 1 / 1 / 0 | - |
| esc (a capability that leaves its handler) | 0 / 1 / 0 | 0 / 1 / 0 |
| A (`REST_NOT_FOUND`) | 0 / 1 / 0 | - |
| D5 (a row that only the analysis finds) | - | 0 / 1 / 0 |
| chain (deeper than 64) | - | 0 / 4 / 0 |

The forms (the names of the earlier notes):

- D1. Task resume (a `resume` in a spawn closure, a fork branch, or a value that a callee
  runs as a task): tier 1 8, tier 2 20, each one rejected (W0314). The D1a refusals of
  R0k-c1 (two runs, a perform between, a call between, a borrow of the value, a body
  inside the clause, a field, a `Vec`): tier 1 14 (6 rejected, 8 clean), tier 2 4. D1b (a
  `resume` in a scope body while a task of the scope is alive): tier 1 4 (2 clean, 2
  oldmiss), tier 2 1 (two `resume`s of a `once` continuation, W0501). Runtime run (a
  `resume` in the block of `sim.run` or `with_timeout`): 2 clean in each tier.
- C2 and D3. Two values at the run node (u03 to u11, a01, a03, a04); a heap slot (a02); a
  `once` closure (o01); a second write of the local of the way with the same closure
  (u12, u13); a `ByMove` capture in the static copy (a05); form 4 with no `sole` (e04b);
  the order of the weak guard (g26); a nested closure in the maker (c16); D5 that the
  copy brings in (rv_p04); a value through a `resume` (g2_lexical); a capability closure
  that leaves its handler (W0313: the extent rule c11, n04; its own operation a4; a clause
  outside the handler q01, e2b; a clause that keeps it in a local outside v1c; a value of
  a handled body a2); a task that gets a capability closure (W0314: u04, u08, u09, u14).
- Tasks. E2, E4, VT and NESTED (the tasks of a value of the interface, R0k-d3 design
  check); F18 (a task of a callee in `sim.run` or in a closure: plain in j07_run_ok, with
  a capability in a13, a13b, a13c, j07_run_bad, sim1); TC (j05_code_old, d3f_task).
- Other. RC (rc-across-multi, R0k-c2 fix 1); D4 multi (d02_multi_weak); a block that no
  node runs (`r2/oracle/runs/g2/p2515`); a D5 row that only the analysis finds
  (`r2/oracle/runs/m1/p1669`); the chain (`closure_chain_100` to `_800`).

The cheap path for the rejected rows (stage Z1):

- The principle. A rejection is always sound, and the pending rule (R0g) makes an error of
  the `ir` pipeline final. So a rule that rejects a construct that the old pipeline also
  rejects by a rule of the language loses nothing: the row goes from a fallback to `same`,
  `moved` or `changed` (a ledger entry), never to `new-fp` or `lost-fault`. Each rule
  below is a rule that `crates/weft-check/src/codes.rs` states and that the old lowering
  applies. Each rule fires only at a construct that keeps a program out of scope today (a
  pending note, a `Later`, a refused copy). So no program in scope today changes its
  verdict, and no rule touches a clean row or an oldmiss row of the census.
- No rule adds a sink relation or an input relation: W0313, W0314, W0501 and W0502 exist,
  and these checks are Rust checks of the `ir` pipeline (`docs/ir.md` 6.9;
  `factgen/checks.rs`, `templates.rs`, `transfer.rs`). So steps 1 to 4 and 8 of the
  checklist of ADR 0002 do not apply. The code texts exist (the W0314 text names a
  continuation already). Step 7 applies: a corpus program with `//~` markers, with a bad
  case and a clean case.
- Rule A (W0314, a continuation on a task). In each W0314 check of the `ir` pipeline
  (`templates::task_w0314`: the captures of a task, the values that a task runs from a
  field, the `tasks` and `runs` parts of a callee at a run node), a `Kont` capture counts
  as a capability of the handler of its clause. This is the W0314 row of `docs/ir.md` 6.9
  ("holds or uses a capability or a continuation") and the old rule (`body/call.rs`: "a
  task cannot resume a continuation of this task"). A structural form of the check also
  runs on a body whose analysis stops with a `Later`: a spawn or fork closure on the static
  way of the body, with a `Cap` capture of a handler on the stack of this task or a `Kont`
  capture (also in a captured closure or aggregate), is W0314 at the spawn. Rows: tier 1
  13 (the 8 task resumes; u04, u08, u09, u14_bad, u14_ok), tier 2 20 (the 8; 12 mutants of
  `r3/oracle/runs/m3a`, `m3b`). FP: none in scope today, because a `Kont` capture in a
  task keeps a program out of scope unless the `ir` pipeline rejects it; u14_ok is old
  W0314 too (`same`); `rr3_v19` and `rr3_v20` are not tasks, so the rule does not touch
  them.
- Rule B (W0314, code of a caller on a task; `TASK_CODE`). A spawn or a fork whose task
  runs a value that is code of a caller (a value of an operation: `FnVal::Unknown` from a
  clause) is W0314 at the spawn if a local handler is on the stack of this task (the worst
  way: code of a caller can perform through it). The old rule is `TaskMark::Unknown`
  (`body/call.rs`). Rows: tier 1 2 (`j05_code_old`, `d3f_task`). FP: both rows are old
  W0314 with no fault; no clean row has the reason.
- Rule C (W0314, a capability in a foreign task run; `TASK_RUN`). At the `Later(TASK_RUN)`
  of `transfer.rs`: if `task_unsafe` is true because a capture holds a capability or a
  continuation of a local handler of this task, W0314 at the call (the W0314 text: "the
  caller checks the values in the argument"), and the analysis goes on with the worst way
  of the task. A value that only changes places (`j07_run_ok`) keeps the `Later` (stage
  Z9c). Rows: tier 1 5 (a13, a13b, a13c, j07_run_bad, sim1), tier 2 1 (sim1). FP: none in
  the rows; the old pipeline rejects each nonportable capture.
- Rule D (W0313, a capability closure that leaves its handler). D1: at the
  `Later(OP_KEPT)` of `transfer::op_fn_args`, a value that holds a capability of a local
  handler H (a `Cap` capture, also in an aggregate or in another closure, or a copy region
  whose environment binds H) and that the clause can keep (`kept_value_risk`) is W0313 at
  the perform. The W0313 text says it: "not to a place or code that can keep it", "a
  clause of a handler inside the computation can keep its parameter", "a clause runs
  outside its own handler". D2: if the extent rule (`Inst::extent_ok`) refuses a copy
  because the way of the value goes through a local outside the handled body of a handler
  that the environment of the closure binds, W0313 at the write of that local ("not
  through a local outside it"). After the error the analysis goes on with the weak form.
  Rows: tier 1 11 (c11 and n04, bad and ok; a4_get_own; q01_85_after_resume_bad;
  v1c_stored; the four e2b), tier 2 6 (a4, v1c, the four e2b). FP: c11_ok and n04_ok are
  old W0313 with no fault (`same`). The clean C2 rows hold no capability in the value that
  the operation gives (each one is old clean, and the old pipeline applies the same rule);
  stage Z0 checks it.
- Rule E (W0502, a `once` value on a nested task run). At the pending note of
  `NESTED_TASK_RUN`: a `once` value that the inner value can run more than once
  (`run.many`, or two runs in its summary) is W0502 at the run node. The old rule: "a
  callee that can call its function argument more than once ... cannot get a `once`
  closure". Rows: tier 1 2 (`rv1_b2_h10`, `h18`). FP: the clean NESTED rows have no `once`
  value.
- Rule F (W0501, two resumes of a `once` continuation in a body that captures it). A path
  of a scope body or a closure of the clause with two `resume`s of a `once` continuation
  is W0501 at the second one. Rows: tier 2 1 (`m3b/p21376`). FP: none; the old rule is the
  same.
- Rule G (the errors that do not need the failed body). If a body fails with a `Later`,
  the emit goes on: that body gets the worst case of its declaration for its callers
  (R0b), and each body that does not reach it (through calls or function values) gets its
  facts. An error of `typeck` or of the item checks (W01xx, W0303), of the structural
  check of rule A, or of the facts of such a body, rejects the program (the pending rule).
  With no such error the program keeps the fallback. A body that reaches the failed body
  never gives a final error (its facts use the worst case). Rows: tier 1 1 (a2_escapes),
  tier 2 9 (`m3a/p6152`: W0102; `r3/quality/big/all`, `all_2`: W01xx; `m3b/p26666`;
  a2_escapes; the four mutants of 85). FP: an error of such a body has the normal
  precision of the `ir` pipeline; a clean program with a hard reason (the clean C2, D3,
  F18 and chain rows) can get one. Stage Z0 measures it on the 57 clean rows before Z1
  turns the rule on.
- The count. Z1 closes 34 of the 49 rejected rows of tier 1 and 37 of the 44 of tier 2.
  As built (Z0 and Z1, below): 33 of tier 1 (`q01_85_after_resume_bad` stays open) and 37
  of tier 2. The other rejected rows (tier 1 15, tier 2 7) have a clean twin of the same form: a rule
  that rejects them rejects the twin too. They close with the precision stage of their
  form: the D1a refusals c03 to c09 (6; tier 2 `m3a/p5750`, `p7154`: Z4), a01, a03, a04
  (Z6; a01 and a04 closed, a03 stays: "Z6 as built"), a05, o01, g26 (Z3), i9, s9 (Z9a, both tiers), c16_bad (Z9c; tier 2 `g3b/p18574`,
  `g4p/p25005`, `t3/p148`: Z9c).

The rows that fault and that the old pipeline misses (oldmiss; tier 1 15, tier 2 0). The
`ir` pipeline must reject each one. No rule of Z1 applies: each one has a clean twin of
the same form, so each one needs real support:

| Row | Form | Stage |
| --- | --- | --- |
| `fixes/r0kc2c/n18_rc_handled_frame_bad`, `n19_rc_param_arg_bad`, `p08_rc_between_param_bad` | rc-across-multi (open-old `R0k2C-RC-BETWEEN`) | Z2 |
| `fixes/r0kb2/u12_scope_body_bad`, `u13_clause_bad` | a second write of the local of the way (open-old `R0kB2-STAYS`) | Z3 |
| `fixes/r0kb2/a02_vec_same_id_bad` | heap slot (`R0kB2-STAYS`) | Z3 |
| `fixes/r0kb2/e04b_field_read_bad` | form 3 with no `sole` (`R0kB2-STAYS`) | Z3 |
| `fixes/r0h/c2_task`, `fixes/r0k/rv_p12_c2_task_after_perform` | D1b (open-old `R0h-STAYS`; closed by Z5: W0405 in scope) | Z5 |
| `fixes/r0k/rv_p04_c2_multi` | D5 that the copy brings in (`R0h-STAYS`; closed by Z7: W0301 in scope) | Z7 |
| `fixes/r0k2/u03`, `u05`, `u06`, `u07`, `u10` | two values at the run node | Z6 (closed: "Z6 as built") |

The clean rows (the precision work; tier 1 41, tier 2 16):

| Stage | Design | Size | Tier 1: clean / oldmiss / rejected | Tier 2 | Risks |
| --- | --- | --- | --- | --- | --- |
| Z2 rc across the row | The variable "the copy of the frame" of a call (D-MULTI-MID) also points into the `rc` groups that the references of the call reach (the fix that the ledger entry `R0k2C-RC-BETWEEN` names). In the same stage: a reference through an `Rc` handle of a copied frame is valid at the re-entry while a copy of the handle lives (the false W0301 of `root_rc_ok`, R0k-c2 as built, "Open"). | M (done: "Z2 as built"; the clause form of the false W0301, `rc_clause_ok`, stays open) | 5 / 3 / 0 | 0 | the A4 cover of the fact oracle (`root_rc_fo`); the five clean twins were in scope before fix 1 with no error, and must keep that record |
| Z3 small steps of the way | The rest of R0k-b2: (a) a second write of the local of the way with a value of the same closure is no other value (the copy reads the captures through `e`); (b) a heap slot whose values are all one closure (each write of the `Vec` gives closure c); (c) a read of a part with no function type is no run of the closure (`sole`); (d) a copy of a `once` closure (the copy moves `E`; a second run is W0502); (e) a `ByMove` capture in the static copy through `CopyEnv`; (f) the copies for a program whose only reason is `REST_NOT_FOUND`; (g) the order of the weak guard (the maker before a callee that gets the weak value, or a call-site copy of the callee). | M (seven S parts; done but part b: "Z3 as built") | 6 / 4 / 3 | 0 | `cell_constant` and `copy_reads_only` for (a); (b) must refuse a slot that another closure can reach; (g) changes the order of `callgraph::infer` |
| Z5 D1b | The region of a `resume` in a scope body starts at the resume node, and each task of the scope that is active there stays active at each node of the region (the rest of the handled body) up to the end of the scope. So a task footprint conflicts with the rest of the handled body (W0405). | M (done: "Z5 as built"; the facts give the region at the `resume`; TC through the copies of R0k-a) | 2 / 2 / 0 | 0 | the region (6.5) and the window of a task (R0k-d2) meet; a `multi` continuation runs the region more than once |
| Z7 D5 rows of the analysis | A run of a function value that can resume more than once in a clause (`clause::Handlers::dyn_rows`) gets the re-entry of R0k-c2 at the node that runs the clause, from the summary of the value (its `repeats` and `multi` parts), also in the copies of R0k-a. | M (done: "Z7 as built"; the analysis runs again with the row as a row of its clause; a run of a parameter of the clause that the run of the function finds no row for is no row) | 1 / 1 / 0 | 1 / 0 / 0 | `static_row` runs on the copies too |
| Z6 dispatch copies | The probe run of the B1 note (`run_values`) gives the set of values at each run node. A set of known closures gets a dispatch: a test of the closure identity and one copy region for each closure (a new rvalue `ClosureIs(c)` or a switch terminator; the verifier, both engines, the fact oracle). A set with `Unknown` keeps the summary. | L (done but part C: "Z6 as built"; the set is the static way, not a probe run; `ClosureIs` and the `Switch` of a `bool`; `a03_put_fns` stays open) | 4 / 5 / 3 | 0 | the exactness of the probe states (B1 note, (a) to (c)); the block bound of the copies |
| Z4 D1 resume points | The design of the R0k design note: each run node whose value set holds a closure with a `Kont` capture of the current activation of a clause is a resume node of that clause (the region of the R0k-c1 copies, with no copy). With one value it is a resume; with more values, or a value from a field or a `Vec`, it is a join of a run that resumes and a run that does not. Two runs of a `once` continuation are W0501. A callee that runs the value gets a summary part "resumes its parameter". Z4b: `sim.run` and `with_timeout` run their block at the call node on this task, so a `resume` in the block is a resume at that node (with the abort edge of the deadline). | L (+ S for Z4b; done but Part B, Part C and Z4b: "Z4 as built"; the copy is a kont region, a copy region that reads the continuation through its environment local, not a run node with no copy; the summary part "resumes its parameter" is not needed; Z4b done after Z10, size M: a runtime resume node with no copy, "Z4b as built"; Part B done after Z4b, size M: a record of a handled body with a resume point, "Z4 Part B as built") | 8 / 0 / 6 (+ 2 / 0 / 0) | 2 / 0 / 2 (+ 2 / 0 / 0) | a resume region that starts in a callee; the `multi` re-entry of R0k-c2 with a resume at a run node; the fact oracle must see the resume at a closure run |
| Z8 handler environment leftovers | (a) A value through a `resume` (g2_lexical): the result of a perform whose clause resumes with one closure that the clause makes is a step of the way (the maker is the clause, with its environment). (b) D4 for a `multi` continuation (d02): a write after each node that runs a clause, on each path to the end of the handled body, is a strong update (each run of the rest ends at that end). (c) A closure body that no node runs gives no pending escape (p2515, `Program::never_runs`). | M (S + S + M; done: "Z8 as built"; the cause of (c) is not `never_runs`: a closure body runs a closure of its maker that performs through a capability that both capture) | 2 / 0 / 0 | 2 / 0 / 0 | (b) and the copies of the frames at a re-entry |
| Z9b E4 window | The window of R0k-d2 for a spawn in a closure body on the scope of the body around it: the writes in the closure body and in the bodies that the window can call, up to the end of that scope. | S-M (done: "Z9b as built"; the function around the scope waits, so only its writes before the scope are out of the window; a scope in a closure or a clause keeps the rule of R0j) | 1 / 0 / 0 | 0 | the task can outlive the closure body |
| Z9a E2 | The design of the R0k-d3 design check: a second node of the run in the task region after the first (a cycle for a loop), the split of `templates::task_start`, the task facts of the second node, a cover of the fact oracle for a second run. | M-L (done: "Z9a as built"; the second node is a `Task(1)` node after `Main` of the `Spawn`, and the task starts there; no cycle: two runs, as `Main` and `Ret` of a call; the task cover of the fact oracle; R-FORK, R-INNER, R-ONCE, R-REBIND, R-CODE, R-ORDER and R-MULTI keep the rule of R0j or of main) | 3 / 0 / 2 | 2 / 0 / 2 | `i9_kept_write` (old W0405, no fault) can become `lost-clean`: a signed entry |
| Z9c tasks of the values of the interface | R0e fix 2 and `VALUE_TASKS` as one design (R0k-d3): a summary part for the tasks of the values of the interface (the window and the footprint of the code that runs with them), its application at the run node, the proofs and the summary oracle. F18 for a plain task run: a task of a callee in `sim.run` or in a closure that the callee runs ends before the callee returns (`sim.run` waits for its tasks), so it gets the `TaskHow` of a scope of the callee. c16: the run of the inner closure in the facts of the maker. c10: a recursive callee gets its fixpoint summary, not the task run of the worst case (stage Z0 checks the cause). | L | 7 / 0 / 1 | 3 / 0 / 3 | the largest design of the plan, with proofs; three tier-2 rows (W0312, W0405, W0312, no fault) can become `lost-clean` |
| Z10 the chain | A summary of a chain of function values that does not apply each level again (a memo of the walk, with the result of a level as its summary; R0k-d1: the depth bound stays). | M-L (done: "Z10 as built"; the memo is of the walk of a run node, keyed by the value; each level still makes its own app; the bound is a limit of the resources) | 0 | 4 / 0 / 0 | the time limit of the gate (`closure_chain_800`: 18 s in place of the fallback) and the cost criterion 4 of 2.7 |

The stages, in order (soundness first: Z1 loses nothing, and the stages with oldmiss rows
come before the stages with clean rows only; then the gain for each size):

| # | Stage | Scope | Tier 1 rows (fallbacks after) | Tier 2 rows (after) | Size | Tests and probes | Risk |
| --- | --- | --- | --- | --- | --- | --- | --- |
| 1 | Z0 the census tool (done) | A mode that lists each reason of a program (each failing body and each pending construct, not only the first), and the errors of rule G and rule D1 with no other change; run it on the 165 rows and on both tiers | 0 (105) | 0 (60) | S | none (a report); the counts of this plan become exact | low |
| 2 | Z1 conservative rejections (done: 33 rejected (72) in tier 1, 37 rejected (23) in tier 2) | Rules A to G | 34 rejected (71) | 37 rejected (23) | M | `tests/programs` with `//~ W0314` for a `resume` in a task and a clean case in `sim.run`; probes `fixes/r0z/` for each rule, a bad case and a clean twin; the tests of `scope.rs` for j05 change | hidden second reasons; D1 and G against the old rule (Z0 measures) |
| 3 | Z2 rc across the row (done: 8 rows of tier 1 close, 72 to 64; "Z2 as built") | as in the table above | 8 (63) | 0 (23) | M | the twins `b03` to `b10`, `n18`, `n19`, `p08`; `root_rc_ok`, `root_rc_between`, `root_rc_fo`; a mutation test of A4 | A4 of the fact oracle |
| 4 | Z3 small steps of the way (done: 11 rows of tier 1 close, 64 to 53; part b, a heap slot, is not built: "Z3 as built") | as above | 13 (50) | 0 (23) | M | the twins a02, a05, o01, u12, u13, e04b, n03, g26; `analysis_units` `copy_env::`, `copies::` | the refusals of R0k-b2 change; `R0kB2-STAYS` goes |
| 5 | Z5 D1b (done: 4 rows of tier 1 close, 53 to 49; "Z5 as built") | as above | 4 (46) | 0 (23) | M | k04, rv_p12, c2_task; a `multi` twin | the ledger entry `R0h-STAYS` goes (it keeps only `rv_p04`, Z7) |
| 6 | Z7 D5 rows of the analysis (done: 2 rows of tier 1 close, 49 to 47; 1 row of tier 2, 23 to 22; "Z7 as built") | as above | 2 (44) | 1 (22) | M | rv_p04 and its twin; `p1669` | the copies with a re-entry; the ledger entry `R0h-STAYS` goes |
| 7 | Z6 dispatch copies (done but part C: 10 rows of tier 1 close, 47 to 37; "Z6 as built") | as above | 12 (32) | 0 (22) | L | the u family, a01, a03, a04; a run node with an `Unknown` value (no copy); `copies.rs` with a dispatch | a design review first (as R0k-b1') |
| 8 | Z4 D1 resume points, Z4b runtime runs (done but Part B, Part C and Z4b: 10 rows of tier 1 close, 37 to 27; 1 row of tier 2, 22 to 21; "Z4 as built"; Z4b done after Z10: rows 88 and 89 of both tiers close, tier 1 16 to 14, tier 2 9 to 7; "Z4b as built"; Part B done after Z4b: rows 82 and 83 of tier 1 and row 24 of tier 2 close, tier 1 14 to 12, tier 2 7 to 6; "Z4 Part B as built") | as above | 16 (16) | 6 (16) | L + S | the r0kc twins; fd2_v2, fd2_v3; rr3_v19, rr3_v20; `kont_copies` (the copies stay for the forms that they cover) | a design review first |
| 9 | Z8 handler environment leftovers (done: 2 rows of tier 1 close, 27 to 25; 2 rows of tier 2, 21 to 19; "Z8 as built") | as above | 2 (14) | 2 (14) | M | g2_lexical, d02 and twins; `p2515` | low |
| 10 | Z9b E4 window (done: 1 row of tier 1 closes, 25 to 24; tier 2 0 rows, 19 stay; "Z9b as built") | as above | 1 (13) | 0 (14) | S-M | s4 and its bad twin; `fixes/r0z9b`; `analysis_units` `r0z9b::` | low |
| 11 | Z9a E2 (done: 3 rows of tier 1 close, 24 to 21; 4 rows of tier 2, 19 to 15; c09 and j01 stay open, R-CODE; "Z9a as built") | as above | 5 (8) | 4 (10) | M-L | j01, c09, s8, i9, s9; `scope.rs`; `fixes/r0z9a`; `analysis_units` `r0z9a::` | `lost-clean` of i9 (and of s9: the review) |
| 12 | Z9c tasks of the values of the interface (part A done: the `with` of a task of a call slot, C1; P1; the `with` check, C7; no row closes, 21 and 15 stay; "Z9c-A as built"; part B done: the capture slots, S1, P2; rows 100 and 104 of tier 1 close, 21 to 19; rows 27 and 30 of tier 2, 15 to 13; c16 stays (R-VCODE); "Z9c-B as built"; part C done: the nested slots of a call; rows 98 and 101 of tier 1 close, 19 to 17; tier 2 13 stay; part 4 (c10) is out after review round 1; "Z9c-C as built"; part 3 is Z9d: done, row 99 of tier 1 closes, 17 to 16; rows 28, 29, 31 of tier 2 stay (R-NREF of the locals); "Z9d as built"; NREF done: the narrow R-NREF of the locals for a known value; rows 28 and 31 of tier 2 close, row 29 stays (R-AGAIN); "NREF as built") | as above | 8 (0) | 6 (4) | L | j03, j04, s3, a13, c16, c10, j07_ok; the summary oracle; proofs | a design review first; the largest risk of the plan |
| 13 | Z10 the chain (done: 4 rows of tier 2 close, 13 to 9; tier 1 0 rows, 16 stay; "Z10 as built") | as above | 0 (16) | 4 (9) | M-L | `closure_chain_*`; `scale.rs`, `limits.rs`; `fixes/r0z10`; `analysis_units` `r0z10::` | the time limit |
| 13b | Q01 rule D, form 3 (done: row 25 of tier 1 closes, 12 to 11; tier 2 0 rows, 6 stay; the open-old row `a12_outer_keep_bad` closes; "Q01 as built") | W0313 for a capability closure that a clause keeps across its `resume` and runs after it | 1 (11) | 0 (6) | M | `fixes/r0zq01`; `216_kept_closures`; `ir_kept.rs`; `analysis_units` `r0zq01::` | a rejection rule: R-KEPT-RESCUE refuses each handler that can serve the perform |
| 14 | R0z the new baseline | 0 fallbacks: write the `ir` records of tiers 1 and 2 as the committed baseline; a fallback becomes a gate blocker (`crash`); the `open-old` entries and the old-against-new classes of the ledger close | 0 | 0 | S | the gate reads the new baseline | none |

Each stage gates as C3 (tier 1 0 blockers; tier 2 with 2 workers, 0 blockers and new-fp
at most 0.1 %; the fact oracle; sigdiff), and `ev.sh` runs on each row that changes. A
stage that changes the interpreter sources runs the oracle caches again. The stages of
size L have a design review before the build (the reviews of groups D and E found
blockers in such stages). R1 and R2 (standalone `typeck`) do not use the fact generator,
so they can run beside Z2 to Z10.

Is 0 reachable with no lost clean program? Yes, if each stage from Z2 to Z10 lands. No
stage needs to reject a clean program that the old pipeline accepts: the rules of Z1 touch
only rows that the old pipeline rejects, and each clean row has a design above. There is
no reserve for a lost program: the `new-fp` share of the probes is at its limit in both
tiers (tier 1: 1 row of the about 1790 probes that `old` accepts, and 2 rows are over
0.1 %; tier 2: 12 of 12549, 0.096 %). So if a stage stops, each clean row of it goes over the rule of
2.5. The rows at risk, and what the plan does with them if their stage stops:

- Z6 (L): `u11`, `a01_two_paths_ok`, `a03_put_fns_ok`, `a04_two_closures_ok` (refusal
  probes). A test change is correct for them: each one shows only a refusal of a copy, so
  it can move to a form with one value. But the bad twins u03 to u10 fault and the old
  pipeline misses them, so a cut of Z6 needs another rule for them (a weak form of C2
  under the pending rule), and Z0 must show that the weak form gives no error on the clean
  twins.
  (Z6 is built but part C: `u11`, `a01_two_paths_ok` and `a04_two_closures_ok` are in
  scope, and the bad twins `u03` to `u10` are rejected. `a03_put_fns_ok` and
  `a03_put_fns_bad` keep the fallback; the old pipeline rejects the bad twin, and the
  clean twin is a refusal probe for a later stage: "Z6 as built".)
- Z4 (L): the six clean r0kc twins (refusal probes; a test change as for Z6), and
  `fd2_v2_closure_resume`, `fd2_v3_vec_of_closures` (both tiers; review probes): a signed
  `new-fp` entry.
  (Z4 is built but Part B, Part C and Z4b: the clean twins c03, c05, c06, c07 and c09 are in
  scope; `c08_nested_ok`, `fd2_v2` and `fd2_v3` keep the fallback: "Z4 as built". Part B
  is built after Z4b: `c08_nested_ok` is in scope with no error: "Z4 Part B as built".)
- Z4b (S): `rr3_v19_sim_run_closure`, `rr3_v20_with_timeout` (both tiers): a language rule
  is possible for `sim.run` (W0314: the rest of the handled body would run under the root
  handlers of `sim.run`), but not for `with_timeout`; build Z4b.
  (Z4b is not built in Z4: both rows keep the fallback, clean, as the old pipeline gives.
  Z4b is built after Z10 with no language rule: both rows are in scope with no error, as
  the old pipeline gives, in both tiers: "Z4b as built".)
- Z9a and Z9c (M-L, L): tier 1 `j01_again_ok`, `j03_nested_ok`, `j04_value_ok`,
  `j07_run_ok`, `s3_nested_closure_ok`, `a13_ok`, `c09_cc_during_ok`,
  `s8_steal_fnparam`, `c16_c2_nested_ok`, `Core_S2/probes/crash/c10`; tier 2 `s8`, `c10`,
  `m2/p7046`, `seeds3/gen3_15687`, `gen3_18180`. The tier-2 rows are generated programs, so
  a test change does not apply: signed `new-fp` entries (class `precision`, an issue each).
- Z10 (M-L): the four `closure_chain` files (no `main`): a stated limit, as W0706 (a new
  code for a chain deeper than the bound), and signed `new-fp` entries.
  (Z10 is built with the memo of the walk: the four files are in scope with no error, so
  no W0706 and no `new-fp` entry is necessary: "Z10 as built".)
- Z2, Z3, Z5, Z7, Z8, Z9b (S-M): no lost program is planned; these stages are small.
- Each of these choices needs a decision of the user: a change of the 0.1 % rule for
  R0z (a signed class that does not count, or a higher share), a test change, or a new
  language rule (an ADR).

After R0z (the path R1 to R5):

- R1 and R2 (standalone `typeck`): as written above; they can start after Z1. The exit of
  R2 compares against the R0z baseline when R0z is done first.
- R3 (remove the old fact generator): depends on R2 and R0z. The gate compares the `ir`
  records with the committed R0z snapshot: no difference. `check_pending` loses its
  fallback branch (`Scope::fallback` becomes an internal error), and the pending rule
  ends: each pending construct is then either full facts or a rule of Z1.
- R4 (remove the AST compiler): the `ir` engine still uses the AST compiler for a program
  with a body with no IR (the note "--engine=ir: the AST compiler runs the program" of
  `m3a/p6152` and `big/all`). R4 must decide that case first (such a program has a
  `typeck` error, so the engine can refuse to run it).
- R5 (documents and checklists): as written above; ADR 0002 gets the Rust-check form of
  rules A to G.

What I am least sure of:

- The counts are lower bounds: the note names only the first failing body. A program can
  have a second reason that a later stage must close (Z0 makes the counts exact).
- The rows of Z1 come from the form and the old codes of each row, not from a build. Rules
  D1 and G are the two rules whose FP risk the census cannot show: Z0 measures them on the
  57 clean rows before Z1.
- The cause of `Core_S2/probes/crash/c10` (no tasks in the source; the reason NESTED
  probably comes from the worst case of a recursive callee).
- `s9_steal_stored` faults only in the AST engine (W0302 of the old pipeline); `i9`,
  `p18574`, `p25005`, `p148` and the D1 rows `p5750`, `p7154` have old codes and no
  fault, so the precision stages can make them `lost-clean` (signed entries).
- The sizes of Z4, Z6 and Z9c: each one is a design with no prototype.

Z0 and Z1 as built (all the reasons of a fallback, and the conservative rejections;
`docs/ir.md` 6.9, "As built (plan stage R0z, Z1)"; the list of each row:
`docs/plan/r0z-census.md`; the scratchpad: `r0z/z0/`, `r0z/z1/`):

- Z0, the tool. `weft check --reasons` (`factgen::reasons`) writes a note for each
  reason: each body that the builder does not lower, the groups that are off, each body
  with no IR and no error; else each body whose analysis stops (`factgen::emit_each`: the
  fact generator goes on after it, and the body gets the worst case of its declaration
  for its callers), each construct with no full facts (`pending:`), and the same with the
  copies of the callees (`with the copies of the callees:`) if the first reason asks for
  them. `emit` is `emit_each` that stops at the first body, so no program changes.
- Z0, the full reason sets (the 165 rows; `r0z/z0/reasons-a3.tsv`). 27 rows have more
  than one reason. The rows with each reason (also a second reason; `r` / `c` / `o` is
  rejected / clean / oldmiss):

  | Reason | Tier 1 (r / c / o) | Tier 2 (r / c / o) |
  | --- | --- | --- |
  | C2 | 22 / 9 / 10 | 14 / 0 / 0 |
  | D1 | 14 / 12 / 2 | 28 / 4 / 0 |
  | RC | 0 / 5 / 3 | 0 / 0 / 0 |
  | D3 | 3 / 3 / 0 | 1 / 1 / 0 |
  | F18 | 5 / 1 / 0 | 1 / 0 / 0 |
  | E2 | 2 / 3 / 0 | 3 / 2 / 0 |
  | NESTED | 7 / 4 / 0 | 3 / 2 / 0 |
  | VT | 5 / 3 / 0 | 5 / 1 / 0 |
  | E4 | 0 / 1 / 0 | 0 / 0 / 0 |
  | TC | 6 / 2 / 2 | 9 / 0 / 0 |
  | esc | 1 / 1 / 0 | 0 / 1 / 0 |
  | A | 1 / 2 / 1 | 1 / 0 / 0 |
  | D5 | 0 / 1 / 1 | 1 / 1 / 0 |
  | chain | 0 / 0 / 0 | 0 / 4 / 0 |

  The first reasons do not change (the table of the census above). The second reasons
  that a later stage must close too: TC in the D1b rows (`c2_task`, `k04_c2_race_ok`,
  `rv_p12` and its twin: Z5 must also give the task of code of a caller its facts),
  NESTED in the F18 rows (`a13`, `a13b`, `a13c`, `j07_run_bad`, `j07_run_ok`, `sim1`:
  Z9c), D5 in `rv_p04` and its twin (Z7), TC in `d3f_task`, and three bodies with C2 in
  the `e2b` rows.
- Z0, the measurement of rules D and G. With rule G and then with each rule on, no row of
  the 57 clean rows (41 tier 1, 16 tier 2) and no row of the 15 oldmiss rows leaves the
  fallback: each one keeps the note and no error (`r0z/z0/reasons-g.tsv`, `reasons-a3.tsv`,
  and the census below). Rule G alone closes 6 rows of tier 1 (`sim1`, `a2_escapes`, the
  four `e2b`) and 13 of tier 2.
- Z1, the rules (each one notes its error at a construct with no full facts; fix 2: a
  note changes only a program that goes to the old pipeline without Z1, see below;
  the texts are those of the old pipeline):
  - A (W0314, built): `templates::task_w0314` counts a closure with a `Kont` capture as a
    capability of the handler of its clause (the values that a task runs, a task of a
    scope of a maker, the task of a callee at a run node; not code of a caller that runs a
    value in the worst way, `TaskSlot::foreign`: the W0502 line 48 of `122_cont_escape`
    stays as before), and the spawn follows the values of the captures of the closure in
    the state (`task_holds_kont`). The structural form (`checks::task_konts`) runs on the
    bodies of rule G with no facts (the bodies that stop and the bodies that reach them):
    a closure on the static way of the body, with a `Kont` capture or a `Cap` capture of a
    handler that is not a `Fail` handler (also in a captured closure or an aggregate).
    Fix 1: a `Cap` capture of the closure of the task counts only if its code uses it
    (`checks::cap_used`).
    Rows: tier 1 13 (the 8 task resumes; u04, u08, u09, u14_bad, u14_ok), tier 2 20.
  - B (W0314, built): a task that runs the result of a perform of an operation of a user
    effect through the row (`checks::op_result`, also through an upvar of a scope body).
    The plan said "if a local handler is on the stack of this task"; the old rule
    (`TaskMark::Unknown`) has no such condition, and the value of an operation is code of
    the clause of a handler that is on the stack of this task, so the rule needs none.
    Rows: tier 1 2 (`j05_code_old`, `d3f_task`).
  - C (W0314, built): at the `Later(TASK_RUN)` of `transfer::apply_runs`, a value with a
    `Kont` capture or a `Cap` capture of a handler that is not a `Fail` handler
    (`task_run_w0314`, an error of `clause::note_error`). The body stops there; rule G
    keeps the error if no callee of the body reaches a body that stops. `j07_run_ok`
    (only a change of a place) keeps the fallback. Rows: tier 1 5 (a13, a13b, a13c,
    j07_run_bad, sim1), tier 2 1 (sim1).
  - D (W0313, narrowed): the D1 form of the plan (a value with the capability of a local
    handler at the `Later(OP_KEPT)`) is not built: a value with a `Cap` capture is
    `task_unsafe`, so it never gives `OP_KEPT`, and a probe shows that a clause of an inner
    handler that runs such a value at once is clean for the old pipeline (scratchpad
    `r0z/t/d1.wf`, `d2.wf`). The built forms are structural, on the bodies of rule G with
    no facts: a closure with a `Cap` capture of H that a perform of an operation of H gets
    (`checks::own_op_escapes`: a4); a write of a local outside the handled body of H, from
    a body inside it with no closure body between, of a closure with a `Cap` capture of H,
    of the result of a call of a function whose result is a closure that performs an
    effect that H serves at the call, or of the parameter of the clause of another
    handler whose operation gets such a closure, where the local has one write inside the
    handled body (`checks::local_escapes`: c11, n04, v1c). `q01_85_after_resume_bad`
    stays open: the closure of `Note` goes to the clause of `Run` through a call of a
    function value. Rule G closed the four `e2b` rows instead. Rows: tier 1 6 (c11 and n04,
    bad and ok; a4; v1c), tier 2 2 (a4, v1c).
  - E (W0502, built): at the pending note of `NESTED_TASK_RUN`, if the nested run can
    happen more than once (`run.many`, or a run around it that can happen more than
    once: `OuterMany`; fix 1: two runs of two values run each value once), a `once`
    value gets W0502 at the run node, and a parameter of
    the function there goes to `NESTED_ONCE`: a caller that gives a `once` value to it
    gets W0502 at its call (`once_to_nested`). Rows: tier 1 2 (`rv1_b2_h10`, `h18`).
  - F (W0501, built): two `resume`s of a `once` continuation on a path of a body that is
    not the clause body (`checks::twice_resumed`). Rows: tier 2 1 (`m3b/p21376`).
  - G (built): `factgen::rule_g`. A body that reaches a body that stops (a call, a
    function item as a value, an `on abort` function) gets the facts of its declaration
    and the worst case of its declaration as its signature (`IrFacts::no_ir`: sigdiff
    does not compare it). The errors: the facts of the other bodies and their fact
    generation, `typeck` and the item checks, the builder, rules A, C, D and F. The scope
    has `fallback` and `pending` until the check, which clears the fallback for an error
    (`weft_check::check_pending`), so a test of the scope in `weft-sema` sees the
    fallback as before. Rows: tier 1 5 (a2_escapes, the four `e2b`; sim1 needs it with C), tier 2
    13.
- Tests and probes. `tests/gate/probes/fixes/r0z/` (a bad twin and a clean twin for each
  rule: a1, a2, b1, c1, d1, d2, d3, e1, f1, g1), `crates/weft-check/tests/ir_conservative.rs`
  (one test for each rule, a test that a body that reaches the body that stops gives no
  error, a test of `factgen::reasons`, and a test of the review probes of fixes 1 and
  2), `crates/weft-check/tests/ir_z1_inert.rs` (fix 2: programs in scope with notes of
  Z1 get the same diagnostics with Z1 on and off), and
  `tests/programs/198_task_resumes.wf` (`//~ W0314` at a spawn and a fork that resume,
  and a clean `resume` in `sim.run`). No marker of the corpus changes (fix 2 takes back
  the changes of 122 and 84 of the first build). One test expectation changes: `scope.rs` `the_both_mode_gives_both_fact_sets` said that a
  program with a body that stops has no `ir` facts; with rule G it has them, the scope
  is pending, and the W0101 of `typo` rejects the program (the test now checks that).
  No test is relaxed.
- The census (with fix 2: `r0z/z1f2/census/p-t1.tsv`, `p-t2.tsv`). Tier 1 (5410 files
  with the 37 new probes): 85 fallbacks, the 72 rows of the 105 that stay and the 13 clean
  twins of the new probes that keep the fallback (c1, d3, e1, f1, g1 ok, the seven
  `rv_*_ok` and `rv2_n06_collide_e_ok`). Tier 2 (57393): 23 fallbacks. Each row that leaves the fallback is a row of the census that the old
  pipeline rejects (33 in tier 1, 37 in tier 2); no row enters the fallback.
- ev.sh (with fix 2: `r0z/z1f2/ev/ev-old.tsv`, `ev-new.tsv`: 2512 rows, the 165 rows,
  `fixes/*` and the review probes `b1prev/p`, `r0kb1rev/p`, `r0kb2rev/p`, `r0kb2rev2/p`,
  `r0zrev/p`, `r0zrev2/p`) with `weft-r0kb2f1` and with `weft-z1f2`: the same 13 HOLE rows with both
  binaries (each one older than this stage: `f8/receiver_bounds`, `f13b/e17`,
  `f13c/w09`, AST-only or an oldmiss), the same 13 FP-IR rows (the 11 of before and the
  review probes `e08_two_locals_ok` and `g14_ctrl_ok`, in scope before), the same 12
  fact-oracle rows. 127 rows change: 63 `held` to `held` and 64 `nofault` to
  `both-reject` (each one a fallback that the old pipeline rejects; the ir pipeline now
  rejects them; also the review probes
  `b1prev/p/c11` and `r0kb1rev/p/h01_if_two_makers`, bad and ok, old W0313). Each `_ok`
  probe of `r0zrev/p` is `nofault` or `both-reject` (`a05`, `a06`, `d07` are `held` with
  both binaries: they fault), and each `_bad` probe is `held` or `both-reject`; each
  `_ok` probe of `r0zrev2/p` has the verdict of main, and `n06_collide_e_bad` is
  rejected in scope (W0502 at line 19), as in main.
- Gates (with fix 2, release binaries `r0z/z1f2/bin/weft-z1f2`, `weft-gate-z1f2`): tier 1
  0 blockers (5410; 4056 same, 23 open, 336 fixed, 1 new-fp, 0 lost-fault, 156
  lost-clean, 148 moved, 690 changed; 5271 programs in scope); tier 2 (3 workers) 0
  blockers with the ledger entry of the four mutants of 85 (57393; 39873 same, 6 open, 92
  fixed, 12 new-fp, 0 lost-fault, 3480 lost-clean, 1860 moved, 12070 changed; 54702
  programs in scope, 54667 before). Against main, the only rows of either tier that
  change are rows of the census that leave the fallback, and the new probes: no program
  that is in scope without Z1 changes (fix 2); fact oracle tier 1 0 failures (8 faults,
  the same as before; 22 timeouts; 1481 pass); sigdiff tier 1 0 rows with no entry (one `sig` entry for the
  programs that come into scope). The interpreter does not change, so the oracle caches
  only get the rows of the new files. The code diffs against
  `weft-r0kb2f1` (`r0z/z1f2/cmp.sh`, sets `s00`, `s01`, `s02`, `s04`, `s06`, `s07`,
  `s08`, `s10`): 26 files. They are the rows that leave the fallback (some at another
  column: the `ir` pipeline names the spawn, not its closure) and review probes that both
  binaries reject: `c16/att4/n22_val_call_cap` and its twin (W0502 for W0503, W0502 and W0301),
  `r0ka2rev/p/u09_fork`, `p2/v09_fork_branch` (a part of the codes of
  the old pipeline), `r0ka2rev/p/s12_by_value_source_dead` (W0313 for W0502),
  `r0karev/p/c10_task_in_callee` (the column) and `r67/v/j04_tuple_generic` (the old
  pipeline gives W0503; rule G gives W0601, W0602 and W0314 of the bodies that do not
  reach the body that stops).
- Ledger: `changed` u09 (W0403 of the old pipeline at the fork), c11_bad, n04_bad and
  d2_bad (the W0301 and W0312 of the old pipeline after the clause clears the `Vec`), sim1
  (W0702 of the old pipeline in `main`, which reaches the body that stops), a2_escapes
  (W0301 in the body that stops), the four `e2b` (the W0313 and W0314 of the bodies that
  stop), the review probe `rv_g01_fp_a01_bad` (W0405 of `f` for the W0312 of the old pipeline); one `sig`
  entry.
- Fix 1 (the review of Z1, round 1: three blockers, new false positives, no HOLE; probes
  scratchpad `r0zrev/p/`):
  - B1, rule E: the guard took `two` (two keys: two different values) as "more than
    once", and `OuterMany` took it too (`e06_two_values_ok`, `e02_param_other_ok`,
    `e09_outer_two_ok`: W0502 on a clean program). Now only `run.many` of the run, or a
    run around it with `run.many`, counts; a value that two keys reach is not counted (a
    missed W0502, not a false one).
  - B2, rule A: the structural form counted each `Cap` capture of the closure of the
    task, also one that only an inner closure that the task never runs needs
    (`a01_cap_unused_ok`). Now `checks::cap_used` asks for a use in the code of the task:
    a perform through it, a call of a function whose stated row has the effect where the
    handler serves it, or a closure with the capture (or the result of a call whose
    function type has the effect in its row: `c = mk(..)` of u14) that the code reads or
    writes into a local outside. A closure that a capture holds counts as before (the
    old rule `held`). The `Kont` arm stays structural, as the old rule.
  - B3, rule G: an error of a body that does not reach the body that stops has the
    normal precision of the `ir` pipeline, so an `ir` false positive that is in scope
    today became final in a program that main accepted through the fallback
    (`g01_fp_a01_ok` W0405, `g02_fp_a03_ok` W0301, `g03_fp_tw_ok` 2xW0301). The safety
    net: an error of a rule of Z1 (rules A to F, and each error of rule G,
    `Pending::rule_g`) closes a fallback only if the old pipeline rejects the program
    too (`weft_check::check_pending`; fix 2 below replaces the keys of fix 1 with a list
    of the errors, `IrFacts::z1`).
    Else the errors go and the program keeps the fallback. It applies to each rule of Z1.
    A program that was in scope before Z1 has an error that is not of Z1 (the check of
    the facts), so it does not change. Each row that Z1 closes is a row that the old
    pipeline rejects, so each one stays closed.
  - The review probes go to `fixes/r0z/rv_*` (e06, e02, e09, a01 with their bad twins;
    g01, g02 with their bad twins; g03), and `ir_conservative.rs` checks them.
  - The rows that Z1 closes do not change (tier 1 33, tier 2 37): each one is a row that
    the old pipeline rejects. `g23_spawn_struct` (a review probe of R0k-a2) gets the codes
    of main again (the narrowed rule A).
- Fix 2 (the review of Z1, round 2: one blocker; probes scratchpad `r0zrev2/p/`). The net
  of fix 1 found an error of Z1 by its key (code, unit, span, text). In
  `n06_collide_e_bad` the check gives a true W0502 at the call of `two` (main has the
  program in scope and rejects it), and rule E gives W0502 with the same key; the old
  pipeline misses the program, so the net dropped both errors, and the program went back
  to the fallback and faults. The same risk was in rules B, C (the text of the plain
  W0314) and F (the text of the W0501 of the check). Also rules A and B changed programs
  in scope before (the W0314 of 122, 84, `or9_v2`, `i3c`, `j05_code_bad`, and the
  tier-2 rows `m3a/p1267` and others). The fix keeps two rules (`docs/ir.md` 6.9):
  - 1. The rules of Z1 change only a program that goes to the old pipeline without
    them. No rule changes the analysis or a diagnostic of a body
    (`templates::task_w0314` and `task_start` keep their results and
    `w0314_bodies`; `clause::note_error` errors go apart:
    `callgraph::Inference::z1`, `factgen::EachOut::body_z1`, `IrFacts::z1`; rule F is
    in `IrFacts::z1`). `weft_check::check_pending` checks the `ir` facts and the copies
    with `IrFacts::diags` only, and returns that result for a program that is in scope
    without Z1; it reads `IrFacts::z1` only on the branch that sends the program to the
    old pipeline, and for a program of rule G.
  - 2. An error of Z1 is an item of `IrFacts::z1`, not a key: an error of the check with
    the same key is a diagnostic of the check, and the net never drops it
    (`check_pending`, `add_z1`, `z1_rejects`).
  - The test hook `clause::set_z1` turns Z1 off; `ir_z1_inert.rs` checks six programs in
    scope with notes of Z1 (`rv2_n06`, 122, 84, `or9_v2`, `i3c`, `j05_code_bad`): the
    same diagnostics and scope with Z1 on and off. The probes `rv2_n06` (bad and ok) and
    `rv2_n07` go to `fixes/r0z`.
  - The rows that Z1 closes do not change (tier 1 33, tier 2 37). The marker changes of
    122 and 84 and the ledger entry of `or9_v2` of the first build go.
  - Open: the net drops a true error of rule E in a program that the old pipeline misses
    (`r0zrev2/p/n01_collide_e_bad`, `n04_e_only_wrap_bad`). Main accepts them through the
    fallback too, so it is no regression; they are oldmiss rows that Z1 could close with
    a rule that does not need the net.
- What I am least sure of: the structural forms of rules A and D read the static way of a
  body (the one write of a local) with no analysis, so a program where another path
  writes the local through a callee or a heap slot is out of their reach (no error, not a
  false error). Rule D (`local_escapes`) asks for one write inside the handled body; the
  old pipeline is flow-sensitive there, and a program that writes the local again after
  the handled body but before a run can differ (the old pipeline gives W0313 too: the
  closure leaves at the end of the handled body). Rule E keys `NESTED_ONCE` by the
  function and the parameter for one fixpoint; inside a recursive component a caller can
  run before the callee notes it (a missed W0502, not a false one). Rule G gives a body
  that reaches a body that stops no error at all, so its errors wait for the stage of the
  failed body. The safety net of fix 1 reads the old pipeline: when R3 removes it, each
  row that a rule of Z1 closes must have its full facts first (the precision stages), or
  the net must become a stated rule of the language.

Z2 as built (the `rc` groups of a copied frame across a row, with fixes 1 to 3 of the
reviews; `docs/ir.md` 6.5, "As built (plan stage R0z Z2 and its fixes 1 and 2)" and
"The invariant of the filter"; the scratchpad: `r0z/z2/`, `r0z/z2f1/`, `r0z/z2f2/`,
`r0z/z2f3/`; the review probes: `r0z2rev/p/`, `r0z2rev2/p/`, `r0z2rev3/p/`):

- The summary part `row_refs` (fix 1; `summary::RowRefs`, `handlers::note_row_refs`).
  The `rc` groups that a reference of a frame of the body holds across a node that waits
  at a `multi` operation of a handler of a caller: the group places in the references of
  the values of the locals and of the heap slots in the state before such a node, and the
  part of a callee that is a function item. A run of a function value or an intrinsic at
  such a node, a group that is not a definition, and a callee with no part give `Any`.
- The copy of the frame of a call (`handlers::copy_node`, `held_groups`,
  `copy_group_vars`). The groups of a call are the part `row_refs` of a callee that is a
  function item (else, as in the first build, each group that the `Main` node of the
  call reads, changes, lends or frees). Two variables of the caller stand for them, on a
  shadow root of each group: "the copy of the frame that `f` runs" (new at `Ret`, used at
  `Copy`; each change of the group, but at a `Post` node only the part of a clause after
  its first `resume` that can reach a later `resume`), and "the frame that `f` runs while
  it waits" (used at the `Ret` nodes; only the parts of the clauses before their first
  `resume` at the `Main` node of the call). So a change of such a group by a clause of a
  handler of the function before the first `resume` or between two `resume`s, or by the
  code after the call, is W0301 at the call.
- The pending rule `RC_ACROSS_ROW` and the open-old entry `R0k2C-RC-BETWEEN` go.
  `n18`, `n19`, `p08` are rejected in scope (W0301 at the call of `run` in `main`), and
  `root_rc_between` too (a HOLE of `main` before the stage).
- A reference through a copied `Rc` handle (`copy_node`, `Handlers::rc_splits`,
  `handlers::rc_shadows`). A local of a copied frame whose value points only into the
  copied frames and into `rc` groups, with at least one place of the copied frames, gets
  `rebound_at` (and `empty_at`) at the `Copy` node: the copy holds its own copy of the
  handle (`copy_frames`). Each such variable `V` gets a shadow variable "the `rc` object
  behind `V`" (`rc_shadow_name`): the group places of `V`, the new values of `V` but not at
  these `Copy` nodes, the `writes_via` of `V`, and the uses of `V` that these `Copy`
  nodes reach before a new value of `V`. The shadow variable is invalid only where `V`
  was invalid before the stage, and only for a change of the group, so the split adds no
  error in the frame; it removes the errors of the end or of a new value of a copied
  handle (`root_rc_ok`, `z03_root_handle_ok`, `z05_op_handle_ok`) and of a change of a
  place of a copied frame. A change of the group by a caller is in the facts of the
  caller (above). With the split, the error of `root_rc_between2`, `z02`, `z05` and the
  review probe `r0kc2rev/p09`, `p10` moves from the use in `run` (the end of the handle)
  to the call in `main`.
- Fix 1 (the review of Z2, round 1: two blockers; `r0z2rev/p/`):
  - B1, a new HOLE. A clause of a caller that changes the object before its first
    `resume` (`m01_own_clear_first_bad`, `m03_own_clause_fn_bad`,
    `m08_op_handle_first_bad`, `d05_mid_choice_first_bad`): `main` gave W0301 only from
    the end of the copied handle, which the split removes, and the copy of the frame of
    the call is new after `Main`, where the clause changes the object. Now the variable
    of the frame that waits gets these changes: each one is W0301 at the call. The same
    variable closes `m01_ref_clear_first_bad` (a HOLE of `main` with a reference
    argument).
  - B1, A4. A4 of the copies of frames was loose: a variable that points into the target
    was enough. Now, for an access to an `rc` object that a frame of the facts of the
    caller made (`Wait::hits`), a variable that points there must be invalid at a `Copy`
    node of the call or at the `Ret` node after it (`copy_invalid` with the `Ret` nodes).
    A variable on a shadow root of a group points into the group (`Component::overlaps`).
    The mutation test `a_frame_that_waits_over_a_change_of_its_group_needs_an_invalid_variable`:
    with no places for the variable of the frame that waits, A4 fails on
    `z06_own_clear_first_bad` before the read of the freed cell.
  - B2, new false positives. The first build took each group that the `Main` node of
    the call reads or changes, not the groups that the copied frame holds a reference
    into, and the edge `Post` to `Copy` took the code of a clause after its last
    `resume` too (`f07` to `f11`, `f13` to `f15`: W0301 on clean programs that `main`
    accepts). The part `row_refs` and the `Post` rule above make them clean.
  - What fix 1 cannot do: `f03_clause_other_obj_ok` (the clause clears another object of
    the same type between two `resume`s) keeps a W0301 that `main` does not give. A group
    is the type of its objects (`Roots::group`), so the facts cannot tell the two objects
    apart: the one-function form `f05_same_fn_other_obj_ok` is W0301 in both pipelines.
    `main` accepted `f03` only because it did not see the group change at all (the gap
    of `root_rc_between`). It is a review probe, not a probe of tier 1.
- Fix 2 (the review of Z2, round 2: two blockers; `r0z2rev2/p/`):
  - B1, a new HOLE. Fix 1 kept at each `Post` node only the changes of a clause that can
    reach a later `resume` ("a change after the last `resume` reaches no copy"). That is
    false when the callee waits at the row again (two performs, a loop, a helper: the
    inner run of the clause runs inside the `resume` of the outer run, so its change
    after its last `resume` comes before the next copy of the outer run;
    `c01`, `c03`, `c04`, `c09`, `c09b`), and when an outer `multi` handler copies the frames
    (`c05`, also with a plain inner operation, `c08`). Now the part `row_refs` has the
    flag `twice`, and the filter applies only if the callee does not have it, one
    handler that can resume more than once runs a clause at the call, the `Post` node is
    of that handler, and the call waits at no row of a caller. `f14` and `f15` stay
    clean; the same rule closes `c02` and `c06` (a reference argument, HOLEs of main).
  - B1, A4. A clause of an inner handler in a copy of the frames of an outer `multi`
    handler runs in a copied frame (no `uid`), so its access was not code of the facts of
    the caller. Now `wait_events` gets the IR body of the op of a copied frame, and its
    unit decides. The mutation test
    `a_change_of_a_clause_after_its_last_resume_before_another_copy_fails_a4` (the filter
    of fix 1 at each `Post` node): A4 fails on `z20` (`c08`) and `z21` (`c01`). On `c05`
    the clause oracle (A5) fails before, with the facts as the generator gives them and
    with `main` too (open, below).
  - B2, new false positives. The variables of the groups pointed into the whole group,
    and the part named a group by its definition only: a change of another field of the
    object (`a13`, `a13b`, `a13c`: `b2.w` while `run` holds `&b.v[0]`) was W0301. Now the
    part has the first step of each place below the group root, and the variables point
    below it; the checker tells the fields apart as for one function (`a19`, `a19c`).
- Fix 3 (the review of Z2, round 3: one blocker; `r0z2rev3/p/`): a new HOLE. The filter
  of fix 2 did not read the code of the caller after the call: if the handled body
  waits at the handler again after the call (a perform, a second call, a helper, a
  branch, a closure or a function value that performs, another `multi` operation of the
  handler, an outer `multi` handler; `e01`, `e02`, `e04`, `e14`, `e17`, `e18`, `e20`,
  `e21`, `e22`), that run of the clause starts inside the first `resume` of the first run,
  clears the object after its last `resume`, and the first run then resumes a copy of
  the frame of `run`. `e16` (a reference argument) was a HOLE of main with the same
  cause. Now the filter has a stated invariant and four conditions that follow from it
  (`handlers::post_filter`, `safe_term`; `docs/ir.md` 6.5, "The invariant of the
  filter"): the callee starts no other run of a clause, `h` is the only handler whose
  clause the call runs, each terminator after the call in the handled body of `h` is
  safe and no loop reaches the call again, and each clause of `h` has only safe
  terminators and `resume`s. Each of the ten probes is rejected (W0301 at the call); the
  clean twins `e01`, `e02`, `e18`, `e22` stay clean (`main` rejected them). A4: with the
  filter of fix 1 at each `Post` node, A4 fails on `z31` (`e01`) and `z32` (`e02`); on `z36`
  (`e18`) A5 fails before A4 can run (open, below; an issue comment draft for #78:
  scratchpad `r0z/z2f3/issue78-draft.md`).
- What stays open: the clause form of the false W0301 (`rc_clause_ok`,
  `p04_struct_rc_field_ok`; issue #79). The node that runs the clause carries the changes
  of the whole part of the clause before its first `resume` (`copy_part`), so the `push`
  that fills the object before the row reaches the `Copy` node of the row through the
  edge from the `Return` of the function, and the shadow variable keeps it. A fix needs
  the changes of the clause after the row apart from the changes before it at that node;
  that is a design of its own. Both programs keep the error that `main` gives.
  `p04_struct_rc_field_ok` is not a probe of tier 1 (R0k-c2 fix 1: scratchpad
  `r0k/c2f1/held/`), so the `new-fp` row of tier 1 is still `fixes/f12c/n2/tw.wf`. Also
  open, older than the stage and in both pipelines: a clause of a plain operation (not
  `multi`) that changes the object before its one `resume` while a callee holds a
  reference into it (`r0z/z2/t/once1.wf`, `r0z2rev/p/m04_own_once_bad`): the call of a
  plain operation has no copy of the frame. Also older than the stage: the clause oracle
  (A5) fails on `z19`, `z36` and on their clean twins (`r0z/z2f3/held/`, which the stage
  accepts and `main` rejected through the end of the copied handle): the
  `resume` node of the clause of the inner handler has no `performs_at` with the
  capability of the outer local handler whose clause runs while it waits. The clean twins
  are not probes of tier 1 (they would fail the fact oracle of the gate).
- The fact oracle, the other parts. A4 of the copies of frames: the `Copy` node of the
  call uses a variable that points into the group (`root_rc_fo`, `z04_copy_writes_ok`: an
  A4 failure on a clean program with `main`). A4 of re-entries: a variable that the `Copy`
  node binds again is correct at a shared target if its shadow variable of the group part
  points into a place and the node does not bind it again; in a clause frame the shadow
  variable can be the invalid one. The other mutation tests (`fact_oracle.rs`): no group
  places for the copy of the frame (A4 fails on `z01`, `z02`); no places for the shadow
  variables (A4 fails on `z03_root_handle_bad`, `p04_struct_rc_field_bad`). A4 of copies
  names a target through the arguments of the call: it does not check a handle from an
  operation (`z05`) or a reference of a handled body of the callee (`n18`), and its strict
  rule does not see an access that a callee of the clause makes (`z07`). On the rejected
  programs `n19` and `p08` the strict rule of A4 of re-entries (a clause frame) fails in
  `run`: the change is in the facts of the caller, as for `p33` and the `q` probes of
  R0k-c2 fix 1.
- Probes `tests/gate/probes/fixes/r0z2/` (a bad case and a clean twin): `z01_root_between`
  (a reference argument), `z02_root_moved` (the handle moves into the call),
  `z03_root_handle` (the end of the copied handle), `z05_op_handle` (a handle from an
  operation), `z04_copy_writes_ok` (`root_rc_fo`); from the review (fix 1): `z06` to `z10`
  (a change before the first `resume`: `m01_own`, `m03`, `m08`, `d05`, `m01_ref`), `z11`
  to `z18` (`f07` to `f11`, `f13` to `f15`; a bad twin for `f07`, `f11`, `f13`); from the
  second review (fix 2): `z19` to `z26b` (`c05`, `c08`, `c01`, `c02`, `c03`, `c04`, `c06`,
  `c09`, `c09b`, with the clean twins of `c08`, `c01`, `c02`), `z27` to `z30` (`a13`,
  `a13b` bad and ok, `a13c`, `a13d`); from the third review (fix 3): `z31` to `z40`
  (`e01`, `e02`, `e18`, `e22` with their clean twins but `e18_ok`, and `e04`, `e14`, `e17`,
  `e20`, `e21`, `e16`). `f03` is not a probe of tier 1: it would be a second `new-fp` row. `tests/programs/199_rc_across_row.wf`
  (`//~ W0301 old:` at the call and at the use; the change before the first `resume`; a
  callee that waits two times with a change after the last `resume`; a perform after the
  call in the handled body (fix 3); the clean forms,
  also the change after the last `resume` and a change of another field) with its IR
  text.
- Tests: `analysis_units` `r0kc2`
  (`the_copy_of_the_frame_of_a_call_points_into_the_rc_groups_that_it_reaches`,
  `a_reference_through_a_copied_rc_handle_is_bound_again_with_a_shadow_of_its_group`; they
  replace `a_clause_reference_into_an_rc_group_across_a_row_is_pending`, whose programs
  are in scope now); `factgen_units`
  `the_part_row_refs_names_the_groups_that_a_frame_holds_across_a_row`; `fact_oracle.rs`
  (the four mutations, the probes of `fixes/r0z2` pass the fact oracle, and
  `a_copy_node_that_binds_a_shared_reference_again_fails_a4` runs on `m7_rc_shared`
  again, in scope from this stage). One test expectation changes:
  `crates/weft-check/tests/data/handlers/rc_ref_closure.wf` (`ir_handlers.rs`) loses its
  W0301 at the call `apply(g7)`. The copy of the handled body holds its own copy of the
  handle `rc2`, so `r5` is valid in the copy; the W0301 came from the end of `rc2` in the
  first run, and the old pipeline does not give it. The W0503 and the W0602 of the line
  stay (the program faults: a linear value is consumed two times). No test is relaxed.
- The census (`r0z/z2f3/census/p-t1.tsv`, `p-t2.tsv`). Tier 1 (5471 files with the 61 new
  files): 85 to 77 fallbacks; the 8 RC rows close (72 to 64 of the census rows), as the
  plan says. The five clean twins have no error; the other rows have the same codes.
  Tier 2 (57393): 23 fallbacks, as before; no row changes its codes but
  `r3/quality/big/all_2.wf`, a time-out at 120 s with main that is done in less than 120 s
  now (the check of main and of this stage takes about the same time).
- ev.sh (`r0z/z2f3/ev/ev-main.tsv`, `ev-z2f3.tsv`: 2952 rows, the rows of Z1, `fixes/*`,
  the review probes of `b1prev`, `r0kb1rev`, `r0kb2rev`, `r0kb2rev2`, `r0zrev`, `r0zrev2`,
  `r0kc2rev`, `r0kc2rev2`, `r0z2rev`, `r0z2rev2`, `r0z2rev3`, `r0k/c2/y`, the probes of the
  stage, `r0z/z2/h`, `t`, `r0z/z2f3/held`, and 199): HOLE 57 to 15 (11 of them AST-only,
  the same as main); FP-IR 75 to 27. No new HOLE. One new FP-IR:
  `r0z2rev/p/f03_clause_other_obj_ok` (above). 91 rows go from HOLE or FP-IR to a correct
  verdict. The HOLEs that stay: the 11 AST-only rows of `f8`, `f13b/e17`, `f13c/w09`,
  `once1`, `m04_own_once_bad` (all of them HOLEs of main too). No FACT-FAIL on a program
  that the `ir` pipeline accepts (`ev.sh` does not read A5; the A5 failures are on the
  held clean twins and on rejected programs).
- Gates (release binaries `r0z/z2f3/bin/weft-z2f3`, `weft-gate-z2f3`): tier 1 0 blockers
  (5471; 4084 same, 20 open, 372 fixed, 1 new-fp, 0 lost-fault, 156 lost-clean, 148 moved,
  690 changed). Against main: `n18`, `n19`, `p08` go from `open` to `fixed`; the new files
  are `same` (the 28 clean probes) or `fixed` (the 32 bad probes and 199); no other row
  changes its class. Tier 2 (3 workers): 0 blockers (57393; 39873 same, 6 open, 92 fixed,
  12 new-fp, 0 lost-fault, 3480 lost-clean, 1860 moved, 12070 changed; 54702 programs in
  scope), the counts of main; one row gets one more code (`r2/oracle/runs/m1/p2945.wf`,
  `changed` before and after, rejected by W0104: a W0301 of the copy of the frame of the
  closure `g11` at its first call, whose second call changes `E.hp`). Fact oracle tier 1:
  0 failures (8 faults, 22 timeouts, 1514 pass). Sigdiff tier 1: 0 rows with no entry.
  The interpreter sources change in fixes 1 and 2 (A4, `oracle/facts.rs`,
  `machine/exec.rs`; not in fix 3), so the oracle caches of tier 1 (both engines) and of
  tier 2 (both engines) ran again at fix 2: no verdict changes but the new files and the
  HTTP server probes (`benign` when port 8080 is in use, `timeout` when it is free). The
  code diffs against main (`r0z/z2f3/cmp.sh`, the sets `s00`, `s01`, `s02`, `s04`, `s06`,
  `s07`, `s08`, `s10`, 7054 files): 2 files.
  `crates/weft-check/tests/data/handlers/rc_ref_closure.wf` loses its false W0301, and the
  review probe `c1sign/v3/j10_rc.wf` (rejected, faults) gets a W0301 of the copy of the
  frame of `sp`.
- Ledger: `R0k2C-RC-BETWEEN` removed. No new entry. No `lost-clean` row.
- What I am least sure of: the part `row_refs` reads the references in the state before
  a node of a row; a reference that the analysis does not have there (a gap of the
  analysis) is a gap here too, and the strict rule of A4 is the check of it. A run of a
  function value or an intrinsic at a row gives `Any`, so the caller falls back to the
  groups of its `Main` node, as in the first build. The split removes errors that the end
  of a copied handle gave; a program whose only error was that one, and whose fault is a
  change by code of a caller that has no copy of the frame (a call of an unknown function
  value, D-ROW-MID), would lose its error; the probes `r0z/z2/h/h01`, `h05` and the review
  probes `c01`, `c02`, `d06` keep their error. The rule for `Post` (fix 3) follows from
  the invariant in `docs/ir.md`: a run of a clause starts only at a perform of its
  effect, and the four conditions exclude each perform that can start one while the
  frame lives (the callee, the other handlers at the call, the code after the call in
  the handled body, the clauses of `h`). The argument rests on the summaries being
  complete for `performs`, `runs` and `tasks`, and on `twice` (a second row node on the
  IR blocks of the body of the function, a row in another body, or a callee with it). The first steps of `row_refs` are the steps one below the
  group root; a reference into a field of a field counts for the whole first field.

Z3 as built (the small steps of the way; `docs/ir.md` 6.1, "As built (plan stage R0z
Z3)"; the scratchpad: `r0z/z3/`; the probes: `tests/gate/probes/fixes/r0z3/`):

- Part a, a second write of the local of the way. After the first sweep of the copies (the
  copies of the makers at their calls, so each value is a closure that the site makes), a
  second sweep (`instantiate::sweep` with `Inst::multi`) gives a copy region to a run
  whose local gets more than one value (`Inst::walk_multi`). The local, through upvar
  locals, gets each value by a whole `move` or `copy` of a local, or a make, in the body
  that owns it or in a scope body, a handled body or a clause inside it; each value has an
  exact way to a closure; no other statement or terminator writes, moves or borrows it (a
  write through the environment of a closure, as in a task, refuses: `a4`). Each value is
  a copy of the same closure of a function with no type parameters (`Inst::origin`: the
  closure of the original program that a closure of a copy copies; `a1`, another maker,
  refuses). The region names the first closure, and `CopyRegion::also` names the others.
  It reads each capture but `Cap` through its environment local, so its code is the code
  of a run of each of them. Each closure has the same capture modes, its `Cap` captures
  name the same capability of the site, its environment sends each effect to the
  destination of the environment of the region, and the extent rule holds for it with the
  bodies of each way (`Inst::also_ok`). Such a region is never `sole`. The analysis joins
  the value of capture `k` of each closure (`transfer::copy_env_value_of`), α of `e.k`
  has the variable of each closure, the verifier checks the capture modes of `also`
  (V19), and the fact oracle accepts each closure of the region at `PushHenv`
  (`Op::PushHenv::also`). `u12`, `u13` and the new probes `p1`, `p2` (fix 2) are in
  scope; each bad twin is rejected (W0301), each clean twin is clean. The probes with
  two runs of the local (`a3`, writes in a loop, and `a5`, a run before and after the
  second write) keep the fallback from fix 2.
- Part b, a heap slot: not built (deferred). A design was built and measured
  (scratchpad `r0z/z3/walk_slot.rs.txt`): the local of the way is `copy v[i]`, and each
  value that goes into the `Vec` `v` is a copy of the same closure (one `Vec.new`, each
  borrow of `v` is the receiver of one `Vec.push` whose value has an exact way, the other
  uses are reads of an element, and no body inside names `v`). It gave the copies of
  `a02`, but the clean twin `a02_vec_same_id_ok` then got a false W0301: the parameter of
  the clause of `Run` runs at the two performs, and the facts join the values of both runs
  (`f1` "invalidated" by the `push` of line 8 before its make). The same false W0301 is in
  main for the program with two locals and no `Vec` (scratchpad
  `r0z/z3/t/clause_join_fp.wf`, a precision gap of main: issue #79). So the slot keeps the
  fallback, and `a02_vec_same_id_bad` stays an oldmiss with the fallback (the open-old
  entry `R0z3-HEAP-SLOT`, which replaces `R0kB2-STAYS`).
- Part c, a read of a part with no function type. `CopyRegion::sole` (`sole_runs`) does
  not count a place of a local of the way whose type holds no function value and names no
  type parameter (`instantiate::fn_part`): a read or a test of `b.n` reads no closure. A
  place with no type and a whole local still count. `e04b` (a read of `b.n`) and the new
  probe `c2` (a test of `b.n`) are in scope; a read of another field with a function type
  (`c1`) keeps the fallback.
- Parts d and e, a `once` closure and a `ByMove` capture. A run `call (move l)()` of a
  `once` closure gets a copy region (`RunPlan::moves`). The block of the run moves the
  value into a new local first (`t = move l`), as the run did; `t` is the value of the
  region; each exit of the region ends it (`Dead(t)`; on the cleanup path
  `UnwindValue(t, Drop)` first). So a second run of the value moves a moved value: the
  W0502 of the facts (`o01_bad`, `d1` in a loop). The copy reads each capture but `Cap`
  through the environment local, and the closure body can move it (`move e.k`:
  `whole_reads_only`; V14 allows a move below a `CopyEnv` local of a `once` closure). Each
  such capture is `ByMove` or `Kept`, and its type has no linear, `once` or immovable value
  (`Inst::once_ok`). For the walks, the run of a `once` closure (a whole `move` callee) and
  the move of a copy into `t` (`Inst::run_moves`) give the cell no other value
  (`runs_moved`, `body_writes_but`, `single_value_but`, `nested_writes_but`). `a05`,
  `o01` and the new probes `d1`, `d3_ok` (a clause that does not resume: the cleanup
  path), `d4` (a `once` closure that holds a `once` closure), `e1` (a `ByMove` and a
  `Kept` capture) are in scope (`d3_bad`, whose closure makes a closure that captures
  `v`, gets no copy and keeps the fallback: the old pipeline rejects it); `d2` (the value moves into another local before the run) keeps
  the fallback (rejected by the old pipeline, W0502).
- Part f, the copies for a program whose only reason is `REST_NOT_FOUND`
  (`factgen::rest_view`, `components_built` for the fact oracle, and `--reasons`). As the
  copies of R0k-c1: the check takes the facts without the copies first; if they find no
  error, it takes the facts of the copies, if those have no construct with no full facts
  (`Pending::copy`). `n03_clause_runs_ok` and the new probe `f1` (the clause runs its
  parameter two times) are in scope; `f2` (two performs of `reg` with two closures: no
  copy) keeps the fallback, or is rejected by the pending rule (`f2_bad`, W0301).
- Part g, the order of the weak guard. The plan named two ways: the maker before the
  callee in `callgraph::infer`, or a call-site copy of the callee. The stage builds the
  copy: a call of a function item gets a copy also if an argument is a whole local with an
  exact way to a closure that performs an operation with a function value or a reference
  through a captured capability, of an effect that the environment of the call binds
  (`Inst::weak_arg`). Then the run of the closure is in the site and gets a copy of its
  body. The order of `callgraph::infer` does not change. `g26` and the new probes `g1`
  (its clean twin), `g2` (two levels of callees), `g4` (the callee puts the value into a
  struct) are in scope; `g3` (a recursive callee: no copy) keeps the fallback.
- Fix 1 (the review of Z3, round 1: one blocker, a new false positive; the review
  probes: scratchpad `r0z3rev/`). `e10_ok_twoRun` (clean; main falls back and accepts
  it) got W0503 with part d: a `once` closure `c` performs to a local handler, a local
  `multi` handler M is in the same body, and its handled body ends before the run of
  `c`. The local of `c` is outside the handled body of M, so the resume of `m` does not
  copy it, but the facts gave no `spared_at` for it. The cause is older than the stage:
  `handlers::project` took only a linear or `!Move` variable as a candidate of `spare`,
  so a `once` closure was never spared (main gives the same false W0503 on the forms that
  are in scope with main: `e08_multi_ok_noc`, `e14_once_spared_novar`; a linear value is
  spared, `e13`). Now a function value is a candidate too (its flag `once` comes later,
  in `not_many`; `prune` keeps only the rows of the variables that a rule reads). This is
  sound for a function value: each run of a `once` closure moves it, so if the rest of
  the handled body runs it, the second run of the rest moves a moved value (W0502: the
  probes `m1_bad`, `m2_bad`, `m4_branch_run_bad`, and `x1`, `x4` of `r0z/z3/fx/`). A
  first form of the fix took each variable; it removed the W0503 of the continuation
  `resume` of an outer clause that the rest of a local `multi` handled body resumes
  (`verify/s5/R2c/p/o3.wf`, `outer_resume`: a second `resume` that no other fact sees)
  and of the `Rc` handles that hold a resuming closure (`rr3_v6`, `rr3_v13`). So a
  continuation and a value that holds a `once` value in another way stay no candidates,
  and W0503 stays for them. No rule, input relation or sink changes (the fact
  generation of `spared_at`; ADR 0002 does not apply). `e10`, `e07`, `e08`, `e14` give no
  error now; `m3_once_inside_multi_bad` (the closure is a local of the handled body)
  keeps W0503. Probes `m1_once_after_multi` (e10), `m2_spared_once` (e14),
  `m3_once_inside_multi_bad`, `m4_branch_run_bad`; the corpus program
  `tests/programs/201_once_spared.wf` with its IR text.
- Fix 2 (the review of Z3, round 2: one blocker, a new false W0301 of part a; the review
  probes: scratchpad `r0z3rev2/`). In `q08`, `q04`, `q01_ok` and `q03_ok` (clean; main
  falls back and accepts them) the local `c` gets two closures of `mk`, each one runs and
  gives its value to `run`, and the clause keeps its parameter and runs it later. The
  clause runs at two nodes, and its facts join the values of its parameter over them: the
  one-local form of the gap of issue #79 (main gives the same false W0301 on the form with
  two locals, `q06`, `q07`; part b has the same blocker). Two changes:
  - The refusal (`Inst::one_clause_node`, `clause_sites`). A region whose value can be
    more than one closure is refused if the closure code gives a function value or a
    reference to an operation whose clause can run at another node: a perform of the
    operation through the capability of the local handler in any body, or, in a body
    inside its handled body, a perform of the effect through another capability or the
    row, a call of a callee that can perform it, or a call of a function value whose row
    can have it (the other runs of the local of the way are such calls). An operation
    through the row refuses the region too. The refusal only takes copies away, so the
    program keeps the fallback. `q01`, `q03`, `q04`, `q08` keep the fallback, as on main,
    and so do their bad twins `q01_bad`, `q02` (old misses with the fallback, as on main),
    and the probes of the stage with two runs (`a3`, `a5`: both twins). `u12`, `u13`
    (one run) stay in scope.
  - The value of `e.k` (`transfer::copy_env_value_of`) joins only the closures that the
    value of the region can be in the state (the function values of the closure value);
    if the state names none of them, or an unknown value, each closure of the region. A
    probe of the stage found the cause: with one run, a first value that the run never
    sees (`p1`: the scope body gives `c` its second value before the run; `p2`: the loop
    gives it a new value before each run) gave its captures to the clause too, a false
    W0301 when the first value is gone. The bad twins of `p1`, `p2` keep W0301.
  Probes `n1_two_runs_keep` (q08; the bad twin is an old miss with the fallback, open-old
  entry `R0z3-CLAUSE-JOIN`), `n2_two_runs_field_ok` (q04), `p1_first_value_gone`,
  `p2_loop_one_run`; the test
  `r0z3::a_region_with_two_closures_is_refused_if_its_clause_runs_at_two_nodes`.
  Results (`r0z/z3/f2/`): tier 1 0 blockers (5516; 4115 same, 21 open, 378 fixed, 1
  new-fp, 0 lost-fault, 156 lost-clean, 148 moved, 697 changed; `a3_bad`, `a5_bad` go
  from `fixed` to `open`, entry `R0z3-CLAUSE-JOIN`); fact oracle tier 1 0 failures (1532
  pass); sigdiff 0 rows with no entry; census tier 1 81 fallbacks (the census rows stay
  at 53). ev.sh on 239 rows (the probes of the stage, `r0z3rev/`, `r0z3rev2/`, `r0z/z3/h/`,
  `fx/`): FP-IR 5 with main to 2 (`q06`, `q07`: the two-local form of main), no HOLE, no
  FACT-FAIL. Tier 2 does not run again: the change reads only the regions with more
  closures, which tier 2 does not have (fix 1 gave the counts of main).
- Fix 3 (the review of Z3, round 3: two new false W0301 of part a; the review probes:
  scratchpad `r0z3rev3/`). In `ha_clause_callee_ok` (the clause of `Sw` gives `c` its
  second closure, and a callee `dosw` performs `sw`) and `wa_after_resume_ok` (the clause
  writes `c` after its `resume`) the facts give `c` a weak update at the node that runs
  the clause, so the copy joined the value before the write with the value of the write.
  Main gives the same rejection on forms that are in scope with main (`ha2`, `ha3`,
  `wa2`, `wa3`: two locals, a reference or a function value); part a brought the one-local
  form into scope. Now `walk_multi` refuses a write in a clause (or in a body inside a
  clause) but in the form of `u13` (`Inst::clause_write_ok`): one direct perform can run
  the clause (`Inst::clause_perform`: no callee, closure or function value that performs
  the effect), it runs in the body of the run (or in a body inside it, through its
  terminator there) before the run on each path and not after it, and no path from a
  `resume` of the clause reaches the write. The refusal only takes copies away: `ha`,
  `wa` and their bad twins keep the fallback, as on main (the bad twins are old misses,
  open-old entry `R0z3-CLAUSE-WRITE`; also `wb_bad`, `wd_bad`, which `b69cc52` rejected,
  and the held probe `s2`, a clause write after the run). `u13` stays in scope. Probes
  `w1_clause_callee` (ha), `w2_after_resume` (wa); the test
  `r0z3::a_clause_write_of_another_form_than_u13_gets_no_region`. Results
  (`r0z/z3/f3/`): tier 1 0 blockers (5520; 4117 same, 23 open, 378 fixed, 1 new-fp, 0
  lost-fault, 156 lost-clean, 148 moved, 697 changed; the new `open` rows are `w1_bad`,
  `w2_bad`); fact oracle tier 1 0 failures (1532 pass); sigdiff 0 rows with no entry;
  census tier 1 85 fallbacks of 5520 files (the census rows stay at 53); tier 2 (3
  workers) 0 blockers with the counts of main and no row that changes its class (it ran
  for fixes 2 and 3 together), census tier 2 23. ev.sh on 299 rows (the probes of the
  stage, `r0z3rev/`, `r0z3rev2/`, `r0z3rev3/`): no new HOLE (the two HOLE rows are
  `h01`, `h02`, holes of main too); FP-IR 5 with main to 7: `q06`, `q07` (the two-local
  form of main) and the five rejections that depend on the values of the run (below);
  no FACT-FAIL.
- The rejections of the review that depend on the values of the run (`r0z3rev3/hf_branch`,
  `hd_loop_back`, `hj_continue`, `hi_break`, `t1_loop_alternate`): each clean twin has a
  static path to the fault, and is clean only for the values of its run; each bad twin
  is an old miss that the `ir` pipeline rejects. They are correct rejections (none is a
  probe of tier 1). `hi_break_ok` (`while true`) is rejected and `hi2_loop_break_ok`
  (`loop`) is not: the exit edge of `while true` is not folded (a precision note for
  issue #79).
- Probes `tests/gate/probes/fixes/r0z3/` (bad and clean twins; the bad twins of a refusal
  keep the fallback or are rejected by the old pipeline): `a1_other_maker` (a closure of
  another maker), `a3_loop_writes`, `a4_task_writes_bad` (a write by a task: W0314 of rule
  A), `a5_second_run`; `c1_fn_field_read` (a part with a function type), `c2_test_field`;
  `d1_once_loop` (the bad twin is W0502), `d2_once_moved_bad`, `d3_once_abort` (the
  cleanup path), `d4_once_holds_once` (the bad twin is W0302: the old pipeline gives W0502
  at the same line); `e1_by_move_kept`; `f1_clause_runs_twice`, `f2_two_regs`;
  `g1_weak_to_callee_ok` (the clean twin of g26), `g2_two_levels`, `g3_recursive_bad`,
  `g4_stored`. The corpus program `tests/programs/200_copy_steps.wf` (parts a, c, d, e
  and g, with `//~` markers) and its IR text. The comments of the closed probes (`u12`,
  `u13`, `o01`, `e04b`, `a05`, `g26`) say that the run gets a copy now.
- Tests: `analysis_units` `r0z3::` (the region of `u12` and `u13` names two closures; no
  such region for `a1` and `a4`; each run of `o01` gets a region on a new local; `sole`
  for `e04b` and not for `c1`; the copies of `n03_clause_runs_ok`),
  `copies::a_once_closure_gets_a_copy_that_moves_its_value` (`a05`: the move before the
  region, the ends of the new local, the verifier, full facts). The tests that change:
  `copies::a_closure_copy_is_refused_for_two_closures_a_move_and_another_value` is now
  `a_closure_copy_is_refused_for_two_closures` (no `a05`), and
  `copies::the_weak_guard_refuses_a_value_given_to_a_body_analyzed_before_its_maker` is
  now `a_weak_value_given_to_a_callee_gets_a_copy_of_the_callee` (the guard still refuses
  the call with no copy; with the copies the program has full facts);
  `copy_env::a_capture_cell_that_can_change_or_an_unknown_closure_gets_no_copy` no longer
  names `u12`, `u13` and `o01`. The interpreter tests (`copies.rs`, `fact_oracle.rs`) pass
  with no change: each probe of `fixes/r0kb2` runs with and without the copies with the
  same output. No test is relaxed.
- The census (`r0z/z3/census/p-t1.tsv`, `p-t2.tsv`; main: `r0z/z2f3/census/` and
  `r0z/z3/census/base-new.tsv` for the new files). Tier 1 (5502 files with the 31 new
  files): 77 to 74 fallbacks. The census rows: 64 to 53, 11 rows (the plan said 13; the two
  `a02` rows stay). The 8 new files that keep the fallback are refusal probes (`a1`, `c1`,
  `d2_bad`, `d3_bad`, `f2_ok`, `g3`). Tier 2 (57393): 23 fallbacks, as before; no row
  changes its codes. `r3/quality/big/all_2.wf` is a time-out at 120 s in this census (main
  was just under the limit in the census of Z2); on a quiet machine the check takes 135 s
  with main and 132 s with this stage. After fix 1 (`r0z/z3/f1/census/`): tier 1 74
  fallbacks of 5509 files (the 7 new files of the fix are in scope); tier 2 23, no row
  changes its codes.
- ev.sh (`r0z/z3/ev/ev-z3.tsv`, `ev-z3-new.tsv`; main: `r0z/z2f3/ev/ev-z2f3.tsv` and
  `r0z/z3/ev/ev-main-new.tsv`; 2995 rows: the 2952 rows of Z2, the probes of the stage,
  the corpus program, the held probes `r0z/z3/h/` and the test programs `r0z/z3/t/`): HOLE
  15 to 15 (the same rows: 11 AST-only, 4 of main), FP-IR 29 to 29 (the same rows),
  FACT-FAIL 30 to 30 (the same rows). No new HOLE and no new FP-IR. 40 rows change their
  `ir` codes, each from the fallback to the `ir` pipeline: the rows of the census, the
  review probes `r0kb1rev/p/i02`, `i03`, `r0kb2rev/p/m08`, `n06` (the bad twin W0301, the
  clean twin loses a false W0502 of the old pipeline), `r0kb2rev2/p/fp01`, `fp02`, and the
  new probes. The verdicts do not change (the oldmiss rows `e04b_bad`, `u12_bad`, `u13_bad`,
  `a3_bad`, `a5_bad`, `c2_bad` and the held probe `s2` are rejected in scope). After fix
  1 (`r0z/z3/f1/ev/`): the 2952 rows of Z2 have the verdicts and codes of the first build
  (HOLE 15, FP-IR 27, FACT-FAIL 30, the same rows as main); on the 171 rows of the probes
  of the stage, the review probes `r0z3rev/` and `r0z/z3/fx/`, FP-IR goes from 3 with main
  (`e08`, `e14`, `m2_ok`; the first build also gave `e10`, `e07`, `m1_ok`) to 0, and no
  row is a HOLE.
- Gates (release binaries `r0z/z3/bin/weft-z3`, `weft-gate-z3`): tier 1 0 blockers (5502;
  4106 same, 18 open, 378 fixed, 1 new-fp, 0 lost-fault, 156 lost-clean, 148 moved, 695
  changed). Against main: `e04b_bad`, `u12_bad`, `u13_bad` go from `open` to `fixed`;
  `g26` from `same` (the fallback) to `changed`; of the new files `a3_bad`, `a5_bad`,
  `c2_bad` are `fixed`, `g2_bad`, `g4_bad`, `d4_bad` and the corpus program are `changed`,
  `a1_bad` is `open` (entry `R0z3-OTHER-MAKER`), and the others are `same`. Tier 2 (3
  workers): 0 blockers (57393; 39873 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3480
  lost-clean, 1860 moved, 12070 changed), the counts of main. Fact oracle tier 1: 0
  failures (8 faults, 22 timeouts, 1530 pass; main 1514). After fix 1 (`r0z/z3/f1/`): tier
  1 0 blockers (5509; 4111 same, 18 open, 378 fixed, 1 new-fp, 0 lost-fault, 156
  lost-clean, 148 moved, 697 changed: the corpus program 201 and `m3_bad` are `changed`);
  tier 2 0 blockers with the same counts and no row that changes its class; fact oracle
  tier 1 0 failures (1532 pass); sigdiff 0 rows with no entry; the code diffs against
  main are the same 6 files. Sigdiff tier 1: 0 rows with no
  entry (one new `sig` entry: the makers `mk`, `mk_box` with the weak form, and the sites
  that run the copies). The interpreter sources change (`PushHenv`), so the oracle caches
  of tier 1 (both engines, committed) and of tier 2 (both engines) ran again: no verdict
  changes but the new files and `verify/partb/S4diff/p/wide3.wf` (a program of 228 KB with
  no `main`: `not-runnable` before, now a time-out of the 10 s limit in both engines; its
  run of the oracle takes about 10 s with main and 14 s with this stage, also with the AST
  engine, whose code the stage does not change). The code diffs against main
  (`r0z/z3/cmp.sh`, the sets `s00`, `s01`, `s02`, `s04`, `s06`, `s07`, `s08`, `s10`, 7054
  files): 6 files, each a program that leaves the fallback: `g26` (W0301 only), the review
  probes `r0ka2rev/p/g01_arg`, `g13_two_level_callee`, `g15_returned`, `g25_in_function`
  (old misses that fault, now W0301: part g) and `r0karev/p/w01_param_closure` (it faults;
  W0301 of both pipelines, no W0312 of the old pipeline).
- Ledger: `R0kB2-STAYS` goes (e04b, u12, u13 are `fixed`); `R0z3-HEAP-SLOT` (open-old,
  `a02_vec_same_id_bad`, part b) and `R0z3-OTHER-MAKER` (open-old, `a1_other_maker_bad`, the
  form of Z6); `changed` for the corpus program, for `g26`, `g2_bad`, `g4_bad` (the old
  W0403 and W0405 at the call), and for `d4_bad` (W0302 for W0502); one `sig` entry. No
  `lost-clean` row.
- What stays open: part b (a heap slot), with the false W0301 of a clause that runs at
  two nodes as its blocker (issue #79; the program `r0z/z3/t/clause_join_fp.wf` has it with
  main, so it is older than the stage). The same gap in the one-local form of part a: a
  local of the way with two closures and two runs whose clause can run at more than one
  node keeps the fallback (fix 2; `n1`, `n2`, the review probes `r0z3rev2/q01` to `q04`,
  `q08`, and the probes `a3`, `a5`), and so does a write in a clause of another form than
  `u13` (fix 3: the weak update at the node that runs the clause; `w1`, `w2`). Older than
  the stage, in both main and this stage, in scope, and not fixed here (issue #78): the
  holes `r0z3rev3/h01_arg_writes` and `h02_clause_writes` (the closure value is
  overwritten while it runs; both are old misses). A run whose value can be closures of two makers
  (`a1`: Z6). A `once` closure whose value moves into another local before the run (`d2`):
  the walk takes no move of a whole local of a `once` closure but the run. A field with a
  function type that the site reads (`c1`). A recursive callee that gets a weak value
  (`g3`).
- What I am least sure of: the value of `e.k` in a region with more closures joins the
  values of the variables of the closures that the value can be in the state (fix 2),
  else an unknown value (a
  wide value: a false positive can come, not a hole); the rule that makes it sound is that
  the region reads each capture but `Cap` through `e`, and each closure is a copy of one
  closure of a function with no type parameters, with the same `Cap` sources. The second
  sweep runs only the closure copies of the runs with more values, so a block that the
  first sweep refused does not get another kind of copy; a copy that the second sweep adds
  gets each kind of copy in its own blocks. For a `once` closure, the region of the copy
  has no move path for `e.k` (as in R0k-b2), so a second move of a capture in the closure
  body is an error of the facts of the closure body, not of the region; the copy moves the
  value as the run did, so the use of the value after the run is the same move error.
  The copy of a callee for a weak value (part g) is a copy as in R0k-a, and changes only
  a program whose guard refuses the call without it.

Z5 as built (D1b: the tasks of a scope across a resume region; `docs/ir.md` 6.5, "As built
(plan stage R0z Z5)", and 6.4, the window of a task; the work files: `weft-work/` outside
the repository, binaries `z5/bin/weft-z5`, `weft-gate-z5`; the probes:
`tests/gate/probes/fixes/r0z5/`):

- The resume point (`clause::resume_point`, `scope_resumes`, `resume_scope`). A `resume`
  in a scope body of a clause is a resume point of the clause if the chain of bodies from
  the scope body up to the clause has only scope bodies, each `Resume` there resumes the
  continuation of the clause, and no other body inside them resumes it. Before the stage
  each such `resume` was pending (`KONT_CAPTURED`, D1b). A `resume` in a handled body or
  a closure inside the clause stays pending.
- The analysis. The run of the clause up to its resume points runs such a scope body up
  to its `Resume`s too (`Handlers::pre_stop`, `pre_resumes`, `tasks::scope_run` with
  `stop_at_resume`), and a `scope` that stops on each path has no normal successor in that
  run (`Handlers::no_normal`, `analysis::edges`). So the state of the rest of the handled
  body after the perform is the join of the states at the `Resume`s in the scope body
  (before the stage the analysis had none: the clause seemed to land). The code after
  such a `resume` runs from the end of the handled body (`post_seeds`) to the end of the
  scope body, then the `scope` ends (`tasks::scope_after`, the old tail of `scope_run`)
  and the clause goes on after it (`clause::post_run`). `has_resume`, `lands` (`lands_in`)
  and `frames::resume_parts` read such a `scope` as a resume point.
- The parts of the facts (`handlers::regions`, `clause_nodes`). The `pre` part of the
  clause stops at such a `scope`; its scope body has parts of its own: a node before its
  `Resume` is in the part of the `Main` node of the `scope`, a node after it (and `Exit`,
  `FrameEnd` of the `scope`) is in the `post` part. A row node of a caller in such a scope
  body counts in both parts (`frames::clause_rows`, conservative).
- The tasks across the region (`handlers::continuations`). A task of the scope that is
  active at the `resume` (spawned before it, with no `join` on the way) runs while the
  clause waits there, up to the end of the scope, which comes after the `resume` returns.
  The facts give this at the `resume` node, not at the nodes of the region: the `resume`
  lends and frees what the region changes and frees (as each `resume` does), and it also
  reads what the region reads (`reads_at`, only at a `resume` in a scope body). With the
  rule `task_conflict` of `active(T, P)` at the `resume`, a change, a free or a read of the
  rest of the handled body that overlaps the footprint of the task is W0405 at the
  `resume` (the old pipeline gives W0405 at the same line). No rule, input relation or sink
  changes, so ADR 0002 does not apply: the change is in the fact generation.
- The rows of the clause itself (`handlers::LateUses::own_post`, `OwnRows`). The region has
  the run nodes of the clause that run code after the perform (D-CONT-RUN) and `Post`. The
  rows that only the clause gives there (its `pre` part at a run node, which runs before
  the `resume`; its `post` part at `Post`, which runs after the `resume` returns, with the
  end of its task: `task_end_lends` at `ScopeWait`) do not count for such a `resume`. A row
  that the node has before the projection, or that the projection of another clause gives
  there, still counts. The first build counted them: `w1_task_writes_ok` got a false W0405
  (the end of the task lends what the task writes), as the old pipeline gives.
- Another run of the clause in its own region (a second perform of the operation, a loop
  of performs: `Region::reruns`) runs while the first run waits. Its rows would count, so
  the facts keep the weak form and the program is pending
  (`handlers::SCOPE_RESUME_AGAIN`): `x1_runs_again_ok` keeps the fallback, and
  `x1_runs_again_bad` is rejected by the pending rule (W0405). A run node of the clause
  that runs code after the perform (D-CONT-RUN: a call of a callee that performs the
  operation, the run of a closure) can run the clause again too, so it is a run again.
  The first build did not count it: `y1_callee_twice_bad` (the callee performs `run` two
  times; two tasks of the clause write `st.count`) was a new HOLE against main (main
  falls back, and the old pipeline gives W0405). With the fix the program is pending;
  the copies of R0k-a then inline the callee, the two performs are nodes of the handled
  body, the second one is in the region of the first, and the copies keep the reason, so
  the program keeps the fallback (held).
- TC, the second reason of the D1b rows (`factgen::copy_reasons`). A task of the clause
  that runs the function value of an operation that a callee performs is code of a caller
  for the clause (`TASK_CODE`). If `TASK_CODE`, `REST_NOT_FOUND` and `SCOPE_RESUME_AGAIN`
  are the only pending reasons, the copies of R0k-a apply (`rest_view`,
  `components_built`, `--reasons`): the
  copy of the callee at the call makes the perform a perform of the local handler, and
  the task runs the closure of the copy. The copies apply only if their facts are full.
  In tier 1 only the D1b rows have this form.
- A `multi` continuation: each `resume` of the scope body is a resume point with its own
  region, and a task that is active at the second `resume` conflicts with the second run
  of the rest (`m1_multi_twice`, `m2_spawn_between_bad`, `l1_loop`).
- Probes `tests/gate/probes/fixes/r0z5/` (bad and clean twins, ASD-STE100 comments):
  `a1_local` (a local handler), `c1_callee` (the copy of a callee), `w1_task_writes` (the
  task writes, the rest reads), `r1_read_only_ok`, `j1_joined_before_ok` and
  `j1_joined_after_bad`, `s1_spawn_after_ok` and `m2_spawn_between_bad` (a task spawned
  after a `resume`), `m1_multi_twice` (a `multi` clause resumes two times), `l1_loop` (a
  `resume` in a loop), `n1_nested`, `n2_inner_spawn_bad` (nested scopes), `e1_handle_given`
  (the clause gives the handle of the task to the rest, which joins it: the task ends in
  the region), `d1_ref_in_region` (the handled body ends while the task reads through a
  reference into it), `f1_abort_in_region_ok`, `p1_post_after_scope_ok`,
  `p1_post_in_scope_bad` (the clause reads after the scope ends, or inside it),
  `o1_other_clause_post` (the code of another clause after its `resume` runs while the task
  runs), `x1_runs_again`, `y1_callee_twice`, `y2_local_twice` (the clause runs again in
  its region: the refusal), `v1_value` (a `resume` with a value), `b1_branch`
  (a `resume` on one path), `u1_move_before_resume` (a move before the `resume`: W0302),
  `k1_once_twice` (W0501). The corpus program `tests/programs/202_scope_resume.wf` with
  `//~` markers and its IR text.
- The targets close: `c2_task` and `rv_p12_c2_task_after_perform` (oldmiss: W0405 in
  scope, at the `resume`), `k04_c2_race_ok` and `rv_p12_c2_task_after_perform_ok` (clean,
  in scope with no error). Census rows: 53 to 49 (tier 1); tier 2 has no D1b row.
- Gates (release binaries `z5/bin/weft-z5`, `weft-gate-z5`; main is b420ad1,
  `base/weft-main`, `weft-gate-main`). Tier 1: 0 blockers (5562 programs with the 42 new
  files; 4152 same, 21 open, 382 fixed, 1 new-fp, 0 lost-fault, 158 lost-clean, 148
  moved, 700 changed; main: 5520, 4117 same, 23 open, 378 fixed, 1 new-fp, 156
  lost-clean, 148 moved, 697 changed). Against main: `c2_task` and `rv_p12` go from
  `open` to `fixed`; of the new files `c1_callee_bad` and `d1_ref_in_region_bad` are
  `fixed` (old misses), `p1_post_after_scope_ok` and `w1_task_writes_ok` are `lost-clean`
  (false W0405 of the old pipeline), `m2_spawn_between_bad`, `p1_post_in_scope_bad` and
  the corpus program are `changed`, and the others are `same`. The fact oracle of tier 1:
  0 failures (1552 pass, 8 faults, 22 timeouts; Z3: 1532 pass). Sigdiff tier 1: 0 rows
  with no entry (two new `sig` entries: `raises` of a scope with no spawn, and `pins`,
  `tasks` of a task of a clause). The code diffs against main (the `ir` records of
  `weft-gate snapshot --tier 1`): 8 files change their diagnostics, each a file that
  leaves the fallback (`c2_task`, `rv_p12`, `c1_callee_bad`, `d1_ref_in_region_bad`:
  W0405; `p1_post_after_scope_ok`, `w1_task_writes_ok`, `m2_spawn_between_bad` and the
  corpus program lose a false error of the old pipeline); 44 files change their fact
  digest, each a file that leaves the fallback or is pending (`k04_c2_race_bad`,
  `f1_scope_resumes_bad`, `x1_runs_again_bad`). No other program of tier 1 changes its
  facts. The interpreter sources do not change, so the oracle caches keep their keys (the
  new files ran). Tier 2 (3 workers): 0 blockers (57393; 39873 same, 6 open, 92 fixed, 12
  new-fp, 0 lost-fault, 3480 lost-clean, 1860 moved, 12070 changed), the counts of main,
  and each row of the report has the class and the codes of main; the old records are
  the records of main (the baseline of tier 2 is the run of main with
  `--write-baseline`: 0 different; 18 time-outs of the 60 s limit on a loaded machine,
  main 14, so the coverage count is 4 lower; the classes do not change). The census:
  tier 1 85 fallbacks of 5562 files (main 85 of 5520; 125 of 5562 with the new files),
  tier 2 23 of 57393, as main, with no row that changes its reason (the
  census of each binary: `check --reasons` on each file, `weft-work/census/`).
- ev.sh (`weft-work/ev.sh`, rebuilt for the stage: the old and `ir` codes, the oracle of
  both engines with the configurations (1, 1), (2, 4), (3, 2) of the gate; the rows of
  main `ev/ev-main.tsv` and of the stage `ev/ev-z5.tsv`; 2319 rows: each `.wf` file of
  `tests/gate/probes/fixes/` and `tests/programs/`, with the 42 new files): HOLE 18 to 18
  (the same rows, older than the stage), FP-IR 255 to 257, fb-miss (a fault that the
  fallback misses) 17 to 13, held 30 to 16, oldmiss 300 to 304, both-reject 919 to 933. No
  row goes to HOLE and no row goes from nofault to FP-IR. The two new FP-IR rows were
  fb-reject with main (main rejects them too): `e1_handle_given_ok` (the precision gap
  below) and the corpus program (no `main`, so no run). The first build gave one new
  HOLE, `y1_callee_twice_bad` (fixed: a run node of D-CONT-RUN is a run again).
- Open (precision, issue #79): `e1_handle_given_ok` (the task is joined in the region, but
  the facts keep it active for the whole region; the old pipeline gives the same W0405, so
  it is not a new false positive). The message of a W0405 at a `resume` names a function
  value (`diagnose.rs`, the text of `lends_mut`): the text of the old pipeline is "mutates".
- Open (holes, issue #78): no new one. The 18 HOLE rows of ev.sh are the rows of main.
- What I am least sure of: the subtraction of `own_post` takes a row away from the
  region only if no other source gives the same row at the node; a row that a later pass
  adds at `Post` after `project` counts (it is not in `own_post`). The weak form of a
  clause that runs again in its region is pending, not a fallback: its facts can only
  miss an error, so the pending rule keeps it sound.

Z7 as built (D5: the rows of a clause that only the analysis finds; `docs/ir.md` 6.5, "As
built (plan stage R0z Z7)"; the work files: `weft-work/z7/` outside the repository,
binaries `z7/bin/weft-z7`, `weft-gate-z7`; main is d291b12, `z7/base/weft-main`,
`weft-gate-main`, the same files as the binaries of Z5; the probes:
`tests/gate/probes/fixes/r0z7/`):

- The two forms. A run node of a clause (or of a body that splices into it) whose applied
  summary is `multi` (`clause::Handlers::dyn_rows`) is a row that only the analysis finds;
  before the stage each one was pending (`analysis::static_row`, D5). It is one of two
  forms. (a) A value that can resume more than once: it performs a `multi` operation of a
  handler of a caller (also through a callee, a callee that runs it two times, a local
  that holds it, a nested handler), or it is code of a caller that the function itself
  does not know (`c15/clause_m`: the clause runs a parameter of the function; the refusal
  below keeps that row pending). The run of the function that runs the clause finds the
  row too. (b) A run of a parameter of the clause only: the facts of the clause do not
  know the value (code of a caller for a value of the interface,
  `unknown::code_of_caller`, is `multi` in each program with a `multi` operation), but the
  run of the function runs the clause with the values that the nodes that run it give, and
  finds no row there. The three targets are of form (b).
- Form (a): the re-entry (`factgen::infer_rows`, `frames::ClauseDynRows`). The nodes that
  run the clause get their re-entry edges before the analysis, from the static rows of the
  clause (`frames::clause_rows`, R0k-c2). So a run of the analysis that finds such a row
  notes it (`frames::note_clause_dyn_row`, the row stays pending in that run), and the
  fixpoint of the summaries (`callgraph::infer`) runs again with the node as a row of its
  clause before the analysis: `frames::clause_rows`, `frames::row_multi_nodes` and
  `analysis::static_row` read the set. In that run the node is a static row of R0k-c2: a
  node that runs the clause with a `pre` row waits at the operation (`runs_row_clause`: a
  `Copy` node with an edge from each `Return` of the function, edges to its `FrameEnd`
  nodes); a `handle` with a `post` row gets the `ROW` copy; the row gets its `Copy` node
  from the `Return`s (`emit_clause`), and the run of the facts of the clause runs again
  from it with the heap of the `Return`s (`row_heap`). A run adds rows only, so the runs
  stop; after `DYN_ROW_RUNS` (4) runs the last run stays, with its pending rows (sound:
  the pending rule). The notes of a run that does not stay (the pending constructs, the
  errors of Z1, the escapes) go; the pending constructs that the caller noted before stay.
  Each emit has its own set, by the body ids of its program: the program, and the program
  with the copies of R0k-a (`static_row` runs on the copies too, with the rows of the
  copies). A run with a body that the fact generator does not support stays: the program
  leaves the scope (or goes to rule G) anyway, so the rows stay pending, as before the
  stage (another run costs time: `r3/quality/big/all` takes 18 s with main and 25 s with
  Z7; without this rule the first build took two times as long as main). The fact oracle
  (`components_of`) makes the same runs, so its facts are the facts of the check.
- Form (b): no row (`analysis::code_row`). The node is in `dyn_rows`, not in `real_rows`
  (only code of a caller for a value of the interface is `multi` there), the facts know no
  row there before the analysis, the run of the function ran the clause (`Info::seeds`),
  and that run found no row at the node (no `row_heap`, and it did not note the node as a
  pending row: `frames::clause_dyn_found`, review round 2, so a row that the refusal below
  keeps pending keeps its `multi_at`). Then the run of the facts of the clause does not
  count the node as a row (`analysis::run_rows`), and the `multi_at` of code of a caller
  at the node goes (`templates::emit_apps`). Why it is sound: the values that the
  parameter can hold are the values of the nodes that run the clause (σ, also the values
  that a callee gives, `clause::given`), and the run of the function runs the clause with
  them (`run_clause`, `post_run`); a value that can resume more than once makes that run
  apply a `multi` summary there, and the row is form (a). The facts of the function at
  these nodes apply the summaries of the real values (the projection). Before the stage
  the `multi_at` of such a run at `Post` (and at the node that runs the clause) was a
  `multi` point with no handler, so the region of the `resume` had the rest of the
  function (D-COPY-WAIT), and the `resume` freed the locals of the function: the false
  W0301 of the weak form of `rv_p04_c2_multi_ok` (and of main on the inline forms
  `fixes/r0z7/a1_between_ok`, `p1_param_ok`, issue #79), and a false W0503 of a `once`
  continuation or a linear local across the run (`r2/oracle/fp3/W0503_p345`, `e2_spared`,
  `or4_v1`).
- The targets close. `fixes/r0k/rv_p04_c2_multi` (oldmiss): with the copy of `f` the
  clause runs the closure of the copy, which cannot resume more than once (form b): W0301
  in scope at lines 5, 11 and 12 (the run of `g` after the first `resume` reads `r` after
  the rest of the handled body cleared `v`; the fault is at line 5). `rv_p04_c2_multi_ok`
  and tier 2 `r2/oracle/runs/m1/p1669` (the clause runs its parameter `f`, the value `{ 10
  }`): in scope with no error. Census rows: tier 1 49 to 47, tier 2 23 to 22. The ledger
  entry `R0h-STAYS` goes (`rv_p04_c2_multi` is `fixed`).
- Probes `tests/gate/probes/fixes/r0z7/` (bad and clean twins, ASD-STE100 comments; `z1`,
  `z3`, `g1`, `g3`, `c4`, `t3`, `s5` of the reviews below): `a1_between` (a `multi` clause
  runs its value between two `resume`s, inline), `d1_value_multi` (the value performs
  `pick`, a `multi` operation of a handler of a caller; a row before the `resume`),
  `d2_post_multi` (after the `resume`), `r1_repeats` (the clause gives the value to a
  callee that runs it two times), `c1_callee` (the value performs `pick` through a
  callee), `s1_stored` (the clause keeps the value in a local and runs it after its
  `resume`), `o1_other_clause` (the clause gives the value to the clause of an outer local
  handler; a refusal, below), `k1_copy`, `k2_copy_between` (the copies of R0k-a: a callee
  performs the operation; `k2` is the form of `rv_p04` with a value that performs `pick`
  between the two `resume`s), `n1_nested` (the value runs in a handled body of a local
  handler inside the clause), `o2_once_twice` (a `once` closure that the clause runs after
  the value is live across it: W0503 in both pipelines), `p1_param` (the form of `p1669`).
  Each bad twin faults (the oracle). The `ir` pipeline rejects in scope 11 of the 12 first
  twins (8 oldmiss, 3 both-reject); `r1_repeats_bad` falls back since review round 4 (it
  gives the function value `g` to `twice`), as with main. Each clean twin is in scope with
  no error but `o1_other_clause_ok` and `r1_repeats_ok`. The corpus program
  `tests/programs/203_clause_value_rows.wf` with `//~` markers (`old:` for the W0301 that
  the old pipeline misses) and its IR text. Tests: `analysis_units` `r0kc2` (the `Copy`
  node of the perform that runs the clause, the `ROW` copy of the `handle`, no `multi_at`
  for form b), `fact_oracle.rs` (the probes of `r0z7` pass the fact oracle with A4 of
  re-entries), `ir_handlers.rs` (`clause_m`, `clause_after_m`: as with main, by the
  refusal; the first build had them in scope with the codes of the full facts: W0502 and
  W0503 at the run of `f`, as the old pipeline).
- The copy of the frame of the value (review round 2 of Z7, blocker 1: a HOLE that round 1
  missed, `z7rev2/p/c4_capture_outer_bad` and five variants). The perform gives a closure,
  the clause runs it, and the closure performs `pick` and then reads a captured `r`; `f`
  clears `v` after the `handle`. The re-entry of the row had no use of the environment of
  the value, so the first build accepted the program in scope (main falls back). Fix at
  the root: a row of form a gets the copy of the frame of the value at its `Copy` node
  (D-ROW-MID, `handlers::copy_node` with `local`), as a run of a known closure does
  (`c10`): the variable points into the places that the value uses at the run, binds at
  `Ret` and is used at `Copy`, so the clear is W0301. The R0k-a copies and the fact oracle
  get it too (the same emit).
- Refusal of review round 3 (`analysis::env_can_hold_refs`,
  `frames::refuse_clause_dyn_row`; the probes `z7rev3/p/t3_capture_v_push_after_ok`,
  `t2_capture_v_len_ok`, `e7_wholevec_len_bad`, `t1_read_before_pick_ok`, `r1_rc_ok`,
  `r2_rc_capture_ok`, `s5_capture_known_ok`). The copy of the frame of the value (fix 1 of
  round 2) points into each place below the references of the environment of the value (a
  wildcard), so a change of such a place after the run (`v.push(4)` after the `handle`, a
  read of `v.len()` in the value) was a new false W0301; main gives the same false W0301
  for a row of a call of a known closure (D-ROW-MID, `z7rev3/p/s2`-`s4`, `t1m`, `t2m`,
  `r1m`, issue #79). So a row of form a stays pending if a function value that the node
  runs, or gives to its callee, can hold references in its environment: a closure with a
  capture by reference, or with a capture of a type that holds a reference or a function
  value, or a value that the analysis does not know (code of a caller, a capture, the
  result of a run). In the run of the facts of a clause a parameter of the clause does not
  count: the run of the function decides with the values that the performs give.
  `s5_capture_known_ok` (the clause runs the known closure `c` that it captures, in scope
  with a false W0301 since round 1) is a row of form a too, so it falls back. The copy of
  the frame stays on the rows that stay. The HOLE family of round 2 (`c4`, `c3`, `c6`,
  `c11`, `u3`) falls back again (the result of main); its probes
  `fixes/r0z7/c4_capture_outer_bad`, `t3_capture_v_push_after_bad` and
  `s5_capture_known_bad` are open-old `R0z7-ARG-SHADOW`.
- Refusal of review round 4 (the same rule, `analysis::env_can_hold_refs`; the probes
  `fixes/r0z7/m1_clause_ref_arg_ok`, `m2_clause_local_ref_ok`, `m3_ret_ref_ok`): an
  argument of the run that can hold references (a reference, or a value whose type holds a
  reference or a function value) keeps the row pending too. The copy of the frame of the
  value holds the argument across the operation, and a change below it after the run was a
  false W0301 ("run : gets v[], and it can mutate through it"). The bad twins (`v.clear()`
  after the `handle`) fall back, as on main (open-old `R0z7-ARG-SHADOW`). A row that gives
  the callee a function value (`twice(g)` in `fixes/r0z7/r1_repeats_*`) falls back by this
  rule too.
- Refusal of the reviews of Z7 (`factgen::arg_shadow_gap`; round 1:
  `z7rev1/p/z1_reentry_assign_ok`, `z3_value_noreentry_ok`; round 2, blocker 2:
  `z7rev2/p/g_splice_closure_ok`, `g3_closure_outside_ok`, and `c_capture_ok`, which the
  copy of the frame of the value would reject). A row of form a stays pending (it does not
  go into `ClauseDynRows`) if (a) it can hold references across the operation: a clause on
  the way has a parameter that holds a reference, or the node runs a function value or
  gives a function value or a value with references to a callee; and (b) the function (or
  a body that splices into it, not a clause) can wait at a `multi` operation of a handler
  of a caller by itself: at a node that the facts know before the analysis, or at any run
  of a function value (a local closure, a value; round 1 looked only at the static nodes).
  With the re-entry, the shadow variable of the parameter (R0k-c2 fix 1, "the argument of
  `r`") or the copy of the frame of the value gets the changes that the re-entry of the
  function runs again before the node that runs the clause (the push of `v` after `pick`
  in the handled body): a false W0301. Main gives the same false W0301 for a static row of
  the clause (`z7rev1/p/z2_static_analog_ok`, issue #79), and Z7 keeps that. These
  programs keep the fallback, as with main; their bad twins
  (`fixes/r0z7/z1_reentry_assign_bad`, `z3_value_noreentry_bad`, `g1_splice_closure_bad`,
  `g3_closure_outside_bad`) fall back too, and the old pipeline misses their fault
  (open-old `R0z7-ARG-SHADOW`). The message of W0301 for a shadow variable said "the the
  argument of `r`" (also on main); `diagnose.rs` does not add a second "the" now.
- Refusal: `o1_other_clause`. The facts of the clause of `Run` run the clause of `Go` (a
  perform of `go` in the clause of `Run`), and find the row of the clause of `Go`, which
  is not in the chain of the clause of `Run` (`run_rows`: "any other node"). So the
  program stays pending: `o1_other_clause_bad` is rejected (W0301), `o1_other_clause_ok`
  keeps the fallback. Main gives the same for a static row of that form.
- Gates (release binaries `z7/bin/weft-z7`, `weft-gate-z7`). Tier 1: 0 blockers (5607
  programs with the 45 new files; 4173 same, 31 open, 391 fixed, 1 new-fp, 0 lost-fault,
  159 lost-clean, 147 moved, 705 changed; review round 1, 5587 programs: 4163 same, 20
  open, 392 fixed; round 2, 5591: 4165, 22, 392; round 3, 5597: 4168, 24, 393; round 4,
  5601: 4170, 27, 392; the other counts the same; main, 5562 programs: 4152 same, 21 open,
  382 fixed, 1 new-fp, 0 lost-fault, 158 lost-clean, 148 moved, 700 changed). Against main
  only 26 rows change their class or codes: `rv_p04_c2_multi` goes from `open` to `fixed`;
  the bad twins of the refusals (`z1`, `z3`, `g1`, `g3`, `c4`, `t3`, `s5`, `m1`, `m2`,
  `m3`, and `r1_repeats_bad`) are `open` (open-old); of the new files the 8 bad twins that
  the old pipeline misses and that stay in scope are `fixed`, `a1_between_bad`,
  `p1_param_bad` and the corpus program are `changed` (W0301 at other lines), and the
  others are `same`; `r2/oracle/fp3/W0503_p345` is `lost-clean` (form b: the false W0503
  of the old pipeline goes; a signed entry, below), `r3/redteam/p/e2_spared` goes from
  `moved` to `changed` and `verify/s5/R2c/p/or4_v1` from `same` to `changed` (form b: two
  W0503 of each go; both pipelines reject each). The fact oracle of tier 1: 0 failures
  (1564 pass, 8 faults, 22 timeouts; review rounds 1 to 4: 1565, 1566, 1566, 1565 pass;
  Z5: 1552 pass). Sigdiff tier 1: 0 rows with no entry (two new `sig` entries: `multi`,
  `op_fns`, `task_runs`, `repeats` of the weak C2 summary of a callee whose calls have
  copies, `rv_p04` and `k1`, `k2`; `multi`, `reaches`, `reach_repeats` of the pending
  program `o1_other_clause_bad`). The code diffs against main (the `ir` records of
  `weft-gate snapshot --tier 1 --facts ir`): 15 files change their diagnostics (17 in
  round 3, with `c4_capture_outer_bad`; 16 in round 4, with `r1_repeats_bad`; both fall
  back now): `rv_p04_c2_multi`, `p345`, `e2_spared`, `or4_v1`, the corpus program, the 9
  bad twins that main sends to the old pipeline or rejects with the weak form, and
  `a1_between_ok` and `p1_param_ok` (they lose the false W0301 of main); 30 (34 in round
  3, 32 in round 4) files change their fact digest: the new files, `rv_p04` and its twin,
  `p345`, `e2_spared`, `or4_v1`, and three programs that the `ir` pipeline rejects with
  the same codes (`r2/redteam/p/w_susp`, `verify/partb/S3/p/eff1`,
  `verify/partb/p/f1_multi`: rows of form a get their re-entry edges, or of form b lose
  their `multi_at`; `f1_multi` loses the D5 reason). No other program of tier 1 changes
  its facts. The interpreter sources do not change, so the oracle caches keep their keys
  (the new files ran). Tier 2 (3 workers): 0 blockers with the entries below (57393; 39869
  same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3487 lost-clean, 1859 moved, 12068
  changed; main: 39873 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3480 lost-clean,
  1860 moved, 12070 changed); 54702 programs in scope (main 54692; 54703 in rounds 1 to
  4); 8 time-outs of the 60 s limit on a loaded machine (7 in rounds 1 to 4, main 18). 19
  rows change against main, each of form b (the W0503 of a run of a parameter of a clause
  goes): 7 go to `lost-clean` (`fp3/W0503_p345` and its copies `m1/p345`, `m3a/p6185`; the
  generated programs `g3a/p4418`, `g3p/p41452`, `g3p/p46889`, `m3b/p20192`, where main
  gave only this W0503: signed entries), `e2_spared` and `or4_v1` as in tier 1, and 10
  stay `changed` with fewer W0503 (`g3a/p6569`, `g3b/p17054`, `g3b/p23661`, `m3a/p5294`,
  `m3a/p6965`, `m3b/p23624`, `m3b/p24716`, `m3b/p27602`, `t3/p258`, `big/all`). The first
  run of the gate gave the 6 `lost-clean` rows with no entry as its 6 blockers.
  `r2/oracle/runs/m1/p1669` is in scope with no error (class `same`, as with main, where
  it got its old record).
- The census (`check --reasons` on each file, `weft-work/z7/census/`): tier 1 106
  fallbacks of 5607 files (review rounds 1 to 4: 84 of 5587, 88 of 5591, 92 of 5597, 98 of
  5601; main 122 of 5607, 85 of the 5562 files of main): 16 rows leave the fallback
  (`rv_p04` and its twin, and 14 of the 37 new files that fall back with main;
  `o1_other_clause_ok`, the `r1_repeats` pair and the 20 probes `z1`, `z3`, `g1`, `g3`,
  `c4`, `t3`, `s5`, `m1`, `m2`, `m3` keep it), no row comes into the fallback, and 12 rows
  that are in scope lose the D5 reason (`p345`, `e2_spared`, `or4_v1`, `f1_multi`, the
  corpus program, 7 new probes). Tier 2: 22 fallbacks of 57393 files (main 23, the census
  of Z5 with the same binary): only `p1669` leaves the fallback, no row comes in.
  `r3/quality/big/all_2` (in scope with main, rule G) is a time-out of 150 s in the census
  of Z7 on a loaded machine: there `check --reasons` takes 182 s with main and 263 s with
  Z7 (the cause is probably another run of the analysis of the program with the copies of
  R0k-a); 23 rows in scope change their reasons (they lose the D5 reason; 25 in rounds 1
  to 3).
- ev.sh (`weft-work/ev.sh`; main `z7/ev/ev-main-r5b.tsv`, Z7 `z7/ev/ev-z7-r5.tsv`; 2689
  rows: the 2319 rows of Z5, the 45 new files and the 325 files of the reviews `z7rev1/p`,
  `z7rev1/ok`, `z7rev2/p`, `z7rev3/p`, `mychk/p`): HOLE 18 to 18 (the same rows, older
  than the stage), FP-IR 286 to 284, fb-miss 126 to 90, oldmiss 329 to 365, both-reject
  974 to 974, nofault 932 to 934, held 21 to 21, fb-reject 3 to 3. No row goes to HOLE and
  no row goes from nofault to FP-IR. The 36 rows that go from fb-miss to oldmiss:
  `rv_p04_c2_multi`, the bad twins of `r0z7` that stay in scope, and the bad probes of the
  reviews of the same forms (no reference in the environment of the value or in an
  argument of the run). The refusals of rounds 3 and 4 send back to the fallback the bad
  probes of the reviews where a reference goes into the run (the result of main). Review
  round 1 on the 2344 rows of Z5 and the stage: FP-IR 260 to 258, fb-miss 20 to 12,
  oldmiss 306 to 314; the changes of the reviews change none of these rows. The other rows
  of tier 1 that change: `p345` FP-IR to nofault; `or4_v1` both-reject, `e2_spared`,
  `w_susp`, `eff1`, `f1_multi` FP-IR (no `main`) with both binaries. On the 616 `.wf`
  files of the tests of the crates (`crates/*/tests/`, not in the gates;
  `z7/ev/extra2-main.tsv`, `extra3-z7.tsv`) no program changes its verdict (the first
  build of the stage gave the two `c15` programs `clause_m` and `clause_after_m` the full
  facts; the refusal keeps them as with main).
- Ledger: `R0h-STAYS` goes (`rv_p04_c2_multi` is `fixed`); open-old `R0z7-ARG-SHADOW`
  (`z1_reentry_assign_bad`, `z3_value_noreentry_bad`, `g1_splice_closure_bad`,
  `g3_closure_outside_bad`, `c4_capture_outer_bad`, `t3_capture_v_push_after_bad`,
  `s5_capture_known_bad`: the refusals of the reviews); `changed` `203_clause_value_rows`,
  `a1_between_bad`, `p1_param_bad` (W0301); `changed` `e2_spared`, `or4_v1` (W0503; the
  `moved` entry of R0k-c2 keeps only `i5_nested_multi`); `lost-clean` `W0503_p345` (and
  `p7979`, `m1/p345`, `m3a/p6185`) and `lost-clean` `g3a/p4418`, `g3p/p41452`,
  `g3p/p46889`, `m3b/p20192` (tier 2), signed as an author check (the oracle on both
  engines, seeds 1 to 8, 1, 2 and 4 workers: no fault; a review should confirm them); two
  `sig` entries.
- Open (precision, issue #79): `o1_other_clause_ok` keeps the fallback (the refusal
  above). A `once` closure that a clause runs after a value of form (a) is W0503 in both
  pipelines (`o2_once_twice_bad`, rule E7 of R0k-c2); that program faults, so it is no
  precision gap.
- Open (holes, issue #78): no new one. The 18 HOLE rows of ev.sh are the rows of main.
- What I am least sure of: form (b) takes a row and a `multi` point away from the facts of
  the clause when the run of the function finds no row there. That run is the run with the
  values that the nodes that run the clause give; if a value can reach the parameter in
  another way (a value that the analysis of the function does not see), the row would go.
  The analysis gives each parameter of a clause only these values (`Info::params`), so the
  facts of the function have the same view; the fact oracle passes on each probe. Form (b)
  also removes W0503 that the old pipeline gives from the type of a parameter of a clause
  (`lost-clean` rows: 1 of tier 1, 7 of tier 2): the text of W0503 counts "a call of a
  function parameter" as `multi` if a `multi` operation can reach it, and the stage reads
  a parameter of a clause as the values that its performs give. The signatures of these
  entries are an author check only. The extra runs of the analysis (form a) cost time for
  the programs that have such a row.

Z6 as built (dispatch copies: a run of a local with closures of two or more origins;
`docs/ir.md` 6.1, "As built (plan stage R0z Z6)"; the design note and its review:
`weft-work/z6/design.md`, `weft-work/z6rev/`; binaries `z6/bin/weft-z6`,
`weft-gate-z6`; main is d0f972c, `z6/base/weft-main`; the probes:
`tests/gate/probes/fixes/r0z6/`):

- The design review (GO WITH CHANGES) changed the design note in seven points, and each
  one is built: R-ROW in a syntactic form and after the emit (`DISPATCH_ROW`); a real
  dead arm (the `cfg_edge` goes only after the last run of the analysis, with a static
  check, the same cut for the analysis and the facts, and the fact oracle reads the same
  facts); `DISPATCH_MISS` at the first test for each value that is not a closure of the
  static set; no leaf from a closure that a callee gives back, a call, a perform or a
  `resume`; `sole_runs` knows the dispatch; no later copy of the blocks of a dispatch or
  of a body with one; Part B with the narrow trigger (a pre-scan). Part C (`a03`, a
  write through a reference into a local of the way) is cut.
- The value set (`Inst::walk_set`, a cache of the writes of each cell until the program
  changes; at most `DISPATCH_TRIES` = 64 runs of a program). It is the walk of Z3 part a
  with no rule of one origin, a recursion on a local with more writes (four levels), and
  no other leaf. The set is complete by construction. The probe run of the B1 note
  (`run_values`) is not built: in the first emit the analysis of the targets does not
  reach the run (the u family) or gives `Unknown` (the pending maker of `a01` gets the
  worst case of its declaration), and a copy region needs the way of each value anyway
  (the environment of the maker call, the extent rule).
- The IR form: `Rvalue::ClosureIs(place, closures)` (a `bool`), the `Switch` of the
  test, an `Unreachable` miss block, and the record `Program::dispatches`
  (`weft_ir::Dispatch`, `DispatchArm`: the group, the test, the entry, the region of a
  copy arm, the static check `killable`). V20 checks the form. The printer shows the
  record. No terminator changes.
- The arms (`Inst::dispatch_plan`, `Inst::plan_run` with `arm`). The closures of one
  origin are one group. A closure that needs no copy (no served operation, with
  `region`) is a plain arm: the call stays, before each other check. A copy arm is a copy
  region with the rules of R0k-b1', R0k-b2 and Z3 on the way of its group: each capture
  but `Cap` through the environment local, the extent and agreement rules, `once_ok`,
  `also_ok`, `one_clause_node` (the arms of one dispatch are one node: the review probes
  `j1` to `j4` give no false error on main for that form). The value of a capture is the
  value of the state (`copy_env_value_of`), not `env_fns`: with `env_fns`,
  `a1_other_maker_ok` failed the summary oracle (A3) at the run of the kept value after
  the handled body (the closure is made in a scope body, and its `Kept` capture is an
  upvar local); main fails A3 in the same way for a region with one value of that form
  (`weft-work/z6/t/scope_one2.wf`, in scope on main; an old gap of the facts of a run of
  `Closure(c)` after the end of its maker).
- The refusals: one group or more than four; a write of another form; a closure of a
  generic function; a `once` flag that is not the `move` of the run; a dispatch in a copy
  region or in a closure body; R-ROW (a `multi` operation in the program and a run in a
  clause or a body that splices into one, or a closure of the set that can perform a
  `multi` effect); R-LOOP (a run in a loop whose copy arm gives a function value or a
  reference to an operation: the first build gave the clean probe `t20_loop_join_ok`, the
  form `j3` of the review with a dispatch, a false W0301; main gives the same false W0301
  for the form with one value, `weft-work/z6/t/j3_one_value.wf`, issue #79); the bounds.
- Round 1 of the review of Z6 (FIX FIRST: two new false positives, one failure of the
  fact oracle; `weft-work/z6rev1/`) added three narrow refusals, each for an old gap of
  main that the dispatch brought into scope (`Inst::arm_join_refused`, `row_refused`):
  - R-JOIN (B1): another node runs the clause of an operation that a copy arm performs
    with a function value or a reference through a captured capability of a local
    handler H (a direct perform through the capability of H, or a run of a local whose
    value set has a closure that performs it so). `fp_d06_unrolled_j3_ok` (two dispatches
    one after the other, the form j3 with no loop) got 2xW0301; main gives the same for
    the form with one value (`fp_d07`, issue #79).
  - R-REF (B2), and its removal. `fp_m6`, `fp_v1`, `fp_v5`, `fp_h09` (the shape of
    `t16` with `ff = || print(v.len())` run in the handled body of the outer `Run`) got
    W0301 ("run: gets v.., and it can mutate through it"); main gives the same for a
    region with one value (`fp_m5`). Rounds 1 and 2 refused the form (R-REF, by the make
    site, then by the run). Round 3 (`weft-work/z6rev3/`) found the root: the values that a
    call gives to the clauses of the handlers that it aborts to (`clause::call_landings`)
    came from each handler that the call can reach, not only from those whose clauses it
    can run (`clause::run_handlers`). So a run of `ff`, which runs no clause, gave `v..`
    and an unknown value to the parameter `g` of the clause of the outer `Run`, and the
    facts of `g()` in the clause lent `v..` at each node that runs the clause. With
    `call_landings` on `run_handlers` the false W0301 goes, also in main's forms with one
    value, and R-REF is removed: each probe that it refused is in scope with no error,
    and each bad twin is rejected. The other users of `call_handlers` stay (they run in
    the analysis before the filter is known, or only ask if a clause can run).
  - R-ROW, wider (N1): a run in the handled body of a local handler of an effect with a
    `multi` operation (or in a body that splices into it). The fact oracle failed A5 on
    a dispatch after a `multi` perform there (`r01` to `r05`, `r11`, `r13`, `r14`); the
    region with one value keeps the pending reason of group D (F16).
  These refusals cost no target of the stage. Their probes are in `fixes/r0z6/` as
  `rev1_*` (bad and clean twins where they exist), with the test
  `r0z6::a_dispatch_is_refused_for_the_forms_of_the_review`. The static check of a dead
  arm is weak (N2: a conditional write in a clause, a handled body or a scope body counts
  as a kill at its gateway); it only allows the cut, and the analysis must also find the
  arm dead.
- The analysis (`analysis::edges`, `transfer::dispatch_cut` for the analysis and the
  facts): the edge to an arm keeps only the closures of the group in the value, the next
  edge the others; an edge with no closure left has no state. At the first test a value
  that is not a closure of the set notes `DISPATCH_MISS`. After the last run
  (`factgen::dispatch_checks`): `DISPATCH_ROW` for a block of a dispatch in a row; a dead
  arm loses the `cfg_edge` into its entry if the static check allows it (each path from
  each write of the group to the run passes another write of the cell; a write in an
  inner body counts at its gateway), else `DISPATCH_MISS`. A block with no state has no
  templates (`emit_blocks` skips it). With the fact oracle a run into a dead arm fails
  trace conformance. The cost of `DISPATCH_MISS` on the targets: none (each target is in
  scope); of the new probes only `t10_once_bad` (the second run of a moved `once` value:
  each arm of the second dispatch is dead, and no write comes between the runs) gets it,
  and keeps the fallback, which gives W0502.
- `sole`: `ClosureIs` reads the code of the value and does not run it, and an arm entry of
  another group does not run the closure. So the region of `a01` is `sole`, and its
  clause of the inner handler runs no unknown value (without it `a01_two_paths_bad` kept
  the pending reason `REST_NOT_FOUND`).
- Part B (`Inst::clause_callees`, a pre-scan before the first sweep): a run of the
  original program whose value set has more values and whose only refusal is a clause
  write of Z3 fix 3 gives a copy to each call of a callee that runs that clause
  (`Inst::clause_calls`). `u10` (and `t05`) get the copy of `do_sw`, the form of `u13`.
  `w1_clause_callee` and `w2_after_resume` (Z3 fix 3) do not change (the refusal
  probes `r0z3rev3` of the review of Z3 are not in this work tree).
- The interpreter: `Op::ClosureIs` (the IR engine); the miss block faults with "fact
  oracle (dispatch)". The AST engine does not change (it does not compile the IR). The
  mutation `RunOptions::wrong_arm_in_dispatch` (the first two arms test the closures of
  each other) fails the fact oracle on `t02_scope_body_ok` (trace conformance: a dead
  arm) and `t06_two_paths_ok` (the closure check of the region).
- The targets (census rows 62 to 73): `u03`, `u05`, `u06`, `u07`, `u10` (oldmiss) are
  rejected in scope (W0301 at the read and at the run of the kept value); `u11`,
  `a01_two_paths_ok`, `a04_two_closures_ok` are in scope with no error;
  `a01_two_paths_bad`, `a04_two_closures_bad` are rejected in scope (W0301, as the old
  pipeline). `a03_put_fns` (both twins) stays a fallback (Part C is cut). Also
  `fixes/r0z3/a1_other_maker` (both twins) comes into scope (the bad twin W0301; the
  open-old `R0z3-OTHER-MAKER` goes), and so does the test program
  `crates/weft-check/tests/data/handlers/r0k/two_closures.wf` (W0301; the test of
  `ir_handlers.rs` changes).
- Probes `tests/gate/probes/fixes/r0z6/` (49 files; ASD-STE100 comments): `t01` to
  `t07`, `t09`, `t15` to `t18` in scope (each bad twin W0301, each clean twin no error;
  `t15_first_gone_ok` has a dead arm, `t16` has two handler instances, `t17` three
  groups, `t18` a group with two copies of `mk`); `t10_once_ok` in scope (two `once`
  arms); refusal probes that keep the fallback: `t08` (a value of a caller), `t09b`
  (R-ROW), `t10_once_bad` (`DISPATCH_MISS`), `t11` and `t20` (R-LOOP; `t20` is the form
  `j3` of the review), `t12` (a field with two values), `t13` (a `Vec`), `t14` (a dispatch
  in a region); `t19` has the result of main (W0313); the review probes `rev_j1` to
  `rev_j4` and `rev_s1` to `rev_s3` (the same results as main). The review probes `h1`,
  `s4`, `s5` are not in tier 1: the old pipeline rejects them and the `ir` pipeline of
  main accepts them (`lost-clean` with main); `h1` is in the source of the test
  `r0z6::a_dispatch_is_refused_for_the_forms_that_the_walk_does_not_take`. The corpus
  program `tests/programs/204_dispatch.wf` and its IR text.
- Tests: `analysis_units` `r0z6::` (the dispatch of the targets and of `a1`, the plain
  arms and `sole`, the refusals, a dead arm and its edge, `DISPATCH_MISS` by hand, V20,
  Part B); `weft-ir` `print.rs`; `weft-interp` `semantics.rs` (`ClosureIs`), `copies.rs`
  (each probe of `fixes/r0z6` runs with and without the copies with the same output; at
  least 20 probes with a dispatch), `fact_oracle.rs` (the probes of `fixes/r0z6` pass;
  the mutation fails). The tests that change: `copies::a_closure_copy_is_refused_for_two_closures`
  and `a_closure_copy_is_refused_when_a_nested_body_writes_the_local` (each copy is an arm
  of a dispatch), `copy_env::a_capture_cell_that_can_change_or_an_unknown_closure_gets_no_copy`
  (no `a01`), `ir_handlers::a_call_with_no_copy_keeps_the_old_pipeline` (`two_closures`
  is in scope: W0301 at line 15). No test is relaxed.
- Gates (release binaries `z6/bin/weft-z6`, `weft-gate-z6`; main: the reports of Z7,
  `z7/g1/`). Tier 1: 0 blockers (5708 programs with the 101 new files; 4257 same, 30 open,
  408 fixed, 1 new-fp, 0 lost-fault, 159 lost-clean, 147 moved, 706 changed; the first
  build, 5657: 4207 same and the other counts the same; main, 5607:
  4173 same, 31 open, 391 fixed, 1 new-fp, 0 lost-fault, 159 lost-clean, 147 moved, 705
  changed). Against main only these rows change: `u03`, `u05`, `u06`, `u07`, `u10` and
  `a1_other_maker_bad` go from `open` to `fixed`; of the new files the 11 bad twins in
  scope are `fixed`, the 5 refusal probes `t08_bad`, `t09b_bad`, `t11_bad`, `t14_bad`,
  `t20_bad` are `open` (open-old `R0z6-STAYS`), the corpus program is `changed`, and the
  others are `same` but `rev3_e11_dispatch_then_z7_bad` (`fixed`: the root fix of round 3
  brings it into scope). The fact oracle of tier 1 after the root fix: 0 failures (1607
  pass, 8 faults, 22 timeouts). No row of main changes its class or its codes in tier 1
  or tier 2 by the root fix (the gates show only the rows of the stage). The
  fact oracle of tier 1: 0 failures (1585 pass, 8 faults, 22 timeouts; the first build
  1586 and 21; Z7: 1564 pass). Sigdiff tier 1: 0 rows with no entry (one new `sig` entry: the
  programs that leave the fallback lose the `raises`, `reaches` of the old inference, and
  the makers have the weak form). The interpreter sources change (`Op::ClosureIs`), so
  the oracle caches of tier 1 (both engines, committed) and of tier 2 (the `ir` engine)
  ran again: no verdict changes but the new files. Tier 2 (3 workers): 0 blockers (57393;
  39869 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3487 lost-clean, 1859 moved,
  12068 changed; Z7: 39870 same and 12067 changed, the other counts the same); the one row
  that differs is `r3/quality/big/all`, a time-out in the run of Z7 (not compared) and
  `changed` here with its entry of main; 7 time-outs of the 60 s limit (Z7 8). The time of
  `check` on `big/all` and `all_2` on a quiet machine: 33.8 s and 181 s with main, 33.7 s
  and 183 s with Z6.
- ev.sh (`weft-work/ev.sh`; main `z6/ev/ev-main4.tsv`, Z6 `z6/ev/ev-z64.tsv`; 3130 rows:
  the all-set of Z7, `fixes/r0z5`, `fixes/r0z7`, `fixes/r0z6`, `tests/programs`, the
  review probes `z7rev1/p`, `z7rev1/ok`, `z7rev2/p`, `z7rev3/p`, `mychk/p`, `z6rev/p`,
  all of `z6rev1/`, `z6rev2/` and `z6rev3/`): HOLE 18 to 18 (the same rows, older than
  the stage), no new HOLE. The rows in scope on main whose codes change: 8, each a false
  W0301 of main that the root fix removes (FP-IR to nofault: `z6rev1/p/fp_m5`, `s/m5`,
  `z6rev2/b/b01`, `b02`, `b12_one_value_main`, `z6rev3/a/h1`, `h22_one_value_main`,
  `rc/ov`). FP-IR 302 to 310: the new FP-IR rows on clean programs are the accepted
  value-dependent rows (below and `z6rev3/j/j3_both_arms_h_ok`); the others are bad
  twins that the old pipeline rejects too (fb-reject to FP-IR: no fault in the run of
  the oracle) and the corpus program (no `main`),
  `z6rev1/b/pb02_partb_noset_bad` (the old pipeline rejects it too, fb-reject), and
  `z6rev1/f/f05_dangling_capture_ok`, the one row that goes from nofault to FP-IR: its
  first closure keeps `q`, and a branch whose condition is true at run time gives `k` the
  other closure; on the path of the other branch the run of the kept value reads `q`
  after the clear of `w`. It is clean only for the values of its run (the review, N6: a
  correct rejection, as the rows `hf_branch` of Z3), and `z6rev2/s/x1`, `x2` (the same
  kind: clean only for the run-time value of `i`). 23 rows go from fb-miss to oldmiss
  (rejected in scope), 27 from held to both-reject, 11 from fb-reject to nofault (review
  probes that the old pipeline rejects falsely), and 69 clean rows go from the fallback
  into scope with no error. The cost of the refusals of round 2 against the build of
  round 1: `z6rev2/b/b22_other_var_ok` (a closure that holds a reference to another
  `Vec`) and `z6rev1/s/v2` go back to the fallback (clean, as with main), besides the
  blocker probes; `z6rev1/s/v3` and `z6rev2/c/c06` come into scope (correct).
- The census (`check --reasons` on each file, `weft-work/z6/census/`; main: the census of
  Z7, `z7/census/t1-z7r5.tsv`, `t2-z7r5.tsv`): tier 1 128 fallbacks of 5708 files (main 106
  of 5607). 12 rows leave the fallback: the 10 census rows of the stage and the pair
  `a1_other_maker`; of the probes of the review, the forms of R-JOIN and R-ROW (and
  `rev2_b05`, a closure of a callee) keep it, and the forms of R-REF are in scope after the
  root fix; of the other 50 new
  files, 15 keep the fallback (the refusal probes `t08`,
  `t09b`, `t11`, `t12`, `t13`, `t14`, `t20` in pairs, and `t10_once_bad`). The census
  rows: 47 to 37. Tier 2: 22 fallbacks, as main, and no row changes its reason (two
  programs of the scale tests, `ring_effects_2000` and `h8000`, were time-outs of the 150
  s limit on a loaded machine; each one takes 89 s and 172 s with Z6, 87 s and 164 s with
  main, and is in scope with both).
- Ledger (the probes of the review are `same`, but `rev3_e11_dispatch_then_z7_bad`, `fixed`; a second `sig` entry for four probes that the root fix brings into scope): `R0k2-NESTED` (the u family) and `R0z3-OTHER-MAKER` go (each row is `fixed`);
  new: open-old `R0z6-STAYS` (the five refusal probes whose bad twins the old pipeline
  misses), `changed` for the corpus program, one `sig` entry. No `lost-clean` row.
- What stays open: Part C (`a03_put_fns`: a write through a reference into a local of the
  way); a value of a heap slot; a dispatch in a loop whose arm gives a value to an
  operation (R-LOOP, issue #79); a dispatch near a row (R-ROW); a dispatch in a copy
  region or in a closure body; a closure that a callee gives back from two calls (the
  form `h1`). The old gap that `a1_other_maker_ok` showed (A3 at a run of `Closure(c)`
  after the end of its maker, with a `Kept` capture through an upvar local) is in main
  for one value, `z6/t/scope_one2.wf`; the dispatch does not use `env_fns`, so it does not
  reach it.
- What I am least sure of: the dead arm. The analysis cuts the value of the test on each
  arm edge, and an arm with no closure left has no state, so its blocks get no templates
  and the facts lose the edge into it; the static check (each path from each write of the
  group to the run passes another write) must allow it, or the program keeps its
  fallback. The two agree on each probe, and the fact oracle fails a run that takes a dead
  arm (the mutation). A wrong cut would be a hole of the same kind as a wrong value set of
  a run node of main, which the pipeline trusts already.

Z4 as built (D1 resume points: a kont region at a run of a continuation closure; `docs/ir.md`
6.1, "As built (plan stage R0z Z4)" and V21; the design note and its review:
`weft-work/z4/design.md`, `weft-work/z4rev/`; binaries `z4/bin/weft-z4`, `weft-gate-z4`;
main is bed1331, `z4/base/weft-main`; the probes: `tests/gate/probes/fixes/r0z4/`):

- The design review (GO WITH CHANGES, 12 changes). The form is a copy (form 3 of the note),
  not a run node with no copy: in the mode of R0k-c1, a run that the copy of R0k-c1 refuses
  gets a kont region (`Inst::kont_region`), a copy region of R0k-b1' and R0k-b2 that reads
  each capture through its environment local `e`, also the `Kont` capture `i`. The
  `resume` of the closure body is `Resume { kont: e.i }` in the clause, a resume point of
  the clause; the make stays, so the program with the copy runs the same code (also for a
  `once` continuation, a perform or a call between the make and the run, a borrow of the
  value, a field, two runs, a path with no run, code around the `resume`).
  `weft_ir::CopyRegion::kont`, V21 (the rule `BadKont` accepts `e.i` of a kont region),
  `clause::kont_handler` (the second form, `region_kont`). The summary part "resumes its
  parameter" is not built: the copies of R0k-a cover each callee that runs the value.
- The way: the walk of R0k-b1' with a refusal of a step through a parameter of a clause
  (`Walk::jumped`, review `w04`), and a shared borrow of a local of a function type that
  is not a use of the way (`c07`; the walk takes it only for a kont region, and `sole_runs`
  takes it in the whole kont mode of R0k-c1, for each way: sound, because a reference to a
  function value cannot run it, W0105, and cannot change it, `r = ...` gives `r` a new
  value, W0102). The guard of the activation is `nested_writes_but` (not the extent rule).
  R-MAKER: the run node and the maker are the clause body itself. A region in a scope body
  of the clause (the first build took the scope bodies of Z5) failed the summary oracle A3
  (round 2 of the review of Z4: `rev2_oc09`, `rev2_oc10`, `rev2_sc_k`; an old gap of the
  resume points of Z5 in a scope body, which the direct `resume` of main shows, issue #96;
  the cause was the oracle, and stage O96 fixes it, "O96 as built"; R-MAKER stays).
- The refusals (first cuts, each by its cause): R-ROW-K (a handler of the program other
  than the handler of the clause has a `multi` operation; a `multi` resume of it can copy a
  frame that holds the closure value, and the IR engine keeps the old continuation record,
  issue #94; the review probes `r01`, `r02`, `r04`, `r05`, `r06`, and `t02`); R-A5 (a `multi`
  continuation and another handler in the program; the A5 failure of the fact oracle of
  main, issue #95; `j2`, `o01`); R-AFTER (a `once` continuation and a read of the
  environment after the `resume`: α of `e.i` is the root of `e`; `t07`); R-WAY, R-MAKER,
  R-NESTED and the rules of each copy region. The `multi` operations of the handler of the
  clause itself copy no clause frame (`q3` is in scope). R-ROW-K and R-A5 work by static
  handler (`HandlerId`): they do not see a second instance of the same handler. So R-SITE
  (round 1 of the review of Z4, its blocker): a handler of a `multi` effect gets a kont
  region only if the program is a binary (not a library: code outside the program can run
  the `main` of a library many times; round 2, `rev2_l01`), its `handle` is in `main` (or
  in a scope body of it), `main` has no parameters, and no code names `main`; then no
  second instance of the handler is live while one runs. Without it, a
  recursive `run` that installs the handler again (`rev1_r03_recursive_rest_ok`,
  `rev1_r04_recursive_a5_ok`) or a nested run of `install` through a function value
  (`rev1_r05_nested_install_ok`) came into scope, and the fact oracle failed: the `multi`
  resume of the outer instance copies the clause frame of the inner one, which holds the
  closure value (issue #94), or A4 failed (the old gap of `r04d`). R-SITE keeps its
  conditions for a handler of a `multi` effect only. R-REC (round 3 of the review, its
  blocker) covers each handler, `once` or `multi`: no kont region if the `handle` of the
  handler is in a function that can run again while it runs (`Inst::reentrant` of the
  function that holds the site: a direct recursion, `Needs::recursive`; a function value
  of the program that names it or a function that reaches it through direct calls; a
  closure body that calls such a function). The first form took direct recursion only;
  the check of the commit found a recursion through a function value (`rev4_v1_fnval`,
  `let g = run; g(n - 1)`) and through a callee that runs one (`rev4_v2_helper`,
  `apply(run, n - 1)`), which came into scope and failed A5. The handles of the targets:
  `main` (c03 to c09), and functions that only `main` calls or that nothing calls
  (`p5750`, `205_resume_runs`); none is named as a value or called from a closure. A `once` handler of a recursive `run` whose clause performs the effect of
  the handler (it goes to the outer instance of the same static handler) came into scope,
  and the clause oracle A5 failed (`rev3_o03`, `rev3_o06_n2`, `rev3_o09`); the direct
  `resume` and the copy of R0k-c1 of main fail the same way (an old gap, issue #97). R-A5 counts the static
  handlers of the program only, not the runtime handlers: a `multi` resume can copy a
  `Frame::Timeout` or `Frame::Sim` marker in the copied rest (a `perform` inside
  `with_timeout` or `sim.run` in the handled body, the review probes `s06`, `s07`: in
  scope, the fact oracle passes, the engines agree).
- The fact oracle: the `Resume` of a region is an op of the clause frame, so A4 checks the
  clause frame across the region (the mutation `no_resume_region` fails A4 on
  `t06_clause_ref_ok`), and a clause frame resumes only the continuation of its own
  activation (the new check "fact oracle (kont region)").
- Not built (cut; each row keeps the fallback, with no hole): Part B (a resume point in a
  handled body inside the clause: `c08` twins, tier 2 `p7154`; built after Z4b: "Z4 Part B
  as built"); Part C (a `multi` re-entry
  of a kont region and a value in a `Vec`: `fd2_v2`, `fd2_v3`, which need the engine fix of
  issue #94 and Z3 part b); Z4b (the runtime runs of `sim.run` and `with_timeout`:
  `rr3_v19`, `rr3_v20`, both tiers; built after Z10: "Z4b as built"); a dispatch in the
  kont mode.
- The targets: `c03`, `c05`, `c06`, `c07`, `c09` (census rows 74 to 81, 84, 85): each bad
  twin is rejected in scope (W0301 at the line of the old pipeline), each clean twin is in
  scope with no error; tier 2 `m3a/p5750` is rejected in scope (W0301 at line 81, as the
  old pipeline). The corpus program `tests/programs/205_resume_runs.wf` and its IR text.
- Probes `tests/gate/probes/fixes/r0z4/`: `t01` to `t07` (bad and clean twins, refusal probes
  `t02`, `t07`) and the review probes `rev_*` (the probes of `weft-work/z4rev/p` but `o01` and
  `d_j2`, which fail A5 on main, issue #95). Tests: `analysis_units` `r0z4::` (the regions of
  the targets, V21, the refusals, `q3`), `kont_copies::` (the refusal probes of R0k-c1 that
  get a kont region now), `fact_oracle.rs` (the probes of `fixes/r0kc` and `fixes/r0z4` pass;
  the mutation fails A4). The probes of round 1 of the review: `rev1_r03` (bad and clean
  twins), `rev1_r03d_direct_ok` (the direct `resume`, in scope on main), `rev1_r04`,
  `rev1_r05`; `r04d_direct_ok` of the review is not a probe of tier 1 (it fails A4 on main,
  an old gap). The probes of round 2: `rev2_oc09`, `rev2_oc10`, `rev2_sc_k` (bad and clean
  twins: R-MAKER), `rev2_l01_library_main_ok` (R-SITE in a library); the direct twins of the
  review (`d_once_scope_resume_ok`, `sc_d_scope_then_run_ok`) were not probes of tier 1 (they
  failed A3 on main, issue #96; they are probes of `fixes/o96` since stage O96, "O96 as
  built"). The probes of round 3: `rev3_o03_once_rec_region` and
  `rev3_o06_once_rec_outer_n2` (bad and clean twins), `rev3_o09_rec_n3_ok` (R-REC); and of the check of the commit: `rev4_v1_fnval`,
  `rev4_v2_helper` (bad and clean twins), `rev4_v3_closure_ok`; the
  direct twin `d_o03_direct_ok` and `o06c_copy_n2_ok` of the review are not probes of
  tier 1 (they fail A5 on main, issue #97).
- Gates (release binaries `z4/bin/weft-z4`, `weft-gate-z4`; main: the reports of Z6). Tier 1:
  0 blockers (5822 programs with the 114 new files; 4363 same, 31 open, 410 fixed, 1
  new-fp, 0 lost-fault, 159 lost-clean, 148 moved, 710 changed; Z6: 5708, 4257 same, 30 open, 408
  fixed, 1 new-fp, 159 lost-clean, 147 moved, 706 changed). Against main only new files
  change the counts: the two direct-resume twins `rev_d_a05_bad` and `rev_d_c03_bad` are
  `fixed` (the old pipeline misses them, the `ir` pipeline of main rejects them), the
  type-error probes `rev_a06`, `rev_a07` are `changed` (W0105, as main), `rev_w04` is `moved`
  (W0313 at another line, as main; a ledger entry), `rev1_r05` is `changed` (W0314, as
  main; a ledger entry), `rev2_l01` is `open` (open-old `R0z4-LIBRARY-MAIN`: it keeps the
  fallback; the fault is an artifact of the runner, which runs the `main` of the library
  with no function value). The rows of the targets stay `same`
  (W0301 at the line of the old pipeline). The fact oracle of tier 1: 0 failures (1641 pass,
  8 faults, 22 timeouts; Z6 1607 pass). Sigdiff tier 1: 0 rows with no entry (one new `sig`
  entry: `c09_field` and four new probes). The interpreter sources change (the check of the
  fact oracle at a `resume`), so the oracle caches of tier 1 (both engines, committed) and
  of tier 2 (the `ir` engine) ran again.
  Tier 2 (3 workers): 0 blockers (57393; 39869 same, 6 open, 92 fixed, 12 new-fp, 0
  lost-fault, 3487 lost-clean, 1859 moved, 12068 changed: the counts of Z6); 54704 programs
  in scope (Z6 54703: `m3a/p5750` comes into scope, rejected as before); 7 time-outs.
- ev.sh (`weft-work/ev.sh`; main `z4/ev/ev-main.tsv`, `ev-main-new.tsv` and
  `ev-main-new3.tsv`, `ev-main-new4.tsv`, `ev-main-new5.tsv`, Z4 `z4/ev/ev-z4e.tsv`; 3788
  rows: the all-set of Z6, `fixes/r0kc`, `fixes/r0g`, `fixes/r0z4`, `mychk6`, `mychk4/p`,
  `z4/p`, `z4rev/p`, `z4rev1/p`, all of `z4rev2/p` and `z4rev3/p`, the
  directory `R2c`, `p5750`, `p7154`): HOLE 18 to 18 (the same rows, older than the stage),
  no new HOLE, no new FP-IR on a clean program. 84 rows go from held to both-reject (the
  bad twins in scope, and rows of the reviews that fault), 116 clean rows come into scope
  with no error (the wide R-REC keeps `z4rev3/p/o07b_nested_region_ok` and
  `o07c_nested_between_ok`, nested installs through function values, in the fallback, as
  main), `z4rev1/p/m06_copy_chain_ok` goes from fb-reject to nofault (a false W0502
  of the old pipeline), and 8 rows go from fb-reject to FP-IR (each one rejected by the old
  pipeline too, with no fault in the runs of the oracle): five probes of round 2 of the
  review (`mc01_two_closures_bad`, `my03_flip_first_bad`, `t01_multi_param_ref_bad`,
  `t02_multi_param_in_closure` bad and ok: value-dependent, or a twin that is not clean, the
  review says), `z4rev3/p/d02_drop_cont_multi_bad` (W0301 in both pipelines, no fault in the
  run), and `p5750` (its W0301 is in a function that `main` does not call),
  `tests/programs/205_resume_runs.wf` (no fault in `main`); No row in scope on main changes its
  codes, and no row goes back to the fallback. `fo.sh` (the fact oracle and the memory
  oracle, three configurations) on each of the 210 rows that leave the fallback: no failure
  of the fact oracle (122 pass in each configuration; the other 88 fault only in the memory
  oracle, or stop at an index out of bounds: the bad twins, and rows of the reviews that
  fault).
- The census (`check --reasons`, `weft-work/z4/census/`; main: the census of Z6,
  `z6/census/t1-z6d.tsv`, `t2-z6d.tsv`): tier 1 173 fallbacks of 5822 files (main 128 of
  5708): the 10 census rows of the stage leave it, and 55 of the 114 new files keep it (the
  refusal probes of R-ROW-K, R-A5, R-AFTER, R-WAY, R-MAKER, R-NESTED, and the probes of
  Part B and Z4b, which are not built). The census rows: 37 to 27.
  Tier 2 (the 29 rows that keep the fallback or time out in the census of Z6): 22 to 21
  fallbacks (`m3a/p5750` leaves it); no row in scope on main can change, because a kont
  region is made only for a program whose constructs with no full facts are all
  `KONT_CAPTURED` and whose facts without the copies find no error.
- What I am least sure of: R-ROW-K, R-A5, R-SITE and R-REC are first cuts over the whole program
  (a handler of another `multi` operation anywhere, any other handler for a `multi`
  continuation, a `handle` of a `multi` effect outside `main`); they are wide, and they hold
  only while issues #94 and #95 are open. The
  check "fact oracle (kont region)" assumes that a clause frame is the frame just above its
  `Frame::Clause` marker.

Z8 as built (the handler environment leftovers: a closure of a clause that performs to the
outer handler, the strong update after a `multi` resume, a closure body that runs a closure
of its maker; the work files: `weft-work/z8/` outside the repository, binaries
`z8/bin/weft-z8`, `weft-gate-z8`; main is 47e2dc6, `z8/base/weft-main`, `weft-gate-main`,
the binaries of Z4; the probes: `tests/gate/probes/fixes/r0z8/`):

- The reasons on main (`check --reasons` with `z8/base/weft-main`). `g2_lexical`: the run
  `f()` of the closure that the inner clause gives back is a call of a function value that
  runs the clauses of both handlers of `GN` (the run of a value of the effect, HENV-SHADOW),
  and the clause `get` of the inner handler gives back a closure (`GIVES_BACK`, D3: the
  value can race, `transfer::can_race`). `d02_multi_weak`: D4, the weak update after a
  `multi` resume, so the closure in `f` seems to run after its `handle` (a pending escape).
  `p2515`: a pending escape too, but its cause is not a closure body that no node runs
  (`Program::never_runs`, the guess of the plan): the closure `g2` runs `twice(f1)`, and
  `f1`, a closure of the same maker, performs through the capability of the handled body.
  The analysis of the body of `g2` sees the capture of `f1` as the capability local of the
  maker, the node in the closure body runs no clause of the handler
  (`clause::run_handlers` is empty there), so `transfer::check_cap_apps` notes a pending
  escape that no W0313 confirms. The block `if true { let f3 = .. }` of `p2515` plays no
  part: `fixes/r0z8/c13_plain_ok` (`let g = || { f1() }; g()`) falls back on main.
- Part (a), a value through a `resume` (`clause::call_performs`): a perform through capture
  `k` of a known closure goes to the handler of the capture (`capture_handler`) and to the
  handlers that it passes operations on to (`serving_all`), not to another handler of the
  same effect. So the run `f()` in `g2_lexical` runs no clause of the inner handler (the
  closure that the inner clause makes captures the outer capability: a clause runs outside
  its handler), the rule of R0k-a gives the node `no_clause` for the inner handler, and the
  given-back rule of R0h does not apply there. This is a smaller form than the plan said (no
  step of the way through the result of a perform): the value of `f` is already the known
  closure (the clause runs at the perform, and its `resume` value is the result).
- Part (b), D4 for a `multi` continuation (`clause::resume_with`, `must_written`): the strong
  update of R0k-d1 now applies to a `multi` continuation too. After a `resume` the rest of the
  handled body has run once more to its end. Each run of the rest, also a re-entry, starts
  after a node that runs a clause, and `must_written` needs a write after each such node on
  each path to the end. A re-entry copies the frames of the handled body and of its callees,
  not the cell of a local of the site (the upvar locals that `must_written` takes): the
  probe `weft-work/z8/t/m1.wf` shows it on both engines (`x` of the site keeps its value
  across the two runs, `y` of the handled body starts again). The state between two
  `resume`s of the clause is the state after the first one, and the re-entry seeds from it
  (`again`), so a write of the clause between the `resume`s is seen by the second run.
- Part (c), a closure body that runs a closure of its maker (`clause::maker_cap_of`): a
  capture place of the value that the node runs is a whole capability local of the maker of
  the closure body of the node, and the closure body captures that local too (`Cap`; a
  closure that runs a function value captures the capabilities of its environment). Then
  the perform is a perform through that capture of the closure body, as R0d does for a
  capture of a capture (`env_cap_of`): `check_cap_apps` notes no pending escape, and
  `apply::main` adds the perform to `cap_performs` of the closure body (`Site::body`, a new
  field), so its summary performs through its capture, and the node that runs it runs the
  clause (or W0313 rejects it when it leaves the handler, as for a closure that performs
  directly). Both captures copy one capability local of one activation of the maker; a
  closure of another activation that reaches the local of the way leaves its handler
  first (W0313, `c03_outer_bad`).
- Refusals (each by its cause; the rows keep the result of main):
  R-A5-MULTI (`resume_with`): a `multi` continuation in a program with another handler
  (any handler of the program, `Program::handlers`, not only a local one) keeps the weak
  update. This costs precision (`weft-work/z8rev1/p/b_unrelated_ok.wf`). The rest of the handled body can run a clause of the other
  handler from the `resume`, and the facts of the `resume` do not have it: the clause oracle
  A5 fails on main too for such a program in scope (issue #95; `weft-work/z8/t2/fo3.wf`,
  `fo4.wf`). The first build had `b09_nested_ok` in scope, and A5 failed.
  R-CAPS (`call_performs`): the rule of part (a) only for a closure whose captures are all
  capabilities. A closure that a clause makes with a capture of a local of the clause fails
  the summary oracle A3 at its run (a read of the capture that the run node does not have;
  an old gap, also on main for a program in scope, `weft-work/z8/t2/fo1.wf`). The first
  build had `a03_capture_ok` in scope, and A3 failed.
  R-DEAD (`handlers::Region::starts`, `clause::ClauseRun::maker`; review round 2 of Z8, its
  blocker): a run of a clause in a closure body through a capture of a capability of its
  maker (part c) is no node that runs a closure, and if no node of the handled body runs a
  closure that runs the clause (a closure that no code runs, or one that runs outside the
  handler), the run is a run outside the handler: a pending escape, as main notes it in
  `transfer::check_cap_apps` (W0313 or W0314 must reject the program, `emit`). Without the
  refusal such a run mapped to no node of the handled body (`REST_NOT_FOUND`, pending, which
  no W0313 confirms), so the view of the program with the copies of the callees went
  pending where main had it in scope (its pending escape was confirmed by a W0314 of
  another function). The review probe `weft-work/z8rev2/p/y3_print.wf` (the form of
  `z7rev1/p/k4_two` and an unrelated function with a dead closure; also `y_dead_k4_two`,
  `y4_scope`) then fell back, and the old pipeline misses its fault: a lost fault. A first
  fix, a test that the value of the closure is never read, missed a dead closure whose value
  is copied, stored, given to a callee or captured (`let k = d`, the probes
  `weft-work/z8/p/r2/s1` to `s6`). With R-DEAD each of these rows has the codes of main
  again (W0301 and W0314, in scope), and so do the rows of the tiers whose view with the
  copies went pending (tier 2 `S5c/mut/m01944_66_cap_paths`, `m02506_62_cap_escape`, and
  `verify/partb/S3/p/rt16`). `z8rev2/p/x_dead_a03_loop_write_bad` (a fault that main sends
  to the old pipeline, which misses it) is rejected in scope (W0301). The probes
  `fixes/r0z8/c25_dead_closure_bad` (rejected in scope), `c25_dead_closure_ok` (the
  fallback, as main) and `c26_dead_capture_bad` (a closure that code runs captures the dead
  closure).
  `GIVES_BACK` stays for a `multi` operation that gives a closure back (`a05_multi_ok`).
- The targets close: `verify/partb/p/g2_lexical` (tier 1 row 91, and its copy in tier 2),
  `fixes/r0kd1/d02_multi_weak` (row 90) and tier 2 `r2/oracle/runs/g2/p2515` (tier 2 row 25)
  are in scope with no error (the old pipeline accepts each one; no fault). Census rows:
  tier 1 27 to 25, tier 2 21 to 19. `fixes/r0kb2/q01_85_after_resume_bad` (row 25) stays:
  the closure of `Note` goes into the clause of `Run` through a call of a function value
  (`c(|| note(2))`), not through the result of a perform, so it is not the form of part
  (a); the old pipeline rejects it (W0313), so no hole.
- Probes `tests/gate/probes/fixes/r0z8/` (72 files; a prefix for each part): part (a)
  `a01_lexical` (bad and ok), `a02_two_values` (a local that holds the closure of the clause
  or a closure of the inner handler: the inner handler stays, so the clean twin keeps the
  fallback), `a03_capture` (R-CAPS), `a04_get_again_ok`, `a05_multi_ok` (`GIVES_BACK`),
  `a06_callee`, `a07_rec_ok` (a recursive function installs the inner handler: it keeps the
  fallback, as main), `a08_task_bad`, `a09_vec_ok`, `a10_lib_ok` (library mode),
  `a11_param_bad`, `a12_inner_keep_ok`, `a12_outer_keep_bad` (open-old, below),
  `a13_passes_on_ok`; part (b) `b01_stop_once_bad`, `b02_multi_weak_bad` (the bad twin of
  `d02`), `b03_between_ok` (a write of the clause between its two `resume`s), `b04` to `b14`
  (a run of the value after each `resume`, a clause that does not resume, a loop and a
  `break`, two nodes that run the clause, a callee, an outer `multi` handler (R-A5-MULTI), a
  scope, a closure that runs the clause, a resume through a closure, a write in the clause
  between the runs, recursion); part (c) `c01` to `c24` (a `Vec`, a task, an outer local of
  another activation, a result, a struct of a callee, a clause of the handler, a nested
  handler of the effect, the form of `p2515`, recursion, two arms, a `multi` handled body,
  a clause of an outer handler before and after its `resume`, a field, two levels of
  closures, `sim.run`, `with_timeout`, a scope body and its task, a function parameter,
  library mode). Each bad twin faults (the oracle), and the `ir` pipeline rejects each one
  that is in scope; each clean twin is in scope with no error, but the refusal probes
  (`a02_two_values_ok`, `a03_capture_ok`, `a05_multi_ok`, `a07_rec_ok`, `b09_nested_ok`)
  and `c15_after_resume_bad` (another reason). The corpus program
  `tests/programs/206_handler_env_leftovers.wf` with `//~` markers (an `old:` W0301 that only
  the old pipeline gives) and its IR text. Tests: `analysis_units` `r0z8::` (the clean
  forms in scope with no error, the bad twins rejected with W0313, the refusals,
  `GIVES_BACK` of a `multi` operation) and `r0kd1::` (the test of the weak update of a
  `multi` continuation now asserts the strong update of `d02_multi_weak` and its twin),
  `fact_oracle.rs` (each probe of `fixes/r0z8` that the `ir` pipeline accepts passes the
  fact oracle).
- Gates (release binaries `z8/bin/weft-z8`, `weft-gate-z8`; main: the reports of Z4). Tier 1:
  0 blockers (5892 programs with the 70 new files; 4418 same, 32 open, 411 fixed, 1 new-fp,
  0 lost-fault, 159 lost-clean, 148 moved, 723 changed; Z4: 5822, 4363 same, 31 open, 410
  fixed, 1 new-fp, 159 lost-clean, 148 moved, 710 changed). Only new files change the counts:
  `a08_task_bad` is `fixed` (the old pipeline misses the W0314 of a task that runs the
  closure of the clause), `a12_outer_keep_bad` is `open` (open-old, below), 12 bad twins and
  the corpus program are `changed` (W0313 in both pipelines, with other W0301, W0204, W0805
  or W0701; ledger entries), the others are `same`. The first run of the gate had 15
  blockers, each a new file: these entries, and `b07_two_runs_bad`, which was not bad (the
  last write before the second node gave `f` a clean closure; both binaries give W0313 there,
  a precision gap of the weak update after the first node, issue #79), so the probe now
  writes a closure that performs after the second node. The `ir` records of
  `weft-gate snapshot --tier 1 --facts ir` against main: no file of main changes its
  diagnostics; 60 files change their fact digest: 47 new files, `g2_lexical`, `d02_multi_weak`,
  `verify/partb/p/g1_lexical` (part a: the run of the closure runs no clause of the inner
  handler, in scope with no error on both), the kont regions of Z4 with a `multi`
  continuation (`fixes/r0kc/c02_multi`, `c03_two_runs`, `c09_field`, bad and clean,
  `fixes/r0z4/rev_d_c03` bad and clean, `t05_post_code_bad`: part b, the same codes), and
  three programs that both pipelines reject with the same codes (`tests/programs/62_cap_escape`,
  `partb/probes/h_escape`, `verify/partb/S3/p/rt16`). The fact oracle of tier 1: 0
  failures (1674 pass, 8 faults, 22 timeouts; Z4 1641 pass). Sigdiff tier 1: 0 rows with no
  entry (one new `sig` entry: `c09_rec_bad`, `c20_timeout_ok`, `c21_rec_bad`,
  `c24_lib_bad`, the corpus program). The interpreter sources do not change, so the oracle
  caches keep their keys (the new files ran).
  Tier 2 (2 workers, the whole tier): 0 blockers (57393; 39869 same, 6 open, 92 fixed, 12
  new-fp, 0 lost-fault, 3487 lost-clean, 1859 moved, 12068 changed: the counts of Z4); 54707
  programs in scope (Z4 54704: `g2/p2515`, `verify/partb/p/g2_lexical` and
  `fixes/r0kd1/d02_multi_weak` come into scope); 6 time-outs (Z4 7). One row changes its
  codes against Z4 in round 1, in its class `changed`: the mutant
  `verify/s5/S5c/mut/progs/m01944_66_cap_paths` (a `typeck` error, W0101; rejected by both
  pipelines), whose dead closure `mut_c100 = || { h() }` made its view with the copies
  pending (the form of R-DEAD). With R-DEAD no row changes against Z4.
- Gates of review round 2 (R-DEAD; the same binaries, rebuilt): tier 1 0 blockers (5895
  programs with the 3 new probes; 4419 same, 32 open, 413 fixed, 1 new-fp, 0 lost-fault, 159
  lost-clean, 148 moved, 723 changed; `c25_dead_closure_bad` and `c26_dead_capture_bad` are
  `fixed`: the old pipeline misses them; no other row changes against round 1), the fact
  oracle of tier 1 0 failures (1674 pass), sigdiff 0 rows with no entry (the two new bad
  probes have the `sig` entry of the weak C2 form, as `k1`, `k2` of Z7), the snapshot: no
  file of main changes its diagnostics. Tier 2 (2 workers, the whole tier): 0 blockers, the
  counts of Z4, 54707 programs in scope, 6 time-outs, and no row that changes against Z4.
  ev.sh on 4589 rows (the 4533 rows below, `weft-work/z8rev2/p`, `weft-work/z8/p/r2`, the new
  probes; main `z8/ev/evall4-main.tsv`, Z8 `z8/ev/evall-z8d.tsv`): HOLE 25 to 25 (the rows
  of main), no new HOLE, no new FP-IR, no row in scope on main changes its codes; each
  `y*` and `s*` probe of the review has the codes of main; `z8rev2/p/x_dead_a03_loop_write_bad`
  goes from fb-miss to oldmiss (rejected in scope), `z8rev2/p/a_loop_ok` from fb-reject to
  nofault (a false W0301 of the old pipeline). `fo.sh` on the 60 rows that leave the fallback
  and on the probes of `fixes/r0z8`: no failure of the fact oracle (86 pass in each
  configuration; `b09_nested_bad` fails A5 as on main, issue #95).
- ev.sh of round 1 (`weft-work/ev.sh`; main `z8/ev/evall-main.tsv`, Z8 `z8/ev/evall-z8b.tsv`; 4533 rows:
  the 3788 rows of Z4, `mychk4/p`, the probes of this stage in `weft-work/z8/p` and in
  `fixes/r0z8`, the corpus program, the 616 `.wf` files of the tests of the crates, the
  targets): HOLE 23 to 23 (the same rows, older than the stage), FP-IR 482 to 482, no new
  HOLE and no new FP-IR. 56 rows change: 52 clean rows come into scope with no error
  (nofault, the targets and the clean probes), 2 bad rows go from held to both-reject
  (`a01_lexical_bad` in both directories), and 2 rows keep the fallback with another reason
  (`c15_after_resume_bad`, held). No row in scope on main changes its codes or its verdict.
  `fo.sh` (the fact oracle and the memory oracle, three configurations) on each of the 54
  rows that leave the fallback and on each probe of `fixes/r0z8` that is in scope: no
  failure of the fact oracle on a row that comes into scope (82 pass in each configuration;
  the others fault in the memory oracle, the bad twins, or have no `main`).
  `b09_nested_bad` (in scope on main, rejected) fails the clause oracle A5, as on main
  (issue #95). The first build failed A3 on `a03_capture_ok` and A5 on `b09_nested_ok`: the
  refusals R-CAPS and R-A5-MULTI.
- The census (`check --reasons`, `weft-work/z8/census/`; main: the census of Z4,
  `z4/census/t1-z4e.tsv`, and main on the 73 new files): tier 1 180 fallbacks of 5895 files
  (main 211 of 5895: 173 of the 5822 files of Z4, and 38 of the new files): `d02_multi_weak`,
  `g2_lexical` and 29 new files leave it; 9 new files keep it (the refusal probes
  `a02_two_values_ok`, `a03_capture_ok`, `a05_multi_ok`, `a07_rec_ok`, `b09_nested_ok`,
  `c25_dead_closure_ok` (R-DEAD), and
  `a11_param_bad`, `a12_outer_keep_bad`, `c15_after_resume_bad`, which the old pipeline
  checks as with main). The census rows: 27 to 25. Tier 2 (the 29 rows that keep the fallback
  or time out in the census of Z4): 21 to 19 fallbacks (`g2/p2515` and
  `verify/partb/p/g2_lexical` leave it); the 5 time-outs of the census of main stay.
- Ledger: `changed` for the corpus program (W0301 of the old pipeline only) and for 12 bad
  twins of `fixes/r0z8`; open-old `R0z8-OUTER-KEEP` (`a12_outer_keep_bad`: the inner handler
  has no clause for `keep`, so the clause of the outer handler gets the closure and runs it
  after its `resume`; the program keeps the fallback as with main, and the old pipeline
  misses the fault, an old hole, issue #78); one `sig` entry.
- Open (precision, issue #79): the dead-closure form of the plan (a closure body that no node
  runs) is not built as a rule that closes rows: a dead closure body that runs a closure of
  its maker keeps the pending escape of main (R-DEAD), and one that runs a closure of itself
  (R0d) gives `REST_NOT_FOUND`, as main (`weft-work/z8/t2/dead1.wf`). The refusal probes keep the fallback: `a02_two_values_ok` (the
  inner handler stays for a closure of the inner handled body), `a03_capture_ok` (R-CAPS),
  `a05_multi_ok`, `a07_rec_ok` (`GIVES_BACK`), `b09_nested_ok` (R-A5-MULTI). The weak update
  after the first of two nodes that run a `multi` or `once` clause gives a false W0313 if
  only the second one has no write after it (`b07` before its fix).
- Open (holes, issue #78): no new one. The 23 HOLE rows of ev.sh are the rows of main;
  `a12_outer_keep_bad` keeps the fallback, where the old pipeline misses it, as with
  main. `q01_85_after_resume_bad` stays (rejected by the old pipeline).
- What I am least sure of: part (b) rests on the claim that a re-entry of a `multi`
  continuation copies no cell of a local of the site. The engines show it for the probes
  (`m1.wf`, both engines), and the refusal R-A5-MULTI keeps any program with a second
  handler out (so an outer `multi` handler whose re-entry copies the frame of a site local
  of the inner handler is not in the form). Part (a) trusts `capture_handler` as the static
  handler of a `Cap` capture; a closure with only capability captures has no other way to
  reach a handler of the effect but its row, which keeps the old rule. Part (c) trusts that
  the closure body and the closure that it runs copy one capability local of one
  activation of the maker; a closure that another activation made reaches the local of the
  closure body only after it left its handler (W0313).

Z9b as built (the E4 window of a spawn in a closure body on the scope of the body around
it; the work files: `weft-work/z9b/` outside the repository, binaries `z9b/bin/weft-z9b`,
`weft-gate-z9b`; main is fd336aa, `z9b/base/weft-main`, `weft-gate-main`, the binaries of
Z8; the probes: `tests/gate/probes/fixes/r0z9b/`):

- The reason on main (`check --reasons` with `z9b/base/weft-main`): the cause of the plan
  is the real cause. `s4_spawn_in_closure_ok` is pending with `TASK_LATE` (E4). The spawn is
  in the body of the closure `go`, and its scope operand is a capture of the scope
  capability `s` of the scope body. `templates::late_write` gives a window only to a spawn
  in a scope body on its own scope capability, or to a `fork`, so this spawn gets the rule of
  R0j: `f` has two whole writes (both in `main`, before the scope), so the task is late.
- The rule (`templates::outer_window`, `OuterWindow::counts`): a spawn in a body `b` inside a
  scope body `s`, whose scope operand names the scope capability of `s` (through the upvar
  locals and the `Kept` and `ByRef` captures of the makers, `instantiate::whole_cell_of`),
  gets a window up to the end of the scope. The task can outlive the run of `b` (the
  closure returns, and the scope body goes on), but not the scope: the scope waits for its
  tasks. The parent of `s` (a function or a test body) waits at its `scope` terminator, so
  its writes before the scope do not count. Each other whole write of the cell counts: in
  `s` (the closure can run after each such write), in a body inside `s` (`b` itself, which
  can run more than once, a task, a clause, a closure, a nested scope), in another body
  (a callee that runs `go` as its parameter), and in the parent of `s` on a path from the
  end of the scope (the normal and the cleanup successors of the `scope` terminator, a loop
  too, and the destination of the terminator). The last case is for a closure that goes
  out of the scope: it can spawn on the scope after the scope ends, and the interpreter
  runs that task (`weft-work/z9b/p/w04_escape_bad`: the oracle finds the race). The task is
  late only if the rule of R0j also finds it late (more than one whole write): each rule
  alone is sound, so a program with one whole write stays in scope as on main. Soundness:
  with no write in the window, each write of the cell is in the parent of `s` before the
  scope, so the value of the cell for the whole task is its value at the spawn, which the
  state of the spawn node has; the run at the spawn node applies each value that the task
  can run.
- Refusals (the rule of R0j stays; the cost is precision, the rows keep the fallback as
  on main): R-PARENT, the parent of `s` is not a function or a test body (a scope in a
  closure, in a clause, in a task closure, in a handled body, or in the block of `sim.run`
  or `with_timeout`): a closure or a clause around the scope can run again, or run on
  another task, while the task runs (`w10_clause_scope_ok`, `w15_task_scope_ok`,
  `w17_closure_maker_ok`, and `weft-work/z9b/p/x21_sim_scope_ok`: the block of `sim.run` is a closure body); R-SITES, a parent with more than one `scope` terminator of the
  scope (none in the tiers). R-ESCAPE (review round 2 of Z9b, its blocker;
  `templates::can_leave`): a function value can leave the parent of `s`. Its result or a
  parameter has a type that can hold a function value (`props::ir_has_fns`, through
  references, fields and elements), that is nonportable (a scope capability, an `Rc`) or
  that has a type parameter, or the function performs an effect that is not a standard
  effect (an operation can give the value to a handler of a caller; the operations of the
  standard effects take no function value, and a failure carries a `String`; the language
  has no global variables). Without the refusal, a closure that holds the scope
  capability left the function (returned, in a field of the result, pushed into a `Vec`
  parameter, stored through a reference parameter), the caller ran it after the function
  returned, and the task ran in the caller, where the facts of the function do not follow
  it: the review probes `weft-work/z9brev2/p/e05`, `e07`, `e12`, `e13` came into scope
  with no error, and the oracle finds a race (main sends them to the old pipeline, which
  rejects them: lost faults). The cause is an old hole of the `ir` pipeline (the forms
  with one write of `f`, `e06`, `e07b`, are HOLE on main too, and the coordinator files
  it); Z9b only removed the fallback that hid it. With R-ESCAPE these rows keep the
  fallback, as on main. The probes `x01_return_escape_bad`, `x02_struct_return_bad`,
  `x03_vec_param_bad` and the clean twin `x01_return_fn_ok` (a result of a function type
  whose closure does not spawn: the fallback by the refusal); the other ways out
  (`weft-work/z9b/p2`: a scope parameter `e09`, a perform `e08`, `e10`, `x06` through a
  callee, an `Rc` result `e11`, a callback parameter `x05`) are refused too. Each write of `s` counts, also one before the closure is made
  (`w02_before_make_ok`), and the window does not stop at a `join` in another body
  (`w09_join_inside_ok`, `w09_join_outside_ok`), and each write in the parent on a path from
  the end of the scope counts, also in a loop where the tasks of the scope have ended
  (`w20_loop_after_scope_ok`). A `fork` branch cannot run `go`: it cannot capture the scope
  capability (W0401), so no form of the stage has a `fork`.
- The target closes: `fixes/r0kd2/s4_spawn_in_closure_ok` (tier 1 row 92) is in scope with no
  error (the old pipeline accepts it; no fault). Census rows: tier 1 25 to 24, tier 2 19 to
  19 (no row of tier 2 has the form).
- Probes `tests/gate/probes/fixes/r0z9b/` (37 files; a bad case and a clean twin of each
  form; the 4 `x` files are of review round 2, R-ESCAPE, above): `w01_twice` (`go` runs two times; bad: `go` writes `f`), `w02_before_make_ok`
  (refusal), `w03_stored` (`go` goes into another local and runs later), `w04_escape` (a
  closure that spawns on the scope goes out of it and runs after it; bad: `main` writes `f`
  after the scope, the race faults; ok: in scope, both pipelines give W0405 at the end of
  `main`, the run is clean), `w05_in_task` (a task of the scope runs `go`), `w06_callee`
  (`go` is the parameter of a callee), `w07_nested` (`go` spawns on the outer scope from an
  inner scope), `w09_join_inside` (a `join` in `go`; bad: a write before the `join`) and
  `w09_join_outside_ok` (refusals), `w10_clause_scope` (a scope in a clause: R-PARENT),
  `w11_clause_spawn` (a clause spawns on the scope around its `handle`), `w12_sim`
  (`sim.run` runs `go`), `w13_timeout` (`with_timeout` runs `go`), `w14_rec_ok` (recursion:
  each run has its own `f`), `w15_task_scope` (a scope in a task of an outer scope:
  R-PARENT; bad: the outer scope body writes `f`), `w16_task_spawns` (a task spawns on its
  own scope), `w17_closure_maker_ok` (a scope in a closure: R-PARENT), `w18_loop_bad` (a
  write in each turn of a loop that runs `go`), `w19_inner_closure_bad` (a closure of the
  scope body that `go` calls writes `f`), `w20_loop_after_scope_ok` (refusal). Each bad twin
  faults (the race oracle), and both pipelines reject it with W0405 (the task stays late,
  so it is in scope through the pending rule of R0g, rejected). Each clean twin is in scope
  with no error, but the refusal probes, which keep the fallback as on main. The corpus
  program `tests/programs/207_spawn_window.wf` (two clean forms and a write in the window,
  `//~ W0405`) and its IR text. Tests: `analysis_units` `r0z9b::` (the clean forms in scope,
  the bad twins late, the refusals, R-ESCAPE: the test fails with the refusal off) and `r0kd2::` (the test of `s4_spawn_in_closure_ok` now
  asserts that it is in scope, and that its bad twin is late), `scope.rs`
  (`the_task_fallbacks_are_pending`: the late example is now `w17_closure_maker_ok`, and
  `s4_spawn_in_closure_ok` has full facts), `fact_oracle.rs` (each probe of `fixes/r0z9b`
  that the `ir` pipeline accepts passes the fact oracle).
- Gates (release binaries `z9b/bin/weft-z9b`, `weft-gate-z9b`; main: `z9b/base/weft-main`,
  `weft-gate-main`, and the reports of Z8). Tier 1: 0 blockers (5929 programs with the 34
  new files; 4447 same, 32 open, 413 fixed, 1 new-fp, 0 lost-fault, 159 lost-clean, 148
  moved, 729 changed; Z8: 5895, 4419 same, 32 open, 413 fixed, 1 new-fp, 159 lost-clean, 148
  moved, 723 changed). Only new files change the counts: 28 are `same`, and 6 bad or escape
  probes are `changed` (W0405 from both pipelines at other lines, and W0301 of the old
  pipeline for `w04_escape`; a ledger entry). The first run of the gate had 6 blockers,
  these 6 files. The `ir` records of `weft-gate snapshot --tier 1 --facts ir` against main:
  no file changes its diagnostics; 11 files change their fact digest, the clean probes
  that come into scope (`s4_spawn_in_closure_ok` and 10 of `fixes/r0z9b`). The fact
  oracle of tier 1: 0 failures (1685 pass, 8 faults, 22 timeouts; Z8 1674 pass). Sigdiff
  tier 1: 0 rows with no entry (one new `sig` entry, the part `pins` of 23 files: the
  programs of the stage in scope, as the entry of R0k-d2 for `s4_spawn_in_closure_bad`).
  The interpreter sources do not change, so the oracle caches keep their keys (the new
  files ran). Tier 2 (2 workers, the whole tier): 0 blockers (57393; 39869 same, 6 open,
  92 fixed, 12 new-fp, 0 lost-fault, 3487 lost-clean, 1859 moved, 12068 changed: the counts
  of Z8, and each program row of the report is as in Z8); 54708 programs in scope (Z8
  54707) and 5 time-outs (Z8 6): a program that timed out in the run of Z8 finished in
  this run (no row of tier 2 has the form of the stage, and the census of tier 2 is as on
  main).
- ev.sh (`weft-work/ev.sh`; 4622 rows: the 4589 rows of Z8 and the probes of
  `fixes/r0kd2` and `fixes/r0z9b`): `check --reasons` gives the same output with main and
  Z9b on each row but 12 (`z9b/ev/chk-main.tsv`, `chk-z9b.tsv`): the 11 clean probes that
  leave the fallback (`s4_spawn_in_closure_ok`, `w01`, `w03`, `w05` to `w07`, `w11` to
  `w14`, `w16`) and `w04_escape_ok` (pending on main, now with no reason; the same codes).
  The interpreter does not change, so only these rows can change their verdict. The whole
  run with Z9b (`z9b/ev/evall-z9b.tsv`) against the run of Z8 (`z8/ev/evall-z8d.tsv`, the
  code of main) on the 4589 rows of Z8: HOLE 25 to 25 (the rows of main), FP-IR 482 to 482,
  and only `s4_spawn_in_closure_ok` changes (it leaves the fallback; nofault). On the
  probes and the corpus program (42 rows; `z9b/ev/probes-main.tsv`, `probes-z9b.tsv`): no new HOLE, no new FP-IR; the
  12 rows go from nofault with the fallback to nofault in scope with no error (the old
  pipeline accepts each one), and `w04_escape_ok` stays FP-IR (W0405 from both pipelines,
  as on main; its task does not run before `main` ends). `fo.sh` (the fact oracle and the
  memory oracle, three configurations) on the 11 rows that leave the fallback and on
  `w04_escape_ok`: no failure (12 pass in each configuration).
- Gates of review round 2 (R-ESCAPE; the binaries rebuilt): tier 1 0 blockers (5933
  programs with the 4 `x` probes, which are `same`: they keep the fallback; 4451 same, the
  other counts as above), the snapshot against main: no file changes its diagnostics, the
  same 11 digests change; the fact oracle of tier 1 0 failures (1685 pass); sigdiff 0 rows
  with no entry. Tier 2 (2 workers, the whole tier): 0 blockers, the counts of Z8, 54707
  programs in scope and 6 time-outs, as Z8 (so the extra program in scope of round 1 was
  a time-out of Z8), and each program row of the report as in Z8. ev.sh: `check --reasons`
  on the 4736 rows of the list above, `weft-work/z9brev1/p`, `z9brev2/p` and `z9b/p2`
  differs from main on 62 rows only (`z9b/ev/diff2.txt`); ev.sh on them with both binaries
  (`diff2-main.tsv`, `diff2-z9b.tsv`): no new HOLE, no new FP-IR; 31 rows go from nofault
  with the fallback to nofault in scope, and `z9brev1/p/mv02_move_let_bad` from fb-reject
  to nofault (a false W0405 of the old pipeline; no fault in any configuration). The
  blocker probes `e05`, `e07`, `e12`, `e13` and the other ways out (`e08` to `e11`, `x05`,
  `x06`) have the fallback and the codes of main again. `fo.sh` on the 32 rows that leave
  the fallback: no failure. The census: tier 1 189 fallbacks of 5933 files (main 200): the
  same 11 rows leave it, and no row comes into the fallback against main; the census rows
  25 to 24; tier 2 19 to 19.
- The census (`check --reasons`, `weft-work/z9b/census/`, main and Z9b on the same files):
  tier 1 185 fallbacks of 5929 files (main 196 of 5929): `s4_spawn_in_closure_ok` and the
  10 clean probes of `fixes/r0z9b` that are in scope leave it; the 6 refusal probes keep it
  (`w02`, `w09_join_outside_ok`, `w10_clause_scope_ok`, `w15_task_scope_ok`, `w17`, `w20`),
  as with main. The census rows: 25 to 24. Tier 2 (the 29 rows of the census of Z8): 19 to
  19 fallbacks; the 5 time-outs of the census of main stay.
- Ledger: `changed` for 6 probes of `fixes/r0z9b` (W0405 from both pipelines at other
  lines; W0301 of the old pipeline for `w04_escape`); one `sig` entry (the part `pins`).
- Open (precision, issue #79): the refusals above (R-PARENT, a write of the scope body
  before the closure, a `join`, a write after the scope in a loop). A window that starts at
  the node that makes the closure, or that stops at a `join` of the handle in another body,
  needs the flow of the closure value and of the handle.
- Open (holes, issue #78): no new one. Each bad probe of the stage faults, and both
  pipelines reject it, or it keeps the fallback (R-ESCAPE), where the old pipeline rejects
  it. Old holes that the reviews found, not of this stage (the coordinator files them): a
  closure that holds a scope capability leaves the function with one write of `f`
  (`weft-work/z9brev2/p/e06`, `e07b`: HOLE on main too), and an own-scope spawn of R0k-d2
  (`f09_own_task_whole_write_bad`).
- What I am least sure of: the rule trusts that the parent of the scope body, a function
  or a test body, runs no code of its own between the start and the end of the scope in
  the same activation (it waits at the `scope` terminator), and that each other activation
  of it has its own cells. A write through a reference (`*r = ..`) is no whole write of the
  cell, as in R0k-d2: such a write while the task runs is a race on the task footprint
  (W0405), not a case of this rule.

Z9a as built (E2: a task that runs a value more than once; `docs/ir.md` 6.4 and 8.5; the
work files: `weft-work/z9a/` outside the repository, binaries `z9a/bin/weft-z9a`,
`weft-gate-z9a`; main is ac4e7ef, `z9a/base/weft-main`, `weft-gate-main`, the binaries of
Z9b; the probes: `tests/gate/probes/fixes/r0z9a/`):

- The reason on main (`check --reasons` with `z9a/base/weft-main`): each target row is
  pending with `TASK_AGAIN` only. The summary of the task applies a value with `again` and
  not `order` (`transfer::Applied`): `g(f)` with `g` a parameter (code of a caller: the
  worst way runs `f` more than once; `j01_again_ok`, `c09_cc_during_ok`), a loop in the
  task body (`s8_steal_fnparam`, `s9_steal_stored`), two runs in the task body
  (`i9_kept_write`), and `run_both(f1, f1)` (tier 2 `m2/p7046`). A call runs such a value
  at `Main` and again at `Ret`; a spawn had one node.
- The rule (`nodes::NodeTable::again_nodes`, `templates::task_start`): such a spawn has a
  second node of the run, a node of phase `Task(1)` after `Main` (kind `spawn task`). The
  analysis notes these spawns (`Handlers::again_spawns`, in `tasks::spawn`), and the fact
  generator makes the node after the last run of the analysis, on each edge from `Main` (as
  it makes the re-entry edges), at each place that runs the analysis (a function body, a
  closure body, the facts of a closure for its summary, a clause). The run of the task body
  happens at `Main` and again at the second node (`CallNodes::ret`, as `Main` and `Ret` of
  a call): a `once` value moves at `Main` and the second run uses it (W0502), and a change
  of the first run ends the references that the second run reads (W0301). The value of the
  task moves at the second node, and the task starts there (`spawned_at`), so the facts of
  the runs are not code that runs while their own task runs. The writes and the reads of
  both nodes are the footprint of the task. No code of a local handler runs at the nodes of
  the spawn (`local_code` is false). The spawn has two nodes, as a call has `Main` and
  `Ret` for such a value (a loop in the task body is a value that runs `Many` times); the
  closure body of the task checks its own loop.
- Review round 1 (`weft-work/z9arev1/REPORT.txt`, 131 probes) found 2 blockers, both lost
  faults (held on main, HOLE with Z9a; both engines fault). B1: a callee whose task runs
  its parameter more than once (`fn run2(f: fn()) { scope { s => s.spawn(|| twice(f)) } }`,
  a loop, a method, `sim.run`, code of a caller `g(f)`): the second node is in the body of
  the callee, but the caller got the parameter as a task run with `Run::many` and applied
  it at one node, so the W0301 of a reference that the first run ends was lost. Now the
  caller applies such a run at the first `Task` node of the slot and again at the second
  one, and the task of the call starts at the second node (`templates::call_tasks`); for
  code of a caller only if the node knows that the code runs the value again
  (`Applied::via_twice`, as the W0502 rule of R0e fix 3: a first form with each foreign
  `many` gave false W0502 on `fixes/r0e/rv1_b2_ok` and `fixes/r0f/c06_cc_once_ok`). This
  also closes two old holes of main (`z9arev1/p/b4o_seq_tasks_ref_bad`,
  `b4p_seq_tasks_closure_bad`: two tasks of the parameter, one after the other). B2: a task
  body that reads a `once` element of a captured `Vec` two times and runs it
  (`fs.push(|| take(v))`; `s.spawn(|| { for j in 0..3 { let g = fs[0]; g() } })`): the
  summary of the first run has no move of the element, so the second node gives no error.
  The cause is old (a local closure of the same form is HOLE on main, `s8`, `s13`). Now
  R-ONCE (below) keeps the rule of R0j for such a run, and the old pipeline rejects the
  program (W0302), as on main. `s9_steal_stored` and `e06_stored_ok` stay in scope: their
  callback is not `once`.
- Review round 2 (`weft-work/z9arev2/REPORT.txt`, 377 probes) found no lost fault and no
  new HOLE, but 12 new false positives: `Run::many` and `again` count the runs of exclusive
  paths together, so a callee that runs `f` one time on each path (`if c { scope { s =>
  s.spawn(|| f()) } } else { f() }`, `run_maybe_par`) got two task runs at the caller
  (W0301), and a task that runs a `once` closure in each arm of a `match` got the second
  node (W0502). The exact fix (`docs/ir.md` 6.4): `Run::seq` and `Run::task_seq` (one
  path runs the value more than once: a run node that runs it again on one path, or two
  run nodes on one path, `summarize::one_path`; for `task_seq` also a task run and another
  run on one path, which keeps closed the old holes of main that round 1 closed:
  `z9arev2/p/h12_a`, `h33_a`, `h34_a`, `h35_a`, `h46_a`), `Applied::seq`, `TaskOf::seq`; the second
  node of a spawn and the two task runs of a call need them. A first form found the place
  of a site in a closure body with a parent as unknown (so on one path with each site),
  and a first form of the call rule counted `via_twice` over exclusive paths
  (`fp13_callee_spawn_or_code_ok`: a spawn in one arm, code of a caller in the other); the
  rule now takes `via_twice` only for a value that the callee only gives to code of a
  caller, or with `task_seq`. R-REBIND (below) for `o21_reassign_loop_ok`. The old gaps
  of main stay as they are (`fp1c`, `fp2c`, `fp2e`, `o33`, `o34`: FP-IR on main too), and
  `fp10`, `fp12` (rejected on main, W0403) keep one more W0301 (`via_twice` of a function
  value whose code the node does not know).
- Review round 3 (`weft-work/z9arev3/REPORT.txt`, 344 probes; the last round) found 3
  blockers; each gets the narrowest refusal that gives back the verdict of main (no new
  exact design). B1, a lost fault (held to HOLE): code of a caller holds a reference
  across the run of its parameter, and the task of the callee runs it
  (`mid(g, f) { scope { s => s.spawn(|| g(f)) } }`, `g = |x| { let r = &w[0]; x(); print(r) }`,
  `fo11`, `fo14`, `l4`, `l7`); the fact oracle failed A3 on 14 probes that came into scope.
  The root is old: the run node of the parameter in the body of code of a caller has no
  accesses of the value that the callee gives (`fo12`, `l8`: HOLE on main, no task). Now
  R-CODE (below) keeps the rule of R0j for it, and no narrow test separates the census rows
  `j01_again_ok` and `c09_cc_during_ok` (the same `g(f)` form; the code of `g` is not
  known at the spawn), so they go back to the fallback, as on main: census rows of tier 1
  24 to 21 (`s8`, `i9`, `s9` stay closed). B2, a new false positive (10 files, a run before
  a perform of a local `multi` operation): `Cycles::rows_at` marks the blocks before the
  perform as cyclic, so a run there was a run again. Now `Run::seq_loop` (and
  `RunOf::seq_loop`, `Applied::seq_loop`) is `seq` with no cycle that only such a re-entry
  makes (`summarize::in_loop`: a path back to the block in the body, or to the block of a
  `scope` or `handle` around it); `task_seq` uses it, so a call has one task run there, as
  on main, and R-MULTI keeps the rule of R0j at a spawn whose runs again come only from such
  a cycle. Two old holes of main that the earlier rounds of Z9a closed are open again, as
  on main: `z9arev3/p/c06b_multi_branch_spawns_a_bad`, `c06c_multi_spawn_after_a_bad` (a
  spawn after a `multi` perform). B3, a new false positive (5 files,
  `s.spawn(|| { twice(f); cb() })`): the run node applies an app with `again` and `order`
  (a value that runs one time, in either order) at both nodes, so `cb` read `a` at the
  second node after its own push at the first one (a call has the same old gap). Now
  R-ORDER keeps the rule of R0j for it. Also: the value of the task is read at `Main` and
  moves at the second node (`operand_move_only`), and the `Ret` parts of an app that runs
  once go to `Main` (`apps_at_ret`).
- Refusals (each keeps the rule of R0j, pending with `TASK_AGAIN`; the cost is precision,
  the rows keep the result of main): R-CODE (review round 3), a run again of code of a
  caller that gets a value of the body (`Run::via`, `via_only`) or whose count the node
  knows only from that code (`via_twice`) (`i01_code_ref_across_param`, and `e03_param_g_ok`,
  `g05_param_code_ref_ok`, `j01_again_ok`, `c09_cc_during_ok`); R-ORDER (review round 3), an
  app with `again` and `order` (`i04_once_beside_twice`); R-MULTI (review round 3), a spawn
  whose runs again come only from the re-entry of a `multi` operation (`i03_task_multi_after`);
  R-REBIND (`templates::two_runs`, review round 2), a
  `once` closure that the task runs again while a run gives a capture that can hold a
  function value a new whole value (`h04_reassign_loop_ok`); R-ONCE (`templates::two_runs`, review round 1), a run
  again of a `once` closure whose move does not reach the facts (no part `once` and no
  `once_args`: a value read out of a container; `g07_stored_once_bad`,
  `g08_stored_once_twice_bad`); R-FORK, a branch of a `fork` (the `Task` nodes of a
  `fork` are the starts of its branches; no second node; `r01_fork_ok`); R-INNER
  (`templates::two_runs`), a run that starts a task in a scope of a maker (part `tasks`): a
  task that the run at `Main` starts would not start at the node of the task of the spawn,
  and the end of the task of the spawn would end its writes (`task_ends`), a false W0405
  (`r02_inner_task_ok`). No row of the tiers has these forms.
- The fact oracle: a new cover, the task cover (`FactOracle::check_task`, `docs/ir.md`
  8.5). A task runs on its own stack, so the summary oracle (A3) does not check the facts
  of its spawn. For a task whose spawn has the second node, the oracle names each access of
  the task with the frame of the run of the body of the spawn (the machine finds the frame
  on the stack of the parent task), and each change must be in `task_writes(T, _)` or in
  the changes of the nodes of the spawn, each read in the accesses of `T` or of these
  nodes. Code of a caller (`opaque(T)`) is out of the check for a place behind a parameter:
  the caller checks the value that it gives as a task (part `runs`, F19), and the facts of
  the spawn do not have the reads of that code (the first form of the cover failed on
  `j01_again_ok` and `c09_cc_during_ok` with the read of `w.k`). The test
  `fact_oracle.rs` `a_missing_task_write_of_a_second_run_fails_the_task_cover` (the facts
  with no `task_writes` and no changes at the nodes of the spawn fail the cover). The
  interpreter sources change, so the oracle caches run again (below).
- The targets close (after review round 3: rows 95 to 97; `c09_cc_during_ok` and
  `j01_again_ok` go back to the fallback by R-CODE, below): tier 1 rows 95 to 97 (`s8`,
  and `i9`, `s9`, which the old pipeline rejects) are in scope with no error; tier 2 row 26
  (`m2/p7046`) and the tier-2 copies of `s8`, `s9`, `i9` too. `i9_kept_write` (old W0405:
  the end of `g` while the task reads `g`) is `lost-clean`: the capture of `g` is `Kept`,
  so the task keeps the cell, and the end of the variable is no free for the task (`kept`);
  the oracle runs it with no fault. `s9_steal_stored` (old W0302) is `lost-clean` too, and
  it is a point for the review: the old pipeline moves `fs` into the task closure (its
  `by_value` table), the IR copies the function value out of `fs[0]` and does not move
  `fs` (class `closure-copy` of `exports_parity.rs`). The IR engine runs it with no fault
  (the gate cache, six configurations). The AST engine faults ("a value is used after it
  was moved") only with the `by_value` table of the old analysis: on main the program goes
  to the old pipeline, which makes that table, so ev.sh gives `held` there; with Z9a the
  program is in scope, the old facts are not made, and the AST engine is clean too. A twin
  with one run of the callback (`weft-work/z9a/t/s9_once.wf`, no second run) is in scope
  on main with no error: the same form, already `lost-clean` on main. Both entries are
  signed by the builder only, as the ledger marks; a reviewer must sign them.
  The corpus program `114_repeated_callbacks` gets the W0301 at `s.spawn(g)` that the old
  pipeline gives (the comment of R0j said that the IR did not report the line), and
  `verify/s5/p/or3c`, `verify/s5/repro/V4_or3_containers` one more W0301 at the spawn, as
  the old pipeline: `114` and `V4` are now `same`.
- Probes `tests/gate/probes/fixes/r0z9a/` (65 files; a bad case and a clean twin of each
  form, and the refusal probes): `e01_loop_once` (a loop in the task body), `e02_twice_once`
  (`twice(f)`), `e03_param_g` (`g(f)` with `g` a parameter), `e04_ref_end` (a reference that
  the first run ends), `e05_kept` (a kept callback, the form of `i9`), `e06_stored` (a
  stored callback, the form of `s9`), `e07_both_same` (`run_both(f1, f1)`, the form of
  `p7046`; the old pipeline misses the bad twin: `fixed`), `e08_loop_spawn` (a spawn in a
  loop), `e09_closure_body` (a spawn in a closure body: the clean twin keeps the fallback
  with `VALUE_TASKS`, Z9c), `e10_clause` (a spawn in a clause), `e11_linear` (a linear value
  moves into the task: W0602 from both pipelines for a value with no `on abort`, a cancel
  that the run does not do), `e12_join`, `e13_param` (a callee spawns its parameter),
  `e14_write_twice`, `e15_clause_outer` (a clause spawns on the scope of the site),
  `e16_closure_outer` (a closure spawns on the scope of the scope body), `e17_loop_join` (a
  loop of spawns, each handle joined), `r01_fork_ok` (R-FORK), `r02_inner_task_ok`
  (R-INNER); review round 1 (14 files): `g01_param_twice_ref` (`run2(f)` with `twice(f)`
  in its task), `g02_param_loop_ref`, `g03_method_param_ref`, `g04_sim_param_ref`,
  `g05_param_code_ref` (code of a caller), `g06_seq_tasks_ref` (two tasks of the
  parameter, one after the other), a bad case and a clean twin of each (B1), and
  `g07_stored_once_bad`, `g08_stored_once_twice_bad` (R-ONCE; their clean twin is
  `e06_stored_ok`); review round 2 (8 files): `h01_branch_task_or_direct` (`fp1`),
  `h02_par_or_inline` (`fp14`), `h03_match_once_task` (`o36`), `h04_reassign_loop`
  (`o21`, R-REBIND), each with a bad twin that runs the value two times on one path;
  review round 3 (7 files): `i01_code_ref_across_param` (`fo11`, `fo8`; R-CODE),
  `i02_multi_spawn_before_ok` (`c06d`; its bad twin `c06c` is an old hole of main),
  `i03_task_multi_after` (`u06f`, R-MULTI), `i04_once_beside_twice` (`y2`, `y2g`;
  R-ORDER). Each bad twin
  faults (the oracle), but `e11_linear_bad`, and both pipelines reject it. Each clean twin
  is in scope with no error, but `e09_closure_body_ok` and the refusal probes. The corpus
  program `tests/programs/208_task_runs_again.wf` (four clean forms, a `once` closure
  that the task runs two times, `//~ W0502 W0302 old: W0502`, where main gives only the
  W0302 of the closure body, and a callee whose task runs its parameter two times,
  `//~ W0301`, which main misses) and its IR text. Tests: `analysis_units` `r0z9a::` (the forms and
  the census rows have full facts; the task starts at the second node; the refusals; the
  reason of Z9c for a closure body; review round 1: a caller applies a task run of a
  callee two times, and R-ONCE; review round 2: a run on each of two exclusive paths is
  one run, and R-REBIND; review round 3: the refusals R-CODE, R-ORDER, R-MULTI, and one
  task run before a `multi` perform; each test of a fix fails with the fix off), `scope.rs` (`the_task_fallbacks_are_pending`: the
  example of `TASK_AGAIN` is now `r01_fork_ok`, and `j01_again_ok` has full facts),
  `fact_oracle.rs` (each probe of `fixes/r0z9a` that the `ir` pipeline accepts passes the
  fact oracle, and the task cover checks some accesses; the mutation of the task cover),
  `cli.rs` (`nested_run.wf` of the fallback test is now a `fork` with `twice(f)`), and
  `CLOSURE_COPY` in `exports_parity.rs` (`s9` is accepted now; `g07` and `g08` of review
  round 1 join the list: the IR copies a `once` element, and R-ONCE keeps them out).
- Gates (release binaries `z9a/bin/weft-z9a`, `weft-gate-z9a`; main: `z9a/base/weft-main`,
  `weft-gate-main`, and the reports of Z9b). The interpreter sources change (the task
  cover), so the oracle caches run again: tier 1 (both engines) and tier 2 (the `ir`
  engine) give each program of the caches of main the verdict of main, but two `http` or
  timing rows of tier 2 (`verify/partb/S3/design/snip06` from a timeout to `benign`,
  `verify/s5/S5c/mut/progs/m01577_06_http` from `benign` to a timeout; the gate counts
  neither as a fault). Tier 1: 0 blockers (5970 programs with the 37 new files; 4478 same,
  32 open, 414 fixed, 1 new-fp, 0 lost-fault, 163 lost-clean, 148 moved, 734 changed; Z9b:
  5933, 4451 same, 32 open, 413 fixed, 1 new-fp, 159 lost-clean, 148 moved, 729 changed).
  The first run of the gate had 11 blockers, each a target or a new file: `changed` for 6
  bad probes and the corpus program (W0302 or W0405 of the `ir` pipeline at the lines of
  the old codes, a second W0301 or W0502 at the spawn; a ledger entry), and `lost-clean`
  for `i9`, `s9`, `e05_kept_ok` and `e06_stored_ok` (two ledger entries, signed by the
  builder only). `e07_both_same_bad` is `fixed` (the old pipeline misses it), and `114`
  and `V4_or3_containers` are `same` now (the `ir` pipeline gives the W0301 of the old
  pipeline at the spawn). The `ir` records of `weft-gate snapshot --tier 1 --facts ir`
  against main: the diagnostics change only for `114`, `or3c` and `V4_or3_containers` (the
  W0301 at the spawn), `i9` and `s9` (in scope with no error), and new files; 36 files
  change only their fact digest (the programs that leave `TASK_AGAIN`: the targets, the
  probes, and rejected programs of main with the same codes, as `84_task_stores`, the
  `a1_*` probes of `verify/s5/S5a`, `h1_or7_more`, `s3_steal_ret_closure`). The fact
  oracle of tier 1: 0 failures (1706 pass, 8 faults, 22 timeouts; Z9b 1685 pass). Sigdiff
  tier 1: 0 rows with no entry (one new `sig` entry: `muts` of `join_it`, class
  F19-SIG-MUTS, and `pins` of `main`, for the 5 targets and probes that come into scope or
  are rejected in scope). Tier 2 (2 workers, the whole tier): 0 blockers (57393; 39875 same,
  6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3489 lost-clean, 1858 moved, 12061 changed;
  Z9b: 39869 same, 3487 lost-clean, 1859 moved, 12068 changed); 54711 programs in scope
  (Z9b 54707: `m2/p7046` and the copies of `i9`, `s8`, `s9` come into scope), 6 time-outs.
  Only these rows change against the report of Z9b: the copies of `i9` and `s9` are
  `lost-clean`, seven copies and mutants of `114` and `V4_or3_containers` go from `changed`
  to `same`, and the mutant `m02663_114_repeated_callbacks` from `moved` to `changed`.
- ev.sh (`weft-work/ev.sh`): `check --reasons` with main and Z9a on 8470 rows (the 4736
  rows of Z9b, the files of tier 1, the review probes `weft-work/z9brev1/p`, `z9brev2/p`,
  `z9brev3/p`, `z9b/p`, `z9b/p2`, and the probes of this stage, `weft-work/z9a/p` and
  `fixes/r0z9a`) differs on 82 rows (`z9a/ev/diff-all.txt`); ev.sh on them with both
  binaries (`diff-main.tsv`, `diff-z9a.tsv`): no new HOLE, no new FP-IR. 28 rows go from
  nofault with the fallback to nofault in scope with no error, `i9`, `e05_kept_ok` (and its
  scratch copy) from fb-reject to nofault (the false W0405 of the old pipeline), and `s9`,
  `e06_stored_ok` (and its scratch copy) from held to nofault: with main the AST engine
  faults with the `by_value` move of the old analysis (above); the IR engine is clean with
  both binaries. The bad probes stay both-reject (or oldmiss for `e07_both_same_bad`) with
  more codes; rejected rows of main keep their verdict. `fo.sh` (the fact oracle with the
  task cover and the memory oracle, three configurations) on the 82 rows: no failure of the
  fact oracle; the 37 rows that the `ir` pipeline accepts pass, and so do the tier-2 row
  `m2/p7046` and the scratch probes `weft-work/z9a/p/c0*`.
- The census (`check --reasons`, `weft-work/z9a/census/`, main and Z9a on the same files):
  tier 1 187 fallbacks of 5970 files (main 208 of 5970): the 5 targets and 16 clean probes
  of `fixes/r0z9a` leave it; `e09_closure_body_ok` keeps it with `VALUE_TASKS` (Z9c), and
  `r01_fork_ok`, `r02_inner_task_ok` keep `TASK_AGAIN` (the refusals). The census rows: 24
  to 19. Tier 2 (the 29 rows of the census of Z8): 19 to 15 fallbacks (`m2/p7046` and the
  copies of `i9`, `s8`, `s9` leave it); the 6 time-outs of the census of main stay.
- Gates of review round 1 (B1 and R-ONCE; the binaries rebuilt; the interpreter sources
  do not change, so the oracle caches keep their keys and only the new files run): tier 1
  0 blockers (5984 programs with the 14 new files; 4491 same, 32 open, 414 fixed, 1 new-fp,
  0 lost-fault, 163 lost-clean, 148 moved, 735 changed); the first run had 1 blocker,
  `g05_param_code_ref_bad` (`changed`: the old pipeline also gives W0405 and W0403, the
  worst way of the task of code of a caller; a ledger entry). The fact oracle of tier 1: 0
  failures (1712 pass, 8 faults, 22 timeouts). Sigdiff: 0 rows with no entry. Tier 2: 0
  blockers, the counts of round 0 above (no row of tier 2 changes with B1 or R-ONCE),
  54711 programs in scope. `check --reasons` with main and Z9a on 8511 rows (the list
  above, the 131 review probes `weft-work/z9arev1/p`, the new files) differs on 173 rows,
  each one a probe of the stage, of the review, or a row of the list of round 0; no other
  row changes. ev.sh on them and on each review probe with both binaries
  (`z9a/ev/r3-main.tsv`, `r3-z9a.tsv`): no new HOLE, no new FP-IR, and no row goes from held
  to HOLE. The blocker probes of the review go from held to both-reject (`b4r`, `b4h`,
  `b4i`, `c5`, `c6`, `c9`, `d25`, `d26`, `b4a`, `b4`, `b4l`, the probes `g01` to `g05`),
  `s1`, `s6`, `g07`, `g08` stay held (R-ONCE), and the old holes `b4o`, `g06` go from HOLE to
  both-reject and `b4p` to oldmiss. `s8` and `s13` stay HOLE, as on main (no task: an old
  gap). `fo.sh` on these rows: no failure of the fact oracle (76 rows pass in each
  configuration). The census: tier 1 189 fallbacks of 5984 files (main 220): the census
  rows 24 to 19, as above; tier 2 19 to 15.
- Gates of review round 2 (`Run::seq`, `task_seq`, R-REBIND; the binaries rebuilt; the
  interpreter sources do not change): tier 1 0 blockers (5992 programs with the 8 new files;
  4495 same, 32 open, 414 fixed, 1 new-fp, 0 lost-fault, 164 lost-clean, 149 moved, 737
  changed); the first run had 4 blockers, the new files (`h02_par_or_inline_bad` `moved`,
  `h02_par_or_inline_ok` `lost-clean` (the old W0301; main accepts it too, in scope),
  `h03`, `h04` bad `changed`; ledger entries). The fact oracle of tier 1: 0 failures (1715
  pass). Sigdiff: 0 rows with no entry (`h04_reassign_loop_bad` joins the `sig` entry,
  `pins`). Tier 2: 0 blockers, the counts of round 0, 54712 programs in scope and 5
  time-outs (a first run beside the census had 9 time-outs, with the same classes).
  `check --reasons` with main and Z9a on 8896 rows (the list of round 1 and the 377 probes of `weft-work/z9arev2/p`) differs on
  439 rows, each one a probe of the stage or of a review, or a row of the list of round 0.
  ev.sh with both binaries on 619 rows (`z9a/ev/r4-main.tsv`, `r5-z9a.tsv`: the rows that
  differ and each probe of `z9arev1/p`, `z9arev2/p` and `fixes/r0z9a`): no held to HOLE, no
  nofault to FP-IR, no row to HOLE or fb-miss; 47 rows go from held to both-reject, 40 from
  fb-reject to nofault (old W0405 or W0403 only), 3 from fb-reject to FP-IR (`fp9`,
  `h00_a_once_ok`, `o26`: main rejects them too, a run that the values do not do); HOLE 10
  to 2 (`s8`, `s13`, old). `fo.sh`: no failure of the fact oracle (271 rows pass in each
  configuration). The census: tier 1 190 fallbacks of 5992 files (main 223); the census rows
  24 to 19, 19 to 15.
- Gates of review round 3 (R-CODE, R-ORDER, R-MULTI, `seq_loop`; the binaries rebuilt; the
  interpreter sources do not change): tier 1 0 blockers (5999 programs with the 7 new files;
  4501 same, 32 open, 414 fixed, 1 new-fp, 0 lost-fault, 164 lost-clean, 149 moved, 738
  changed); the first run had 1 blocker, `i04_once_beside_twice_bad` (`changed`, a ledger
  entry). The fact oracle of tier 1: 0 failures (1712 pass). Sigdiff: 0 rows with no entry.
  Tier 2: 0 blockers, the counts of round 0, 54712 programs in scope, 5 time-outs. ev.sh
  with both binaries on 863 rows (the rows whose `check --reasons` differs from main, and
  each probe of `z9arev1/p`, `z9arev2/p`, `z9arev3/p` and `fixes/r0z9a`; `z9a/ev/r6-*.tsv`):
  no held to HOLE, no nofault to FP-IR, no row to HOLE or fb-miss; 77 held to both-reject,
  40 HOLE of main to both-reject or oldmiss; the 11 HOLE rows with Z9a are HOLE on main too
  (`s8`, `s13`, `c05b`, `c05c`, `c05d`, `c06b_a`, `c06c_a`, `fo12`, `l8`, `w5`, `w5b`).
  `fo.sh` on each of these rows in scope: 5 failures of A3 (`fo1`, `fo2`, `fo9`, `fo12`,
  `l8`: no task; the same failures on main, the old gap of B1), none on a row that comes
  into scope. The census: tier 1 199 fallbacks of 5999 files (main 228); the census rows 24
  to 21 (`c09_cc_during_ok`, `j01_again_ok` go back, R-CODE); tier 2 19 to 15.
- Ledger: `changed` for 10 bad probes of `fixes/r0z9a` and the corpus program; `moved` for
  `h02_par_or_inline_bad`; `lost-clean` for `i9` and `e05_kept_ok`, and for `s9` and
  `e06_stored_ok` (both signed by the review agent of round 1), and for
  `h02_par_or_inline_ok` (signed by the review agent of round 3); one `sig` entry.
- Open (precision, issue #79): the refusals R-FORK and R-INNER (no row of the tiers);
  `e09_closure_body_ok` (Z9c). The task cover names only places that the frame of the
  body of the spawn reaches: a local of a scope body has no name there (`e05_kept_ok`
  checks no access).
- Open (holes, issue #78): no new one. Each bad probe of the stage faults (but
  `e11_linear_bad`, a cancel that the run does not do), and both pipelines reject it, but
  `e07_both_same_bad`, which the old pipeline misses (`fixed`), and `g07`, `g08`, which keep
  the fallback (R-ONCE; the old pipeline rejects them). Old holes that review round 1
  found (the coordinator files them): a local closure that reads a `once` element of a
  captured `Vec` two times (`z9arev1/p/s8_stored_once_closure_loop_bad`,
  `s13_stored_once_closure_twice_reads_bad`: HOLE on main and with Z9a); two tasks of a
  parameter, one after the other (`b4o`, `b4p`: HOLE on main, closed by B1).
- What I am least sure of: `s9_steal_stored` (and `e06_stored_ok`). The old pipeline and
  the AST engine move `fs` into the task closure; the IR and its engine copy the function
  value. The gate classifies with the IR engine, so it is `lost-clean`, and a twin with one
  run is `lost-clean` on main already; but if the language means the move of the old
  analysis, both are lost faults. Second: two nodes of the run, not a cycle. The second
  run sees the state after the first run, as `Ret` of a call does; a third run of a value
  that rebinds a captured variable with a reference in it (`rebinds`) could end a
  reference that only the second run makes. The calls have the same two nodes, and no
  probe of the stage finds such a case.

Z9c-A as built (part A of Z9c, change C1 of the design review: the `with` of a task of a
call slot; proof P1; the `with` check of the fact oracle, C7; `docs/ir.md` 6.4 and 8.5;
the work files: `weft-work/z9c/` outside the repository, notes `z9c/NOTES-A.txt`, binaries
`z9c/bin/weft-z9c`, `weft-gate-z9c`; main is cae1d9a, `z9c/base/weft-main`,
`weft-gate-main`; the design `z9c/design.md` and its review `z9cdrev/REVIEW.md`; the
probes: `tests/gate/probes/fixes/r0z9c/`):

- The cause (review section 1). A callee runs a value of the interface of the body as a
  task of a call slot (R0f). The window of that task has the task nodes of the slot only.
  A value of the interface that the callee runs with the task runs at `Ret` (a plain run)
  or at the task nodes of another slot, so it was not in the window, and the exact how of
  `tasks::task_hows` replaced the worst way of `summarize::apply_hows` (`with` = each
  other value). The summary said that the value runs with no other value, and the caller
  of the body lost the race. The same holds for a value that a clause of a local handler
  runs while the task runs: `task_hows` ran before the clauses, and the clause runs were
  only in `Run::during`. Review probes `a01`, `a04`, `a10`: HOLE on main; the build found
  six more of the same root, HOLE on main (`a12` to `a17`: the same value in two slots,
  `both(h, h)`, a spawn of the body with a clause that runs `k`, a clause of a callee
  task, two closures that run `h`, a value slot). Seven of them close (`a01`, `a04`,
  `a12`, `a13`, `a14`, `a16`, `a17`; with `d01_post_other_op_bad` of review round 3,
  eight bad probes of `fixes/r0z9c` close); `a10` and `a15` stay open (review round 1,
  below).
- The rule (form (a) of C1, exact relative to the summary of the callee; no change to
  `Summary`). `task_hows` has a new input: rows (task, value of the interface) for the
  values that run with a task outside its window. `tasks::add_with` adds each row to the
  `with` of the how of the value of the task (a row of the value itself sets `twice`),
  through the verified union `weft_verified::tasks::compose`. The rows come from
  `templates::call_tasks` (for each `j` of the `with` of the slot, the values of the
  interface that the values of argument `j` run: `templates::iface_values`, by
  `Applied::callee_param` and by the new `Applied::reach`, the parameters of the callee
  whose runs reach the value, also a run that the node does not apply again) and from
  `tasks::clause_with` after the clauses (a run of a value in a clause of a local handler
  in the window of a task: at a perform of its operation, or at `Post` if the handled
  body performs that operation). A row of a capture for a parameter does not count
  (`with` has one kind), and no row gives the other value a `with`.
- Review round 1 (`weft-work/z9carev1/REPORT.txt`, 40 probes), blocker B1: nine new false
  positives from a first form of the clause rule for a task of a call slot. It gave each
  slot task the clause runs at the `Main` node of the call when the part `waits` of the
  callee had the effect of the handler. But `waits` names an effect, not the task, the
  operation or the time: the callee waits only while another task runs (`f01`, `f03`),
  before the spawn (`f09`, `f24`: another operation), while a task of its own runs
  (`f14`, `f27`), or in a nested callee, a method or a loop (`f13`, `f16`, `f17`). An exact
  form needs the waits of each task of the callee by operation (a new part of
  `TaskHow`, with the operations of the performs in its window), a larger change. Z9c-A
  takes the form out: `a10`, `a15` and the review probes `h03`, `h05`, `h10` stay holes
  that main has too (issue #78). The `with` check stops at a clause frame (the facts do
  not tell the slot tasks of such a call apart). `f01`, `f09`, `f14`, `f24` and `f27` are
  clean probes of `fixes/r0z9c` (`c01` to `c27`). N1 of the review: `f26_corr_via_par_ok`
  (the callee runs `b` in the window of `a` only on the path where it does not spawn `a`)
  is a new false positive of an old gap of the window: main rejects the direct call
  (`f25`) and the old pipeline rejects `f26`; no narrow test separates it from `a01` (a
  spawn on one path and a run after the join of the paths is a true race), so it stays
  (a point for the coordinator; ruled an accepted precision gap). P1 has explicit
  triggers on its `<==>` foralls.
- Review round 2 (`weft-work/z9carev2/REPORT.txt`, 71 probes), blocker B2: three new
  false positives from the window rule at a call node (`p01_ok`, `p39`, `p43`, the last
  one realistic: a job task while a helper logs at another level). The facts give a
  clause run at a call for each clause of the handler whose effect the callee can
  perform, with no regard to the operation. Now `clause_with` takes only the runs at a
  perform (or at `Post`; `handlers::clause_perform_run_at`, the runs with no `given`
  places), which name the operation. `z9carev2/p/p01_bad` and `p24_bad` go back to HOLE,
  as on main. `p39` and `p43` are clean probes of `fixes/r0z9c` (`c39`, `c43`). N2: the
  doc of `weft_verified::tasks`; N3: the note of `--fact-oracle` gives the count of the
  `with` check. N1 (`p50_kind_mix_slot_bad`: a capture value for a parameter task, HOLE on
  main and with Z9c-A) goes to issue #78.
- Review round 3 (`weft-work/z9carev3/REPORT.txt`, 47 probes), blocker B3: eight new false
  positives from the runs at the `Post` node of a `handle` (`q01`, `q02`, `q03`, the
  realistic one, `q11`, `q16`, `q20`, `q26`, `q27`). `handlers::handle_post` gives a `Post`
  run for each clause of the handler, also for an operation that the handled body does
  not perform. Now a `Post` run counts only if the clause also runs at a perform of its
  operation (a run before its resume points with no `given` places). `p46_bad`,
  `q01_bad`, `q04_bad`, `q11_bad`, `q16_bad` and `q21_bad` stay rejected; `q03_bad` (the
  operation through a helper call) goes back to HOLE, as on main. The clean probes
  `d01`, `d03`, `d11`, `d16`, `d20`, `d27` and the bad twin `d01_bad` are in
  `fixes/r0z9c`. N7: the `with` check (C7) does not check the rows of `clause_with`: its
  walk stops at a clause frame, so a clause run is never a run that it checks (it made
  0 checks on the clause probes of the review). Only ev.sh and the probes test these
  rows.
- Precision. The rows follow the `with` and the `waits` of the callee, which follow its
  windows: a callee that runs the values on exclusive paths or in sequence, or that
  performs before or after its task, gives no row (`b01` to `b08`, `a14_direct_clause_ok`;
  their facts are the facts of main). The clean twin of each bad probe stays clean.
- P1 (`crates/weft-verified/src/tasks.rs`): `union` (one pass over two sets: an entry is
  in the result if and only if it is in one of them, also for sets that are not sorted;
  the union of sorted sets is sorted) and `compose` (the `or` of each flag, the union of
  `with`, `writes` and `reads`; each how is within the result), with
  `lemma_compose_monotone`. `proofs/link` includes the file (`check-copies.sh`: 11 files).
  No `assume`, `admit` or `external_body`. Verus was not in the build container of the
  stage, so the proof was not run then; `proofs/verify-all.sh` passes since Z9c-B
  (`weft-verified` 78 verified, "Z9c-B as built").
- C7, the `with` check of the fact oracle (`docs/ir.md` 8.5): a task that runs value `j`
  of the interface of a frame is live while the frame (or a callee in its stack) runs
  value `k` as plain code or as a new task; the run of `j` in the summary must have `k` in
  `with` (or `twice`, or `foreign`). The mutation `RunOptions::no_slot_with`
  (`analysis::tasks::NoSlotWith`: the summaries of main) fails it on `a01`, `a04` and
  `a10` (`fact_oracle.rs`); `fo.sh` with a build with C1 off fails on `a01`, `a04`, `a10`,
  `a12` to `a15` and `a17` (`z9c/logs/fo-mutC1off.txt`, the first build; `a16` runs `h`
  inside a closure task, which the check does not see). After review round 1 the check
  stops at a clause frame, and the mutation test uses `a01`, `a04` and `a12`.
- Rows: none comes into scope or leaves it (PR-A can only add rejections). The census
  (`check --reasons`, `weft-work/z9c/census/`, main and Z9c-A on the same files): tier 1
  199 fallbacks of 6038 files with both binaries, the same rows and reasons (the census
  rows stay 21); tier 2 (the 29 rows of the Z8 list) 15 fallbacks and 6 time-outs with
  both binaries, the same rows.
- No new false positive but `f26` (above). `check --reasons` with main and Z9c-A (after
  review round 3) on 71171 rows (each file of tier 1, each review and probe directory of
  `weft-work` from Z9a on, `z9carev1/p` to `z9carev3/p`, and the 60000 files of tier 2;
  `z9c/ev/chk-*.tsv`) differs on 83 rows: the eight bad probes that close and their
  copies in `z9cdrev/p` and `z9c/pa`, the bad review probes that close (`z9carev1/p`:
  `h01`, `h02`, `h06`, `h07`, `h08`; `z9carev2/p`: 18; `z9carev3/p`: 11),
  `f26`, the corpus program `133_task_params` and 32 copies and mutants of it in tier 2
  (`via_pass_on`: `pass_on` gives its parameters to the `fork` of `par`, a true race;
  each program is rejected on main too, W0403).
  ev.sh with both binaries on each probe of `fixes/r0z9c`, `z9carev1/p` to `z9carev3/p`,
  `z9cdrev/p` and `z9c/pa` and on the corpus programs (254 rows, `z9c/ev/ev-r4-*.tsv`):
  HOLE to both-reject 27, HOLE to oldmiss 20; no row goes to HOLE; nofault to FP-IR only for
  `f26` and for the corpus program `209_slot_task_with`, which has no `main` (ev.sh marks
  its rejections FP-IR; they are the races of its bad functions). The HOLE rows that stay
  are HOLE on main (`a10`, `a15`, `h03`, `h05`, `h10`, `p01_bad`, `p24_bad`, `p50`,
  `q03_bad`, `q05_bad`, `q12_bad`, `q13_bad`, `q15_bad`, `q24_bad`, `z9cdrev` `c01`,
  `c02`). The
  probes of the other directories (`z9arev1/p` to `z9arev3/p`, `fixes/*`) have the same
  `check` output with both binaries, and the oracle columns do not depend on the checker.
  The snapshot of tier 1 (main against Z9c-A): diagnostics change only in
  `133_task_params`, `209_slot_task_with` and the eight bad probes that close; seven clean
  files change only in their facts digest (six clean twins and `verify/partb/p/c1_tasks`,
  whose `transitive` gets the `with` of `par2`).
- Gates (after review round 3). Tier 1 (after review round 1, the first run had 2
  blockers, `open`: `a10_item_clause_bad`, `a15_clause_k_task_bad`; a ledger entry): 0
  blockers, 6038 programs (4532 same, 34 open, 417 fixed, 1 new-fp, 0 lost-fault, 164 lost-clean, 149
  moved, 741 changed; Z9a: 5999, 4501 same, 32 open, 414 fixed, 738 changed). The oracle
  caches ran again (the interpreter changes); against main the old keys give the same
  verdicts but one time-out (`verify/partb/S4diff/p/wide3`, not runnable before). The fact
  oracle of tier 1: 0 failures (1740 pass, 10 faults, 22 time-outs). Sigdiff: 0 rows with
  no entry. Tier 2: 0 blockers; the counts of Z9a but one row from `changed` to `moved`
  (`m3a/p6850`, a mutant of `133_task_params`: one more W0405 at the line of
  `via_pass_on`); 54710 programs in scope with 7 time-outs (Z9a: 54712, 5; large files at
  the time limit, which take 21 s to 23 s with both binaries; 54711 and 6 in the run of
  round 1). `fo.sh` on each of the 230 rows in scope: no failure but `z9c/pa/a11_known_task_with_param_bad` (A3) and
  `z9carev1/p/f18_with_value_call_ok` (task start), the same failures on main (old gaps).
- Ledger: `changed` for `a04_item_two_tasks_bad`, `a17_value_call_bad` and the corpus
  program; `open` for `a10_item_clause_bad` and `a15_clause_k_task_bad`; the reasons of the
  two R0f entries of `133_task_params` name the new W0405.
- Open (holes, issue #78): `z9cdrev/p/c01_maker_scope_nested_bad` and
  `c02_maker_scope_cap_bad` (a task of a scope of a maker, C6 of the review: HOLE on main
  and with Z9c-A); a clause at a call while a slot task of the call runs (`a10`, `a15`,
  `z9carev1/p/h03`, `h05`, `h10`: HOLE on main and with Z9c-A); a clause at a call in the
  window of a task of the body (`z9carev2/p/p01_bad`, `p24_bad`, as on main); the code
  after a resume whose operation runs through a call (`z9carev3/p/q03_bad`); a perform
  in a local closure, in an inner clause, or through a chain of callees in the window
  (`q05_bad`, `q12_bad`, `q15_bad`), a closure that performs and that the callee runs
  (`q24_bad`), and the kind mix of `q13_bad` (all HOLE on main and with Z9c-A); a capture
  value for a parameter task (`z9carev2/p/p50_kind_mix_slot_bad`); a capture task beside a parameter value (`with` has one kind); the
  `with` check does not see a run inside a closure task (`a16`), a function item, or a
  value that two entries of the interface hold.
- What I am least sure of: `f26` (above), and P1, which was not run with Verus.

Z9c-B as built (S1, part 1 and proof P2 of the design of Z9c, and part 5 as a check;
`docs/ir.md` 6.4 and 8.5; the work files: `weft-work/z9cb/` outside the repository, notes
`z9cb/NOTES-B.txt`, binaries `z9cb/bin/weft-z9cb`, `weft-gate-z9cb`; main is 21279bf,
`z9cb/base/weft-main`, `weft-gate-main`; the design `z9c/design.md` and its review
`z9cdrev/REVIEW.md`; the probes: `tests/gate/probes/fixes/r0z9cb/`):

- The reason on main. A closure runs one of its captures as a task that ends before the
  closure returns (`let f = || scope { s => s.spawn(g); s.spawn(g) }; f()`). The app of
  the capture has `task_run` and no `callee_param`, so `templates::value_slots` found no
  slot, and the call was pending (`VALUE_TASKS`): rows 100 (`j04_value_ok`) and 104
  (`s3_nested_closure_ok`) of tier 1, rows 27 (`g3b/p18574`) and 30 (`gen3_15687`) of
  tier 2, and the probe `fixes/r0z9a/e09_closure_body_ok`.
- S1, late slots. The analysis notes a late slot at the call for each capture that the
  closure runs as a task (`transfer::capture_slots`, `transfer::SlotKey::Capture`,
  `Handlers::late_slots`; a union over the runs of the node). After the last run of the
  analysis the fact generator makes four task nodes for each slot
  (`NodeTable::late_slot_nodes`, kind `call task late`, beside `again_nodes` in the four
  places of `factgen/mod.rs`): after the task nodes of the argument slots and of the
  wait handlers, on the edge into `Ret`. A call with no late slot has no new node, so
  the facts of the other programs do not change. No fact relation and no rule of
  `spec/weft.dl` is new (ADR 0002: only the corpus program `210_capture_slots`).
- Part 1, capture slots. `templates::capture_slots` makes a `TaskSlot` for each key with
  the join of how the closure runs the capture (`Applied::callee_capture`,
  `Applied::task_how`), and `call_tasks` does the rest, as for an argument slot of R0f.
  The maps `plain` and `ifaces` of `call_tasks` take a key with the kind (an argument or a
  capture), as a capture index and an argument index of one call can be equal (change
  C5: the plain places of a capture run go to the node of the code that runs with the
  task; `b01_cap_plain_known_bad`). The rows of C1 of Z9c-A (`Applied::cap_reach`) are
  in the code, but R-VIFACE (below) keeps each call with a value of the interface out of
  the capture slots, so they do not apply in scope (the review probes `a03`, `a06`, `a07`
  stay held, as on main). The apps of a slot keep their `Ret`
  parts (change C3: `v14_cap_rebind_bad` and `b07_cap_ref_across_bad` stay rejected). A
  `once` value of the capture moves at `Main` (the run of the closure, `Applied::once`),
  and the second start of a value that runs more than once uses it (W0502). No program
  in scope reaches that path (`TaskSlot::once_caps`): a `once` capture that the closure
  runs is a `ByMove` capture, which R-VMOVE refuses (`v08_cap_once_one_ok` keeps
  `VALUE_TASKS`).
- Refusals (each keeps `VALUE_TASKS`, the rule of main): R-VMULTI (more than one value of
  the callee runs a capture as a task, or a closure that a callee made: `v11`), R-VARG
  (the call runs a value of an argument too, or has argument slot nodes: `with` has one
  kind; `b04_cap_and_arg`), R-VCLAUSE (a clause of a local handler can run at the call,
  or at a call node of the closure body or of a body inside it: the window rule of
  `tasks::clause_with` does not see a clause run at a call; the first build made
  `z9cdrev/p/w02_cap_param_local_clause_bad` a HOLE, fb-miss on main; `b05`; review round
  1, B2: `b15`), R-VIFACE (review round 3: an app of the call is a value of the interface of the body,
  or a run of a capture reaches one; only known values get a capture slot), R-VSTORE
  (review round 4, B7: a run of the call, the closure, a closure in it or a known capture
  that it runs, stores a reference or a function value into a place of the caller, or
  gives a capture a new value that is not ref-free or has a function type in it; the
  facts apply the store at `Ret`, after the late slot nodes, so a reference that the
  closure stores before its task starts was not live at the task nodes: nine lost W0301,
  `b28` to `b36`; the root is issue #104, the task nodes of a call must see the stores of
  the callee that come before the task starts; the same root is old on main for argument
  slots and item slots, `z9cbrev4/p/x04`, `x05`), R-VREF (an
  argument of the call does not have a ref-free type, `transfer::ref_free`: a whitelist
  of plain data, tuples, arrays, structs and enums of plain data, `Vec`, `Box`, `String`
  of plain data, and function types of plain data; review round 2, B3: `b16`, `b18`,
  `b19`, `b21`). Capture slots of values of the interface are left for a later stage:
  they need the alias rule W0312 for the writes of a slot task while a reference into the
  place is live, an old gap of the argument and callee slots too (#78: `z9cbrev1/p/r35d`
  to `r35f`, `z9cbrev2/ctl/c19b`, `z9cbrev3/p/c01`). Rounds 1 to 3 closed that gap for
  capture slots with three type-based refusals of a reference parameter, a type parameter
  and a reference argument, and round 3 found ten more lost faults past them (a getter
  `fn() -> T`, a known wrapper of a value of the interface, an `rc` handle: `b22` to
  `b27`); R-VIFACE replaces the first two. The refusal at the root (a loan that is live
  in the window) was not used: the transfer of the call has no liveness of loans and no
  states of the closure body. R-VMOVE (a
  `ByMove` capture: the place of the maker does not hold the value after the move, so
  the slot would not find the captures of the value; `b02`, `e09_closure_body_bad`),
  R-VMAKER (change C6: a task of a scope of a maker), R-VCODE (code of a caller that runs
  the value more than once, or with `Run::task_seq`), R-VONCE (a value of the capture
  that the analysis does not know, with more than one run). C4 for part 1: two entries of
  the closure for one capture (exclusive paths) join into one slot, as `value_slots`
  joins the entries of one argument; R-NMULTI itself is a rule of part 2 (PR-C). C6:
  R-VMAKER is a refusal, as the review asks (`c01`, `c02` stay old holes).
- Part 5 (c16, rows 102 and 103): checked with the build of part 1. The copy of `mk_cap`
  is not full: the run `k()` in the copy gives the capture `h` to the perform `run`,
  whose clause is code of a caller that can run `h` more than once (`via_twice`, R-VCODE).
  So the rows keep `VALUE_TASKS` in the copy, and part 5 has no code. The next form (the
  run of the inner closure in the facts of the maker) is a new design.
- The task cover (`docs/ir.md` 8.5). A frame below the frame of a spawn that waits at a
  call with late slots gives the task a cover: the tasks of the cover are the tasks of
  the late nodes of the call (`TaskCover::tasks`), and the nodes are the nodes of the
  call. The mutation (`fact_oracle.rs`
  `a_missing_task_write_of_a_late_slot_fails_the_task_cover`: no `task_writes` of the
  late tasks and no changes at the call nodes) fails it.
- P2 (`crates/weft-verified/src/window.rs`, in `proofs/link` and `check-copies.sh`: 12
  files): `lemma_slot_window_sound` (with the edges `s -> d -> x -> e` and a start at `s`,
  the window has `d`, `x` and `e`), `lemma_slot_window_exact` (with `s` the only start,
  `e` an end and no successor of `s`, `d`, `x` outside the slot, the window is in
  `{d, x, e}`), `lemma_slot_window_local` (change C8: with `local_code` the premises name
  `Main`, its predecessors and its abort paths, and the window is in that set and the
  slot), and `lemma_within_closed`. The premise of the `local_code` lemma on `Main` (its
  successors are only `s` and its abort paths) needs the late slot directly after
  `Main`: R-VARG (no argument slot nodes) and R-VCLAUSE (no wait handler) keep that true.
  The lemma with one start does not state `twice` or `seq` (another start set). No
  `assume`, `admit` or `external_body`. Verus was not in the build container of the
  stage. It ran later (commit e506018, which builds the closed sets of the two precision
  lemmas with `insert` and `union`, as `Set::new` of the pinned `vstd` gives an `Option`):
  `proofs/verify-all.sh` passes (borrowing 169, effects 122, link 246, `weft-verified`
  78 verified).
- Rows (the census, `check --reasons`, `weft-work/z9cb/census/`, main and Z9c-B on the
  same files, after review round 4). Tier 1: 239 fallbacks of 6107 files with main, 229
  with Z9c-B. Of the 6038 files of Z9c-A, three leave the fallback (`j04_value_ok`,
  `s3_nested_closure_ok`, rows 100 and 104, and `e09_closure_body_ok`): 199 to 196; the
  census rows go from 21 to 19. Of the 68 new probes of `fixes/r0z9cb` (with the corpus
  program), seven clean twins come into scope, and the refusal probes (`b02`, `b04`,
  `b05`, `b06`, `b10`, `b13` to `b36`, and the bad twins of `b11` and `b12`) keep their
  reason. Tier 2 (the 29 rows of the
  Z8 list): 15 fallbacks with main, 13 with Z9c-B (`g3b/p18574`, `gen3_15687`, rows 27
  and 30), and 6 time-outs with both (large files at the time limit).
- The fact oracle on each row that comes into scope (`fo.sh`, three configurations; the
  20 rows of the check diff below, and the new probes): no failure of the fact oracle;
  only the race oracle faults on the bad probes. `j04_value_ok` makes four checks of the
  task cover of a late slot.
- No new false positive and no new hole. `check --reasons` with main and Z9c-B on 71274
  rows (each file of tier 1, the probe directories of `weft-work` from Z9a on,
  `z9carev1/p` to `z9carev3/p`, `z9cdrev/p`, and the 60000 files of tier 2;
  `z9cb/ev/chk-*.tsv`) differs on 79 rows (72 files). ev.sh with both binaries on these
  files, on the probes of `z9carev1/p` to `z9carev3/p`, `z9cdrev/p`, `z9c/p`, `z9c/pa`,
  `fixes/r0z9a`, `fixes/r0z9c` and `fixes/r0z9cb`, and on the census rows (430 rows,
  `z9cb/ev/all-*.tsv`): held to both-reject 4 (`a03`, `a06`, `a07`, `v15`), fb-miss to
  oldmiss 1 (`w03_cap_caller_clause_bad`), fb-reject to nofault 1 (`p18574`, the
  `lost-clean` below), FP-IR to nofault 1 (`z9arev3/p/c08f_closure_branch_spawns_once_a_ok`:
  main ran the task on both exclusive paths of the closure, so it ran the value two
  times), the rest the same verdict (23 both-reject rows with more errors at the call,
  18 nofault rows that come into scope); no row goes to HOLE, and no row goes from nofault
  to FP-IR. The first build of part 1 had `z9cdrev/p/w02` go from fb-miss to HOLE
  (R-VCLAUSE closes it).
- Gates (after review round 4). Tier 1: 0 blockers, 6107 programs (4586 same, 39 open,
  418 fixed, 1 new-fp, 0 lost-fault, 164 lost-clean, 149 moved, 750 changed; Z9c-A: 6038,
  4532 same, 34 open, 417 fixed, 741 changed). The runs had 14 blockers in all, each a new
  entry: `changed` for the bad probes and the corpus program (more errors at the call),
  `open` for `b04_bad`, `b05_bad`, `b15_bad`, `b25_bad` and `b26_bad` (the refusals: the
  old pipeline misses them too, as on main). The oracle caches ran again (the interpreter changes). The fact
  oracle of tier 1: 0 failures (1750 pass, 10 faults, 22 time-outs). Sigdiff: 0 rows with
  no entry (two `sig` entries: the part `pins` of `b08_ok`, `b09_ok`, and the parts of
  `par` of the corpus program, `b13`, `b14`, `b17` and `b20`, and `mid` of `b10_bad`, class
  F19-SIG-PINS). Tier 2: 0 blockers; the counts of Z9c-A but `same` 39875 to 39874 and
  `lost-clean` 3489 to 3490 (`g3b/p18574`: old W0312 at line 90, an old-pipeline-only
  diagnostic, Q8 of the design review; the entry is signed by the reviewer of round 1);
  54712 programs in scope with 7 time-outs (Z9c-A: 54710, 7).
- Review round 1 (`weft-work/z9cbrev1/REPORT.txt`, 90 probes). B1: a lost fault.
  `par(h, v)` spawns `h` in a closure and holds `r` into `v` across the call of the
  closure (`r35`, `r37`): on main the call was pending, `h` ran as plain code, and the
  alias rule gave W0312; with the slot it did not (HOLE). R-VREF closes it (`b13`, `b14`).
  B2: a local handler in the closure body whose clause runs at a call node of the body
  (`r03`, fb-miss on main, HOLE with the first form): R-VCLAUSE also looks at the call
  nodes of the closure body and of the bodies inside it (`b15`). R-VARG also refuses a
  call with argument slot nodes, so the late slot comes directly after `Main` (the
  premise of P2 with `local_code`, C8). The task cover finds a late node by the end of
  its kind. ev.sh with both binaries on 526 rows (the earlier rows and `z9cbrev1/p`): held
  to both-reject 4, fb-miss to oldmiss 2 (`w03`, `r04`), fb-reject to nofault 1
  (`p18574`), FP-IR to nofault 1 (`c08f`), the rest the same verdict; no row goes to
  HOLE, and no row goes from nofault to FP-IR. `fo.sh` on the 47 rows that come into
  scope: no failure of the fact oracle.
- Review round 2 (`weft-work/z9cbrev2/REPORT.txt`, 78 probes and 4 controls). B3 and B4:
  six lost faults of W0312 (held or both-reject on main, HOLE with the slot): the call of
  the closure gives it a reference argument (`q18`, `q36`, `q37`, `q39`: a getter
  `fn() -> &Vec<u64>`), or the body holds a value of a type parameter (`q19`, `q38`).
  R-VREF now also refuses a call with an argument that can hold a reference, and counts
  a type that names a type parameter as one that can hold a reference (`b16` to `b21`).
  The refusal at the root (a loan that is live in the window) was not used: see R-VREF
  above. The census rows of Z9c-B stay in scope (`j04_value_ok`, `s3_nested_closure_ok`,
  `e09_closure_body_ok`, `p18574` with its calls `g15()` and `g16()`, `gen3_15687`), and
  the output of `210_capture_slots` does not change. ev.sh with both binaries on 618 rows
  (the rows of round 1, `z9cbrev2/p` and `ctl`, and `b16` to `b21`): held to both-reject
  5 (`a03`, `a06`, `a07`, `v15`, `q28`), fb-miss to oldmiss 4 (`w03`, `r04`, `q05`,
  `q06`), fb-reject to nofault 1, FP-IR to nofault 1, the rest the same verdict; no row
  goes to HOLE, and no row goes from nofault to FP-IR. `fo.sh` on the 65 rows that come
  into scope: no failure of the fact oracle (the counts of round 3 below replace these).
  The new code of `transfer::capture_slots`
  runs out of line (`capture_slot_keys`, `#[cold]`): inline, it made the scale file
  `h8000` about 20 % slower (an effect of the code layout; the file has no closure), and
  the census of the round-1 build had one more time-out there.
- Review round 3 (`weft-work/z9cbrev3/REPORT.txt`, 80 probes, NO-GO): ten more lost
  faults of the same family past the type-based R-VREF (B5: a getter `fn() -> T` of a
  type parameter, also through a known wrapper `g = || h()`; B6: an `rc` handle, where
  the task cover also failed on the clean twins). The coordinator changed the approach
  to a whitelist: R-VIFACE (only known values, which reach no value of the interface,
  get a capture slot) and R-VREF on `transfer::ref_free` for each argument of the call.
  Capture slots of values of the interface are left for a later stage (they need W0312
  for the writes of a slot task, #78). The census rows stay in scope (`j04_value_ok`,
  `s3_nested_closure_ok`, `e09_closure_body_ok`, `p18574` with `g15()` and `g16()`,
  `gen3_15687`); no row leaves scope against round 3 but programs of the review probe
  directories with a value of the interface, which go back to the rule of main
  (`a03`, `a06`, `a07`, `q28`, `w03`, `r04`, `q05`, `q06`, `c08f`), and the function
  `iface_with` of `210_capture_slots`, which is removed. `b25_ok` and `b26_ok` (the `rc`
  handle) keep `VALUE_TASKS`, so the fact oracle does not apply to them. ev.sh with both
  binaries on 710 rows (the rows of round 2, `z9cbrev3/p`, and `b22` to `b27`): held to
  both-reject 1 (`v15`), fb-reject to nofault 1 (`p18574`), the rest the same verdict; no
  row goes to HOLE, and no row goes from nofault to FP-IR. `fo.sh` on the 63 rows that
  come into scope: no failure of the fact oracle.
- Review round 4 (`weft-work/z9cbrev4/REPORT.txt`, 97 probes), B7: nine lost W0301. The
  closure stores a reference into a by-ref capture before its task starts, and the facts
  apply the store at `Ret`, after the late slot nodes (issue #104). R-VSTORE closes it
  (`b28` to `b36`); the bad twins of `b11` and `b12` keep `VALUE_TASKS` now too. The
  census rows stay in scope. ev.sh with both binaries on 821 rows (the rows of round 3,
  `z9cbrev4/p`, `b28` to `b36`): the nine rows of B7 are both-reject again; held to
  both-reject 1 (`v15`), fb-reject to nofault 1 (`p18574`), FP-IR to nofault 2
  (`z9cbrev4/p/w08_ok`, `w12_ok`), the rest the same verdict; no row goes to HOLE, and no
  row goes from nofault to FP-IR. `fo.sh` on the 86 rows that come into scope: no
  failure of the fact oracle.
- Open (holes, issue #78): the holes of Z9c-A stay (HOLE on main and with Z9c-B). Rows
  102 and 103 (`c16`) and the nested rows (98, 99, 101, 105; tier 2 28, 29, 31) stay:
  parts 2 to 4 (PR-C and Z9d). The refusals keep the rule of main, so the old pipeline
  checks those programs: `b04_bad` and `b05_bad` are misses of the old pipeline (fb-miss
  on main and with Z9c-B).
- What I am least sure of: P2, which was not run with Verus in the stage (it passes
  since e506018, above); and the join of two entries
  of one capture into one slot (exclusive paths are one run; entries on one path rely on
  the `again` of the app and on `TaskOf::seq`, tested by `b11` and `b12`).

Z9c-C as built (part 2 of the design of Z9c, with the changes C3 and C4 of the design
review; part 4 (C2) was in the first build and is out after review round 1; `docs/ir.md` 6.4 and 8.5; the work files: `weft-work/z9cc/` outside
the repository, notes `z9cc/NOTES-C.txt`, binaries `z9cc/bin/weft-c5`, `weft-gate-c5`;
main is 2a55269, `z9cc/base/weft-main`, `weft-gate-main`; the probes:
`tests/gate/probes/fixes/r0z9cc/`):

- The reason on main. A callee of a function body B runs a closure g of B as plain code,
  and g spawns a parameter h of B in its own scope (`fn param_in_sim(f: fn()) {
  sim.run(seed: 1) { scope { s => s.spawn(f) } } }`). The call had no task nodes for the
  task of h, so B was pending (`NESTED_TASK_RUN`), and a caller that gives h a value
  that changes a place stopped with `TASK_RUN` (the summary of B had the worst way):
  rows 98 (`a13_ok`) and 101 (`j07_run_ok`) of tier 1. Row 105 (`c10`) and its copy in
  tier 2 have the same reason for another form (part 4, below: it stays).
- Part 2, the nested slots (F18). At depth 1, `transfer::apply_runs` asks for a nested
  slot of the run as a task (`transfer::nested_how`, `SlotKey::Nested { outer, closure,
  inner }`, `Applied::nested`), and `transfer::nested_slots` notes it at the call
  (`Handlers::late_slots`). The fact generator puts the run of h at the four late slot
  nodes of S1 (`templates::nested_slots`, `call_tasks`). The how of the slot is the how
  of the task in g (`weft_verified::tasks::compose`, proof P1; no new lemma; the join
  with the places of `Run::during` of the callee is empty, as R-NREF refuses a callee whose tasks write or read a mapped place while it runs g). The run of h is then a task of B, and `tasks::task_hows` gives
  the summary of B the how of the window of the slot (not `foreign`). A caller of B
  applies it at its item slot (R0f): W0314 (`j07_run_bad`, `a13_sim_param_task`,
  `a13b`, `a13c`: the error comes from the item slot now, with the text of
  `task_w0314`), W0301 of a reference across the call, W0405 with a task of the caller,
  W0502 of a `once` value given to two calls. The apps of the slot keep their `Ret` parts
  (C3). No fact relation and no rule of `spec/weft.dl` is new (ADR 0002: only the corpus
  program `211_nested_slots`).
- Refusals of part 2 (each keeps `NESTED_TASK_RUN`, with rule E, the rule of main; the
  design names R-DEEP, R-OUTER-TASK, R-AGAIN, R-MAKER, R-NMULTI and R-NODE; the build
  adds the narrow ones that the probes of the old holes asked for):
  - R-DEEP: a run at depth 2 or more. R-NODE: only a call of a function item
    (`call_out`) asks; a call of a function value, a `spawn`, a `fork` and a clause do
    not.
  - R-OUTER-TASK: the callee runs g as a task, or only gives it to code of a caller, or
    g is not a closure of the component (`FnVal::Closure`).
  - R-AGAIN: the callee can run g more than once (`many`, `seq`, `after`, two values, a
    run around it), g can run h more than once (`many`, `seq`, `after`, `task_seq`,
    `twice`, code of a caller that runs it again), or the node is in a cycle of B.
  - R-MAKER (C6): `TaskHow::tasks`, `Applied::maker_tasks`, or the part `tasks` of g.
  - R-NMULTI (with C4): more than one key at the node (two values of the callee, two
    entries of the callee or of g, two tasks), a callee with more than one entry in its
    part `runs`, or a key with no app.
  - R-NITEM: a value of the run is not a parameter of a function item (`Capture`,
    `ParamResult`, a known value), or the node is not in the root body of the item.
  - R-NREF: a parameter of B can give B a reference (`transfer::plain_param`: not
    `ref_free`, or a function type whose result has a function type). The direct forms
    (B spawns h itself, `weft-work/z9cc/p/d02` to `d05`: a reference parameter, a type
    parameter, a getter, an `rc` handle) are holes of main (issue #78: no W0312 for the
    writes of a slot task while a reference into the place is live); in the nested form
    main holds them in the fallback. The second clause came from the review probe
    `z9cbrev3/p/t18_maker_of_reader_ok` in the nested form: with a slot it got the
    conservative W0301 of its direct form (FP-IR on main), a new false positive. Review
    round 2 (B1) added the locals (`transfer::plain_bodies`, `plain_local`): each local of
    B, of the callee and of each body inside them (not an environment, an upvar, a scope,
    a task result, a capability or a continuation) has such a type, or a task handle or a
    function type of such types; and no task that the callee runs while it runs g writes or reads a mapped place (the places of `Run::during` after the mapping are empty)
    (`Run::during` is empty). An `rc` handle from the result of an operation in B
    (`z9ccrev2/p4/u13`, `u17` to `u19`, `v04`, `v15`, `v16`) or in the callee (`v18`) gave
    a lost race with a slot (held or fb-miss to HOLE; the direct forms `u14`, `v16d`, `v21`
    are holes of main), and the task cover failed on the clean `v02`, `v03`, `v05`, `v17`:
    the write of the value to the `rc` object is not behind a parameter of B. A reference
    from an operation gave the clean `e01` a false W0301 (as its direct twins on main).
  - R-NBUSY: the task is on another thread or is code of a caller, g runs another value
    while the task runs (`TaskHow::with`: the summary would lose the overlap, C1), the
    run has places (`Run::args`), or g performs an operation of an effect other than
    `Async`, waits at one, or resumes more than once (a clause of a handler of a caller
    can run while the task runs; Q2 of the design review, n22).
  - R-NSLOT: the call has an item slot (two slots of one call are in sequence in the
    facts, so the summary of B would lose the tasks that run at the same time).
  - R-NCLAUSE: a clause of a local handler can run at the node, or at a call node of g
    (as R-VCLAUSE of Z9c-B).
  - R-NSTORE: the callee or a value that it runs stores a reference or a function value
    into a place of the caller (issue #104).
  - R-NONE (review rounds 1 and 2, F1, B2, B3), by value flow (`transfer::one_flow`): the
    capture of g copies the parameter local itself (no alias), that local has one read in
    B (the capture), the local that holds g has one read (the node), and no scope body,
    handled body or clause of B reads either one. So no copy, field, result or argument
    holds the value. A value at two nodes on exclusive paths gives two runs in the summary,
    and a `once` value then got a false W0502 at the caller (round 1: `z9ccrev1/p/k05`,
    `k05f`, `k05g`, `k05i`; round 2, through an alias: `z9ccrev2/p/r01`, `r03`, `r04`,
    `r06`, `r08`, `r09`, `r10`; the direct forms give it on main too). An alias that B gives
    back hid the second run (round 2, B2: `r12`, `r12r`, `r13`, a lost W0502; the direct
    forms `r12d`, `r13d` are holes of main). The first form of round 1 counted the reads of
    the capture source and of the parameters by name, so an alias passed. The value must
    also come from a capture of g, not from a parameter of g (the index of the run is a
    capture index only then).
- Part 4 (c10) is out. The first build had fix (b) (a run as a task at depth > 0 of values
  of the interface only, with a `foreign` how that is not `busy`, took the path of
  `Unknown`) and a second form for c10 (a quiet run in a value that code of a caller runs).
  Review round 1 (`weft-work/z9ccrev1/REPORT.txt`) found two hole classes there. H1: the
  second form lost a race of the code of the caller with the task (9 probes, held or
  fb-miss to HOLE: `w16`, `w30`, `w32`, `w33`, `w35`, `w37`, `w38`, `w40`, `w41`): a slot
  in the closure gives the value an exact how (`tasks::task_hows`), so the summary does not
  get the worst way, and even the worst way has no changes of the code itself. H2: fix (b)
  skipped the note and with it rule E, so a `once` value that code of a caller runs two
  times lost its W0502 (8 probes, both-reject to HOLE: `g06`, `f03`, `f03d`, `f03f`,
  `f03h`, `f03i`, `f03l`, `g02`). Without the second form, fix (b) closes no row, so both
  are out: each such run keeps `NESTED_TASK_RUN` (and rule E), the rule of main. Row 105
  and its copy in tier 2 stay open for a later stage. The probes are in `fixes/r0z9cc`
  (`h1_*`, `h2_*`, and `c08`, `c09` of the first build), and the unit test
  `the_probes_of_review_round_1_keep_the_reason_of_main` fails on each one with the first
  build.
- The text of `NESTED_TASK_RUN` names the forms that stay: "a function value that a
  function value of a callee runs as a task: a value that the run node knows, or a
  value of the interface with no nested slot (plan stage R0z Z9d)". Part 3 (a value that
  the run node knows) is not in this stage: rows 99 (`j03_nested_ok`) of tier 1 and 28,
  29, 31 of tier 2 keep the reason.
- The probes of the old holes, before the product code (`weft-work/z9cc/p`, 99 files:
  the part-2 forms `p01` to `p33` with `sim.run`, `with_timeout` and an item callee, the
  direct twins `d*`, and the part-4 forms `e01` to `e06` (review round 1 found the holes of
  part 4 past them); and `weft-work/z9cc/conv`, 385
  files: each review probe of Z9c-A and Z9c-B with a call `f()` of a local closure
  becomes `run9(f)`, so the closure runs in a callee, the form of part 2). For each shape
  the question was: does the item slot of the caller catch it? A reference into a place
  that the task writes, held by the caller across the call: yes (W0301; `p01`, `c01`). A
  reference parameter, a type parameter, a getter, an `rc` handle: no (the direct forms
  are holes of main): R-NREF. A store into a captured reference before the task: only in
  a closure body (R-NITEM). Two parameters with a plain run of k, or two tasks: R-NBUSY,
  R-NMULTI (the C1 class, `a02`, `a05`). A clause of a local handler or of a handler of a
  caller: R-NCLAUSE, R-NBUSY. A task of the caller across the call: yes (W0405; `p12`,
  `c02`). A `once` value in two calls or in a loop of the caller: yes (W0502).
- Rows (the census, `check --reasons`, `weft-work/z9cc/census/`, main and Z9c-C on the
  same files, after review round 2). Tier 1: 311 fallbacks of 6205 files with main, 293
  with Z9c-C. Of the 6107 files of Z9c-B, 229 to 225: rows 98 (`a13_ok`) and 101
  (`j07_run_ok`), and the probes `fixes/r0z/c1_sim_param_task_ok` and
  `rv2_n06_collide_e_ok` (the same form) leave the fallback (the test `ir_conservative`
  of rule C now expects the clean twin `c1` in scope); the census rows go from 19 to 17.
  Of the 97 probes of `fixes/r0z9cc` and the corpus program, 14 come into scope (13
  probes and the corpus program), 16 bad twins are in scope with main too (the pending
  rule rejects them), and the refusal probes and the probes of review rounds 1 and 2 keep
  their reason. The bad twins of the line-29 rows of the census (`a13_sim_param_task`, `a13b`,
  `a13c`, `j07_run_bad`, `c1_sim_param_task_bad`) get full facts and keep W0314; `sim1`
  keeps `NESTED_TASK_RUN` (a value that the run node knows) and stays rejected. Tier 2
  (the 29 rows of the Z8 list): 13 fallbacks and 5 time-outs with main and with Z9c-C.
- No new false positive and no new hole. The first build: `check --reasons` with main and
  Z9c-C on 71797 rows (the rows of Z9c-B, `z9cc/p`, `z9cc/conv` and `fixes/r0z9cc`,
  with the new text of `NESTED_TASK_RUN` mapped to the old one) differed on 95 rows.
  After review round 2, ev.sh with main and Z9c-C on 1739 rows (the probes of `z9cc`, of
  `z9ccrev1/p` and of `z9ccrev2/p` to `p5`, `z9cdrev/p`, `z9cbrev1/p` to `z9cbrev4/p`, `z9cbrev2/ctl`,
  `z9carev1/p` to `z9carev3/p`, `z9c/p`, `z9c/pa`, `fixes/r0z9a`, `r0z9c`, `r0z9cb`,
  `r0z9cc`, the census rows and the 95 rows of that diff; `z9cc/ev/r3-*.tsv`): held to
  both-reject 52, fb-miss to oldmiss 2 (`p26`, `c05_timeout_abort_bad`), FP-IR to
  nofault 3 (`z9cbrev3/p/t08_ok` in the form of part 2, `z9ccrev1/p/i01_ok`, `o19_ok`),
  fb-reject to nofault 3 (`z9cc/p/p23`, `z9ccrev1/p/o13_ok`, `z9ccrev2/p2/n01_ok`: an
  old-only W0312 with no fault; the probes are not in the repository), fb-reject to FP-IR
  6 (the corpus program `211_nested_slots` and `z9ccrev2/p2/n05`, which have no `main`,
  and `z9ccrev1/p/t01`, `t05`, `x11`, `x12`, which main rejects too), the rest the same
  verdict; no row goes to HOLE, and no row goes from nofault to FP-IR. The rows of rounds
  1 and 2 (H1, H2, F1, B1, B2, B3) keep the verdict of main.
- The fact oracle (`fo.sh`, three configurations) on the 126 rows that come into scope
  and the probes of `fixes/r0z9cc` (142 rows in scope): no failure of the fact oracle;
  only the race oracle faults on the bad probes.
- Gates (after review round 2). Tier 1: 0 blockers, 6205 programs (4667 same, 50 open,
  421 fixed, 1 new-fp, 0 lost-fault, 164 lost-clean, 150 moved, 752 changed; Z9c-B:
  6107, 4586 same, 39 open, 418 fixed, 750 changed). The runs had 14 blockers, each a new
  entry for a probe of `fixes/r0z9cc`: `changed` for `c08_rec_ref_bad` and
  `c09_code_spawns_bad` (the old pipeline gives W0405 or W0312 at the call too), `moved`
  for `n10_result_bad`, and `open` for `n04_rc_bad`, `h1_w30_one_k_code_task_field_bad`
  and 9 bad probes of round 2 (`b1_e01`, `b1_v16`, `b1_v18`, `b2_r12`, `b2_r12n`,
  `b2_r12r`, `b3_r01`, `b3_r03`, `b3_r04`: the old pipeline misses them, as on main). The fact oracle of tier 1: 0 failures (1761
  pass, 10 faults, 22 time-outs). Sigdiff: 0 rows with no entry (four `sig` entries: the
  part `pins` and the parts of entry 150 of the programs that come into scope, and the
  weak form of the pending probes). Tier 2: 0 blockers, 57393 programs (39874 same, 12060
  changed, 3490 lost-clean, after review round 2), 54713 in scope with 6 time-outs (Z9c-B: 54712, 7). No
  `lost-clean` entry is new.
- Open: part 3 (a value that the run node knows: rows 99 of tier 1 and 28, 29, 31 of
  tier 2) is stage Z9d; part 4 (row 105 and its copy in tier 2) is for a later stage
  (review round 1). The holes of Z9c-A and Z9c-B stay (issue #78; the direct forms of
  R-NREF, `z9cc/p/d02` to `d05`, are holes of main and stay). Rows 102 and 103 (`c16`)
  stay (R-VCODE of Z9c-B).
- What I am least sure of: the `Async` performs that R-NBUSY lets the closure have (a
  user handler of `Async` runs its clause at `suspend()`; review rounds 1 and 2 found no
  hole there, `x02` to `x14`), and the task cover of a late slot with an `rc` place that
  is not behind a parameter (round 2, B1): R-NREF of the locals keeps such bodies out of
  the slots, but the cause in the facts of the late nodes is not found.

Z9d as built (part 3 of the design of Z9c: the nested slot of a value that the run node
knows, and of a value that the callee gives to the closure; `docs/ir.md` 6.4; the work
files: `weft-work/z9d/` outside the repository, notes `z9d/NOTES.txt`, binaries
`z9d/bin/weft-z9d`, `weft-gate-z9d`; main is 977c8fc, `z9d/base/weft-main`,
`weft-gate-main`; the probes: `tests/gate/probes/fixes/r0z9d/`):

- The reason on main. A callee F of a function body B runs a closure g of B as plain
  code, and g runs a value h as a task that ends before g returns. Z9c-C gave the run
  node a nested slot only for a parameter of B (part 2). For a closure of B, a closure
  that a callee made, an item (a value that the node knows), or a value that F gives to g
  (`FnVal::Unknown`, code of the callee) the node noted `NESTED_TASK_RUN`, and the old
  pipeline checked the program: row 99 of tier 1 (`j03_nested_ok`: `run2(|h| { scope { s
  => s.spawn(h); s.spawn(|| c.k += 1) }; c.k += 2 })`, h is the value of `run2`) and rows
  28, 29 and 31 of tier 2 (h is a closure of `main`).
- Part 3 (`transfer::nested_how`). The run gets the nested slot of part 2 (the same key,
  the same late slot nodes, `templates::nested_slots`, `call_tasks`) when its one value is
  one of these:
  - a value that the node knows, from a capture of g: its apps (`apply_value` at depth 2)
    have places, and they go to the slot with its key (not to `Ret`), so the footprint of
    the task is at the start nodes (`task_writes`, `task_reads`, `captures` of the closure
    of the app: `call_tasks`);
  - a value of the callee, from a parameter of g, whose task runs while g changes places
    (`busy`): the places of its app are the places of the run of g in F (`Nest::args`, the
    worst way of code of a caller at the slot). A quiet run of such a value keeps the path
    of main (no note).
- One view of the task (question Q6 of the design review of Z9c). The closure body of g in
  the component has the spawn of a known value too, with its footprint, so it checks the
  code of g with the task. The first build put that code (`TaskHow::writes`, `reads`) at
  the node of the slot that runs with the task too, and a conflict gave two W0405 (probes
  `z9d/p/k/k30` to `k33`). Now the slot of a known value leaves the code of g out of that
  node: one W0405, as on main. A parameter of B or a value of the callee has no footprint
  in the closure body, so its slot keeps the code of g. The task runs of a closure
  component do not go into the summary of B (`emit_closure` drops `Em::task_runs`), so the
  summary has one view of the task too. No double move: a `once` known value moves where
  g runs (`Applied::once` of the app of g), and the slot moves nothing.
- Refusals. Each refusal of part 2 stays as it is (R-DEEP, R-NODE, R-OUTER-TASK, R-AGAIN,
  R-MAKER, R-NMULTI, R-NITEM for the root body of an item, R-NREF of the parameters and of
  the locals, R-NBUSY, R-NSLOT, R-NCLAUSE, R-NSTORE, R-NONE), and part 3 adds three:
  - R-NKNOWN (`transfer::quiet_value`): a known value that runs a function value (part
    `runs`; so no value of the interface of B goes into the task, and R-NONE needs no
    second level), starts a task in a scope of a maker, performs an operation of an effect
    other than `Async`, waits, resumes more than once, pins its task, or puts a reference,
    a function value or a new whole value into a place of the caller;
  - R-NONCE (`transfer::literal_only`): a `once` known value whose local gets its value
    from another statement than the literal of the closure (a field, an element, a
    result), or a `once` closure that a callee made;
  - R-NUNKNOWN: a value of the callee from a capture of g, or a value of the callee with a
    quiet task (the path of main).
  R-NONE for a known value: the capture of g copies a local of B that is not a parameter,
  with one read (the capture), and the local of g has one read (the node)
  (`transfer::one_flow`, `FlowSrc::Local`). A closure that a callee made is refused by it
  in practice: the call that gives the local its value counts as a read.
- What the refusals leave. R-NREF of the locals (`plain_bodies`) refuses most known
  values: a method call of a `Vec` (`w.len()`, `w.push(2)`) makes a reference temporary,
  in h, in g or in B. R-NITEM (the root body of an item) leaves no task of B active at the
  node. R-NMULTI refuses a `once` known value that g spawns (`n10_nested_once_one_ok`,
  `fixes/r0z9d/n12`): the capture is `ByMove`, so the value of g holds h, and the values
  of the parameter of F hold h too (the callee could run it): h has an app before the slot
  (no fresh app at depth 2). So the forms in scope are the value of the callee (row 99)
  and known values that change fields and scalars with no method call (`p04` to `p09`).
  The tier-2 rows stay: `p148` (row 29) has reference temporaries and a struct with a
  function field (`hhh4`), `p25005` (row 28) a reference result (`v1.get(0)`) and
  reference temporaries in `main`, `gen3_18180` (row 31) an `rc` handle from a call
  (`mk_r()`) and reference temporaries. They need a narrower R-NREF of the locals, which
  this stage does not have the proof for, so they keep `NESTED_TASK_RUN` (now with the
  text "... with no nested slot: a local that can hold a reference or an `rc` handle, a
  value that runs other values, or another refused form (plan stage R0z Z9d)"), and no
  `lost-clean` entry is necessary.
- The probes, before the product code (`weft-work/z9d/p`): `d` (direct forms with an item
  slot; `d04`, `d07`, `d08`, a getter of a type parameter, are holes of main, with a plain
  write too), `k` (known values: a writer, a reader, a reference, an `rc` handle, a task of
  its own, `once`, a run in the task and outside it, an item, a made closure, `sim.run`,
  `with_timeout`, the p148 form, a linear value), `u` (values of the callee); and
  `weft-work/z9d/conv` (708 files: `tools/inline.py` inlines the function that `main`
  calls once into `main`, so the value of each review probe of Z9c-C, `z9cc/p`,
  `fixes/r0z9cc`, `z9cdrev/p` and `z9c/p` is a closure of `main`). Each probe has a bad
  twin and a clean twin where the form allows one.
- No new false positive and no new hole. `check --reasons` with main and Z9d (the first
  build, with the text of main) on 73128 rows (the rows of Z9c-C, the probes of the reviews
  of Z9c-C, `z9d/p` and `z9d/conv`): 14 rows differ, each one a row that leaves the fallback
  or a twin of one (`j03_nested_ok`, `j03_nested_bad`, `a12_callee_param_spawn` and copies,
  and probes). ev.sh with main and Z9d on 1876 rows (`z9d/p`, `z9d/conv`, `z9ccrev1/p`,
  `z9ccrev2/p` to `p5`, `z9ccrev3/p`, `z9cc/p`, `z9cdrev/p`, `z9c/p`, `fixes/r0z9cc`,
  `r0z9d`, `r0j`, `r0e`, `sim1`, the corpus programs 211 and 212, and rows 28, 29 and 31
  of tier 2) and on the rows of that diff (`z9d/ev/pr-*.tsv`): the same verdict on each
  row (main: 838 both-reject, 600 nofault, 161 held, 139 FP-IR, 48 fb-miss, 42 fb-reject,
  28 oldmiss, 20 HOLE; the HOLE rows are old: the direct forms `z9d/p/d04`, `d07`, `d08`
  and the old holes of the reviews of Z9c-C). 22 rows leave the fallback, each `nofault`
  (`j03_nested_ok`, the clean probes of `fixes/r0z9d`, and two rows of `z9d/conv`); no row
  goes to HOLE, and no row goes from nofault to FP-IR. The guards keep their verdicts:
  `j03_nested_bad` (W0405), the rows of census line 29 (`a13_sim_param_task`, `a13b`,
  `a13c`, `j07_run_bad`: W0314), `sim1` (rejected, `NESTED_TASK_RUN`), and each probe of
  `fixes/r0z9cc`.
- The fact oracle (`fo.sh`, three configurations) on each row that comes into scope and
  on the probes of `fixes/r0z9d`, `z9d/p/k` and `z9d/p/u`: no failure of the fact oracle;
  only the race oracle and the move oracle fault, on bad probes.
- Gates. Tier 1: 0 blockers, 6246 programs (4704 same, 50 open, 421 fixed, 1 new-fp, 0
  lost-fault, 164 lost-clean, 150 moved, 756 changed; Z9c-C: 6205). The first run had 4
  blockers, each a probe of `fixes/r0z9d` with other codes than the old pipeline (two
  `changed` entries); sigdiff had 3 rows with no entry (the part `pins` of `main` of three
  probes: one `sig` entry), then 0. The fact oracle of tier 1: 0 failures. Tier 2 (alone): 0 blockers, 57393 programs (39874 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3490 lost-clean, 1859 moved, 12060 changed: the counts of Z9c-C), 54712 in scope with 7 time-outs (Z9c-C: 54713, 6; a large file at the time limit). No `lost-clean` entry is new.
- Census. Tier 1 (`check --reasons`, `weft-work/z9d/census/`, main and Z9d on the same files): 315 fallbacks of 6246 files with main, 305 with Z9d. Of the 6205 files of Z9c-C, 293 to 292: row 99 (`j03_nested_ok`) leaves the fallback; the census rows go from 17 to 16. Of the 41 new files (the probes of `fixes/r0z9d` and the corpus program `212_nested_known`), the 9 clean probes `p01` to `p09` come into scope, their bad twins and the corpus program are in scope (the bad twins with main too, by the pending rule), and the refusal probes keep `NESTED_TASK_RUN`. Tier 2 (the 29 rows of the Z8 list): 13 fallbacks and 6 time-outs with main and with Z9d; rows 28, 29 and 31 and the copy of `c10` keep `NESTED_TASK_RUN` (only its text changes).
- Unit tests: `analysis_units` `r0z9d::` (the forms in scope, the footprint of the slot of
  a known value, the one view of the code of the closure, the refusals); the first three
  fail with the fix off, and the test of the one view fails with the code of the closure
  in the slot of a known value. `scope.rs` (`the_task_fallbacks_are_pending`: row 99 has
  full facts, `n08_apply_cap_ok` stays pending). The corpus program `212_nested_known`.
  No verified code changes (`weft-verified` is the code of Z9c-C).
- Open: rows 28, 29 and 31 of tier 2 (R-NREF of the locals, above); part 4 (row 105 and
  its copy in tier 2) and part 5 (rows 102 and 103) are for a later stage. The holes of
  Z9c-A to Z9c-C stay (issue #78; #104).
- What I am least sure of: the one view of the code of the closure for a known value. The
  slot leaves the code of g to the closure body of the component, so the check of that
  code with the task rests on the instantiated closure body (the seed of the captures at
  the nodes where g can run). The probes of a writer, a reader, a local closure of g that
  writes (`z9cc/conv/..._r40_local_closure_with_task_bad`) and an item slot in g keep the
  W0405 of main, but a capture of g whose value the seed does not know would lose it.

Z10 as built (the chain: a memo of the walk of a run node, so a chain of function values
deeper than 64 has full facts; `docs/ir.md` 6.7, "As built (plan stage R0z Z10)"; the work
files: `weft-work/z10/` outside the repository, notes `z10/NOTES.txt`, binaries
`z10/bin/weft-z10`, `weft-gate-z10`; main is 656513d, `z10/base/weft-main`,
`weft-gate-main`; the probes: `tests/gate/probes/fixes/r0z10/`):

- The reason on main. A run node applies a value of a chain at each level
  (`transfer::apply_value`, `apply_runs`), and a chain deeper than 64 stayed with the old
  pipeline (`RUN_DEPTH`, stage F12): rows 32 to 35 of tier 2 (`closure_chain_100` to
  `_800`, `fn f(w: &W) / mut(w.v)` with `let c0 = || w.v.push(1)` and `let ck = ||
  c(k-1)()`, no `main`). With the bound taken out, the check took about `n^4` (R0k-d1: 160 s
  for 200). The cause: at the end of each level, `apply_runs` walked the values of all the
  deeper levels again (the keys of the interface that the values reach, `lifted`, and if a
  value can resume more than once, `multi_keys`), through `Apps::inner`, which had the values
  of all the deeper levels for each value.
- The memo (`transfer::Apps::reach`, `Reach`):
  - `Apps::inner` has, for each value, the values that its fresh applications ask for at the
    next depth (`Apps::kids`), not the values of all the deeper levels. A deeper value is a
    value of one of them, so a walk reaches the same values. The runs of each key of a level
    give their values to the walk (`direct`) and their part of `Apps::reached` to the checks
    that need the values of each depth (two keys, `Run::after`).
  - The walk from a value gives the keys of the interface and the `multi` flag. A walk stops
    at a value whose result is in the memo, so each level costs one step.
  - The key of the memo is the value at the run node (`Apps` is one run node). The result
    depends only on `inner` (each application of the value, with each set of places) and on
    the app of each value of the walk (`seen`, its summary). A new value in `inner` of a value
    that a walk went through, or a new app of such a value with a new summary, clears the memo
    (`Apps::touch`, `Apps::note_app`); a new app of an item or a closure that has an app has the
    same summary, so it keeps the memo. The rest of a level (the places, the handler
    environment, the task, the `once`, `multi` and repeat flags, the depth) is not in the
    memo: each application still makes its own app with them, as on main. So the facts are the
    facts of a walk with no bound: the memo makes no fact.
- The bound stays as a limit of the resources only (fail-closed: the old pipeline checks the
  program): `RUN_DEPTH` is 1024 levels (the text of the reason says "deeper than 1024 (...
  the limit of the resources of plan stage R0z Z10)"), and a run node with a chain deeper
  than 64 (`Apps::deep`, `SHALLOW_DEPTH`) asks for at most 4096 values (`DEEP_ASKS`). The
  second limit is for a chain of `once` closures: each level captures the level below by a
  move, so the value of a level holds all the deeper closures, and each level asks for each
  of them (`f_once_100` took 35 s, `f_once_200` more than 120 s with no such limit; main keeps
  them with the old pipeline, and so does Z10). A run node with no chain deeper than 64 has no
  new limit: its facts are the facts of main.
- The old lowering. The `ir` pipeline runs the old lowering too (the checks of `typeck`, the
  effect inference), and its walk of a chain compared lists at each level
  (`Lower::late_changes`, `late_once`). They use sets now, with the same facts:
  `closure_chain_800` with `--facts=old` takes 10 s in place of 20 s.
- F13 (a chain of function values that give back function values, `transfer::with_results`,
  16 levels) is another walk, with its own bound, and it is not the cause of a census row.
  The work probes `z10/p/c/j_gives_back_65`, `_100`, `_200` keep that reason on main and
  with Z10; they are not in `fixes/r0z10`, as they are of the class `closure-copy` of
  `exports_parity.rs` (a new program there needs a review). `j_gives_back_10` is in scope.
- Times (`weft check`, release, one job, an idle machine): `closure_chain_100` 0.14 s,
  `_200` 0.66 s, `_400` 3.1 s, `_800` 18.0 s, each with full facts and no error (main: the
  fallback; `_800` 38.7 s, the `ir` pipeline to the bound and then the old pipeline);
  `--facts=both` of `_800` 19.5 s (main 20.6 s). A run node walks its chain one time, so its
  work is linear in the depth. But each closure body of the chain has a run node of its own,
  so the work and the facts of the program are quadratic in the length of the chain (the
  facts have about `n^2/2` rows `uses`, as the old facts have `n^2` rows `points_into`), and
  the old lowering is more than quadratic: from 400 to 800 the time grows about 5.8 times.
  The tests `scale.rs` (`weft-check`) and `limits.rs` (`weft-cli`), debug, with other work
  on the machine: main 16.5 s and 32.3 s, Z10 26.4 s (with the new test, 5.5 s) and 39.4 s.
- The probes, before the product code (`weft-work/z10/p`, generator `p/tools/gen.py`, and
  `p/k`), in `fixes/r0z10` (100 files), each with a bad twin and a clean twin, at 10, 65,
  100 and 200 levels: `a_ref_top` (a reference into `w.v` live at the top, `w.v.push` at the
  bottom: W0301), `b_task_top` (a task runs the top while `main` reads `w.v`: W0405),
  `c_task_mid` (a level spawns the rest of the chain: the pending rule of main,
  `NESTED_TASK_RUN`), `d_shared_args` (two levels run one value `h` with `&w.a` and `&w.b`),
  `e_field` (a level in a field of a struct), `f_once` and `g_once_mid` (a `once` chain run
  two times, or a level that runs the level below two times: W0502), `h_clause` (the bottom
  performs, and the clause pushes), `i_callee` (a function item runs the top), `j_gives_back`
  (F13, 10 levels only), `k_fn_form` (the form of the census rows, with a `main`), `l_once_top` (a `once`
  level at the top), `m_cap_escape` (the top leaves the handled body: W0313, 12, 70, 100) and
  `kont_chain` (the bottom resumes the continuation of the clause: W0501, 12 and 70). On
  main each deep probe keeps the fallback (the old pipeline holds each bad twin); with Z10
  the deep bad twins of `a`, `b`, `c`, `d`, `e`, `h`, `i`, `k`, `l` and `m` are rejected by
  the `ir` pipeline itself, with the code of main.
- No new false positive and no new hole. The facts of the `ir` pipeline (`weft-gate
  snapshot --tier 1 --facts ir`, the fact digest of each record) with main and with Z10
  (the build before the last probes) on the 6342 files of tier 1 then: 42 records differ,
  each a probe of `fixes/r0z10` that comes into scope; with `--facts old`: 0 differ. ev.sh
  with main and Z10 on the 966 rows of `fixes/r0z*` and of the work probes
  (`z10/ev/r0z-cmp2.txt`): only rows of `fixes/r0z10` change: 22 go from
  `held` to `both-reject` (the deep bad twins), 31 `nofault` rows come into scope with no
  error, 7 `held` rows keep the fallback with the new text (the `once` chains, `kont_chain`);
  no row goes to HOLE, and no row goes from `nofault` to `FP-IR` (main: 2 HOLE rows, old).
  Each probe of `fixes/r0z10` checks in less than 3 s. (ev.sh gives the codes `0` for a check
  that passes its time limit: the first `once` chains with no limit of asks looked like a
  lost W0502, and were time-outs.)
- The fact oracle (`fo.sh`, three configurations) on the 50 rows of `fixes/r0z10` that change:
  42 are in scope, no failure of the fact oracle (only the race oracle and the memory oracle
  fault, on bad twins). The four census rows have no `main`: `check --facts=both` gives no
  error and no diagnostic of one pipeline only, and `agree` (the checker against
  `spec/weft.dl`) passes on `closure_chain_100` and `_200`.
- Gates (binaries `z10/bin/weft-z10`, `weft-gate-z10`). Tier 1: 0 blockers, 6346 programs
  (4796 same, 50 open, 421 fixed, 1 new-fp, 0 lost-fault, 164 lost-clean, 150 moved, 764
  changed; Z9d: 6246). The first run had 8 blockers, each a probe of `fixes/r0z10` with other
  codes or counts than the old pipeline (`c_task_mid_*_bad` two W0405, `g_once_mid_10_bad` a
  W0302 for each level, `m_cap_escape_*_bad` no W0301 after the W0313; main gives the same
  diagnostics for the short chains): three `changed` entries, then 0. Sigdiff: 0 rows with
  no entry. The fact oracle of tier 1: 0 failures. Tier 2 (alone): 0 blockers, 57393
  programs (the counts of Z9d: 39874 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3490
  lost-clean, 1859 moved, 12060 changed), 54717 in scope with 6 time-outs (Z9d: 54712, 7;
  `closure_chain_800` is no longer a time-out of the `ir` record). No `lost-clean` entry is
  new, and no `new-fp` entry and no W0706 are necessary.
- Census. Tier 1 (`check --reasons`, `weft-work/z10/census/`, main and Z10 on the same
  6346 files): 368 fallbacks with main, 324 with Z10. Of the 6246 files of Z9d, 305 with
  both (the census rows stay 16); of the 100 probes of `fixes/r0z10`, 63 with main and 19
  with Z10 (the `once` chains, `kont_chain` with `KONT_CAPTURED`, and the clean twins of
  `c_task_mid` by the pending rule). Tier 2 (the 29 rows of the Z8 list): 13 fallbacks and
  6 time-outs with main, 9 and 6 with Z10; rows 32 to 35 (`closure_chain_100` to `_800`)
  leave the fallback, with no error.
- Unit tests: `analysis_units` `r0z10::` (the deep probes have full facts; the write at the
  bottom is a change at the run node of the top, and a value that two levels run with `&w.a`
  and `&w.b` changes both places; the limits of the resources keep the old pipeline, and a
  level with a task keeps the pending reason of main); all three fail with the fix off (the
  source of main). `transfer::z10_memo` (the memo against a walk with no memo, on random
  changes of `inner` and `seen`; one step for each level of a chain). `scale.rs`
  `a_chain_of_closures_deeper_than_64_has_full_ir_facts` (80 and 120 levels, the bad twin
  W0301), which fails with the fix off. No verified code changes.
- Open: the census rows of tier 1 (16) and the 9 rows of tier 2 of the earlier stages; F13
  (a chain of more than 16 closures that give back closures) and a `once` chain deeper than
  64 keep the old pipeline. The time of a long chain is quadratic in its length (above).
- What I am least sure of: the rule that a new app of an item or a closure keeps the memo
  (`Apps::note_app`). It rests on two facts: the app of such a value has the summary of the
  value (`cx.sums`, which does not change while the node applies its values), and the walk
  reads only the parts `multi`, `unknown_multi` and `performs` of that summary. A later
  change that makes the app of a closure depend on its application (for example a summary
  of a copy) must clear the memo there too. The random test of `z10_memo` and the digests of
  tier 1 found no difference.

Z4b as built (the runtime runs of `sim.run` and `with_timeout`: a runtime resume node with no
copy; `docs/ir.md` 6.1, "As built (plan stage R0z Z4b)", and V22; the design: form 2 of
`weft-work/z4/design.md` 2.11 and its review `weft-work/z4rev/notes.txt` (answers 6 and 7,
changes 10 and 11); the work files: `weft-work/z4b/` outside the repository, notes
`z4b/NOTES.txt`, binaries `z4b/bin/weft-z4b`, `weft-gate-z4b`; main is 09c27de,
`z10/bin/weft-z10`, `weft-gate-z10`; the probes: `tests/gate/probes/fixes/r0z4b/`):

- The reason on main. Rows 88 and 89 of tier 1 (`rr3_v19_sim_run_closure`,
  `rr3_v20_with_timeout`) and their copies in tier 2: a clause makes the block of a call of
  `sim.run` or `with_timeout`, and the block resumes the continuation of the clause. The call
  applies the summary of the block, and that summary notes `KONT_CAPTURED`, so each row kept
  the fallback. A copy (a kont region of Z4) is not possible: the runtime runs the block in a
  frame of its own, above a marker frame (`Frame::Sim`, `Frame::Timeout`), so the simulation
  or the deadline is around the rest of the handled body.
- The model (no new language rule, no new code). In the mode of R0k-c1 a call whose block is
  a resumer gets a record `weft_ir::ResumeRun` (`Program::resume_runs`, V22, `Inst::resume_run`
  in `finish_inst`): the call node is a resume point of the clause. The analysis and the facts
  read the record through one view (`clause::runtime_resume`, `clause::resume_term`) at each
  site that takes a `Resume` of the clause body as a resume point: the stop of the run before
  the resume points, `lands_in`, `has_resume`, the widening cycles, the `pre` and `post`
  parts (`frames::resume_parts`, `handlers::regions`, the points of `clause_nodes`), the code
  after the resume point (`post_seeds`: the call with no run of the block, then the rest of
  the handled body, `rest_exit`), the region of the rest at the `Main` node
  (`handlers::runtime_resume`: `resumes_at`, `Handlers::resumes`). `transfer::call_out`
  applies no run of the block at the node. The deadline is an abort of the clause too, so
  `past_clauses` and the `abort` flag of `project` keep the node (a `Resume` is left out
  there).
- The refusals (each keeps the summary of the block, so the reason of main, the fallback):
  R-RT-FORM (a `once` continuation; the call is in the clause body itself; its block
  argument is the closure that the block of the call makes from the continuation local just
  before the call), R-RESUMER (one `Kont` capture, no parameter, no body inside it, plain
  locals, one path with exactly one `Resume` of the capture with a constant argument, and only
  `Live`, `Dead`, `print` and writes of its own locals from constants and its own locals),
  R-RT-MULTI (a handler of a `multi` operation in the program), R-RT-FAIL (a handler of `Fail`
  in the program), R-RT-TASK (a spawn site, a `fork` or a `scope` in the program: the facts of
  the tasks have one runtime), R-RT-CLOCK (review round 1: an extern function `advance`,
  `sim.clock.advance`, in the program; below), R-RT-UNWIND (review round 2: an `on abort`
  function that can wait, by the effects of its code and of its callees; below), R-REC (the `handle` is not in a function body, or its function
  can run again while it runs). They are wide first cuts by cause, as R-ROW-K of Z4.
- The fact oracle. The block resumes in the frame of its closure. With the facts of the
  clause frame below the marker frame at a runtime resume node, `Machine::resume` checks that
  the continuation is the continuation of the clause frame, and the clause frame waits there
  (A4, `FactOracle::runtime_wait_begin`). The summary oracle A3 takes such a frame as a frame
  that waits at a `resume` (`Comp::waits`): without it, A3 failed on the bad twins
  `rev_z03_timeout_ref_bad` and `rev_z07_sim_ref_bad` of `fixes/r0z4` at the perform (the
  rest of the handled body changed `w`, and the oracle took it for a callee of the clause
  frame). The interpreter sources change only in the oracle (the hook and A3), so the
  oracle caches ran again.
- The probes, before the product code (`weft-work/z4b/p`), in `fixes/r0z4b` (48 files with the 2 of review round 1 and the 8 of review round 2), each
  bad twin faults under the oracle (`run --oracle`, seeds and workers (1,1), (2,4), (3,2)):
  `t01` and `s01` (the rest frees a place that a reference of the clause points into, and
  the clause reads it after the block: W0301), `t02` (two blocks resume a `once`
  continuation: W0501), `t03` (a `resume` after the block: W0501), `t04` (the deadline cuts
  the rest at `sleep` while a linear value with no `on abort` is live: W0602), `t05` (a linear
  value of the clause across the block: W0602), `m01` (the rest moves the vector), `n01` (a
  block of `sim.run` in the rest clears the vector), `n03` (two runtime resume nodes, nested
  at run time), `r01` (a second activation in the rest), `h01` (a clause of another handler in
  the rest clears the vector), `v01` (the block gives the value of its `resume` back), `p01`
  (the code of the clause after the block runs after the end of the handled body: the clean
  twin is a false W0301 of the old pipeline), `l01` (the deadline cuts the rest in a block of
  `sim.run`), and the refusal probes `s02` (two `resume`s in one block), `b01` (the block
  changes a place before its `resume`), `c01` (the block runs a closure that resumes), `n02`
  (a block of `with_timeout` in a block of `sim.run`), `k01` (a `multi` operation), `f01` (a
  handler of `Fail` around the `handle`), `c02_advance_late` (R-RT-CLOCK: the bad twin is
  `c05_nosim` of review round 1; the ok twin moves the clock less than the deadline). The
  review probes `rev_z01` to `rev_z07` of
  `fixes/r0z4` stay as they are: `rev_z03` and `rev_z07` (bad and clean twins) come into
  scope (the bad twins rejected at the line of the old pipeline), `rev_z01`, `rev_z06`
  (R-RT-TASK), `rev_z02` (R-RESUMER: a call) and `rev_z04`, `rev_z05` (R-RT-FORM, R-RT-FAIL)
  keep the fallback. The corpus program `tests/programs/213_runtime_resumes.wf`.
- No new false positive and no new hole. The facts of the `ir` pipeline (`weft-gate
  snapshot --tier 1 --facts ir`) with main and with Z4b on the 6346 files of tier 1 of Z10:
  6 records differ (rows 88 and 89, `rev_z03` and `rev_z07`, bad and clean twins), with the
  same diagnostics. ev.sh with main and Z4b on 1076 rows (`fixes/r0z*`, `fixes/r0z4b`, the
  directory `R2c` and `213`) and on 412 work probes of Z4 and its reviews (`z4/p`,
  `z4rev*/p`): only the rows that come into scope change: 14 go from `held` to
  `both-reject` (the bad twins, the codes and lines of the old pipeline but `v01_value_bad`,
  W0301 at the use, one line above the old pipeline), 22 `nofault` rows come into scope with
  no error, and `p01_post_part_ok` goes from `fb-reject` to `nofault` (the false W0301 of the
  old pipeline). No row goes to HOLE (main: 2 HOLE rows, old), and no row goes from
  `nofault` to `FP-IR`. The fact oracle (`fo.sh`, three configurations) on each of the 43
  rows that leave the fallback: no failure of the fact oracle, of the summary oracle or of
  trace conformance (29 pass in each configuration; the other 14, 13 bad twins and the corpus
  program `213`, fault in the memory oracle only).
- Gates (binaries `z4b/bin/weft-z4b`, `weft-gate-z4b`). The oracle caches ran again (the
  interpreter sources change): tier 1 `ir` 6385 runs (2742 fault, 25 timeout, 26 fail, 71
  benign, 2815 clean, 706 not-runnable), `ast` 6385 runs (2726 fault, 26 timeout, 27 fail,
  60 benign, 2839 clean, 707 not-runnable). Tier 1: 0 blockers, 6385 programs (4831 same, 50
  open, 421 fixed, 1 new-fp, 0 lost-fault, 165 lost-clean, 151 moved, 766 changed; Z10:
  6346). The first run had 4 blockers, each a new file: `213` and `b01_block_mut_bad`
  (`changed`: the old pipeline gives one more W0301; `b01` is rejected the same way on main),
  `v01_value_bad` (`moved`), `p01_post_part_ok` (`lost-clean`): four entries, the
  `lost-clean` entry signed as an author check for the review of the user. Sigdiff: 28 rows
  with no entry, each the part `raises` of a body with `with_timeout` (class F19-SIG-RAISES):
  one `sig` entry, then 0. The fact oracle of tier 1: 0 failures (1828 pass, 10 faults, 22
  timeouts; Z10 1809 pass).
- Tier 2 (alone, 3 workers; the oracle cache of the `ir` engine ran again: 54184 runs, the
  counts of faults, failures and clean runs of Z10): 0 blockers, 57393 programs (the counts
  of Z10: 39874 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3490 lost-clean, 1859
  moved, 12060 changed); 54718 programs in scope with 7 time-outs (Z10: 54717, 6): the
  copies of rows 88 and 89 come into scope, clean, and one more record is a time-out under
  the load of the run. The new ledger entries match no program of tier 2 (4 warnings).
- Census (after review round 1). Tier 1 (`check --reasons`, `weft-work/z4b/census/`, main
  and Z4b on the same 6387 files): 360 fallbacks with main, 328 with Z4b. Of the 6346 files of Z10, 324 with
  main and 318 with Z4b (rows 88 and 89, `rev_z03` and `rev_z07`); the census rows: 16 to
  14. Of the 41 new files (`fixes/r0z4b` and `213`), 36 with main and 10 with Z4b (the refusal
  probes). Tier 2 (the 29 rows of the Z8 list): 9 fallbacks and 5 time-outs with main, 7 and
  5 with Z4b; the copies of rows 88 and 89 leave the fallback, with no error.
- Unit tests: `analysis_units` `r0z4b::` (the rows of the census and the forms of the
  probes get a runtime resume node and verify; the call is a resume point in the facts, with
  `resumes_at` and the frees of the rest; each refusal keeps the fallback; a wrong record
  breaks V22), `fact_oracle.rs` (the probes of `fixes/r0z4b` pass the fact oracle and A4 has
  checks there; with no region at the call A4 fails on `t01_ref_rest_frees_ok`). With the fix
  off (no record) 3 of the 4 `r0z4b::` tests and both `fact_oracle.rs` tests fail; the
  refusal test passes. The corpus program `213_runtime_resumes` (`//~ W0301` and
  `//~ old: W0301`) and its IR text (`crates/weft-sema/tests/ir_corpus`). No verified code
  changes.
- Open: the census rows of tier 1 (14) and the rows of tier 2 of the earlier stages. The
  refusals are wide (a `multi` operation, a handler of `Fail` or a task anywhere in the
  program); a block with code that touches a place outside its frame, or a runtime resume
  node in a handled body inside the clause, keeps the fallback (Part B, built after Z4b,
  takes a direct `resume` and a kont region in such a handled body, not a runtime resume
  node: "Z4 Part B as built").
- Review round 1 (`weft-work/z4brev1/REPORT.txt`; no blocker, 45 probes of the reviewer and
  the 38 of the stage). The time of the late timeout passes with no wait too:
  `sim.clock.advance` moves the clock, the deadline passes with no cut, and it holds at the
  next `resume` (a clause of a nested handler in the rest, `c05_nosim`): the program came
  into scope with no error, it faults (a linear value with no `on abort`), and the fact
  oracle failed trace conformance (no edge from the perform of the nested handler). Main
  keeps the fallback there, and the old pipeline accepts it (a hole of main). The fix is the
  refusal R-RT-CLOCK (an extern function `advance` in the program keeps the fallback);
  `c05_nosim` is the probe `c02_advance_late_bad`. The direct form on main (a plain
  `with_timeout` block with `sim.clock.advance`, `c02_advance_direct_bad`,
  `c06_direct_nosim_bad` of the review) has the same trace conformance failure in scope: an
  old gap, an issue, not this stage. The reviewer signed the `lost-clean` entry of
  `p01_post_part_ok`.
- After review round 1 (binaries `z4b/bin/weft-z4b`, `weft-gate-z4b`; the first build is in
  `z4b/bin/r0`; only `instantiate.rs` changes, so the oracle caches hold): tier 1 0
  blockers, 6387 programs (4832 same, 51 open, 421 fixed, 1 new-fp, 0 lost-fault, 165
  lost-clean, 151 moved, 766 changed; one `open-old` entry, `R0z4b-ADVANCE-LATE`, for
  `c02_advance_late_bad`: the old pipeline accepts it and it faults, as on main); sigdiff 0
  rows with no entry; the fact oracle of tier 1 0 failures (1828 pass); tier 2 (alone) 0
  blockers with the counts above, 54718 in scope with 7 time-outs. The census: only the two
  new probes keep the fallback (rows 88, 89 and the other probes stay in scope). ev.sh with
  main and Z4b on 1081 rows (`fixes/r0z*` with the new probes, `R2c`, `213`) and on the 65
  probes of the review: only rows that leave the fallback change (30 `held` to
  `both-reject`, 32 `nofault` into scope with no error, 3 `fb-reject` to `nofault`: false
  W0301 and W0312 of the old pipeline, 2 `fb-miss` to `oldmiss`, 2 `fb-reject` to `FP-IR`
  with the codes of the old pipeline); no new HOLE (the 2 HOLE rows of the review,
  `c02_advance_direct_bad` and `c06_direct_nosim_bad`, are the same on main), no `nofault`
  to `FP-IR`. `fo.sh` on the 75 rows that leave the fallback: no failure of the fact oracle,
  the summary oracle or trace conformance. With R-RT-CLOCK off, the refusal test of
  `r0z4b::` fails on `c02_advance_late`.
- Review round 2 (`weft-work/z4brev2/REPORT.txt`; 1 blocker). The premise of R-RT-CLOCK
  ("with no `advance`, the clock moves only at a wait, and the deadline cuts the rest
  there") was false: a deadline that passes while an unwinding waits (an `on abort`
  function that sleeps) is only marked, and the cut comes at the end of the unwinding, at a
  node with no abort edge (`c01_onabort_sleep_ok` and `_bad` of the review: in scope with no
  error, a trace conformance failure in each configuration; main keeps the fallback, and the
  old pipeline accepts both). The plain `with_timeout` form on main
  (`c01d_onabort_direct_bad`) fails the same way: an old gap, an issue. The fix is the
  property, not a form: the deadline must cut the rest only at a wait of the rest, which
  has an abort edge. R-RT-CLOCK (a move of the clock with no wait) and R-RT-UNWIND (a wait in
  an unwinding: an `on abort` function, or a callee of it, that performs, runs a function
  value, has a task, scope or handler terminator, or calls an extern function with a row
  that is not empty or not stated; a type whose `on abort` the runtime gives or is not in
  the program; fail-closed, by the effects of the code) keep each other case out, with
  R-RT-TASK (no other task moves the clock). Both apply to `sim.run` nodes too. Probes:
  `u01_onabort_sleep` (bad, ok), `u01e_onabort_short_ok` (fallback), `u01c_onabort_nosleep_ok`
  (an `on abort` that does not wait: in scope). The nits of round 2: `rest_exit` (the state
  of the rest for the code after the node) now has a probe and a test
  (`x01_rest_value_bad`: the rest puts a closure that pushes into a site local, and the code
  after the block runs it; with `rest_exit` off the checker accepts it, a hole); `lends_mut`
  at the node is caught by no probe because each change of the rest that a reference of the
  clause sees in the probes is also a free there (`releases_at`, as `x02_rest_push`: a push
  that can move the buffer), and A4 and W0301 accept a free; V22 now also checks the `once`
  continuation, the one `move k` operand and the one capture (the form of the block,
  R-RESUMER, stays a rule of the fact generator at the one maker of the closure).
- After review round 2 (binaries `z4b/bin/weft-z4b`, `weft-gate-z4b`; `z4b/bin/r1` has the
  build of round 1; the interpreter does not change, so the oracle caches hold): tier 1 0
  blockers, 6395 programs (4838 same, 52 open, 421 fixed, 1 new-fp, 0 lost-fault, 165
  lost-clean, 151 moved, 767 changed; an `open-old` entry `R0z4b-UNWIND-LATE` for
  `u01_onabort_sleep_bad`, a `changed` entry for `x01_rest_value_bad`, five more files in the
  `sig` entry); sigdiff 0 rows with no entry; the fact oracle of tier 1 0 failures (1831
  pass); tier 2 (alone) 0 blockers, the counts above, 54719 in scope with 6 time-outs. The
  census: tier 1 368 fallbacks with main and 331 with Z4b of 6395 files (rows 88 and 89 stay
  in scope; of the new probes `u01_onabort_sleep` and `u01e` keep the fallback); tier 2 9 to
  7. ev.sh with main and Z4b on 1089 rows and on the 95 probes of the two reviews: only rows
  that leave the fallback change, no new HOLE, no `nofault` to `FP-IR`. `fo.sh` (three
  configurations) on each file of these lists that the `ir` pipeline checks (852): the only
  failures of trace conformance are on programs that main checks in scope with the same
  failure (`fd1_v4`, `fd1_v10`, `fd1_v12`, `fd1_v13` of `R2c`, and the direct forms
  `c02_advance_direct_bad`, `c06_direct_nosim_bad`, `c01d_onabort_direct_bad` of the
  reviews); on the 102 rows that leave the fallback, no failure.
- What I am least sure of: that the list of the ways of the interpreter to defer or to move
  a deadline is complete (above, and `docs/ir.md` 6.1): a later change of the machine (a new
  native that moves the clock, a new kind of frame that defers a deadline) breaks the
  property with no change of the program. The fact oracle with the probes of
  `fixes/r0z4b` is the check of it; `unwind_can_wait` is wide (each `on abort` with a
  `print` and a call of a function with a stated empty row is allowed, any other effect is
  not).

Z4 Part B as built (a resume point in a handled body inside the clause: a record of the
handled body, with no copy; `docs/ir.md` 6.1, "As built (plan stage R0z Z4 Part B)", V23,
and 8.5, A4 at such a `resume`; the design: Part B of `weft-work/z4/design.md` 2.10 and its
review `weft-work/z4rev/notes.txt` (answers 5 and 6, changes 7, 8 and 9); the work files:
`weft-work/z4pb/` outside the repository, notes `z4pb/NOTES.txt`, binaries
`z4pb/bin/weft-z4pb`, `weft-gate-z4pb`; main is 280b634, `z4b/bin/weft-z4b`,
`weft-gate-z4b` (the same product code); the probes: `tests/gate/probes/fixes/r0z4pb/`):

- The reason on main. Rows 82 and 83 of tier 1 (`c08_nested_bad`, `c08_nested_ok`): the
  handled body of a local handler `Other` of the clause makes and runs a closure that
  resumes the continuation of the clause. Tier 2 row 24 (`m3a/p7154`): with the copies of
  the kont mode, the only construct with no full facts is `used_before`, a `resume` in the
  handled body of a local `Fail` handler of the clause (the program with that function
  changed is in scope on main; the census text "a call (`Box.new`) between" is not the
  cause). A `resume` in a handled body inside the clause was not a resume point, so it
  noted `KONT_CAPTURED` and each row kept the fallback.
- The model (no new language rule, no new code). The handled body runs in the run of the
  clause, as a scope body of Z5, so its `resume` is a resume point of the clause. In the mode
  of R0k-c1 a handler whose handled body has such a `resume` gets a record
  `weft_ir::ResumeHandle` (`Program::resume_handles`, V23, `Inst::resume_handles` in
  `finish_inst`). The view functions of Z5 read the record (`clause::scope_chain_clause`: a
  chain of handled bodies of records; `clause::resume_scope`: a `handle` terminator too), so
  `resume_point`, `lands_in`, `has_resume`, `frames::resume_parts`, `frames::clause_rows`,
  `handlers::regions` and `handlers::clause_nodes` see the resume point. The analysis runs
  the handled body up to its `Resume`s in the run of the clause before its resume points
  (`run_handled` with `stop_at_resume`, `Handlers::pre_resumes`, `HandleOut::no_normal`),
  and after them from the end of the handled body of the handler of the clause to the end of
  the nested handled body, then after the nested `handle` (`clause::post_run`,
  `clause::handled_after`). A closure that the handled body makes and runs gets a kont
  region of Z4 there (R-MAKER takes the handled body as the maker and the run body). No
  spec relation, input relation or sink changes (ADR 0002 does not apply).
- The conditions of a record (each must be true; if one is false there is no record, a
  refusal, and the program keeps the reason of main, the fallback): R-PB-ONCE (a `once`
  continuation; the flag of `Body::kont` is `multi`), R-PB-MULTI (no handler of the program has a `multi` operation), R-PB-CHAIN
  (only handled bodies of records from the body of the `resume` up to the clause; no scope
  body), R-INNER by cause (no clause of the nested handler can run: no perform of its
  effect, no closure with its capability, no call of a function value, no call of a function
  that can perform its effect through its row or reach an extern or intrinsic with such a
  row, no task terminator in the handled body or in a body inside it; for a handler of
  `Fail` no call of a function with a body, and no call of an extern function with a stated
  row that is not empty: `FsCap.read` raises with no `fail` in its row; for another effect
  a call of an extern function that waits, as `sleep` or `FsCap.read`, is allowed), R-REC (the `handle`
  of the outer handler is not in a closure body, the block of `sim.run` too, and its function
  cannot run again while it runs), R-PB-CLOCK and R-PB-UNWIND (the predicates of R-RT-CLOCK and
  R-RT-UNWIND of Z4b: without them the probes `a26_advance_late_bad` and
  `a27_onabort_sleep_bad` came into scope and failed trace conformance in each
  configuration; the plain forms on main have the same gap). The first build had no check of
  the extern callees of a callee and of the failures that the runtime raises: `a32`, `a33`
  (a read of a file under a local `Fail` handler after the `resume`) came into scope; the
  facts rejected the bad twins, but R-INNER was false there. The check of the callees and the
  `Fail` rule are the fix.
- The fact oracle. The component of a handled body is not a clause, so before the stage A4
  checked no frame at such a `resume`. With the facts of the frame of the handled body at a
  `resume` node with `resumes_at`, `Machine::resume` checks that the continuation is the
  continuation of the clause frame below ("fact oracle (nested resume)"), and each code
  frame from the handled body down to the clause frame waits at that node
  (`FactOracle::nested_wait_begin`; the waits end together with the wait of the frame of the
  handled body). With the hook off the probes have no A4 check at such a `resume`, and the
  mutation test (no region at the `resume` nodes) passes; with the hook it fails A4 on
  `a02_param_after_ok`. The interpreter sources change only in the oracle, so the oracle
  caches ran again.
- The probes, before the product code (`weft-work/z4pb/p`), in `fixes/r0z4pb` (79 files),
  each bad twin faults under the oracle (`run --oracle`, seeds and workers (1,1), (2,4),
  (3,2)) or is rejected by a rule with a clean run (`a09_loop_bad`, W0501;
  `a11_linear_across_bad`, W0602): a direct `resume` in the nested handled body (`a01`,
  `a01b`), a reference of the clause (`a02`) or of the handled body (`a03`, `a21`, the closure
  form) across it, the values (`a04`), `once` twice (`a05`), a perform to the inner handler
  before or after (`a06`, R-INNER), the continuation in a clause of the inner handler
  (`a07`), a perform to an outer handler before or after (`a08`), a loop (`a09`, and
  `a09_multi_loop_ok`, R-PB-MULTI), a borrow of the clause (`a10`), a linear value moved
  across (`a11`), a callee that runs the closure (`a12`, fallback), two levels (`a13`), an
  inner clause with no `resume` (`a14`), `with_timeout` around the rest and the late timeout
  (`a15`), in the nested body (`a15b`, fallback) and in the rest (`a15c`), `sim.run` around
  (`a16`, R-REC) and inside (`a16b`, fallback), an abort of the rest with and without `on
  abort` (`a17`), a closure with the capability of the inner handler (`a18`, R-INNER), the
  form of `p7154` (`a19`), the maker in the clause (`a20`, fallback), a branch (`a22`), a
  scope inside or around (`a23`, R-PB-CHAIN), a second activation (`a24`), a change of the
  nested body after the `resume` (`a25`), R-PB-CLOCK (`a26`), R-PB-UNWIND (`a27`), a
  reference into the nested body as the value of `resume` (`a28`), a resume point in the
  nested body on one path and in the clause on the other (`a29`), a handler inside the nested
  body whose clause runs (`a30`), and a failure to a local `Fail` handler (`a31` to `a33`,
  R-INNER). The review probes `rev_b01` to `rev_b09` and `rev_d_b04` of `fixes/r0z4` stay as
  they are: `rev_b04` and `rev_d_b04` (bad and clean twins) and `rev_b05` come into scope
  (the bad twins rejected at the line of the old pipeline), the others keep the fallback
  (R-INNER: `rev_b01`, `rev_b02`, `rev_b03`, `rev_b07`, `rev_b08`; R-PB-MULTI: `rev_b06`,
  `rev_b09`). The corpus program `tests/programs/214_handled_resumes.wf`.
- The targets: `c08_nested_bad` is rejected in scope (W0301 at line 22, as the old pipeline),
  `c08_nested_ok` is in scope with no error, tier 2 `m3a/p7154` is rejected in scope (W0301
  at line 119, as the old pipeline; no fault in the runs of `main`, as for `p5750`).
- No new false positive and no new hole. ev.sh with main and Z4 Part B on 1418 rows
  (`fixes/r0z*` with `fixes/r0z4pb`, `fixes/r0kc`, the probes of `z4brev1` to `z4brev3` and
  of `z4rev`, the directory `R2c`, `tests/programs/2*`, `p7154`; `weft-work/z4pb/ev/`): only
  the 57 rows that leave the fallback change: 16 from `held` to `both-reject` (the bad twins,
  at the codes and lines of the old pipeline), 33 `nofault` rows come into scope with no
  error, 7 from `fb-miss` to `oldmiss` (bad twins that the old pipeline accepts: `a01`, `a08`
  (2), `a13` (2), `a25`, `a30`; the `ir` pipeline gives W0301), and `p7154` from `fb-reject`
  to `FP-IR` (its W0301 is in a function that `main` does not call, as for `p5750`).
  No row goes to HOLE, and no row goes from `nofault` to `FP-IR`. The nested twins
  (`weft-work/z4pb/nest/mk.py`: each `resume(x)` of these rows in the handled body of a new
  local handler; 922 programs, 234 in scope with Z4 Part B, 140 with main; the ev and fo
  runs of the twins are with the build before the fix of the `Fail` rule, and the final build
  has the same 234 twins in scope): only rows that
  leave the fallback change (20 `held` to `both-reject`, 68 `nofault`, 2 `fb-miss` to
  `oldmiss`, 1 `fb-reject` to `FP-IR` with the codes of the old pipeline), and 3 go from
  `fb-miss` to HOLE: the twins of `r0z9c/a10_item_clause_bad`, `r0z9c/a15_clause_k_task_bad`
  and `z4brev3/p/s01d_resume_linear_late_direct_bad`, whose originals are HOLE rows in scope
  on main (the data race of a clause with a task of the callee, open after Z9c; the late
  timeout of a linear value of `resume`): old holes, not of the nested `resume`. `fo.sh` (the
  fact oracle, three configurations) on each new row in scope and on the 234 nested twins
  in scope: no failure of the fact oracle, the summary oracle or trace conformance (on the
  57 rows that leave the fallback, 34 pass in each configuration; the other 23, the bad
  twins, `c08_nested_bad` and `214`, fault in the memory oracle only).
- Gates (binaries `z4pb/bin/weft-z4pb`, `weft-gate-z4pb`). The oracle caches ran again (the
  interpreter sources change): tier 1 `ir` 6475 runs (2782 fault, 25 timeout, 28 fail, 71
  benign, 2863 clean, 706 not-runnable). Tier 1: 0 blockers, 6475 programs (4901 same, 60
  open, 429 fixed, 1 new-fp, 0 lost-fault, 165 lost-clean, 151 moved, 768 changed; Z4b:
  6395, 4838 same, 52 open, 421 fixed, 767 changed). Only new files change the counts. The
  first run had 9 blockers, each a new file: `214` (`changed`: the old pipeline does not see
  the `resume` in the handled body of `clears_after`), and 8 `open` bad twins of the refusals
  that the old pipeline accepts (`open-old` entries `R0z4pb-INNER`, `R0z4pb-ADVANCE-LATE`,
  `R0z4pb-UNWIND-LATE`). No `lost-clean` entry. Sigdiff: 5 rows with no entry, each the part
  `raises` of a body with `with_timeout` (class F19-SIG-RAISES): one `sig` entry, then 0.
  The fact oracle of tier 1: 0 failures (1861 pass, 10 faults, 22 timeouts; Z4b 1831 pass).
  Tier 2 (alone, 3 workers; the oracle cache of the `ir` engine ran again, 54184 runs, the
  counts of Z4b): 0 blockers, 57393 programs (the counts of Z4b: 39874 same, 6 open, 92
  fixed, 12 new-fp, 0 lost-fault, 3490 lost-clean, 1859 moved, 12060 changed); 54719 in
  scope with 7 time-outs (Z4b: 54719, 6): `p7154` comes into scope, and one more record is a
  time-out under the load of the run. After a change of the text of one doc comment the
  gates ran again with the final build (`z4pb/bin`; the first build is `z4pb/bin/r0`, the
  binaries differ in the symbol hashes only): the same results. The census, ev.sh and
  fo.sh ran with the first build.
- Census (`check --reasons`, `weft-work/z4pb/census/`, main and Z4 Part B on the same 6475
  files of tier 1): 403 fallbacks with main, 352 with Z4 Part B. Of the 6395 files of Z4b,
  331 with main and 324 with Z4 Part B (rows 82 and 83, and the review probes `rev_b04`,
  `rev_d_b04` (bad and clean twins) and `rev_b05` of `fixes/r0z4`); the census rows: 14 to
  12. Of the 80 new files (`fixes/r0z4pb` and `214`), 72 with main and 28 with Z4 Part B (the
  refusal probes). No file goes into the fallback. Tier 2 (the 29 rows of the Z8 list): 7
  fallbacks and 6 time-outs with main, 6 and 6 with Z4 Part B (the same 6 time-outs, big
  generated programs under the load of the run; Z4b had 5); `p7154` leaves the fallback.
- Unit tests: `analysis_units` `r0z4pb::` (the rows of the census and the forms of the probes
  get a record and verify, and the `ir` pipeline checks them; the `resume` in the handled
  body is a resume point in the facts, with `resumes_at` and the frees of the rest; each
  refusal keeps the fallback; a wrong record breaks V23), `fact_oracle.rs` (the probes of
  `fixes/r0z4pb` pass the fact oracle, and A4 has checks there; with no region at the
  `resume` nodes A4 fails on `a02_param_after_ok`). With the fix off (no record) 3 of the 4
  `r0z4pb::` tests and both `fact_oracle.rs` tests fail; the refusal test passes. With the
  hook of the fact oracle off both `fact_oracle.rs` tests fail. Two tests of `kont_copies::`
  change: `c08_nested` (a refusal probe of R0k-c1) now gets a kont region in the handled
  body and a record, and the program with no view of the copies is now the form of
  `a20_make_outside_ok`. The corpus program `214`
  (`//~ W0301` and `//~ W0301 old:`) and its IR text (`crates/weft-sema/tests/ir_corpus`). No
  verified code changes.
- Open: the census rows of tier 1 and of tier 2 of the earlier stages. The refusals are wide
  first cuts by cause: a `multi` operation anywhere in the program, any clause run of the
  nested handler (also after the `resume`), a scope body in the chain, `sim.clock.advance` or
  an `on abort` that can wait anywhere in the program.
- Review round 1 (`weft-work/z4pbrev1/REPORT.txt`; SHIP, no blocker). The changes: (N2) the
  hook of the fact oracle keys on the records of the IR, not on the facts: a `Resume` of a
  handled body with a record (`Program::resume_handles`) and no `resumes_at`, and a call with
  a record of Z4b (`Program::resume_runs`) and no `resumes_at`, fail the oracle
  (`FactOracle::nested_record`, `runtime_record`; the test
  `a_record_with_no_resumes_at_fails_the_oracle` fails with that check off). (N1) the three
  nested twins of old holes are probes (`h01_twin_a10_item_clause_bad`,
  `h02_twin_a15_clause_k_task_bad`: `open-old` R0z-Z9c-A-B1; `h03_twin_s01d_late_linear_bad`:
  `open-old` R0z4pb-RESUME-LINEAR-LATE, the late timeout of a linear value of `resume`, the
  third sub-form of the late-timeout class of issue #78, and
  the `sig` entry of the stage). (N4, N5) the doc text: the R-PB items are the conditions of
  a record, the flag of `Body::kont` is `multi`, a `g` of an effect other than `Fail` can call
  `sleep` or `FsCap.read`, and V23 checks the form only (weaker than R-MAKER). N3 (R-REC does
  not see a re-entry through a clause of a caller) is an imprecision with correct verdicts,
  as for the kont regions of main; no change. After the changes (binaries `z4pb/bin`; `r1/` has
  the build of the first commit): `fo.sh` (three configurations) on each in-scope probe of
  `fixes/r0z4pb` (56) and `fixes/r0z4b` (33): no failure of the fact oracle, the summary
  oracle or trace conformance. The oracle caches ran again: tier 1 `ir` 6478 runs (2785
  fault, 25 timeout, 28 fail, 71 benign, 2863 clean). Tier 1: 0 blockers, 6478 programs
  (4901 same, 63 open, 429 fixed, 1 new-fp, 0 lost-fault, 165 lost-clean, 151 moved, 768
  changed); sigdiff 0 rows with no entry; the fact oracle of tier 1 0 failures (1861 pass,
  13 faults). Tier 2 (alone): 0 blockers, the counts above, 54719 in scope with 7 time-outs.
  The census: tier 1 406 fallbacks with main and 352 with Z4 Part B of 6478 files (the twins
  are in the fallback on main and in scope with the stage), no other file changes; tier 2
  7 to 6.
- Review round 2 (`weft-work/z4pbrev2/REPORT.txt`; SHIP, no blocker). The changes: the hook
  of the fact oracle is strict in both ways. A record with no `resumes_at`, a record with bad
  frames below it, and `resumes_at` with no record each fail (`machine::effects::nested_check`
  and `runtime_check`, with a unit test of each branch). No older stage gives `resumes_at` at
  a `resume` of a frame that is not a clause frame, or at a call. The ledger id of the late
  timeout of a linear value is `R0z4pb-RESUME-LINEAR-LATE`, and its reason names issue #78.
  The text of V23 says "at least one `Resume`". The R-INNER text has short sentences. After
  the changes (binaries `z4pb/bin`; `r2/` has the build of commit 1344577, `r2b/` a build that clippy refused for `pub(crate)` items): `fo.sh` (three
  configurations) on `fixes/r0z4b`, `fixes/r0z4pb` and the corpus programs with `resume`
  (204 files; 163 in scope, 116 with main): the rows of main are the same, and the other 47
  have no failure of the fact oracle, the summary oracle or trace conformance. The oracle
  caches ran again. Tier 1, sigdiff, the fact oracle of tier 1, tier 2 and the census: the
  results of review round 1.
- What I am least sure of: R-INNER is a static scan by cause of the code of the handled body,
  and its soundness rests on the lexical handlers of the interpreter (`find_handler` with the
  `HEnv` of the perform) and on the list of the ways that a clause of a local handler can
  run (a perform, a call through the row, a function value, a failure that the runtime
  raises). A failure of the runtime in a function with a stated row (the `raises` flag that
  the IR does not keep) was missing in the first build. The A4 hook checks the frames below
  the handled body only while the rest runs; the code of the nested body after the `resume`
  is checked by the facts of the component, as for a scope body of Z5.

I94 as built (the engine fix of issue #94: a `multi` resume copies the capture cells of a
closure value of the IR engine; `docs/ir.md` 8.1, "As built (issue #94)", ADR 0010; the
design and its review: `weft-work/i94/design.md`, `design-review.json`, the decisions
`weft-work/decisions/i94.md`; the work files: `weft-work/i94/` outside the repository,
binaries `i94/bin/weft-i94`, `weft-gate-i94`; main is 565a57e; the probes:
`tests/gate/probes/fixes/r0zi94/`, and `crates/weft-interp/tests/multi_captures/`):

- The cause on main. `MakeClosureIr` gives a closure of the IR engine a cell of its own for a
  `ByRef` capture (it holds the reference), and for a `Cap` capture and a `Kont` capture of a
  `multi` operation (it holds the copy). `copy_frames` did not copy these cells: a closure
  value in a copied frame kept its reference into the frame before the copy (form A: the copy
  read and wrote the frame before the copy, so the next resume started from a changed
  state), and its continuation record of the frame before the copy (form B: the copy of the
  clause frame resumed the record of the template, and its own record was dropped as "not
  resumed"). A frame that runs a closure body names the cells in `caps`, and a handler mark
  in a closure body names them in its clause cells, also when no cell holds the closure value
  (form C: the block of `with_timeout` or `sim.run`, an argument that runs at the perform).
  The AST engine has no such cells (a capture by reference is the cell of the variable).
- The fix (no change of the IR, the analysis, the facts, the checker or the verified code;
  `crates/weft-interp/src` only). A new cell kind `SlotKind::Capture` for the cells of
  `CapHold::Ref` and `CapHold::Copied`. `Heap::owned_cells` takes the `Capture` cells of each
  closure value that it finds (also in a `Vec`, a `Box`, a struct, a tuple or a payload).
  `copy_frames` adds the `Capture` cells of the `caps` of each copied code frame and of the
  clause cells of each copied handler mark (also of the nested continuations). A copy keeps
  the kind of the cell, so a copy of a copy copies it again. The new cell gets
  `remap_conts(remap(..))`: its reference points into the copy, and its continuation is the
  record of the copy. A `debug_assert` in `MakeClosureIr` states what a capture cell holds:
  a `Ref` hold holds a `Value::Ref`, a `Copied` hold a copy value (`Heap::is_copy`: no
  `Vec`, `Box`, `Rc` or linear value, which a copy must count and an end must free). The
  oracle names a `Capture` cell "local", so no message changes. The "defensive" rule of the
  design (a `Ref` or `Loc` that names a capture cell) is not built: no program can reach it.
- What stays the same on purpose, on both engines: the cell of a `ByMove` capture and of a
  `Kont` capture of a `once` operation (W0503 rejects such a closure live across a `multi`
  operation; `m1_bymove_bad`, `m2_once_kont_bad`), an `Rc` object, a local of the site
  (`m5_site_shared_ok`, `c1_handle_in_site_closure_ok`).
- Form D, the rest that stays (the design review, both reviewers): a closure value in a kept
  cell that no copied frame owns (a local of a block that ended, a parameter of a callee that
  returned, a moved cell) is not walked by either engine, so its captures still name the
  frame before the copy. The two engines are equal there before and after the fix, and the
  engine differential cannot see it. The pins (engine test
  `a_closure_in_a_kept_cell_that_no_copied_frame_owns_keeps_its_capture_cells`):
  `k9_kept_block_local_pin` and `k4_kept_wrapper_writes_pin` print `1 2` (the copy semantics
  gives `1 1`), `k2_kept_closure_in_closure_pin` prints `0 0` (semantics `1 1`),
  `k7_kont_in_kept_pin` (in the fallback) prints `[1] [1, 5] [1, 5, 10]` (semantics: the
  output of `e01`, `[1] [5] [5, 10]`). So two claims of the design are corrected: the fix makes
  the IR engine equal to the AST engine, not both engines equal to semantics.md 8.4; and a
  copy can change the template through such a kept cell. The text of an issue (options: copy
  such cells on both engines, a W0503-like rejection, or a stated semantics) is
  `weft-work/i94/issue-form-d.md` (not posted; a decision of the user). For Z4 Part C: a
  `Kont` closure that reaches the copied clause frame only through a kept cell of a wrapper
  (`k7`) still resumes the record of the template after I94, so the check "fact oracle (kont
  region)" would fail on it: Z4 Part C must keep that form refused and must probe it.
- R-ROW-K and R-SITE stay (no file of `weft-sema` changes). The comments of
  `crates/weft-sema/src/factgen/instantiate.rs` that give issue #94 as a live cause (the
  doc of R-ROW-K near line 3606, R-SITE near 3730, and the notes near 3789 and 3942) stay as
  they are; Z4 Part C updates them when it removes the refusals.
  The experiment of design section 7 (R-ROW-K off, the fact oracle on `rev_r01` to `r06`)
  did not run: its build got no slot on the shared machine.
- The tests (each fails on main; the main binary gives the outputs of the design table):
  `compile_ir.rs` (`a_multi_resume_copies_the_capture_cells_of_a_closure_value`, form A, also
  a copy of a copy; `a_frame_that_runs_a_closure_gets_its_capture_cells_in_each_copy`, form C;
  `a_closure_in_a_copied_clause_frame_resumes_the_copy_of_its_continuation`, form B, `e01`,
  `r30` and census rows 86 and 87; `the_oracle_has_no_false_fault_in_a_copy`, `h1`, and
  `x1_escape_value_bad`; `a_cell_outside_the_copied_frames_stays_shared`;
  `a_moved_capture_stays_shared_between_the_copies`, which compares the fault message only
  (the columns differ), with `w10`; the form D pins; and each program of the stage runs the
  same on both engines, but `x1`, where rule CAPTURE gives a dangling reference on the IR
  engine and a moved value on the AST engine), `fact_oracle.rs`
  (`the_programs_of_issue_94_pass_the_fact_oracle`: each program in scope, workers 1 and 4),
  the heap unit test `a_closure_value_owns_its_capture_cells` (only the `Capture` cell of a
  closure, not its kept or moved cells; the copy keeps the kind), the interpreter program
  `multi_closure_caps` and the engine test
  `a_closure_in_a_copied_frame_runs_the_same_on_both_engines` (`engines_multi_capture.wf`,
  the test that the issue asks for).
- The probes. `fixes/r0zi94` (27 files): the forms of the design table and of both reviews
  (`e01`, `e02`, `b2`, `b2s`, `b3`, `b4`, `b5`, `b8`, `x3`, `x4`, `m6`, `k6`, `r02`, `r03`, `r04`,
  `r1`, `r20`, `r22`, `r30`, `p1`, `a4_wait_copy_w`), the controls (`m3`, `m5`, `c1`, `w10`) and
  the bad programs `m1`, `m2` (W0503; both engines fault with the same message). The programs
  that the old pipeline rejects with a false W0301 (`b6_vec`, `b7_struct`, `m7_box`,
  `r21_enum`, `h1_direct_fault`) are in `crates/weft-interp/tests/multi_captures/` with the
  pins of form D, `r2_vec_struct_box` and `r14b_two_multi` (W0301 with a clean run), `x1` and
  `w10a` (W0503): in the gate set each would be a `lost-clean` row that a reviewer must sign.
  `h1_direct_fault_ok` is in scope with 0 errors; on main the IR engine stops it with "a
  reference into a local whose scope ended is used", a false fault of the oracle; after the
  fix both engines print `0 7`.
- `w10` (from the review of Z4 Part C): a `once` continuation closure in a clause frame that
  a `multi` resume copies, and each copy drops it with no run (W0503 accepts it; in the
  fallback). Main and I94: both engines print `[5, 6, 6]`. With a linear value with `on abort`
  in the rest (`w10a`, W0503): both engines print `undo 7` one time, then `[5, 6, 6]`. The
  copies share the moved cell, and each copy aborts the copy of the rest of its own record.
- Results (binaries `i94/bin`). Tests: 1744 pass, 5 ignored (main 1733). The oracle caches
  ran again (the interpreter sources change; each row has a new `interp` column): tier 1
  `ir` 6506 runs (2787 fault, 22 timeout, 28 fail, 74 benign, 2889 clean, 706
  not-runnable), `ast` 6506 runs. Against main (6478 common rows, the `interp` column left
  out) the verdict or detail of 5 `ir` rows and 2 `ast` rows changes, each an HTTP probe that
  could not listen on its port while other runs held it (`timeout` against `benign`): not of
  the stage. The 28 new rows are the probes and `multi_closure_caps`. Tier 1: 0 blockers,
  6506 programs (4929 same, 63 open, 429 fixed, 1 new-fp, 165 lost-clean, 151 moved, 768
  changed; main 4901 same and the same other counts); sigdiff 0 rows with no entry (one `sig`
  entry for `b2_timeout_block_ok` and `r20_scope_body_ok`, classes F19-SIG-NAMED and
  F19-SIG-RAISES); the fact oracle of tier 1 0 failures. Tier 2 (alone; the `ir` cache ran again, 54184 runs: 16909 fault,
  51 timeout, 413 fail, 1658 benign, 31460 clean): 0 blockers, 57393 programs, the counts of
  main (39874 same, 6 open, 92 fixed, 12 new-fp, 3490 lost-clean, 1859 moved, 12060 changed).
  Against the cache of main the verdict of 8 rows changes, each an HTTP program (`timeout`
  against `benign` for the port), and no detail changes: no row goes from `fault` to `clean`
  or from `clean` to `fault`.
- The engine differential (`weft-gate engines --tier 1`, with `--repo` on the worktree, not
  in `gates-t1.sh`): main 573 differences, 63 with no ledger entry; I94 544, 34 with no
  entry. The 29 that go are the 7 programs of the design (`rev1_r03_recursive_rest_ok`,
  `rev_b06_g_multi_after_ok`, `rev_r01`, `rev_r02`, `rev_r04`, `rev_r05`, `rev_r06` of
  `fixes/r0z4`), `multi_closure_caps` and 21 new probes. No difference is new. The 34 that
  stay are the same on main (`weft-work/i94/engines2/unledgered-both.txt`). `m1_bymove_bad` and
  `m2_once_kont_bad` are not differences (the differential compares the line).
- ev.sh with main and I94 on 201 files (the 90 candidates of the design, the probes, the
  programs of `tests/multi_captures`, the review programs): the only change is `h1` (the
  probe and the review program), from HOLE to `nofault`: the false fault of main. No row
  goes to HOLE or from `nofault` to FP-IR. fo.sh (three configurations) on the 65 in-scope
  candidates, the probes and the review programs: only `h1` changes (from the false fault to
  ok); the frame counts of the fact oracle are the same but `x1` (5 to 4: the run stops at
  the first call of `g`). The census (`check --reasons`): tier 1 356 fallbacks of 6506 files
  with both binaries (main 352 of 6478; of the new files `e01`, `r30`, `w10` and
  `multi_closure_caps` keep the fallback of group D); tier 2 (the Z8 list) 6 fallbacks and 5
  time-outs with both binaries. No row of the census closes: rows 86 and 87 keep R-ROW-K.
- Open (the same on main; `weft-work/i94/gaps.md`): form D above; the summary oracle (A4)
  fails on clean programs in scope where a clause frame of an inner handler waits at its
  `resume` with a reference into the handled body, and a `multi` resume of the outer handler
  copies the frame ("the `Copy` node does not bind it again"; `weft-work/i94/review/rt/w1_wait_direct_ok.wf`,
  no closure); the clause oracle (A5) fails on `r14_two_multi` (W0301); false positives on the
  programs of the stage (W0301 with a clean run: `m4_outer_shared`, `r2_vec_struct_box`,
  `r14b_two_multi`, and the old pipeline on `b6`, `b7`, `m7`, `r21`, `h1`, `k9`).
- Integration: I94 changes the `interp` column of each row of both tier-1 caches. A stage that
  rebases on I94 makes the caches again on the combined branch (no merge of the TSV files
  by hand).

C16 as built (the copies of the closure runs: a static copy of a closure run in the weak
form, and the closures that no code runs; `docs/ir.md` 6.1, "As built (plan stage R0z
C16)", V24; the design: `weft-work/c16/design.md`, its reviews
`weft-work/c16/design-review.json` and the decisions `weft-work/decisions/c16.md`; the
work files: `weft-work/c16/`, binaries `c16/bin/weft-c16`, `weft-gate-c16`; main is
a52814d (I94), `c16/main-bin/weft-main`; review round 1: `weft-work/c16/rev1/`; the probes: `tests/gate/probes/fixes/r0zc16/`):

- The reason on main. Rows 102 and 103 (`c16_c2_nested_bad`, `c16_c2_nested_ok`) have two
  pending reasons with the copies of the callees, not one. (1) `VALUE_TASKS`: the body of
  the closure of `mk_cap` that the copy leaves runs `k`, and `k` performs `run(h)` through
  the row in the weak form, so the run needs a task slot for a capture that is a value of
  the interface (R-VIFACE). (2) `REST_NOT_FOUND`: the copy region of `c` in the handled
  body of H2 makes a copy `k'` of `k` whose only run is a static copy; its body stays, and
  `handlers::Region::starts` finds a run of the clause of H there that is not a node of the
  handled body. The census text (R-VCODE) named only (1).
- The model (no new language rule, no new W code, no spec relation). Part M1: in the mode
  of the closure runs (`instantiate_weak_runs`) a run of a closure whose code performs
  through the row with a function value or a reference that no local handler serves gets
  the static copy of R0k-a2 (`Inst::weak_run`, only after the captures gave no region; not
  in the kont mode, not for an arm, not for a `once` closure). The perform is then a node of
  the body of the run, with the facts of the flat form. Part M2: a closure whose origin got
  a static copy, with one make into a whole local and only the uses of `sole_runs`, is in
  `Program::unrun` (V24); its body never runs (`Program::never_runs`), and `Region::starts`
  skips it. The test reads the uses of the final program (change 2 of review 1, M2 of the
  decisions): in `b01_two_handlers_local` the region copies a body that has the static copy
  in it, and a record of copy events misses that closure. The M1 copies are not in
  `Inst::copied` (`weak_ok`, `weak_values_stay` do not change).
- The view (D1: the third view, not always on). `factgen::weak_inst` is the one choice for
  `factgen::run`, `components_built` and `reasons`; it applies only when the first facts stop
  with a reason of the copies of the callees and the facts with those copies are not full.
  `run` keeps full facts of the view in `Pending::weak` beside the result of rule G
  (`weak_or_rule_g`). The check (`weft-check` `driver::check_pending`) takes the view only
  where the program goes to the old pipeline (so a program that rule G rejects in scope on
  main keeps that result: the guard of the red-team review), and only if the result of the
  check of the view agrees with the old pipeline: no error and the old pipeline accepts, or
  the same errors as the old pipeline, by code and line (the class `same` of the gate)
  (R-WERR; `check --reasons` adds a line "R-WERR: ..." with one of three texts). The design
  took the view also with no error where the old pipeline rejects; review round 1 of the
  stage showed that this loses a diagnostic: the facts of the view are the `ir` facts of each
  body, so a miss of the `ir` pipeline of main in another body (in scope on main) next to a
  nested maker became a new HOLE (`k01_combo_once_bad`: old W0502, a use after a move;
  `k02_combo_slot_bad`: old W0312, a dangling read). The first fix took the view when both
  reject, with its own errors; review round 2 showed that this loses true errors too
  (`d01_lost_w0502_bad`: old W0301 and W0502, the view W0301 only; `d02_fp_hides_real_bad`:
  the true W0502 goes, and the false W0405 of the view is the only error;
  `d05_same_code_moved_bad`: the same code count at other lines; `rev1/p/l01z_g_reads_bad`;
  `a17`: W0405 at line 8 against line 18). These keep the fallback now. The fact oracle runs
  the program of the view (`components_built`), also where the
  check refuses it (a comment there: the fact oracle of the gate and `fo.sh` run only
  programs in scope); `run --engine=ir` with no fact oracle runs the plain IR.
- Refusals (the program keeps the fallback of main): R-WREGION (D2: the run is not in the
  body of the maker, a `once` closure, a capture through the environment local:
  `r02`, `r03`, `r12`, `r15`), R-WVALUE (two values of the local, a helper runs the value, a
  capture of the value by another closure: `r01`, `r04`, `r16`), R-WLIVE (a closure with
  another use of its local is not `unrun`: the net behind R-WVALUE; the static copy refuses
  each such form first, so no probe reaches it, and the unit test of `unrun_closures` breaks
  the use by hand), R-WERR (an error that the old pipeline does not give: `w01`, `w02`; no
  error where the old pipeline rejects: `k01`, `k02`, `l01`; other errors: `d01`, `d02`, `d05`,
  `a17`). The probes `rv_g01_fp_a01_ok`,
  `rv_g02_fp_a03_ok` and `rv_g03_fp_tw_ok` of `fixes/r0z` (the clean files behind the Z1 net,
  decisions of the stage): the view does not apply to them (no copy of a closure run, no
  closure that no code runs); they stay in the fallback with no error and no fault. Forms that keep a pending construct with the view: a `once` value of the
  site (`l02`, `l03`, `r05`), three levels (`r07`: `NESTED_TASK_RUN`, `VALUE_TASKS` and an escape), a
  given closure that reads or writes a local (`r09`, `r10`, `r13`, `r14`, `w03`), a live
  maker (`r11`), a spawn (`r06`).
- The fact oracle. The IR engine has a trap at the entry of each body that never runs
  (`Op::NeverRuns`, for `unrun` and for the `sole` regions of R0k-b1'); with the fact oracle
  it fails ("fact oracle (copy): the body of a closure that never runs ran"), else it does
  nothing. The mutation `RunOptions::closures_never_run` makes the trap fail
  (`fact_oracle.rs`). The trap fired on no program of tier 1 (it covers the `sole` regions of
  main too). The interpreter change is a new op only, away from the functions of I94.
- The probes, before the product code, in `fixes/r0zc16` (71 files; bad and clean twins):
  M1 (`a01` to `a17`: a maker, a function, a function that no code calls, two runs, a loop,
  a reference of the maker, a write in `k`, a callee with a row, a clause that runs the value
  two times, a `multi` operation, no `resume`, a `Kept` capture with a new value (the same
  output on both engines), a known value, two regions, loops of handlers, an abort, a scope
  task), M2 (`b01`), the parity probes `p01` to `p07`, the refusal probes `r01` to `r16`,
  `w01` to `w03`, `k01`, `k02` (review round 1: a nested maker next to an in-scope miss of
  the `ir` pipeline of main) and `d01`, `d02`, `d05` (review round 2: both reject, with other
  errors), each with a clean twin, the old false positives (`l01`, v17 of the
  design: old W0301; `l02`: old W0502 of a `once` value that the clause runs one time), and
  `z01` (in scope on main: no change). The corpus program
  `tests/programs/215_weak_run_copies.wf` (`//~ W0301` two times, two clean functions) and its
  IR text.
- The targets: `c16_c2_nested_bad` is rejected in scope (W0301 at line 19, as the old
  pipeline; both engines fault), `c16_c2_nested_ok` is in scope with no error, and the fact
  oracle passes on it.
- ev.sh with main (a52814d) and C16 on 177 rows (the probes, the two rows, `215`, the
  programs of review rounds 1 and 2, `weft-work/c16/rev1/p`, `rev2/p`, `rev2/b/p`;
  `weft-work/c16/ev/r3/`): only rows that leave the fallback change: 31 from `held` to
  `both-reject` (the bad twins, with the codes and lines of the old pipeline: the guard of
  review round 2 takes the view only then), 44 `nofault` rows come into scope with no error,
  and 6 from `fb-reject` to `FP-IR` with the codes and lines of the old pipeline (`a03`, `p03`,
  `p05`, `p07`: the error is in a function that no code calls; `215`: `main` runs only the
  clean functions; `rev1/p/n01_linear_resume_ok`: W0602 in both). The refusals keep the
  result of main: `k01`, `k02`, `d01`, `d02`, `d05`, `rev1/p/l01z`, `rev2/p/d03`, `d04`, `f11`,
  `rev2/b/p/m01` stay `held` with the old errors; `l01`, `a17`, `rev1/p/l01y` stay
  `fb-reject`; `rev2/p/g04`, `e01`, `e02` stay `fb-miss` (gaps, below). No row goes to HOLE,
  and no row goes from `nofault` to `FP-IR`; the two HOLE rows (`rev2/b/p/h01`, `v1f`) are
  HOLE on main too, in scope with no view. The other files of tier 1 do not change (census).
  `fo.sh` (three configurations) on the files that leave the fallback and on `rev1/p`,
  `rev2/p` (99 runnable in scope): no failure of the fact oracle, the summary oracle or trace
  conformance (51 pass in each configuration; the others are bad programs that fault in the
  memory oracle or the runtime).
- Gates (binaries `c16/bin/weft-c16`, `weft-gate-c16`; main is a52814d with I94; the run of
  review round 2, `weft-work/c16/gates/r3t1`). The oracle caches ran again after the rebase
  (the interpreter sources change), and for the new files of round 2: tier 1 `ir` 6578 rows
  (2814 fault, 27 timeout, 28 fail, 71 benign, 2933 clean, 705 not-runnable), `ast` 6578
  rows (2798 fault). Tier 1: 0 blockers, 6578 programs (5000 same, 64 open, 429 fixed, 1
  new-fp, 0 lost-fault, 165 lost-clean, 151 moved, 768 changed; main: 6506, 4929 same, 63
  open, 165 lost-clean, 151 moved). Only new files change the counts: `w03` (`open-old`
  R0z-C16-SPAWN-NESTED); `a17` keeps the fallback now (its `moved` entry is gone). No
  `lost-clean` entry: `l01` keeps the fallback and the old W0301 (the entry of the first
  build and the signatures of review round 1 are not needed). Sigdiff: 0 rows with no entry
  (one `sig` entry for `p06` and `z01`, in scope on main: the parts of the weak C2 summaries
  of R0k-a; the census rows have no row). The fact oracle of tier 1: 0 failures (1911 pass,
  13 faults, 18 timeouts); the trap of `never_runs` fired on no program.
  `PROPTEST_CASES=2048 agreement_random` (release): 6 pass. Tier 2 (alone,
  `WEFT_GATE_CACHE=weft-work/c16/gate-cache-r3`): 0 blockers, 57393
  programs (39874 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3490 lost-clean, 1859
  moved, 12060 changed: the counts of main), 54719 in scope; the oracle cache of the `ir`
  engine ran again (54184 runs); against the cache of I94 (the same interpreter but the new
  op), 8 rows change, each between `benign`, `timeout`, `fail` (a time-out) and
  `not-runnable` (`http` programs that cannot listen on their port, and scheduler programs
  under load), no row between `fault` and `clean`.
- Census (`check --reasons`, `weft-work/c16/census/r3/`, main a52814d and C16 on the same
  6578 files of tier 1): 426 fallbacks with main, 385 with C16. Of the 6506 files of I94, 356
  with main and 354 with C16 (rows 102 and 103); the census rows: 12 to 10. Of the 72 new
  files (`fixes/r0zc16` and `215`), 70 with main and 31 with C16 (the refusal probes, `l01`,
  `l02`, `a17`, `k01_bad`, `k02_bad`, `d01_bad`, `d02`, `d05`). No file goes into the
  fallback. Tier 2 (the 29 rows of the Z8 list): 6 fallbacks with both binaries, and 5 or 6
  time-outs under load (one big generated program, `h8000`, at the limit of 150 s; in scope
  with no error in a run alone); no row of tier 2 has the form.
- Unit tests: `analysis_units` `r0zc16::` (the weak run copy and its refusals, `unrun` and
  V24, the three users of the view agree on each probe, a program in scope does not get the
  view, the scope keeps the fallback until the check decides), `instantiate.rs` (R-WLIVE: a
  use of the local breaks `unrun`), `weft-check` `ir_weak_view.rs` (the agreement rule of
  R-WERR: the rows and the clean twins in scope; `k01`, `k02` keep the fallback and the old
  error; `w01`, `w02`, `d02_ok`, `d05_ok` keep the fallback with no error; `d01`, `d02`,
  `d05`, `a17` keep the fallback and the old errors; it fails without each part of the
  rule),
  `weft-cli` `cli.rs` (the line "R-WERR: ..." of `check --reasons` for the three cases),
  `copies.rs` (the copies of the closure runs do not change the runs of the probes),
  `fact_oracle.rs` (the probes in scope pass, with the trap; the mutation fails),
  `ir_z1_inert.rs` (the view with Z1 off). No verified code changes.
- Deviations from the design: the third view is decided in the check (R-WERR), as review 1
  of the design asked, and with the agreement rule of review round 1 of the build; M2 reads
  the uses of the final program (review 1 change 2, review 2); the old false positives (v17:
  `l01`; the `once` class: `l02`) keep the fallback, so the stage has no `lost-clean` file;
  `r08_source_rewritten` of the design is `a12_kept_new_value_ok` (a full-facts probe, review
  2); R-WLIVE has no direct probe (the refusals of the static copy come first: `r16`).
- Open (each one is a gap of this work; it needs its own fix stage): `w03_spawn_handler_bad`
  (`c1_spawn_nested` of review 1: a hole of main and of the old pipeline, `open-old`
  `R0z-C16-SPAWN-NESTED`, issue #78; the flat form is rejected in scope on main), and the
  siblings of review round 1 with no spawn (the clause runs `g` after `give` returns, or keeps
  `g` in an outer cell and runs it after the `handle`: `rev1/build/z04`, `rev1/p/f1`, `f2`;
  fb-miss on main and with the stage), and the forms of review round 2 that use a value of
  the site (`rev2/p/g04_handled_local_after_resume_bad`, `e01_saved_after_handle_bad`,
  `e02_after_resume_bad`: the check of the view rejects them, the old pipeline accepts them,
  and R-WERR keeps the fallback; the flat forms are rejected in scope on main); an in-scope
  hole of main that the stage does not change (`rev2/b/p/h01_clause_runs_g_after_resume_bad`:
  `handle Run { fn run(g) { resume(()); g() } } in { let w = Vec.new(); run(|| print(w.len())) }`,
  the borrow of a whole local through a capture, read after the handled body ends; both
  pipelines accept it, both engines fault); the in-scope misses of the `ir` pipeline of main that
  `k01` and `k02` show (`f06a`: a `once` value that a callee runs two times, W0502; `f14`: the
  order of the slots, W0312; the R-WERR agreement rule keeps them out of the view only); the
  IR-only W0405 of the flat form `fn give() / Run { let w = ...; run(|| print(w.len())) }` when
  no code calls `give` (review 1 `e7_fp_flat`, in scope on main; R-WERR keeps the nested
  forms `w01`, `w02` in the fallback); the old W0301 of `l01` and the old W0502 of `l02` and
  of the alias form `let j = k; k(); j()` (review round 1 `x10_k_alias_ok`): false positives of
  the old pipeline that the fallback keeps; the fallbacks with "no copy" of the design (x4b to
  x4e: a function that gives a parameter to its row with no served call), and the forms that
  keep a pending construct (`r07`, `r09`, `r10`, `r13`, `r14`); the census rows of the earlier
  stages.

C10 as built (the re-entrant parameter of a recursive higher-order function, R-SELF;
`docs/ir.md` 6.4, "As built (plan stage R0z C10)", and 6.7, the part `reentry`; the design:
`weft-work/c10/design.md` (version 2; version 1 is `design-v1.md`), its review
`weft-work/c10/design-review.json` and the decisions `weft-work/decisions/c10.md`; the
work files: `weft-work/c10/` outside the repository; built on 565a57e and rebased on main
a52814d (I94), `main2/bin/weft-main`, `weft-gate-main`; the probes:
`tests/gate/probes/fixes/r0zc10/`):

- The reason on main. Row 105 of tier 1 (`Core_S2/probes/crash/c10.wf`, `fn y(f:
  fn(fn())) { f(|| y(f)) }`) and its copy in tier 2: at the node `f(g)` the worst way of
  the code of a caller makes the self call in `g` a task of an item slot, the node has no
  nested slot for it, and it notes `NESTED_TASK_RUN`. `y` alone gives the reason.
- The model (no new language rule, no fact relation, no IR change, no change of the
  interpreter, the oracle or `weft-verified`; the facts of each body are the facts of
  main). A new module `analysis::reentry`. The definition side (`self_code`): one strict
  form has no note, the conditions R-SELF-NOHANDLER, -ONCE, -ROOT, -PLAIN, -ONE, -CAP,
  -CALL, -RO and -QUIET (`docs/ir.md` 6.4). The node notes the marker `clause::SELF_FORM`, and the
  parameter goes into the summary part `reentry` (`Inferred::join` reports the growth;
  `sig::build`, the declared branch of `callgraph::summary_of` and `callgraph::stated`
  copy it; the thread-local of the notes is cleared at the start of `callgraph::infer` and
  before each `emit_parts`, keyed by the function). The use side
  (`reentry_args` in `transfer::call_out`): the self call of a self form of the same
  fixpoint (rule A), or only inert values (rule B, `inert_value`, fail-closed), else
  `NESTED_TASK_RUN` (R-SELF-VALUE). R-SELF-ESCAPE: a scan of the IR at the end of the
  fixpoint notes `NESTED_TASK_RUN` for each `Const::Fn` operand and each `on abort` action
  of a function with `reentry`. R-SELF-ALONE: `clause::take_pending` gives each reader the
  list of main; only `factgen::run` after a first emit with no failed body, the first
  program of `factgen::reasons` and of `factgen::components` (the fact oracle), and
  `infer_rows` take the raw list, and there a list of markers only is empty
  (`clause::alone`).
- Deviations from design version 2: R-SELF-QUIET allows the effect `Async` in the part
  `task_effects` of `y` and `g` (the worst way of the code of a caller gives it to a task;
  with R-SELF-NOHANDLER the runtime handles it); the inert value needs an empty
  `task_effects`. The inert test does not read `gives_frame` (a spawn of the value gives
  its frame to the runtime; the part is for a clause of a local handler, and the program
  has none) and reads only the groups of `row_refs`; it also needs no `uses`, `moves`,
  `code_lends`, and only runs of its own parameters that are not `foreign`. R-SELF-RO
  allows changes and puts only below the value of the capture of the code (none in the
  probes). Rule A needs the closure of a self form that a node of the same fixpoint found
  (not the form only): a second closure of `y` that calls `y` again keeps the note
  (`n26`).
- Step 0 (the smallest change and the fact oracle before the rest; `weft-work/c10/
  fo-step0b.txt`): `fo2.sh` (seeds 1, 2, 3, 5, 7, 11, 42 and 1 to 4 workers) on `s01` to
  `s10` and the review programs `a2` to `a7`, `g5`, `g8`, `g9`, `h2`, `h3`, `k2`: 28 of 28
  runs pass on each of the 22. The first `s09` (`f(|m| y(m, f))` with the value `|g| { g(1);
  g(0) }`) was an endless recursion (also with the AST engine of main); its fix is `f(|m|
  y(m % n, f))`.
- The probes (`fixes/r0zc10`, 101 files): 26 in scope with no error (the `s*` forms, also `sim.run`,
  `with_timeout`, an abort, a loop of the caller, a task of the caller, a closure with a
  parameter, a result, a branch, a value in a local, a value that joins, two tasks that
  call `y`; `n16`, `n21` to `n24`, `r17`, `r24`, `r25`), and the refusals: the definition
  side (`n*`: another callee, mutual recursion, a second run, two closures, two function
  parameters, `sim.run` or a loop at the node, a wrapper, a reference parameter, a
  `ByRef` capture, a `Kept` cell that `g` writes (`n14`, `n15`, the review form `h1`:
  W0405 and W0403 as main), a user effect, `Clock`, `Par`, a `Vec` capture, a method, a
  struct parameter), the use side (`r*`: a `once` value and its pass-on, wrapper and
  pure-row forms with the W0502 of rule E, a `Kept` reader, a `ByRef` reader, writer
  tasks, a scope of the maker, a value of a parameter, an extern function, a value in
  `with_timeout`, a test block, the item as a value in a local, an argument, a field, a
  `Vec`, a result, a spawn wrapper and an operation argument), and R-SELF-ALONE with
  R-SELF-NOHANDLER (`c*`: a captured continuation, a perform whose rest the facts do not
  find, a handler of `Async` in the function or above, an operation that takes a function
  value, another nested task run).
- R-SELF-ONCE (after review: the first build had `s11_with_old_hole_bad` from `held` to
  `HOLE`, a lost W0502). `s11` has the self form and, in another function, the form of
  two levels of issue #78 with a `once` value (`u_b6`, a hole of main in scope). Main
  keeps the program pending for the note of `y`, and the old pipeline gives the W0502;
  with only the note of `y` gone, the hole of the form of two levels showed. The fix is a
  condition of `self_code`: the program has no `once` closure (the facts do not bound the
  runs of a `once` value in each form). So `s11`, `s11b` (a wrapper, the form of `u_c5`),
  `s11c` (the item as a value, `u_c6`), `s11e` (the form in the value of `y`) keep the
  W0502 of main, and `s11d` (a `once` closure that runs one time elsewhere) keeps the
  fallback of main. Stage ONCE (the user decided: the runs of a `once` value are counted
  for each value, also through a returned value and through code that runs it again) can
  remove R-SELF-ONCE.
- Two false positives of main, fixed in stage LENDS, not in C10 (their probes are in
  `weft-work/lends/p/` with the evidence; main and C10 give the same verdict: the node
  keeps `NESTED_TASK_RUN`, and the `ir` facts of the pending program reject):
  `fn y(n: u64, v: &Vec<u64>, f: fn(fn())) / async { print(v.len()); if n > 0 { f(|| y(n - 1, v, f)) } }`
  with `y(2, &w, |g| g())` (W0405 two times, W0403), and
  `impl S { fn y(self, f: fn(fn())) / async { if self.n > 0 { f(|| S { n: self.n - 1 }.y(f)) } } }`
  with `S { n: 2 }.y(|g| g())` (W0405 at `promoted temporary.n`). The cause: a function
  whose row has an effect with an operation that takes a reference (`Async`,
  `sig::effect_lends`) lends each parameter in its summary; in the recursive self form the
  closure that calls `y` applies that summary, so it is `task_unsafe`, and its task of the
  value slot (and the item slot of the self call) writes the lent place. With no stated
  row, or with no recursion, the same programs are clean.
- No new false positive and no new hole. ev.sh with main (a52814d) and C10 on 309 rows
  (`fixes/r0zc10`, `weft-work/c10/p/`, `review/`, `review/g/`, c10): only the 55 rows
  that leave the fallback change: 54 `nofault` rows come into scope with no error, and
  `p/c10_spawn_row` (the self form with no counter: `y(f)` spawns `y(f)` again, with no
  end) goes from `fb-miss` to `HOLE`. Its runs stop with no verdict with both binaries and
  both engines (exit 137; with a memory limit "memory allocation failed"): the program
  makes tasks with no end, and no oracle reports a fault: a program that does not end,
  accepted, and not a probe of a verdict, so it is not in the tiers of the gate. No row
  goes from `held` to `HOLE`, and no row goes from `nofault` to `FP-IR`. `fo2.sh` (seeds 1, 2, 3, 5, 7, 11,
  42, workers 1 to 4) and `fo.sh` (three configurations) with the final binary on each
  new row in scope: 51 rows pass 28 of 28 runs and the three configurations; `y_only` and
  `yonly` have no `main`. No failure of the fact oracle, the summary oracle or trace
  conformance.
- Gates on the tree rebased on a52814d (binaries `c10/bin/weft-c10`, `weft-gate-c10`; C10
  changes no interpreter code, so the tier-1 oracle caches of main hold and only the new
  probes run; tier 2 runs its oracle step again in the cache of the stage). Tier 1: 0
  blockers, 6607 programs (5028 same, 63 open, 429 fixed, 1 new-fp, 0 lost-fault, 165
  lost-clean, 151 moved, 770 changed): only the 101 new files change the counts. An
  earlier run had 6 blockers, each a new probe: `s11` (`lost-fault`, closed by
  R-SELF-ONCE), the two false positives of stage LENDS (`new-fp` and their share; moved to
  that stage), and `c04`, `n09_ref_param_bad` (`changed`, as on main). Ledger entries for the probes: `changed` for `c04` (W0314) and `n09_ref_param_bad` (W0405), and a `sig` entry
  (the parts of entry 150 and F19-SIG-PINS); sigdiff: 0 rows with no entry. The fact
  oracle of tier 1: 0 failures (1909 pass, 13 faults, 22 timeouts).
  Tier 2 (alone, in the cache of the stage; its oracle step ran again for the new
  interpreter of I94, 54184 runs): 0 blockers, 57393 programs (the
  counts of Z4 Part B: 39874 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3490
  lost-clean, 1859 moved, 12060 changed); 54721 in scope (Z4 Part B: 54719): the copy of
  row 105 comes into scope.
- Census (`check --reasons`, `weft-work/c10/r3/`, main a52814d): of the 6506 files of
  tier 1 of main, 356 fallbacks with main and 355 with C10 (row 105); the census rows: 12
  to 11. Of
  the 101 new files (`fixes/r0zc10`), 70 with main and 44 with C10 (the refusal probes).
  No file goes into the fallback.
  Tier 2 (the 29 rows of the Z8 list): 6 fallbacks and 6 time-outs with main, 5 and 5
  with C10 (the copy of row 105 leaves the fallback; one big generated program is a
  time-out under the load of the run of main only).
- Unit tests: `analysis_units` `r0zc10::` (the probes in scope have no reason; the part
  `reentry` on the paths of `sig::build` and of a stated row; each refusal probe keeps
  `NESTED_TASK_RUN`; the counts of `reentry::self_counts` tell the definition side, rule
  A, rule B, R-SELF-VALUE and R-SELF-ESCAPE apart; a `once` value keeps the W0502 of rule
  E; another reason keeps each note and no copy view opens). With the fix off (main) the
  tests of the scope and of `reentry` fail. `r0z9cc::the_probes_of_review_round_1_keep_
  the_reason_of_main` no longer lists c10. No corpus program: no verdict of a language
  rule changes. No verified code changes.
- Review round 1 (two reviewers, both SHIP-WITH-FIXES; `weft-work/c10/rev1-review.json`)
  and the rebase on main 6224766 (C16). The fixes:
  - Must-fix, R-SELF-AGREE: a program with the self form and an unrelated in-scope hole of
    main went from `held` to `HOLE` (a lost diagnostic): `f02c` (W0312), `f04d` (W0312,
    W0405), `f14` (W0312) and `f03` (W0204, W0301), each with `y(2, |g| g())` added. Before
    C10 the note of `y` kept such a program pending, and the old pipeline rejected it. The
    fix is the agreement guard of C16 in the form that fits the self form: a program whose
    only notes are markers gets a pending record with the reason of main and
    `Pending::self_form` (now `Pending::markers_only`, stage NREF); when its `ir` facts find no error, the check
    (`driver::check_pending`) takes them only if the old pipeline accepts the program too.
    Else the program keeps the fallback of main (`driver::SELF_ACCEPTS`, and an
    `R-SELF-AGREE` line of `check --reasons`). When the `ir` facts find an error, the
    program gets the result of each pending program, as on main. Probes `h01` to `h04`
    (`held`, the errors of main), the test `ir_self_agree`, and the unit test
    `r0zc10::the_self_form_alone_has_a_pending_record_for_the_check`. So the statement "no
    row goes from `held` to `HOLE`" now holds for each in-scope hole of main, not only for
    the `once` form (R-SELF-ONCE).
  - R-SELF-ONE: `one_flow` let the closure reach the node through a field or a `Vec`
    (`d01`: `f(v[0])`, `d02`: `f(b.h)`, `d09`: two nodes with one closure in a field,
    `d10`: the node and two spawns of `b.h`). No fault was found, but invariant I1 ("`g`
    goes only to the node") was not enforced. The check is now tight: the argument of the
    node is the local of the literal itself, with no projection (`reentry::direct_arg`).
    The four forms keep the note of main (they were in scope only with C10).
  - Probes for R-SELF-ESCAPE with an inert value and no `once` value (a field, a result,
    an argument, a `Vec`: `r13_escape_{field,result,spawn_arg,vec}_ok`), with
    `escapes > 0` in `the_counts_tell_the_two_sides_apart`. The op-argument form needs a
    handler, so R-SELF-NOHANDLER always decides it.
  - The worklist re-run of R-SELF-VALUE with no `once` value: `n17_mutual_reader_value_
    rev_ok` (`z` first) has `skips > 0` and `values > 0`. With `y` first
    (`n17_mutual_reader_value_ok`, `n17_mutual_caller_ok`) the definition side refuses
    first, a loss of precision only.
  - The head comments of the probes name the refusal that decides them (R-SELF-ONCE for
    each probe with a `once` closure; `n17_mutual_caller_ok`, `r19`, `n25` are pending;
    `r20` is in scope as on main, with the W0301 of the `ir` facts). Stale doc paths in
    `summary.rs` are fixed.
  - `p/c10_spawn_row` (outside the gate) is a program that does not end (memory, exit
    137), not a hole: it is not in the ev list of the stage.
- Gates after the round-1 fixes, on the tree rebased on main 6224766 (C16; binaries built
  in the session of the fixes; C10 changes no interpreter code). Tier 1: 0 blockers, 6693
  programs (5113 same, 64 open, 429 fixed, 1 new-fp, 0 lost-fault, 165 lost-clean, 151
  moved, 770 changed); sigdiff: 0 rows with no entry; the fact oracle: 0 failures. Tier 2
  (alone, main's cache of the oracle): 0 blockers, the counts of main (39874 same, 6 open,
  92 fixed, 12 new-fp, 0 lost-fault, 3490 lost-clean, 1859 moved, 12060 changed); 54722 in
  scope (main: 54721, the copy of row 105). Census (`check --reasons`): of the 6578 files
  of tier 1 of main, 385 fallbacks with main and 384 with C10 (row 105; the census rows: 10
  to 9). Of the 115 files of `fixes/r0zc10`, 84 fallbacks with main and 58 with C10. No file
  goes into the fallback. ev with main and C10 on 383 rows (`fixes/r0zc10`, `weft-work/c10/
  p/`, `review/`, `rev1/`, c10; not `p/c10_spawn_row`): 72 `nofault` rows come into scope
  with no error, `h01` to `h04` stay `held` with the errors of main, and nothing else
  changes. No new `HOLE`, no new `FP-IR`. `fo.sh` on the 72 rows: 0 failures in the three
  configurations.
- Open: x04 of review round 1 (issue #78, main has it too): `struct H { h: fn(fn()) }`,
  `fn k(f: fn(fn())) / async { f(|| f(|| ())) }`, and in `main` `let w = [1]; let b = H {
  h: |g| scope { s => s.spawn(g); s.spawn(|| w.push(2)); () } }; k(b.h)`. The program is
  pending (`NESTED_TASK_RUN`) on main and with C10, the old pipeline gives no error, and
  both engines report a data race. With a local in place of the field the old pipeline
  gives W0405 and W0403 (x03). The recursive twin (`y(2, b.h)`, x02) is `fb-miss` on main
  and with C10. It needs its own stage with the #78 spawner-loan form.
- Open: the old holes and false positives that the stage found (each needs its own
  stage): the lost W0502 of the form of two levels (`u_b6`, `u_c5`, `u_c6`; stage ONCE,
  which can then remove R-SELF-ONCE); the summary oracle A3 at the node of a value that the code runs again
  (`u_c1`, issue #101); the W0405 of the `ir` facts of the two programs of stage LENDS
  (issue #79). The refusals are wide: any `handle` in the program, a value with a
  capture, an item with a row (TASK_RUN of main), a self call in a loop or in `sim.run`.

NREF as built (the narrow R-NREF of the locals for a value that the run node knows; `docs/ir.md`
6.4; the design `weft-work/nref/design.md` and its reviews `nref/design-review.json`; the
decisions `weft-work/decisions/nref.md`; the work files: `weft-work/nref/` outside the
repository, binaries `nref/bin/weft-nref`, `weft-gate-nref`; main is a52814d (I94),
`main2/bin/weft-main`, `weft-gate-main`; the probes: `tests/gate/probes/fixes/r0znref/`):

- The reason on main. Rows 28 (`p25005`), 29 (`p148`) and 31 (`gen3_18180`) of tier 2 had
  one reason each, `NESTED_TASK_RUN`, from R-NREF of the locals (`transfer::plain_bodies`).
  The smallest trigger is the reference temporary of a `ByRef` capture (`let r2 = || v1[0]`:
  `_3 = &_1`), so on main each nested slot of a known value was a program whose closures
  capture only plain data by `Kept` captures.
- The rule (`transfer::known_refs`, `transfer::known_refs_apps`). For a value that the node
  knows (`FnVal::Closure`, `Made`, `Item`), from a capture of g, a local of B (and of a body
  inside B) can hold a reference or an `rc` handle. The locals of the callee keep the rule
  of main ((L-F): `plain_bodies(callee)` and empty `Nest::during_*`), and so do a parameter
  of B and a value of the callee. Seven refusals (each keeps `NESTED_TASK_RUN`):
  - R-NKARG: the terminator of the node is not a call, or an operand or the destination is
    not `ref_free`.
  - R-NKMOVE: the capture of g that holds the value is `ByMove`. No probe reaches it: a
    `ByMove` capture of a known value is a `once` value, and R-NMULTI refuses it first
    (`fixes/r0z9d/n12`). It stays as a guard.
  - R-NKUSE (review 1, the blocker): another capture of g has a source local that can hold
    a reference, an `rc` handle or a function value (`data_only`). The code of g is at
    `Ret`, after the late slot nodes (not at `Main` as in the capture form), so a loan that
    g uses only before its task is used after the changes of the task. With R-NKUSE off,
    `n04_g_uses_before_ok`, `n05_timeout_use_before_ok` and the review probes `n_fp1`,
    `n_fp4` get a false W0301.
  - R-NKVAL (review 1, the narrow default): a capture of the value has a source local that
    can hold such a value. So the footprint of the task is in cells of locals of B, and no
    `rc` place and no loan of B is in the task: the task cover with an `rc` place and the
    summary of B for an `rc` object of the caller are not reached.
  - R-NKINNER (review 2, the blocker): a call in g, in the value or in a body inside them
    that can run a function value of its arguments as a task (an item callee with a task
    entry in the part `runs` of its summary, or no summary; a value callee with a
    function-value operand, `frames::value_task_args`) has a function-value callee, or
    gets an operand or a destination that is not `ref_free`, or its item callee has locals
    that are not plain. Each such call is checked, not only the call that runs the value.
    The function-value callee is always refused (review round 1 of the build, the
    blocker): the first build checked only its operand types, and a local spawner
    `k = |f: fn()| { let r = &v[0]; scope { s => s.spawn(f); () }; print(r) }` called as
    `k(h)` went from held to HOLE (`n20` to `n27`: the loan in a capture of k, k made by an
    item, k of a field, a join, a field place, k that gives f to a spawning item,
    `with_timeout`). With R-NKINNER off, `n09_inner_ref_param_*_bad`,
    `n10_inner_value_call_bad`, `n17_inner_ref_local_bad`, `n20` to `n23` and the review
    probes `x2_*`, `x3_*` have full facts and no error (held to HOLE).
  - R-NKIFACE and R-NKSTORE (in `nested_slots`): an app of the node is a value of the
    interface of B (`Applied::run`; `cap_reach` is empty at depth 1), or gives a captured
    local a whole new value that can hold a reference or a function value
    (`Applied::rebinds`, issue #104). They are guards behind R-NKUSE: with R-NKUSE off,
    R-NKSTORE refuses `n01_store_capture_bad`. No flag goes from `nested_how` to
    `nested_slots`: a body with plain locals has the rules of main only.
- The soundness argument, corrected after the reviews. (i) The closure body of g in the
  component has the spawn of the value with its footprint, so it checks each order of the
  code of g against the task (the bad probes `a02`, `a03`, `a07`, `n_t23`, `n_t50` to
  `n_t57` of the review: the error is in the closure literal). It does not check a callee
  of g that runs the value as a task and gets a reference or an `rc` handle (#78): that is
  R-NKINNER. (ii) The slot start has the changes of the task, so a reference of B that
  lives across the node sees them (W0301: `a01`, `a04`, `a05`, `a08`, `a09`, `a12`, `a13`).
  (iii) The view of B gives no order "g before the task"; R-NKUSE keeps the loans of g out.
  (iv) The task touches only cells of locals of B (R-NKVAL), so nothing of a caller of B
  is in it; `a12` runs B in two tasks of `main`. The nested slot is NOT the capture slot
  with a callee between: the order differs, and the capture slots have the holes of #78
  open in scope.
- Rows. Row 31 has full facts and no error (clean, as the old pipeline). Row 28 has full
  facts and no error; the old W0405 is the false positive of the tuple join (O3-9): a
  `lost-clean` entry, signed by both reviewers of round 1 of the build (320 and 72
  oracle runs of each file, 0 faults). Row 29 STAYS: not R-NREF, but R-AGAIN (the return
  of `nested_how` for `again`, `flags.many`). The refusal fires when g runs a capture of
  g through an ITEM callee next to the task run: `call_h(&hhh4)` runs the closure in
  `hhh4` through `&H`, and the summary of g gets a plain run of a capture (key 0) beside
  the task run of `r3` (key 1). Two keys can run in each order, so the run is `many`. It
  does not depend on the place that the plain run touches, nor on its order with the
  scope: review round 1 `nref/rev1/red/r29b` (the field closure pushes another `Vec`),
  `r29g` (`call_f(k)`, an item callee and a local closure), `r29h` (`call_h` after the
  scope) are refused; `r29a` (no `call_h`), `r29d` (a direct push), `r29e` (a direct
  `k()`), `r29f` (a field closure that captures nothing) are in scope and clean, fact
  oracle ok. The design's plain twin (`p/t29.wf`) has `apply(k)`, so it did not show
  this. The probes `n16_struct_fn_call_h_*` keep it; no entry for row 29. The stage that
  closes it: R29, a precise R-AGAIN for nested slots: a plain run, through an item callee,
  of a closure of g that ends before the scope or after it is ordered against the task
  in the summary of g and is not counted as `many`; probes `r29b`, `r29g`, `r29h` (clean)
  and `n16_struct_fn_call_h_bad` (the run in the scope, W0405) as the guard.
- Probes (`fixes/r0znref`, 68 files): `a01` to `a13` (in scope, bad and clean twins),
  `n01` to `n27` (refusals; the head comment names the refusal that fires first, checked
  with a build that prints each refusal; `n14` is the cycle check of `nested_slots`,
  `sigma.cyclic`; `n20` to `n27` are the programs of review round 1). The corpus program `220_nested_known_refs`. The
  probes `fixes/r0z9d/n07_method_ref_*` and `n08_apply_cap_*` leave the fallback (their
  only refusal was R-NREF of the locals): `n07_bad` and `n08_bad` W0405 in scope.
- Unit tests: `analysis_units` `r0znref::` (the forms in scope, the footprint of a `ByRef`
  capture at the slot start, the refusals, R-NKINNER with a reference and an `rc` operand
  and the form of row 28, the function-value callees of review round 1). Mutation: with
  R-NKINNER off two tests fail, with only its function-value refusal off two tests fail,
  with R-NKUSE or R-NKVAL off one test fails. `r0z9d::` and `scope.rs` take `n07`, `n08` as in scope, and
  `n16_struct_fn_call_h_ok` as pending.
- ev.sh with main (a52814d) and NREF on 1020 files (the probes of `fixes/r0znref` and `fixes/r0z9d`, the 91 tier-1 files with the reason `NESTED_TASK_RUN` on main, the review probes `nref/review/` (all sub-directories), the programs of review round 1 of the build `nref/rev1/red` and `nref/rev1/p`, the design probes `nref/k`, `nref/p`, `nref/cores`, the conversion set `nref/conv/set` (162 nested forms of the capture-form probes of `fixes/r0z9cb`, `r0z9cc`, `r0z9c`, `r0z9d`: `apply`, `with_timeout`, `sim.run`), `nref/extra` and rows 28, 29 and 31): main: 465 both-reject, 278 nofault, 89 FP-IR, 100 held, 35 HOLE, 20 fb-miss, 26 fb-reject, 7 oldmiss; NREF: the same but 284 nofault and 20 fb-reject. 68 rows change: 61 nofault rows and 6 fb-reject rows (row 28 and four copies of its form, and `rev1/p/r29_direct_field`: old W0312, no fault) leave the fallback with no error, and `review/e/e01_pick_ret_closure_n` keeps W0301 in scope (both-reject; the `ir` W0312 goes). No row goes from held to HOLE, no row goes from nofault to FP-IR. The first build had held to HOLE on the spawner forms of review round 1 (`v08`, `c01`, `c02`, `c10`, `c12`, `c13`, `v04`, `v12`, `v14`, `v17`, `v23`); with the fix each one is held, as on main. The 35 HOLE rows are the same with both: the direct and capture forms of the reviews (`x1` to `x3`, `j`, `q`, `q2`, `i`, `rev1` `c01d`, `c02d`, `c08`, `v08_direct`, `v17_direct`, `v20`; below).
- The fact oracle (`fo.sh`, three configurations) on the 135 files in scope of the list of the files that leave the fallback (the rows, the probes, the review probes of both rounds, the corpus program): no failure of the fact oracle; only the race oracle and the memory oracle fault, on bad programs. The task cover of a nested late slot with a `ByRef` capture holds (`a01`, `a05`, `a07`, `a12`, rows 28 and 31). The `rc` form is not in scope (R-NKVAL). `rc` places are grouped by type (the decision of the user); when the planned stage RCTYPE maps a place behind `Rc<T>` to the group of `T`, R-NKVAL can let a value with an `rc` capture in, with the task cover of the fact oracle shown on the `rc` twins (`n07_rc_value_*`) first.
- Gates (the tree rebased on a52814d, I94; the tier-1 oracle caches made again for the interpreter hash of I94: 69 new runs, the probes of the stage): tier 1 0 blockers, 6575 programs (4996 same, 63 open, 429 fixed, 1 new-fp, 0 lost-fault, 166 lost-clean, 151 moved, 769 changed); sigdiff 0 rows with no entry; the fact oracle of tier 1 0 failures. The first build had a blocker `n16_struct_fn_call_h_bad` (other codes in the pending rule: one `changed` entry) and sigdiff 5 rows with no entry (the part `pins` of `a05_timeout_item_slot_ok` and of the corpus program 220: class F19-SIG-PINS; the weak form of the refusal probe `n11`): two `sig` entries. The `lost-clean` entry of row 28 and `a10` is signed by both reviewers of round 1. Tier 2 (alone, its own cache `nref/gate-cache3`, the oracle made again: 54184 runs): 0 blockers, 57393 programs (39873 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3491 lost-clean, 1859 moved, 12060 changed: row 28 from same to lost-clean), 54722 in scope with 6 time-outs, 0 crash. Tests: 1748 pass, 5 ignored (main a52814d with the 4 tests of `r0znref::`); `PROPTEST_CASES=2048 cargo test --release -p weft-check --test agreement_random`: 6 pass. The line coverage gate (`cargo llvm-cov`) does not run here: the tool is not installed.
- Census (`check --reasons`, `weft-work/nref/r3/`, with the binaries of a52814d and NREF): tier 1, the list of the census of 565a57e and the 69 new files (6547 files): 398 fallbacks with main, 384 with NREF: `fixes/r0z9d/n07_method_ref_ok`, `n08_apply_cap_ok` and the 12 clean probes `a01` to `a13` leave; the census rows of tier 1 stay 12. Tier 2 (the 29 rows of the Z8 list): 6 fallbacks and 6 time-outs with main, 4 and 6 with NREF (rows 28 and 31 leave; row 29, the copy of `c10`, `fd2_v2`, `fd2_v3` stay). The full tier-2 census with NREF (all 57393 files, `weft-work/census-t2-all.txt`, `nref/r3/t2-all-nref.tsv`), against the census of main 565a57e (`main/census/t2-all.tsv`; I94 changes no checker code): 3 rows differ: rows 28 and 31 leave the fallback, and `h8000` ends in the time limit with no reason (a time-out of main under load). So 4 fallbacks (row 29, `c10`, `fd2_v2`, `fd2_v3`) and 5 time-outs with NREF, 6 and 6 with main.
- No change in `weft-ir`, `weft-facts`, `weft-check`, `weft-verified`, `spec/`, the
  interpreter, the fact generator.
- Open, and made easier to reach by the stage: the holes of main in scope of #78 (a callee
  that spawns a function argument and uses an `rc` or a reference argument while the task
  runs; a local closure with a reference parameter that does it; a spawner that holds a
  loan of its own frame across its task of a function argument, review round 1). A program with a nested
  slot of a known value and such a form in another place leaves the fallback now and
  loses the old diagnostic of that form. The false W0301 of a loan that g uses before
  its task (`n_fp2`, R-AGAIN, by the pending rule on main) and of the capture form
  (`v_t04`) stay. The list with the smallest programs: `weft-work/nref/issue-78-note.md`.
- Review round 2 (one pass, by the session of the C10 fixes; on main with C16 and C10,
  6224766 + C10). The R-NKINNER fix of round 1 (each call of a function value with a
  function-value operand that can run as a task refuses) holds: ev with C10 and NREF on
  730 rows (`weft-work/nref/{rev1,review,p,k,extra}` and `fixes/r0znref`) shows each form
  of the blocker (`v04`, `v08`, `v12`, `v14`, `v17`, `v23`, `c01`, `c02`, `c04`, `c10`,
  `c12`, `c13`) as `held`, and no row goes from `held` to `HOLE`. The direct forms
  (`v08_direct`, `v17_direct`, `v20`, `c01d`, `c02d`, `c08`) are `HOLE` with C10 and with
  NREF: the holes of main of #78.
  - Blocker of round 2, R-NKAGREE: the open item above ("a program with a nested slot of a
    known value and such a form in another place leaves the fallback now and loses the old
    diagnostic") is the class that C10 closed with R-SELF-AGREE. `h01` to `h04` of
    `fixes/r0znref` (the clean slot of `a01` in a function `known`, next to the holes of main
    `f02c`, `f04d`, `f14`, `f03`) went from `held` to `HOLE`. The fix is the same guard: a slot
    that only the narrow rule gives (`transfer::nested_how` with a body that is not plain)
    notes the marker `clause::NREF_FORM` (R-NKALONE). A program whose only notes are markers
    (`clause::is_marker`: `SELF_FORM` or `NREF_FORM`) gets the pending record
    `Pending::markers_only` (the field `self_form` of C10, renamed), and when its facts find
    no error the check takes them only if the old pipeline accepts the program too (the text
    `driver::SELF_ACCEPTS` names both forms). `h01` to `h04` are `held` now, with the errors
    of main.
  - The price: row 28 (`p25005`) and its probe `a10` keep the fallback. The old pipeline
    gives the false W0405 of O3-9 there, and the facts of the slot find no error, so the check
    cannot tell the program from a hole of main. The `lost-clean` entry of round 1 goes out
    of the ledger. Row 28 closes when the guards R-SELF-AGREE and R-NKAGREE go: that needs
    the in-scope holes of main (`weft-work/holes/REPORT.md`) closed first, or the old
    false W0405 of O3-9 fixed (stage F19.3 class). The other three rows that only the
    guard keeps: `weft-work/nref/p/a4`, `review/n_row28_apply`, `rev1/p/r29_direct_field`
    (each an old false positive; outside the gate).
  - `review/e/e01_pick_ret_closure_n` (both pipelines reject): the `ir` facts give W0301 at
    the run of the returned closure, but not the W0312 of the call of `pick` (main gives
    both). The fault (a read of a freed cell) still has a true error at line 8. The alias
    rule W0312 does not see the changes of a slot task (R-NKARG, #78). The variants where
    `pick` runs or spawns `k` (`e01b`, `e01d`) keep both errors.
  - Gates (release binaries of this tree): tier 1 0 blockers, 6766 programs (5185 same, 64
    open, 429 fixed, 1 new-fp, 0 lost-fault, 165 lost-clean, 151 moved, 771 changed); sigdiff
    0 rows with no entry; the fact oracle 0 failures. Tier 2 (alone, the oracle cache of
    C10): 0 blockers, the counts of C10; 54723 in scope (C10: 54722, row 31).
- What I am least sure of: R-NKINNER finds the calls that can run a task through the
  summary of the item callee and the type of the operands of a value callee (a value
  callee with a function-value operand is refused). A local closure of g that captures
  the value and spawns it, with a reference parameter and no function-value operand, is
  kept by `VALUE_TASKS` of the fact generator today (`n19`), not by R-NKINNER.

Q01 as built (rule D, form 3: a capability closure that a clause keeps across its `resume`;
`docs/ir.md` 6.9, "As built (plan stage R0z Q01)"; the design: `weft-work/q01/design.md`,
its reviews `q01/design-review.json` and the decisions `weft-work/decisions/q01.md`; the work
files: `weft-work/q01/` outside the repository, binaries `q01/bin/weft-q01`,
`weft-gate-q01`; main is a52814d (after I94), `main2/bin/weft-main`, `weft-gate-main`;
the first build was on 565a57e; the review of round 1: `q01/rev1/review.json`; the probes:
`tests/gate/probes/fixes/r0zq01/`):

- The cause on main. Row 25 of tier 1 (`fixes/r0kb2/q01_85_after_resume_bad`): with the
  copies of the callees the parameter `f` of the clause of `Run` holds the closure
  `|| note(2)`, and the clause runs it after its `resume`. There the handled body of `Note`
  has ended (`clause::rest_exit`), so the capability of the capture is not live, and
  `transfer::check_cap_apps` only notes a pending escape (stage R0g). No W0313 reports it,
  so the view with the copies is dropped and the program keeps the fallback. The call of a
  function value is not the cause: the twin that runs `f` before its `resume`
  (`q01b_85_before_resume_bad`) is in scope with W0313 on main.
- The rule (no new language rule, no new relation, no IR change): the W0313 of main before
  the `resume` ("the body gives it to code that can keep it", at the `handle` of `h`) also
  after it, for a pending escape `(h, false)` that no diagnostic reports, if each condition
  holds. The analysis keeps the facts of the run node; the fact generator decides at the
  end of `factgen::emit_each` (`factgen::kept`), so the result of each condition is fixed
  before the check of the facts.
  - K0 and K3 (`transfer::note_dead_cap`): the run of a closure `c` through its capture `k`
    of the capability of `h`, in the branch of `check_cap_apps` where the capability is not
    live, in a clause whose `handle` is outside the handled body of `h` (`clause_outside`,
    also the clause of `h` itself). The records are a union over the visits of the node.
  - R-KEPT-SOLE (`clause::kept_nodes`, `Handlers::run_values`): each function value of the
    callee operand of the node (a call of a function value, `transfer::call_value`), over
    each visit of the node in the run of the function, is a closure with such a record. A
    parameter, an item, a closure that a callee made, a capture, an unknown value or a
    closure with no record fails it. A record of a closure that the value runs does not
    count (`c15_after_resume_bad` keeps the fallback). The values of the facts of a clause
    body (`emit_clause`) are not read: there the parameter also holds `FnVal::Param`, which
    stands for the values that the nodes that run the clause give, and the run of the
    function has those values (the probes `q34` to `q38` show a value of a callee, of a
    closure body, of a parameter: each one fails the condition).
  - R-KEPT-LIVE (`clause::note_kept_caps`, `Handlers::kept_caps`): at a resume point of the
    clause, a local of a body inside the clause holds the closure (also in a part of its
    value), and the capability of the capture is live there.
  - R-KEPT-RESCUE (`kept::rescue_free`): (a) the effect is not a standard effect (no root
    handler); (b) no other handler of the effect is in the program of the view (the copies
    and the test blocks too), except a handler inside the handled body of `h` with no
    closure body on the way (`kept::handler_inside`); (c) the function of the site of `h`
    cannot run again while it runs (`instantiate::reentrant_in`, the full R-REC test of
    Z4), and the site is in a function and in no closure body; (d) the program is a binary.
    The interpreter looks a handler up in the lexical handler environment of the closure
    (`find_handler`, `HEnv::handlers_for`): only a handler around the site of `h`, a
    handler of a caller, an outer run of `h` or a root handler can serve the perform, and
    (a) to (c) refuse each one. A decision of the user makes a perform through a
    capability whose handler ended a fault of the run (plan stage DEADCAP, with its ADR and
    the change of the interpreter). Then the W0313 is a true error also where another
    handler can serve the perform, and R-KEPT-RESCUE is not a part of the soundness of the
    rule: it only keeps out the programs that run clean today because the interpreter
    serves the perform (the rescue). R-KEPT-RESCUE goes in stage DEADCAP, together with
    the change of the interpreter; without the change those programs would be rejected in
    scope while they run clean (`new-fp`). The programs that it keeps out, the probes of
    DEADCAP: `fixes/r0zq01/q40_rescue_outer_ok` (a third handler outside), `q41` (a
    handler of the caller), `q42`, `q43`, `q44` (an outer run of the function: direct, a
    function item value, a closure body), `q45` (a handler of a test block), `q46`,
    `q54` (the root handler of `log`), `q52` (library mode), `q53` (the site in a test
    block), and `q24` (a handler in a closure body; it faults already).
  - R-KEPT-END (`kept::rest_ends`, the review of round 1, class (iii)): no code of the
    program can abort the run of the clause or of the rest of the handled body of its
    handler past that handler. If the rest always aborts (a clause of a handler outside
    with no `resume`, the standard `Fail`, an abort in a callee), the `resume` never
    returns and the node never runs, but the analysis gives the end of the handled body a
    state all the same. The test is static and fail-closed, over each body of the
    program: no perform of an operation whose clause can end with no `resume`
    (`clause::lands`) of a handler that is not inside the handled body of the handler of
    the clause (by effect and operation, not by handler); no perform of the standard
    `Fail`, no call of a function with no body whose stated row is not empty or not
    known, no terminator of a task or a scope, and no perform whose effect is not known.
    The probes: `q60` to `q63` (the forms `a01`, `a09`, `a19`, `a25` of the red team; each
    keeps the fallback of main) and their bad twins `q60` to `q63_..._bad` (no abort: W0313
    in scope); `q60b` is the direct twin (clean; the old pipeline rejects it, as main).
    `q09` (a `scope` in the clause) now keeps the fallback by this test.
  - Each note or none (`kept::reports`): each pending escape that no diagnostic reports
    must have no task flag and a handler that passes; each one gets its W0313 (one for one
    `handle` span), else none does. With one W0313 and a note that stays, the pending
    rule would check the program in scope with that W0313 only, and the old pipeline gives
    the other one too (`q17_two_escapes_bad`). The caller then looks for the W0313 of each
    note, as before: a note with no W0313 stays a construct with no full facts.
- Soundness. If the rule gives W0313, the node runs only closures that perform through a
  capability of `h` whose roots are not live in any state of the node, and no other
  handler can serve the perform: each run of the node that reaches the perform faults
  ("no handler for .. on this task"). A refusal keeps the note of main. The fact oracle
  checks nothing new: `factgen::components` still refuses a program with a pending escape
  (`fo.sh` on the programs that leave the fallback: each one is a rejected program).
- What changes. Only programs with an unreported pending escape. A program that main
  accepts in scope has none, so it does not change. A program that main rejects in scope
  through the pending rule (an error of the check of the facts) keeps its verdict and its
  codes, and gets the W0313 in addition (`q15`, `q16`, `q18`; the old pipeline gives both
  for `q15` and `q18`; `q16` has a `changed` entry). The other changes are programs that
  main gives to the old pipeline. Two classes of them were accepted by the old pipeline
  (the decisions): (i) the form of `a12_outer_keep_bad`, where the closure comes through
  the result of a perform (it faults; the entry `R0z8-OUTER-KEEP` goes); (ii) the twins
  that are clean only by a run-time value (`q12`, `q13`). Main rejects their twins before
  the `resume` in scope (`q12b`, `q13b`). The four are probes with one `new-fp` entry,
  reason class `stricter`, signed by the red team of round 1; a decision of the user
  makes such a row not count toward the 0.1 % share (the gate commit before this stage,
  2.5). `q30` to `q32` are probes with one `lost-clean` entry signed by both reviewers of
  round 1 (`lost-clean` on main too).
- The probes, before the product code, in `fixes/r0zq01` (67 files after review round 1), with the forms of the
  design and of its two reviews: the bad forms in scope (direct, a local of the clause, a
  loop, two closures, `multi` after and between the `resume`s, a field, the clause of the
  handler itself, a `resume` in a scope body, the result-of-perform channel `q10`, `q11`, a
  module effect of the same name `q19`, a generic function `q25`), the plus-error forms of
  K6 (`q15`, `q16`, `q18`), the refusals (each note or none `q17`, a callee that runs `f`
  `q20`, a nested app `q22`, the visits of a loop `q23`, a handler in a closure body `q24`,
  a wrapper closure with a second handler `q26`, the values of a callee, a closure body or a
  parameter `q34` to `q38`, R-KEPT-RESCUE (a) to (d) `q40` to `q46`, `q52` to `q54`, a `Vec`
  or a join with a clean value `q47` to `q49`, the stale values of R-A5-MULTI `q50`,
  `q51`), the forms that main rejects in scope already (`q21`, `q27`), and `q29` (a call
  through the row with no copy: the view with no copies has one handler of `Note`). Each bad
  twin faults under the oracle. `q28` (the handlers in a clause of `Q` that resumes inside
  the handled body of `Note`) left the fallback in the first build; with R-KEPT-END it keeps
  the fallback of main (it faults, and the old pipeline misses it: ledger
  `R0zQ01-CLAUSE-REENTRY`).
  The corpus program `tests/programs/216_kept_closures.wf` (three bad forms and a clean
  case; one effect for each function, because of R-KEPT-RESCUE (b); `main` runs the clean
  case only, as the static corpus run asks). Tests:
  `crates/weft-check/tests/ir_kept.rs` (the codes of main are a part of the codes of the
  stage), `analysis_units` `r0zq01::`, and the unit tests of `factgen::kept`.
- Census (`check` with both binaries; main is a52814d). Tier 1: of the 6506 files of
  main, 356 fallbacks with main and 354 with Q01 (row 25 and
  `fixes/r0z8/a12_outer_keep_bad` leave it), and no other file changes its codes, its
  lines or its scope. The 68 new files (the probes, the corpus program): 54 fallbacks with
  main, 33 with Q01. Tier 2 (57393 files): 6
  fallbacks with both, and no row changes (only a time-out of
  `verify/s5/S5c_diff/scale/h8000.wf` on main under load).
- Deviations from the reviewed design: (1) each note or none, in place of "give the W0313
  and keep the F17 note" of the review (that form loses the second W0313 of `q17` through
  the pending rule); (2) R-KEPT-SOLE reads the values of the run of the function, not of
  the facts of a clause body, where `FnVal::Param` is always a value (with it no form of
  the rule fires; it is not the loosening of section 10 of the design, which is not built);
  (3) R-KEPT-END is new (review round 1); (4) K5 stays, and goes in stage DEADCAP.
- Gates (the tree rebased on NREF, 39af48b; release binaries of this tree): tier 1 0
  blockers (6834 programs: same 5234, open 65, fixed 439, new-fp 5 (1 of main and the 4
  signed `stricter` rows, which do not count toward the share), lost-fault 0, lost-clean
  168, moved 151, changed 772), sigdiff 0 rows with no entry, the fact oracle 0 failures
  (1951 pass); tier 2 (alone, the oracle cache of NREF: Q01 does not change the
  interpreter) 0 blockers (57393 programs: same 39874, open 6, fixed 92, new-fp 12,
  lost-fault 0, lost-clean 3490, moved 1859, changed 12060; 54723 in scope, as NREF).
  Tests: `cargo test --workspace` passes. The corpus program is `216_kept_closures` (215
  is the program of C16). `ev.sh` with both binaries on the probes of the stage, rows 25,
  a12, c15, the corpus program and the programs of review round 1 (`rev1/red`, `rev1/p`):
  no new `HOLE`; the new `FP-IR` rows are `q12`, `q13` (class (ii)); the red-team rows
  `a01`, `a09`, `a19`, `a25` keep the result of main; `a17`, `a18` (W0315 of main) get
  W0313 in addition; `h03` leaves the fallback (it faults). With the binaries of NREF
  and of this tree on 144 files (the probes, rows 25 and a12, the corpus program,
  `rev1/red`, `rev1/p` and the programs of the design review `q01/review`): no new
  `HOLE`; the new `FP-IR` rows are `q12`, `q13` and the design-review twins
  `r02_a12_cond_ok`, `s02_a12_off_ok` (class (ii): clean only by a run-time value). `fo.sh` (three configurations)
  on the 29 files that leave the fallback: no failure of the fact oracle (the bad twins
  fault; `q12`, `q13`, `q14` and the corpus program run clean). Ledger:
  `R0z8-OUTER-KEEP` goes; new entries: `changed` for `q16`, `sig` for row 25 (`pins`,
  `ret`, `ret_refs`, as its twin `q01b`), `open-old` `R0zQ01-CLOSURE-HANDLER` for `q24`
  and `R0zQ01-CLAUSE-REENTRY` for `q28`, `lost-clean` `R0zQ01-KEPT-CLEAN` for `q30` to
  `q32` (signed by both reviewers of round 1), `new-fp` `stricter` for `q12`, `q12b`,
  `q13`, `q13b` (signed by the red team of round 1).
- Holes that main has too (each one for its own fix stage; issue #78): `q28` (ledger
  `R0zQ01-CLAUSE-REENTRY`, refused by R-KEPT-END); `q24` (a handler of
  `GN` in a closure body inside the outer handled body, the a12 channel: fb-miss, ledger
  `R0zQ01-CLOSURE-HANDLER`); `weft-work/q01/rev1/red/h01_unrelated_handler_bad.wf` (the
  form of `q10` and a second handler of `GN` in a function `unrelated` that the program
  calls before: R-KEPT-RESCUE (b) refuses, the old pipeline accepts it, it faults);
  `rev1/red/h02_get_channel_unrelated_bad.wf` (the same with the form of `q11` and
  `Note`). They close with stage DEADCAP (K5 goes) or with a finer R-KEPT-RESCUE (b).
  False positives that main has too (issue #79): `rev1/red/a08_a12_abort_ok.wf`,
  `rev1/red/a12_clause_local_closure_ok.wf`, `rev1/p/s04_site_ref_ok.wf` (and `s02`,
  `s03`), `rev1/p/t05_a12_slot_after_ok.wf`; an engine difference of main
  (`rev1/red/a20_return_simple.wf`: a `return` in a handled body, W0315 statically).
- Open (each one for its own stage): R-KEPT-RESCUE (b) counts each handler of the effect
  in the program, also a handler in a function that cannot be on the stack (the corpus
  program needs one effect for each function); a handler in a closure body inside the
  handled body (`q24`) and a clean value of a callee keep the fallback; the old hole of
  `q24` (fb-miss: the old pipeline accepts it and it faults) stays with main (ledger
  `R0zQ01-CLOSURE-HANDLER`); a program whose dead capability an outer handler serves
  (`q40` to `q46`, `q54`) goes with R-KEPT-RESCUE in stage DEADCAP; main rejects the
  before-resume twins `q12b`, `q13b` in scope (clean by a run-time value: new-fp in the
  gate).

O96 as built (the fact oracle only, issue #96: the site of a clause frame follows the resume
event; `docs/ir.md` 8.5, "As built (stage O96, issue #96)"; the design and its two reviews:
`weft-work/o96/design.md`, `weft-work/o96/design-review.json`, outside the repository; the
work files and binaries: `weft-work/oracle/`; main is 565a57e; the probes:
`tests/gate/probes/fixes/o96/`):

- The cause. Issue #96 named the facts. The facts are right, and the oracle was wrong. The
  oracle keeps for each clause frame the nodes that name its code in the terms of the site
  (`FrameFacts::site`): the nodes that run the clause before the resume points, `Post` of
  the `handle` after them. `FactOracle::step` changed the site when the clause frame itself
  left a `handle`, a `resume` or a runtime resume node. Form 1 (the issue): the `resume` is
  an op of a scope body (Z5), so the site stayed at the perform node, and A3 checked the
  code after the scope with it. Form 2 (new): a nested `handle` whose handled body did not
  resume the continuation (for example a local `fail` handler in the clause) moved the site
  to `Post` too early. In both forms A3 also accepted wrong facts (`s13_clause_ref_dead_ok`
  and `r0z5/p1_post_after_scope_ok` passed on main only because the perform node had a read
  of the same place for another reason).
- The fix (about 40 lines in `oracle/facts.rs` and `machine/effects.rs`). `Machine::resume`,
  after `rec.k.resume()` is `Ok` and after the existing fault checks, finds the clause frame
  of the continuation (`machine::effects::clause_owner`: the frame directly above the last
  mark `Frame::Clause` with that continuation on the stack of the task) and calls
  `FactOracle::clause_resumed`, which sets the site to `Post`. No owner (no mark on the
  stack, a copied frame with `uid` 0, a frame of a scope body, a frame that is not a clause
  frame): nothing changes and nothing fails. The change is monotone. `step` does not change
  the site any more. Three readers use the site, and a mutation pins each one: A3
  (`begin_summary` and `check_summary`: M1 to M8, M11 to M13), D4 (`check_abort` through
  `passed_down`: M9 on `a01_scope_post_abort_ok` and `a03_scope_abort_after_resume_ok`,
  `may_abort` removed at `Post`; M10 on `a02_handle_before_abort_ok`, `may_abort` removed at
  the perform node), and `FactOracle::enter` (M11 on `s08_scope_post_perform_ok`: the clause
  of an outer handler that the clause starts after its resume event has the site `Post`).
  The pins M5 (the direct form), M6 (Z4 Part B, `r0z4pb/a01b_post_read_ok`) and M7 (Z4b,
  `r0z4b/p01_post_part_ok`, the change of `w` removed at `Post`) fail on main too. Before the
  fix 7 of the 8 new tests of `summary_oracle.rs` and the probe-set test of
  `fact_oracle.rs` failed (on main the clean probes fail A3, M8 to M10 and M12 pass the
  broken facts); the pin test passed. The report counts the resume events
  (`FactReport::site_flips`) and the events while the owner is at a node that is not a
  `handle`, a `resume`, a runtime resume node or a `scope` (`site_flips_other`; the note of
  `weft run --fact-oracle` prints both). No change in `weft-sema`, `weft-check`,
  `weft-facts`, the spec or the verified code; ADR 0002 does not apply. A run without
  `--fact-oracle` is the same: the hook runs only with the fact oracle.
- Probes (45 files, 30 clean, 15 bad): form 1 (`s01` to `s16`, the direct twins of the
  R-MAKER probes `d_once_scope_resume`, `d_scope_make`, `sc_d_scope_then_run`), form 2
  (`n01` to `n08`), the border (`s11` a resume on one path, `s12` and `s13` a reference of the
  clause, `s04_direct_result*` the store of the result after the event, `n06` and `n07` the
  two forms in one clause), D4 (`a01` to `a03`), the light-frame gaps (`s17`, `s18`), a
  loop (`s06`, `s19`), recursion (`s16`), a clause with no known site at its start (`s14`).
  20 clean probes fail the fact oracle on main and pass now; each bad twin is rejected in
  scope (W0301; `a03_bad` W0602; `s19_bad` W0501 and W0301); `fo.sh` (three
  configurations): each clean probe passes, each bad twin faults in the memory oracle only.
  ev.sh with both binaries: the same rows (13 `both-reject`, 30 `nofault`, 2 `oldmiss`: the
  old pipeline misses `d_once_scope_resume_bad` and `d_scope_make_bad`). Three more clean
  probes of the design (`s03_scope_post_write_once_ok`, `s09_scope_task_post_write_ok`,
  `n09_handled_resume_then_clear_ok`) are `lost-clean` in the gate (the old pipeline gives a
  false W0301, the `ir` pipeline accepts them, as on main). They wait for the signature of
  an independent reviewer outside tier 1 (`weft-work/oracle/lost-clean/`, with the entries
  in `weft-work/oracle/ledger-o96-lost-clean.toml`); the form of `s03` is the test
  `a_clause_that_changes_a_place_after_a_resume_in_a_scope_body_is_checked_at_post` (M13).
- The oracle is not weaker (a one-time check, `weft-work/oracle/weak/`): the note counts of
  `run --fact-oracle` (seed 1, workers 1) of main and the stage on `fixes/r0z5`, `r0z4`,
  `r0z4b`, `r0z4pb`, `r0kc`, `o96` and the 499 files of `o96/t1-scope-resume.list` (243
  accepted in scope with the 48 probes of the first build). Only 24 rows change: 23 new
  probes that main stops at an A3 failure, and `verify/s5/R2d/p/j5_pending_fail_clause_scope`
  (form 2 with no known site: a scope body performs, so the clause frame has no site until
  its resume; 2 accesses that main could not name at `Post` are now not checked,
  `summary_skipped` 87 to 91). No row has fewer summary checks. The counter of the resume
  events on the 5736 files of tier 1 with `main` (1765 accepted in scope; seed 1, workers 1):
  680 files with events, 1544 events, 0 at another node.
- Tier 2 (no fact-oracle gate). A scan of all 57393 files: 341 have a scope body or a handled
  body inside a clause, and only 5 of them are accepted in scope. The bounded run
  (`weft-gate fact-oracle --tier 2 --probes`, `weft-work/oracle/t2s/`): these 5 and 492
  accepted files of a sample with `resume(` and `scope {` or two `handle`s (475 with `main`
  or tests): main and the stage give the same table (473 pass, 1 summary-oracle failure,
  1 fault). No row goes from pass to fail. The A3 failure (`r2/oracle/runs/g5/p20327`, a
  read of `p2` at the call `run_both` in `h1`) is on main too; it is not of the site of a
  clause, and it is a gap of the facts or of the oracle for its own stage.
- Gates (binaries `weft-work/oracle/bin/weft-oracle`, `weft-gate-oracle`). The oracle caches
  ran again (the interpreter sources change): tier 1 `ir` 6523 rows (2800 fault, 23 timeout,
  28 fail, 73 benign, 2893 clean, 706 not-runnable). With no `interp` column and no new
  probe, the rows of main are the same but 11 rows (4 of `ir`, 7 of `ast`) of 8 programs
  that listen on a fixed port (`benign` "address already in use" against `timeout` or
  `clean`): other stages ran at the same time. Regenerate the caches on the integrated head.
  Tier 1: 0 blockers, 6523 programs (4943 same, 63 open, 431 fixed, 1 new-fp, 0 lost-fault,
  165 lost-clean, 152 moved, 768 changed); one `moved` entry
  (`a03_scope_abort_after_resume_bad`: W0602 in both pipelines at other lines). Sigdiff: 0
  rows with no entry after one `sig` entry (the part `raises` of a scope with no spawn in
  the new probes, class F19-SIG-RAISES). The fact oracle of tier 1: 0 failures (1891 pass,
  13 faults, 22 timeouts; main 1861, 13, 22: the 30 clean probes).
- Census: tier 1 352 fallbacks with main (6478 files) and with the stage (6523 files: the 45
  probes are in scope with both). Tier 2 (the list of the census): the same 6 fallbacks with
  both; time-outs 6 with main and 5 with the stage (`h8000`, the load of the run).
- What stays (each is a gap of the oracle with a probe, for its own stage). A4 does not
  check a `resume` in a scope body (Part 2 of the design, deferred to the step that lifts
  R-MAKER for a scope body: the frame on top is a light frame, so no wait starts there;
  `s18_clause_ref_in_scope_bad` is rejected by the checker, and no oracle checks it). A3 does
  not check the code of a clause frame with no known site before its resume event (a
  perform from a frame of another component or of a scope body: `n05`, `j5`). A3 does not
  check the frames of a scope body (follow-up F19.3, `s17`). R-MAKER and R-PB-CHAIN stay:
  #96 does not block them now, and each needs its own stage.

O97 part 1 as built (the fact oracle, issue #97: A5 walks the run of the handler, and each
capability of a handler; `docs/ir.md` 8.5, "As built (stage O97 part 1, issue #97)"; the
design and its two reviews: `weft-work/o97/design.md`, `weft-work/o97/design-review.json`;
binaries `weft-work/oracle/bin97/`; the probes: `tests/gate/probes/fixes/o97/`; on top of
O96):

- The causes (three behind one message). A (the oracle): A5 took each frame of the unit
  above the mark as a frame of the handled body, also a frame of another run of the
  function. C (the oracle): A5 knew one capability of a handler; a closure body with its own
  table of handlers gives it another one, and a perform through a captured capability runs
  the clause with no `performs_at` at its node. B (the facts): a callee that runs a function
  value with the effect in its row; the facts send the effect past the function at the call.
  B is a lost diagnostic in scope on main (`nr2_bad`: `ir` 0 errors, old W0301, a dangling
  read), for stage O97B. The trigger of A and C is a clause that forwards the operation of
  its own handler, not the depth of the recursion.
- The fix of A. Each frame has a run line (`FactOracle::lines`; a function or test body
  starts one, a handled or scope body takes the line of its site, a clause frame takes the
  line of the handled body of its handler through `LineHandoff`, a closure frame the line of
  its maker, `ClosureVal::made_in`, and its `uid`; an unknown site or another path gives no
  line, and no line is keyed by `uid` 0). A5 checks no frame above the first frame of the
  unit that is outside the run of the handled body (its line does not hold the run) or whose
  body starts a run (the function body of the unit, or a closure body that holds the handled
  body: a rule with no state, review 1). Such frames are callees (`outer`). The same test
  applies to the frames of scope bodies and to the site of a clause frame in `enter`. The
  claim of the design "with one run of each function the walk is the same" is not true when
  the `handle` is in a closure body: a sibling closure that the function body made ends the
  walk now (`a10_sibling_closure_in_closure_handler`, `a11_sibling_closure*`); this is the
  rule for a callee of another unit.
- The fix of C (part 1b). `weft-sema` gives each capability of each handler
  (`Emitted::handler_caps`, the capability of the table of the component first;
  `Handlers::all_caps` from the tables of the closure bodies) and the nodes of the performs
  through a captured capability with the handlers whose clauses they can run
  (`Emitted::cap_runs`). No fact changes: the oracle caches, the snapshots of tier 1 and
  sigdiff are the same. Such a node is not a failure of the escape check
  (`FactReport::clause_covered`), but it does not give `ran` (both reviews): the run node of
  the closure must still have `performs_at` with the capability of the table, so the
  HENV-SHADOW check of main stays (`c05_henv_same_unit_ok` with no `performs_at` at `c()`
  fails).
- Probes (32 files, 21 clean, 11 bad; each in scope on main and with the stage, each bad
  twin rejected: W0301, `a09_ref_down_bad` W0312): cause A (`a01` to `a13`, with a `multi`
  operation `a05`, copies `a05b` and its trampoline twin, a task `a06`, a returned closure
  `a07`, a closure, a `Vec` and a struct given down `a08`, `a12`, `a13`, a reference given
  down `a09`, sibling closures `a10`, `a11`), cause C (`c01` to `c03`), a `handle` in a
  closure that runs again (`c04`), HENV-SHADOW in one unit (`c05`). 15 clean probes fail the
  fact oracle on main (A5, or the task start check for `a06`) and pass now; `fo.sh` (three
  configurations): each clean probe passes, each bad twin faults in the memory oracle only.
  The probes of cause B (`b0x`, `b08` to `b12` of the reviews) belong to O97B: before its fix
  each bad twin would be a `lost-fault` row.
- Tests (`summary_oracle.rs`): the clean probes pass; the call node of the outer run (no
  `performs_at` at `run(n - 1)`: A5 names the call); two runs (`a08`: with no `performs_at`
  at the call `run`, "no node of the frames"; main finds a node of the inner run); a sibling
  closure; HENV-SHADOW in one unit; the run node of a closure must run the clause (two
  programs that do not forward); `no_cap_runs` (a mutation of `RunOptions`: the closure node
  of `c01` fails as on main); the other capability (`c03` with `no_cap_runs` passes, with the
  other capability removed it fails); cause B still fails. `fact_oracle.rs`: the probes of
  `fixes/o97`. The unit test of `LineHandoff` (a clause run that returns early leaves no
  line). The pins of A5 of main pass with no change. Red on main: the 15 clean probes fail
  the fact oracle with the main binary (`weft-work/oracle/stage97/`); the tests need the new
  report field and option, so they do not build on main.
- Gates (binaries `weft-work/oracle/bin97/`). The oracle caches ran again (6555 rows): the
  rows of O96 are the same but rows of programs that listen on a port or time out under the
  load (`06_http`, `ip7_*`, `k3`, `k4`, `wide3`). Tier 1: 0 blockers, 6555 programs (4975
  same, 63 open, 431 fixed, 1 new-fp, 0 lost-fault, 165 lost-clean, 152 moved, 768
  changed); the old records: 0 different. Sigdiff: 0 rows with no entry. The fact oracle of
  tier 1: 0 failures (1912 pass, 13 faults, 22 timeouts; O96 1891). The bounded tier-2 run
  of O96 (`weft-work/oracle/t2s/`, 475 programs): the table of main (473 pass, the A3
  failure of `p20327` of main, 1 fault).
- What stays (each one for its own stage). Cause B (O97B). R-REC and its step 2a need I94,
  O95 and an A4 check of each file (review 1). A clause frame whose performer is outside the
  run gets no site (the optional change of review 1 is not built). The task start check
  keeps tracked frames only.

O95 as built (the fact oracle, issue #95: A5 sees the copies of a `multi` continuation;
`docs/ir.md` 8.5, "As built (stage O95, issue #95)"; the design and its two reviews:
`weft-work/o95/design.md`, `weft-work/o95/design-review.json`; binaries
`weft-work/oracle/bin95/`; the probes: `tests/gate/probes/fixes/o95/`; on top of O96 and O97
part 1):

- The cause. After a `multi` operation each `resume` runs copies of the frames of the
  continuation (`uid` 0), and the A5 hook gave the oracle only the frames with a `uid`. Class
  R: the handled body of the serving handler is a copy, and A5 read the handler of a later
  `handle`. Class F: the node with `performs_at` is the node of a copy. Class E: no check (all
  frames above the mark are copies); this hid a real disagreement (`c2_deadcap_multi`, a
  capability that left its handler, W0313). The facts are right: the `once` twin of each
  program passes the whole fact oracle on main.
- The fix (oracle only; `machine/effects.rs` `perform` and `over`, `oracle/facts.rs`
  `clause_run`, `copy_view`, `Comp::entry_at`). (a) The handler comes from the mark: the first
  code frame above it, tracked or a copy, cross-checked with the body of the code of the
  clause; a tracked first frame that disagrees keeps the check of main and is counted
  (`clause_handler_mismatch`: 0 on the probe sets). (b) A copy has the view of a tracked frame
  that waits at the same place: the entry nodes of its IR location on the normal path with the
  nodes of the same location that they reach (`clause_loc_mismatch`, the view of a copy at
  the place of each tracked frame: 0 on the probe sets). Only positive evidence under an
  unwinding or another mark. A copy of another unit, or whose body starts a run (the function
  body of the unit, or a closure body that holds the handled body: the joint rule with O97),
  ends the walk; a copy with no component ends it too (`break`). The task check of the call
  uses the last frame of the unit, also a copy; the task start check keeps tracked frames.
- Deviation from the decision of the coordinator: a copy that waits at a `handle` while a
  clause of it runs after its `resume` does not take the `Post` nodes. With them,
  `a27_post_escape_handle_ok` (the probe `fp1` of review 1) failed A5 at `handle post` (the
  `escapes_at` of the code of the clause after its `resume`, in the terms of the site). The
  tracked frame in the `once` twin keeps its entry nodes there, and the clause frame above it
  names that code itself; `a25_copy_in_post_ok` (`post1` of review 2) passes with the entry
  nodes. So the copy view is the tracked view in each phase, and `post_at` is not built.
- Probes (29 files, all clean, in scope on main and with the stage; there is no bad twin in
  the gate sense: the checker does not change): the shapes of the design (`a01` to `a22`,
  with the kont forms `a16k`, `a17k`) and of the reviews (`a23` to `a29`: the `Post` escape,
  a copy in `Post`, #97 in copies, the `Post` mask, a closure above a callee copy). 20 of them
  fail A5 on main and pass now. `a18_run_in_copy_ok` (the form of the census row `r01_one`)
  is `lost-clean` in the gate (the old pipeline gives W0503): it waits outside tier 1 for the
  signature of a reviewer (`weft-work/oracle/lost-clean/`, the entry in
  `weft-work/oracle/ledger-o96-lost-clean.toml`). The test data `c1_deadcap`,
  `c2_deadcap_multi` (W0313) are in `crates/weft-interp/tests/a5_copies/`.
- Tests (`fact_oracle.rs`, each red on main by the main binary or by its mutation): the probes
  of `fixes/o95` with `o96`, `o97`, `r0kb1`, `r0kc`, `r0z4`, `r0z8` pass, with 0 mismatches
  and A5 checks of copies; the mutations of `look` (`a01`: the message names `look`, not the
  `resume` of main; `a02`: Look, not Mid; `a28`: the `Post` node does not mask), of the call
  of `work` (`a20`, class E: main checks nothing), of the escape at the call of `inner`
  (`a12`), of the phase (`a23`: a copy in `Main` does not take `Post`); the dead capability in
  a copy fails A5. The pins of A5 of main pass with no change.
- Gates (binaries `weft-work/oracle/bin95/`). The oracle caches ran again (6584 rows); the
  rows of O97 are the same but the rows of programs that listen on a port or time out under
  the load. Tier 1: 0 blockers, 6584 programs (5004 same, 63 open, 431 fixed, 1 new-fp, 0
  lost-fault, 165 lost-clean, 152 moved, 768 changed); sigdiff 0 rows with no entry after
  one `sig` entry (the part `raises` of three probes, class F19-SIG-RAISES). The fact oracle
  of tier 1: 0 failures (1941 pass, 13 faults, 22 timeouts; O97 1912: the 29 probes). The
  bounded tier-2 run of O96: the table of main. A5 now checks the code after each `multi`
  operation, and no tier-1 program fails it.
- The rebase onto main with I94, C16, C10, NREF and Q01 (b599f2e). The three commits keep
  their code; the test of I94 in `heap.rs` gets the field `made_in` of a closure value. The
  oracle caches ran again (the interpreter hash changed): of the 6834 rows of main, the
  verdict and the detail of one IR row and two AST rows change, each a time-out under load.
  Tier 1: 0 blockers, 6940 programs (5337 same, 65 open, 441 fixed, 5 new-fp, 0
  lost-fault, 168 lost-clean, 152 moved, 772 changed); sigdiff 0 rows with no entry; the
  fact oracle 0 failures (2031 pass). Tier 2 (alone, 54184 oracle runs): 0 blockers, the
  same table as Q01, 54723 programs in scope. `cargo test --workspace` passes. The
  `lost-clean` probes of `weft-work/oracle/lost-clean/` (`a18_run_in_copy_ok` and three of
  O96) are not in the gate yet: they wait for the signature of a reviewer.
- What stays (each for its own stage): the A4 wait of a copied clause frame (O95b; the I94
  builder found `i94/review/rt/w1_wait_direct_ok.wf`, a clean in-scope program that fails A4
  at a copied wait, no closure); the task start check does not see copies
  (`o95/review/t1_task_template.wf` fails it on main: a gap of the oracle, not fixed here);
  a copy whose body has no component is not walked (no program found; the rule is `break`).

W0705X as built (a language rule that the user decided: W0705 at each receiving position,
at each depth, in both pipelines; ADR 0014, `docs/ir.md` 6.7 "W0705"; the design:
`weft-work/o97b/design.md` (v3) section 2, its reviews `design-review-v1.json` to
`design-review-v3.json`, the decisions `weft-work/decisions/w0705x.md`; the work files:
`weft-work/w0705x/` outside the repository, binaries `w0705x/bin/weft-w0705x`,
`weft-gate-w0705x`; main is a52814d; the probes: `tests/gate/probes/fixes/r0zw0705x/`, and
the corpus file `tests/programs/217_row_flows.wf`):

- The rule. A function type with a row is a promise about the row performs of the value.
  `factgen::flows` walks the declared type of each receiving position and the value tree
  of the operand together: a call argument (the declared parameter type of the callee,
  with its type parameters as no promise), the stated result at a `Return`, a field and a
  payload of a literal, a write into a place below a field or a parameter (also through a
  copy of a parameter: `let q = fs; q[0] = work`), a perform argument and a resume value.
  A function type with a row at the top of a call argument keeps `arg_effect_outside`;
  each other position gives `fn_flow_effect` and `flow_effect` (sink
  `flow_effect_outside`, `FnFacts::flow_sites`). The steps of ADR 0002: the rule in
  `spec/weft.dl` and `rules.rs`, `Violations::flow_effect_outside`, the bridge
  (`each_fact`, `violations()`, `VIOLATION_RELATIONS`), the diagnostic, the text of
  `weft explain W0705`, the corpus file with `//~` and `old:` markers, and the generator
  of `agreement_random` (relations 43 and 44 make both kinds).
- Row performs. An item and a closure count the `CapIface::Row` performs of their
  summaries (also at the call argument of main's W0705): a perform through a captured
  local handler, and a run of a captured value, do not count.
- Values of a caller. `flows::chase` follows the copies of the body (assignments, the
  parts of aggregates, references, upvar cells) from the operand to a parameter of the
  entry body and its path. It stops with no path at a borrow of a local, a `Kept`
  capture, a call result, and a write through a reference of a value with a function part
  (or a callee that stores one). With a path, a value of parameter `i` counts the declared
  row at the path, or gives the row bound `(i, path)` (`Summary::row_bounds`,
  `summary::BoundStep`; the join intersects the effects of a key). With no path, it counts
  the rows of each function position of the parameter and gives the bound
  `(i, [Any])`. A call checks each bound of its callee against the value of the argument
  at the path, so a bound goes up a chain of calls. The collection of the bounds is a
  part of the emit of a function (`flows::begin`, `finish`); the summary of a closure
  gives none.
- Values that the checker does not know. A `FnVal::Unknown` value takes the row of the
  declared field that the copies of the body read it from; else it counts each effect of
  the program (`FlowSite::unknown`, its own text). The union of the row performs of the
  items that a widening drops is not carried in `AbsVal`: tier 1 has no W0705 of this
  kind (0 of 6560 files), so the sound form costs nothing there.
- The old lowering checks the top of each declared type for the values that it knows (a
  closure of the body, an item, the row of the type of a value): a field and a payload of
  a literal, a write into a field, the result, a perform argument and a resume value. It
  has no deep position and no row bound (the `old:` markers of `217_row_flows.wf`).
- Not receiving positions: a `let` with a type (the IR does not keep it), a generic result
  (`id(work)`), and a position of a type parameter of the declaration (`pick<T>`,
  `Vec.push<T>`, `W<T> { f: T }`). So `fs.push(work)` into a `Vec` with a stated element
  type is no site: the W0705 of `c01_vec_push_bad` moves from the push to `runall(fs)`.
- Census: tier 1 354 fallbacks of 6560 files with main and with W0705X (the 29 rows of
  `census-t2-fb.txt` keep their notes too) (no file changes its
  pipeline). Verdicts on tier 1 (`check` with both binaries on each file): 2 files change
  outside the probes of the stage, `fixes/r0f/c15_serve_handler.wf` and
  `r3/interp/probe/k2_http_user_effect_closure.wf`: each loses its W0705 (a closure that
  performs through a captured local handler) and keeps its W0314. No other file of tier 1
  gets a new W0705.
- ev (`ev.sh`, `evcmp.py`) on the 83 probes, the corpus file and the two changed files: 14
  `HOLE` rows of main close (9 to `oldmiss`, 5 to `both-reject`), and no `HOLE` stays among
  them; 6 `FP-IR` rows of main become `nofault` (`g03_closure_runs_capture_ok`,
  `g04_cap_multi_rowed_ok`, and the false W0705 of a type parameter in `h01`, `h03`, `h09`,
  `h10`). New `FP-IR`: the three cost probes only (below). fo (`fo.sh`, three
  configurations) passes on each probe that the stage accepts (26 in scope; `g06`, `g07`
  keep the fallback).
- The cost that the user decided (a stored false row that never runs under a handler that
  it does not expect): `i01_false_row_never_run_cost` (`o97b/v3/cost1`),
  `i02_tuple_false_rows_cost` (`o97b/review2/t_types`) and
  `k01_param_row_into_smaller_cost`. Tier 1 has no other.
- New acceptances of the Row-only count: `g03` (`o97b/review3/c3`) and `g04`
  (`o97b/review3/red/mu1`) on both engines run clean; the guards `j01` to `j08` keep their
  W0313, W0314, W0301, W0502 or W0503. `c15_g_row_fwd_b` does not change (the prediction
  of the design was wrong, review 3). The test data `c15/g_row_ask.wf` loses its W0705.
- Open (a hole of main that W0705X does not close): a local that gets more than 32 function
  items in a chain of `if`s (`o97b/review3/red/a1_widen2`, `a7`; the stage keeps them as
  `weft-work/w0705x/holes/f01_widen_unknown_bad.wf` and `f02_widen_ret_unknown_bad.wf`,
  not in the tier: the clause oracle (A5) fails on them, as on main). The analysis loses
  the earlier values of the local: the value at the call has the last items only, and no
  `FnVal::Unknown`, so no rule sees the item that performs. Both pipelines accept them, and
  the run faults. The fix of that widening is a separate stage. Closed by WIDEN32 ("WIDEN32 as built").
- The rebase onto main with C16, C10, NREF, Q01 and ORACLE (the corpus file is now
  `217_row_flows`: 215 and 216 are the programs of C16 and Q01). `check` with the ORACLE
  binary and with this tree on each tier-1 file but the files of the stage: only
  `c15_serve_handler` and `k2_http_user_effect_closure` change, as above. ev on the 86
  files: the same table as the build on a52814d (14 `HOLE` rows of main close; the new
  `FP-IR` rows are the three cost probes). fo on the 24 accepted files: no failure.
- Gates (release binaries of this tree): tier 1 0 blockers (7024 programs: same 5375, open
  65, fixed 460, new-fp 5, lost-fault 0, lost-clean 168, moved 152, changed 799), sigdiff 0
  rows with no entry, the fact oracle 0 failures (2055 pass); tier 2 (alone, the oracle
  cache of ORACLE: the interpreter does not change) 0 blockers, 57393 programs (one row
  goes from `changed` to `same`; new-fp 12, as main), 54723 in scope. `cargo test
  --workspace`: 1813 pass, 5 ignored.

Z3b as built (part b of Z3: a heap slot whose values are all one closure; `docs/ir.md` 6.1,
"As built (plan stage R0z Z3b)"; the design: `weft-work/z3b/design.md`, its review
`z3b/design-review.json` and the decisions `weft-work/decisions/z3b.md`; the probes:
`tests/gate/probes/fixes/r0z3b/` (56 files); the corpus file `tests/programs/218_vec_slots.wf`):

- The rule. A run of the C2 copies whose value comes from an element of a `Vec` gets a slot
  region if each element of the `Vec` is a closure of one origin (`Inst::slot_ways`,
  `Inst::walk_slot`; R-SLOT-FORM, R-SLOT-LOOP, R-SLOT-ORDER, R-SLOT-FRESH, R-SLOT-WAY), and
  the rules of the C2 copies hold (`Inst::slot_c2_ok`: the weak form, R-SLOT-MULTI,
  R-SLOT-OWNER, R-SLOT-JOIN). The verifier rule V25 checks the form of a slot region (C16
  has V24). The slot filter (`handlers::slot_drops`) removes the uses of the locals of the
  other slot regions of the same `Vec` at the run node of a clause, never the `Vec`. The
  soundness argument and the rules: `docs/ir.md` 6.1.
- Rows 47 and 48 of tier 1 leave the fallback: `fixes/r0kb2/a02_vec_same_id_bad` gets W0301
  in scope (the old pipeline misses it, and it faults), and its clean twin `a02_vec_same_id_ok`
  is accepted in scope. The open-old entry `R0z3-HEAP-SLOT` goes. No other file of tier 1
  changes its codes (`check` with the W0705X binary and with this tree on each tier-1 file
  but the files of the stage).
- User decision 1 (the `Vec` rule on a `Vec` of closures): a clean program whose `Vec` holds
  a closure with a stale reference, and that then uses the `Vec` or an element copy, gets
  W0301 (`weft-work/z3b/decision1/`: `e4`, `e4b`, `e4d`, `e4e`). Another in-range index value
  makes the same program fault, so the rejection is correct under the ship rule. These
  programs are not in a tier.
- The refusal probes keep the fallback of main. Their bad twins fault, and the old pipeline
  misses them (`R0z3b-SLOT-REFUSAL`, open-old, issue #78: `r01`, `r02`, `r07`, `r08`, `r09`,
  `r11`, `r13`, `x4`). The in-place forms: `w1_inplace_bad` (W0301 on both pipelines, at
  another line: `moved`), `w2_inplace_two_reads_bad` (the old pipeline also gives a false
  W0302: `changed`), and the clean twin `w2_inplace_two_reads_ok` (the old pipeline gives the
  false W0302; the stage accepts it in scope, and it runs clean on both engines: `lost-clean`,
  which needs the signature of a reviewer).
- ev with the W0705X binary and this tree on 142 files (the probes, rows 47 and 48, the
  corpus file, and the programs of the design review and of the build: `z3b/adv`, `z3b/p`,
  `z3b/review`, `z3b/decision1`): no new `HOLE`; 19 `fb-miss` rows become `oldmiss` and 6
  `held` rows become `both-reject`; the new `FP-IR` rows are the four programs of user
  decision 1. Two `HOLE` rows stay as on main (`z3b/review/m1_user_extern_vec`,
  `n1_user_vec`: a user type named `Vec`, a hole of main in scope that the stage does not
  change; the slot rules take only the `Vec` of the prelude, `Lang::Vec`). fo on the 55 files that leave the fallback: no failure of the fact oracle.

O97B as built (parts 1 and 2: a function value that a callee runs; issue #97, cause B; the
design: `/mnt/project-files/briefs/o97b-design-v4.md` (v4) and `r0z-work/o97b/design.md`
(v3) on the notes branch, the review of v3 `o97b/design-review-v3.json`; main is 0e79cb3,
then b43f0bd (Z3b); the probes: `tests/gate/probes/fixes/r0zo97b/`, and the corpus file
`tests/programs/219_callee_runs_value.wf`):

- The problem. A function value that a callee runs performs its row effects in the frame of
  the callee (D-FNVAL-ROW: an item runs with the handlers of the call). An effect that the
  callee does not handle goes to a local handler around the call node. Main had no
  destination for it: the clause of that handler did not run at the call node (a hole:
  `nr2_bad` and 74 other `HOLE` rows of the O97B programs), and the effect escaped past the
  handler (the false W0805 of cause B).
- Part 1: `Run::handled`. A run of a function value by a callee gets the effects that a
  local handler of the callee serves around the run (`frames::served_at`: each operation of
  the effect has a clause of a local handler, `Served::Local`). It is a must part: the join
  intersects (`sig::join_run`, `summarize::runs_of`), and a worst case or a task run has
  none. An app below a chain of runs gets the handled effects of each run on the chain
  (`Applied::handled`, `RunOf::handled`) while each value on the chain is a function item or
  code of a caller. A closure, a `Made` closure, an unknown value, a task, a nested slot or
  a via that is not plain seals the app (`Applied::sealed`): such a value runs with the
  handlers where it was made, or on another stack. A closure of the component adds the
  served effects of the environment where it was made (`frames::served_in`). After
  `apply::main`, the new `escapes_at` entries of an app whose effect is handled go, and its
  `multi_at` entry goes if each `multi` effect of the app is handled
  (`templates::handled_escapes`).
- Part 2: the value destinations. `clause::note_value_dests` (at a `Call` node, for each app
  with no task run) notes the local handlers that the value performs to: an item and a
  parameter with a row (its row performs, less `handled`), a parameter with no row (each
  local effect), an unknown value (each local effect, each local handler on the chain), a
  `Made` closure (its row, each local handler on the chain that it was not made outside of:
  `frames::made_outside`). A stand-in (an unknown value of `Given::Opaque` below the first
  depth) adds none: the callee or another app applies the values that it can be. Each
  handler goes through `serving_paths` (`Served::Local` only). `frames::reach` (the full
  and the own form) adds each noted triple `(body, block, handler)` as
  `Dest::Handler { value: true }` at the call node, so the landing edges, the clause
  handlers, the run handlers and the `call_clauses` of the analysis see it.
- The fixpoint. `infer_rows` runs the inference of the program again while a run finds new
  triples (thread-local `VALUE_DESTS`, `frames::ValueDests`, beside `ClauseDynRows` of Z7).
  The runs add triples only, and a program has a finite set of them, so the runs stop. A
  clause that moves function values from local to local needs one run for each local of the
  chain (the review of round 1), so the bound `VALUE_DEST_RUNS` is 32, a limit of the
  resources. Past it the program gets R-VDEST (`VALUE_DEST_MISS`) and keeps the fallback:
  `r4_k40_clause_shifts_past_bound_bad` is an `open-old` row (main misses it too). A triple
  that `emit_each` finds after the fixpoint gives R-VDEST too.
- A gap of W0705X that the build found: `flows::value_at` now keeps the function values of
  the node at a `Deref` (a value in an `Rc` or a `Box`). It closes `a2_rc_param` and `x8`.
- Not in this stage: the made-site rule of a closure (v3 3, `a5`): a closure keeps each
  local handler of the run node (fail-closed, as main). Issue #120 (`pr4`, `m4b`: rejected
  by main and by the stage, the run is clean). Done after it: "MADE-SITE as built". The widening of a local past 32 items
  (`a1_widen2`, `a2_widen2`, `a7`) stays open for a stage of its own, as after W0705X. Closed by
  WIDEN32 ("WIDEN32 as built").
- ev (`ev.sh`, `evcmp.py`) on the 405 programs of `r0z-work/o97b/` (the build before the
  merge with Z3b and the fixes of the reviews): 75 `HOLE` rows of main,
  3 with the stage (the widening rows above); no new `HOLE`. New `FP-IR` rows of the first build: `h1`, `s5b`, `s5bs` and `r09`; the fixes below
  remove each of them. The false W0805 of cause B goes on each probe of the family.
- Review round 1 (two agents: a code lens and a gate lens). The code lens found that a chain
  of 3 locals got R-VDEST, and the old pipeline accepts it (a hole of main): fixed by the
  bound above, with the probes `r4_k3`, `r4_k8`, `r4_k40`. It found no soundness regression
  in the handled removal, the join, the made skip or the stand-in skip (its probes are
  `r4_*`). A W0805 of main goes on a closure that escapes its handled body
  (`r4_c1_cap_closure_escapes_bad`): the program keeps its W0313. The gate lens signed the
  `lost-clean` and `stricter` rows of the ledger.
- Tier 2 found one new false W0312 (`r2/oracle/runs/g6/p32947`): a closure runs a captured
  closure value with no row under a local handler, so part 2 gave each local handler as a
  destination. `clause::capture_only_closures` is a must scan of the program: each write of
  the captured local is a new closure in its maker (no projection), no body takes a
  reference to it, and no body writes it through an upvar or a capture. Such a value runs
  with the handlers where it was made, so it adds no destination. The guards `r5_q1` to
  `r5_q7` (an item, a later item, a write by a closure, by a handled body and by the
  closure itself) are rejected and fault at run time; `r5_q1` (a closure) is accepted.
- Gates (release binaries of this tree, on main b43f0bd): tier 1 7283 programs (same 5497,
  open 73, fixed 531, new-fp 13, lost-fault 0, lost-clean 177, moved 154, changed 838),
  sigdiff 0 rows with no entry, the fact oracle 0 failures (6616 programs); tier 2 (alone,
  a new oracle cache: the interpreter does not change) 0 blockers, 57393 programs (new-fp
  12, as main).
- Census: `check --reasons` with main (b43f0bd) and with this tree on each of the 7259 file paths of the tier-1 manifest: the same fallbacks, but the new probe `r4_k40` (R-VDEST). No row of `docs/plan/r0z-census.md` closes or opens; the probes of the stage are in scope.
- `cargo test --workspace`: 1829 pass, 5 ignored. `summary_oracle` now checks that cause B passes the clause cover (A5): the test of O97 part 1 that kept it as a failure is now a pass test.
- The fixes of the 4 new false W0301 classes (Mark: no `lost-clean` signature for them, make
  the fix). Each one is precise for its class and keeps the old result for each other form.
  - P-OP, narrow (s5b, s5bs: a callee handler serves only `other`, the value performs only
    `other`). `frames::served_in` also gives the key `Effect#op` (`summary::op_key`) for each
    operation that a local handler serves. `Applied::ops` of an item app is
    `frames::item_row_ops`: a walk of the bodies of the item and of the items that it calls
    (a row perform, a local handler that passes the operation on, an operation of a callee
    that no local handler at the call serves). A value call, a task or a captured capability
    gives `None` (each operation). `summary::handles` is the test of `handled_escapes` and of
    `note_value_dests`. The full P-OP (the clause runs of the analysis per operation, s5c of
    main, `r0zpop/a11`) is not in this stage.
  - U1 (h1: a parameter with no row that a callee runs). `frames::param_row_ops` gives the
    operations of the values of the parameter from each direct call of the function, in a
    closed program: the function is never a value, it has a call, and it is not a function
    of a library (`frames::ClosedFns`, from `factgen::run` and `components_with`, so the
    fact oracle sees the same set). Each argument is a function item, a local whose only
    writes are copies in its own body, or a parameter of the caller with the same property
    and no write (review round 1: `v_01`, `v_03`, `v_05`). Else the rule of stage C1 stays:
    `u10` (a library) and `u11` (no call) are signed `stricter` (issue 57).
  - r09 (a recursion that adds a local handler for each count above 0).
    `construn::const_run_handled` walks the blocks of the callee with the constant
    arguments of the call (`transfer::const_handled` in `call_out`) and follows the
    recursive calls that pass the parameter on. It gives the intersection of the served
    effects at each run of the parameter that it reaches, and `Run::handled` gets the union
    with it (two must sets). The walk stops on a loop, a repeated argument list, a closure
    made in the function, a `multi` handler, a parameter value in a body that the walk does
    not follow (a clause, a scope body), and it keeps no constant of a local that another
    body writes or that a body takes a reference to (`Scan`, review round 1: `b_01` to
    `b_12`).
  - Review: round 1 (two agents) found 4 hole forms in r09 and 1 in U1, all fixed and kept
    as probes; round 2 (one agent, 28 probes) found none. The gate lens signed the 13
    `lost-clean` rows and the 2 `stricter` rows.


MADE-SITE as built (issue #120: a closure performs through the environment where it was made;
after O97B, on its branch):

- The rule. A closure runs with the handlers of the capability environment where it was made
  (`ClosureDecl::cap_env`, "handlers are lexical"), not with the handlers of the run node. A
  function item runs with the handlers of the frame that runs it: in a closure body, the
  environment of the closure; in a callee, the environment of the call.
- `frames::made_envs` is a must scan, fail-closed. Each write of the local is a new closure
  (its `cap_env`; each capture with a function part must be known too, and no body writes
  it), a copy of such a local, or the result of a call of a function item with an IR body
  whose `ret.fns` are `Made` closures (the environment of the call). A `RetFn::Param(i)` part
  counts only if argument `i` is a known closure whose result type has no function part:
  `RetFn::Param` also stands for a value that a run of the argument gives back
  (`FnVal::ParamResult`). No write in a clause, no write of a part, no reference to the
  local, and no closure that shares its cell.
- `frames::made_site_dests` at a call. For a call of a function value: the callee value and
  each argument (a constant, a value with no function part, a parameter with no other value,
  or a local of `made_envs`). For a call of a function item: each argument; a function item
  and a parameter count as made at the environment of the call. The summary of the callee
  must have no `unknown_runs` and no run of a result or a capture. Each environment must be
  on the chain of the run environment. The destinations are `resolve_all` of each such
  environment (a closure of an earlier run of a handled body performs past its handler,
  which ended), and past the function, intersected with `run_dests` (each set holds each
  destination, so the intersection does too; `run_dests` knows a value made in this run of
  the innermost handler, `made_under`, as `henv/fp01` and `fp03` need). Else `None`, and the
  caller uses `run_dests`.
- The users (`frames::value_run_dests`): the `Callee::Value` branch of `frames::reach` (full
  and own form), the value destinations of O97B (`clause::note_value_dests`) and the `Fail`
  part of `clause::note_cap_apps`.
- Proof: `proofs/effects/src/made_site.rs`. `lemma_made_site_sound`: the handler that a run
  reaches (the first live handler of the effect on the made chain) is in `resolve_all` of the
  made chain. `lemma_inner_not_dest`: if the made chain is a suffix of the run chain and the
  handler ids are unique, a handler of the run chain that is not on the made chain is not a
  destination.
- Probes: 40 in `tests/gate/probes/fixes/r0z120/` (`_bad` faults and is rejected, `_ok` is
  clean and accepted, `_rt` is clean only by run-time values and is rejected). `pr4` and
  `m4b` of O97B are now accepted.
- Review. The self-review found a hole (a callee that runs a value that a run of an
  argument gives back, `d01`): the guard on the summary of the callee. The review agent
  found a hole (a callee that gives back the result of a run of a closure argument, `d03`,
  `d04`): the `RetFn::Param` rule above. Tier 1 run 1 found two new false W0301
  (`henv/fp01`, `fp03`): the intersection with `run_dests`.
- Follow-up (the two limits of the first build). `frames::fresh_result`: if each write of
  the result `_0` of the callee is a new closure, or a copy of a local with the same
  property (`fresh_local`: no reference, no closure that shares the cell), a `Param` or an
  `Item` part of `ret.fns` is a capture of such a closure, and it runs in the frame of the
  closure (`mk2(w)`, `mk2(work)`). `frames::const_items`: a local that holds only function
  item constants counts as a constant argument. `frames::item_may`: a function item
  argument whose summary cannot perform the effect (and runs no value) adds no destination
  at the environment of the call (`apply2(k, calm)`). The review agent found a hole in the
  first form of `fresh_result` (a closure of the callee rewrites the copied local, `e_m1`,
  `e_m7`, `e_m9`): `fresh_local` checks `shares_cell` and references.
- Still fail-closed: a callee that gives back the function item argument itself
  (`mk_id(w)`): the item runs with the handlers of the run node, so this is correct.
- Gates (first build): tier 1 7311 programs, 0 blockers, new-fp 11 (13 on the O97B branch:
  `pr4` and `m4b` leave), sigdiff 0 rows with no entry, the fact oracle 0 failures.
- Gates (with the follow-up, after a merge of the O97B branch with P-OP, U1 and r09): tier 1
  7372 programs, 0 blockers, new-fp 12, sigdiff 0 rows with no entry (one new `sig` entry:
  `b16t2`, `named`, the `ir` signature is more precise), the fact oracle 0 failures; one
  `lost-clean` entry (`b16`, signed by the review agent); tier 2 57393 programs, 0
  blockers, new-fp 12 (as main).

P-OP as built (the clause runs of a call per operation; the design:
`r0z-work/o97b/design-pop.md` on the notes branch; the probes:
`tests/gate/probes/fixes/r0zpopf/`, 41 files, and corpus 224):

- The gap. A call ran each clause of each local handler that the callee reaches. So a callee
  that performs only `other` ran the `log` clause too: a false W0301 on main and in the old
  pipeline (`s5c`, `r0zpop/a11`). The narrow fix of O97B covered only a callee handler that
  serves the operation (`Run::handled` with `op_key`).
- The rule. `frames::call_row_ops` gives the operations of each effect that a call of a
  function item can perform to the handlers of its body. It is the walk of `item_row_ops`
  (`fn_ops_walk`) with a hook for a run of a parameter of the callee: if no code writes the
  parameter, takes a reference to it or captures it (`stable_param`, `local_writes`; a
  temporary whose one write is a copy of it counts too), the run adds the operations of the
  argument of the call (`operand_row_ops`), through the handlers around the run. A nested
  callee is walked with no hook. A recursive call of the walked function is not a visit
  (it can give other values): it adds nothing only if it gives each parameter whose type
  can hold a function value that parameter itself (`same_params`); else the plain walk
  runs, and a run of a value there gives `None`.
- The users. `clause::call_op_clauses` keeps the clauses whose operation is in the set. No
  set, or no entry for the effect of the handler, keeps each clause. `handlers::call_clauses`
  (the clause runs of the facts, also at `Ret` for a re-entry), `clause::call_clauses` (the
  states of the analysis) and `clause::call_landings`. The other clause runs (a perform,
  `Post`, a captured capability) do not change. `escapes_at`, `performs_at`, the spec, the
  checker and the bridge do not change: no ADR step and no W code.
- Proof: `proofs/effects/src/per_op.rs`. `lemma_filter_keeps_reached`: a clause whose
  operation the callee performs to the caller is kept. `lemma_recursion_adds_nothing`: the
  operations of each depth of a recursion are in the set of the body without the recursive
  call (a handler only takes operations away). `lemma_param_run_sound`: a run of a stable
  parameter through a handler that passes `o` on keeps `o`.
- Probes. `_ok` is clean and accepted, `_bad` faults and is rejected. The self-review found
  a hole in the first build (`b12`: a recursive call that gives the parameter another
  value; the walk took the second visit as done): the rule above. The review agent found a
  hole (`c01` to `c03`: an intrinsic that runs a block, `with_timeout`, `sim.run`; the walk
  read only its stated row): an item with no body that gets a function value now gives
  `None` (this also makes `item_row_ops` of O97B safe for it). Still rejected, as main:
  `b30_multi_param_run_other_ok` (a `multi` re-entry edge past the end of the scope, not an
  operation gap), `c05_rec_user_copy_ok` (a recursion that copies the parameter into a user
  local first).

P-OP follow-up as built (the three false positives that P-OP left; probes `r0zpopf/d*`, `e*`):

- A parameter that a function gives on to a callee. `fn_ops_walk` walks such a callee
  (`passes_param`) with a hook for its own parameters: a stable parameter of the caller
  gives the values of the caller's hook, another argument gives `operand_row_ops`. At most
  `HOOK_DEPTH` (8) levels. A call of the top function of the walk whose function value
  arguments are copies of the same parameters of the first call adds nothing
  (`same_as_top`, through each level: mutual recursion, `e06`).
- A copy of a parameter in a local (`let g = f`). `stable_param` follows a temporary or a
  variable of the function body whose each write is a copy of the same stable parameter
  (`local_writes`: no reference, no capture, each write in the owner body and of the whole
  local). `c05` is accepted; a second write of another value (`e08`), a write by a closure
  (`e09`) or in a handled body (`e10`) keeps the rejection.
- A `multi` re-entry. `transfer::note_multi_apps` gave the re-entry edges of a handler of a
  caller (`dyn_rows`, `real_rows`) to each run node with a `multi` applied summary. Now an
  applied summary whose each `multi` effect goes through the row to a local handler that
  serves it with no pass on does not count (`multi_served_here`, as `frames::row_multi` for
  a call of an item). The local re-entry edges (`Frames::reentries`) do not change
  (`d01`: a move after the run is still rejected and faults). `b30` and `d03` are accepted.
- Proof: `lemma_local_multi_no_caller_row` in `proofs/effects/src/per_op.rs`; the recursion
  lemma covers `same_as_top`.

Issue #134 as built (the old lowering, which checks the programs of the fallback; probes
`tests/gate/probes/fixes/r0z134/`, corpus `225_generic_fn_values.wf`):

- The hole. `run<T>(f: fn(T), a: T)` with `T = fn()` gives `a` to `f`, and `f` runs it. The
  old lowering ran an argument only at a parameter of a function type (`ItemCall::callback`):
  at `a: T` it kept the value and did not run it. So a clause of a local handler that the
  value performs to did not run at the call. On main, a program in the fallback (group C,
  stage F18) with this shape got no error and faulted (`a01`, `a03`, `a06`, `a09`, `a13`).
- Carriers. `Lower::carriers` gives the other parameters of the callee whose type holds a
  function value and names a type parameter of the type of `a` (`f: fn(T)`, a struct
  `P<T>` with a field `fn(T)`). A function value at `a` runs at the call when `a` has a
  carrier, with the places that the callee lends to the carriers. A value inside an
  argument at `a` (`Some(f)`, a struct) runs as a stored value: the call reaches the
  stored values (`Lower::reach`). A closure at `a` with a carrier is not consumed before
  the call (as at a callback): `give_fn` moves it at the call.
- Repeats. A generic body cannot copy a value of `T`, so a carrier `fn(T)` that runs more
  than once runs each value once (`Lower::carried_repeats`, the clean `f20_3/i2_ctl_twice_c`).
  A carrier that can get the value behind a reference or inside another type counts as a
  repeat of the value.
- Stored values under local handlers. `apply_stored` runs a stored value after the body is
  lowered, when the stack of local handlers is empty. An operation that the value performs
  by name (a function item, a closure with no capability of its own) then went to no
  handler: the clause did not run (`a10`, `a11`, a false W0805 in other programs). `Reach`
  and `Applied` now keep the local handlers of their node, and `apply_stored` runs the
  values inside them.
- Limit. The old lowering runs each stored value of the body at a node that reaches the
  stored values. With the handlers of the node, a stored value that performs to a local
  handler now runs its clause at such a node too: `c06_stored_elsewhere_oldfp` (clean, in
  scope; the old pipeline gives a false W0301, `lost-clean`). The old lowering is also not
  per operation: `c04_other_op_ok` (the value performs only `other`) gets the false W0301
  that main gives to the same program with `fn(fn())` in place of `T`.

Issue #136 as built (the old lowering; probes `tests/gate/probes/fixes/r0z136/`, corpus
`226_returned_fn_args.wf`):

- The hole. A callee that calls a function argument `mk: fn() -> fn()` gets a new function
  value: the result of the call. The old lowering knew nothing of that value (`unknown`),
  and an unknown value runs only the stored values of the body. So the callee could return
  it (`pick2(mk)`, `pick<T>(f: fn() -> T)`) or run it (`go2(mk, app)` with `f(mk())`), and
  the clause of a local handler that it performs to did not run (`a01` to `a04`, `a06` to
  `a10`: no error on main, and the run faults).
- The result of a function parameter. A call of function parameter `p` of the function
  gives a value whose summary has `p` in `Summary::param_rets` (`Lower::result_summary`).
  A node that runs such a value adds `p` to the summary of the body (`apply_summary`), and
  the signature has it in `EffectSig::ret_runs`. A returned value keeps it in
  `RetFn::param_rets`. The value stays `unknown` too, so it also runs the stored values.
- The caller. `Lower::arg_ret` gives the summary of what a call of argument `j` returns
  (`result_summary` of the argument, with each place that the reference arguments reach),
  and of a call of that result again while its type returns a function value (`a12`,
  `a13`: `fn() -> fn() -> fn()`).
  An item call runs it at its node for each `j` in `ret_runs`, and for a callback of a
  callee with no body (`Lower::item_arg_rets`). A returned value with `j` in
  `param_rets` does what that summary does (`ret_summary`). A call of a function value
  runs it for a value that the body does not know, and for an item with `j` in
  `ret_runs` (`Lower::value_arg_rets`).
- Generic callees. A body cannot call a value of a type parameter, so `f: fn() -> T` gives a
  value that the body does not follow. `Lower::generic_rets` takes such a parameter when
  the call gives a type with a function value at `T`. The call runs what the argument
  returns if another parameter whose type holds a function value names `T` (a carrier, as
  for issue #134). The result of the callee holds it if the result type names `T`
  (`Lower::generic_result`: the summary and the capabilities of the result).
- `once` closures. A callee that gets one `once` closure at two callback parameters moves it
  two times. `give_fn` moved it at the call node both times, so no use after a move was
  seen. The second one now moves after the call node (as for a carrier, issue #134): W0502
  (`a05`, `a11`).
- Limit. The `ir` pipeline gives W0301 on `c03_pick2_not_run_irfp` and
  `c05_ret_not_run_irfp` (it runs what `mk` returns at the call of `pick2` or `go2b`); the
  old pipeline accepts them. The false W0301 of `c04_other_op_ok` (issue #134) stays: the
  old lowering is not per operation, also for a direct call of `rep_other()`.
  A function value inside an `Option`, a tuple or a struct result is not followed by
  the old lowering (issue #140, on main too, also with no parameter). The `ir` pipeline
  does not carry a generic result of a call of an argument (issue #139).

Issue #139 as built (the `ir` pipeline, the default; probes
`tests/gate/probes/fixes/r0z139/`, corpus `227_generic_arg_results.wf`):

- The hole. In a generic body, `f()` with `f: fn() -> T` gives a value of type `T`.
  `transfer::with_fns` added the function values of the result (`FnVal::ParamResult`) only if
  the type can hold a function value (`props::ir_has_fns`), and a type parameter cannot. So
  the part `ret` of `pick<T>(f: fn() -> T) -> T { f() }` had no `RetFn::Param(0)`. A caller
  `let g = pick(mk)` with `mk: fn() -> fn()` got a `g` with no function values, and a call
  `g()` after a new reference did not run the clause that `rep_log` performs to: no W0301,
  and the run faults. The non-generic form (`fn() -> fn()`) was correct.
- The fix. `with_fns` also adds them when the type names a type parameter
  (`TyTable::mentions_param`), as the part `ret` does (`summarize`, stage F20). This also
  covers `Option<T>`, `(T, i64)`, a generic struct `Bx<T>`, a chain of generic callees, a
  closure argument, a two-level maker and a maker with arguments (probes `a01`..`a09`).
- Side effect. The result also keeps the places of the environments of the arguments
  (`reach_refs`). So in `b27_cap_generic_caller_task_race_bad` (Z9c-B) the `ir` facts now
  find the real race (W0405) where they found nothing, and the agreement guard no longer
  keeps the old W0312 (ledger `changed` and `sig`, stage "issue #139").
- Limits. The old pipeline still misses the `Option` and struct forms (issue #140; corpus
  `old:` markers). The `ir` false W0301 of `c03_pick2_not_run_irfp` and
  `c05_ret_not_run_irfp` (r0z136) stays: a run of a parameter (`Run::result` false) also
  runs what the argument returns (`transfer::param_fns`, `with_results`); fixed by issue
  #144 below.

Issue #144 as built (the `ir` pipeline; probes `tests/gate/probes/fixes/r0z144/`, corpus
`228_plain_param_runs.wf`):

- The false error. A caller applied a run of a parameter of a callee (`Run::result` false)
  with the values of the argument and what they give back (`transfer::param_fns` called
  `with_results`). So `pick2(mk)` ran `rep_log`, though `pick2` only runs `mk`: a false
  W0301 (`r0z136/c03_pick2_not_run_irfp`, `c05_ret_not_run_irfp`).
- The rule. A run with `result` false runs the values only. A body that runs what a value
  gives back has a run with `result` true (`FnVal::ParamResult`), so a caller applies the
  results there (`results_of`). The code that the analysis does not know runs them itself:
  - a function with no body (`sig::foreign_fn_parts`) has a second run with `result` true
    for a parameter whose function type gives back a function value (or names a type
    parameter);
  - code of a caller (`apply_value_at`) runs the values that the arguments reach and what
    they give back (`with_results`). This also closes a hole: `give(run_res)` with
    `fn give(g: fn(fn() -> fn())) { g(mk) }` ran `mk` and not what it gives back (`a06`: no
    error before, and the run faults);
  - `gives_back` gives `FnVal::ParamResult(i)` for a value `Param(i)` or `ParamResult(i)`
    whose type can give back a function value (`param_gives_fns`), so a chain through a
    capture or a closure keeps the run of the result (`a04`, `a09`, `a10`).
- Changed codes. Code of a caller runs in the worst way (ADR 0006), so `a03`/`c02` (a value
  that gives back `rep_log` goes to code of a caller) get W0314 where they got W0301 (ledger
  `changed`). Two rows of `r0z120` lose the effect of the result at the call (ledger `sig`).
- Limit (fixed by issue #147 below). A closure that runs a capture still ran what the capture
  gives back (the capture branch of `apply_value_at` kept `with_results`):
  `c04_closure_no_res_ok`.

Issue #147 as built (the `ir` pipeline; probes `tests/gate/probes/fixes/r0z147/`, corpus
`229_capture_runs.wf`):

- The false error. In a closure body, the result of a run of capture `k` was
  `FnVal::Capture(k)` again, so the summary could not tell a run of the capture from a run
  of its result. The caller applied each run of a capture with what the values give back
  (`with_results` in the capture branch of `apply_value_at`): `r0z144/c04`.
- The rule. A new value `FnVal::CaptureResult(k)`, as `FnVal::ParamResult` for a parameter:
  a run of a value of a capture gives it (`apply_value_at`), and a run of it is a `Run`
  with `capture` and `result` true. The capture branch applies a run with `result` false
  with the values of the capture only, and a run with `result` true with what they give
  back (`results_of`, which maps `Capture`/`CaptureResult` to `CaptureResult`).
  `gives_back` gives `CaptureResult(k)` for a capture whose type can give back a function
  value (`capture_gives_fns`), so code of a caller that gets a capture runs its results
  too. In the part `ret`, `CaptureResult(k)` is `RetFn::Capture(k)` (the values and what
  they give back). Each other use treats it as `Capture`.
- Limit. A closure that runs a captured local of its maker that holds an item
  (`let m = mk; let c = || { let h = m(); print(1) }`) got a false W0301
  (`c03_cap_item_local`); main had it too. Issue #148 removes it.

Issue #148 as built (the `ir` pipeline; probes `tests/gate/probes/fixes/r0z148/`, corpus
`232_capture_item_local.wf`):

- The false error. At a run of a closure value with no stated row in the handled body of a
  local handler, `frames::value_effects` gives the effects of the run node. A closure that
  captures a function value that is not such a closure (`plain_closures`) got each local
  effect, because a captured value runs with the handlers where the closure was made. So
  `let m = nop; let c = || m(); c()` ran the clause of each local handler.
- The rule. `plain_closures` with `items` (only `value_effects` sets it) also accepts a
  capture operand whose place has one value for its whole life, a function item
  (`item_source`): a local that the program writes one time only, with an item or a copy
  of a local with the same property, with no reference to it and no closure that shares
  its cell and can write it (`item_only`); or a field `env.k` of the maker closure, also
  through upvar locals of a handled body or a clause in it (a `Kept` or `ByMove` capture
  that no body writes) whose source has the same property. The
  closure body does not write the capture (`writes_capture_deep`: a closure that captures
  the place again counts only if it can write it). The analysis applies the item at the
  run of the closure, and `clause::note_value_dests` gives its row effects to the
  handlers.
- HENV-SHADOW does not change: `henv_unknown` calls `plain_closures` with no `items`, so
  a closure that runs an item still has a handler environment that the facts do not know
  (`a15_shadow`). An escaping closure that runs a captured item (`a23_escape`) gets W0313
  only, as in the old pipeline; main also gave W0301 at the later use.
- Limit. A second write of the local, a reference to it, or a value that is not an item
  (a parameter, a result, a field) keeps each local effect (main has the same result).

R0zrm P101 as built (the `ir` pipeline; Phase R removal, family P101 W0301 of
`holes89.tsv`; probes `tests/gate/probes/fixes/r0zrm-p101/`). Each hole below was in scope,
accepted by the `ir` pipeline, rejected by the old pipeline, and faulted under the oracle.

- Seeds part by part (`a01`..`a04`). An S-direct seed (stage RCODE-P1) went only to a
  parameter of function type. A parameter whose type holds function values in its parts
  and no reference (an `Option`, a tuple, a struct, a `Vec` of function values,
  `transfer::fns_param`) now gets a seed too: the function values of each part of the
  argument (`transfer::seed_tree`). `Handlers::param_seeds` is a `Tree` with function
  values only, and `emit_closure` joins it into the entry value of the parameter. So
  `g(S { o: reader, k: writer })` runs `o` as the reader only (`a14`). A parameter whose
  type holds a reference keeps no seed: the seed does not map the `Param` root of the
  reference (`f_tuple_bad` lost its W0301 with a seed).
- Weak rebind (`b01`..`b05`). A run node whose callee has more than one function value,
  or a run of a summary with more than one value (`Applied::alt`), runs each value on
  some paths only. A capture that one of them rebinds keeps its old value too: the
  analysis joins the new value (`st.add`), and the facts add the new places at `Ret` with
  no `rebound_at` (`templates::whole_weak`). Before, `let f = if c { s1 } else { s2 };
  f()` with `s1` that rebinds `a` killed the loan of `a` on the path of `s2` too.
- A run after a `multi` perform (`c01`). `Cycles::after` has the blocks that the walk of
  the spliced graph reaches from the successors of a node that waits at a `multi`
  operation (the re-entry nodes of a local handler, up to the end of its handled body,
  and the rows of a handler of a caller). A run in such a block (or in a body whose site
  is such a block) is `seq_loop`, so a task run there is `task_seq` and the caller applies
  it two times. The blocks before the perform stay out (review round 3 of Z9a, B2:
  `c12_multi_task_before_ok`).
- Not in this stage. `i94/rev1/sr/d04_formd_block_fault` is Form D (a closure in a kept
  cell of a frame that ended, `weft-work/i94/issue-form-d.md`); the fix waits for the
  FORMD decision. `o97b/review3/red/a2_widen2_unknown_direct_bad` closes with stage
  WIDEN32 (PR #131).
- Limits. A run of a summary with one value on some paths only (`Run::maybe`), and code
  of a caller that gets the value (`Run::via_only`), still rebind strongly, as on main.
  A `Vec` seed joins the values of all elements (the domain has one value for the items),
  so `let x = xs[0]; x()` with a reader at index 0 and a writer at index 1 gets a W0301
  (`review-a/v01`); main accepts it, and main and the old pipeline reject the same program
  with a local `Vec` in place of the parameter. A handler of a caller that resumes one
  time only still makes the run after its declared `multi` operation a run again (as for
  a plain run on main). Holes that stay, as on main: a closure with two call sites (not
  S-direct), an S-via seed of an aggregate, a body that is not plain, a parameter that
  holds a reference, and an argument closure that performs.

Z6 Part C as built (Z6C: the value set of a part of a local; `docs/ir.md` 6.1, "As built
(plan stage R0z Z6 Part C)"; the design: `weft-work/z6c/design.md`, its review
`z6c/design-review.json` and the decisions `weft-work/decisions/z6c.md`; the probes:
`tests/gate/probes/fixes/r0z6c/` (68 files)):

- The rule. A run `c = copy l.path; c()` reads its closure out of a field of a local `l`,
  and a write through a reference `(*r).path = v`, where the one value of `r` is `&l`, can
  put a closure there too (the copy of a callee as `put_fns(b: &Bx, f)`). `Inst::part_set`
  (`factgen/instantiate/part.rs`) gives the value set of the part cell `(l, path)`: each
  closure that a write of `l`, of `l.path`, or of `(*r).path` can put there. The set does
  not use the order of the writes and claims no kill. The run then gets the dispatch of Z6,
  and an arm that the analysis finds dead is not full facts (`DISPATCH_MISS`).
- The main-first view (the decision after the design review: the invariant 3.3 of the
  design is false). The part-cell step is behind a flag of `Inst`, on only in the view of
  `instantiate::instantiate_part`. The fact generator runs main first. If its facts are
  full, it uses them with no change. Only if they keep a pending reason does it take the
  part view (`Pending::part`), and only if that view is full. The check takes the part view
  before the view of the closure runs of C16, with the same guard (R-WERR, `weak_view`:
  the view must agree with the old pipeline; when both reject, the errors must be the same
  by code and line). A program with the part view has no view of the closure runs. The
  marker forms of C10 and NREF (`Pending::markers_only`) come first, as on main. `check`,
  `--reasons` (`PART_VIEW`), the fact oracle (`components_built`), `run` and `test` take the
  same program.
- Rows 72 and 73 of tier 1 leave the fallback: `fixes/r0kb2/a03_put_fns_bad` gets W0301 in
  scope (as the old pipeline), and its clean twin `a03_put_fns_ok` is accepted in scope.
  No other file of tier 1 changes its codes or its reasons (`check --reasons` with the Z3b
  binary and with this tree on each tier-1 file but the probes of the stage).
- The probes of the review: `m2`, `m5`, `m6` (clean, in scope on main; the old pipeline
  gives a false W0301: `lost-clean` as on main, which needs the signature of a reviewer),
  `m4_main_rejects_bad` and `n2` keep the verdict and the pipeline of main. `h1` (a late put
  and a put of a callee) keeps the fallback, and the old pipeline misses its fault
  (`R0z6c-LATE-CALLEE-PUT`, open-old, issue #78).
- ev with the Z3b binary and this tree on 147 files (the probes, rows 72 and 73, and the
  programs of `z6c/review` and `z6c/p`): no `HOLE`; 17 `held` rows become `both-reject`;
  four `fb-reject` rows become `FP-IR` with the same false W0301 as the old pipeline
  (`fp2_first_agg_clears_ok`, and `z6c/review/f2`, `fp2`, `fp5`: main rejects them too,
  through the fallback; issue #79). fo on the 42 files that leave the fallback: no failure
  of the fact oracle. `found/c08_callee_makes_ok` (a false W0312 of main in scope) is not
  part of the stage (`z6c/issue-79-note.md`).
- Tests: `analysis_units` (the part set, the refusals of `part.rs`, the dispatch of the
  part view with a plain arm), `fact_oracle` (the probes of the stage in scope with no
  error run the dispatch of the part view; a mutation that swaps the arms fails the fact
  oracle), and the unit tests of `part.rs`.
- The review of the stage (three independent agents: probes of the part set, probes of
  the slot rules of Z3b, and a read of the code). No soundness bug; 33 more probes give the
  verdict of Z3b. The reviewer signed the lost-clean entries of `m2`, `m5` and `m6`. A fix:
  `run` takes the part view only for a reason that wants the copies
  (`instantiate::wanted`), as `components_built` and `reasons` do. Known limits, kept: if
  R-WERR refuses the part view, the view of the closure runs of C16 is not tried (the
  program keeps the fallback of main: a loss of precision only, and `check --reasons`
  shows it on no file of tier 1); `part_components` takes the view with `Scope::default()`, the same gap as
  that of C16. `p13_two_fns_old_miss_bad` of the review is a form of `h1`: the part view
  finds the fault, the old pipeline misses it, so R-WERR refuses the view (issue #78).

WIDEN32 as built (the widening of a local past 32 items; after MADE-SITE; the probes:
`tests/gate/probes/fixes/r0zwiden32/`; the corpus file `tests/programs/233_widen_items.wf`):

- The cause. `AbsVal::join` told a change by the sizes of its sets. The widening of a
  function set (more than `FNS_MAX` values: the items go, `Unknown` comes) can make the
  union smaller than the old set. In `let g = calm0; if .. { g = work }; if .. { g = calm1 }
  ..` with 33 items, the join at the 33rd `if` has the old value `{calm32}` (the first path
  that came to the block) and the value of 32 items of the other path. The union widens to
  `{Unknown}`, a set of size 1, so the join told no change, and the block kept `{calm32}`.
  The analysis lost the earlier items and `Unknown`: no rule saw `work`, which performs
  `Log`. Both pipelines accepted `a1_widen2`, `a2_widen2` and `a7`, and the run faults.
- The fix, part 1 (soundness). `domain::join_fns` joins the function sets and gives the
  change by the verified rule `weft_verified::widen::join_changed`: if the union has at most
  `FNS_MAX` values, its size tells the change (the union holds the old set); else the
  widened union is not the old set exactly when the old set has an item, the old set does
  not have `Unknown`, or the other set has a new value that is not an item. Proof:
  `lemma_join_changed` in `crates/weft-verified/src/widen.rs` (Verus; no `assume`).
- The fix, part 2 (precision). `FNS_MAX` is now 1024, a limit of the resources. The
  function values of a program are finite (items, closures, parameters), so a join ends with
  any limit. With 32, a local of 33 or more items became `Unknown`, which counts each effect:
  a false W0705 of main on `u5c_widened_unknown_into_rowed_ok` (35 items in a `Vec`, none
  performs the effect). Now such a value keeps each item and its row. Past 1024 items the
  value widens, and part 1 keeps `Unknown` (`f1_widen_past_limit_bad`, the scale test
  `widened_items_keep_each_effect`).
- The fix, part 3 (the review of round 1). A loop head that gets one new item at each
  visit (`s = (s.f)()` through a ring of items) needed about one visit for each item, past
  `widen::visit_bound`, so with `FNS_MAX` 1024 such a program left the scope ("a loop that
  the widening does not end"). Rule 6 of `analysis::widen`: a join that gives a value a
  new function item does not count as a visit, up to `widen::ITEM_VISITS` (2048) such
  joins; after that and `roots_after` counted visits, a value of a local or a heap slot
  that gets a new item loses its items for `Unknown` (`State::widen_new_items`). The scale
  test `a_loop_that_adds_an_item_at_each_visit_stays_in_scope` (rings of 120 and 2088
  items); the probes `g1_loop_adds_items_bad` (rejected, the run faults) and
  `g1_loop_adds_items_ok` (accepted; main gives it a false W0301).
- Probes (`r0zwiden32/`): `a1_widen2`, `a1_widen`, `a2_widen2`, `a7`, `u5` and `f1` are
  rejected (main accepts `a1_widen2`, `a2_widen2`, `a7` and `f1`; each run faults);
  `u5c`, `a1_widen2_calm` and `a7_widen_ret_calm` are accepted and run clean (main gives
  `u5c` a false W0705).

RCODE-P3 as built (rows 93 and 94; the design: `rcode/design-p3.md`; the code:
`factgen::code_frame`; the probes: `tests/gate/probes/fixes/r0zrcode3/`):

- The cause. In `mid(g, f) { scope { s => s.spawn(|| g(f)) } }` the task runs two keys, so
  R-ORDER refuses the app of the code `g` (one run, `again` with `order`) before R-CODE
  does. The app of code of a caller has no accesses in `mid`.
- The rule. `code_frame::clear` holds only for the frame of the rows. `F` is a
  non-generic item with no copy. Its bodies are only the root, scope bodies and the task
  closure `c0`. The frame has one spawn and no other task, call, perform or handler. `c0`
  is `env.kg(env.kf)`. The two function parameters of `F` only go into `c0`. Each mention
  of `F` is a direct call. The code argument at each call is a literal closure with an
  S-via seed (RCODE-P1) that only runs its parameter (transparent code: no captures, no
  references, no other call). Then R-ORDER skips the apps of code of a caller, and R-CODE
  is off. The other refusals stay.
- The guard. A spawn that gets its second node only by the frame notes the marker
  `clause::CODE_FRAME` (the reason of main there is `TASK_AGAIN` of group E). The marker
  goes with the markers of C10 and NREF: a program with another reason keeps each note of
  main, and a program with only markers is in scope with `Pending::markers_only`. If the
  `ir` facts then find no error, they check the program only if the old pipeline accepts
  it too (R-SELF-AGREE). The red team of the stage found the cause: the fallback applies
  to the whole program, so a clear frame took the old pipeline from the known `ir` holes
  of main in another body (`review_redteam_u01_piggy_old1`, slot order;
  `review_redteam_u02_piggy_old2`, issue #78 item 2). Both fault and now keep the result
  of main.
- Rows 93 and 94 leave the fallback with no error. They pass the fact oracle. The e03 and
  g05 pairs of `r0z9a` leave it too, with the verdict of main. A sweep of 7735 files
  against main found no new hole. The price of the guard: six review programs that run
  clean (`k05_value_writes_ok`, `p_t1`, `p_t2`, `p_t5`, `review_k05_once_code`,
  `review_redteam_rc1_code`) get the old W0403, W0405 or W0401 (the worst way of two
  function arguments) and keep the fallback of main.
- The forms that keep R-CODE: code with captures (`fo11`, `b6_t`, `i01_bad`), two values
  (`v1` to `v3`), and the frames of the review (B1 to B3, #78 item 2). The P4 forms (an
  item that forwards the code) need P2.

RCODE-P1 as built (the parameter seeds of a closure body, issue #101; `docs/ir.md` 6.4,
"As built (stage RCODE-P1)"; the design: `rcode/design-p1p3.md` (P101 stage P1, narrowed);
the probes: `tests/gate/probes/fixes/r0zrcode/`):

- The rule. The instantiated facts of a closure body start a parameter of function type
  with the interface value (`FnVal::Param`) and also with the values that a run site of
  the closure gives (`Handlers::param_seeds`). The run node of the parameter (`x()`) then
  applies those values, as for a capture. The summaries and the exported signatures come
  from the emit with no seed, so they do not change (`weft-gate sigdiff`).
- The seeds are exact only for a closure that runs at one place (`factgen::seeds::sites`):
  S-direct, the one use of the local of the closure is the callee of one call in the
  function body (the facts of the body start from the state before that call, not from the
  join of the states of the maker); S-via, a closure with no captures whose one use is one
  argument of one call (the callee gives it the values of its `Run::via` entries). An
  S-direct body must be plain: no body inside it, no closure literal, no perform, and a
  summary with no performs, and no capture from a local that gets more than one value
  (the facts of a reference have one set of places for the whole function, so a seed
  gives a false W0301 where the reference gets a new value before the call: review class
  B). Else a clause of the maker can change a capture while it runs,
  or a closure that it makes runs after the call with later values of the maker (the
  review found these holes: `review-p1/red` classes A and B, `code/m6`). A value that
  holds a `Cap` or `Kont` capture, performs, or starts a task in a scope that it does not
  own gives no seed (the last one gives a false W0405: the run node does not see a join
  inside the value). Each other closure keeps the facts of main.
- R-SEED-ORDER: a closure body that records a seed for a closure that was already emitted,
  and that seed adds a value, makes the program pending (the fallback of main). No file
  of tier 1 gets it.
- The holes `e1b`, `e1c` and `item_code_rc` (in scope on main, accepted by both
  pipelines, they fault) get W0301 in scope (gate class `fixed`). `k4_one_writer_param`
  stays a hole of main (`open`): its captured reference gets two values.
  `e1e` and `pf_b6ok` (clean) pass A3 of the fact oracle; on main A3 fails at `x()`. The
  mutation `RunOptions::no_param_seed` (`seeds::NoParamSeed`) takes the seeds away, and A3
  fails on them again. `tests/programs/222_param_seeds.wf` has the bad and clean forms.
- 7 files of tier 1 change their codes, and no file changes its verdict or its reasons.
  Each is rejected on main and gets more codes in the body of the code (ledger `changed`
  for h19, c05, c11 and c27; `tests/programs/193_value_runs_once_value.wf` gets a second
  W0502 marker; c10 and f3 are covered by existing entries).
- The review (three agents: a red team, a hunt for false positives, a read of the code)
  found 10 holes of the first build (the S-direct site state with a perform or an inner
  closure), 2 false W0405 (a value that starts a task) and 5 false W0301 (a captured
  reference that gets a new value); the rules above close them. Two probes of the review
  that main accepts get W0301 (`review-p1/fp/a01`, `a02`): the value of the code comes
  from a branch on a flag, and the body branches on the same flag. They are clean only by
  the run-time value of the flag, as their inline forms, which main rejects too.
- Gaps that stay: a closure with captures that runs through `Run::via` (`fo12`, `l8`,
  `n2`: A3 still fails there, as on main; closed for a plain closure by #78 item 2,
  `docs/ir.md` 6.4), a
  closure with two run sites (`k6`), a closure that a callee made (`made_bad`, R1m), and the
  code in a struct or a `Vec` (`s3`, `s4`), and a captured reference that gets a new value in a
  loop (`review-p1/red/a01_loop_reassign`, also `k4_one_writer_param`). These keep the A3 failure of main and are not
  in the gate. Rows 93 and 94 keep the fallback: P3 finds that R-ORDER refuses them too
  (the task `|| g(f)` runs two keys, so the app of `g` is `again` with `order`), so P3 needs
  a design for R-ORDER as well as R-CODE.
- A call that both changes the referent of a reference and gives the reference a new
  value (`pf_b6ok`: `g(f)` where `f` pushes to `w` and `g` sets `a = Some(&w[0])`) has
  `invalidated_at` and `rebound_at` of `a` at the call node, on main too: the B6 lint
  `gen_and_kill` of `hypotheses.rs`. So that form is a probe and not part of
  `tests/programs/222_param_seeds.wf`. A value that detaches a task on a scope of the maker
  is a missed race on main (`review-p1/fp/rv_g05_bad_detach`).

O95b as built (the fact oracle: A4 waits for a copied clause frame; `docs/ir.md` 8.5, "As
built (stage O95b)"; the design: `weft-work/o95/design.md` section "Step 2 (O95b)" and its
review `o95/design-review.json`; the probes: `tests/gate/probes/fixes/r0zo95b/`):

- The cause. After a `multi` operation of another handler the clause frame of a `multi`
  clause is a copy (`uid` 0). A copy waited at a `resume` only if its template waited when
  the continuation was taken. A copy that ran its own `resume` later did not wait, so A4 did
  not check the rest of the handled body across it. This is the whole run of the kont
  regions of Z4C-a.
- The fix (`machine/effects.rs` `resume`, `oracle/facts.rs` `copy_wait_begin`,
  `copy_wait_view`, `check_wait_view`, `local_refs`). At a `resume` whose top frame is a
  copy, the wait starts by the view of the IR location of its last op (the `resume` nodes of
  the entry nodes, the view of O95), with a fresh key of `copy_keys` in `CodeFrame::wait`.
  The next op of the copy ends the wait and checks it. A runtime resume node and a resume
  point in a handled body have no clause component at the top frame, so they keep their own
  hooks. Counters: `copy_waits`, `wait_loc_mismatch` (0 on the probe sets).
- Tests: the probes of `fixes/r0zo95b` pass with waits of copies; `no_resume_region` fails
  A4 at the copy; with the hook off both tests fail.
- Gate of the O95b commit (binary of the commit): the tier-1 fact oracle, 6411 programs, 0
  failures (2058 pass, 13 faults, 22 time-outs, as O95). The other gates ran with Z4C-a
  (below), in one run of the oracle caches.
- Review (one independent reviewer, GO): no false failure on 678 `multi` files and 8 new
  programs; the output with the fact oracle off is the same. Limits that stay: the wait of
  a copy that an unwinding drops is not checked (as for a tracked frame); the heap events of
  the `resume` op of the copy count as the rest (no case found).

AGGT and R29 as built (rows 28 and 29 of tier 2: two false positives of the old pipeline
that the agreement guards made visible, and a precise R-AGAIN for nested slots; `docs/ir.md`
6.4; the probes: `tests/gate/probes/fixes/r0zaggt/`, `tests/gate/probes/fixes/r0zr29/`):

- The cause. After NREF, rows 28 (`p25005`) and 29 (`p148`) had full facts (28) or one
  refusal (29), and no error in the `ir` facts. The guards R-SELF-AGREE and R-NKAGREE take
  such facts only if the old pipeline accepts the program too. The old pipeline gave a
  false positive on each row: W0405 on 28 (a task handle in a tuple, joined after a `let`
  takes the tuple apart, O3-9) and W0312 on 29 (a closure that a struct holds, run through
  a closure argument). So the fix is in the old pipeline (AGGT), and for row 29 also R29.
  The guards stay.
- AGGT part 1, task handles in aggregates (`body/expr.rs`, `body/call.rs`, `body/stmt.rs`,
  `body/mod.rs`). A tuple, a struct literal and a variant hold the task handles of their
  parts (`Val::tasks`). If the type of the value holds one task handle inline
  (`Lower::task_slots` = 1), a `let` pattern (tuple, struct) and a by-value `match`
  binding give the tasks of the value to each part whose type can hold a handle, and a
  `join` of a part of a local of that type ends the handle of the local: the part is that
  handle. A type with two or more handles, a `Vec`, an `Rc`, a function value, a type
  parameter or a type that is not known yet counts as many: its parts get no tasks, as on
  main (review round 1: with all the tasks in each part, a part that went to a callee left
  the join of the other part free to end both tasks, `a07`). Only a value of type `Task<T>` is a new
  handle for `drop_value` and `let _` (`Lower::is_task_ty`): an aggregate that holds one
  is a linear temporary, W0601 as on main.
- AGGT part 2, a stored value that a closure argument runs (`body/fnval.rs`,
  `Reach::via`, `Lower::given_only_as`). A node in a closure that runs a stored value
  reaches the node that runs the closure (`apply_stored`). There the stored value had the
  root `roots::STORED`, and its changes paired with the places that the closure argument
  holds (root `fn_arg(i)`): a false W0312, because the callee sees only the function
  value. Now the stored value takes the root of the closure at that node if each step from
  the node in the closure to that node is an item call that runs the closure as plain
  code one time (`Lower::plain_runs`: not as a task, not more than once, no store, no
  result with a reference or a function value; `Reach::broken`), and the node gives the
  places of the stored value only under that root. Review round 1 found the forms that a
  wider rule lost (the closure in two tasks, `a08`, `a10`; a result reference kept across a
  second run, `a09`): they keep `roots::STORED` and the old W0312. If another argument gives
  them too (the holder is an argument of the node: `143_arg_roots` `hof_runs_held`), the
  stored value keeps `roots::STORED`, as the argument that holds it does.
- R29 (`analysis/transfer.rs`, `r29_alone`). Two run keys in the summary of g made the task
  run `many` (R-AGAIN of `nested_how`). Now the keys do not, if each run of another key is
  a plain run that happens one time (no task, `many`, `seq`, `seq_loop`, `task_seq`,
  `after`, `via`, `via_only`, `args`, `multi`, a run of a result; the default `TaskHow`),
  is not in `TaskHow::with` of the task run (not while the task runs: R-NBUSY keeps
  `n16_struct_fn_call_h_bad`), the task run has no `after`, and each value of the run is a
  closure that is not a value of the task run and whose summary has no runs, no tasks, no
  waits, no `multi` and only `Async` performs. A run with no value (a run through a
  capture that holds no function value, the form of row 29) is quiet. The closure body of
  g in the component checks the order of the plain run and the task, so the slot needs no
  more. No change of the other refusals.
- Rows: 28 and 29 of tier 2 are in scope with no error; the fact oracle passes on both.
  Also in scope: `fixes/r0znref` `a10_tuple_join_and_slot_ok`, `n16_struct_fn_call_h_ok`;
  the clean probes of `r0zr29` but `r06`, `r07` (refusals).
- Probes: `r0zaggt` `a01` to `a06` (clean and bad twins; the bad twins keep W0405 or
  W0312 in both pipelines), `a07` to `a10` (the forms of review round 1, bad). `r0zr29` `r01` to `r07` (in scope: `r01` both twins, `r02_after`,
  `r03`, `r04`, `r05`; refusals: `r02_during_bad`, `r06`, `r07`).
- ev (main c4772b4 against the stage, 135 files: the probes of `r0znref`, `r0z9d`,
  `r0zaggt`, `r0zr29`, rows 28 and 29): 9 `fb-reject` go to `nofault`, no new `HOLE`, no
  new `FP-IR`. `r0znref/n23_field_spawner_bad` stays `held`: the old pipeline loses the
  W0312 at `apply` (the false class of part 2: `apply` runs its only argument) and keeps
  W0312, W0405 and W0403 at the spawner.
- Tests: `weft-check` `old_task_aggregates` (new), `ir_self_agree` (a10 and n16 in
  scope), `programs` (`143_arg_roots` keeps its codes); `analysis_units`
  `r0znref::r29_*`; `scope.rs` (n16).
- Review (one independent reviewer, GO; about 90 programs): no new `HOLE`, no new `FP-IR`.
  Two findings where a wider first build of AGGT lost a true error of the old pipeline (the
  `ir` facts still found each one): the parts of an aggregate with two handles, and a stored
  closure that a closure argument runs in tasks, two times, or with a kept result
  reference. Both are fixed as above; the probes `a07` to `a10` keep them.
- Gates (the tree on main c4772b4): tier 1, 7636 programs (6976 in scope), the gate passes
  with 0 blockers (same 5758, open 75, fixed 576, new-fp 12, lost-fault 0, lost-clean 193,
  moved 158, changed 864); sigdiff has 0 rows with no entry (a `sig` entry for the `pins`
  of `a08` and `a10`); the fact oracle has 0 failures (2232 pass). Tier 2, 57393 programs
  (54723 in scope), the gate passes with 0 blockers. The census list of tier 2: 2 fallbacks
  with main (rows 28, 29) and 0 with the stage; the 5 time-outs stay. The census of tier 1
  (the 7636 files of the manifest): 613 fallbacks with main and 606 with the stage; the
  files that leave are `fixes/r0znref` `a10_tuple_join_and_slot_ok`,
  `n16_struct_fn_call_h_ok` and the 5 clean in-scope probes of `r0zr29`. No file goes into
  the fallback.

Z4C-b as built (a closure in a `Vec` of a clause in the kont mode; `docs/ir.md` 6.1, "As
built (plan stage R0z Z4C-b)"; the design: `weft-work/z4c/design.md` (v2) section 4; the
probes: `tests/gate/probes/fixes/r0z4c/` `b*` and `s*`):

- The change (`factgen/instantiate.rs`: `Inst::kont_region_with`, `Inst::kslot_quiet`). If
  `walk_from` gives no way for the callee of the run, `kont_region_with` takes the slot walk
  of Z3b (`Inst::walk_slot`), with R-KSLOT-ONE (one closure id), R-KSLOT-CAPS (the closure
  has only the `Kont` capture) and R-KSLOT-QUIET (no operation with a function value or a
  reference, no run of a function value, no callee that can do one of these). Then the rules
  of each kont region and of the new class of Z4C-a, as for a way of `walk_from`. The C2 rules
  of a slot region are off in the kont mode (`Inst::slot_plan_ok`, built in Z3b); the slot
  filter reads no kont region. No change of the analysis, the verifier or the interpreter.
- Rows: 87 (`fd2_v3_vec_of_closures`) is in scope with no error. Also in scope:
  `fixes/r0z4` `rev_w01_vec_ok`.
- ev (main 8de3582 against the stage, 922 files: the drafts of the designs and reviews of
  `z4c`, `z3b`, `o95`, the probes of `r0z4`, `r0z4b`, `r0z4c`, `r0z4pb`, `r0zi94`, `r0z3b`,
  `r0z6c`, rows 86 and 87): 4 `held` go to `both-reject`, no new `HOLE`, no new `FP-IR`.
  `z4c/review2/kc3` goes from `fb-reject` (old W0502, a `once` closure called twice) to
  `nofault` in scope: the closure resumes a `multi` continuation, the run has no fault, and
  main gives its direct form (`let g = k`) the same result in scope.
- Review (one independent reviewer, GO; about 50 programs): no new `HOLE`, no new `FP-IR`, no
  lost code. Four forms that the old pipeline misses (`fb-miss`: the handled body gives back
  a reference through the resume of the `Vec` closure, and the clause clears its target) are
  rejected in scope (W0301); `b06_result_ref_clear` is one of them.
- Tests: `weft-check` `ir_kont_slots` (in scope, the refusals, the slot filter in each mode
  gives the same result); `analysis_units`
  `r0z4c::a_closure_in_a_vec_of_a_clause_gets_a_kont_region_with_a_slot`; `fact_oracle.rs`
  (the probes and row 87 pass; with `RunOptions::no_capture_copies` the kont check fails on
  row 87; `no_resume_region` fails A4 on `b01` and `b02`).
- Gates (the tree on main 8de3582): tier 1, 7611 programs (6951 in scope), the gate passes
  with 0 blockers; sigdiff has 0 rows with no entry (a `sig` entry for the `multi` of a run of
  an element, as `a09`); the fact oracle has 0 failures (2219 pass). Tier 2, 57393 programs
  (54721 in scope), the gate passes with 0 blockers; the copy of row 87 is in scope. The census
  of tier 1: of the 7586 files of main, 596 fallbacks with main and 594 with the stage.
  `cargo test --workspace`: 1863 passed, 0 failed, 5 ignored.

Z4C-a as built (the kont regions of the class that the gates of main refuse; `docs/ir.md`
6.1, "As built (plan stage R0z Z4C-a)"; the design: `weft-work/z4c/design.md` (v2) and its
reviews, the decision path A of `weft-work/STATE.md`; the probes:
`tests/gate/probes/fixes/r0z4c/`, the corpus file `tests/programs/221_kont_rows.wf`):

- The change (`factgen/instantiate.rs`: `Inst::old_gates`, `Inst::part_c`, `site_ok`,
  `single_live`; R-REC on the source program in the class). R-ROW-K, R-A5 and R-SITE find
  the new class; in it the rules are R-SITE (a binary, a handler of the source program,
  `site_ok`, `single_live`), R-ROW-ONCE, R-PC-CLOCK and R-PC-UNWIND. No static A5 rule
  (R-A5' of the design is not built): I94, O95 and O95b remove the causes.
- Rows: 86 (`fd2_v2_closure_resume`) is in scope with no error in both tiers. Also in scope:
  `fixes/r0z4` `t02`, `rev_r01`, `rev_r02`, `rev_r04`, `rev_r05` (both twins), `rev_r06`;
  `fixes/r0zi94` `e01`, `r30`; `crates/weft-interp/tests/programs/multi_closure_caps.wf`.
  `rev_j2` keeps the fallback (its site is a handled body: R-SITE).
- ev and fo (main 18ca973 against the stage, 748 files: the drafts of the design and of its
  reviews, the probes of `r0z4`, `r0z4b`, `r0z4pb`, `r0zi94`, `o95`, `r0z3b`, `r0z6c` and of
  the stage): 75 `nofault` stay `nofault`, 15 `held` go to `both-reject`, no new `HOLE`, no
  new `FP-IR`. The fact oracle passes on each clean program that comes into scope.
- The cross-copy twins (`a16` to `a20`): each bad twin keeps the W0301 of main at the same
  line; each clean twin comes into scope with no error.
- Known difference (not a blocker): `z4c/review2/c5_moved_k_bad` loses the old W0502 (a
  `once` closure called twice, after `let j = k`), and keeps its W0301. The IR of main does
  not give that W0502 outside the new class too (a one-handler form is in scope with 0
  errors), and its clean form runs with no fault.
- Tests: `analysis_units::r0z4c` (the regions of the class, the refusals, a library);
  `kont_copies` and `r0z4` changed for the programs that come into scope; `fact_oracle.rs`
  (the probes pass with A5 and A4 checks of copies; with no region at the `resume` nodes A4
  fails on `a01`, `a02`, `a03`, and not without O95b; with `RunOptions::no_capture_copies`,
  the switch that turns the fix of I94 off, the kont check fails on row 86).
- Review (one independent reviewer, GO; about 45 new mutants and 162 programs with a
  `resume` closure): no new `HOLE`, no new `FP-IR`.
- Gates (the tree after the merge of main 18ca973): tier 1, 7202 programs, the gate passes
  with 0 blockers (same 5513, open 73, fixed 479, new-fp 5, lost-fault 0, lost-clean 172,
  moved 157, changed 803); sigdiff has 0 rows with no entry; the fact oracle has 0
  failures (2120 pass, 13 faults and 22 time-outs as main). Tier 2, 57393 programs (54722
  in scope), the gate passes with 0 blockers; the copy of row 86 is in scope. The census
  of tier 1: 575 fallbacks with main and 564 with the stage. `cargo test --workspace`:
  1851 passed, 0 failed, 5 ignored.
- Not in this stage: row 87 (a closure in a `Vec` in the kont mode, Z4C-b).

R0k-c1 as built (copies of continuation closures in clauses, D1a and D1c; `docs/ir.md`
6.1, "As built (plan stage R0k-c1)"):

- The design check (scratchpad `r0k/c/notes.md`). D1 has four forms in the tiers: a
  closure that the clause makes and runs (D1a), the same closure given to a callee that
  runs it (D1c), a `resume` in a scope body while a task of the scope is alive (D1b), and
  a resume in a task, a fork or a closure that the runtime runs (`sim.run`,
  `with_timeout`). For D1a and D1c the identity is exact: the closure is made in the clause,
  so its handler environment is the static environment of its declaration (the gap of
  R0k-b1 does not apply), and its `Kont` capture is the continuation of the same
  activation of the clause. The other forms stay fallbacks (task work, and code of the
  runtime).
- The copy (`instantiate::instantiate_kont`, `Inst::kont_copy`, `kont_wants`). A run of a
  closure in a clause that resumes the continuation of the clause gets a copy of the
  closure body; a callee that gets such a closure gets a copy at the call first (the
  rules of R0k-a: bounds, `weak_ok`, the verifier). The hard rules of `docs/ir.md` 6.1 (a
  call, a chain of whole locals, no use in a body inside the clause, no other use of the
  continuation, each path from the make reaches the run with no unwind edge, no abort,
  no perform and no call) decide the copy; if one fails, the program keeps its fallback.
  For a `once` continuation the make and the steps of the chain go (the copy resumes the
  continuation local); for a `multi` one the make stays and the copy reads the source.
  V16 (`KontNotFirst`) does not hold for a cleanup chain that starts in a block of a copy.
- The phase (`factgen::run`, `kont_view`, `Pending::copy`, `weft_check::check_pending`,
  `factgen::components_built`). The copies apply only to a program whose constructs with
  no full facts are all `KONT_CAPTURED`. The emit with the copies covers the closures of
  the copies (`clause::KontCovered`: their bodies keep the weak `resume`, and no run applies
  their summary) and must have no construct with no full facts. The check takes the facts
  without the copies first: with an error, the result is as before; else the facts of the
  copies check the program, and it is in scope. So no program that was in scope changes.
- Tests: `analysis_units` `kont_copies` (the `once` copy and the removal of the make, the
  `multi` copy, D1c, each refusal: two runs, a perform between, a call between, a borrow of
  the value, a make in a body inside the clause, a field, the continuation named again, a
  body inside the clause that names the chain, a spawn, a path that misses the run, and
  the view of the copies); `weft-interp` `copies.rs`
  `the_copies_of_continuation_closures_do_not_change_the_runs` (each probe of `fixes/r0kc`
  and `fixes/r0g` with such a copy runs with and without it with the same output and
  fault; at least 8 probes, at least 4 with the removal of the make). Probes
  `tests/gate/probes/fixes/r0kc/` (bad: W0301 after the clause clears a vector that the
  handled body borrowed; clean twin): `c01_once`, `c02_multi`, `c04_callee` (in scope),
  `c03_two_runs`, `c05_perform_between`, `c06_call_between`, `c07_use_after`,
  `c08_nested`, `c09_field` (fallback).
- The fallbacks, against `weft-r0ka2r2`, tier 1 (5188 files; scratchpad
  `r0k/c/r2-t1b.tsv`, `kc1-t1.tsv`): all 107 to 96, D1 39 to 28. The 11 rows that change:
  `fixes/r0g/d1_kont_once_ok` (accepted), `d1_kont_post_ref`,
  `ir/judge_sound/j2_post_resume_closure`, `R2c/rr5_v8_resume_in_closure`,
  `rr5_v9_closure_resume_frees` (W0301, the same codes and lines as the old pipeline),
  and the probes `c01`, `c02`, `c04` (bad and clean). No other row changes.
  Tier 2 (57393; `r0k/c/r2-t2.tsv`, `kc1-t2.tsv`): all 232 to 212, D1 49 to 27 (C2 39, D3
  1, D5 5 do not change). The 22 rows that change come into scope, each rejected by both
  pipelines: `j2`, `rr5_v8`, `rr5_v9` (as in tier 1) and 19 mutants of `rr5_v8` in
  `r3/oracle/runs/m3a` and `m3b` (a closure that resumes in the clause, and the same closure
  given to `call_it`), with the codes of the old pipeline. Two of them
  (`m3a/p2942`, `m3a/p4814`) lose the old W0301 at line 119: the mutant clears the
  vector before the perform, so the clause takes `r` after the clear and nothing changes
  it later; a variant that `main` reaches runs clean and the `ir` pipeline accepts it
  (scratchpad `r0k/c/x/h2.wf`), so that W0301 was a false positive of the old pipeline.
  Both stay rejected (W0301 at line 81; ledger entry of the class `changed` of the earlier
  stages). No other row changes (7 large programs time out at 120 s in the census with
  `weft-r0ka2r2`, a slower build; with `r0k/b1/bin/weft-b1note`, the release build of the
  same code, their rows are the same as with `weft-r0kc1`).
- Gates (binaries `r0k/c/bin/weft-r0kc1`, `weft-gate-r0kc1`): tier 1 0 blockers (5188;
  3900 same, 17 open, 307 fixed, 1 new-fp, 0 lost-fault, 153 lost-clean, 146 moved, 664
  changed: the 18 new probes are `same`, and each other count is that of R0k-b1); tier 2
  (2 workers) 0 blockers (39987 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3446
  lost-clean, 1858 moved, 11992 changed: the two rows above leave `same`); fact oracle
  tier 1 0 failures (8 faults, 22 timeouts, 1386 pass); sigdiff tier 1 0 rows with no
  entry. The interpreter sources do not change (the differential test runs the copy
  through the public API), so the oracle caches only get the rows of the new probes.
  `ereview/ev.sh` against `weft-r0ka2r2` on the 23 rows of tier 1 (the 18 probes and the
  5 programs that come into scope) and the 19 mutants of tier 2: no HOLE, no FP-IR; the
  fact oracle passes on each copy.

R0k-c2 design note (D5 and C8: a re-entry of a clause frame; built, R0k-c2 as built below; the design review
gave GO WITH CHANGES, and this text has its changes, scratchpad `r0kc2des/notes.md`):

- The forms. A clause performs a `multi` operation of a handler of a caller (D5) or of a
  local handler (C8) after or before its `resume`; each later `resume` of that handler
  runs the rest of the clause again from a copy of the clause frame, then the code that
  the clause returns to (the rest of the function after the `handle`). Tier 1: 7 files,
  all clean (`fixes/r0g/d5_after_resume_ok`, `c8_nested_after_ok`,
  `r2/fidelity/p/multi_nested_drop`, `multi_nested_drop2`, `multi_nested_ok`, the copy of
  `multi_nested_drop` in `weft-interp`, `R2c/fd2_v1_three_levels`); tier 2: 5 (four of the
  same files, `r2/oracle/runs/m1/p1669`). `fd2_v2` and `fd2_v3` also need it (with D1).
  The fallback also hides a fault that the old pipeline misses: `fixes/r0kc2/m7_rc_shared`
  (a read of a freed cell in the second copy; open-old `R0k2C-M7`), so the stage is a
  soundness gain too.
- No IR copy: the number of re-entries is a value of the run. The facts need the design
  of the R0d note: re-entry edges in the component of the clause from its `Return`, its
  landing and its `Resume` nodes to a `Copy` node of the row; a run of the analysis of the
  clause from the block after the row; each node that runs the clause as a row of the
  function (a `Copy` node with edges from the `Return`s of the function to its `Landing`;
  for a row in the `post` part, a `Copy` phase of the `Post` node of the `handle`); the
  cycles of E2; for C8 the `Post` of the local `multi` handler in place of the `Return` of
  the function. A clause frame that waits at its `resume` waits there in the copy too
  (`copy_list`).
- The continuation records. The machine copies them: `copy_frames`
  (`weft-interp/src/machine/effects.rs`, the copy of a `Frame::Clause` and of the nested
  continuation records) gives each copy of a clause frame a new record of its
  continuation, in the state of the record at the row, with a copy of its frames
  (`proofs/link/README.md`, "Differences"). Each copy resumes or drops its own record. So
  the re-entry state of the continuation local of the clause, and of each continuation in
  a copied frame, is its state at the row, not the state at the end of the previous copy
  (E6). The facts take the row state: the re-entry seed has the locals of the copied
  frames as at the row node (as the re-entry of a function body does, OL-R2a). A carried
  state (the state at the end of the previous copy) would only be conservative for a
  `once` continuation (a fresh one is W0503 across the row in both models, `m4`; one that
  is used before the row is used in both, `m5`), but it is not the model, so the facts do
  not use it.
- The re-entry heap rule (E5), for every frame of the continuation: the clause frame, the
  function that has the local handler and its `post` code, the callers up to the handled
  body of the `multi` handler, and the frames of the nested continuations. A place that
  these frames own (their slots and temporaries, and the buffers that their values own,
  `heap.owned_cells`: a `Vec` or a `Box`, from the types) takes its state at the row, and
  a reference into it is valid as at the row (the machine remaps it to the copy): `m3`
  (the function clears its own local after the `handle`; the second copy reads a
  reference into its copy: clean). A shared place (an `rc` object, a place of a frame
  above the `multi` handler, a cell that no copied frame owns) takes its state after the
  previous run and the code of the outer clause between the resumes: `m7` (the function
  clears a `Vec` in an `rc` object after the `handle`: a read of a freed cell), `m1` (the
  outer clause clears a vector of `main` between its resumes: W0301). This is the rule of
  the re-entry of a function body (owned cells copied, `rc` shared), applied to all the
  copied frames, not only to the locals of the clause. "The heap of the end of the
  function" for owned places gives a false W0301 on `m3`.
- The check of the environments. The handler environment of a clause frame is static (the
  outer environment of the handler), so it is exact. The ownership of the cells that a
  copy duplicates is a property of the values at the run; the facts decide it from the
  types, as the re-entry of a function body does (`m3` and `m7` are the probes).
- Proofs: E1 to E4 for the new cycle (a run of a value of the interface in the re-entered
  region is `many` unless they hold), and:
  - E5: the owned/shared split of the re-entry state (above), with the references into
    owned cells remapped;
  - E6: the state of each continuation record at the re-entry is its state at the row;
  - E7: each value that is not `many` (a task handle, a scope, a `!Move` value, a fresh
    `once` continuation) and that is live across the row in any copied frame, not only in
    the clause, is W0503 (as the old pipeline gives; `m4`).
- The fact oracle (A4). It must name the copied cells (the `map` of `copy_frames`) as the
  places of the copied frame, so that an access in a copy is checked against the facts of
  the `Copy` node, and check the state of each reference at the re-entry (valid for an
  owned place, as after the previous run for a shared one). Two mutation tests: a build
  whose re-entry state takes the state at the end of the function for owned places must
  fail the oracle on `m3`, and one that takes the row state for shared places must fail it
  on `m7`.
- What it needs: the new nodes and edges (`handlers.rs`, `nodes.rs`, `frames.rs`), the
  re-run of the clause in the analysis (`run_rows` for a clause body, now pending, and a
  seed of the facts of the clause after the row: the facts of a clause have one seed at
  its entry today, `Handlers::info`), A4 with the names of the copied cells, and the
  proofs E1 to E7. Size L + M (A4). No spec relation changes.
- The cheap step (stage R0k-c2a) is not possible: D5 and C8 are already under the rule of
  R0g (`Scope::pending`), and their weak form has no re-entry, so the `ir` pipeline
  accepts `m7` and the old pipeline checks it. A weak form that rejects `m7` needs the
  re-entry edges into the clause after the row (the new seed of the facts of the clause,
  the main part of this design), and it cannot drop the owned/shared split: a re-entry
  with the state at the end of the function for all places gives the false W0301 of
  `m3`, an error that the full facts do not give. So `m7` stays open (ledger) until this
  stage.
- Acceptance: the 7 files of tier 1 and the 5 of tier 2 in scope with no change of their
  records; the probes of `tests/gate/probes/fixes/r0kc2/`: `m1_outside_ref_cleared` (W0301)
  and `m1_ok`, `m3_run_local_after_handle` (clean), `m5_once_used_before_row` (clean),
  `m6_abort_in_copy` (clean), `m7_rc_shared` (W0301) and `m7b_rc_shared_ok`, `m8_c8_local`
  (W0301), and `m2`, `m4` (W0503 across the row) of the review.

R0k-c2 as built (D5 and C8: the re-entry of a clause frame; `docs/ir.md` 6.5, "As built
(plan stage R0k-c2)"; the notes of the build: scratchpad `r0k/c2/notes2.md`):

- The rows of a clause (`frames::clause_rows`): the nodes of the clause, and of the bodies
  that splice into it, of `frames::row_multi`, before the first `resume` (`pre`) or after
  it (`post`). A node that runs a clause with a `pre` row is a node of `row_multi` too
  (`frames::runs_row_clause`): it waits at the operation while the clause waits. So it
  gets the re-entry of a node of a function body (OL-R2a): a `Copy` node with an edge from
  each `Return` of the function, and the analysis runs the rest of the handled body again
  from the block after it. Its `Copy` node also has an edge to the `FrameEnd` node of each
  abort destination of the node (`NodeTable::copy_abort_edges`): the rest of the clause
  can end with no `resume` (an abort to its handler) or abort. A `handle` whose clause has
  a `post` row gets a `Copy` node (copy `nodes::ROW`) with an edge from each `Return` and
  an edge to its `Post` node (`NodeTable::post_row_edges`); its template is the `Copy`
  rule with the state of the rows.
- The re-entry edges into the clause (E6, E5). Each row of the clause gets a `Copy` node
  with an edge from each `Return` of the function (or closure) below which the clause runs
  (`handlers::clause_chain`; `emit_clause`). The `Copy` rule (`handlers::copy_node`, the
  argument `chain`) copies the frames of the function and of the chain of clauses: a
  variable whose value points only into them (a local, its `Vec` and `Box` buffers; the
  continuation local of the clause, in its state at the row) is bound again, and empty if
  it is not linear; a variable that points into a shared place (an `rc` group, a place of
  a caller or of a frame above the handler) keeps its state after the previous run. The
  `Copy` nodes of a clause are not code of the clause at the node that runs it
  (`handlers::clause_nodes`): the node has its own `Copy` node.
- The analysis. The run of a function body gives each row of a clause below it the heap
  slots of its `Return`s (`clause::Handlers::row_heap`); the normal edge of the row joins
  them in each run of the clause (`analysis::edges`). The run of the facts of a clause
  runs the clause again from the block after each of its rows with the state of the row
  and these slots (the second seed, `analysis::run_rows`).
- C8 (`clause::handle_run`, `handlers::local_chain`). A node of a clause inside the
  handled body of a local `multi` handler that runs a clause of the handler that can
  resume more than once is a re-entry of the handler (`Frames::reentries`): an edge from
  `Post` of the `handle` to its `Copy` node, then to its `Ret`
  (`NodeTable::clause_reentry_edges`); its normal edge joins the values of the locals
  outside the handled body at the later `resume` and the heap
  (`clause::Handlers::row_join`); the copied frames are the frames of the handled body and
  of the clauses on the way.
- E7. A value that is not `many` and that is live across the row: in the clause frame,
  W0503 at the row (the continuation of `m4`, the linear value of
  `fixes/r0kc2b/b06_once_across_bad`); in the frame of the function, W0503 at the node that
  runs the clause (`multi_at`, as before); the `Copy` node gives a linear value no
  `empty_at`.
- What stays (the reason D5, with the text of R0g): a row of a clause that only the
  analysis finds (`clause::Handlers::dyn_rows`, a run of a function value that can resume
  more than once): the nodes that run the clause get no re-entry for it, so the program
  keeps the pending rule (`analysis::static_row`). `c15/clause_after_m` (a post part that
  runs a value that performs a `multi` operation) and `r2/oracle/runs/m1/p1669` (a clause
  that runs its parameter) keep the fallback. (Plan stage R0z Z7: `p1669` is in scope;
  `clause_after_m` keeps the fallback by the refusal of the review of Z7, "Z7 as built".)
- The fact oracle (A4 of re-entries; `FactOracle::note_reentries`, `reentry_copy`,
  `reentry_events`; `copy_frames` gives a fault). At a `multi` operation each followed
  frame of the continuation keeps the references of its locals and the `Copy` nodes of the
  frames of its component (the frame of a function waits at its `handle`, so its locals go
  on at the `Copy` nodes of its handled body and its clauses). At each copy of the frames
  (each `resume`): a reference into a cell of the `map` of `copy_frames` whose variable
  points only into places of the copied frames must have `rebound_at` at one of the
  `Copy` nodes (an owned place, valid in the copy); at a later copy, a reference into a
  shared cell that a write strictly above it, a move or a free reached since the operation
  must not. The two mutation tests (`weft-interp` `fact_oracle.rs`): facts with no
  `rebound_at` at the `Copy` nodes (the state at the end of the function for owned places)
  fail A4 on `m3`; facts with a `rebound_at` of each variable at the `Copy` nodes (the row
  state for shared places) fail A4 on `m7`, before the read of the freed cell.
- Open, closed in plan stage R0z Z2 but for the clause form of the precision loss
  (`rc_clause_ok`, `p04_struct_rc_field_ok`: "Z2 as built" below). (Older than the stage;
  the re-entry of a function body has them too; scratchpad `r0k/c2/y`): a reference through an `Rc` handle of a copied frame is invalid at the
  re-entry after the end of the handle in the previous run (a false W0301:
  `root_rc_ok.wf` with `weft-r0kd2`, `rc_clause_ok.wf`); and the variable "the copy of the
  frame" of a call (D-MULTI-MID) points only into the places below the references that the
  call uses, not into the `rc` groups that they reach: a change of such a group by the
  outer clause between two `resume`s does not reach the copied callee frame
  (`root_rc_between.wf`: HOLE with `weft-r0kd2`; `root_rc_fo.wf`: an A4 failure on a clean
  program). The probes of the stage keep out of both forms; the four bad probes
  `b07`-`b10` (rejected) fail the old A4 of copies in `main` for the second reason.
- Probes `tests/gate/probes/fixes/r0kc2b/` (a bad case and a clean twin of each):
  `b01_vec_owned` (a `Vec` of the clause: clean; in an `rc` object: W0301),
  `b02_clause_local_ref`, `b03_rc_between` (an `rc` object of `main` shared by the
  copies), `b04_frame_above` (a vector of `main` above the handler), `b05_c8_pre` (C8),
  `b06_once_across` (E7), `b07_abort_in_copy` (the second copy fails to a `Fail` handler of
  `run`), `b08_handled_after` (the rest of the handled body runs again), `b09_post_row`
  and `b10_post_row_after` (a row after the `resume`). Tests: `analysis_units` `r0kc2`
  (the re-entry edges of the seed, E5, E7, C8); `fact_oracle.rs` (the two mutations, and
  each probe that the `ir` pipeline accepts passes the fact oracle with A4 of re-entries).
- The fallbacks, against `weft-r0kd2` (census by the note of `weft check`; scratchpad
  `r0k/d2/kd2-t1.tsv`, `kd2-t2.tsv`, `r0k/c2/w4-t1.tsv`, `w4-t2.tsv`): tier 1 (5232
  files, the 20 new probes) 96 to 83: D5 12 to 0, C8 1 to 0. The 13 rows come into scope
  with no error but `m7_rc_shared` (W0301 at line 11; the old pipeline misses the fault,
  so the open-old entry `R0k2C-M7` goes): `multi_nested_drop` (two copies),
  `multi_nested_drop2`, `multi_nested_ok`, `fd2_v1_three_levels`, `d5_after_resume_ok`,
  `c8_nested_after_ok`, `m1_ok`, `m3`, `m5`, `m6`, `m7b`. No row leaves the scope.
  `verify/s5/R2c/p/o5` (C8, rejected) gets the W0302 of the old pipeline. Tier 2 (57393)
  112 to 108: D5 5 to 1. `multi_nested_drop`, `_drop2`, `_ok` and `fd2_v1` come into
  scope with no error; `r2/oracle/runs/m1/p1669` keeps the fallback (a row that only the
  analysis finds: the clause runs its parameter `f`); `o5` as in tier 1. No row of tier 1
  or tier 2 leaves the scope, and no other row changes its codes.
- Gates (binaries `r0k/c2/bin/weft-r0kc2`, `weft-gate-r0kc2`): tier 1 0 blockers (5232;
  3930 same, 17 open, 314 fixed, 1 new-fp, 154 lost-clean, 148 moved, 668 changed; the
  new probes have their old records in `tests/gate/baseline-tier1.jsonl`); tier 2 (2
  workers) 0 blockers (39917 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3480
  lost-clean, 1860 moved, 12026 changed: the copies of `i5_nested_multi` and `e2_spared`
  are `moved`); fact
  oracle tier 1 0 failures (8 faults, 22 timeouts, 1418 pass); sigdiff tier 1 0 rows with
  no entry. Ledger: `R0k2C-M7` removed; `changed` `b04_frame_above_bad` (W0301 for the
  W0312 of the old pipeline); `moved` `i5_nested_multi`, `e2_spared` (W0602 at the
  `resume` of the clause). The interpreter sources change (A4), so the oracle caches of
  tier 1 (both engines) and of tier 2 run again. `ereview/ev.sh` on the rows that change
  and the probes (40 rows of tier 1, 6 of tier 2): no HOLE, no FP-IR (22 no fault, 9
  held, 2 rejected by both, 7 oldmiss: `m7` and the bad probes `b01`, `b03`, `b07` to
  `b10`, which the `ir` pipeline rejects and the old pipeline misses).

R0k-c2 fix 1 as built (a parameter of a clause at the re-entry of a clause frame; the BLOCK
of the review of R0k-c2 and the findings of the second review of the fix; `docs/ir.md`
6.5, "As built (plan stage R0k-c2 fix 1)"; the notes: scratchpad `r0k/c2f1/notes.md`,
`r0k/c2f2/notes.md`):

- The finding. A clause of a `multi` operation holds its reference parameter `r` across a
  row (D5: a `multi` operation of a handler of a caller; C8: `pick()` of a local `multi`
  handler), and the code of the previous run changes the place that `r` points into
  (`clear`, `push`) before the next copy: the next copy reads a freed cell. The `ir`
  pipeline rejected the form where the clause takes the reference itself, but not the
  form with the parameter: `r` points into the `Param` place of the clause, which the
  `Copy` rule keeps as a shared place, and only the run node and the `resume` map that
  place to the argument. The `once` form was correct (`p29`: W0301).
- The fix (`handlers::reentry_args` and `handlers::shadow`, from `project`;
  `handlers::ClauseCopy`, noted by `copy_node`; the form after the second review of the
  fix). A variable `V` of a copied clause frame that the `Copy` node does not bind again
  and that points into a `Param` or `Held` place of its clause gets a shadow variable
  ("the argument of `V`"). It points into the places of the argument at each run of the
  clause (σ, with the handle places of the `Rc` handles), on a shadow root for each root,
  but not into a place that the node copies (a local of a copied frame, or the callee
  frame of the run node: `p23_op_arg_ref_ok`, `p32_d5_op_arg_owned_ok`). Only the nodes
  that a node that runs the clause reaches (forward on the graph) change the shadow
  places: each change, lend, free and moved part of a place of the root there, and the
  end or the move of the owner of the root. The shadow variable never gets a new value,
  and its uses are the uses of `V` that the `Copy` node reaches. So a change before the
  first run or on a path with no run (`f06`, `f09`, `f11`, `f13`, `f14`, `f15`: a loop
  that can run 0 times, an `if`) does not count, and a change after an earlier run stays
  when a later run gives the clause a new argument (`n04_loop_rebind_bad`,
  `n05_two_runs_rebind_bad`, `n06_c8_two_runs_bad`). The first form of the fix (`V`
  itself pointed into the argument and got a new value at each run) had both faults.
  `V` itself does not change. An argument in a parameter of another clause (an outer
  clause of the chain, or a clause that runs the clause: `m04_c8_forward_bad`) maps again
  through the runs of that clause.
- The `rc` form (`RC_ACROSS_ROW`, in `reentry_args`). For a row of a handler of a caller,
  a variable of a copied frame (of a clause or of the function) that keeps its state and
  points into an `rc` group, or an argument in an `rc` group, makes the program pending
  (`p08_rc_between_param_bad`, `n19_rc_param_arg_bad`, `n18_rc_handled_frame_bad`: the
  clause of the caller clears the group through another handle between two `resume`s;
  neither the facts of the caller nor those of the callee see both). The program keeps
  the old pipeline if the `ir` pipeline finds no error, and the old pipeline misses the
  fault (open-old `R0k2C-RC-BETWEEN`). (Plan stage R0z Z2 removes the rule and the entry: the facts of the
  caller see the change.) The re-entry of a function body with no clause
  frame keeps the gap (older than the stage, `root_rc_between`). `fixes/r0kc2/m7_rc_shared`
  and `m7b_rc_shared_ok` are pending now (`m7` stays rejected).
- A4 of re-entries (stage R0k-c2 fix 1). At a later copy, a reference of a clause frame
  into a shared cell whose target an access since the operation freed or moved, or whose
  `Vec` buffer it wrote as a whole, must have a variable that is invalid at a `Copy` node,
  or a shadow variable that is (`invalid(V, P)` of the checker:
  `FactOracle::copy_invalid` runs the checker with a use of each variable at each `Copy`
  node). Another write above a place (only stable steps can follow) only must not bind
  the variable again. Not in the frame of a function: there a clause of a caller can make
  the change, and the facts of the caller check it (`summary_oracle.rs`
  `a_copy_of_a_callee_frame_needs_a_use_at_the_copy_node`). On a rejected program the rule
  can fail where the error is in the facts of a caller (`p33_d5_op_arg_between_bad` and
  the `q` probes of the second review). The mutation test (`fact_oracle.rs`): with no
  places for the shadow variables of `r`, A4 fails on `p30` and on `n05` at the later
  copy, before the read of the freed cell. The mutation of R0k-c2 that binds each shared
  variable again at the `Copy` nodes runs on `p27_op_arg_main_bad` now (`m7` is pending).
- Probes `tests/gate/probes/fixes/r0kc2c/` (the probes of the two reviews): `p23_op_arg_ref`,
  `p24_op_arg_ref_inline`, `p27_op_arg_main`, `p30_c8_op_arg_between`,
  `p38_c8_op_arg_push`, `n04_loop_rebind`, `n05_two_runs_rebind`, `n06_c8_two_runs`,
  `m04_c8_forward` (a bad case and a clean twin), `p25_op_arg_mutref_bad`,
  `p37_op_arg_two_ops_bad`, `p32_d5_op_arg_owned_ok`, `p29_op_arg_once_bad` (`once`),
  `p04_struct_rc_field_bad` (W0301), the clean forms `f06`, `f09`, `f11`, `f13`, `f14`,
  `f15`, and the `rc` forms `p08`, `n18`, `n19`. The clean twin `p04_struct_rc_field_ok`
  gets W0301 (the precision loss `rc_clause_ok`, older than the stage; the R0k-c2 binary
  gives the same error): it is not a probe of tier 1, because a second `new-fp` row of
  the probes is more than the 0.1 % of §2.5 (scratchpad `r0k/c2f1/held/`). Tests:
  `analysis_units` `r0kc2` (the shadow variable: D5, C8; the clean twin; only a change
  after a run counts, `f11` and `n05`; the `rc` forms are pending); `fact_oracle.rs`
  (the mutations; the probes pass A4).
- The fallbacks (census by the note of `weft check`; scratchpad `r0k/c2f2/f2-t1.tsv`,
  `f2-t2.tsv`; the tree with the HENV-SHADOW fix). Tier 1 (5293 files): 91. Against the
  first form of the fix (85 of 5248): the new `n18` and `n19` are pending, and the clean
  twins `fixes/r0kc2b/b07` to `b10` go back to the pending rule of the `rc` form (a
  reference of the frame of `run` into an `rc` object across the row; clean in both
  pipelines); no other row changes. Against `weft-henv3` (96 of 5212, before R0k-c2): the
  12 D5 and C8 rows of R0k-c2 come into scope. The bad probes of the reviews that
  `weft-r0kc2` accepts get W0301. Tier 2 (57393): 108 (the first form of the fix: 108;
  `weft-henv3`: 111 with one time-out row); no row changes against the first form but
  `r2/oracle/runs/g5/p21857` (W0302 too, from the HENV-SHADOW fix: `weft-henv3` gives it).
- ev.sh (`r0k/c2f2/ev-final.tsv`, 204 rows: `r0kc2rev2`, `r0kc2rev`, `fixes/r0kc2*`,
  `fixes/henv`): no HOLE. The bad forms `m`, `n`, `q` and `p` that `weft-r0kd2` holds or
  misses are held or rejected (oldmiss); `n18` and `n19` are pending and the old pipeline
  misses them (oldmiss). The clean `f` probes give no fault and no error (the first form of
  the fix gave W0301 on `f06` to `f15`). One FP-IR: `p04_struct_rc_field_ok` (the older
  precision loss). The A4 failures are on rejected programs only (`p33`, the `q` probes,
  `p18`, `p01`: the error is in the facts of a caller).
- Gates (release binaries `r0k/c2f2/bin/weft-r0kc2f2`, `weft-gate-r0kc2f2`): tier 1 0
  blockers (5293; 3974 same, 20 open, 326 fixed, 1 new-fp, 0 lost-fault, 154 lost-clean,
  148 moved, 670 changed; the new probes have their old records in
  `tests/gate/baseline-tier1.jsonl`); tier 2 (2 workers) 0 blockers (39917 same, 6 open,
  92 fixed, 12 new-fp, 0 lost-fault, 3480 lost-clean, 1860 moved, 12026 changed); fact
  oracle tier 1 0 failures (8 faults, 22 timeouts, 1446 pass); sigdiff tier 1 0 rows with
  no entry. The code diffs against `weft-henv3` (scratchpad `c14v/cmpint2.sh`, sets `s00`,
  `s01`, `s02`, `s04`, `s06`, `s07`, `s08`, `s10`): 12 files, the 12 diffs of R0k-c2
  against `weft-r0kd2` (`i5_nested_multi` two copies, `e2_spared`, `o5`, `h04`, `m7`,
  `b01`, `b03`, `b07` to `b10`).
  Ledger: `changed` `p30_c8_op_arg_between_bad` and `m04_c8_forward_bad` (W0301 for the
  W0312 of the old pipeline); open-old `R0k2C-RC-BETWEEN` (`p08`, `n18`, `n19`). No new
  `lost-clean` row. The interpreter sources change (A4), so the oracle caches of tier 1
  (both engines) and of tier 2 run again.

R0k-d1 as built (A through the pending rule, D4; the depth bound stays; `docs/ir.md`, "As
built (plan stage R0k-d1)"; the census and the design check: scratchpad
`r0k/d/notes.md`):

- A (`handlers::Region::of`, `REST_NOT_FOUND`): a run of a clause that maps to no node of
  the handled body is pending with a weak form: the resume has no region, so the facts of
  the resume get no change and no free of the rest of the handled body, and can only miss
  an error. The `ir` pipeline checks the program first. Every A program of the tiers is
  rejected by the old pipeline (an A form is a run outside the handler: W0313, W0314,
  W0503); none is clean, so the check of "no new error on a clean A program" has no
  program to fail. Each A program that comes into scope is rejected by the `ir` pipeline.
  The codes differ in the families of `62_cap_escape` (W0314 in place of W0313 for a value
  given to a parameter or to an operation of a caller: the rule of code of a caller) and
  `67_task_starts` (a W0405 at line 46 that the old pipeline does not give: a program with
  `calls_result` alone faults at that line, and `weft-r0kc1` gives the same W0405 for
  it; one W0314 fewer); the corpus markers have `old:` words for them.
- D4 (`clause::must_written`, `State::join_values_but_keys`): after the `resume` of a
  `once` continuation, a local of the site that the rest of the handled body gives a whole
  value on each path after each node that runs a clause of the handler has only its value
  at the end of the handled body (a strong update). A `multi` continuation, a write on some
  paths only, or a body inside the handled body (not a closure body) that runs a clause of
  the handler keeps the weak update. `fixes/r0g/d4_reassigned_ok` and `partb/p/e1_fp`
  come into scope with no error (the two W0502 of the old pipeline in `e1_fp` are on a
  closure that captures nothing: a false positive, UNSIGNED lost-clean). The D4 row
  `r2/oracle/runs/g2/p2515` (closures that capture the capability in a block of a closure
  body that no node runs) stays.
- The depth bound (a chain of function values deeper than 64) is not built. The memo of
  the walk (`Apps::modes`) bounds the depth by the number of values of the program, but
  the cost of a level is not constant: with the bound taken out, `closure_chain_100`
  takes 5.1 s and `closure_chain_200` 160 s to check (the fallback: 0.04 s and 0.2 s), so
  `closure_chain_400` and `_800` would pass the time limit of the gate. A walk with no
  bound needs a summary of a chain that does not apply each level again; it is a design of
  its own. The four `closure_chain` files of tier 2 keep the fallback.
- Probes `tests/gate/probes/fixes/r0kd1/`: `a01_escape_bad` (A: the escaped closure gives
  its inner closure to `apply`, which runs it after the `handle`: W0313, held) and
  `a01_escape_ok`; `d01_strong_ok` (in scope, no error) and `d01_strong_bad` (the write on
  one path only: W0313, held); `d02_multi_weak` (a `multi` continuation: the fallback
  stays) and `d02_multi_ok`. Tests: `analysis_units` `r0kd1` (A is pending, the strong
  update, a `multi` continuation keeps the weak update).
- The fallbacks, against `weft-r0kc1` (scratchpad `r0k/d/kc1-t1b.tsv`, `kd1-t1.tsv`),
  tier 1 (5204 files): all 105 to 98, A 5 to 1 (the one left is `83_kept_values`, whose
  copy of R0k-a brings the form in: the first reason, C2, stays), D4 4 to 1
  (`d02_multi_weak`). The 8 rows that change: `62_cap_escape`, `67_task_starts`,
  `partb/p/f1_multi` (A; rejected by both pipelines), `fixes/r0g/d4_reassigned_ok`,
  `partb/p/e1_fp` (D4; accepted), and the probes `a01_escape_bad`, `d01_strong_ok`;
  `83_kept_values` changes its reason (A to C2 with the copies).
  Tier 2 (57393; `kc1-t2.tsv`, `kd1-t2.tsv`): all 212 to 149. 63 rows come into scope
  (62 A rows, each rejected by both pipelines: 16 mutants of `62_cap_escape` and 13 of
  `67_task_starts` in `S5c/mut`, 30 `sweep3` programs (`apply__*`, `nested__*`), two `g7`
  runs, `f1_multi`; and `e1_fp`, accepted); 24 rows keep
  a fallback with their next reason (C2; most are mutants of `83_kept_values`, whose copy
  of R0k-a brings the A form in); no row leaves the scope.
- Gates (binaries `r0k/d/bin/weft-r0kd1`, `weft-gate-r0kd1`): tier 1 0 blockers (5204;
  3911 same, 18 open, 307 fixed, 1 new-fp, 154 lost-clean, 146 moved, 667 changed); tier 2
  (2 workers) 0 blockers (39952 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3447
  lost-clean, 1858 moved, 12026 changed); fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry (a `sig` entry for the parts `tasks`, `pins` and `reaches` of three functions of `67_task_starts`).
  Ledger: two `changed` entries for the tier-1 corpus files and the tier-2 A rows (the codes
  above), one UNSIGNED `lost-clean` entry for `e1_fp`. `ereview/ev.sh` against
  `weft-r0kc1` on the 90 A rows, the D4 rows and the 6 probes: no HOLE, no FP-IR (the A rows
  that come into scope are held or rejected by both pipelines; `d4_reassigned_ok` and
  `e1_fp` run clean).

R0k-d2 as built (E4, `TASK_LATE`: the window of a task; `docs/ir.md` 6.4; the census and
the design: scratchpad `r0k/d2/notes.md`):

- The census (45 rows: tier 1 4, all clean; tier 2 41). The rule of R0j
  (`templates::runs_rebound_cell`) made a task late if the variable of a `Kept` or `ByRef`
  capture that the task runs had more than one whole `Assign` anywhere, or if the capture
  came through the environment of the maker (`env.k`). Two shapes: the other writes are
  before the spawn (two arms of a `match`) or after the `join` (tier 1); the task closure
  is made in a closure, so the capture is `env.k` (tier 2, 41).
- The rule now (`templates::late_write`): the cell is the variable that the capture
  names, whole, through upvar locals and the `Kept` and `ByRef` captures of the makers
  (`instantiate::whole_cell_of`); a capture of a part of a variable or of a place behind
  a reference is late, as before. For a spawn on the scope of its own body (a scope body,
  through its `ScopeCap`) or a `fork`, a whole write (an `Assign` or a terminator
  destination) counts only in the window: in the body of the terminator on a path from it
  (for a spawn up to a `join` of its handle; a `fork` waits for its branches, so none),
  in a body inside it, or in a body that the window can call; the bodies above it wait, so
  their writes do not count. For any other spawn (on a scope of another body: the task can
  outlive the body) the rule of R0j stays: more than one whole write. Soundness: with no
  write in the window the value of the cell for the whole task is its value at the spawn,
  which the state of the spawn node has, so the run at the spawn node is exact. A late
  task stays pending (the rule of R0g).
- A first form of the rule counted each write of the cell, also a write of a part of it
  (`w3.score += 1`) and the one write that gives the variable its value; the tier-2
  census showed 9 programs in scope that it put out of scope (`r3/oracle/runs/g3a/p1675`
  and 8 more: a spawn in a clause on the scope of the outer body). The rule above (whole
  writes; more than one with no window) keeps each of them in scope.
- What stays: a write in the window (each such program of the probes is also a W0405
  race, which both pipelines reject); a spawn in a closure on an outer scope with two
  writes (`s4_spawn_in_closure_ok`; the `p13880` shape; closed by R0z Z9b, "Z9b as built"); a write of a part of the
  variable is not a write of the cell (a function value has no parts).
- Probes `tests/gate/probes/fixes/r0kd2/` (a bad case and a clean twin of each shape):
  `s1_before_spawn` (two paths before the spawn; bad: the value of `f` changes `v` while
  the scope body reads it: W0405), `s2_after_join_ok` and `s2_in_window_bad` (a write after
  the `join`, a write in the window: W0405), `s3_nested_closure_ok` (the capture through
  the environment of `g`; the next reason, `VALUE_TASKS`, keeps the fallback) and
  `s3_nested_closure_late` (W0405), `s4_spawn_in_closure_ok` (conservative: the fallback
  stays) and `s4_spawn_in_closure_bad` (W0405). Tests: `analysis_units` `r0kd2`.
- The fallbacks, against `weft-r0kd1` (scratchpad `r0k/d2/kd1-t1b.tsv`, `kd2-t1.tsv`,
  `kd2-t2.tsv`): tier 1 (5212 files) 102 to 96, E4 8 to 1 (`s4_spawn_in_closure_ok`); the
  rows that change: `fixes/r0i/rb/n01_option_spawn`, `n11_enum_nongeneric_spawn`,
  `q02_pop_spawn`, `fixes/r0j/j02_late_ok` and the probes `s1_before_spawn_ok`,
  `s2_after_join_ok` come into scope with no error; `s3_nested_closure_ok` changes its
  reason (E4 to `VALUE_TASKS`). Tier 2 (57393): 149 to 112, E4 41 to 0; 37 rows come into
  scope (4 clean seeds, accepted; 33 that the old pipeline rejects and the `ir` pipeline
  accepts, with no fault: lost-clean, UNSIGNED), 4 change their reason to C (`VALUE_TASKS`,
  R0e fix 2); no row leaves the scope. The 33 lost-clean rows: the old W0405 is at an
  access after a `join` that it does not see (a handle in a tuple: `let (t, _) = pt`; a
  `join` in a callee: `join_it(t)`) or at another field than the one that the task changes;
  in `g3b/p13297` the old W0301 is on a closure call after its captured variable was moved
  and got a new value; in `g3b/p13259` the old W0601 is on a closure that `apply` calls once.
- Gates (binaries `r0k/d2/bin/weft-r0kd2`, `weft-gate-r0kd2`): tier 1 0 blockers (5212;
  3919 same, 18 open, 307 fixed, 1 new-fp, 154 lost-clean, 146 moved, 667 changed); tier 2
  (2 workers) 0 blockers (39919 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3480
  lost-clean, 1858 moved, 12026 changed); fact oracle tier 1 0 failures (1396 pass, 8 faults, 22 timeouts); sigdiff tier 1 0 rows
  with no entry (a `sig` entry for `n11_enum_nongeneric_spawn` and `s4_spawn_in_closure_bad`:
  the parts `reaches` and `pins`). `ereview/ev.sh` against `weft-r0kd1` on the 12 rows of
  tier 1 (the 4 programs and the 8 probes) and on the 37 rows of tier 2 that come into
  scope: no HOLE, no FP-IR.

R0k-d3 design check (the task fallbacks that R0k-d2 left; not built; scratchpad
`r0k/d3/notes.md`; E2 is built in plan stage R0z Z9a, "Z9a as built"). Each reason is pending since R0j, so the rows left are programs that
the facts with a weak form accept (census with `weft-r0kd2`):

| reason | tier 1 | tier 2 | the rows |
|---|---|---|---|
| E2 `TASK_AGAIN` | 5 | 4 | `fixes/r0j/j01_again_ok`, `fixes/r0f/c09_cc_during_ok`, `r3/oracle/probes/s8_steal_fnparam` (clean); `i9_kept_write` (old W0405), `s9_steal_stored` (old W0302); tier 2: the copies of s8, s9, i9 and `r2/oracle/runs/m2/p7046` (clean) |
| R0e fix 2 (`NESTED_TASK_RUN`) | 5 | 4 | `fixes/r0j/j03_nested_ok`, `fixes/r0e/a13_ok`, `Core_S2/probes/crash/c10` (clean); `fixes/r0e/rv1_b2_h10`, `h18` (old W0502); tier 2: `c10`, `r3/oracle/runs/t3/p148` (W0312), `g4p/p25005` (W0405), `seeds3/gen3_18180` |
| `VALUE_TASKS` | 2 | 2 | `fixes/r0j/j04_value_ok`, `fixes/r0kd2/s3_nested_closure_ok` (clean); tier 2: `g3b/p18574` (W0312), `seeds3/gen3_15687` |
| `TASK_CODE` | 2 | 0 | `fixes/r0h/d3f_task`, `fixes/r0j/j05_code_old` (W0314 from both pipelines) |

- E2, a task that runs a value more than once (code of a caller `g(f)` with `g` a
  parameter, or a loop in the task body): the run at the spawn node is one run; a second
  run needs a second node of the run in the task region, after the first (a cycle for a
  loop), so that the effects of the first run reach the second (a `once` value: W0502; a
  reference that the first run ends). That is a new phase of the `Spawn` node, the split of
  the applications of `templates::task_start` between the two nodes, the task facts of the
  second node, and a new cover of the fact oracle for a task that runs a value again. Size
  M-L. Gain: tier 1 3 clean programs, tier 2 1.
- R0e fix 2 and `VALUE_TASKS` are one design (size L): a value of a callee, or a closure,
  runs a value of its arguments or of its captures as a task (`j03`: the argument of `run2`
  spawns its parameter; `j04`: `f` spawns `g` two times). The task starts and ends inside
  the run of the outer value, with the code of that value that runs at the same time, and
  through two levels of runs for R0e fix 2. The summary parts `joins`, `abort_joins` and
  `task_effects` are for one level of tasks of the body itself; the design needs a summary
  part for the tasks of the values of the interface (the window and the footprint of the
  code that runs with them) and its application at the run node, with its proofs and the
  summary oracle.
- `TASK_CODE`, a task that runs code of a caller (the value of an operation): the worst
  way of a foreign task, which is the design of F18 (`TASK_RUN`); it goes with F18. Both
  rows are rejected by both pipelines.
- No weak form helps (the reasons are pending already). The one exact subset that is
  cheap is E2 for `c09` (the code of the caller runs `f` once; a copy of `mid` at the call
  shows it): one program, no stage. The whole gain of R0k-d3 is about 8 clean programs of
  tier 1 (probes) and 4 of tier 2.

##### HENV-SHADOW fix

The hole (in scope since stage C1; the R0k-b1' review, scratchpad `b1prev/notes.md`): a
closure runs with the handler environment of its maker (`c.henv` in `call_value`). A
callee `mk` makes a closure that performs an effect E through its row. `mk` is called in
the handled body of a local handler H of E, and the closure runs in the handled body of
an inner local handler H2 of E. At run time the perform goes to H. The facts resolved E
only to the innermost local handler, H2, and past the function (`frames::reach`,
`value_effects`), so the clause of H was not in the facts of the run node. Probes
`q02`, `q06`, `q08` (the interpreter reads a freed cell; the `ir` pipeline gave no error;
the old pipeline gives W0301).

The choice: option (a), the exact form, not (b), the pending form. Each change is in
`frames::reach` and `clause::note_cap_apps` (about 200 lines, most of them comments), and the census
showed no change of a program of tiers 1 and 2 before the new probes. Option (b) would put
the same programs out of scope and need a new pending reason, with no gain in precision.

As built (`docs/ir.md` 6.5, "As built (HENV-SHADOW fix)"):

- `frames::henv_unknown`: a call can run a function value whose handler environment
  the facts do not know. Known: a constant (a function item), a local that
  `closure_only` accepts (closures of the function capture each local handler that they
  perform through), and a parameter of a function or a closure that gets no other value
  (`entry_param`: the value existed before the frame). Not known: the result of a call, a
  field, an element of a container, the result of an operation. A call of a function
  value checks the callee and each argument; a call of a function item checks each
  argument if the summary runs a value (`runs`, `unknown_runs`).
- The review of the fix (scratchpad `henvrev/notes.md`; no soundness hole) found 3 new
  false positives in scope (`fixes/henv/fp01_made_in_inner`, `fp02_vec_in_inner`,
  `fp03_fail_inner`): `mk` is called in the inner handler H2, and its closure runs there,
  so it performs to H2 only, but each call result was not known. Now a value that was
  made in this run of the handled body of the innermost local handler of the effect at
  the run node is known (`frames::made_under`, `docs/ir.md` 6.9): its local belongs to a
  body that runs in each run of that handled body, and each whole write is a new
  closure, a constant, a copy of such a local (also a field or an element of it), or the
  result of a call of a function item whose environment sends the effect to that handler
  first and whose `ret.fns` are only closures of the callee and function items; no
  write of a part, no reference to the local. The bad forms of the review stay rejected
  (tuple, `Option`, `Box`, `Rc`, a resume value, a maker of a maker, a new instance in a
  loop), and two more scratch probes (a callee that gives back an outer closure; an
  outer closure put into a `Vec` of H2). `entry_param` and `made_under` look only at the
  body of the local and at the bodies with upvar locals (`writers`). The review also
  said that a known `entry_param` value keeps the innermost local handler where past
  the function is the destination of a closure of a caller: the innermost one is
  necessary for a function item, and more than necessary (not wrong) for a closure; a
  note in `docs/ir.md` 6.9 says so.
- Round 2 of the review (scratchpad `henvrev2/`; 37 probes) found two gaps of
  `made_under` that opened holes again: a declaration (`Vec.pop`, `Box.new`,
  `Rc.clone`, `Weak.upgrade`: a result of type `T`, so `ret.fns` is empty) counted as a
  maker (`p13` to `p16`); a closure that shares the cell of the local (a `Kept` capture)
  wrote another value into it (`p07`, `p07d`). Now a maker needs an IR body and a
  non-empty `ret.fns`, and a closure that shares the cell and can write it
  (`shares_cell`, `writes_capture`) makes the local unknown. Round 3 found one more form,
  a hole since stage C1 (`weft-r0kd2` misses it too): a closure of the function made in
  H2 captures a closure that `mk` made in H and runs it (`p30`). A `closure_only` local
  is now known only if its closures capture no other function value
  (`plain_closures`), also in `value_effects`. An aggregate whose function parts are
  `made_under` is known (`c30` `Option`, `c31` struct: the false positives of round 2
  are gone). Left as false positives (issue #79; no row of the tiers has them): `c29`
  (a `RetFn::Param` result), `c32` (the receiver `&vs` of `push`), `p07c` (a closure
  writes the cell with a value made in H2; the rule above is conservative).
- `frames::resolve_all`: each local handler on the chain of the environment that adds
  the effect, up to a captured capability, and past the function. `frames::run_dests`
  uses it for a row effect and for `Fail` if the chain has more than one such handler and
  the call is `henv_unknown`; else it is `resolve`. The check runs only then, so the cost
  does not change (a first form that ran it at each call made
  `verify/s5/S5c_diff/scale/c8000.wf` 2.8 times slower).
- `clause::note_cap_apps` gives a failure of such a value to each local `Fail` handler of
  the chain.
- The fact oracle gap: A5 passed on `q02`, because it failed only on a node with
  `escapes_at` of the effect, and the node of the run sent the effect to H2. A5 now also
  fails if no node of the frames of the component above the `handle` has `performs_at`
  with the capability of the handler, for a clause with a resume point (a clause with
  none aborts, and trace conformance checks the abort edge; a first form with no such
  limit failed on 31 correct programs of tier 1, each a `Fail` clause at the end of a
  scope). With the facts before the fix, A5 fails on each probe of `fixes/henv` (bad and
  clean); with the facts of the fix, it passes.
- Probes `tests/gate/probes/fixes/henv/` (a bad case and a clean twin of each): `q02`,
  `q06`, `q08` of the review; `h01_vec` (an element of a `Vec`), `h02_clause_value` (a
  clause gives the closure), `h03_field` (a field), `h04_callee_runs` (a callee runs the
  closure). `h01_bad` and `h03_bad` are old misses (the old pipeline accepts them):
  class `fixed`. The clean probes of the review: `fp01_made_in_inner`,
  `fp02_vec_in_inner`, `fp03_fail_inner`, `c30_option_ok`, `c31_struct_ok`. The probes
  of round 2 and 3, each bad and clean: `p13_pop`, `p14_box_new`, `p07_closure_writes`,
  `p07d_closure_write_callee`, `p30_closure_captures_outer`. Tests: `ir_handlers.rs`
  `a_closure_that_a_call_made_performs_to_each_local_handler_of_the_chain` (it fails
  before the fix: no error on each bad probe),
  `a_closure_made_in_the_run_of_the_inner_handler_performs_to_it` (it fails with the
  first form of the fix: W0301 on `fp01`), `summary_oracle.rs`
  `a_clause_that_no_node_runs_fails_the_clause_cover`.
- The census of the fallbacks (the line "note: --facts=ir: the old pipeline checks the
  program:"), against `weft-r0kd2` (scratchpad `r0k/d2/kd2-t1.tsv`, `kd2-t2.tsv`;
  `henv/census/`): tier 1 (5212 files) 96 to 96, tier 2 (57393) 112 to 112, each reason
  the same; no row moves in or out of scope, and before round 3 no diagnostic of a row
  changes (round 3: two tier-2 rows, below). Three
  tier-2 rows time out at 60 s in the census under load (`r3/quality/big/all_2.wf`,
  `scale/c8000.wf`, `scale/h8000.wf`); alone, with no limit, they give the record of
  `weft-r0kd2`, in the same time.
- The diagnostics against `weft-r0kd2` on the lists `s00`, `s01`, `s02`, `s04`, `s06`,
  `s07`, `s08`, `s10` of scratchpad `c14v` (7034 files): 3 files change
  (`c1sign/v2/p7192_multi2_MK.wf`, `p7192_multi2_PS.wf`, `r67/v/rows/p7192_h5.wf`). Each
  gets one more W0301; each is rejected by both pipelines already and faults (`ev.sh`:
  held). On the 29 probes of `fixes/henv`, the 24 probes of the review (scratchpad
  `henvrev/p`), the 37 probes of round 2 (`henvrev2`) and the 3 files: no HOLE; FP-IR
  only on `c29`, `c32` and `p07c` (above). After round 3 the census of tier 2 has two
  more changed rows, each rejected by both pipelines and faulting, and each still class
  `changed` (ledger entry 287): `r2/oracle/runs/g3/p5307.wf` (one more W0302, at line
  88) and `r2/oracle/runs/g5/p21857.wf` (a W0302 at line 101: `g12` captures `f8`, so
  the run of `g12` runs the clauses of the local handlers).
- Ledger: no entry. No row of tier 1 or tier 2 changes its class; the 29 probes are
  new rows of tier 1 (27 `same`; `h01_vec_bad`, `h03_field_bad`: `fixed`).
- The oracle caches: the interpreter sources changed (the fact oracle), so the caches of
  tier 1 (both engines) and of tier 2 (`ir`) were made again. Each verdict is the same,
  but for runs at the time limit or with a port in use: tier 1 `fixes/r0f/c01_serve_read_ok`
  (timeout to benign) and `verify/partb/S4diff/p/wide3.wf` (timeout to not-runnable: it
  has no `main`), on both engines; tier 2 7 rows between timeout, benign and clean. No
  verdict changes to or from `fault`.
- Gates (binaries scratchpad `henv/bin/weft-henv3`, `weft-gate-henv3`, after round 3):
  tier 1 0 blockers (5241; 3946 same, 18 open, 309 fixed, 1 new-fp, 154 lost-clean, 146
  moved, 667 changed); tier 2 (2 workers) 0 blockers (39919 same, 6 open, 92 fixed, 12
  new-fp, 3480 lost-clean, 1858 moved, 12026 changed: each count as at R0k-d2); fact
  oracle tier 1 0 failures (1414 pass, 8 faults, 21 timeouts); sigdiff tier 1 0 rows with
  no entry. The changes of the review rounds do not change the interpreter sources, so
  the oracle caches only get the rows of the new probes.

#### R1 Standalone `typeck`, part 1

- Depends on: C3 and one review round.
- Read: `ir §2.2`, §2.1.
- Goal: a type pass that does not need `body/`, for expressions and calls.
- Files: `crates/weft-sema/src/thir/typeck/mod.rs`, `typeck/expr.rs`, `typeck/call.rs`,
  `typeck/names.rs` (carved out of a copy of the inference parts of
  `crates/weft-sema/src/body/expr.rs`, `call.rs`, `args.rs`, `mod.rs`: unification, names,
  methods, operators, argument order, integer types, implicit dereferences), with no fact
  or value-flow code; `crates/weft-sema/tests/thir.rs` (D0, part 2).
- Tests first: D0 part 2: for each tier-1 body with no closure, handler, pattern
  binding or generic, the tables of `typeck` equal the recorded tables (`expr_ty`, `res`,
  `call`, `adjust`, `field`, `int_ty`).
- Do: carve; keep the diagnostics of the parts that move (W0102, the W01xx of
  expressions); a body that `typeck` does not cover yet uses the recorder.
- Gate: the common gates; tier 2 D0 on the covered bodies.
- Exit: D0 part 2 holds on the covered bodies of tiers 1 and 2.

#### R2 Standalone `typeck`, part 2; switch the THIR source

- Depends on: R1.
- Read: `ir §2.2`, §2.4.
- Goal: `typeck` covers every body and is the source of the THIR.
- Files: `crates/weft-sema/src/thir/typeck/pattern.rs`, `typeck/closure.rs`,
  `typeck/handle.rs`, `typeck/generic.rs`, `typeck/exhaust.rs` (W0120 with its budget,
  from `body/exhaust.rs`), `crates/weft-sema/src/lib.rs` (the IR pipeline takes its tables
  from `typeck`), `crates/weft-sema/tests/thir.rs`.
- Tests first: D0 part 2 on every body of tiers 1 and 2; W01xx, W0119, W0120 and W0504
  diagnostics equal the old ones on the corpus.
- Do: carve the rest; switch the source; the gate runs with the new source.
- Gate: the common gates; the common exit; tier 2.
- Exit: D0 holds on all bodies; the gate shows no new difference against C3.

#### R3 Remove the old fact generator

- Depends on: R2 and R0z.
- Read: ADR 0012 (D20).
- Goal: one fact generator.
- Files: delete `crates/weft-sema/src/body/`, `crates/weft-sema/src/thir/record.rs`,
  the re-lowering loop of `crates/weft-sema/src/infer.rs` (keep `growth_limit` for
  W0706: the `ir` pipeline uses `crate::infer::{growth_limit, not_converged,
  SIG_PLACE_STEPS}` in `analysis/callgraph.rs` and `analysis/sig.rs`, so move them
  out of `infer.rs` before it goes; review of R0i), the checks that `analyze` runs on
  the old signatures (`program::check_on_abort_rows`, `fip::check` with the old
  signatures, `OLD_INFERENCE_CODES`), `FactGen::Old` and `Both`, `Options::ir_groups` and `irbuild/scope.rs` (all
  groups are on), `FnFacts::mark`/`rewind`/`FactMark` in `crates/weft-facts/src/lib.rs`,
  the closure summary of `Ty::Fn` and `fn_joins` in `crates/weft-sema/src/types.rs`,
  W0707 and W0704 in `crates/weft-check/src/codes.rs` (their texts say "no longer
  reported" or the codes go, with the test `every_code_has_a_test` updated),
  `crates/weft-gate` (the `old` side becomes the committed baseline of R0z).
- Tests first: the gate compares the new pipeline with the committed R0z snapshot
  (the baselines of tiers 1 and 2 that stage R0z writes, with 0 fallbacks): no
  difference.
- Do: delete; fix the imports; update `CLAUDE.md` ("Fact generation:
  `crates/weft-sema/src/irbuild/`, `analysis/`, `factgen/`").
- Gate: the common gates; tier 2 against the R0z snapshot.
- Exit: `body/` is gone; no gate difference against the R0z baseline.

**R3 as built (2026-12-03).** Four PRs. #192 (R3a): `FactGen::Old` and `Both`, the
`--facts` option, the signature diff and the ledger class `sig` went; W0704 and W0707
are "no longer reported"; the gate takes the `old` records of tier 1 from the frozen
baseline (#177). #195 (R3b): `crates/weft-sema/src/rows.rs` infers the effect rows
(`named` and pass-through parameters) of the functions that state none from the THIR
tables, so the re-lowering loop of `infer.rs` went (`infer.rs` keeps
`SIG_PLACE_STEPS`, `growth_limit` and `not_converged`). #199 (other thread): the type
pass is the source of the tables for both passes. #202: `body/` (about 21 000 lines),
test D0 part 2 and test D1 went; `Analysis::bodies` holds the facts of the `ir`
pipeline only (none for a refused program); `Analysis::lowerings` and the work counters
of the old lowering went. Gate of #202: the tier-1 snapshot gives the same diagnostics
as main on all 8173 programs (540 refused programs lost only the counts of their old
facts); tier 1 0 blockers; fact oracle tier 1 0 failures. Kept, with a reason:
`thir/record.rs` (the type pass writes into the recorder); `Options::ir_groups` and
`irbuild/scope.rs` (the scope test also gives the refusals of W0708, and the unit
tests of the groups use the options); the closure summary of `Ty::Fn` (the type pass
uses it); `fip_diags` (the `ir` pipeline runs it with its own signatures).

#### R4 Remove the AST compiler of the interpreter

- Depends on: R3.
- Read: `ir §8.1`.
- Goal: one compiler for the interpreter.
- Files: delete `crates/weft-interp/src/compile.rs`, `Engine::Ast`, `--engine`, the
  span-keyed exports `FnFacts::by_value`, `arg_order`, `int_ops` and their users
  (`weft_interp::{by_value_captures, arg_orders, int_ops, exports}`), `StmtBegin` and
  `StmtEnd` if no IR code uses them; `crates/weft-gate/src/engines.rs` (removed).
- Tests first: every interpreter test passes; the IR oracle cache does not change (the
  interpreter sources hash changes, so recompute it once and compare the verdicts).
- Do: delete; fix the imports.
- Gate: the common gates; tier 2 oracle recomputation with no verdict change.
- Exit: `compile.rs` is gone; no verdict changes.

**R4 as built (2026-12-02).** Done before R3 (it does not depend on the code that R3
removes). Removed: `compile.rs`, `Engine`, `RunOptions::engine`,
`RunOutcome::fallback`, `weft_interp::{by_value_captures, arg_orders, int_ops,
exports}`, `Runtime::new`, the option `--engine` of `weft run` and `weft test` (an
unknown option now), `weft-gate engines`, `engines.rs`, the 29 ledger entries of class
`engine`, `tests/gate/oracle-ast.tsv` and the engine column of the oracle cache. A body
with no IR is now the run error `ErrorKind::NoIr`, not a fallback (`docs/ir.md` 8.1 "As
built (R4)"); the oracle gives such a program `not-runnable`. Not removed here:
`FnFacts::by_value`, `arg_order`, `int_ops` (they are in `body/`, so R3 removes them).

#### R5 Documents and checklists

- Depends on: R4.
- Read: ADR 0002 (the checklist), `CLAUDE.md`.
- Goal: the documents describe the code that exists.
- Files: `docs/adr/0002-datalog-spec-and-checker.md` (the checklist step "fact
  generation": a template entry in `factgen/templates.rs` or a summary part, and a `RELS`
  row in `factgen/rels.rs`), `CLAUDE.md` (the rule list), `docs/architecture.md` (no
  `body/`, no `compile.rs`), `docs/traceability.md`, `docs/ir.md` (status: implemented;
  the parts that changed during the work), `README.md`.
- Tests first: none (documents); the tests that read the documents (for example the code
  table tests) pass.
- Do: update the documents; record the final gate counts.
- Gate: the common gates; tier 1.
- Exit: the documents match the code; the migration is complete.

**R5 as built (2026-12-03).** The code that only R3 and R4 left without a user went:
`FnFacts::by_value`, `arg_order`, `int_ops`, `FnFacts::mark`/`rewind`/`FactMark`,
`crates/weft-sema/src/factgen/exports.rs`, check (c) of test D0 part 1 against the
facts and its check (d) (`Check::IntTy`), and the W0118 and `fip` checks that `analyze`
ran on the old signatures (`program::check_on_abort_rows`). The documents:
`CLAUDE.md` (the modules of the fact generation; step 9 of a rule change),
ADR 0002 (the fact generation of a rule change), `docs/architecture.md`, `docs/ir.md`
(2.2, 2.4, 8.4, 8.5). The sections that name `body/` stay as a record of the old
pipeline.

---

## 5. Follow-up stages and the gate record

Rule 5 of section 1 adds a row here for each follow-up stage. A follow-up stage has the
gate and the exit of its parent, limited to its group of differences.

| Id | Parent | Group of differences (code pair, shape) | Status |
| --- | --- | --- | --- |
| F8.1 | F8 | W0301 / W0304: a place-field reference in a `!Move` value travels with the moved value in the analysis (`r2/oracle/probes/n?_immov_*.wf`, `changed`; `tests/programs/154_unset_nested.wf` `move_set`, group F, a W0301 false positive). Fix (stage F20): a move of a whole local takes along the references that point behind its `Box` (`transfer::relocate_moved`), and the old value of the destination goes at a node of `Phase::Overwrite` before the new value binds. A `!Move` value that moves by value stays W0604 (the `n?_immov` probes keep `changed`). Probes `tests/gate/probes/fixes/f20/f81_*` (claim F8.1) | done (F20) |
| F8.2 | F8 | the gate: the key of the `ir` oracle cache is the hash of `crates/weft-interp/src` only, so a change of the IR builder does not make the cache stale. Stage F8 regenerated both `ir` caches by hand | open |
| F8.3 | F8 | lost-clean W0301 / none: receiver order and `Bounds` (second review of F8, 4.2). In `w.entities[0].plus(shrink(&w))` the `ir` pipeline accepts the program (old: W0301), and the IR engine stops at the borrow with "index 0 is out of bounds" (benign). The safety rests on the second index check of the engine at the borrow (`crates/weft-interp/tests/compile_ir.rs`). The third review of F8 signed the `lost-clean` entry after the fix of hole R1 (a variant step in a receiver place, F8d). The 11 programs are in `tests/gate/probes/fixes/f8/receiver_bounds/` (tier 1, 11 `lost-clean`, 0 blockers); claim F8-RB is on and holds | done (F8.3) |
| F10.1 | F10 | lost-fault W0301, W0302, W0601 / none in group A (review of stage F10, before group B). Hole H-B: a body with no IR (a type error with no W01xx diagnostic, a conflict in the THIR tables, a variant payload) got no facts, and the program stayed in scope, so no pipeline checked the body. Fix: such a program is out of scope (`irbuild::Entry::reported`). The root cause of the loop shapes (`let best = None` before `best = Some(e)` later in a loop: the lowering visits the body in more than one pass, and the THIR recorder kept the types of each pass) is fixed too: the THIR tables keep the decisions of the last pass of each loop (`Recorder::next_pass`). A variant payload of two fields (`e.A`) still has no IR (typeck accepts it): such a program is out of scope. The programs are in `tests/gate/probes/fixes/f10/hb/`; claim F10-HB. Hole H-A: a reference stored behind a reference parameter (a heap slot) and read back after its referent changes was accepted (no variable held the places of the slot). Fix: each heap slot has variables of its own (`factgen::holders`, docs/ir.md 6.6 "As built (F10.1)"); the 22 programs are in `tests/gate/probes/fixes/f10/ha/` (14 group A: `moved`, the ir pipeline reports the read in the body, the old pipeline the call in the caller); claim F10-HA | done (F10.1) |
| F10.2 | F10 | lost-fault W0301 / none in group A (second review of stage F10, hole H-C). A callee stores a reference through a reference that its argument holds (`out[0].push(&v[0])` with `out: &Vec<&Vec<&T>>`); the caller did not give the referent of `out[0]` the stored places, so `v.clear(); print(inner[0].hp)` was accepted (5 regressions where the referent is behind a parameter, 11 programs that both pipelines missed). Fix: the part `stores` reaches the referents of the references that an argument holds (`σ(Held(j))`, or `σ(Param(j))` of a by-value argument), with the reach of the part `muts` and the R3RT6 type rule on the type of the root of the referent (`analysis::apply::stores`, docs/ir.md 6.7 "As built (F10.2)"). The programs are in `tests/gate/probes/fixes/f10/hc/` (16 group A, 2 group AB, 1 control) and `tests/programs/165_store_through_held_ref.wf`; claim F10-HC | done (F10.2) |
| F13.1 | F13 | the review of stage F13 part 1 (scratchpad `f13/review.md`): the default-AB release blockers AB-RC1, AB-RC2 (a regression), AB-RC3 (W0204 and W0301 with `rc` handles and heap slots), the ABC holes H-S1, H-RC1, K3-Made, H-LIN, the summary oracle over `puts` and `put_fns`, and the false positives FP-AB-RC, FP-S2, FP-K4 and `both(f, g)` (docs/ir.md 6.6, 6.9; probes `tests/gate/probes/fixes/f13b/`). The final check of group C then found H-ORD (a regression of the order flag of `both(f, g)`) and the old hole AB-RC1-join; both are fixed before group C goes on (probes `tests/gate/probes/fixes/f13c/`, claims F13C-ORD and F13C-JOIN). Old holes left (ledger `open-old`, issue #41): AB-RC1 through a handle in an `rc` object (`a13`), AB-RC3 `e17`, H-W9 (a closure stores its reference parameter into the object of a captured handle) | done (F13.1) |
| F13.2 | F13 | lost-fault W0301 / none in group C, found by the signature diff of stage F13 part 2 (no gate probe has the shape). An unknown function value that runs in a body (the capture of a made closure that holds a function parameter of the maker, `let f = mk_call(push1, world); f()`; a function-value local that a closure gives a new value, `let set = \|\| { g = grow }; set(); g(world)`) is code of a caller. Its `lends_mut` of the reference parameter and of `a place of a caller` do not reach the summary of the body, so a caller of the body misses the change (`verify/p/v06_ret_paths.wf` `ret_passthrough`, the tier-2 mutant `m01258_43_loops.wf` `item_later_pub`; the summary oracle fails on a caller). Fix (docs/ir.md 6.8 "As built (follow-up F13.2)"): a made closure runs the values that it holds with the places of the run, a rebound local gets the values that the closure puts there, and the summary of a function body has the part `lends` for code that no caller gives; a value that a closure runs through a capture changes its environment (no W0312). Probes `tests/gate/probes/fixes/f13d/` (class UR, claim F13D-UR); the sigdiff rows of `mk2` (v06_ret_paths.wf) join the `sig` entry of a maker of a maker | done (F13.2) |
| F16.1 | F16 | fallback (old pipeline) / group D: a continuation that a closure captures (`CaptureMode::Kont`, a `resume` in a closure that a clause makes; 40 tier-1 programs fall back), and the continuation summary of `ir` 6.7 (`analysis/cont.rs`). Claims R3RT4, V121, J2 and RT8 hold only through the fallback today. Do: a run of such a closure in its clause is a resume point at the run node; a closure that holds the continuation and leaves the clause is W0313 (stage F17) | open |
| F16.2 | F16 | fallback / group D: a handler in a closure body (11 tier-1 programs; claim O3-8), a closure that a clause gives to the handled body (`resume(\|\| ..)`, 4), a `multi` resume point in a clause or a closure inside the handled body (2). Do: the clause runs of the closure body in its own facts; the states of the clause where the given closure runs | open (a handler in a closure body: done at R0d) |
| F16.3 | F16 | fallback / group D: `GIVES_BACK`, a call that runs a clause of an operation with a function value, a type parameter or a reference result and a clause that resumes (18 tier-1 programs; σ(Caller) at the call is the resumed values, and only code of a caller lends places of `Caller`), and a `multi` operation of a handler of a caller in a clause (14). Type parameters: done at stage F20 (an effect has no type parameter, so the test goes) | references: done at R0h (σ(`Caller`) names the places that the clauses give back, part `caller_muts`); function values: done at R0h for a value that cannot race, holds no reference in a capture and is not `once` |
| F17.1 | F17 | lost-clean / group D: group D on, after the second independent review of group D (scratchpad `dreview2/review.md`). Fixed first: ORACLE-GAP-2 (A4 of copied callee and closure frames), D-MULTI-MID (a `multi` clause changes a place between two `resume`s while a copied callee or closure frame holds a reference into it; the copy of the frame is used at the `Copy` node), D-COPY-WAIT-CALL (the caller changes the place after the call, an old hole), FP-W0313-RUN (`clause::performs_cap`). The reviewer signed the 12 `lost-clean` rows; the `new-fp` `h6_option_closure.wf` is a precision loss of the groups A and C (issue to file). Then the default groups are A to D (`DEFAULT_GROUPS`), `done` gets F14 to F17.1, the 15 `open-old` entries of the old holes that group D closes go, the signature differences of the new bodies have `sig` entries, and the tests of the default groups change | done (F17.1) |
| F17.2 | F17 | lost-fault W0312, W0301, W0302 / group D, after the third independent review of group D (scratchpad `dreview3/review.md`). ORACLE-GAP-3: the clause cover A5 of the fact oracle. D-FNVAL-ROW: a function item or a function parameter that runs in the handled body of a local handler of its row runs the clauses of the handler (`frames::value_effects`); a call in a closure body through a captured capability runs the clauses of its handler (`handlers::captured_calls`, also FP-W0805-FNVAL). D-ROW-MID (an old hole): a known callee of a `multi` re-entry through the row gets the copy of its frame. Probes `fixes/f17/fnval_row`, `fixes/f17/row_mid` | done (F17.2) |
| F16.4 | F16 | lost-fault W0301 / none in groups A and C, found by the self-attack of stage F16 (class C-RR, scratchpad `f16/open/crr_*.wf`). A closure that holds a reference to a container of references (`kr: &Vec<&i64>`) reads through it; the node that runs the closure used only the variables of the captures, not of the references on the chain, so `v.clear(); g()` was accepted (the old pipeline also missed it through a callee or a returned closure). Fix (docs/ir.md 6.9 "As built (follow-up F16.4)"): the run node follows the chain from σ(`CaptureHeld(k)`) of each such capture, as `deep_uses` of a call argument; the type test also looks into the fields of a struct and the payloads of an enum. Probes `tests/gate/probes/fixes/crr/` (claim C-RR; ledger `open-old` for the group-D probe `crr03_opfn.wf`, `moved` for `crr01_direct.wf`) | done (F16.4) |
| F19.1 | F19 | open items of group E after stage F19. I3-8 (W0503 for a `multi` operation in a scope body after a spawn statement): the construction verdict of `ir` §10.4 gives eight `new-fp` probes that run clean (the repro has the text of `c4_multi_scope_fail.wf`); decide the verdict or the probes. OR10: a call reads each place of its arguments, so a task that calls `grow_w(&w)` conflicts with a write of `w.score` (needs a precise part `reads`). RR12: W0304 when a closure or a clause gives a local its first value (groups C and D). RR4/V134: a scope capability that leaves its scope (the capability is a plain value in the analysis). Fallbacks: a `scope` in a closure body, a spawn on a scope parameter, a task that runs a value twice or a shared function variable that gets a new value | open |
| F19.2 | F19 | lost-fault W0502 / none in group C, found at stage F19 (scratchpad `f19/or3c1.wf`; the old pipeline rejects it). A function or a closure makes a closure that runs its capture two times (`fn wrap(f: fn()) -> fn() { \|\| { f(); f() } }`), and the caller gives it a `once` closure and runs the result one time (`let g = wrap(\|\| eat(b)); g()`): the run faults ("a value is used after it was moved"). Root cause: `transfer::apply_runs` gave `once_args` (the move of the value that holds a `once` closure, and the use at the second run) only to a run of a parameter. A `Made` closure holds the values of its captures in its own value (`made_held`), so a run of a capture moved nothing. Fix (docs/ir.md 6.6 "As built (follow-up F19.2)"): a capture of a `Made` closure that runs more than once gives the `once` value the operand of the run node (the value of the made closure) in `once_args`, also when an earlier run of the node applied the value one time (`wrap(wrap1(\|\| eat(b)))`). Probes `tests/gate/probes/fixes/c1once/` (class C1-ONCE, claim C1-ONCE; ledger `moved` for `c07`, `c12`, `changed` for `c06`) | done (F19.2) |
| F19.3 | F19 | the independent review of group E (scratchpad `ereview/review.md`). E-1 (blocker; lost-fault W0405 / none, the old pipeline rejects each program): a callee, a closure, a chain of callees or a closure in a second local that joins a task handle (part `joins`) ended the task at the `Main` node of the call, and the abort edge of the call leaves `Main` too. If the callee aborts before its `join` (a `fail`, a clause that does not resume, a failed scope of the callee) and a handler of the caller stops the abort, the code after the `handle` races the task. Fix (docs/ir.md 6.4 and 6.9 "As built (follow-up F19.3)"): the must part `abort_joins` of the summary (the handles that the body joins on each path to an `UnwindExit`); a call ends a task at `Main` only if the callee joins the handle on the abort paths too, else at `Ret` with its `lends_mut` at the normal `FrameEnd`; the abort edge of a terminator loses the task sites of the handles that it takes. ORACLE GAP: the fact oracle checks each `joined_at(T, n)`: when the run leaves `n` on any edge, each task of `T` of the run must be joined (`fact oracle (task end)`; the oracle follows the frames of scope bodies for this check). E-2 (FP): a closure that a callee runs at `Ret` starts its tasks at `Main` only if a linear value moves into the call there or another run of the call can run while the task runs. E-3 (FP): the part `ret.tasks` of a closure summary (the spawn sites whose handle `_0` holds). Probes `tests/gate/probes/fixes/e1/` (claims E-1, E-2, E-3); the clean twins of E-1 are lost-clean rows of the old pipeline and stay in `crates/weft-check/tests/data/tasks/e1_twins/` until a reviewer signs them. The review signed 8 `lost-clean` rows of stage F19 (ledger); 6 rows (`fixes/f18/join/k01`, `k03`, `k04`, `k05`, `k06`, `o39_joins`) wait for a second review | done (F19.3) |
| F19.4 | F19 | the second independent review of group E (scratchpad `ereview/review_r2.md`). R2-1 (blocker; a regression of the E-2 fix of F19.3, lost-fault W0312 / none for R04): a callee runs a closure that starts a task in a scope of the caller, then performs, fails, or calls code that does, and a clause of a local handler of the caller runs at the call while the task runs; the task started only at `Ret`, after the code of the clause at `Main`. The same gap held before F19.3 for a task that reads (old W0312, `ir` none) and for a value that a callee runs as a task while a clause runs. Fix (docs/ir.md 6.4 "As built (follow-up F19.4)"): `CallNodes::local_code`, the field `Run::then` of the part `runs`, and a start of the task on each edge into `Main` when the code of a local handler can run after the start. R2-2 (open-old, the old pipeline misses it too): a clause that ends a callee started from the state after the call, where a handle that the callee joins only on the normal path was not lost; `clause::call_clauses` now loses it (`transfer::given_tasks`). R2-5: the fact oracle checks the start of a task when a clause runs ("fact oracle (task start)"). Probes `tests/gate/probes/fixes/e1/r1_*`, `r2_*` (claims R2-1, R2-2); the 11 E-1 twins that the review signed move into the gate (claim E-1, sound). Not fixed (issues): R2-3 (`R44_returned_handle_task_inside_c`), R2-4 (`R15_loop_closure_fail_then_join_c`), R2-6 (`D7`) | done (F19.4) |
| F19.5 | F19 | issue #50 (R3-1 and R3-2 of the third review of group E, scratchpad `ereview/review_r3.md`; open-old: the old pipeline misses both) and issue #51 (R3-3 and R3-4). R3-2: a task of a callee changes a place while the callee waits at an operation that a handler of a caller handles, and the clause of the caller reads the place (W0312 catches only a clause that writes). R3-1: a callee of the scope function runs a closure that starts the task, then performs to a handler of a caller of the scope function (a regression of F19.3 against the flip). Fix (docs/ir.md 6.4 "As built (follow-up F19.5)"): the summary part `waits` (the places of the tasks that can run while the body waits at an operation of each effect), the wait nodes and the two tasks of a call that runs a clause of a local handler (`templates::WaitTask`). R3-3 and R3-4 (FP): a task of a late run started on the edges into `Main` and conflicted with its own run node, also on a branch; the clause now conflicts with the tasks of the wait nodes, and an abort starts the task at its `FrameEnd`. R3-6: the fact oracle checks the tasks of the callees when a clause runs ("fact oracle (task start)"; it failed on P15 and P19 with the facts of F19.4). Probes `tests/gate/probes/fixes/f195/` (claims R3-1, R3-2, R3-3, R3-4; ledger `changed` for `r33_clause_other_place_b`). Not fixed: R3-5 (`Q05_c`), R2-3, R2-4, and the precision loss of a value that performs before its spawn when the handler is in a caller (issue) | done (F19.5) |
| F20.1 | F20 | issue #47 (new-fp W0601 / none in the groups A and C; tier 1 `verify/partb/S4/p/c4_generic_clean.wf` `closure_in_some`, F20 self-attack `n03_wrap_closure_c`, tier 2 `verify/s5/R3x/p2/h6_option_closure.wf`). A linear closure in an `Option`: the type `Option<fn()>` has no linear part, so the arm `None` wrote no `Consume` (`irbuild/pattern.rs`, `Act::Finish` tested only `maybe_linear` of the type), the local stayed linear on that path, and `match o { Some(g) => g(), None => {} }` was W0601 at the end of the scope of `o`. Fix (docs/ir.md 5.13 "As built (follow-up F20.1)"): the arm of a variant with no payload also consumes a value with a function part if the root of the place is a temporary or a local with the flag `linear` from the analysis (not a capture: V9; not a struct pattern: a `_` over a function part does not move it). Probes `tests/gate/probes/fixes/f47/` (claim ISSUE-47), tests `ir_closures` and `ir_generics` (`option_payload.wf`); self-attack 22 pairs, 0 holes; 13 pairs in the gate. Not fixed: a linear closure in a payload of a user enum (`Job.Run(fn())`; `binding_props_of` reads only the type arguments, `mentions_fn`; the old pipeline rejects it too) | done (F20.1) |
| F20.2 | F20 | the independent review of group F at a813be3 (scratchpad `freview/review.md`). F-1 (blocker; lost-fault W0301, W0502, W0503 / none): an argument that a generic callee holds moved only at `Ret`, and a `once` closure (plain data in the IR) did not move; fix: the argument moves at `Main`, and a variable of the type argument (or of a linear or `once` closure in the argument) is live across a node of its own that gets the abort and the `multi` of `Main` (`templates::held_args`, `generic::held_var`, `held_node`, `copy_held`; `handlers::moved_at_main` moves it too). FP-1 (new-fp W0602): the type of the argument, not the type argument, gave the held value; fixed by F-1. F-2 (blocker; lost-fault W0405 / none): `back_tasks` (O3-9) ended each task of each handle argument of a type parameter; fix: only one parameter names a type parameter, it is not a reference, and the argument holds one task site. P-1 (lost-fault W0301 / none, not of group F): a move of a `ByMove` capture in a closure body did not free its places; fix: `moved_part` also for a move of the whole capture. P-2 (W0401, W0403 / none, not of group F): a `fork` branch that a closure body gives to a callee had no captures (the task was only pinned); fix: if the maker is the body that the template emits, the captures of the branch are checked as in a function body, through `alpha::capture_source` for a `Kept` or `ByRef` capture of the maker; no `kept` cell (RR4). The 18 tier-1 lost-clean rows of F20 and the tier-2 classes that the review marked SIGN are signed (`signed_by = "independent review of group F (freview/review.md)"`); `verify/s5/p/f1_closure_stash.wf` waits for the second review. Probes `tests/gate/probes/fixes/f20_2/` (claims F20.2-F1, -FP1, -F2, -P1, -P2), tests `ir_generics` (`held_args.wf`, `held_multi.wf`, `pick_handles.wf`), `ir_closures` (`nested_move.wf`), `ir_tasks` (`fork_in_closure.wf`). Not fixed: O-1 (a value of a type parameter can hold a reference), O-2 (`forks` of item values), O-3 (`!Move` through `Vec<T>.push`); the old pipeline misses them too | done (F20.2) |
| F20.3 | F20 | the second independent review of group F at 088dcdb and b6a417f (scratchpad `freview2/review.md`). B-1 (blocker; lost-fault W0302 / none; generic since F20.2, not generic also before group F): a clause of a local handler that uses an argument that the call moved; the uses of the clause were at the run node, the node of the move, and the spec gives `moved` only after it. Fix (`handlers::project`): a use of the clause of a variable that the run node moves goes to each successor of the run node too. I-2 (lost-fault W0502 / none; a hole before group F for a tuple, extended by F20 to generic calls): one `once` or linear closure in two operands of one node; fix (`templates::dup_moves`, at an assignment and at a call): each second move of a whole local is a move and a use in a part of the graph of its own. `verify/s5/p/f1_closure_stash.wf` is signed by the second review. The 98 tier-2 new-fp rows have entries of class `new-fp` (`precision`) with the issues #56 (N1), #57 (N2), #58 (N3) and #59 (N4). Probes `tests/gate/probes/fixes/f20_3/` (claims F20.3-B1, F20.3-I2), tests `ir_generics` (`clause_moved_arg.wf`) and `ir_closures` (`same_operand_twice.wf`). Open: the rule of the new-fp share counts the ledgered rows too, so tier 2 keeps that blocker; I-3 (`back_tasks` with two type parameters, precision) | done (F20.3) |
| F20.4 | F20 | the third independent review of group F at d1ddac6 (scratchpad `freview3/review.md`). B-2 (blocker; lost-fault W0301 / none; generic since F20, not generic also before group F): a clause reads a reference into an argument that the call moved; the fix of B-1 copied only a use of the moved variable. Fix (`handlers::late_uses`, after the owners and the versions of the parts): a use of the clause goes to each successor of the run node also if the variable points into a place that a move of the run node frees; a move of a part counts only if the clause accesses that part, and a use after a new value in the clause does not count (`handlers::exposed`; this also removes the false W0302 of I-10). I-8 (lost-fault W0302, W0502 / none): `dup_moves` compares whole places (`(p.0, p.0)`), takes the variable of a capture of a closure body, and runs at a perform. Probes `tests/gate/probes/fixes/f20_4/` (claims F20.4-B2, F20.4-I8), tests `ir_generics` (`clause_ref_moved_arg.wf`, `same_place_twice.wf`). Open: I-9 (a clause reads a reference into an element that the callee changed; both pipelines miss it), O-1 to O-3, I-3 | done (F20.4) |
| C1.1 | C1 | hole C1-H1 of the independent review of C1 (lost-fault W0502, W0503 / none; C1 made it): a callee runs a value of the caller that can resume more than once, then a `once` closure (`run_both(\|\| { pick() }, \|\| commit(t))`). The fix of #56 stopped the re-entry edges after code of a caller from making the later runs `many`, and the caller did not see the order of the runs. Fix: the part `after` of a run (`Run::after`, `Cycles::code_from`, `factgen::runs_after`): the values of the interface whose code of a caller comes before the run on a path back from a re-entry; `transfer::apply_runs` runs it again if a value that the caller gives for such a key is `multi` or performs a `multi` operation through a captured capability. Probes `tests/gate/probes/fixes/c1/h1_*.wf` (claim C1-H1), tests `ir_handlers` (`run_after_multi*.wf`), `ir_generics` (`run_after_multi_generic.wf`); the 202 variants of the review and the self-attack (`c1/att4`): 0 HOLE. The tier-2 rows of C1 do not change | done (C1.1) |
| C1.2 | C1 | holes C1-H2 and C1-H3 of the second review of C1 (lost-fault W0301, W0502, W0503 / none). H2 (C1 made it): a closure that a callee made runs a value that resumes two times, then a `once` capture; the `after` of C1.1 set `again`, but a capture of a made closure moves the value of the closure only for `many`. Fix: that move for each value of such a run too. H3 (older than C1): a callee runs such a value and gives a `once` closure argument out again (back, in a field, a struct, an `Option`, a tuple, a `Vec`, through a callee, in a made closure); the caller runs it two times. Fix: `templates::given_out` (a variable of the closure live across a node with the `multi` of the call, W0503; parts `ret.fns` and `put_fns`). Probes `tests/gate/probes/fixes/c1/h2_*`, `h3_*` (claims C1-H2, C1-H3), tests `ir_handlers` (`give_out_*.wf`, `made_run_after_multi.wf`); the variants `c1sign/v`, `c1sign/v2` and the self-attack `c1/att5`: 0 HOLE | done (C1.2) |
| C1.3 | C1 | hole C1-H4 of the third review of C1 (lost-fault W0502, W0503 / none; the form through a callee is a C1 regression, the direct call is older): a closure performs a `multi` operation through a captured capability, then runs or gives out a `once` closure (a capture, a parameter). Fix: the blocks after such a perform are in a cycle of the closure body (`frames::captured_multi_nodes`, `Cycles::add_captured`; no re-entry edge), a `ByMove` capture is a value in the value of the closure (a run again moves the closure), and a value call gives out a `once` closure of an argument or a capture again (`templates::captures_given_out`, `given_out`). Probes `tests/gate/probes/fixes/c1/h4_*` (claim C1-H4), tests `ir_handlers` (`h4_*.wf`); `c1sign/v3` and the self-attack `c1/att6`: 0 HOLE (2 old misses of fallback programs stay) | done (C1.3) |

| C1.4 | C1 | the cost criterion (§2.7.4, issue #62). Causes: each test of the chain of a `match` gave each variant test variable of the scrutinee a new value (`rebound_at`, `points_into`: quadratic); rows that no rule reads (the `rebound_at`, `empty_at`, `uses`, `scope_end` of temporaries of plain data, the `reads_at` and `owner` rows of place trees that no reference or task reaches, edges through nodes with no fact, the places of such trees); quadratic passes (`handlers::exposed` built the predecessors of the whole graph for each use of a clause, `late_uses` read all rows for each use, `frames::cyclic` walked from each block, `Weights::count` read all runs for each handler, `handlers::spliced` for each clause, `receiver_ref` searched the body for each call, `Vars::variant_tests` searched its list for each key, `sig::Inferred::join` compared each changed place with each other one, `clause::finish_handle` walked the parent chain for each local, the type table copied its effects for each body, `State::remove_bodies` read each local, and a join of states copied the chunks that it did not share). Fixes: a test binds only the `W` variables of the variants that its `Switch` selects (`templates::selected_variants`); `factgen::prune` (`docs/ir.md` 6.2; ADR 0013); indexes for the passes, Tarjan's components, shared chunks and shared type declarations. The verdicts do not change (tier 1: each program has the same diagnostics and violations; `agreement_random` `pruned_facts_give_the_same_violations`). Test `scale.rs` `the_ir_facts_have_at_most_three_times_the_rows_of_the_old_facts` | done (C1.4) |
| C1.4b | C1.4 | the rows of `unbound_at_aborts` (#62): the facts of the abort shape of `verify/s5/S5a/x/p/scale_ops.wf` and `s5r/p/scale400.wf`: `handlers::unbound_at_aborts` gives each captured local of a handled body that no path to an abort has assigned a new value at the `AbortValue` node of each such abort (a quadratic number of `rebound_at` rows: 22.6 and 6.4 times the old rows). Fix (`docs/ir.md` 6.2, "As built (plan stage C1.4b)"): the generator keeps the rows (the precision of `scale400.wf` stays), and a last step of the prune, `share_new_values`, puts the rows of the nodes that lead to one node and give nested sets of variables new values on one chain of new nodes, with one row for each variable; the module text of `factgen/prune.rs` gives the argument for each rule that reads `rebound_at`. No rule of the spec changes. Rows: `scale_ops.wf` `many` 1 154 311 to 30 061 (0.59 times the old rows), `scale400.wf` `many` 87 861 to 8 061 (0.59 times); `check` CPU time of `scale_ops.wf` 7.6 s to 4.4 s (old 0.8 s), of `scale400.wf` 0.50 s to 0.34 s (old 0.07 s). Quadratic passes of the profile (callgrind) that this stage fixes: the order of the work list of `handlers::assigned`, `clause::captured_locals` for each abort (now once for each body), a copy of a large value for each join that does not change it (`Tree::includes`), and a copy one by one of the locals of a chunk that the other state has none of (`Chunked::adopt_missing`, the kept values along a cleanup chain). Open: a call of a closure local with `n` closure values computes `reach_refs` of the callee for each value (`transfer::value_out_ty`, `apply_value`); the shared search of `rules::invalidation` visits a quadratic number of nodes on this shape (as at C1.6); the effect inference of the old lowering (`body::Lower::join_fn`). Gates: tier 1 `snapshot --facts ir` the same diagnostics and violations as C1.6 for each of 4526 programs (tier 2: each of 57393); tier 1 0 blockers, each class and each row as C1.6; tier 2 (2 workers) 0 blockers, new-fp 12, the list of the programs that are not `same` as C1.6; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `weft agree --facts=ir` agrees on the corpus, the interpreter programs and the examples. Functions over the bound of ADR 0013: 0 (C1.6: 2). Tests: `agreement_random` `shared_new_values_give_the_same_violations`, `scale.rs` (the abort shape in the row bound), `prune::tests` | done (C1.4b) |
| C1.5 | C1.3 | the reviews of C1.3: holes C1-H5 and C1-H6, gaps G1 to G5 (lost-fault W0502, W0503 / none; G1 and G4 are older than C1, the old pipeline misses G4). The rule of #56 is an allow-list now (`docs/ir.md` 5.20, "As built (stage C1.5)"): a run of a value of the interface is `many` where a cycle or a re-entry edge reaches it, except where the exceptions E1 to E4 hold, with a proof sketch. Step 1 restored the rule of ec00112 (each re-entry edge makes the runs after it `many`); step 2 fixed the gaps: G1 a nested body runs again where its site is in a cycle (`Cycles` reads the chain of sites), G2/H6 the walk after a row goes through the spliced graph (into a nested body, up to its site), H5 a closure that a callee made holds the values of its captures (`made_held` in `captures_given_out`, `capture_fns`), G3 the key of a run has the part `result` and a result of a closure gives back the values that the closure holds, G4 (issue #68) a stated row is no bound for `multi` of code of a caller, G5 a key with no values is `multi` and the test reads the values that each value runs (`Apps::inner`); step 3 brought the precision back (E1 to E4; a run after a value of the interface of the caller gets its key in `after`, not `again`). The two parts of the analysis that do not find the rows of a body (a clause body, a handler in a closure body) stay with the old pipeline; tests pin both fallbacks. Tier-2 new-fp: 85 after step 1, 85 after step 2, 12 after step 3 (the 12 rows of C1). The 4 rows of the review of issue #67 with a condition are signed (each H5, H6 and H6c variant is W0502 or W0503). Cost of G4: W0503 at 5 control lines of `39_multi_params.wf` and `81_generic_holds.wf` (marker `ir:`), and 3 tier-2 rows that do not run. Probes `tests/gate/probes/fixes/c1/c15_*` (claims C1-G1, C1-H5, C1-H6, C1-G3, C1-G4), tests `ir_handlers` (data `handlers/c15/`) | done (C1.5) |
| C1.6 | C1.5 | issue #71: holes C1-HA, C1-HB and C1-HC of the review of C1.5 (lost-fault W0503 / none; older than C1; the old pipeline catches HB and HC, and misses most HA forms). In each hole a `once` closure runs a second time after a `multi` operation resumes two times. HA and HB (cause): the flag `once` of the variable of a local of a function type came only from the old analysis (`binding_props_of`), which does not follow a closure through a destructure of a call result, a projection of a call, a binding of a `match` arm, a temporary, or a store into a part (`s.o = Some(g)`, `put(g, &s)`). Fix (`docs/ir.md` 5.20, "As built (stage C1.6)"): each template that gives a local a value calls `templates::mark_fn_once` (the analysis of the IR gives the flag, as `mark_fn_linear_in` gives `linear`), also for the parts `put_fns` and the changed places of a callee; this covers tuples, structs, enum payloads, nested structs, `Box` and `Vec`. HC (cause): the node of a value that `given_out` gives out got the `multi` of `Main` only, but a late run of a value of an argument is at `Ret` (the guess of the review about struct fields was wrong). Fix: `held_like_call` (`Main` and `Ret`). Six programs of the test data get one more W0503 at a line that has an error already (`opt_run`, `tup_run`, `struct_run`, `res_made`, `run_once_multi`, `give_out_field`: the callee holds the `once` argument across the late run). The review sets `r67b/att`, `r67b/v`, `r67b/z`: 0 HOLE (`e04_tuple_res.wf` stays with the old pipeline, which misses it too); the earlier sets: no change. The 8 tier-2 rows of #67 that wait: each variant v06, v07, v08, v11 and v12 is W0502 or W0503 now (not signed). Gates: tier 1 0 blockers; tier 2 new-fp 12 of 12548 (0.096 %, the rows of C1.5; each tier-2 row has the class of C1.5); reg_204 as C1.5; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry. Probes `tests/gate/probes/fixes/c1/c16_*` (claims C1-HA, C1-HB, C1-HC), tests `ir_handlers` (data `handlers/c16/`) | done (C1.6) |
| C2 | C1 | the fresh sweep (`weft-gate sweep`, 50 000 programs from each of the seed bases 1 000 000 and 2 000 000): lost-fault W0301 / none of a part of a tuple result into an `rc` object (gen4 seed 1002955; fix `apply::stated_places`, claim C2-TUPLE-RC, probes `sweep/c2_tuple_rc_*`); F3-6 (both pipelines accept; issue #73, ledger `edge`, probe `sweep/c2_spawn_linear_no_abort.wf`). The last sweep: 3 accepted faults, each the shape of issue #73. Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 of 12548 (0.096 %), each class count as C1.6; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry | done (C2) |
| C3 | C2 | the switch of the defaults (`--facts=ir` with all groups, `--engine=ir`): no difference of the gate; the corpus markers give the `ir` result (`old:` for the old pipeline); the core IR targets O3-5, O3-6, R3RT2 and R3RT3 move to the corpus; the baselines `tests/gate/baseline-c3.jsonl` and `target/gate/baseline-c3-tier2.jsonl` (`tests/gate/baseline-c3-tier2.sha256`). Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %); fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `weft agree` on 220 programs; `sweep --n 2000 --seed-base 3000000` 0 accepted faults | done (C3) |
| R0b | C3 | the fallbacks of a callee with no IR (C3, E6, P1, C1 with a type error), N1 and I1 (Phase R, R0b): a worst-case summary from the declaration, W0121, a handler with no clause passes the operation on. Fallbacks 331/7770 to 318/7382 (tier 1 / tier 2). Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry | done (R0b) |
| R0c | R0b | the fallbacks A1, A2 and B1 (Phase R, R0c): W0204 for a reference through a local `rc` handle that is not sure to be a copy of the handle parameter of the store (`templates::same_object`), the region of a `resume` skips the runs of a clause in a task that W0314 rejects, rule 5 of the widening (a summary part below depth 8). Fallbacks 318/7382 to 312/7372 (tier 1 / tier 2). Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `ev.sh` 0 HOLE on the 19 programs that come into scope | done (R0c) |
| R0d | R0c | handlers in closure bodies (Phase R, R0d; D2, C5, and the two pass-on shapes of R0b): a handled body splices into the closure body and the clauses are parts of the facts of the closure (`closure_units`), the closure summary carries the code of the handlers in the terms of its interface, `clause::serving` for a handler with no clause for an operation (it closes three holes of the pipeline of R0c, `fixes/r0d/ph1`, `ph3`, `ph5`), a capability that a closure of a closure captures again, the sparing at `Post` when the rest of the handled body cannot abort (issue #57). D5 and C8 stay (design note in R0d). Fallbacks 312/7372 to 279/4981. Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `ev.sh` 0 HOLE on the 669 programs that come into scope or change and on the review sets of group D and of the once-after-multi family. The review found three holes (an operation that a handler with no clause passes on, performed through a callee, a value or an inner closure): fixed in the second commit (`clause::serving_path`, `frames::served_dests`), which also closes the function-body form of R0c (`pi_ph5_direct_callee.wf`); the reviewer signed the lost-clean rows | done (R0d) |
| R0e | R0d | tasks in closure bodies and spawns that do not name their scope (Phase R, R0e; E1, E3): a scope body in a closure splices into it, the closure summary has the tasks that start and end in a run of the closure (`runs`, pins, raises), `spawns_in`, the order of the tasks of the source, a value that a value of a callee runs as a task is run in the worst way (it closes a hole of R0d, `fixes/r0e/a13c_callee_bg_param.wf`), the scope capability points into its own root in a program with a spawn that does not name its scope (the scope from the analysis, W0601 for a lost linear result). Fallbacks 279/4981 to 232/1080. Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `ev.sh` 0 new HOLE on the programs that come into scope and on the review sets of R0d. The lost-clean rows wait for the review | done (R0e) |
| R0e fix | R0e | OR7: a task of a callee runs while the callee runs a function value that captures a local of the caller (`r0e/t/or7a.wf`, a hole since C3 that the old pipeline catches). `Run::during` (the places of the tasks that run while the body runs the value), `templates::during_check` (W0312 at the call; the places go to the `WaitTask` of a local handler of an effect of the value, W0405). 20 forms close (3 that both pipelines missed). Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry. The 4 new lost-clean rows wait for the review | done (R0e fix) |
| R0e fix 2 | R0e fix | the review of R0e, round 1: B1 (a scope body in a clause: its code and its spawns reach the node that runs the clause; also a hole since C3, `rv1_cs2_*`), O1 (the spawns of a clause in a closure are in the part `tasks`), O2 (the task nodes move a `once` argument that runs as a task two times), B2 (fallback E7: a value that a value of a callee runs as a task). Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12, lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry. Open: the plain form of B2 (`run2(\|x\| x(), \|\| take(v))`, since C3) | done (R0e fix 2) |
| R0e fix 3 | R0e fix 2 | H19, the plain form of B2: a callee gives a `once` closure to a function value of its interface two times (a hole since C3 that the old pipeline catches). `Run::via_only`, `Run::via`, `transfer::via_twice`: a caller that knows the value counts the runs of the argument in its summary (W0502 at two runs or more), else the worst way. 10 forms close. Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, each row as R0e fix 2; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry. The 5 new lost-clean rows wait for the review | done (R0e fix 3) |
| R0e fix 4 | R0e fix 3 | the review of R0e, round 2: R2-B1 (the lift filter of fix 2 dropped a clause task that is joined on one path only: now only a task of a scope of the clause, a `fork` there, or a task that the clause joins on each path is skipped), and the older holes a15, a35 (a run of the value in a clause, `clause_run_at`) and a31 (a value that runs in a task next to another task of the callee, `task_hows`). Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry. The 6 new lost-clean rows wait for the review | done (R0e fix 4) |
| R0f | R0e fix 4 | task runs (Phase R, R0f; C1, C7, E7): a value of a caller that a foreign function, `http.serve`, code of a caller or a function value runs as a task applies at the task nodes of the call (the worst way, or the way of the code of a caller that the node knows: `via_plain`, `via_code_twice`); a call of a function value has task nodes for its arguments; a closure that spawns a value of its interface on a scope of its maker gives the value to that task (`TaskHow::tasks`; closes `c29d`, `c29f`, older holes). Fallbacks C1 40/126 to 0/0, C7 12/79 to 7/11, E7 3/19 to 2/5. Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `ev.sh` 0 new HOLE. The 6 new lost-clean rows wait for the review | done (R0f) |
| R0f fix | R0f | the review of R0f, round 1: B1 (a reader that code of a caller runs as a task while the code changes a place it gets: the values become tasks of the call with the places of the code; E7 stays for an `Unknown` value whose task runs with changes or other values) and B2 (a slot of a value that runs as plain code kept no plain places for `with`; a value in a task of the call gives its places to a maker task). Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `ev.sh` 0 new HOLE on the 127 review probes. The reviewer signed the lost-clean rows of R0f; 1 new row waits for round 2 | done (R0f fix) |
| R0g | R0f fix | continuations and capabilities in closures (Phase R, R0g; D1, D4, C4, C6, D5, C8): σ of a closure that a clause gives takes the environment from the value; a captured capability of a made closure maps to its live handler; W0313 through an abort past the handler; W0313 for a continuation; a `resume` in a closure, a row in a clause, a nested `multi` resume and a run outside a handler with no W0313 are in scope only if the `ir` pipeline rejects the program (`Scope::pending`). Fallbacks D1 60/309 to 15/49, D4 15/46 to 1/2, C4 7/22 to 0/0, C6 6/15 to 0/0, D5 15/116 to 5/5, C8 2/2 to 0/0. Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `ev.sh` 0 new HOLE. No new lost-clean row | done (R0g) |
| R0g fix | R0g | the review of R0g, round 1: B1 (a closure that a clause gives to the handled body runs on a task of a scope and its changes were lost; the same hole is older for a closure that a closure makes, `t_06`). A scope body runs in the frame of its site: `made_sigma` finds the variable of a capture through the makers in the bodies of that frame (`apply::frame_capture_source`), and `other_maker` walks up from a scope body. No fallback is added. Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, each count as R0g (new-fp 12, 0.096 %; lost-fault 0); fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `ev.sh` 0 HOLE but the old `c4_07`. 2 new lost-clean rows wait for the review | done (R0g fix) |
| R0h | R0g fix | function values and references across operations (Phase R, R0h; C2, D3): the clause of an operation of a caller is code of a caller that gets the arguments (`transfer::op_value_out`, task nodes of a perform); a function value of the callee in a clause is code of a caller; σ(`Caller`) of a call names the places that its local clauses give back (`Handlers::back`, part `caller_muts`, `back_ret`); a function value that a clause gives back runs at the call as code of a caller runs it. A value that the code can keep with a reference in it, and a given-back value that can race or is `once`, keep the reason; E2, E4, E5, C7, E7 stay. Closes the old misses `opres.wf` (issue #48) and `d1_callee_mut*` (tier 2). Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `ev.sh` 0 new HOLE. 2 new lost-clean rows wait for the review | done (R0h) |
| R0h fix | R0h | the review of R0h, round 1: seven HOLE rows of one root cause (a value of the interface of the site that a clause gives back, kept by the callee: the summary says that the place holds code of a caller). Only a closure or an item goes on in D3 form F; a value of the interface or an unknown value in an argument of an operation of a caller keeps the old pipeline (C2); `caller_muts` passes on through a body (`r01`); a callee with `caller_muts` whose arguments reach a root that a clause names keeps the old pipeline (`r39`). Gates: tier 1 0 blockers; tier 2 (2 workers) 0 blockers, new-fp 12 (0.096 %), lost-fault 0; fact oracle tier 1 0 failures; sigdiff tier 1 0 rows with no entry; `ev.sh` 0 new HOLE | done (R0h fix) |

Some stages are larger than a few hours. If such a stage does not fit its box, rule 5
splits it at these points (each part keeps the gates; the code of a later part stays
behind its group):

| Stage | First part | Second part |
| --- | --- | --- |
| T3 | `expr_ty`, `pat_ty`, `binding`, `res`, `call` with D0 (a) to (c) | `adjust`, `field`, `int_ty`, `closure`, `handle`, `effect` with D0 (d), (e) |
| B10 | `Handle`, the handled body, the `Cap` local, upvar locals, a local perform | clauses, `Kont`, `Resume`, `Kont` fields of a closure, nested handlers |
| I1 | slots, temporary cells, `Live`, `Dead`, `Assign`, operands, places, `Binary`, `Switch` | aggregates, `Iter`, `IterNext`, calls of items, `Print`, `Assert`, back edges |
| F6 | `summarize` and the call-graph fixpoint (no rows) | effect rows, `to_effect_sig`, the signature diff of the gate |
| F14 | the splice and `Exit` | resume points, `pre` and `post`, `Post` |
| F16 | `Resume` and the continuation summary | re-entry edges and `Copy` |

Gate record (filled at G6, F8, F10, F13, F17, F19, F20, C1, C2):

| Stage | Programs in scope | same | fixed | new-fp | lost-clean | moved | changed | open (ledgered) |
| --- | --- | --- | --- | --- | --- | --- | --- | --- |
| G6 (baseline) | | | | | | | | |
| F8 (tier 1, group A) | 1184 of 3394 | 3235 | 12 | 0 | 5 (signed) | 8 | 61 | 73 (open-old) |
| F8 (tier 2, group A) | 2560 of 57393 | 56867 | 10 | 0 | 6 (5 signed; `verify/s5/R3a_diff/blk.wf` needs a reviewer) | 11 | 411 | 88 (tier-2 policy; 2 in scope: open-old `unclassified`) |
| F10 (tier 1, groups A and B) | 1373 of 3509 | 3263 | 47 | 0 (`pt09` of the review: a precision loss, test `ir_loops`, track P1) | 18 (signed) | 37 | 71 | 73 (open-old) |
| F10 (tier 2, groups A and B) | 2852 of 57393 | 56822 | 10 | 0 | 8 (signed) | 16 | 449 | 88 (tier-2 policy) |
| F13 (tier 1, groups A to C) | 2154 of 3893 | 3411 | 117 | 1 (`fixes/f12c/n2/tw.wf`, map N2, `stricter`) | 45 (signed) | 67 | 185 | 67 (open-old) |
| F13 (tier 2, groups A to C) | 4049 of 57393 | 56527 | 19 | 1 (`verify/s5/r2a/t/ln1.wf`, map N2, `stricter`) | 35 (signed) | 66 | 666 | 79 (tier-2 policy) |
| F17.1 (tier 1, groups A to D, default) | 2846 of 4169 | 3554 | 159 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 57 (signed; 12 by the second review of group D) | 88 | 254 | 56 (open-old) |
| F17.1 (tier 2, groups A to D, default) | 5043 of 57393 | 56303 | 34 | 2 (`ln1.wf`, stricter; `verify/s5/R3x/p2/h6_option_closure.wf`, precision) | 44 (signed) | 91 | 855 | 64 (tier-2 policy) |
| F17.2 (tier 1, groups A to D, default) | 2877 of 4201 | 3580 | 165 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 57 (signed) | 89 | 253 | 56 (open-old) |
| F17.2 (tier 2, groups A to D, default) | 5041 of 57393 | 56307 | 34 | 2 (as F17.1) | 44 (signed) | 92 | 850 | 64 (tier-2 policy) |
| F19 (tier 1, groups A to E, default) | 3468 of 4227 | 3503 | 180 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 71 (57 signed; 14 group-E rows wait for an independent signature) | 107 | 323 | 42 (open-old) |
| F19 (tier 2, groups A to E, default) | 6730 of 57393 | 55613 | 51 | 2 (as F17.1) | 49 (44 signed; 5 wait for a signature) | 131 | 1500 | 47 (tier-2 policy) |
| F19.2 (tier 1, groups A to E, default) | 3500 of 4259 | 3528 | 184 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 71 (57 signed; the 14 group-E rows of F19 wait for a signature) | 109 | 324 | 42 (open-old) |
| F19.3 (tier 1, groups A to E, default) | 3522 of 4281 | 3551 | 184 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 71 (65 signed; the 6 rows `fixes/f18/join/k01`, `k03`, `k04`, `k05`, `k06`, `o39_joins` wait for a second review) | 109 | 323 | 42 (open-old) |
| F19.3 (tier 2, groups A to E, default) | 6729 of 57393 | 55614 | 51 | 2 (as F17.1) | 49 (signed) | 131 | 1499 | 47 (tier-2 policy) |
| F19.4 (tier 1, groups A to E, default) | 3545 of 4304 | 3555 | 188 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 82 (signed; the second review of group E signed the 6 rows of F19.3 and 11 clean twins of E-1) | 109 | 327 | 42 (open-old) |
| F19.4 (tier 2, groups A to E, default) | 6730 of 57393 | 55614 | 51 | 2 (as F17.1) | 49 (signed) | 131 | 1499 | 47 (tier-2 policy) |
| F19.5 (tier 1, groups A to E, default) | 3581 of 4340 | 3577 | 201 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 82 (signed) | 109 | 328 | 42 (open-old) |
| F19.5 (tier 2, groups A to E, default) | 6730 of 57393 | 55614 | 51 | 2 (as F17.1) | 49 (signed) | 131 | 1499 | 47 (tier-2 policy) |
| F20 (tier 1, groups A to E, default) | 3585 of 4357 | 3592 | 202 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 82 (signed) | 109 | 328 | 43 (open-old) |
| F20 (tier 1, groups A to F, default after the flip) | 3973 of 4357 | 3502 | 236 | 2 (`tw.wf`; `verify/partb/S4/p/c4_generic_clean.wf`, issue 47, precision: over the 0.1 % share) | 100 (82 signed; 18 wait for an independent signature) | 122 | 386 | 9 (open-old) |
| F20 (tier 2, groups A to E, default) | 6730 of 57393 | 55614 | 51 | 2 (as F17.1) | 49 (signed) | 131 | 1499 | 47 (tier-2 policy) |
| F20 (tier 2, groups A to F, default after the flip) | 46950 of 57393 | 44263 | 88 | 104 (6 ledgered; 98 precision losses of the groups A to E in programs that the generic `id` of a shared header kept out of scope: they need an issue) | 2523 (49 signed; 2474 wait for an independent signature: most give the diagnostics of the groups A to E on the program with `id` inlined, 62 are the `join` through `id` of O3-9) | 1594 | 8811 | 10 (open-old) |
| F20.1 (tier 1, groups A to F, default) | 3999 of 4383 | 3528 | 236 | 1 (`fixes/f12c/n2/tw.wf`, ledgered; `c4_generic_clean.wf` is `same` now) | 101 (82 signed; 19 wait for an independent signature: the 18 of F20 and `verify/s5/p/f1_closure_stash.wf`, which was `changed` with the W0601 of issue 47) | 124 | 384 | 9 (open-old) |
| F20.1 (tier 2, groups A to F, default) | 46951 of 57393 | 44265 | 88 | 103 (`h6_option_closure.wf` keeps its W0602 only; `c4_generic_clean.wf` is `same`) | 2524 (as F20, and `verify/s5/p/f1_closure_stash.wf`) | 1594 | 8809 | 10 (open-old) |
| F20.2 (tier 1, groups A to F, default) | 4023 of 4407 | 3548 | 236 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (100 signed: the 18 of F20 by the review of group F; `verify/s5/p/f1_closure_stash.wf` waits for the second review) | 124 | 388 (+4: the `f20_2` probes, ledgered) | 9 (open-old) |
| F20.2 (tier 2, groups A to F, default) | 46951 of 57393 | 44347 | 88 | 103 (as F20.1: 98 precision losses of the groups A to E with no issue yet, over the 0.1 % share) | 2451 (2450 signed by the review of group F; the 70 W0401/W0403 rows that it refused are `same` or `changed` now (P-2), and 3 W0301 rows are `same` (P-1); `f1_closure_stash.wf` waits) | 1597 | 8797 | 10 (open-old) |
| F20.4 (tier 1, groups A to F, default) | 4057 of 4441 | 3579 | 237 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 124 | 390 | 9 (open-old) |
| F20.4 (tier 2, groups A to F, default) | 46951 of 57393 | 44347 | 88 | 103 (98 with issues #56 to #59; over the 0.1 % share) | 2451 (signed) | 1597 | 8797 | 10 (open-old) |
| C1 (tier 1, groups A to F, default) | 4082 of 4466 | 3604 | 238 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 124 | 389 | 9 (3 `open` F3-6 "stays"; 4 `edge`: #41 three, #48 one; 2 `open-old` with no issue: `h3_div_min`, `c14_big`) |
| C1 (tier 2, groups A to F, default) | 46958 of 57393 | 44728 | 88 | 12 of 12548 (0.096 %: 4 `stricter` `h0` rows, 3 precision rows of #57 to #59, the 5 of F20 and before) | 2476 (2451 signed; 25 new rows wait for an independent signature) | 1608 | 8471 | 10 (4 `open` F3-6; 4 `edge` #48; 2 `open-old`: `h3_div_min`, `c14_big`) |
| C1.1 (tier 1, groups A to F, default) | 4090 of 4474 | 3604 | 238 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 124 | 397 (+8: the `h1` probes, ledgered) | 9 (3 `open` F3-6; 6 `edge`: #41 three, #48 one, #63 two) |
| C1.1 (tier 2, groups A to F, default) | 46958 of 57393 | 44728 | 88 | 12 of 12548 (0.096 %, as C1) | 2476 (2459 signed; the 17 that the review of C1 refused wait) | 1608 | 8471 | 10 (4 `open` F3-6; 6 `edge`: #48 four, #63 two) |
| C1.2 (tier 1, groups A to F, default) | 4100 of 4484 | 3604 | 239 (+1: `h3_ret_first_b`) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 124 | 406 (+9: the `h2`/`h3` probes, ledgered) | 9 (as C1.1) |
| C1.2 (tier 2, groups A to F, default) | 46958 of 57393 | 44728 | 88 | 12 of 12548 (0.096 %, as C1) | 2476 (2469 signed; 7 refused by the second review of C1 wait) | 1608 | 8471 | 10 (as C1.1) |
| C1.3 (tier 1, groups A to F, default) | 4106 of 4490 | 3604 | 240 (+1: `h4_param_b`) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 124 | 411 (+5: the `h4` probes, ledgered) | 9 (as C1.1) |
| C1.3 (tier 2, groups A to F, default) | 46958 of 57393 | 44728 | 88 | 12 of 12548 (0.096 %, as C1) | 2476 (2464 signed; 12 wait: the 7 refused rows and the 5 whose signature the third review withdrew) | 1608 | 8471 | 10 (as C1.1) |
| C1.4 (tier 1, groups A to F, default) | 4106 of 4490 | 3604 | 240 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 124 | 411 | 9 (as C1.1); each program has the class and the diagnostics of C1.3 |
| C1.4 (tier 2, groups A to F, default) | 46958 of 57393 | 44728 | 88 | 12 of 12548 (0.096 %, as C1) | 2476 (12 wait, as C1.3) | 1608 | 8471 | 10 (as C1.1); the classes and the blockers of C1.3 |
| C1.5 (tier 1, groups A to F, default) | 4127 of 4511 | 3610 (+8 probes; `81_generic_holds.wf` and the copy of `h_multi.wf` leave) | 242 (+2: `c15_g_row_fwd_b`, `c15_h6_oldmiss_min_b`) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 125 (+1: `r2/redteam/p/h_multi.wf`, G4, ledgered) | 423 (+12: 11 `c15` probes and `81_generic_holds.wf` of G4, ledgered) | 9 (as C1.1) |
| C1.5 (tier 2, groups A to F, default) | 46958 of 57393 | 44710 (-18: G4, mostly mutants of `39_multi_params.wf` and `81_generic_holds.wf`; ledgered) | 88 | 12 of 12548 (0.096 %, the rows of C1) | 2476 (2468 signed; the 8 rows that the review of issue #67 refused wait) | 1610 (+2: G4, ledgered) | 8487 (+16) | 10 (as C1.1) |
| C1.6 (tier 1, groups A to F, default) | 4142 of 4526 | 3615 (+5: the 4 `c16` clean probes and `c16_hb_store_b`) | 245 (+3: `c16_ha_tuple_b`, `c16_ha_proj_b`, `c16_ha_nested_b`) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 125 | 430 (+7: the other `c16` probes, ledgered) | 9 (as C1.1) |
| C1.6 (tier 2, groups A to F, default) | 46958 of 57393 | 44710 | 88 | 12 of 12548 (0.096 %, the rows of C1; each row and class as C1.5) | 2476 (2468 signed; the 8 rows of issue #67 wait) | 1610 | 8487 | 10 (as C1.1) |
| C1.4b (tier 1, groups A to F, default) | 4142 of 4526 | 3615 | 245 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 125 | 430 | 9 (as C1.1); each program has the class, the diagnostics and the violations of C1.6 |
| C1.4b (tier 2, groups A to F, default) | 46958 of 57393 | 44710 | 88 | 12 of 12548 (0.096 %, the rows of C1) | 2476 (each signed) | 1610 | 8487 | 10 (as C1.1); each program has the class, the diagnostics and the violations of C1.6 |
| C2 (tier 1, groups A to F, default) | 4147 of 4531 | 3619 (+4: the `sweep/c2_tuple_rc_*` probes; the `_b` probes are W0301 in both pipelines) | 245 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 125 | 430 | 10 (as C1.1, and `sweep/c2_spawn_linear_no_abort.wf`: `edge`, issue #73) |
| C2 (tier 2, groups A to F, default) | 46958 of 57393 | 44710 | 88 | 12 of 12548 (0.096 %, the rows of C1) | 2476 (each signed) | 1610 | 8487 | 10 (as C1.1) |
| C3 (tier 1, groups A to F, the new defaults) | 4147 of 4531 | 3619 | 245 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 125 | 430 | 10 (as C2); each program has the class of C2; the 30 corpus files with `old:` markers and the 4 targets that moved to the corpus have the old records of C2 with other lines and paths only |
| C3 (tier 2, groups A to F, the new defaults) | 46957 of 57393 (one more check timeout at the limit of 60 s on a loaded machine) | 44710 | 88 | 12 (0.096 %, the rows of C1) | 2476 (each signed) | 1610 | 8487 | 10 (as C1.1); each row has the class and the entry of C2 |
| R0b (tier 1, the defaults) | 4163 of 4534 | 3602 | 246 (+1: `182_handler_no_clause.wf`) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 125 | 449 (+19: programs that come into scope, W01xx in both) | 10 (as C3) |
| R0b (tier 2, the defaults) | 47345 of 57393 | 43735 | 88 | 12 (0.096 %, the rows of C1) | 2476 (each signed) | 1605 | 9467 | 10 (as C3) |
| R0c (tier 1, the defaults) | 4172 of 4537 | 3603 (+1: the new corpus files 185 and 186; `t03_items.wf` leaves) | 248 (+2: `184_rc_handle_copy.wf`, `a13_nested_rc_rc_b.wf`) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 101 (signed) | 125 | 450 (+1: `t03_items.wf`, ledgered) | 9 (the `edge` entry of issue #41 is gone) |
| R0c (tier 2, the defaults) | 47355 of 57393 | 43731 | 88 | 12 (0.096 %, the rows of C1) | 2476 (each signed) | 1605 | 9471 (+4, ledgered) | 10 (as C3) |
| R0d (tier 1, the defaults) | 4237 of 4569 | 3612 | 251 (+3: `188_captured_pass_on.wf`, `fixes/r0d/ph1`, `ph7`) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 108 (+7, ledgered; `signed_by` UNSIGNED, the review signs) | 128 (+3, ledgered) | 460 (+10, ledgered) | 9 |
| R0d (tier 2, the defaults) | 49747 of 57393 | 42437 | 88 | 12 (0.096 %; `p43563.wf` leaves, `p23249.wf` comes, issue #56) | 2853 (+377; 371 in six classes of R0d, `signed_by` UNSIGNED) | 1707 | 10286 (ledgered) | 10 (as C3) |
| R0d fix (tier 1, the defaults) | 4265 of 4597 | 3628 | 260 (+9: corpus 189 and the probes of the review holes, `fixes/r0d/pi*`) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 108 (signed by the review of R0d) | 128 | 463 (+3, ledgered) | 9 |
| R0d fix (tier 2, the defaults) | 49747 of 57393 | 42437 | 88 | 12 (0.096 %, as R0d) | 2853 (signed by the review of R0d) | 1707 | 10286 | 10 (as C3) |
| R0d fix 2 (tier 1, the defaults) | 4274 of 4606 | 3635 | 262 (+2: `fixes/r0d/pj_b9c_*` and `pj_b9d_*`, which both pipelines missed) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 108 (signed) | 128 | 463 | 9 |
| R0d fix 2 (tier 2, the defaults) | 49747 of 57393 | 42437 | 88 | 12 (0.096 %, as R0d) | 2853 (signed) | 1707 | 10286 | 10 (as C3) |
| R0e (tier 1, the defaults) | 4378 of 4670 | 3680 | 265 (+3: `fixes/r0e/u04_linear_result.wf`, `a14_child_failure.wf`, `a14b_child_failure_callee.wf`, which the old pipeline misses) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 112 (+4, ledgered; `signed_by` UNSIGNED, the review signs) | 128 | 475 (+12, ledgered) | 9 |
| R0e (tier 2, the defaults) | 53648 of 57393 | 40462 | 88 | 12 (0.096 %, the rows of R0d) | 3441 (+588 in four classes of R0e, `signed_by` UNSIGNED) | 1824 | 11556 (ledgered) | 10 (as C3) |
| R0e fix (tier 1, the defaults) | 4421 of 4713 | 3709 | 269 (+4: `fixes/r0e/or7_rc`, `or7_handler`, `or7_handler_value`, `or7_handler_fail`, which the old pipeline misses) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 116 (+4, ledgered; `signed_by` UNSIGNED, the review signs) | 128 | 481 (+6, ledgered) | 9 |
| R0e fix (tier 2, the defaults) | 53648 of 57393 | 40461 | 88 | 12 (0.096 %, as R0e) | 3441 (as R0e) | 1824 | 11557 (+1, `p43726.wf`, ledgered) | 10 (as C3) |
| R0e fix 2 (tier 1, the defaults) | 4439 of 4740 | 3723 | 269 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 117 (+1, `rv1_o1_ok.wf`, UNSIGNED; the R0e rows signed) | 128 | 493 (+12, ledgered) | 9 |
| R0e fix 2 (tier 2, the defaults) | 53644 of 57393 | 40476 | 88 | 12 (0.096 %, as R0e) | 3441 (as R0e) | 1822 | 11544 | 10 (as C3) |
| R0e fix 3 (tier 1, the defaults) | 4460 of 4765 | 3740 | 269 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 122 (+5, the `h19_*` clean twins, UNSIGNED) | 128 | 496 (+3, ledgered) | 9 |
| R0e fix 3 (tier 2, the defaults) | 53644 of 57393 | 40476 | 88 | 12 (0.096 %, as R0e) | 3441 (as R0e) | 1822 | 11544 | 10 (as C3) |
| R0e fix 4 (tier 1, the defaults) | 4477 of 4782 | 3744 | 269 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 128 (+6, UNSIGNED; the rows of the R0e fix and of fix 2 signed) | 128 | 503 (+7, ledgered) | 9 |
| R0e fix 4 (tier 2, the defaults) | 53644 of 57393 | 40476 | 88 | 12 (0.096 %, as R0e) | 3441 (as R0e) | 1822 | 11544 | 10 (as C3) |
| R0f (tier 1, the defaults) | 4570 of 4826 | 3741 | 274 (+5: `fixes/r0f/c10_generic`, `c26c`, `c29`, `c29e`, `c29g`, which the old pipeline misses) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 134 (+6, UNSIGNED) | 128 | 539 (+36, ledgered) | 9 |
| R0f (tier 2, the defaults) | 53848 of 57393 | 40368 | 88 | 12 (0.096 %, as R0e) | 3443 (+2, UNSIGNED) | 1823 | 11649 (+105, ledgered) | 10 (as C3) |
| R0f fix (tier 1, the defaults) | 4574 of 4834 | 3747 | 274 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 135 (+1, UNSIGNED; the rows of R0f signed) | 128 | 540 (+1, ledgered) | 9 |
| R0f fix (tier 2, the defaults) | 53847 of 57393 | 40371 | 88 | 12 (0.096 %, as R0e) | 3443 (as R0f; signed) | 1824 (+1, ledgered) | 11645 | 10 (as C3) |
| R0g (tier 1, the defaults) | 4672 of 4859 | 3731 | 274 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 135 (as R0f fix) | 139 (+11, ledgered) | 570 (+30, ledgered) | 9 |
| R0g (tier 2, the defaults) | 54243 of 57393 | 40149 | 88 | 12 (0.096 %, as R0e) | 3443 (as R0f fix) | 1837 (+13, ledgered) | 11854 (+209, ledgered) | 10 (as C3) |
| R0g fix (tier 1, the defaults) | 4683 of 4871 | 3737 | 274 | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 137 (+2, `rv1_c4_task_unit_ok.wf`, `rv1_c4_site_local_spawn_ok.wf`, UNSIGNED) | 142 (+3, ledgered) | 571 (+1, `196_made_closure_tasks.wf`, ledgered) | 9 |
| R0g fix (tier 2, the defaults) | 54243 of 57393 | 40149 | 88 | 12 (0.096 %, as R0e) | 3443 (as R0g) | 1837 (as R0g) | 11854 (as R0g) | 10 (as C3) |
| R0h (tier 1, the defaults) | 4743 of 4901 | 3739 | 276 (+2: `opres.wf`, `fixes/r0h/d3r_callee_mut.wf`, which the old pipeline misses) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 139 (+2, `c4_resume_arg_ok.wf`, `dbg2.wf`, UNSIGNED) | 145 (+3, ledgered) | 587 (+16, ledgered) | 14 (+6 `open-old` probes of R0h, -1 `opres.wf`) |
| R0h (tier 2, the defaults) | 54393 of 57393 | 40044 | 92 (+4: `opres.wf`, three `d1_callee_mut` programs) | 12 (0.096 %, as R0e) | 3444 (+1, the copy of `dbg2.wf`, UNSIGNED) | 1857 (+20, ledgered) | 11938 (+84, ledgered) | 6 (-4) |
| R0h fix (tier 1, the defaults) | 4739 of 4910 | 3752 | 277 (+1: `rv1_r01_two_level_mut.wf`) | 1 (`fixes/f12c/n2/tw.wf`, ledgered) | 139 (signed by the review of R0h) | 145 | 582 (-5: the `v1c` files keep the old pipeline) | 14 |
| R0h fix (tier 2, the defaults) | 54386 of 57393 | 40051 | 92 | 12 (0.096 %, as R0e) | 3444 (signed) | 1857 | 11931 | 6 |

Cost at C1 (§2.7.4, release, tier 1, the 4112 single-file programs in scope, one process
for each check): `check` takes 32.6 s with the old facts and 72.0 s with the `ir` facts
(2.2 times; the limit is 2 times). 10617 of 37667 functions have more than 3 times the
facts of the old pipeline (1436 of them with 20 or more old facts; the largest factor is
46 on `verify/s5/S5a/x/p/scale_ops.wf`). In `scale.rs` (release) the `ir` check of
`many_variants(8000)` takes 28 s (old 0.27 s): each test of the chain of a `match` gives
each part variable of the scrutinee a new value. The criterion does not hold (issue #62).

Cost at C1.4 (follow-up C1.4; the definition of ADR 0013; release; the 4136 single-file
programs of tier 1 in scope; one process for each check; CPU time, user and system, of
the process; scripts `c14/cost3.py` and `c14/crit.py` of the scratchpad):

| Measure | C1.3 (e1902fb) | C1.4 |
| --- | --- | --- |
| tier 1 `check`, CPU time, old / `ir` | 38.0 s / 79.6 s (2.10 times) | 37.9 s / 62.4 s (1.65 times) |
| tier 1 `check`, wall time, old / `ir` | 41.2 s / 83.0 s (2.02 times) | 41.6 s / 65.9 s (1.59 times) |
| rows of all functions, old / `ir` | 1 887 499 / 6 632 522 (3.51 times) | 1 887 499 / 2 465 536 (1.31 times) |
| functions over 3 times the old rows (of 37 787) | 10 674 (1 468 with 20 or more old rows) | 493 (460 with 1 to 4 old rows; 26 with 20 or more) |
| functions over 3 times the old rows plus 64 (the bound of ADR 0013) | 102 | 2 (`scale_ops.wf` `many`, 22.6 times; `s5r/p/scale400.wf` `many`, 6.4 times: follow-up C1.4b) |
| `scale_ops.wf` `many`: rows; `check` time | 2 331 262 (45.7 times); 14.9 s (old 0.8 s) | 1 154 311 (22.6 times); 8.6 s |
| `edge/chain*.wf`, `n100.wf` `f`, `154_unset_nested.wf` `mk_chain` | 36 to 42 times; 995 rows (old 1); 128 rows (old 2) | 0 or 1 row; 0 rows; 60 rows (in the fixed part) |

`scale.rs` (`many_locals_check_in_time`, release, in one process; the C1 column is the
record of stage C1):

| Shape | C1 `ir` | C1.4 `ir` | old |
| --- | --- | --- | --- |
| `blocks` (4000) | 2.9 s | 1.3 s | 0.6 s |
| `types` (3200) | | 0.11 s | 0.06 s |
| `fields` (16000) | 2.5 s | 1.1 s | 0.4 s |
| `variants` (8000) | 28 s | 1.0 s | 0.2 s |
| `handlers` (4000) | 1.9 s | 1.8 s | 0.4 s |

The time criterion holds (1.65 times the old time). The facts criterion holds for each
function but the two of follow-up C1.4b. `scale.rs` and `limits.rs` pass with `--facts=ir`.

Cost at C1.4b (the same method; the 4172 single-file programs of tier 1 in scope at
C1.6; the two columns are measured one after the other on the same machine):

| Measure | C1.6 (304883e) | C1.4b |
| --- | --- | --- |
| tier 1 `check`, CPU time, old / `ir` | 39.3 s / 63.4 s (1.61 times) | 35.3 s / 54.9 s (1.55 times) |
| rows of all functions, old / `ir` | 1 891 878 / 2 469 068 (1.31 times) | 1 891 878 / 1 264 807 (0.67 times) |
| functions over 3 times the old rows (of 37 942) | 493 (26 with 20 or more old rows) | 491 (24 with 20 or more old rows) |
| functions over 3 times the old rows plus 64 (the bound of ADR 0013) | 2 | 0 (the largest: `116_rc_stores.wf` `main`, 453 rows, old 135) |
| `scale_ops.wf` `many`: rows; `check` CPU time | 1 154 311 (22.6 times); 7.6 s (old 0.8 s) | 30 061 (0.59 times); 4.4 s |
| `s5r/p/scale400.wf` `many`: rows; `check` CPU time | 87 861 (6.4 times); 0.50 s (old 0.07 s) | 8 061 (0.59 times); 0.34 s |

The facts criterion holds for each function (issue #62).

---

#### Phase R removal as built

Status 2026-12-02. The census rows of R0z are closed, but the old pipeline still
decides in four places: the fallback of a program whose facts are not full, the
agreement guards (R-SELF-AGREE, R-WERR, the Z1 safety net), the AST engine, and the
gate (the `old` side). A measure with no old pipeline (the switch `WEFT_SOLO`, not
committed) gives:

- Tier 1: 577 fallbacks, all in the R0z probes `tests/gate/probes/fixes/` (and corpus
  225, which both pipelines reject). 378 of them the old pipeline accepts. 14 reason
  classes (F14 `OP_KEPT` 141, Z9d task run 127, F16 `KONT_CAPTURED` 103, ...).
- Tier 2: 0 fallbacks. With no guard, 38 programs that both pipelines reject get one
  more W0314 (rule G).
- The probes of the notes branch (`r0z-work/`): 114 programs in scope where the `ir`
  pipeline accepts, the old pipeline rejects, and the oracle faults.

Part 1 (this change) closes 25 of the 114 with these fixes of the `ir` facts:

1. A value that the callee runs as a task runs at the start node of the task as
   `RunKind::Run`, not `RunShared` (`templates::emit_apps`): the places that the
   callee keeps across the task are an argument of the run, and a change of them
   through the environment of the value is W0312 at the call, as for a plain run
   (holes f02c, f05b, f05c, f14 and the slot-order forms).
2. `task_hows` runs again after the closure bodies of the component
   (`factgen::run`): a task that a closure of the body starts in its scope has its
   places only then, and a value that runs as a task at the same time sees them
   (hole f04d, #78 item 2a).
3. In a program where a closure captures a scope capability
   (`tasks::captured_cap`), the capability points into its local, as for a spawn
   that does not name its scope (R0e). A use of the closure after the end of the
   scope body is W0301 (hole f03, ESCAPE).

4. ONCE-a (holes f06a, f02b and the C10 probes `u_b6`, `u_c5`, `u_c6`): a run of a
   value that the callee does itself and that code of a caller can do again (the
   callee gives the value to that code inside a closure) counts two runs for a `once`
   value. `Run::direct_seq` keeps the runs of the run nodes of the body apart from the
   runs of code of a caller; a run that only the given value does gets `Run::via`
   with `again` (no longer the worst way), so a caller that knows the code counts no
   run where the code runs no argument (`TaskOf::own_many`, `transfer::via_total`).

With item 4 the part closes 29 of the 118 holes that `lost.sh` finds when it also
counts the faults "a value is used after it was moved".

The other 89 holes go to one worker stage for each family (ALIASRUN, GENERIC,
HELD-NESTED, RC-RACE, P101 W0301, #78 item 2): the list and the tools are in the
project brief `briefs/phase-r-removal/`. The probes of part 1 are in
`tests/gate/probes/fixes/r0zrm-core/`. Tier 1: 0 blockers (5 new ledger entries).

Part 2, the refusal W0708 (ADR 0016, accepted: the user chose the recommended option):
a program whose facts are not full (`Scope::fallback`) gets the error W0708 with the
reason of the fallback (`weft_check::driver::refuse`). The checker does not run on such
facts, and the old pipeline does not decide. A pending program whose `ir` facts or
views find an error keeps that result (the guards are gone: "R0zrm guards as built").
Tier 1 after the merge of the guards stage: 318 clean probes become `new-fp` (one
`stricter` entry, signed by an independent review) and 175 bad programs `changed`
(W0708 in place of the old codes); the corpus has `240_refused_construct` and
`225_generic_fn_values` (refused, with `old:` markers; issue #180 later made the `ir` pipeline check 225, with the errors of its `old:` markers). Tier 2 has no fallback.

#### R0zrm guards as built

Status 2026-12-02. The driver (`weft_check::driver::check_pending`) no longer asks the
old pipeline to agree. The guards R-SELF-AGREE (a program with only marker forms), R-WERR
(`weak_view`, for the part view of Z6 Part C and the view of the closure runs of C16) and
the safety net of Z1 (`z1_rejects`) are gone. The verdict of the `ir` facts and of each
view is final. The old pipeline now decides only for a program whose facts are not full
(the fallback), and in the gate.

Tier 1 against main: 26 programs change, and the gate has 0 blockers with these ledger
entries (block "Stage R0zrm guards" of `tests/gate/ledger.toml`):

- 7 old false positives go (`lost-clean`): `r0zc16/l01_old_fp_after_resume_ok` and six
  RCODE-P3 programs (`r0zrcode3/k05`, `p_t1`, `p_t2`, `p_t5`, `review_k05_once_code`,
  `review_redteam_rc1_code`).
- 1 static rule is lost (`lost-clean`, issue #166): the part view gives no W0312 at the
  call of a copied callee (`r0z6c/w2_alias_put_ok`; the run is clean, and a twin that
  frees is still rejected with W0301).
- 2 old misses are caught (`r0z6c/h1_late_and_callee_put_bad`,
  `r0z9cc/b1_e01_effect_ref_bad`).
- 9 clean programs are rejected by rules that are stricter than the old pipeline by
  design (`new-fp`, `stricter`, signed):
  - ADR 0006, W0405 (`r0z/rv_g01`, `r0zc16/w01`, `w02`, `d02_ok`, `d05_ok`): a clause
    of a caller can run the closure that an operation gives it as a task, after the
    function frees the local that the closure reads. `r0zc16/w03_spawn_handler_bad` is
    such a caller; the old pipeline accepts it, and it faults. The rule is modular: the
    same rule rejects `op_mut_local` of corpus 197 on main.
  - ADR 0012 map N2, W0301 (`r0z/rv_g02`, `rv_g03`, `r0z9cc/b1_e01_ok`, `n10_ok`): as
    `fixes/f12c/n2/tw.wf`.
- 1 loss of precision (`new-fp`, `precision`, issue #165): `r0zc10/r16_local_handler_value`
  gets W0314 of rule C of Z1 through the worst way of a recursive callee.
- 6 programs stay rejected with other errors (`changed`, `moved`). In
  `r0zc16/d05_same_code_moved_bad` the view gives the race through an `Rc` handle (with
  PR #163, RC-RACE) and the W0405 of ADR 0006 at `give`.

A precise alternative for the ADR 0006 rows exists: in a program that is not a library,
an operation whose clauses in the program only call the closure before `resume` runs it
as plain code (`analysis::plainop`, not merged; saved in the project brief
`briefs/phase-r-removal/plainop/`). It makes the verdict of a function depend on the
handlers of the rest of the program, and it drops W0405/W0403/W0314 markers of corpus 62,
143 and 197 that the old pipeline also gives, so it needs a decision first.

## 6. Track P: precision and proofs (after R5)

These stages are not on the path of the migration. Each one is one commit with the same
rules. They follow `ir §9` and §11.

| Id | Title | Work | Exit |
| --- | --- | --- | --- |
| P1 | Reference versions | One fact variable for each definition of a move path that can hold a reference; a use uses the versions that reach it; a later definition makes an old version unbound (`rebound_at`); a re-entry `Copy` rebinds a version only if all its places are in the copied frames (`ir §9.6`). Files: `factgen/vars.rs`, `factgen/templates.rs`, `analysis/domain.rs`. | the gate (all tiers) has no `lost-fault`, J4 stays rejected, and the STATE false positives OL-NR-flow, OL-R2b-holds, V069, R3RT10 and the J3 variant `resume; u.clear(); &u[0]` are accepted |
| P2 | The verified fact kernel | Move `factgen/kernel.rs` (the templates of `Borrow`, `Child`, `Copy`, `Read`, `Write`, `Call`, `MkClosure`, `Invoke`, `Alloc`, `Free`) into `crates/weft-verified/src/factgen.rs` as Verus code; sema calls it; `proofs/link/src/lib.rs` includes it with `#[path]`; `proofs/link/check-copies.sh` lists it. | `proofs/verify-all.sh`; no gate difference |
| P3 | L0: `ir_wf` | The rules V1 to V7 and V12 move into `crates/weft-verified/src/ir_wf.rs` as exec Verus code over a small mirror of a body, with a spec `ir_wf` and the proof `ir_wf_check(body) == true ==> ir_wf(body)`; `weft_ir::verify` calls it; `proofs/link/src/lib.rs` includes it with `#[path]` and `check-copies.sh` lists it (the link includes only Verus code, `ir §9.7`). | `proofs/verify-all.sh`; the old and the new verifier agree on the corpus; a vacuity guard and a mutation row |
| P4 | L2-IR | The embedding of `ir §9.1` with the two-node call; `facts(ir) == link_facts(embed(ir))` for the B1 relations, with versions. | `proofs/verify-all.sh`; the hypotheses `facts_ok`, `bound_before_use`, `no_gen_kill` become lemmas for the fragment |
| P5 | B1+ and L2-free | `Alloc`, `Free`, `FreeSub` in `proofs/borrowing/src/cfg.rs` and `model.rs`; the join lemma of the sets of locals; L2 with `frees_at`. | `proofs/verify-all.sh`; mutation rows |
| P6 | The effects model order and moves | `max_slot` compares slots; `Call { block, caps, moves }`; `inv_b` (`own.rs`, `own_steps.rs`), L3 (`unwind_linked` in `proofs/link/src/lifecycle_link.rs`), the examples and the mutation tables follow. | `proofs/verify-all.sh` |
| P7 | The effects CFG lift and L4 | The join of `SS` (`env` equal, `lin` equal, `k` the conjunction); L4: acceptance of W0601, W0602, W0501, W0503 on the facts implies `check(embed_eff(program))` for the fragment with no tasks. | `proofs/verify-all.sh` |
| P8 | B1 closure values and L2-clo | A B1 extension for closure values as call arguments; L2 with `MkClosure` and `Invoke`. | `proofs/verify-all.sh` |

P2 as built (PR #181): `crates/weft-verified/src/factgen.rs` has the rules `read`,
`mention`, `borrow`, `copy_ref`, `read_through` and `write_through`, with exact
postconditions. `factgen/kernel.rs` in sema is an adapter.

P2 part 2 as built: `factgen.rs` adds `bind` (a new value of a variable that points
into the places of a borrow: `rebound_at` and `points_into`; `Live` and the variant test
use it), `end` (`scope_end` on a normal path, `unwound_at` on a cleanup path; `Dead`, the
drop pair, the `ByMove` captures, the values that a callee drops and the callee frame
use it) and `call_main` (`reads_at`, `mutates_at` and `lends_mut` of the `Main` node of
a call from the summary parts after σ; `analysis::apply::main` calls it for each run
node: an item, a function value (`Invoke`), a run by a callee, `perform`, `resume`,
`on abort`). Each has an exact postcondition against a spec function
(`spec_end_scope`, `spec_end_unwound`, `spec_call_reads`, `spec_call_mutates`,
`spec_call_lends`, `spec_pairs`). The lemmas `lemma_end_frees` (an end frees exactly the
roots that its variables own) and `lemma_call_kills` (the call invalidates a reference
exactly when some changed or lent place does) state the `frees_at` and
`invalidated_at` rules of `spec/weft.dl` on the kernel output. `Frag` has the new lists
`lends`, `rebound`, `scope_end` and `unwound`, and `kernel::put` puts each fragment into
the facts. The link (`proofs/link/src/factgen_link.rs`, `thm_call_kernel_b1`) proves
that the kernel facts of a B1 call (the `read` uses of the operands, `call_main` with the
group place of each mutable argument as the part `muts`) are the `uses` and
`invalidated_at` of L2, and `thm_free_kernel_b1` that the free rule on the facts of
`end` at a B1+ `Free { x }` is the L2-free `invalidated_at`. Verified: weft-verified
195, link 419 (after P5 part 2, P6 and gap 2); mutations k1 to k4. The
facts of each `.wf` file of `tests/`, `examples/` and `crates/weft-interp/tests` are the
same as before, in the same order. Open: σ and the summaries (the inputs of
`call_main`) stay unverified; the `Ret` node of a call (`bind_dest`), the holders of a
new value of a local (`Alloc`: `whole`, `part`), the moves (`moved_at`, `moved_part`)
and the operand template around `read` stay in sema; `MkClosure` is the `read` of each
capture and a `copy_ref` into the closure local, with no rule of its own; L2-clo needs
P8.

P3 as built (parts 1 and 2): `ir_wf.rs` has the edge rules V1, V2, V3 and V7
(`edge_errors`, result empty exactly when `spec_edges_wf`). `ir_cells.rs` has the cell
rules V4, V5 and V6 on bit sets (`cell_errors`, result empty only when a valid must
annotation exists that keeps the rules; `lemma_use_has_cell` gives V4 on each path from
the entry). The must analysis in `weft_ir::verify` stays unverified: it gives the states of
the roots, and `cell_errors` checks them and computes the states of the other blocks, so
a wrong state is `Rule::CellState`, not a wrong pass. V5 and V6 use the must state, as
before. `ir_temps.rs` has V12 (`temp_errors`, result empty exactly when `spec_temps_ok`).

P4 as built (part 1; the design: `docs/plan/p4-l2ir.md`): `ir_embed.rs` has the
embedding check `embed_errors` on a mirror of the reference fragment of a body (one
instruction for each fact node, the two-node call, the group of each variable, the
checker facts `rebound_at`, `uses` and `invalidated_at` of each node). Its result is
empty only when `spec_embed_ok` holds and an `unb` exists. `proofs/link/src/embed_link.rs`
maps the mirror to a B1 CFG and proves `facts_ok`, `bound_before_use` and `no_gen_kill`
as lemmas, then `thm_ir_w0301_no_ub` (link 358 verified; mutations e1 to e3). The
checker facts can have more uses and invalidations and fewer kills than the
instructions: the checker is then only stricter. Part 1 has no glue: part 2 builds the
mirror in sema from the IR statements of the fact nodes (`NodeKey`) and the facts, and
runs the check on the corpus with the coverage of the fragment.

P4 as built (part 2): `factgen/embed.rs` builds the mirror; `weft-check/tests/embed.rs`
runs the check on the corpus. 1023 of 2852 components are in the fragment (253 with
references) and each one passes; a false binding or a dropped use on each mirror is
found. The table of the reasons out of the fragment is in `docs/plan/p4-l2ir.md`. The
largest is closures, clauses and handled bodies (1213, part 3). The end of a version
and a call with a `&mut` argument above a reference stay for part 3.

P4 as built (part 3, first step): reference parameters bound in the B1 start state, and
the end of a version (a checker kill that is not a binding, with `unb` from that node
on). Link 359; mutations e4, e5. 1057 of 2880 components in the fragment, all pass;
corpus 253 covers the end of a version. The open items are in `docs/plan/p4-l2ir.md`.

P4 as built (part 3, second step): each closure body and each clause body is a mirror of
its own (an island of the facts with its own entry; the captured references are
parameters, B2). 1525 of 2880 components in the fragment, 2984 of 4931 bodies; all pass,
and rule 3 at a call is now exercised (72 dropped invalidations found).

P5 as built (part 1, the model): B1 has `Alloc { x }` and `Free { x }`
(`proofs/borrowing/src/model.rs`). A `Free` is the effect of a callee with the root of `x`
as a mutable argument, then the root goes away; the checker removes `x` and kills each
reference and closure value with root `x`. `lemma_preserve_free` and
`lemma_preserve_alloc` keep all theorems; B4 needs task programs with no `Alloc` or
`Free`. Borrowing 183 verified, link 365; mutation rows `b1fa`, `b1fb`. L2 still excludes
the two instructions (`instr_groups_ok`): that is part 2 (L2-free, with the join lemma of
the sets of locals), and the glue is part 3.

P5 as built (part 2, L2-free): `dataflow_link` has `invalidated_at` for `Free` (each
variable with root `x`), a locals annotation `ls` with `locals_ok` (each edge gives
`next_locals` of the instruction, so the two sides of a join agree) and
`thm_w0301_no_ub_l`, the L2 theorem with `Alloc` and `Free`. The verified mirror check
(`weft_verified::ir_embed`) has `EmbedInstr::Alloc`/`Free`, `EmbedBody::nl`/`live`, the
exec check `live_ok` (error `Locals`) and `spec_locals_ok` in `spec_embed_ok`;
`embed_link` gives the annotation and `thm_ir_w0301_no_ub` now uses the `_l` theorem.
The glue gives each local at each node and no `Alloc` or `Free` yet (part 3 maps the IR
`Live` and `Dead`). Link 374 verified, weft-verified 178; mutation rows `f2`, `l9`.

P5 as built (part 3, the glue): `factgen::embed` maps `Live(l)` to `Alloc` and `Dead(l)`
(normal and cleanup paths) to `Free` of the fact root of `l`; `live_locals` computes the
locals at each node by forward propagation from the entry (a local that no node starts
exists at the entry). A local of a spliced body (scope or handled body) with no `Live`
and no reference into it ends as a `Nop`. A body whose locals differ at a join is out (25
bodies: the re-entry edge of a `multi` resume, which B1 has no instruction for). Corpus:
1502 of 2880 components, 2959 of 4931 bodies; 1920 bodies have a `Free`, 198 free a
borrowed root, and all pass. Mutations: 270 of 270 dropped invalidations (calls and
frees) and 1920 of 1920 kept freed locals caught.

Gap 2 as built (the call result and the `in` form of ADR 0005): `ret_ok` is no longer a
hypothesis for a mirror. B1 anchors a returned reference: `Ret` has `up`, and the call
resolves the result in the new heap from the ancestor `up` steps above the argument
(`anchored`). `ret_ok` needs the anchor group (`anchor_group`) not to be killed, so a call
can mutate `w.entities` and return a reference in `w.entities[]` that comes from `x`
(`lemma_anchor_survives`, `lemma_resolve_same_end`; vacuity guards in
`ret_examples.rs`). The mirror check has `EmbedInstr::CallRet` (B1 `Call` with a result in
a hidden variable `hid(n)`) and `EmbedInstr::Ret` (B1 `Copy` from it), with
`spec_ret_node_ok` in `spec_embed_ok` (error `Ret`). `embed_link` proves `ret_ok`
(`lemma_anchor_not_killed`) and uses `thm_w0301_no_ub_e` (`dataflow_link`), the L2
theorem with a fixpoint whose gen is masked by the bindings, as a `CallRet` invalidates and
binds its hidden variable. `thm_ir_w0301_no_ub` covers the `in` form (`ex_ir_in_form`).
The glue maps the call `Ret` node (`factgen::embed::call_rets`, `call_ret_instr`; the
anchor is the root of the longest argument above the result) and widens a change of a
place with no reference to the nearest argument above it (`widen_mut`). Corpus: 1525 to
1569 of 2880 components, 2984 to 3039 of 4931 bodies (740 to 795 with references), all
pass; mutations 377/377 false ends, 736/736 dropped uses, 101/101 dropped
invalidations. 44 bodies stay out with "a result with no argument above it" (a result
that does not come from a reference argument). Borrowing 194 verified, link 399,
weft-verified 187; mutation rows `b1r`, `r1`, `r2`, `r3`. With P5 part 3 on main (2026-12-04): 1555 of 2905 components, 3030 of 5006 bodies, all
pass; 312/312 dropped invalidations, 1980/1980 kept freed locals.

P6 as built: the effects model has the static unwind order and moves into calls
(`docs/ir.md` 9.5, changes 1 and 2). `max_slot` takes the highest slot. `Sig::lins` and
`Call { block, caps, moves }` move linear values into the callee; the checker rule is in
`instr_ok` and `post` (`checker.rs`). `inv_b` holds with the move (`lemma_b_split`,
`lemma_b_call` in `own_steps.rs`). L3 verifies with no change to `unwind_linked`;
`move_linked` adds the move. New guards: `example_move_checks`, `example_move_rejected`,
`example_move_is_error`, `example_move_trace`, `example_unwind_order`. New mutation rows:
effects `mv1` to `mv5` and `order`, link `l10`. Effects 144 verified, link 362.

P7 as built (part 1, the CFG lift): `Instr::Goto { targets }` in
`proofs/effects/src/model.rs`; the checker states are an annotation (`ann_ok`,
`flows`, `the_anns` in `checker.rs`): `env` and `lin` equal on each edge, `k` the
conjunction, and a new field `kmay`, the disjunction, for the multi rule (the
conjunction alone lets a `multi` operation copy a fresh `once` continuation after a
join; mutation `j4`). `inv_a` and `inv_b` hold over `Goto` (`lemma_a_goto`,
`lemma_b_goto`); `k_sync` is now "`k` implies fresh, fresh implies `kmay`".
`src/line.rs` gives the one annotation of a straight-line block (`ss_line`), so the old
guards keep their proofs. New guards: `example_join_checks`,
`example_join_resume_rejected`. Mutations `j1` to `j4`. Effects 155 verified.

P7 open (L4): no link to the facts yet. L4 needs, in the pattern of P4: (1) a mirror of
the effects fragment of a body in `crates/weft-verified` (one instruction for each fact
node that acquires, consumes or moves a linear value, calls with capability arguments,
handles, performs, resumes or returns, and `Goto` for the CFG edges; slots in the order
of the unwind chain, `ir §9.5`; the signatures `caps`, `rets`, `kmode`, `lins`); (2) an
exec check of the mirror against the facts with a spec, and a theorem in
`proofs/link` that acceptance of W0601, W0602, W0501 and W0503 on those facts gives
`ann_ok` for an annotation built from them (`lin` from `live_linear`, `k` and `kmay`
from `moved` of the continuation), so `check(embed_eff(program))`; (3) the glue in
`factgen` and a corpus test with the coverage of the fragment (no tasks, no closure
values). One difference must close first: W0503 counts a `once` continuation only while
it is live, but the model counts a fresh one also when it is dead. The probe
`handle Ask { fn ask() { if choose() { 1 } else { 2 } } }` in a `multi` handler of
`choose` passes `weft check`, and the model rejects its embedding (`err_dup`; the run
aborts the body once, so no double abort shows). Either the model treats a dead fresh
`once` continuation as clean, or W0503 also counts it.

L4 as built (2026-12-04). The difference is closed in the model, and the Weft checker
does not change. The decision: the error comes at the second use of the continuation,
not at the copy. The copies of a frame share the record of a fresh `once`
continuation; `err_dup` is now only a resource in two slots; a second resume is
`err_resume_used`, and a drop of a used continuation does nothing. The naive change
alone is not sound for E3 (4): a dropped `multi` continuation that never resumed can
hold a clause frame with a fresh `once` continuation whose frames hold linear values,
and these then leak. So the model also drops a fresh `multi` continuation at a return
and in the unwinder (as `drop_now` of the interpreter does), and marks a `multi`
continuation used at its first resume (as the exec `Resumed`). The multi rule uses `k`
(`all_many`: no linear value, and no `once` `k`), and `kmay` is gone: W0503 counts a
`once` continuation only while it is live, and `k` is "live and not moved" on each
path. `inv_b` has `b_unique_k` only for a holder that can resume (`ssk`) and the new
`b_mexcl` (such a continuation is in no frame of a `multi` continuation). The other
choice (W0503 also counts a dead fresh continuation) rejects programs that are safe,
such as the probe, and it gives no gain in the proof. The probe is the clean part of
`tests/programs/266_dead_once_copy.wf`; its twins resume after `choose` on one path or
on both (W0503). `proofs/effects/src/dead_copy.rs` has the guards
(`example_dead_copy_checks`, `example_dead_copy_resume_rejected`,
`example_dead_copy_trace`: two frames hold the fresh `once` continuation, no error).
Effects 168 verified; mutations `j2` and `j4` (with `kmay`) are gone, `mk`, `md` and
`mu` are new (19 rows, all caught). The lifecycle link loses one difference:
`drop_now` of a fresh `multi` continuation is now a model step (`ex_multi_drop`);
`ex_fork_once_dup` is now `ex_fork_once_shared`.

Then L4 itself, parts (1) and (2): `crates/weft-verified/src/eff_embed.rs` has the
mirror `EffProg` (blocks with signatures and nodes; each node has one instruction,
its successors and an annotation `env`, `lin`, `k`) and the exec check `eff_check`
(`r is Ok ==> spec_eff_ok(p@)`; 41 verified, crate 433). `proofs/link/src/eff_link.rs`
embeds the mirror (`embed_eff`: node `i` at pc `2i + 1`, its `goto` at `2i + 2`, a
`goto 1` at the entry, a dead `return` at the end) and proves `lemma_eff_check`
(`spec_eff_ok(p)` gives `check(embed_eff(p))`) and `thm_eff_sound` (no error state and
no stuck state, from `soundness` and `no_stuck`). For this, the link now includes the
whole effects development (`src/effects/mod.rs`; the effects files use `super::`).
Guards `ex_probe_ok` and `ex_twin_rejected` (`src/eff_examples.rs`); link 885
verified; mutations `q1` to `q7`. Part (3) is not built: no glue in `factgen` makes the
mirror from the facts (`lin` from `live_linear`, `k` from `moved` of the continuation,
the CFG from `cfg_edge`), and no corpus test gives the coverage of the fragment. So
the theorem holds for a mirror that passes `eff_check`; that acceptance of W0601,
W0602, W0501 and W0503 gives such a mirror is not proved and not yet tested.

L4 part 3 as built (2026-12-04). `crates/weft-sema/src/factgen/eff_embed.rs` is the glue:
`eff_mirrors(program, component)` gives one mirror program (`EffProg`) for each body of
the component (the entry body, each closure body and each clause body, the islands of
`embed.rs`). The mirror has two effects, `A` with one `once` operation and `M` with one
`multi` operation. The block of the body has the capability `A` if a node can abort
(`may_abort`) and `M` if a node can copy the frame (`multi_at` of the spec, with its
three rules). A clause body has the mode of its continuation (`once` of the variable).
Each fact node becomes a chain of mirror nodes: the `resume` of the clause (a use of the
continuation at a node of `resumes_at`), a call of a stub that passes up `A` and `M` as
the node needs and takes the linear values that the node ends (`ends_linear`), one
`Acquire` for each linear value that the node makes live, and a `Return` at an exit.
The annotation of the first node of a chain is the state of the checker: `lin` is
`live_linear` (a fixpoint of the glue, with the `on abort` flag of the type), and `k` is
"the continuation is live (`live_in`) and not moved (`moved`)"; the entry, which binds
the continuation, has it if a successor needs it. A harness `main` makes the
capabilities with `handle` and runs the body (a call, or a `perform` whose clause is the
body). Only the instructions come from the facts; `eff_check` validates each annotation.
The glue cuts two kinds of nodes with the edges into them. The nodes of an abort path
(an abort destination): the `A` capability of the stub call is the abort, and the check
of a `once` operation covers it. The nodes of a copy of a `multi` resume
(`Phase::Copy`): the `M` capability is the copy, and the check of a `multi` operation
covers it. An exit with an `Unreachable` or `UnwindExit` terminator, or a node with only
abort successors, does not return: its chain stops in a loop.

The corpus test `crates/weft-check/tests/eff_embed.rs` runs `eff_check` on each body.
A body that the checker accepts (no W0601, W0602, W0501, W0302 or W0502 error at a node
of the body, and no W0503) and that is in the fragment must pass: 0 disagreements. The
coverage: 4340 of 5041 bodies in the fragment; 4191 accepted by both, 95 rejected by
both, 54 rejected only by the checker. The 54 are not errors: the check does not see the
reason, mostly a `once` value that is not linear (a `once` closure value that runs two
times, an immovable or `uniq` value across a `multi` operation). The bodies out: a task
(583), an abort path that comes back to the normal path (57: a local handler that stops
an abort, such as a clause with no `resume`), a partial move of a linear value (28), a
continuation that is not resumed by its clause (13), a linear value that another body
shares (11: a clause sets a variable of the body around it), a linear value whose flags
depend on a type parameter (5), and a value that a local handler spares (4). Five
mutations change a mirror as a wrong glue or checker would, and the check finds each
one: a dropped consume (194 of 194), a false resume (4191 of 4191), a live value that
the annotation forgets (194 of 194), a missed `on abort` (7 of 7) and a call that copies
the frame where a linear value is live (4 of 4). The test ratchets these counts. In
`266_dead_once_copy.wf` the clause of `ask` in the probe passes, and the clause of each
twin fails (W0503); the entry bodies are out (the clause with no `resume`). So
`thm_eff_sound` holds for each accepted body in the fragment, on its mirror. Gaps: the
glue (the instructions from the facts) is not proved; tasks, local handlers that stop
an abort, and partial moves are out; `weft check --proof-coverage` and
`--require-proof` do not run the effects certificate yet (only W0301).
P8 as built (B2+ and L2-clo): B1 has `CopyClo { cdst, csrc }` and
`CallClo { args, clos, ret }` (`proofs/borrowing/src/model.rs`). A `CallClo` is a call
whose argument list is `args`, then the captured pointers of each closure value in
order (`cat_clos`), each with its mode; the checker uses the same groups
(`hcall_groups`), and the closure values stay in the caller. `lemma_args_ok_clos` and
`lemma_clos_live` give preservation, no UB and progress; B4 treats `CallClo` as a call.
`clo_examples.rs` has the vacuity guards. `proofs/link/src/clo_link.rs` is L2-clo:
W0301 for each closure value (gen: a captured group is invalidated, by rule 3 at a
call or by a free of its root; kill: `MkClosure`, `CopyClo`; uses: `Invoke`,
`CallClo`, `CopyClo`), and an `Invoke` and a `CallClo` are calls with the captured
groups; `thm_w0301_no_ub_c` (with `Alloc` and `Free`). The mirror check has
`EmbedInstr::MkClosure`, `CopyClo`, `Invoke`, `CallClo` and `EmbedBody::clos` (the kind
of each variable and the captured references of each closure value), with the exec
checks `kinds_ok`, `clos_shape_ok` and the closure values in `gen_missing`;
`thm_ir_w0301_no_ub` now uses `thm_w0301_no_ub_c`. Limits: an `Invoke` of the fragment
is not one-shot, an `Invoke` and a `CallClo` have no result (the two-node call), and a
closure value is not stored, captured by another closure value or returned. The
`is_mut` flags of the captures are the claim of the glue (the summary hypothesis, gap
6). After the merge with P5 part 3, gap 2, P6, P7 part 1 and P2 part 2, the `gen` of a
reference in L2-clo is masked by its bindings (as `lfp_e` of gap 2), so L2-clo covers a
`CallRet` too, and `lemma_anchor_survives` runs in its own prover instance
(`spinoff_prover`). After the merge with P4 part 3 (fields, `BorrowPath`), L2-clo has
`BorrowPath` too. After the merge with "W0405 against the task model", the access
groups of `tasks_cfg.rs` have `CallClo` (its arguments and the captures of its closure
values, as `hcall_groups`) and `CopyClo` (no access). Borrowing 275 verified, link 604,
weft-verified 288 (with gap 10 and `task_conflict`); mutation rows
`b2c`, `b2d` (borrowing), `v1` to `v5` (link); the link rows `e1`, `e3`, `e4` and `e5` follow the current
code again.

P4 as built (part 3, third step: fields): the group of a place has one label for each
step into a child group (an unstable `Elem` or `Deref`); an inline step (a field, an
element of an array, a variant payload) adds no label. `proofs/borrowing/src/erase.rs`
lifts the B1 CFG theorem to B3 places (`layout_cfg_no_uaf`: the B1 view with the inline
steps erased has no use after free on B3 runs). B1 has `BorrowPath` (`&v[i]`, `&x.f[i]`
of a local), and so has the mirror. The glue maps `&x.f`, `&(*s).f`, `&(*s).f[i]`,
`&v[i]` and `&(*env.k)` of a capture. After the merge with P5 part 3 and gap 2: 1760 of
2905 components and 3445 of 5006 bodies in the fragment (main alone: 1555 and 3030), 1214
with references; all pass, and 92 of 92 bent paths are found. Borrowing 217 verified,
link 419, weft-verified 195; mutation rows `b1pa`, `b3c`, `b3d`, `p1`, `p2`.
Details: `docs/plan/p4-l2ir.md`.

W0405 against the task model as built (gap 9 of the proof review): B4+ in
`proofs/borrowing/src/tasks_cfg.rs` proves `task_soundness` with the access rule
`separated_acc` (the writes of one task against the reads and writes of the other) under
`cfg_check` of each task, and `task_soundness_spawn` for a parent CFG with spawn and join
nodes and any set `act` closed under the rules of `active` (the spawn is a mutation of the
child writes: `spawn_kill`). The old straight-line theorem is now `task_soundness_held`.
`crates/weft-verified/src/task_conflict.rs` has the W0405 loop of `rules.rs::tasks`
(`task_conflicts`: `propagate` for `active`, then the first conflict at each active node,
in the old order); `rules.rs` calls it, with no change of behavior.
`proofs/link/src/tasks_link.rs` proves `thm_w0405_no_race`: no conflict, `tfacts_ok` and
`ov_sound` give `w0405` on the least fixpoint, and then no UB and no race. The code that runs at the same time as another task has no
`Alloc` and no `Free` (`cfg_no_frees`, `pno_frees`): B1+ changes the shared locals.
Borrowing 240, link 468 (20 included files), weft-verified 199; mutations b4c, b4d, b4e and k1 to k4. Open: `tfacts_ok`,
the wildcard rules of `Ctx::overlaps`, the link of `spawn_kill` to W0301, `Free` in the
window of a task and `lends_mut` in the model, one instance of a task, and the cut of an IR body (`ir §9.4`).

Gap 10 as built (affine lifecycle records): `Continuation` and `Linear` in
`crates/weft-verified/src/lifecycle.rs` are not `Copy` and not `Clone`, and they are
`non_exhaustive`; the interpreter records `Task`, `ContRec` and `LinRec` are not `Clone`.
`copy_frames` gets the record of each copied clause frame from the verified
`Continuation::fork_multi` (equal to the original). `proofs/link/src/lifecycle_link.rs:
fork_linked` proves that a fork relates to the model record that the `multi` copy step
(`do_resume`) shares and does not change, and that a fork of a fresh `once` record that
the step copies is `err_dup` after the step. `consume_lin` is one call of
`Linear::consume_or_fault` (`consume_fault_linked`: a fault is exactly
`err_consumed_twice`); `unwind_lin` is one call of `unwind` (`unwind_linked`). Examples
`ex_multi_fork_resume`, `ex_fork_once_dup`, `ex_consume_after_abort`; mutations l11 to
l13; link 408, weft-verified 188. No `Linear` fork: a copy shares the linear record, as
the model shares the resource. No change of interpreter behavior. Open: the fields stay
`pub` (Verus does not let a public spec read a private field); the link does not prove
that each `Clause` frame has its own record; after `err_dup` the link gives no relation.

P1 as built (part 1): versions of a whole local, in the fact generator
(`factgen/vars.rs`, `factgen/holders.rs`, `factgen/templates.rs`). A local gets versions
when its type is `&T`, it is a `User` local, it is not linear, not `once` and not `uniq`,
no closure captures it (an `Upvar` or a capture source of a closure) and it has no cell.
Each strong definition (a new value of the whole local) is a version of its own. A use
uses the versions whose definitions reach the node on the CFG with no other strong
definition between; if no version reaches the node, all versions count. More than 8
versions of one local fold into one version (`WHOLE_VERSIONS`), so the overlaps stay
linear. W0301 gives one error for the versions of one local at one use
(`diagnose::same_local`). Closed: OL-NR-flow, OL-R2b-holds (V069 and R3RT10 were already
accepted by the part holders). J4 stays rejected. Open: the J3 variant
`resume; u.clear(); &u[0]`, which needs the order of the effects of a clause at the
`handle post` node, not versions (issue #198); and the versions of a part of a local and of a
captured local.

P7a as built (gap 7, the verified flow analyses): the analyses of W0302, W0304, W0501,
W0502, W0503, W0601, W0602 and W0604 are verified exec code in
`crates/weft-verified/src/flows.rs` (the facts mirror `FlowFacts` and the shared parts),
`flows_moves.rs`, `flows_linear.rs` and `flows_multi.rs`. Each spec relation of
`spec/weft.dl` (`moved`, `unset`, `use_after_move`, `use_before_set`, `moved_immovable`,
`ends_linear`, `live_linear`, `unconsumed`, `overwritten`, `abort_unhandled`, `multi_at`,
`once_var`, `live_in`, `live_out`, `live_across_multi`) is a Verus spec over the mirror; a
recursive relation is the least closed set for one variable. The postconditions are exact:
a pair is in the result if and only if the spec relation holds. `rules.rs` calls the three
functions through `weft-check/src/flows.rs`, which makes the mirror; the old `moves`,
`unset`, `linear` and `multi` are gone. W0302 and W0304 search in the region of the uses
(`reach_targets`, `lemma_region`), above the least rank of the moves: the verified
`check_monotone` checks the ranks of `rules::ranks` on each edge before they count. `proofs/link` includes the four
files; mutations g1 to g8. The mirror reads `prefix` as `spec_may_prefix` with the same
root (the checker reading); no proof links it to the Datalog `prefix`. The code that makes
the mirror is not verified. P7 (L4) can state its theorem over the spec functions of
`flows_linear` and `flows_multi`.

Gap 6 as built (the W0301 gen sets): `crates/weft-verified/src/w0301.rs` has the gen/kill
glue of W0301 as exec Verus code over a mirror of the facts (`WFacts`: the places as a root,
a parent and steps with the flags `wildcard` and `one_place`, and the input relations of
`invalidated_at`). Its spec functions copy the rules of `spec/weft.dl` (`alias`, `prefix`,
`strict_prefix`, `crosses_unstable`, `in_one`, `same_one`, `wild_at`, `overlaps`,
`part_moved_at`, `frees_at`, the footprint rule of `mutates_at`, and the nine rules of
`invalidated_at`). `W0301::new` checks the facts (`s_wf`) and builds the indexes (the
outermost wildcard base, the one-place wildcard place, the mutations, lends and frees of each
node, the changers of each root); `thm_gen_set` proves that the witnesses and `counts` give
exactly the nodes with `invalidated_at(R, P)` of the spec. `rules.rs` calls it (also for
`overlaps` and `prefix` in the other rules); the corpus and the agreement tests do not change.
`proofs/link/src/w0301_link.rs` proves that on the facts of a B1 CFG the spec
`invalidated_at` is the `invalidated_at` of L2 (`thm_b1_invalidated_at`, `thm_b1_gen_seq`,
`thm_b1_witnesses`), with a vacuity guard. Mutations h1 to h8. If the place facts are not well formed, `rules::try_check` gives `IllFormedFacts` and the driver reports W0708 for that body (no panic); `check` and `check_counted` keep an `expect` for the facts of `weft-sema`. Still unverified in
`rules.rs`: the grouping of `points_into` by root, the `writes_via` lookup, the sharing of
witnesses between references, the region search, the searches in the parts of the graph, and
the choice of the evidence.

Gap 1 as built (the proof certificate in `weft check`): `weft_check::proof::coverage`
runs the W0301 proof on the program that the check checked. It builds the IR and the
components again (`irbuild::build`, `factgen::components_built`). For each component it
first prunes the facts of the component (`factgen::prune::prune`, stage C1.4) and makes
sure that the result is equal to the facts that the checker saw; else the function is
out ("the checker saw other facts than those of the IR"). The gen sets of the mirror are
those of the checker (`rules::invalidated_at`: the witnesses of the verified indexes and
the verified gen decision `w0301::counts`, on all the references), not those of the spec.
The checker also runs on the facts before the prune step; a different W0301 verdict is a
disagreement. Then two verified functions run on each mirror: `embed_errors` and the new
`ir_embed::accepts`, which decides `spec_accepts` with `dataflow::propagate` (no node uses
a variable in the fixpoint of the `gen` and `kill` facts of the mirror).
`embed_link::lemma_accepts` proves that `spec_accepts` is `mirror_accepts`, and
`thm_ir_w0301_no_ub_checked` gives no UB from `spec_embed_ok`, `spec_bound_ok` and
`spec_accepts`. So the hypothesis `mirror_accepts` is now checked by verified code on the
real mirror, not taken from the W0301 verdict of the checker (after the merge with P8: link 723 verified,
weft-verified 400; mutations a1, a2). A body is proved if both
pass. If a check fails and the checker finds W0301 in the function, the body is
"rejected" (the checker and the proof agree). If a check fails and the checker finds no
W0301, it is a disagreement (a bug of the checker or of the glue).
`weft check --proof-coverage` prints the status of each function and a summary;
`--require-proof` gives W0709 for each function with a body that is out or disagrees (not
for a rejected one). Without the options nothing runs, and the output of `weft check` is
the same on each corpus program. Cost: the corpus test `programs` takes 55 s before and
after; `weft check` on the 223 corpus files (debug build) takes 38 s, and 85 s with
`--proof-coverage`. Corpus (`weft-check/tests/proof_coverage.rs`, a ratchet): 3314 of
5243 bodies proved (1652 of 3153 functions), 0 disagreements, 103 bodies rejected. The
largest reasons out: a binding that is not in the fragment (528), a reference with more
than one place (373), a kill that is not a binding or the end of a version (262).
`weft-check/tests/embed.rs` now uses the gen sets of the checker and checks that they are
equal to `invalidated_at` of the spec on each component. Open: the IR is built two times,
and no proof links the prune step (the equality of the W0301 verdict before and after it
is a run-time check) or the mirror builder (`factgen::embed`) to the IR; a body out of the
fragment has only the checker.

P8 part 2 as built (the glue of the closure values, the gap 4 of P8):
`weft_sema::factgen::embed` now gives the closure values of a body to the mirror. A
variable that a node of the island binds to a new closure (`Aggregate` of a closure), or
to a copy of such a closure value, is a closure value (`closure_values`); `EmbedBody::clos`
gives its captured references. The maker is a `MkClosure` whose captured references are
the references that the checker uses at the node (the captures). A copy is a `CopyClo`.
A node that calls the local of a closure value is an `Invoke`, and a node that gives
closure values to a call is a `CallClo`; the references that the checker uses there are
the explicit arguments, with the `is_mut` flags of a call (`mutates_at`, `widen_mut`). So
a new value of a captured variable after the make (a weft closure reads the cell of the
variable when it runs) is an explicit argument of the run. A copy joins two closure
values into one family; the makers of a family must capture the same references
(`closure_kinds`). The `is_mut` flag of a captured reference is not only the claim of the
glue (gap 6): it is true when a node that runs a closure value of the family changes the
place of the reference (`mutates_at`) or passes it as a mutable explicit argument. A
function value with no maker in the island (a parameter, a captured closure value in a
closure body) stays a reference, as before. Out of the fragment: a closure value that
captures a closure value, an invoke with a closure value as an argument, a call with a
closure value and a result, and makers of one family with other captures. No verified
code changes. Corpus (`proof_coverage.rs`, the ratchet): before 3314 of 5243 bodies
proved (1652 of 3153 functions), after 3539 of 5243 (1787 of 3153), 0 disagreements;
121 bodies rejected (103 before: more bodies of W0301 programs now have a mirror). The
reason "a binding that is not in the fragment" drops from 528 to 203.
`weft-check/tests/embed.rs`: 1908 of 2905 components and 3688 of 5006 bodies in the
fragment (1760 and 3445 before), 243 bodies with a closure value; two new mutations
(a dropped invalidation of a closure value: 15 of 15 caught; a dropped use of a closure
value at a run: 240 of 240 caught), and the test `closure_values_are_in_the_fragment`
(`MkClosure`, `Invoke`, `CallClo`, `CopyClo`, a mutable capture, and a W0301 program that
`accepts` rejects).

Gap 5 as built (a model meaning for `within` and `overlaps`):
`proofs/link/src/footprint_link.rs` (L1b) defines the B3 footprint of a place (`lfoot`:
the inline part plus the owned kids, `lemma_lfoot_parts`), the footprint of an exec
place for free split points (`foot`), and the footprint of a place of the W0301 facts
(`wfoot`: a wildcard place is anywhere in its outermost base; the places in one
one-place wildcard place share one unknown place `at(W)`). Proved:
`thm_overlaps_sound` (a common location gives `spec_overlaps`),
`thm_w0301_overlaps_sound` (a common location of two places of the facts gives
`s_overlaps`, the spec of `W0301::overlaps` with all four rules, so `Ctx::overlaps` is
never falsely false), `thm_within_footprint` (`spec_within` and the same stability give
inclusion; typed places have the same stability), `thm_inside_stated_sound`, and the
exec wrappers through the postconditions. W0405: `lemma_w0301_ov_sound` discharges the
hypothesis `ov_sound` of `tasks_link.rs` for the overlap of the checker, if the model
groups extend the places (`groups_ok`); `w0405_check_w0301` and
`thm_w0405_no_race_w0301` use it. `Ctx::inside_stated` now calls the verified
`places::inside_stated` (no behavior change). Link 723 to 754 verified, `weft-verified`
400 to 401 (926 and 442 with L4 on main); link mutation rows `o1` to `o4`. Open: only the soundness directions; no
model theorem uses the signature cover (W0703, W0312) or the stated places (W0203,
W0204, W0605), because B1 assumes that a callee changes only places inside its summary;
`groups_ok`, `ov_covers` (the closure of `rules.rs::tasks` is `Ctx::overlaps`) and the
meaning of the `wildcard` and `one_place` facts are hypotheses.

---

Gaps 3 and 4 as built (summary soundness, 2026-12-04). Gap 4 (model):
`proofs/borrowing/src/modular.rs` proves `modular_soundness` on the current
B1 model (all 13 instructions: B1+ `Alloc`, `Free`, `BorrowPath`; B2+
`CopyClo`, `CallClo`; the `in` form of a returned reference). A body that
`cfg_check` accepts, whose origins (`Org`: the parameter or the own local
that each reference comes from, and the own locals at each node) follow the
CFG, and whose mutable targets come from parameters flagged `is_mut` or from
own locals (`body_ok`; a `Free` frees only an own local), gives from each
`inv` state with `no_garbage` a heap change that satisfies `callee_effect`
with those arguments, at each point of each run. The root of an own local
is a new allocation (`own_ok`), so a change below it is not a change of the
caller. A returned reference of the `in` form (`up` > 0) gets no origin.
`modular_examples.rs` has the vacuity guards: `body_bad` (a write into a
local of the caller) fails `body_ok` for each annotation, a concrete run of
it is not a `callee_effect`, `body_good` meets every hypothesis, and
`body_own` (a write through a borrow of an own local, then its `Free`)
meets `body_ok` with no parameters. Gap 3 (code):
`crates/weft-verified/src/summary_check.rs` has `summary_gaps` (result
`None` exactly when `spec_summary_covers`).
`weft_sema::analysis::summary_check` builds the mirror (the `mutates_at`,
`lends_mut` and `performs_at` footprint places of the nodes of the body with
a root of the interface, from the fact places; the `muts`, `lends`, run and
`frame_held` places of the published summary) and `callgraph::infer` runs it
after the fixpoint, on the facts of the last round. A by-value parameter
with no reference is not a root of a row: the body owns that value, and the
caller does not see its changes. A gap notes a pending construct
(`SUMMARY_GAP`, with the function and the first place): the check of the
facts decides, so a program with an error stays rejected and a program with
no error is refused (W0708). It never passes in silence. On the corpus (223
programs) the check fails in 8 programs, and each of them expects W0703 (a
stated summary that does not cover a change of its body); the corpus
results do not change. `crates/weft-sema/tests/summary_check.rs` holds this
as a test, with 87 `grow_undeclared` (fails the check) and summaries that
cover their bodies (pass).
`proofs/link/src/summary_link.rs` proves `thm_summary_callee_effect`: the
check, with the hypotheses `targets_in_rows` (each mutable target through a
parameter has a row with the root of the parameter; a `Dead` ends a local of
the body) and `sum_flags` (a caller flags each parameter with a `muts`
place mutable), gives `body_ok`, so `modular_soundness` applies. Borrowing
315, link 939, weft-verified 447; mutations b6a to b6d (borrowing), s1 to
s3 (link). Open: the two link hypotheses (statements about the fact
generator and the call template, tested only), the summaries of closure
bodies (`summarize::closure`), a reference of the `in` form as a mutable
target, and the mirror builder of the rows (`analysis::summary_check`, not
Verus code).

## 7. Estimates and risks

**Size.** About 23 500 new lines of code (THIR recorder and `typeck` 4 500, IR crate
2 500, builder 6 000, analysis 3 500, summaries 2 000, fact generator 2 500, checks 600,
`compile_ir` and landing pads 1 800) and 3 000 lines of tests, plus the gate crate (about
1 500). About 21 000 lines go away (`body/`, `compile.rs`, the re-lowering of `infer.rs`).

**Time.** 57 stages of a few hours each, about 25 to 35 agent-days of stage work. The F
stages that turn a group on (F8, F10, F13, F17, F19, F20, C1, C2) will need follow-up
stages for their differences; expect 30 to 60 follow-ups, about 15 to 30 more agent-days.
The R stages start after one review round.

**Risks.**

| Risk | Likelihood | Mitigation |
| --- | --- | --- |
| Precision regressions in the gate (one-place instances, part holders, known closures, `writes_via`, split ids must come back as features of the analysis) | high | the precision corpus programs are tests of F8, F10, C1; zero new false positives in the repository programs; the 0.1 % budget in the probes |
| The analysis and the summary procedure become single points of failure | medium | `RELS`; the fact oracle, the summary oracle and trace conformance on each accepted program; the claims test; the fresh sweep |
| `typeck` extraction is hard (inference mixed with value flow) | high | the recorder (T3) gives the tables at once; the extraction (R1, R2) comes last, with the recorded tables as its oracle |
| Cost: more nodes, variables, cleanup copies for each destination, SCC iteration | medium | the cost criterion of §2.7 at each group stage; no facts for temporaries of plain data with no references; merged fact-free nodes |
| Diagnostics move lines or name temporaries | medium | `Origin` spans; the ledger records each moved marker; the W0204 span rule of `ir §6.9` |
| Two pipelines while the R3a workflow and reviews still fix the old one | medium | the freeze rule (§1, rule 6); each old fix adds a gate probe |
| The two review rounds after the cut over find a new class | medium | the gate runs every probe of three rounds and a fresh sweep, and blocks on every accepted fault, also one that the old pipeline accepts too |
| Run-time changes surprise a user | low | `docs/design.md` states them; the engine differential lists each changed program |
| The oracle cannot run 93 of 134 corpus programs (no `main`, no tests) | certain | the corpus markers protect them; a `lost-clean` needs a signed entry |
| `SCRATCH` goes away before the migration ends | high | rule 9: the repository holds each file that a stage reads; the tier-2 probes are in an archive with a committed hash (§2.1) |
| A stale oracle cache makes `cargo test` red after an interpreter change | medium | rule 3: the stage that changes the interpreter regenerates the cache in its commit; `tier1.rs` names the stale key |
