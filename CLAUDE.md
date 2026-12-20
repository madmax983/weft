# CLAUDE.md

Guide for agents that work in this repository.

## What this is

Weft Phase 1: a checker for places, modes and effects, specified in Datalog
(`spec/weft.dl`), with a Verus-verified core and a reference interpreter. Read
`README.md`, `docs/plan/phase1.md` and `docs/adr/` first.

## Rules

- TDD: spec rule, proof (core rules), failing test, implementation, refactor.
- A rule change needs all of these (ADR 0002):
  1. the rule in `spec/weft.dl`;
  2. the same rule in `crates/weft-check/src/rules.rs`;
  3. for a new sink relation, a field in `Violations` (`crates/weft-facts`);
  4. in `crates/weft-check/src/bridge.rs`: `each_fact` for a new input relation, and
     `violations()` and `VIOLATION_RELATIONS` for a new sink;
  5. the diagnostic in `crates/weft-check/src/diagnose.rs`;
  6. the code text in `crates/weft-check/src/codes.rs` (`weft explain`);
  7. a program in `tests/programs` with `//~ CODE` markers, with a bad case and a clean case;
  8. the generator in `crates/weft-check/tests/agreement_random.rs` for a new input relation;
  9. for a new input relation, its facts in the `ir` pipeline: a template in
     `crates/weft-sema/src/factgen/templates.rs` (or a part of the summaries in
     `crates/weft-sema/src/analysis/`) and a `RELS` row in `factgen/rels.rs`;
  10. the Lean copy of the spec: run `cargo run -p weft-check --bin spec2lean` (it
     writes `proofs/lean/Weft/Spec/Gen.lean`; the test `spec_lean` fails if the file is
     not up to date), then `cargo xtask spec-agree` (Track M, ADR 0018).
  11. the mutation test of the spec: `cargo xtask spec-mutants` (ADR 0020). Each
     mutant of a new or changed rule must change the markers of a corpus program, or
     have a line with a reason in `spec/mutants.txt`.
  The agreement tests must pass.
- Facts: `crates/weft-facts`. Fact generation (the `ir` pipeline): the type pass
  `crates/weft-sema/src/thir/typeck/`, the IR builder `crates/weft-sema/src/irbuild/`,
  the analysis `crates/weft-sema/src/analysis/` and the fact generator
  `crates/weft-sema/src/factgen/` (ADR 0012, `docs/ir.md`).
- Verified code (`crates/weft-verified`) must verify: no `assume`, `admit`,
  `external_body`. Run `cargo xtask verify` (it also runs `proofs/link`, which includes
  the `weft-verified` sources).
- Generated proof mutants (ADR 0020): `cargo xtask proof-mutants run --target T
  --sample N --verus-dir DIR`. A mutant that survives needs a stronger spec or proof,
  or a line with a reason in `proofs/mutants/survivors.txt`.
- Comments and docs: ASD-STE100 Simplified Technical English. Short sentences.
- Before a commit: `cargo fmt --all`, `cargo xtask clippy`, `cargo xtask test`.
- CI runs only `cargo xtask <task>` steps (`xtask/`, ADR 0019). Put new CI logic in
  `xtask` (with tests), not in a shell script. `cargo xtask ci <job>` runs a whole job.
- No `unwrap()` in production code. No `unsafe`.

## Useful commands

```bash
cargo run -p weft-cli -- check --explain FILE    # diagnostics and derivations
cargo run -p weft-cli -- facts FILE FUNCTION     # facts in Datalog syntax
cargo run -p weft-cli -- agree FILE              # checker vs spec
cargo run -p weft-cli -- run FILE --seed 1       # run main in the interpreter
cargo run -p weft-cli -- test FILE               # run the test blocks
cargo test -p weft-check --test programs         # the corpus
cargo test -p weft-check --test agreement_random # random agreement
cargo xtask --help                               # the CI tasks
```
