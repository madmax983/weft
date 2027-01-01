# ADR 0019: CI tasks in `cargo xtask` with smop

Status: accepted (Mark, 2026-12-11: "all of our CI running on xtask + smop crate for
scripting"). Date: 2026-12-11.

## Context

Before this ADR, the CI workflow (`.github/workflows/ci.yml`) ran cargo commands in
YAML and called bash scripts for the proofs: `proofs/verify-all.sh`, a `verify.sh` in
each proof crate, `proofs/link/check-copies.sh`, the mutation runners
(`mutations/run.sh`), and the Lean tools (`proofs/lean/verify.sh`, `ir-corpus.sh`,
`spec-agree.sh`, `facts-of.sh`, `diff-run.sh`, `check_syntax.py`). Some of them held
logic in `awk`, `sed`, `comm` and Python here-documents.

Problems:

- The scripts need bash and GNU tools. They do not run on Windows.
- The logic of a step was in three languages. It had no tests.
- A developer could not easily run the same command as a CI step.

## Decision

1. The workspace has a crate `xtask` (not published). `.cargo/config.toml` gives the
   alias `cargo xtask`.
2. `xtask` uses `smop` (crates.io, features `sh`, `fs`, `path`, `re`, `cli`) for the
   commands, the files, the paths, the regular expressions and the command line.
3. Each CI step is one task: `cargo xtask fmt`, `clippy`, `test`, `doc`, `agreement`,
   `scale`, `coverage`, `verus-build`, `verify`, `install-elan`, `lean-syntax`,
   `lean-verify`, `lean-mutations`, `ir-corpus`, `spec-agree`, `facts-of`,
   `diff-run`. `cargo xtask ci <job>` runs all steps of a job.
4. The workflow is thin: each step is one `cargo xtask` call. The jobs, the steps and
   the gates do not change. The GitHub actions (checkout, toolchain, caches) stay in
   YAML.
5. The bash scripts and `check_syntax.py` are removed. Their logic is in `xtask`, with
   unit tests. The tasks that CI does not run (`verify-crate`, `check-copies`,
   `verus-mutations`) are in `xtask` too.
6. Data stays in plain files: `proofs/link/INCLUDES` (the files that the link
   includes), `proofs/lean/THEOREMS`, `proofs/lean/tools/typed-known.txt`. A new proof
   file changes a data file, not Rust code.
7. Coverage runs in parts (2026-12-31). All tests under coverage need more than six
   hours, the limit of a GitHub job. `cargo xtask coverage-part N --out FILE` runs one
   part of the tests and writes the lines that they ran. `cargo xtask coverage-merge
   DIR` joins the files and checks the same bound (85 %). Each test program is in one
   part, and a lost part is an error. `cargo xtask coverage` still runs all in one
   step.
   The tests without coverage run in the same parts (`cargo xtask test-part N`, the
   jobs `test, part N`): one job for all of them came near the six hours too. `cargo
   xtask test` still runs all in one step.
8. The mutation scripts (`mutations/*.py`) stay in Python. They are test data: each one
   changes a copy of the sources.

## Consequences

- A step of CI runs on a developer machine with the same command.
- The logic of the steps has tests (`cargo test -p xtask`).
- `xtask` needs Rust 1.89 or later (smop). The other crates keep their minimum.
- The Verus job installs the Rust toolchain of the workspace for `cargo xtask`.
- A branch that changed a removed script must move the change into `xtask`.
