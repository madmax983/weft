# xtask

The CI tasks of Weft (ADR 0019). Each CI step is one task. Run a task from any
directory of the repository:

```bash
cargo xtask <task> [options]
cargo xtask --help
```

The tasks use [smop](https://crates.io/crates/smop) for commands, files and regular
expressions.

## Jobs

`cargo xtask ci <job>` runs all steps of a job of `.github/workflows/ci.yml`, in order.

| Job | Steps |
|---|---|
| `rust` | `fmt`, `clippy`, `test`, `doc`, `mutation-patches`, `agreement`, `scale` |
| `coverage` | `coverage` (needs `cargo-llvm-cov`) |
| `verus` | `verus-build --dir verus`, `verify --no-lean --verus-dir verus` |
| `lean` | `install-elan`, `lean-syntax`, `lean-verify`, `lean-mutations`, `ir-corpus`, `spec-agree`, `facts-of`, `diff-run`, `diff-run --seed 7` |

## Tasks

| Task | What it does |
|---|---|
| `fmt` | `cargo fmt --all --check` |
| `clippy` | `cargo clippy --workspace --all-targets -- -D warnings` |
| `test` | `cargo test --workspace` |
| `test-part N` | one of the 4 parts of `cargo test --workspace` (the jobs `test, part N`) |
| `doc` | `cargo doc --workspace --no-deps`, rustdoc warnings are errors |
| `agreement` | the random agreement test in release, 2048 cases |
| `scale` | the scale tests in release, with their time bounds |
| `coverage` | the line coverage of the workspace, at least 85 % |
| `verus-build --dir DIR` | builds Verus from source in the checkout `DIR` |
| `verify [--no-lean] [--verus-dir DIR] [-- ARGS]` | verifies `proofs/borrowing`, `proofs/effects`, `proofs/link`, `crates/weft-verified` and the Lean proofs |
| `verify-crate CRATE` | verifies one proof crate; for `link`, `check-copies` runs first |
| `check-copies` | the link includes the files of `proofs/link/INCLUDES` and has no shadow copies |
| `verus-mutations CRATE [NAME...]` | the mutation table of a Verus proof crate (ADR 0008) |
| `mutation-patches` | each mutation of each Verus proof crate applies to a copy of the sources and changes it; no Verus, so it does not show that Verus catches the mutation |
| `install-elan` | installs elan if it is not installed; adds it to `GITHUB_PATH` in CI |
| `lean-syntax` | the Lean IR types copy the types of `crates/weft-ir` |
| `lean-verify [--dir DIR]` | the check of the Lean proofs: total semantics, `lake build --wfail`, forbidden words, axioms |
| `lean-mutations [NAME...]` | the mutation table of the Lean proofs |
| `ir-corpus [--why]` | the IR of the corpus into Lean, the mutants, the typing, the init check, the fragments |
| `spec-agree` | the Lean Datalog evaluator against the spec runner |
| `facts-of` | `FactsOf` on the facts of the corpus |
| `diff-run [--seed N] [-v]` | the Lean machine against the interpreter |

Without `--verus-dir`, `verus` must be on `PATH` (with `VERUS_Z3_PATH` set). With
`--verus-dir DIR`, the tasks use the release build and the Z3 of the checkout `DIR`.
`WEFT_LEAN_NO_SCAN=1` turns off the word scan of `lean-verify` (a mutation row uses it).

## Layout

| File | Contents |
|---|---|
| `src/main.rs` | the command line and the jobs |
| `src/rust.rs` | the cargo steps |
| `src/verus.rs` | the Verus build and the verification |
| `src/copies.rs` | `check-copies` |
| `src/lean.rs` | elan, `lean-verify` |
| `src/syntax.rs` | `lean-syntax` |
| `src/corpus.rs` | `ir-corpus`, `spec-agree`, `facts-of` |
| `src/diff_run.rs` | `diff-run` |
| `src/mutations.rs` | the mutation runners |
| `src/text.rs` | text and path helpers |
