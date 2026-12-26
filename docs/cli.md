# The `weft` command

`weft help` prints each command and each option. This page tells what the commands do
with a program. The language is in `docs/design.md` and `docs/grammar.md`.

## `run` and `test`

`run` and `test` check the program first. They do not run a program that has errors,
unless you give `--unchecked`. `--seed N` and `--workers N` (1 to 1024) set the
deterministic scheduler of the reference interpreter: the seed sets the order of the
tasks, and the number of workers does not change it. `--oracle` turns on strict
run-time checks: a dangling reference, a moved `Vec` buffer, a linear leak, a data
race and a stealable task that reaches a nonportable value are errors (ADR 0010). The
exit code is 0 on success, 1 when the program has errors (a syntax error too) or
fails, and 2 on a usage error or a file that cannot be read. With `--unchecked`, the
exit code shows only the run. A command rejects an option that it does not use.

The interpreter compiles the core IR (ADR 0012, `docs/ir.md`). A program with a body
that has no IR (a type error, an error in a declaration, W0303) does not run, also with
`--unchecked`.

## `check`

The checker uses the facts of the core IR. It refuses a program with a construct that
these facts do not model (W0708, ADR 0016). `check --explain` prints the derivation tree
of each error, `check --json` prints one JSON object for each error, and
`weft explain CODE` prints the rule behind a code.

## Proof coverage

`check --proof-coverage` runs two proof certificates (track P) on each body that the
checker checks. The borrowing certificate runs two verified functions on a mirror of
each body, with the facts and the gen sets of the checker: `embed_errors` (the facts
fit the instructions) and `accepts` (no use of an invalid reference in the facts). If
both pass, the theorem `thm_ir_w0301_no_ub_checked` of `proofs/link` applies: no run of
the body uses an invalid reference. The effects certificate runs the verified
`eff_check` on an effects mirror of each body. If it passes, the theorem `thm_eff_sound`
applies: each linear value is consumed once, an abort ends only linear values with
`on abort`, a `once` continuation resumes at most once, and a `multi` copy has no live
linear value. A body is proved when both certificates hold. The command prints one line
for each function (proved, or unproved and why) and a summary with the count for each
certificate. `check --require-proof` makes each function with a body that has no proof
an error (W0709). If the checker accepts a body and a certificate rejects it, the line
or the error says "disagreement": this is a bug of the checker or of its glue. Without
these options the certificates do not run (they build the IR and the facts again, so
the check takes about two times as long), and the output of `check` does not change.

The corpus test `crates/weft-check/tests/proof_coverage.rs` puts each body in one class
(`weft_check::proof::GapClass`): proved (both certificates hold); correctly refused
(no proof, and the checker reports an error in the function of the body, for example
W0301, a type error, W0313, or W0314 for a task or a fork branch that resumes a
continuation of this task); or the soundness gap (no proof, and the function has no
error). The gap has two classes: the program is rejected because of another function,
or the program has no error. An error in another function does not make a body
correctly refused. The test has a ratchet on each count: the gap must not grow.

`docs/plan/trusted-base.md` lists the code that a proof does not cover.

## Profiles

A single file sets its options with marker lines. `// weft: library` checks it as a
library (no root handlers). `// weft: no-runtime` selects the embedded profile (`main`
handles every standard effect). An unknown word in a marker line gets the warning
W0804. A package sets the same options in `weft.toml` (`kind = "lib"`,
`runtime = "none"`). The flags `--lib` and `--bin`, `--no-runtime` and `--runtime`
win over the markers and the manifest.
