# Weft

Weft is a systems language with no garbage collector. Its compiler asks four questions
of every expression: what it is (type), how it may be used (mode), where it points
(place), and what it may do (effect).

This repository holds **Phase 1**: the core calculus, its checker, its Datalog
specification, Verus proofs, and a reference interpreter.

```weft
fn bad(world: &World) / mut(world.entities) {
    let first = &world.entities[0]
    world.entities.push(Entity.new())
    print(first.hp)   // error
}
```

```
error[W0301]: `first` used after it was invalidated
  --> bad.wf:4:5
  first : &Entity in world.entities[]  (line 2)
  push : mut(world.entities)           (line 3)
  world.entities is a strict prefix of world.entities[], through an unstable step  →  invalidated at line 3
  used at line 4
```

## Quick start

```bash
cargo build --release
W=./target/release/weft
$W check tests/programs/02_bad.wf                  # diagnostics
$W check --explain tests/programs/02_bad.wf        # Datalog derivation trees
$W check --json tests/programs/08_ingest.wf        # for coding agents
$W check --proof-coverage tests/programs/01_places.wf  # the proofs of each function
$W agree tests/programs/05_effects.wf              # checker == spec?
$W facts tests/programs/02_bad.wf bad              # the facts of one function
$W lint --rules examples/lints/ref_across_abort.dl tests/programs/18_polymorphism.wf
$W check examples/package                          # a package; `json` asks for too much
$W deps examples/package                           # dependency authority: effects and foreign code
$W run crates/weft-interp/tests/programs/effects_log.wf   # check, then run `fn main`
$W test tests/programs/10_sim.wf                   # check, then run the test blocks
$W explain W0405
$W help
```

`run` and `test` check the program first. They do not run a program that has errors,
unless you give `--unchecked`. `--seed N` and `--workers N` (1 to 1024) set the
deterministic scheduler of the reference interpreter: the seed sets the order of the
tasks, and the number of workers does not change it. `--oracle` turns on strict
run-time checks: a dangling reference, a moved `Vec` buffer, a linear leak, a data
race and a stealable task that reaches a nonportable value are errors (ADR 0010). The
exit code is 0 on success, 1 when the program has errors (a syntax error too) or
fails, and 2 on a usage error or a file that cannot be read. With `--unchecked`, the
exit code shows only the run. A command rejects an option that it does not use.

The checker and the interpreter use the core IR (ADR 0012, `docs/ir.md`). The
checker refuses a program with a construct that the facts of the IR do not model
(W0708, ADR 0016). The old fact pipeline is gone (plan stage R3). The interpreter has
one engine: it compiles the core IR (plan stage R4 removed the AST compiler and
`--engine`). A program with a body that has no IR (a type error, an error in a
declaration, W0303) does not run, also with `--unchecked`.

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

A single file sets its options with marker lines. `// weft: library` checks it as a
library (no root handlers). `// weft: no-runtime` selects the embedded profile (`main`
handles every standard effect). An unknown word in a marker line gets the warning
W0804. A package sets the same options in `weft.toml` (`kind = "lib"`,
`runtime = "none"`). The flags `--lib` and `--bin`, `--no-runtime` and `--runtime`
win over the markers and the manifest.

A module can be in its own file, as in Rust (ADR 0015). `mod logger` (no braces) in
`main.wf` loads `logger.wf` or `logger/mod.wf`. A `mod format` in `logger.wf` or
`logger/mod.wf` loads `logger/format.wf` or `logger/format/mod.wf`:

```text
main.wf          mod logger
                 fn main() { logger.info("hi") }
logger/mod.wf    mod format
                 pub fn info(msg: String) / io { print(format.line(msg)) }
logger/format.wf pub fn line(msg: String) -> String { "[info] {msg}" }
```

A function, type, effect, module or struct field with no `pub` is private to its module,
as in Rust (ADR 0027). The modules inside that module can use it, and all other code gets
W0122. So a type can keep a rule about its fields:

```weft
mod time {
    pub struct Date { month: i64, pub year: i64 }      // only `time` can set `month`
    pub fn january(year: i64) -> Date { Date { month: 1, year: year } }
}
```

A signature states places, so a type can give a public name to a private place with
`pub place`. Callers then know which calls are separate, and do not see the field:

```weft
pub struct Acct {
    hits: u64,
    log: Vec<u64>,
    pub place counter = hits,
    pub place entries = log[],
}
impl Acct {
    pub fn hit(self) / mut(self.counter) { self.hits += 1 }        // keeps `first()` valid
    pub fn first(self) -> &u64 in self.entries { &self.log[0] }
}
```

A `pub` function names only places that its callers can name (W0122). Two exported places
are separate. If one is inside the other, the struct says so: `pub place a in b = ..` (W0123).

## Layout

| Path | Content |
| --- | --- |
| `spec/weft.dl` | The static semantics as Datalog. This is the specification. |
| `crates/weft-syntax` | Lexer with automatic statement ends, parser, AST, pretty-printer, diagnostics. |
| `crates/weft-sema` | Names, types, places, modes, the core IR builder (`irbuild/`), the analysis and effect inference (`analysis/`), fact generation (`factgen/`). |
| `crates/weft-ir` | The core IR: types, printer, verifier. |
| `crates/weft-facts` | The fact tables that the rules query, and the violation sets. |
| `crates/weft-datalog` | A Datalog engine with stratified negation and provenance. |
| `crates/weft-check` | The production checker, the bridge to the spec, diagnostics, `weft explain` texts. |
| `crates/weft-verified` | The verified core (Verus): place algebra, gen/kill fixpoint, modes, lifecycles. |
| `crates/weft-interp` | The reference interpreter: it compiles the core IR (`compile_ir.rs`); handlers, continuations, scopes, deterministic simulation. |
| `crates/weft-gate` | The diff gate of the core IR migration (not published). |
| `crates/weft-cli` | The `weft` command and packages (`weft.toml`). |
| `proofs/` | Proofs: Verus models of group borrowing and algebraic effects, their link to the exec core, and the Lean proof of language soundness (Track M). See `proofs/README.md`. |
| `std/prelude.wf` | The standard prelude. |
| `tests/programs` | The design examples and at least one negative program per rule. |
| `tests/ir_targets` | Acceptance targets of the core IR. Each file has bad cases that the checker accepts today and that fault at run time, controls that the checker finds today, and clean cases in test blocks (`docs/traceability.md`). |
| `tests/packages` | Packages for the tests of `weft deps`. |
| `examples/` | A package with dependencies, a library, and a lint rule file. |
| `examples/ecs/` | A typed archetype ECS: place-checked systems, deferred commands through an effect, a linear command buffer, a parallel schedule that the checker proves free of conflicts, and optional Rust/Bevy comparison controls. See its [README](examples/ecs/README.md). |
| `docs/` | The design, the plan, ADRs, the grammar, the architecture and the traceability matrix. `docs/ir.md` and `docs/plan/core-ir.md` specify and plan the core IR (ADR 0012, accepted). |

## Status

- Phase 1 gate 1b (the checker agrees with the spec): tested on every corpus program and
  on random fact sets. Agreement is over the facts that sema emits. The fact generator
  of the core IR is the default (plan stage C3); a fact oracle and a summary oracle test
  it on runs (`docs/ir.md` 8.5). The fact generator is not proved.
- Phase 1 gate 1a (mechanized soundness): not complete. `proofs/borrowing` proves B1-B5
  for its model, and `proofs/effects` proves E1-E5 for its model. `proofs/link` proves
  B6: the exec core agrees with the models. `proofs/link/README.md` gives its gaps.
  `proofs/README.md` indexes the proof folders; the README of each folder lists what is proved and what is not.
- The reference interpreter runs `main` and test blocks (`weft run`, `weft test`) on the
  core IR. It is the dynamic semantics, not the Phase 2 runtime.
- Phase 2 (native compiler, `std.rt` on io_uring/kqueue/IOCP, HTTP/2/3, TLS) and Phase 3
  (GC tier) are not started. See `docs/adr/0001-phase-1-scope.md`. The design of the
  native compiler is proposed in `docs/adr/0022-native-compiler.md`.
- Track V (contracts and proofs for the programs of users, with simulation and mutation
  tests) is a proposal and is not started. See `docs/adr/0021-built-in-verification.md`
  and `docs/plan/verification.md`.

## Development

```bash
cargo xtask fmt
cargo xtask clippy
cargo xtask test
cargo xtask verify            # needs `verus` on PATH; fails if a proof crate is missing
```

Each CI step is a task of `cargo xtask` (see `xtask/README.md`). `cargo xtask ci rust`
runs all steps of the job `rust`.

License: Apache-2.0.
