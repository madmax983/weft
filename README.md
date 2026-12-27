# Weft

Weft is a systems language with no garbage collector. Its compiler asks four questions
of every expression: what it is (type), how it may be used (mode), where it points
(place), and what it may do (effect).

There is one kind of reference and there are no lifetime parameters. A reference knows
the place that it points into, and a function states the places that it changes. So the
compiler can tell which changes end which references:

```weft
struct Entity { hp: i32 }
impl Entity { fn new() -> Entity { Entity { hp: 10 } } }
struct World { entities: Vec<Entity> }

fn bad(world: &World) / mut(world.entities) {
    let first = &world.entities[0]
    world.entities.push(Entity.new())
    print(first.hp)   // error: `push` can move the elements
}
```

```
error[W0301]: `first` used after it was invalidated
  --> bad.wf:8:5
  first : &Entity in world.entities[]  (line 6)
  push : mut(world.entities)           (line 7)
  world.entities is a strict prefix of world.entities[], through an unstable step  →  invalidated at line 7
  used at line 8
```

**What works today:** the checker, a reference interpreter with deterministic
simulation, packages, and a large part of the soundness proofs. **What does not exist
yet:** a native compiler. Weft programs run only in the interpreter. See
[Status](#status).

## Quick start

You need Rust 1.85 or later. The proofs also need Verus and Lean; the checker and the
interpreter do not.

```bash
cargo build --release
W=./target/release/weft

$W check tests/programs/02_bad.wf                  # diagnostics
$W check --explain tests/programs/02_bad.wf        # why: the Datalog derivation trees
$W explain W0405                                   # the rule behind a code
$W run crates/weft-interp/tests/programs/effects_log.wf   # check, then run `fn main`
$W test tests/programs/10_sim.wf                   # check, then run the test blocks
$W run --oracle --seed 7 examples/ecs/ecs.wf       # an ECS, with strict run-time checks
```

More commands, for tools and for work on the checker:

```bash
$W check --json tests/programs/08_ingest.wf        # for coding agents
$W check --proof-coverage tests/programs/01_places.wf  # which functions have a proof
$W deps examples/package                           # what each dependency may do; `json` asks for too much
$W lint --rules examples/lints/ref_across_abort.dl tests/programs/18_polymorphism.wf
$W facts tests/programs/02_bad.wf bad              # the facts of one function
$W agree tests/programs/05_effects.wf              # checker == spec?
```

`02_bad.wf`, `08_ingest.wf` and `examples/package` have errors on purpose. [`docs/cli.md`](docs/cli.md)
describes the options, the exit codes, the profiles and the proof coverage.

## A short tour

**Tasks** must have separate footprints. This is the same check as for references, so
there is no `Send` or `Sync`:

```weft
struct Batch { items: Vec<u64> }
struct Stats { count: usize }

fn upload(b: &Batch) / net {}

fn ingest(batch: &Batch, stats: &Stats) / mut(stats), async, net {
    scope { s =>
        s.spawn(|| stats.count += batch.items.len())   // mut(stats)
        s.spawn(|| upload(batch))                      // reads batch only: fine
        s.spawn(|| print(stats.count))                 // error[W0405]: footprints overlap
    }
}
```

**Effects** are in the signature, after the `/`. A handler gives an effect its meaning,
and `resume` continues the code that performed it. There is no `async` keyword: `async`
is an effect too.

```weft
effect Log { fn log(msg: String) }

fn work(n: u64) / Log { log("working on {n}") }

fn main(env: Env) / io {
    let lines = Vec.new()
    handle Log { fn log(msg) { lines.push(msg); resume(()) } } in work(3)
    env.stdout.write_all(lines)
}
```

**Linear values** must be consumed. `on abort` says what happens to one if an effect,
for example `fail`, leaves the scope early:

```weft
linear struct Tx { id: u64 }
    on abort = rollback

fn rollback(tx: Tx) { let Tx(id) = tx }
fn commit(tx: Tx) { let Tx(id) = tx }

fn transfer(amount: u64) / fail {
    let tx = Tx { id: 1 }
    if amount > 100 { fail("too much") }   // `rollback` runs
    commit(tx)                             // without this line: error[W0601]
}
```

**Simulation** is part of the language. `sim.run` replaces the clock, the
randomness and the scheduler, and the same seed gives the same run. The network is not
simulated yet:

```weft
test "a slow call times out" {
    sim.run(seed: 42) {
        let late = handle Fail { fn fail(e) { true } } in {
            with_timeout(1.s) { sleep(5.s) }
            false
        }
        assert late     // five virtual seconds take no real time
    }
}
```

**Modules** can be in their own files, as in Rust: `mod logger` loads `logger.wf` or
`logger/mod.wf` (ADR 0015). An item or a field with no `pub` is private to its module. A
type can give a public name to a private place, so that callers know which calls are
separate and do not see the field (ADR 0027):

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

To read more: [`docs/design.md`](docs/design.md) is the design of the language,
[`docs/grammar.md`](docs/grammar.md) is the grammar, [`examples/ecs`](examples/ecs/README.md)
is a larger program, and `tests/programs` has a program for each rule.

## Why trust the checker

The rules are specified as Datalog in [`spec/weft.dl`](spec/weft.dl). Then:

- **The checker agrees with the spec.** Tests compare the two on every program of the
  corpus and on random facts.
- **The checker is linked to proved models.** Verus proves that group borrowing (B1 to
  B5) and algebraic effects (E1 to E5) are sound in their models, and that the verified
  core of the checker agrees with these models (B6). `weft check --proof-coverage` applies
  the theorems to your program, function by function. In the test corpus, each function
  with no error has this proof, and a test keeps it so. Generated test programs still
  give some accepted functions with no proof.
- **The rules are being proved to make programs safe.** The Lean proof has an executable
  model of the core IR. It shows that a run of `main` does not reach undefined behavior,
  for programs in a fragment of the language that grows.
- **The proofs and the spec have mutation tests** (ADR 0020), so a rule or a proof that
  checks nothing is found.
- **Generated programs run against the checker.** The interpreter with `--oracle` looks
  for faults in programs that the checker accepts.

This is not a complete proof yet. The largest open part is the step from the source to
the facts: the front end, the IR builder and the fact generator are tested, not proved.
[`docs/plan/trusted-base.md`](docs/plan/trusted-base.md) lists each unproved part, and
[`proofs/README.md`](proofs/README.md) is the index of the proofs.

## Status

| Part | State |
| --- | --- |
| Phase 1: checker, Datalog spec, core IR, reference interpreter | Built. |
| Gate 1b: the checker agrees with the spec | Tested, on the facts that the fact generator gives. |
| Gate 1a: mechanized soundness | In progress. Track P (Verus): the models and their link to the checker. Track M (Lean, [status](proofs/lean/README.md)): the rules make a program safe. |
| Phase 2: native compiler and runtime | Not started; it waits for gate 1a. Design proposed in [ADR 0022](docs/adr/0022-native-compiler.md). |
| Phase 3: an optional GC tier | Not started ([ADR 0001](docs/adr/0001-phase-1-scope.md)). |

These designs are proposed and not started: contracts and proofs for your own programs
([ADR 0021](docs/adr/0021-built-in-verification.md)), Rust interop with `rust!` blocks
([ADR 0023](docs/adr/0023-rust-interop.md)), the package manager `basket`
([ADR 0024](docs/adr/0024-basket-package-manager.md)), a datetime library that works
with the simulator ([ADR 0025](docs/adr/0025-datetime-library.md)), SIMD vectors for CPUs and later GPUs
([ADR 0028](docs/adr/0028-portable-simd.md)) and parallel iterators
([ADR 0029](docs/adr/0029-parallel-iterators.md)).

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
| `crates/weft-gate` | The gate that compares the checker with the oracle on the probe programs (not published). |
| `crates/weft-cli` | The `weft` command and packages (`weft.toml`). |
| `proofs/` | Proofs: Verus models of group borrowing and algebraic effects, their link to the exec core, and the Lean proof of language soundness (Track M). See `proofs/README.md`. |
| `std/prelude.wf` | The standard prelude. |
| `tests/programs` | The design examples and at least one negative program per rule. |
| `tests/ir_targets` | Acceptance targets of the core IR. Each file has bad cases that the checker accepts today and that fault at run time, controls that the checker finds today, and clean cases in test blocks (`docs/traceability.md`). |
| `tests/packages` | Packages for the tests of `weft deps`. |
| `examples/` | A package with dependencies, a library, and a lint rule file. |
| `examples/ecs/` | A typed archetype ECS: place-checked systems, deferred commands through an effect, a linear command buffer, a parallel schedule that the checker proves free of conflicts, and optional Rust/Bevy comparison controls. See its [README](examples/ecs/README.md). |
| `docs/` | The design, the command (`cli.md`), the plan, ADRs, the grammar, the architecture and the traceability matrix. `docs/ir.md` and `docs/plan/core-ir.md` specify and plan the core IR (ADR 0012, accepted). |
| `xtask/` | The CI tasks (`cargo xtask`). |

## Development

```bash
cargo xtask fmt
cargo xtask clippy
cargo xtask test
cargo xtask verify            # needs `verus` and `lake` on PATH (or --verus-dir DIR)
```

Each CI step is a task of `cargo xtask` (see `xtask/README.md`). `cargo xtask ci rust`
runs all steps of the job `rust`. Read [`CLAUDE.md`](CLAUDE.md) before you change a rule: it lists
the files that must change together.

License: Apache-2.0.
