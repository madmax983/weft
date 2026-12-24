# Plan: `basket`

Status: proposed (ADR 0024). Date: 2026-12-22. Stage B0 is in PR #367. No other stage has
started.

## 1. Stages

| Stage | Output | Done when | Needs |
| --- | --- | --- | --- |
| B0 | The `foreign` grant: W0901 for an `extern fn` of a dependency | The program of section 2, row 2 is rejected, and passes with the grant | nothing |
| B1 | A crate for the loader. Dependencies of dependencies, one unit for each package line, effect identities by package line, diagnostics with package and version | A graph where two packages share a third one checks and runs, and its types and effects are the same | B0 |
| B2 | `spec/basket.dl`: version selection and authority, the production code, the agreement tests, spec mutants | The code and the rules agree on random graphs | B1 |
| B3 | Grants only for code that the project reaches; no grant for `async`, `fail` and `par` | An unused `/ net` function needs no grant; a used one does, also through a closure, a clause and `on abort` | B1 |
| B4 | The program `basket`: `new`, `add`, `update`, `check`, `run`, `test`, `tree`, `why`, `vendor`; git sources; `weft.lock` | A project with three git packages builds offline after one fetch; a moved tag is refused | B2 |
| B5 | Workspaces and `[dev-dependencies]` | A dev dependency is not visible in normal code | B4 |
| B6 | The version check: signatures, then summaries | It refuses each change of the table in ADR 0024, section 6 | B4 |
| B7 | `basket build` with the native compiler, C libraries, `[rust-dependencies]` | The example service of Phase 2 builds with `basket build` | B4, Phase 2, ADR 0023 |
| B8 | The registry: index, public log, `publish`, minimum age, withdrawn releases, `audit` | A changed release is refused on the first fetch | B6 |
| B9 | Evidence for contracts (stage V9 of Track V) | A changed proof or contract is refused | B8, V5 |

```mermaid
flowchart LR
    B0["B0 foreign grant"] --> B1["B1 graph of units"]
    B1 --> B2["B2 Datalog rules"]
    B1 --> B3["B3 reached code"]
    B2 --> B4["B4 basket and git"]
    B4 --> B5["B5 workspaces"]
    B4 --> B6["B6 version check"]
    B4 --> B7["B7 native builds"]
    B6 --> B8["B8 registry"]
    B8 --> B9["B9 evidence"]
    P2["Phase 2"] --> B7
    R["ADR 0023 Rust"] --> B7
    V["Track V"] --> B9
```

## 2. What the checker does today

Measured on main at `d35d82a` with `weft check`. Each row is a root and one or more path
dependencies.

| # | Program | Result today | Result that we want |
| --- | --- | --- | --- |
| 1 | The root uses `a`, and `a` has `[dependencies.b]` and calls `b.hi()` | W0101 in `a` | passes |
| 2 | `extern fn send(s: String) / log` in a dependency, `authority = ["log"]` | passes | W0901: needs `foreign` |
| 3 | The same `extern fn` with no row, or with `/ blocking` | W0901: needs `blocking` | W0901: needs `blocking` and `foreign` |
| 4 | An unused `pub fn b() / net {}`, `authority = []` | W0901 | passes |
| 5 | A helper with `/ net` that only a `test` block of the dependency calls | W0901 | passes |
| 6 | `pub fn run(x: u64) -> u64 / fail`, `authority = []` | W0901 | passes |
| 7 | `twice(f: fn())` with no row; the root gives it a closure that uses `net` | passes | passes |
| 8 | `twice(f: fn() / net) / net`; the root gives it the same closure | W0901 | W0901: it states `net` in its own row |
| 9 | One path under two names, a value of one given to the other | W0102: expected `P`, found `P` | one unit, passes |
| 10 | The body of `run(f: fn()) / async` spawns `f` twice, not once; the root calls `x.run(\|\| n += 1)` | the caller gets W0405 | the same, and `basket publish` asks for a new major version |
| 11 | `weft test` on a root whose dependency has a failing test | the test of the dependency runs | it does not run |

## 3. The rules on the Datalog engine

The rules of ADR 0024 (sections 3 and 4) parse and run on `weft-datalog`.

- **An example.** `app` needs `http 1.2.0` and `json 1.0.0`. `http` needs `json 1.3.0`. The
  build has `json 1.3.0`. A release `json 1.4.0` exists and nobody names it, so it is not
  used. `json 1.0.0` needed a package `old` and `1.3.0` does not. `pick` still has
  `old`, and `build` drops it. This is why there are two relations.
- **Authority.** `http` granted `log` to `url`, and the root did not grant `log` to `http`.
  The rules give `excess(url, parse, log)`.
- **Agreement.** On 3000 random graphs (2 to 8 packages, 1 to 4 versions), `build` was
  equal to a separate graph walk in Rust each time.
- **Time.** 500 packages with 10 versions and 8 dependencies each took 8 ms in one run of
  a release build.

These were throw-away programs. Stage B2 puts the rules and the tests in the repository.

## 4. Risks

| How it fails | Prevention |
| --- | --- |
| Users grant `foreign` to everything. | `basket add` prints who has foreign code. The report of `basket audit` starts with it. |
| "Reached" misses a way to run code. | Each function that a reached body names counts, not only the ones that it calls, and so does the `on abort` function of each type that it uses. The interpreter gives an oracle: each function that runs must be in the set. |
| A fix for a security problem stays unused. | `basket audit` in CI. The registry marks bad versions. |
| The version check refuses too much, because summaries change often. | Measure on real packages before it is an error. Until then the summary part is a warning. |
| A shared package gets a new identity in the facts, and a proof depended on the old name. | B1 runs the agreement tests, the gate and the proofs. |
