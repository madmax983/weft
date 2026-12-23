# Track V: verification for users

Status: proposed (ADR 0021). Date: 2026-12-22. No stage has started.

## 1. Stages

| Stage | Output | Done when | Needs |
| --- | --- | --- | --- |
| V0 | The contract design: grammar, the rules for pure expressions, `spec/contracts.dl` on paper, how the core IR carries a contract | Mark accepts ADR 0021 and its open choices | nothing |
| V1 | Contracts as checks: parse, type, lower to the IR, check in the interpreter and in `sim.run` | A wrong contract fails with the clause, the values and the seed | V0 |
| V2 | The Datalog part: `spec/contracts.dl`, the facts `does`, `obligation`, `relies_on`, evidence levels, user rules in `.dl` files | The checker and the spec agree on the corpus; `--explain` prints why a function is not proved | V1 |
| V3 | Mutants of the code and of the contracts, with a ledger | `weft mutants` finds a planted weak contract | V1 |
| V4 | `sim.explore`: each choice up to a bound; `always` and `sometimes` over noted facts | It finds all 90 orders of the test in section 2, and a planted bug that needs one order | V2, and channels or a simulated network |
| V5 | The prover: obligations from the core IR, the solver, counterexamples as tests, a proof cache | The `withdraw` example proves; a wrong version gives a test that fails | V2, gate 1a |
| V6 | Contracts on effects, handler clauses and aborts | One contract checks a simulated handler and a real one | V5 |
| V7 | `eventually`: state identity, loops, fairness | It reports a loop that never reaches the goal, and accepts a fair retry | V4 |
| V8 | V-SOUND: the obligations imply the contract on the Lean machine | The theorem has no `sorry`, with a mutation table | V5, Track M |
| V9 | `basket` packages ship evidence, and the user of a package checks it again | A changed proof or contract is refused | V5, `basket` |

V1 to V3 need no solver. They already give tested contracts and a measure of how much the
contracts say.

```mermaid
flowchart LR
    P["Track P and gate 1a"] --> V5
    V0["V0 design"] --> V1["V1 contracts as checks"]
    V1 --> V2["V2 Datalog part"]
    V1 --> V3["V3 mutants"]
    V2 --> V4["V4 explore"]
    V2 --> V5["V5 prover"]
    V4 --> V7["V7 eventually"]
    V5 --> V6["V6 effects"]
    V5 --> V8["V8 V-SOUND"]
    M["Track M"] --> V8
    V5 --> V9["V9 basket evidence"]
    V0 -. "how the IR carries contracts" .-> N["Phase 2: native compiler"]
```

Each stage follows the loop of `CLAUDE.md`: spec rule, proof, failing test,
implementation, refactor.

## 2. What the interpreter does today

Measured on main at `d35d82a`, with a release build.

**Orders.** Each task prints, sleeps and prints:

```weft
fn work(id: u64) / clock { print("a{id}"); sleep(1.ms); print("b{id}") }
test "order" { scope { s =>
        s.spawn(|| work(1))
        s.spawn(|| work(2))
        s.spawn(|| work(3)) } }
```

The language allows 6! / 2^3 = 90 orders of the six lines: each `a` is before the `b` of
its task.

| Run | Different outputs |
| --- | --- |
| 200 seeds, default workers | 24 |
| 1000 seeds, default workers | 24 |
| 4000 seeds, default workers | 24 |
| 1000 seeds, `--workers 3` | 24 |
| 1000 seeds, `--workers 2` | 16 |
| 1000 seeds, `--workers 1` | 1 |

More seeds do not help. `Machine::pick` (`crates/weft-interp/src/machine/mod.rs`) picks
the head of a worker queue or a steal, and `run_until_done` moves the clock only when
no task is ready.

**Deadlines.** `with_timeout(1.ms)` around a loop of 5000 steps gave "done" on each of
200 seeds. Virtual time does not move while a task runs.

**Separate tasks.** Three tasks that only compute gave one output on 200 seeds. This
fits the claim that the order of separate steps does not matter. It does not prove it.

**Shared handlers.** Two tasks that perform an operation of a handler of their parent get
W0314. So no user state is shared between tasks today.

**Rules.** The rules of ADR 0021 (`weak`, `unsaved`, `two_leaders`, `never`) parse and
run on `weft-datalog`. On small hand-made facts they gave the expected results: a cycle of
two functions stays `weak` while one obligation is open, `never` finds a loop of two
states, and a goal after two joined paths gives no report.

## 3. How to build V4

- Two seeded generators make the choices of a simulation: `sched` for the task and `rand`
  for `Rand`. Put a list of choices in their place. A run follows the list, then takes the
  first option and records how many options there were. The search changes the last choice
  that has an option left, and runs again from the start.
- This needs no copy of the machine and no identity of a state. V7 needs both.
- The search picks from all ready tasks, and it can move the clock while a task is
  ready.
- `Rand` gives 63 bits, so the search cannot visit each value. A test names the values to
  try. Any other `Rand` in an explored test makes the result `cut`.
- A failing run prints its list of choices, and the list replays the run.

## 4. Risks

| How it fails | Prevention |
| --- | --- |
| A `tested` contract looks `proved`. | Levels are relations of `spec/contracts.dl`. The report never adds them up. |
| The solver is slow or unstable. | A cache, a fixed solver version, a time limit. `unknown` is a result, not an error of the user. |
| Contracts say too little. | V3 comes before the prover. |
| The search explodes. | Branch only at performs, cancels and ends of tasks. Report `cut`, never a pass. |
| The search skips a schedule that matters. | Compare the reduced search with the full search on small tests, until Track M proves the claim. |
| The contracts of `std.rt` are wrong. | They are `trusted` in each report. The tests of `std.rt` check them. |
| Track V delays Phase 2. | Only V0 must end before the native compiler. |
