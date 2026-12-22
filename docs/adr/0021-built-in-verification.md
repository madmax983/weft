# ADR 0021: Verification as a part of the language (Track V)

Status: proposed. Date: 2026-12-22. Plan: `docs/plan/verification.md`.

What Mark asked for (2026-12-22): formal verification as a standard part of Weft, with
deterministic simulation (DST) and mutation testing built into it; specs that are
compatible with Datalog; ideas from Stateright. The rest of this ADR is a proposal.
Section "Open choices" lists what Mark still decides.

## Context

Track P and Track M prove that the rules of Weft are sound: an accepted program has no
undefined behavior. They say nothing about what a program is for. A user cannot state
"the balance goes down by `amt`" or "there is at most one leader", and cannot prove it.

Other languages build this in:

| | What it does | What we take | What we do not take |
| --- | --- | --- | --- |
| [Rattle](https://github.com/anthropics/rattle/) | `requires` and `ensures` in a proof assistant (AnTT). Tactics close some goals; the user or an agent proves the rest. A crate with no proofs (`--unproved`) gets no guarantee, and nothing checks `requires` at run time. | Contracts next to the code. A clear list of what is trusted. | "Proved or nothing": a contract with no proof is still useful as a test. |
| [Truss](https://github.com/finiteloop/truss) | A contract is the unit of a package. A provider ships a proof, and the compiler replays it. | Evidence that a package ships and the user checks again. | Contracts only in separate files. |
| [Stateright](https://docs.rs/stateright) | Explicit-state model checking in Rust. The same actors run in the checker and on a network. Properties are `always`, `sometimes` and `eventually`. | The three kinds of property, and an exhaustive search of the choices of a run. | A model apart from the program. |

Rattle and Truss are a research preview and a prototype.

Weft has four parts that these languages do not have together:

1. **Rows are frame conditions.** `/ mut(acct.balance)` says what a call can change, and
   the checker enforces it. In most verifiers the user writes this again (`modifies`).
2. **Tasks are separate.** Tasks that run at the same time have separate footprints
   (W0405). So a proof about one task does not think about the other tasks.
3. **Effects are the only door to the world.** Rattle asks in its README if an effect
   system could unify its statements about system calls, panics and termination. Weft
   has that effect system. An effect operation is the natural place for a contract.
4. **The simulator runs the real program.** `sim.run` replaces the root handlers and the
   scheduler. There is no second model to keep in step.

## Decision

### 1. One contract, four uses

A contract is written once. Four tools read it:

| Tool | Question | Answer it can give |
| --- | --- | --- |
| Prover | Does it hold for each input? | `proved`, a counterexample, or `unknown` |
| Explorer | Does it hold for each schedule and handler choice of this test? | `explored`, a failing trace, or `cut` (a bound stopped the search) |
| Simulator | Does it hold on these seeds? | `tested`, or a failing seed |
| Mutation test | Would the contract see a mistake? | mutants killed, and survivors |

Contracts are optional. A program with no contract builds as it does today.

```weft
fn withdraw(acct: &Account, amt: u64) -> u64 / mut(acct.balance)
    requires amt <= acct.balance
    ensures acct.balance == old(acct.balance) - amt
    ensures result == acct.balance
{
    acct.balance -= amt
    acct.balance
}
```

The other fields of `acct` do not change: the row says it, so no clause must say it.

A contract expression is pure. It has an empty row, it consumes no linear value, and it
follows the place rules. Its integers have no size limit, so a contract cannot overflow.

### 2. The specs are Datalog

Each contract has a Datalog form, and the verdict is a Datalog derivation.
`weft facts` prints the form, `weft check --explain` prints the derivation, and a user
lint rule can query both. The rules are in a new file, `spec/contracts.dl`, next to
`spec/weft.dl`. It reads the relations of `spec/weft.dl` and does not change them. So
the soundness proofs of Track P and Track M do not depend on contracts.

Our Datalog has finite relations, stratified negation, `=` and `!=`. It has no arithmetic
and no unbounded quantifier. So a contract has one of two forms:

| Part of a contract | Datalog form | Who decides it |
| --- | --- | --- |
| Which effects, places and calls are allowed | rules over `performs_at`, `mutates_at`, `reads_at` | Datalog alone |
| Order: "`save` before `send`", "no use after `close`" | rules over `cfg_edge` | Datalog alone |
| Finite states: protocol states, enum tags | rules over a finite relation | Datalog alone |
| Properties of a run: `always`, `sometimes`, `eventually` | rules over the facts of a trace or a state graph | Datalog alone |
| Arithmetic, contents of a `Vec`, `forall` over values | one `obligation(O, F)` fact. The formula of `O` is data that Datalog does not read. | A solver. It gives `discharged(O)`. |
| Which functions are proved | rules over obligations and calls | Datalog alone |

**The Datalog part.** An order rule, for the function that sends:

```
unsaved(P)   :- entry(P).
unsaved(Q)   :- unsaved(P), cfg_edge(P, Q), !does(P, save).
bad_order(P) :- unsaved(P), does(P, send).
```

This needs no solver, and an error is a derivation as today. The facts are per function,
so a call uses the contract of its callee. The facts are for all paths, also paths that no
run takes, so a rule can reject a correct program. It does not accept a wrong one, if the
facts are complete.

**The rest.** The solver does not decide the verdict. It only adds facts:

```
weak(F)   :- obligation(O, F), !discharged(O).
weak(F)   :- contract(F), !body_proved(F).       // the certificates of --proof-coverage
weak(F)   :- relies_on(F, G), weak(G).
weak(F)   :- relies_on(F, G), !contract(G).
proved(F) :- contract(F), !weak(F).
```

`relies_on(F, G)` holds when the proof of F uses the contract of G. So one open
obligation makes each function that depends on it `weak`, and the derivation names the
open obligation. A cycle of functions that rely on each other can be `proved`. This is
correct for "if it returns, then `ensures` holds". It is not correct for "it returns".
Termination needs a measure that decreases (`decreases`), which gives obligations of its
own.

We do not add arithmetic to the Datalog engine. ADR 0018 translates the spec into Lean
and evaluates its stratified model, and both need plain Datalog. Horn clauses with
constraints and languages such as [Formulog](https://arxiv.org/pdf/2009.08361) join
Datalog and SMT in one engine. We can export obligations to such a tool later, for
example to find loop invariants.

### 3. Evidence has a level, and levels do not mix

Each contract has the weakest level of the parts that it depends on.

| Level | Meaning |
| --- | --- |
| `proved` | Each obligation is discharged, for all inputs. |
| `explored` | The search visited each choice of a test and no bound cut it. It holds for that test, not for all inputs. |
| `tested` | No failure on N seeds. |
| `trusted` | A person says so: an `extern fn`, or the real runtime. |
| `open` | No evidence. |

- Tests never make a contract `proved`. The report gives each level its own count.
- A counterexample of the solver becomes a test. If the run fails, the contract is wrong
  or the code is wrong. If the run passes, the proof needs a lemma or an invariant.
- Memory safety never depends on a contract. The compiler does not remove a check
  because of a contract that is not `proved`.

### 4. Contracts on effects

An operation can have a contract. This is the part that the other languages do not have.

```weft
effect Stock {
    fn reserve(n: u64) -> u64
        ensures result <= n
}
```

- **At a perform**, the code proves `requires` and can use `ensures`. It loses what it
  knew about the places in the footprint of the handler, and only that.
- **In a handler clause**, the clause can use `requires` and proves `ensures` at each
  `resume(v)`.
- **An abort** does not come back to the perform, so `ensures` says nothing about it. A
  function states what holds after an abort in its own clause (`ensures on abort`).
- **A `multi` operation** can come back more than once. Each return is a new state.

This is what connects proofs and DST. A proof that uses only the contract of `Net` holds
for each handler that meets the contract. The simulator and `std.rt` are two such
handlers. We test both against the same contract. For `std.rt` the contract stays
`trusted`, and the report says so.

### 5. DST becomes a model checker

`sim.run(seed)` picks one schedule. A new form, `sim.explore`, visits each choice up to a
bound. It uses Stateright's three kinds of property:

- `always`: no visited state breaks it.
- `sometimes`: at least one run reaches it. This finds a test that proves nothing because
  the interesting case never happens.
- `eventually`: each run reaches it.

**Properties read events, not memory.** A property that reads a place while a task writes
it is the race that W0405 forbids. So the program notes facts (`sim.note`), and a
property is a Datalog rule over them:

```
two_leaders(T) :- noted(leader, A, T), noted(leader, B, T), A != B.
```

The performs of a run are facts too. So the order rule of section 2 can check the
paths of a function and the trace of a run.

**`eventually` with cycles.** Stateright documents that `eventually` works only on
acyclic paths: it can miss a run that loops for ever. With a graph of states, Datalog
finds the loop:

```
trail(S)     :- init(S), !goal(S).
trail(T)     :- trail(S), step(S, T), !goal(T).
avoids(S, T) :- trail(S), step(S, T), !goal(T).
avoids(S, U) :- avoids(S, T), avoids(T, U).
never(S)     :- trail(S), final(S).
never(S)     :- avoids(S, S).
undecided(S) :- trail(S), cut(S).
```

A loop that only an unfair scheduler takes is also reported. So `eventually` needs a
fairness rule before it is useful for programs with retries. If a bound cut the search,
the result is `undecided`, never a pass.

**What must change first.** We measured the interpreter of today
(`docs/plan/verification.md`, section 2):

- The scheduler picks a worker, then the head of its queue. A test with three tasks that
  each print, sleep and print has 90 orders. 4000 seeds gave 24 of them. The search must
  pick from all ready tasks, not from the heads of the queues.
- A deadline passes only when no task is ready. A busy block never times out in a
  simulation. The search must also pick when time moves.
- Tasks cannot share a user handler (W0314) or memory (W0405), and `sim.net` only
  records a partition. So tasks meet only at a join, a cancel and the root handlers.
  Exploration is worth its cost when the simulated network and channels exist.

**Fewer schedules.** If two steps have separate footprints and perform nothing, their
order does not matter. W0405 gives the separate footprints. So the search has to branch
only at performs, at cancels and at the end of tasks. This is a claim, not a theorem.
Until Track M proves it, a test compares the reduced search with the full search.

### 6. Mutation testing of contracts

A contract that proves can still say too little. `ensures true` always proves. ADR 0020
solved this for our own spec, and users get the same:

- **Mutants of the code.** If the body changes and its contract still holds, the contract
  does not describe that behavior.
- **Mutants of the contract.** Drop a clause. If nothing fails, no caller and no test needs
  it. A dropped `requires` that changes nothing is a limit with no reason.
- **Mutants of the world.** The simulator drops a message, delays a wake or aborts at a
  perform, inside what the contract of the effect allows. If no property ever fails or
  changes its set of `sometimes` states, the test does not use that fault.
- **Vacuity.** A `requires` that no input meets makes each proof pass. Each contract needs
  one input that meets it, from the solver or from a test.

A mutant counts as killed only with a failure that we can show: a run, a
counterexample, or a Datalog derivation. `unknown` from the solver is its own class. Else
a weak solver would look like a strong contract. Survivors get a line with a reason in a
ledger, as in ADR 0020.

### 7. The prover: a solver first, Lean as the fallback

Mark decided this on 2026-12-22. An SMT solver (Z3, as in our Verus proofs) tries each
obligation. The user can prove in Lean an obligation that the solver cannot decide. A
solver asks less of the user, but it is a large trusted program and it can answer
`unknown`. Proofs by hand alone need only a small trusted kernel, but most users would
not write them. Obligations are data, so both can discharge the same obligation.

### 8. Trust

Track V adds to the trust base: the translation from the core IR to obligations, the
solver, and the contracts of `extern fn` and of the root handlers. The Lean machine of
Track M is the reference for the translation. A later stage proves that the obligations
of a function imply its contract on that machine (V-SOUND).

## Open choices

Each one has a recommendation. The design works with either answer.

1. **Syntax.** Recommended: clauses after the row, as above. `requires`, `ensures`,
   `invariant`, `decreases` and `old` are contextual keywords, so they stay valid names.
   The other options are attributes, or contracts only in `.dl` files.
2. **How a user writes a Datalog rule.** Recommended: a `.dl` file next to the source, as
   `weft lint --rules` reads today. A `spec { }` block in the source can come later.
3. **What a missing proof does.** Recommended: a report by default, and
   `verify = "required"` in `weft.toml` to make it an error. `--require-proof` (W0709)
   works like this today.
4. **When.** Recommended: after gate 1a. The contract design (stage V0) ends before the
   native compiler fixes its form of the IR, so that the compiler can carry contracts.

## Options that we did not take

- **Only a prover.** Each contract with no proof would have no value. Most code will
  not have proofs at first.
- **Only simulation and exploration.** It cannot say "for each input".
- **Arithmetic in `spec/weft.dl`.** It would break the Lean translation and the
  agreement tests for a gain that the solver gives.
- **A separate model language, as TLA+.** The model and the program can drift apart. The
  simulator runs the program.
- **Properties that read program state in the simulator.** They race with the tasks. An
  exception for the simulator would be a hole in the rule that we prove.

## Consequences

- `spec/contracts.dl` follows ADR 0002 (spec and checker agree) and ADR 0020 (each mutant
  of a rule is killed or explained).
- `weft check` stays fast. Proofs run in their own command, with a cache.
- The core IR must carry contracts. A native build removes them, or keeps them as checks.
- Gates 1a and 1b do not change. Track V does not delay them.
- A `proved` contract is about the core IR. The native compiler must keep the meaning of
  the IR. Differential tests check that; no proof covers it.
