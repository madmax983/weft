# Track M: language soundness in Lean 4

The Lean 4 part of the soundness proof of Weft (ADR 0017,
`docs/plan/lean-soundness.md`). Track P (`proofs/borrowing`, `proofs/effects`,
`proofs/link`) proves in Verus that the Rust checker agrees with its models. Track M
proves that the rules of the checker make a program safe: no run of the core IR of an
accepted program reaches UB (the theorem M-SAFE).

## Status

| Stage | Content | Status |
| --- | --- | --- |
| M0 | Lake project, `verify.sh` (build with no warning, word scan, axiom check), mutation table, CI job | done |
| M1 | The core IR in Lean, read from `weft ir --json`; the rules V1 to V21 | part 1 done: the types, the reader and the round trip on the corpus. Part 2 (V1 to V21) not started. |
| M2 | The executable machine; the differential test against `weft-interp` | not started |
| M3 to M12 | See `docs/plan/lean-soundness.md` | not started |

## Files

| File | Content |
| --- | --- |
| `Weft/IR/Syntax.lean` | The IR types of `crates/weft-ir`, with the same names, read from JSON. |
| `Weft/IR/Json.lean` | `parseDoc` and `roundTrip` for the JSON form of `weft ir --json`. |
| `Main.lean` | The tool `weftir` (`lake exe weftir read FILE...`). |
| `tools/check_syntax.py` | Checks that each Lean IR type has the variants or fields of its Rust type. |
| `tools/ir-corpus.sh` | Runs `weft ir --json` on each corpus program and reads the result with `weftir` (a round trip: no field is lost). |
| `Weft/Util/Assoc.lean` | Finite maps as association lists, with the lemmas of `get?` after `set` and `erase`. The machine of M2 uses them. |
| `THEOREMS` | The theorems that the axiom check reads. |
| `verify.sh` | The check of this project. |
| `mutations/` | The mutation table (`run.sh`). |

## Rules (ADR 0017, decision 8)

- No `sorry`, `admit`, `native_decide`, `implemented_by`, `unsafe`, and no `axiom`
  declaration. `verify.sh` scans the sources.
- Each theorem in `THEOREMS` depends only on `propext`, `Quot.sound` and
  `Classical.choice`. `verify.sh` runs `#print axioms` on each one.
- No warnings: `lake build --wfail`.
- Mathlib is allowed (decision of Mark, 2026-12-05). A stage adds it to `lakefile.toml`
  when its proofs need it.

## Verify

Install [elan](https://github.com/leanprover/elan). It reads the pinned toolchain from
`lean-toolchain`. Then:

```bash
./verify.sh                          # build, word scan, axiom check
mutations/run.sh                     # the mutation table
python3 -I tools/check_syntax.py     # from the repository root
tools/ir-corpus.sh                   # the IR of the corpus into Lean
```

`../verify-all.sh` runs `verify.sh` too. In CI the job `lean proofs` runs it, and the
Verus job sets `WEFT_LEAN_OWN_JOB=1` so that it does not run it a second time.

## Mutation table

| Row | Change | Caught by |
| --- | --- | --- |
| m0a | a proof is `sorry` | `lake build --wfail` |
| m0b | a proof uses a new axiom (word scan off) | the axiom check |
| m0c | an `axiom` declaration | the word scan |
| m0d | a wrong statement | `lake build` |

## The JSON form of the IR

`weft ir --json FILE` prints the whole program and its type table as one JSON
document (`crates/weft-ir/src/json.rs`, version 1). The form is the default form of
`serde`, which is also the form of the `FromJson` that Lean derives for a constructor
with unnamed fields. The source origins are not in it. A change of the IR types
needs the same change in `Weft/IR/Syntax.lean`; `tools/check_syntax.py` and the round
trip of `tools/ir-corpus.sh` find a difference.
