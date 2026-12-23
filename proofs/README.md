# Proofs

Proofs for Weft. This file is an index. It does not give status or counts.
Each folder gives its status, its counts and its gaps in its own `README.md`.
Do not add progress lines here.

| Folder | Content | Details |
| --- | --- | --- |
| `borrowing/` | Verus. Soundness of group borrowing: places, calls, branches and loops, captured references, inline layout, task separation, progress (B1 to B5). | `borrowing/README.md` |
| `effects/` | Verus. Soundness of algebraic effects: effect safety, one-shot, abort, lexical handlers, multi-shot restriction, progress (E1 to E5). | `effects/README.md` |
| `link/` | Verus. B6: the exec core (`crates/weft-verified`) agrees with the models, and the glue between the facts and the models. | `link/README.md` |
| `mutants/` | The ledger of the generated proof mutants that survive (ADR 0020). | `docs/adr/0020-mutation-testing-of-spec-and-proofs.md` |
| `lean/` | Lean 4. Track M (ADR 0018): the core IR, its machine and the proof of M-SAFE (an accepted program reaches no UB). | `lean/README.md` |

The exec core that the checker and the interpreter run is in `crates/weft-verified`.
It is verified too. See `crates/weft-verified/README.md`.

The code between a source program and a proved verdict that is not proved yet (the
trusted base) is listed in `docs/plan/trusted-base.md`.

The pinned Verus revision is in `VERUS_VERSION`. The Lean toolchain is in
`lean/lean-toolchain`.

Run all proofs:

```bash
cargo xtask verify     # needs `verus` and `lake` on PATH (or --verus-dir DIR)
```

`cargo xtask verify` verifies `borrowing`, `effects`, `link`, `crates/weft-verified` and
`lean`. It fails if one of them is missing, so the gate cannot pass without its proofs.

Mutation tests (ADR 0008, ADR 0020): each crate has a hand-written table in
`mutations/` (`cargo xtask verus-mutations CRATE`, `cargo xtask lean-mutations`).
`cargo xtask proof-mutants` makes more mutants of the exec code, the spec functions
and the Lean `def`s, and gives the kill rate. A weekly workflow runs a sample.

Rules for proof crates: no `assume`, no `admit`, no `external_body`, no new axioms.
The Lean sources have no `sorry`, `admit`, `native_decide` and no `axiom`, and
the semantics (`lean/Weft/Sem`) has no `partial def` (`cargo xtask lean-verify`).
