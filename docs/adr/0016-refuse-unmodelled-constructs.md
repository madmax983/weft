# ADR 0016: Refuse a program whose constructs the facts do not model (W0708)

Status: accepted (Phase R removal; the user chose the recommended option of the decision that the
owner thread asked on 2026-12-02). Date: 2026-12-02.

## Context

Phase R ends when the old pipeline (`crates/weft-sema/src/body/` facts, `FactGen::Old`
and `Both`, the AST engine) is deleted. Until now, a program with a construct that the
facts of the `ir` pipeline do not model went to the old pipeline
(`weft_sema::factgen::Scope::fallback`, `weft_check::driver::check_pending`). The old
pipeline then decided the result.

On main at 2336189 tier 1 has 577 such programs (378 that the old pipeline accepts, 199
that it rejects). All of them are probes of the plan stages R0z (`tests/gate/probes/fixes/r0z*`)
and one corpus program. Tier 2 has none. The top reasons are a function value that an
operation gives to a handler and that the handler keeps (stage F14), a run of a value as
a task (stage Z9d), and a continuation that a closure captures (stage F16).

When the old pipeline is gone, such a program needs a result. Two choices:

1. Close each construct with full facts first. This is the most precise choice, but it
   delays the removal by many stages.
2. Refuse the program with an error now, and close the constructs later, one by one.

To accept the program with no check is not a choice: the facts can miss an error, so
the result would not be sound.

## Decision

The checker refuses a program whose facts are not full: it reports W0708 ("the checker
does not support a construct of this program") with the reason of the fallback. It does
not run the checker on facts that are not full, and the old pipeline does not decide.
A program whose `ir` facts find an error keeps that result (as before: an error of
facts that are not full is still an error).

- The error is at the start of the root unit. The note names the construct and its
  plan stage; `weft check --reasons` gives each reason.
- A program whose IR breaks a rule of the verifier (`docs/ir.md` section 4) is refused
  too (2026-12-22). The proofs and the interpreter take only an IR that keeps the rules.
  Before, such a program passed the check, and `weft run` refused it. This is a bug of
  the IR builder, so the note names the rule.
- The diagnostics of `typeck` stay (`weft_sema::kept_diags`).
- The guards R-SELF-AGREE, R-WERR and `z1_rejects` stay until their thread removes
  them. With W0708, a guard that does not agree also gives W0708.

## Consequences

- A clean program with such a construct is rejected (a false positive), until a stage
  closes the construct. On the gate these programs are `new-fp` (the old pipeline
  accepts) or `changed` (it rejects with other codes), with ledger entries.
- The result does not depend on the old pipeline, so the stages R3 and R4 can delete it.
- Each later stage that closes a construct changes W0708 into the result of full facts.
