# ADR 0017: A perform through a capability whose handler ended stops the run

Status: accepted (plan stage DEADCAP; the user decision "DEADCAP is a run-time fault",
`docs/plan/handoff.md` section 4). Date: 2026-12-05.

## Context

A capability names one handler instance (ADR 0005: "a capability lives only while its
handled body runs", rule (d) of `proofs/effects`). The effects model has an error state
for a perform through a capability whose handler is not on the stack (`err_dead_cap`,
E4). W0313 and W0314 reject the programs that can do this.

The interpreter did not stop there. `Op::PerformCap` called `find_handler` with the
handler environment of the frame (for a closure, the environment where it was made). If
the mark of the handler of the capability was not on the stack of the task, the machine
used the next handler of the effect in that environment: an outer handler of the maker,
a handler of a caller of the maker, or the runtime. So:

- the interpreter did not agree with the model and with ADR 0005;
- the facts of the `ir` pipeline give such a run no capability (`apply::live_cap`), and
  they do not give the clause of the other handler. The fact generator noted each run
  outside the handler of a capture (`clause::note_pending_escape`, stage R0g), and the
  proof certificates kept each component with such a note out (39 corpus bodies);
- the rule D form 3 refusal R-KEPT-RESCUE keeps out programs that run clean only
  because another handler serves the perform.

## Decision

A perform through a capability of a user effect whose handler mark is not on the stack
of the current task stops the run with a fault ("a capability left its handler"). The
handled body of the handler ended, a clause of the handler runs (its mark is in the
continuation), or the perform runs on another task. A handler with no clause for the
operation still passes the operation on to a handler outside it (the mark is on the
stack).

Two exceptions keep the old lookup:

- a standard effect: the runtime serves it, and the failure of a task goes to the
  handlers of its scope (`child_fail_lexical`);
- a perform in a body that a copy of the fact generator added
  (`weft_ir::Program::first_copy`, `Op::PerformCap::strict`): a copy of a callee is
  lowered again in the capability environment of its call, so a perform through the row
  of the program can be a perform through a capability there. The copy must run as the
  program does.

## Consequences

- For a user effect, the interpreter agrees with the model (E4) and with ADR 0005. A
  standard effect keeps the old lookup: it is not a part of this change.
- A run outside the handler of a capability of a user effect, whose perform is not in a
  copy, ends at the perform. The facts go on after the run node, so they have more paths than the run, and they are full. The verdict of
  such a program still needs a W0313 or a W0314 of the handler (stage R0g): a program
  where no rule reports it is decided only by its errors, else W0708.
- `factgen::components` and `factgen::components_split` no longer keep out a component
  for such a run (`clause::note_pending_escape` notes if the perform is in a copy). A run
  of a standard effect or in a copy keeps the component out, as before. The choice of a
  view of the program (`site_view`) does not change.
- A program that ran clean only because another handler served the perform now faults.
  W0313 or W0314 rejects each one, so no accepted program changes its run (the tier-1
  oracle confirms it).
- R-KEPT-RESCUE of rule D form 3 is no longer a part of the soundness of the rule. It
  stays until its own change removes it.
