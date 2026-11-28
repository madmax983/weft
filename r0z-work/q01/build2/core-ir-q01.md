Q01 as built (rule D, form 3: a capability closure that a clause keeps across its `resume`;
`docs/ir.md` 6.9, "As built (plan stage R0z Q01)"; the design: `weft-work/q01/design.md`,
its reviews `q01/design-review.json` and the decisions `weft-work/decisions/q01.md`; the work
files: `weft-work/q01/` outside the repository, binaries `q01/bin/weft-q01`,
`weft-gate-q01`; main is 565a57e, `main/bin/weft-main`, `weft-gate-main`; the probes:
`tests/gate/probes/fixes/r0zq01/`):

- The cause on main. Row 25 of tier 1 (`fixes/r0kb2/q01_85_after_resume_bad`): with the
  copies of the callees the parameter `f` of the clause of `Run` holds the closure
  `|| note(2)`, and the clause runs it after its `resume`. There the handled body of `Note`
  has ended (`clause::rest_exit`), so the capability of the capture is not live, and
  `transfer::check_cap_apps` only notes a pending escape (stage R0g). No W0313 reports it,
  so the view with the copies is dropped and the program keeps the fallback. The call of a
  function value is not the cause: the twin that runs `f` before its `resume`
  (`q01b_85_before_resume_bad`) is in scope with W0313 on main.
- The rule (no new language rule, no new relation, no IR change): the W0313 of main before
  the `resume` ("the body gives it to code that can keep it", at the `handle` of `h`) also
  after it, for a pending escape `(h, false)` that no diagnostic reports, if each condition
  holds. The analysis keeps the facts of the run node; the fact generator decides at the
  end of `factgen::emit_each` (`factgen::kept`), so the result of each condition is fixed
  before the check of the facts.
  - K0 and K3 (`transfer::note_dead_cap`): the run of a closure `c` through its capture `k`
    of the capability of `h`, in the branch of `check_cap_apps` where the capability is not
    live, in a clause whose `handle` is outside the handled body of `h` (`clause_outside`,
    also the clause of `h` itself). The records are a union over the visits of the node.
  - R-KEPT-SOLE (`clause::kept_nodes`, `Handlers::run_values`): each function value of the
    callee operand of the node (a call of a function value, `transfer::call_value`), over
    each visit of the node in the run of the function, is a closure with such a record. A
    parameter, an item, a closure that a callee made, a capture, an unknown value or a
    closure with no record fails it. A record of a closure that the value runs does not
    count (`c15_after_resume_bad` keeps the fallback). The values of the facts of a clause
    body (`emit_clause`) are not read: there the parameter also holds `FnVal::Param`, which
    stands for the values that the nodes that run the clause give, and the run of the
    function has those values (the probes `q34` to `q38` show a value of a callee, of a
    closure body, of a parameter: each one fails the condition).
  - R-KEPT-LIVE (`clause::note_kept_caps`, `Handlers::kept_caps`): at a resume point of the
    clause, a local of a body inside the clause holds the closure (also in a part of its
    value), and the capability of the capture is live there.
  - R-KEPT-RESCUE (`kept::rescue_free`): (a) the effect is not a standard effect (no root
    handler); (b) no other handler of the effect is in the program of the view (the copies
    and the test blocks too), except a handler inside the handled body of `h` with no
    closure body on the way (`kept::handler_inside`); (c) the function of the site of `h`
    cannot run again while it runs (`instantiate::reentrant_in`, the full R-REC test of
    Z4), and the site is in a function and in no closure body; (d) the program is a binary.
    The interpreter looks a handler up in the lexical handler environment of the closure
    (`find_handler`, `HEnv::handlers_for`): only a handler around the site of `h`, a
    handler of a caller, an outer run of `h` or a root handler can serve the perform, and
    (a) to (c) refuse each one.
  - Each note or none (`kept::reports`): each pending escape that no diagnostic reports
    must have no task flag and a handler that passes; each one gets its W0313 (one for one
    `handle` span), else none does. With one W0313 and a note that stays, the pending
    rule would check the program in scope with that W0313 only, and the old pipeline gives
    the other one too (`q17_two_escapes_bad`). The caller then looks for the W0313 of each
    note, as before: a note with no W0313 stays a construct with no full facts.
- Soundness. If the rule gives W0313, the node runs only closures that perform through a
  capability of `h` whose roots are not live in any state of the node, and no other
  handler can serve the perform: each run of the node that reaches the perform faults
  ("no handler for .. on this task"). A refusal keeps the note of main. The fact oracle
  checks nothing new: `factgen::components` still refuses a program with a pending escape
  (`fo.sh` on the programs that leave the fallback: each one is a rejected program).
- What changes. Only programs with an unreported pending escape. A program that main
  accepts in scope has none, so it does not change. A program that main rejects in scope
  through the pending rule (an error of the check of the facts) keeps its verdict and its
  codes, and gets the W0313 in addition (`q15`, `q16`, `q18`; the old pipeline gives both
  for `q15` and `q18`; `q16` has a `changed` entry). The other changes are programs that
  main gives to the old pipeline. Two classes of them were accepted by the old pipeline
  (the decisions): (i) the form of `a12_outer_keep_bad`, where the closure comes through
  the result of a perform (it faults; the entry `R0z8-OUTER-KEEP` goes); (ii) the twins
  that are clean only by a run-time value (`crates/weft-check/tests/data/handlers/q01/q12`,
  `q13`). Main rejects their twins before the `resume` in scope (`q12b`, `q13b`). These
  four are not probes of the gate (their class is `new-fp` there, also on main for the `b`
  twins), and nor are `q30` to `q32` (`lost-clean` on main too).
- The probes, before the product code, in `fixes/r0zq01` (51 files), with the forms of the
  design and of its two reviews: the bad forms in scope (direct, a local of the clause, a
  loop, two closures, `multi` after and between the `resume`s, a field, the clause of the
  handler itself, a `resume` in a scope body, the result-of-perform channel `q10`, `q11`, a
  module effect of the same name `q19`, a generic function `q25`), the plus-error forms of
  K6 (`q15`, `q16`, `q18`), the refusals (each note or none `q17`, a callee that runs `f`
  `q20`, a nested app `q22`, the visits of a loop `q23`, a handler in a closure body `q24`,
  a wrapper closure with a second handler `q26`, the values of a callee, a closure body or a
  parameter `q34` to `q38`, R-KEPT-RESCUE (a) to (d) `q40` to `q46`, `q52` to `q54`, a `Vec`
  or a join with a clean value `q47` to `q49`, the stale values of R-A5-MULTI `q50`,
  `q51`), and the forms that main rejects in scope already (`q21`, `q27`, `q29`). Each bad
  twin faults under the oracle. `q28` (the handlers in a clause of `Q` that resumes inside
  the handled body of `Note`) leaves the fallback (it faults; the old pipeline misses it).
  The corpus program `tests/programs/215_kept_closures.wf` (three bad forms and a clean
  case; one effect for each function, because of R-KEPT-RESCUE (b)). Tests:
  `crates/weft-check/tests/ir_kept.rs` (the codes of main are a part of the codes of the
  stage), `analysis_units` `r0zq01::`, and the unit tests of `factgen::kept`.
- Census. Tier 1 (6478 files, `check` with both binaries): 352 fallbacks with main, 350
  with Q01 (row 25 and `fixes/r0z8/a12_outer_keep_bad` leave it), and no other row changes
  its codes, its lines or its scope. The 59 new files (the probes, the test data, the
  corpus program): 45 fallbacks with main, 26 with Q01. Tier 2 (57393 files): 6
  fallbacks with both, and no row changes (the only difference is a time-out of
  `r3/quality/big/all.wf` on main under load).
- Open (each one for its own stage): R-KEPT-RESCUE (b) counts each handler of the effect
  in the program, also a handler in a function that cannot be on the stack (the corpus
  program needs one effect for each function); a handler in a closure body inside the
  handled body (`q24`) and a clean value of a callee keep the fallback; the old hole of
  `q24` (fb-miss: the old pipeline accepts it and it faults) stays with main; a program
  whose dead capability an outer handler serves (`q40` to `q46`) can never get full facts
  as it is, and needs a rule of the language; main rejects the before-resume twins `q12b`,
  `q13b` in scope (clean by a run-time value: new-fp in the gate).
