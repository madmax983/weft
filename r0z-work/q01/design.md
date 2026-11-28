# Q01 design: a capability closure that a clause keeps across its `resume` (row 25)

Stage dir: /home/user/weft-work/q01/. Probe drafts: `p/` (53 files), `t/` (m1 to m5).
Verdict rows of main (weft-main, 565a57e): `ev1.tsv` to `ev7.tsv`. Tier-2 notes: `t2-fb.tsv`.
Design only. No file of the repo is changed.

## 1. The real cause

Row 25, `tests/gate/probes/fixes/r0kb2/q01_85_after_resume_bad.wf`:

    note: --reasons: `mk`: group C: a function value that an operation gives to a handler (F14)
    note: --reasons: with the copies of the callees: pending: group D: a capability that
          leaves its handler (stage F17)

The census cause ("the value goes through a call of a function value, rule D has no
structural form for it") is not the cause. The call of the function value is not the
problem: the copies of the callees (R0k-a, R0k-b1', R0k-b2) follow it. The twin
`q01b_85_before_resume_bad` (the same program, the clause runs `f` BEFORE its `resume`) is
in scope on main with W0313 ("with the copies of the callees: no reason").

The cause is the `resume`. With the copies, the parameter `f` of the clause of `Run` holds
the closure `|| note(2)` (`FnVal::Closure`). The run `f()` is a run node of
`transfer::call_value`, and `transfer::check_cap_apps` checks the perform of the closure
through its `Cap` capture:

- Before the `resume` (q01b): `apply::live_cap` gives the capability root of `Note` (the
  handled body of `Note` runs). `clause_outside(p, body, h)` is true (the clause of `Run`
  has its `handle` outside the handled body of `Note`), so `Escape::Given` goes to
  `hx.escapes`: W0313 at the `handle` of `Note`. This is a normal diagnostic (no net).
- After the `resume` (q01): the state is `exit.with_bodies_of(st, clause)` (`clause::rest_exit`):
  the locals of the clause from the resume point, all others from the end of the handled
  body of `Run`. The handled body of `Note` ended there, so `live_cap` is empty. The branch
  `caps.is_empty()` of `check_cap_apps` only calls `clause::note_pending_escape(h, false)`.
  `factgen::emit_each` then looks for a W0313 at the `handle` of `h`. The end-of-handle
  check (`clause::finish_handle`: value, local of the site, heap slot) does not see a
  parameter of a clause of an outer handler, so no W0313 exists, `note_pending(F17)` is
  called, and `factgen::run` drops the view with the copies ("A copy that brings in a
  construct with no full facts": `rule_g` on the first view, where `from_maker` reaches
  `mk`, so no error) -> fallback.

Evidence that the cause is general (not the function value):

| Probe | Form | main |
| --- | --- | --- |
| `p/b02_direct_after_bad` | `run(|| note(2))` direct, no maker, clause runs `f` after `resume` | `pending: F17` in the FIRST view; fallback; old W0313; faults |
| `r0z8/c15_after_resume_bad` | `give(g)` direct, `g` runs `f1` | `pending: F17`; fallback; old W0313; faults |
| `r0z8/a12_outer_keep_bad` | closure of a clause, `keep(f)`, clause of `h` itself runs it after its `resume` | `pending: F17`; fallback; old ACCEPTS; faults (open-old `R0z8-OUTER-KEEP`, #78) |
| `p/b13_timeout_bad`, `p/b14_sim_bad` | the `resume` is in `with_timeout` / `sim.run` (runtime resume node) | in scope, W0313 (the capability stays live in the state: the live branch) |
| `p/b03_no_resume_bad` | clause runs `f`, no `resume` | in scope, W0313 |
| `p/b11_spawn_after_bad` | clause spawns `f` after `resume` | in scope, W0314 |

Tier 1 has 5 files with the F17 reason (first or later reason; `main/census/t1-fb.tsv`):
q01, c15, a12 (this cause), `r0z8/b09_nested_ok` (R-A5-MULTI: a stale value at a run in
the handled body of an outer handler, not in a clause) and `r0z8/c25_dead_closure_ok`
(R-DEAD, `handlers.rs`, flag `task`). Tier 2: none of the 29 census files has F17 as its
first note (`t2-fb.tsv`).

## 2. Clean twins of the form (what main and the old pipeline do)

The old rule (`body/caps.rs`, `keep_caps(.., KeptTo::Given)`, `callee_op_effects`): a value
that holds the capability of local handler `h` and that goes to an operation of a handler
outside `h` is W0313. It does not look at the clause. It is sticky on locals.

| Twin | Run | old | main | Note |
| --- | --- | --- | --- | --- |
| `k01_print_ok` (closure prints) | clean | 0 | in scope, 0 | not touched |
| `k03_row_ok` (`Note` through the row) | clean | 0 | in scope, 0 | not touched |
| `k11`, `k12`, `k35` (the `Note` closure does not reach the clause) | clean | 0 | in scope, 0 | not touched |
| `k05_never_runs_ok`, `k41_two_params_ok`, `k32_holds_only_ok`, `k80_rewritten_param_ok`, `k20*`, `k24`, `k62` | clean | W0313 | in scope, 0 | the IR is more exact than old; no pending note, so not touched |
| `k04_two_note` (a second `Note` handler outside `Run` serves the perform) | clean ("outer 2") | W0313 | fallback F17 (fb-reject) | rescue; old rejects |
| `k90_rec_rescue`, `k91_callee_rescue` (rescue by an outer activation, by a handler of the caller) | clean | W0313 | fallback F17 (fb-reject) | rescue; old rejects |
| `k07_cond_false_ok`, `k81_cond_closure_ok` (run-time values) | clean | W0313 | fallback F17 (fb-reject) | |
| `k23_vec_ok` (a `Vec` with the `Note` closure and a print closure) | clean | W0313 | fallback F17 (fb-reject) | |
| `k02_note_outside_ok`, `k02b`, `k02f`, `k36`, `t/m1`, `t/m3`, `t/m4` (`Note` or any local handler OUTSIDE `Run`, with the maker) | clean | 0 | fallback, `with the copies: group A: a perform whose rest of the handled body the facts do not find` | ANOTHER cause, see section 9 |
| `k50_a12_outermost` (a12 with a third handler of `GN` outside) | clean ("outermost 1") | 0 | fallback F17 (nofault) | rescue + the old miss of a12 |
| `k51_a12_vec_ok` (a12 with a `Vec`) | clean | 0 | fallback F17 (nofault) | |
| `k60_weak_upvar_ok`, `k61_weak_arg_ok` (stale value from the weak update R-A5-MULTI) | clean | 0 | fallback F17 (nofault) | |

Result. For the form of row 25 (a closure that the handled body of `h` makes, given as an
argument of an operation of a handler outside `h`), the old pipeline rejects each clean
twin that has the F17 note on main (k04, k07, k23, k81, k90, k91). So the rejection is a
language rule that exists (W0313 "the body gives it to code that can keep it"), and no
full-facts work is necessary for row 25. The clean programs with F17 that the old
pipeline accepts (k50, k51, k60, k61, b09) reach the note through a channel that old does
not follow (the result of a perform, a12) or through a stale value. The design keeps each
of them in the fallback (section 4).

Precedent on main for the before-resume twins: `k04b_two_note_before` (both reject, runs
clean), `k50b_a12_outermost_before` (old 0, IR W0313 in scope, runs clean: FP-IR on main
today), `a12b_before_bad` (old 0, IR W0313, faults: oldmiss).

## 3. The design: rule D3 "kept across the resume"

W0313 (`Escape::Given`, the text of the old pipeline, the span of the `handle` of `h`) for
a run node that today only notes a pending escape, when all conditions hold. No new code,
no new relation, no IR change. It is the after-resume form of the rule that main applies
before the resume.

Conditions (each one is a named refusal when it fails: the node keeps the pending note
of main, so the program keeps its fallback):

- K0 (the place). The branch `caps.is_empty()` of `transfer::check_cap_apps`, with
  `h = clause::capture_handler(p, c, k)` for the closure `c = a.closure` and its capture
  `k` (`CapIface::Cap(k)` in `a.summary.performs`). Only from `transfer::call_value` (the
  node is a call of a function value). The three other callers of `note_multi_apps` give
  no value, so they keep the pending note.
- K1, R-KEPT-SOLE (a must). Each function value of the callee operand of the node is a
  `FnVal::Closure`, and each one has an app at this node that passes K0, K3, K4 and K5 for
  its handler. One value (`{c}`) is the common case; two closures of `Note` pass too. A
  `Param`, `Unknown`, `Item`, `Made`, `Capture` value, or a closure with no such app (a
  print closure) fails K1. K1 must hold at EACH visit of the node in the run of the
  analysis (it is not monotone): `Handlers::kept: BTreeMap<(BodyId, BlockId, HandlerId), bool>`
  is the AND over the visits. Sets of function values only grow, so the last visit has the
  final set.
- K2 (dead). `a.sigma.captures[k]` is empty at the visit (this branch). If a later visit
  has a live capability, the live branch of main gives `Escape::Given` through
  `clause_outside`, which K3 also asks for. So both branches agree.
- K3 (outside). `clause_outside(p, body, h)`: the node is in a clause whose `handle` is
  outside the handled body of `h` (also the clause of `h` itself: a12).
- K4, R-KEPT-LIVE (the witness). `(C, c, k)` is in `Handlers::kept_caps`, with
  `C = clause::enclosing_clause(p, body)`. `clause::post_seeds` fills it before
  `resume_with`: for each resume point `(cb, rb, sr)`, for each local of a body inside the
  clause that holds `FnVal::Closure(c)` in `sr` (also in a field: `Tree::flat().fns`), for
  each `Cap` capture `k` of `c` with `!apply::live_cap(cx, sr, c, k).is_empty()`. So the
  capability was live at a resume point of this clause, in a value of the frame of the
  clause, and is dead after it: it ended in the rest of the handled body.
- K5, R-KEPT-RESCUE (no other handler can serve the perform). (a) The effect of `h` is a
  user effect (no root handler of the runtime). (b) No other handler of that effect is in
  the program (`Program::handlers`, with the copies) but the handlers whose handled body
  is inside the handled body of `h`. (c) The function of `h` cannot run again while a run
  of it is live (the test of R-REC, `instantiate.rs` 4212), and the site of `h` is not in
  a closure body. (d) The program is a binary (`binary_main`). Then the perform through
  the dead capability finds no handler: the run faults if it happens.
- K6 (inert). The analysis still calls `note_pending_escape(h, false)`, as main. The
  kept handlers of a body leave the run as the Z1 errors do (a thread-local sink that
  `callgraph::infer` takes after each `emit_parts`, last round wins:
  `Inference::kept`; and after `emit_body`). `factgen::emit_each` changes only its last
  step: a pending escape `(h, false)` that no W0313 reports, with `h` kept, and with no
  error in the diagnostics of the view, gets the diagnostic
  `checks::cap_escapes(p, tys, &[(h, Escape::Given)])`, and counts as reported. Else
  `note_pending(F17)`, as main.

Why K6. (1) A program in scope on main has no unreported pending escape, or it has
another error (the pending rule). In both cases the output is that of main, byte for
byte. So the rule changes only a program that goes to the old pipeline today. This is the
rule of Z1 fix 2. (2) The view with the copies has no pending note then, so
`factgen::run` keeps it (`built = inst.built`), as for q01b. (3) `factgen::components`
still refuses a program with a pending escape, so the fact oracle checks nothing for
these programs (they are rejected programs).

The diagnostic is a normal diagnostic of the `ir` pipeline (`IrFacts::diags`), final with
no net, as the W0313 of q01b. The Z1 channel (`clause::note_error`) cannot close row 25
as it is: `factgen::run` drops the view with the copies and its Z1 sink when a pending
note stays.

## 4. Soundness and precision

Claim. If the rule fires, then at the fixpoint the node runs only closures that perform
through a capture of a capability of a local handler `h` (K1), no capability root of `h`
is live in any state of the node (K2, a may-set that is empty), and no other handler of
the effect can be on the stack (K5). So each run of the node that reaches the perform
faults ("no handler for .. on this task"). The rule rejects only a program that faults,
or that is clean only because of run-time values (the node does not run, or the closure
does not reach its perform). K3 and K4 are not necessary for the claim. They keep the
rule in the one context that is understood: code of a clause after its own `resume`,
where the state at the resume point had the capability live.

No new false positive against main: the rule acts only where main notes a pending escape
that nothing reports and where the view has no error (K6), so only programs in the
fallback change. A program in the fallback that is clean and that the old pipeline accepts
would need a firing rule: by the claim it is clean only by run-time values (the ship rule
calls that rejection correct; the before-resume twin on main is the same).

No hole: a rejection is sound. Each refusal keeps the pending note of main, so the old
pipeline checks the program as today.

## 5. Adversarial variants

| Variant | Probe (draft) | main | Q01 | Why |
| --- | --- | --- | --- | --- |
| the row | `b01_row_bad` | held (FB, old W0313) | rejected in scope, W0313 | K0-K5 |
| direct perform | `b02_direct_after_bad` | held | rejected | |
| clause copies the parameter: `let g = f; resume(()); g()` | `b06_clause_local_bad` | held | rejected | K4 reads each local of the clause |
| loop, one closure id | `b08_loop_bad` | held | rejected | |
| two `Note` closures at the parameter | `b07_two_values_bad` | held | rejected (K1: each value is kept) | |
| `multi`: `resume; resume; f()` and `resume; f(); resume` | `b04_multi_bad`, `b05_multi_between_bad` | held | rejected (expected; K4 from the first resume point) | each copy of the rest ends its `Note` |
| closure in a field of the argument | `b09_field_bad` | held | rejected (expected; `flat().fns`) | |
| resume in a scope body of the clause (Z5) | `b15_scope_resume_bad` | held | rejected if `post_seeds` gets the point with the clause through `scope_chain_clause`; else refusal | |
| resume in a handled body inside the clause (Z4 Part B) | `b16_handle_resume_bad` | held (other reason: KONT) | fallback stays | other pending reason |
| the clause gives `f` to a function that runs it | `b17_callee_runs_bad` | held | refusal (K0: not `call_value`); held | fail-closed |
| the clause spawns `f` after `resume` | `b11_spawn_after_bad` | in scope, W0314 | same | not touched |
| `with_timeout`, `sim.run` around the `resume` | `b13`, `b14` | in scope, W0313 | same | live branch of main |
| no `resume` (abort) | `b03_no_resume_bad` | in scope, W0313 | same | |
| an abort leaves the rest (the `resume` does not return) | - | - | no fact | the code after the `resume` does not run |
| closure of a clause through `resume`, kept by the clause of `h` | `r0z8/a12_outer_keep_bad` | fb-miss (old 0, faults) | rejected (expected): `fixed`, the entry `R0z8-OUTER-KEEP` goes | K5 holds: the inner handler is inside `h` |
| `g` runs `f1` | `r0z8/c15_after_resume_bad` | held | rejected (expected: the perform is in the summary of `g`, Z8 part c) | to check in the build |
| rescue by a handler outside | `k04`, `k50`, `k91` | fb-reject, nofault, fb-reject | refusal K5(b): as main | |
| rescue by recursion | `k90_rec_rescue` | fb-reject | refusal K5(c): as main | |
| library mode | (to write) | - | refusal K5(d) | |
| a `Vec` or a join with a clean closure | `k23`, `k51` | fb-reject, nofault | refusal K1: as main | |
| stale value of the weak update (R-A5-MULTI) | `k60`, `k61`, `r0z8/b09_nested_ok` | nofault (FB) | refusal: K1 (two values), K3 for b09: as main | |
| a reference or an `rc` handle to the value, run through it | (to write) | - | rejected only if the value set is closures of `h` only; a must, so true | |
| alias through a field of a struct of the clause | `b09` | held | rejected | |
| the clause writes the parameter before the run | `k80_rewritten_param_ok` | in scope, 0 | same | no app of the closure |
| run-time values (`if off() { f() }`, a perform under `if`) | `k07`, `k81` | fb-reject | rejected in scope (old rejects too) | ship rule: correct |
| code of a caller runs the value again | `x01`, `x02` (the handler of `Run` is in the caller) | x01 in scope W0314; x02 held (C2, no copy) | same | the value is not a `Closure` of the component: K1 |
| `sim.clock.advance`, tasks of a scope | - | - | not touched | no change of facts |
| dead closure (R-DEAD) | `r0z8/c25_dead_closure_ok` | FB | as main | other note site (`handlers.rs`, flag `task`) |

## 6. Changes by part

- IR, verifier, interpreter (both engines), fact oracle, templates, facts: no change.
- Analysis: `analysis/clause.rs` (`Handlers::kept_caps`, `Handlers::kept`; `post_seeds`
  fills `kept_caps`; a thread-local sink `note_kept`/`take_kept` beside `PENDING`),
  `analysis/transfer.rs` (`call_value` gives the function values of the callee operand to
  `note_multi_apps` -> `check_cap_apps`; the branch `caps.is_empty()` sets
  `hx.kept[(body, block, h)]`; a helper `rescue_free(cx, h)` for K5),
  `analysis/apply.rs` (`live_cap` becomes `pub(crate)`), `analysis/callgraph.rs`
  (`Inference::kept`, as `Inference::z1`).
- Fact generator: `factgen/mod.rs` (the function that makes the diagnostics of a body, near
  line 1296, gives the kept handlers of the final `hx` to the sink; `emit_each`: the last
  step, K6). `factgen/checks.rs`: `cap_escapes` as it is.
- Checker (`weft-check/src/driver.rs`): no change.
- Docs: `docs/ir.md` 6.9 (W0313 row, "As built (plan stage R0z Q01)"), `docs/plan/core-ir.md`
  ("Q01 as built", the R0z row), `docs/plan/r0z-census.md` (row 25), `docs/plan/handoff.md`.
- Tests: probes `tests/gate/probes/fixes/r0zq01/`; `crates/weft-check/tests/analysis_units`
  module `r0zq01::`; a test that programs in scope on main keep their diagnostics (as
  `ir_z1_inert.rs`); a corpus program (ADR 0002 step 7; next free number in
  `tests/programs`) with `//~ W0313` and a clean case; the gate files (manifest, baseline,
  oracle caches for the new probes), `tests/gate/ledger.toml` (`R0z8-OUTER-KEEP` goes if
  a12 closes; a `changed` entry if the IR adds codes to q01 or c15).

## 7. Probes to write first (`tests/gate/probes/fixes/r0zq01/`)

Bad (rejected in scope): `q01_direct_bad` (b02), `q02_clause_local_bad` (b06),
`q03_loop_bad` (b08), `q04_two_closures_bad` (b07), `q05_multi_bad` (b04),
`q06_multi_between_bad` (b05), `q07_field_bad` (b09), `q08_own_clause_bad` (the form of
a12 written direct), `q09_scope_resume_bad` (b15).
Bad, refusal (fallback as main): `q10_callee_runs_bad` (b17), `q11_handle_resume_bad` (b16).
Clean, in scope as main: `q01_direct_ok` (print closure), `q12_never_runs_ok` (k05),
`q13_two_params_ok` (k41), `q14_rewritten_ok` (k80), `q15_note_outside_direct_ok` (k02d).
Clean, refusal (fallback as main, no error): `q16_rescue_outer_ok` (k50, K5b),
`q17_rescue_rec_ok` (k90 with the a12 channel, K5c), `q18_vec_ok` (k51, K1),
`q19_weak_upvar_ok` (k60), `q20_weak_arg_ok` (k61), `q21_lib_ok` (K5d).
Each bad twin faults with "no handler for ..". The row itself and c15, a12 stay where
they are.

## 8. Options and decisions

- Default: K1 to K6 as above. No decision of the user is necessary: each firing is a
  program that faults if the node runs, and no program in scope changes.
- Option "no K5" (a decision of the user). Without K5 the rule is the plain language
  rule, as the old pipeline applies it to the direct form (k04, k90, k91: old W0313, clean
  runs) and as main applies it before the `resume` (k04b, k50b). Then k04, k90, k91 leave
  the fallback as FP-IR (old rejects them too), and k50 goes from nofault to FP-IR (old
  accepts it: a rejection of a clean program that the old pipeline accepts). At R3 these
  rescue programs need a decision anyway.
- Fallback option "net" (if a review finds a false positive that K1 to K5 do not cover):
  give the diagnostic to the Z1 channel (`clause::note_error`) and carry the Z1 sink of
  the view with the copies into `rule_g` in `factgen::run`. Then the old pipeline must
  reject too (`z1_rejects`); a12 stays open.

## 9. Found on the way (not row 25)

- A clean fallback that the census does not have: a closure of a maker
  (`fn mk() -> fn(fn()) / Run { |g| run(g) }`) that runs in the handled body of `Run`,
  when the `handle Run` is inside the handled body of ANY other local handler of the same
  function: `with the copies of the callees: pending: group A: a perform whose rest of the
  handled body the facts do not find (stage F17)`. Minimal: `t/m4.wf` (an unrelated
  effect `Other` outside, a print closure, the clause runs `f` before its `resume`).
  `t/m2.wf` (no outer handler) and `t/m5.wf` (the outer handler in the caller) are in
  scope. The old pipeline accepts each one; none faults. So the clean twin of row 25 with
  `Note` outside `Run` (`p/k02_note_outside_ok`) keeps the fallback for this other cause.
  It is a precision gap (class of issue #79), not a part of this stage.
- An unused maker keeps a program out of scope: `mk` alone stops with `OP_KEPT`, and with
  no call there is "no copy" (the first draft of `b02`).
- The interpreter looks a handler up by the effect on the stack of the task. A perform
  through a dead capability can find another handler of the effect (k04 "outer 2", k50
  "outermost 1", k90 "1 2"). The IR facts name the handler of the capture
  (`capture_handler`, Z8 part a). So such a program can never get full facts as it is: it
  must be rejected (W0313) or stay out of scope.

## 10. Risks, size

Size S-M (about 200 lines of code, about 22 probes, one corpus program, the docs).
- K1 can fail on the row itself if the view with the copies joins another value into the
  parameter of the clause (a weak run of the closure body of the maker). q01b shows the
  closure at the node, but not that it is the only value. If it fails: K1 can count only
  the values that have an app at the node. To check first in the build.
- c15 and a12: the app that performs must be the app of the value of the callee operand
  (K1). Not checked (no build in this phase). If one fails it stays as on main.
- `Handlers` must be new for each run of the analysis of a component, and the sink must
  be last-round-wins, else a `true` of an early round stays (K1 is not monotone).
- The dedup of two W0313 at one span from two components is not needed with K6.
