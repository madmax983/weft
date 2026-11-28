C16 as built (the copies of the closure runs: a static copy of a closure run in the weak
form, and the closures that no code runs; `docs/ir.md` 6.1, "As built (plan stage R0z
C16)", V24; the design: `weft-work/c16/design.md`, its reviews
`weft-work/c16/design-review.json` and the decisions `weft-work/decisions/c16.md`; the
work files: `weft-work/c16/`, binaries `c16/bin/weft-c16`, `weft-gate-c16`; main is
565a57e, `main/bin/weft-main`; the probes: `tests/gate/probes/fixes/r0zc16/`):

- The reason on main. Rows 102 and 103 (`c16_c2_nested_bad`, `c16_c2_nested_ok`) have two
  pending reasons with the copies of the callees, not one. (1) `VALUE_TASKS`: the body of
  the closure of `mk_cap` that the copy leaves runs `k`, and `k` performs `run(h)` through
  the row in the weak form, so the run needs a task slot for a capture that is a value of
  the interface (R-VIFACE). (2) `REST_NOT_FOUND`: the copy region of `c` in the handled
  body of H2 makes a copy `k'` of `k` whose only run is a static copy; its body stays, and
  `handlers::Region::starts` finds a run of the clause of H there that is not a node of the
  handled body. The census text (R-VCODE) named only (1).
- The model (no new language rule, no new W code, no spec relation). Part M1: in the mode
  of the closure runs (`instantiate_weak_runs`) a run of a closure whose code performs
  through the row with a function value or a reference that no local handler serves gets
  the static copy of R0k-a2 (`Inst::weak_run`, only after the captures gave no region; not
  in the kont mode, not for an arm, not for a `once` closure). The perform is then a node of
  the body of the run, with the facts of the flat form. Part M2: a closure whose origin got
  a static copy, with one make into a whole local and only the uses of `sole_runs`, is in
  `Program::unrun` (V24); its body never runs (`Program::never_runs`), and `Region::starts`
  skips it. The test reads the uses of the final program (change 2 of review 1, M2 of the
  decisions): in `b01_two_handlers_local` the region copies a body that has the static copy
  in it, and a record of copy events misses that closure. The M1 copies are not in
  `Inst::copied` (`weak_ok`, `weak_values_stay` do not change).
- The view (D1: the third view, not always on). `factgen::weak_inst` is the one choice for
  `factgen::run`, `components_built` and `reasons`; it applies only when the first facts stop
  with a reason of the copies of the callees and the facts with those copies are not full.
  `run` keeps full facts of the view in `Pending::weak` beside the result of rule G
  (`weak_or_rule_g`). The check (`weft-check` `driver::check_pending`) takes the view only
  where the program goes to the old pipeline (so a program that rule G rejects in scope on
  main keeps that result: the guard of the red-team review), and only if the check of the
  view finds no error or the old pipeline rejects the program too (R-WERR, the blocker of
  review 1; `check --reasons` adds a line "R-WERR: ..."). The fact oracle runs the program
  of the view (`components_built`); `run --engine=ir` with no fact oracle runs the plain IR.
- Refusals (the program keeps the fallback of main): R-WREGION (D2: the run is not in the
  body of the maker, a `once` closure, a capture through the environment local:
  `r02`, `r03`, `r12`, `r15`), R-WVALUE (two values of the local, a helper runs the value, a
  capture of the value by another closure: `r01`, `r04`, `r16`), R-WLIVE (a closure with
  another use of its local is not `unrun`: the net behind R-WVALUE; the static copy refuses
  each such form first, so the unit test of `unrun_closures` breaks the use by hand), R-WERR
  (`w01`, `w02`). Forms that keep a pending construct with the view: a `once` value of the
  site (`l02`, `l03`, `r05`), three levels (`r07`: `NESTED_TASK_RUN` and an escape), a
  given closure that reads or writes a local (`r09`, `r10`, `r13`, `r14`, `w03`), a live
  maker (`r11`), a spawn (`r06`).
- The fact oracle. The IR engine has a trap at the entry of each body that never runs
  (`Op::NeverRuns`, for `unrun` and for the `sole` regions of R0k-b1'); with the fact oracle
  it fails ("fact oracle (copy): the body of a closure that never runs ran"), else it does
  nothing. The mutation `RunOptions::closures_never_run` makes the trap fail
  (`fact_oracle.rs`). The trap fired on no program of tier 1 (TODO fact oracle numbers).
  The interpreter change is a new op only, away from the functions of I94.
