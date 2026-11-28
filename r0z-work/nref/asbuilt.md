NREF as built (the narrow R-NREF of the locals for a value that the run node knows; `docs/ir.md`
6.4; the design `weft-work/nref/design.md` and its reviews `nref/design-review.json`; the
decisions `weft-work/decisions/nref.md`; the work files: `weft-work/nref/` outside the
repository, binaries `nref/bin/weft-nref`, `weft-gate-nref`; main is 565a57e,
`main/bin/weft-main`, `weft-gate-main`; the probes: `tests/gate/probes/fixes/r0znref/`):

- The reason on main. Rows 28 (`p25005`), 29 (`p148`) and 31 (`gen3_18180`) of tier 2 had
  one reason each, `NESTED_TASK_RUN`, from R-NREF of the locals (`transfer::plain_bodies`).
  The smallest trigger is the reference temporary of a `ByRef` capture (`let r2 = || v1[0]`:
  `_3 = &_1`), so on main each nested slot of a known value was a program whose closures
  capture only plain data by `Kept` captures.
- The rule (`transfer::known_refs`, `transfer::known_refs_apps`). For a value that the node
  knows (`FnVal::Closure`, `Made`, `Item`), from a capture of g, a local of B (and of a body
  inside B) can hold a reference or an `rc` handle. The locals of the callee keep the rule
  of main ((L-F): `plain_bodies(callee)` and empty `Nest::during_*`), and so do a parameter
  of B and a value of the callee. Seven refusals (each keeps `NESTED_TASK_RUN`):
  - R-NKARG: the terminator of the node is not a call, or an operand or the destination is
    not `ref_free`.
  - R-NKMOVE: the capture of g that holds the value is `ByMove`.
  - R-NKUSE (review 1, the blocker): another capture of g has a source local that can hold
    a reference, an `rc` handle or a function value (`data_only`). The code of g is at
    `Ret`, after the late slot nodes (not at `Main` as in the capture form), so a loan that
    g uses only before its task is used after the changes of the task. With R-NKUSE off,
    `n04_g_uses_before_ok`, `n05_timeout_use_before_ok` and the review probes `n_fp1`,
    `n_fp4` get a false W0301.
  - R-NKVAL (review 1, the narrow default): a capture of the value has a source local that
    can hold such a value. So the footprint of the task is in cells of locals of B, and no
    `rc` place and no loan of B is in the task: the task cover with an `rc` place and the
    summary of B for an `rc` object of the caller are not reached.
  - R-NKINNER (review 2, the blocker): a call in g, in the value or in a body inside them
    that can run a function value of its arguments as a task (an item callee with a task
    entry in the part `runs` of its summary, or no summary; a value callee with a
    function-value operand, `frames::value_task_args`) gets an operand or a destination
    that is not `ref_free`, or its item callee has locals that are not plain. Each such
    call is checked, not only the call that runs the value. With R-NKINNER off,
    `n09_inner_ref_param_*_bad`, `n10_inner_value_call_bad`, `n17_inner_ref_local_bad`
    and the review probes `x2_*`, `x3_*` have full facts and no error (held to HOLE).
  - R-NKIFACE and R-NKSTORE (in `nested_slots`): an app of the node is a value of the
    interface of B (`Applied::run`; `cap_reach` is empty at depth 1), or gives a captured
    local a whole new value that can hold a reference or a function value
    (`Applied::rebinds`, issue #104). They are guards behind R-NKUSE: with R-NKUSE off,
    R-NKSTORE refuses `n01_store_capture_bad`. No flag goes from `nested_how` to
    `nested_slots`: a body with plain locals has the rules of main only.
- The soundness argument, corrected after the reviews. (i) The closure body of g in the
  component has the spawn of the value with its footprint, so it checks each order of the
  code of g against the task (the bad probes `a02`, `a03`, `a07`, `n_t23`, `n_t50` to
  `n_t57` of the review: the error is in the closure literal). It does not check a callee
  of g that runs the value as a task and gets a reference or an `rc` handle (#78): that is
  R-NKINNER. (ii) The slot start has the changes of the task, so a reference of B that
  lives across the node sees them (W0301: `a01`, `a04`, `a05`, `a08`, `a09`, `a12`, `a13`).
  (iii) The view of B gives no order "g before the task"; R-NKUSE keeps the loans of g out.
  (iv) The task touches only cells of locals of B (R-NKVAL), so nothing of a caller of B
  is in it; `a12` runs B in two tasks of `main`. The nested slot is NOT the capture slot
  with a callee between: the order differs, and the capture slots have the holes of #78
  open in scope.
- Rows. Row 31 has full facts and no error (clean, as the old pipeline). Row 28 has full
  facts and no error; the old W0405 is the false positive of the tuple join (O3-9): a
  `lost-clean` entry that waits for the signature of the reviewer of the build. Row 29
  STAYS: not R-NREF, but R-AGAIN. The summary of g has two runs: the task of `r3`, and a
  plain run of the capture `two2` (the closure in `hhh4` that `call_h(&hhh4)` runs reaches
  its place through that capture of g). Two runs of two keys can run in each order, so the
  run is `many`. The design's plain twin (`p/t29.wf`) has `apply(k)` in place of
  `call_h(&hhh4)`, so it did not show this refusal. The probes `n16_struct_fn_call_h_*`
  keep it; no entry for row 29.
- Probes (`fixes/r0znref`, 57 files): `a01` to `a13` (in scope, bad and clean twins),
  `n01` to `n19` (refusals; the head comment names the refusal that fires first, checked
  with a build that prints each refusal). The corpus program `220_nested_known_refs`. The
  probes `fixes/r0z9d/n07_method_ref_*` and `n08_apply_cap_*` leave the fallback (their
  only refusal was R-NREF of the locals): `n07_bad` and `n08_bad` W0405 in scope.
- Unit tests: `analysis_units` `r0znref::` (the forms in scope, the footprint of a `ByRef`
  capture at the slot start, the refusals, R-NKINNER with a reference and an `rc` operand
  and the form of row 28). Mutation: with R-NKINNER off two tests fail, with R-NKUSE or
  R-NKVAL off one test fails. `r0z9d::` and `scope.rs` take `n07`, `n08` as in scope, and
  `n16_struct_fn_call_h_ok` as pending.
- ev.sh with main and NREF on 939 files (the probes of `fixes/r0znref` and `fixes/r0z9d`, the 91 tier-1 files with the reason `NESTED_TASK_RUN` on main, the review probes `nref/review/` (all sub-directories), the design probes `nref/k`, `nref/p`, `nref/cores`, the conversion set `nref/conv/set` (162 nested forms of the capture-form probes of `fixes/r0z9cb`, `r0z9cc`, `r0z9c`, `r0z9d`: `apply`, `with_timeout`, `sim.run`), `nref/extra` and rows 28, 29 and 31): main: 441 both-reject, 266 nofault, 86 FP-IR, 73 held, 29 HOLE, 19 fb-miss, 18 fb-reject, 7 oldmiss; NREF: the same but 271 nofault and 13 fb-reject. 60 rows change: 54 nofault rows and 5 fb-reject rows (row 28 and four copies of its form: old W0405, no fault) leave the fallback with no error, and `review/e/e01_pick_ret_closure_n` keeps W0301 in scope (both-reject; the `ir` W0312 goes). No row goes from held to HOLE, no row goes from nofault to FP-IR. The 29 HOLE rows are the same with both: the direct and capture forms of the review (`x1` to `x3`, `j`, `q`, `q2`, `i`; below).
- The fact oracle (`fo.sh`, three configurations) on the 127 files that leave the
  fallback (the rows, the probes, the review probes, the corpus program): no failure of
  the fact oracle; only the race oracle and the memory oracle fault, on bad programs. The
  task cover of a nested late slot with a `ByRef` capture holds (`a01`, `a05`, `a07`,
  `a12`, rows 28 and 31). The `rc` form is not in scope (R-NKVAL). `rc` places are grouped
  by type (the decision of the user); when the planned stage RCTYPE maps a place behind
  `Rc<T>` to the group of `T`, R-NKVAL can let a value with an `rc` capture in, with the
  task cover of the fact oracle shown on the `rc` twins (`n07_rc_value_*`) first.
- Gates: tier 1: 6536 programs (4957 same, 63 open, 429 fixed, 1 new-fp, 0 lost-fault, 166 lost-clean, 151 moved, 769 changed), 1 blocker: the `lost-clean` entry of row 28 and `a10_tuple_join_and_slot_ok` waits for `signed_by` (the reviewer of the build signs it). The first run had a second blocker, `n16_struct_fn_call_h_bad` (other codes in the pending rule: one `changed` entry), and sigdiff 5 rows with no entry (the part `pins` of `a05_timeout_item_slot_ok` and of the corpus program 220: class F19-SIG-PINS; the weak form of the refusal probe `n11`): two `sig` entries, then 0. The fact oracle of tier 1: 0 failures. Tier 2: 1 blocker, the same `lost-clean` entry (row 28, to sign); 57393 programs (39873 same, 6 open, 92 fixed, 12 new-fp, 0 lost-fault, 3491 lost-clean, 1859 moved, 12060 changed: Z4 Part B with row 28 from same to lost-clean), 54719 in scope with 9 time-outs (a loaded machine; 0 crash). The oracle cache of main (`WEFT_GATE_CACHE`, 0 new runs: no interpreter change).
- Census: tier 1 (`check --reasons`, `weft-work/nref/census/`): of the 6478 files of the census list, 352 fallbacks with main and 350 with NREF (`fixes/r0z9d/n07_method_ref_ok`, `n08_apply_cap_ok` leave); of the 58 new files (the probes of `fixes/r0znref` and the corpus program 220), 35 with main and 23 with NREF (the 12 clean probes in scope); in all 387 of 6536 with main, 373 with NREF. The census rows of tier 1 stay 12. Tier 2 (the 29 rows of the Z8 list): 6 fallbacks and 6 time-outs with main, 4 and 6 with NREF (rows 28 and 31 leave; row 29, the copy of `c10`, `fd2_v2`, `fd2_v3` stay). The full tier-2 census (all 57393 files, `weft-work/census-t2-all.txt`, `nref/census/t2-all-nref.tsv`, against `main/census/t2-all.tsv`): 3 rows differ: rows 28 and 31 leave the fallback, and `h8000` ends in the time limit with no reason (a time-out of main under load). So 4 fallbacks (row 29, `c10`, `fd2_v2`, `fd2_v3`) and 5 time-outs with NREF, 6 and 6 with main.
- No change in `weft-ir`, `weft-facts`, `weft-check`, `weft-verified`, `spec/`, the
  interpreter, the fact generator.
- Open, and made easier to reach by the stage: the holes of main in scope of #78 (a callee
  that spawns a function argument and uses an `rc` or a reference argument while the task
  runs; a local closure with a reference parameter that does it). A program with a nested
  slot of a known value and such a form in another place leaves the fallback now and
  loses the old diagnostic of that form. The false W0301 of a loan that g uses before
  its task (`n_fp2`, R-AGAIN, by the pending rule on main) and of the capture form
  (`v_t04`) stay. The list with the smallest programs: `weft-work/nref/issue-78-note.md`.
- What I am least sure of: R-NKINNER finds the calls that can run a task through the
  summary of the item callee and the type of the operands of a value callee. A local
  closure of g that captures the value and spawns it with a reference parameter is kept
  by `VALUE_TASKS` of the fact generator today (`n19`), not by R-NKINNER.

