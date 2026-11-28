# Open holes and false positives on main (565a57e): verification, roots, plan

Written by the coordinator from the verifier's report (the verifier could not write files).
Programs: /home/user/weft-work/holes/f*.wf; raw outputs: holes/out/ (ev1.tsv, ev2.tsv, ev-orig.tsv,
reasons.tsv, orc.tsv both engines x (1,1),(2,4),(3,2), fo.txt, issues/*.md).
All 49 claims confirmed in substance; every fault shows in all 6 runs. None failed to reproduce.

## Table (old | ir | ev verdict)
| id | class | root | stage | program |
|---|---|---|---|---|
| 1a | HOLE in scope (race) | R1 | P101-P1 | f01a_lit_task_arg_writes.wf (0\|0\|HOLE) |
| 1b | HOLE in scope, both accept (dangling) | RC-HELD | none | f01b_rc_ref_across_param_run.wf (0\|0\|HOLE) |
| 1b' | A3 false failure (clean) | RC-HELD | none | f01b_ok_fails_a3.wf |
| 2a | HOLE, both accept (moved) | ONCE-b | none | f02a_once_run_and_returned.wf |
| 2b | fb-miss | ONCE-c | none | f02b_simrun_spawn_then_run.wf |
| 2c, 5b | lost W0312 | R4 | none | f02c_n01_direct.wf, f05b_callee_ref_across_task_of_arg.wf |
| 2d, 5a | lost W0405 | RC-RACE | none | f02d_u13_direct.wf, f05a_callee_spawns_arg_rc_handle.wf |
| 3 | lost W0204 (old W0204,W0301) | ESCAPE | none | f03_scope_cap_leaves_fn.wf |
| 4a | HOLE of both (e1b, e1c) | R1 | P101-P1 | f04a_closure_param_run_ref_across.wf |
| 4b | lost (fo12) | R1 via | P101-P1 | f04b_fo12.wf |
| 4c | fb-miss (c02) | R1 | P101-P1 + P3 | f04c_closure_param_run_in_task.wf |
| 4d-4f | lost W0312/W0405 | R3 (#78 item 2) | P101-P5 (no design) | f04d, f04e, f04f |
| 4g | lost W0312 (old1) | R2 slot order | P101-P4 | f14_slot_order_old1.wf |
| 4h | HOLE of both (made_bad) | R1m | none | f15_made_code_ref_across_param_run.wf |
| 5c | lost W0312,W0405,W0403 | R1 + ref param | P101-P1 if it seeds ref params | f05c_closure_ref_param_spawns_arg.wf |
| 6a | lost W0502 (u_b6, u_c5, u_c6) | ONCE-a | none | f06a_code_runs_again_through_given_closure.wf |
| 6b | A3 false failure (u_c1) | R1b | P101-P2 | f06b_kept_reader_ok_fails_a3.wf |
| 7a | FP-IR W0312 (c08_ok) | FNARG | none | f07_false_w0312_callee_stores_made_closure.wf |
| 8a | fb-miss (c1_spawn_nested) | WVIEW | none (C16 R-WERR keeps it out) | f08a_clause_spawns_given_value_nested.wf |
| 8b | clean fallback (x4b-x4e) | NOCOPY | none | f08b_no_copy_clean_fallback.wf |
| 9a | B6 lint fires on accepted program | PROJ | none | f09a_b6_lint_on_accepted.wf |
| 9b | FP-IR W0301 (q2, q3, cj_late) | PROJ | none | f09b_false_w0301_two_regions_one_clause.wf |
| 10a | clean fallback (m4) | F17-OUTER | none | f10a_m4_clean_fallback.wf |
| 10b-10e | false W0313 / A5 fails / clean fallback | DEADCAP | none | f10b, f10c, f18, q01/p/k04*, k90 |
| 11a | HOLE of both (a4_nr_bad); A4 fails on clean twin | CLAUSE-REFARG (#60) | none | f16_clause_keeps_ref_arg_after_resume.wf |
| 11c | cause B of #97 + struct field | cause B | O97B | o97/p/nr2_bad.wf; o97/review/b4_struct.wf |
| 12a | form D, both engines, against ADR 0005 | FORMD | none | f13_form_d_kept_cell_shared_by_copies.wf |
| 12b, 12c | W0705 not through field/tuple/enum; A5 false failure | W0705 | none | f17_w0705_not_through_field.wf, f17b_stated_row_field_a5.wf |
| x1 | A5 false failure | #95 | O95 | f11 |
| x2 | A3 false failure (mirror) | #96 | O96 | f12 |
| x3 | engine difference | #94 | I94 | i94/review/k5_direct_twin.wf |
| 7b, 11b | old miss only; ir right | - | no gap | |

Differences from claims: R-ESCAPE gives old W0204+W0301; x3b keeps C2 at mk_cap (not "no copy");
q2/q3/cj_late are not in #79; f10b is rejected by both (W0313); h2_post_bad is no gap; k9 has an
old W0301; c1_spawn_nested: AST "moved", IR "dangling"; k5_direct_twin prints 1 1 / 1 2 (#94).

## Roots
- R1 (#101): parameter of an instantiated closure body has no seed. 1a, 4a, 4b, 4c, 5c (needs ref-param seed).
- R1b: S-worst case of R1 (6b). R1m: a closure that a callee made (4h). R2: slot order by parameter (4g).
- R3 (#78 item 2): task_hows misses a callee closure's task; Run::during misses a plain run beside a joined task.
- R4: W0312 has no call_mut for writes of a slot task while a ref from a parameter is live (2c, 5b).
- RC-HELD: summary does not say the body holds a ref into an rc group across a value run (1b, 1b').
- RC-RACE: a place behind an Rc handle is not the type place of the group in during/W0405 (2d, 5a).
- ESCAPE: a closure capturing a scope capability can leave the function; no W0204 (3).
- ONCE: (a) sig::join_via sets via_only false and O2 drops many (6a); (b) a run through a returned
  value is not counted (2a); (c) nested task run not counted / refused (2b).
- PROJ: handlers.rs project/copy_part copies each clause use to every node (9a, 9b).
- FNARG: one argument with two roots fn_arg(0) and param(0) (7a).
- WVIEW: C16's third view gives W0405 to the nested form; R-WERR refuses because the same view rejects clean e7, p4 (8a).
- NOCOPY: finish_inst returns None with 0 copies, weak form never tried (8b).
- F17-OUTER: rest-of-handled-body search fails when handle Run is inside another local handler (10a).
- DEADCAP: interpreter finds a handler by effect; facts and W0313 use the captured handler (10b-10e).
- CLAUSE-REFARG: a clause keeps a reference argument from callee-run code across resume (11a).
- FORMD: copy_frames does not copy a kept cell of an ended frame (12a).
- W0705: arg_effect_outside not applied to fields, tuples, enums, Vec elements; facts trust value_row (12b, 12c).

## Plan per uncovered root (FP risk = clean programs main accepts that the fix could reject)
- HELD (R4, R1m, RC-HELD): summary part held_across; call_mut only for writes overlapping a held place. M-L.
  FP low for R4, R1m; for rc the group is by type (rc3 gets W0312; rc1/rc2 already W0301): USER DECISION.
  After P1, before P3.
- RCTYPE (RC-RACE): place behind Rc<T> maps to roots::group(T). S-M. Same by-type risk. With HELD.
- ESCAPE: capture of a scope capability is a loan of the scope; W0204/W0301; then R-ESCAPE goes. S-M. FP low. Early.
- ONCE: keep direct and via counts apart; a run through a returned value counts; nested task runs count. M.
  Exclusive branches get W0502 (as direct forms already do in both pipelines): USER DECISION. After P2.
- PROJ: per-node projection of clause rows; Z3b M4 becomes a special case; B6 lint in the gate. M-L. FP none. After Z3b.
- FNARG: give b.. the root param(0). S. After Z6C.
- WVIEW: USER DECISION to accept the third view's W0405 on nested forms (flat twin already W0405); drop R-WERR. S after C16.
- NOCOPY: try the weak form with 0 copies. S-M. FP medium (measure first). After C16.
- F17-OUTER: fix the rest-of-handled-body search. S-M. After Q01.
- DEADCAP: USER DECISION + ADR. Option 1 (recommended): perform through a dead capability is a run-time
  fault (then W0313 is true; Q01 takes "no K5"). Option 2: facts follow live outer handlers (M-L).
- CLAUSE-REFARG: releases_at at the clause's resume for the target of a ref param from callee-run code. M. After O97/O97B.
- FORMD: USER DECISION: copy such cells (M) / reject such a value across multi (new rule) / document as semantics.
- W0705: USER DECISION: apply arg_effect_outside to aggregates (rejects t_row2, co3, co4, co6 that both
  accept) or facts do not trust value_row of a value from a field. S-M. Before Z4C-a.
- R3: design P5. M-L. After P4.
Order: P1, HELD+RCTYPE; ESCAPE early; P2, ONCE; P3, P4, R3; FNARG; PROJ after Z3b; WVIEW, NOCOPY after
C16; F17-OUTER, DEADCAP after Q01; CLAUSE-REFARG after O97/O97B; FORMD after I94; W0705 before Z4C-a.

## Comment and issue texts
The verifier's ready-to-post texts (6.1 #101, 6.2 #78, 6.3 #49, 6.4 #60, 6.5 #79, 6.6 #95, new issues
6.7 slot order, 6.8 per-node projection, 6.9 form D, 6.10 W0705, 6.11 dead capability) are kept in the
coordinator's conversation; post them after the user decisions, with the plan lines updated.
The source data for each is in holes/out/issues/ and the f*.wf programs.

## LENDS scout (2026-11-28), in scope on main, old pipeline also accepts
- lends/x/t3.wf (probes/h02): data race; oracle shows it on 3 seeds; main 0 errors. Closed by LENDS C2.
- lends/x/u3.wf (probes/h03): read of a freed cell: f(|| v), f writes through the result. Closed by LENDS C2.
- FPs in scope on main: lends/probes/k09, k10, k13 (mechanism M). Closed by LENDS C1.
- FPs: c10/review/g/k01 (old clean), k03, k04 (old also fails): code of a caller gives a value that reads its data. Need own precision stage (name: CALLERREAD).
- rt07 (lends/review/rt07_alias_param_code_bad.wf): main in scope accepts, old W0312, faults: caller-side W0312 misses changes its own value makes through a place the callee gives it. Stage ALIASRUN. Also rt04, rt06 (held, depth 0, both accept), m3, m5, rt09h.
- generic: gr1 (&T held), ex1 (generic extern), gret (result T held across run; old rejects), g10: stage GENERIC. v2_tp1g_ok FP of main: GENERIC.
- C2P: rt12 (give-back of a frame place), rt10n (forwarded value).
