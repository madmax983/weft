# The signature diff, tier 1, groups ABCDEF

6575 programs (54 do not load, 0 panic, 0 time out); 6133 in scope.

43653 functions: 35272 with the same signature, 8381 with a difference (0 with no ledger entry).

| part | functions |
| --- | --- |
| drops | 13 |
| fn_store_refs | 66 |
| fn_stores | 414 |
| group_stores | 59 |
| holds | 6 |
| lent | 943 |
| multi | 269 |
| muts | 211 |
| muts text | 4 |
| named | 110 |
| op_effects | 7 |
| op_fns | 73 |
| passthrough | 3301 |
| pins | 461 |
| raises | 310 |
| reach_given | 64 |
| reach_repeats | 646 |
| reaches | 2260 |
| repeats | 1187 |
| ret | 1228 |
| ret_refs | 1376 |
| stores | 274 |
| task_effects | 71 |
| task_runs | 1253 |
| tasks | 1268 |

| ledger entry | differences |
| --- | --- |
| 48 | 3 |
| 150 | 7040 |
| 151 | 10 |
| 152 | 9 |
| 153 | 4 |
| 154 | 2 |
| 155 | 1 |
| 188 | 14 |
| 190 | 4 |
| 200 | 7 |
| 201 | 7 |
| 202 | 1 |
| 203 | 1 |
| 204 | 1 |
| 205 | 4 |
| 206 | 2 |
| 207 | 25 |
| 208 | 50 |
| 209 | 1 |
| 210 | 95 |
| 211 | 4 |
| 212 | 14 |
| 258 | 2 |
| 260 | 2 |
| 261 | 2 |
| 315 | 1 |
| 316 | 3 |
| 317 | 1 |
| 318 | 4 |
| 319 | 20 |
| 320 | 3 |
| 322 | 175 |
| 323 | 1 |
| 324 | 2 |
| 325 | 3 |
| 326 | 11 |
| 388 | 3 |
| 389 | 1 |
| 390 | 2 |
| 396 | 1 |
| 403 | 1 |
| 406 | 4 |
| 408 | 2 |
| 414 | 6 |
| 415 | 6 |
| 416 | 4 |
| 418 | 30 |
| 423 | 76 |
| 425 | 3 |
| 436 | 18 |
| 466 | 34 |
| 473 | 3 |
| 491 | 54 |
| 506 | 43 |
| 512 | 6 |
| 513 | 4 |
| 519 | 3 |
| 520 | 3 |
| 521 | 3 |
| 522 | 9 |
| 525 | 65 |
| 526 | 3 |
| 527 | 8 |
| 530 | 2 |
| 536 | 11 |
| 537 | 3 |
| 538 | 4 |
| 540 | 74 |
| 541 | 4 |
| 545 | 7 |
| 546 | 5 |
| 547 | 4 |
| 554 | 3 |
| 556 | 2 |
| 565 | 6 |
| 566 | 3 |
| 567 | 6 |
| 573 | 37 |
| 579 | 36 |
| 585 | 23 |
| 593 | 5 |
| 594 | 30 |
| 598 | 6 |
| 599 | 2 |
| 604 | 26 |
| 605 | 5 |
| 607 | 6 |
| 613 | 9 |
| 614 | 4 |
| 616 | 27 |
| 620 | 9 |
| 627 | 2 |
| 628 | 6 |
| 633 | 24 |
| 634 | 4 |
| 635 | 6 |
| 637 | 6 |
| 641 | 3 |
| 649 | 33 |
| 657 | 7 |
| 660 | 2 |
| 663 | 3 |
| 664 | 2 |

## Differences

- `tests/programs/06_http.wf` `main` (task_effects; entry 491): old `mut() [Async, Blocking, Clock, Fs, Log, Net, Rand] tasks[Async, Log, Net]`, ir `mut() [Async, Blocking, Clock, Fs, Log, Net, Rand] tasks[Log, Net]`
- `tests/programs/07_scopes.wf` `timed` (task_effects; entry 212): old `mut() [Fail, Net] raises tasks[Net]`, ir `mut() [Fail, Net] raises`
- `tests/programs/102_wild_instances.wf` `bump` (lent; entry 150): old `mut(boxes..) []`, ir `mut(boxes..) []`
- `tests/programs/102_wild_instances.wf` `count` (lent; entry 150): old `mut(boxes..) []`, ir `mut(boxes..) []`
- `tests/programs/103_wild_lend.wf` `lend_param_wild` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/103_wild_lend.wf` `lend_wild` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/103_wild_lend.wf` `lend_wild_base` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/110_capture_by_value.wf` `apply` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/110_capture_by_value.wf` `made_here` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/110_capture_by_value.wf` `twice` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/111_late_capture.wf` `run` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `counter` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `elem_reader` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `field_of` (ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `held_before` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `in_field` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `in_tuple` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `in_vec` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `in_wrap` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `out` (fn_stores, fn_store_refs; entry 150): old `mut(o) []`, ir `mut(o) []`
- `tests/programs/113_returned_closures.wf` `out_elem` (fn_stores, fn_store_refs; entry 150): old `mut(o) []`, ir `mut(o) []`
- `tests/programs/113_returned_closures.wf` `out_elem_param` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `out_param` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `pass` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `reader` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `tuple_of` (ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `unknown_maker` (passthrough, reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `vec_of` (ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/113_returned_closures.wf` `wrap_of` (ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `containers_read` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `each` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `in_loop` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `keep_twice` (passthrough, stores, reaches, reach_repeats, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `nested_once` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `once` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `run` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `timed` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `twice` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `twice2` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `twice_option` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `twice_struct` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `twice_tuple` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `twice_vec` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `twice_wrap` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `two_nodes` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `via_option` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `via_struct` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `via_tuple` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `via_vec` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `via_wrap` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `with_cb` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/114_repeated_callbacks.wf` `wrap` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/116_rc_stores.wf` `apply` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/116_rc_stores.wf` `main` (reaches; entry 150): old `mut(Cache, Calls) []`, ir `mut(Cache, Calls) []`
- `tests/programs/116_rc_stores.wf` `pass_on` (group_stores; entry 150): old `mut(Cache) []`, ir `mut(Cache) []`
- `tests/programs/116_rc_stores.wf` `stash` (group_stores; entry 150): old `mut(Cache) []`, ir `mut(Cache) []`
- `tests/programs/116_rc_stores.wf` `stash_fn` (stores, repeats, group_stores; entry 150): old `mut(Calls) []`, ir `mut(Calls) []`
- `tests/programs/116_rc_stores.wf` `store_closure_behind` (fn_stores; entry 150): old `mut(h) []`, ir `mut(h) []`
- `tests/programs/116_rc_stores.wf` `store_param_ref` (group_stores; entry 150): old `mut(Calls) []`, ir `mut(Calls) []`
- `tests/programs/117_late_nested.wf` `main` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/117_late_nested.wf` `mk_late` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/117_late_nested.wf` `mk_local` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/117_late_nested.wf` `run` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/117_late_nested.wf` `store_late` (fn_stores, fn_store_refs; entry 150): old `mut(h) []`, ir `mut(h) []`
- `tests/programs/117_late_nested.wf` `store_param` (fn_stores, fn_store_refs; entry 150): old `mut(h) []`, ir `mut(h) []`
- `tests/programs/120_on_abort_effects.wf` `undo_elems` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/120_on_abort_effects.wf` `undo_field` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/120_on_abort_effects.wf` `undo_timeout` (named, raises; entry 205): old `mut() [Async, Fail] raises`, ir `mut() [Fail]`
- `tests/programs/121_fail_resume.wf` `resume_join` (raises; entry 506): old `mut() [Async, Blocking, Clock, Fs, Log, Net, Rand]`, ir `mut() [Async, Blocking, Clock, Fs, Log, Net, Rand] raises`
- `tests/programs/122_cont_escape.wf` `call_it` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/122_cont_escape.wf` `hold` (stores, repeats, fn_stores; entry 150): old `mut(v) []`, ir `mut(v) []`
- `tests/programs/122_cont_escape.wf` `resume_value_in_task` (reaches, multi; entry 522): old `mut() [Async] raises multi`, ir `mut() [Async] raises`
- `tests/programs/122_cont_escape.wf` `resume_value_returned` (reaches, reach_repeats, multi, ret_refs; entry 522): old `mut() [] multi`, ir `mut() []`
- `tests/programs/122_cont_escape.wf` `resume_value_stored` (reaches, reach_repeats, multi, fn_stores; entry 522): old `mut(v) [] multi`, ir `mut(v) []`
- `tests/programs/122_cont_escape.wf` `stash` (stores, repeats, fn_stores; entry 150): old `mut(s) []`, ir `mut(s) []`
- `tests/programs/122_cont_escape.wf` `through_resume_value` (reaches, multi; entry 522): old `mut() [] multi`, ir `mut() []`
- `tests/programs/122_cont_escape.wf` `to_storing_callee` (fn_stores; entry 150): old `mut(s) []`, ir `mut(s) []`
- `tests/programs/123_resume_scope_ends.wf` `call_it` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/125_multi_values.wf` `main` (multi; entry 320): old `mut() [] multi`, ir `mut() []`
- `tests/programs/125_multi_values.wf` `owned_closure` (reaches, multi; entry 320): old `mut() [main.Choice] multi`, ir `mut() [main.Choice]`
- `tests/programs/125_multi_values.wf` `shared_closure` (reaches, multi; entry 320): old `mut() [main.Choice] multi`, ir `mut() [main.Choice]`
- `tests/programs/132_scope_escape.wf` `as_field` (reaches; entry 150): old `mut(st) [Async] raises`, ir `mut(st) [Async] raises`
- `tests/programs/132_scope_escape.wf` `run_it` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/133_task_params.wf` `apply` (passthrough, tasks, task_runs, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/133_task_params.wf` `bg` (tasks, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/133_task_params.wf` `bg_and_call` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/133_task_params.wf` `bg_job` (reaches, reach_repeats, tasks, task_runs, pins; entry 525): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/133_task_params.wf` `bg_loop` (tasks, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/133_task_params.wf` `bg_then_call` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/133_task_params.wf` `maker` (ret, reaches, reach_repeats, ret_refs, raises; entry 491): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/133_task_params.wf` `par` (tasks, task_runs; entry 150): old `mut() [Par] raises`, ir `mut() [Par] raises`
- `tests/programs/133_task_params.wf` `pass_job` (reaches, reach_repeats, tasks, task_runs, pins; entry 525): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/133_task_params.wf` `pass_on` (tasks, task_runs; entry 150): old `mut() [Par] raises`, ir `mut() [Par] raises`
- `tests/programs/133_task_params.wf` `task_and_call` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/133_task_params.wf` `via_closure` (reaches, reach_repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/133_task_params.wf` `via_field` (reaches, reach_repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/133_task_params.wf` `via_foreign_job` (reaches, reach_repeats; entry 150): old `mut() [Blocking] raises`, ir `mut() [Blocking] raises`
- `tests/programs/133_task_params.wf` `via_pass_job` (reaches, reach_repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/134_steal_pins.wf` `bg_call` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/134_steal_pins.wf` `bg_one` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/134_steal_pins.wf` `bg_tuple` (reaches, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/134_steal_pins.wf` `bg_vec` (stores, reaches, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/134_steal_pins.wf` `plain_callee` (pins; entry 466): old `mut() [Async] raises tasks[Async]`, ir `mut() [Async] raises tasks[Async]`
- `tests/programs/137_task_values.wf` `bg_field` (tasks, task_runs; entry 150): old `mut(p) [Async] raises`, ir `mut(p) [Async] raises`
- `tests/programs/137_task_values.wf` `bg_first` (tasks, task_runs; entry 150): old `mut(x) [Async] raises`, ir `mut(x) [Async] raises`
- `tests/programs/137_task_values.wf` `bg_job` (reaches, reach_repeats, tasks, task_runs, pins; entry 525): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/137_task_values.wf` `bg_other` (tasks, task_runs; entry 150): old `mut(p) [Async] raises`, ir `mut(p) [Async] raises`
- `tests/programs/137_task_values.wf` `bg_two` (tasks, task_runs; entry 150): old `mut(x) [Async] raises`, ir `mut(x) [Async] raises`
- `tests/programs/137_task_values.wf` `bg_write` (tasks, task_runs; entry 150): old `mut(x) [Async, Clock] raises`, ir `mut(x) [Async, Clock] raises`
- `tests/programs/137_task_values.wf` `clause_after_resume` (tasks; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/137_task_values.wf` `clause_fork` (tasks; entry 150): old `mut() [Par] raises`, ir `mut() [Par] raises`
- `tests/programs/137_task_values.wf` `clause_fork_rc` (tasks; entry 150): old `mut() [Par] raises`, ir `mut() [Par] raises`
- `tests/programs/137_task_values.wf` `clause_once` (tasks; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/137_task_values.wf` `clause_twice` (tasks; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/137_task_values.wf` `made_job` (reaches, reach_repeats, pins; entry 525): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/137_task_values.wf` `made_job_direct` (reaches, reach_repeats, pins; entry 525): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/137_task_values.wf` `make_job` (ret_refs; entry 150): old `mut(n) []`, ir `mut(n) []`
- `tests/programs/137_task_values.wf` `read_job` (reaches, reach_repeats, pins; entry 525): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/137_task_values.wf` `via_tuple` (reaches, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/137_task_values.wf` `via_vec` (stores, reaches, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/137_task_values.wf` `via_vec_fork` (stores, reaches, task_runs, repeats; entry 150): old `mut() [Par] raises`, ir `mut() [Par] raises`
- `tests/programs/13_signatures.wf` `with_log` (passthrough; entry 150): old `mut() [Log]`, ir `mut() [Log]`
- `tests/programs/143_arg_roots.wf` `hof_runs_held` (reaches, reach_repeats; entry 150): old `mut(st) []`, ir `mut(st) []`
- `tests/programs/143_arg_roots.wf` `hof_runs_other` (reaches, reach_repeats; entry 150): old `mut(xs) []`, ir `mut(xs) []`
- `tests/programs/143_arg_roots.wf` `hof_runs_stored` (reaches, reach_repeats; entry 150): old `mut(st) []`, ir `mut(st) []`
- `tests/programs/143_arg_roots.wf` `run_first` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/143_arg_roots.wf` `run_hof` (passthrough, lent, reaches, reach_given, reach_repeats, tasks, fn_stores; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/143_arg_roots.wf` `run_last` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/143_arg_roots.wf` `stored_callback` (reaches, reach_repeats; entry 150): old `mut(st) []`, ir `mut(st) []`
- `tests/programs/143_arg_roots.wf` `stored_callback_and_keep` (reaches, reach_repeats; entry 150): old `mut(xs) []`, ir `mut(xs) []`
- `tests/programs/143_arg_roots.wf` `stored_callback_at1` (reaches, reach_repeats; entry 150): old `mut(st) []`, ir `mut(st) []`
- `tests/programs/143_arg_roots.wf` `stored_callback_perform` (reaches, reach_repeats; entry 150): old `mut(st) [main.Run]`, ir `mut(st) [main.Run]`
- `tests/programs/143_arg_roots.wf` `stored_callback_value` (reaches, reach_repeats; entry 150): old `mut(xs) []`, ir `mut(xs) []`
- `tests/programs/143_arg_roots.wf` `twice` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/143_arg_roots.wf` `twice_at1` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/143_arg_roots.wf` `twice_keep` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/150_frame_tails.wf` `scope_copy_tail` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/150_frame_tails.wf` `scope_dangling` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/150_frame_tails.wf` `scope_immovable` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/150_frame_tails.wf` `scope_linear` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/150_frame_tails.wf` `scope_linear_value` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/150_frame_tails.wf` `scope_part` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/150_frame_tails.wf` `scope_use_after_move` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/150_frame_tails.wf` `scope_value_used` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/151_frame_values.wf` `copied_values` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/151_frame_values.wf` `main` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/151_frame_values.wf` `scope_argument` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/151_frame_values.wf` `scope_linear_no_child` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/151_frame_values.wf` `scope_outer` (raises; entry 210): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/160_on_abort_checks.wf` `undo_fn_ret` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/163_task_starts.wf` `block_starts_task` (pins; entry 207): old `mut() [Async, Clock, Fail] raises`, ir `mut() [Async, Clock, Fail] raises`
- `tests/programs/163_task_starts.wf` `block_then_task` (pins; entry 207): old `mut() [Async, Clock, Fail] raises`, ir `mut() [Async, Clock, Fail] raises`
- `tests/programs/163_task_starts.wf` `closure_starts_task` (pins; entry 207): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/163_task_starts.wf` `closure_then_task` (pins; entry 207): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/163_task_starts.wf` `main` (pins; entry 207): old `mut() [Async, Clock] raises`, ir `mut() [Async, Clock] raises`
- `tests/programs/167_vectors_of_fns.wf` `items_in_option_and_field` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/168_made_closures_in_values.wf` `clr` (ret, ret_refs; entry 150): old `mut(w.entities) []`, ir `mut(w.entities) []`
- `tests/programs/168_made_closures_in_values.wf` `id` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/168_made_closures_in_values.wf` `maker_into_field` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/168_made_closures_in_values.wf` `run` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/169_returned_linear_closures.wf` `mk_list` (ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/169_returned_linear_closures.wf` `mk_release` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/171_runs_on_some_paths.wf` `runif` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/173_maker_results.wf` `go` (passthrough, reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/173_maker_results.wf` `run` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/174_maybe_through_callees.wf` `maybe` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/174_maybe_through_callees.wf` `outer` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/174_maybe_through_callees.wf` `outer2` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/175_maker_to_callee.wf` `drops` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/175_maker_to_callee.wf` `gives_back` (passthrough, ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/175_maker_to_callee.wf` `plain` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/176_unknown_runs.wf` `call0` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/176_unknown_runs.wf` `give` (passthrough, lent, ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/176_unknown_runs.wf` `made_in_field` (reaches; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/176_unknown_runs.wf` `made_in_rc` (reaches; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/176_unknown_runs.wf` `made_in_vec` (reaches; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/176_unknown_runs.wf` `made_param` (passthrough, lent, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/176_unknown_runs.wf` `mk_call` (lent, ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/176_unknown_runs.wf` `mk_nested` (passthrough, lent, ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/176_unknown_runs.wf` `mk_twice` (lent, ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_boxed_struct` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_callee` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_callee_tuple` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_callee_vec` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_control_callee_direct` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_control_in_vec` (pins; entry 207): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_field_assigned` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_fork_branch` (reaches, pins; entry 208): old `mut() [Par] raises`, ir `mut() [Par] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_fork_two` (reaches, pins; entry 208): old `mut() [Par] raises`, ir `mut() [Par] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_in_task` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_local_copy` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_nested` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_opt_field` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_ref_struct` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_returned_seq` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_returned_struct` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_returned_tuple_seq` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_sibling` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_spawn_field` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_two_tasks` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_typed_vec` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `bad_vec_field` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `mk_c` (ret, ret_refs; entry 150): old `mut(v) []`, ir `mut(v) []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `mk_h` (ret_refs; entry 150): old `mut(v) []`, ir `mut(v) []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `mk_t` (ret_refs; entry 150): old `mut(v) []`, ir `mut(v) []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_boxed_struct` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_callee` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_callee_tuple` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_callee_vec` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_field_assigned` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_fork_branch` (reaches, pins; entry 208): old `mut() [Par] raises`, ir `mut() [Par] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_fork_two` (reaches, pins; entry 208): old `mut() [Par] raises`, ir `mut() [Par] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_in_task` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_local_copy` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_nested` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_opt_field` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_other_vector` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_ref_struct` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_returned_seq` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_returned_struct` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_sibling` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_spawn_field` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_two_tasks` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_typed_vec` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `ok_vec_field` (reaches, pins; entry 208): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `run_d` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `run_h` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `run_tuple` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/177_o3_5_field_closure_tasks.wf` `run_vec` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/180_r3rt3_held_refs_at_call.wf` `bad_task_fnval` (task_effects; entry 212): old `mut() [Async, Clock] raises tasks[Clock]`, ir `mut() [Async, Clock] raises tasks[Async, Clock]`
- `tests/programs/180_r3rt3_held_refs_at_call.wf` `ok_task_fnval` (task_effects; entry 212): old `mut() [Async, Clock] raises tasks[Clock]`, ir `mut() [Async, Clock] raises tasks[Async, Clock]`
- `tests/programs/180_r3rt3_held_refs_at_call.wf` `task_fnval` (task_effects; entry 212): old `mut(world.entities) [Async, Clock] raises tasks[Clock]`, ir `mut(world.entities) [Async, Clock] raises tasks[Async, Clock]`
- `tests/programs/180_r3rt3_held_refs_at_call.wf` `task_fnval_ok` (task_effects; entry 212): old `mut(world.entities) [Async, Clock] raises tasks[Clock]`, ir `mut(world.entities) [Async, Clock] raises tasks[Async, Clock]`
- `tests/programs/182_handler_no_clause.wf` `main` (named; entry 425): old `mut() []`, ir `mut() [main.Note]`
- `tests/programs/182_handler_no_clause.wf` `passes_on` (named; entry 425): old `mut() []`, ir `mut() [main.Note]`
- `tests/programs/183_no_ir_callee.wf` `apply` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/183_no_ir_callee.wf` `keeps_a_change` (named, multi, pins, raises; entry 423): old `mut() []`, ir `mut() [Async, Blocking, Clock, Fail, Fs, Log, Net, Par, Rand] raises multi`
- `tests/programs/183_no_ir_callee.wf` `runs_a_change` (named, multi, pins, raises; entry 423): old `mut() []`, ir `mut() [Async, Blocking, Clock, Fail, Fs, Log, Net, Par, Rand] raises multi`
- `tests/programs/183_no_ir_callee.wf` `runs_a_print` (named, multi, raises; entry 423): old `mut() []`, ir `mut() [Async, Blocking, Clock, Fail, Fs, Log, Net, Par, Rand] raises multi`
- `tests/programs/187_closure_handlers.wf` `apply` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/18_polymorphism.wf` `map` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/190_closure_tasks.wf` `copy_escapes` (pins; entry 466): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/190_closure_tasks.wf` `later` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/191_value_runs_with_tasks.wf` `clear_while_j` (reaches; entry 150): old `mut(v) [Async] raises`, ir `mut(v) [Async] raises`
- `tests/programs/191_value_runs_with_tasks.wf` `in_struct` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/192_clause_scope_tasks.wf` `clause_scope_write` (raises; entry 473): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/192_clause_scope_tasks.wf` `once` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/192_clause_scope_tasks.wf` `twice` (tasks, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/193_value_runs_once_value.wf` `call` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/193_value_runs_once_value.wf` `run1` (passthrough, tasks, task_runs, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/193_value_runs_once_value.wf` `run2` (passthrough, tasks, task_runs, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/193_value_runs_once_value.wf` `run2_field` (passthrough, reaches, reach_repeats, tasks, task_runs, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/193_value_runs_once_value.wf` `run_loop` (passthrough, tasks, task_runs, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/193_value_runs_once_value.wf` `run_other` (passthrough, tasks, task_runs, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/193_value_runs_once_value.wf` `twice_through_field` (reaches, reach_repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/194_task_runs.wf` `closure_spawns_twice` (reaches, reach_repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `code_runs_once` (pins; entry 525): old `mut() [Async]`, ir `mut() [Async]`
- `tests/programs/194_task_runs.wf` `code_spawns_twice` (reaches, reach_repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `field_runs_once` (reaches, reach_repeats; entry 150): old `mut() [Async]`, ir `mut() [Async]`
- `tests/programs/194_task_runs.wf` `field_spawned_twice` (reaches, reach_repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `handler_in_task` (reaches, reach_repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `maker_task_after_scope` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `maker_task_handler` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `maker_task_read` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `maker_task_write` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `mid` (tasks, task_runs, repeats; entry 150): old `mut() [Async]`, ir `mut() [Async]`
- `tests/programs/194_task_runs.wf` `mid_during` (tasks, task_runs, repeats; entry 150): old `mut(w) [Async] raises`, ir `mut(w) [Async] raises`
- `tests/programs/194_task_runs.wf` `mid_job` (lent, reaches, reach_given, reach_repeats, tasks, fn_stores; entry 150): old `mut() [Async]`, ir `mut() [Async]`
- `tests/programs/194_task_runs.wf` `once_spawned_twice` (reaches, reach_repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `spawn2` (tasks, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/194_task_runs.wf` `unknown_rc` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/195_closure_conts.wf` `leak` (named, ret, ret_refs; entry 506): old `mut() []`, ir `mut() [main.Log]`
- `tests/programs/195_closure_conts.wf` `run_leaked` (named; entry 506): old `mut() []`, ir `mut() [main.Log]`
- `tests/programs/196_made_closure_tasks.wf` `clause_closure_task` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/196_made_closure_tasks.wf` `clause_closure_task_ok` (reaches, pins; entry 525): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/196_made_closure_tasks.wf` `clause_site_local_task` (pins; entry 512): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/196_made_closure_tasks.wf` `clause_site_local_task_ok` (pins; entry 512): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/196_made_closure_tasks.wf` `made_closure_scope_body` (raises; entry 513): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/196_made_closure_tasks.wf` `made_closure_scope_body_ok` (raises; entry 513): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/196_made_closure_tasks.wf` `made_closure_task_ok` (pins; entry 512): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/197_fn_values_across_ops.wf` `fn_back` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/197_fn_values_across_ops.wf` `get_it` (ret, ret_refs; entry 150): old `mut() [main.Get]`, ir `mut() [main.Get]`
- `tests/programs/197_fn_values_across_ops.wf` `run_twice` (reaches, reach_repeats; entry 150): old `mut() [main.Get]`, ir `mut() [main.Get]`
- `tests/programs/200_copy_steps.wf` `apply` (passthrough, tasks, task_runs, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/200_copy_steps.wf` `by_move` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/200_copy_steps.wf` `field_test` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/200_copy_steps.wf` `mk` (ret, task_runs, op_fns, repeats, ret_refs; entry 585): old `mut() [main.Run]`, ir `mut() [main.Run]`
- `tests/programs/200_copy_steps.wf` `mk_box` (task_runs, op_fns, repeats, ret_refs; entry 585): old `mut() [main.Run]`, ir `mut() [main.Run]`
- `tests/programs/200_copy_steps.wf` `second_write` (reaches, raises; entry 585): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/200_copy_steps.wf` `second_write_ok` (reaches, raises; entry 585): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/200_copy_steps.wf` `weak_to_callee` (reaches, reach_repeats, pins; entry 585): old `mut() []`, ir `mut() []`
- `tests/programs/202_scope_resume.wf` `both_read` (tasks, pins; entry 594): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/202_scope_resume.wf` `joined_before` (tasks, pins; entry 594): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/202_scope_resume.wf` `multi_twice` (tasks, pins; entry 594): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/202_scope_resume.wf` `read_after_scope` (tasks; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/202_scope_resume.wf` `task_reads` (tasks, pins; entry 594): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/202_scope_resume.wf` `task_writes` (tasks; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/204_dispatch.wf` `branch` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/204_dispatch.wf` `branch_ok` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/204_dispatch.wf` `clause_write` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/204_dispatch.wf` `mk` (ret, task_runs, op_fns, repeats, ret_refs; entry 604): old `mut() [main.Run]`, ir `mut() [main.Run]`
- `tests/programs/204_dispatch.wf` `scope_body` (reaches, raises; entry 604): old `mut() [Async] raises`, ir `mut() [Async]`
- `tests/programs/206_handler_env_leftovers.wf` `lexical` (reaches, multi; entry 613): old `mut() [] multi`, ir `mut() []`
- `tests/programs/206_handler_env_leftovers.wf` `lexical_kept` (reaches, multi; entry 613): old `mut() [] multi`, ir `mut() []`
- `tests/programs/206_handler_env_leftovers.wf` `main` (multi; entry 613): old `mut() [] multi`, ir `mut() []`
- `tests/programs/207_spawn_window.wf` `app` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/207_spawn_window.wf` `callee` (pins; entry 616): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/207_spawn_window.wf` `main` (pins; entry 616): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/207_spawn_window.wf` `twice` (pins; entry 616): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/207_spawn_window.wf` `write_in_window` (pins; entry 616): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/208_task_runs_again.wf` `caller_code` (tasks, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/208_task_runs_again.wf` `run2` (tasks, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/208_task_runs_again.wf` `run_both` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/208_task_runs_again.wf` `twice` (passthrough, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/209_slot_task_with.wf` `both` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `both2` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `par` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `par2` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `par_before` (tasks, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `par_clause` (tasks, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `par_pick` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `par_same` (tasks, task_runs, repeats; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `par_seq` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `pick` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `seqf` (tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/209_slot_task_with.wf` `sp_before` (tasks, task_runs; entry 150): old `mut() [Async, main.Note] raises`, ir `mut() [Async, main.Note] raises`
- `tests/programs/211_nested_slots.wf` `in_sim` (passthrough, tasks, task_runs, pins; entry 633): old `mut() [] raises`, ir `mut() [] raises`
- `tests/programs/212_nested_known.wf` `callee_value_bad` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/212_nested_known.wf` `callee_value_ok` (reaches; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/213_runtime_resumes.wf` `after_the_block` (raises; entry 649): old `mut() [Clock, Fail] raises`, ir `mut() [Clock, Fail]`
- `tests/programs/213_runtime_resumes.wf` `main` (raises; entry 649): old `mut() [Clock, Fail] raises`, ir `mut() [Clock, Fail]`
- `tests/programs/213_runtime_resumes.wf` `timeout_frees` (raises; entry 649): old `mut() [Clock, Fail] raises`, ir `mut() [Clock, Fail]`
- `tests/programs/213_runtime_resumes.wf` `timeout_reads_first` (raises; entry 649): old `mut() [Clock, Fail] raises`, ir `mut() [Clock, Fail]`
- `tests/programs/220_nested_known_refs.wf` `apply` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/220_nested_known_refs.wf` `main` (pins; entry 663): old `mut() [Async, Fail] raises`, ir `mut() [Async, Fail] raises`
- `tests/programs/220_nested_known_refs.wf` `spawn_join` (passthrough, tasks, task_runs; entry 150): old `mut() [Async] raises`, ir `mut() [Async] raises`
- `tests/programs/220_nested_known_refs.wf` `timeout_item_slot_ok` (pins; entry 663): old `mut() [Async, Fail] raises`, ir `mut() [Async, Fail] raises`
- `tests/programs/26_eval_order.wf` `apply2` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/26_eval_order.wf` `apply3` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/26_eval_order.wf` `apply4` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/35_wild_places.wf` `other_field` (lent; entry 150): old `mut(other.entities) []`, ir `mut(other.entities) []`
- `tests/programs/35_wild_places.wf` `via_param` (lent; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/35_wild_places.wf` `via_param_option` (lent; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/36_captures.wf` `adder` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/36_captures.wf` `greeter` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/36_captures.wf` `ret_moving_closure` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/36_captures.wf` `ret_vec_closure` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/37_fn_values.wf` `apply` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/37_fn_values.wf` `keep` (stores, repeats, fn_stores; entry 150): old `mut(cb.f) []`, ir `mut(cb.f) []`
- `tests/programs/37_fn_values.wf` `kept` (reaches, fn_stores, fn_store_refs; entry 150): old `mut(world.entities, cb.f) []`, ir `mut(world.entities, cb.f) []`
- `tests/programs/37_fn_values.wf` `mk` (ret, ret_refs; entry 150): old `mut() [Log]`, ir `mut() [Log]`
- `tests/programs/37_fn_values.wf` `mk_abort` (ret, ret_refs; entry 150): old `mut() [Fail]`, ir `mut() [Fail]`
- `tests/programs/37_fn_values.wf` `mk_grow` (ret, ret_refs; entry 150): old `mut(w.entities) []`, ir `mut(w.entities) []`
- `tests/programs/37_fn_values.wf` `mk_pure` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/37_fn_values.wf` `run_cb` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/37_fn_values.wf` `run_ref` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/37_fn_values.wf` `stored` (reaches; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/37_fn_values.wf` `stored_harmless` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/37_fn_values.wf` `stored_in_loop` (reaches, reach_repeats, fn_stores, fn_store_refs; entry 150): old `mut(world.entities, cb.f) []`, ir `mut(world.entities, cb.f) []`
- `tests/programs/37_fn_values.wf` `stored_local` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/37_fn_values.wf` `stores` (reaches; entry 150): old `mut() [Log]`, ir `mut() [Log]`
- `tests/programs/37_fn_values.wf` `wrap` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/38_callbacks.wf` `apply` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/38_callbacks.wf` `holds` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/38_callbacks.wf` `holds_elem` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/38_callbacks.wf` `outer` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/39_multi_params.wf` `S.call` (reaches, multi; entry 151): old `mut() [] multi`, ir `mut() []`
- `tests/programs/39_multi_params.wf` `call_field` (reaches, multi; entry 151): old `mut() [] multi`, ir `mut() []`
- `tests/programs/39_multi_params.wf` `call_log` (reaches; entry 150): old `mut() [Log]`, ir `mut() [Log]`
- `tests/programs/39_multi_params.wf` `consumed_first` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/39_multi_params.wf` `pass_on` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/39_multi_params.wf` `run` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/39_multi_params.wf` `run_copy` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/39_multi_params.wf` `twice` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/39_multi_params.wf` `via_callee` (reaches, multi; entry 151): old `mut() [] multi`, ir `mut() []`
- `tests/programs/39_multi_params.wf` `via_callee_log` (reaches; entry 150): old `mut() [Log]`, ir `mut() [Log]`
- `tests/programs/39_multi_params.wf` `via_method` (reaches, multi; entry 151): old `mut() [] multi`, ir `mut() []`
- `tests/programs/40_library_values.wf` `apply` (passthrough; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/42_lends.wf` `apply` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/42_lends.wf` `in_clause` (passthrough, lent, repeats; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/42_lends.wf` `in_closure` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/42_lends.wf` `in_closure_param` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/42_lends.wf` `lends_other` (passthrough, lent; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/42_lends.wf` `unknown_in_closure` (reaches, reach_given; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/44_returned_fns.wf` `ap` (passthrough, reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/44_returned_fns.wf` `call_maker` (passthrough, lent, ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/44_returned_fns.wf` `maker_param` (reaches; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/44_returned_fns.wf` `mk2` (muts, ret, ret_refs; entry 152): old `mut(w.entities) []`, ir `mut() []`
- `tests/programs/44_returned_fns.wf` `mk_call` (lent, ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/44_returned_fns.wf` `mk_grow` (ret, ret_refs; entry 150): old `mut(w.entities) []`, ir `mut(w.entities) []`
- `tests/programs/44_returned_fns.wf` `mk_grow2` (ret, ret_refs; entry 150): old `mut(w.entities) []`, ir `mut(w.entities) []`
- `tests/programs/44_returned_fns.wf` `mk_read` (ret, ret_refs; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/45_stored.wf` `clear_then_cb` (reaches; entry 150): old `mut(w.entities) []`, ir `mut(w.entities) []`
- `tests/programs/45_stored.wf` `clear_then_pair` (reaches; entry 150): old `mut(w.entities) []`, ir `mut(w.entities) []`
- `tests/programs/45_stored.wf` `from_vec` (reaches; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/45_stored.wf` `generic_store` (reaches; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/45_stored.wf` `item_in_vec` (reaches, reach_given; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/45_stored.wf` `named_in_vec` (reaches; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
- `tests/programs/45_stored.wf` `run_ref` (reaches; entry 150): old `mut() []`, ir `mut() []`
- `tests/programs/45_stored.wf` `stored_use` (reaches; entry 150): old `mut(world.entities) []`, ir `mut(world.entities) []`
