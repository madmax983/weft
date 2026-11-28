# Fact oracle, summary oracle and trace conformance, tier 1

The runs of `weft-gate fact-oracle` (`docs/ir.md` 8.5): each program with `main` or test blocks that the `ir` pipeline checks and accepts runs on the IR engine with the fact oracle (and its summary oracle) and the memory oracle, in the six configurations. 5912 programs, 760.3 s.

| Class | Programs |
| --- | --- |
| trace | 0 |
| fact-oracle | 0 |
| summary-oracle | 0 |
| fault | 13 |
| timeout | 22 |
| pass | 1897 |
| out-of-scope | 386 |
| rejected | 3550 |
| not-runnable | 44 |

## fault

- `tests/gate/probes/fixes/f13b/ab_rc3/e17_read_in_param_fn_b.wf`: seed 1, workers 1: runtime error: oracle: a read of a freed cell (a dangling reference) at tests/gate/probes/fixes/f13b/ab_rc3/e17_read_in_param_fn_b.wf:10:11
- `tests/gate/probes/fixes/f13c/w4/w09_closure_param_store_b.wf`: seed 1, workers 1: runtime error: oracle: a read of a freed cell (a dangling reference) at tests/gate/probes/fixes/f13c/w4/w09_closure_param_store_b.wf:9:15
- `tests/gate/probes/fixes/r0z4pb/h01_twin_a10_item_clause_bad.wf`: seed 1, workers 1: runtime error: oracle: data race: task 1 reads a local at [0], and task 0 wrote it at [0] with no join between at tests/gate/probes/fixes/r0z4pb/h01_twin_a10_item_clause_bad.wf:12:12
- `tests/gate/probes/fixes/r0z4pb/h02_twin_a15_clause_k_task_bad.wf`: seed 1, workers 1: runtime error: oracle: data race: task 1 writes a local at [0], and task 0 read it at [0] with no join between at tests/gate/probes/fixes/r0z4pb/h02_twin_a15_clause_k_task_bad.wf:12:12
- `tests/gate/probes/fixes/r0z4pb/h03_twin_s01d_late_linear_bad.wf`: seed 1, workers 1: runtime error: a linear value of type `T` has no `on abort`, so the unwinder cannot finish it at tests/gate/probes/fixes/r0z4pb/h03_twin_s01d_late_linear_bad.wf:8:24
- `tests/gate/probes/fixes/r0z9c/a10_item_clause_bad.wf`: seed 1, workers 1: runtime error: oracle: data race: task 1 reads a local at [0], and task 0 wrote it at [0] with no join between at tests/gate/probes/fixes/r0z9c/a10_item_clause_bad.wf:10:12
- `tests/gate/probes/fixes/r0z9c/a15_clause_k_task_bad.wf`: seed 1, workers 1: runtime error: oracle: data race: task 1 writes a local at [0], and task 0 read it at [0] with no join between at tests/gate/probes/fixes/r0z9c/a15_clause_k_task_bad.wf:10:12
- `tests/gate/probes/r3/fidelity/p/fk4.wf`: seed 1, workers 1: runtime error: a linear value of type `Tx` has no `on abort`, so the unwinder cannot finish it at tests/gate/probes/r3/fidelity/p/fk4.wf:13:9
- `tests/gate/probes/r3/fidelity/p/tk6.wf`: seed 1, workers 1: runtime error: a linear value of type `Tx` has no `on abort`, so the unwinder cannot finish it at tests/gate/probes/r3/fidelity/p/tk6.wf:8:18
- `tests/gate/probes/r3/interp/probe/g14_fork_result_lin.wf`: seed 1, workers 1: runtime error: a linear value of type `Tx` has no `on abort`, so the unwinder cannot finish it at tests/gate/probes/r3/interp/probe/g14_fork_result_lin.wf:12:9
- `tests/gate/probes/r3/interp/probe/h3_div_min.wf`: seed 1, workers 1: test `u64 max`: runtime error: integer literal is too large
- `tests/gate/probes/sweep/c2_spawn_linear_no_abort.wf`: seed 1, workers 1: runtime error: a linear value of type `Tx` has no `on abort`, so the unwinder cannot finish it at tests/gate/probes/sweep/c2_spawn_linear_no_abort.wf:11:5
- `tests/gate/probes/verify/s5/R2e: names, interpreter fidelity, proof claims and refactor/adv/p/c14_big.wf`: seed 1, workers 1: runtime error: integer literal is too large at tests/gate/probes/verify/s5/R2e: names, interpreter fidelity, proof claims and refactor/adv/p/c14_big.wf:2:18

## timeout

- `tests/gate/probes/p/steps.wf`: seed 1, workers 1: step limit: the program ran more than 50000000 steps at tests/gate/probes/p/steps.wf:1:20
- `tests/gate/probes/r2/interp/repro/ip_http_pinned.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/r3/interp/probe/k4_http_in_task.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/r3/interp/probe/m2_deep_rec.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/r3/interp/probe/m2_n.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/R2d/p/g1_http_spawn.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/R2d/p/g2_http_var.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/R2d/p/g3_http_item.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/R2d: tasks, scopes, fork and the scheduler/p/ip7_a.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/R2d: tasks, scopes, fork and the scheduler/p/ip7_b.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/R2d: tasks, scopes, fork and the scheduler/p/ip7_d.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/R2d: tasks, scopes, fork and the scheduler/p/ip7_e.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/R2d: tasks, scopes, fork and the scheduler/p/ip7_f.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/R3a/p/q34_acyc_14.wf`: seed 1, workers 1: the run uses more than 2048 MB of memory
- `tests/gate/probes/verify/s5/R3a/p/q34_acyc_18.wf`: seed 1, workers 1: the run uses more than 2048 MB of memory
- `tests/gate/probes/verify/s5/R3a/p/q34_acyc_22.wf`: seed 1, workers 1: the run uses more than 2048 MB of memory
- `tests/gate/probes/verify/s5/R3a/p/q34_cyc_14.wf`: seed 1, workers 1: the run uses more than 2048 MB of memory
- `tests/gate/probes/verify/s5/R3a/p/q34_cyc_18.wf`: seed 1, workers 1: the run uses more than 2048 MB of memory
- `tests/gate/probes/verify/s5/R3a/p/q34_cyc_22.wf`: seed 1, workers 1: the run uses more than 2048 MB of memory
- `tests/gate/probes/verify/s5/S5a/x/p/scale_handles.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/gate/probes/verify/s5/S5a/x/p/scale_ops.wf`: seed 1, workers 1: the run takes more than 10000 ms
- `tests/programs/06_http.wf`: seed 1, workers 1: the run takes more than 10000 ms
