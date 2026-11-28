# I94: the gaps found (rule of the user: each is a gap to close; none is new against main)

Each program gives the same result on main 565a57e and on I94 (ev.sh, fo.sh, run.sh).

## Soundness / semantics

1. Form D (both engines): a closure in a kept cell of a frame that ended keeps its captures of
   the frame before the copy at a `multi` resume. Smallest: crates/weft-interp/tests/multi_captures/k9_kept_block_local_pin.wf
   (in scope, 0 errors; prints 1 2, the copy semantics gives 1 1). Also k4, k2, k7 (k7: Kont form,
   in the fallback). Issue text: /home/user/weft-work/i94/issue-form-d.md (not posted).
2. Fact oracle (summary oracle A4) fails on clean in-scope programs: a clause frame of an inner
   handler waits at its `resume` with `r = &n[0]`, and a `multi` resume of the outer handler copies
   the frame: "the `Copy` node does not bind it again". Smallest: /home/user/weft-work/i94/review/rt/w1_wait_direct_ok.wf
   (no closure); also w1_wait_closure_ok.wf. The facts or the A4 rule at a copied wait (issue #95 area).
3. Clause oracle (A5) fails on review/rt/r14_two_multi.wf and r14b_two_multi.wf (rejected, W0301,
   clean run): two nested `multi` handlers, a clause of the local handler runs from a `resume`.
4. fb-miss: tests/gate/probes/fixes/r0z4/rev2_l01_library_main_ok.wf (fallback, 0 errors, the oracle
   faults "this value cannot be called"; a library `main`).
5. 34 engine differences with no ledger entry, equal on main and I94:
   /home/user/weft-work/i94/engines2/unledgered-both.txt (most on accepted `_bad` probes).

## False positives (the IR rejects, the run is clean in each configuration; not analysed for a
## run-time-value or schedule cause)

- IR only (old accepts): review/a4_wait_copy.wf (W0301), review/rt/r06_closure_captures_closure.wf
  (W0301), review/rt/r08_closure_to_op.wf (W0301).
- Both pipelines: p/m4_outer_shared.wf (W0301), review/r2_vec_struct_box.wf (W0301),
  review/rt/r14b_two_multi.wf (W0301), p/x5_containers.wf (W0301), review/rt/r01_rc_ref.wf (W0503),
  p/b1_iife.wf (W0105), review/rt/r16_clause_local.wf (W0102); the older rows
  tests/programs/122, 187, 189, 195; fixes/r0z4/rev1_r05_nested_install_ok, rev_a07_borrow_callee_ok,
  rev_w04_resume_value_param_ok; r2/oracle/fp/W0403_p2572; verify/s5/R2c/p/i1, rr3_clean.
- The old pipeline only (W0301; the IR accepts, the run is clean): multi_captures/b6_vec_ok,
  b7_struct_ok, m7_box_ok, r21_enum_ok, h1_direct_fault_ok, k9_kept_block_local_pin.
(Paths without a root are under /home/user/weft-work/i94/ or the worktree.)
