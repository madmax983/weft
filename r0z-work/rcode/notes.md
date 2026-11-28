# RCODE notes (scout phase)

- R-CODE is in `templates::two_runs` (templates.rs 7808). It fires in the body with the
  spawn (`mid`), for each program, with no look at the callers.
- On main the facts of the caller (`main`) are made as in the first build of Z9a: the
  pending rule keeps an error of the `ir` facts final. So `check --facts=ir` with the main
  binary shows what the `ir` facts find for a bad program of the class: no note "the old
  pipeline checks the program" means that the `ir` facts reject it.
- The caller puts `g` and `f` in two slots, one after the other (`facts b6_t.wf main`:
  t0 n26..n27, t1 n28..n30). So a use of `g` after a change of `f` is lost (P2, `p/b6_t`).
- `p/e1b`, `p/e1c`: the direct form `g(f)` with a reference of `g` across `x()` is
  accepted by BOTH pipelines and faults. Not in #101.
- A closure in a handled body that passes a capability has a `Cap` capture
  (`bat/c_item_row2_bad`), so "no captures" also means "no capability of a local handler".
- `transfer::literal_only`, `ref_free`, `plain_bodies`, `quiet_value` exist (Z9c, Z9d).
- `main-verdicts.txt`: the verdict of each draft with the main binary. `probes/`: drafts of
  the stage probes (k01 to k05, r01, r02, r08, r09).
- Not on this machine: `weft-work/z9arev3/p` (the review probes fo11, fo14, l4, l7).

# Root-fix scout (after the design review)

- `design-root.md`: the root fix. The gap is in `factgen::emit_closure`: the instantiated
  facts of a closure body seed the captures (`ClosureCx::seed`, `env_value`) but not the
  parameters (`decls::closure_params`). `p/cap1.wf` (capture form) has the write at the run
  node; `p/e1c.wf` (parameter form) has only `may_abort`.
- Roots: R1 (#101, parameter seeds), R1m (a closure that a callee made: `root/made_bad`,
  both pipelines accept), R2 (slot order: `review/redteam/old1`), R3 (#78 item 2), R4
  (W0312 has no `call_mut` for a slot task write).
- A3 fails on main for clean programs in scope: `p/n2`, `p/e1e`, `c10/p/u_c1_kept_reader_ok`.
- Measurements: `irscan.py`, `t1-irscan.tsv` (86 files of tier 1 have the form),
  `t1-cand-verdicts.txt`, `t1-rest-verdicts.txt`, `t2-irscan.tsv` (0 of 300),
  `own-verdicts.txt`. Twins of the fix: `root/tw_*.wf`, `root/pf_*.wf`.
