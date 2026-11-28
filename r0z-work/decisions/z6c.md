# Z6C: decisions of the coordinator (after the design review)

Read the full reviews: /home/user/weft-work/z6c/design-review.json. Every item is required unless
you show why it is wrong. Review programs: /home/user/weft-work/z6c/review/.

- The design's invariant 3.3 is false: on main the pending reason comes from the call node whose
  value holds the closure, not from "not sole". m4_hole_bad (main rejects it in scope, old
  accepts, it faults) would become accepted (NEW HOLE); m2, m5, m6 (clean, in scope on main)
  would get the false W0301 of the old pipeline (NEW FALSE POSITIVES).
- REQUIRED: the MAIN-FIRST VIEW. The part-cell step (the `Use(Copy(l.path))` case of
  cell_writes_of, part_set, Link::Ref, Link::Other, the fix of clause_param_runs_nowhere) sits
  behind a flag of Inst. Run instantiate as main first. If its facts are full, use them with no
  change. Only if they keep a pending reason, run instantiate again with the flag on. If that
  view is not full (DISPATCH_MISS, DISPATCH_ROW, any reason), keep the result of main.
- With the flag off, clause_callees, arm_join_refused and clause_param_runs_nowhere give exactly
  main's results (unit test: walk_set gives None for `c = copy b.f` with the flag off).
- Each consumer takes the same program: check, --reasons, factgen::components_built (the fact
  oracle runs that program), run and test. A test shows the fact oracle runs the program that
  check used.
- The sole_runs rules for Link::Ref as the review states them (check the statement for EACH name).
- Add m2, m4, m5, m6 and n2 as probes: each keeps exactly the verdict and pipeline of main.
- C16 adds the same kind of view (a further view after main's copies, taken only if full, ONE
  chooser function). C16 lands before you; you rebase on it. Keep your view choice in one
  function, keep your flag orthogonal to the rest of Inst, and say how the two views compose.
  Z3b edits walk_set, cell_writes_of and sole_runs too: prefer new functions.
- No interpreter change: copy main's tier-2 cache to /home/user/weft-work/z6c/gate-cache/ and
  export WEFT_GATE_CACHE before gates-t2.sh.
- found/c08_callee_makes_ok (false W0312 of main in scope) is not part of the stage: write the
  text for issue #79 to /home/user/weft-work/z6c/issue-79-note.md. Do not post it.
