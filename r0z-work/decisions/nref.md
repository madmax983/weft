# NREF: decisions of the coordinator (after the design review)

Read the full reviews: /home/user/weft-work/nref/design-review.json. Every item is required
unless you show why it is wrong. Review programs (about 200): /home/user/weft-work/nref/review/.

- The blocker: a call INSIDE the closure g that runs the known value h as a task and also gets a
  reference or an `rc` handle (review/blocker/x1, x2, x3). On main these are `held`; the four
  refusals of the design let them into scope with no error: held to HOLE. That blocks. The
  nested twin of an open in-scope hole counts as a blocker.
- Add the fifth refusal R-NKINNER exactly as the review states it (the summary test, for EACH
  such call in the body of g and in each body inside it; not the simpler type test, which would
  refuse row 29). Rows 28, 29 and 31 must still close; if one does not, report it.
- Keep (L-F): plain_bodies(callee) and the empty `during` sets.
- Correct the soundness argument (sections 2 and 4) as the review says.
- Gate condition for ev: `evcmp.py` shows no row from `held` to `HOLE` and no row from `nofault`
  to `FP-IR` on the conversion set of the review and on /home/user/weft-work/nref/review/ (all
  sub-directories). Run ev with both binaries on all of it.
- Rows 28 and 29 become `lost-clean` (both reviewers checked 8 oracle runs each). Write the
  ledger entries; the reviewer of the build signs them.
- Show on the build: the task cover of the fact oracle for a nested late slot at depth 2 with a
  ByRef capture or an `rc` place, and the summary of B for a caller (fo.sh in 3 configurations,
  mutation tests). If the task cover fails on a clean probe, stop and report.
- List the open holes of main that the stage makes easier to reach in the as-built note; write
  the text for issue #78 to /home/user/weft-work/nref/issue-78-note.md. Do not post it.
- No interpreter change: copy main's tier-2 cache to /home/user/weft-work/nref/gate-cache/ and
  export WEFT_GATE_CACHE before gates-t2.sh. Your rows are tier-2 rows: the tier-2 gate matters.
  Run the full tier-2 census with your binary (list /home/user/weft-work/census-t2-all.txt,
  through a slot, about 60 min) and compare with /home/user/weft-work/main/census/t2-all.tsv.
- C10 and Q01 change transfer.rs in other worktrees; keep your edits in nested_how and
  nested_slots local. Leave the edge time-outs.
