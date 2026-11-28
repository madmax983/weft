# Z3b: decisions of the coordinator (after the design review)

Read the full reviews: /home/user/weft-work/z3b/design-review.json. Every item is required unless
you show why it is wrong. Review programs: /home/user/weft-work/z3b/review/.

- M4, the filter: define the dropped set by a scan: drop the projected use (V, N) if V is the
  value local or the environment local of another region of the same slot, OR a local of the
  frame whose every mention (statement, terminator, capture source) is in the blocks of ONE
  other region of the same slot (q2_region_local_vec, q3_callee_in_closure_vec). Only `uses` of
  a run with `!r.post` (and late.uses made from it). Never a capture variable of a slot closure,
  never the Vec, never a local that a block outside that region names. A unit test for each
  "never".
- Soundness text with the argument that does not need R-SLOT-JOIN (R-SLOT-JOIN is a precision
  rule). The a02 bad twin must stay rejected by the Vec rule (the use of `fs` at the read after
  the clear): a unit test, and a mutation test that fails if the filter drops the Vec.
- No program in scope on main may change: make a slot plan only for a closure with the weak form
  (a risky operation through a Cap capture, the condition of note_weak_call; `served` with
  region = false). k2_inscope_tick_slot keeps its IR and facts byte for byte: probe and test.
- R-SLOT-MULTI: refuse if the program DECLARES a `multi` operation (tys.effects()).
- Vec.new and Vec.push identity: Lang::Vec of the IR type table for the type of v and of the
  receiver, with extern, no body and the name. Probes with a user type named Vec and user
  functions named push and new.
- walk_slot: each local of the chain is a User or Temp local of the body of the run (no upvar, no
  parameter), one write over all bodies.
- clause_runs_only also refuses a clause that keeps or gives away the RESULT of the run of its
  parameter.
- The old pipeline REJECTS a bad slot program whose closure is made in place
  (w3_inplace_handler_bad: old W0301). Add in-place twins; each bad one must be W0301 in scope.
- For Z4C (builds on you, kont mode): keep slot_ways and walk_slot free of the C2-only rules (the
  weak form, R-SLOT-MULTI, R-SLOT-OWNER, R-SLOT-JOIN) but keep R-SLOT-LOOP, R-SLOT-ORDER,
  Lang::Vec and the non-upvar chain inside them. walk_slot usable in the first sweep; Walk::slot
  with the chain links; R-SLOT-MULTI and R-SLOT-OWNER behind ONE test that a later kont-mode
  caller can turn off (no kont program may change in this stage: a unit test); CopyRegion::slot
  and your verifier rule written so a later `slot` + `kont` region is one small change. Do not
  build the kont part. List what you exposed in the report.
- Verifier rule number: V22 (Z4b) and V23 (Part B) exist on main; take the next free one (V24 if
  free); C16 may add one for Program::unrun: name yours in the report.
- User decision 1 (e4_a02_clear_other gets W0301 by the Vec rule; main accepts it through the
  fallback): the stage goes on; do NOT put e4 or its kind into a tier. Keep them in
  /home/user/weft-work/z3b/decision1/ with a note listing each form of the class, what main does,
  and what the stage does.
- B6 and the wider false W0301 of #79 on main are not part of the stage: write the issue comment
  text to /home/user/weft-work/z3b/issue-79-note.md. Do not post it.
- No interpreter source change planned: copy main's tier-2 cache to
  /home/user/weft-work/z3b/gate-cache/ and export WEFT_GATE_CACHE before gates-t2.sh.
