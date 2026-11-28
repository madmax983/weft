C10 rebased onto a52814d: one local commit dc4f80c (tree 0cca496), not pushed. BUILT_FROM adb7205c...7cbb = sha256(git diff a52814d -- crates/*/src). Bins /home/user/weft-work/c10/bin/{weft-c10,weft-gate-c10}.
Earlier send-back (first commit 4769a4c had moved s11 lost-fault and n09_ok new-fp out of the gate): s11 family restored as probes (s11, s11b, s11c, s11e bad, s11d ok) with refusal R-SELF-ONCE (no `once` closure in the program). Coordinator decision: the two main FPs n09_ref_param_ok and n18_method_self have one root (effect-row lends in the recursive self form) and belong to a new stage LENDS; moved to /home/user/weft-work/lends/p/ with evidence and README. n09_ref_param_bad stays in C10.
Docs: core-ir.md "C10 as built", r0z-census.md name stage LENDS. p/c10_spawn_row is a program that does not end (not a verdict probe, not in tiers).
Checks: fmt, clippy -D warnings, rustdoc -D warnings clean; cargo test --workspace: 1750 pass, 0 fail, 5 ignored.
Tier-1 gate: 0 blockers; 6607 programs (5028 same, 63 open, 429 fixed, 1 new-fp = main's own, 0 lost-fault, 165 lost-clean, 151 moved, 770 changed). sigdiff 0 no-entry; fact oracle 0 failures (1909 pass).
Tier-2 gate: 0 blockers, 57393 programs, 54721 in scope (own cache, 54184 runs).
Census t1: on main's 6506 files 356 fb main -> 355 C10 (only c10.wf; rows 12 -> 11). 101 new probes: 70 fb main -> 44 C10. Census t2: 6 fb + 6 timeouts main -> 5 + 5 C10.
ev on 309 rows: no held->HOLE, no nofault->FP-IR; 54 nofault rows come into scope. One fb-miss->HOLE: p/c10_spawn_row (the endless program: CHECK that it is really endless and not a hole).
fo.sh / fo2.sh on newly in-scope rows: 51 pass (28/28, 3/3); y_only, yonly have no main.
http tests: 2 failed under load, passed alone (before rebuild); full run after rebuild 0 failures.
Gaps: /home/user/weft-work/c10/gaps.md; #78 text: /home/user/weft-work/c10/issue-78-note.md.
