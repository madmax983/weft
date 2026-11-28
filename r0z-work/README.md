# R0z work notes (session of 2026-11-26 to 2026-11-28)

This branch is not for merge. It keeps the work directory `/home/user/weft-work` of the
coordinator session (text files only: designs, design and build reviews, coordinator
decisions, briefs, holes, probe drafts and review programs). Binaries, gate caches, gate
reports, census and ev outputs are not here: build them again.

Start with `docs/plan/handoff.md` on the branch `claude/optimistic-ramanujan-wd0rdk`.

- `STATE.md`: the coordinator log (dated entries, newest at the end).
- `decisions/<stage>.md`: the decisions of the coordinator and the user for each stage.
- `briefs/`: the builder, scout and takeover briefs.
- `holes/REPORT.md`: every hole and false positive found, with its stage.
- `<stage>/design*.md`, `<stage>/design-review*.json`: designs and their reviews.
- `<stage>/rev*/`, `<stage>/review*/`: the programs of the reviewers.
- `bin/`: helpers (`slot` = 3 heavy-work slots with flock; `mkwt`; `dr` = print a design review).
- `workflows/`: the review workflow scripts (design-review.js, build-review.js).

To restore it: `git worktree add /home/user/weft-notes <this branch>` and
`cp -r /home/user/weft-notes/r0z-work /home/user/weft-work` (then `mkdir -p
/home/user/weft-work/locks`).
