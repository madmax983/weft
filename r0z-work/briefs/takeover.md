# Takeover brief: you continue a stage that another builder started

The first builder of your stage stopped in the middle of its work (an API limit), and the
container restarted (all processes ended; files on disk are kept). You take over. You do not
have its memory: everything you know comes from the files.

Read, in this order:
1. /home/user/weft-work/briefs/builder-common.md: the rules of a build. Follow them exactly.
   (The machine now has 3 heavy-work slots: /home/user/weft-work/bin/slot.)
2. /home/user/weft-work/decisions/<stage>.md: the decisions of the coordinator for your stage,
   after the design review. They override the design where they differ.
3. /home/user/weft-work/<stage>/design.md and design-review.json (the reviews: `changes`,
   `probes`, `wrong_claims`, `blockers`).
4. The state of the work: `git -C /home/user/weft-wt/<stage> status` and `git diff --stat` and
   the diff itself; the notes, logs and binaries in /home/user/weft-work/<stage>/. Decide what of
   it is done, what is half done, and what is missing. Do not trust a binary, a gate output or an
   ev/fo output file that you did not make yourself: a run can have been cut off, and the source
   can have changed after it. Rebuild before you measure.

Then finish the build as the builder brief says: probes, tests, implementation, all checks,
release binaries with BUILT_FROM, gates, census, ev, fo, docs, ONE local commit on wt/<stage>.

The worktree is /home/user/weft-wt/<stage> on the branch wt/<stage> (base main 565a57e). Work only
there. Never push. Never change /home/user/weft or another worktree.

If the half-done code of the first builder is wrong or does not match the decisions, fix it or
replace it; say what you changed in the report. If you find that the design cannot close a row
soundly, keep its refusal and say so. A smaller sound stage is better than a larger one with a
hole.

The commit message ends with exactly these two lines:
```
Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
Claude-Session: https://claude.ai/code/session_01MxDNjmaGPPTv3gaTaYnQbS
```

Report as the builder brief says (at most 45 lines).
