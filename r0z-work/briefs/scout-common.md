# Common brief: design scout of an R0z stage

You are the design scout (and later the builder) of one stage of the Weft core IR
migration, Phase R, stage R0z. Repo: /home/user/weft (the branch is at main, 565a57e).
The goal of R0z: no program falls back from the `ir` pipeline to the old pipeline, with
no lost diagnostic and no new false positive.

## This phase is DESIGN ONLY

- Do not change any file under /home/user/weft. Do not run cargo. Do not use git to
  change anything. Other agents design other stages at the same time on this machine
  (4 cores): keep your commands light (no loop over the whole probe set).
- Scratch: /home/user/weft-work/<your stage dir>/ (make it). Put probe drafts and notes
  there. Write your full design to `design.md` in that directory (no line limit there).
- The release binary of main: /home/user/weft-work/main/bin/weft-main. Useful commands:
  `check --reasons FILE` (which pipeline decides, and each reason), `check --facts=old FILE`,
  `check --facts=ir FILE`, `check --explain FILE`, `facts FILE FUNCTION`,
  `run --unchecked --oracle --engine=ir|ast --seed N --workers N FILE`,
  `run --unchecked --fact-oracle --oracle ...`. Run it with no arguments for the usage.
  `tools/gate/work/ev.sh` and `fo.sh` (see the README there) give verdict rows.
- The tier-1 probes: tests/gate/probes. The tier-2 probes: target/gate/probes-tier2.

## Read first

docs/plan/core-ir.md has 9100 lines: Grep for a title, then Read with offset and limit.
Do not read the whole file.

- docs/plan/handoff.md, sections 2 (rules, the ship rule, where gaps go) and 5.
- docs/plan/r0z-census.md: your rows, and each "as built" paragraph that names them.
- docs/plan/core-ir.md: "R0z plan (census after R0k-b2" (lines 4389 to 4690), and the
  sections that your stage brief names. Then the code that those sections name, and the
  docs/ir.md sections that they cite.
- GitHub issues (read only): ToolSearch "select:mcp__github__issue_read", repo
  madmax983/weft.

## Rules of the design

- Correctness is first. These block a stage: a realistic soundness hole that is new
  against main, or a lost diagnostic; a new false positive on a clean program that main
  accepted; a fact-oracle failure (facts, summary or trace conformance) on a program
  newly in scope.
- No new language rule (a new W code, or a rule that rejects programs that the old
  pipeline accepts). If you think the rows close only with one, say so plainly: that is
  a decision of the user. Do not design around it silently.
- Keep refusals fail-closed: where the design cannot give full facts, the program keeps
  the fallback through a named refusal (R-...). It must never get wrong facts.
- Find the REAL cause with the binary (`--reasons`, `facts`). Do not trust the one-line
  cause of the census: earlier stages found more than once that the planned cause was
  wrong, or that a row had a second reason.
- Think as the reviewer who will try to break the stage. For each new mechanism, list
  the adversarial variants: two runs, a perform between, a `multi` resume, tasks and
  scopes, loops, references and `rc` handles into the value, recursion, aliases through
  fields and `Vec`, abort and unwind, `with_timeout`, `sim.run`, `sim.clock.advance`,
  code of a caller that runs the value again. For each one say: full facts, refusal, or
  rejected, and why that is sound. Try the worrying ones as real programs with the main
  binary (what does main do with them today?).

## Report (your final message: at most 70 lines of plain text)

1. The real cause of each row, with the evidence (the `--reasons` output).
2. The design: the mechanism, its conditions (named refusals), where in the code (files,
   functions), and what changes in the IR, the analysis, the fact generator, the
   interpreter, the fact oracle and the verifier.
3. The soundness argument in short, and the table of adversarial variants.
4. The probes that you will write first (bad and clean twins), by name.
5. The files that you expect to change (paths), so that parallel stages can be put in order.
6. Dependencies on the other stages (list below) and on open issues.
7. Size (S, M or L), the main risks, and each point that needs a decision of the user.
8. The rows that you expect to close, and the rows that stay, with the reason.

After a review of the design you get a message to build it in your own git worktree.
Keep your notes.

## The stages that run in parallel

Z3b (rows 47, 48: `a02`, a value in a `Vec`), Z6C (rows 72, 73: `a03_put_fns`), Q01
(row 25: `q01_85`), RCODE (rows 93, 94: `c09_cc_during_ok`, `j01_again_ok`), C16 (rows
102, 103: R-VCODE), C10 (row 105: a recursive higher-order function), NREF (tier-2 rows
28, 29, 31), I94 (issue #94: the IR engine at a `multi` resume), Z4C (rows 86, 87:
`fd2_v2`, `fd2_v3`).
