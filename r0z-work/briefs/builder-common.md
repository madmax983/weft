# Common brief: builder of an R0z stage

Your design is reviewed (the message that sent you here has the result and the changes
that you must make). Now build the stage. Correctness is first: a stage that is not
sound does not ship, and a smaller stage that keeps a named refusal is better than a
larger one with a hole.

## Your worktree

- Your worktree: /home/user/weft-wt/<stage> on the branch `wt/<stage>`, made from main
  (565a57e) for you. Work ONLY there. Never change /home/user/weft (the main checkout)
  or the worktree of another stage. Never push. Never change a branch other than yours.
- Your work dir: /home/user/weft-work/<stage>/ (binaries in `bin/`, gate output, notes).
- The tier-2 probes are a symlink in your worktree (`target/gate/probes-tier2`): read only.
- The base to compare with: the binaries of main, /home/user/weft-work/main/bin/weft-main
  and weft-gate-main.

## The machine (other stages build at the same time)

- Each cargo command, and each gate, ev or fo run over more than about 20 files, goes
  through the slot script (3 slots for the whole machine):
  `/home/user/weft-work/bin/slot cargo ...`, `/home/user/weft-work/bin/slot bash tools/gate/work/gates-t1.sh ...`.
  It waits for a free slot; give the Bash call a long timeout (up to 600000 ms) or run it
  in the background and wait for it.
- The tier-2 gate runs alone: `/home/user/weft-work/bin/slot-all bash tools/gate/work/gates-t2.sh ...`.
- Always: `export CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0`
  and `-j 2`.
- Keep the disk: do not make a second target dir; `cargo clean` is not necessary.

## The flow (TDD, as CLAUDE.md and the handoff, docs/plan/handoff.md sections 2, 4, 5, 6)

1. Probes first: `tests/gate/probes/fixes/r0z<stage>/`, bad and clean twins, with the head
   comment form of the other `fixes/r0z*` probes (the form, the expected verdict, and for
   a refusal probe the name of the refusal). Include each adversarial variant of your
   design table. A corpus program in `tests/programs` with `//~ CODE` markers if the
   stage changes a verdict of a language rule (step 7 of the list in CLAUDE.md).
2. Unit and integration tests that fail, then the implementation. No `unwrap()` in
   production code, no `unsafe`. Comments and docs in ASD-STE100 Simplified Technical
   English. Keep fail-closed refusals. No new language rule.
3. If the stage touches `crates/weft-verified` or `proofs/`: stop and tell me first
   (Verus is not installed in this container).
4. Checks, all clean, in your worktree:
   `cargo fmt --all`; `cargo clippy --workspace --all-targets -- -D warnings`;
   `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps`; `cargo test --workspace`
   (main: 1733 pass, 5 ignored). CI also runs
   `PROPTEST_CASES=2048 cargo test --release -p weft-check --test agreement_random` and a
   line coverage gate of 85 % (`cargo llvm-cov`): new code needs tests.
5. Release binaries: `cargo build --release -j 2 -p weft-cli -p weft-gate`; copy them to
   `/home/user/weft-work/<stage>/bin/weft-<stage>` and `weft-gate-<stage>`; write
   `sha256sum` of `git diff 565a57e -- crates/*/src` (unquoted glob) into `bin/BUILT_FROM`.
6. Gates with YOUR gate binary, in the root of YOUR worktree:
   `gates-t1.sh` (0 blockers; sigdiff 0 rows with no entry; fact oracle 0 failures) and
   `gates-t2.sh` (0 blockers). Ledger entries (tests/gate/ledger.toml) for each changed
   row; a `lost-clean` entry needs `signed_by` of an independent reviewer: leave it for
   the review and list it in your report.
7. Census with both binaries (tier 1: the list /home/user/weft-work/census-t1.txt plus
   your new probes; tier 2: tools/gate/work/census-t2-fb.txt); `ev.sh` with both binaries
   and `evcmp.py` on each row that changes and on each new probe; `fo.sh` (3
   configurations) on each program newly in scope. A new `HOLE` or `FP-IR` blocks.
8. Docs: an "<stage> as built" section in docs/plan/core-ir.md (the form of the other
   ones), the rows and an "(as built)" paragraph in docs/plan/r0z-census.md, the R0z row
   of the stage table, docs/ir.md where the design changes it, comments of probes that
   leave the fallback, and the tests that read them. Do not change docs/plan/handoff.md.
9. ONE local commit on `wt/<stage>`, not pushed. Title in the form of the log, for
   example "IR R0z Z3b: <what the stage does in one clause>". The message ends with
   exactly these two lines (no other trailer, no model name elsewhere):
   ```
   Co-Authored-By: Claude Opus 5.5 <noreply@anthropic.com>
   Claude-Session: https://claude.ai/code/session_01MxDNjmaGPPTv3gaTaYnQbS
   ```

## What blocks (the ship rule)

A realistic soundness hole that is new against main, or a lost diagnostic. A new false
positive on a clean program that main accepted. A fact-oracle failure on a program newly
in scope. Exceptions: a new FP from an old IR gap gets a narrow refusal; a rejection
that is clean only because of run-time values or the schedule is correct.

Every soundness hole and every false positive that you find is a gap that this work closes,
also when main or both pipelines have it today. There is no "pre-existing" class that gets left
behind. Do not widen your own stage to fix an unrelated hole (that is a separate stage with its
own review), but report each one with its smallest program, so that the coordinator schedules
its fix. Never describe a hole as out of scope.

If you find that the design is wrong or that the stage is much larger than planned,
stop and report: do not ship a guess. If a row cannot close soundly, keep its refusal
and say so.

## Report (final message, at most 45 lines)

The commit sha and tree; the BUILT_FROM hash; the test counts; the gate results (t1
blockers, sigdiff, fact oracle; t2 blockers); the census numbers with main and with the
stage (tier 1 and tier 2); the rows closed and the rows that stay; each new refusal
(name, what it protects); each ledger entry (and which need a signature); ev and fo
results; each deviation from the reviewed design; open risks for the reviewers.
