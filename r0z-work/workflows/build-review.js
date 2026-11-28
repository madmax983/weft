export const meta = {
  name: 'build-review',
  description: 'Independent review round of a built R0z stage commit: soundness red team plus gates/docs/code check',
  phases: [{ title: 'Review', detail: 'two reviewers with different lenses on the committed stage' }],
}
const S = args.stage
const BASE = args.base || 'a52814d'
const MB = args.mainbins || '/home/user/weft-work/main2/bin/weft-main and /home/user/weft-work/main2/bin/weft-gate-main'
const common = `You review a BUILT stage of the Weft core IR migration (Phase R, stage R0z) before it is pushed. Repo of the stage: the git worktree ${args.worktree} (branch wt/${S}), one local commit ${args.commit} on top of main ${BASE}. Main's checkout is /home/user/weft (do not change it). Read /home/user/weft/CLAUDE.md, then /home/user/weft/docs/plan/handoff.md section 2 (the ship rule), /home/user/weft-work/briefs/builder-common.md (what a build must contain), and the stage material: ${args.material}

Binaries: main (at ${BASE}) ${MB}; the stage ${args.bins}. The builder's report: ${args.report}
${args.prior ? 'Reports of earlier review rounds (do not repeat their findings; check that each was fixed): ' + args.prior : 'This is review round 1.'}

Rules for you: do NOT change the worktree, the repo, or any file outside your own directory /home/user/weft-work/${S}/rev${args.round}/ (make it; put your programs there). Do not push, do not commit. Heavy runs (cargo, gates, ev/fo over more than about 20 files) go through /home/user/weft-work/bin/slot (3 slots for the whole machine) and set CARGO_INCREMENTAL=0 CARGO_PROFILE_DEV_DEBUG=0 CARGO_PROFILE_TEST_DEBUG=0 and -j 2. Prefer the built binaries over rebuilding. The ship rule: a stage is blocked by a realistic soundness hole new against main or a lost diagnostic; a new false positive on a clean program that main accepted (exceptions: a narrow refusal for a new FP from an old IR gap; a rejection that is clean only because of run-time values or the schedule); a fact-oracle failure on a program newly in scope. The user's rule: there is no "pre-existing" class: every hole you find is a gap to close, so report each one with its smallest program even when main has it too (mark it "main has it too": it then does not block this stage, but it must be listed).

${args.extra || ''}`
const lenses = [
  { key: 'redteam', prompt: 'YOUR LENS: soundness red team on the BUILT binary. Write adversarial programs against the mechanism of the stage (bad and clean twins), run them with the stage binary and with main (check --reasons, --facts=old, --facts=ir, run --unchecked --oracle on both engines in (1,1), (2,4), (3,2), and run --unchecked --fact-oracle), and use tools/gate/work/ev.sh and evcmp.py (main vs stage) and fo.sh on everything newly in scope. Look for: a new HOLE, a new FP-IR, a lost diagnostic, a fact-oracle failure, an engine difference, a refusal that is not fail-closed. Check the probes of the stage: does each probe really test what its head comment says?' },
  { key: 'gates', prompt: `YOUR LENS: the build itself. (a) Verify the commit (git cat-file -p HEAD | head -1; sha256 of git diff ${BASE} -- crates/*/src with an UNQUOTED glob against the BUILT_FROM file next to the stage binaries). (b) Read the whole source diff: correctness, fail-closed behaviour, no unwrap() in production code, no unsafe, doc comments in ASD-STE100 Simplified Technical English, tests for each new branch (TDD: a test that fails without the change). (c) Re-run what you need to trust the gates: at least the tier-1 gate run and the fact oracle with the stage gate binary (bash tools/gate/work/gates-t1.sh in the worktree through the slot script; compare with the builder report), and spot-check the tier-2 claims. (d) The ledger entries of the stage (tests/gate/ledger.toml diff): each is right and has the right class; a lost-clean entry needs a signature (say whether you sign it, and why). (e) The docs: the "as built" section, the census rows, docs/ir.md, ADRs: true and complete; the handoff file is not changed. (f) CI: cargo fmt --check, clippy -D warnings, doc, test, the release agreement test, coverage 85 percent: will CI be green?` },
]
const SCHEMA = { type: 'object', properties: {
  verdict: { type: 'string', enum: ['SHIP', 'SHIP-WITH-FIXES', 'BLOCK'] },
  findings: { type: 'array', items: { type: 'object', properties: {
    severity: { type: 'string', enum: ['blocker', 'must-fix', 'should-fix', 'nit', 'gap-main-too'] },
    title: { type: 'string' }, detail: { type: 'string' }, program: { type: 'string' }, confirmed: { type: 'boolean' } },
    required: ['severity', 'title', 'detail', 'confirmed'] } },
  signatures: { type: 'array', items: { type: 'string' }, description: 'ledger entries you sign, with the reason' },
  summary: { type: 'string', description: 'at most 15 lines' } },
  required: ['verdict', 'findings', 'summary'] }
phase('Review')
const out = await parallel(lenses.map(l => () => agent(common + '\n\n' + l.prompt + '\n\nGive a verdict: SHIP, SHIP-WITH-FIXES (list the must-fix items), or BLOCK.', { label: `${S}-r${args.round}:${l.key}`, phase: 'Review', schema: SCHEMA, model: 'opus' }).then(r => r && ({ lens: l.key, ...r }))))
return { stage: S, round: args.round, reviews: out.filter(Boolean) }
