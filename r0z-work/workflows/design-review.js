export const meta = {
  name: 'design-review',
  description: 'Adversarial review of one R0z stage design by two independent reviewers with different lenses',
  phases: [{ title: 'Review', detail: 'soundness red team and evidence/feasibility check' }],
}
const S = args.stage
const BASE = args.base || 'a52814d'
const dir = `/home/user/weft-work/${S}`
const common = `You review the DESIGN of one stage of the Weft core IR migration (Phase R, stage R0z) before it is built. Repo: /home/user/weft (main, ${BASE}). Read CLAUDE.md rules as given, then /home/user/weft-work/briefs/scout-common.md (the brief that the designer had: the rules of the design and the ship rule), then the design: ${dir}/design.md (probe drafts are under ${dir}/). Stage: ${S}. ${args.rows}

Rules for you: do not change anything under /home/user/weft; do not run cargo; no loops over large probe sets (other agents use the machine). You can run the release binary of main on single files: /home/user/weft-work/main2/bin/weft-main (\`check --reasons FILE\`, \`check --facts=old FILE\`, \`check --facts=ir FILE\`, \`run --unchecked --oracle --engine=ir|ast --seed N --workers N FILE\`, \`run --unchecked --fact-oracle --oracle ...\`). Environment variables WEFT_INST_PRINT=1 and WEFT_INST_DEBUG=1 print the copied IR and the refused copies. Write your own test programs in ${dir}/review/ (make it). docs/plan/core-ir.md has 9100 lines: Grep for a title and Read with offset and limit. The designer did not build anything: each claim about what the stage will do is a prediction. Each claim about main can be checked: check the important ones.

The ship rule: a stage is blocked by (1) a realistic soundness hole that is new against main (a faulty program that main rejects or keeps in the fallback where the old pipeline rejects it, and that the stage accepts), or a lost diagnostic; (2) a new false positive on a clean program that main accepted; (3) a fact-oracle failure on a program newly in scope. The user's rule: there is no "pre-existing" class: every hole or false positive you find is a gap that this work closes. Report each one with its smallest program even when main has it too (mark it "main has it too"), and say whether this design closes it or which stage must. No new language rule is allowed without a decision of the user.

${args.extra || ''}
`
const lenses = [
  { key: 'redteam', prompt: `YOUR LENS: soundness red team. Try to BREAK the design. For each mechanism, find a program that satisfies its conditions (passes each named refusal) and that is faulty at run time (use the oracle of main to confirm the fault), where the facts that the design will give cannot show the fault. Think of: two runs, a perform between, a \`multi\` resume, tasks and scopes, loops, references and \`rc\` handles into the value, recursion, aliases through fields and \`Vec\`, abort and unwind, \`with_timeout\`, \`sim.run\`, \`sim.clock.advance\`, code of a caller that runs the value again, a \`once\` value, a second closure with the same body, shadowed names, generics. Check that each refusal is fail-closed (the program keeps the fallback; it never gets wrong facts) and that the conditions are checked on the right thing (the value, not its type; each path, not one path). Also look for programs IN SCOPE ON MAIN TODAY whose verdict the design can change.` },
  { key: 'evidence', prompt: `YOUR LENS: evidence and feasibility. (a) Check the stated real cause of each row with the binary and the code: are the functions, flags and files that the design names real, and do they do what the design says? (b) Is the mechanism consistent with how that code works (read it), or does it need something the design does not list (the IR verifier, both interpreter engines, the fact oracle and its trace conformance, the summaries, the gate caches and the ledger)? (c) False-positive risk: clean programs that main accepts (in scope or through the fallback) and that the design would reject. Write clean variants and reason about them. (d) Interplay with the other stages in design (Z3b a value in a Vec, Z6C a03_put_fns, Q01, RCODE, C16, C10, NREF, I94 issue #94, Z4C): shared files and shared assumptions. (e) Is the size estimate honest, and are the open decisions really the designer's to make, or the user's?` },
]
const SCHEMA = {
  type: 'object',
  properties: {
    verdict: { type: 'string', enum: ['GO', 'GO-WITH-CHANGES', 'NO-GO'] },
    blockers: { type: 'array', items: { type: 'object', properties: { title: { type: 'string' }, detail: { type: 'string' }, program: { type: 'string', description: 'path of a test program that shows it, or empty' }, confirmed: { type: 'boolean', description: 'true if shown with the main binary or the code, false if a reasoned prediction' } }, required: ['title', 'detail', 'confirmed'] } },
    changes: { type: 'array', items: { type: 'string' }, description: 'changes that the builder must make to the design' },
    probes: { type: 'array', items: { type: 'string' }, description: 'probes that the builder must add: a name and one line each' },
    wrong_claims: { type: 'array', items: { type: 'string' }, description: 'claims of the design that you checked and found wrong' },
    user_decisions: { type: 'array', items: { type: 'string' } },
    summary: { type: 'string', description: 'at most 12 lines' },
  },
  required: ['verdict', 'blockers', 'changes', 'probes', 'summary'],
}
phase('Review')
const out = await parallel(lenses.map(l => () =>
  agent(common + '\n' + l.prompt + '\n\nGive a verdict: GO, GO-WITH-CHANGES (the builder can start with the listed changes), or NO-GO (the design must change first, or the rows cannot close soundly this way).', { label: `${S}:${l.key}`, phase: 'Review', schema: SCHEMA })
    .then(r => r && ({ lens: l.key, ...r }))))
return { stage: S, reviews: out.filter(Boolean) }
