# Coordinator state (this session)

Branch to push: claude/optimistic-ramanujan-wd0rdk (== main 565a57e at start). PR #110 merged.
Work dir: /home/user/weft-work; worktrees: /home/user/weft-wt/<stage> (branch wt/<stage>).
Briefs: /home/user/weft-work/briefs/{scout-common,builder-common,census2}.md
Design review workflow script:
/root/.claude/projects/-home-user-weft/77edf4bd-c873-5559-acc9-985fb8edd249/workflows/scripts/design-review-wf_dc416abe-651.js
Helper: /home/user/weft-work/bin/{slot,slot-all,mkwt,dr}

## Agents (SendMessage ids)
NOTE 2026-11-26 ~09:00Z: Fable subagents hit a rate limit (resets Nov 27 09:00Z); resumed
agents keep their old model and fail. The session model is now Opus 5.5. All old agent ids
below are DEAD for a day. New builders (model opus) take over from disk with
/home/user/weft-work/briefs/takeover.md and /home/user/weft-work/decisions/<stage>.md.
New ids:
- i94  a065dff6436a11dce  COMMITTED 345020d on wt/i94 (verified by me: src hash = BUILT_FROM, 139 src lines). Review round 1: wf_d7d43138-ee0 (build-review script)
- c16  a4893e871cf33b595  takeover builder
- q01  adf245ae579104c19  takeover builder
- c10  ac99a974bb9b99517  takeover builder (step 0 was 21/22 ok; s09 times out: investigate)
- nref aa2a14d560cdaeaef  takeover builder
- oracle ac32462342a4f9a34  builder of O96 (then O95, O97 part 1 after the O97 review), wt/oracle
- z3b, z6c: takeover builders NOT started yet (decisions written)
Old (dead) ids: z3b a4c9bc3a18ae3eddf, z6c a75bb48bbc302d233, q01 ac68daafc63ac983a,
rcode af722a2552a06567b, c16 a6a7cd378154675b7, c10 a1ee29381fda921eb, nref a287561c7950c82d9,
i94 a10075f0d715f29f1, z4c a419fd6d89c93f698, o95 a6b0c84d6645cc0b3, o96 a4183ff24c6389321,
o97 ad01363055b8e2d38.
Design reviews: o96 resumed (wf_de773f45-18b), o95 resumed (wf_f959a322-7c9); o97 (wf_49f403ef-aaa)
and p101 (wf_43421aee-a50) failed, not resumed yet.
Z4C: second review done (z4c/design-review-v2.json): R-A5' cannot be built as written (refuses
rows 86/87; a stated-row route of #95 through a field). DECISION: path A: Z4C-a builds AFTER O95
with no static A5 rule, and after O95b (A4 wait of a copied clause frame by location).
O97B (cause B: in-scope hole nr2_bad, confirmed by hand on main) design NOT written (scout died).

## Facts measured here
- main t1 gates: 0 blockers, 0 sigdiff no-entry, 0 fact-oracle failures (/home/user/weft-work/main/gates/t1)
- tier-2 oracle run: 16 min with 2 workers; cache of main: /home/user/weft-work/main/gate-cache/oracle-ir.tsv
- tier-1 census main: 352 fallbacks (/home/user/weft-work/main/census/t1.tsv); classified: /home/user/weft-work/census2/out-*.{tsv,md}
  197 CLEAN / 49 OLDMISS / 94 REJ in the 340 refusal probes, ~75 named refusals.
- full tier-2 census main (all 57393 files, 31 min): /home/user/weft-work/main/census/t2-all.tsv: exactly 6 fallbacks (p25005, p148, gen3_18180 = NREF; c10 = C10; fd2_v2, fd2_v3 = Z4C) and 6 TIMEOUT (all_2, all_4, all_8, stored_vec_800, c8000, h8000). So the short list was complete.

## Decisions for the user (collect; present together)
1. END-GAME: 352 fallbacks, ~75 refusal classes. Options: support all / stated limit (new W code, ADR) / middle path. My lean: middle.
2. RCODE: narrow stage (17 conditions, thin mid, 2 hand probes) on hold vs root fix of #101. I held it and started the root-fix design.
3. Q01: D3 rejects run-time-value twins (r02_a12_cond_ok, s02) that main accepts via fallback: ship rule says correct; shown in PR.
4. Z3b: e4_a02_clear_other (clean by index value) gets W0301: exception or blocker? (await review)
5. lost-clean signatures: NREF rows 28, 29; C16 v17/once class; RCODE k05 (on hold).
6. Tier-2 edge time-outs at the baseline: a limit each file meets alone, or known-unknown rows.
7. Dead-capability perform served by an outer handler (K5 class): never full facts; needs a rule before R3.
8. Form D of #94 (closure in kept cell of ended frame shared across multi copies, both engines): issue to file.
9. #95 is live on main: clean in-scope programs fail the fact oracle (t4d, x4d, ...). O95 designs the oracle fix.

## Holes open in scope on main found today (verify, then record on #78 / new issues)
- census D: R-VARG sibling with a literal task (data race, 0 errors); rc form `let r=&c.w[0]; h(); print(r)` dangling.
- census C: `fn par(h: fn()) -> fn() { h(); h }` then k(): moved value; sim.run + spawn(h) + h() once value.
- census G: R-ESCAPE root: closure with scope capability leaves the function with one write of f.
- rcode: p/e1b, e1c (both pipelines accept, fault); fo12; c02_direct_task_bad.
- nref review: callee spawns fn arg and uses rc handle arg; callee holds ref from arg across its task; local closure with ref param spawns arg.
- c10: u_b6_once_bad, u_c5, u_c6 (lost W0502 two-level form).
- z6c: found/c08_callee_makes_ok is FP-IR on main in scope (precision, #79/#91); bad twin oldmiss.
- c16: c1_spawn_nested (miss of the fallback).

## Integration plan
Order: i94 first; then stages rebase onto the integration branch one by one (builder rebases its own commit),
regenerate gate pins, full gates on the combined head; push; PR; subscribe; check-ins.

## USER DECISIONS (2026-11-26, AskUserQuestion)
- DEADCAP: a perform through a capability whose handler ended is a RUN-TIME FAULT (ADR needed). Q01: K5 goes ("no K5").
- RC: group by type (class `stricter` for a different Rc<T> object of the same type).
- ONCE: accept W0502 on exclusive branches (count runs per value).
- W0705: extend W0705 to fields, tuples, enum payloads, Vec elements (ADR 0002 steps 1-8).
- Earlier: "There are no preexisting issues": every hole found is fixed by this work.

## 2026-11-27 15:50Z: second container restart; Opus weekly limit had stopped the takeover builders;
reset at 09:00Z. Resumed all (c16, q01, nref, c10, oracle) by SendMessage.
Build-review workflow script: /root/.claude/projects/-home-user-weft/77edf4bd-c873-5559-acc9-985fb8edd249/workflows/scripts/build-review-wf_d7d43138-ee0.js
O97B design review done (o97b/design-review.json): GO-WITH-CHANGES, 10 blockers (predicted/confirmed): needs design v2 (via_only, result run, made-closure in run frame, handled limited to item/code apps, no served_at of caller node, aggregates W0705 per user decision). Not yet sent back to a designer.
- O97B design v2 written (3 commits: part 0 W0705 extension (user decision) + row_bounds; part 1 Run::handled; part 2 destinations). Second design review: wf_fdcc5914-0d9. Follow-up stage P-OP (per-operation performs/handled) designed in outline (fixes s5b, s5c, r09 FPs).
- NEW STAGE NEEDED (from O97B leftovers): GROUPC-F18-AGG: lift the group-C F18 refusal for value aggregates (tuples holding a function value), closes f04.
- 2026-11-27 17:40Z: I94 PUSHED. PR madmax983/weft#111 (branch claude/optimistic-ramanujan-wd0rdk = 345020d). Subscribed. Check-in trig_01Qx9AEVjmRcxgq1fvw1uaJ8 (18:31Z).
  Review round 1: both SHIP. Form D is a confirmed HOLE (d02, d04 in i94/rev1/sr/): needs FORMD fix stage (user decision on the option pending; my lean: copy the kept cells, semantics 8.4).
- C10 committed 4769a4c but sent back: moved s11 (lost-fault) and n09_ok (new-fp) out of the gate; told to restore them, add R-SELF-ONCE, fix n09_ok, rerun everything.
- USER DECISIONS 2026-11-27: W0705 counts ROW performs only (also at direct arguments); checked at ALL DEPTHS (params deep, results, fields, payloads, Vec elems, perform args, resume values).
- O97B: v3 requested; part 0 is its own stage W0705X (own PR).
- USER DECISION 2026-11-27: r09 (path-insensitive handled) and U1 (open-row param under a local handler, inferred lacks-E bound) are CLOSED NOW: two extra stages before R3 (PATHH size L+, LACKS size L). Not stated limits.
- O97B design round 3 (o97b/design-review-v3.json): both GO-WITH-CHANGES; changes: skip inferred type-argument rows (only declaration-written rows; also fixes main's g1/g3 FP), Unknown values carry the widened row (precise) else count every effect, Param path, Capture/ParamResult apps, Made/Unknown routed like direct run, value_dests in Frames for all 3 loops. Design rounds done (3): builder takes these as required changes.
- BUILT, not reviewed: C16 427156a (wt/c16; lost-clean l01 unsigned); NREF 644854c (wt/nref; row 29 does NOT close (R-AGAIN); lost-clean p25005+a10 unsigned); Q01 c3cfe58 (wt/q01; q12/q13 new-fp moved to test data).
- NREF review round 1: BOTH BLOCK (R-NKINNER value-callee branch: spawner closure k(h) with a loan: held to HOLE). Sent back (fix: refuse value callees with value_task_args unless resolved+plain). lost-clean p25005+a10 signed by both reviewers (valid only if p25005 still in scope after fix). New stage R29 (precise R-AGAIN for nested slots) closes tier-2 row 29. New #78 form (spawner closure holds a loan across its task of an interface value): needs its own fix stage.
- PR #111: CI green, mergeable clean (20:16Z). Next check-in trig_01JH2ViMVVeo3e4Qus89XbaF (00:17Z).
- C10: the two main FPs (n09_ref_param_ok, n18_method_self) have one root: effect-row `lends` (sig::build, effect_lends for Async) applied in the recursive self form. NEW STAGE LENDS (design + review first; open question: can a library install a handler?). Probes moved to /home/user/weft-work/lends/p/ with README. C10 amend in progress (doc), then review round 1.
- PR #111 MERGED (squash) as a52814d at 21:17Z. Branch: merged a52814d into it (8b690b1, tree = main), pushed (no force; reset was refused by the permission classifier). USER: "I'll merge commit from now on" (merge commits, not squash).
- Next stages rebase onto a52814d (main). Each stage that rebases on I94 must regenerate the oracle caches (interp hash).
- w0705x acf925dc36cdc616a  BUILDING on a52814d (wt/w0705x); decisions/w0705x.md
- C16 review round 1: both SHIP-WITH-FIXES. MUST-FIX confirmed hole: R-WERR took the view with no error when the old pipeline rejects (k01, k02: held to HOLE). Decision: agreement guard (view verdict must agree with old). l01 lost-clean no longer needed. Sent back with rebase onto a52814d.
- All builders told to rebase onto a52814d; main binaries at a52814d built once into /home/user/weft-work/main2/bin (TREES file when done).
- USER DECISION 2026-11-27: a new-fp row whose ledger entry has reason_class `stricter` AND a reviewer's signed_by does NOT count toward the 0.1% new-fp share (precision new-fps still count). Built as a separate gate commit (weft-gate report.rs + test + plan note) in wt/q01, first.
- Q01 review round 1: both SHIP-WITH-FIXES. MUST-FIX: FP class (iii) (rest of handled body always aborts past the handler: a01, a09, a19, a25 FP-IR) -> narrow refusal. q30-q32 -> gate probes, signed lost-clean (both sign). q12/q13 (+b) -> gate probes, new-fp stricter, signed.
- main binaries at a52814d: /home/user/weft-work/main2/bin/{weft-main,weft-gate-main}
- 2026-11-28: C16 round-1 fixes DONE: 2a5fce0 on wt/c16 (parent a52814d), BUILT_FROM verified 90c18d95. Review round 2: wf_22d282e9-8ec (build-review script now takes args.base, args.mainbins; default a52814d / main2).
- main2 tier-2 cache being built: /home/user/weft-work/main2/gate-cache (done marker main2/gates/t2/t2.done), bg task bouaouj0s.
- z3b takeover 2: adc7062eefdd64256 (base a52814d). z6c takeover 2: a2aa1e68ed55b4c8d (base wt/c16 2a5fce0).
- C10 DONE rebased: dc4f80c (wt/c10, parent a52814d), BUILT_FROM verified adb7205c. Review round 1: wf_937969b7-0ef.
- LENDS design scout: a93ecfaeeec7f1b62 (/home/user/weft-work/lends/design.md), builds on C10.
- LENDS design done (lends/design.md): real cause is mechanism M (code of a caller at depth>=1 lends env-only places; transfer.rs ~6125), not effect_lends(Async). Option C (C1 depth>=1; C2 depth 0 closes NEW in-scope holes of main t3 data race, u3 freed-cell read; C2 rejects reader twin u2 main accepts -> possible user decision). Also FPs k09,k10,k13 (flat, in scope main); c10/review/g/k01,k03 FPs need own precision stage. Design review: wf_49df10e1-0fe (design-review script now has base a52814d, main2, no pre-existing rule).
- NOTE: c10/gaps.md attribution of n09 to effect_lends(Async) is wrong (Async lends nothing).
- USER DECISIONS 2026-11-28 (LENDS): C2 -> PRECISE C2' (new summary part: places run values give back + refs the body keeps across a run; caller checks its changes via W0312 path; closes t3, u3; u2 stays clean). Own stage after LENDS C1, before R3 (name LENDS-R / C2P).
  Generic T hole (g3, g4, r06, r06d, r07, r14): PRECISE: instantiate T at the call site (T=&Vec acts like &Vec; T=u64 lends nothing).
  Coordinator: held places (m3, m4, m5) fixed in LENDS (m3b reader twin: old pipeline rejects too -> new-fp stricter signed). rc-group hole n3 -> RC stage (group by type). t4, r15b FPs on main -> precision stage CALLERREAD with c10/g/k01,k03,k04.
- main2 tier-2 cache DONE: /home/user/weft-work/main2/gate-cache/oracle-ir.tsv (57393 rows), report main2/gates/t2/report-t2.md: 0 blockers. Z3b may copy it.
- LENDS design v2 requested from a93ecfaeeec7f1b62 (decisions/lends.md); also design-c2p.md outline.
- C16 review round 2 (rev2-review.json): both SHIP-WITH-FIXES. MUST-FIX: both-reject view replaces old errors (d01, d02, d03, d05, m01: lost true diagnostic / FP shown). Fix: take view in both-reject only if errors equal old by code+line. Sent back to a4893e871cf33b595. New w03-family forms g04, e01, e02 (view right, guard discards). Z6C told to compose with the new guard and rebase later.
- LENDS design v2 written (size M+, ~220 lines); C2P outline lends/design-c2p.md (open: --lib exported fn conservative lend = stated limit?). Design review round 2: wf_d25b806d-64b. v1 review saved as design-review-v1.json.
- LENDS design round 2 (design-review-v2.json): split into ALIASRUN (caller-side W0312, before LENDS; main hole rt07 etc.), LENDS C1, GENERIC (C0 w/o point 2), C2P joint with RCODE root fix. No user decision needed (--lib: no extra lend, consistent with caller obligations). Designer a93ecfaeeec7f1b62 writing aliasrun/design.md, lends v3, generic/design.md.
- v3 designs written: aliasrun/design.md (L-), lends v3 (L), generic/design.md (L), c2p outline. Design reviews: launching.
- Design reviews running: aliasrun r1 wf_2551cb3e-e5b, generic r1 wf_6abe613d-a41, lends r3 wf_a89c02a9-e7b (dr overwrites design-review.json: v1, v2 copies kept).
- LENDS design round 3 done (design-review-v3.json). Waiting for aliasrun r1 + generic r1 before sending designs to builders.
- ALIASRUN design review r1 (aliasrun/design-review-v1.json): both GO-WITH-CHANGES; 3 blockers each (task-run skipped r26/a08; depth>=1 provenance root; sigma narrowing loses facts; Apps::modes key; caller_muts too wide/narrow; middle frame r04/r19; r24).
- USER DECISION 2026-11-28: "matches old" class -> PRECISE ONLY. ALIASRUN joins the joint design C2P + RCODE root fix (Run::kept/held = must-not-change obligation per position). LENDS after it. a02, m3b, m4r also must stay clean.
- 2026-11-28: worker process restarted (check which agents survive).
