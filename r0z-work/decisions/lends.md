# LENDS: decisions of the coordinator and the user (after design review 1)

Reviews: /home/user/weft-work/lends/design-review.json (both GO-WITH-CHANGES). Every change and
probe in them is required unless you show it is wrong. Review programs: /home/user/weft-work/lends/review/.

Scope of LENDS (one stage, on top of C10 dc4f80c):
- C1 (depth >= 1 code of a caller lends only what it can change by itself), with the review fixes:
  - "exposed"/data defined BY TYPE, not by reach_fns: an argument whose type can hold a reference
    gives its data places even when it also holds a function value (tuple (fn(), &Vec), &S with a
    fn field, Option of that tuple: r04, r08, r15, e1, i2 must stay rejected).
  - Held places: the pointees of references stored behind a reference argument go into
    Run::args / exposed at depth >= 1 (closes m3, m4, m5 of main; m3b reader twin: the old
    pipeline rejects it too -> ledger new-fp reason_class stricter, signed by reviewers).
  - USER DECISION: generic by-value T (g3, g4, r06, r06d, r07, r14): PRECISE: instantiate T at
    the call site. T = &Vec acts like &Vec; T = u64 (no reference) lends nothing. The verdict of
    each generic form = the verdict of its concrete twin. Where T is not known at the call site
    (a T of the enclosing generic function with no instance), fail closed (treat as able to hold
    references, or refuse).
  - No lost diagnostic: n1 (main's W0301 through M, predicted LOST after C1) must keep its W0301
    or an equal error for the fault; each of the 40-75 rows with changed diagnostic lines must be
    checked: a changed row where a true error is lost blocks.
- NOT in LENDS:
  - USER DECISION: C2 -> the PRECISE C2' (new summary part: the places a run's values give back,
    and the references the body keeps across a run; the caller checks its own changes against
    them through the existing W0312 path). Closes t3, u3; u2 stays clean. Its own stage C2P
    after LENDS, before R3. Write its outline in /home/user/weft-work/lends/design-c2p.md.
  - n3 (rc group changed through a caller's handle): stage RC (group by type).
  - t4, r15b and c10/review/g/k01, k03, k04 (FPs on main): precision stage CALLERREAD.
- Rules: no "pre-existing" class; list every hole and FP found with its smallest program.

# After design review 2 (design-review-v2.json: redteam GO-WITH-CHANGES, evidence NO-GO), coordinator

LENDS is split into stages, in this order of merge:
1. ALIASRUN (new, before LENDS): the caller-side W0312 for runs of the caller's own known values.
   A change that a value of the call node makes through a place the callee gives it (by the
   callee parameter that gave it: provenance per parameter, not all places of the run) is a
   call_mut at the CALL node, so alias_conflict with the other call_args fires. Fixes rt07 (main
   in scope accepts, old W0312, faults), rt04, rt06 (held, depth 0, both accept, fault), m3, m5,
   rt09h. Reader twins must stay clean (or keep the old pipeline's verdict). Measure every new
   W0312 row with evcmp against the old pipeline. C1 of LENDS relies on it (rt09, rt09h).
2. LENDS (C1): exposed by type and held places (m4); the give-back test uses the summary of the
   round plus the monotone union join of exposed and the worklist (drop the clause "in the
   component of the body"; keep Err as gives-back; unit test: self-form closure k01 with empty
   exposed at the fixpoint); Apps::modes / fresh key includes exposed (rt11); DROP 2.6.8
   (depth-0 data_places by type: closes nothing, rejects v2_d0tup_ok). All review changes and
   probes of round 2 that belong to C1.
3. GENERIC (new, after LENDS or independent if it does not touch the same code): C0 precise
   instantiation of T at the call site, WITHOUT C0 point 2 (code_of_caller lending a T param in
   the body: it rejects T = u64 forks). Covers g3, g4, r06, r06d, r07, r14, g10, gr1 (&T held),
   ex1 (generic extern), gret (a result T held across another run: main accepts, old rejects,
   faults; the deferred `holds` part), impl methods rt14, rt15 (targs order), exposed_if kept
   for a T of the caller. Question for its designer: the generic fork with T = &Vec where BOTH
   branches run k(x) (a real race?): if main accepts it and it faults, it is a hole and the
   stage must check W0403 at the instantiation; if no form faults, record the difference with
   the concrete twin as a precision note. Also v2_tp1g_ok (FP of main: W0301 on a generic body
   with T = u64; old accepts).
4. C2P (after LENDS): one joint design with the RCODE root fix (#101 P1..P5): C2P Run::kept and
   RCODE Run::held are the same part (live references across a run). Add rt12 (give-back of a
   frame place) and rt10n (forwarded value). --lib: treat like the other caller obligations (no
   extra lend; the client's check sees the summary): NOT a new rule. Its design review must
   confirm that the client side is sound.

# After the v3 designs (coordinator)
- a02 class (ALIASRUN: W0312 on a clean program with no live reference; old accepts; main's own
  direct twin a02d already gets W0312): accept as new-fp reason_class stricter, signed by
  reviewers (W0312 ignores liveness; the live form rt04 faults).
- g4r, g10e (GENERIC: the verdict of the concrete twin): new-fp stricter, signed.
- fk5 (one writer, no fault; concrete twin W0403): do NOT add W0403 at the instantiation (it would
  reject a clean program). Record the concrete twin's W0403 as a precision gap (CALLERREAD list).
- v2_tp1g_ok: CALLERREAD (not generic).

# After LENDS design round 3 (design-review-v3.json: both GO-WITH-CHANGES; design rounds done)
Required for the builder (all changes and probes of both round-3 reviews), plus:
- callgraph::infer closure-summary staleness: a changed closure summary counts as growth of its
  maker (callers re-run); join or prove monotone. Closes main's order-dependent hole s2b/s2c and
  keeps s1/s1b/s1c rejected. In LENDS.
- ALIASRUN gets the arm for code of the caller (Param, Capture, ParamResult, Unknown values):
  exposed data places by position get call_mut(call node, q, root of the giving param).
  p1, p2, al1, al2, t1, t2 must be rejected. Their reader twins p2r, al1r get W0312 = the old
  pipeline's verdict: new-fp stricter ("matches old"), signed. A precise pass-up of alias
  obligations is a precision follow-up (CALLERREAD list).
- m4r: new-fp stricter (old rejects), signed.
- Held places transitive to SIG_PLACE_STEPS with a wildcard below; h2 (nested) and h1 (depth 0,
  both pipelines) both close in LENDS.
- lostdiag: the 4 required changes (reason or fault witness per dropped old line; same error
  class at the fault place; compare final verdicts; review programs in the probe list).
- The ~14 pending rows (n09, n18, k series, r10c) go from in-scope FP to the fallback (clean in
  old): accepted (user-visible FP gone). New stage SELFREF (C10 R-SELF-PLAIN with reference
  parameters, NESTED_TASK_RUN) brings them back into scope; it is on the R0z list.

# USER DECISION 2026-11-28 (ALIASRUN "matches old" class): PRECISE ONLY
No stage may reject a clean program that main accepts only because the old pipeline also gives
W0312 (r04r, a01, r13, r22, r24, p2r, al1r) or because it is "stricter" with no live reference
(a02 class). ALIASRUN is built with the PRECISE pass-up obligation ("must not change" mark per
argument position, = C2P's Run::kept = RCODE's Run::held). So ALIASRUN joins the joint design
C2P + RCODE root fix (+ ALIASRUN). LENDS depends on it (rt09, rt09h, p1, al2), so LENDS builds
after it. Coordinator: the same holds for m3b, m4r (held reader twins; old rejects): they must stay
clean. g4r/g10e (generic = its concrete twin, which main itself rejects) are not this class.
