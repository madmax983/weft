/-
Weft Track M, stage M10 part 2 (step 2d.4): the quantum loop and the scheduler with N
tasks. This part comes after the call of `sim.clock.advance` (`Advance`), because a
step of the quantum loop can be that call (stage V).
-/
import Weft.Safety.Advance
import Weft.Safety.ForkWait

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The state in the loop of a quantum of task `c`: the task runs, or the quantum ended
with a `sleep` or with the end of the task, or the task starts the unwinding of `FreshW`,
whose first step can wait for children (U5g.3, P6). -/
def QState (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (c : Nat) (s : State) : Prop :=
  (RunInv env tys B ann s ∧ s.cur = c) ∨
    (SchedN env tys B ann s ∧ (s.flow = .block ∨ s.flow = .done)) ∨
    (RunBase env tys B ann s ∧ FreshW env tys B ann s ∧ s.flow = .cont ∧ s.cur = c)

/-- A block of the running task at its `fork` mark gives the scheduler invariant: the
task waits for the scope of the fork, which it owns, and a task of the fork is not done
(stage FK). -/
theorem sched_after_fwait {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : RunInv env tys B ann s)
    (hF : ForkTop env tys B ann s) (hnf : NoFresh s) (sid : Nat) (ts : List Nat) (he : HEnv)
    (fs : List SFrame) (hfr : s.frames = .fork sid ts he :: fs) (hnd : ¬ TsDone s ts) :
    SchedN env tys B ann (waitedState s sid) ∧ (waitedState s sid).flow = .block := by
  have hown := forkTop_own hF
  refine sched_blk h.toRunBase (.scope sid) (.inl hnf) (OwnInvF.of_own' hown.1 (forkTop_allCode hF).flat)
    hown.2 (by intro e; cases e)
    (fun t hwk e => .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, ⟨sid, rfl⟩, rfl, hwk,
      forkTop_seq hF e⟩))))))))
    ?_ (fun _ e => by cases e) (fun _ e => by cases e)
  rintro _ e; cases e
  obtain ⟨sid', ts', g, fs', hfr', -, hsc, -, -, -, hkd⟩ := hF
  rw [hfr] at hfr'
  simp only [List.cons.injEq, SFrame.fork.injEq] at hfr'
  obtain ⟨⟨rfl, rfl, -⟩, -⟩ := hfr'
  obtain ⟨sc, h1, h2, -⟩ := hsc
  obtain ⟨sc0, e0, hts⟩ := hkd
  rw [h1] at e0; cases e0
  exact ⟨sc, h1, h2, fun hcd => hnd fun c hc tc htc => hcd c (hts c hc) tc htc⟩

/-- `Clr` of one task, then of a list, is `Clr` of the list with the task in front. -/
theorem Clr.cons {t : Nat} {ts : List Nat} {s s1 s2 : State} (h1 : Clr [t] s s1)
    (h2 : Clr ts s1 s2) : Clr (t :: ts) s s2 := by
  obtain ⟨hr1, hz1, g1, hm1, hg1⟩ := h1
  obtain ⟨hr2, hz2, g2, hm2, hg2⟩ := h2
  refine ⟨by rw [hr1] at hr2; exact hr2, hz2.trans hz1, fun k u => g2 k (g1 k u),
    ⟨fun k => ?_, fun k u => (hm2.st _ _).trans (hm1.st _ _), fun k u => (hm2.wait _ _).trans (hm1.wait _ _),
      fun k u => (hm2.waitSeq _ _).trans (hm1.waitSeq _ _)⟩, fun k u => ?_⟩
  · rw [hm2.get, hm1.get]; cases s.tasks[k]? <;> rfl
  · rcases hg1 k u with e1 | ⟨m1, e1⟩ <;> rcases hg2 k (g1 k u) with e2 | ⟨m2, e2⟩
    · exact .inl (e2.trans e1)
    · exact .inr ⟨by simp [m2], (show g2 k (g1 k u) = _ by rw [e2, e1])⟩
    · exact .inr ⟨by simpa using .inl (List.mem_singleton.mp m1), (show g2 k (g1 k u) = _ by rw [e2, e1])⟩
    · exact .inr ⟨by simp [m2], (show g2 k (g1 k u) = _ by rw [e2, e1])⟩

/-- The loop of a `fork` mark over the results of its tasks, when each result of a value
is the unit (stage FK): the loop gives a unit for each task and clears the results. -/
theorem run_forkVals {β : Type} (F : Nat → List Val → M (ForInStep (List Val)))
    (hF : ∀ (t : Nat) (s : State) (x : Weft.Sem.Task) (acc : List Val), s.tasks[t]? = some x →
      (∀ v, x.result = some (.ok v) → v = .unit) →
      ∃ s1, StateT.run (ExceptT.run (F t acc)) s = (.ok (.yield (acc ++ [.unit])), s1) ∧ Clr [t] s s1)
    (k : List Val → M β) :
    ∀ (ts : List Nat) (s : State) (acc : List Val), (∀ t ∈ ts, ∃ x : Weft.Sem.Task,
      s.tasks[t]? = some x ∧ ∀ v, x.result = some (.ok v) → v = .unit) →
    ∃ s', StateT.run (ExceptT.run (forIn ts acc F >>= k)) s =
      StateT.run (ExceptT.run (k (acc ++ ts.map fun _ => .unit))) s' ∧ Clr ts s s'
  | [], s, acc, _ => ⟨s, by simp only [List.forIn_nil, run_bind, run_pure, List.map_nil,
      List.append_nil], rfl, rfl, _, ⟨fun k => by cases s.tasks[k]? <;> rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => .inl rfl⟩
  | t :: ts, s, acc, h => by
    obtain ⟨x, hx, hv⟩ := h t (by simp)
    obtain ⟨s1, h1, hC1⟩ := hF t s x acc hx hv
    obtain ⟨s2, h2, hC2⟩ := run_forkVals F hF k ts s1 (acc ++ [.unit]) fun u hu => by
      obtain ⟨y, hy, hv⟩ := h u (by simp [hu])
      obtain ⟨-, -, g1, hm1, hg1⟩ := hC1
      refine ⟨g1 u y, by rw [hm1.get, hy]; rfl, fun v e => ?_⟩
      rcases hg1 u y with e1 | ⟨-, e1⟩
      · exact hv v (by rw [← e1]; exact e)
      · rw [e1] at e; cases e
    refine ⟨s2, ?_, hC1.cons hC2⟩
    rw [List.forIn_cons]
    simp only [run_bind, h1] at h2 ⊢
    simpa using h2

/-- The run of the `fork` mark when each task is done and the scope has no failure and no
fan (stage FK): the loop over the results gives a unit for each task, then the tuple goes to
the frame below the mark. -/
theorem run_forkStep_ok (env : Env) (s : State) (sid : Nat) (ts : List Nat) (g : Frame)
    (fs : List SFrame) (hfr : s.frames = .fork sid ts g.henv :: .code g :: fs) (hd : TsDone s ts)
    (sc : ScopeRec) (hsc : s.scopes[sid]? = some sc) (hfm : sc.failure = none)
    (hfan : sc.fan = none) (hres : ∀ t ∈ ts, ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧
      ∀ v, x.result = some (.ok v) → v = .unit) :
    ∃ s', StateT.run (ExceptT.run (forkStep env)) s =
      StateT.run (ExceptT.run (deliver env (.tuple (ts.map fun _ => .unit)))) s' ∧
      Clr ts { s with frames := .code g :: fs } s' := by
  unfold forkStep
  simp only [run_bind, run_get, hfr, List.head?_cons, run_allM_isDone, ts_isDone hd, ↓reduceIte,
    run_pop s _ _ hfr]
  simp only [hsc, hfm, hfan]
  refine run_forkVals _ (fun t s x acc hx hv => ?_) _ ts _ [] hres
  unfold taskOf
  simp only [run_bind, run_get, hx, run_pure]
  split
  · rename_i v hr
    rw [hv v hr]
    simp only [setTask, run_bind, run_modify, run_pure]
    refine ⟨_, rfl, rfl, by simp, fun k u => if t = k then { u with result := none } else u,
      ⟨fun k => ?_, fun k u => ?_, fun k u => ?_, fun k u => ?_⟩, fun k u => ?_⟩
    · show (s.tasks.modify t _)[k]? = _
      rw [Array.getElem?_modify]; split
      · rfl
      · cases s.tasks[k]? <;> rfl
    · split <;> rfl
    · split <;> rfl
    · split <;> rfl
    · by_cases e : t = k
      · exact .inr ⟨by simp [e], by simp [e]⟩
      · exact .inl (by simp [e])
  · exact ⟨s, rfl, rfl, rfl, _, ⟨fun k => by cases s.tasks[k]? <;> rfl, fun _ _ => rfl,
      fun _ _ => rfl, fun _ _ => rfl⟩, fun _ _ => .inl rfl⟩

/-- The deliver of the tuple of a `fork` to the frame `g` below the mark (stage FK): what
the other tasks see. The step pops the mark and changes one cell of `g`. -/
theorem othersStep_forkDeliv {Q s4 : State} {sid : Nat} {ts : List Nat} {h : HEnv} {g : Frame}
    {fs : List SFrame} (hQf : Q.frames = .fork sid ts h :: .code g :: fs)
    (hDO : DelivOut g fs { Q with frames := .code g :: fs } s4) (hO : Others Q) (hown : OwnInv Q) :
    OthersStep Q s4 ∧ CalmP Q s4 := by
  obtain ⟨hcD, hk4, hc4, hl4, -, ⟨g', hfr4, hcg⟩, l0, b, hb0, hb4⟩ := hDO
  have hcp : CalmP Q s4 := CalmP.trans hcD (calm_same rfl rfl)
  have hgQ : SFrame.code g ∈ Q.frames ++ contFrames Q := by rw [hQf]; simp
  have hbc : IsCell Q b := .inl ⟨.code g, by rw [hQf]; simp, l0, ownCell_cellOf hb0⟩
  have hkeep : ∀ a, a ≠ b → Keeps Q s4 a := fun a e => .inl (hb4 a e)
  refine ⟨⟨fun w hw _ l a ha => ?_, fun w hw l a ha => ?_,
    bgKeep_of_calmP (fun a hca => ⟨hkeep a ?_, by rw [hc4]; exact hca⟩) hcp,
    markFrom_sub (fun w hw => ?_) (fun x hx => .inl (by rw [hcp.expired]; exact hx))⟩, hcp⟩
  · have hab : a ≠ b := by
      rintro rfl
      exact (hO w hw l a ha).2 (.code g) hgQ l0 (ownCell_cellOf hb0)
    have hca : IsCell Q a := .inr ⟨w, List.mem_append_right _ hw, l, ha⟩
    refine ⟨hkeep a hab, by rw [hk4], linKeepAt_of_eq hl4, fun b' hb' => hkeep b' ?_⟩
    rintro rfl
    exact (hown.out a b' hca hb').1 hbc
  · rw [hfr4, hcp.conts.frames] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · refine .inl ⟨.code g, hgQ, l, ?_⟩
        rw [cellOf_code] at ha ⊢; rw [← hcg]; exact ha
      · exact .inl ⟨w, by rw [hQf]; simp [hw], l, ha⟩
    · exact .inl ⟨w, List.mem_append_right _ hw, l, ha⟩
  · rintro rfl
    have := hown.capC _ hbc
    rw [this] at hca; cases hca
  · rw [hfr4, hcp.conts.frames] at hw
    rcases List.mem_append.mp hw with hw | hw
    · rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl rfl
      · exact .inr (by rw [hQf]; simp [hw])
    · exact .inr (List.mem_append_right _ hw)

/-- A step of a task at its `fork` mark when each task of the fork is done keeps
`ParKeepAll` (stage C2): no task of the fork waits. -/
theorem parKeepAll_of_tsDone {s s' : State} {sid : Nat} {ts : List Nat} {h : HEnv}
    {rest : List SFrame} (hfr : s.frames = .fork sid ts h :: rest) (hd : TsDone s ts) :
    ParKeepAll s s' := by
  intro j t _ ht hst sid0 hp _
  rw [hfr] at hp
  cases hp with
  | top hj => exact absurd (hd j hj t ht) hst

/-- `Clr` keeps `TsDone`: it changes only the results. -/
theorem Clr.tsDone {ts us : List Nat} {s s' : State} (h : Clr us s s') (hd : TsDone s ts) :
    TsDone s' ts := by
  obtain ⟨g, hm, -⟩ := h.rcd
  intro c hc tc htc
  obtain ⟨u, hu, rfl⟩ := hm.back htc
  rw [hm.st]; exact hd c hc u hu

/-- A step of a task at its `fork` mark when each task of the fork is done (stage FK):
no UB, and the invariant of the running task holds after it. With a failure of the scope
that the task did not see, the unwinding of `fail` starts after the results of the tasks
go; else the frame below the mark gets the tuple of the results. -/
theorem fork_done_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) {s : State}
    (hR : RunInv env tys B ann s) (hfl : s.flow = .cont) (hF : ForkTop env tys B ann s)
    (hnf : NoFresh s) {sid : Nat} {ts : List Nat} {g : Frame} {fs : List SFrame}
    (hfr : s.frames = .fork sid ts g.henv :: .code g :: fs) (hd : TsDone s ts) :
    Safe (step env) s fun _ s' => RunInv env tys B ann s' ∧ s'.cur = s.cur := by
  obtain ⟨sid', ts', g', fs', hfr', hW, hcur, hC, hdj, hid, hkd⟩ := id hF
  rw [hfr] at hfr'
  simp only [List.cons.injEq, SFrame.fork.injEq, SFrame.code.injEq] at hfr'
  obtain ⟨⟨rfl, rfl, -⟩, rfl, rfl⟩ := hfr'
  obtain ⟨sc, hsc, how, hhe, hpr, hfan⟩ := hcur
  obtain ⟨-, -, -, -, -, bd, blk, c0, i0, sites, branches, l, n, u, ks, -, -, -, -, -, -, -,
    -, -, -, hFT, -⟩ := id hW
  -- The tasks of the fork are done children of the scope, with results of no linear value.
  have hkid : ∀ c ∈ ts, c ≠ s.cur ∧ ∃ x : Weft.Sem.Task, s.tasks[c]? = some x ∧
      x.scope ≠ none ∧ x.st = .done := by
    intro c hc
    obtain ⟨sc0, e0, hch⟩ := hkd
    rw [hsc] at e0; cases e0
    have hlt : sc.owner < c := (hR.scopes sid sc hsc).2 c (hch c hc)
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
    obtain ⟨x, hx, hxs, -⟩ := hFT.2.2 k c hk
    exact ⟨Nat.ne_of_gt (how ▸ hlt), x, hx, by rw [hxs]; simp, hd c hc x hx⟩
  unfold Safe
  rw [run_step_fork env s sid ts g.henv _ hfr]
  cases hfm : sc.failure with
  | some m =>
    rw [run_forkStep_fail env s sid ts g fs hfr hd sc hsc m hfm hpr]
    have hfS := fork_fail_mid hP hF hnf hR.oth (forkTop_own hF).2 hP.tyEq hR.scopes hfr hsc hfm
    have hsd := hfS.1.2.steady
    have hR2 := run_after_step hR.toRunBase hfl (.ofT hfS.1.1) hsd
      (others_ok hR.oth hfS.2 hsd).1 (others_ok hR.oth hfS.2 hsd).2.1
      (others_ok hR.oth hfS.2 hsd).2.2.1 (others_ok hR.oth hfS.2 hsd).2.2.2 (.inl rfl)
      (parKeepAll_of_tsDone hfr hd)
    have hU2 : UnwI env tys B ann (forkFailState s sid sc m g fs) :=
      hfS.1.1.elim (fun h => .inr (.inr (.inl h))) (fun h => .inr (.inr (.inr h)))
    obtain ⟨S3, h3, hC3⟩ := run_doneResults env ts (forkFailState s sid sc m g fs) fun c hc => by
      obtain ⟨hcc, x, hx, hxs, -⟩ := hkid c hc
      obtain ⟨x0, hx0, hok0, -⟩ := hR.task c (lt_of_getElem? hx) hcc
      rw [hx] at hx0; cases hx0
      refine ⟨x, hx, fun v e => ?_⟩
      rcases hok0.2.2.2.2 with h | h | h | ⟨⟨m, h⟩ | h, -⟩
      · exact absurd h hxs
      · rw [h] at e; cases e
      · exact h.2 v e
      · rw [h] at e; cases e
      · rw [h] at e; cases e
    have hR3 := runInv_clr hR2.toRunBase hfl hU2 hC3 hkid
    have hf3 : S3.frames = .unwind [] [] (.fail m g.henv) true [] :: .code g :: fs := by
      rw [hC3.rest]; rfl
    have e : StateT.run (ExceptT.run ((doneResults env ts >>= addToUnwind []) >>= fun _ => pure ()))
        (forkFailState s sid sc m g fs) = (.ok (), S3) := by
      simp only [run_bind, h3]
      unfold addToUnwind
      simp only [run_bind, run_get, hf3, run_modify, List.nil_append, List.append_nil, run_pure]
      rw [← hf3]
    rw [e]
    exact ⟨hR3, by rw [hC3.rest]; rfl⟩
  | none =>
    -- Each result of a value is the unit: the shape of each task is the unit.
    have hres : ∀ t ∈ ts, ∃ x : Weft.Sem.Task, s.tasks[t]? = some x ∧
        ∀ v, x.result = some (.ok v) → v = .unit := by
      intro c hc
      obtain ⟨hcc, x, hx, hxs, -⟩ := hkid c hc
      obtain ⟨x0, hx0, hok0, -⟩ := hR.task c (lt_of_getElem? hx) hcc
      rw [hx] at hx0; cases hx0
      refine ⟨x, hx, fun v e => ?_⟩
      obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hc
      obtain ⟨x1, hx1, -, hsh⟩ := hFT.2.2 k c hk
      rw [hx] at hx1; cases hx1
      have hkl : k < ks.length := by
        rw [← hFT.1]; exact (List.getElem?_eq_some_iff.mp hk).1
      have hku : ks[k]? = some .unit := by
        rw [List.getElem?_eq_getElem hkl, hFT.2.1 _ (List.getElem_mem hkl)]
      rw [hku] at hsh
      rcases hok0.2.2.2.2 with h | h | ⟨h, -⟩ | ⟨⟨m, h⟩ | h, -⟩
      · exact absurd h hxs
      · rw [h] at e; cases e
      · obtain ⟨v', hv', hvk⟩ := h .unit hsh
        rw [hv'] at e; cases e
        cases v <;> simp_all [ValOk]
      · rw [h] at e; cases e
      · rw [h] at e; cases e
    obtain ⟨S', e1, hClr⟩ := run_forkStep_ok env s sid ts g fs hfr hd sc hsc hfm hfan hres
    rw [e1]
    -- The state with the results cleared and the mark still on top.
    let Q : State := { s with tasks := S'.tasks }
    have hCQ : Clr ts s Q := by
      obtain ⟨gg, hm, hg⟩ := hClr.rcd
      exact ⟨rfl, hClr.size, gg, ⟨hm.get, hm.st, hm.wait, hm.waitSeq⟩, hg⟩
    have hQ : RunInv env tys B ann Q := runInv_clrG hR.toRunBase hfl hCQ
      (fun e => .ofFork (forkTop_seq hF e) (noFresh_seq hnf e)) hkid
    have hS' : S' = { Q with frames := .code g :: fs } := hClr.rest
    rw [hS']
    have hQf : Q.frames = .fork sid ts g.henv :: .code g :: fs := hfr
    have hFQ : ForkTop env tys B ann Q := forkTop_seq hF (hCQ.seq)
    obtain ⟨sidQ, tsQ, gQ, fsQ, hfrQ, hWQ, -, hCQ', hdQ, hidQ, -⟩ := id hFQ
    rw [hQf] at hfrQ
    simp only [List.cons.injEq, SFrame.fork.injEq, SFrame.code.injEq] at hfrQ
    obtain ⟨⟨rfl, rfl, -⟩, rfl, rfl⟩ := hfrQ
    have hownQ := forkTop_own hFQ
    have hnfQ : NoFresh Q := noFresh_seq hnf hCQ.seq
    have hown3 : OwnInv { Q with frames := .code g :: fs } :=
      own_sub hownQ.1 rfl rfl rfl (fun a ⟨w, hw, l, hl⟩ => ⟨w, by rw [hQf]; exact .tail _ hw, l, hl⟩)
        (linsUp_of_eq rfl) (contsSame_of_eq rfl rfl)
    have hW3 : ForkWaits env tys B ann { Q with frames := .code g :: fs } g fs sid ts :=
      forkWaits_keepP g fs sid ts hWQ (fun _ _ _ _ _ => ⟨keeps_refl _ _, rfl⟩)
        (fun _ h => ⟨keeps_refl _ _, h⟩) hownQ.2 hown3 (fun w hw => .inl hw)
        (fun _ _ _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _) (ScopesKeep.refl _)
    have hC3 : Chain env tys B ann { Q with frames := .code g :: fs } g.body g.henv fs :=
      chain_keep fs g.body g.henv hCQ' (fun _ _ _ _ _ => ⟨keeps_refl _ _, rfl⟩)
        (fun _ h => ⟨keeps_refl _ _, h⟩) hownQ.2 hown3 (fun w hw => .inl (.tail _ hw))
        (fun _ _ _ _ _ => linKeepAt_of_eq rfl) (Nat.le_refl _) (Nat.le_refl _) (fun _ _ h => h)
        (ScopesKeep.refl _) (fun h => h) (Nat.le_refl _)
    refine safe_mono _ _ _ _ (deliver_fork env tys B ann hP { Q with frames := .code g :: fs } g fs
      sid ts rfl hW3 hC3 (by rw [hQf] at hdQ; exact (List.pairwise_cons.mp hdQ).2) hown3
      hownQ.2 hidQ (hnfQ.keep (contsSame_of_eq rfl rfl)) hP.tyEq
      (fun b' hb' l b hc _ => ForkHeld.ne_run (s := Q) hQ.oth
        (List.mem_append_left _ (by rw [hQf]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)))
        ((cellOf_code g l b).mpr hc) hb')) ?_
    rintro _ s' ⟨s4, ⟨⟨h04, hnf4⟩, hPM4, hDO⟩, rfl⟩
    obtain ⟨hOS, hcp⟩ := othersStep_forkDeliv hQf hDO hQ.oth hownQ.1
    have hsd := hcp.steady
    refine ⟨run_after_step hQ.toRunBase hfl (.inl ⟨h04, hnf4⟩) hsd (others_ok hQ.oth hOS hsd).1
      (others_ok hQ.oth hOS hsd).2.1 (others_ok hQ.oth hOS hsd).2.2.1
      (others_ok hQ.oth hOS hsd).2.2.2 (.inr (.inl ⟨h04, hnf4, hPM4⟩))
      (parKeepAll_of_tsDone hQf (hCQ.tsDone hd)), ?_⟩
    exact congrArg (fun v => v.2.1) hcp.1

theorem quantumRoundN1 (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel c : Nat) (s : State)
    (hR : RunInv env tys B ann s) (hc : s.cur = c) :
    Safe (quantumRound env c fuel) s fun r s' =>
      (r = true → SchedN env tys B ann s') ∧ (r = false → QState env tys B ann c s') := by
  subst hc
  obtain ⟨t, ht, hok, hsus, hwk, hst⟩ := hR.run
  have hS := hR.stk
  obtain hfl | hpre := hR.fl
  · -- A step.
    have e : StateT.run (ExceptT.run (quantumRound env s.cur fuel)) s =
        StateT.run (ExceptT.run (if s.steps ≥ fuel then (throw Stop.fuel : M Bool) else
          (modify (tick) >>= fun _ => step env >>= fun _ => (pure false : M Bool)))) s := by
      unfold quantumRound
      simp only [run_bind, run_get, hfl]
      split <;> rfl
    refine (safe_congr _ _ s _ e).mpr ?_
    split
    · exact trivial
    refine safe_bind _ _ s _ (fun _ s1 => s1 = tick s)
      (safe_modify tick s (fun _ s1 => s1 = tick s) rfl) ?_
    rintro _ s1 rfl
    have hR1 := hR.ticked
    by_cases hsp : (StackInv0 env tys B ann (tick s) ∧ NoFresh (tick s)) ∧ AtSpawn env (tick s)
    · -- A `spawn` (M10 part 3).
      have hnft : ∀ j sid, ¬ ForkTopP j sid (tick s).frames := stackInv0_noForkTopP hsp.1.1
      refine safe_bind _ _ _ _ _ (spawn_step env tys B ann hP (tick s) hsp.1.1 hsp.1.2 hsp.2 t ht
        hok.2.2.1.1 hR1.oth) ?_
      rintro _ s' ⟨P, G, sid, pt, so, ds, rfl, hso, hpt, ⟨⟨h0P, hcm⟩, hOS⟩, hpmP, ⟨sc, hsc, how⟩, h0n, hpmn, hown,
        hG, hlt, hna⟩
      have hnfP := hsp.1.2.keep hcm.conts
      have hownv := stackInv_own (.inl ⟨h0P, hnfP⟩)
      have hOP := Others.step' hR1.oth hOS.1 hOS.2.1 hcm.conts.2.2.1
      have hnuP := stackInv0_flat h0P
      have hRP := runBase_after_step hR1.toRunBase hcm.steady hOS.1 hOP (hOP.toF' hnuP) hOS.2.2.1 hOS.2.2.2
        (OwnInvF.of_own' (own_eq hownv.1 rfl rfl rfl rfl (linsUp_of_eq rfl)
          (contsSame_of_eq rfl (taskFrames_pushT P _ rfl).symm)) hnuP) hownv.2
      have hv := hcm.steady.view
      have hscP : P.scopes = (tick s).scopes := by
        have e := hcm.1; simp only [schedView, Prod.mk.injEq] at e; exact e.2.2.2.2.2.1
      have hflP : P.flow = .cont ∨ P.flow = .preempt := by
        rcases hcm.2.1 with e | e
        · exact .inl (by rw [e]; rfl)
        · exact .inr e
      have hR' := runInv_spawn hRP hownv.2 hflP h0P hnfP hpmP (by rw [hscP]; exact hsc)
        (by rw [hv.2.1]; exact how) h0n hpmn hown hG hlt hna
        (by have e : (tick s).tasks[(tick s).cur]? = s.tasks[s.cur]? := rfl
            rw [e, ht] at hpt; cases hpt; exact hok.2.2.1.2) (hso.mono hcm.simsLe)
        hsp.2.not_noSpawn
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', by
        rw [(spawnState_eqs P G sid pt so ds).2.2.2.2.2.2.2.1, hv.2.1]; rfl⟩⟩
    by_cases hjn : (StackInv0 env tys B ann (tick s) ∧ NoFresh (tick s)) ∧ AtJoin env (tick s)
    · -- A `join` (M10 part 3, step 3f).
      have hnft : ∀ j sid, ¬ ForkTopP j sid (tick s).frames := stackInv0_noForkTopP hjn.1.1
      have hrf : ∀ (j : Nat) (x : Weft.Sem.Task), (tick s).cur < j → (tick s).tasks[j]? = some x →
          ResFits env tys B x := by
        intro j x hj hx
        obtain ⟨x0, hx0, hok0, -⟩ := hR1.task j (lt_of_getElem? hx) (Nat.ne_of_gt hj)
        rw [hx] at hx0; cases hx0; exact hok0.2.2.2.2
      refine safe_bind _ _ _ _ _ (join_step env tys B ann hP (tick s) hjn.1.1 hjn.1.2 hjn.2 t ht
        (fun h => (hok.2.1 h).1) hR1.scopes hR1.oth hrf) ?_
      rintro _ s' (⟨Q, tj, x, rfl, ⟨⟨h0Q, hcm⟩, hOS⟩, hpmQ, hx, hxd, hxs, hlt⟩ | hjw | hab | hab | hjf)
      rotate_right
      · -- The child failed or was cancelled (stage X4): `fail` ran.
        obtain ⟨tj, x, hx, hxd, hxs, hlt, hpm, ⟨hF, hsD⟩, hOS⟩ := hjf
        have hR2 := runInv_join hR1.toRunBase hjn.1.1 hjn.1.2 hpm (.inl rfl) hx hxd hxs
          (Nat.ne_of_gt hlt)
        have hsd := hsD.steady
        have hR' := run_after_step hR2.toRunBase rfl
          (hF.elim (fun h => .inr (.inl h)) (fun h => .inr (.inr (.inl h)))) hsd
          (others_ok hR2.oth hOS hsd).1 (others_ok hR2.oth hOS hsd).2.1
          (others_ok hR2.oth hOS hsd).2.2.1 (others_ok hR2.oth hOS hsd).2.2.2 (.inl hsD.flow)
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hsd.view.2.1⟩⟩
      rotate_right
      · -- An expired timeout fires (U5b).
        have hsd := hab.1.2.steady
        have hR' := run_after_step hR1.toRunBase rfl (.ofT hab.1.1) hsd
          (others_ok hR1.oth hab.2 hsd).1 (others_ok hR1.oth hab.2 hsd).2.1
          (others_ok hR1.oth hab.2 hsd).2.2.1 (others_ok hR1.oth hab.2 hsd).2.2.2 (.inl hab.1.2.flow)
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hsd.view.2.1⟩⟩
      rotate_right
      · -- A cancelled task aborts (U4a).
        have hsd := hab.1.2.steady
        have hR' := run_after_step hR1.toRunBase rfl (.inr (.inr (.inl hab.1.1))) hsd
          (others_ok hR1.oth hab.2 hsd).1 (others_ok hR1.oth hab.2 hsd).2.1
          (others_ok hR1.oth hab.2 hsd).2.2.1 (others_ok hR1.oth hab.2 hsd).2.2.2 (.inl hab.1.2.2)
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hsd.view.2.1⟩⟩
      · have hnfQ := hjn.1.2.keep hcm.conts
        have hownv := stackInv_own (.inl ⟨h0Q, hnfQ⟩)
        have hOQ := Others.step' hR1.oth hOS.1 hOS.2.1 hcm.conts.2.2.1
        have hnuQ := stackInv0_flat h0Q
        have hRQ := runBase_after_step hR1.toRunBase hcm.steady hOS.1 hOQ (hOQ.toF' hnuQ) hOS.2.2.1 hOS.2.2.2
          (OwnInvF.of_own' hownv.1 hnuQ) hownv.2
        have hv := hcm.steady.view
        have hflQ : Q.flow = .cont ∨ Q.flow = .preempt := by
          rcases hcm.2.1 with e | e
          · exact .inl (by rw [e]; rfl)
          · exact .inr e
        have hR' := runInv_join hRQ h0Q hnfQ hpmQ hflQ (x := x) (by
            have e := hcm.1
            simp only [schedView, Prod.mk.injEq] at e
            rw [e.1]; exact hx) hxd hxs
          (by rw [hv.2.1]; exact Nat.ne_of_gt hlt)
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', by
          show Q.cur = s.cur; rw [hv.2.1]; rfl⟩⟩
      · obtain ⟨hS2, hfl2⟩ := sched_after_jwait hR1 hjw
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr (.inl ⟨hS2, .inl hfl2⟩)⟩
    by_cases hav : (StackInv0 env tys B ann (tick s) ∧ NoFresh (tick s)) ∧ AtAdvance env (tick s)
    · -- A call of `sim.clock.advance` (stage V): the clock moves, so other tasks can wake.
      refine safe_bind _ _ _ _ _ (advance_step hP (tick s) hR1.toRunBase rfl hav.1.1 hav.1.2 hav.2) ?_
      rintro _ s' ⟨hR', hcur⟩
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hcur⟩⟩
    by_cases hfk : (StackInv0 env tys B ann (tick s) ∧ NoFresh (tick s)) ∧ AtFork env (tick s)
    · -- A `fork` terminator (stage FK): the branch tasks start, the task waits at the mark.
      refine safe_bind _ _ _ _ _ (fork_step env tys B ann hP (tick s) hR1.toRunBase hfk.1.1 hfk.1.2
        hfk.2 t ht hok.2.2.1.1 hok.2.2.1.2) ?_
      rintro _ s' ⟨hRB, hFT, hnf', hfl', hcur⟩
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨⟨hRB, .ofFork hFT hnf',
        .inl (hfl'.trans rfl)⟩, hcur⟩⟩
    by_cases hkw : NoWait (tick s)
    rotate_left
    · -- An unwinding waits for the children of its scopes, or a scope goes (stage X).
      have hU := (noWait_or (s := tick s) (stackInv_congr hS rfl rfl rfl rfl)
        (hR1.templ.toD hR1.sep.templO)).resolve_left hkw
      refine safe_bind _ _ _ _ _ (kids_step hR1.toRunBase rfl hU hkw) ?_
      rintro _ s' (⟨hR', hcur⟩ | ⟨hS2, hfl2⟩)
      · exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hcur⟩⟩
      · exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr (.inl ⟨hS2, .inl hfl2⟩)⟩
    by_cases hfe : ∃ m pre, (tick s).frames = [.unwind [] [] (.finish (.failed m)) pre []] ∧ t.scope ≠ none
    · -- A child of a scope failed (stage X4): this step changes other tasks.
      obtain ⟨m, pre, hfr, hsc⟩ := hfe
      refine safe_bind _ _ _ _ _ (fail_end hR1 hfr ht hsc) ?_
      rintro _ s' ⟨hS2, hfl2⟩
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr (.inl ⟨hS2, .inr hfl2⟩)⟩
    by_cases hft : ForkTop env tys B ann (tick s) ∧ NoFresh (tick s)
    · -- The task waits at its `fork` mark (stage FK).
      obtain ⟨hFT, hnfT⟩ := hft
      obtain ⟨sid, ts, g, fs, hfr, -⟩ := id hFT
      by_cases hnd : TsDone (tick s) ts
      · -- Each task of the fork is done: the results go (stage FK).
        refine safe_bind _ _ _ _ _ (fork_done_step hP hR1 rfl hFT hnfT hfr hnd) ?_
        rintro _ s' ⟨hR', hcur⟩
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hcur⟩⟩
      · have hks := (forkTop_own hFT).2
        refine safe_bind _ _ _ _ _ (fork_wait_step env tys B ann hP (tick s) hFT hnfT hks sid ts g.henv _
          hfr hnd t ht (fun h => (hok.2.1 h).1) hR1.scopes hR1.oth hP.tyEq) ?_
        rintro _ s' (rfl | ⟨hab, hpk⟩ | ⟨hab, hpk⟩)
        · -- The task blocks on the scope of the fork.
          obtain ⟨hS2, hfl2⟩ := sched_after_fwait hR1 hFT hnfT sid ts g.henv _ hfr hnd
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr (.inl ⟨hS2, .inl hfl2⟩)⟩
        · -- A cancelled task aborts.
          have hsd := hab.1.2.steady
          have hR' := run_after_step hR1.toRunBase rfl (.inr (.inr (.inl hab.1.1))) hsd
            (others_ok hR1.oth hab.2 hsd).1 (others_ok hR1.oth hab.2 hsd).2.1
            (others_ok hR1.oth hab.2 hsd).2.2.1 (others_ok hR1.oth hab.2 hsd).2.2.2 (.inl hab.1.2.2)
            hpk
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hsd.view.2.1⟩⟩
        · -- An expired timeout or a failure of a scope fires.
          have hsd := hab.1.2.steady
          have hR' := run_after_step hR1.toRunBase rfl (.ofT hab.1.1) hsd
            (others_ok hR1.oth hab.2 hsd).1 (others_ok hR1.oth hab.2 hsd).2.1
            (others_ok hR1.oth hab.2 hsd).2.2.1 (others_ok hR1.oth hab.2 hsd).2.2.2 (.inl hab.1.2.flow)
            hpk
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hsd.view.2.1⟩⟩
    have hnft : ∀ j sid, ¬ ForkTopP j sid (tick s).frames :=
      noForkTopP_of (stackInv_congr hS rfl rfl rfl rfl) hft hkw
    refine safe_bind _ _ _ _ _ (task_step env tys B ann hP (tick s) (stackInv_congr hS rfl rfl rfl rfl) t ht
      hok.1 hok.2.2.1.2 hok.2.2.2.1 hok.2.1 hR1.scopes hkw
      hR1.noBlocked hR1.oth hR1.templ hR1.sep.templO
      (fun h => h.2.elim (fun a => hsp ⟨h.1, a⟩) fun a =>
        a.elim (fun a => hjn ⟨h.1, a⟩) fun a =>
          a.elim (fun a => hav ⟨h.1, a⟩) fun a => hfk ⟨h.1, a⟩)
      (fun m pre hfr => Classical.byContradiction fun hsc => hfe ⟨m, pre, hfr, hsc⟩) hft) ?_
    rintro _ s' (⟨⟨hS', hsd⟩, ⟨hOK, hO', hbg, hmf⟩, hpf⟩ | ⟨hE, hK⟩ | hsl)
    · have hR' := run_after_stepG hR1.toRunBase rfl hS' hsd hOK hO' hbg hbg.2.2.2.2.2.2.1.1 hbg.2.2.2.2.2.2.1.2.2.1
        hmf
        (by
          rcases hpf with e | h | h | h
          · exact .inl e
          · exact .inr (.inl h)
          · exact .inr (.inr (.inl h.2))
          · exact .inr (.inr (.inr (.inr h))))
      have hcur : s'.cur = s.cur := by
        exact hsd.view.2.1
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hcur⟩⟩
    · obtain ⟨hS2, hfl2⟩ := sched_after_end hR1 hE hK hnft
      exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr (.inl ⟨hS2, .inr hfl2⟩)⟩
    · rcases hsl with hsl | hwd
      · obtain ⟨hS2, hfl2⟩ := sched_after_sleep hR1 hsl hnft
        exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr (.inl ⟨hS2, .inl hfl2⟩)⟩
      · rcases hwd with hwd | ⟨-, ⟨h0', hnf', hta⟩, hOS⟩ | ⟨-, ⟨h0', hnf', hsa⟩, hOS⟩ |
          ⟨⟨hW', hsd⟩, ⟨hOK, hO', hbg, hmf⟩, hfl'⟩
        · obtain ⟨hS2, hfl2⟩ := sched_after_wait hR1 hwd
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr (.inl ⟨hS2, .inl hfl2⟩)⟩
        rotate_right
        · -- A mark fires or a cancel aborts a task that sleeps in a fresh clause (U5g.3, P6).
          have hR' := runBase_after_vstepG hR1.toRunBase hsd.vstep hOK hO' (hO'.toF' hW'.flat) hbg
            hbg.2.2.2.2.2.2.1.1 hbg.2.2.2.2.2.2.1.2.2.1 hmf hW'.own.1 hW'.own.2
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ =>
            .inr (.inr ⟨hR', hW', hfl'.trans rfl, hsd.view.2.1⟩)⟩
        rotate_right
        · -- A call of `sim.run` adds a simulation (stage S).
          have hv := hsa.vstep
          have hO' := Others.step' hR1.oth hOS.1 hOS.2.1 (hv.tasks.taskFrames hv.cur hOS.2.2.1.templ hOS.2.2.1.held)
          have hR' := run_after_vstep hR1.toRunBase rfl (.inl ⟨h0', hnf'⟩) hv hOS.1 hO' hOS.2.2.1
            (hR1.templ.keep hOS.2.2.1 hOS.1) (.of_eq hOS.2.2.1.templ) hOS.2.2.2 (.inl (hv.flow.resolve_right fun e => by
              obtain ⟨W, -, -, hW, -, -, -, -, hfl, -, -⟩ := hsa
              rw [hfl, hW.2.1] at e; cases e))
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hv.cur⟩⟩
        · -- A call of `with_timeout` adds a timer (U5d).
          have hv := hta.vstep
          have hO' := Others.step' hR1.oth hOS.1 hOS.2.1 (hv.tasks.taskFrames hv.cur hOS.2.2.1.templ hOS.2.2.1.held)
          have hR' := run_after_vstep hR1.toRunBase rfl (.inl ⟨h0', hnf'⟩) hv hOS.1 hO' hOS.2.2.1
            (hR1.templ.keep hOS.2.2.1 hOS.1) (.of_eq hOS.2.2.1.templ) hOS.2.2.2 (.inl (hv.flow.resolve_right fun e => by
              obtain ⟨W, ms, hW, -, -, -, -, hfl, -, -⟩ := hta
              rw [hfl, hW.2.1] at e; cases e))
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨hR', hv.cur⟩⟩
  · -- A preempt: the task goes back to its run queue.
    have hfl : s.flow = .preempt := by
      rcases hpre with ⟨e, -⟩ | ⟨e, -⟩ <;> exact e
    let S1 : State := { s with tasks := s.tasks.modify s.cur readyTask, flow := .preempt }
    have hsim : ∀ si, simIn (StackOf S1 s.cur) = some si → si < s.sims.size := by
      rw [stackOf_cur]
      intro si hs
      rcases hpre with ⟨-, h0, hnf, -⟩ | ⟨-, hU⟩
      · exact simIn_lt (stack_flat (s := s) (.inl ⟨h0, hnf⟩)) (stackInv0_simB (s := s) h0) hs
      · obtain ⟨_, _, hU⟩ := hU.unw
        exact simIn_lt (unwInvR_simB (s := s) hU).1 (unwInvR_simB (s := s) hU).2 hs
    have ht1 : S1.tasks[s.cur]? = some (readyTask t) := by
      simp [S1, Array.getElem?_modify, ht]
    have hk1 : ∀ si, enqKey S1 s.cur (readyTask t) = some si → si < S1.sims.size := by
      intro si e
      unfold enqKey at e
      cases hc : simIn (StackOf S1 s.cur) with
      | some x => rw [hc] at e; cases e; exact hsim _ hc
      | none =>
        rw [hc] at e
        simp only [Option.orElse, readyTask] at e
        exact hok.2.2.1.1 si e
    have hb : (t.st == TState.running) = true := by rw [hst]; rfl
    have eq : S1 = { s with tasks := s.tasks.modify s.cur readyTask } := by
      simp only [S1, ← hfl]
    unfold quantumRound taskOf setTask
    simp only [Safe, run_bind, run_get, hfl, ht, run_pure, hb, ↓reduceIte, run_modify]
    have e := run_enqueueS S1 s.cur (readyTask t) ht1 hk1
    simp only [S1] at e
    unfold readyTask at e
    rw [e]
    refine ⟨fun _ => ?_, fun e => by cases e⟩
    have hk2 : ∀ si, enqKey { s with tasks := s.tasks.modify s.cur readyTask } s.cur (readyTask t) =
        some si → si < s.sims.size := fun si e => hk1 si (by simpa [enqKey, StackOf, S1] using e)
    have hsp := sched_preempt s hR t ht hok hwk hst (hpre.imp (fun h => h.2) fun h => h.2) hk2
    rw [← eq] at hsp
    exact hsp

/-! ## The start of a quantum and the rounds of the scheduler -/


/-- The first step of the unwinding of `FreshW` when a child of its scopes is not done: the
task cancels the children and waits for them (U5g.3, P6). -/
theorem quantumRoundW (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat) (s : State)
    (hR : RunBase env tys B ann s) (hW : FreshW env tys B ann s) (hfl : s.flow = .cont)
    {A Y : List SFrame} {af : After} (hfr : s.frames = .unwind A [] af false [] :: Y)
    (hnp : ¬ NoPend s A) :
    Safe (quantumRound env s.cur fuel) s fun r s' =>
      (r = true → SchedN env tys B ann s') ∧ (r = false → QState env tys B ann s.cur s') := by
  have e : StateT.run (ExceptT.run (quantumRound env s.cur fuel)) s =
      StateT.run (ExceptT.run (if s.steps ≥ fuel then (throw Stop.fuel : M Bool) else
        (modify (tick) >>= fun _ => step env >>= fun _ => (pure false : M Bool)))) s := by
    unfold quantumRound
    simp only [run_bind, run_get, hfl]
    split <;> rfl
  refine (safe_congr _ _ s _ e).mpr ?_
  split
  · exact trivial
  refine safe_bind _ _ s _ (fun _ s1 => s1 = tick s)
    (safe_modify tick s (fun _ s1 => s1 = tick s) rfl) ?_
  rintro _ s1 rfl
  have hR1 := hR.ticked
  have hW1 := hW.seq (schedEq_tick s)
  have hfr1 : (tick s).frames = .unwind A [] af false [] :: Y := hfr
  have hnp1 : ¬ NoPend (tick s) A := fun h => hnp (noPend_congr h rfl rfl rfl)
  obtain ⟨out, h1, h2⟩ := unwTF0G_kids (hW1.unw hP hR1.oth) (hR1.templ.toD hR1.sep.templO) hfr1
  have hdn : ∀ k ∈ out.filter (fun c => !DoneB (tick s) c), k ∈ out ∧ DoneB (tick s) k = false :=
    fun k hk => by simpa using List.mem_filter.mp hk
  let ks := out.filter fun c => !DoneB (tick s) c
  have hne : ks ≠ [] := fun e => hnp1 ⟨out, h1, by rw [run_notDone]; exact congrArg (fun x => (Except.ok x, tick s)) e⟩
  have e2 : StateT.run (ExceptT.run (step env)) (tick s) =
      StateT.run (ExceptT.run (waitChildren ks)) (tick s) := by
    unfold step
    simp only [run_bind, run_get, hfr1]
    unfold unwindStep
    simp only [run_bind, run_get, hfr1, Bool.not_false, ↓reduceIte, h1, run_notDone]
    rw [show (!(out.filter fun c => !DoneB (tick s) c).isEmpty) = true by
      cases h : out.filter fun c => !DoneB (tick s) c with
      | nil => exact absurd h hne
      | cons _ _ => rfl]
    simp only [↓reduceIte, run_bind, run_pure]
    generalize StateT.run (ExceptT.run (waitChildren _)) (tick s) = r
    rcases r with ⟨_ | _, _⟩ <;> rfl
  refine safe_bind _ _ _ _ _ ((safe_congr _ _ (tick s) _ e2).mpr
    (wait_childrenF hR1 hW1 ks hne fun k hk => ⟨h2 k (hdn k hk).1, (hdn k hk).2⟩)) ?_
  rintro _ s' ⟨hS2, hfl2⟩
  exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr (.inl ⟨hS2, .inl hfl2⟩)⟩

theorem quantumRoundN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel c : Nat) (s : State)
    (h : QState env tys B ann c s) :
    Safe (quantumRound env c fuel) s fun r s' =>
      (r = true → SchedN env tys B ann s') ∧ (r = false → QState env tys B ann c s') := by
  rcases h with ⟨hR, hc⟩ | ⟨hS, hfl | hfl⟩ | ⟨hR, hW, hfl, hc⟩
  · exact quantumRoundN1 env tys B ann hP fuel c s hR hc
  · unfold quantumRound
    simp only [Safe, run_bind, run_get, hfl, run_pure]
    exact ⟨fun _ => hS, fun e => by cases e⟩
  · unfold quantumRound
    simp only [Safe, run_bind, run_get, hfl, run_pure]
    exact ⟨fun _ => hS, fun e => by cases e⟩
  subst hc
  obtain ⟨A, Y, af, hfr, -⟩ := id hW
  by_cases hnp : NoPend s A
  · exact quantumRoundN1 env tys B ann hP fuel s.cur s
      ⟨hR, .ofTF (.inl (hW.unwN hP hR.oth hfr hnp)), .inl hfl⟩ rfl
  · exact quantumRoundW env tys B ann hP fuel s hR hW hfl hfr hnp

theorem quantumLoopN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel c : Nat) (s : State)
    (h : QState env tys B ann c s) :
    Safe (quantumLoop env c fuel) s fun _ s' => SchedN env tys B ann s' := by
  unfold quantumLoop
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine safe_bind _ _ s _ _ (safe_forIn_loop _ _
    (fun b s => b.1 = none ∧ QState env tys B ann c s)
    (fun b s => b.1 = some () ∧ SchedN env tys B ann s) _ s ⟨rfl, h⟩ ?_) ?_
  · intro x _ b s hI
    refine safe_bind _ _ s _ _ (quantumRoundN env tys B ann hP fuel c s hI.2) ?_
    rintro r s1 ⟨h1, h2⟩
    cases r
    · exact safe_pure _ _ _ ⟨rfl, h2 rfl⟩
    · exact safe_pure _ _ _ ⟨rfl, h1 rfl⟩
  · rintro ⟨r, ⟨⟩⟩ s1 (⟨hr, -⟩ | ⟨hr, hq⟩)
    · simp only at hr; subst hr; exact trivial
    · simp only at hr; subst hr; exact safe_pure _ _ _ hq

section
variable (S : State) (j : Nat)
theorem tv_queues : (TaskView S j).queues = S.queues := by unfold TaskView; split <;> rfl
theorem tv_timers : (TaskView S j).timers = S.timers := by unfold TaskView; split <;> rfl
end

theorem tv_self {s : State} {j : Nat} (h : s.cur = j) : TaskView s j = s := by
  simp [TaskView, h]

/-- `switchTo j` gives the view of task `j`. -/
theorem run_switchTo_view (s : State) (j : Nat) :
    StateT.run (ExceptT.run (switchTo j)) s = (.ok (), TaskView s j) := by
  by_cases e : j = s.cur
  · unfold switchTo
    simp only [run_bind, run_get, e, beq_self_eq_true, ↓reduceIte, run_pure]
    simp [TaskView]
  · rw [run_switchTo s j e]; simp [TaskView, e]

/-- The state after the pick of task `c`: `c` left its run queue. -/
structure Popped (S P : State) (c : Nat) : Prop where
  seq : SchedEq S P
  tasks : P.tasks = S.tasks
  timers : P.timers = S.timers
  sims : SimsOk P.sims
  expired : P.expired = S.expired
  qsize : P.queues.size = S.queues.size
  perm : (qAll S).Perm (c :: qAll P)
  scopes : P.scopes = S.scopes

/-- A state with new task records of the same frames. -/
theorem seq_tasks (s : State) (a : Array Weft.Sem.Task)
    (hf : ∀ k : Nat, (a[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames))
    (hsz : a.size = s.tasks.size) (q : Nat) (fl : Flow)
    (hs : ∀ k : Nat, (a[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape)) =
      (s.tasks[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape))) :
    SchedEq s { s with quantumUsed := q, flow := fl, tasks := a } :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, hsz, stackOf_tasks rfl rfl hf, rfl,
    .inl (rootOf_tasks rfl hf), hs, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩

/-- The scheduler facts at the start of a quantum of task `c`. -/
theorem runBase_start {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S P X : State} {c : Nat}
    (hS : SchedN env tys B ann S)
    (hp : Popped S P c) (e : SchedEq (TaskView P c) X)
    (hq : X.queues = P.queues) (htm : X.timers = P.timers) (hsm : X.sims = P.sims)
    (_hex : X.expired = P.expired) (hsc : X.scopes = P.scopes)
    (hoth : ∀ j, j ≠ c → X.tasks[j]? = (TaskView P c).tasks[j]?)
    (t : Weft.Sem.Task) (ht : X.tasks[c]? = some t) (hok : TaskOkN env tys B S.sims.size t)
    (hsus : t.suspended = false) (hwk : t.wake = none) (hst : t.st = .running)
    (hws : ∀ t0 : Weft.Sem.Task, S.tasks[c]? = some t0 → t.waitSeq = t0.waitSeq ∧ t0.st ≠ .blocked) :
    RunBase env tys B ann X ∧ (NoFresh X ∨ FreshSl env tys B ann X) := by
  have hcX : X.cur = c := e.cur.trans (tv_cur P c)
  have hsz : X.tasks.size = S.tasks.size := by rw [e.size, tv_size, hp.tasks]
  have hPc : P.cur < P.tasks.size := by rw [hp.tasks, hp.seq.cur]; exact hS.cur
  have hstk : ∀ k, StackOf X k = StackOf S k := fun k =>
    (e.stk k).trans ((stackOf_view hPc c k).trans (hp.seq.stk k))
  have hrec : ∀ j, j ≠ c → ∀ t0, S.tasks[j]? = some t0 →
      ∃ t', X.tasks[j]? = some t' ∧ RecEq t0 t' := by
    intro j hj t0 h0
    rw [hoth j hj]; exact tv_rec P c j t0 (by rw [hp.tasks]; exact h0)
  have hrec' : ∀ j, j ≠ c → ∀ t', X.tasks[j]? = some t' →
      ∃ t0, S.tasks[j]? = some t0 ∧ RecEq t0 t' := by
    intro j hj t' h'
    have hl : j < S.tasks.size := hsz ▸ lt_of_getElem? h'
    obtain ⟨t'', h'', hr⟩ := hrec j hj _ (Array.getElem?_eq_getElem hl)
    rw [h'] at h''; cases h''
    exact ⟨_, Array.getElem?_eq_getElem hl, hr⟩
  have hcl : X.cur < X.tasks.size := by rw [hcX]; exact lt_of_getElem? ht
  have hnX : S.nextId ≤ X.nextId := Nat.le_of_eq (by rw [e.nextId, tv_nextId, hp.seq.nextId])
  have ecX : X.conts = S.conts := e.conts.trans ((tv_conts P c).trans hp.seq.conts)
  have hnfX : NoFresh X ∨ FreshSl env tys B ann X := by
    by_cases hc0 : c = P.cur
    · rw [tv_self hc0.symm] at e
      exact nf_seq hS.nf (hp.seq.trans e)
    have hcS : c ≠ S.cur := by rw [← hp.seq.cur]; exact hc0
    obtain ⟨_, _, _, _, hHF⟩ := hS.task c (hsz ▸ hcX ▸ hcl)
    by_cases hh : HasFresh S c
    · exact .inr (SleepFW.seq (hHF hh) ((hp.seq.view hS.cur c).trans e))
    · refine .inl fun k r hk hor => ?_
      have hk' : S.conts[k]? = some r := by rw [← ecX]; exact hk
      by_cases hst : r.st = .fresh
      · rcases hor with hor | hor
        · exact absurd hst hor
        · exact absurd ⟨k, r, hk', hst, hor.trans hcX⟩ hh
      · exact hS.ofr.2 k r hk' hst
  have hTX : TemplsOk env tys B ann X := by
    have eh : X.heap = S.heap := by rw [e.heap, tv_heap, hp.seq.heap]
    have ek : X.kept = S.kept := by rw [e.kept, tv_kept, hp.seq.kept]
    refine ⟨by rw [templRs_of_conts ecX]; exact hS.templ.1.congr eh,
      by rw [templFrames_of_conts ecX]; exact hS.templ.2.1,
      by rw [templFrames_of_conts ecX]; exact hS.templ.2.2.1,
      hS.templ.2.2.2.keep (.of_conts ecX) (fun _ _ _ _ a _ => ⟨keeps_of_eq (by rw [eh]), by rw [ek]⟩)
        hnX⟩
  have htmX : templFrames X = templFrames S := templFrames_of_conts ecX
  have hofX : OthFree X := hS.ofr.congr ecX (Nat.le_of_eq hsz.symm)
  have hsep : Sep X ∧ Others X := by
    have h := sep_of hS.sep (fun hne w hw l a ha => ?_) hstk (by rw [e.heap, tv_heap, hp.seq.heap])
      hnX (e.conts.trans ((tv_conts P c).trans hp.seq.conts)) htmX
    · exact ⟨h, h.others⟩
    rw [taskFr_cur] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact SchedN.lt hS S.cur w (by rw [stackOf_cur]; exact hw) l a ha
    rcases hS.nf with hnf | hfs
    · rw [hnf.frames] at hw; cases hw
    · exact SleepFW.ltC hfs w hw l a ha
  have hqa : qAll X = qAll P := qAll_congr hq (by rw [hsm])
  have hnd := List.nodup_cons.mp (hp.perm.nodup_iff.mp hS.q.nodup)
  have hcrun : ∀ t', X.tasks[c]? = some t' → t'.st = .running := by
    intro t' h'; rw [ht] at h'; cases h'; exact hst
  refine ⟨⟨hcl, hsm ▸ hp.sims,
    by rw [hq, hp.qsize]; exact hS.qsize, hsep.1, hsep.2, hTX,
    fun j hj hjc => ?_, ⟨fun x hx => ?_, hqa ▸ hnd.2, fun j t' hj hr => ?_⟩,
    ?_, fun x sc e => hS.scopes x sc (hp.scopes ▸ hsc ▸ e), ?_,
    fun hn => hsz.trans (hS.one hn), ⟨t, by rw [hcX]; exact ht,
    hok.mono (by rw [hsm]; exact Nat.le_of_eq hp.seq.simsz.symm), hsus,
    hwk, hst⟩, hofX⟩, hnfX⟩
  rotate_left 3
  · refine TmInv.mono hS.tm (htm.trans hp.timers) (fun k t' hk => ?_) fun k t0 hk => ?_
    · by_cases hkc : k = c
      · subst hkc; rw [ht] at hk; cases hk
        obtain ⟨t0, h0⟩ : ∃ t0, S.tasks[k]? = some t0 :=
          ⟨_, Array.getElem?_eq_getElem (by have := hcl; rw [hcX] at this; rw [← hsz]; exact this)⟩
        obtain ⟨e1, e2⟩ := hws t0 h0
        exact ⟨t0, h0, .inr (.inl ⟨e1, e2, fun e => by rw [hst] at e; cases e⟩)⟩
      · obtain ⟨t0, h0, hre⟩ := hrec' k hkc t' hk
        exact ⟨t0, h0, .inl ⟨hre.waitSeq, hre.st, hre.wait⟩⟩
    · by_cases hkc : k = c
      · subst hkc; exact ⟨t, ht⟩
      · obtain ⟨t', h', -⟩ := hrec k hkc t0 hk
        exact ⟨t', h'⟩
  · refine WaitHeld.mono hS.held (fun x sc e => ⟨sc, by rw [hsc, hp.scopes]; exact e, rfl, rfl⟩)
      (fun i t' _ hi hb hwt hw5 => ?_) (fun j t0 hj => ?_)
      fun h => (h.seq hp.seq).keep (.inl hsc) fun k => (e.tsc k).trans (tv_scope P c k)
    · by_cases hic : i = c
      · subst hic; rw [hcrun t' hi] at hb; cases hb
      · obtain ⟨t0, h0, hre⟩ := hrec' i hic t' hi
        exact ⟨t0, h0, hre.st.symm.trans hb, hre.wait.symm.trans hwt⟩
    · by_cases hjc : j = c
      · subst hjc; exact ⟨t, ht, fun e => by rw [hst] at e; cases e⟩
      · obtain ⟨t', h', hre⟩ := hrec j hjc t0 hj
        exact ⟨t', h', fun e => hre.st.symm.trans e⟩
  · have hjc' : j ≠ c := hcX ▸ hjc
    exact taskInv_rec (hS.task j (hsz ▸ hj))
      (viewEq (by rw [e.heap, tv_heap, hp.seq.heap]) (by rw [e.kept, tv_kept, hp.seq.kept])
        (by rw [e.capture, tv_capture, hp.seq.capture]) (by rw [e.lins, tv_lins, hp.seq.lins])
        (by rw [e.conts, tv_conts, hp.seq.conts]) (by rw [e.nextId, tv_nextId, hp.seq.nextId])
        hsz hS.cur hcl hstk (by rw [hsc, hp.scopes])
        (fun k => by rw [e.tsc, tv_scope, hp.seq.tsc]) (by rw [e.expired, tv_expired, hp.expired])
        (by rw [e.simsz, tv_sims, hp.seq.simsz]) j
        (fun e => absurd e hjc))
      (hrec j hjc')
  · have hx' : x ∈ qAll P := hqa ▸ hx
    have hxc : x ≠ c := fun h => hnd.1 (h ▸ hx')
    obtain ⟨t0, h0, hr0⟩ := hS.q.ready x (hp.perm.mem_iff.mpr (List.mem_cons_of_mem _ hx'))
    obtain ⟨t', h', hr⟩ := hrec x hxc t0 h0
    exact ⟨t', h', hr.st.trans hr0⟩
  · by_cases hjc : j = c
    · subst hjc; rw [hcrun t' hj] at hr; cases hr
    · obtain ⟨t0, h0, hre⟩ := hrec' j hjc t' hj
      have hm := hp.perm.mem_iff.mp (hS.q.cover j t0 h0 (hre.st.symm.trans hr))
      rw [hqa]
      rcases List.mem_cons.mp hm with h | h
      · exact absurd h hjc
      · exact h


/-- The state at the start of a quantum of task `c`, with new fields of its record. -/
def startSt (V : State) (c : Nat) (g : Weft.Sem.Task → Weft.Sem.Task) : State :=
  { V with quantumUsed := 0, flow := .cont, tasks := V.tasks.modify c g }

theorem seq_startSt (V : State) (c : Nat) (g : Weft.Sem.Task → Weft.Sem.Task)
    (hg : ∀ x, (g x).frames = x.frames) (hs : ∀ x, (g x).scope = x.scope ∧ (g x).shape = x.shape := by intro; exact ⟨rfl, rfl⟩) :
    SchedEq V (startSt V c g) :=
  seq_tasks V _ (tf_modify _ _ _ hg) (by simp) 0 .cont (ts_modify _ _ _ hs)

/-- `OwnInvF` of the view of a task. -/
theorem ownF_view {S : State} (h : OwnInvF S) (hc : S.cur < S.tasks.size) (j : Nat) :
    OwnInvF (TaskView S j) := by
  by_cases e : j = S.cur
  · have hv : TaskView S j = S := by simp [TaskView, e]
    rw [hv]; exact h
  · have hv : TaskView S j = swState S j := by simp [TaskView, e]
    rw [hv]; exact own_sw e hc h

/-- The start of a quantum of task `c`, which is not suspended: the state `X` of the
task that runs. -/
theorem start_run {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S P : State} {c : Nat} {tc : Weft.Sem.Task}
    (hS : SchedN env tys B ann S)
    (hp : Popped S P c) (hc : S.tasks[c]? = some tc)
    (hrd : tc.st = .ready) (hok : TaskOkN env tys B S.sims.size tc) (hs : tc.suspended = false)
    (hw : tc.wake = none) :
    ∃ X, RunBase env tys B ann X ∧ (NoFresh X ∨ FreshSl env tys B ann X) ∧
      SchedEq (TaskView S c) X ∧ X.cur = c ∧
      X.flow = .cont ∧ ∀ Q : Unit → State → Prop, Q () X → Safe (startQuantum env c) P Q := by
  obtain ⟨tv, htv, hre⟩ := tv_rec P c c tc (by rw [hp.tasks]; exact hc)
  have eSV : SchedEq (TaskView S c) (TaskView P c) := hp.seq.view hS.cur c
  have hok' : TaskOkN env tys B S.sims.size tv := hok.rec_eq hre
  have hw' : tv.wake = none := hre.wake.trans hw
  have hs' : tv.suspended = false := hre.suspended.trans hs
  let V := TaskView P c
  let X2 : State := startSt V c fun x => { x with st := .running }
  have e : SchedEq V X2 := seq_startSt V c _ fun _ => rfl
  have hXc : X2.tasks[c]? = some { tv with st := .running } := by
    simp [X2, V, startSt, Array.getElem?_modify, htv]
  obtain ⟨hB, hnf⟩ := runBase_start hS hp e (tv_queues P c) (tv_timers P c) (tv_sims P c)
    (tv_expired P c) (tv_scopes P c)
    (fun j hj => by simp [X2, V, startSt, Array.getElem?_modify, Ne.symm hj]) _ hXc hok' hs'
    hw' rfl (fun t0 h0 => by rw [hc] at h0; cases h0; exact ⟨hre.waitSeq, fun e => by rw [hrd] at e; cases e⟩)
  refine ⟨X2, hB, hnf, eSV.trans e, tv_cur P c, rfl, fun Q hQ => ?_⟩
  unfold startQuantum taskOf setTask
  simp only [Safe, run_bind, run_switchTo_view, run_modify, run_get, Array.getElem?_modify,
    htv, ↓reduceIte, run_pure, Option.map_some, hs', Bool.false_eq_true]
  exact hQ

/-- The start of a quantum of task `c`, which is suspended: in the state `X` the machine
looks for an interrupt, and then gives the wake value to the stack. -/
theorem start_sus {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S P : State} {c : Nat} {tc : Weft.Sem.Task}
    (hS : SchedN env tys B ann S)
    (hp : Popped S P c) (hc : S.tasks[c]? = some tc)
    (hrd : tc.st = .ready) (hok : TaskOkN env tys B S.sims.size tc) (hs : tc.suspended = true) :
    ∃ X tx, RunBase env tys B ann X ∧ (NoFresh X ∨ FreshSl env tys B ann X) ∧
      SchedEq (TaskView S c) X ∧ X.cur = c ∧
      X.flow = .cont ∧ X.tasks[X.cur]? = some tx ∧ tx.cancel = tc.cancel ∧
      ∀ Q : Unit → State → Prop,
        Safe (checkInterrupt >>= fun b => if (!b) = true then
          (match tc.wake with
            | some v => deliver env v
            | none => pure ()) else pure ()) X Q → Safe (startQuantum env c) P Q := by
  obtain ⟨tv, htv, hre⟩ := tv_rec P c c tc (by rw [hp.tasks]; exact hc)
  have eSV : SchedEq (TaskView S c) (TaskView P c) := hp.seq.view hS.cur c
  have hok' : TaskOkN env tys B S.sims.size tv := hok.rec_eq hre
  have hs' : tv.suspended = true := hre.suspended.trans hs
  let V := TaskView P c
  let X2 : State := startSt V c fun x => { x with st := .running }
  let X3 : State := { X2 with tasks := X2.tasks.modify c fun x =>
    { x with suspended := false, wake := none } }
  have e3 : SchedEq V X3 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    by simp [X3, X2, startSt], stackOf_tasks rfl rfl (fun k => by
      simp only [X3, X2, startSt]
      simp [tf_modify]), rfl, .inl (rootOf_tasks rfl fun k => by
      simp only [X3, X2, startSt]
      simp [tf_modify]), fun k => by
      simp only [X3, X2, startSt]
      simp [ts_modify], rfl,
    (by first | rfl | (simp [P]; done) | (simp; done))⟩
  have hXc : X3.tasks[c]? = some { tv with st := .running, suspended := false, wake := none } := by
    simp [X3, X2, V, startSt, htv, Array.getElem?_modify]
  obtain ⟨hB, hnf⟩ := runBase_start hS hp e3 (tv_queues P c) (tv_timers P c) (tv_sims P c)
    (tv_expired P c) (tv_scopes P c)
    (fun j hj => by simp [X3, X2, V, startSt, Array.getElem?_modify, Ne.symm hj]) _ hXc hok'
    rfl rfl rfl (fun t0 h0 => by rw [hc] at h0; cases h0; exact ⟨hre.waitSeq, fun e => by rw [hrd] at e; cases e⟩)
  have hcur : X3.cur = c := tv_cur P c
  refine ⟨X3, { tv with st := .running, suspended := false, wake := none }, hB, hnf, eSV.trans e3, hcur, rfl, by rw [hcur]; exact hXc, hre.cancel,
    fun Q hQ => ?_⟩
  unfold startQuantum taskOf setTask
  unfold Safe at hQ ⊢
  simp only [run_bind, run_switchTo_view, run_modify, run_get, Array.getElem?_modify,
    htv, ↓reduceIte, run_pure, Option.map_some, hs', hre.wake] at hQ ⊢
  rcases hq : StateT.run (ExceptT.run checkInterrupt) X3 with ⟨r, X5⟩
  rw [hq] at hQ
  erw [hq]
  rcases r with a | b
  · exact hQ
  · cases b <;> cases hwv : tc.wake <;> simp only [hwv] at hQ ⊢ <;> exact hQ

theorem takeWhile_live : ∀ {fs : List SFrame}, (∀ w ∈ fs, isUnwind w = false) →
    fs.takeWhile (fun w => !isUnwind w) = fs
  | [], _ => rfl
  | x :: xs, h => by
    rw [List.takeWhile_cons]
    simp only [h x (List.mem_cons_self ..), Bool.not_false, ↓reduceIte]
    rw [takeWhile_live fun w hw => h w (List.mem_cons_of_mem _ hw)]

/-- `checkInterrupt` at the start of a quantum: no interrupt, a timeout that expired, or
the abort of a cancelled task (stage X). -/
theorem safe_checkInterruptN (s : State) (t : Weft.Sem.Task) (ht : s.tasks[s.cur]? = some t)
    (hc : AllCode (s.frames.takeWhile (fun w => !isUnwind w))) :
    Safe checkInterrupt s fun r s' =>
      (r = false ∧ s' = s ∧ (NoLate s ∧ ¬ LiveFail s) ∧ (t.cancel = true → ∃ w ∈ s.frames, isUnwind w = true)) ∨
      (r = true ∧ IntFire s s') ∨
      (r = true ∧ t.cancel = true ∧ (∀ w ∈ s.frames, isUnwind w = false) ∧
        s' = abortedState s .cancelled) := by
  by_cases h : t.cancel = true → s.frames.any isUnwind = true
  · refine safe_mono _ _ _ _ (safe_checkInterruptL s t ht h hc) ?_
    rintro r s' (⟨h1, h2, h3⟩ | h1)
    · exact .inl ⟨h1, h2, h3, fun e => List.any_eq_true.mp (h e)⟩
    · exact .inr (.inl h1)
  · obtain ⟨hcn, hnu⟩ := Classical.not_imp.mp h
    have hnu' : ∀ w ∈ s.frames, isUnwind w = false := fun w hw => by
      cases e : isUnwind w
      · rfl
      · exact absurd (List.any_eq_true.mpr ⟨w, hw, e⟩) hnu
    have htw : s.frames.takeWhile (fun w => !isUnwind w) = s.frames :=
      takeWhile_live hnu'
    rw [htw] at hc
    unfold Safe
    rw [run_checkInterrupt_cancel s t ht hcn hc]
    exact .inr (.inr ⟨rfl, hcn, hnu', rfl⟩)

theorem startQuantumN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (S P : State) (c : Nat)
    (hS : SchedN env tys B ann S) (hp : Popped S P c) :
    Safe (startQuantum env c) P fun _ s' => QState env tys B ann c s' := by
  obtain ⟨tc, hc, hrd⟩ := hS.q.ready c (hp.perm.mem_iff.mpr (List.mem_cons_self ..))
  obtain ⟨t1, ht1, hok, hst, -⟩ := hS.task c (lt_of_getElem? hc)
  rw [hc] at ht1; cases ht1
  -- The start of an unwinding at the start of the quantum.
  have hunw : ∀ {X X5 : State}, RunBase env tys B ann X → X.flow = .cont → X.cur = c →
      ((StackInv env tys B ann X5 ∧ StillD X X5) ∧ OthersStep X X5) → ParKeepAll X X5 →
      QState env tys B ann c X5 := by
    intro X X5 hB hfl hcur hab hpk
    have hsd := hab.1.2.steady
    have hR' := run_after_step hB hfl hab.1.1 hsd
      (others_ok hB.oth hab.2 hsd).1 (others_ok hB.oth hab.2 hsd).2.1
      (others_ok hB.oth hab.2 hsd).2.2.1 (others_ok hB.oth hab.2 hsd).2.2.2 (.inl hab.1.2.flow) hpk
    exact .inl ⟨hR', hsd.view.2.1.trans hcur⟩
  -- The start of an unwinding of `FreshW`, whose first step can wait (U5g.3, P6).
  have hunwF : ∀ {X X5 : State}, RunBase env tys B ann X → X.flow = .cont → X.cur = c →
      ((FreshW env tys B ann X5 ∧ StillD X X5) ∧ OthersStep X X5) → ParKeepAll X X5 →
      QState env tys B ann c X5 := by
    intro X X5 hB hfl hcur hab hpk
    have hsd := hab.1.2.steady
    have hO5 := (others_ok hB.oth hab.2 hsd).2.1
    have hR' := runBase_after_step hB hsd (others_ok hB.oth hab.2 hsd).1 hO5
      (hO5.toF' hab.1.1.flat) (others_ok hB.oth hab.2 hsd).2.2.1 (others_ok hB.oth hab.2 hsd).2.2.2
      hab.1.1.own.1 hab.1.1.own.2 hpk
    exact .inr (.inr ⟨hR', hab.1.1, hab.1.2.flow.trans hfl, hsd.view.2.1.trans hcur⟩)
  rcases hst with ⟨-, h3, h4, -⟩ | ⟨-, h2, h3, h4⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h2, h3, h4⟩ |
    ⟨h1, -⟩ | ⟨-, h2, h3⟩ | ⟨h1, -⟩
  rotate_right
  · rw [hrd] at h1; cases h1
  rotate_right
  · -- A ready task at its `fork` mark (stage FK).
    cases hs' : tc.suspended
    · obtain ⟨X, hB, hnf0, eT, hcur, hfl, hsafe⟩ := start_run hS hp hc hrd hok hs' h2
      have hF := forkTop_seq h3 eT
      have hnf : NoFresh X := hnf0.resolve_right fun h =>
        not_forkTop_sleepF hF (SleepFW.ofCode h (forkTop_allCode hF))
      exact hsafe _ (.inl ⟨⟨hB, .ofFork hF hnf, .inl hfl⟩, hcur⟩)
    · obtain ⟨X, tx, hB, hnf0, eT, hcur, hfl, htx, htc, hsafe⟩ := start_sus hS hp hc hrd hok hs'
      have hF := forkTop_seq h3 eT
      have hnf : NoFresh X := hnf0.resolve_right fun h =>
        not_forkTop_sleepF hF (SleepFW.ofCode h (forkTop_allCode hF))
      have hks := (forkTop_own hF).2
      refine hsafe _ (safe_bind _ _ _ _ _ (safe_checkInterruptN X tx htx
        (live_shape (env := env) (.inl (forkTop_allCode hF)))) ?_)
      rintro b X5 (⟨rfl, rfl, -⟩ | ⟨rfl, hL⟩ | ⟨rfl, hcn, hnu, rfl⟩)
      · simp only [Bool.not_false, ↓reduceIte, h2]
        exact .inl ⟨⟨hB, .ofFork hF hnf, .inl hfl⟩, hcur⟩
      · -- An expired timeout fires at the start of the quantum.
        have hab := fork_late hP hF hnf hB.oth hks hP.tyEq hB.scopes hL
        exact hunw hB hfl hcur ⟨⟨.ofT hab.1.1, hab.1.2⟩, hab.2⟩ (parKeepAll_intFire hL)
      · -- The task is cancelled.
        have hab := fork_abort hP (hok.2.1 (htc ▸ hcn)).1 hF hnf hB.oth hks .cancelled
        exact hunw hB hfl hcur ⟨⟨.inr (.inr (.inl hab.1.1)), hab.1.2.d⟩, hab.2⟩
          (parKeepAll_aborted hnu .cancelled)
  rotate_left 2
  · rw [hrd] at h1; cases h1
  · rw [hrd] at h1; cases h1
  · rw [hrd] at h1; cases h1
  · -- A ready task in an unwinding: a preempt stopped it, or the tasks that the unwinding
    -- waits for are done.
    have hI : ∀ {X : State}, RunBase env tys B ann X → (NoFresh X ∨ FreshSl env tys B ann X) → SchedEq (TaskView S c) X →
        X.cur = c → X.flow = .cont → QState env tys B ann c X := by
      intro X hB hnf0 eT hcur hfl
      -- The first step of the unwinding of a task that slept in a fresh clause can wait
      -- for children (U5g.3 part A4, P6).
      have hW : ∀ hW : FreshW env tys B ann X, QState env tys B ann c X := fun hW =>
        .inr (.inr ⟨hB, hW, hfl, hcur⟩)
      rcases hnf0 with hnf | hfs
      · rcases UnwSW.seq h3 eT with hU3 | hW3
        · have hown : OwnInvF X := eT.ownF (ownF_view hS.own hS.cur c)
          have hks : X.kept.size ≤ X.heap.size := by
            rw [eT.kept, eT.heap, tv_kept, tv_heap]; exact hS.ksz
          exact .inl ⟨⟨hB, (hU3.toI hown hnf hB.sep.othersF hks).stk, .inl hfl⟩, hcur⟩
        · exact (SleepFW.not_noFresh (.inr hW3) hnf).elim
      · rcases hfs with hSF | hW3
        · rcases UnwSW.seq h3 eT with hU3 | ⟨A, rest, af, hfr, -⟩
          · exact (not_unwS_sleepF hU3 hSF).elim
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr', -⟩ := hSF
            rw [hfr] at hfr'; cases hfr'
        · exact hW hW3
    cases hs' : tc.suspended
    · obtain ⟨X, hB, hnf, eT, hcur, hfl, hsafe⟩ := start_run hS hp hc hrd hok hs' h2
      exact hsafe _ (hI hB hnf eT hcur hfl)
    · obtain ⟨X, tx, hB, hnf, eT, hcur, hfl, htx, -, hsafe⟩ := start_sus hS hp hc hrd hok hs'
      obtain ⟨W, ab, af, p, k, r, hfr⟩ := h4 hs'
      refine hsafe _ (safe_bind _ _ _ _ _ (safe_checkInterrupt_unw X tx htx W ab af p k r
        (eT.frames.trans hfr)) ?_)
      rintro b _ rfl
      rw [h2]
      cases b <;> exact hI hB hnf eT hcur hfl
  · rw [hrd] at h1; cases h1
  · -- A ready task.
    cases hs' : tc.suspended
    · obtain ⟨X, hB, hnf0, eT, hcur, hfl, hsafe⟩ := start_run hS hp hc hrd hok hs' h3
      have h0 := stackInv0_seq h4 eT
      have hnf : NoFresh X := hnf0.resolve_right fun h => not_stackInv0_sleepF h0
        (SleepFW.elimU h fun _ _ _ _ _ _ e => by obtain ⟨f, ws, -, hfr', -⟩ := h0; rw [hfr'] at e; cases e)
      exact hsafe _ (.inl ⟨⟨hB, .inl ⟨h0, hnf⟩, .inl hfl⟩, hcur⟩)
    · -- A new task, or a task that waited: it is suspended, and no value waits.
      obtain ⟨X, tx, hB, hnf0, eT, hcur, hfl, htx, htc, hsafe⟩ := start_sus hS hp hc hrd hok hs'
      have h0 := stackInv0_seq h4 eT
      have hnf : NoFresh X := hnf0.resolve_right fun h => not_stackInv0_sleepF h0
        (SleepFW.elimU h fun _ _ _ _ _ _ e => by obtain ⟨f, ws, -, hfr', -⟩ := h0; rw [hfr'] at e; cases e)
      refine hsafe _ (safe_bind _ _ _ _ _ (safe_checkInterruptN X tx htx
        (live_shape (stack_code (.inl ⟨h0, hnf⟩)))) ?_)
      rintro b X5 (⟨rfl, rfl, -⟩ | ⟨rfl, hL⟩ | ⟨rfl, hcn, hnu, rfl⟩)
      · simp only [Bool.not_false, ↓reduceIte, h3]
        exact .inl ⟨⟨hB, .inl ⟨h0, hnf⟩, .inl hfl⟩, hcur⟩
      · -- An expired timeout fires at the start of the quantum (U5b.2c).
        have hab := late_inv0 hP h0 hnf hB.oth hB.scopes hL
        exact hunw hB hfl hcur ⟨⟨.ofT hab.1.1, hab.1.2⟩, hab.2⟩ (parKeepAll_intFire hL)
      · -- The task is cancelled (stage X).
        have hab := abort_inv0 hP (hok.2.1 (htc ▸ hcn)).1 h0 hnf hB.oth .cancelled hnu
        exact hunw hB hfl hcur ⟨⟨.inr (.inr (.inl hab.1.1)), hab.1.2.d⟩, hab.2⟩
          (parKeepAll_aborted hnu .cancelled)
  · -- A task that its timer woke.
    obtain ⟨X, tx, hB, hnf0, eT, hcur, hfl, htx, htc, hsafe⟩ := start_sus hS hp hc hrd hok h2
    have hSA : SleepAny0 env tys B ann X := h4.seq eT
    -- The sleeper has a fresh continuation (U5g.7 part 2), or none.
    have hcase : (SleepInv0 env tys B ann X ∧ NoFresh X) ∨ SleepF env tys B ann X := by
      rcases hnf0 with hn | hfs
      · exact .inl ⟨hSA.resolve_right fun h => h.not_noFresh hn, hn⟩
      · refine .inr (SleepFW.elimU hfs fun _ _ _ _ _ _ e => ?_)
        rcases hSA with h | h
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfr0, -⟩ := h
          rw [hfr0] at e; cases e
        · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr0, -⟩ := h
          rw [hfr0] at e; cases e
    refine hsafe _ (safe_bind _ _ _ _ _ (safe_checkInterruptN X tx htx
      (live_shape hSA.code)) ?_)
    rintro b X5 (⟨rfl, rfl, hnl, hcu⟩ | ⟨rfl, hL⟩ | ⟨rfl, hcn, hnu, rfl⟩) <;>
      rcases hcase with ⟨hS3, hnf⟩ | hS3
    rotate_left
    · -- No interrupt: the clause frame goes on.
      rcases h3 with (hw' | ⟨-, x, hx, hm⟩) | ⟨-, hcn, hnu⟩ | ⟨-, hlf⟩
      rotate_right
      · exact (hnl.2 (hlf.keep eT.frames eT.cur fun x sc e _ => eT.scopes ▸ e)).elim
      rotate_left
      · exact (noLate_live hnl.1 (by rw [eT.expired]; exact hx) (by rw [eT.frames]; exact hm)).elim
      · obtain ⟨w, hw, hu⟩ := hcu (htc.trans hcn)
        rw [eT.frames] at hw
        rw [hnu w hw] at hu; cases hu
      simp only [Bool.not_false, ↓reduceIte, hw']
      refine safe_mono _ _ _ _ (sleep_wakeF env tys B ann hP X5 hS3 hB.oth) ?_
      rintro _ s' ⟨⟨⟨hF, hc⟩, hOS⟩, -, hfl'⟩
      have hR := run_after_step hB hfl (.inr (.inl hF)) hc.steady hOS.1
        (others_ok hB.oth hOS hc.steady).2.1 hOS.2.2.1 hOS.2.2.2 (.inl hfl')
        (parKeepAll_of_not (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr0, -⟩ := hS3; exact noForkTopP_code hfr0))
      exact .inl ⟨hR, hc.steady.view.2.1.trans hcur⟩
    · -- An expired timeout fires at the start of the quantum (U5b.2c): the wake value
      -- does not go to the stack.
      have hab := late_sleep hP hS3 hnf hB.oth hB.scopes hL
      exact hunw hB hfl hcur ⟨⟨.ofT hab.1.1, hab.1.2⟩, hab.2⟩ (parKeepAll_intFire hL)
    · -- A timeout or the failure of a child fires in a clause whose continuation is fresh:
      -- the clause frame unwinds (U5g.3 part A4).
      have hab := int_sleepFW hP hS3 hB.oth hB.scopes hL
      exact hunwF hB hfl hcur ⟨⟨hab.1.1.2, hab.1.2⟩, hab.2⟩ (parKeepAll_intFire hL)
    · -- The task is cancelled (stage X).
      have hab := abort_sleep hP (hok.2.1 (htc ▸ hcn)).1 hS3 hnf hB.oth .cancelled hnu
      exact hunw hB hfl hcur ⟨⟨.inr (.inr (.inl hab.1.1)), hab.1.2.d⟩, hab.2⟩
          (parKeepAll_aborted hnu .cancelled)
    · -- The task is cancelled while it sleeps in a fresh clause (U5g.3 part A4).
      have hab := abort_sleepF hP (hok.2.1 (htc ▸ hcn)).1 hS3 hB.oth .cancelled
      exact hunwF hB hfl hcur ⟨⟨abort_freshW (hok.2.1 (htc ▸ hcn)).1 hS3 .cancelled, hab.1.2.d⟩, hab.2⟩
          (parKeepAll_aborted hnu .cancelled)
    rcases h3 with (hw' | ⟨-, x, hx, hm⟩) | ⟨-, hcn, hnu⟩ | ⟨-, hlf⟩
    rotate_right
    · -- The failure of a child woke the task: the unwinding up to the scope starts.
      exact (hnl.2 (hlf.keep eT.frames eT.cur fun x sc e _ => eT.scopes ▸ e)).elim
    rotate_left
    · -- A timeout woke the task: a mark of its stack has an expired id, so it fires.
      exact (noLate_live hnl.1 (by rw [eT.expired]; exact hx) (by rw [eT.frames]; exact hm)).elim
    · -- A cancel woke the task: the cancel aborts it.
      obtain ⟨w, hw, hu⟩ := hcu (htc.trans hcn)
      rw [eT.frames] at hw
      rw [hnu w hw] at hu; cases hu
    simp only [Bool.not_false, ↓reduceIte, hw']
    refine safe_mono _ _ _ _ (sleep_wake env tys B ann hP X5 ⟨hS3, hnf⟩ hB.oth) ?_
    rintro _ s' ⟨⟨⟨⟨h0, hnf'⟩, hc⟩, hOS⟩, hpm⟩
    have hR := run_after_step hB hfl (.inl ⟨h0, hnf'⟩) hc.steady hOS.1
      (others_ok hB.oth hOS hc.steady).2.1 hOS.2.2.1 hOS.2.2.2 (.inr (.inl ⟨h0, hnf', hpm⟩))
      (parKeepAll_of_not (by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfr0, -⟩ := hS3; exact noForkTopP_code hfr0))
    exact .inl ⟨hR, hc.steady.view.2.1.trans hcur⟩

theorem runQuantumN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat) (S P : State)
    (c : Nat) (hS : SchedN env tys B ann S) (hp : Popped S P c) :
    Safe (runQuantum env c fuel) P fun _ s' => SchedN env tys B ann s' := by
  unfold runQuantum
  exact safe_bind _ _ P _ _ (startQuantumN env tys B ann hP S P c hS hp)
    fun _ s1 h1 => quantumLoopN env tys B ann hP fuel c s1 h1

/-- No deadlock between two rounds: while task 0 is not done, a run queue has a task or
a timer can wake a task. -/
theorem SchedN.live {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hS : SchedN env tys B ann s)
    (t : Weft.Sem.Task) (ht : s.tasks[0]? = some t) (hd : t.st ≠ .done)
    (hc : candidates s.queues = [])
    (hcs : ∀ (si : Nat) (sm : SimSt), s.sims[si]? = some sm → candidates sm.queues = [])
    (htm : s.timers = []) : False := by
  have hq : ∀ x ∈ qAll s, False := fun x hx => by
    rcases mem_qAll.mp hx with ⟨w, q, hq, hx⟩ | ⟨si, sm, w, q, hsm, hq, hx⟩
    · exact candidates_ne s.queues w q hq x hx hc
    · exact candidates_ne sm.queues w q hq x hx (hcs si sm hsm)
  -- The task of the largest number that is not done: it does not wait for a scope, since
  -- the children of a scope have larger numbers than its owner.
  have key : ∀ (n j : Nat) (t : Weft.Sem.Task), s.tasks.size - j ≤ n → s.tasks[j]? = some t →
      t.st ≠ .done → False := by
    intro n
    induction n with
    | zero =>
      intro j t hn ht _
      have := lt_of_getElem? ht; omega
    | succ n ih =>
      intro j t hn ht hd
      obtain ⟨t1, ht1, -, hst, -⟩ := hS.task j (lt_of_getElem? ht)
      rw [ht] at ht1; cases ht1
      rcases hst with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, h2, -⟩ | ⟨h1, -⟩ | ⟨h1, ⟨sid, h2⟩ | ⟨jn, h2⟩, -⟩ | ⟨h1, -⟩ |
        ⟨h1, ⟨ks, h2⟩, -⟩ | ⟨h1, -⟩ | ⟨h1, ⟨sid, h2⟩, -⟩
      rotate_right
      · -- A task at its `fork` mark waits for the tasks of the fork (stage FK).
        obtain ⟨sc, hsc, how, hnd⟩ := hS.held.scope j t sid ht h1 h2
        obtain ⟨c, hcm, tc, htc, hcd⟩ : ∃ c ∈ sc.children, ∃ tc : Weft.Sem.Task,
            s.tasks[c]? = some tc ∧ tc.st ≠ .done :=
          Classical.byContradiction fun hne => hnd fun c hcm tc htc =>
            Classical.byContradiction fun hst => hne ⟨c, hcm, tc, htc, hst⟩
        have hlt : sc.owner < c := (hS.scopes sid sc hsc).2 c hcm
        have hcs : c < s.tasks.size := lt_of_getElem? htc
        exact ih c tc (by omega) htc hcd
      rotate_right
      · exact hq j (hS.q.cover j t ht h1)
      rotate_right
      · -- An unwinding waits for a task with a larger number.
        obtain ⟨jn, -, hlt, tj, htj, hnd⟩ := hS.held.children j t ks ht h1 h2
        have hcs : jn < s.tasks.size := lt_of_getElem? htj
        exact ih jn tj (by omega) htj hnd
      · exact hq j (hS.q.cover j t ht h1)
      · exact hq j (hS.q.cover j t ht h1)
      · obtain ⟨k, hk⟩ := hS.tm.cover j t ht h1 h2
        rw [htm] at hk; cases hk
      · exact hd h1
      · obtain ⟨sc, hsc, how, hnd⟩ := hS.held.scope j t sid ht h1 h2
        obtain ⟨c, hcm, tc, htc, hcd⟩ : ∃ c ∈ sc.children, ∃ tc : Weft.Sem.Task,
            s.tasks[c]? = some tc ∧ tc.st ≠ .done :=
          Classical.byContradiction fun hne => hnd fun c hcm tc htc =>
            Classical.byContradiction fun hst => hne ⟨c, hcm, tc, htc, hst⟩
        have hlt : sc.owner < c := (hS.scopes sid sc hsc).2 c hcm
        have hcs : c < s.tasks.size := lt_of_getElem? htc
        exact ih c tc (by omega) htc hcd
      · -- A task that waits for a `join` waits for a task with a larger number.
        obtain ⟨hlt, tj, htj, hnd⟩ := hS.held.join j t jn ht h1 h2
        have hcs : jn < s.tasks.size := lt_of_getElem? htj
        exact ih jn tj (by omega) htj hnd
      · exact hq j (hS.q.cover j t ht h1)
  exact key s.tasks.size 0 t (by omega) ht hd

theorem schedRoundN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat) (S : State)
    (hS : SchedN env tys B ann S) :
    Safe (schedRound env fuel) S fun _ s' => SchedN env tys B ann s' := by
  have h0 : 0 < S.tasks.size := Nat.lt_of_le_of_lt (Nat.zero_le _) hS.cur
  obtain ⟨t0, ht0⟩ : ∃ t0, S.tasks[0]? = some t0 := ⟨_, Array.getElem?_eq_getElem h0⟩
  unfold schedRound
  refine safe_bind _ _ S _ (fun b s => s = S ∧ (b = false → t0.st ≠ .done)) ?_ ?_
  · unfold isDone
    simp only [Safe, run_bind, run_get, run_pure, ht0, Option.map_some, Option.getD_some]
    exact ⟨trivial, fun h e => by rw [e] at h; cases h⟩
  rintro b s1 ⟨hs1, hb⟩
  rw [hs1]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    refine safe_bind _ _ S _ _ (pick_safe S) ?_
    rintro r s2 (⟨hr0, hc, hcs, hs2⟩ | ⟨w, t, q, hr0, hq, ht, r1, hs2⟩ |
      ⟨si, sm, w, t, q, hr0, hsm, hq, ht, r1, r2, hs2⟩) <;> subst hr0 <;> rw [hs2]
    · have hsr : SusRd S := fun k t hk hr => by
        rcases mem_qAll.mp (hS.q.cover k t hk hr) with ⟨w, q, hq, hx⟩ | ⟨si, sm, w, q, hsm, hq, hx⟩
        · exact (candidates_ne S.queues w q hq k hx hc).elim
        · exact (candidates_ne sm.queues w q hq k hx (hcs si sm hsm)).elim
      refine safe_bind _ _ S _ _ (sched_advance S hS hsr) ?_
      rintro r s3 ⟨h3, hr⟩
      cases r
      · exact (hS.live t0 ht0 (hb rfl) hc hcs (hr rfl)).elim
      · exact safe_pure _ _ _ h3
    · dsimp only
      let P : State := { S with sched := r1, queues := S.queues.modify w (dequeue t) }
      refine safe_bind _ _ _ _ (fun _ s => s = P) (safe_modify _ _ _ rfl) ?_
      rintro _ s3 hs3
      rw [hs3]
      refine safe_bind _ _ _ _ _ (runQuantumN env tys B ann hP fuel S P t hS ?_)
        fun _ s4 h4 => safe_pure _ _ _ h4
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩, rfl, rfl, hS.sims, rfl,
        by simp [P], ?_, rfl⟩
      unfold qAll
      simp only [P, Array.toList_modify]
      exact (perm_modify_dequeue t q ht S.queues.toList w
        (by rw [Array.getElem?_toList]; exact hq)).append_right _
    · dsimp only
      let P : State := { S with sched := r1, sims := ((S.sims.set! si { sm with sched := r2 }).modify si
        (fun sm => { sm with queues := sm.queues.modify w (dequeue t) })) }
      refine safe_bind _ _ _ _ (fun _ s => s = P) (safe_modify _ _ _ rfl) ?_
      rintro _ s3 hs3
      rw [hs3]
      refine safe_bind _ _ _ _ _ (runQuantumN env tys B ann hP fuel S P t hS ?_)
        fun _ s4 h4 => safe_pure _ _ _ h4
      have hpos : 0 < sm.queues.size := hS.sims sm (Array.mem_of_getElem? hsm)
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩, rfl, rfl,
        by simp only [P]; rw [pick_sims_eq]; exact simsOk_set hS.sims si _ (by simpa using hpos), rfl,
        rfl, ?_, rfl⟩
      unfold qAll
      exact (List.Perm.append_left _ (simQ_pick S.sims si sm w t q r2 hsm hq ht)).trans List.perm_middle
  · exact safe_pure _ _ _ hS

/-- The run of the scheduler keeps `SchedN`. -/
theorem runAllN (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat) (s : State)
    (h : SchedN env tys B ann s) :
    Safe (runAll env fuel) s fun _ s' => SchedN env tys B ann s' := by
  unfold runAll
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine safe_bind _ _ s _ _ (safe_forIn_loop _ _
    (fun b s => b.1 = none ∧ SchedN env tys B ann s)
    (fun b s => b.1 = some () ∧ SchedN env tys B ann s) _ s ⟨rfl, h⟩ ?_) ?_
  · intro x _ b s hI
    refine safe_bind _ _ s _ _ (schedRoundN env tys B ann hP fuel s hI.2) ?_
    rintro r s1 h1
    cases r
    · exact safe_pure _ _ _ ⟨rfl, h1⟩
    · exact safe_pure _ _ _ ⟨rfl, h1⟩
  · rintro ⟨r, ⟨⟩⟩ s1 (⟨hr, -⟩ | ⟨hr, hq⟩)
    · simp only at hr; subst hr; exact trivial
    · simp only at hr; subst hr; exact safe_pure _ _ _ hq

/-- `enqueue 0` of the root task, the only task, gives `SchedN`. -/
theorem sched_start (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (S : State) (t : Weft.Sem.Task)
    (ht : S.tasks = #[t]) (hok : TaskOk t) (hst : t.st = .ready) (hc : S.cur = 0) (hsims : S.sims = #[]) (hQ : QEmpty S)
    (hqs : 0 < S.queues.size) (htm : S.timers = []) (hsco : ScopesOk env tys B S)
    (htm0 : ∀ x, ¬ TmIn x S.frames) (h0 : StackInv0 env tys B ann S) (hnf : NoFresh S) (hof : OthFree S)
    (hpm : PreMoveS env tys S)
    (hnu : ∀ w ∈ S.frames, isUnwind w = false) (hte : templFrames S = [])
    (hnsc : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), S.scopes[x]? ≠ some sc) :
    Safe (enqueue 0) S fun _ s' => SchedN env tys B ann s' := by
  have ht0 : S.tasks[0]? = some t := by simp [ht]
  have hsim : simIn (StackOf S 0) = none := by
    rw [← hc, stackOf_cur]
    exact simIn_shape (stack_code (.inl ⟨h0, hnf⟩)) (stackInv0_noSim (by rw [hsims]; rfl) h0)
  unfold Safe
  rw [run_enqueue S 0 t ht0 hok.2.2.2.1.1 hsim]
  show SchedN env tys B ann (enqG S 0 t)
  have e := enqState_seq S 0 t
  have hown := stackInv_own (.inl ⟨h0, hnf⟩ : StackInv env tys B ann S)
  have hemp : ∀ j, j ≠ 0 → StackOf S j = [] := by
    intro j hj
    rw [stackOf_ne (hc ▸ hj), ht]
    rcases j with _ | j
    · exact absurd rfl hj
    · simp
  have hsep : Sep S := by
    have hrn : ∀ j, recsOf S j = [] := fun j => by
      by_cases e : j = S.cur
      · rw [e, recsOf_cur]; exact hnf.frames
      · exact recsOf_nil fun k r hk hs _ => by
          have := hof.1 k r hk hs
          rw [ht] at this; simp at this; omega
    have hTF : ∀ j, TaskFr S j = flatU (StackOf S j) := fun j => by
      unfold TaskFr; rw [hrn j, List.append_nil]
    refine ⟨fun j k hjk w hw w' hw' => ?_, fun j hj w hw => ?_, ?_, .of_nil hte⟩
    · rw [hTF] at hw hw'
      by_cases hj : j = 0
      · rw [hemp k (hj ▸ Ne.symm hjk)] at hw'; cases hw'
      · rw [hemp j hj] at hw; cases hw
    · rw [hTF, hemp j (hc ▸ hj)] at hw; cases hw
    · refine markSep_none (fun j x ⟨_, hx⟩ => ?_)
      rw [hrn j, List.append_nil] at hx
      by_cases hj : j = 0
      · rw [hj, ← hc, stackOf_cur] at hx; exact htm0 x ⟨_, hx⟩
      · rw [hemp j hj] at hx; cases hx
  have hqa0 : qAll S = [] := List.eq_nil_iff_forall_not_mem.mpr fun x hx => by
    rcases mem_qAll.mp hx with ⟨w, q, hq, hx⟩ | ⟨si, sm, w, q, hsm, -, -⟩
    · rw [hQ w q hq] at hx; cases hx
    · rw [hsims] at hsm; simp at hsm
  have hP := qAll_enq S 0 t hqs
  rw [hqa0, List.nil_append] at hP
  let t' : Weft.Sem.Task := { t with worker := t.worker % max S.queues.size 1 }
  have hT : ∀ k, (enqG S 0 t).tasks[k]? = if k = 0 then some t' else none := by
    intro k
    rw [enqState_task, ht]
    rcases k with _ | k
    · simp [t']
    · simp
  have hsz : (enqG S 0 t).tasks.size = 1 := by rw [e.size, ht]; rfl
  have hv : TaskView (enqG S 0 t) 0 = enqG S 0 t := tv_self (e.cur.trans hc)
  have hnb : ∀ (i : Nat) (t1 : Weft.Sem.Task), (enqG S 0 t).tasks[i]? = some t1 →
      t1.st = .blocked → False := by
    intro i t1 hi hb
    rw [hT] at hi; split at hi
    · cases hi
      have e2 : TState.ready = TState.blocked := hst.symm.trans hb
      cases e2
    · cases hi
  refine ⟨by rw [hsz, e.cur, hc]; exact Nat.one_pos, by rw [show (enqG S 0 t).sims = S.sims from rfl, hsims]; exact simsOk_nil,
    by simpa [enqG] using hqs, .inl (noFresh_seq hnf e), e.sep hsep,
    TemplsOk.seq (env := env) (tys := tys) (B := B) (ann := ann) (.of_nil hte) e,
    e.ownF (stackInv_ownF (.inl ⟨h0, hnf⟩)),
    by rw [e.kept, e.heap]; exact hown.2, fun j hj => ?_,
    ⟨fun x hx => ?_, hP.nodup_iff.mpr (List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩), fun j t1 hj _ => ?_⟩,
    ⟨fun x hx => ?_, fun j t1 hj hb _ => ?_, fun k0 j seq v hm => ?_⟩, fun x sc e => hsco x sc e,
    ⟨fun i t1 _ hi hb _ => (hnb i t1 hi hb).elim, fun i t1 _ hi hb _ => (hnb i t1 hi hb).elim,
      fun i t1 _ hi hb _ => (hnb i t1 hi hb).elim, fun i t1 _ hi hb _ => (hnb i t1 hi hb).elim,
      fun x sc hx => absurd hx (hnsc x sc)⟩, fun _ => hsz, hof.congr e.conts (Nat.le_of_eq e.size.symm)⟩
  rotate_right
  · have : (enqG S 0 t).timers = [] := htm
    rw [this] at hm; cases hm
  · have hj0 : j = 0 := by rw [hsz] at hj; omega
    subst hj0
    obtain ⟨o1, o2, o3, o4, o5⟩ := hok
    refine ⟨t', by rw [hT]; rfl, ⟨(fun e => by rw [show t'.handle = t.handle from rfl, o1] at e; cases e),
      (fun e => by rw [show t'.cancel = t.cancel from rfl, o2] at e; cases e), ⟨fun si e => (by rw [show t'.sim = t.sim from rfl, o4.1] at e; cases e), o4.2⟩, .inl o5,
      .inl o5⟩, .inl ⟨hst, o3, ?_, ?_, fun _ => ?_⟩,
      fun hf => (hnf.noHas (by rw [hc]; exact hf.of_conts e.conts)).elim⟩
    · rw [hv]; exact stackInv0_seq h0 e
    · rw [hv]; exact hpm.frames e.frames
    · rw [hv, e.frames]; exact hnu
  · have hx0 : x = 0 := List.mem_singleton.mp (hP.mem_iff.mp hx)
    subst hx0
    exact ⟨t', by rw [hT]; rfl, hst⟩
  · have hj0 : j = 0 := by
      rw [hT] at hj; split at hj
      · assumption
      · cases hj
    subst hj0
    exact hP.mem_iff.mpr (List.mem_singleton_self 0)
  · have : (enqG S 0 t).timers = [] := htm
    rw [this] at hx; cases hx
  · rw [hT] at hj; split at hj
    · cases hj
      have e2 : TState.ready = TState.blocked := hst.symm.trans hb
      cases e2
    · cases hj

/-! ## The main theorem -/

/-- The program of a run whose `main` is a body of the fragment with no parameters has
no UB. -/
theorem mainProg_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat)
    (d : FnDecl) (b : BodyId) (cb : Body)
    (hmain : env.prog.fns.toList.find? (fun d => d.name == "main" && d.body.isSome) = some d)
    (hdb : d.body = some b) (hpar : d.params = #[]) (hB : B b) (he : EntryOk env b cb)
    (hlen : (parsOf cb).length = 0) (htys : env.tys = tys) (hmz : envSizeB tys cb = 0) :
    Safe (mainProg env fuel) (startState env) fun _ _ => True := by
  have hlen' : (parsOf cb).length = ([] : List Val).length := hlen
  unfold mainProg
  simp only [hmain, hdb, hpar, Array.toList_empty, pure_bind]
  refine safe_bind _ _ _ _ (fun f s1 => f = entryFrame b cb [] (argCells cb [] (startState env)) ∧
    s1 = allocState (argCells cb [] (startState env)).2 .moved) ?_ ?_
  · unfold Safe; rw [run_mkFrame' env b cb [] [] #[] _ he hlen']; exact ⟨rfl, rfl⟩
  rintro f s1 ⟨rfl, rfl⟩
  refine safe_bind _ _ _ _ (fun _ s2 => s2 = mainState b cb [] (startState env)) ?_ ?_
  · unfold Safe pushCode push enterBlock enterAt
    simp only [run_bind, run_modify]
    rw [run_top _ (entryFrame b cb [] _) ⟨_, rfl⟩]
    dsimp only
    rw [find_region_none env (entryFrame b cb [] _) _ he.reg]
    simp only [run_pure]
    rw [run_setTop _ (entryFrame b cb [] _) _ ⟨_, rfl⟩]
    rfl
  rintro _ s2 rfl
  -- The state after the push of the frame of `main`.
  let S := mainState b cb [] (startState env)
  have hv : schedView (argCells cb [] (startState env)).2 = schedView (startState env) :=
    (calm_argCells cb [] (startState env)).1
  simp only [schedView, Prod.mk.injEq] at hv
  obtain ⟨hvt, hvc, hvq, hvs, hvtm, hvsc, -, -, -⟩ := hv
  have hfr0 : (argCells cb [] (startState env)).2.frames = [] := frames_argCells _ _ _
  have hSf : S.frames = [.code (entryFrame b cb [] (argCells cb [] (startState env)))] := by
    show _ :: (argCells cb [] (startState env)).2.frames = _
    rw [hfr0]
  have hks : (startState env).kept.size ≤ (startState env).heap.size := Nat.le_refl _
  have hinv := start_inv env tys b cb [] (startState env) he hks hlen
    (own_sub (s := { startState env with frames := [] }) ⟨fun a ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha,
      fun a ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha, fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha, fun a ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha, rfl, fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha,
      fun a _ _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha,
      fun a _ ha => by simp [IsCell, parkFrames, contFrames, taskFrames, otherTaskFrames, stackFrames, heldFrames, templFrames, startState] at ha⟩ rfl rfl rfl fun a ha => by simp [startState] at ha)
  have hfrag := (frag_unique hP b cb hB he.body).1
  have hSI : StackInv0 env tys B ann S ∧ NoFresh S := by
    refine ⟨⟨_, [], cb, hSf, hB, he.body, ?_, rfl,
      ⟨(fun x hx => by
        simp only [RootOf, S, mainState, allocState] at hx; rw [hvt, hvc] at hx
        simp [startState, lastBody] at hx),
        .inl (by simp only [S, mainState, allocState]; rw [hvt, hvc]; simp [startState])⟩, ?_,
      views_entry (by simp [hmz])
      (fun j hj => absurd hj (by simp)) (fun a ha => by simp at ha)
      (fun j hj => absurd hj (by simp)), (.inr fun l c hl j hj e he => by
        have := envViews_caps _ _ _ _ hl
        subst this
        exact absurd hj (by simp)), fun p hp => by simp [entryFrame] at hp, rfl,
          topKont_of_ne (fun _ _ h => by simp at h) fun bd' hb' => by
            have e : env.prog.bodies[b]? = some cb := he.body
            change env.prog.bodies[b]? = _ at hb'
            rw [e] at hb'; cases hb'; exact he.kont⟩, ?_⟩
    rotate_right
    · exact NoFresh.keep (fun k r h => by simp [startState] at h)
        ((calm_argCells cb [] (startState env)).conts.eq_right (s' := S) rfl)
    · exact at_entry env tys cb _ _ S _ he.body he.reg htys hfrag rfl rfl he.entry
        (fun t ht => hP.envFree b cb hB he.body _ t (.inl ht))
        (fun t ht => hP.envFree b cb hB he.body _ t (.inr ht)) he.noUp hinv
    · rw [hSf]; exact List.pairwise_singleton _ _
  have hofS : OthFree S := by
    have hc := (calm_argCells cb [] (startState env)).conts.eq_right (s' := S) rfl
    have hz : S.conts.size = 0 := by rw [hc.1]; simp [startState]
    refine ⟨fun k r h _ => ?_, fun k r h _ => ?_⟩ <;>
      (have := (Array.getElem?_eq_some_iff.mp h).1; omega)
  have hpm : PreMoveS env tys S := preMoveS_top hSf he.body
    (.inr fun j e h => by have := envFieldB_lt h; omega)
  refine safe_bind _ _ _ _ (fun _ s3 => SchedN env tys B ann s3) (sched_start env tys B ann S
    { frames := [] } hvt ⟨rfl, rfl, rfl, ⟨rfl, rfl⟩, rfl⟩ rfl hvc hvs ?_ ?_ (hvtm.trans rfl)
    (fun x sc e => by
      have e' : (startState env).scopes[x]? = some sc := by rw [← hvsc]; exact e
      simp [startState] at e')
    (fun x ⟨_, hx⟩ => by rw [hSf] at hx; simp [flatU, flatW] at hx) hSI.1 hSI.2 hofS hpm
    (by rw [hSf]; intro w hw; rw [List.mem_singleton.mp hw]; rfl)
    (by
      have hcz : S.conts.size = 0 := by
        rw [show S.conts = (argCells cb [] (startState env)).2.conts from rfl,
          (calm_argCells cb [] (startState env)).conts.size]; rfl
      unfold templFrames; rw [Array.eq_empty_of_size_eq_zero hcz]; rfl)
    (fun x sc e => by
      have e' : (startState env).scopes[x]? = some sc := by rw [← hvsc]; exact e
      simp [startState] at e')) ?_
  · intro w q hq
    have : S.queues = Array.replicate (max env.workers 1) [] := hvq
    rw [this] at hq
    simp only [Array.getElem?_replicate] at hq
    split at hq
    · simp only [Option.some.injEq] at hq; exact hq.symm
    · cases hq
  · show 0 < (argCells cb [] (startState env)).2.queues.size
    rw [hvq]; simp only [startState, Array.size_replicate]; omega
  rintro _ s3 hq3
  refine safe_bind _ _ _ _ (fun _ s4 => SchedN env tys B ann s4)
    (runAllN env tys B ann hP fuel s3 hq3) ?_
  rintro _ s4 h4
  obtain ⟨t, ht⟩ : ∃ t, s4.tasks[0]? = some t :=
    ⟨_, Array.getElem?_eq_getElem (Nat.lt_of_le_of_lt (Nat.zero_le _) h4.cur)⟩
  unfold Safe taskOf
  simp only [run_bind, run_get, ht, run_pure]
  rcases t.result with _ | (_ | _ | _) <;> trivial

/-- The main theorem of stage M5. A run of a program whose `main` is a body of the
fragment with no parameters does not stop with UB, for each seed, number of workers and
amount of fuel. -/
theorem runMain_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (fuel : Nat)
    (d : FnDecl) (b : BodyId) (cb : Body)
    (hmain : env.prog.fns.toList.find? (fun d => d.name == "main" && d.body.isSome) = some d)
    (hdb : d.body = some b) (hpar : d.params = #[]) (hB : B b) (he : EntryOk env b cb)
    (hlen : (parsOf cb).length = 0) (htys : env.tys = tys) (hmz : envSizeB tys cb = 0)
    (msg : String) :
    (runMain env fuel).stop ≠ some (.ub msg) := by
  have hs := mainProg_safe env tys B ann hP fuel d b cb hmain hdb hpar hB he hlen htys hmz
  unfold Safe at hs
  unfold runMain
  revert hs
  generalize StateT.run (ExceptT.run (mainProg env fuel)) (startState env) = r
  rcases r with ⟨e | ⟨⟩, s'⟩
  · intro hs h
    simp only [Option.some.injEq] at h
    subst h
    exact hs
  · intro _ h; cases h

end Weft.Safety
