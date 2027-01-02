/-
Weft Track M, stage V: a call of `sim.clock.advance` while the task runs.

The call moves the clock of the simulation of the running task (`advanceClock`). The
timers of this clock that are due fire at once, while the task runs: each one wakes a
task that sleeps, or marks a timeout as expired (and wakes its task, if the task is
blocked in the block of the timeout). The running task is not blocked, so no timer wakes
it. Then the call gives the unit to its destination, as a native call.

The proof keeps `RunBase` through the timers that fire. It works on the state with all
the timers of the run: the timers that wait to fire, then the timers that stay
(`withRest`). The invariants of the timers (`TmInv`) read only the timers, not the keys
of the timers, so the new keys of the timers that stay do not change them.
-/
import Weft.Safety.RunN

namespace Weft.Safety
open Weft.Sem Weft.IR

/-! ## The invariants of the timers read only the timers -/

/-- Each timer of `xs` is a timer of `ys`, maybe with another key. -/
def TimersIn (xs ys : List ((Nat × Nat) × Timer)) : Prop :=
  ∀ e ∈ xs, ∃ k, (k, e.2) ∈ ys

theorem TimersIn.refl (xs : List ((Nat × Nat) × Timer)) : TimersIn xs xs :=
  fun e he => ⟨e.1, he⟩

/-- `TmInv` with the same tasks and timers that are the same, maybe with other keys. -/
theorem TmInv.ofIn {s s' : State} (h : TmInv s) (ht : s'.tasks = s.tasks)
    (h1 : TimersIn s'.timers s.timers) (h2 : TimersIn s.timers s'.timers) : TmInv s' := by
  refine ⟨fun e he => ?_, fun k t hk hb hsl => ?_, fun k0 j seq v hm => ?_⟩
  · obtain ⟨k, hk⟩ := h1 e he
    exact h.wake (k, e.2) hk
  · obtain ⟨k0, hm⟩ := h.cover k t (ht ▸ hk) hb hsl
    exact h2 _ hm
  · obtain ⟨k, hk⟩ := h1 _ hm
    rw [ht]; exact h.fresh k j seq v hk

/-! ## `RunBase` after a change of the scheduler part only -/

/-- `Others` reads only the frames, the cells and the continuations. -/
theorem Others.seq {s s' : State} (h : Others s) (e : SchedEq s s') : Others s' := by
  intro w hw l a ha
  have hc : contFrames s' = contFrames s := by unfold contFrames; rw [e.conts, e.cur]
  rw [e.taskFrames] at hw
  rw [e.heap, e.frames, hc]
  exact h w hw l a ha

/-- `RunBase` after a change of the parts of the scheduler: the other tasks keep their
invariants (`QCore`), and the record of the running task stays. -/
theorem RunBase.lift {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : RunBase env tys B ann s)
    (e : SchedEq s { s' with expired := s.expired }) (hq : QCore env tys B ann s' (· ≠ s'.cur))
    (hh : WaitHeld s') (hrun : s'.tasks[s'.cur]? = s.tasks[s.cur]?) : RunBase env tys B ann s' := by
  obtain ⟨t, ht, hok, hsus, hwk, hst⟩ := h.run
  have ho : Others s' := by have := h.oth.seq e; exact this
  have hT : TemplsOk env tys B ann s' := h.templ.congr e.heap e.kept e.conts e.nextId
  have h1 : OneTask env s' := by have := h.one.seq e; exact this
  have hsep : Sep s' := by have := e.sep h.sep; exact this
  exact ⟨hq.cur, hq.sims, hq.qsize, hsep, ho, hT,
    fun j hj hjc => hq.task j hj hjc, hq.q, hq.tm, ScopesOk.congr h.scopes e.scopes, hh,
    h1, ⟨t, by rw [hrun]; exact ht, hok.mono (Nat.le_of_eq e.simsz.symm), hsus, hwk, hst⟩,
    h.ofr.congr e.conts (Nat.le_of_eq e.size.symm)⟩

/-! ## A timer wakes a task that sleeps -/

/-- A timer wakes task `j`, which sleeps (`sched_wake` with `QCore`): the tasks of `X`
keep their invariants. -/
theorem wake_coreU {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {X : Nat → Prop}
    (hS : QCore env tys B ann s X) (j : Nat) (hj : X j)
    (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t) (hst : t.st = .blocked)
    (hsl : t.wait = some .sleep)
    (rest : List ((Nat × Nat) × Timer))
    (hw : ∀ e ∈ rest, (∃ j seq, e.2 = .wake j seq .unit) ∨ ∃ j id, e.2 = .timeout j id)
    (hsub : ∀ e ∈ rest, e ∈ s.timers)
    (htm : ∀ (k : Nat) (t' : Weft.Sem.Task), s.tasks[k]? = some t' → t'.st = .blocked →
      t'.wait = some .sleep → k ≠ j → ∃ key, (key, Timer.wake k t'.waitSeq .unit) ∈ rest) :
    StateT.run (ExceptT.run (wake j (some .unit))) { s with timers := rest } =
        (.ok (), wokeState' s rest j t) ∧
      SchedEq s (wokeState' s rest j t) ∧ QCore env tys B ann (wokeState' s rest j t) X ∧
      (WaitHeld s → WaitHeld (wokeState' s rest j t)) ∧
      ∀ si, enqKey { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j
        (wokeTask .unit t) = some si → si < s.sims.size := by
  obtain ⟨t0, ht0, hok, hst0, hHF0⟩ := hS.task j (lt_of_getElem? ht) hj
  rw [ht] at ht0; cases ht0
  have hasl : t.suspended = true ∧ SleepAny0 env tys B ann (TaskView s j) := by
    rcases hst0 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3, -, h5⟩ | ⟨h1, -⟩ | ⟨-, ⟨sid, h2⟩ | ⟨j', h2⟩, -⟩ |
      ⟨h1, -⟩ | ⟨-, ⟨ks, h2⟩, -⟩ | ⟨h1, -⟩ | ⟨-, ⟨sid, h2⟩, -⟩
    · rw [hst] at h1; cases h1
    · rw [hst] at h1; cases h1
    · exact ⟨h3, h5⟩
    · rw [hst] at h1; cases h1
    · rw [hsl] at h2; cases h2
    · rw [hsl] at h2; cases h2
    · rw [hst] at h1; cases h1
    · rw [hsl] at h2; cases h2
    · rw [hst] at h1; cases h1
    · rw [hsl] at h2; cases h2
  have hsim : ∀ si, enqKey { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j
      (wokeTask .unit t) = some si → si < s.sims.size := by
    have hc := hasl.2.flat
    have hn := hasl.2.simB
    rw [taskView_frames] at hc hn
    rw [tv_sims] at hn
    have e1 : StackOf { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j =
        StackOf s j := stackOf_modify { s with timers := rest } j j _ (fun _ => rfl)
    refine enqKey_lt (by simpa [wokeTask] using hok.2.2.1.1) ?_ ?_
    · rw [e1]; exact hc
    · rw [e1]; exact hn
  have hrun := run_wake { s with timers := rest } j t .unit ht hst hsim
  have e : SchedEq s (wokeState' s rest j t) :=
    SchedEq.trans (s2 := { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) })
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, by simp, stackOf_tasks rfl rfl (tf_modify _ _ _ fun _ => rfl), rfl,
      .inl (rootOf_tasks rfl (tf_modify _ _ _ fun _ => rfl)), ts_modify _ _ _ fun _ => ⟨rfl, rfl⟩, rfl,
      (by first | rfl | (simp [P]; done) | (simp; done))⟩
      (enqS_seq _ _ _)
  obtain ⟨A, B, hT, hB⟩ := wokeState'_task s rest j t ht
  have hjq : j ∉ qAll s := fun hm => by
    obtain ⟨t1, ht1, hr⟩ := hS.q.ready j hm
    rw [ht] at ht1; cases ht1; rw [hst] at hr; cases hr
  have hP := enqS_qAll { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } j
    (wokeTask .unit t) hS.qsize hsim hS.sims
  have hq1 : qAll { s with timers := rest, tasks := s.tasks.modify j (wokeTask .unit) } = qAll s := rfl
  rw [hq1] at hP
  have hfr : ∀ k0 j' seq v, (k0, Timer.wake j' seq v) ∈ rest → ∃ t1 : Weft.Sem.Task,
      (wokeState' s rest j t).tasks[j']? = some t1 ∧ seq ≤ t1.waitSeq ∧
        (seq = t1.waitSeq → t1.st = .blocked ∧ t1.wait = some .sleep) := by
    intro k0 j' seq v hm
    obtain ⟨t0, ht0, hle, heq⟩ := hS.tm.fresh k0 j' seq v (hsub _ hm)
    by_cases ej : j = j'
    · subst ej; rw [ht] at ht0; cases ht0
      refine ⟨{ wokeTask .unit t with worker := A, simWorker := B }, by rw [hT]; simp, ?_, fun e => ?_⟩
      · simp only [wokeTask]; omega
      · simp only [wokeTask] at e; omega
    · exact ⟨t0, by rw [hT]; simp [ej, ht0], hle, heq⟩
  refine ⟨hrun, e, ⟨e.cur ▸ e.size ▸ hS.cur, enqS_simsOk _ _ _ hS.sims, by
      rw [show (wokeState' s rest j t).queues.size = s.queues.size from enqS_qsize _ _ _]
      exact hS.qsize,
    fun k hk hX => ?_, ⟨fun x hx => ?_, ?_, fun k t' hk ht' => ?_⟩, ⟨hw, fun k t' hk ht' hsk => ?_,
      hfr⟩⟩, fun hH => ?_, hsim⟩
  · by_cases ejk : j = k
    · subst ejk
      refine ⟨{ wokeTask .unit t with worker := A, simWorker := B },
        by rw [hT]; simp, ?_, .inr (.inl ⟨rfl, hasl.1, .inl (.inl rfl), hasl.2.seq (e.view hS.cur j)⟩),
          fun hf => SleepFW.seq (hHF0 (hf.of_conts e.conts)) (e.view hS.cur j)⟩
      obtain ⟨h1, h2, ⟨h3, h4⟩, h5, h6⟩ := hok
      exact ⟨h1, h2, ⟨h3.mono (by sims_le), hB h4⟩, h5, h6⟩
    · refine taskInv_rec (hS.task k (e.size ▸ hk) hX) (e.view hS.cur k) fun t1 ht1 => ⟨t1, ?_, ⟨rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
      rw [hT]; simp [ejk, ht1]
  · rcases List.mem_append.mp (hP.mem_iff.mp hx) with hx | hx
    · have hne : x ≠ j := fun e => hjq (e ▸ hx)
      rw [hT]; simp only [Ne.symm hne, ↓reduceIte]
      exact hS.q.ready x hx
    · rw [List.mem_singleton.mp hx, hT]; simp [wokeTask]
  · exact hP.nodup_iff.mpr (List.nodup_append.mpr ⟨hS.q.nodup, by simp,
      fun a ha b hb e => hjq (by rw [List.mem_singleton.mp hb] at e; exact e ▸ ha)⟩)
  · refine hP.mem_iff.mpr ?_
    by_cases ejk : j = k
    · subst ejk; exact List.mem_append_right _ (List.mem_singleton_self _)
    · rw [hT] at hk; simp only [ejk, ↓reduceIte] at hk
      exact List.mem_append_left _ (hS.q.cover k t' hk ht')
  · by_cases ejk : j = k
    · subst ejk; rw [hT] at hk; simp only [↓reduceIte, Option.some.injEq] at hk
      subst hk; cases ht'
    · rw [hT] at hk; simp only [ejk, ↓reduceIte] at hk
      exact htm k t' hk ht' hsk (Ne.symm ejk)
  · refine WaitHeld.mono hH (fun _ sc e => ⟨sc, e, rfl, rfl⟩) (fun i t' _ hi hb hwt hw5 => ?_)
      (fun c tc htc => ?_) fun h => h.seq e
    · rw [hT] at hi
      by_cases ej : j = i
      · subst ej; simp only [↓reduceIte, Option.some.injEq] at hi; subst hi; cases hb
      · simp only [ej, ↓reduceIte] at hi; exact ⟨t', hi, hb, hwt⟩
    · by_cases ej : j = c
      · subst ej; rw [ht] at htc; cases htc
        refine ⟨{ wokeTask .unit t with worker := A, simWorker := B }, by rw [hT]; simp, fun e => ?_⟩
        simp [wokeTask] at e
      · exact ⟨tc, by rw [hT]; simp [ej, htc], id⟩

/-- A timeout wakes task `j` (`sched_wakeN` with `QCore`): the task is blocked and has a
live mark with an expired id. -/
theorem wake_coreN {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {X : Nat → Prop}
    (hS : QCore env tys B ann s X) (j : Nat) (hj : X j)
    (t : Weft.Sem.Task) (ht : s.tasks[j]? = some t) (hb : t.st = .blocked)
    (hmk : ∃ x ∈ s.expired, TmIn x ((StackOf s j).takeWhile (fun w => !isUnwind w))) :
    StateT.run (ExceptT.run (wake j none)) s = (.ok (), wokeN s j t) ∧
      SchedEq s (wokeN s j t) ∧ QCore env tys B ann (wokeN s j t) X ∧
      (WaitHeld s → WaitHeld (wokeN s j t)) ∧
      ∀ si, enqKey { s with tasks := s.tasks.modify j wokeTaskN } j (wokeTaskN t) = some si →
        si < s.sims.size := by
  obtain ⟨t0, ht0, hok, hst0, -⟩ := hS.task j (lt_of_getElem? ht) hj
  rw [ht] at ht0; cases ht0
  have hf : t.wait ≠ some .sleep ∨ WokeT (TaskView s j) { t with wake := none } := by
    rcases hst0 with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, -, -, h5⟩ | ⟨h1, -⟩ | ⟨-, hw, -, -, h5, -⟩ | ⟨h1, -⟩ |
      ⟨-, ⟨ks, hw⟩, -, -, h5, -⟩ | ⟨h1, -⟩ | ⟨-, ⟨sid, hw⟩, -, -, h5⟩
    rotate_right
    · exact .inl (by rw [hw]; intro h; cases h)
    rotate_right
    · rw [hb] at h1; cases h1
    rotate_right
    · exact .inl (by rw [hw]; intro h; cases h)
    · rw [hb] at h1; cases h1
    · rw [hb] at h1; cases h1
    · refine .inr (.inl (.inr ⟨rfl, ?_⟩))
      rw [tv_expired, taskView_frames]; exact hmk
    · rw [hb] at h1; cases h1
    · rcases hw with ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> exact .inl (by intro h; cases h)
    · rw [hb] at h1; cases h1
  obtain ⟨e, hq, hk⟩ := wake_core hS j hj t ht hb hf
  refine ⟨run_wakeN s j t ht hb hk, e, hq, fun hH => ?_, hk⟩
  refine WaitHeld.mono hH (fun _ sc e => ⟨sc, e, rfl, rfl⟩) (fun i t' w hi hb' hw _ => ?_) (fun c tc htc => ?_)
    fun h => h.keep (.inl rfl) fun k => ?_
  rotate_right
  · rw [wake_tasks]
    cases hxk : s.tasks[k]? with
    | none => rfl
    | some x =>
      by_cases ejk : j = k
      · subst ejk; rw [ht] at hxk; cases hxk; simp [wokeTaskN]
      · simp [ejk]
  · rw [wake_tasks] at hi
    cases hx : s.tasks[i]? with
    | none => rw [hx] at hi; cases hi
    | some x =>
      rw [hx] at hi
      by_cases e : j = i
      · subst e; simp only [Option.map_some, ↓reduceIte, Option.some.injEq] at hi
        subst hi; simp [wokeTaskN] at hb'
      · simp only [Option.map_some, e, ↓reduceIte, Option.some.injEq] at hi
        subst hi; exact ⟨_, rfl, hb', hw⟩
  · rw [wake_tasks, htc]
    by_cases e : j = c
    · subst e; rw [ht] at htc; cases htc
      exact ⟨_, rfl, fun e => by simp [wokeTaskN] at e⟩
    · exact ⟨tc, by simp [e], id⟩

/-! ## The invariant while the due timers fire -/

/-- The state with the timers `KL` after its timers. -/
abbrev withRest (X : State) (KL : List ((Nat × Nat) × Timer)) : State :=
  { X with timers := X.timers ++ KL }

/-- `SchedEq` does not read the timers or the expired ids. -/
theorem SchedEq.retm {A B : State} (h : SchedEq A B) (T1 T2 : List ((Nat × Nat) × Timer))
    (E : List Nat) :
    SchedEq { A with timers := T1, expired := E } { B with timers := T2, expired := E } :=
  ⟨h.heap, h.kept, h.capture, h.frames, h.lins, h.conts, h.nextId, h.cur, h.size, h.stk,
    h.scopes, h.root, h.tsc, rfl, h.simsz⟩

/-- The invariant while the due timers of `sim.clock.advance` fire, from the state `s0`
where the call started. The timers `KL` stay after the call (with other keys). The
other tasks keep their invariants on the state with all the timers. The stack and the
record of the running task do not change. Only more ids can be expired. -/
structure AdvJ (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s0 : State) (KL : List ((Nat × Nat) × Timer)) (X : State) : Prop where
  core : QCore env tys B ann (withRest X KL) (· ≠ X.cur)
  held : WaitHeld (withRest X KL)
  seq : SchedEq s0 { X with expired := s0.expired }
  exp : ∀ z ∈ s0.expired, z ∈ X.expired
  crec : X.tasks[X.cur]? = s0.tasks[s0.cur]?
  run : ∃ t : Weft.Sem.Task, s0.tasks[s0.cur]? = some t ∧ t.st = .running
  due : ∀ e ∈ X.timers, e.1.1 ≤ X.now
  flow : X.flow = s0.flow

/-- A blocked task is not the running task. -/
theorem AdvJ.ne_cur {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s0 : State} {KL : List ((Nat × Nat) × Timer)} {X : State}
    (h : AdvJ env tys B ann s0 KL X) {j : Nat} {t : Weft.Sem.Task} (ht : X.tasks[j]? = some t)
    (hb : t.st = .blocked) : j ≠ X.cur := by
  rintro rfl
  obtain ⟨t0, ht0, hr⟩ := h.run
  rw [h.crec, ht0] at ht; cases ht; rw [hr] at hb; cases hb

/-- The first timer goes, and no task that sleeps needs it. -/
theorem AdvJ.drop {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s0 : State} {KL : List ((Nat × Nat) × Timer)} {X : State}
    (h : AdvJ env tys B ann s0 KL X) {e : (Nat × Nat) × Timer} {rest : List ((Nat × Nat) × Timer)}
    (hts : X.timers = e :: rest)
    (hn : ∀ (k : Nat) (t' : Weft.Sem.Task), X.tasks[k]? = some t' → t'.st = .blocked →
      t'.wait = some .sleep → e.2 = Timer.wake k t'.waitSeq .unit →
        ∃ key, (key, Timer.wake k t'.waitSeq .unit) ∈ rest ++ KL) :
    AdvJ env tys B ann s0 KL { X with timers := rest } := by
  have hY : (withRest X KL).timers = e :: (rest ++ KL) := by
    show X.timers ++ KL = _; rw [hts]; rfl
  have hsub : ∀ x ∈ rest ++ KL, x ∈ (withRest X KL).timers := fun x hx => by
    rw [hY]; exact List.mem_cons_of_mem _ hx
  have e0 : SchedEq (withRest X KL) (withRest { X with timers := rest } KL) :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl, rfl⟩
  have hc := h.core
  refine ⟨⟨hc.cur, hc.sims, hc.qsize, fun k hk hX => ?_, ⟨fun x hx => hc.q.ready x hx, hc.q.nodup, fun k t hk h => hc.q.cover k t hk h⟩, ⟨fun x hx => hc.tm.wake x (hsub x hx),
    fun k t' hk hb hsk => ?_, fun k0 j seq v hm => hc.tm.fresh k0 j seq v (hsub _ hm)⟩⟩,
    WaitHeld.congr h.held rfl rfl,
    h.seq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl, rfl⟩,
    h.exp, h.crec, h.run,
    fun x hx => h.due x (by rw [hts]; exact List.mem_cons_of_mem _ hx), h.flow⟩
  · exact taskInv_rec (hc.task k hk hX) (e0.view hc.cur k) fun t1 ht1 => ⟨t1, ht1, ⟨rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩
  · obtain ⟨key, hm⟩ := hc.tm.cover k t' hk hb hsk
    rw [hY] at hm
    rcases List.mem_cons.mp hm with e1 | hm
    · exact hn k t' hk hb hsk (by rw [← e1])
    · exact ⟨key, hm⟩

/-- More expired ids keep the invariant. -/
theorem AdvJ.expire {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s0 : State} {KL : List ((Nat × Nat) × Timer)} {X : State}
    (h : AdvJ env tys B ann s0 KL X) (E : List Nat) (hE : ∀ x ∈ X.expired, x ∈ E) :
    AdvJ env tys B ann s0 KL { X with expired := E } := by
  have hc := h.core
  refine ⟨⟨hc.cur, hc.sims, hc.qsize, fun k hk hX => ?_, ⟨fun x hx => hc.q.ready x hx, hc.q.nodup, fun k t hk h => hc.q.cover k t hk h⟩, ⟨hc.tm.wake, hc.tm.cover, hc.tm.fresh⟩⟩,
    WaitHeld.congr h.held rfl rfl, h.seq, fun z hz => hE z (h.exp z hz), h.crec, h.run, h.due, h.flow⟩
  obtain ⟨t, ht, hok, hst, hHF⟩ := hc.task k hk hX
  refine ⟨t, ht, hok, ?_, fun hf => ?_⟩
  · rw [show TaskView (withRest { X with expired := E } KL) k = _ from
      taskView_exp (withRest X KL) E (withRest X KL).scopes k]
    exact taskSt_exp hst E (fun x hx => hE x (by rw [tv_expired] at hx; exact hx))
      (by rw [tv_scopes]; exact .refl _)
  · rw [show TaskView (withRest { X with expired := E } KL) k = _ from
      taskView_exp (withRest X KL) E (withRest X KL).scopes k]
    exact SleepFW.exp (hHF hf) E (by rw [tv_scopes]; exact .refl _)

/-- A wake timer fires: it wakes its task, or the task does not wait for it. -/
theorem advJ_wake {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s0 : State} {KL : List ((Nat × Nat) × Timer)} {X : State}
    (h : AdvJ env tys B ann s0 KL X) (at_ sq j seq : Nat) (rest : List ((Nat × Nat) × Timer))
    (hts : X.timers = ((at_, sq), .wake j seq .unit) :: rest) :
    (((({ X with timers := rest } : State).tasks[j]?).any fun x =>
        x.st == .blocked && x.waitSeq == seq) = true →
      Safe (wake j (some .unit)) { X with timers := rest } fun _ s' =>
        AdvJ env tys B ann s0 KL s' ∧ s'.timers = rest) ∧
    (((({ X with timers := rest } : State).tasks[j]?).any fun x =>
        x.st == .blocked && x.waitSeq == seq) = false →
      AdvJ env tys B ann s0 KL { X with timers := rest }) := by
  have hc := h.core
  have hY : (withRest X KL).timers = ((at_, sq), .wake j seq .unit) :: (rest ++ KL) := by
    show X.timers ++ KL = _; rw [hts]; rfl
  have hsub : ∀ x ∈ rest ++ KL, x ∈ (withRest X KL).timers := fun x hx => by
    rw [hY]; exact List.mem_cons_of_mem _ hx
  refine ⟨fun hok => ?_, fun hok => h.drop hts fun k t' hk hb hsk he => ?_⟩
  · cases hj : X.tasks[j]? with
    | none => simp [hj] at hok
    | some t =>
      simp only [hj, Option.any_some, Bool.and_eq_true, beq_iff_eq] at hok
      have hb : t.st = .blocked := by
        cases e : t.st <;> rw [e] at hok <;> first | rfl | exact absurd hok.1 (by decide)
      have hsl : t.wait = some .sleep := by
        obtain ⟨t0, ht0, -, heq⟩ := hc.tm.fresh _ j seq .unit (by rw [hY]; exact List.mem_cons_self ..)
        have ht0' : X.tasks[j]? = some t0 := ht0
        rw [hj] at ht0'; cases ht0'
        exact (heq hok.2.symm).2
      have hjc : j ≠ X.cur := h.ne_cur hj hb
      obtain ⟨-, e, hq, hH, hk⟩ := wake_coreU hc j hjc t hj hb hsl (rest ++ KL)
        (fun x hx => hc.tm.wake x (hsub x hx)) hsub fun k t' hk hb' hsk hkj => by
          obtain ⟨key, hm⟩ := hc.tm.cover k t' hk hb' hsk
          rw [hY] at hm
          rcases List.mem_cons.mp hm with e1 | hm
          · simp only [Prod.mk.injEq, Timer.wake.injEq] at e1
            exact absurd e1.2.1 hkj
          · exact ⟨key, hm⟩
      unfold Safe
      rw [run_wake { X with timers := rest } j t .unit hj hb hk]
      obtain ⟨A, B', hT, -⟩ := wokeState'_task X rest j t hj
      refine ⟨⟨hq, hH h.held, h.seq.trans (e.retm X.timers rest s0.expired), h.exp, ?_, h.run,
        fun x hx => h.due x (by rw [hts]; exact List.mem_cons_of_mem _ hx), h.flow⟩, rfl⟩
      show (wokeState' X rest j t).tasks[X.cur]? = _
      rw [hT X.cur]; simp only [hjc, ↓reduceIte]; exact h.crec
  · simp only [Timer.wake.injEq] at he
    obtain ⟨rfl, rfl, -⟩ := he
    simp [show X.tasks[j]? = some t' from hk, hb] at hok
    exact absurd hok (by decide)

/-- A timeout timer fires: its id is expired, and it wakes its task, if the task is
blocked in the block of the timeout. -/
theorem advJ_timeout {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s0 : State} {KL : List ((Nat × Nat) × Timer)} {X : State}
    (h : AdvJ env tys B ann s0 KL X) (at_ sq j id : Nat) (rest : List ((Nat × Nat) × Timer))
    (hts : X.timers = ((at_, sq), .timeout j id) :: rest) :
    (X.tasks[j]? = none → AdvJ env tys B ann s0 KL { X with timers := rest }) ∧
      ∀ t, X.tasks[j]? = some t →
        (t.st = .done → AdvJ env tys B ann s0 KL { X with timers := rest }) ∧
        (t.st ≠ .done →
          (((StackOf X j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = true →
            Safe (wake j none) { X with timers := rest, expired := X.expired ++ [id] }
              fun _ s' => AdvJ env tys B ann s0 KL s' ∧ s'.timers = rest) ∧
        (t.st ≠ .done →
          (((StackOf X j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = false →
            AdvJ env tys B ann s0 KL { X with timers := rest, expired := X.expired ++ [id] }) := by
  have hD : AdvJ env tys B ann s0 KL { X with timers := rest } :=
    h.drop hts fun _ _ _ _ _ e => by cases e
  have hX := hD.expire (X.expired ++ [id]) (fun x hx => List.mem_append_left _ hx)
  refine ⟨fun _ => hD, fun t ht => ⟨fun _ => hD, fun _ hhas => ?_, fun _ _ => hX⟩⟩
  simp only [Bool.and_eq_true] at hhas
  obtain ⟨hA, hb⟩ := hhas
  obtain ⟨f, hf, hfx⟩ := List.any_eq_true.mp hA
  have hb' : t.st = .blocked := by
    cases e : t.st <;> rw [e] at hb <;> first | rfl | cases hb
  split at hfx
  · rename_i x th
    simp only [beq_iff_eq] at hfx
    subst hfx
    have ht2 : ({ X with timers := rest, expired := X.expired ++ [x] } : State).tasks[j]? = some t := ht
    have hjc : j ≠ X.cur := hX.ne_cur ht2 hb'
    obtain ⟨-, e, hq, hH, hk⟩ := wake_coreN hX.core j hjc t ht2 hb' ⟨x,
      List.mem_append_right _ (List.mem_singleton_self _), th, mem_flatU.mpr (.inl hf)⟩
    unfold Safe
    rw [run_wakeN _ j t ht2 hb' hk]
    refine ⟨⟨hq, hH hX.held, hX.seq.trans (e.retm rest rest s0.expired), hX.exp, ?_, h.run,
      hX.due, hX.flow⟩, rfl⟩
    show (wokeN { X with timers := rest, expired := X.expired ++ [x] } j t).tasks[X.cur]? = _
    rw [wake_tasks]
    have hc' := hX.crec
    simp only at hc'
    cases hxc : X.tasks[X.cur]? with
    | none => rw [hxc] at hc'; rw [← hc']; rfl
    | some y =>
      simp only [Option.map_some, hjc, ↓reduceIte]
      rw [← hxc]; exact hc'
  · cases hfx

/-! ## The firing of all the due timers -/

/-- `safe_forIn_loop` with an invariant that can read the rest of the list. -/
theorem safe_forIn_rem {α β} (xs : List α) (b : β) (I : List α → β → State → Prop)
    (Q : β → State → Prop) (F : α → β → M (ForInStep β)) (s : State) (hb : I xs b s)
    (hF : ∀ x r b s, I (x :: r) b s → Safe (F x b) s fun res s' => match res with
      | .yield b' => I r b' s'
      | .done b' => Q b' s') :
    Safe (forIn xs b F) s fun b' s' => I [] b' s' ∨ Q b' s' := by
  induction xs generalizing b s with
  | nil => exact safe_pure _ _ _ (Or.inl hb)
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine safe_bind _ _ s _ _ (hF x xs b s hb) ?_
    rintro r s1 hr
    cases r with
    | done b' => exact safe_pure _ _ _ (Or.inr hr)
    | yield b' => exact ih b' s1 hr

/-- `fireTimers` when each timer is due: each timer fires, and no timer is left. Each
fired timer keeps `J`, and the timers after it are the timers that are left. -/
theorem fireTimers_all (J : State → Prop) (s : State) (h : J s)
    (hdue : ∀ s, J s → ∀ e ∈ s.timers, e.1.1 ≤ s.now)
    (hw : ∀ s, J s → ∀ e ∈ s.timers, (∃ j seq, e.2 = .wake j seq .unit) ∨ ∃ j id, e.2 = .timeout j id)
    (hstep : ∀ s, J s → ∀ at_ sq j seq rest, s.timers = ((at_, sq), .wake j seq .unit) :: rest →
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = true →
        Safe (wake j (some .unit)) { s with timers := rest } fun _ s' => J s' ∧ s'.timers = rest) ∧
      (((({ s with timers := rest } : State).tasks[j]?).any fun x =>
          x.st == .blocked && x.waitSeq == seq) = false → J { s with timers := rest }))
    (hto : ∀ s, J s → ∀ at_ sq j id rest, s.timers = ((at_, sq), .timeout j id) :: rest →
      (s.tasks[j]? = none → J { s with timers := rest }) ∧
      ∀ t, s.tasks[j]? = some t →
        (t.st = .done → J { s with timers := rest }) ∧
        (t.st ≠ .done →
          (((StackOf s j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = true →
            Safe (wake j none) { s with timers := rest, expired := s.expired ++ [id] }
              fun _ s' => J s' ∧ s'.timers = rest) ∧
        (t.st ≠ .done →
          (((StackOf s j).takeWhile (fun w => !isUnwind w)).any (fun f => match f with
              | .timeout x _ => x == id
              | _ => false) && t.st == .blocked) = false →
            J { s with timers := rest, expired := s.expired ++ [id] })) :
    Safe fireTimers s fun _ s' => J s' ∧ s'.timers = [] := by
  unfold fireTimers
  refine safe_bind _ _ s _ (fun r s' => s' = s ∧ r = s) ⟨rfl, rfl⟩ ?_
  rintro _ _ ⟨rfl, rfl⟩
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine safe_bind _ _ _ _ _ (safe_forIn_rem _ _ (fun r _ s => J s ∧ s.timers.length < r.length)
    (fun _ s => J s ∧ s.timers = []) _ _ ⟨h, by simp⟩ ?_) ?_
  · intro x r b s1 ⟨hI, hlen⟩
    refine safe_bind _ _ s1 _ (fun r s' => s' = s1 ∧ r = s1) ⟨rfl, rfl⟩ ?_
    rintro r' s2 ⟨hs, hr⟩
    subst hr; subst hs
    cases hts : s2.timers with
    | nil => exact safe_pure _ _ _ ⟨hI, hts⟩
    | cons e rest =>
      obtain ⟨⟨at_, sq⟩, tm⟩ := e
      have hle0 : at_ ≤ s2.now := hdue s2 hI _ (by rw [hts]; exact List.mem_cons_self ..)
      have hlr : rest.length < r.length := by
        rw [hts] at hlen; simp only [List.length_cons] at hlen; omega
      rcases hw s2 hI _ (by rw [hts]; exact List.mem_cons_self ..) with ⟨j, seq, htm⟩ | ⟨j, id, htm⟩
      rotate_right
      · simp only at htm
        subst htm
        refine safe_bind _ _ s2 _ (fun r s' => s' = s2 ∧ r = s2) ⟨rfl, rfl⟩ ?_
        rintro r3 s3 ⟨hs, hr⟩
        rw [hs, hr]
        split
        · rename_i hgt; exact absurd hle0 (Nat.not_le.mpr hgt)
        refine safe_bind _ _ s2 _ (fun _ s' => s' = { s2 with timers := rest }) rfl ?_
        rintro _ s4 hs4
        rw [hs4]
        dsimp only
        obtain ⟨h1, h2⟩ := hto s2 hI at_ sq j id rest hts
        refine safe_bind _ _ _ _ (fun r s' => s' = { s2 with timers := rest } ∧
          r = ((s2.tasks[j]?).map (·.st == .done)).getD true) ⟨rfl, rfl⟩ ?_
        rintro r5 s5 ⟨hs5, hr5⟩
        subst hs5; subst hr5
        cases htj : s2.tasks[j]? with
        | none =>
          simp only [Option.map_none, Option.getD_none, ↓reduceIte]
          exact safe_pure _ _ _ ⟨h1 htj, hlr⟩
        | some t =>
          obtain ⟨hd1, hd2, hd3⟩ := h2 t htj
          by_cases hdn : t.st = .done
          · simp only [Option.map_some, Option.getD_some, hdn]
            exact safe_pure _ _ _ ⟨hd1 hdn, hlr⟩
          have hb : (t.st == TState.done) = false := by
            cases e : t.st <;> first | exact absurd e hdn | rfl
          simp only [Option.map_some, Option.getD_some, hb, Bool.false_eq_true, ↓reduceIte]
          let S2 : State := { s2 with timers := rest, expired := s2.expired ++ [id] }
          refine safe_bind _ _ _ _ (fun _ s' => s' = S2) rfl ?_
          rintro _ s6 hs6
          subst hs6
          have hlive : Safe (liveFrames j) S2 fun r s' =>
              s' = S2 ∧ r = (StackOf s2 j).takeWhile (fun w => !isUnwind w) := by
            unfold liveFrames framesOf
            simp only [Safe, run_bind, run_get, run_pure]
            by_cases e : j = s2.cur
            · have e' : (j == S2.cur) = true := by simp [S2, e]
              simp only [e', ↓reduceIte]
              exact ⟨rfl, by rw [e, stackOf_cur]⟩
            · have e' : (j == S2.cur) = false := by simp [S2, e]
              simp only [e', Bool.false_eq_true, ↓reduceIte]
              exact ⟨rfl, by rw [stackOf_ne e]⟩
          refine safe_bind _ _ _ _ _ hlive ?_
          rintro r7 s7 ⟨hs7, hr7⟩
          subst hs7; subst hr7
          have htk : Safe (taskOf j) S2 fun r s' => s' = S2 ∧ r = t := by
            unfold taskOf
            simp only [Safe, run_bind, run_get]
            have : S2.tasks[j]? = some t := htj
            simp only [this, run_pure]
            exact ⟨trivial, trivial⟩
          refine safe_bind _ _ _ _ _ htk ?_
          rintro r8 s8 ⟨hs8, hr8⟩
          subst hs8; subst hr8
          split
          · rename_i hhas
            exact safe_bind _ _ _ _ _ (hd2 hdn hhas) fun _ s' hs' =>
              safe_pure _ _ _ ⟨hs'.1, by rw [hs'.2]; exact hlr⟩
          · rename_i hhas
            exact safe_pure _ _ _ ⟨hd3 hdn (Bool.eq_false_iff.mpr hhas), hlr⟩
      simp only at htm
      subst htm
      refine safe_bind _ _ s2 _ (fun r s' => s' = s2 ∧ r = s2) ⟨rfl, rfl⟩ ?_
      rintro r3 s3 ⟨hs, hr⟩
      rw [hs, hr]
      split
      · rename_i hgt; exact absurd hle0 (Nat.not_le.mpr hgt)
      obtain ⟨h1, h2⟩ := hstep s2 hI at_ sq j seq rest hts
      refine safe_bind _ _ s2 _ (fun _ s' => s' = { s2 with timers := rest }) rfl ?_
      rintro _ s4 hs4
      rw [hs4]
      refine safe_bind _ _ _ _ (fun r s' => s' = { s2 with timers := rest } ∧
        r = { s2 with timers := rest }) ⟨rfl, rfl⟩ ?_
      rintro r5 s5 ⟨hs, hr⟩
      rw [hs, hr]
      dsimp only
      split
      · rename_i hok
        exact safe_bind _ _ _ _ _ (h1 hok) fun _ s' hs' =>
          safe_pure _ _ _ ⟨hs'.1, by rw [hs'.2]; exact hlr⟩
      · rename_i hok
        exact safe_pure _ _ _ ⟨h2 (by simpa using hok), hlr⟩
  · rintro ⟨r, ⟨⟩⟩ s1 hs1
    rcases hs1 with ⟨-, hl⟩ | hq
    · simp at hl
    · rcases r with _ | ⟨⟩ <;> exact safe_pure _ _ _ hq

/-! ## The move of the clock -/

/-- `timerSim` reads the state and does not change it. -/
theorem safe_timerSim (tm : Timer) (s : State) :
    Safe (timerSim tm) s fun _ s' => s' = s := by
  cases tm with
  | wake t q v =>
    unfold timerSim simOf framesOf
    simp only [Safe, run_bind, run_get]
    by_cases e : (t == s.cur) = true
    · simp only [e, ↓reduceIte, run_pure]
      cases simIn s.frames <;> rfl
    · simp only [e, Bool.false_eq_true, ↓reduceIte, run_pure]
      cases simIn ((Option.map (fun x => x.frames) s.tasks[t]?).getD []) <;> rfl
  | timeout t id => exact rfl

/-- `TimersIn` is transitive. -/
theorem TimersIn.trans {xs ys zs : List ((Nat × Nat) × Timer)} (h1 : TimersIn xs ys)
    (h2 : TimersIn ys zs) : TimersIn xs zs := fun e he => by
  obtain ⟨k, hk⟩ := h1 e he
  exact h2 (k, e.2) hk

/-- The three lists of the timers in `advanceClock`: the due timers, the timers of the
other clocks, and the later timers. -/
abbrev L3 := List ((Nat × Nat) × Timer) × List ((Nat × Nat) × Timer) × List ((Nat × Nat) × Timer)

/-- The timers of the three lists. -/
def all3 (b : L3) : List ((Nat × Nat) × Timer) := b.1 ++ b.2.1 ++ b.2.2

/-- The loop of `advanceClock` that splits the timers: each timer goes to one of the
three lists, maybe with another key, and the state does not change. -/
theorem safe_split_loop (F : (Nat × Nat) × Timer → L3 → M (ForInStep L3))
    (hF : ∀ x b s, Safe (F x b) s fun res s' => s' = s ∧ ∃ y : (Nat × Nat) × Timer, y.2 = x.2 ∧
      (res = .yield (b.1 ++ [y], b.2.1, b.2.2) ∨ res = .yield (b.1, b.2.1 ++ [y], b.2.2) ∨
        res = .yield (b.1, b.2.1, b.2.2 ++ [y]))) :
    ∀ (ts : List ((Nat × Nat) × Timer)) (b : L3) (s : State),
    Safe (forIn ts b F) s fun r s' => s' = s ∧ TimersIn (all3 r) (all3 b ++ ts) ∧
      TimersIn (all3 b ++ ts) (all3 r)
  | [], b, s => safe_pure _ _ _ ⟨rfl, by simp only [List.append_nil]; exact TimersIn.refl _,
      by simp only [List.append_nil]; exact TimersIn.refl _⟩
  | x :: ts, b, s => by
    rw [List.forIn_cons]
    refine safe_bind _ _ s _ _ (hF x b s) ?_
    rintro r s1 ⟨hs1, y, hy, hr⟩
    have hb : ∀ b' : L3, (all3 b' = all3 b ++ [y] ∨ ∃ p q, all3 b = p ++ q ∧ all3 b' = p ++ [y] ++ q) →
        TimersIn (all3 b' ++ ts) (all3 b ++ x :: ts) ∧ TimersIn (all3 b ++ x :: ts) (all3 b' ++ ts) := by
      rintro b' (e | ⟨p, q, e1, e2⟩)
      · rw [e]
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at he
          rcases he with (he | rfl) | he
          · exact ⟨e.1, by simp [he]⟩
          · exact ⟨x.1, by rw [hy]; simp⟩
          · exact ⟨e.1, by simp [he]⟩
        · simp only [List.mem_append, List.mem_cons] at he
          rcases he with he | rfl | he
          · exact ⟨e.1, by simp [he]⟩
          · exact ⟨y.1, by rw [← hy]; simp⟩
          · exact ⟨e.1, by simp [he]⟩
      · rw [e1, e2]
        refine ⟨fun e he => ?_, fun e he => ?_⟩
        · simp only [List.mem_append, List.mem_singleton] at he
          rcases he with ((he | rfl) | he) | he
          · exact ⟨e.1, by simp [he]⟩
          · exact ⟨x.1, by rw [hy]; simp⟩
          · exact ⟨e.1, by simp [he]⟩
          · exact ⟨e.1, by simp [he]⟩
        · simp only [List.mem_append, List.mem_cons] at he
          rcases he with (he | he) | rfl | he
          · exact ⟨e.1, by simp [he]⟩
          · exact ⟨e.1, by simp [he]⟩
          · exact ⟨y.1, by rw [← hy]; simp⟩
          · exact ⟨e.1, by simp [he]⟩
    have hstep : ∀ b' : L3, r = .yield b' → (all3 b' = all3 b ++ [y] ∨
        ∃ p q, all3 b = p ++ q ∧ all3 b' = p ++ [y] ++ q) →
        Safe (match r with
          | ForInStep.done b => pure b
          | ForInStep.yield b => forIn ts b F) s1 fun r s' => s' = s ∧ TimersIn (all3 r) (all3 b ++ x :: ts) ∧
            TimersIn (all3 b ++ x :: ts) (all3 r) := by
      rintro b' rfl hb'
      obtain ⟨hb1, hb2⟩ := hb b' hb'
      exact safe_mono _ _ _ _ (safe_split_loop F hF ts b' s1) fun r s' ⟨h0, h1, h2⟩ =>
        ⟨h0.trans hs1, h1.trans hb1, hb2.trans h2⟩
    rcases hr with rfl | rfl | rfl
    · exact hstep _ rfl (.inr ⟨b.1, b.2.1 ++ b.2.2, by simp [all3], by simp [all3]⟩)
    · exact hstep _ rfl (.inr ⟨b.1 ++ b.2.1, b.2.2, by simp [all3], by simp [all3]⟩)
    · exact hstep _ rfl (.inl (by simp [all3]))


/-- `QCore` with timers that are the same, maybe with other keys. -/
theorem QCore.retimers {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} {X : Nat → Prop} (h : QCore env tys B ann s X)
    (T : List ((Nat × Nat) × Timer)) (h1 : TimersIn T s.timers) (h2 : TimersIn s.timers T) :
    QCore env tys B ann { s with timers := T } X := by
  have e0 : SchedEq s { s with timers := T } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl, rfl⟩
  exact ⟨h.cur, h.sims, h.qsize, fun k hk hX => taskInv_rec (h.task k hk hX) (e0.view h.cur k)
      fun t1 ht1 => ⟨t1, ht1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    ⟨fun x hx => h.q.ready x hx, h.q.nodup, fun k t hk h' => h.q.cover k t hk h'⟩,
    h.tm.ofIn rfl h1 h2⟩

/-- A move of the clock of a simulation keeps its run queues. -/
theorem sims_skew_map (ss : Array SimSt) (si ms : Nat) :
    (ss.modify si fun sm => { sm with skew := sm.skew + ms }).map (·.queues) = ss.map (·.queues) := by
  apply Array.ext
  · simp
  · intro i h1 h2
    simp only [Array.getElem_map, Array.getElem_modify]
    split <;> rfl

/-- A move of the clock of a simulation keeps `SimsOk`. -/
theorem sims_skew_ok {ss : Array SimSt} (h : SimsOk ss) (si ms : Nat) :
    SimsOk (ss.modify si fun sm => { sm with skew := sm.skew + ms }) := by
  intro sm hm
  obtain ⟨i, hi, e⟩ := Array.getElem_of_mem hm
  have hi' : i < ss.size := by simpa using hi
  have e2 := congrArg (fun a => a[i]?) (sims_skew_map ss si ms)
  simp only [Array.getElem?_map, Array.getElem?_eq_getElem hi, Array.getElem?_eq_getElem hi', e,
    Option.map_some, Option.some.injEq] at e2
  rw [e2]
  exact h _ (Array.getElem_mem hi')

/-- The state after the move of the clock and before the timers fire. -/
theorem skew_core {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s0 sA : State} (hR : RunBase env tys B ann s0)
    (hA : (∃ si ms, sA = { s0 with sims := s0.sims.modify si fun sm => { sm with skew := sm.skew + ms } }) ∨
      ∃ ms, sA = { s0 with skew := s0.skew + ms }) :
    QCore env tys B ann sA (· ≠ sA.cur) ∧ WaitHeld sA ∧ SchedEq s0 sA ∧ sA.tasks = s0.tasks ∧
      sA.timers = s0.timers ∧ sA.flow = s0.flow ∧ sA.cur = s0.cur ∧ sA.expired = s0.expired ∧
      sA.now = s0.now := by
  have hsz : sA.sims.size = s0.sims.size ∧ sA.sims.map (·.queues) = s0.sims.map (·.queues) ∧
      SimsOk sA.sims := by
    rcases hA with ⟨si, ms, rfl⟩ | ⟨ms, rfl⟩
    · exact ⟨by simp, sims_skew_map _ _ _, sims_skew_ok hR.sims _ _⟩
    · exact ⟨rfl, rfl, hR.sims⟩
  have hb : sA.tasks = s0.tasks ∧ sA.timers = s0.timers ∧ sA.flow = s0.flow ∧ sA.cur = s0.cur ∧
      sA.expired = s0.expired ∧ sA.now = s0.now ∧ sA.queues = s0.queues ∧ sA.scopes = s0.scopes := by
    rcases hA with ⟨si, ms, rfl⟩ | ⟨ms, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have e : SchedEq s0 sA := by
    rcases hA with ⟨si, ms, rfl⟩ | ⟨ms, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl, by simp⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl, rfl⟩
  obtain ⟨ht, htm, hfl, hc, hx, hn, hq, hsc⟩ := hb
  have hqa : qAll sA = qAll s0 := qAll_congr hq hsz.2.1
  refine ⟨⟨by rw [hc, ht]; exact hR.cur, hsz.2.2, by rw [hq]; exact hR.qsize,
    fun k hk hX => taskInv_rec (hR.task k (by rw [← ht]; exact hk) (by rw [← hc]; exact hX))
      (e.view hR.cur k) fun t1 ht1 => ⟨t1, by rw [ht]; exact ht1, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩⟩,
    ⟨fun x hx => by rw [ht]; exact hR.q.ready x (hqa ▸ hx), hqa ▸ hR.q.nodup,
      fun k t hk h => hqa ▸ hR.q.cover k t (ht ▸ hk) h⟩, hR.tm.congr ht htm⟩,
    WaitHeld.congr hR.held ht hsc, e, ht, htm, hfl, hc, hx, hn⟩


/-- The rest of `advanceClock` after the move of the clock. -/
theorem advRest_safe {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (s0 sA : State) (hR : RunBase env tys B ann s0)
    (hA : QCore env tys B ann sA (· ≠ sA.cur) ∧ WaitHeld sA ∧ SchedEq s0 sA ∧ sA.tasks = s0.tasks ∧
      sA.timers = s0.timers ∧ sA.flow = s0.flow ∧ sA.cur = s0.cur ∧ sA.expired = s0.expired ∧
      sA.now = s0.now)
    (r : L3) (h1 : TimersIn (all3 r) sA.timers) (h2 : TimersIn sA.timers (all3 r)) :
    Safe (do
      modify fun s => { s with timers := r.1.map fun x => ((0, x.1.2), x.2) }
      fireTimers
      modify fun s => { s with timers := (r.2.1 ++ r.2.2).mergeSort (fun a b =>
        decide (a.1.1 < b.1.1) || a.1.1 == b.1.1 && decide (a.1.2 ≤ b.1.2)) }) sA
      fun _ s' => RunBase env tys B ann s' ∧
        SchedEq s0 { s' with expired := s0.expired } ∧ (∀ z ∈ s0.expired, z ∈ s'.expired) ∧
        s'.flow = s0.flow := by
  obtain ⟨hq, hh, e, ht, htm, hfl, hc, hx, hn⟩ := hA
  let KL := r.2.1 ++ r.2.2
  let D := r.1.map fun x => ((0, x.1.2), x.2)
  have hDK1 : TimersIn (D ++ KL) sA.timers := fun x hx => by
    simp only [D, KL, List.mem_append, List.mem_map] at hx
    rcases hx with ⟨y, hy, rfl⟩ | hx
    · exact h1 y (by simp [all3, hy])
    · exact h1 x (by simp only [all3, List.mem_append]; rcases hx with hx | hx <;> simp [hx])
  have hDK2 : TimersIn sA.timers (D ++ KL) := fun x hx => by
    obtain ⟨k, hk⟩ := h2 x hx
    simp only [all3, List.mem_append] at hk
    rcases hk with (hk | hk) | hk
    · exact ⟨(0, k.2), by simp only [D, List.mem_append, List.mem_map]; exact .inl ⟨_, hk, rfl⟩⟩
    · exact ⟨k, by simp [KL, hk]⟩
    · exact ⟨k, by simp [KL, hk]⟩
  refine safe_bind _ _ _ _ (fun _ s' => s' = { sA with timers := D }) rfl ?_
  rintro _ sC rfl
  have hJ : AdvJ env tys B ann s0 KL { sA with timers := D } := by
    refine ⟨?_, WaitHeld.congr hh rfl rfl, e.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl,
      .inl rfl, fun _ => rfl, hx.symm, rfl⟩, fun z hz => by rw [← hx] at hz; exact hz,
      by rw [ht, hc], by obtain ⟨t, ht, -, -, -, hst⟩ := hR.run; exact ⟨t, ht, hst⟩, fun x hx => ?_, hfl⟩
    · exact hq.retimers (D ++ KL) hDK1 hDK2
    · simp only [D, List.mem_map] at hx
      obtain ⟨y, -, rfl⟩ := hx
      exact Nat.zero_le _
  refine safe_bind _ _ _ _ _ (fireTimers_all (AdvJ env tys B ann s0 KL) _ hJ (fun s h => h.due)
    (fun s h e he => h.core.tm.wake e (List.mem_append_left _ he)) (fun s h => advJ_wake h)
    (fun s h => advJ_timeout h)) ?_
  rintro _ sD ⟨hD, hD0⟩
  have hKL1 : TimersIn (KL.mergeSort fun a b =>
      decide (a.1.1 < b.1.1) || a.1.1 == b.1.1 && decide (a.1.2 ≤ b.1.2)) (withRest sD KL).timers :=
    fun x hx => ⟨x.1, by
      show x ∈ sD.timers ++ KL
      rw [hD0]; exact (List.mergeSort_perm _ _).mem_iff.mp hx⟩
  have hKL2 : TimersIn (withRest sD KL).timers (KL.mergeSort fun a b =>
      decide (a.1.1 < b.1.1) || a.1.1 == b.1.1 && decide (a.1.2 ≤ b.1.2)) := fun x hx => by
    have hx' : x ∈ sD.timers ++ KL := hx
    rw [hD0] at hx'
    exact ⟨x.1, (List.mergeSort_perm _ _).mem_iff.mpr hx'⟩
  have hq' := hD.core.retimers _ hKL1 hKL2
  have e' : SchedEq s0 { sD with timers := KL.mergeSort (fun a b =>
      decide (a.1.1 < b.1.1) || a.1.1 == b.1.1 && decide (a.1.2 ≤ b.1.2)), expired := s0.expired } :=
    hD.seq.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl, rfl, .inl rfl, fun _ => rfl, rfl, rfl⟩
  exact ⟨RunBase.lift hR e' hq' (WaitHeld.congr hD.held rfl rfl) hD.crec, e', hD.exp, hD.flow⟩

/-- `advanceClock` keeps `RunBase`. It does not change the stack, the cells or the record
of the running task. Only more ids can be expired. -/
theorem advanceClock_safe {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (s0 : State) (hR : RunBase env tys B ann s0)
    (sim : Option Nat) (ms : Nat) :
    Safe (advanceClock sim ms) s0 fun _ s' => RunBase env tys B ann s' ∧
      SchedEq s0 { s' with expired := s0.expired } ∧ (∀ z ∈ s0.expired, z ∈ s'.expired) ∧
      s'.flow = s0.flow := by
  have hrest : ∀ sA : State, (QCore env tys B ann sA (· ≠ sA.cur) ∧ WaitHeld sA ∧ SchedEq s0 sA ∧
      sA.tasks = s0.tasks ∧ sA.timers = s0.timers ∧ sA.flow = s0.flow ∧ sA.cur = s0.cur ∧
      sA.expired = s0.expired ∧ sA.now = s0.now) → ∀ (F : (Nat × Nat) × Timer → L3 → M (ForInStep L3)),
      (∀ x b s, Safe (F x b) s fun res s' => s' = s ∧ ∃ y : (Nat × Nat) × Timer, y.2 = x.2 ∧
        (res = .yield (b.1 ++ [y], b.2.1, b.2.2) ∨ res = .yield (b.1, b.2.1 ++ [y], b.2.2) ∨
          res = .yield (b.1, b.2.1, b.2.2 ++ [y]))) →
      Safe (do
        let r ← forIn sA.timers (([], [], []) : L3) F
        modify fun s => { s with timers := r.1.map fun x => ((0, x.1.2), x.2) }
        fireTimers
        modify fun s => { s with timers := (r.2.1 ++ r.2.2).mergeSort (fun a b =>
          decide (a.1.1 < b.1.1) || a.1.1 == b.1.1 && decide (a.1.2 ≤ b.1.2)) }) sA
        fun _ s' => RunBase env tys B ann s' ∧
          SchedEq s0 { s' with expired := s0.expired } ∧ (∀ z ∈ s0.expired, z ∈ s'.expired) ∧
          s'.flow = s0.flow := by
    intro sA hA F hF
    refine safe_bind _ _ _ _ _ (safe_split_loop F hF _ ([], [], []) sA) ?_
    rintro r sB ⟨rfl, h1, h2⟩
    exact advRest_safe s0 _ hR hA r (by simpa [all3] using h1) (by simpa [all3] using h2)
  have hF : ∀ (sim : Option Nat) (now : Nat), ∀ (x : (Nat × Nat) × Timer) (b : L3) (s : State),
      Safe (do
        let v ← timerSim x.snd
        if (v != sim) = true then
          pure (ForInStep.yield (b.fst, b.snd.fst ++ [((x.1.fst, x.1.snd), x.snd)], b.snd.snd))
        else if x.1.fst ≤ now + ms then
          pure (ForInStep.yield (b.fst ++ [((x.1.fst, x.1.snd), x.snd)], b.snd.fst, b.snd.snd))
        else pure (ForInStep.yield (b.fst, b.snd.fst, b.snd.snd ++ [((x.1.fst - ms, x.1.snd), x.snd)]))) s
        fun res s' => s' = s ∧ ∃ y : (Nat × Nat) × Timer, y.2 = x.2 ∧
          (res = .yield (b.1 ++ [y], b.2.1, b.2.2) ∨ res = .yield (b.1, b.2.1 ++ [y], b.2.2) ∨
            res = .yield (b.1, b.2.1, b.2.2 ++ [y])) := by
    intro sim now x b s
    refine safe_bind _ _ s _ _ (safe_timerSim x.2 s) ?_
    rintro v s' rfl
    split
    · exact ⟨rfl, _, rfl, .inr (.inl rfl)⟩
    split
    · exact ⟨rfl, _, rfl, .inl rfl⟩
    · exact ⟨rfl, ((x.1.1 - ms, x.1.2), x.2), rfl, .inr (.inr rfl)⟩
  unfold advanceClock
  cases sim with
  | none =>
    dsimp only
    refine safe_bind _ _ _ _ (fun _ s' => s' = { s0 with skew := s0.skew + ms }) rfl ?_
    rintro _ sA hsA
    have hA := skew_core hR (.inr ⟨ms, hsA⟩)
    refine safe_bind _ _ _ _ (fun r s' => s' = sA ∧ r = sA) ⟨rfl, rfl⟩ ?_
    rintro r1 s1 ⟨hs1, hr1⟩
    rw [hs1, hr1]
    refine safe_bind _ _ _ _ (fun r s' => s' = sA ∧ r = sA) ⟨rfl, rfl⟩ ?_
    rintro r2 s2 ⟨hs2, hr2⟩
    rw [hs2, hr2]
    exact hrest sA hA _ (hF none sA.now)
  | some si =>
    dsimp only
    refine safe_bind _ _ _ _ (fun _ s' => s' = { s0 with sims := s0.sims.modify si fun sm =>
      { sm with skew := sm.skew + ms } }) rfl ?_
    rintro _ sA hsA
    have hA := skew_core hR (.inl ⟨si, ms, hsA⟩)
    refine safe_bind _ _ _ _ (fun r s' => s' = sA ∧ r = sA) ⟨rfl, rfl⟩ ?_
    rintro r1 s1 ⟨hs1, hr1⟩
    rw [hs1, hr1]
    refine safe_bind _ _ _ _ (fun r s' => s' = sA ∧ r = sA) ⟨rfl, rfl⟩ ?_
    rintro r2 s2 ⟨hs2, hr2⟩
    rw [hs2, hr2]
    exact hrest sA hA _ (hF (some si) sA.now)

/-! ## The step of a call of `sim.clock.advance` -/

/-- The run of a call of `sim.clock.advance` with a `Duration`: the clock moves, then the
unit goes to the destination. -/
theorem run_callFn_advance (env : Env) (fn : FnId) (d : FnDecl) (ms : Nat)
    (dest : Place) (next : Option BlockId) (s : State) (f : Frame) (ht : TopIs s f)
    (hd : env.prog.fns[fn]? = some d) (hdb : d.body = none) (hi : d.intrinsic = none)
    (hx : env.externs.find? (·.f == fn) = none) (hn : d.name = "advance") :
    StateT.run (ExceptT.run (callFn env fn [.dur ms] dest next)) s =
      StateT.run (ExceptT.run (advanceClock (curSim s) ms >>= fun _ =>
        await dest next >>= fun _ => deliver env .unit)) s := by
  unfold callFn
  simp only [run_bind, hd, hdb, run_top s f ht, hi, hn]
  have hdur : StateT.run (ExceptT.run (durArg (.dur ms))) s = (.ok ms, s) := by
    unfold durArg derefVal
    rw [deepFuel_succ]
    unfold derefVal.go
    simp only [run_bind, run_pure]
  split
  · rename_i h
    rw [Array.find?_eq_none] at hx
    simp only [Array.any_eq_true] at h
    obtain ⟨i, hi', hf⟩ := h
    exact absurd hf (hx _ (Array.getElem_mem hi'))
  simp only [run_bind, hdur, run_get]

/-- A step at a call of `sim.clock.advance` keeps `RunInv` (stage V): the clock move keeps
the invariant of the other tasks (`advanceClock_safe`), then the unit goes to the
destination as after a call of a native function. -/
theorem advance_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (hP : ProgFrag env tys B ann) (s : State)
    (hR : RunBase env tys B ann s) (hfl : s.flow = .cont) (h0 : StackInv0 env tys B ann s)
    (hnf : NoFresh s) (hav : AtAdvance env s) :
    Safe (step env) s fun _ s' => RunInv env tys B ann s' ∧ s'.cur = s.cur := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, -, -, -, -, -, hfo, -⟩ := id h0
  obtain ⟨f', ws', bd', blk, fn, ty, args, dest, caps, n, u, hfr', hb', hblk, hst, hkd,
    d, nn, ms, rfl, hproj, hdf, hdb, hi, hx, hnm, rfl⟩ := hav
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  obtain ⟨-, hr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, -, -⟩, htys, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  have hfrag := (frag_unique hP f.body bd hB hb).1
  -- The destination is a local of kind unit.
  have hkl : kindOf tys bd dest.local = some .unit := by
    rcases hP.call f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 fn ty _ dest caps (some nn) u hkd with
      ⟨d', _, _, _, -, -, hd', hdb', -⟩ |
      (⟨d', _, _, -, -, -, hd', -, -, -, hn', -⟩ | ⟨d', _, -, -, hd', -, -, -, hn', -⟩ |
        ⟨d', _, -, -, hd', -, -, -, hn', -⟩ | ⟨d', _, _, -, -, hd', -, -, hn', -⟩ |
        ⟨d', _, -, -, hd', -, -, -, hn', -⟩ | ⟨d', _, -, -, hd', -, -, -, hn', -⟩ |
        ⟨d', _, -, -, hd', -, -, -, hn', -⟩ | ⟨d', _, -, -, hd', -, -, -, hn', -⟩) |
      ⟨d', _, _, _, _, _, -, -, -, hd', -, hi', -⟩ | ⟨d', _, _, _, _, _, -, -, -, hd', -, hi', -⟩ |
      ⟨-, hk⟩
    · rw [hdf] at hd'; cases hd'; rw [hdb] at hdb'; cases hdb'
    all_goals (try (rw [hdf] at hd'; cases hd'; exact absurd hn' (by rw [hnm]; decide)))
    all_goals (try (rw [hdf] at hd'; cases hd'; rw [hi] at hi'; cases hi'))
    exact hk
  obtain ⟨l, pj⟩ := dest
  simp only at hproj hkl
  subst hproj
  -- The run of the step.
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  show Safe ((#[.Const (.Duration ms)] : Array Operand).toList.mapM readOperand >>= fun vs =>
    callFn env fn vs ⟨l, #[]⟩ (some nn)) s _
  refine safe_bind _ _ s _ (fun v s1 => v = [.dur ms] ∧ s1 = s) (by unfold Safe; exact ⟨rfl, rfl⟩) ?_
  rintro v1 s1 ⟨rfl, hs1⟩
  rw [hs1]
  refine (safe_congr _ _ s _ (run_callFn_advance env fn d ms _ _ s f ⟨ws, hfr⟩ hdf hdb hi hx hnm)).mpr ?_
  refine safe_bind _ _ s _ _ (advanceClock_safe s hR (curSim s) ms) ?_
  rintro _ s2 ⟨hR2, he, -, hfl2⟩
  -- The state after the clock move has the stack of the task.
  have h02 : StackInv0 env tys B ann s2 := stackInv0_congr (stackInv0_seq h0 he) rfl rfl rfl rfl
  have hnf2 : NoFresh s2 := (noFresh_seq hnf he).keep (contsSame_of_eq rfl rfl)
  have hfr2 : s2.frames = .code f :: ws := by rw [← hfr]; exact he.frames
  obtain ⟨g, ws2, bd2, hfr2', hB2, hb2, hat2, hch2, hc2, hd2, hvw2, -, hid2, -, htk2⟩ := h02
  rw [hfr2] at hfr2'
  have e4 := List.cons.inj hfr2'
  injection e4.1 with e5
  subst e5; have e6 := e4.2; subst e6
  rw [hb] at hb2; cases hb2
  have hat2' := hat2
  obtain ⟨-, -, ⟨blk', c0', i0', hblk', hc0', hi0', -, -, hinv2⟩, -, -⟩ := hat2
  rw [hblk] at hblk'; cases hblk'
  rw [hc0] at hc0'; cases hc0'
  rw [hi0] at hi0'; cases hi0'
  rw [hst] at hinv2
  have hops : ((i0.run (stmtsInit blk blk.stmts.size)).run
      (operandsInit #[.Const (.Duration ms)])) = i0.run (stmtsInit blk blk.stmts.size) := by
    rfl
  rw [← hops] at hinv2
  have ht := native_tail (O := fun b => ∃ a : Addr, IsCellS s2 a ∧ b ∈ bufsAt s2.heap a) env tys bd
    (ann f.body).1 (ann f.body).2 s2 f ws hfrag hb hr htys blk c0 i0 hblk hc0 hi0 hcl fn ty _ l caps nn u
    hkd hfr2 hch hinv2 .unit hkl .unit trivial
  have hpmL : f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) :=
    entry_lite hP hB hb hblk (by omega) fun _ fn' ty' args' dest' caps' n' u' d' cb' hk' hd'' hdb'' => by
      rw [hkd] at hk'; cases hk'; rw [hdf] at hd''; cases hd''; rw [hdb] at hdb''; cases hdb''
  refine safe_mono _ _ _ _ ht fun _ s' ⟨⟨g, hg, hgc, hgb, hgch⟩, hf4⟩ => ?_
  obtain ⟨⟨⟨h0', hcm⟩, hOS⟩, hflow⟩ := stack_framePost env tys B ann s2 f ws bd hfr2 hB hb hat2' hch hc2
    hd2 hvw2 hpmL hid2 hfo hR2.oth hfrag.entry s'
    (fun _ _ hgb' hm => topKont_moved htk2.1 hb hgb' hm
      (notRegion_of_term htk2 hb hblk (by rw [hkd]; simp [RegionTerm])))
    (fun h => absurd (h blk hblk) (by omega))
    ⟨⟨g, hg, fun l' a' h => Or.inl ⟨l', by rw [← hgc]; exact h, fun hm => hgch.2.2.2.2.2 ▸ hm⟩,
      hgb, hgch⟩, hf4⟩
  have hnf' := hnf2.keep hcm.conts
  have hok := others_ok hR2.oth hOS hcm.steady
  refine ⟨run_after_step hR2 (hfl2.trans hfl) (.inl ⟨h0', hnf'⟩) hcm.steady hok.1 hok.2.1 hok.2.2.1
    hok.2.2.2 (hflow.elim .inl fun h => .inr (.inl ⟨h0', hnf', h⟩)), ?_⟩
  exact hcm.steady.view.2.1.trans he.cur

end Weft.Safety
