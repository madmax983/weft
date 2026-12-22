/-
A whole run of a program of the fragment with one task (Track M, stage M5).

`runMain` runs `main` as the root task under the scheduler (`runAll`,
`runQuantum`). With one task, the scheduler picks it, runs its steps until the end
of its quantum or of the task, and picks it again. `run_safe`: if `main` is a body of
the fragment with no parameters, the run has no UB.
-/
import Weft.Safety.Task

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- `FreshInv` does not depend on the parts of the state that the scheduler changes
(M9 step B.2). -/
theorem freshInv_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : FreshInv env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins)
    (hct : ContsSame s s') (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s) (hsz : s.sims.size ≤ s'.sims.size := by sims_le) :
    FreshInv env tys B ann s' := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, hch, hvw, hpm, hid, hfo,
    hd, hra, hwg, hhe, hcg, hkk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0, hQu, hkc⟩ := h
  obtain ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys⟩ := hat
  have hown' := own_eq hinv.own hh hk hcp hf (by apply linsUp_of_eq; rw [hli])
  have hcfe := hct.frames
  have hLW := fresh_mem (f0 := f0) (Q := Q) (i := i) (c := c) (o := o) hws (hcf.trans hrf)
  obtain ⟨hwg', hcg', ⟨r', hk', hrst', hrm', hrf'⟩, hoth', hpk', hcq'⟩ :=
    fresh_below hwg hcg hkk hrst hoth hpk hcq
      (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
      (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
      (by rw [hh, hk]; exact hinv.ksz) hown'
      (fun w hw => (List.mem_append.mp (hLW w hw)).elim
        (fun h => .inl (by rw [hf, hfr]; exact List.mem_cons_of_mem _ h))
        (fun h => .inr (by rw [hcfe]; exact h)))
      (fun _ _ _ _ _ => linKeepAt_of_eq hli) hct hn hsc (.inl hrt)
  refine ⟨f, ws, bd, k, r', f0, Q, i, c, o, g, fs, vk, hf.trans hfr, hws, hB, hb,
    ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle,
      inv_move hinv ⟨ws, hf.trans hfr⟩ rfl rfl rfl hh hk hcp (by rw [hf]) hli (hsc := hsc)⟩, htys⟩, hch,
    views_keep hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun _ _ _ _ _ => keeps_of_eq (by rw [hh]))
      fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩,
    hpm.imp id (fun h l c hl j hj e he => vecLoose_congr (h l c hl j hj e he) hh hk hcp hf),
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hfo, by rw [hcfe]; exact hd, hra, hwg',
    hhe, hcg', hk', hrst', hrm'.trans hrm, hrf'.trans hrf, hcfe.trans (hcf.trans hrf'.symm),
    hoth', hpk', hcq', hcl0, hQu, fun hl => by
      obtain ⟨kl, t, a, h1, h2, h3⟩ := hkc hl
      exact ⟨kl, t, a, h1, h2, by rw [hh]; exact h3⟩⟩

/-- `StackInv0` does not depend on the parts of the state that the scheduler changes. -/
theorem stackInv0_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : StackInv0 env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins := by lins_eq)
    (hct : ContsSame s s' := by conts_same) (hn : s.nextId ≤ s'.nextId := by nid_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hro : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames := by exact .inl (by root_eq))
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le) :
    StackInv0 env tys B ann s' := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h
  obtain ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys⟩ := hat
  refine ⟨f, ws, bd, hf.trans hfr, hB, hb, ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle,
    inv_move hinv ⟨ws, hf.trans hfr⟩ rfl rfl rfl hh hk hcp (by rw [hf]) hli (hsc := hsc)⟩, htys⟩, hch, ?_, hf ▸ hd,
    views_keep hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun _ _ _ _ _ => keeps_of_eq (by rw [hh]))
      fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩,
    hpm.imp id (fun h l c hl j hj e he => vecLoose_congr (h l c hl j hj e he) hh hk hcp hf),
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hfo,
    topKont_keep htk fun _ _ _ => keeps_of_eq (by rw [hh])⟩
  exact chain_keep ws f.body f.henv hc (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
    (by rw [hh, hk]; exact hinv.ksz) (own_eq hinv.own hh hk hcp hf (by apply linsUp_of_eq; rw [hli]))
    (fun w hw => .inl (by rw [hf, hfr]; exact List.mem_cons_of_mem _ hw))
    (hsco := hsc) (hrf := rootFits_re hc (hfr ▸ hro))

/-- The stack invariant does not depend on the parts of the state that the scheduler
changes. -/
theorem stackInv_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : StackInv env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins := by lins_eq)
    (hct : ContsSame s s' := by conts_same) (hn : s.nextId ≤ s'.nextId := by nid_le)
    (hsc : ScopesKeep s s' := by scopes_le) (hrt : RootOf s' = RootOf s := by root_eq)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le) :
    StackInv env tys B ann s' := by
  rcases h with ⟨h0, hnc⟩ | h | h | h | h | h | h
  · exact .inl ⟨stackInv0_congr h0 hh hk hcp hf hli hct hn hsc (.inl hrt), hnc.keep hct⟩
  · exact .inr (.inl (freshInv_congr h hh hk hcp hf hli hct hn hsc hrt))
  · exact .inr (.inr (.inl ⟨unwF_congr h.1 hh hk hcp hf hli hct, h.2⟩))
  · exact .inr (.inr (.inr (.inl (unwD_congr h hh hk hcp hf hli hct hn hsc hrt))))
  · exact .inr (.inr (.inr (.inr (.inl (unwT_congr h hh hk hcp hf hli hct)))))
  · exact .ofT (.inr (unwTH_congr h hh hk hcp hf hli hct hn hsc hrt))
  · exact .ofTF (unwTF_congr h hh hk hcp hf hli hct hn hsc hrt)

/-- A loop: each round from a state of `I` has no UB; a round that goes on gives a
state of `I`, a round that stops gives a state of `Q`. -/
theorem safe_forIn_loop {α β} (xs : List α) (b : β) (I Q : β → State → Prop)
    (F : α → β → M (ForInStep β)) (s : State) (hb : I b s)
    (hF : ∀ x ∈ xs, ∀ b s, I b s → Safe (F x b) s fun r s' => match r with
      | .yield b' => I b' s'
      | .done b' => Q b' s') :
    Safe (forIn xs b F) s fun b' s' => I b' s' ∨ Q b' s' := by
  induction xs generalizing b s with
  | nil => exact safe_pure _ _ _ (Or.inl hb)
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine safe_bind _ _ s _ _ (hF x (List.mem_cons_self ..) b s hb) ?_
    rintro r s1 hr
    cases r with
    | done b' => exact safe_pure _ _ _ (Or.inr hr)
    | yield b' => exact ih b' s1 hr fun y hy => hF y (List.mem_cons_of_mem _ hy)

/-- The fields of the task that the scheduler of one task needs. -/
def TaskOk (t : Weft.Sem.Task) : Prop :=
  t.handle = .live ∧ t.cancel = false ∧ t.wake = none ∧ (t.sim = none ∧ t.simWorker = 0) ∧ t.scope = none

/-- Each task in a run queue is task 0. -/
def QAll0 (s : State) : Prop :=
  ∀ (w : Nat) (q : List Nat), s.queues[w]? = some q → ∀ x ∈ q, x = 0

/-- One task `t`, with the scheduler state that it needs. -/
structure One (s : State) (t : Weft.Sem.Task) : Prop where
  tasks : s.tasks = #[t]
  ok : TaskOk t
  cur : s.cur = 0
  sims : s.sims = #[]
  expired : s.expired = []
  queues : QAll0 s
  qsize : 0 < s.queues.size
  /-- No timer (M10 part 1: the timer of a `sleep` fires before the task runs again). -/
  timers : s.timers = []
  /-- No scope has a failure (M10 part 3). -/
  scopes : ScopesOk s

/-- With one task on both sides, no other task holds frames (M10 part 2, part 1). -/
macro_rules
  | `(tactic| tasks_eq) => `(tactic| (
      rw [taskFrames_size_one (by simp) (by simp [(‹One _ _›).cur]),
        taskFrames_size_one (by simp [(‹One _ _›).tasks]) (‹One _ _›).cur]
      first
        | rfl
        | exact templFrames_of_conts (by conts_eq)
        | (simp only [templFrames]; simp_all)))

/-- The task is done with a result. -/
def Fin (s : State) : Prop :=
  ∃ (t : Weft.Sem.Task) (r : TaskRes), s.tasks = #[t] ∧ t.st = .done ∧ t.result = some r

/-- The task is ready, and its stack is of the fragment. -/
def Ready (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ t, One s t ∧ t.st = .ready ∧ StackInv env tys B ann s

/-- Each run queue is empty (M10: the task runs, or it waits). -/
def QEmpty (s : State) : Prop :=
  ∀ (w : Nat) (q : List Nat), s.queues[w]? = some q → q = []

/-- Task 0 is the only entry of the run queues: the queue of worker `w` is `[0]`, and
each other queue is empty (M10). -/
def QOne (s : State) : Prop :=
  ∃ w, s.queues[w]? = some [0] ∧ ∀ (w' : Nat) (q : List Nat), s.queues[w']? = some q → w' ≠ w → q = []

/-- The task is ready and it is the only entry of the run queues. -/
def Queued (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  Ready env tys B ann s ∧ QOne s

/-- In the loop of a quantum: the task runs with a stack of the fragment, or it is
done. -/
def InQ (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  QEmpty s ∧ ∃ t, One s t ∧
    ((t.st = .running ∧ StackInv env tys B ann s ∧ (s.flow = .cont ∨ s.flow = .preempt)) ∨
     (t.st = .done ∧ (∃ r, t.result = some r) ∧ s.flow = .done))

/-- The task sleeps (M10 part 1): the state `W` before the block has one task and the
stack `SleepAny`, and the task is blocked with one timer. -/
def Asleep (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ W ms t, One W t ∧ QEmpty W ∧ SleepAny env tys B ann W ∧ s = sleptState W t.waitSeq ms

/-- The state change of a round of a quantum before its step. -/
def tick (s : State) : State :=
  { s with steps := s.steps + 1, quantumUsed := s.quantumUsed + 1, flow := .cont }

theorem one_congr {s s' : State} {t : Weft.Sem.Task} (h : One s t) (h1 : s'.tasks = s.tasks)
    (h2 : s'.cur = s.cur) (h3 : s'.sims = s.sims) (h4 : s'.expired = s.expired)
    (h5 : s'.queues = s.queues) (h6 : s'.timers = s.timers) (h7 : s'.scopes = s.scopes) : One s' t :=
  ⟨h1.trans h.tasks, h.ok, h2.trans h.cur, h3.trans h.sims, h4.trans h.expired,
    fun w q hq => h.queues w q (h5 ▸ hq), h5 ▸ h.qsize, h6.trans h.timers,
    h.scopes.congr h7 (Nat.le_of_eq (by rw [h1]))⟩

@[simp] theorem get0_one {α} (x : α) : (#[x] : Array α)[0]? = some x := rfl

theorem modify_one {α} (x : α) (g : α → α) : (#[x].modify 0 g) = #[g x] := by
  simp [Array.modify, Array.modifyM]

/-- Task 0 at the end of the queue of worker `w`. -/
theorem enqueue_q0 (s : State) (h : QAll0 s) (hs : 0 < s.queues.size) (n : Nat) :
    let w := n % max s.queues.size 1
    QAll0 { s with queues := s.queues.set! w (s.queues.getD w [] ++ [0]) } ∧
    ∃ (w' : Nat) (q : List Nat),
      (s.queues.set! w (s.queues.getD w [] ++ [0]))[w']? = some q ∧ 0 ∈ q := by
  intro w
  have hw : w < s.queues.size := by
    show n % max s.queues.size 1 < _
    have := Nat.mod_lt n (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right s.queues.size 1))
    omega
  refine ⟨?_, w, s.queues.getD w [] ++ [0], ?_, List.mem_append_right _ (List.mem_singleton_self 0)⟩
  · intro w' q hq x hx
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hq
    by_cases he : w = w'
    · have hw' : w' < s.queues.size := he ▸ hw
      simp only [he, hw', ↓reduceIte, Option.some.injEq] at hq
      subst hq
      rcases List.mem_append.mp hx with hx | hx
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw'] at hx
        exact h w' _ (Array.getElem?_eq_getElem hw') x hx
      · simpa using hx
    · simp only [he, ↓reduceIte] at hq
      exact h w' q hq x hx
  · simp [Array.set!_eq_setIfInBounds, hw]

/-- Task 0 at the end of the queue of worker `w`, when each queue is empty: it is the
only entry of the queues. -/
theorem enqueue_qe (s : State) (h : QEmpty s) (hs : 0 < s.queues.size) (n : Nat) :
    let w := n % max s.queues.size 1
    QAll0 { s with queues := s.queues.set! w (s.queues.getD w [] ++ [0]) } ∧
    QOne { s with queues := s.queues.set! w (s.queues.getD w [] ++ [0]) } := by
  intro w
  have hw : w < s.queues.size := by
    show n % max s.queues.size 1 < _
    have := Nat.mod_lt n (Nat.lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_right s.queues.size 1))
    omega
  have hq0 : s.queues.getD w [] = [] := by
    rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hw]
    exact h w _ (Array.getElem?_eq_getElem hw)
  refine ⟨(enqueue_q0 s (fun w q hq x hx => by rw [h w q hq] at hx; cases hx) hs n).1, w, ?_, ?_⟩
  · simp [Array.set!_eq_setIfInBounds, hw, hq0]
  · intro w' q hq hne
    simp only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at hq
    simp only [Ne.symm hne, ↓reduceIte] at hq
    exact h w' q hq

theorem qEmpty_view {s s' : State} (h : QEmpty s) (hv : schedView s' = schedView (tick s)) :
    QEmpty s' := by
  simp only [schedView, tick, Prod.mk.injEq] at hv
  intro w q hq
  rw [hv.2.2.1] at hq
  exact h w q hq

theorem one_view {s s' : State} {t : Weft.Sem.Task} (h : One s t)
    (hv : schedView s' = schedView (tick s)) : One s' t := by
  simp only [schedView, tick, Prod.mk.injEq] at hv
  exact one_congr h hv.1 hv.2.1 hv.2.2.2.1 hv.2.2.2.2.2.2.2.2 hv.2.2.1 hv.2.2.2.2.1
    hv.2.2.2.2.2.1

theorem qEmpty_steady {s s' : State} (h : QEmpty s) (hv : Steady (tick s) s') : QEmpty s' := by
  intro w q hq
  rw [hv.view.2.2.1] at hq
  exact h w q hq

theorem one_steady {s s' : State} {t : Weft.Sem.Task} (h : One s t) (hv : Steady (tick s) s') :
    One s' t := by
  obtain ⟨h1, h2, h3, h4, h5, -, -, h8, h9⟩ := hv.view
  exact ⟨h1.trans h.tasks, h.ok, h2.trans h.cur, h4.trans h.sims, h8 h.expired,
    fun w q hq => h.queues w q (h3 ▸ hq), h3 ▸ h.qsize, h5.timers_nil h.timers,
    ScopesUp.ok (s := tick s) h9 (Nat.le_of_eq (by rw [h1])) h.scopes⟩

theorem simIn_code (n : Nat) (fs : List SFrame) (h : AllCode fs)
    (hn : ∀ w ∈ fs, ∀ si o, w ≠ .sim si o) : simIn.go n fs = none := by
  induction fs generalizing n with
  | nil => cases n <;> rfl
  | cons w fs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have ih' := ih n (fun w hw => h w (List.mem_cons_of_mem _ hw))
        (fun w hw => hn w (List.mem_cons_of_mem _ hw))
      rcases h w (List.mem_cons_self ..) with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ |
          ⟨id, th, rfl⟩ | ⟨si, so, rfl⟩
      · exact ih'
      · exact ih'
      · exact ih'
      · exact ih'
      · exact ih'
      · exact absurd rfl (hn _ (List.mem_cons_self ..) si so)

theorem stack_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s) :
    AllCode s.frames ∨ OnAbShape env s.frames := by
  rcases h with ⟨h, -⟩ | h
  · exact stackInv0_code h
  · obtain ⟨f, ws, _, k, _, _, _, _, _, _, g, fs, _, hfr, hws, -, -, -, -, -, -, -, -, -, -,
      hwg, -, hcg, -⟩ := h
    refine .inl ?_
    rw [hfr, hws]
    intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | rfl | rfl | hw
    · exact .inl ⟨f, rfl⟩
    · exact .inr (.inr (.inl ⟨k, rfl⟩))
    · exact .inl ⟨g, rfl⟩
    · exact chain_code_nl hcg (fun hl => hwg.not_leaf hl) w hw

/-- The simulation that `simIn` finds in frames with no unwinding is a mark of them. -/
theorem simIn_code_mem (m : Nat) (fs : List SFrame) (h : AllCode fs) (si : Nat)
    (hs : simIn.go m fs = some si) : ∃ o, SFrame.sim si o ∈ fs := by
  induction fs generalizing m with
  | nil => cases m <;> simp [simIn.go] at hs
  | cons w fs ih =>
    cases m with
    | zero => simp [simIn.go] at hs
    | succ m =>
      have ih' := ih m (fun w hw => h w (List.mem_cons_of_mem _ hw))
      rcases h w (List.mem_cons_self ..) with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ |
          ⟨id, th, rfl⟩ | ⟨si', so, rfl⟩
      rotate_right
      · simp only [simIn.go] at hs; cases hs; exact ⟨so, List.mem_cons_self ..⟩
      all_goals
        simp only [simIn.go] at hs
        obtain ⟨o, ho⟩ := ih' hs
        exact ⟨o, List.mem_cons_of_mem _ ho⟩

/-- The simulation that `simIn` finds in frames whose unwindings hold code frames and marks
is a mark of the frames or of an unwinding of them. -/
theorem simIn_flat_mem (m : Nat) (fs : List SFrame) (h : UnwFlat fs) (si : Nat)
    (hs : simIn.go m fs = some si) : ∃ o, SFrame.sim si o ∈ flatU fs := by
  induction fs generalizing m with
  | nil => cases m <;> simp [simIn.go] at hs
  | cons w fs ih =>
    cases m with
    | zero => simp [simIn.go] at hs
    | succ m =>
      have hf : UnwFlat fs := fun W ab af p k hu => h W ab af p k (List.mem_cons_of_mem _ hu)
      have up : ∀ {x}, x ∈ flatU fs → x ∈ flatU (w :: fs) := fun hx => by
        rcases mem_flatU.mp hx with hx | ⟨a, b, c, d, e, hu, hx⟩
        · exact mem_flatU_self (List.mem_cons_of_mem _ hx)
        · exact mem_flatU.mpr (.inr ⟨a, b, c, d, e, List.mem_cons_of_mem _ hu, hx⟩)
      cases w
      case sim si' so =>
        simp only [simIn.go] at hs; cases hs
        exact ⟨so, mem_flatU_self (List.mem_cons_self ..)⟩
      case unwind W ab af p k =>
        simp only [simIn.go] at hs
        cases hW : simIn.go m W with
        | some x =>
          rw [hW] at hs; simp only [Option.orElse] at hs; cases hs
          obtain ⟨o, ho⟩ := simIn_code_mem m W (h W ab af p k (List.mem_cons_self ..)) _ hW
          exact ⟨o, mem_flatU.mpr (.inr ⟨W, ab, af, p, k, List.mem_cons_self .., ho⟩)⟩
        | none =>
          rw [hW] at hs; simp only [Option.orElse] at hs
          obtain ⟨o, ho⟩ := ih m hf hs
          exact ⟨o, up ho⟩
      all_goals
        simp only [simIn.go] at hs
        obtain ⟨o, ho⟩ := ih m hf hs
        exact ⟨o, up ho⟩

/-- `simIn` of frames with a bound on their marks finds a simulation below the bound. -/
theorem simIn_lt {n m : Nat} {fs : List SFrame} (h : UnwFlat fs) (hb : SimBD n fs) {si : Nat}
    (hs : simIn.go m fs = some si) : si < n := by
  obtain ⟨o, ho⟩ := simIn_flat_mem m fs h si hs
  exact hb _ ho si o rfl

/-- Each `sim` mark of a stack of the fragment names a simulation (stage S). -/
theorem stack_simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s) :
    SimBD s.sims.size s.frames := by
  rcases h with ⟨h, -⟩ | h
  · exact stackInv0_simB h
  · obtain ⟨f, ws, _, k, _, _, _, _, _, _, g, fs, _, hfr, hws, -, -, -, -, -, -, -, -, -, -,
      -, -, hcg, -⟩ := h
    rw [hfr, hws]
    refine simBD_cons ?_ rfl (simBD_cons ?_ rfl (simBD_cons ?_ rfl
      (chain_simB _ fs _ _ (Nat.le_refl _) hcg))) <;> intro _ _ e <;> cases e

/-- No frame of a stack of the fragment is a `sim` mark when the state has no simulation (stage S). -/
theorem stack_noSim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (hz : s.sims.size = 0)
    (h : (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s) :
    NoSimD s.frames := by
  rcases h with ⟨h, -⟩ | h
  · exact stackInv0_noSim hz h
  · obtain ⟨f, ws, _, k, _, _, _, _, _, _, g, fs, _, hfr, hws, -, -, -, -, -, -, -, -, -, -,
      -, -, hcg, -⟩ := h
    rw [hfr, hws]
    refine noSimD_cons ?_ rfl (noSimD_cons ?_ rfl (noSimD_cons ?_ rfl
      (chain_noSim hz _ fs _ _ (Nat.le_refl _) hcg))) <;> intro _ _ e <;> cases e

theorem stack_flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s) :
    UnwFlat s.frames :=
  (stack_code h).elim AllCode.flat OnAbShape.flat

/-- A stack whose unwindings are flat (their frames are code frames and marks), with no
`sim` frame in it or in an unwinding in it, has no simulation frame. -/
theorem simIn_flat (n : Nat) (fs : List SFrame) (hf : UnwFlat fs)
    (hn : NoSimD fs) : simIn.go n fs = none := by
  induction fs generalizing n with
  | nil => cases n <;> rfl
  | cons w fs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      have ih' := ih n (fun W ab af p k hw => hf W ab af p k (List.mem_cons_of_mem _ hw))
        (fun x hx => hn x (by
          rcases mem_flatU.mp hx with hx | ⟨fs1, ds, a1, p1, xs1, hu, hm⟩
          · exact mem_flatU_self (List.mem_cons_of_mem _ hx)
          · exact mem_flatU.mpr (.inr ⟨fs1, ds, a1, p1, xs1, List.mem_cons_of_mem _ hu, hm⟩)))
      cases w with
      | sim si o => exact absurd rfl (hn _ (mem_flatU_self (List.mem_cons_self ..)) si o)
      | unwind W ab af p k =>
        have hW := hf W ab af p k (List.mem_cons_self ..)
        simp only [simIn.go, simIn_code n W hW (fun x hx => hn x
          (mem_flatU.mpr (.inr ⟨_, _, _, _, _, List.mem_cons_self .., hx⟩))), ih', Option.orElse]
      | _ => simpa only [simIn.go] using ih'

/-- A stack of code frames and marks, or of the frame of an `on abort` function on its
unwinding, has no simulation frame. -/
theorem simIn_shape {env : Env} {fs : List SFrame} (h : AllCode fs ∨ OnAbShape env fs)
    (hn : NoSimD fs) : simIn.go deepFuel fs = none :=
  simIn_flat _ fs (h.elim AllCode.flat OnAbShape.flat) hn

/-- The stack of an unwinding of `UnwAt` has no simulation frame. -/
theorem unwAt_sim {env : Env} {after : After} {rest fr W : List SFrame}
    (h : UnwAt env after rest fr W) (hac : AllCode W) (hn : ∀ w ∈ W, ∀ si o, w ≠ .sim si o) :
    simIn.go deepFuel fr = none := by
  obtain ⟨hm, hi⟩ := h.memU hac.noU
  refine simIn_flat _ fr (fun W' ab af p k hw x hx => hac x (hi W' ab af p k hw x hx))
    (fun w hw si o e => ?_)
  rcases hm w hw with hw | hu
  · exact hn w hw si o e
  · subst e; cases hu

/-- The frames of the stack of an unwinding of `UnwAt` above its unwinding are code
frames. -/
theorem unwAt_live {env : Env} {after : After} {rest fr W : List SFrame}
    (h : UnwAt env after rest fr W) : AllCode (fr.takeWhile (fun f => !isUnwind f)) := by
  rcases h with ⟨fs, ab, af, pre, Y, R, rfl, -⟩ | ⟨g, fs, af, Y, R, rfl, -⟩
  · intro w hw; simp [List.takeWhile, isUnwind] at hw
  · intro w hw
    simp only [List.takeWhile, isUnwind, Bool.not_false, Bool.not_true, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    subst hw; exact .inl ⟨g, rfl⟩


/-- The cases of `StackInv` with the two unwindings after a timeout in one case: only
the unwinding is used (U5e). -/
def StackInvU (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s ∨
    (UnwF env s ∧ AllAbort env tys B) ∨ UnwD env tys B ann s ∨
    (∃ (h : HEnv) (rest : List SFrame), UnwInvR env (.fail "timeout" h) rest s ∧
      s.kept.size ≤ s.heap.size) ∨ UnwTF env tys B ann s

theorem StackInv.u {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    StackInvU env tys B ann s := by
  rcases h with h | h | h | h | ⟨hh, rest, hU, hks, -⟩ | ⟨g, fs, -, hU, -, -, -, hks, -⟩ | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨hh, rest, hU, hks⟩))))
  · exact .inr (.inr (.inr (.inr (.inl ⟨_, _, hU, hks⟩))))
  · exact .inr (.inr (.inr (.inr (.inr h))))

theorem unwTF_ownF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF env tys B ann s) : OwnInvF s := by
  rcases h with h | h
  rotate_left
  · obtain ⟨G1, W1, rest, hh, k, r, hfr, hk, hst, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTP_parts h
    refine own_cells (unwInvR_ownF hU) rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
      (Nat.le_of_eq (by simp [vP, inlK]))
    rcases isCell_clW.mp ha with hc | hc
    · exact isCell_clW.mpr (.inl (((clW_vP hfr hk hst hac hr a).2).mp hc))
    · exact isCell_clW.mpr (.inr ((congrArg (fun L => ClW L a) (taskFrames_inlK (fr := .code G1 :: .unwind (r.frames ++ W1) [] (.fail "timeout" hh) true [] :: rest) hk hst)).mpr hc))
  obtain ⟨X, W1, rest, hh, pre, k, r, hfr, hk, hst, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTF0_parts h
  refine own_cells (unwInvR_ownF hU) rfl rfl rfl (fun a ha => .inl ?_) (linsUp_of_eq rfl)
    (Nat.le_of_eq (by simp [vOf, inlK]))
  rcases isCell_clW.mp ha with hc | hc
  · exact isCell_clW.mpr (.inl (((clW_vOf hfr hk hst hac hr a).2).mp hc))
  · exact isCell_clW.mpr (.inr ((congrArg (fun L => ClW L a) (taskFrames_inlK (fr := .unwind (X ++ r.frames ++ W1) [] (.fail "timeout" hh) pre [] :: rest) hk hst)).mpr hc))

theorem unwTF_othersF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF env tys B ann s) : OthersF s := by
  rcases h with h | h
  rotate_left
  · obtain ⟨G1, W1, rest, hh, k, r, hfr, hk, hst, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTP_parts h
    exact others_of_clW (unwInvR_othersF hU) (taskFrames_inlK hk hst).symm rfl fun a hc => ((clW_vP hfr hk hst hac hr a).2).mp hc
  obtain ⟨X, W1, rest, hh, pre, k, r, hfr, hk, hst, hac, hr, -, ⟨_, _, hU⟩, -⟩ := unwTF0_parts h
  exact others_of_clW (unwInvR_othersF hU) (taskFrames_inlK hk hst).symm rfl fun a hc => ((clW_vOf hfr hk hst hac hr a).2).mp hc

/-- No frame of a stack of `UnwTF` is a simulation frame. -/
theorem unwTF_sim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTF env tys B ann s) :
    simIn.go deepFuel s.frames = none := by
  rcases h with h | h
  rotate_left
  · obtain ⟨G1, W1, rest, hh, k, r, hfr, hk, hst, hac, hr, hns, -, -⟩ := unwTP_parts h
    obtain ⟨-, hW⟩ := allCode_app.mp hac
    rw [hfr, show deepFuel = 99998 + 1 + 1 from rfl]
    simp only [simIn.go, simIn_code _ _ hr (fun w hw => hns w (by simp [hw])),
      simIn_code _ _ hW (fun w hw => hns w (by simp [hw]))]
    rfl
  obtain ⟨X, W1, rest, hh, pre, k, r, hfr, hk, hst, hac, hr, hns, -, -⟩ := unwTF0_parts h
  obtain ⟨⟨hX, -⟩, hW⟩ := allCode_app.mp hac |>.imp_left allCode_app.mp
  have hS : AllCode (X ++ SFrame.clause k :: W1) := fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact hX w h
    · rcases List.mem_cons.mp h with rfl | h
      · exact .inr (.inr (.inl ⟨k, rfl⟩))
      · exact hW w h
  have hSn : ∀ w ∈ X ++ SFrame.clause k :: W1, ∀ si o, w ≠ .sim si o := fun w hw => by
    rcases List.mem_append.mp hw with h | h
    · exact hns w (by simp [h])
    · rcases List.mem_cons.mp h with rfl | h
      · intro _ _ e; cases e
      · exact hns w (by simp [h])
  rw [hfr, show deepFuel = 99999 + 1 from rfl]
  simp only [simIn.go, simIn_code _ _ hS hSn, simIn_code _ _ hr (fun w hw => hns w (by simp [hw]))]
  rfl

/-- `OwnInv` of a stack of the fragment, with the frames of its unwinding (U5b.2a). -/
theorem stackInv_ownF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    OwnInvF s := by
  rcases h.u with h | h | ⟨⟨r, hu, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, hU, -⟩ | ⟨_, _, hU, -⟩ | h
  · exact OwnInvF.of_own' (stackInv_own (.inl h)).1 (stack_flat (.inl h))
  · exact OwnInvF.of_own' (stackInv_own (.inr (.inl h))).1 (stack_flat (.inr h))
  · exact unwInvR_ownF hu
  · exact unwInvR_ownF hU
  · exact unwInvR_ownF hU
  · exact unwTF_ownF h

/-- `Others` of a stack of the fragment, with the frames of its unwinding (U5b.2a). -/
theorem stackInv_othersF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s)
    (hO : Others s) : OthersF s := by
  rcases h.u with h | h | ⟨⟨r, hu, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, hU, -⟩ | ⟨_, _, hU, -⟩ | h
  · exact hO.toF' (stack_flat (.inl h))
  · exact hO.toF' (stack_flat (.inr h))
  · exact unwInvR_othersF hu
  · exact unwInvR_othersF hU
  · exact unwInvR_othersF hU
  · exact unwTF_othersF h

/-- With a fresh record or a record with no frames at each index, there is no template
(stage MM, first cut). -/
theorem templFrames_nil {s : State}
    (h : ∀ (k : Nat) (r : ContRec), s.conts[k]? = some r → r.st = .fresh ∨ r.frames = []) :
    templFrames s = [] := by
  unfold templFrames
  refine List.flatMap_eq_nil_iff.mpr fun r hr => ?_
  obtain ⟨k, hk, e⟩ := List.getElem_of_mem hr
  rw [Array.getElem_toList] at e
  unfold templFr
  rcases h k r (by rw [← e]; exact Array.getElem?_eq_getElem _) with h2 | h2
  · rw [h2]
  · cases r.st <;> simp [h2]

/-- A stack of the fragment has no template (stage MM, first cut: the program has no
`multi` continuation). -/
theorem stackInv_templ {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    templFrames s = [] := by
  rcases h.u with h | h | ⟨⟨r, ⟨W, -, hu⟩, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨W, -, hU⟩, -⟩ |
      ⟨_, _, ⟨W, -, hU⟩, -⟩ | h
  · exact h.2.templ
  · obtain ⟨_, _, _, k, r, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      hk, hst, -, -, -, hoth, -⟩ := h
    refine templFrames_nil fun j r' hj => ?_
    by_cases e : j = k
    · subst e; rw [hk] at hj; cases hj; exact .inl hst
    · exact .inr (hoth j r' e hj).2.1
  · exact hu.nf.templ
  · exact hU.nf.templ
  · exact hU.nf.templ
  · rcases h with h | h
    · obtain ⟨X, W1, rest, hh, pre, k, r, -, hk, hst, -, -, -, ⟨_, _, ⟨W, -, hU⟩⟩, -⟩ := unwTF0_parts h
      rw [← templFrames_inlK hk hst]; exact hU.nf.templ
    · obtain ⟨G1, W1, rest, hh, k, r, -, hk, hst, -, -, -, ⟨_, _, ⟨W, -, hU⟩⟩, -⟩ := unwTP_parts h
      rw [← templFrames_inlK hk hst]; exact hU.nf.templ

/-- The fresh record of `FreshTail` is the only record with frames: there is no template. -/
theorem freshTail_templ {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {vk : VTy} {bd : Body} {s : State} {f : Frame}
    {ws : List SFrame} (h : FreshTail env tys B ann vk bd s f ws) : templFrames s = [] := by
  obtain ⟨k, r, _, _, _, _, _, _, _, -, -, -, -, -, hk, hst, -, -, -, hoth, -⟩ := h
  refine templFrames_nil fun j r' hj => ?_
  by_cases e : j = k
  · subst e; rw [hk] at hj; cases hj; exact .inl hst
  · exact .inr (hoth j r' e hj).2.1

/-- A task that sleeps has no template (stage MM, first cut). -/
theorem sleepAny_templ {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepAny env tys B ann s) :
    templFrames s = [] := by
  rcases h with h | h
  · exact h.2.templ
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
      -, -, -, -, -, -, -, -, hT⟩ := h
    exact freshTail_templ hT.2

/-- `Others` of a stack of the fragment in a state with one task: the other frames are
the templates, and there is none. -/
theorem others_one {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s)
    (ht : taskFrames s = templFrames s) : Others s :=
  others_nil (ht.trans (stackInv_templ h))

/-- No frame of a stack of the fragment is a simulation frame (M9 step D part 3: an
unwinding holds code frames and marks). -/
theorem stack_sim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hz : s.sims.size = 0)
    (h : StackInv env tys B ann s) :
    simIn.go deepFuel s.frames = none := by
  rcases h.u with h | h | ⟨⟨r, ⟨W, hA, hU⟩, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨W, hA, hU⟩, -⟩ |
      ⟨_, _, ⟨W, hA, hU⟩, -⟩ | h
  · exact simIn_shape (stack_code (.inl h)) (stack_noSim hz (.inl h))
  · exact simIn_shape (stack_code (.inr h)) (stack_noSim hz (.inr h))
  rotate_right
  · exact unwTF_sim h
  all_goals exact unwAt_sim hA (FramesU.code hU) (FramesU.noSim hU)

/-- The frames of a stack of the fragment above its unwinding are code frames and marks. -/
theorem stack_live {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    AllCode (s.frames.takeWhile (fun f => !isUnwind f)) := by
  rcases h.u with h | h | ⟨⟨r, ⟨W, hA, -⟩, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, ⟨W, hA, -⟩, -⟩ |
      ⟨_, _, ⟨W, hA, -⟩, -⟩ | h
  · exact live_shape (stack_code (.inl h))
  · exact live_shape (stack_code (.inr h))
  rotate_right
  · exact unwTF_live h
  all_goals exact unwAt_live hA

theorem quantumRound_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (hNS : NoSpawn env B) (fuel : Nat) (s : State)
    (h : InQ env tys B ann s ∨ Asleep env tys B ann s) :
    Safe (quantumRound env 0 fuel) s fun r s' =>
      (r = true → Queued env tys B ann s' ∨ Fin s' ∨ Asleep env tys B ann s') ∧
        (r = false → InQ env tys B ann s' ∨ Asleep env tys B ann s') := by
  rcases h with h | ⟨W, ms, t, hO, hqe, hW, rfl⟩
  rotate_left
  · -- The task sleeps: the quantum ends.
    unfold quantumRound
    simp only [Safe, run_bind, run_get, sleptState, run_pure]
    exact ⟨fun _ => .inr (.inr ⟨W, ms, t, hO, hqe, hW, rfl⟩), fun e => by cases e⟩
  obtain ⟨hqe, t, hO, ⟨hst, hS, hfl | hfl⟩ | ⟨hst, ⟨v, hv⟩, hfl⟩⟩ := h
  · -- A step.
    have e : StateT.run (ExceptT.run (quantumRound env 0 fuel)) s =
        StateT.run (ExceptT.run (if s.steps ≥ fuel then (throw Stop.fuel : M Bool) else
          (modify (tick) >>= fun _ => step env >>= fun _ => (pure false : M Bool)))) s := by
      unfold quantumRound
      simp only [run_bind, run_get, hfl]
      split <;> rfl
    refine (safe_congr _ _ s _ e).mpr ?_
    split
    · exact trivial
    · refine safe_bind _ _ s _ (fun _ s1 => s1 = tick s)
        (safe_modify tick s (fun _ s1 => s1 = tick s) rfl) ?_
      rintro _ s1 rfl
      have hS1 := stackInv_congr (s' := tick s) hS rfl rfl rfl rfl
      refine safe_bind _ _ _ _ _ (task_step env tys B ann hP _ hS1 t
        (by simp [tick, hO.tasks, hO.cur]) (by rw [hO.ok.1]; rfl) hO.ok.2.2.2.1.2 (.inl hO.ok.2.2.2.2)
        (fun h => by rw [hO.ok.2.1] at h; cases h)
        (hO.scopes.of_view rfl) ?_
        (others_one hS1 (taskFrames_one (s := tick s) hO.tasks hO.cur))
        (fun ⟨⟨h0, _⟩, ha⟩ => hNS.not_at h0 ha) (fun _ => hO.ok.2.1) (fun _ => hO.ok.2.1)) ?_
      · intro i x hx
        simp only [tick, hO.tasks] at hx
        have hx' : x = t := by
          rcases i with _ | i
          · simpa using hx.symm
          · simp at hx
        rw [hx', hst]; intro e; cases e
      · rintro _ s' (⟨⟨hS', hc⟩, -⟩ | ⟨hEn, -⟩ | ⟨W, ms, t', hW, ht', rfl, hv⟩ |
          ⟨sid, sc, -, -, -, -, hsc, -, hnd, -⟩ | ⟨⟨h0, hat⟩, -⟩ | ⟨⟨h0, hat⟩, -⟩)
        rotate_right
        · exact absurd hat (hNS.not_sim h0)
        rotate_right
        · exact absurd hat (hNS.not_timeout h0)
        rotate_right
        · -- With one task, a scope has no child, so a `ScopeWait` does not block.
          refine absurd (fun c hc tc htc => ?_) hnd
          have h1 := (hO.scopes.of_view (s' := tick s) rfl sid sc hsc).2 c hc
          have h2 := lt_of_getElem? htc
          simp only [tick, hO.tasks, List.size_toArray, List.length_cons, List.length_nil] at h2
          omega
        rotate_right
        · have e : t' = t := by
            simp only [tick, hO.tasks, hO.cur, get0_one, Option.some.injEq] at ht'
            exact ht'.symm
          subst e
          exact safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inr ⟨W, ms, t', one_view hO hv.1,
            qEmpty_view hqe hv.1, hW, rfl⟩⟩
        · refine safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨qEmpty_steady hqe hc, t, one_steady hO hc,
            Or.inl ⟨hst, hS', ?_⟩⟩⟩
          rcases hc.2 with e | e
          · exact Or.inl e
          · exact Or.inr e
        · obtain ⟨hfr, hfd, hev, w, htk⟩ := hEn.solo (by simp [tick, hO.tasks]) (by simp [tick, hO.cur])
          refine safe_pure _ _ _ ⟨(fun e => by cases e), fun _ => .inl ⟨?_, doneTask w t, ?_, Or.inr ⟨rfl,
            ⟨w, rfl⟩, hfd⟩⟩⟩
          all_goals simp only [endView, tick, Prod.mk.injEq] at hev
          · intro w2 q2 hq2; rw [hev.2.1] at hq2; exact hqe w2 q2 hq2
          refine ⟨?_, ?_, hev.1.trans hO.cur, hev.2.2.1.trans hO.sims,
            hev.2.2.2.2.2.2.2.1.trans hO.expired, fun w q hq => hO.queues w q (hev.2.1 ▸ hq),
            hev.2.1 ▸ hO.qsize, hev.2.2.2.1.trans hO.timers,
            hO.scopes.congr hev.2.2.2.2.1 (Nat.le_of_eq (by rw [htk]; simp [tick, hO.tasks]))⟩
          · rw [htk]; simp [tick, hO.tasks, hO.cur]
          · obtain ⟨h1, h2, h3, h4, h5⟩ := hO.ok
            exact ⟨h1, h2, h3, h4, h5⟩
  · -- The task is preempted: it goes back to its run queue.
    unfold quantumRound enqueue taskOf setTask simOf framesOf simIn
    have h0 : (#[t] : Array Weft.Sem.Task)[0]? = some t := rfl
    have hsim := stack_sim (by rw [hO.sims]; rfl) hS
    obtain ⟨-, -, -, hsm, -⟩ := hO.ok
    have hb : (TState.running == TState.running) = true := rfl
    have hc : ((0 : Nat) == s.cur) = true := by rw [hO.cur]; rfl
    simp only [Safe, run_bind, run_get, hfl, hO.tasks, hst, run_pure, h0, run_modify,
      hb, ↓reduceIte, hc, hsim, Array.getElem?_modify, Option.map_some]
    simp only [run_bind, run_get, Option.bind_some, hsm, run_modify]
    obtain ⟨hq, hq1⟩ := enqueue_qe s hqe hO.qsize t.worker
    refine ⟨fun _ => Or.inl ⟨⟨{ t with st := .ready, worker := t.worker % max s.queues.size 1 },
      ⟨by rw [modify_one, modify_one], ?_, hO.cur, hO.sims, hO.expired,
      hq, by simpa using hO.qsize, hO.timers, hO.scopes.congr rfl (by simp [hO.tasks])⟩, rfl,
      stackInv_congr hS rfl rfl rfl rfl (hsc := ScopesKeep.of_eqT rfl rfl (.of_scopes (by simp [hO.tasks, Array.modify, Array.modifyM])))
        (hrt := by simp [RootOf, hO.tasks, hO.cur])⟩, hq1⟩,
      fun e => by cases e⟩
    obtain ⟨h1, h2, h3, h4, h5⟩ := hO.ok
    exact ⟨h1, h2, h3, h4, h5⟩
  · -- The task is done.
    unfold quantumRound
    simp only [Safe, run_bind, run_get, hfl, run_pure]
    exact ⟨fun _ => Or.inr (.inl ⟨t, v, hO.tasks, hst, hv⟩), fun e => by cases e⟩

theorem quantumLoop_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (hNS : NoSpawn env B) (fuel : Nat) (s : State)
    (h : InQ env tys B ann s ∨ Asleep env tys B ann s) :
    Safe (quantumLoop env 0 fuel) s fun _ s' =>
      Queued env tys B ann s' ∨ Fin s' ∨ Asleep env tys B ann s' := by
  unfold quantumLoop
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine safe_bind _ _ s _ _ (safe_forIn_loop _ _
    (fun b s => b.1 = none ∧ (InQ env tys B ann s ∨ Asleep env tys B ann s))
    (fun b s => b.1 = some () ∧ (Queued env tys B ann s ∨ Fin s ∨ Asleep env tys B ann s)) _ s
    ⟨rfl, h⟩ ?_) ?_
  · intro x _ b s hI
    refine safe_bind _ _ s _ _ (quantumRound_safe env tys B ann hP hNS fuel s hI.2) ?_
    rintro r s1 ⟨h1, h2⟩
    cases r
    · exact safe_pure _ _ _ ⟨rfl, h2 rfl⟩
    · exact safe_pure _ _ _ ⟨rfl, h1 rfl⟩
  · rintro ⟨r, ⟨⟩⟩ s1 (⟨hr, -⟩ | ⟨hr, hq⟩)
    · simp only at hr; subst hr; exact trivial
    · simp only at hr; subst hr; exact safe_pure _ _ _ hq

theorem startQuantum_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (h : Ready env tys B ann s) (hqe : QEmpty s) :
    Safe (startQuantum env 0) s fun _ s' => InQ env tys B ann s' := by
  obtain ⟨t, hO, hst, hS⟩ := h
  obtain ⟨h1, h2, h3, h4, h5⟩ := hO.ok
  have h0 : (#[t] : Array Weft.Sem.Task)[0]? = some t := rfl
  unfold startQuantum switchTo checkInterrupt lateTimeout liveFrames defers framesOf taskOf
    setTask
  cases hsus : t.suspended
  · simp only [Safe, run_bind, run_get, hO.cur, beq_self_eq_true, ↓reduceIte, run_pure,
      run_modify, hO.tasks, modify_one, get0_one, hsus, Bool.false_eq_true]
    exact ⟨hqe, _, ⟨rfl, ⟨h1, h2, h3, h4, h5⟩, rfl, hO.sims, hO.expired, hO.queues, hO.qsize,
      hO.timers, hO.scopes.congr rfl (by simp [hO.tasks])⟩,
      Or.inl ⟨rfl, stackInv_congr hS rfl rfl rfl rfl (hsc := ScopesKeep.of_eqT rfl hO.cur.symm (.of_scopes (by simp [hO.tasks])))
        (hrt := by simp [RootOf, hO.tasks, hO.cur]), Or.inl rfl⟩⟩
  · simp only [Safe, run_bind, run_get, hO.cur, beq_self_eq_true, ↓reduceIte, run_pure,
      run_modify, hO.tasks, modify_one, get0_one, hsus, h2, Bool.false_and, hO.expired,
      List.isEmpty_nil, Bool.false_eq_true]
    have hcode := stack_live hS
    rw [List.findSome?_eq_none_iff.mpr ?_]
    · simp only [run_pure, Bool.not_false, ↓reduceIte, h3]
      exact ⟨hqe, _, ⟨rfl, ⟨h1, rfl, rfl, h4, h5⟩, rfl, hO.sims, rfl, hO.queues, hO.qsize,
        hO.timers, hO.scopes.congr rfl (by simp [hO.tasks])⟩,
        Or.inl ⟨rfl, stackInv_congr hS rfl rfl rfl rfl (hsc := ScopesKeep.of_eqT rfl hO.cur.symm (.of_scopes (by simp [hO.tasks])))
        (hrt := by simp [RootOf, hO.tasks, hO.cur]), Or.inl rfl⟩⟩
    · intro x hx
      rcases hcode x (List.mem_reverse.mp hx) with
        ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ | ⟨id, th, rfl⟩ | ⟨si, so, rfl⟩ <;> try rfl
      scope_none hO.scopes

/-- The timer of a `sleep` woke the task (M10 part 1): the task is ready and
suspended with the value `()`, and its stack waits for the result of `sleep`. -/
def WokenC (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ t : Weft.Sem.Task, s.tasks = #[t] ∧ t.handle = .live ∧ t.cancel = false ∧
    t.wake = some .unit ∧ (t.sim = none ∧ t.simWorker = 0) ∧ t.scope = none ∧ t.st = .ready ∧
    t.suspended = true ∧ s.cur = 0 ∧ s.sims = #[] ∧ s.expired = [] ∧ QAll0 s ∧
    0 < s.queues.size ∧ s.timers = [] ∧ ScopesOk s ∧ SleepAny env tys B ann s

/-- The woken task is the only entry of the run queues. -/
def Woken (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  WokenC env tys B ann s ∧ QOne s

/-- The frames of a stack that waits for the result of `sleep` are code frames, or the
frame of an `on abort` function on its unwinding. -/
theorem sleep_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepAny env tys B ann s) :
    AllCode s.frames ∨ OnAbShape env s.frames :=
  sleepAny_code h

/-- The start of a quantum of the woken task gives it the value `()` of `sleep`. -/
theorem startQuantum_woken (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h : WokenC env tys B ann s) (hqe : QEmpty s) :
    Safe (startQuantum env 0) s fun _ s' => InQ env tys B ann s' := by
  obtain ⟨t, ht, h1, h2, h3, h4, h5, hst, hsus, hcur, hsims, hexp, hQ, hqs, htm, hso, hW⟩ := h
  let t2 : Weft.Sem.Task := { t with st := .running, suspended := false, wake := none }
  let S2 : State := { s with quantumUsed := 0, flow := .cont, tasks := #[t2] }
  have hcode := sleep_code hW
  have e : StateT.run (ExceptT.run (startQuantum env 0)) s =
      StateT.run (ExceptT.run (deliver env .unit)) S2 := by
    unfold startQuantum switchTo checkInterrupt lateTimeout liveFrames defers framesOf taskOf
      setTask
    simp only [run_bind, run_get, hcur, beq_self_eq_true, ↓reduceIte, run_pure,
      run_modify, ht, modify_one, get0_one, hsus, h2, Bool.false_and, hexp,
      List.isEmpty_nil, Bool.false_eq_true]
    rw [List.findSome?_eq_none_iff.mpr ?_]
    · simp only [run_pure, Bool.not_false, ↓reduceIte, h3]
      congr 1
      simp only [S2, t2, hcur, hexp, h2]
    · intro x hx
      rcases live_shape hcode x (List.mem_reverse.mp hx) with
        ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ | ⟨id, th, rfl⟩ | ⟨si, so, rfl⟩ <;> try rfl
      scope_none hso
  suffices hd : Safe (deliver env .unit) S2 fun _ s' => InQ env tys B ann s' by
    unfold Safe at hd ⊢; rw [e]; exact hd
  have hW2 : SleepAny env tys B ann S2 := sleepAny_congr hW rfl rfl rfl rfl rfl
    ⟨rfl, fun k r h => ⟨r, h, contSame_refl r⟩,
      by rw [taskFrames_size_one (s := S2) rfl hcur, taskFrames_size_one (by simp [ht]) hcur]; rfl⟩
    (Nat.le_refl _) (ScopesKeep.of_eqT (by first | rfl | simp [S2]) (by first | rfl | simp [S2])
      (.of_scopes (by simp [S2, t2, ht])))
    (.inl (by simp [RootOf, S2, t2, ht, hcur]))
  refine safe_mono _ _ _ _ (sleepAny_wake env tys B ann hP S2 hW2
    (others_nil ((taskFrames_size_one (s := S2) rfl hcur).trans (sleepAny_templ hW2)))) ?_
  rintro _ s' ⟨⟨⟨h0, hc⟩, -⟩, -⟩
  have hv := hc.1
  simp only [schedView, Prod.mk.injEq] at hv
  obtain ⟨hvt, hvc, hvq, hvs, hvtm, -, -, -, hve⟩ := hv
  refine ⟨fun w q hq => hqe w q (hvq ▸ hq), t2,
    ⟨hvt, ⟨h1, h2, rfl, h4, h5⟩, hvc.trans hcur, hvs.trans hsims, hve.trans hexp,
      fun w q hq => hQ w q (hvq ▸ hq), hvq ▸ hqs, hvtm.trans htm,
      ScopesOk.of_view hc.1 (hso.congr rfl (by simp [S2, ht]))⟩, .inl ⟨rfl, h0.elim .inl (.inr ∘ .inl), ?_⟩⟩
  rcases hc.2.1 with e | e
  · exact .inl e
  · exact .inr e

theorem runQuantum_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (hNS : NoSpawn env B) (fuel : Nat) (s : State)
    (h : Ready env tys B ann s ∨ WokenC env tys B ann s) (hqe : QEmpty s) :
    Safe (runQuantum env 0 fuel) s fun _ s' =>
      Queued env tys B ann s' ∨ Fin s' ∨ Asleep env tys B ann s' := by
  unfold runQuantum
  refine safe_bind _ _ s _ (fun _ s1 => InQ env tys B ann s1) ?_ ?_
  · rcases h with h | h
    · exact startQuantum_safe env tys B ann s h hqe
    · exact startQuantum_woken env tys B ann hP s h hqe
  intro _ s1 h1
  exact quantumLoop_safe env tys B ann hP hNS fuel s1 (.inl h1)

theorem below_lt (st : UInt64) (n : Nat) (h : 0 < n) : (below st n).2 < n := by
  unfold below
  have : (n == 0) = false := by simp; omega
  simp only [this, Bool.false_eq_true, ↓reduceIte]
  exact Nat.mod_lt _ h

theorem mem_candidates (qs : Array (List Nat)) (p : Nat × Nat) (h : p ∈ candidates qs) :
    ∃ q, qs[p.1]? = some q ∧ q.head? = some p.2 := by
  simp only [candidates, List.mem_filterMap, List.mem_range] at h
  obtain ⟨w, -, hw⟩ := h
  cases hq : qs[w]? with
  | none => simp [hq] at hw
  | some q =>
    rw [hq] at hw
    cases hh : q.head? with
    | none => simp [hh] at hw
    | some x => simp [hh] at hw; subst hw; exact ⟨q, hq, hh⟩

theorem candidates_ne (qs : Array (List Nat)) (w : Nat) (q : List Nat) (hq : qs[w]? = some q)
    (x : Nat) (hx : x ∈ q) : candidates qs ≠ [] := by
  intro he
  have hw : w < qs.size := lt_of_getElem? hq
  cases hh : q.head? with
  | none => cases q with
    | nil => cases hx
    | cons => simp at hh
  | some y =>
    have : (w, y) ∈ candidates qs := by
      simp only [candidates, List.mem_filterMap, List.mem_range]
      exact ⟨w, hw, by simp [hq, hh]⟩
    rw [he] at this; cases this

theorem pick_one (s : State) (hsims : s.sims = #[]) (hQ : QAll0 s) (w : Nat) (q : List Nat)
    (hq : s.queues[w]? = some q) (hx : 0 ∈ q) :
    Safe pick s fun r s' => ∃ w' q', r = some (none, w', 0) ∧ s.queues[w']? = some q' ∧
      q'.head? = some 0 ∧ s' = { s with sched := (below s.sched (candidates s.queues).length).1 } := by
  have hne := candidates_ne s.queues w q hq 0 hx
  have hpos : 0 < (candidates s.queues).length := List.length_pos_iff.mpr hne
  have hlt := below_lt s.sched _ hpos
  unfold pick
  simp only [Safe, run_bind, run_get, hsims, List.size_toArray, List.length_nil,
    List.range_zero, List.filter_nil, Nat.add_zero]
  have h0 : ((candidates s.queues).length == 0) = false := by simp; omega
  obtain ⟨p, hp⟩ : ∃ p, (candidates s.queues)[(below s.sched (candidates s.queues).length).2]? =
      some p := ⟨_, List.getElem?_eq_getElem hlt⟩
  obtain ⟨q', hq', hh⟩ := mem_candidates s.queues p (List.mem_of_getElem? hp)
  have hp2 : p.2 = 0 := hQ p.1 q' hq' p.2 (List.mem_of_head? hh)
  obtain ⟨w', t'⟩ := p
  simp only at hp2
  subst hp2
  simp only [h0, Bool.false_eq_true, ↓reduceIte, run_bind, run_modify, hp, run_pure]
  exact ⟨w', q', rfl, hq', hh, by rw [hsims]⟩

/-- The state after `pick` took task 0 from the queue of worker `w`. -/
abbrev afterPick (s : State) (w : Nat) : State :=
  { s with queues := s.queues.modify w List.tail
           sched := (below s.sched (candidates s.queues).length).1 }

theorem qAll0_afterPick (s : State) (w : Nat) (h : QAll0 s) : QAll0 (afterPick s w) := by
  intro w2 q2 hq2 x hx2
  simp only [Array.getElem?_modify] at hq2
  split at hq2
  · cases hq3 : s.queues[w2]? with
    | none => simp [hq3] at hq2
    | some q3 =>
      simp only [hq3, Option.map_some, Option.some.injEq] at hq2
      subst hq2
      exact h w2 q3 hq3 x (List.mem_of_mem_tail hx2)
  · exact h w2 q2 hq2 x hx2

/-- `pick` takes the task from the run queues: the state keeps the task. -/
theorem ready_afterPick {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} (s : State) (w : Nat)
    (h : Ready env tys B ann s ∨ WokenC env tys B ann s) :
    Ready env tys B ann (afterPick s w) ∨ WokenC env tys B ann (afterPick s w) := by
  rcases h with ⟨t, hO, hst, hS⟩ | ⟨t, ht, h1, h2, h3, h4, h5, hst, hsus, hcur, hsims, hexp, hQ,
    hqs, htm, hso, hW⟩
  · exact .inl ⟨t, ⟨hO.tasks, hO.ok, hO.cur, hO.sims, hO.expired, qAll0_afterPick s w hO.queues,
      by simpa [afterPick] using hO.qsize, hO.timers, hO.scopes⟩, hst, stackInv_congr hS rfl rfl rfl rfl⟩
  · exact .inr ⟨t, ht, h1, h2, h3, h4, h5, hst, hsus, hcur, hsims, hexp, qAll0_afterPick s w hQ,
      by simpa [afterPick] using hqs, htm, hso,
      sleepAny_congr hW rfl rfl rfl rfl rfl ⟨rfl, fun k r h => ⟨r, h, contSame_refl r⟩, rfl⟩
        (Nat.le_refl _) (ScopesKeep.of_eq rfl rfl) (.inl (by simp [RootOf]))⟩

/-- A round of the scheduler with a ready task: it runs a quantum of the task. -/
theorem sched_ready (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (hNS : NoSpawn env B) (fuel : Nat) (s : State)
    (h : Ready env tys B ann s ∨ WokenC env tys B ann s) (t : Weft.Sem.Task)
    (ht : s.tasks = #[t]) (hst : t.st = .ready) (hsims : s.sims = #[]) (hQ : QAll0 s) (w : Nat)
    (hq : s.queues[w]? = some [0])
    (hoth : ∀ (w' : Nat) (q : List Nat), s.queues[w']? = some q → w' ≠ w → q = []) :
    Safe (schedRound env fuel) s fun r s' =>
      r = false ∧ (Queued env tys B ann s' ∨ Fin s' ∨ Asleep env tys B ann s') := by
  have hp := pick_one s hsims hQ w [0] hq (List.mem_singleton_self 0)
  have hd : (t.st == TState.done) = false := by rw [hst]; rfl
  unfold schedRound
  unfold Safe at hp ⊢
  simp only [isDone, run_bind, run_get, ht, get0_one, Option.map_some, Option.getD_some,
    hd, Bool.false_eq_true, ↓reduceIte, run_pure]
  generalize StateT.run (ExceptT.run pick) s = r at hp ⊢
  rcases r with ⟨e | r, s1⟩
  · revert hp; cases e <;> simp
  · obtain ⟨w', q', rfl, hq', hh, rfl⟩ := hp
    have hww : w' = w := by
      by_cases hne : w' = w
      · exact hne
      · rw [hoth w' q' hq' hne] at hh; cases hh
    subst hww
    simp only [run_bind, run_modify]
    have hqe : QEmpty (afterPick s w') := by
      intro w2 q2 hq2
      simp only [Array.getElem?_modify] at hq2
      split at hq2
      · rename_i he; subst he
        rw [hq] at hq2; simp only [Option.map_some, Option.some.injEq] at hq2
        rw [← hq2]; rfl
      · rename_i hne
        exact hoth w2 q2 hq2 (Ne.symm hne)
    have hr := runQuantum_safe env tys B ann hP hNS fuel _ (ready_afterPick s w' h) hqe
    unfold Safe at hr
    generalize StateT.run (ExceptT.run (runQuantum env 0 fuel)) (afterPick s w') = r at hr ⊢
    rcases r with ⟨e | r, s2⟩
    · revert hr; cases e <;> simp
    · simp only [run_pure]
      exact ⟨by simp, hr⟩

/-- The state after the timer of a `sleep` woke task 0 (M10 part 1). -/
def wokeState (S : State) (tb : Weft.Sem.Task) : State :=
  let w := tb.worker % max S.queues.size 1
  { S with timers := [],
           tasks := #[{ tb with st := .ready, wait := none, waitSeq := tb.waitSeq + 1,
                                wake := some .unit, worker := w }],
           queues := S.queues.set! w (S.queues.getD w [] ++ [0]) }

theorem run_fireTimers_wake (S : State) (at_ sq : Nat) (tb : Weft.Sem.Task)
    (htm : S.timers = [((at_, sq), .wake 0 tb.waitSeq .unit)]) (hnow : at_ ≤ S.now)
    (ht : S.tasks = #[tb]) (hst : tb.st = .blocked) (hsim : tb.sim = none)
    {env : Env} (hc : AllCode S.frames ∨ OnAbShape env S.frames) (hns : NoSimD S.frames)
    (hcur : S.cur = 0) :
    StateT.run (ExceptT.run fireTimers) S = (.ok (), wokeState S tb) := by
  have hsm := simIn_shape hc hns
  have hn : ¬ at_ > S.now := by omega
  have hbn : (TState.blocked != TState.blocked) = false := rfl
  have hb0 : (TState.blocked == TState.blocked) = true := rfl
  have hc' : ((0 : Nat) == S.cur) = true := by rw [hcur]; rfl
  unfold fireTimers
  simp only [run_bind, run_get, htm, List.length_cons, List.length_nil]
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  have hr : (List.range' 0 ([:0 + 1 + 1] : Std.Legacy.Range).size) = [0, 1] := rfl
  rw [hr]
  unfold wake enqueue taskOf setTask simOf framesOf simIn
  simp only [List.forIn_cons, List.forIn_nil, run_bind, run_get, hn, ↓reduceIte,
    run_modify, ht, get0_one, Option.any_some, hst, run_pure, htm, hc', hsm, Option.bind_some,
    hsim, modify_one, hb0, Bool.false_eq_true, Bool.true_and, beq_self_eq_true, hbn]
  simp only [wokeState, Option.orElse, ← hsim]

/-- The task that the timer wakes is ready with the value `()`, and its stack still
waits for the result of `sleep`. -/
theorem woken_woke (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (W : State) (ms n : Nat) (t : Weft.Sem.Task)
    (hO : One W t) (hqe : QEmpty W) (hW : SleepAny env tys B ann W) :
    Woken env tys B ann (wokeState { sleptState W t.waitSeq ms with now := n }
      { t with st := .blocked, wait := some .sleep, suspended := true }) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hO.ok
  obtain ⟨hq, hq1⟩ := enqueue_qe W hqe hO.qsize t.worker
  refine ⟨⟨_, rfl, h1, h2, rfl, h4, h5, rfl, rfl, hO.cur, hO.sims, hO.expired, hq,
    by simpa [wokeState, sleptState] using hO.qsize, rfl,
    hO.scopes.congr rfl (by simp [wokeState, sleptState, hO.tasks]),
    sleepAny_congr hW rfl rfl rfl rfl rfl ⟨rfl, fun k r h => ⟨r, h, contSame_refl r⟩,
      by rw [taskFrames_size_one (by simp [wokeState, sleptState, hO.tasks])
        (by simp [wokeState, sleptState, hO.cur]), taskFrames_size_one (by simp [hO.tasks]) hO.cur]; rfl⟩
      (Nat.le_refl _) (ScopesKeep.of_eqT (by first | rfl | simp [wokeState, sleptState])
        (by first | rfl | simp [wokeState, sleptState])
        (.of_scopes (by simp [wokeState, sleptState, hO.tasks])))
      (.inl (by simp [RootOf, wokeState, sleptState, hO.tasks, hO.cur]))⟩, hq1⟩

/-- A round of the scheduler while the task sleeps: no task is in a run queue, so the
scheduler moves the clock to the timer, and the timer wakes the task. -/
theorem sched_asleep (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (fuel : Nat) (W : State) (ms : Nat) (t : Weft.Sem.Task)
    (hO : One W t) (hqe : QEmpty W) (hW : SleepAny env tys B ann W) :
    Safe (schedRound env fuel) (sleptState W t.waitSeq ms) fun r s' =>
      r = false ∧ Woken env tys B ann s' := by
  have hcand : candidates W.queues = [] := by
    simp only [candidates, List.filterMap_eq_nil_iff, List.mem_range]
    intro w hw
    rw [Array.getElem?_eq_getElem hw, hqe w _ (Array.getElem?_eq_getElem hw)]
    rfl
  have hc := sleep_code hW
  have hns : NoSimD W.frames := sleepAny_noSim (by rw [hO.sims]; rfl) hW
  have hb : (TState.blocked == TState.done) = false := rfl
  have hst : ({ t with st := .blocked, wait := some .sleep, suspended := true } : Weft.Sem.Task).st
    = .blocked := rfl
  have hsim : ({ t with st := .blocked, wait := some .sleep, suspended := true } : Weft.Sem.Task).sim
    = none := hO.ok.2.2.2.1.1
  unfold schedRound isDone pick advanceToNextTimer
  simp only [Safe, run_bind, run_get, sleptState, hO.timers, insTimer_nil, hO.tasks, hO.cur, modify_one, get0_one, hcand,
    hO.sims, Option.map_some, Option.getD_some, run_pure, hb, Bool.false_eq_true, ↓reduceIte,
    List.length_nil, List.size_toArray, List.range_zero, List.filter_nil, Nat.add_zero,
    beq_self_eq_true]
  by_cases hlt : W.now + ms > W.now
  · simp only [hlt, ↓reduceIte, run_bind, run_modify]
    have e := run_fireTimers_wake { sleptState W t.waitSeq ms with now := W.now + ms }
      (W.now + ms) (W.timerSeq + 1) _ (by simp [sleptState, hO.cur, hO.timers]) (Nat.le_refl _)
      (by simp [sleptState, hO.tasks, hO.cur, hO.timers]) hst hsim hc hns hO.cur
    simp only [sleptState, hO.timers, insTimer_nil, hO.tasks, hO.cur, hO.sims, modify_one] at e
    rw [e]
    simp only [run_pure, ↓reduceIte]
    have hw := woken_woke env tys B ann W ms (W.now + ms) t hO hqe hW
    simp only [sleptState, hO.timers, insTimer_nil, hO.tasks, hO.cur, hO.sims, modify_one] at hw
    exact ⟨trivial, hw⟩
  · simp only [hlt, ↓reduceIte, run_bind]
    have e := run_fireTimers_wake (sleptState W t.waitSeq ms)
      (W.now + ms) (W.timerSeq + 1) _ (by simp [sleptState, hO.cur, hO.timers]) (by simp [sleptState, hO.timers]; omega)
      (by simp [sleptState, hO.tasks, hO.cur, hO.timers]) hst hsim hc hns hO.cur
    simp only [sleptState, hO.timers, insTimer_nil, hO.tasks, hO.cur, hO.sims, modify_one] at e
    rw [e]
    simp only [run_pure, ↓reduceIte]
    have hw := woken_woke env tys B ann W ms W.now t hO hqe hW
    simp only [sleptState, hO.timers, insTimer_nil, hO.tasks, hO.cur, hO.sims, modify_one] at hw
    exact ⟨trivial, hw⟩

/-- The scheduler state of a run with one task: the task is in a run queue, it is
done, it sleeps, or the timer of its `sleep` woke it (M10 part 1). -/
def SchedInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  Queued env tys B ann s ∨ Fin s ∨ Asleep env tys B ann s ∨ Woken env tys B ann s

theorem schedRound_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (hNS : NoSpawn env B) (fuel : Nat) (s : State)
    (h : SchedInv env tys B ann s) :
    Safe (schedRound env fuel) s fun r s' =>
      (r = true → Fin s') ∧ (r = false → SchedInv env tys B ann s') := by
  rcases h with ⟨⟨t, hO, hst, hS⟩, w, hq, hoth⟩ | ⟨t, v, ht, hst, hv⟩ | ⟨W, ms, t, hO, hqe, hW, rfl⟩ |
    ⟨⟨t, ht, h1, h2, h3, h4, h5, hst, hsus, hcur, hsims, hexp, hQ, hqs, htm, hso, hW⟩, w, hq, hoth⟩
  · refine safe_mono _ _ _ _ (sched_ready env tys B ann hP hNS fuel s (.inl ⟨t, hO, hst, hS⟩) t
      hO.tasks hst hO.sims hO.queues w hq hoth) ?_
    rintro r s' ⟨rfl, h'⟩
    refine ⟨fun e => (by cases e), fun _ => ?_⟩
    rcases h' with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))
  · unfold schedRound
    simp only [Safe, isDone, run_bind, run_get, ht, get0_one, Option.map_some, Option.getD_some,
      hst, run_pure]
    exact ⟨fun _ => ⟨t, v, ht, hst, hv⟩, fun e => by cases e⟩
  · refine safe_mono _ _ _ _ (sched_asleep env tys B ann fuel W ms t hO hqe hW) ?_
    rintro r s' ⟨rfl, h'⟩
    exact ⟨fun e => (by cases e), fun _ => .inr (.inr (.inr h'))⟩
  · refine safe_mono _ _ _ _ (sched_ready env tys B ann hP hNS fuel s (.inr ⟨t, ht, h1, h2, h3, h4, h5,
      hst, hsus, hcur, hsims, hexp, hQ, hqs, htm, hso, hW⟩) t ht hst hsims hQ w hq hoth) ?_
    rintro r s' ⟨rfl, h'⟩
    refine ⟨fun e => (by cases e), fun _ => ?_⟩
    rcases h' with h' | h' | h'
    · exact .inl h'
    · exact .inr (.inl h')
    · exact .inr (.inr (.inl h'))

theorem runAll_safe (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (hNS : NoSpawn env B) (fuel : Nat) (s : State)
    (h : SchedInv env tys B ann s) :
    Safe (runAll env fuel) s fun _ s' => Fin s' := by
  unfold runAll
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine safe_bind _ _ s _ _ (safe_forIn_loop _ _
    (fun b s => b.1 = none ∧ SchedInv env tys B ann s)
    (fun b s => b.1 = some () ∧ Fin s) _ s ⟨rfl, h⟩ ?_) ?_
  · intro x _ b s hI
    refine safe_bind _ _ s _ _ (schedRound_safe env tys B ann hP hNS fuel s hI.2) ?_
    rintro r s1 ⟨h1, h2⟩
    cases r
    · exact safe_pure _ _ _ ⟨rfl, h2 rfl⟩
    · exact safe_pure _ _ _ ⟨rfl, h1 rfl⟩
  · rintro ⟨r, ⟨⟩⟩ s1 (⟨hr, -⟩ | ⟨hr, hq⟩)
    · simp only at hr; subst hr; exact trivial
    · simp only at hr; subst hr; exact safe_pure _ _ _ hq

/-- The state after the push of the frame of `main` (body `b`, no arguments). -/
def mainState (b : BodyId) (cb : Body) (henv : HEnv) (s : State) : State :=
  { allocState (argCells cb [] s).2 .moved with
    frames := .code (entryFrame b cb henv (argCells cb [] s)) ::
      (allocState (argCells cb [] s).2 .moved).frames }

/-- The frame of `main` at its entry keeps the frame invariant (`entry_inv` with no
caller). -/
theorem start_inv (env : Env) (tys : Tys) (b : BodyId) (cb : Body) (henv : HEnv) (s : State)
    (he : EntryOk env b cb) (hks : s.kept.size ≤ s.heap.size) (hlen : (parsOf cb).length = 0)
    (hown : OwnInv s) :
    FrameInv tys cb (mainState b cb henv s) (entryFrame b cb henv (argCells cb [] s))
      (entryC cb) (entryI cb) :=
  (push_inv env tys b cb henv [] s he hks hlen (fun x hx => by simp at hx) hown).1

/-- `enqueue 0` with one task in no simulation puts task 0 in a run queue. -/
theorem enqueue_one (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (t : Weft.Sem.Task)
    (ht : s.tasks = #[t]) (hok : TaskOk t) (hst : t.st = .ready) (hc : s.cur = 0)
    (hsims : s.sims = #[]) (hexp : s.expired = []) (hQ : QEmpty s) (hqs : 0 < s.queues.size)
    (htm : s.timers = []) (hso : ScopesOk s)
    (hS : StackInv env tys B ann s) :
    Safe (enqueue 0) s fun _ s' => Queued env tys B ann s' := by
  have hsim := stack_sim (by rw [hsims]; rfl) hS
  obtain ⟨h1, h2, h3, hsm, h5⟩ := hok
  have hc' : ((0 : Nat) == s.cur) = true := by rw [hc]; rfl
  unfold enqueue taskOf setTask simOf framesOf simIn
  simp only [Safe, run_bind, run_get, ht, get0_one, run_pure, hc', ↓reduceIte, hsim,
    Option.bind_some, hsm, run_modify]
  obtain ⟨hq, hq1⟩ := enqueue_qe s hQ hqs t.worker
  refine ⟨⟨{ t with worker := t.worker % max s.queues.size 1 }, ⟨by rw [modify_one], ⟨h1, h2, h3,
    hsm, h5⟩, hc, hsims, hexp, hq, by simpa using hqs, htm, hso.congr rfl (by simp [ht])⟩, hst,
    stackInv_congr hS rfl rfl rfl rfl
    (hsc := ScopesKeep.of_eqT rfl rfl (.of_scopes (by simp [ht])))
    (hct := contsSame_of_eq rfl
      (by rw [taskFrames_size_one (by simp) (by simp [hc]), taskFrames_size_one (by simp [ht]) hc]; rfl))⟩,
    hq1⟩

end Weft.Safety
