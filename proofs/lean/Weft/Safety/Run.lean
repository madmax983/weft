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
    (hrt : RootOf s' = RootOf s) (hx : s'.expired = s.expired := by rfl) :
    FreshInv env tys B ann s' := by
  obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, hch, hvw, hpm, hid, hfo,
    hd, hent, hra, hwg, hhe, hcg, hkk, hrst, hrm, hrf, hcf, hoth, hpk, hcq, hcl0⟩ := h
  obtain ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys⟩ := hat
  have hown' := own_eq hinv.own hh hk hcp hf (by rw [hli]; exact Nat.le_refl _)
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
      (fun _ _ _ _ _ => linKeepAt_of_eq hli) hct hn hsc hrt (fun z hz => hx ▸ hz)
  refine ⟨f, ws, bd, k, r', f0, Q, i, c, o, g, fs, vk, hf.trans hfr, hws, hB, hb,
    ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle,
      inv_move hinv ⟨ws, hf.trans hfr⟩ rfl rfl rfl hh hk hcp (by rw [hf]) hli (hsc := hsc)⟩, htys⟩, hch,
    views_keep hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun _ _ _ _ _ => keeps_of_eq (by rw [hh]))
      fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩,
    hpm.imp id (fun h l c hl j hj e he => vecLoose_congr (h l c hl j hj e he) hh hk hcp hf),
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hfo, by rw [hcfe]; exact hd, hent, hra, hwg',
    hhe, hcg', hk', hrst', hrm'.trans hrm, hrf'.trans hrf, hcfe.trans (hcf.trans hrf'.symm),
    hoth', hpk', hcq', hcl0⟩

/-- `StackInv0` does not depend on the parts of the state that the scheduler changes. -/
theorem stackInv0_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : StackInv0 env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins := by lins_eq)
    (hct : ContsSame s s' := by conts_same) (hn : s.nextId ≤ s'.nextId := by nid_le)
    (hsc : ScopesKeep s s' := by scopes_le)
    (hro : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames := by exact .inl (by root_eq))
    (hx : (∃ w ∈ s.frames, isUnwind w = true) → ∀ z ∈ s'.expired, z ∈ s.expired :=
      by exact fun _ => by exp_le) :
    StackInv0 env tys B ann s' := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo⟩ := h
  obtain ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle, hinv⟩, htys⟩ := hat
  refine ⟨f, ws, bd, hf.trans hfr, hB, hb, ⟨hb', hr, ⟨blk, c0, i0, hblk, hc0, hi0, hcl, hle,
    inv_move hinv ⟨ws, hf.trans hfr⟩ rfl rfl rfl hh hk hcp (by rw [hf]) hli (hsc := hsc)⟩, htys⟩, hch, ?_, hf ▸ hd,
    views_keep hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun _ _ _ _ _ => keeps_of_eq (by rw [hh]))
      fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩,
    hpm.imp id (fun h l c hl j hj e he => vecLoose_congr (h l c hl j hj e he) hh hk hcp hf),
    fun p hp => Nat.lt_of_lt_of_le (hid p hp) hn, hfo⟩
  exact chain_keep ws f.body f.henv hc (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hc => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hc⟩)
    (by rw [hh, hk]; exact hinv.ksz) (own_eq hinv.own hh hk hcp hf (by rw [hli]; exact Nat.le_refl _))
    (fun w hw => .inl (by rw [hf, hfr]; exact List.mem_cons_of_mem _ hw))
    (hsco := hsc) (hrf := rootFits_re hc (hfr ▸ hro))
    (hexp := fun ⟨w, hw, hu⟩ => hx ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw, hu⟩)

/-- The stack invariant does not depend on the parts of the state that the scheduler
changes. -/
theorem stackInv_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : StackInv env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins := by lins_eq)
    (hct : ContsSame s s' := by conts_same) (hn : s.nextId ≤ s'.nextId := by nid_le)
    (hsc : ScopesKeep s s' := by scopes_le) (hrt : RootOf s' = RootOf s := by root_eq)
    (hx : s'.expired = s.expired := by rfl) :
    StackInv env tys B ann s' := by
  rcases h with ⟨h0, hnc⟩ | h | h | h | h | h
  · exact .inl ⟨stackInv0_congr h0 hh hk hcp hf hli hct hn hsc (.inl hrt), hnc.keep hct⟩
  · exact .inr (.inl (freshInv_congr h hh hk hcp hf hli hct hn hsc hrt hx))
  · exact .inr (.inr (.inl ⟨unwF_congr h.1 hh hk hcp hf hli hct, h.2⟩))
  · exact .inr (.inr (.inr (.inl (unwD_congr h hh hk hcp hf hli hct hn hsc hrt))))
  · exact .inr (.inr (.inr (.inr (.inl (unwT_congr h hh hk hcp hf hli hct)))))
  · exact .inr (.inr (.inr (.inr (.inr (unwTH_congr h hh hk hcp hf hli hct hn hsc hrt
      (fun z hz => hx ▸ hz))))))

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
  t.handle = .live ∧ t.cancel = false ∧ t.wake = none ∧ t.sim = none ∧ t.scope = none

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
        taskFrames_size_one (by simp [(‹One _ _›).tasks]) (‹One _ _›).cur]))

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
stack `SleepInv`, and the task is blocked with one timer. -/
def Asleep (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ W ms t, One W t ∧ QEmpty W ∧ SleepInv env tys B ann W ∧ s = sleptState W t.waitSeq ms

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

theorem simIn_code (n : Nat) (fs : List SFrame) (h : AllCode fs) : simIn.go n fs = none := by
  induction fs generalizing n with
  | nil => cases n <;> rfl
  | cons w fs ih =>
    cases n with
    | zero => rfl
    | succ n =>
      rcases h w (List.mem_cons_self ..) with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ | ⟨id, th, rfl⟩ <;>
        exact ih n (fun w hw => h w (List.mem_cons_of_mem _ hw))

theorem stack_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s) :
    AllCode s.frames ∨ OnAbShape env s.frames := by
  rcases h with ⟨h, -⟩ | h
  · exact stackInv0_code h
  · obtain ⟨f, ws, _, k, _, _, _, _, _, _, g, fs, _, hfr, hws, -, -, -, -, -, -, -, -, -, -, -,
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

theorem stack_flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (h : (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s) :
    UnwFlat s.frames :=
  (stack_code h).elim AllCode.flat OnAbShape.flat

/-- A stack of code frames and marks, or of the frame of an `on abort` function on its
unwinding, has no simulation frame. -/
theorem simIn_shape {env : Env} {fs : List SFrame} (h : AllCode fs ∨ OnAbShape env fs) :
    simIn.go deepFuel fs = none := by
  rcases h with h | ⟨f, W, ab, af, p, k, rest, rfl, hW, hr, -⟩
  · exact simIn_code _ _ h
  · rw [show deepFuel = 99998 + 1 + 1 from rfl]
    simp only [simIn.go, simIn_code _ _ hW, simIn_code _ _ hr, Option.orElse]


/-- The cases of `StackInv` with the two unwindings after a timeout in one case: only
the unwinding is used (U5e). -/
def StackInvU (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  (StackInv0 env tys B ann s ∧ NoFresh s) ∨ FreshInv env tys B ann s ∨
    (UnwF env s ∧ AllAbort env tys B) ∨ UnwD env tys B ann s ∨
    ∃ (h : HEnv) (rest : List SFrame), UnwInvR env (.fail "timeout" h) rest s ∧
      s.kept.size ≤ s.heap.size

theorem StackInv.u {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    StackInvU env tys B ann s := by
  rcases h with h | h | h | h | ⟨hh, rest, hU, hks, -⟩ | ⟨g, fs, -, hU, -, -, -, hks, -⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr ⟨hh, rest, hU, hks⟩)))
  · exact .inr (.inr (.inr (.inr ⟨_, _, hU, hks⟩)))

/-- `OwnInv` of a stack of the fragment, with the frames of its unwinding (U5b.2a). -/
theorem stackInv_ownF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    OwnInvF s := by
  rcases h.u with h | h | ⟨⟨r, hu, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, hU, -⟩ | ⟨_, _, hU, -⟩
  · exact OwnInvF.of_own' (stackInv_own (.inl h)).1 (stack_flat (.inl h))
  · exact OwnInvF.of_own' (stackInv_own (.inr (.inl h))).1 (stack_flat (.inr h))
  · exact unwInvR_ownF hu
  · exact unwInvR_ownF hU
  · exact unwInvR_ownF hU

/-- `Others` of a stack of the fragment, with the frames of its unwinding (U5b.2a). -/
theorem stackInv_othersF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s)
    (hO : Others s) : OthersF s := by
  rcases h.u with h | h | ⟨⟨r, hu, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, hU, -⟩ | ⟨_, _, hU, -⟩
  · exact hO.toF' (stack_flat (.inl h))
  · exact hO.toF' (stack_flat (.inr h))
  · exact unwInvR_othersF hu
  · exact unwInvR_othersF hU
  · exact unwInvR_othersF hU

/-- No frame of a stack of the fragment is a simulation frame (M9 step D part 3: an
unwinding holds code frames and marks). -/
theorem stack_sim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    simIn.go deepFuel s.frames = none := by
  rcases h.u with h | h | ⟨⟨r, ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, -, hU⟩⟩, -⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, -, hU⟩⟩, -⟩ |
      ⟨_, _, ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, -, hU⟩⟩, -⟩ <;>
    (try simp only [List.append_nil] at hU)
  · exact simIn_shape (stack_code (.inl h))
  · exact simIn_shape (stack_code (.inr h))
  · rw [hfr, show deepFuel = 99999 + 1 from rfl]
    simp only [simIn.go, simIn_code _ _ hU.code, Option.orElse]
  · rw [hfr, show deepFuel = 99998 + 1 + 1 from rfl]
    simp only [simIn.go, simIn_code _ _ (fun w hw => hU.code w (List.mem_cons_of_mem _ hw)),
      Option.orElse]
  · rw [hfr, show deepFuel = 99999 + 1 from rfl]
    simp only [simIn.go, simIn_code _ _ (fun w hw => hU.code w (List.mem_append_left _ hw)),
      Option.orElse]
    exact simIn_code _ _ (fun w hw =>
      hU.code w (List.mem_append_right _ (List.mem_cons_of_mem _ hw)))
  · rw [hfr, show deepFuel = 99998 + 1 + 1 from rfl]
    simp only [simIn.go,
      simIn_code _ _ (fun w hw => hU.code w (List.mem_cons_of_mem _ (List.mem_append_left _ hw))),
      Option.orElse]
    exact simIn_code _ _ (fun w hw =>
      hU.code w (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_cons_of_mem _ hw))))
  · rw [hfr, show deepFuel = 99999 + 1 from rfl]
    simp only [simIn.go, simIn_code _ _ (fun w hw => hU.code w (List.mem_append_left _ hw)),
      Option.orElse]
    exact simIn_code _ _ (fun w hw => hU.code w (List.mem_append_right _ hw))
  · rw [hfr, show deepFuel = 99998 + 1 + 1 from rfl]
    simp only [simIn.go,
      simIn_code _ _ (fun w hw => hU.code w (List.mem_cons_of_mem _ (List.mem_append_left _ hw))),
      Option.orElse]
    exact simIn_code _ _ (fun w hw =>
      hU.code w (List.mem_cons_of_mem _ (List.mem_append_right _ hw)))

/-- The frames of a stack of the fragment above its unwinding are code frames and marks. -/
theorem stack_live {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    AllCode (s.frames.takeWhile (fun f => !isUnwind f)) := by
  rcases h.u with h | h | ⟨⟨r, ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, -, hU⟩⟩, -⟩, -⟩ |
      ⟨_, _, _, _, _, _, _, _, ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, -, hU⟩⟩, -⟩ |
      ⟨_, _, ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, -, hU⟩⟩, -⟩
  rotate_left 6
  · rw [hfr]; intro w hw; simp [List.takeWhile, isUnwind] at hw
  · rw [hfr]; intro w hw
    simp only [List.takeWhile, isUnwind, Bool.not_false, Bool.not_true, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    subst hw; exact .inl ⟨g, rfl⟩
  · exact live_shape (stack_code (.inl h))
  · exact live_shape (stack_code (.inr h))
  · rw [hfr]; intro w hw; simp [List.takeWhile, isUnwind] at hw
  · rw [hfr]; intro w hw
    simp only [List.takeWhile, isUnwind, Bool.not_false, Bool.not_true, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    subst hw; exact .inl ⟨g, rfl⟩
  · rw [hfr]; intro w hw; simp [List.takeWhile, isUnwind] at hw
  · rw [hfr]; intro w hw
    simp only [List.takeWhile, isUnwind, Bool.not_false, Bool.not_true, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    subst hw; exact .inl ⟨g, rfl⟩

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
        (by simp [tick, hO.tasks, hO.cur]) (by rw [hO.ok.1]; rfl) (.inl hO.ok.2.2.2.2)
        (fun h => by rw [hO.ok.2.1] at h; cases h)
        (hO.scopes.of_view rfl) ?_
        (others_nil (taskFrames_one (s := tick s) hO.tasks hO.cur))
        (fun ⟨⟨h0, _⟩, ha⟩ => hNS.not_at h0 ha) (fun _ => hO.ok.2.1)) ?_
      · intro i x hx
        simp only [tick, hO.tasks] at hx
        have hx' : x = t := by
          rcases i with _ | i
          · simpa using hx.symm
          · simp at hx
        rw [hx', hst]; intro e; cases e
      · rintro _ s' (⟨⟨hS', hc⟩, -⟩ | ⟨hEn, -⟩ | ⟨W, ms, t', hW, ht', rfl, hv⟩ |
          ⟨sid, sc, -, -, -, -, hsc, -, hnd, -⟩ | ⟨⟨h0, hat⟩, -⟩)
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
            hev.2.2.2.2.2.2.2.trans hO.expired, fun w q hq => hO.queues w q (hev.2.1 ▸ hq),
            hev.2.1 ▸ hO.qsize, hev.2.2.2.1.trans hO.timers,
            hO.scopes.congr hev.2.2.2.2.1 (Nat.le_of_eq (by rw [htk]; simp [tick, hO.tasks]))⟩
          · rw [htk]; simp [tick, hO.tasks, hO.cur]
          · obtain ⟨h1, h2, h3, h4, h5⟩ := hO.ok
            exact ⟨h1, h2, h3, h4, h5⟩
  · -- The task is preempted: it goes back to its run queue.
    unfold quantumRound enqueue taskOf setTask simOf framesOf simIn
    have h0 : (#[t] : Array Weft.Sem.Task)[0]? = some t := rfl
    have hsim := stack_sim hS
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
        (hrt := by simp [RootOf, hO.tasks, hO.cur]) (hx := by simp [hO.expired]), Or.inl rfl⟩⟩
    · intro x hx
      rcases hcode x (List.mem_reverse.mp hx) with
        ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ | ⟨id, th, rfl⟩ <;> try rfl
      scope_none hO.scopes

/-- The timer of a `sleep` woke the task (M10 part 1): the task is ready and
suspended with the value `()`, and its stack waits for the result of `sleep`. -/
def WokenC (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ t : Weft.Sem.Task, s.tasks = #[t] ∧ t.handle = .live ∧ t.cancel = false ∧
    t.wake = some .unit ∧ t.sim = none ∧ t.scope = none ∧ t.st = .ready ∧
    t.suspended = true ∧ s.cur = 0 ∧ s.sims = #[] ∧ s.expired = [] ∧ QAll0 s ∧
    0 < s.queues.size ∧ s.timers = [] ∧ ScopesOk s ∧ SleepInv env tys B ann s

/-- The woken task is the only entry of the run queues. -/
def Woken (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  WokenC env tys B ann s ∧ QOne s

/-- The frames of a stack that waits for the result of `sleep` are code frames. -/
theorem sleep_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv env tys B ann s) :
    AllCode s.frames :=
  sleepInv0_code h.1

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
      rcases hcode x ((List.takeWhile_sublist _).subset (List.mem_reverse.mp hx)) with
        ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ | ⟨id, th, rfl⟩ <;> try rfl
      scope_none hso
  suffices hd : Safe (deliver env .unit) S2 fun _ s' => InQ env tys B ann s' by
    unfold Safe at hd ⊢; rw [e]; exact hd
  have hW2 : SleepInv env tys B ann S2 := sleepInv_congr hW rfl rfl rfl rfl rfl
    ⟨rfl, fun k r h => ⟨r, h, contSame_refl r⟩,
      by rw [taskFrames_size_one (s := S2) rfl hcur, taskFrames_size_one (by simp [ht]) hcur]⟩
    (Nat.le_refl _) (ScopesKeep.of_eqT (by first | rfl | simp [S2]) (by first | rfl | simp [S2])
      (.of_scopes (by simp [S2, t2, ht])))
    (.inl (by simp [RootOf, S2, t2, ht, hcur]))
  refine safe_mono _ _ _ _ (sleep_wake env tys B ann hP S2 hW2
    (others_nil (taskFrames_size_one (s := S2) rfl hcur))) ?_
  rintro _ s' ⟨⟨⟨⟨h0, hnf⟩, hc⟩, -⟩, -⟩
  have hv := hc.1
  simp only [schedView, Prod.mk.injEq] at hv
  obtain ⟨hvt, hvc, hvq, hvs, hvtm, -, -, -, hve⟩ := hv
  refine ⟨fun w q hq => hqe w q (hvq ▸ hq), t2,
    ⟨hvt, ⟨h1, h2, rfl, h4, h5⟩, hvc.trans hcur, hvs.trans hsims, hve.trans hexp,
      fun w q hq => hQ w q (hvq ▸ hq), hvq ▸ hqs, hvtm.trans htm,
      ScopesOk.of_view hc.1 (hso.congr rfl (by simp [S2, ht]))⟩, .inl ⟨rfl, .inl ⟨h0, hnf⟩, ?_⟩⟩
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
      sleepInv_congr hW rfl rfl rfl rfl rfl ⟨rfl, fun k r h => ⟨r, h, contSame_refl r⟩, rfl⟩
        (Nat.le_refl _) (ScopesKeep.of_eq rfl rfl)⟩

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
    (hc : AllCode S.frames) (hcur : S.cur = 0) :
    StateT.run (ExceptT.run fireTimers) S = (.ok (), wokeState S tb) := by
  have hsm := simIn_code deepFuel S.frames hc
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
    (hO : One W t) (hqe : QEmpty W) (hW : SleepInv env tys B ann W) :
    Woken env tys B ann (wokeState { sleptState W t.waitSeq ms with now := n }
      { t with st := .blocked, wait := some .sleep, suspended := true }) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hO.ok
  obtain ⟨hq, hq1⟩ := enqueue_qe W hqe hO.qsize t.worker
  refine ⟨⟨_, rfl, h1, h2, rfl, h4, h5, rfl, rfl, hO.cur, hO.sims, hO.expired, hq,
    by simpa [wokeState, sleptState] using hO.qsize, rfl,
    hO.scopes.congr rfl (by simp [wokeState, sleptState, hO.tasks]),
    sleepInv_congr hW rfl rfl rfl rfl rfl ⟨rfl, fun k r h => ⟨r, h, contSame_refl r⟩,
      by rw [taskFrames_size_one (by simp [wokeState, sleptState, hO.tasks])
        (by simp [wokeState, sleptState, hO.cur]), taskFrames_size_one (by simp [hO.tasks]) hO.cur]⟩
      (Nat.le_refl _) (ScopesKeep.of_eqT (by first | rfl | simp [wokeState, sleptState])
        (by first | rfl | simp [wokeState, sleptState])
        (.of_scopes (by simp [wokeState, sleptState, hO.tasks])))
      (.inl (by simp [RootOf, wokeState, sleptState, hO.tasks, hO.cur]))⟩, hq1⟩

/-- A round of the scheduler while the task sleeps: no task is in a run queue, so the
scheduler moves the clock to the timer, and the timer wakes the task. -/
theorem sched_asleep (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (fuel : Nat) (W : State) (ms : Nat) (t : Weft.Sem.Task)
    (hO : One W t) (hqe : QEmpty W) (hW : SleepInv env tys B ann W) :
    Safe (schedRound env fuel) (sleptState W t.waitSeq ms) fun r s' =>
      r = false ∧ Woken env tys B ann s' := by
  have hcand : candidates W.queues = [] := by
    simp only [candidates, List.filterMap_eq_nil_iff, List.mem_range]
    intro w hw
    rw [Array.getElem?_eq_getElem hw, hqe w _ (Array.getElem?_eq_getElem hw)]
    rfl
  have hc := sleep_code hW
  have hb : (TState.blocked == TState.done) = false := rfl
  have hst : ({ t with st := .blocked, wait := some .sleep, suspended := true } : Weft.Sem.Task).st
    = .blocked := rfl
  have hsim : ({ t with st := .blocked, wait := some .sleep, suspended := true } : Weft.Sem.Task).sim
    = none := hO.ok.2.2.2.1
  unfold schedRound isDone pick advanceToNextTimer
  simp only [Safe, run_bind, run_get, sleptState, hO.timers, insTimer_nil, hO.tasks, hO.cur, modify_one, get0_one, hcand,
    hO.sims, Option.map_some, Option.getD_some, run_pure, hb, Bool.false_eq_true, ↓reduceIte,
    List.length_nil, List.size_toArray, List.range_zero, List.filter_nil, Nat.add_zero,
    beq_self_eq_true]
  by_cases hlt : W.now + ms > W.now
  · simp only [hlt, ↓reduceIte, run_bind, run_modify]
    have e := run_fireTimers_wake { sleptState W t.waitSeq ms with now := W.now + ms }
      (W.now + ms) (W.timerSeq + 1) _ (by simp [sleptState, hO.cur, hO.timers]) (Nat.le_refl _)
      (by simp [sleptState, hO.tasks, hO.cur, hO.timers]) hst hsim hc hO.cur
    simp only [sleptState, hO.timers, insTimer_nil, hO.tasks, hO.cur, hO.sims, modify_one] at e
    rw [e]
    simp only [run_pure, ↓reduceIte]
    have hw := woken_woke env tys B ann W ms (W.now + ms) t hO hqe hW
    simp only [sleptState, hO.timers, insTimer_nil, hO.tasks, hO.cur, hO.sims, modify_one] at hw
    exact ⟨trivial, hw⟩
  · simp only [hlt, ↓reduceIte, run_bind]
    have e := run_fireTimers_wake (sleptState W t.waitSeq ms)
      (W.now + ms) (W.timerSeq + 1) _ (by simp [sleptState, hO.cur, hO.timers]) (by simp [sleptState, hO.timers]; omega)
      (by simp [sleptState, hO.tasks, hO.cur, hO.timers]) hst hsim hc hO.cur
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
      (entryC cb) (entryI cb) := by
  let G := entryFrame b cb henv (argCells cb [] s)
  let S := mainState b cb henv s
  have hP := slotInv_args (F := NoLin) (s0 := s) (n := cb.locals.size) (Q := ArgQ tys cb)
    ((parsOf cb).zip []) (fun x hx => by simp at hx) _ (slotInv_init NoLin s _ _ hks hown.csz)
  have hsz : (argCells cb [] s).1.size = cb.locals.size := argCells_size cb [] s
  have hP2 := slotInv_step hP cb.ret .moved (by rw [argCells] at hsz; rw [hsz]; exact he.ret)
    noLin_moved (Or.inl ⟨rfl, rfl⟩)
  have hSh : S.heap = (allocState (argCells cb [] s).2 .moved).heap := rfl
  have hSk : S.kept = (allocState (argCells cb [] s).2 .moved).kept := rfl
  have hGc : G.cells = (argCells cb [] s).1.set! cb.ret (some (argCells cb [] s).2.heap.size) := rfl
  have hcell : ∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → s.heap.size ≤ a ∧
      ∃ v, S.heap[a]? = some (some v) ∧ NoLin v ∧ ArgQ tys cb l v := by
    intro l a h; rw [hGc] at h; rw [hSh]; exact hP2.cell l a h
  have hhas : ∀ l, (entryC cb).has l = true → ∃ a, G.cells[l]? = some (some a) := by
    intro l hl
    have hlt : l < cb.locals.size := size_entryC cb ▸ has_lt hl
    rw [hGc, cells_set _ _ _ _ (by rw [hsz]; exact he.ret)]
    by_cases e : cb.ret = l
    · simp [e]
    · simp only [e, ↓reduceIte]
      rcases entry_has env b cb he.base l hl with hp | hp
      · have h0 : parsOf cb = [] := List.length_eq_zero_iff.mp hlen
        simp [h0] at hp
      · exact absurd hp.symm e
  refine ⟨⟨_, rfl⟩, envOk_entry _ _ #[] he.base (argCells_param cb [] s) (by rw [hsz]; exact he.ret), ?_, ?_, hhas, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ h => nomatch h⟩
  · intro l a h
    obtain ⟨hge, v, hv, hf, -⟩ := hcell l a h
    refine ⟨.inl ?_, v, hv, .inl hf⟩
    rw [hSk]
    exact hP2.newk a hge
  · intro l₁ l₂ a h₁ h₂; rw [hGc] at h₁ h₂; exact hP2.distinct l₁ l₂ a h₁ h₂
  · intro l hl _ _ _ _ _ _ _ _
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, hv, -, hq⟩ := hcell l a ha
    rcases hq with hq | ⟨k, hk, hvk⟩
    · exact absurd hq.1 hne
    · exact ⟨a, v, k, ha, hv, hk, hvk⟩
  · intro l hl hr
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, -, -, hq⟩ := hcell l a ha
    rcases hq with hq | ⟨k, hk, -⟩
    · exact absurd hq.1 hne
    · rw [refKindOf_of_kind hk] at hr; cases hr
  · rw [hSk, hSh]; exact hP2.ksz
  · show G.cells.size = _
    rw [hGc, size_entryI]; simp [hsz]
  · rw [size_entryC, size_entryI]
  · have hcS : ∀ a, IsCell S a → IsCell s a ∨ s.heap.size ≤ a := by
      intro a ha
      rcases ha with ⟨w, hw, x, hx⟩ | hk
      rotate_left
      · exact Or.inl (isCell_cont ((calm_argCells cb [] s).conts.eq_right rfl) hk)
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (hcell x a ((cellOf_code G x a).mp hx)).1
      · refine Or.inl (.inl ⟨w, ?_, x, hx⟩)
        have : (allocState (argCells cb [] s).2 .moved).frames = s.frames := by
          simp only [allocState]; exact hP2.frames
        rw [this] at hw; exact hw
    refine own_extend hown (by rw [hSh]; exact hP2.hsz) (fun a ha => by
        rw [hSh, hSk]; exact hP2.old a ha)
      (fun a ha v hv => by rw [hSh] at hv; exact (hP2.newflat a ha v hv).flat) hcS (fun a ha => ?_)
      (fun a ha => hP2.oldc a ha) hP2.csz
      (fun a n _ hge hn => by
        have hA : (argCells cb [] s).2 = s := by simp [argCells]
        rw [hSh, cellId_alloc _ _ rfl, hA] at hn
        simp [cellId, Array.getElem?_eq_none hge] at hn)
      (by
        have hA : (argCells cb [] s).2 = s := by simp [argCells]
        show s.lins.size ≤ (allocState (argCells cb [] s).2 .moved).lins.size
        rw [hA]; exact Nat.le_refl _)
    by_cases hlt : a < s.heap.size
    · rcases hcS a ha with hc | hc
      · rw [show S.capture.getD a false = s.capture.getD a false from hP2.oldc a hlt]
        exact hown.capC a hc
      · exact absurd hc (Nat.not_le_of_lt hlt)
    · exact hP2.newc a (Nat.le_of_not_lt hlt)
  · intro l hl hv0
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, -, -, hq⟩ := hcell l a ha
    rcases hq with hq | ⟨k, hk, -⟩
    · exact absurd hq.1 hne
    · rw [vecOf_of_kind hk] at hv0; cases hv0
  · intro l hl hv0
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, -, -, hq⟩ := hcell l a ha
    rcases hq with hq | ⟨k, hk, -⟩
    · exact absurd hq.1 hne
    · rw [vrefOf_of_kind hk] at hv0; cases hv0
  · intro l k hl hv0
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, -, -, hq⟩ := hcell l a ha
    rcases hq with hq | ⟨k', hk, -⟩
    · exact absurd hq.1 hne
    · rw [ownOf_of_kind hk] at hv0; cases hv0
  · intro l hl hv0
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, -, -, hq⟩ := hcell l a ha
    rcases hq with hq | ⟨k', hk, -⟩
    · exact absurd hq.1 hne
    · rw [fnOf_of_kind hk] at hv0; cases hv0
  · intro l hl hv0
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, -, -, hq⟩ := hcell l a ha
    rcases hq with hq | ⟨k', hk, -⟩
    · exact absurd hq.1 hne
    · rw [kontOf_of_kind hk] at hv0; cases hv0
  · intro l hl hv0
    obtain ⟨hne, hc⟩ := entryI_has cb l hl
    obtain ⟨a, ha⟩ := hhas l hc
    obtain ⟨-, v, -, -, hq⟩ := hcell l a ha
    rcases hq with hq | ⟨k', hk, -⟩
    · exact absurd hq.1 hne
    · rw [scpOf_of_kind hk] at hv0; cases hv0
  · refine ⟨fun l hl hv0 => ?_, fun l a t hv0 ha hat => ?_, fun l a t hv0 ha hat => ?_,
      fun l a t hv0 ha hat => ?_⟩
    · obtain ⟨hne, hc⟩ := entryI_has cb l hl
      obtain ⟨a, ha⟩ := hhas l hc
      obtain ⟨-, v, -, -, hq⟩ := hcell l a ha
      rcases hq with hq | ⟨k', hk, -⟩
      · exact absurd hq.1 hne
      · rw [tskOf_of_kind hk] at hv0; cases hv0
    · obtain ⟨-, v, hv, -, hq⟩ := hcell l a ha
      rcases hq with ⟨-, rfl⟩ | ⟨k', hk, -⟩
      · rw [hv] at hat; cases hat
      · rw [tskOf_of_kind hk] at hv0; cases hv0
    · obtain ⟨-, v, hv, -, hq⟩ := hcell l a ha
      rcases hq with ⟨-, rfl⟩ | ⟨k', hk, -⟩
      · rw [hv] at hat; cases hat; exact .inl flat_moved
      · rw [tskOf_of_kind hk] at hv0; cases hv0
    · obtain ⟨-, v, hv, -, hq⟩ := hcell l a ha
      rcases hq with ⟨-, rfl⟩ | ⟨k', hk, -⟩
      · rw [hv] at hat; cases hat
      · rw [tskOf_of_kind hk] at hv0; cases hv0

/-- `enqueue 0` with one task in no simulation puts task 0 in a run queue. -/
theorem enqueue_one (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (s : State) (t : Weft.Sem.Task)
    (ht : s.tasks = #[t]) (hok : TaskOk t) (hst : t.st = .ready) (hc : s.cur = 0)
    (hsims : s.sims = #[]) (hexp : s.expired = []) (hQ : QEmpty s) (hqs : 0 < s.queues.size)
    (htm : s.timers = []) (hso : ScopesOk s)
    (hS : StackInv env tys B ann s) :
    Safe (enqueue 0) s fun _ s' => Queued env tys B ann s' := by
  have hsim := stack_sim hS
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
      (by rw [taskFrames_size_one (by simp) (by simp [hc]), taskFrames_size_one (by simp [ht]) hc]))⟩,
    hq1⟩

end Weft.Safety
