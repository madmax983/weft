/-
Weft Track M, stage M10 part 2 (step 2c): the state of a task that does not run, and
the frame rule for its stack.

A task that does not run has the state after `switchTo i` (`swState s i`): the frames
of the running task go to its task record, and the frames of task `i` are the stack.
The cells of `swState s i` are the cells of `s`. A step of the running task keeps the
stack invariant of each other task (`stackInv0_sw`): its cells keep their values
(`OthersKept`), and the rest of the state keeps the facts that the frames need
(`BgKeep`).
-/
import Weft.Safety.Stack

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The task records after the running task stores its frames. -/
def swTasks (s : State) : Array Weft.Sem.Task :=
  s.tasks.modify s.cur fun x => { x with frames := s.frames }

/-- The state after `switchTo i` from the running task `s.cur` (M10 part 2). -/
def swState (s : State) (i : Nat) : State :=
  { s with tasks := swTasks s, cur := i, frames := (((swTasks s)[i]?).map (·.frames)).getD [] }

/-- In the view of a task, the record of the task has the frames of the stack: the
bottom frame of the record is the bottom frame of the stack (M10 part 3, step 3f). -/
theorem rootOf_sw (s : State) (i : Nat) : RootOf (swState s i) = lastBody (swState s i).frames := by
  unfold RootOf swState
  cases (swTasks s)[i]? <;> simp [lastBody]

/-- The views of task `i` keep the scopes when the state keeps them. -/
theorem ScopesKeep.sw {s s' : State} (h : ScopesKeep s s') (i : Nat) :
    ScopesKeep (swState s i) (swState s' i) :=
  ⟨h.1, rfl, h.2.2.1, fun t x hx => by
    simp only [swState, swTasks, Array.getElem?_modify] at hx ⊢
    rw [h.2.1]
    by_cases e : s.cur = t
    · simp only [e, ↓reduceIte] at hx ⊢
      cases h0 : s.tasks[t]? with
      | none => rw [h0] at hx; cases hx
      | some x0 =>
        rw [h0] at hx; simp only [Option.map_some, Option.some.injEq] at hx; subst hx
        obtain ⟨x1, e1, o1⟩ := h.2.2.2 t x0 h0
        rw [e1]; exact ⟨_, rfl, o1⟩
    · simp only [e, ↓reduceIte] at hx ⊢
      exact h.2.2.2 t x hx⟩

/-- `switchTo i` to an other task gives `swState s i`. -/
theorem run_switchTo (s : State) (i : Nat) (hi : i ≠ s.cur) :
    StateT.run (ExceptT.run (switchTo i)) s = (.ok (), swState s i) := by
  unfold switchTo
  simp only [run_bind, run_get, beq_iff_eq, hi, ↓reduceIte]
  rfl

theorem swTasks_get (s : State) (j : Nat) :
    (swTasks s)[j]? =
      if s.cur = j then (s.tasks[j]?).map (fun x => { x with frames := s.frames }) else s.tasks[j]? :=
  Array.getElem?_modify

theorem swTasks_size (s : State) : (swTasks s).size = s.tasks.size := by
  simp [swTasks]

/-- The frames of the tasks that do not run, by task. -/
theorem mem_stackFrames {s : State} {w : SFrame} :
    w ∈ stackFrames s ↔ ∃ j, j ≠ s.cur ∧ ∃ t, s.tasks[j]? = some t ∧ w ∈ flatU t.frames := by
  unfold stackFrames
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨j, -, hw⟩
    by_cases e : j = s.cur
    · simp [e] at hw
    · simp only [e, ↓reduceIte] at hw
      cases ht : s.tasks[j]? with
      | none => simp [ht] at hw
      | some t => exact ⟨j, e, t, ht, by simpa [ht] using hw⟩
  · rintro ⟨j, e, t, ht, hw⟩
    exact ⟨j, lt_of_getElem? ht, by simp [e, ht, hw]⟩

/-- The frames of the tasks that do not run, by task, and their fresh records (U5g.3). -/
theorem mem_otherTaskFrames {s : State} {w : SFrame} :
    w ∈ otherTaskFrames s ↔ (∃ j, j ≠ s.cur ∧ ∃ t, s.tasks[j]? = some t ∧ w ∈ flatU t.frames) ∨
      w ∈ heldFrames s := by
  unfold otherTaskFrames
  rw [List.mem_append, mem_stackFrames]

/-- The frames of the other tasks, by task, the templates (stage MM) and the fresh records
of the other tasks (U5g.3). -/
theorem mem_taskFrames_held {s : State} {w : SFrame} (h : w ∈ heldFrames s) : w ∈ taskFrames s :=
  List.mem_append_left _ (List.mem_append_right _ h)

/-- A cell of a frame of a fresh record is a cell of the state (U5g.3). -/
theorem isCell_of_cont_held {s : State} {w : SFrame} {l : LocalId} {a : Addr}
    (h : w ∈ contFrames s ∨ w ∈ heldFrames s) (hl : w.cellOf l = some a) : IsCell s a := by
  rcases h with h | h
  · exact .inr ⟨w, List.mem_append_left _ h, l, hl⟩
  · exact .inr ⟨w, List.mem_append_right _ (mem_taskFrames_held h), l, hl⟩

theorem mem_taskFrames {s : State} {w : SFrame} :
    w ∈ taskFrames s ↔ (∃ j, j ≠ s.cur ∧ ∃ t, s.tasks[j]? = some t ∧ w ∈ flatU t.frames) ∨
      w ∈ templFrames s ∨ w ∈ heldFrames s := by
  unfold taskFrames
  rw [List.mem_append, mem_otherTaskFrames]
  constructor
  · rintro ((h | h) | h)
    · exact .inl h
    · exact .inr (.inr h)
    · exact .inr (.inl h)
  · rintro (h | h | h)
    · exact .inl (.inl h)
    · exact .inr h
    · exact .inl (.inr h)

/-- The frames of task `i ≠ s.cur` are frames of the other tasks. -/
theorem task_mem_taskFrames {s : State} {i : Nat} {t : Weft.Sem.Task} {w : SFrame}
    (hi : i ≠ s.cur) (ht : s.tasks[i]? = some t) (hw : w ∈ flatU t.frames) : w ∈ taskFrames s :=
  mem_taskFrames.mpr (.inl ⟨i, hi, t, ht, hw⟩)

/-- The stack of `swState s i` is the frame list of task `i`. -/
theorem swState_frames (s : State) {i : Nat} (hi : i ≠ s.cur) :
    (swState s i).frames = ((s.tasks[i]?).map (·.frames)).getD [] := by
  show (((swTasks s)[i]?).map (·.frames)).getD [] = _
  rw [swTasks_get]
  simp [Ne.symm hi]

/-- The frames of `swState s i` and of its parked parts are the frames of `s` and of its
parked parts. -/
theorem mem_sw {s : State} {i : Nat} (hi : i ≠ s.cur) (hc : s.cur < s.tasks.size)
    {w : SFrame} : w ∈ flatU (swState s i).frames ++ parkFrames (swState s i) ↔
      w ∈ flatU s.frames ++ parkFrames s := by
  have hch : ∀ w, w ∈ contFrames (swState s i) ∨ w ∈ heldFrames (swState s i) ↔
      w ∈ contFrames s ∨ w ∈ heldFrames s := fun w => by
    rw [mem_cont_held, mem_cont_held]; rfl
  have htf : templFrames (swState s i) = templFrames s := rfl
  unfold parkFrames
  rw [swState_frames s hi]
  simp only [List.mem_append, mem_taskFrames, htf]
  have hsw : ∀ j, (swState s i).tasks[j]? =
      if s.cur = j then (s.tasks[j]?).map (fun x => { x with frames := s.frames }) else s.tasks[j]? :=
    swTasks_get s
  have hcur : (swState s i).cur = i := rfl
  rw [hcur]
  obtain ⟨tc, htc⟩ : ∃ t, s.tasks[s.cur]? = some t := ⟨_, Array.getElem?_eq_getElem hc⟩
  have hCH : ∀ w, w ∈ contFrames s ∨ w ∈ heldFrames s →
      w ∈ contFrames s ∨ (∃ j, j ≠ s.cur ∧ ∃ t, s.tasks[j]? = some t ∧ w ∈ flatU t.frames) ∨
        w ∈ templFrames s ∨ w ∈ heldFrames s := fun w h => by
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
  have hCH' : ∀ w, w ∈ contFrames (swState s i) ∨ w ∈ heldFrames (swState s i) →
      w ∈ contFrames (swState s i) ∨ (∃ j, j ≠ i ∧ ∃ t, (swState s i).tasks[j]? = some t ∧
        w ∈ flatU t.frames) ∨ w ∈ templFrames s ∨ w ∈ heldFrames (swState s i) := fun w h => by
    rcases h with h | h
    · exact .inl h
    · exact .inr (.inr (.inr h))
  constructor
  · rintro (hw | hw | ⟨j, hj, t, ht, hw⟩ | hw | hw)
    · cases hti : s.tasks[i]? with
      | none => rw [hti] at hw; cases hw
      | some t => rw [hti] at hw; exact .inr (.inr (.inl ⟨i, hi, t, hti, hw⟩))
    · exact .inr (hCH w ((hch w).mp (.inl hw)))
    · rw [hsw j] at ht
      by_cases e : s.cur = j
      · subst e
        simp only [↓reduceIte, htc, Option.map_some, Option.some.injEq] at ht
        subst ht; exact .inl hw
      · simp only [e, ↓reduceIte] at ht; exact .inr (.inr (.inl ⟨j, Ne.symm e, t, ht, hw⟩))
    · exact .inr (.inr (.inr (.inl hw)))
    · exact .inr (hCH w ((hch w).mp (.inr hw)))
  · rintro (hw | hw | ⟨j, hj, t, ht, hw⟩ | hw | hw)
    · refine .inr (.inr (.inl ⟨s.cur, Ne.symm hi, { tc with frames := s.frames }, ?_, hw⟩))
      rw [hsw]; simp only [↓reduceIte, htc, Option.map_some]
    · exact .inr (hCH' w ((hch w).mpr (.inl hw)))
    · by_cases e : j = i
      · subst e; exact .inl (by rw [ht]; exact hw)
      · refine .inr (.inr (.inl ⟨j, e, t, ?_, hw⟩))
        rw [hsw]; simp only [Ne.symm hj, ↓reduceIte]; exact ht
    · exact .inr (.inr (.inr (.inl hw)))
    · exact .inr (hCH' w ((hch w).mpr (.inr hw)))

/-- The cells of a state with the frames of its unwindings (U5b.2a). -/
def IsCellF (s : State) (a : Addr) : Prop := IsCell { s with frames := flatU s.frames } a

/-- `OwnInv` of the state with the frames of its unwindings (U5b.2a). -/
def OwnInvF (s : State) : Prop := OwnInv { s with frames := flatU s.frames }

/-- `Others` of the state with the frames of its unwindings (U5b.2a). -/
def OthersF (s : State) : Prop := Others { s with frames := flatU s.frames }

/-- The cells of `swState s i` are the cells of `s`, with the frames of the
unwindings. -/
theorem isCell_sw {s : State} {i : Nat} (hi : i ≠ s.cur) (hc : s.cur < s.tasks.size) {a : Addr} :
    IsCellF (swState s i) a ↔ IsCellF s a := by
  have h : ∀ s : State, IsCellF s a ↔
      ∃ w ∈ flatU s.frames ++ parkFrames s, ∃ l, w.cellOf l = some a :=
    fun s => by
      unfold IsCellF IsCell
      constructor
      · rintro (⟨w, hw, h⟩ | ⟨w, hw, h⟩)
        · exact ⟨w, List.mem_append_left _ hw, h⟩
        · exact ⟨w, List.mem_append_right _ hw, h⟩
      · rintro ⟨w, hw, h⟩
        rcases List.mem_append.mp hw with hw | hw
        · exact .inl ⟨w, hw, h⟩
        · exact .inr ⟨w, hw, h⟩
  rw [h, h]
  constructor
  · rintro ⟨w, hw, h⟩; exact ⟨w, (mem_sw hi hc).mp hw, h⟩
  · rintro ⟨w, hw, h⟩; exact ⟨w, (mem_sw hi hc).mpr hw, h⟩

/-- The frames of a stack with `StackInv0` are code frames and marks, or they have the
shape of the stack of an `on abort` function (U5f.2b). -/
theorem stackInv0_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv0 env tys B ann s) :
    AllCode s.frames ∨ OnAbShape env s.frames := by
  obtain ⟨f, ws, _, hfr, -, -, -, -, hc, -⟩ := h
  rw [hfr]
  exact chain_code' f ws hc

/-- Each `sim` mark of a stack of the fragment names a simulation (stage S). -/
theorem stackInv0_simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv0 env tys B ann s) :
    SimBD s.sims.size s.frames := by
  obtain ⟨f, ws, _, hfr, -, -, -, -, hc, -⟩ := h
  rw [hfr]
  refine simBD_cons ?_ rfl (chain_simB _ ws _ _ (Nat.le_refl _) hc)
  intro _ _ e; cases e

/-- No frame of a stack of the fragment is a `sim` mark when the state has no simulation (stage S). -/
theorem stackInv0_noSim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (hz : s.sims.size = 0) (h : StackInv0 env tys B ann s) :
    NoSimD s.frames := by
  obtain ⟨f, ws, _, hfr, -, -, -, -, hc, -⟩ := h
  rw [hfr]
  refine noSimD_cons ?_ rfl (chain_noSim hz _ ws _ _ (Nat.le_refl _) hc)
  intro _ _ e; cases e

/-- The frames of each unwinding of a stack are code frames and marks (U5f.2b). -/
def UnwFlat (fs : List SFrame) : Prop :=
  ∀ W ab af p k, SFrame.unwind W ab af p k ∈ fs → AllCode W

theorem AllCode.flat {fs : List SFrame} (h : AllCode fs) : UnwFlat fs := by
  intro W ab af p k hw
  rcases h _ hw with ⟨_, h⟩ | ⟨_, _, _, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ |
    ⟨_, _, _, h⟩ <;> cases h

theorem OnAbShape.flat {env : Env} {fs : List SFrame} (h : OnAbShape env fs) : UnwFlat fs := by
  obtain ⟨f, W, ab, af, p, k, rest, rfl, hW, hr, -⟩ := h
  intro W' ab' af' p' k' hw
  rcases List.mem_cons.mp hw with h | hw
  · cases h
  rcases List.mem_cons.mp hw with h | hw
  · cases h; exact hW
  · exact hr.unw _ _ _ _ _ hw

theorem stackInv0_flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv0 env tys B ann s) :
    UnwFlat s.frames :=
  (stackInv0_code h).elim AllCode.flat OnAbShape.flat

theorem IsCell.toF {s : State} {a : Addr} (h : IsCell s a) : IsCellF s a := by
  rcases h with ⟨w, hw, h⟩ | h
  · exact .inl ⟨w, mem_flatU_self hw, h⟩
  · exact .inr h

theorem IsCellF.of_noUnwind {s : State} {a : Addr} (h : IsCellF s a)
    (hn : ∀ w ∈ s.frames, isUnwind w = false) : IsCell s a := by
  unfold IsCellF at h; rw [flatU_of_noUnwind hn] at h; exact h

/-- A cell of a frame of an unwinding of a stack with `UnwFlat` is a cell of the
unwinding frame, so `IsCellF` is `IsCell` (U5f.2b). -/
theorem IsCellF.of_flat {s : State} {a : Addr} (h : IsCellF s a) (hn : UnwFlat s.frames) :
    IsCell s a := by
  rcases h with ⟨w, hw, l, ha⟩ | h
  · rcases mem_flatU.mp hw with hw | ⟨W, ab, af, p, k, hu, hwW⟩
    · exact .inl ⟨w, hw, l, ha⟩
    · rcases hn W ab af p k hu w hwW with ⟨g, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · obtain ⟨l', hl'⟩ := cellOf_unwind_of_mem (ab := ab) (af := af) (p := p) (k := k) hwW ha
        exact .inl ⟨_, hu, l', hl'⟩
      all_goals simp [SFrame.cellOf] at ha
  · exact .inr h

/-- `OwnInvF` of `s` gives `OwnInvF` of `swState s i`: the cells are the same. -/
theorem own_sw {s : State} {i : Nat} (hi : i ≠ s.cur) (hc : s.cur < s.tasks.size)
    (h : OwnInvF s) : OwnInvF (swState s i) :=
  own_cells h rfl rfl rfl (fun _ ha => .inl ((isCell_sw hi hc).mp ha)) (linsUp_of_eq rfl)

/-- With no unwinding on the stack, `OwnInvF` is `OwnInv`. -/
theorem OwnInvF.of_noUnwind {s : State} (h : OwnInvF s) (hn : ∀ w ∈ s.frames, isUnwind w = false) :
    OwnInv s := by
  unfold OwnInvF at h; rw [flatU_of_noUnwind hn] at h; exact h

theorem OwnInvF.of_own {s : State} (h : OwnInv s) (hn : ∀ w ∈ s.frames, isUnwind w = false) :
    OwnInvF s := by
  unfold OwnInvF; rw [flatU_of_noUnwind hn]; exact h

/-- With `UnwFlat`, `OwnInvF` gives `OwnInv` (U5f.2b). -/
theorem OwnInvF.of_flat {s : State} (h : OwnInvF s) (_hn : UnwFlat s.frames) : OwnInv s :=
  own_cells h rfl rfl rfl (fun a ha => .inl ((IsCell.toF ha)))

/-- With `UnwFlat`, `OwnInv` gives `OwnInvF` (U5f.2b). -/
theorem OwnInvF.of_own' {s : State} (h : OwnInv s) (hn : UnwFlat s.frames) : OwnInvF s :=
  own_cells h rfl rfl rfl (fun a ha => .inl (IsCellF.of_flat ha hn))

/-- Code frames and marks have no unwinding. -/
theorem allCode_noU {fs : List SFrame} (hc : AllCode fs) : ∀ w ∈ fs, isUnwind w = false := by
  intro x hx
  rcases hc x hx with ⟨g, rfl⟩ | ⟨i, c, o, rfl⟩ | ⟨k, rfl⟩ | ⟨sid, rfl⟩ | ⟨id, th, rfl⟩ | ⟨si, so, rfl⟩ |
    ⟨sid, ts, h, rfl⟩ <;> rfl

/-- The frames of the stack of task `i ≠ s.cur` are frames of the other tasks. -/
theorem sw_mem_task {s : State} {i : Nat} (hi : i ≠ s.cur) {w : SFrame}
    (hw : w ∈ (swState s i).frames) : w ∈ taskFrames s := by
  rw [swState_frames _ hi] at hw
  cases ht : s.tasks[i]? with
  | none => rw [ht] at hw; cases hw
  | some t => rw [ht] at hw; exact task_mem_taskFrames hi ht (mem_flatU_self hw)

/-- A frame of the stack of task `i`, or of an unwinding in it, is a frame of another
task. -/
theorem sw_flat_task {s : State} {i : Nat} (hi : i ≠ s.cur) {w : SFrame}
    (hw : w ∈ flatU (swState s i).frames) : w ∈ taskFrames s := by
  rw [swState_frames _ hi] at hw
  cases ht : s.tasks[i]? with
  | none => rw [ht] at hw; cases hw
  | some t => rw [ht] at hw; exact task_mem_taskFrames hi ht hw

/-- A step that keeps the frames of task `i`, which does not run, keeps the cells of the
frames of task `i` (`OthersKept`). -/
theorem OthersKept.sw {s s' : State} {i : Nat} (hOK : OthersKept s s') (hi : i ≠ s.cur)
    (hi' : i ≠ s'.cur) (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames)) :
    ∀ w ∈ flatU (swState s i).frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ s'.kept.getD a false = s.kept.getD a false ∧ LinKeepAt s s' a := by
  intro w hw l a ha
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  obtain ⟨h1, h2, h3, -⟩ := hOK w (sw_flat_task hi hw) (sw_flat_task hi' (by rw [hfr]; exact hw)) l a ha
  exact ⟨h1, h2, h3⟩

/-- `OthersKept.sw` with the buffers of the cells (stage C2). -/
theorem OthersKept.swB {s s' : State} {i : Nat} (hOK : OthersKept s s') (hi : i ≠ s.cur)
    (hi' : i ≠ s'.cur) (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames)) :
    ∀ w ∈ flatU (swState s i).frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      ∀ y ∈ bufsAt s.heap a, s'.heap[y]? = s.heap[y]? := by
  intro w hw l a ha y hy
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  obtain ⟨-, -, -, h4⟩ := hOK w (sw_flat_task hi hw) (sw_flat_task hi' (by rw [hfr]; exact hw)) l a ha
  exact keeps_eq_of_bufV (h4 y hy) (bufV_of_mem_bufsAt hy)

/-- A step of the running task keeps the cells and the heap of the running task while
task `i` is a child of its `fork` (stage C2): the step is a wait at the `fork` or the
start of an interrupt there. -/
def ParKeep (i : Nat) (s s' : State) : Prop :=
  ∀ sid, ForkTopP i sid s.frames →
    (∃ sc : Weft.Sem.ScopeRec, s.scopes[sid]? = some sc ∧ sc.owner = s.cur ∧ i ∈ sc.children) →
    (∃ sid', ForkTopP i sid' s'.frames ∧
      ∃ sc : Weft.Sem.ScopeRec, s'.scopes[sid']? = some sc ∧ sc.owner = s'.cur ∧ i ∈ sc.children) ∧
    (∀ w ∈ flatU s.frames, ∀ (l : LocalId) (b : Addr), w.cellOf l = some b →
      ∃ w' ∈ flatU s'.frames, ∃ l' : LocalId, w'.cellOf l' = some b) ∧
    ∀ y, y < s.heap.size → s'.heap[y]? = s.heap[y]?

/-- Each task that does not run keeps its frames (stage C2). A new task can come. -/
def TasksFr (s s' : State) : Prop :=
  ∀ (k : Nat) (x : Weft.Sem.Task), k ≠ s.cur → s.tasks[k]? = some x →
    ∃ x', s'.tasks[k]? = some x' ∧ x'.frames = x.frames

theorem TasksFr.of_map {s s' : State}
    (h : ∀ k, k ≠ s.cur → (s'.tasks[k]?).map (·.frames) = (s.tasks[k]?).map (·.frames)) :
    TasksFr s s' := by
  intro k x hk hx
  have e := h k hk
  rw [hx] at e
  exact Option.map_eq_some_iff.mp e

/-- A step that keeps the stack and each old address of the heap keeps `ParKeep`. -/
theorem parKeep_of_same {s s' : State} {i : Nat} (hfr : s'.frames = s.frames)
    (hh : ∀ y, y < s.heap.size → s'.heap[y]? = s.heap[y]?) (hcur : s'.cur = s.cur)
    (hsg : ScopesGrow s s') : ParKeep i s s' := by
  intro sid hp ⟨sc, hsc, ho, hc⟩
  obtain ⟨sc', hsc', ho', hc'⟩ := hsg sid sc hsc
  exact ⟨⟨sid, hfr ▸ hp, sc', hsc', by rw [ho', ho, hcur], hc' _ hc⟩,
    fun w hw l b hb => ⟨w, hfr ▸ hw, l, hb⟩, hh⟩

/-- A stack with a code frame on top is not at a `fork` mark. -/
theorem parKeep_of_code {s s' : State} {i : Nat} {f : Frame} {fs : List SFrame}
    (h : s.frames = .code f :: fs) : ParKeep i s s' := by
  intro sid hp _
  rw [h] at hp
  cases hp

/-- `ParKeep` for each task that is not done (stage C2). -/
def ParKeepAll (s s' : State) : Prop :=
  ∀ (j : Nat) (t : Weft.Sem.Task), j ≠ s.cur → s.tasks[j]? = some t → t.st ≠ .done →
    ParKeep j s s'

theorem parKeepAll_of_same {s s' : State} (hfr : s'.frames = s.frames)
    (hh : ∀ y, y < s.heap.size → s'.heap[y]? = s.heap[y]?) (hcur : s'.cur = s.cur)
    (hsg : ScopesGrow s s') : ParKeepAll s s' :=
  fun _ _ _ _ _ => parKeep_of_same hfr hh hcur hsg

/-- A stack with no `fork` mark on top keeps `ParKeepAll` (stage C2). -/
theorem parKeepAll_of_not {s s' : State} (h : ∀ j sid, ¬ ForkTopP j sid s.frames) :
    ParKeepAll s s' :=
  fun j _ _ _ _ sid hp _ => absurd hp (h j sid)

/-- A stack with a code frame on top is not at a `fork` mark (stage C2). -/
theorem noForkTopP_code {fs ws : List SFrame} {f : Frame} (h : fs = .code f :: ws) :
    ∀ j sid, ¬ ForkTopP j sid fs := by
  intro j sid hp
  rw [h] at hp; cases hp

theorem parKeepAll_of_code {s s' : State} {f : Frame} {fs : List SFrame}
    (h : s.frames = .code f :: fs) : ParKeepAll s s' :=
  fun _ _ _ _ _ => parKeep_of_code h

/-- The default proof of `ParKeepAll`: the stack has a code frame on top. -/
syntax "par_keep" : tactic
macro_rules
  | `(tactic| par_keep) => `(tactic| exact parKeepAll_of_code (by assumption))

theorem StackInv0.own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S : State} (h : StackInv0 env tys B ann S) : OwnInv S := by
  obtain ⟨f, ws, bd, _, _, _, hat, _⟩ := h
  obtain ⟨_, _, _, _, _, _, _, _, hinv⟩ := hat.pos
  exact hinv.own

/-- `BufKeep` does not read the frames of its first state. -/
theorem BufKeep.ofFrames {X Y : State} {W : List SFrame} {b : Addr}
    (h : BufKeep { X with frames := W } Y b) : BufKeep X Y b := h

/-- In the view of task `i`, which does not run, a step of the running task keeps
`OthersHoldB` (stage C2). A cell of another task at its `fork` keeps its value and its
buffers: for the running task by `ParKeep`, and for a task that does not run by
`OthersKept`. -/
theorem othersHoldB_swW {s s' : State} {i : Nat} {W : List SFrame}
    (h : OwnInv { swState s i with frames := W })
    (hcur : s'.cur = s.cur) (hc' : s'.cur < s'.tasks.size)
    (htkA : TasksFr s s') (hOK : OthersKept s s') (hpar : ParKeep i s s')
    (hoth : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner ≠ s.cur →
      s'.scopes[x]? = some sc) :
    OthersHoldB (swState s i) (swState s' i) := by
  intro b hb
  have hbc : IsCell { swState s i with frames := W } b := by
    obtain ⟨w, hw, l, hl⟩ := hb.task
    exact .inr ⟨w, List.mem_append_right _ hw, l, hl⟩
  obtain ⟨k, sid, x, hk, hx, hft, ⟨sc, hsc, ho, hch⟩, w, hw, l, hl⟩ := hb
  change (swTasks s)[k]? = some x at hx
  rw [swTasks_get] at hx
  by_cases e : s.cur = k
  · subst e
    simp only [↓reduceIte] at hx
    obtain ⟨x0, -, rfl⟩ := Option.map_eq_some_iff.mp hx
    obtain ⟨⟨sid', h1, sc', hsc', ho', hch'⟩, h2, h3⟩ := hpar sid hft ⟨sc, hsc, ho, hch⟩
    obtain ⟨w', hw', l', hl'⟩ := h2 w hw l b hl
    obtain ⟨y, hy⟩ : ∃ y, s'.tasks[s'.cur]? = some y :=
      ⟨_, Array.getElem?_eq_getElem hc'⟩
    refine ⟨⟨s.cur, sid', { y with frames := s'.frames }, hk, ?_, h1,
      ⟨sc', hsc', by rw [ho', hcur], hch'⟩, w', hw', l', hl'⟩,
      fun hlt => ⟨keeps_of_eq (h3 b hlt), BufKeep.ofFrames (bufKeep_of_same (s' := swState s' i) h hbc (h3 b hlt)
        fun z hz => h3 z ?_)⟩⟩
    · change (swTasks s')[s.cur]? = _
      rw [swTasks_get, hcur]
      simp only [↓reduceIte]
      rw [← hcur, hy]; rfl
    · obtain ⟨t, xs, hz⟩ | ⟨b', t, hz⟩ := bufV_of_mem_bufsAt hz
      · exact lt_of_getElem? hz
      · exact lt_of_getElem? hz
  · simp only [e, ↓reduceIte] at hx
    obtain ⟨x', hx', hxf⟩ := htkA k x (Ne.symm e) hx
    have e' : s'.cur ≠ k := by rw [hcur]; exact e
    refine ⟨⟨k, sid, x', hk, ?_, hxf ▸ hft,
      ⟨sc, hoth sid sc hsc (by rw [ho]; exact Ne.symm e), ho, hch⟩, w, hxf ▸ hw, l, hl⟩, fun _ => ?_⟩
    · change (swTasks s')[k]? = _
      rw [swTasks_get]
      simp only [e', ↓reduceIte]
      exact hx'
    · obtain ⟨h1, -, -, h4⟩ := hOK w (task_mem_taskFrames (Ne.symm e) hx hw)
        (task_mem_taskFrames (Ne.symm e') hx' (hxf ▸ hw)) l b hl
      exact ⟨h1, BufKeep.ofFrames (keeps_bufKeep (s' := swState s' i) h hbc h1 fun z hz =>
        keeps_eq_of_bufV (h4 z hz) (bufV_of_mem_bufsAt hz))⟩


/-- `othersHoldB_swW` with the frames of the state. -/
theorem othersHoldB_sw {s s' : State} {i : Nat} (h : OwnInv (swState s i))
    (hcur : s'.cur = s.cur) (hc' : s'.cur < s'.tasks.size)
    (htkA : TasksFr s s') (hOK : OthersKept s s') (hpar : ParKeep i s s')
    (hoth : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner ≠ s.cur →
      s'.scopes[x]? = some sc) :
    OthersHoldB (swState s i) (swState s' i) :=
  othersHoldB_swW (W := (swState s i).frames) h hcur hc' htkA hOK hpar hoth
/-- The frame rule for a stack (M10 part 2): a stack with `StackInv0` and the strong
`PreMove` keeps `StackInv0` in a state with the same frames where its cells keep their
values (`hK`), and the rest of the state keeps the facts of `BgKeep`. -/
theorem stackInv0_keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State}
    (h : StackInv0 env tys B ann S) (hpm : PreMoveS env tys S) (hfr' : S'.frames = S.frames)
    (hK : ∀ w ∈ S.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps S S' a ∧ S'.kept.getD a false = S.kept.getD a false ∧ LinKeepAt S S' a)
    (hkc : ∀ a : Addr, S.capture.getD a false = true →
      Keeps S S' a ∧ S'.capture.getD a false = true)
    (hown' : OwnInv S') (hks' : S'.kept.size ≤ S'.heap.size)
    (hct : S.conts.size ≤ S'.conts.size) (hnid : S.nextId ≤ S'.nextId)
    (hcd : ∀ j h, ClauseDone S j h → ClauseDone S' j h) (hsco : ScopesKeep S S')
    (hro : RootOf S' = RootOf S ∨ RootOf S' = lastBody S.frames)
    (hsz : S.sims.size ≤ S'.sims.size)
    (hbs : ∀ (a y : Addr), (∃ w ∈ S.frames, ∃ l : LocalId, w.cellOf l = some a) →
      y ∈ bufsAt S.heap a → S'.heap[y]? = S.heap[y]?)
    (hot : OthersHoldB S S') (hkm : KMineUp S S' := by kmine) :
    StackInv0 env tys B ann S' := by
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hC, hd, hvw, -, hid, hfo, htk⟩ := h
  have hf : SFrame.code f ∈ S.frames := by rw [hfr]; exact List.mem_cons_self ..
  have hws : ∀ w ∈ ws, w ∈ S.frames := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ hw
  obtain ⟨blk, c0, i0, h1, h2, h3, h4, h5, hinv⟩ := hat.pos
  refine ⟨f, ws, bd, hfr'.trans hfr, hB, hb,
    ⟨hat.body, hat.noRegion, ⟨blk, c0, i0, h1, h2, h3, h4, h5, ?_⟩, hat.tyEq,
      (hpm f ws bd hfr hb).2.guard _ _⟩, hch,
    chain_keep (hob := hot) ws f.body f.henv hC (fun w hw l a ha => ⟨(hK w (hws w hw) l a ha).1,
      (hK w (hws w hw) l a ha).2.1⟩) hkc hks' hown'
      (fun w hw => .inl (by rw [hfr']; exact hws w hw))
      (fun w hw l a ha => (hK w (hws w hw) l a ha).2.2) hct hnid hcd hsco
      (rootFits_re hC (hfr ▸ hro)) hsz,
    by rw [hfr']; exact hd,
    views_keep hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun w hw y a hy => (hK w (hws w hw) y a hy).1)
      hkc (fun _ => hot), ?_, fun p hp => Nat.lt_of_lt_of_le (hid p hp) hnid, hfo,
      topKont_keep htk fun l a ha => (hK _ hf l a ((cellOf_code f l a).mpr ha)).1⟩
  · refine inv_keepTG hinv ⟨ws, hfr'.trans hfr⟩
      (fun l a ha => ⟨(hK _ hf l a ((cellOf_code f l a).mpr ha)).1,
        (hK _ hf l a ((cellOf_code f l a).mpr ha)).2.1⟩) hks' (.of_eq (by rw [hfr']))
      (fun w hw l a ha => (hK w (List.mem_of_mem_tail hw) l a ha).1) hown' hkc
      (fun l a ha => (hK _ hf l a ((cellOf_code f l a).mpr ha)).2.2) hct hsco
      (fun _ a y ha hy => by
        refine hbs a y ?_ hy
        rcases ha with ⟨x, hx⟩ | ⟨w, hw, l, hl⟩
        · exact ⟨_, hf, x, (cellOf_code f x a).mpr hx⟩
        · exact ⟨w, List.mem_of_mem_tail hw, l, hl⟩)
      (hot := fun _ => hot)
  · rcases (hpm f ws bd hfr hb).1 with h | h
    · exact .inl h
    · exact .inr (entryLoose_noVec h)

/-- The frame rule for the stack of a task that does not run (M10 part 2, step 2c). A
step of the running task from `s` to `s'` keeps the cells of the other tasks
(`OthersKept`) and the facts of `BgKeep`, and it does not change the frames of task `i`.
Then the stack invariant of task `i` holds after the step. -/
theorem stackInv0_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : StackInv0 env tys B ann (swState s i)) (hpm : PreMoveS env tys (swState s i))
    (hi : i ≠ s.cur) (hi' : i ≠ s'.cur) (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') (hown : OwnInvF s')
    (hks : s'.kept.size ≤ s'.heap.size) (hcur : s'.cur = s.cur)
    (htkA : TasksFr s s') (hpar : ParKeep i s s')
    (hoth : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner ≠ s.cur →
      s'.scopes[x]? = some sc) :
    StackInv0 env tys B ann (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  refine stackInv0_keep h hpm hfr
    (fun w hw l a ha => hOK.sw hi hi' htk w (mem_flatU_self hw) l a ha) hbg.1
    ((own_sw hi' hc' hown).of_flat (by rw [hfr]; exact stackInv0_flat h)) hks
    hbg.2.1 hbg.2.2.1 hbg.2.2.2.1 (hbg.2.2.2.2.1.sw i)
    (.inr (by rw [rootOf_sw, swState_frames _ hi', swState_frames _ hi, htk]))
    (by simpa [swState] using hbg.2.2.2.2.2.1)
    (fun a y ⟨w, hw, l, hl⟩ hy => hOK.swB hi hi' htk w (mem_flatU_self hw) l a hl y hy)
    (othersHoldB_sw h.own hcur hc' htkA hOK hpar hoth) (hbg.kmA.at i)

/-! ## The stacks of all tasks (M10 part 2, step 2d.1) -/

/-- The stack of task `j`: `s.frames` for the running task, the `frames` field of the
task record for the others. -/
def StackOf (s : State) (j : Nat) : List SFrame :=
  if j = s.cur then s.frames else ((s.tasks[j]?).map (·.frames)).getD []

/-- The state in which the stack of task `j` is on top. -/
def TaskView (s : State) (j : Nat) : State := if j = s.cur then s else swState s j

theorem taskView_frames (s : State) (j : Nat) : (TaskView s j).frames = StackOf s j := by
  unfold TaskView StackOf
  by_cases e : j = s.cur
  · simp [e]
  · simp only [e, ↓reduceIte]; exact swState_frames s e

theorem stackOf_cur (s : State) : StackOf s s.cur = s.frames := by simp [StackOf]

theorem stackOf_ne {s : State} {j : Nat} (h : j ≠ s.cur) :
    StackOf s j = ((s.tasks[j]?).map (·.frames)).getD [] := by simp [StackOf, h]

/-- A frame of an other task is in the stack of its task. -/
theorem mem_taskFrames_stackOf {s : State} {w : SFrame} :
    w ∈ taskFrames s ↔ (∃ j, j ≠ s.cur ∧ w ∈ flatU (StackOf s j)) ∨ w ∈ templFrames s ∨
      w ∈ heldFrames s := by
  rw [mem_taskFrames]
  constructor
  · rintro (⟨j, hj, t, ht, hw⟩ | hw)
    · exact .inl ⟨j, hj, by rw [stackOf_ne hj, ht]; exact hw⟩
    · exact .inr hw
  · rintro (⟨j, hj, hw⟩ | hw)
    · rw [stackOf_ne hj] at hw
      cases ht : s.tasks[j]? with
      | none => rw [ht] at hw; cases hw
      | some t => rw [ht] at hw; exact .inl ⟨j, hj, t, ht, hw⟩
    · exact .inr hw

/-- `switchTo` does not change the stack of a task. -/
theorem stackOf_sw {s : State} {j : Nat} (hj : j ≠ s.cur) (hc : s.cur < s.tasks.size) (k : Nat) :
    StackOf (swState s j) k = StackOf s k := by
  have hcur : (swState s j).cur = j := rfl
  unfold StackOf
  rw [hcur]
  by_cases ek : k = j
  · subst ek
    simp only [↓reduceIte, hj]
    exact swState_frames s hj
  · simp only [ek, ↓reduceIte]
    show (((swTasks s)[k]?).map (·.frames)).getD [] = _
    rw [swTasks_get]
    by_cases ec : s.cur = k
    · subst ec
      simp [Array.getElem?_eq_getElem hc]
    · simp [ec, Ne.symm ec]

theorem tmIn_append {x : Nat} {as bs : List SFrame} :
    TmIn x (as ++ bs) ↔ TmIn x as ∨ TmIn x bs := by
  unfold TmIn flatU
  simp only [List.flatMap_append, List.mem_append]
  constructor
  · rintro ⟨th, h | h⟩
    · exact .inl ⟨th, h⟩
    · exact .inr ⟨th, h⟩
  · rintro (⟨th, h⟩ | ⟨th, h⟩)
    · exact ⟨th, .inl h⟩
    · exact ⟨th, .inr h⟩

/-- The timeout marks of the stacks (U5b.2b): each id is less than `nextId`, and two
stacks, or a stack that does not run and a continuation, have no id in common. So a step
of the running task, which takes out of `expired` only the ids of its own marks
(`MarkFrom`), keeps the expired ids of the other tasks. -/
def MarkSep (s : State) : Prop :=
  (∀ j x, TmIn x (StackOf s j) → x < s.nextId) ∧
  (∀ x, TmIn x (contFrames s) → x < s.nextId) ∧
  (∀ j k, j ≠ k → ∀ x, TmIn x (StackOf s j) → TmIn x (StackOf s k) → False) ∧
  (∀ j, j ≠ s.cur → ∀ x, TmIn x (StackOf s j) → TmIn x (contFrames s) → False)

/-- The frames of the templates (stage MM) and of the fresh records of the other tasks
(U5g.3) have no cell in common with the stack of a task or with a fresh continuation of
the running task, and their cells are addresses of the heap. -/
def SepT (s : State) : Prop :=
  ∀ w ∈ templFrames s ++ heldFrames s,
    (∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size) ∧
    (∀ j, ∀ w' ∈ flatU (StackOf s j), DisjR w w') ∧ (∀ w' ∈ contFrames s, DisjR w w') ∧
    (w ∈ templFrames s → ∀ w' ∈ heldFrames s, DisjR w w')

/-- With no template, `SepT` holds. -/
theorem SepT.of_nil {s : State} (h : templFrames s = []) (hh : heldFrames s = []) : SepT s := by
  intro w hw; rw [h, hh] at hw; cases hw

/-- `SepT` holds in a state with the same stacks, templates, fresh continuations and heap
size. -/
theorem SepT.of_same {s s' : State} (h : SepT s) (hstk : ∀ k, StackOf s' k = StackOf s k)
    (htm : templFrames s' = templFrames s) (hcf : contFrames s' = contFrames s)
    (hsz : s'.heap.size = s.heap.size) (hhd : heldFrames s' = heldFrames s := by held_eq) :
    SepT s' := by
  intro w hw
  rw [htm, hhd] at hw
  obtain ⟨h1, h2, h3, h4⟩ := h w hw
  exact ⟨fun l a ha => hsz ▸ h1 l a ha, fun j w' hw' => h2 j w' (hstk j ▸ hw'),
    fun w' hw' => h3 w' (hcf ▸ hw'), fun ht w' hw' => h4 (htm ▸ ht) w' (hhd ▸ hw')⟩

/-- The stacks of two tasks have no cell in common, and each cell of a stack that does
not run is an address of the heap. The cells of a stack include the cells of the frames
of its unwindings (`flatU`, U5b.2a). The timeout marks of the stacks are `MarkSep`.
The frames of the templates (stage MM) have no cell in common with a stack, and their
cells are addresses of the heap (`SepT`). -/
def Sep (s : State) : Prop :=
  (∀ j k, j ≠ k → ∀ w ∈ flatU (StackOf s j), ∀ w' ∈ flatU (StackOf s k), DisjR w w') ∧
  (∀ j, j ≠ s.cur → ∀ w ∈ flatU (StackOf s j), ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
    a < s.heap.size) ∧ MarkSep s ∧ SepT s

/-- A mark of a stack that does not run is no mark of the running stack or of a
continuation after a step of the running task. -/
theorem MarkSep.not_run {s s' : State} (h : MarkSep s) (hmf : MarkFrom s s') {j : Nat}
    (hj : j ≠ s.cur) {x : Nat} (hx : TmIn x (StackOf s j))
    (hx' : TmIn x (s'.frames ++ contFrames s')) : False := by
  have hlt := h.1 j x hx
  rcases (hmf x).1 hx' with h1 | ⟨h1, -⟩
  · rcases tmIn_append.mp h1 with h1 | h1
    · rw [← stackOf_cur] at h1
      exact h.2.2.1 j s.cur hj x hx h1
    · exact h.2.2.2 j hj x hx h1
  · exact absurd hlt (Nat.not_lt.mpr h1)

/-- `MarkSep` holds in a state with the same stacks, continuations and `nextId`. -/
theorem MarkSep.of_eq {s s' : State} (h : MarkSep s) (hstk : ∀ k, StackOf s' k = StackOf s k)
    (hn : s'.nextId = s.nextId) (hcf : contFrames s' = contFrames s) (hcur : s'.cur = s.cur) :
    MarkSep s' :=
  ⟨fun j x hx => hn ▸ h.1 j x (hstk j ▸ hx), fun x hx => hn ▸ h.2.1 x (hcf ▸ hx),
    fun j k hjk x hx hx' => h.2.2.1 j k hjk x (hstk j ▸ hx) (hstk k ▸ hx'),
    fun j hj x hx hx' => h.2.2.2 j (hcur ▸ hj) x (hstk j ▸ hx) (hcf ▸ hx')⟩

/-- `MarkSep` holds in a state with the same stacks, no continuation, and a `nextId`
that is not smaller. -/
theorem MarkSep.of_stacks {s s' : State} (h : MarkSep s) (hstk : ∀ k, StackOf s' k = StackOf s k)
    (hn : s.nextId ≤ s'.nextId) (hcf : contFrames s' = []) : MarkSep s' := by
  have hno : ∀ x, ¬ TmIn x (contFrames s') := fun x ⟨_, hx⟩ => by rw [hcf] at hx; cases hx
  exact ⟨fun j x hx => Nat.lt_of_lt_of_le (h.1 j x (hstk j ▸ hx)) hn, fun x hx => absurd hx (hno x),
    fun j k hjk x hx hx' => h.2.2.1 j k hjk x (hstk j ▸ hx) (hstk k ▸ hx'),
    fun _ _ x _ hx' => hno x hx'⟩

/-- The same stacks, the same continuations and the same running task keep `MarkSep`. -/
theorem MarkSep.of_same {s s' : State} (h : MarkSep s) (hstk : ∀ k, StackOf s' k = StackOf s k)
    (hn : s.nextId ≤ s'.nextId) (hcf : contFrames s' = contFrames s) (hcur : s'.cur = s.cur) :
    MarkSep s' :=
  ⟨fun j x hx => Nat.lt_of_lt_of_le (h.1 j x (hstk j ▸ hx)) hn,
    fun x hx => Nat.lt_of_lt_of_le (h.2.1 x (hcf ▸ hx)) hn,
    fun j k hjk x hx hx' => h.2.2.1 j k hjk x (hstk j ▸ hx) (hstk k ▸ hx'),
    fun j hj x hx hx' => h.2.2.2 j (hcur ▸ hj) x (hstk j ▸ hx) (hcf ▸ hx')⟩

/-- A state with no timeout mark and no continuation has `MarkSep`. -/
theorem markSep_none {s : State} (hno : ∀ j x, ¬ TmIn x (StackOf s j)) (hcf : contFrames s = []) :
    MarkSep s := by
  have hnc : ∀ x, ¬ TmIn x (contFrames s) := fun x ⟨_, hx⟩ => by rw [hcf] at hx; cases hx
  exact ⟨fun j x hx => absurd hx (hno j x), fun x hx => absurd hx (hnc x),
    fun j _ _ x hx _ => hno j x hx, fun _ _ x _ hx' => hnc x hx'⟩

/-- A new stack `fs` with no timeout mark for task `t` keeps `MarkSep`. -/
theorem MarkSep.of_new {s s' : State} (h : MarkSep s) {t : Nat} {fs : List SFrame}
    (hstk : ∀ j, StackOf s' j = if j = t then fs else StackOf s j) (hfs : ∀ x, ¬ TmIn x fs)
    (hn : s'.nextId = s.nextId) (hcf : contFrames s' = contFrames s) (hcur : s'.cur = s.cur) :
    MarkSep s' := by
  have hj : ∀ j x, TmIn x (StackOf s' j) → j ≠ t ∧ TmIn x (StackOf s j) := fun j x hx => by
    rw [hstk] at hx
    by_cases e : j = t
    · rw [ite_eq_left e] at hx; exact absurd hx (hfs x)
    · rw [ite_eq_right e] at hx; exact ⟨e, hx⟩
  refine ⟨fun j x hx => hn ▸ h.1 j x (hj j x hx).2, fun x hx => hn ▸ h.2.1 x (hcf ▸ hx),
    fun j k hjk x hx hx' => h.2.2.1 j k hjk x (hj j x hx).2 (hj k x hx').2,
    fun j hj' x hx hx' => h.2.2.2 j (hcur ▸ hj') x (hj j x hx).2 (hcf ▸ hx')⟩

/-- A mark of a stack that does not run is no mark of the running stack or of a
continuation. -/
theorem MarkSep.not_cur {s : State} (h : MarkSep s) {j : Nat} (hj : j ≠ s.cur) {x : Nat}
    (hx : TmIn x (StackOf s j)) (hx' : TmIn x (s.frames ++ contFrames s)) : False := by
  rcases tmIn_append.mp hx' with h1 | h1
  · rw [← stackOf_cur] at h1
    exact h.2.2.1 j s.cur hj x hx h1
  · exact h.2.2.2 j hj x hx h1

/-- After a step of the running task, an expired id of a mark of a stack that does not
run is still expired (U5b.2c). -/
theorem MarkSep.keep_exp {s s' : State} (h : MarkSep s) (hmf : MarkFrom s s') {j : Nat}
    (hj : j ≠ s.cur) {x : Nat} (hx : TmIn x (StackOf s j)) (he : x ∈ s.expired) :
    x ∈ s'.expired := by
  by_cases e : x ∈ s'.expired
  · exact e
  · exact (h.not_cur hj hx ((hmf x).2 (h.1 j x hx) he e)).elim

/-- A step of the running task keeps `MarkSep`. -/
theorem MarkSep.step {s s' : State} (h : MarkSep s) (hmf : MarkFrom s s') (hn : s.nextId ≤ s'.nextId)
    (hcur : s'.cur = s.cur) (hst : ∀ j, j ≠ s.cur → StackOf s' j = StackOf s j) : MarkSep s' := by
  have hrun : ∀ x, TmIn x (s'.frames ++ contFrames s') → x < s'.nextId := fun x hx => by
    rcases (hmf x).1 hx with h1 | ⟨-, h1⟩
    · refine Nat.lt_of_lt_of_le ?_ hn
      rcases tmIn_append.mp h1 with h1 | h1
      · rw [← stackOf_cur] at h1; exact h.1 _ x h1
      · exact h.2.1 x h1
    · exact h1
  refine ⟨fun j x hx => ?_, fun x hx => hrun x (tmIn_append.mpr (.inr hx)),
    fun j k hjk x hx hx' => ?_, fun j hj x hx hx' => ?_⟩
  · by_cases ej : j = s.cur
    · subst ej; rw [← hcur, stackOf_cur] at hx; exact hrun x (tmIn_append.mpr (.inl hx))
    · rw [hst j ej] at hx; exact Nat.lt_of_lt_of_le (h.1 j x hx) hn
  · by_cases ej : j = s.cur
    · subst ej
      have ek : k ≠ s.cur := Ne.symm hjk
      rw [← hcur, stackOf_cur] at hx; rw [hst k ek] at hx'
      exact h.not_run hmf ek hx' (tmIn_append.mpr (.inl hx))
    by_cases ek : k = s.cur
    · subst ek
      rw [← hcur, stackOf_cur] at hx'; rw [hst j ej] at hx
      exact h.not_run hmf ej hx (tmIn_append.mpr (.inl hx'))
    rw [hst j ej] at hx; rw [hst k ek] at hx'
    exact h.2.2.1 j k hjk x hx hx'
  · have ej : j ≠ s.cur := hcur ▸ hj
    rw [hst j ej] at hx
    exact h.not_run hmf ej hx (tmIn_append.mpr (.inr hx'))

/-- With no stack of another task, `Sep` gives `Others`: the cells of a template or of a
held record are not cells of the stack or of a fresh continuation (stage MM, U5g.3). -/
theorem Sep.others_one {s : State} (h : Sep s) (hs : stackFrames s = []) : Others s := by
  intro w hw l a ha
  have hw2 : w ∈ templFrames s ++ heldFrames s := by
    unfold taskFrames otherTaskFrames at hw
    rw [hs, List.nil_append] at hw
    rcases List.mem_append.mp hw with hw | hw
    · exact List.mem_append_right _ hw
    · exact List.mem_append_left _ hw
  obtain ⟨h1, h2, h3, -⟩ := h.2.2.2 w hw2
  refine ⟨h1 l a ha, fun w' hw' l' e => ?_⟩
  rcases List.mem_append.mp hw' with hw' | hw'
  · exact h2 s.cur w' (by rw [stackOf_cur]; exact mem_flatU_self hw') l l' a ha e
  · exact h3 w' hw' l l' a ha e

/-- With no frame in a continuation, `Sep` gives `OthersF`. -/
theorem Sep.othersF {s : State} (h : Sep s) (hc : contFrames s = []) :
    OthersF s := by
  intro w hw l a ha
  have hw0 : w ∈ taskFrames s := hw
  have hc' : contFrames { s with frames := flatU s.frames } = [] := hc
  rcases mem_taskFrames_stackOf.mp hw0 with ⟨j, hj, hwj⟩ | hwt
  · refine ⟨h.2.1 j hj w hwj l a ha, fun w' hw' l' ha' => ?_⟩
    rw [hc', List.append_nil] at hw'
    have hw1 : w' ∈ flatU (StackOf s s.cur) := by rw [stackOf_cur]; exact hw'
    exact h.1 j s.cur hj w hwj w' hw1 l l' a ha ha'
  · obtain ⟨h1, h2, -⟩ := h.2.2.2 w (List.mem_append.mpr hwt)
    refine ⟨h1 l a ha, fun w' hw' l' ha' => ?_⟩
    rw [hc', List.append_nil] at hw'
    have hw1 : w' ∈ flatU (StackOf s s.cur) := by rw [stackOf_cur]; exact hw'
    exact h2 s.cur w' hw1 l l' a ha ha'

/-- `OthersF` gives `Others`. -/
theorem OthersF.others {s : State} (h : OthersF s) : Others s := by
  intro w hw l a ha
  obtain ⟨h1, h2⟩ := h w hw l a ha
  refine ⟨h1, fun w' hw' l' => h2 w' ?_ l'⟩
  rcases List.mem_append.mp hw' with hw' | hw'
  · exact List.mem_append_left _ (mem_flatU_self hw')
  · exact List.mem_append_right _ hw'

/-- With no unwinding on the stack, `Others` is `OthersF`. -/
theorem Others.toF {s : State} (h : Others s) (hn : ∀ w ∈ s.frames, isUnwind w = false) :
    OthersF s := by
  unfold OthersF; rw [flatU_of_noUnwind hn]; exact h

/-- With `UnwFlat`, `Others` gives `OthersF`: a cell of a frame of an unwinding is a cell
of the unwinding frame (U5f.2b). -/
theorem Others.toF' {s : State} (h : Others s) (hn : UnwFlat s.frames) : OthersF s := by
  intro w hw l a ha
  obtain ⟨hlt, hno⟩ := h w hw l a ha
  refine ⟨hlt, fun w' hw' l' hl' => ?_⟩
  rcases List.mem_append.mp hw' with hw' | hw'
  · rcases mem_flatU.mp hw' with hw' | ⟨W, ab, af, p, k, hu, hwW⟩
    · exact hno w' (List.mem_append_left _ hw') l' hl'
    · rcases hn W ab af p k hu w' hwW with ⟨g, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
        ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
      · obtain ⟨l2, hl2⟩ := cellOf_unwind_of_mem (ab := ab) (af := af) (p := p) (k := k) hwW hl'
        exact hno _ (List.mem_append_left _ hu) l2 hl2
      all_goals simp [SFrame.cellOf] at hl'
  · exact hno w' (List.mem_append_right _ hw') l' hl'

/-- With no frame in a continuation, `Sep` gives `Others`. -/
theorem Sep.others {s : State} (h : Sep s) (hc : contFrames s = []) :
    Others s :=
  (h.othersF hc).others

/-- A step of the running task keeps `Sep`: the stacks of the other tasks do not
change, and `OthersF` after the step gives the rest. -/
theorem Sep.step {s s' : State} (h : Sep s) (hO : OthersF s') (hcur : s'.cur = s.cur)
    (hst : ∀ j, j ≠ s.cur → StackOf s' j = StackOf s j) (hmf : MarkFrom s s')
    (hn : s.nextId ≤ s'.nextId) (hOs : Others s) (hTF : TemplFrom s s')
    (hhd : heldFrames s' = heldFrames s := by held_eq) :
    Sep s' := by
  have hT : ∀ j, j ≠ s'.cur → ∀ w ∈ flatU (StackOf s' j), w ∈ taskFrames s' :=
    fun j hj w hw => mem_taskFrames_stackOf.mpr (.inl ⟨j, hj, hw⟩)
  have hST : SepT s' := by
    intro w hw
    have hwt : w ∈ taskFrames s' := mem_taskFrames_stackOf.mpr (.inr (List.mem_append.mp hw))
    refine ⟨fun l a ha => (hO w hwt l a ha).1, fun j w' hw' => ?_,
      fun w' hw' l₁ l₂ a h₁ h₂ => (hO w hwt l₁ a h₁).2 w' (List.mem_append_right _ hw') l₂ h₂,
      fun ht w' hw' => ?_⟩
    rotate_left
    · rw [hhd] at hw'
      rcases hTF w ht with hw0 | ⟨w0, hw0, hsub⟩
      · exact (h.2.2.2 w (List.mem_append_left _ hw0)).2.2.2 hw0 w' hw'
      · have hd := (h.2.2.2 w' (List.mem_append_right _ hw')).2.2.1 w0 hw0
        intro l₁ l₂ a h₁ h₂
        exact hd l₂ l₁ a h₂ (hsub l₁ a h₁)
    by_cases ej : j = s.cur
    · subst ej
      rw [← hcur, stackOf_cur] at hw'
      intro l₁ l₂ a h₁ h₂
      exact (hO w hwt l₁ a h₁).2 w' (List.mem_append_left _ hw') l₂ h₂
    rw [hst j ej] at hw'
    rcases List.mem_append.mp hw with hw | hw
    · rcases hTF w hw with hw0 | hw0
      · exact (h.2.2.2 w (List.mem_append_left _ hw0)).2.1 j w' hw'
      · obtain ⟨w0, hw0, hsub⟩ := hw0
        intro l₁ l₂ a h₁ h₂
        exact (hOs w' (mem_taskFrames_stackOf.mpr (.inl ⟨j, ej, hw'⟩)) l₂ a h₂).2 w0
          (List.mem_append_right _ hw0) l₁ (hsub l₁ a h₁)
    · rw [hhd] at hw
      exact (h.2.2.2 w (List.mem_append_right _ hw)).2.1 j w' hw'
  refine ⟨fun j k hjk w hw w' hw' => ?_, fun j hj w hw l a ha => ?_,
    h.2.2.1.step hmf hn hcur hst, hST⟩
  · by_cases ej : j = s.cur
    · subst ej
      have hk : k ≠ s'.cur := hcur ▸ Ne.symm hjk
      rw [← hcur, stackOf_cur] at hw
      intro l₁ l₂ a h₁ h₂
      exact (hO w' (hT k hk w' hw') l₂ a h₂).2 w (List.mem_append_left _ hw) l₁ h₁
    by_cases ek : k = s.cur
    · subst ek
      have hj : j ≠ s'.cur := hcur ▸ ej
      rw [← hcur, stackOf_cur] at hw'
      intro l₁ l₂ a h₁ h₂
      exact (hO w (hT j hj w hw) l₁ a h₁).2 w' (List.mem_append_left _ hw') l₂ h₂
    rw [hst j ej] at hw
    rw [hst k ek] at hw'
    exact h.1 j k hjk w hw w' hw'
  · exact (hO w (hT j hj w hw) l a ha).1

/-- With no fresh record of any task, the switch gives no fresh record to the new task
(U5g.3). -/
theorem contFrames_sw_nil {s : State} {j : Nat} (hcf : contFrames s = []) (hh : heldFrames s = []) :
    contFrames (swState s j) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨r, hr, hw'⟩ := (mem_cont_held (s := swState s j)).mp (.inl hw)
  rcases (mem_cont_held (s := s)).mpr ⟨r, hr, hw'⟩ with h | h
  · rw [hcf] at h; cases h
  · rw [hh] at h; cases h

theorem heldFrames_sw_nil {s : State} {j : Nat} (hcf : contFrames s = []) (hh : heldFrames s = []) :
    heldFrames (swState s j) = [] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro w hw
  obtain ⟨r, hr, hw'⟩ := (mem_cont_held (s := swState s j)).mp (.inr hw)
  rcases (mem_cont_held (s := s)).mpr ⟨r, hr, hw'⟩ with h | h
  · rw [hcf] at h; cases h
  · rw [hh] at h; cases h

/-- `switchTo` keeps `Sep` when the cells of the running stack are addresses of the
heap. -/
theorem Sep.sw {s : State} {j : Nat} (h : Sep s) (hj : j ≠ s.cur) (hc : s.cur < s.tasks.size)
    (hlt : ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      a < s.heap.size) (hcf : contFrames s = []) (hh : heldFrames s = []) :
    Sep (swState s j) := by
  have hcf' : contFrames (swState s j) = [] := contFrames_sw_nil hcf hh
  have hno : ∀ x, ¬ TmIn x (contFrames (swState s j)) := fun x ⟨_, hx⟩ => by
    rw [hcf'] at hx; cases hx
  refine ⟨fun k k' hkk w hw w' hw' => ?_, fun k hk w hw l a ha => ?_,
    ⟨fun k x hx => by rw [stackOf_sw hj hc] at hx; exact h.2.2.1.1 k x hx,
      fun x hx => absurd hx (hno x),
      fun k k' hkk x hx hx' => by
        rw [stackOf_sw hj hc] at hx hx'; exact h.2.2.1.2.2.1 k k' hkk x hx hx',
      fun _ _ x _ hx' => hno x hx'⟩,
    h.2.2.2.of_same (fun k => stackOf_sw hj hc k) rfl (hcf'.trans hcf.symm) rfl
      (by rw [heldFrames_sw_nil hcf hh, hh])⟩
  · rw [stackOf_sw hj hc] at hw hw'
    exact h.1 k k' hkk w hw w' hw'
  · rw [stackOf_sw hj hc] at hw
    by_cases ek : k = s.cur
    · subst ek; rw [stackOf_cur] at hw; exact hlt w hw l a ha
    · exact h.2.1 k ek w hw l a ha

/-! ## The cells of a stack are addresses of the heap -/

/-- The cells of a stack with `StackInv0` are addresses of the heap. -/
theorem stackInv0_lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv0 env tys B ann s) :
    ∀ w ∈ s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  obtain ⟨f, ws, bd, hfr, -, -, hat, -, hc, -⟩ := h
  intro w hw l a ha
  rw [hfr] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨_, _, _, _, _, _, _, _, hinv⟩ := hat.pos
    exact addr_lt hinv ((cellOf_code f l a).mp ha)
  · exact chain_lt ws f.body hc w hw l a ha

/-- With `UnwFlat`, a cell of a frame of `flatU fs` is a cell of a frame of `fs`. -/
theorem UnwFlat.cell {fs : List SFrame} (hn : UnwFlat fs) {w : SFrame} {l : LocalId} {a : Addr}
    (hw : w ∈ flatU fs) (ha : w.cellOf l = some a) :
    ∃ w' ∈ fs, ∃ l' : LocalId, w'.cellOf l' = some a := by
  rcases mem_flatU.mp hw with hw | ⟨W, ab, af, p, k, hu, hwW⟩
  · exact ⟨w, hw, l, ha⟩
  · rcases hn W ab af p k hu w hwW with ⟨g, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
      ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩
    · obtain ⟨l', hl'⟩ := cellOf_unwind_of_mem (ab := ab) (af := af) (p := p) (k := k) hwW ha
      exact ⟨_, hu, l', hl'⟩
    all_goals simp [SFrame.cellOf] at ha

/-- The cells of the frames of a stack with `StackInv0`, with the frames of its unwinding,
are addresses of the heap. -/
theorem stackInv0_ltF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv0 env tys B ann s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size :=
  fun _ hw _ _ ha => by
    obtain ⟨w', hw', l', hl'⟩ := (stackInv0_flat h).cell hw ha
    exact stackInv0_lt h w' hw' l' _ hl'

end Weft.Safety
