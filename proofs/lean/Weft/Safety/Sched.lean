/-
Weft Track M, stage M10 part 2 (step 2d.2): the invariant of each task for the
scheduler with N tasks.

A task that does not run is ready (its stack has `StackInv0` and the strong `PreMove`),
done (a result and no frame), or asleep (its stack has `SleepInv0`). The frame rules
`stackInv0_keep` and `sleepInv0_keep` keep these facts over a step of the running task.
-/
import Weft.Safety.Sleep
import Weft.Safety.Switch

namespace Weft.Safety
open Weft.Sem Weft.IR

/-- The frame rule for the stack of a task that sleeps (M10 part 2): as
`stackInv0_keep`. -/
theorem sleepInv0_keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State}
    (h : SleepInv0 env tys B ann S) (hfr' : S'.frames = S.frames)
    (hK : ∀ w ∈ S.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps S S' a ∧ S'.kept.getD a false = S.kept.getD a false ∧ LinKeepAt S S' a)
    (hkc : ∀ a : Addr, S.capture.getD a false = true →
      Keeps S S' a ∧ S'.capture.getD a false = true)
    (hown' : OwnInv S') (hks' : S'.kept.size ≤ S'.heap.size)
    (hct : S.conts.size ≤ S'.conts.size) (hnid : S.nextId ≤ S'.nextId)
    (hcd : ∀ j, ClauseDone S j → ClauseDone S' j) (hsco : ScopesKeep S S')
    (hro : RootOf S' = RootOf S ∨ RootOf S' = lastBody S.frames) :
    SleepInv0 env tys B ann S' := by
  obtain ⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, hfr, hB, hb, hr, htys, hblk, hc0,
    hi0, hcl, hkd, hp, hch, hkl, hinv, hc, hd, hvw, hpm, hid, hfo⟩ := h
  have hf : SFrame.code f ∈ S.frames := by rw [hfr]; exact List.mem_cons_self ..
  have hws : ∀ w ∈ ws, w ∈ S.frames := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ hw
  exact ⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, hfr'.trans hfr, hB, hb, hr, htys,
    hblk, hc0, hi0, hcl, hkd, hp, hch, hkl,
    inv_keep hinv ⟨ws, hfr'.trans hfr⟩
      (fun l a ha => ⟨(hK _ hf l a ((cellOf_code f l a).mpr ha)).1,
        (hK _ hf l a ((cellOf_code f l a).mpr ha)).2.1⟩) hks' (by rw [hfr'])
      (fun w hw l a ha => (hK w (List.mem_of_mem_tail hw) l a ha).1) hown' hkc
      (fun l a ha => (hK _ hf l a ((cellOf_code f l a).mpr ha)).2.2) hct hsco,
    chain_keep ws f.body f.henv hc (fun w hw l a ha => ⟨(hK w (hws w hw) l a ha).1,
      (hK w (hws w hw) l a ha).2.1⟩) hkc hks' hown'
      (fun w hw => .inl (by rw [hfr']; exact hws w hw))
      (fun w hw l a ha => (hK w (hws w hw) l a ha).2.2) hct hnid hcd hsco
      (rootFits_re hc (hfr ▸ hro)),
    by rw [hfr']; exact hd,
    views_keep hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun w hw y a hy => (hK w (hws w hw) y a hy).1)
      hkc, hpm, fun p hp => Nat.lt_of_lt_of_le (hid p hp) hnid, hfo⟩

/-- `PreMoveS` reads only the frames. -/
theorem PreMoveS.frames {env : Env} {tys : Tys} {S S' : State} (h : PreMoveS env tys S)
    (hf : S'.frames = S.frames) : PreMoveS env tys S' :=
  fun f ws bd hfr hb => h f ws bd (hf ▸ hfr) hb

/-- The frame rule for the stack of a task that sleeps and does not run (as
`stackInv0_sw`). -/
theorem sleepInv0_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : SleepInv0 env tys B ann (swState s i))
    (hi : i ≠ s.cur) (hi' : i ≠ s'.cur) (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') (hbg : BgKeep s s') (hown : OwnInv s')
    (hks : s'.kept.size ≤ s'.heap.size) :
    SleepInv0 env tys B ann (swState s' i) :=
  sleepInv0_keep h (by rw [swState_frames _ hi', swState_frames _ hi, htk])
    (fun w hw l a ha => hOK w (sw_mem_task hi hw) l a ha) hbg.1 (own_sw hi' hc' hown) hks
    hbg.2.1 hbg.2.2.1 hbg.2.2.2.1 (hbg.2.2.2.2.sw i)
    (.inr (by rw [rootOf_sw, swState_frames _ hi', swState_frames _ hi, htk]))

/-- The result of task `t` fits each task handle (M10 part 3, step 3f): the task is in
no scope, it has no result (it runs, or a `join` took the result), or its result is a value
of each shape of a task handle. -/
def ResFits (env : Env) (tys : Tys) (B : BodyId → Prop) (t : Weft.Sem.Task) : Prop :=
  t.scope = none ∨ t.result = none ∨ ∀ k, HShape env tys B k → ∃ v, t.result = some (.ok v) ∧ ValOk k v

/-- The fields of a task record that the scheduler of the first cut needs (M10 part 2):
no cancel, no simulation, a handle that the unwinder did not end (a `join` consumes the
handle of a task that is done, step 3f). A child of a scope (M10 part 3) is only in a
program where not each body is `Abortable` (so no `Fail` aborts a child). -/
def TaskOkN (env : Env) (tys : Tys) (B : BodyId → Prop) (t : Weft.Sem.Task) : Prop :=
  t.handle ≠ .aborted ∧ t.cancel = false ∧ t.sim = none ∧ (t.scope = none ∨ ¬ AllAbort env tys B) ∧
    ResFits env tys B t

/-- The state of a task that does not run, read in the view of its stack (M10 part 2,
step 2d.2): ready after a preempt or as a new task (`StackInv0` and the strong
`PreMove`; no value waits, and the task can be suspended); ready after the timer of its `sleep` woke it (the value `()` waits, the
stack waits for it: `SleepInv0`); asleep (`SleepInv0`); done with no frame (and with a
result, for a task in no scope: a `join` takes the result of a child); or blocked at a
`ScopeWait` or a `join` (M10 part 3: `StackInv0` at the terminator, which runs again when
the task wakes). -/
def TaskSt (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (S : State) (t : Weft.Sem.Task) : Prop :=
  (t.st = .ready ∧ t.wake = none ∧ StackInv0 env tys B ann S ∧ PreMoveS env tys S) ∨
    (t.st = .ready ∧ t.suspended = true ∧ t.wake = some .unit ∧ SleepInv0 env tys B ann S) ∨
    (t.st = .blocked ∧ t.wait = some .sleep ∧ t.suspended = true ∧ t.wake = none ∧
      SleepInv0 env tys B ann S) ∨
    (t.st = .done ∧ (t.scope = none → ∃ r, t.result = some r) ∧ S.frames = []) ∨
    (t.st = .blocked ∧ ((∃ sid, t.wait = some (.scope sid)) ∨ ∃ j, t.wait = some (.join j)) ∧
      t.suspended = true ∧
      t.wake = none ∧ StackInv0 env tys B ann S ∧ PreMoveS env tys S)

/-- The invariant of task `j`, which does not run. -/
def TaskInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (j : Nat) : Prop :=
  ∃ t, s.tasks[j]? = some t ∧ TaskOkN env tys B t ∧ TaskSt env tys B ann (TaskView s j) t

/-- A step of the running task keeps the invariant of each other task: the task
records of the other tasks do not change, their cells keep their values
(`OthersKept`), and the rest of the state keeps `BgKeep`. -/
theorem taskInv_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {j : Nat}
    (h : TaskInv env tys B ann s j) (hj : j ≠ s.cur) (hcur : s'.cur = s.cur)
    (hc' : s'.cur < s'.tasks.size) (htk : s'.tasks[j]? = s.tasks[j]?)
    (hOK : OthersKept s s') (hbg : BgKeep s s') (hown : OwnInv s')
    (hks : s'.kept.size ≤ s'.heap.size) :
    TaskInv env tys B ann s' j := by
  obtain ⟨t, ht, hok, hst⟩ := h
  have hj' : j ≠ s'.cur := hcur ▸ hj
  have hv : TaskView s j = swState s j := by simp [TaskView, hj]
  have hv' : TaskView s' j = swState s' j := by simp [TaskView, hj']
  have htm : (s'.tasks[j]?).map (·.frames) = (s.tasks[j]?).map (·.frames) := by rw [htk]
  have hfr : (swState s' j).frames = (swState s j).frames := by
    rw [swState_frames _ hj', swState_frames _ hj, htm]
  refine ⟨t, htk.trans ht, hok, ?_⟩
  rw [hv] at hst; rw [hv']
  rcases hst with ⟨h1, h3, h4, h5⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3, h4, h5, h6⟩
  · exact .inl ⟨h1, h3, stackInv0_sw h4 h5 hj hj' hc' htm hOK hbg hown hks, h5.frames hfr⟩
  · exact .inr (.inl ⟨h1, h2, h3, sleepInv0_sw h4 hj hj' hc' htm hOK hbg hown hks⟩)
  · exact .inr (.inr (.inl ⟨h1, h2, h3, h4, sleepInv0_sw h5 hj hj' hc' htm hOK hbg hown hks⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, h2, hfr.trans h3⟩)))
  · exact .inr (.inr (.inr (.inr ⟨h1, h2, h3, h4,
      stackInv0_sw h5 h6 hj hj' hc' htm hOK hbg hown hks, h6.frames hfr⟩)))

/-- A stack with `StackInv` has the ownership invariant, and the `kept` table has no
more entries than the heap. -/
theorem stackInv_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  rcases h with ⟨⟨f, ws, bd, hfr, -, -, hat, -⟩, -⟩ | hf | ⟨⟨r, hu, hks⟩, -⟩ | hD | ⟨_, _, hU, hks, -⟩
  rotate_right
  · exact ⟨unwInvR_own hU, hks⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hinv⟩ := hat.pos
    exact ⟨hinv.own, hinv.ksz⟩
  · obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, hfr, hws, hB, hb, hat, -⟩ := hf
    obtain ⟨_, _, _, _, _, _, _, _, hinv⟩ := hat.pos
    exact ⟨hinv.own, hinv.ksz⟩
  · exact ⟨unwInvR_own hu, hks⟩
  · obtain ⟨v, g, fs, b, bd, l, n, k, hU, -, -, -, hks, -⟩ := hD
    exact ⟨unwInvR_own hU, hks⟩

/-- A change of the record of the running task does not change the frames of the other
tasks. -/
theorem taskFrames_modify_cur (s : State) (g : Weft.Sem.Task → Weft.Sem.Task) :
    taskFrames { s with tasks := s.tasks.modify s.cur g } = taskFrames s := by
  unfold taskFrames
  simp only [Array.size_modify]
  congr 1
  funext i
  by_cases e : i = s.cur
  · simp [e]
  · simp only [e, ↓reduceIte, Array.getElem?_modify, Ne.symm e]

end Weft.Safety
