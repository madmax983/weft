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

/-- The frames of a stack that sleeps are code frames and marks. -/
theorem sleepInv0_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv0 env tys B ann s) :
    AllCode s.frames := by
  obtain ⟨f, ws, _, _, _, _, _, _, _, _, _, _, _, hfr, -, -, -, -, -, -, -, -, -, -, -, -, -, hc, -⟩ := h
  rw [hfr]
  intro w hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact .inl ⟨f, rfl⟩
  · exact chain_code ws f.body f.henv hc w hw

/-- The frame rule for the stack of a task that sleeps and does not run (as
`stackInv0_sw`). -/
theorem sleepInv0_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : SleepInv0 env tys B ann (swState s i))
    (hi : i ≠ s.cur) (hi' : i ≠ s'.cur) (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') (hbg : BgKeep s s') (hown : OwnInvF s')
    (hks : s'.kept.size ≤ s'.heap.size) :
    SleepInv0 env tys B ann (swState s' i) :=
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  sleepInv0_keep h hfr
    (fun w hw l a ha => hOK w (sw_mem_task hi hw) l a ha) hbg.1
    ((own_sw hi' hc' hown).of_noUnwind (by rw [hfr]; exact allCode_noU (sleepInv0_code h))) hks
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

/-- The facts of the frames of an unwinding that hold while its task does not run
(U5b.2a): `FramesU` without `own`, `nf` and `ot`, which the scheduler gives back
(`OwnInvF`, `NoFresh`, `Sep`). -/
structure FramesUS (env : Env) (s : State) (W : List SFrame) : Prop where
  disj : List.Pairwise Disj W
  each : ∀ w ∈ W, (∃ f, w = .code f ∧ FrameU env s f) ∨ MarkU s w

/-- `UnwInvR` with `FramesUS`. -/
def UnwInvRS (env : Env) (after : After) (rest : List SFrame) (s : State) : Prop :=
  ∃ fs : List SFrame,
    (∃ pre, s.frames = .unwind fs [] after pre [] :: rest ∧ FramesUS env s (fs ++ rest)) ∨
    (∃ g, s.frames = .code g :: .unwind fs [] after true [] :: rest ∧ ChainAt env g ∧
      FramesUS env s (.code g :: (fs ++ rest)))

/-- `UnwT` while the task does not run (U5b.2a): a task preempted in the unwinding
after a timeout. -/
def UnwTS (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State) : Prop :=
  ∃ h rest, UnwInvRS env (.fail "timeout" h) rest s ∧ TmOk env tys B ∧
    (∀ e, failEff env = some e → findH rest e (failOp env e) h = none) ∧ rest ≠ []

theorem UnwT.toS {env : Env} {tys : Tys} {B : BodyId → Prop} {s : State} (h : UnwT env tys B s) :
    UnwTS env tys B s := by
  obtain ⟨h0, rest, ⟨W, ⟨pre, hfr, hU⟩ | ⟨g, hfr, hC, hU⟩⟩, -, hto, hfd, hne⟩ := h
  · exact ⟨h0, rest, ⟨W, .inl ⟨pre, hfr, ⟨hU.disj, hU.each⟩⟩⟩, hto, hfd, hne⟩
  · exact ⟨h0, rest, ⟨W, .inr ⟨g, hfr, hC, ⟨hU.disj, hU.each⟩⟩⟩, hto, hfd, hne⟩

theorem FramesUS.code {env : Env} {s : State} {W : List SFrame} (h : FramesUS env s W) :
    AllCode W := fun w hw => by
  rcases h.each w hw with ⟨f, rfl, -⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, -⟩ | ⟨id, th, rfl⟩
  · exact .inl ⟨f, rfl⟩
  · exact .inr (.inl ⟨i, c, o, rfl⟩)
  · exact .inr (.inr (.inl ⟨k, rfl⟩))
  · exact .inr (.inr (.inr (.inr ⟨id, th, rfl⟩)))

/-- The cells of the frames of `FramesUS` are addresses of the heap. -/
theorem FramesUS.lt {env : Env} {s : State} {W : List SFrame} (h : FramesUS env s W) :
    ∀ w ∈ W, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  intro w hw l a ha
  rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
  · obtain ⟨v, hv, -⟩ := hf.cells l a ((cellOf_code f l a).mp ha)
    exact lt_of_getElem? hv
  · rcases hm with ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, -⟩ | ⟨id, th, rfl⟩ <;> cases ha

/-- The frames of `FramesUS` hold no unwinding. -/
theorem FramesUS.below {env : Env} {s : State} {W : List SFrame} (h : FramesUS env s W) :
    belowU W = [] := by
  apply belowU_of_noUnwind
  intro w hw
  rcases h.each w hw with ⟨f, rfl, -⟩ | ⟨i, c, o, rfl⟩ | ⟨k, r, rfl, -⟩ | ⟨id, th, rfl⟩ <;> rfl

/-- A cell of a frame of the flat stack is a cell of the state. -/
theorem isCell_of_flatU {s : State} {w : SFrame} (hw : w ∈ flatU s.frames) {l : LocalId}
    {a : Addr} (ha : w.cellOf l = some a) : IsCell s a := by
  rcases mem_flatU.mp hw with hw | ⟨fs, ds, x, p, xs, hu, hw⟩
  · exact .inl ⟨w, hw, l, ha⟩
  · exact .inr ⟨w, park_of_hid (hid_of_below (mem_belowU_of_unwind hu hw)), l, ha⟩

/-- `FramesUS` and the facts that the scheduler gives back give `FramesU`. -/
theorem FramesUS.toU {env : Env} {s : State} {W : List SFrame} (h : FramesUS env s W)
    (hsub : ∀ w ∈ W, w ∈ flatU s.frames) (hown : OwnInvF s) (hnf : NoFresh s)
    (hO : OthersF s) : FramesU env s W :=
  ⟨own_subC hown rfl rfl rfl (fun _ ⟨w, hw, l, hl⟩ => isCell_of_flatU (hsub w hw) hl)
      (Nat.le_refl _) (contsSame_of_eq rfl)
      (hb := fun _ ⟨w, hw, _⟩ => by rw [show belowU W = [] from h.below] at hw; cases hw),
    h.disj, h.each, hnf,
    Others.virt (s := s) (W := flatU s.frames) hO (fun w hw l a ha => ⟨w, hsub w hw, l, ha⟩) rfl rfl
      (Nat.le_refl _)⟩

/-- `UnwTS` and the facts that the scheduler gives back give `UnwT`. -/
theorem UnwTS.toT {env : Env} {tys : Tys} {B : BodyId → Prop} {s : State} (h : UnwTS env tys B s)
    (hown : OwnInvF s) (hnf : NoFresh s) (hO : OthersF s) (hks : s.kept.size ≤ s.heap.size) :
    UnwT env tys B s := by
  obtain ⟨h0, rest, ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, hC, hU⟩⟩, hto, hfd, hne⟩ := h
  · refine ⟨h0, rest, ⟨fs, .inl ⟨pre, hfr, hU.toU (fun w hw => ?_) hown hnf hO⟩⟩, hks, hto, hfd,
      hne⟩
    rw [hfr]
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], _, pre, [], List.mem_cons_self .., hw⟩)
    · exact mem_flatU_self (List.mem_cons_of_mem _ hw)
  · refine ⟨h0, rest, ⟨fs, .inr ⟨g, hfr, hC, hU.toU (fun w hw => ?_) hown hnf hO⟩⟩, hks, hto, hfd,
      hne⟩
    rw [hfr]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mem_flatU_self (List.mem_cons_self ..)
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], _, true, [],
        List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩)
    · exact mem_flatU_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))

/-- The cells of a stack with `UnwTS` are addresses of the heap. -/
theorem UnwInvRS.lt {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvRS env after rest s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  intro w hw l a ha
  obtain ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, hC, hU⟩⟩ := h
  · have hr : flatU rest = rest := flatU_of_noUnwind (allCode_noU fun w hw =>
      hU.code w (List.mem_append_right _ hw))
    rw [hfr] at hw
    unfold flatU at hw hr
    rw [List.flatMap_cons, hr] at hw
    simp only [flatW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with (hw | rfl) | hw
    · exact hU.lt w (List.mem_append_left _ hw) l a ha
    · cases ha
    · exact hU.lt w (List.mem_append_right _ hw) l a ha
  · have hr : flatU rest = rest := flatU_of_noUnwind (allCode_noU fun w hw =>
      hU.code w (List.mem_cons_of_mem _ (List.mem_append_right _ hw)))
    rw [hfr] at hw
    unfold flatU at hw hr
    rw [List.flatMap_cons, List.flatMap_cons, hr] at hw
    simp only [flatW, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | (hw | rfl) | hw
    · exact hU.lt _ (List.mem_cons_self ..) l a ha
    · exact hU.lt w (List.mem_cons_of_mem _ (List.mem_append_left _ hw)) l a ha
    · cases ha
    · exact hU.lt w (List.mem_cons_of_mem _ (List.mem_append_right _ hw)) l a ha

theorem UnwTS.lt {env : Env} {tys : Tys} {B : BodyId → Prop} {s : State} (h : UnwTS env tys B s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  obtain ⟨_, _, hU, -⟩ := h
  exact hU.lt

theorem MarkU.keepSz {s s' : State} {w : SFrame} (h : MarkU s w)
    (hc : s.conts.size ≤ s'.conts.size) : MarkU s' w := by
  rcases h with hm | ⟨k, r, hw, hr⟩ | hm
  · exact .inl hm
  · have hk : k < s'.conts.size := Nat.lt_of_lt_of_le (lt_of_getElem? hr) hc
    exact .inr (.inl ⟨k, _, hw, Array.getElem?_eq_getElem hk⟩)
  · exact .inr (.inr hm)

/-- The frame rule for `FramesUS`: the cells of the frames keep their values. -/
theorem FramesUS.keep {env : Env} {s s' : State} {W : List SFrame} (h : FramesUS env s W)
    (hk : ∀ w ∈ W, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → Keeps s s' a)
    (hc : s.conts.size ≤ s'.conts.size) : FramesUS env s' W := by
  refine ⟨h.disj, fun w hw => ?_⟩
  rcases h.each w hw with ⟨f, rfl, hf⟩ | hm
  · exact .inl ⟨f, rfl, frameU_keep hf fun l a ha => hk _ hw l a ((cellOf_code f l a).mpr ha)⟩
  · exact .inr (hm.keepSz hc)

/-- The frame rule for `UnwTS`: the frames stay, and the cells of the frames of the
unwinding keep their values. -/
theorem UnwTS.keep {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State}
    (h : UnwTS env tys B s) (hfr' : s'.frames = s.frames)
    (hk : ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → Keeps s s' a)
    (hc : s.conts.size ≤ s'.conts.size) : UnwTS env tys B s' := by
  obtain ⟨h0, rest, ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, hC, hU⟩⟩, hto, hfd, hne⟩ := h
  · refine ⟨h0, rest, ⟨fs, .inl ⟨pre, hfr'.trans hfr, hU.keep (fun w hw => hk w ?_) hc⟩⟩, hto,
      hfd, hne⟩
    rw [hfr]
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], _, pre, [], List.mem_cons_self .., hw⟩)
    · exact mem_flatU_self (List.mem_cons_of_mem _ hw)
  · refine ⟨h0, rest, ⟨fs, .inr ⟨g, hfr'.trans hfr, hC, hU.keep (fun w hw => hk w ?_) hc⟩⟩, hto,
      hfd, hne⟩
    rw [hfr]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mem_flatU_self (List.mem_cons_self ..)
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], _, true, [],
        List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩)
    · exact mem_flatU_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))

/-- The frame rule for the stack of a task preempted in an unwinding (as
`stackInv0_sw`). -/
theorem unwTS_sw {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State} {i : Nat}
    (h : UnwTS env tys B (swState s i)) (hi : i ≠ s.cur) (hi' : i ≠ s'.cur)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') (hbg : BgKeep s s') : UnwTS env tys B (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  refine h.keep hfr (fun w hw l a ha => (hOK w ?_ l a ha).1) hbg.2.1
  rw [swState_frames _ hi] at hw
  cases ht : s.tasks[i]? with
  | none => rw [ht] at hw; cases hw
  | some t => rw [ht] at hw; exact task_mem_taskFrames hi ht hw

/-! ## A task preempted in the unwinding of `UnwTH` (U5e) -/

theorem UnwInvR.toS {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : UnwInvRS env after rest s := by
  obtain ⟨W, ⟨pre, hfr, hU⟩ | ⟨g, hfr, hC, hU⟩⟩ := h
  · exact ⟨W, .inl ⟨pre, hfr, ⟨hU.disj, hU.each⟩⟩⟩
  · exact ⟨W, .inr ⟨g, hfr, hC, ⟨hU.disj, hU.each⟩⟩⟩

/-- `UnwInvRS` and the facts that the scheduler gives back give `UnwInvR`. -/
theorem UnwInvRS.toR {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvRS env after rest s) (hown : OwnInvF s) (hnf : NoFresh s) (hO : OthersF s) :
    UnwInvR env after rest s := by
  obtain ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, hC, hU⟩⟩ := h
  · refine ⟨fs, .inl ⟨pre, hfr, hU.toU (fun w hw => ?_) hown hnf hO⟩⟩
    rw [hfr]
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], _, pre, [], List.mem_cons_self .., hw⟩)
    · exact mem_flatU_self (List.mem_cons_of_mem _ hw)
  · refine ⟨fs, .inr ⟨g, hfr, hC, hU.toU (fun w hw => ?_) hown hnf hO⟩⟩
    rw [hfr]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mem_flatU_self (List.mem_cons_self ..)
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], _, true, [],
        List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩)
    · exact mem_flatU_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))

theorem UnwInvRS.rest {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvRS env after rest s) : ∀ w ∈ rest, w ∈ s.frames := by
  obtain ⟨fs, ⟨pre, hfr, -⟩ | ⟨g, hfr, -, -⟩⟩ := h <;> intro w hw <;> rw [hfr]
  · exact List.mem_cons_of_mem _ hw
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw)

/-- The frame rule for `UnwInvRS`: the frames stay, and the cells of the frames of the
unwinding keep their values. -/
theorem UnwInvRS.keep {env : Env} {after : After} {rest : List SFrame} {s s' : State}
    (h : UnwInvRS env after rest s) (hfr' : s'.frames = s.frames)
    (hk : ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → Keeps s s' a)
    (hc : s.conts.size ≤ s'.conts.size) : UnwInvRS env after rest s' := by
  obtain ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, hC, hU⟩⟩ := h
  · refine ⟨fs, .inl ⟨pre, hfr'.trans hfr, hU.keep (fun w hw => hk w ?_) hc⟩⟩
    rw [hfr]
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], _, pre, [], List.mem_cons_self .., hw⟩)
    · exact mem_flatU_self (List.mem_cons_of_mem _ hw)
  · refine ⟨fs, .inr ⟨g, hfr'.trans hfr, hC, hU.keep (fun w hw => hk w ?_) hc⟩⟩
    rw [hfr]
    rcases List.mem_cons.mp hw with rfl | hw
    · exact mem_flatU_self (List.mem_cons_self ..)
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨fs, [], _, true, [],
        List.mem_cons_of_mem _ (List.mem_cons_self ..), hw⟩)
    · exact mem_flatU_self (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hw))

/-- `Waits` and `Chain` of a frame and the frames below it move to a state with the same
heap and the same facts of the rest of the state, where the frames are frames of the
stack (U5e). -/
theorem wc_move {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (hW : Waits env tys B ann S g fs b) (hC : Chain env tys B ann S g.body g.henv fs)
    (hh : S'.heap = S.heap) (hk : S'.kept = S.kept) (hcp : S'.capture = S.capture)
    (hl : S'.lins = S.lins) (hcs : ContsSame S S') (hn : S.nextId ≤ S'.nextId)
    (hsc : ScopesKeep S S')
    (hrt : RootOf S' = RootOf S ∨ RootOf S' = lastBody (.code g :: fs)) (hown : OwnInv S')
    (hsub : ∀ w ∈ SFrame.code g :: fs, w ∈ S'.frames ∨ w ∈ contFrames S') :
    Waits env tys B ann S' g fs b ∧ Chain env tys B ann S' g.body g.henv fs := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hinv⟩ := hW.pos
  have hks : S'.kept.size ≤ S'.heap.size := by rw [hk, hh]; exact hinv.ksz
  have hct : S.conts.size ≤ S'.conts.size := Nat.le_of_eq hcs.size.symm
  refine ⟨waits_keep g fs b hW (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks hown hsub
    (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct hsc, ?_⟩
  exact chain_keep fs g.body g.henv hC (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks hown
    (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct hn
    (fun _ h => h.keep hcs) hsc (rootFits_re hC hrt)

/-- The bottom frame of the stack of an unwinding is the bottom frame of `rest`. -/
theorem UnwInvRS.last {env : Env} {after : After} {w : SFrame} {rest : List SFrame}
    {s : State} (h : UnwInvRS env after (w :: rest) s) :
    lastBody s.frames = lastBody (w :: rest) := by
  obtain ⟨fs, ⟨pre, hfr, -⟩ | ⟨g, hfr, -, -⟩⟩ := h <;> rw [hfr] <;>
    simp [lastBody, List.getLast?_cons_cons]

/-- The state with only the frames `.code g :: fs`. -/
abbrev atG (s : State) (g : Frame) (fs : List SFrame) : State := { s with frames := .code g :: fs }

/-- `UnwTH` while the task does not run (U5e): `UnwInvRS` for the unwinding, and the
invariant of the frames below it, in the state with only these frames. -/
def UnwTHS (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (g : Frame) (fs : List SFrame) (b : BodyId),
    UnwInvRS env (.fail "timeout" g.henv) (.code g :: fs) s ∧
    Waits env tys B ann (atG s g fs) g fs b ∧
    AtTimeout env g ∧ Chain env tys B ann (atG s g fs) g.body g.henv fs ∧ TmOk env tys B ∧
    env.tys = tys ∧
    ∀ z ∈ s.expired, ∀ th, SFrame.timeout z th ∉ (SFrame.code g :: fs).takeWhile (fun w => !isUnwind w)

theorem UnwTH.toS {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTH env tys B ann s) :
    UnwTHS env tys B ann s := by
  obtain ⟨g, fs, b, hU, hW, hat, hC, -, htm, hty, hnl⟩ := h
  have hrs := unwInvR_rest hU
  have hown : OwnInv (atG s g fs) :=
    own_subC (unwInvR_own hU) rfl rfl rfl (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, hrs w hw, l, hl⟩)
      (Nat.le_refl _) (contsSame_of_eq rfl) (hb := fun _ h => noBelow_cell
        (L := SFrame.code g :: fs) (by rw [belowU_code]; exact chain_belowU_nil _ _ hC) h)
  obtain ⟨hW', hC'⟩ := wc_move (S' := atG s g fs) hW hC rfl rfl rfl rfl (contsSame_of_eq rfl)
    (Nat.le_refl _) (ScopesKeep.of_view rfl) (.inl rfl) hown (fun w hw => .inl hw)
  exact ⟨g, fs, b, hU.toS, hW', hat, hC', htm, hty, hnl⟩

/-- `UnwTHS` and the facts that the scheduler gives back give `UnwTH`. -/
theorem UnwTHS.toTH {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTHS env tys B ann s)
    (hown : OwnInvF s) (hnf : NoFresh s) (hO : OthersF s) (hks : s.kept.size ≤ s.heap.size) :
    UnwTH env tys B ann s := by
  obtain ⟨g, fs, b, hU, hW, hat, hC, htm, hty, hnl⟩ := h
  have hU' := hU.toR hown hnf hO
  obtain ⟨hW', hC'⟩ := wc_move (S' := s) hW hC rfl rfl rfl rfl (contsSame_of_eq rfl)
    (Nat.le_refl _) (ScopesKeep.of_view rfl) (.inl rfl) (unwInvR_own hU')
    (fun w hw => .inl (unwInvR_rest hU' w hw))
  exact ⟨g, fs, b, hU', hW', hat, hC', hks, htm, hty, hnl⟩

/-- `OwnInvF` gives `OwnInv`: the cells of the frames are cells of the flat frames. -/
theorem OwnInvF.toOwn {s : State} (h : OwnInvF s) : OwnInv s := h

/-- The frame rule for the stack of a task preempted in the unwinding of `UnwTH` (as
`unwTS_sw`). The expired ids after the step were expired before it. -/
theorem unwTHS_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : UnwTHS env tys B ann (swState s i)) (hi : i ≠ s.cur) (hi' : i ≠ s'.cur)
    (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') (hbg : BgKeep s s') (hown : OwnInvF s')
    (hks : s'.kept.size ≤ s'.heap.size) (hx : ∀ z ∈ s'.expired, z ∈ s.expired) :
    UnwTHS env tys B ann (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  have hflat : ∀ w ∈ flatU (swState s i).frames, w ∈ taskFrames s := by
    intro w hw
    rw [swState_frames _ hi] at hw
    cases ht : s.tasks[i]? with
    | none => rw [ht] at hw; cases hw
    | some t => rw [ht] at hw; exact task_mem_taskFrames hi ht hw
  obtain ⟨g, fs, b, hU, hW, hat, hC, htm, hty, hnl⟩ := h
  have hrs := hU.rest
  have hown' : OwnInv (atG (swState s' i) g fs) :=
    own_subC (own_sw hi' hc' hown).toOwn rfl rfl rfl
      (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, by rw [hfr]; exact hrs w hw, l, hl⟩) (Nat.le_refl _)
      (contsSame_of_eq rfl) (hb := fun _ h => noBelow_cell
        (L := SFrame.code g :: fs) (by rw [belowU_code]; exact chain_belowU_nil _ _ hC) h)
  have hh : ∀ w ∈ SFrame.code g :: fs, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps (atG (swState s i) g fs) (atG (swState s' i) g fs) a ∧
        (atG (swState s' i) g fs).kept.getD a false = (atG (swState s i) g fs).kept.getD a false ∧
        LinKeepAt (atG (swState s i) g fs) (atG (swState s' i) g fs) a :=
    fun w hw l a ha => hOK w (hflat w (mem_flatU_self (hrs w hw))) l a ha
  have hro : RootOf (atG (swState s' i) g fs) = RootOf (atG (swState s i) g fs) := by
    show RootOf (swState s' i) = RootOf (swState s i)
    rw [rootOf_sw, rootOf_sw, hfr]
  refine ⟨g, fs, b, hU.keep hfr (fun w hw l a ha => (hOK w (hflat w hw) l a ha).1) hbg.2.1,
    waits_keep g fs b hW (fun w hw l a ha => ⟨(hh w hw l a ha).1, (hh w hw l a ha).2.1⟩) hbg.1
      hks hown' (fun w hw => .inl hw) (fun w hw l a ha => (hh w hw l a ha).2.2) hbg.2.1
      (hbg.2.2.2.2.sw i),
    hat, ?_, htm, hty, fun z hz => hnl z (hx z hz)⟩
  exact chain_keep fs g.body g.henv hC
    (fun w hw l a ha => ⟨(hh w (List.mem_cons_of_mem _ hw) l a ha).1,
      (hh w (List.mem_cons_of_mem _ hw) l a ha).2.1⟩) hbg.1 hks hown'
    (fun w hw => .inl (List.mem_cons_of_mem _ hw))
    (fun w hw l a ha => (hh w (List.mem_cons_of_mem _ hw) l a ha).2.2) hbg.2.1 hbg.2.2.1
    hbg.2.2.2.1 (hbg.2.2.2.2.sw i) (fun h => h.of_eq hro)


/-- The wake value of a sleeper that is ready (U5b.2c): the unit of its timer, or no value
when a timeout woke it. Then an id of a mark of its stack is expired, so the timeout fires
at the start of its quantum. -/
def WokeVal (S : State) (v : Option Val) : Prop :=
  v = some .unit ∨ (v = none ∧ ∃ x ∈ S.expired, TmIn x S.frames)

/-- `WokeVal` in another state with the same frames and expired ids. -/
theorem WokeVal.congr {S S' : State} {v : Option Val} (h : WokeVal S v) (hf : S'.frames = S.frames)
    (he : S'.expired = S.expired) : WokeVal S' v :=
  h.imp id fun ⟨hv, x, hx, hm⟩ => ⟨hv, x, he ▸ hx, hf ▸ hm⟩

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
    (t.st = .ready ∧ t.suspended = true ∧ WokeVal S t.wake ∧ SleepInv0 env tys B ann S) ∨
    (t.st = .blocked ∧ t.wait = some .sleep ∧ t.suspended = true ∧ t.wake = none ∧
      SleepInv0 env tys B ann S) ∨
    (t.st = .done ∧ (t.scope = none → ∃ r, t.result = some r) ∧ S.frames = []) ∨
    (t.st = .blocked ∧ ((∃ sid, t.wait = some (.scope sid)) ∨ ∃ j, t.wait = some (.join j)) ∧
      t.suspended = true ∧
      t.wake = none ∧ StackInv0 env tys B ann S ∧ PreMoveS env tys S) ∨
    (t.st = .ready ∧ t.suspended = false ∧ t.wake = none ∧ UnwTS env tys B S) ∨
    (t.st = .ready ∧ t.suspended = false ∧ t.wake = none ∧ UnwTHS env tys B ann S)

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
    (hOK : OthersKept s s') (hbg : BgKeep s s') (hmf : MarkFrom s s') (hms : MarkSep s)
    (hown : OwnInvF s') (hks : s'.kept.size ≤ s'.heap.size)
    (hxs : ∀ z ∈ s'.expired, z ∈ s.expired) :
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
    ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, h3,
      unwTHS_sw h4 hj hj' hc' htm hOK hbg hown hks hxs⟩)))))
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, unwTS_sw h4 hj hj' htm hOK hbg⟩)))))
  · exact .inl ⟨h1, h3, stackInv0_sw h4 h5 hj hj' hc' htm hOK hbg hown hks, h5.frames hfr⟩
  · refine .inr (.inl ⟨h1, h2, h3.imp id fun ⟨hv, x, hx, hm⟩ => ⟨hv, x, ?_, hfr ▸ hm⟩,
      sleepInv0_sw h4 hj hj' hc' htm hOK hbg hown hks⟩)
    have hm' : TmIn x (StackOf s j) := by rw [stackOf_ne hj, ← swState_frames s hj]; exact hm
    exact hms.keep_exp hmf hj hm' hx
  · exact .inr (.inr (.inl ⟨h1, h2, h3, h4, sleepInv0_sw h5 hj hj' hc' htm hOK hbg hown hks⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, h2, hfr.trans h3⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, h4,
      stackInv0_sw h5 h6 hj hj' hc' htm hOK hbg hown hks, h6.frames hfr⟩))))

/-- The frames of a stack in an unwinding, with the frames of the unwinding. -/
theorem unwInvR_flat {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) :
    ∃ W, FramesU env s W ∧ ∀ w ∈ flatU s.frames, w ∈ W ∨ isUnwind w = true := by
  obtain ⟨fs, ⟨pre, hfr, hU⟩ | ⟨g, hfr, -, hU⟩⟩ := h
  · have hc := hU.code
    have hr : flatU rest = rest :=
      flatU_of_noUnwind (allCode_noU fun w hw => hc w (List.mem_append_right _ hw))
    refine ⟨_, hU, fun w hw => ?_⟩
    rw [hfr] at hw
    unfold flatU at hw hr
    rw [List.flatMap_cons, hr] at hw
    simp only [flatW, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with (hw | rfl) | hw
    · exact .inl (List.mem_append_left _ hw)
    · exact .inr rfl
    · exact .inl (List.mem_append_right _ hw)
  · have hc := hU.code
    have hr : flatU rest = rest :=
      flatU_of_noUnwind (allCode_noU fun w hw =>
        hc w (List.mem_cons_of_mem _ (List.mem_append_right _ hw)))
    refine ⟨_, hU, fun w hw => ?_⟩
    rw [hfr] at hw
    unfold flatU at hw hr
    rw [List.flatMap_cons, List.flatMap_cons, hr] at hw
    simp only [flatW, List.mem_append, List.mem_cons, List.not_mem_nil,
      or_false] at hw
    rcases hw with rfl | (hw | rfl) | hw
    · exact .inl (List.mem_cons_self ..)
    · exact .inl (List.mem_cons_of_mem _ (List.mem_append_left _ hw))
    · exact .inr rfl
    · exact .inl (List.mem_cons_of_mem _ (List.mem_append_right _ hw))

theorem unwind_cellOf {w : SFrame} (hw : isUnwind w = true) (l : LocalId) : w.cellOf l = none := by
  cases w <;> first | rfl | simp [isUnwind] at hw

/-- In an unwinding, `OwnInv` holds with the frames of the unwinding. -/
theorem unwInvR_ownF {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : OwnInvF s := by
  obtain ⟨W, hU, hsub⟩ := unwInvR_flat h
  refine own_subC hU.own rfl rfl rfl (fun x ⟨w, hw, l, hl⟩ => .inl ⟨w, ?_, l, hl⟩)
    (Nat.le_refl _) (contsSame_of_eq rfl) (hb := fun x ⟨w, hw, l, hl⟩ => .inl ⟨w, ?_, l, hl⟩)
  · rcases hsub w (mem_flatU_self hw) with hw | hw
    · exact hw
    · rw [unwind_cellOf hw] at hl; cases hl
  · rcases hsub w (mem_flatU_of_belowU hw) with hw | hw
    · exact hw
    · rw [unwind_cellOf hw] at hl; cases hl

/-- In an unwinding, `Others` holds with the frames of the unwinding. -/
theorem unwInvR_othersF {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : OthersF s := by
  obtain ⟨W, hU, hsub⟩ := unwInvR_flat h
  refine hU.ot.virt (s' := s) (W' := flatU s.frames) (fun w hw l a ha => ?_) rfl rfl
    (Nat.le_refl _)
  rcases hsub w hw with hw | hw
  · exact ⟨w, hw, l, ha⟩
  · rw [unwind_cellOf hw] at ha; cases ha

/-- A stack with `StackInv` has the ownership invariant, and the `kept` table has no
more entries than the heap. -/
theorem stackInv_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  rcases h with ⟨⟨f, ws, bd, hfr, -, -, hat, -⟩, -⟩ | hf | ⟨⟨r, hu, hks⟩, -⟩ | hD | ⟨_, _, hU, hks, -⟩ |
    ⟨_, _, _, hU, -, -, -, hks, -⟩
  rotate_right
  · exact ⟨unwInvR_own hU, hks⟩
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
