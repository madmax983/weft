/-
Weft Track M, stage M10 part 2 (step 2d.2): the invariant of each task for the
scheduler with N tasks.

A task that does not run is ready (its stack has `StackInv0` and the strong `PreMove`),
done (a result and no frame), or asleep (its stack has `SleepInv0`). The frame rules
`stackInv0_keep` and `sleepInv0_keep` keep these facts over a step of the running task.
-/
import Weft.Safety.SleepFresh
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
    (hcd : ∀ j h, ClauseDone S j h → ClauseDone S' j h) (hsco : ScopesKeep S S')
    (hro : RootOf S' = RootOf S ∨ RootOf S' = lastBody S.frames)
    (hsz : S.sims.size ≤ S'.sims.size := by sims_le)
    (hot : OthersHoldB S S' := by others_heapB) (hkm : KMineUp S S' := by kmine) :
    SleepInv0 env tys B ann S' := by
  obtain ⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, hfr, hB, hb, hr, htys, hblk, hc0,
    hi0, hcl, hkd, hp, hch, hkl, hinv, hc, hd, hvw, hpm, hid, hfo⟩ := h
  have hf : SFrame.code f ∈ S.frames := by rw [hfr]; exact List.mem_cons_self ..
  have hws : ∀ w ∈ ws, w ∈ S.frames := fun w hw => by
    rw [hfr]; exact List.mem_cons_of_mem _ hw
  exact ⟨f, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, hfr'.trans hfr, hB, hb, hr, htys,
    hblk, hc0, hi0, hcl, hkd, hp, hch, hkl,
    inv_keep (hbs := fun he => absurd he (erefFree_none (erefFree_args hfo.2.2.2 args.toList)))
      (hot := fun he => absurd he (erefFree_none (erefFree_args hfo.2.2.2 args.toList)))
      hinv ⟨ws, hfr'.trans hfr⟩
      (fun l a ha => ⟨(hK _ hf l a ((cellOf_code f l a).mpr ha)).1,
        (hK _ hf l a ((cellOf_code f l a).mpr ha)).2.1⟩) hks' (by rw [hfr'])
      (fun w hw l a ha => (hK w (List.mem_of_mem_tail hw) l a ha).1) hown' hkc
      (fun l a ha => (hK _ hf l a ((cellOf_code f l a).mpr ha)).2.2) hct hsco,
    chain_keep (hob := hot) ws f.body f.henv hc (fun w hw l a ha => ⟨(hK w (hws w hw) l a ha).1,
      (hK w (hws w hw) l a ha).2.1⟩) hkc hks' hown'
      (fun w hw => .inl (by rw [hfr']; exact hws w hw))
      (fun w hw l a ha => (hK w (hws w hw) l a ha).2.2) hct hnid hcd hsco
      (rootFits_re hc (hfr ▸ hro)),
    by rw [hfr']; exact hd,
    views_keep (hot := fun _ => hot) hvw rfl (fun l a h => .inl ⟨l, h⟩) (fun w hw y a hy => (hK w (hws w hw) y a hy).1)
      hkc, hpm, fun p hp => Nat.lt_of_lt_of_le (hid p hp) hnid, hfo⟩

/-- `PreMoveS` reads only the frames. -/
theorem PreMoveS.frames {env : Env} {tys : Tys} {S S' : State} (h : PreMoveS env tys S)
    (hf : S'.frames = S.frames) : PreMoveS env tys S' :=
  fun f ws bd hfr hb => h f ws bd (hf ▸ hfr) hb

/-- The frames of a stack that sleeps are code frames and marks, or the frame of an
`on abort` function on its unwinding (U5f.6c). -/
theorem sleepInv0_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv0 env tys B ann s) :
    AllCode s.frames ∨ OnAbShape env s.frames := by
  obtain ⟨f, ws, _, _, _, _, _, _, _, _, _, _, _, hfr, -, -, -, -, -, -, -, -, -, -, -, -, -, hc,
    -⟩ := h
  rw [hfr]
  exact chain_code' f ws hc

/-- Each `sim` mark of a sleeping stack of the fragment names a simulation (stage S). -/
theorem sleepInv0_simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv0 env tys B ann s) :
    SimBD s.sims.size s.frames := by
  obtain ⟨f, ws, _, _, _, _, _, _, _, _, _, _, _, hfr, -, -, -, -, -, -, -, -, -, -, -, -, -, hc,
    -⟩ := h
  rw [hfr]
  refine simBD_cons ?_ rfl (chain_simB _ ws _ _ (Nat.le_refl _) hc)
  intro _ _ e; cases e

/-- No frame of a sleeping stack of the fragment is a `sim` mark when the state has no simulation (stage S). -/
theorem sleepInv0_noSim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (hz : s.sims.size = 0) (h : SleepInv0 env tys B ann s) :
    NoSimD s.frames := by
  obtain ⟨f, ws, _, _, _, _, _, _, _, _, _, _, _, hfr, -, -, -, -, -, -, -, -, -, -, -, -, -, hc,
    -⟩ := h
  rw [hfr]
  refine noSimD_cons ?_ rfl (chain_noSim hz _ ws _ _ (Nat.le_refl _) hc)
  intro _ _ e; cases e

theorem sleepInv0_flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepInv0 env tys B ann s) :
    UnwFlat s.frames :=
  (sleepInv0_code h).elim AllCode.flat OnAbShape.flat

/-- The frame rule for the stack of a task that sleeps and does not run (as
`stackInv0_sw`). -/
theorem sleepInv0_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : SleepInv0 env tys B ann (swState s i))
    (hi : i ≠ s.cur) (hi' : i ≠ s'.cur) (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') (hown : OwnInvF s')
    (hks : s'.kept.size ≤ s'.heap.size) (hcur : s'.cur = s.cur)
    (htkA : TasksFr s s') (hpar : ParKeep i s s')
    (hoth : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner ≠ s.cur →
      s'.scopes[x]? = some sc) :
    SleepInv0 env tys B ann (swState s' i) :=
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  sleepInv0_keep (hkm := hbg.kmA.at i) h hfr
    (fun w hw l a ha => hOK.sw hi hi' htk w (mem_flatU_self hw) l a ha) hbg.1
    ((own_sw hi' hc' hown).of_flat (by rw [hfr]; exact sleepInv0_flat h)) hks
    hbg.2.1 hbg.2.2.1 hbg.2.2.2.1 (hbg.2.2.2.2.1.sw i)
    (.inr (by rw [rootOf_sw, swState_frames _ hi', swState_frames _ hi, htk]))
    (by simpa [swState] using hbg.2.2.2.2.2.1)
    (by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv, -⟩ := id h
      exact othersHoldB_sw hinv.own hcur hc' htkA hOK hpar hoth)

/-- A frame of a fresh record of a task `j` that does not run is a frame of the other
tasks before and after a step that keeps the records of `j` (U5g.3). -/
theorem cont_sw_task {s s' : State} {j : Nat} (hj : j ≠ s.cur) (hj' : j ≠ s'.cur)
    (hhs : HeldSame s s') {w : SFrame} (hw : w ∈ contFrames (swState s j)) :
    w ∈ taskFrames s ∧ w ∈ taskFrames s' := by
  have hw' : w ∈ s.conts.toList.flatMap (freshFrT j) := hw
  obtain ⟨r, hr, hwr⟩ := List.mem_flatMap.mp hw'
  unfold freshFrT at hwr
  by_cases ho : r.owner = j
  · simp only [ho, ↓reduceIte] at hwr
    have hst : r.st = .fresh := by
      unfold freshFr at hwr
      cases e : r.st with
      | fresh => rfl
      | _ => rw [e] at hwr; cases hwr
    obtain ⟨k, hk, e⟩ := List.getElem_of_mem hr
    have hk0 : s.conts[k]? = some r := by
      rw [← Array.getElem?_toList, ← e]; exact List.getElem?_eq_getElem hk
    have hk1 := hhs k r hk0 hst (by rw [ho]; exact hj)
    have hm : ∀ {X : State}, X.conts[k]? = some r → j ≠ X.cur → w ∈ taskFrames X := by
      intro X hX hjX
      refine List.mem_append_left _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨r, ?_, ?_⟩))
      · rw [← Array.getElem?_toList] at hX; exact List.mem_of_getElem? hX
      · unfold freshFrO; rw [ho]; simp only [hjX, ↓reduceIte]; exact hwr
    exact ⟨hm hk0 hj, hm hk1 hj'⟩
  · simp only [ho, ↓reduceIte] at hwr; cases hwr

/-- The frame rule for the stack of a task that sleeps in a clause with a fresh
continuation and does not run (U5g.3, as `sleepInv0_sw`). -/
theorem sleepF_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : SleepF env tys B ann (swState s i))
    (hi : i ≠ s.cur) (hi' : i ≠ s'.cur) (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') (hown : OwnInvF s')
    (hks : s'.kept.size ≤ s'.heap.size) (hcur : s'.cur = s.cur)
    (htkA : TasksFr s s') (hpar : ParKeep i s s')
    (hoth : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner ≠ s.cur →
      s'.scopes[x]? = some sc) (hNS : NFSettled s) :
    SleepF env tys B ann (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  have hkA := hbg.kmA
  have hhs : HeldSame s s' := hkA.2.1
  refine sleepF_keep (S := swState s i) (S' := swState s' i) h hfr rfl
    (fun w hw l a ha => (List.mem_append.mp hw).elim
      (fun hw => hOK.sw hi hi' htk w (mem_flatU_self hw) l a ha)
      (fun hw => by
        obtain ⟨h1, h2⟩ := cont_sw_task hi hi' hhs hw
        obtain ⟨e1, e2, e3, -⟩ := hOK w h1 h2 l a ha
        exact ⟨e1, e2, e3⟩)) hbg.1
    ((own_sw hi' hc' hown).of_flat (by rw [hfr]; exact (sleepF_code h).flat)) hks
    hbg.2.1 hbg.2.2.1 hbg.2.2.2.1 (hbg.2.2.2.2.1.sw i)
    (.inr (by rw [rootOf_sw, swState_frames _ hi', swState_frames _ hi, htk]))
    (by simpa [swState] using hbg.2.2.2.2.2.1)
    (by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hinv, -⟩ := id h
      exact othersHoldB_sw hinv.own hcur hc' htkA hOK hpar hoth)
    (hkA.at i)
    (fun k r hk hst ho => hhs k r hk hst (by rw [show r.owner = i from ho]; exact hi))
    (fun k r' hk hst ho => ?_) (hkA.2.2 hNS)
  have ho' : r'.owner = i := ho
  rcases KMineAll0.back hkA.1 hk hst with ⟨r, hr, hrs, e⟩ | ⟨-, e⟩
  · have := hhs k r hr hrs (by rw [← e, ho']; exact hi)
    have hk' : s'.conts[k]? = some r' := hk
    rw [hk'] at this; cases this; exact hr
  · exact absurd (e.symm.trans ho') (Ne.symm hi)

/-- The frame rule for a task that does not run and waits at the first step of the
unwinding of `FreshW` (U5g.3 part A4): the frame rule of `SleepF` for the stack before the
unwinding. -/
theorem freshW_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : FreshW env tys B ann (swState s i))
    (hi : i ≠ s.cur) (hi' : i ≠ s'.cur) (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') (hown : OwnInvF s')
    (hks : s'.kept.size ≤ s'.heap.size) (hcur : s'.cur = s.cur)
    (htkA : TasksFr s s') (hpar : ParKeep i s s')
    (hoth : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner ≠ s.cur →
      s'.scopes[x]? = some sc) (hNS : NFSettled s) :
    FreshW env tys B ann (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  obtain ⟨A, rest, af, hf0, hlen, hS, hab, haf⟩ := h
  have hf1 : (swState s' i).frames = .unwind A [] af false [] :: rest := hfr.trans hf0
  have hmem : ∀ {X : State}, X.frames = .unwind A [] af false [] :: rest → ∀ w ∈ A ++ rest,
      w ∈ flatU X.frames := fun {X} hX w hw => by
    rw [hX]
    rcases List.mem_append.mp hw with hw | hw
    · exact mem_flatU.mpr (.inr ⟨A, [], af, false, [], List.mem_cons_self .., hw⟩)
    · exact mem_flatU.mpr (.inl (List.mem_cons_of_mem _ hw))
  have hkA := hbg.kmA
  have hhs : HeldSame s s' := hkA.2.1
  refine ⟨A, rest, af, hf1, hlen, ?_, hab, haf⟩
  refine sleepF_keep (S := { swState s i with frames := A ++ rest })
    (S' := { swState s' i with frames := A ++ rest }) hS rfl rfl
    (fun w hw l a ha => (List.mem_append.mp hw).elim
      (fun hw => hOK.sw hi hi' htk w (hmem hf0 w hw) l a ha)
      (fun hw => by
        obtain ⟨h1, h2⟩ := cont_sw_task hi hi' hhs hw
        obtain ⟨e1, e2, e3, -⟩ := hOK w h1 h2 l a ha
        exact ⟨e1, e2, e3⟩)) hbg.1
    (own_subC (own_sw hi' hc' hown) rfl rfl rfl
      (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, hmem hf1 w hw, l, hl⟩) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl)) hks
    hbg.2.1 hbg.2.2.1 hbg.2.2.2.1 (hbg.2.2.2.2.1.sw i)
    (.inl (by
      show RootOf (swState s' i) = RootOf (swState s i)
      rw [rootOf_sw, rootOf_sw, hfr]))
    (by simpa [swState] using hbg.2.2.2.2.2.1)
    (by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
        hinv, -⟩ := id hS
      exact othersHoldB_swW hinv.own hcur hc' htkA hOK hpar hoth)
    (hkA.at i)
    (fun k r hk hst ho => hhs k r hk hst (by rw [show r.owner = i from ho]; exact hi))
    (fun k r' hk hst ho => ?_) (hkA.2.2 hNS)
  have ho' : r'.owner = i := ho
  rcases KMineAll0.back hkA.1 hk hst with ⟨r, hr, hrs, e⟩ | ⟨-, e⟩
  · have := hhs k r hr hrs (by rw [← e, ho']; exact hi)
    have hk' : s'.conts[k]? = some r' := hk
    rw [hk'] at this; cases this; exact hr
  · exact absurd (e.symm.trans ho') (Ne.symm hi)

/-- The result of task `t` fits its handles (M10 part 3, step 3f): the task is in no
scope, it has no result (it runs, or a `join` took the result), its result is a value of
the shape of its record (stage SR, `Task.shape`), or the task failed or was cancelled
(stage X4: then each body can abort, and the program has a scope). -/
def ResFits (env : Env) (tys : Tys) (B : BodyId → Prop) (t : Weft.Sem.Task) : Prop :=
  t.scope = none ∨ t.result = none ∨
    ((∀ k, t.shape = some k → ∃ v, t.result = some (.ok v) ∧ ValOk k v) ∧
      ∀ v, t.result = some (.ok v) → NoLin v) ∨
    (((∃ m, t.result = some (.failed m)) ∨ t.result = some .cancelled) ∧ AllAbort env tys B ∧
      ¬ NoScopes env B)

/-- The simulation `o` of a task record is one of the first `n` simulations, or the record
names no simulation (stage S: a task that a body of `sim.run` spawns names the
simulation). -/
def SimTo (n : Nat) (o : Option Nat) : Prop := ∀ si, o = some si → si < n

theorem SimTo.none (n : Nat) : SimTo n none := fun _ e => by cases e

theorem SimTo.mono {n m : Nat} {o : Option Nat} (h : SimTo n o) (hm : n ≤ m) : SimTo m o :=
  fun si e => Nat.lt_of_lt_of_le (h si e) hm

/-- The fields of a task record that the scheduler of the first cut needs (M10 part 2):
a cancel only of a child in a program that can abort (stage X), a simulation of the first `n` (stage S), a handle that the unwinder ended only for a child (stage X3; a
`join` consumes the handle of a task that is done, step 3f). A child of a scope (M10 part 3) is only in a
program with a scope. -/
def TaskOkN (env : Env) (tys : Tys) (B : BodyId → Prop) (n : Nat) (t : Weft.Sem.Task) : Prop :=
  (t.handle = .aborted → t.scope ≠ none) ∧ (t.cancel = true → AllAbort env tys B ∧ t.scope ≠ none) ∧
    (SimTo n t.sim ∧ t.simWorker = 0) ∧ (t.scope = none ∨ (¬ NoScopes env B ∧ ¬ NoSpawnE env)) ∧
    ResFits env tys B t

theorem TaskOkN.mono {env : Env} {tys : Tys} {B : BodyId → Prop} {n m : Nat} {t : Weft.Sem.Task}
    (h : TaskOkN env tys B n t) (hm : n ≤ m) : TaskOkN env tys B m t :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1.mono hm, h.2.2.1.2⟩, h.2.2.2⟩

/-- In a program with no `spawn`, no task is a child. -/
theorem TaskOkN.scope_none {env : Env} {tys : Tys} {B : BodyId → Prop} {n : Nat}
    {t : Weft.Sem.Task} (h : TaskOkN env tys B n t) (hn : NoSpawnE env) : t.scope = none :=
  h.2.2.2.1.resolve_right fun h => h.2 hn

/-- `UnwInvR` with `FramesUS`. -/
def UnwInvRS (env : Env) (after : After) (rest : List SFrame) (s : State) : Prop :=
  ∃ W, UnwAt env s after rest s.frames W ∧ FramesUS env s W

/-- `FramesUS` and the facts that the scheduler gives back give `FramesU`. -/
theorem FramesUS.toU {env : Env} {s : State} {W : List SFrame} (h : FramesUS env s W)
    (hsub : ∀ w ∈ W, w ∈ flatU s.frames) (hown : OwnInvF s) (hnf : NoFresh s)
    (hO : OthersF s) : FramesU env s W :=
  ⟨own_subC hown rfl rfl rfl (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, hsub w hw, l, hl⟩) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl),
    h.disj, h.each, hnf,
    Others.virt (s := s) (W := flatU s.frames) hO (fun w hw l a ha => ⟨w, hsub w hw, l, ha⟩) rfl rfl
      (Nat.le_refl _), h.lentIn⟩

/-- The cells of a stack with `UnwInvRS` are addresses of the heap. -/
theorem UnwInvRS.lt {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvRS env after rest s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  intro w hw l a ha
  obtain ⟨W, hA, hU⟩ := h
  rcases hA.flat hU.code w hw with hw | hw
  · exact hU.lt w hw l a ha
  · obtain ⟨w', hw', l', hl'⟩ := hw l a ha
    exact hU.lt w' hw' l' a hl'

theorem UnwInvR.toS {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : UnwInvRS env after rest s := by
  obtain ⟨W, hA, hU⟩ := h
  exact ⟨W, hA, ⟨hU.disj, hU.each, hU.lentIn⟩⟩

/-- `UnwInvRS` and the facts that the scheduler gives back give `UnwInvR`. -/
theorem UnwInvRS.toR {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvRS env after rest s) (hown : OwnInvF s) (hnf : NoFresh s) (hO : OthersF s) :
    UnwInvR env after rest s := by
  obtain ⟨W, hA, hU⟩ := h
  exact ⟨W, hA, hU.toU hA.sub hown hnf hO⟩

theorem UnwInvRS.rest {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvRS env after rest s) : ∀ w ∈ rest, w ∈ s.frames :=
  h.choose_spec.1.rest

/-- The frame rule for `UnwInvRS`: the frames stay, and the cells of the frames of the
unwinding keep their values and the records of their linear values. -/
theorem UnwInvRS.keep {env : Env} {after : After} {rest : List SFrame} {s s' : State}
    (h : UnwInvRS env after rest s) (hfr' : s'.frames = s.frames)
    (hk : ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ LinKeepAt s s' a)
    (hc : s.conts.size ≤ s'.conts.size) (hsz : MarksLe s s') :
    UnwInvRS env after rest s' := by
  obtain ⟨W, hA, hU⟩ := h
  exact ⟨W, by rw [hfr']; exact hA.mono hsz.tsk, hU.keep (fun w hw => hk w (hA.sub w hw)) hc hsz⟩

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
    (hsub : ∀ w ∈ SFrame.code g :: fs, w ∈ S'.frames ∨ w ∈ contFrames S')
    (hsz : S.sims.size ≤ S'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld S b → ForkHeld S' b := by fork_held) :
    Waits env tys B ann S' g fs b ∧ Chain env tys B ann S' g.body g.henv fs := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, -, -, -, hinv⟩ := hW.pos
  have hks : S'.kept.size ≤ S'.heap.size := by rw [hk, hh]; exact hinv.ksz
  have hct : S.conts.size ≤ S'.conts.size := Nat.le_of_eq hcs.size.symm
  refine ⟨waits_keep (hob := othersHoldB_of_eq hfh hh) g fs b hW (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks hown hsub
    (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct hsc, ?_⟩
  exact chain_keep (hob := othersHoldB_of_eq hfh hh) fs g.body g.henv hC (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks hown
    (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct hn
    (fun _ _ h => h.keep hcs) hsc (rootFits_re hC hrt)

/-- `wc_move` for a frame that waits at a call or at a `Fork` (`WaitsK`, stage FK). -/
theorem wcK_move {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} {g : Frame} {fs : List SFrame} {b : BodyId}
    (hW : WaitsK env tys B ann S g fs b) (hC : Chain env tys B ann S g.body g.henv fs)
    (hh : S'.heap = S.heap) (hk : S'.kept = S.kept) (hcp : S'.capture = S.capture)
    (hl : S'.lins = S.lins) (hcs : ContsSame S S') (hn : S.nextId ≤ S'.nextId)
    (hsc : ScopesKeep S S')
    (hrt : RootOf S' = RootOf S ∨ RootOf S' = lastBody (.code g :: fs)) (hown : OwnInv S')
    (hsub : ∀ w ∈ SFrame.code g :: fs, w ∈ S'.frames ∨ w ∈ contFrames S')
    (hsz : S.sims.size ≤ S'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld S b → ForkHeld S' b := by fork_held) :
    WaitsK env tys B ann S' g fs b ∧ Chain env tys B ann S' g.body g.henv fs := by
  rcases hW with hW | ⟨sid, ts, hF⟩
  · exact (wc_move hW hC hh hk hcp hl hcs hn hsc hrt hown hsub hsz hfh).imp_left .inl
  obtain ⟨-, -, bd, _, _, -, -, hinv⟩ := hF.dropT
  have hks : S'.kept.size ≤ S'.heap.size := by rw [hk, hh]; exact hinv.ksz
  have hct : S.conts.size ≤ S'.conts.size := Nat.le_of_eq hcs.size.symm
  refine ⟨.inr ⟨sid, ts, forkWaits_keepP (hob := othersHoldB_of_eq hfh hh) g fs sid ts hF
    (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks hown
    (fun w hw => (hsub w hw).imp id park_of_cont)
    (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct hsc⟩, ?_⟩
  exact chain_keep (hob := othersHoldB_of_eq hfh hh) fs g.body g.henv hC (fun _ _ _ _ _ => ⟨keeps_of_eq (by rw [hh]), by rw [hk]⟩)
    (fun _ hx => ⟨keeps_of_eq (by rw [hh]), by rw [hcp]; exact hx⟩) hks hown
    (fun w hw => hsub w (List.mem_cons_of_mem _ hw)) (fun _ _ _ _ _ => linKeepAt_of_eq hl) hct hn
    (fun _ _ h => h.keep hcs) hsc (rootFits_re hC hrt)

/-- The bottom frame of the stack of an unwinding is the bottom frame of `rest`. -/
theorem UnwInvRS.last {env : Env} {after : After} {w : SFrame} {rest : List SFrame}
    {s : State} (h : UnwInvRS env after (w :: rest) s) :
    lastBody s.frames = lastBody (w :: rest) :=
  h.choose_spec.1.last

/-- The state with only the frames `.code g :: fs`. -/
abbrev atG (s : State) (g : Frame) (fs : List SFrame) : State := { s with frames := .code g :: fs }

/-- What an unwinding on the frame `g` does at its end (stage X): it gives a value to the
destination of `g` (`UnwD`), or `fail` runs with the handlers of `g`, which waits at a call
of `with_timeout` (`UnwTH`). The ids of the handlers of `g` are less than `n`. -/
def AfterG (env : Env) (tys : Tys) (B : BodyId → Prop) (n : Nat) (after : After) (g : Frame) :
    Prop :=
  (AllAbort env tys B ∧ ∃ v bd l nn k, after = .deliver v ∧ (∀ p ∈ g.henv, p.2 < n) ∧
    env.prog.bodies[g.body]? = some bd ∧ g.pending = some ⟨⟨l, #[]⟩, some nn⟩ ∧
    kindOf tys bd l = some k ∧ ValOk k v) ∨
  ((∃ m, after = .fail m g.henv) ∧ AtMark env g ∧ TmOk env tys B)

theorem AfterG.mono {env : Env} {tys : Tys} {B : BodyId → Prop} {n m : Nat} {after : After}
    {g : Frame} (h : AfterG env tys B n after g) (hm : n ≤ m) : AfterG env tys B m after g :=
  h.imp (fun ⟨ha, v, bd, l, nn, k, h1, h2, h3⟩ =>
    ⟨ha, v, bd, l, nn, k, h1, fun p hp => Nat.lt_of_lt_of_le (h2 p hp) hm, h3⟩) id

/-- An unwinding on light frames while its task does not run (stage X): the abort of the
task (`UnwF`) or a timeout that no handler takes (`UnwT`). -/
def UnwLS (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State) : Prop :=
  ∃ after rest, UnwInvRS env after rest s ∧ UnwKindL env tys B after rest ∧ BotFits rest

/-- An unwinding on a frame that waits while its task does not run (stage X): `UnwD` or
`UnwTH`. The frames below the unwinding have their invariant in the state with only these
frames. -/
def UnwHS (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  ∃ (g : Frame) (fs : List SFrame) (b : BodyId) (after : After),
    UnwInvRS env after (.code g :: fs) s ∧ WaitsK env tys B ann (atG s g fs) g fs b ∧
    Chain env tys B ann (atG s g fs) g.body g.henv fs ∧ AfterG env tys B s.nextId after g ∧
    env.tys = tys ∧ ((∃ m, after = .fail m g.henv) ∨ Waits env tys B ann (atG s g fs) g fs b)

/-- An unwinding of the task that runs, with no fresh continuation (stage X). -/
def UnwI (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  (UnwF env s ∧ AllAbort env tys B) ∨ UnwD env tys B ann s ∨ UnwT env tys B s ∨
    UnwTH env tys B ann s

/-- An unwinding of a task that does not run (stage X). -/
def UnwS (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  UnwLS env tys B s ∨ UnwHS env tys B ann s

theorem botFits_nil : BotFits [] := fun _ => .inr rfl

theorem UnwI.toS {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwI env tys B ann s) :
    UnwS env tys B ann s := by
  have hH : ∀ (g : Frame) (fs : List SFrame) (b : BodyId) (after : After),
      UnwInvR env after (.code g :: fs) s → WaitsK env tys B ann s g fs b →
      Chain env tys B ann s g.body g.henv fs → AfterG env tys B s.nextId after g → env.tys = tys →
      ((∃ m, after = .fail m g.henv) ∨ Waits env tys B ann s g fs b) →
      UnwHS env tys B ann s := by
    intro g fs b after hU hW hC haf hty hD
    have hrs := unwInvR_rest hU
    have hown : OwnInv (atG s g fs) :=
      own_subC (unwInvR_own hU) rfl rfl rfl (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, hrs w hw, l, hl⟩)
        (linsUp_of_eq rfl) (contsSame_of_eq rfl)
    obtain ⟨hW', hC'⟩ := wcK_move (S' := atG s g fs) hW hC rfl rfl rfl rfl (contsSame_of_eq rfl)
      (Nat.le_refl _) (ScopesKeep.of_view rfl) (.inl rfl) hown (fun w hw => .inl hw)
    refine ⟨g, fs, b, after, hU.toS, hW', hC', haf, hty, hD.imp id fun hW1 => ?_⟩
    exact (wc_move (S' := atG s g fs) hW1 hC rfl rfl rfl rfl (contsSame_of_eq rfl)
      (Nat.le_refl _) (ScopesKeep.of_view rfl) (.inl rfl) hown (fun w hw => .inl hw)).1
  rcases h with ⟨⟨r, hU, -, her⟩, haa⟩ | ⟨v, g, fs, b, bd, l, n, k, hU, hW, hC, hid, -, hb, hp, hk, hv, hty, haa⟩ |
    ⟨m, h, rest, hU, -, htm, hfh, hne, hbf⟩ | ⟨m, g, fs, b, hU, hW, hat, hC, -, htm, hty⟩
  · exact .inl ⟨_, _, UnwInvR.toS hU, .inl ⟨r, rfl, rfl, haa, her⟩, botFits_nil⟩
  · exact .inr (hH g fs b _ hU (.inl hW) hC (.inl ⟨haa, v, bd, l, n, k, rfl, hid, hb, hp, hk, hv⟩)
      hty (.inr hW))
  · exact .inl ⟨_, _, hU.toS, .inr ⟨m, h, rfl, htm, hfh, hne⟩, hbf⟩
  · exact .inr (hH g fs b _ hU hW hC (.inr ⟨⟨m, rfl⟩, hat, htm⟩) hty (.inl ⟨m, rfl⟩))

theorem UnwI.unw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwI env tys B ann s) :
    ∃ after rest, UnwInvR env after rest s := by
  rcases h with ⟨⟨r, hU, -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, hU, -⟩ | ⟨_, _, _, hU, -⟩ | ⟨_, _, _, _, hU, -⟩ <;>
    exact ⟨_, _, hU⟩

/-- `UnwS` and the facts that the scheduler gives back give `UnwI`. -/
theorem UnwS.toI {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwS env tys B ann s)
    (hown : OwnInvF s) (hnf : NoFresh s) (hO : OthersF s) (hks : s.kept.size ≤ s.heap.size) :
    UnwI env tys B ann s := by
  rcases h with ⟨after, rest, hU, ⟨r, rfl, rfl, haa, her⟩ | ⟨m, h, rfl, htm, hfh, hne⟩, hbf⟩ |
    ⟨g, fs, b, after, hU, hW, hC, haf, hty, hD⟩
  · exact .inl ⟨⟨r, hU.toR hown hnf hO, hks, her⟩, haa⟩
  · exact .inr (.inr (.inl ⟨m, h, rest, hU.toR hown hnf hO, hks, htm, hfh, hne, hbf⟩))
  · have hU' := hU.toR hown hnf hO
    obtain ⟨hW', hC'⟩ := wcK_move (S' := s) hW hC rfl rfl rfl rfl (contsSame_of_eq rfl)
      (Nat.le_refl _) (ScopesKeep.of_view rfl) (.inl rfl) (unwInvR_own hU')
      (fun w hw => .inl (unwInvR_rest hU' w hw))
    rcases haf with ⟨haa, v, bd, l, n, k, rfl, hid, hb, hp, hk, hv⟩ | ⟨⟨m, rfl⟩, hat, htm⟩
    · rcases hD with ⟨_, hD⟩ | hW1
      · cases hD
      obtain ⟨hW1', -⟩ := wc_move (S' := s) hW1 hC rfl rfl rfl rfl (contsSame_of_eq rfl)
        (Nat.le_refl _) (ScopesKeep.of_view rfl) (.inl rfl) (unwInvR_own hU')
        (fun w hw => .inl (unwInvR_rest hU' w hw))
      exact .inr (.inl ⟨v, g, fs, b, bd, l, n, k, hU', hW1', hC', hid, hks, hb, hp, hk, hv, hty, haa⟩)
    · exact .inr (.inr (.inr ⟨m, g, fs, b, hU', hW', hat, hC', hks, htm, hty⟩))

theorem UnwI.stk {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwI env tys B ann s) :
    StackInv env tys B ann s := by
  rcases h with h | h | h | h
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .ofT (.inl h)
  · exact .ofT (.inr h)

/-- The unwindings of the stack of `UnwAt` hold code frames and marks. -/
theorem unwAt_flat {env : Env} {s : State} {after : After} {rest fr W : List SFrame}
    (h : UnwAt env s after rest fr W) (hac : AllCode W) : UnwFlat fr := by
  obtain ⟨-, hi⟩ := h.memU hac.noU
  exact fun W' ab af p k hw x hx => hac x (hi W' ab af p k hw x hx)

/-- Each `sim` mark of the stack of `UnwAt` names a simulation below a bound of the `sim`
marks of its frames (stage X1). -/
theorem unwAt_simB {env : Env} {s : State} {after : After} {rest fr W : List SFrame} {n : Nat}
    (h : UnwAt env s after rest fr W) (hac : AllCode W)
    (hn : ∀ w ∈ W, ∀ si o, w = .sim si o → si < n) : SimBD n fr := by
  obtain ⟨hm, -⟩ := h.memU hac.noU
  intro w hw si o e
  rcases hm w hw with hw | hu
  · exact hn w hw si o e
  · subst e; cases hu

/-- The unwindings of `UnwS` hold code frames and marks, and its `sim` marks name
simulations of the state. -/
theorem UnwS.simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwS env tys B ann s) :
    UnwFlat s.frames ∧ SimBD s.sims.size s.frames := by
  rcases h with ⟨_, _, ⟨W, hA, hU⟩, -⟩ | ⟨_, _, _, _, ⟨W, hA, hU⟩, -⟩ <;>
    exact ⟨unwAt_flat hA hU.code, unwAt_simB hA hU.code hU.simLt⟩

theorem UnwS.lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwS env tys B ann s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  rcases h with ⟨_, _, hU, -⟩ | ⟨_, _, _, _, hU, -⟩ <;> exact hU.lt

/-- The frame rule for `UnwS`: the frames stay, the cells of the frames and of the
unwinding keep their values, and the background facts keep (`BgKeep`). -/
theorem UnwS.keep {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S S' : State} (h : UnwS env tys B ann S)
    (hfr : S'.frames = S.frames)
    (hK : ∀ w ∈ flatU S.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps S S' a ∧ S'.kept.getD a false = S.kept.getD a false ∧ LinKeepAt S S' a)
    {T : State → State → Prop} (hbg : BgKeepU T S S') (hown : OwnInv S')
    (hks : S'.kept.size ≤ S'.heap.size)
    (hrt : RootOf S' = RootOf S ∨ RootOf S' = lastBody S.frames)
    (hot : ∀ W, OwnInv { S with frames := W } → OthersHoldB S S') :
    UnwS env tys B ann S' := by
  have hKU : ∀ w ∈ flatU S.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps S S' a ∧ LinKeepAt S S' a := fun w hw l a ha => ⟨(hK w hw l a ha).1, (hK w hw l a ha).2.2⟩
  have hkmS : KMineUp S S' := hbg.2.2.2.2.2.2.2
  rcases h with ⟨after, rest, hU, h2⟩ | ⟨g, fs, b, after, hU, hW, hC, haf, hty, hD⟩
  · exact .inl ⟨after, rest, hU.keep hfr hKU hbg.2.1 (.of hbg.2.2.2.2.1 hbg.2.2.2.2.2.1 hkmS), h2⟩
  have hrs := hU.rest
  obtain ⟨-, -, _, _, _, -, -, hinv0⟩ := hW.dropT
  have hot' : OthersHoldB S S' := hot _ hinv0.own
  have hown' : OwnInv (atG S' g fs) :=
    own_subC hown rfl rfl rfl
      (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, by rw [hfr]; exact hrs w hw, l, hl⟩) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl)
  have hh : ∀ w ∈ SFrame.code g :: fs, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps (atG S g fs) (atG S' g fs) a ∧
        (atG S' g fs).kept.getD a false = (atG S g fs).kept.getD a false ∧
        LinKeepAt (atG S g fs) (atG S' g fs) a :=
    fun w hw l a ha => hK w (mem_flatU_self (hrs w hw)) l a ha
  refine .inr ⟨g, fs, b, after, hU.keep hfr hKU hbg.2.1 (.of hbg.2.2.2.2.1 hbg.2.2.2.2.2.1 hkmS),
    waitsK_keep (hob := hot') (hkm := hkmS) g fs b hW (fun w hw l a ha => ⟨(hh w hw l a ha).1, (hh w hw l a ha).2.1⟩) hbg.1
      hks hown' (fun w hw => .inl hw) (fun w hw l a ha => (hh w hw l a ha).2.2) hbg.2.1
      hbg.2.2.2.2.1, ?_, haf.mono hbg.2.2.1, hty, hD.imp id fun hW1 =>
    waits_keep (hob := hot') (hkm := hkmS) g fs b hW1 (fun w hw l a ha => ⟨(hh w hw l a ha).1, (hh w hw l a ha).2.1⟩) hbg.1
      hks hown' (fun w hw => .inl hw) (fun w hw l a ha => (hh w hw l a ha).2.2) hbg.2.1
      hbg.2.2.2.2.1⟩
  exact chain_keep (hob := hot') (hkm := hkmS) fs g.body g.henv hC
    (fun w hw l a ha => ⟨(hh w (List.mem_cons_of_mem _ hw) l a ha).1,
      (hh w (List.mem_cons_of_mem _ hw) l a ha).2.1⟩) hbg.1 hks hown'
    (fun w hw => .inl (List.mem_cons_of_mem _ hw))
    (fun w hw l a ha => (hh w (List.mem_cons_of_mem _ hw) l a ha).2.2) hbg.2.1 hbg.2.2.1
    hbg.2.2.2.1 hbg.2.2.2.2.1
    (rootFits_re hC (hrt.imp (fun h => h) fun h => h.trans hU.last)) hbg.2.2.2.2.2.1

/-- `OwnInvF` gives `OwnInv`: the cells of the frames are cells of the flat frames. -/
theorem OwnInvF.toOwn {s : State} (h : OwnInvF s) : OwnInv s :=
  own_subC h rfl rfl rfl (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, mem_flatU_self hw, l, hl⟩)
    (linsUp_of_eq rfl) (contsSame_of_eq rfl)

/-- The frame rule for the unwinding of a task that does not run (as `stackInv0_sw`). -/
theorem unwS_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : UnwS env tys B ann (swState s i)) (hi : i ≠ s.cur) (hi' : i ≠ s'.cur)
    (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') (hown : OwnInvF s')
    (hks : s'.kept.size ≤ s'.heap.size) (hcur : s'.cur = s.cur)
    (htkA : TasksFr s s') (hpar : ParKeep i s s')
    (hoth : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner ≠ s.cur →
      s'.scopes[x]? = some sc) :
    UnwS env tys B ann (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  have hflat : ∀ w ∈ flatU (swState s i).frames, w ∈ taskFrames s := by
    intro w hw
    rw [swState_frames _ hi] at hw
    cases ht : s.tasks[i]? with
    | none => rw [ht] at hw; cases hw
    | some t => rw [ht] at hw; exact task_mem_taskFrames hi ht hw
  exact h.keep (T := fun _ _ => True) hfr (fun w hw l a ha => hOK.sw hi hi' htk w hw l a ha)
    ⟨hbg.1, hbg.2.1, hbg.2.2.1, hbg.2.2.2.1, hbg.2.2.2.2.1.sw i,
      by simpa [swState] using hbg.2.2.2.2.2.1, trivial, hbg.kmA.at i⟩
    (own_sw hi' hc' hown).toOwn hks
    (.inl (by rw [rootOf_sw, rootOf_sw, hfr]))
    (fun _ hW => othersHoldB_swW hW hcur hc' htkA hOK hpar hoth)

/-- The top frame of the stack is an unwinding (stage X). -/
def TopU (fs : List SFrame) : Prop := ∃ W ab af p k r, fs = .unwind W ab af p k :: r

/-- The wake value of a sleeper that is ready (U5b.2c): the unit of its timer, or no value
when a timeout woke it. Then an id of a mark of its stack is expired, so the timeout fires
at the start of its quantum. -/
def WokeVal (S : State) (v : Option Val) : Prop :=
  v = some .unit ∨
    (v = none ∧ ∃ x ∈ S.expired, TmIn x (S.frames.takeWhile (fun w => !isUnwind w)))

/-- The wake of a sleeper that is ready: `WokeVal`, or no value because the task is
cancelled (stage X). Then no unwinding is on its stack, so the cancel aborts the task at
the start of its quantum. Or a child of a scope of the task failed (stage X4), and the
unwinding up to the mark of the scope starts there. -/
def WokeT (S : State) (t : Weft.Sem.Task) : Prop :=
  WokeVal S t.wake ∨ (t.wake = none ∧ t.cancel = true ∧ ∀ w ∈ S.frames, isUnwind w = false) ∨
    (t.wake = none ∧ LiveFail S)

/-- `WokeVal` in another state with the same frames and expired ids. -/
theorem WokeVal.congr {S S' : State} {v : Option Val} (h : WokeVal S v) (hf : S'.frames = S.frames)
    (he : S'.expired = S.expired) : WokeVal S' v :=
  h.imp id fun ⟨hv, x, hx, hm⟩ => ⟨hv, x, he ▸ hx, hf ▸ hm⟩

/-- The cells of a stack with `SleepF` are addresses of the heap. -/
theorem sleepF_lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s) :
    ∀ w ∈ s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, hinv, -, -, -, -, -, -, -, -, -, -, hT, hef⟩ := h
  intro w hw l a ha
  rw [hfr] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · exact addr_lt hinv ((cellOf_code F l a).mp ha)
  · exact freshTail_lt hT w (List.mem_append_left _ hw) l a ha

theorem sleepF_ltF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size :=
  fun _ hw _ _ ha => by
    obtain ⟨w', hw', l', hl'⟩ := (sleepF_code h).flat.cell hw ha
    exact sleepF_lt h w' hw' l' _ hl'

theorem sleepF_simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s) :
    SimBD s.sims.size s.frames := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, hef⟩ := h
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, -, -, -, hcg, -⟩ := hT
  rw [hfr, hws]
  exact simBD_cons (fun _ _ e => by cases e) rfl (simBD_cons (fun _ _ e => by cases e) rfl
    (simBD_cons (fun _ _ e => by cases e) rfl (chain_simB _ fs _ _ (Nat.le_refl _) hcg)))

theorem sleepF_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, hinv, -⟩ := h
  exact ⟨hinv.own, hinv.ksz⟩

/-- The frames of a state of `FreshW` have no nested unwinding. -/
theorem FreshW.flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S : State} (h : FreshW env tys B ann S) :
    UnwFlat S.frames := by
  obtain ⟨A, rest, af, hfr, -, hS, -⟩ := h
  have hac : AllCode (A ++ rest) := sleepF_code hS
  intro W ab af' p k hw
  rw [hfr] at hw
  rcases List.mem_cons.mp hw with e | hw
  · simp only [SFrame.unwind.injEq] at e
    rw [e.1]; exact fun w hw => hac w (List.mem_append_left _ hw)
  · have := hac.noU _ (List.mem_append_right _ hw)
    simp [isUnwind] at this

/-- The cells of the frames of a state of `FreshW` are cells of the stack before the
unwinding. -/
theorem FreshW.cell {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S : State} (h : FreshW env tys B ann S) :
    ∃ A rest : List SFrame, SleepF env tys B ann { S with frames := A ++ rest } ∧
      ∀ w ∈ flatU S.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
        ∃ w' ∈ A ++ rest, ∃ l' : LocalId, w'.cellOf l' = some a := by
  have hfl := h.flat
  obtain ⟨A, rest, af, hfr, -, hS, -⟩ := h
  refine ⟨A, rest, hS, fun w hw l a ha => ?_⟩
  obtain ⟨w', hw', l', hl'⟩ := hfl.cell hw ha
  rw [hfr] at hw'
  rcases List.mem_cons.mp hw' with rfl | hw'
  · obtain ⟨w'', hw'', l'', hl''⟩ := cellOf_unwind_mem hl'
    exact ⟨w'', List.mem_append_left _ hw'', l'', hl''⟩
  · exact ⟨w', List.mem_append_right _ hw', l', hl'⟩

theorem FreshW.lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S : State} (h : FreshW env tys B ann S) :
    ∀ w ∈ flatU S.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < S.heap.size := by
  obtain ⟨A, rest, hS, hc⟩ := h.cell
  intro w hw l a ha
  obtain ⟨w', hw', l', hl'⟩ := hc w hw l a ha
  exact sleepF_lt hS w' hw' l' a hl'

theorem FreshW.simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S : State} (h : FreshW env tys B ann S) :
    UnwFlat S.frames ∧ SimBD S.sims.size S.frames := by
  refine ⟨h.flat, ?_⟩
  obtain ⟨A, rest, af, hfr, -, hS, -⟩ := h
  have hb := sleepF_simB hS
  intro w hw si o e
  subst e
  rw [hfr] at hw
  refine hb _ (mem_flatU_self ?_) si o rfl
  rcases mem_flatU.mp hw with hw | ⟨fs, ds, a, p, xs, hu, hm⟩
  · rcases List.mem_cons.mp hw with e | hw
    · cases e
    · exact List.mem_append_right _ hw
  · rcases List.mem_cons.mp hu with e | hu
    · simp only [SFrame.unwind.injEq] at e
      rw [e.1] at hm; exact List.mem_append_left _ hm
    · have := (sleepF_code hS).noU _ (List.mem_append_right _ hu)
      simp [isUnwind] at this

theorem FreshW.own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {S : State} (h : FreshW env tys B ann S) :
    OwnInvF S ∧ S.kept.size ≤ S.heap.size := by
  obtain ⟨A, rest, hS, hc⟩ := h.cell
  obtain ⟨ho, hk⟩ := sleepF_own hS
  exact ⟨own_subC ho rfl rfl rfl (fun a ⟨w, hw, l, hl⟩ => by
      obtain ⟨w', hw', l', hl'⟩ := hc w hw l a hl
      exact .inl ⟨w', hw', l', hl'⟩) (linsUp_of_eq rfl) (contsSame_of_eq rfl), hk⟩

/-- A stack with `SleepF` has the program with no `spawn`. -/
theorem SleepF.noSpawn {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s) : NoSpawnE env := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hne, -⟩ := h
  exact hne.1

/-- The clause mark of `SleepF` is the mark of a fresh continuation, so no stack of
`StackInv0` has the frames of `SleepF`. -/
theorem not_stackInv0_sleepF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h0 : StackInv0 env tys B ann s)
    (h : SleepF env tys B ann s) : False := by
  have hac := sleepF_code h
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, hef⟩ := h
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, -, -, -, -, hk, hrst, -⟩ := hT
  obtain ⟨f, ws', -, hfr', -, -, -, -, hc, -⟩ := h0
  rw [hfr] at hfr'
  obtain ⟨-, rfl⟩ := List.cons.inj hfr'
  have hu : ∀ w ∈ ws, isUnwind w = false := fun w hw =>
    hac.noU w (by rw [hfr]; exact List.mem_cons_of_mem _ hw)
  obtain ⟨_, r', hr', h1, -⟩ := chain_clauseDone _ _ _ _ (Nat.le_refl _) hc hu k
    (by rw [hws]; exact List.mem_cons_self ..)
  rw [hk] at hr'; cases hr'; exact h1 hrst

/-- A task at its `fork` mark does not sleep in a clause (stage FK). -/
theorem not_forkTop_sleepF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (hF : ForkTop env tys B ann s)
    (h : SleepF env tys B ann s) : False := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -⟩ := h
  obtain ⟨_, _, _, _, hfr', -⟩ := hF
  rw [hfr] at hfr'; cases hfr'

/-- A sleeper with a fresh continuation has a fresh continuation. -/
theorem SleepF.not_noFresh {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s)
    (hn : NoFresh s) : False := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT, hef⟩ := h
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, -, -, -, -, -, hk, hrst, -, -, -, -, -, -, -, -, -, hko⟩ := hT
  exact (hn k r hk (.inr hko)).1 hrst

/-- A stack in an unwinding has an unwinding frame, so it is not all code. -/
theorem unwInvRS_not_code {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvRS env after rest s) (hc : AllCode s.frames) : False := by
  obtain ⟨W, hA, -⟩ := h
  rcases hA with ⟨fs, ab, af, pre, Y, R, hfr, -⟩ | ⟨g, fs, af, Y, R, hfr, -⟩
  · have := hc.noU _ (by rw [hfr]; exact List.mem_cons_self ..)
    cases this
  · have := hc.noU _ (by rw [hfr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    cases this

/-- The stack of a task that sleeps and does not run: `SleepInv0`, or `SleepF` (U5g.7
part 2). -/
def SleepAny0 (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  SleepInv0 env tys B ann s ∨ SleepF env tys B ann s

theorem SleepAny0.flat {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepAny0 env tys B ann s) :
    UnwFlat s.frames :=
  h.elim sleepInv0_flat fun h => (sleepF_code h).flat

theorem SleepAny0.simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepAny0 env tys B ann s) :
    SimBD s.sims.size s.frames :=
  h.elim sleepInv0_simB sleepF_simB

theorem SleepAny0.code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepAny0 env tys B ann s) :
    AllCode s.frames ∨ OnAbShape env s.frames :=
  h.elim sleepInv0_code fun h => .inl (sleepF_code h)

theorem SleepAny0.own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepAny0 env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  rcases h with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hinv,
    -⟩ | h
  · exact ⟨hinv.own, hinv.ksz⟩
  · exact sleepF_own h

/-- A stack in an unwinding is not a stack that sleeps in a clause (stage X). -/
theorem not_unwS_sleepF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h0 : UnwS env tys B ann s)
    (h : SleepF env tys B ann s) : False := by
  rcases h0 with ⟨_, _, hU, -⟩ | ⟨_, _, _, _, hU, -⟩ <;>
    exact unwInvRS_not_code hU (sleepF_code h)

/-- With no `spawn` in the program, the machine has one task (U5g.7 part 2). -/
def OneTask (env : Env) (s : State) : Prop := NoSpawnE env → s.tasks.size = 1

theorem OneTask.none {env : Env} {s : State} (h : OneTask env s) (hc : s.cur < s.tasks.size)
    (hn : NoSpawnE env) {j : Nat} (hj : j ≠ s.cur) : s.tasks[j]? = none := by
  have h1 := h hn
  rw [Array.getElem?_eq_none_iff]
  omega

/-- The frame rule for a task that does not run and waits at its `fork` mark (as
`stackInv0_sw`). -/
theorem forkTop_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : ForkTop env tys B ann (swState s i))
    (hi : i ≠ s.cur) (hi' : i ≠ s'.cur) (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') (hown : OwnInvF s')
    (hks : s'.kept.size ≤ s'.heap.size)
    (hoth : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner ≠ s.cur →
      s'.scopes[x]? = some sc)
    (hcur : s'.cur = s.cur) (htkA : TasksFr s s') (hpar : ParKeep i s s') :
    ForkTop env tys B ann (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  refine forkTop_keep (hob := othersHoldB_sw (forkTop_own h).1 hcur hc' htkA hOK hpar hoth)
    (hkm := hbg.kmA.at i) h hfr
    (fun w hw l a ha => hOK.sw hi hi' htk w (mem_flatU_self hw) l a ha) hbg.1
    (own_cells (own_sw hi' hc' hown) rfl rfl rfl (fun a ha => .inl (IsCell.toF ha))) hks
    hbg.2.1 hbg.2.2.1 hbg.2.2.2.1 (hbg.2.2.2.2.1.sw i)
    (.inr (by rw [rootOf_sw, swState_frames _ hi', swState_frames _ hi, htk]))
    (by simpa [swState] using hbg.2.2.2.2.2.1)
    (fun x sc hx ho => ⟨sc, by
      have hx' : s.scopes[x]? = some sc := by simpa [swState] using hx
      have ho' : sc.owner ≠ s.cur := by
        have : (swState s i).cur = i := by simp [swState]
        rw [this] at ho; rw [ho]; exact hi
      simpa [swState] using hoth x sc hx' ho', rfl, rfl, rfl, rfl, rfl⟩)

/-- The cells of a task that waits at its `fork` mark are addresses of the heap. -/
theorem forkTop_lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : ForkTop env tys B ann s) :
    ∀ w ∈ s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  obtain ⟨sid, ts, g, fs, hfr, hW, -, hC, -, -⟩ := h
  intro w hw l a ha
  rw [hfr] at hw
  rcases List.mem_cons.mp hw with rfl | hw
  · simp [SFrame.cellOf] at ha
  rcases List.mem_cons.mp hw with rfl | hw
  · obtain ⟨-, -, -, -, -, bd, blk, c0, i0, sites, branches, l', n, u, ks, -, -, -, -, -, -, -,
      -, -, -, -, hinv⟩ := hW
    exact addr_lt hinv ((cellOf_code g l a).mp ha)
  · exact chain_lt fs g.body hC w hw l a ha

theorem forkTop_ltF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : ForkTop env tys B ann s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size :=
  fun _ hw _ _ ha => by
    obtain ⟨w', hw', l', hl'⟩ := (forkTop_allCode h).flat.cell hw ha
    exact forkTop_lt h w' hw' l' _ hl'

/-- The `sim` marks of a task that waits at its `fork` mark name simulations of the
state. -/
theorem forkTop_simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : ForkTop env tys B ann s) :
    SimBD s.sims.size s.frames := by
  obtain ⟨sid, ts, g, fs, hfr, -, -, hC, -, -⟩ := h
  rw [hfr]
  exact simBD_cons (fun _ _ e => by cases e) rfl
    (simBD_cons (fun _ _ e => by cases e) rfl (chain_simB _ fs _ _ (Nat.le_refl _) hC))

theorem forkTop_noSim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (hz : s.sims.size = 0) (h : ForkTop env tys B ann s) : NoSimD s.frames := by
  obtain ⟨sid, ts, g, fs, hfr, -, -, hC, -, -⟩ := h
  rw [hfr]
  exact noSimD_cons (fun _ _ e => by cases e) rfl
    (noSimD_cons (fun _ _ e => by cases e) rfl (chain_noSim hz _ fs _ _ (Nat.le_refl _) hC))

/-- A task in an unwinding (stage X), or at the first step of the unwinding of `FreshW`
(U5g.3 part A4). -/
def UnwSW (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (S : State) : Prop :=
  UnwS env tys B ann S ∨ FreshW env tys B ann S

/-- A task with a fresh record (U5g.3): it sleeps in the clause of the record, or it is at
the first step of the unwinding of `FreshW`. -/
def SleepFW (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (S : State) : Prop :=
  SleepF env tys B ann S ∨ FreshW env tys B ann S

theorem UnwSW.lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwSW env tys B ann s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size :=
  h.elim (fun h => h.lt) fun h => h.lt

theorem UnwSW.simB {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwSW env tys B ann s) :
    UnwFlat s.frames ∧ SimBD s.sims.size s.frames :=
  h.elim (fun h => h.simB) fun h => h.simB

/-- The state of a task that does not run, read in the view of its stack (M10 part 2,
step 2d.2): ready after a preempt or as a new task (`StackInv0` and the strong
`PreMove`; no value waits, and the task can be suspended); ready after the timer of its `sleep` woke it (the value `()` waits, the
stack waits for it: `SleepAny0`); asleep (`SleepAny0`); done with no frame (and with a
result, for a task in no scope: a `join` takes the result of a child); or blocked at a
`ScopeWait` or a `join` (M10 part 3: `StackInv0` at the terminator, which runs again when
the task wakes); or in an unwinding (`UnwS`, stage X): ready, or blocked until the children
of its scopes are done. A suspended task has no unwinding on its stack (U5f.2b), or the
unwinding is its top frame (it waited for children). -/
def TaskSt (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (S : State) (t : Weft.Sem.Task) : Prop :=
  (t.st = .ready ∧ t.wake = none ∧ StackInv0 env tys B ann S ∧ PreMoveS env tys S ∧
      (t.suspended = true → ∀ w ∈ S.frames, isUnwind w = false)) ∨
    (t.st = .ready ∧ t.suspended = true ∧ WokeT S t ∧ SleepAny0 env tys B ann S) ∨
    (t.st = .blocked ∧ t.wait = some .sleep ∧ t.suspended = true ∧ t.wake = none ∧
      SleepAny0 env tys B ann S) ∨
    (t.st = .done ∧ (t.scope = none → ∃ r, t.result = some r) ∧ S.frames = []) ∨
    (t.st = .blocked ∧ ((∃ sid, t.wait = some (.scope sid)) ∨ ∃ j, t.wait = some (.join j)) ∧
      t.suspended = true ∧
      t.wake = none ∧ StackInv0 env tys B ann S ∧ PreMoveS env tys S ∧
      ∀ w ∈ S.frames, isUnwind w = false) ∨
    (t.st = .ready ∧ t.wake = none ∧ UnwSW env tys B ann S ∧
      (t.suspended = true → TopU S.frames)) ∨
    (t.st = .blocked ∧ (∃ ks, t.wait = some (.children ks)) ∧ t.suspended = true ∧
      t.wake = none ∧ UnwSW env tys B ann S ∧ TopU S.frames) ∨
    /- A task at its `fork` mark (stage FK): ready, or blocked on the scope of the fork. -/
    (t.st = .ready ∧ t.wake = none ∧ ForkTop env tys B ann S) ∨
    (t.st = .blocked ∧ (∃ sid, t.wait = some (.scope sid)) ∧ t.suspended = true ∧
      t.wake = none ∧ ForkTop env tys B ann S)

/-- Task `j` has a fresh record (U5g.3). -/
def HasFresh (s : State) (j : Nat) : Prop :=
  ∃ (k : Nat) (r : ContRec), s.conts[k]? = some r ∧ r.st = .fresh ∧ r.owner = j

theorem HasFresh.of_conts {s s' : State} {j : Nat} (h : HasFresh s' j) (hc : s'.conts = s.conts) :
    HasFresh s j := by
  obtain ⟨k, r, hk, h1, h2⟩ := h
  exact ⟨k, r, by rw [← hc]; exact hk, h1, h2⟩

/-- With `NoFresh`, the running task has no fresh record. -/
theorem NoFresh.noHas {s : State} (h : NoFresh s) : ¬ HasFresh s s.cur := fun ⟨k, r, hk, hst, ho⟩ =>
  (h k r hk (.inr ho)).1 hst

/-- A step of the running task gives no fresh record to another task (U5g.3). -/
theorem HasFresh.back {s s' : State} {j : Nat} (h : HasFresh s' j) (hk : KMineAll s s')
    (hj : j ≠ s.cur) : HasFresh s j := by
  obtain ⟨k, r, hr, hst, ho⟩ := h
  rcases KMineAll0.back hk.1 hr hst with ⟨r0, hr0, hs0, e⟩ | ⟨-, e⟩
  · exact ⟨k, r0, hr0, hs0, e.symm.trans ho⟩
  · exact absurd (e.symm.trans ho) (Ne.symm hj)

/-- A task whose stack has a frame is not done. -/
theorem TaskSt.not_done {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {X : State} {t : Weft.Sem.Task}
    (h : TaskSt env tys B ann X t) (hf : X.frames ≠ []) : t.st ≠ .done := by
  intro hd
  rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, -, h3⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ |
    ⟨h1, -⟩
  rotate_left 3
  · exact hf h3
  all_goals (rw [hd] at h1; cases h1)

/-- The invariant of task `j`, which does not run. A task with a fresh record sleeps in
the clause of the record (U5g.3). -/
def TaskInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (j : Nat) : Prop :=
  ∃ t, s.tasks[j]? = some t ∧ TaskOkN env tys B s.sims.size t ∧ TaskSt env tys B ann (TaskView s j) t ∧
    (HasFresh s j → SleepFW env tys B ann (TaskView s j))

/-- A step of the running task keeps the invariant of each other task: the task
records of the other tasks do not change (the unwinder can end the handle of a child,
`HdlAb`), their cells keep their values
(`OthersKept`), and the rest of the state keeps `BgKeep`. -/
theorem taskInv_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {j : Nat}
    (h : TaskInv env tys B ann s j) (hj : j ≠ s.cur) (hcur : s'.cur = s.cur)
    (hc' : s'.cur < s'.tasks.size)
    (htk : s'.tasks[j]? = s.tasks[j]? ∨ (ChildT s j ∧
      s'.tasks[j]? = (s.tasks[j]?).map fun x => { x with handle := .aborted }))
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') (hmf : MarkFrom s s') (hms : MarkSep s)
    (hown : OwnInvF s') (hks : s'.kept.size ≤ s'.heap.size)
    (htkA : TasksFr s s') (hpar : ParKeepAll s s')
    (hoth : ∀ (x : Nat) (sc : Weft.Sem.ScopeRec), s.scopes[x]? = some sc → sc.owner ≠ s.cur →
      s'.scopes[x]? = some sc) (hNS : NFSettled s) :
    TaskInv env tys B ann s' j := by
  obtain ⟨t, ht, hok, hst, hHF⟩ := h
  have hj' : j ≠ s'.cur := hcur ▸ hj
  have hv : TaskView s j = swState s j := by simp [TaskView, hj]
  have hv' : TaskView s' j = swState s' j := by simp [TaskView, hj']
  have htm : (s'.tasks[j]?).map (·.frames) = (s.tasks[j]?).map (·.frames) := by
    rcases htk with htk | ⟨-, htk⟩
    · rw [htk]
    · rw [htk, ht]; rfl
  have hfr : (swState s' j).frames = (swState s j).frames := by
    rw [swState_frames _ hj', swState_frames _ hj, htm]
  have hok' := hok.mono hbg.2.2.2.2.2.1
  have hHF' : HasFresh s' j → SleepF env tys B ann (TaskView s' j) ∨
      FreshW env tys B ann (TaskView s' j) := fun hf => by
    have hSF := hHF (hf.back hbg.kmA hj)
    rw [hv] at hSF; rw [hv']
    rcases hSF with hSF | hSF
    · exact .inl (sleepF_sw hSF hj hj' hc' htm hOK hbg hown hks hcur htkA
        (hpar j t hj ht (TaskSt.not_done (X := TaskView s j) hst (by
          rw [hv]
          obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfr0, -⟩ := hSF
          rw [hfr0]; exact List.cons_ne_nil _ _))) hoth hNS)
    · exact .inr (freshW_sw hSF hj hj' hc' htm hOK hbg hown hks hcur htkA
        (hpar j t hj ht (TaskSt.not_done (X := TaskView s j) hst (by
          rw [hv]
          obtain ⟨_, _, _, hfr0, -⟩ := hSF
          rw [hfr0]; exact List.cons_ne_nil _ _))) hoth hNS)
  suffices hG : TaskSt env tys B ann (TaskView s' j) t by
    rcases htk with htk | ⟨⟨-, x, hx, hxs⟩, htk⟩
    · exact ⟨t, htk.trans ht, hok', hG, hHF'⟩
    · rw [ht] at hx; cases hx
      exact ⟨{ t with handle := .aborted }, by rw [htk, ht]; rfl, ⟨fun _ => hxs, hok'.2⟩, hG, hHF'⟩
  rw [hv] at hst; rw [hv']
  rcases hst with ⟨h1, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3, h4, h5⟩
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, h3, h4,
      forkTop_sw h5 hj hj' hc' htm hOK hbg hown hks hoth
        hcur htkA (hpar j t hj ht (by rw [h1]; simp))⟩)))))))
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2,
      forkTop_sw h3 hj hj' hc' htm hOK hbg hown hks hoth
        hcur htkA (hpar j t hj ht (by rw [h1]; simp))⟩)))))))
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, h4,
      h5.imp (fun h5 => unwS_sw h5 hj hj' hc' htm hOK hbg hown hks hcur htkA
        (hpar j t hj ht (by rw [h1]; simp)) hoth) (fun h5 => freshW_sw h5 hj hj' hc' htm hOK hbg
        hown hks hcur htkA (hpar j t hj ht (by rw [h1]; simp)) hoth hNS),
      by rw [hfr]; exact h6⟩))))))
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2,
      h3.imp (fun h3 => unwS_sw h3 hj hj' hc' htm hOK hbg hown hks hcur htkA
        (hpar j t hj ht (by rw [h1]; simp)) hoth) (fun h3 => freshW_sw h3 hj hj' hc' htm hOK hbg
        hown hks hcur htkA (hpar j t hj ht (by rw [h1]; simp)) hoth hNS),
      by rw [hfr]; exact h4⟩)))))
  · exact .inl ⟨h1, h3, stackInv0_sw h4 h5 hj hj' hc' htm hOK hbg hown hks hcur htkA
      (hpar j t hj ht (by rw [h1]; simp)) hoth, h5.frames hfr,
      by rw [hfr]; exact h6⟩
  · refine .inr (.inl ⟨h1, h2, h3.imp (fun h3 => h3.imp id fun ⟨hv, x, hx, hm⟩ =>
        ⟨hv, x, ?_, hfr ▸ hm⟩) (fun h => h.imp (fun h => ⟨h.1, h.2.1, by rw [hfr]; exact h.2.2⟩)
        fun h => ⟨h.1, h.2.keep hfr rfl fun x sc e ho => hoth x sc e fun e' => hj (ho.symm.trans e')⟩),
      h4.imp (fun h4 => sleepInv0_sw h4 hj hj' hc' htm hOK hbg hown hks hcur htkA
        (hpar j t hj ht (by rw [h1]; simp)) hoth) fun h4 => sleepF_sw h4 hj hj' hc' htm hOK hbg
        hown hks hcur htkA (hpar j t hj ht (by rw [h1]; simp)) hoth hNS⟩)
    have hm' : TmIn x (StackOf s j) := by
      rw [stackOf_ne hj, ← swState_frames s hj]; exact hm.of_live
    exact hms.keep_exp hmf hj hm' hx
  · exact .inr (.inr (.inl ⟨h1, h2, h3, h4, h5.imp (fun h5 => sleepInv0_sw h5 hj hj' hc' htm hOK
      hbg hown hks hcur htkA (hpar j t hj ht (by rw [h1]; simp)) hoth) fun h5 => sleepF_sw h5 hj
      hj' hc' htm hOK hbg hown hks hcur htkA (hpar j t hj ht (by rw [h1]; simp)) hoth hNS⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, h2, hfr.trans h3⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, h4,
      stackInv0_sw h5 h6 hj hj' hc' htm hOK hbg hown hks hcur htkA
        (hpar j t hj ht (by rw [h1]; simp)) hoth, h6.frames hfr,
      by rw [hfr]; exact h7⟩))))

/-- The frames of a stack in an unwinding, with the frames of the unwinding. -/
theorem unwInvR_flat {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) :
    ∃ W, FramesU env s W ∧ ∀ w ∈ flatU s.frames, w ∈ W ∨
      ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → ∃ w' ∈ W, ∃ l' : LocalId, w'.cellOf l' = some a := by
  obtain ⟨W, hA, hU⟩ := h
  exact ⟨W, hU, hA.flat (FramesU.code hU)⟩

/-- In an unwinding, `OwnInv` holds with the frames of the unwinding. -/
theorem unwInvR_ownF {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : OwnInvF s := by
  obtain ⟨W, hU, hsub⟩ := unwInvR_flat h
  refine own_subC hU.own rfl rfl rfl (fun x ⟨w, hw, l, hl⟩ => .inl ?_)
    (linsUp_of_eq rfl) (contsSame_of_eq rfl)
  rcases hsub w hw with hw | hw
  · exact ⟨w, hw, l, hl⟩
  · exact hw l x hl

/-- In an unwinding, `Others` holds with the frames of the unwinding. -/
theorem unwInvR_othersF {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvR env after rest s) : OthersF s := by
  obtain ⟨W, hU, hsub⟩ := unwInvR_flat h
  refine hU.ot.virt (s' := s) (W' := flatU s.frames) (fun w hw l a ha => ?_) rfl rfl
    (Nat.le_refl _)
  rcases hsub w hw with hw | hw
  · exact ⟨w, hw, l, ha⟩
  · exact hw l a ha

/-- A stack with `StackInv` has the ownership invariant, and the `kept` table has no
more entries than the heap. -/
theorem stackInv_own {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : StackInv env tys B ann s) :
    OwnInv s ∧ s.kept.size ≤ s.heap.size := by
  rcases h with ⟨⟨f, ws, bd, hfr, -, -, hat, -⟩, -⟩ | hf | ⟨⟨r, hu, hks, -⟩, -⟩ | hD | ⟨_, _, _, hU, hks, -⟩ |
    ⟨_, _, _, _, hU, -, -, -, hks, -⟩ | hTF | ⟨hFK, -⟩ | hFC
  rotate_right
  · exact freshCall_own hFC
  rotate_right
  · exact forkTop_own hFK
  rotate_right
  · exact unwTF_own hTF
  rotate_right
  · exact ⟨unwInvR_own hU, hks⟩
  rotate_right
  · exact ⟨unwInvR_own hU, hks⟩
  · obtain ⟨_, _, _, _, _, _, _, _, hinv⟩ := hat.pos
    exact ⟨hinv.own, hinv.ksz⟩
  · obtain ⟨f, ws, bd, k, r, f0, Q, i, c, o, g, fs, vk, _, _, _, hfr, hws, hB, hb, hat, -⟩ := hf
    obtain ⟨_, _, _, _, _, _, _, _, hinv⟩ := hat.pos
    exact ⟨hinv.own, hinv.ksz⟩
  · exact ⟨unwInvR_own hu, hks⟩
  · obtain ⟨v, g, fs, b, bd, l, n, k, hU, -, -, -, hks, -⟩ := hD
    exact ⟨unwInvR_own hU, hks⟩

/-- A change of the record of the running task does not change the frames of the other
tasks. -/
theorem taskFrames_modify_cur (s : State) (g : Weft.Sem.Task → Weft.Sem.Task) :
    taskFrames { s with tasks := s.tasks.modify s.cur g } = taskFrames s := by
  have hs : stackFrames { s with tasks := s.tasks.modify s.cur g } = stackFrames s := by
    unfold stackFrames
    simp only [Array.size_modify]
    congr 1
    funext i
    by_cases e : i = s.cur
    · simp [e]
    · simp only [e, ↓reduceIte, Array.getElem?_modify, Ne.symm e]
  unfold taskFrames otherTaskFrames
  rw [hs]; rfl

/-- A task that sleeps: its stack has `SleepInv`, or it sleeps in a clause whose
continuation is fresh (`SleepF`, U5g.7 part 2). -/
def SleepAny (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) : Prop :=
  SleepInv env tys B ann s ∨ SleepF env tys B ann s

theorem sleepAny_congr {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} (h : SleepAny env tys B ann s)
    (hh : s'.heap = s.heap) (hk : s'.kept = s.kept) (hcp : s'.capture = s.capture)
    (hf : s'.frames = s.frames) (hli : s'.lins = s.lins) (hct : ContsSame s s')
    (hn : s.nextId ≤ s'.nextId) (hsc : ScopesKeep s s')
    (hrt : RootOf s' = RootOf s ∨ RootOf s' = lastBody s.frames)
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le)
    (hfh : ∀ b, ForkHeld s b → ForkHeld s' b := by fork_held) :
    SleepAny env tys B ann s' :=
  h.imp (fun h => sleepInv_congr h hh hk hcp hf hli hct hn hsc hrt hsz hfh)
    (fun h => sleepF_congr h hh hk hcp hf hli hct hn hsc (hrt.imp id .inl) hsz hfh)

/-- The frames of a sleeping stack are code frames and marks, or the frame of an
`on abort` function on its unwinding. -/
theorem sleepAny_code {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepAny env tys B ann s) :
    AllCode s.frames ∨ OnAbShape env s.frames :=
  h.elim (fun h => sleepInv0_code h.1) fun h => .inl (sleepF_code h)

theorem sleepAny_noSim {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State}
    (hz : s.sims.size = 0) (h : SleepAny env tys B ann s) : NoSimD s.frames :=
  h.elim (fun h => sleepInv0_noSim hz h.1) fun h => sleepF_noSim hz h

/-- The wake of a sleeping task: the stack is `StackInv` again. -/
theorem sleepAny_wake (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h : SleepAny env tys B ann s) (hO : Others s) :
    Safe (deliver env .unit) s fun _ s' =>
      ((((StackInv0 env tys B ann s' ∧ NoFresh s') ∨ FreshInv env tys B ann s') ∧ CalmP s s') ∧
        OthersStep s s') ∧ PreMoveS env tys s' := by
  rcases h with h | h
  · exact safe_mono _ _ _ _ (sleep_wake env tys B ann hP s h hO) fun _ _ h =>
      ⟨⟨⟨.inl h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2⟩
  · exact safe_mono _ _ _ _ (sleep_wakeF env tys B ann hP s h hO) fun _ _ h =>
      ⟨⟨⟨.inr h.1.1.1, h.1.1.2⟩, h.1.2⟩, h.2.1⟩


end Weft.Safety
