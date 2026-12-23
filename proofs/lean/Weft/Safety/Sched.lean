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
    (hcd : ∀ j, ClauseDone S j → ClauseDone S' j) (hsco : ScopesKeep S S')
    (hro : RootOf S' = RootOf S ∨ RootOf S' = lastBody S.frames)
    (hsz : S.sims.size ≤ S'.sims.size := by sims_le) :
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
    (hks : s'.kept.size ≤ s'.heap.size) :
    SleepInv0 env tys B ann (swState s' i) :=
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  sleepInv0_keep h hfr
    (fun w hw l a ha => hOK w (sw_mem_task hi hw) l a ha) hbg.1
    ((own_sw hi' hc' hown).of_flat (by rw [hfr]; exact sleepInv0_flat h)) hks
    hbg.2.1 hbg.2.2.1 hbg.2.2.2.1 (hbg.2.2.2.2.1.sw i)
    (.inr (by rw [rootOf_sw, swState_frames _ hi', swState_frames _ hi, htk]))
    (by simpa [swState] using hbg.2.2.2.2.2.1)

/-- The result of task `t` fits each task handle (M10 part 3, step 3f): the task is in
no scope, it has no result (it runs, or a `join` took the result), or its result is a value
of each shape of a task handle. -/
def ResFits (env : Env) (tys : Tys) (B : BodyId → Prop) (t : Weft.Sem.Task) : Prop :=
  t.scope = none ∨ t.result = none ∨ ∀ k, HShape env tys B k → ∃ v, t.result = some (.ok v) ∧ ValOk k v

/-- The simulation `o` of a task record is one of the first `n` simulations, or the record
names no simulation (stage S: a task that a body of `sim.run` spawns names the
simulation). -/
def SimTo (n : Nat) (o : Option Nat) : Prop := ∀ si, o = some si → si < n

theorem SimTo.none (n : Nat) : SimTo n none := fun _ e => by cases e

theorem SimTo.mono {n m : Nat} {o : Option Nat} (h : SimTo n o) (hm : n ≤ m) : SimTo m o :=
  fun si e => Nat.lt_of_lt_of_le (h si e) hm

/-- The fields of a task record that the scheduler of the first cut needs (M10 part 2):
no cancel, a simulation of the first `n` (stage S), a handle that the unwinder did not end (a `join` consumes the
handle of a task that is done, step 3f). A child of a scope (M10 part 3) is only in a
program where not each body is `Abortable` (so no `Fail` aborts a child). -/
def TaskOkN (env : Env) (tys : Tys) (B : BodyId → Prop) (n : Nat) (t : Weft.Sem.Task) : Prop :=
  t.handle ≠ .aborted ∧ t.cancel = false ∧ (SimTo n t.sim ∧ t.simWorker = 0) ∧
    (t.scope = none ∨ ¬ AllAbort env tys B) ∧
    ResFits env tys B t

/-- `UnwInvR` with `FramesUS`. -/
theorem TaskOkN.mono {env : Env} {tys : Tys} {B : BodyId → Prop} {n m : Nat} {t : Weft.Sem.Task}
    (h : TaskOkN env tys B n t) (hm : n ≤ m) : TaskOkN env tys B m t :=
  ⟨h.1, h.2.1, ⟨h.2.2.1.1.mono hm, h.2.2.1.2⟩, h.2.2.2⟩

def UnwInvRS (env : Env) (after : After) (rest : List SFrame) (s : State) : Prop :=
  ∃ W, UnwAt env after rest s.frames W ∧ FramesUS env s W

/-- `UnwT` while the task does not run (U5b.2a): a task preempted in the unwinding
after a timeout. -/
def UnwTS (env : Env) (tys : Tys) (B : BodyId → Prop) (s : State) : Prop :=
  ∃ h rest, UnwInvRS env (.fail "timeout" h) rest s ∧ TmOk env tys B ∧
    (∀ e, failEff env = some e → findH rest e (failOp env e) h = none) ∧ (rest ≠ [] ∧ BotFits rest)

theorem UnwT.toS {env : Env} {tys : Tys} {B : BodyId → Prop} {s : State} (h : UnwT env tys B s) :
    UnwTS env tys B s := by
  obtain ⟨h0, rest, ⟨W, hA, hU⟩, -, hto, hfd, hne⟩ := h
  exact ⟨h0, rest, ⟨W, hA, ⟨hU.disj, hU.each, hU.lentIn⟩⟩, hto, hfd, hne⟩

/-- `FramesUS` and the facts that the scheduler gives back give `FramesU`. -/
theorem FramesUS.toU {env : Env} {s : State} {W : List SFrame} (h : FramesUS env s W)
    (hsub : ∀ w ∈ W, w ∈ flatU s.frames) (hown : OwnInvF s) (hnf : NoFresh s)
    (hO : OthersF s) : FramesU env s W :=
  ⟨own_subC hown rfl rfl rfl (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, hsub w hw, l, hl⟩) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl),
    h.disj, h.each, hnf,
    Others.virt (s := s) (W := flatU s.frames) hO (fun w hw l a ha => ⟨w, hsub w hw, l, ha⟩) rfl rfl
      (Nat.le_refl _), h.lentIn⟩

/-- `UnwTS` and the facts that the scheduler gives back give `UnwT`. -/
theorem UnwTS.toT {env : Env} {tys : Tys} {B : BodyId → Prop} {s : State} (h : UnwTS env tys B s)
    (hown : OwnInvF s) (hnf : NoFresh s) (hO : OthersF s) (hks : s.kept.size ≤ s.heap.size) :
    UnwT env tys B s := by
  obtain ⟨h0, rest, ⟨W, hA, hU⟩, hto, hfd, hne⟩ := h
  exact ⟨h0, rest, ⟨W, hA, hU.toU hA.sub hown hnf hO⟩, hks, hto, hfd, hne⟩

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

theorem UnwTS.lt {env : Env} {tys : Tys} {B : BodyId → Prop} {s : State} (h : UnwTS env tys B s) :
    ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  obtain ⟨_, _, hU, -⟩ := h
  exact hU.lt

/-- The frame rule for `UnwTS`: the frames stay, and the cells of the frames of the
unwinding keep their values. -/
theorem UnwTS.keep {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State}
    (h : UnwTS env tys B s) (hfr' : s'.frames = s.frames)
    (hk : ∀ w ∈ flatU s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps s s' a ∧ LinKeepAt s s' a)
    (hc : s.conts.size ≤ s'.conts.size) : UnwTS env tys B s' := by
  obtain ⟨h0, rest, ⟨W, hA, hU⟩, hto, hfd, hne⟩ := h
  exact ⟨h0, rest, ⟨W, by rw [hfr']; exact hA, hU.keep (fun w hw => hk w (hA.sub w hw)) hc⟩, hto,
    hfd, hne⟩

/-- The frame rule for the stack of a task preempted in an unwinding (as
`stackInv0_sw`). -/
theorem unwTS_sw {env : Env} {tys : Tys} {B : BodyId → Prop} {s s' : State} {i : Nat}
    (h : UnwTS env tys B (swState s i)) (hi : i ≠ s.cur) (hi' : i ≠ s'.cur)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') : UnwTS env tys B (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  refine h.keep hfr (fun w hw l a ha => ?_) hbg.2.1
  have hm : w ∈ taskFrames s := by
    rw [swState_frames _ hi] at hw
    cases ht : s.tasks[i]? with
    | none => rw [ht] at hw; cases hw
    | some t => rw [ht] at hw; exact task_mem_taskFrames hi ht hw
  exact ⟨(hOK w hm l a ha).1, (hOK w hm l a ha).2.2⟩

/-! ## A task preempted in the unwinding of `UnwTH` (U5e) -/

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
    (hc : s.conts.size ≤ s'.conts.size) : UnwInvRS env after rest s' := by
  obtain ⟨W, hA, hU⟩ := h
  exact ⟨W, by rw [hfr']; exact hA, hU.keep (fun w hw => hk w (hA.sub w hw)) hc⟩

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
    (hsz : S.sims.size ≤ S'.sims.size := by sims_le) :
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
    lastBody s.frames = lastBody (w :: rest) :=
  h.choose_spec.1.last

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
    env.tys = tys

theorem UnwTH.toS {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTH env tys B ann s) :
    UnwTHS env tys B ann s := by
  obtain ⟨g, fs, b, hU, hW, hat, hC, -, htm, hty⟩ := h
  have hrs := unwInvR_rest hU
  have hown : OwnInv (atG s g fs) :=
    own_subC (unwInvR_own hU) rfl rfl rfl (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, hrs w hw, l, hl⟩)
      (linsUp_of_eq rfl) (contsSame_of_eq rfl)
  obtain ⟨hW', hC'⟩ := wc_move (S' := atG s g fs) hW hC rfl rfl rfl rfl (contsSame_of_eq rfl)
    (Nat.le_refl _) (ScopesKeep.of_view rfl) (.inl rfl) hown (fun w hw => .inl hw)
  exact ⟨g, fs, b, hU.toS, hW', hat, hC', htm, hty⟩

/-- `UnwTHS` and the facts that the scheduler gives back give `UnwTH`. -/
theorem UnwTHS.toTH {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : UnwTHS env tys B ann s)
    (hown : OwnInvF s) (hnf : NoFresh s) (hO : OthersF s) (hks : s.kept.size ≤ s.heap.size) :
    UnwTH env tys B ann s := by
  obtain ⟨g, fs, b, hU, hW, hat, hC, htm, hty⟩ := h
  have hU' := hU.toR hown hnf hO
  obtain ⟨hW', hC'⟩ := wc_move (S' := s) hW hC rfl rfl rfl rfl (contsSame_of_eq rfl)
    (Nat.le_refl _) (ScopesKeep.of_view rfl) (.inl rfl) (unwInvR_own hU')
    (fun w hw => .inl (unwInvR_rest hU' w hw))
  exact ⟨g, fs, b, hU', hW', hat, hC', hks, htm, hty⟩

/-- `OwnInvF` gives `OwnInv`: the cells of the frames are cells of the flat frames. -/
theorem OwnInvF.toOwn {s : State} (h : OwnInvF s) : OwnInv s :=
  own_subC h rfl rfl rfl (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, mem_flatU_self hw, l, hl⟩)
    (linsUp_of_eq rfl) (contsSame_of_eq rfl)

/-- The frame rule for the stack of a task preempted in the unwinding of `UnwTH` (as
`unwTS_sw`). The expired ids after the step were expired before it. -/
theorem unwTHS_sw {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {i : Nat}
    (h : UnwTHS env tys B ann (swState s i)) (hi : i ≠ s.cur) (hi' : i ≠ s'.cur)
    (hc' : s'.cur < s'.tasks.size)
    (htk : (s'.tasks[i]?).map (·.frames) = (s.tasks[i]?).map (·.frames))
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') (hown : OwnInvF s')
    (hks : s'.kept.size ≤ s'.heap.size) :
    UnwTHS env tys B ann (swState s' i) := by
  have hfr : (swState s' i).frames = (swState s i).frames := by
    rw [swState_frames _ hi', swState_frames _ hi, htk]
  have hflat : ∀ w ∈ flatU (swState s i).frames, w ∈ taskFrames s := by
    intro w hw
    rw [swState_frames _ hi] at hw
    cases ht : s.tasks[i]? with
    | none => rw [ht] at hw; cases hw
    | some t => rw [ht] at hw; exact task_mem_taskFrames hi ht hw
  obtain ⟨g, fs, b, hU, hW, hat, hC, htm, hty⟩ := h
  have hrs := hU.rest
  have hown' : OwnInv (atG (swState s' i) g fs) :=
    own_subC (own_sw hi' hc' hown).toOwn rfl rfl rfl
      (fun _ ⟨w, hw, l, hl⟩ => .inl ⟨w, by rw [hfr]; exact hrs w hw, l, hl⟩) (linsUp_of_eq rfl)
      (contsSame_of_eq rfl)
  have hh : ∀ w ∈ SFrame.code g :: fs, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a →
      Keeps (atG (swState s i) g fs) (atG (swState s' i) g fs) a ∧
        (atG (swState s' i) g fs).kept.getD a false = (atG (swState s i) g fs).kept.getD a false ∧
        LinKeepAt (atG (swState s i) g fs) (atG (swState s' i) g fs) a :=
    fun w hw l a ha => hOK w (hflat w (mem_flatU_self (hrs w hw))) l a ha
  have hro : RootOf (atG (swState s' i) g fs) = RootOf (atG (swState s i) g fs) := by
    show RootOf (swState s' i) = RootOf (swState s i)
    rw [rootOf_sw, rootOf_sw, hfr]
  refine ⟨g, fs, b, hU.keep hfr (fun w hw l a ha => ⟨(hOK w (hflat w hw) l a ha).1,
      (hOK w (hflat w hw) l a ha).2.2⟩) hbg.2.1,
    waits_keep g fs b hW (fun w hw l a ha => ⟨(hh w hw l a ha).1, (hh w hw l a ha).2.1⟩) hbg.1
      hks hown' (fun w hw => .inl hw) (fun w hw l a ha => (hh w hw l a ha).2.2) hbg.2.1
      (hbg.2.2.2.2.1.sw i),
    hat, ?_, htm, hty⟩
  exact chain_keep fs g.body g.henv hC
    (fun w hw l a ha => ⟨(hh w (List.mem_cons_of_mem _ hw) l a ha).1,
      (hh w (List.mem_cons_of_mem _ hw) l a ha).2.1⟩) hbg.1 hks hown'
    (fun w hw => .inl (List.mem_cons_of_mem _ hw))
    (fun w hw l a ha => (hh w (List.mem_cons_of_mem _ hw) l a ha).2.2) hbg.2.1 hbg.2.2.1
    hbg.2.2.2.1 (hbg.2.2.2.2.1.sw i) (fun h => h.of_eq hro)
    (by simpa [atG, swState] using hbg.2.2.2.2.2.1)


/-- The wake value of a sleeper that is ready (U5b.2c): the unit of its timer, or no value
when a timeout woke it. Then an id of a mark of its stack is expired, so the timeout fires
at the start of its quantum. -/
def WokeVal (S : State) (v : Option Val) : Prop :=
  v = some .unit ∨
    (v = none ∧ ∃ x ∈ S.expired, TmIn x (S.frames.takeWhile (fun w => !isUnwind w)))

/-- `WokeVal` in another state with the same frames and expired ids. -/
theorem WokeVal.congr {S S' : State} {v : Option Val} (h : WokeVal S v) (hf : S'.frames = S.frames)
    (he : S'.expired = S.expired) : WokeVal S' v :=
  h.imp id fun ⟨hv, x, hx, hm⟩ => ⟨hv, x, he ▸ hx, hf ▸ hm⟩

/-- The cells of a stack with `SleepF` are addresses of the heap. -/
theorem sleepF_lt {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s) :
    ∀ w ∈ s.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → a < s.heap.size := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, hinv, -, -, -, -, -, -, -, -, -, hT⟩ := h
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
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT⟩ := h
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

/-- A stack with `SleepF` has the program with no `spawn`. -/
theorem SleepF.noSpawn {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s) : NoSpawnE env := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, hne, -⟩ := h
  exact hne

/-- The clause mark of `SleepF` is the mark of a fresh continuation, so no stack of
`StackInv0` has the frames of `SleepF`. -/
theorem not_stackInv0_sleepF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h0 : StackInv0 env tys B ann s)
    (h : SleepF env tys B ann s) : False := by
  have hac := sleepF_code h
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT⟩ := h
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, hws, -, -, -, -, hk, hrst, -⟩ := hT
  obtain ⟨f, ws', -, hfr', -, -, -, -, hc, -⟩ := h0
  rw [hfr] at hfr'
  obtain ⟨-, rfl⟩ := List.cons.inj hfr'
  have hu : ∀ w ∈ ws, isUnwind w = false := fun w hw =>
    hac.noU w (by rw [hfr]; exact List.mem_cons_of_mem _ hw)
  obtain ⟨r', hr', h1, -, -⟩ := chain_clauseDone _ _ _ _ (Nat.le_refl _) hc hu k
    (by rw [hws]; exact List.mem_cons_self ..)
  rw [hk] at hr'; cases hr'; exact h1 hrst

/-- A sleeper with a fresh continuation has a fresh continuation. -/
theorem SleepF.not_noFresh {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h : SleepF env tys B ann s)
    (hn : NoFresh s) : False := by
  obtain ⟨F, ws, bd, blk, c0, i0, fn, ty, args, l, caps, n, u, vk, P, hfr, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, hT⟩ := h
  obtain ⟨k, r, f0, Q, i, c, o, g, fs, -, -, -, -, -, hk, hrst, -⟩ := hT
  exact (hn k r hk).1 hrst

/-- A stack in an unwinding has an unwinding frame, so it is not all code. -/
theorem unwInvRS_not_code {env : Env} {after : After} {rest : List SFrame} {s : State}
    (h : UnwInvRS env after rest s) (hc : AllCode s.frames) : False := by
  obtain ⟨W, hA, -⟩ := h
  rcases hA with ⟨fs, ab, af, pre, Y, R, hfr, -⟩ | ⟨g, fs, af, Y, R, hfr, -⟩
  · have := hc.noU _ (by rw [hfr]; exact List.mem_cons_self ..)
    cases this
  · have := hc.noU _ (by rw [hfr]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
    cases this

theorem not_unwTS_sleepF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h0 : UnwTS env tys B s)
    (h : SleepF env tys B ann s) : False := by
  obtain ⟨_, _, hU, -⟩ := h0
  exact unwInvRS_not_code hU (sleepF_code h)

theorem not_unwTHS_sleepF {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s : State} (h0 : UnwTHS env tys B ann s)
    (h : SleepF env tys B ann s) : False := by
  obtain ⟨_, _, _, hU, -⟩ := h0
  exact unwInvRS_not_code hU (sleepF_code h)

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

/-- With no `spawn` in the program, the machine has one task (U5g.7 part 2). -/
def OneTask (env : Env) (s : State) : Prop := NoSpawnE env → s.tasks.size = 1

theorem OneTask.none {env : Env} {s : State} (h : OneTask env s) (hc : s.cur < s.tasks.size)
    (hn : NoSpawnE env) {j : Nat} (hj : j ≠ s.cur) : s.tasks[j]? = none := by
  have h1 := h hn
  rw [Array.getElem?_eq_none_iff]
  omega

/-- The state of a task that does not run, read in the view of its stack (M10 part 2,
step 2d.2): ready after a preempt or as a new task (`StackInv0` and the strong
`PreMove`; no value waits, and the task can be suspended); ready after the timer of its `sleep` woke it (the value `()` waits, the
stack waits for it: `SleepAny0`); asleep (`SleepAny0`); done with no frame (and with a
result, for a task in no scope: a `join` takes the result of a child); or blocked at a
`ScopeWait` or a `join` (M10 part 3: `StackInv0` at the terminator, which runs again when
the task wakes). A suspended task has no unwinding on its stack (U5f.2b): the timers fire
only when each ready task is suspended, so no unwinding gets more expired ids. -/
def TaskSt (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (S : State) (t : Weft.Sem.Task) : Prop :=
  (t.st = .ready ∧ t.wake = none ∧ StackInv0 env tys B ann S ∧ PreMoveS env tys S ∧
      (t.suspended = true → ∀ w ∈ S.frames, isUnwind w = false)) ∨
    (t.st = .ready ∧ t.suspended = true ∧ WokeVal S t.wake ∧ SleepAny0 env tys B ann S) ∨
    (t.st = .blocked ∧ t.wait = some .sleep ∧ t.suspended = true ∧ t.wake = none ∧
      SleepAny0 env tys B ann S) ∨
    (t.st = .done ∧ (t.scope = none → ∃ r, t.result = some r) ∧ S.frames = []) ∨
    (t.st = .blocked ∧ ((∃ sid, t.wait = some (.scope sid)) ∨ ∃ j, t.wait = some (.join j)) ∧
      t.suspended = true ∧
      t.wake = none ∧ StackInv0 env tys B ann S ∧ PreMoveS env tys S ∧
      ∀ w ∈ S.frames, isUnwind w = false) ∨
    (t.st = .ready ∧ t.suspended = false ∧ t.wake = none ∧ UnwTS env tys B S) ∨
    (t.st = .ready ∧ t.suspended = false ∧ t.wake = none ∧ UnwTHS env tys B ann S)

/-- The invariant of task `j`, which does not run. -/
def TaskInv (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s : State) (j : Nat) : Prop :=
  ∃ t, s.tasks[j]? = some t ∧ TaskOkN env tys B s.sims.size t ∧ TaskSt env tys B ann (TaskView s j) t

/-- A step of the running task keeps the invariant of each other task: the task
records of the other tasks do not change, their cells keep their values
(`OthersKept`), and the rest of the state keeps `BgKeep`. -/
theorem taskInv_step {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {s s' : State} {j : Nat}
    (h : TaskInv env tys B ann s j) (hj : j ≠ s.cur) (hcur : s'.cur = s.cur)
    (hc' : s'.cur < s'.tasks.size) (htk : s'.tasks[j]? = s.tasks[j]?)
    (hOK : OthersKept s s') {T : State → State → Prop} (hbg : BgKeepG T s s') (hmf : MarkFrom s s') (hms : MarkSep s)
    (hown : OwnInvF s') (hks : s'.kept.size ≤ s'.heap.size)
    (hone : NoSpawnE env → s.tasks[j]? = none) :
    TaskInv env tys B ann s' j := by
  obtain ⟨t, ht, hok, hst⟩ := h
  have hj' : j ≠ s'.cur := hcur ▸ hj
  have hv : TaskView s j = swState s j := by simp [TaskView, hj]
  have hv' : TaskView s' j = swState s' j := by simp [TaskView, hj']
  have htm : (s'.tasks[j]?).map (·.frames) = (s.tasks[j]?).map (·.frames) := by rw [htk]
  have hfr : (swState s' j).frames = (swState s j).frames := by
    rw [swState_frames _ hj', swState_frames _ hj, htm]
  refine ⟨t, htk.trans ht, hok.mono hbg.2.2.2.2.2.1, ?_⟩
  rw [hv] at hst; rw [hv']
  rcases hst with ⟨h1, h3, h4, h5, h6⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3, h4, h5, h6, h7⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inr ⟨h1, h2, h3,
      unwTHS_sw h4 hj hj' hc' htm hOK hbg hown hks⟩)))))
  rotate_right
  · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, unwTS_sw h4 hj hj' htm hOK hbg⟩)))))
  · exact .inl ⟨h1, h3, stackInv0_sw h4 h5 hj hj' hc' htm hOK hbg hown hks, h5.frames hfr,
      by rw [hfr]; exact h6⟩
  · have hnS : ∀ {X : State}, SleepAny0 env tys B ann X → SleepInv0 env tys B ann X :=
      fun h => h.elim id fun h => by rw [hone h.noSpawn] at ht; cases ht
    refine .inr (.inl ⟨h1, h2, h3.imp id fun ⟨hv, x, hx, hm⟩ => ⟨hv, x, ?_, hfr ▸ hm⟩,
      .inl (sleepInv0_sw (hnS h4) hj hj' hc' htm hOK hbg hown hks)⟩)
    have hm' : TmIn x (StackOf s j) := by
      rw [stackOf_ne hj, ← swState_frames s hj]; exact hm.of_live
    exact hms.keep_exp hmf hj hm' hx
  · have h5' : SleepInv0 env tys B ann (swState s j) :=
      h5.elim id fun h => by rw [hone h.noSpawn] at ht; cases ht
    exact .inr (.inr (.inl ⟨h1, h2, h3, h4, .inl (sleepInv0_sw h5' hj hj' hc' htm hOK hbg hown hks)⟩))
  · exact .inr (.inr (.inr (.inl ⟨h1, h2, hfr.trans h3⟩)))
  · exact .inr (.inr (.inr (.inr (.inl ⟨h1, h2, h3, h4,
      stackInv0_sw h5 h6 hj hj' hc' htm hOK hbg hown hks, h6.frames hfr,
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
  rcases h with ⟨⟨f, ws, bd, hfr, -, -, hat, -⟩, -⟩ | hf | ⟨⟨r, hu, hks⟩, -⟩ | hD | ⟨_, _, hU, hks, -⟩ |
    ⟨_, _, _, hU, -, -, -, hks, -⟩ | hTF
  rotate_right
  · exact unwTF_own hTF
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
  unfold taskFrames otherTaskFrames
  simp only [Array.size_modify]
  congr 1
  congr 1
  funext i
  by_cases e : i = s.cur
  · simp [e]
  · simp only [e, ↓reduceIte, Array.getElem?_modify, Ne.symm e]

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
    (hsz : s.sims.size ≤ s'.sims.size := by sims_le) :
    SleepAny env tys B ann s' :=
  h.imp (fun h => sleepInv_congr h hh hk hcp hf hli hct hn hsc hrt hsz)
    (fun h => sleepF_congr h hh hk hcp hf hli hct hn hsc hrt hsz)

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
