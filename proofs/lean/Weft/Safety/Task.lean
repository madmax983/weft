/-
The end of a task (Track M, stage M5).

At the `Return` of the last frame, the machine gives the result to no frame, so the
task ends (`endTask`, `finishTask`). `stack_last`: this step has no UB, leaves no
frame and stops the task with its result.
-/
import Weft.Safety.Sched

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- A loop that keeps the state and an invariant of its accumulator. -/
theorem safe_forIn_inv {α β} (xs : List α) (b : β) (I : β → Prop) (F : α → β → M (ForInStep β))
    (s : State) (hb : I b)
    (hF : ∀ x ∈ xs, ∀ b, I b → Safe (F x b) s fun r s' => s' = s ∧ I (ForInStep.value r)) :
    Safe (forIn xs b F) s fun b' s' => s' = s ∧ I b' := by
  induction xs generalizing b with
  | nil => exact safe_pure _ _ _ ⟨rfl, hb⟩
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine safe_bind _ _ s _ _ (hF x (List.mem_cons_self ..) b hb) ?_
    rintro r s1 ⟨rfl, hr⟩
    cases r with
    | done b' => exact safe_pure _ _ _ ⟨rfl, hr⟩
    | yield b' => exact ih b' hr fun y hy => hF y (List.mem_cons_of_mem _ hy)

theorem isDone_keep (t : Nat) (s : State) : Safe (isDone t) s fun _ s' => s' = s :=
  safe_pure _ _ _ rfl

theorem allM_isDone_keep (xs : List Nat) (s : State) :
    Safe (xs.allM isDone) s fun _ s' => s' = s := by
  induction xs with
  | nil => exact safe_pure _ _ _ rfl
  | cons x xs ih =>
    simp only [List.allM]
    refine safe_bind _ _ s _ _ (isDone_keep x s) ?_
    rintro r s1 rfl
    cases r
    · exact safe_pure _ _ _ rfl
    · exact ih

/-- No task waits for another: a blocked task waits for the timer of its `sleep`
(M10 part 2). -/
def NoBlocked (s : State) : Prop :=
  ∀ (i : Nat) (t : Weft.Sem.Task), s.tasks[i]? = some t → t.st = .blocked → t.wait = some .sleep

/-- With no task that waits for another, `wakeWaiters` wakes no task. -/
theorem run_wakeWaiters (s : State) (h : NoBlocked s) :
    StateT.run (ExceptT.run wakeWaiters) s = (.ok (), s) := by
  unfold wakeWaiters
  simp only [run_bind, run_get]
  rw [run_forIn_yield s _ _ _ (fun _ b => b)]
  · have hf : ∀ (xs : List Nat), List.foldl (fun (b : List Nat) (_ : Nat) => b) [] xs = [] := by
      intro xs; induction xs <;> simp_all
    simp only [hf, List.forIn_nil, run_pure]
  · intro i b
    cases hi : s.tasks[i]? with
    | none => rfl
    | some t =>
      by_cases hb : t.st = .blocked
      · simp only [hb, h i t hi hb]
        rfl
      · have hne : (t.st != TState.blocked) = true := by
          revert hb; cases t.st <;> intro hb <;> first | rfl | exact absurd rfl hb
        simp only [hne, ↓reduceIte, run_pure]

theorem noBlocked_done (s : State) (c : Nat) (h : NoBlocked s) (g : Weft.Sem.Task → Weft.Sem.Task)
    (hg : ∀ x, (g x).st = .done) :
    NoBlocked { s with tasks := s.tasks.modify c g } := by
  intro i t hi
  rw [Array.getElem?_modify] at hi
  by_cases he : c = i
  · subst he
    simp only [↓reduceIte, Option.map_eq_some_iff] at hi
    obtain ⟨a, -, rfl⟩ := hi
    rw [hg]; intro e; cases e
  · simp only [he, ↓reduceIte] at hi; exact h i t hi

/-- The running task after its end with result `r`. -/
def doneTask (r : TaskRes) (x : Weft.Sem.Task) : Weft.Sem.Task :=
  { x with frames := [], st := .done, result := some r }

/-- The parts of the scheduler state that the end of a task keeps. -/
def endView (s : State) :=
  (s.cur, s.queues, s.sims, s.timers, s.scopes, s.steps, s.sched, s.expired)

/-- The task ended: no frame, the flow is `done`, the running task is done with a
result, and the rest of the scheduler state is the same. -/
def Ended (s s' : State) : Prop :=
  s'.frames = [] ∧ s'.flow = .done ∧ endView s' = endView s ∧
    ∃ r, s'.tasks = s.tasks.modify s.cur (doneTask r)

/-- The end of the task changes no heap cell, table or continuation. -/
def EndEq (s s' : State) : Prop :=
  s'.heap = s.heap ∧ s'.kept = s.kept ∧ s'.capture = s.capture ∧ s'.lins = s.lins ∧
    s'.conts = s.conts ∧ s'.nextId = s.nextId

/-- What the end of the running task keeps for the stacks of the other tasks (M10
part 2): their cells keep their values, the facts of `BgKeep`, the ownership
invariant, the bound of the `kept` table, and no fresh continuation. -/
def EndKeep (s s' : State) : Prop :=
  OthersKept s s' ∧ BgKeep s s' ∧ OwnInv s' ∧ s'.kept.size ≤ s'.heap.size ∧ NoFresh s'

/-- `taskFrames` reads only the task records and the running task. -/
theorem taskFrames_congr {s s' : State} (ht : s'.tasks = s.tasks) (hc : s'.cur = s.cur) :
    taskFrames s' = taskFrames s := by
  unfold taskFrames; rw [ht, hc]

/-- The end of the task after a pop to no frame: the facts of `EndKeep` from the state
`s2` after the pop. -/
theorem endKeep_of_eq {s s2 s' : State} (hE : Ended s2 s' ∧ EndEq s2 s')
    (hOK : OthersKept s s2) (hbg : BgKeep s s2) (hown : OwnInv s2)
    (hks : s2.kept.size ≤ s2.heap.size) (hnf : NoFresh s2) :
    EndKeep s s' := by
  obtain ⟨⟨hfr, -, hev, r, htk⟩, hh, hk, hcp, hli, hct, hn⟩ := hE
  have hcur : s'.cur = s2.cur := congrArg (·.1) hev
  have hT : taskFrames s' = taskFrames s2 := by
    rw [taskFrames_congr (s := { s2 with tasks := s2.tasks.modify s2.cur (doneTask r) }) htk hcur,
      taskFrames_modify_cur]
  refine ⟨fun w hw l a ha => ?_, ⟨fun a ha => ?_, ?_, ?_, fun j hj => ?_, ?_⟩, ?_, ?_,
    fun k r h => hnf k r (by rw [← hct]; exact h)⟩
  · obtain ⟨h1, h2, h3⟩ := hOK w hw l a ha
    refine ⟨?_, by rw [hk]; exact h2, fun v hv hl => linLive_of_eq hli (h3 v hv hl)⟩
    unfold Keeps at h1 ⊢; rw [hh]; exact h1
  · obtain ⟨h1, h2⟩ := hbg.1 a ha
    refine ⟨?_, by rw [hcp]; exact h2⟩
    unfold Keeps at h1 ⊢; rw [hh]; exact h1
  · rw [hct]; exact hbg.2.1
  · rw [hn]; exact hbg.2.2.1
  · obtain ⟨r0, hr0, h1, h2, h3⟩ := hbg.2.2.2.1 j hj
    exact ⟨r0, by rw [hct]; exact hr0, h1, h2, h3⟩
  · exact hbg.2.2.2.2.trans (ScopesKeep.of_eq (congrArg (·.2.2.2.2.1) hev) hcur)
  · refine own_cells hown hh hk hcp (fun a ha => .inl ?_) (by rw [hli]; exact Nat.le_refl _)
    rcases ha with ⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩
    · rw [hfr] at hw; cases hw
    · refine .inr ⟨w, ?_, l, hl⟩
      have hw' : w ∈ contFrames s' ++ taskFrames s' := hw
      rw [hT] at hw'
      unfold contFrames at hw'
      rw [hct] at hw'
      exact hw'
  · rw [hk, hh]; exact hks

/-- The end of the running task with a value: no UB, and the task ended. -/
theorem endTask_safe (env : Env) (v : Val) (s : State) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hh : (t.handle != .aborted) = true) (hnb : NoBlocked s) :
    Safe (endTask env v) s fun _ s' => Ended s s' ∧ EndEq s s' := by
  have hnb' := noBlocked_done { s with frames := [] } s.cur hnb
    (fun x => { x with frames := [], st := .done, result := some (.ok v) }) fun _ => rfl
  rcases t with ⟨fr, st, w, sw, sc, res, hd, cn, wk, wt, ws, sus, sm⟩
  unfold Safe endTask finishTask taskOf setTask
  simp only [run_bind, run_get, ht, run_pure, hh, ↓reduceIte, run_modify, beq_self_eq_true]
  cases sc <;>
  · rw [run_wakeWaiters]
    · exact ⟨⟨rfl, rfl, rfl, .ok v, rfl⟩, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · exact hnb'

/-- The end of the task (the end of stage M5): at the `Return` of the last frame, a
step of a stack of the fragment has no UB. The task ends: no frame is left and the
flow of the task is `done`. -/
theorem stack_last (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv env tys B ann s) (hl : LastReturn env s) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hh : (t.handle != .aborted) = true)
    (hnb : NoBlocked s) (hO : Others s) :
    Safe (step env) s fun _ s' => Ended s s' ∧ EndKeep s s' := by
  rcases hs with ⟨⟨f, ws, bd, hfr, hB, hb, hat, -, -, -⟩, hnf⟩ | hf | ⟨⟨r, ⟨fs, hu⟩, -⟩, -⟩ | hD
  rotate_left; rotate_left; rotate_left
  · -- An unwinding on a frame is not a code frame alone.
    exfalso
    obtain ⟨_, _, _, hfr', -⟩ := hl
    obtain ⟨_, _, _, _, _, _, _, _, hU, -⟩ := hD
    rcases hU with ⟨_, ⟨_, hfr, -⟩ | ⟨_, hfr, -⟩⟩ <;> rw [hfr] at hfr' <;> simp at hfr'
  rotate_left; rotate_left
  · -- An unwinding is not a code frame alone.
    exfalso
    obtain ⟨_, _, _, hfr', -⟩ := hl
    rcases hu with ⟨_, hfr, -⟩ | ⟨_, hfr, -⟩ <;> rw [hfr] at hfr' <;> simp at hfr'
  rotate_left
  · -- A clause with a fresh continuation has frames below it.
    exfalso
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfr, hws, -⟩ := hf
    obtain ⟨_, _, _, hfr', -⟩ := hl
    rw [hfr, hws] at hfr'
    simp at hfr'
  obtain ⟨f', bd', blk, hfr', hb', hblk, hend, hk⟩ := hl
  rw [hfr] at hfr'
  obtain ⟨⟨⟩, ⟨⟩⟩ := List.cons.inj hfr'
  rw [hb] at hb'; cases hb'
  obtain ⟨-, -, ⟨blk', c0, i0, hblk', hc0, hi0, -, -, hinv⟩, -⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hend] at hinv
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
  have hbe : bd.blocks[f.block] = blk := by
    rw [Array.getElem?_eq_getElem hlt] at hblk; exact Option.some.inj hblk
  -- The result of the frame has a value.
  obtain ⟨-, hrd, -⟩ := (hbe ▸ hfrag.init.2.2 f.block hlt) i0 hi0
  rw [initBlockOpsE, readsOk_append, run_envOps, ← stmtsInit_all, hk] at hrd
  have hre : envOps bd (TermKind.initOps bd.ret .Return) = [.use bd.ret] := by
    simp [envOps, TermKind.initOps, hfrag.ret]
  rw [hre] at hrd
  have hret : (i0.run (stmtsInit blk blk.stmts.size)).has bd.ret = true := by
    simp only [Bool.and_eq_true] at hrd
    exact readsOk_uses _ [.use bd.ret] (fun o ho => by simp at ho; exact ⟨_, ho⟩) hrd.2 bd.ret
      (by simp)
  obtain ⟨a, v, ha, hv⟩ := hinv.val bd.ret hret
  have hax : a < s.heap.size := addr_lt hinv ha
  have ht1 : TopIs (storeCell s a .moved) f := topIs_storeCell s f a .moved hinv.top
  have hown1 : OwnInv (storeCell s a .moved) :=
    own_store_flat hinv.own (isCell_top hinv.top ha) hax flat_moved
  have hcl1 : ∀ x ∈ ownList (storeCell s a .moved) bd f, IsCell (storeCell s a .moved) x :=
    fun x hx => by obtain ⟨j, hj⟩ := mem_ownList hx; exact isCell_top ht1 hj
  have hnd1 : (ownList (storeCell s a .moved) bd f).Nodup := ownList_nodup hinv.distinct
  let s2 := popState (storeCell s a .moved) bd f []
  have e : StateT.run (ExceptT.run (step env)) s =
      StateT.run (ExceptT.run (endTask env v)) s2 := by
    rw [run_step_code env s f [] bd blk hfr hb hblk]
    simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hk]
    show StateT.run (ExceptT.run (top >>= fun f => match f.cells[bd.ret]? with
      | some (some a) => load ⟨a, []⟩ >>= fun v => store ⟨a, []⟩ .moved >>= fun _ =>
          endFrame env f >>= fun _ => pop >>= fun _ => deliver env v
      | _ => ub "the result has no cell")) s = _
    simp only [run_bind, run_top s f ⟨_, hfr⟩, ha, run_load s a v hv, run_store_cell s a v _ hv,
      run_endFrame env _ f bd hb hown1 hcl1 hnd1]
    rw [run_pop _ (.code f) [] (by rw [frames_endState]; exact hfr)]
    rfl
  unfold Safe; rw [e]
  have hv2 : schedView s2 = schedView s :=
    (calm_endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).1
  have ht2 : s2.tasks = s.tasks := congrArg (·.1) hv2
  have hc2 : s2.cur = s.cur := congrArg (·.2.1) hv2
  have he2 : endView s2 = endView s := by
    simp only [schedView, Prod.mk.injEq] at hv2
    simp only [endView, hv2]
  -- The cells of the other tasks are not cells of the frame and not its buffers.
  have hnc : contFrames s = [] := hnf.frames
  have hnfR : ∀ w ∈ taskFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      x ∉ ownList (storeCell s a .moved) bd f ∧ x ≠ a := by
    intro w hw l' x hx
    refine ⟨fun hm => ?_, fun he' => ?_⟩
    · obtain ⟨j, hj⟩ := mem_ownList hm
      exact hO.not_frame hw hx (by rw [hfr]; exact List.mem_cons_self ..) j
        ((cellOf_code f j x).mpr hj)
    · subst he'
      exact hO.not_frame hw hx (by rw [hfr]; exact List.mem_cons_self ..) bd.ret
        ((cellOf_code f _ x).mpr ha)
  have hcb : ∀ x, IsCell (storeCell s a .moved) x → ∀ y ∈ ownList (storeCell s a .moved) bd f,
      x ∉ bufsAt (storeCell s a .moved).heap y :=
    fun x hx y hy hm => (hown1.out y x (hcl1 y hy) hm).1 hx
  have hcsR : ∀ w ∈ taskFrames s, ∀ (l' : LocalId) (x : Addr), w.cellOf l' = some x →
      IsCell (storeCell s a .moved) x :=
    fun w hw l' x hx => .inr ⟨w, List.mem_append_right _ hw, l', hx⟩
  have hPh : ∀ x : Addr, x ∉ ownList (storeCell s a .moved) bd f → x ≠ a →
      (∀ y ∈ ownList (storeCell s a .moved) bd f, x ∉ bufsAt (storeCell s a .moved).heap y) →
      s2.heap[x]? = s.heap[x]? := by
    intro x hx hxa hxb
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap[x]? = _
    rw [heap_endState _ _ _ hx hxb]
    have hne : ¬ a = x := fun h => hxa h.symm
    simp only [storeCell, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, hne,
      ↓reduceIte]
  have hPk : s2.kept = s.kept := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).kept = _
    rw [kept_endState]; rfl
  have hPc : s2.capture = s.capture := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).capture = _
    rw [capture_endState]; rfl
  have hPs : s2.heap.size = s.heap.size := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).heap.size = _
    rw [size_endState, storeCell_size]
  have hPl : s2.lins = s.lins := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).lins = _
    rw [lins_endState]; rfl
  have hPct : s2.conts = s.conts := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).conts = _
    rw [endState_eq]; rfl
  have hPn : s2.nextId = s.nextId := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).nextId = _
    rw [endState_eq]; rfl
  have hPsc : s2.scopes = s.scopes := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).scopes = _
    rw [endState_eq]; rfl
  have hPcur : s2.cur = s.cur := by
    show (endState (storeCell s a .moved) (ownList (storeCell s a .moved) bd f)).cur = _
    rw [endState_eq]; rfl
  have hncP : contFrames s2 = [] := by
    unfold contFrames at hnc ⊢; rw [hPct]; exact hnc
  have htP : taskFrames s2 = taskFrames s := by
    show taskFrames (popState (storeCell s a .moved) bd f []) = _
    rw [taskFrames_popState, taskFrames_storeCell]
  have frR : ∀ x, IsCell s2 x → ∃ w ∈ taskFrames s, ∃ l' : LocalId, w.cellOf l' = some x := by
    intro x hx
    have h := hx.frT hncP
    rwa [show s2.frames = [] from rfl, List.nil_append, htP] at h
  have hownP : OwnInv s2 := by
    refine own_change hown1 (fun x hx' => by
      obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
      exact hcsR w hw l' x hl')
      (by rw [hPk]; rfl)
      (by show (endState (storeCell s a .moved) _).capture = _; rw [capture_endState])
      (by rw [hPs, storeCell_size]) (fun x hx => ?_) (by rw [hPl]; exact Nat.le_refl _)
    rcases heap_endState_ch _ _ x hx with h | ⟨y, hy, hm⟩
    · refine ⟨fun hx' => ?_, Or.inl (hcl1 x h)⟩
      obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
      exact (hnfR w hw l' x hl').1 h
    · refine ⟨fun hx' => ?_, Or.inr ⟨y, hcl1 y hy, fun hy' => ?_, hm⟩⟩
      · obtain ⟨w, hw, l', hl'⟩ := frR _ hx'
        exact hcb x (hcsR w hw l' x hl') y hy hm
      · obtain ⟨w, hw, l', hl'⟩ := frR _ hy'
        exact (hnfR w hw l' y hl').1 hy
  have hOK : OthersKept s s2 := fun w hw l' x hx => by
    obtain ⟨h1, h2⟩ := hnfR w hw l' x hx
    exact ⟨keeps_of_eq (hPh x h1 h2 (hcb x (hcsR w hw l' x hx))), by rw [hPk],
      linKeepAt_of_eq hPl⟩
  have hbg : BgKeep s s2 := by
    refine ⟨fun c hc => ⟨keeps_of_eq (hPh c (fun hm => ?_) (fun e => ?_) fun y hy hm => ?_),
      by rw [hPc]; exact hc⟩, by rw [hPct]; exact Nat.le_refl _, by rw [hPn]; exact Nat.le_refl _,
      fun j hj => ?_, ScopesKeep.of_eq hPsc hPcur⟩
    · obtain ⟨j, hj⟩ := mem_ownList hm
      have hc' := hinv.own.capC c (isCell_top ⟨_, hfr⟩ hj)
      rw [hc'] at hc; cases hc
    · subst e; rw [hinv.own.capC c (isCell_top hinv.top ha)] at hc; cases hc
    · have hc' := hown1.capB y c (hcl1 y hy) hm
      have hcs : (storeCell s a .moved).capture = s.capture := rfl
      rw [hcs, hc] at hc'; cases hc'
    · obtain ⟨r0, hr0, h1, h2, h3⟩ := hj
      exact ⟨r0, by rw [hPct]; exact hr0, h1, h2, h3⟩
  refine safe_mono _ _ _ _ (endTask_safe env v s2 t (by rw [ht2, hc2]; exact ht) hh
    (fun i x hx => hnb i x (ht2 ▸ hx))) ?_
  rintro _ s' ⟨⟨h1, h2, h3, w, h4⟩, hE⟩
  exact ⟨⟨h1, h2, h3.trans he2, w, by rw [h4, ht2, hc2]⟩,
    endKeep_of_eq ⟨⟨h1, h2, h3, w, h4⟩, hE⟩ hOK hbg hownP (by rw [hPk, hPs]; exact hinv.ksz)
      fun k r h => hnf k r (by rw [← hPct]; exact h)⟩

/-- The end of an unwinding of the task (M9 step D part 3): no UB, and the task ends
with the result of the unwinding. -/
theorem unwEnd_safe (env : Env) (s : State) (r : TaskRes) (pre : Bool)
    (hfr : s.frames = [.unwind [] [] (.finish r) pre []]) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hsc : t.scope = none) (hnb : NoBlocked s)
    (hown : OwnInv s) (hks : s.kept.size ≤ s.heap.size) (hnf : NoFresh s) :
    Safe (step env) s fun _ s' => Ended s s' ∧ EndKeep s s' := by
  have hOK : OthersKept s s := fun _ _ _ _ _ => ⟨keeps_of_eq rfl, rfl, linKeepAt_of_eq rfl⟩
  have hbg : BgKeep s s :=
    ⟨fun _ h => ⟨keeps_of_eq rfl, h⟩, Nat.le_refl _, Nat.le_refl _, fun _ h => h, ScopesKeep.refl _⟩
  have hnb' := noBlocked_done { s with frames := [] } s.cur hnb
    (fun x => { x with frames := [], st := .done, result := some r }) fun _ => rfl
  rcases t with ⟨fr, st, w, sw, sc, res, hd, cn, wk, wt, ws, sus, sm⟩
  simp only at hsc; subst hsc
  have hfm : ∀ (s0 : State), StateT.run (ExceptT.run (List.filterM (fun t => do
      let x ← isDone t
      pure !x) ([] : List Nat))) s0 = (.ok [], s0) := fun _ => rfl
  have hch : StateT.run (ExceptT.run (childrenIn [])) s = (.ok [], s) := by
    unfold childrenIn; rw [show deepFuel = 99999 + 1 from rfl]; exact childrenIn_go_nil _ _
  unfold Safe step unwindStep finishTask taskOf setTask
  simp only [run_bind, run_get, hfr]
  cases pre <;>
  · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, run_bind, hch, hfm,
      List.forIn_nil, run_pure, run_modify, List.isEmpty_nil, run_get, ht, beq_self_eq_true]
    rw [run_wakeWaiters]
    · exact ⟨⟨rfl, rfl, rfl, r, rfl⟩, endKeep_of_eq (s2 := s) ⟨⟨rfl, rfl, rfl, r, rfl⟩, rfl, rfl, rfl, rfl, rfl,
        rfl⟩ hOK hbg hown hks hnf⟩
    · exact hnb'

/-- The step from `s` to `s'` blocked the task at a call of `sleep` (M10 part 1): the
state `W` before the block has the stack `SleepInv` and the view of the scheduler of `s`. -/
def Slept (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  ∃ W ms t, SleepInv env tys B ann W ∧ s.tasks[s.cur]? = some t ∧
    s' = sleptState W t.waitSeq ms ∧ schedView W = schedView s ∧ OthersStep s W

/-- A step of a task whose stack is of the fragment has no UB. After it, the stack is
of the fragment again, the task has ended with no frame, or the task sleeps. -/
theorem task_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (hs : StackInv env tys B ann s) (t : Weft.Sem.Task)
    (ht : s.tasks[s.cur]? = some t) (hh : (t.handle != .aborted) = true)
    (hsc : t.scope = none ∨ ¬ AllAbort env tys B) (hcn : t.cancel = false) (hex : s.expired = [])
    (hso : ScopesOk s)
    (hnb : NoBlocked s) (hO : Others s) :
    Safe (step env) s fun _ s' =>
      ((StackInv env tys B ann s' ∧ Steady s s') ∧ (OthersKept s s' ∧ Others s' ∧ BgKeep s s') ∧
        (s'.flow = s.flow ∨ (StackInv0 env tys B ann s' ∧ NoFresh s' ∧ PreMoveS env tys s'))) ∨
        (Ended s s' ∧ EndKeep s s') ∨
        Slept env tys B ann s s' := by
  by_cases hsl : (StackInv0 env tys B ann s ∧ NoFresh s) ∧ AtSleep env tys ann s
  · obtain ⟨⟨h0, hnf⟩, hat⟩ := hsl
    refine safe_mono _ s _ _ (sleep_step env tys B ann hP s h0 hnf hat t ht hcn hex hso hO) ?_
    rintro _ s' ⟨W, ms, hW, rfl, hv⟩
    exact .inr (.inr ⟨W, ms, t, hW, ht, rfl, hv⟩)
  by_cases hl : LastReturn env s
  · exact safe_mono _ s _ _ (stack_last env tys B ann hP s hs hl t ht hh hnb hO)
      fun _ _ h => Or.inr (.inl h)
  by_cases he : UnwEnd s
  · obtain ⟨after, pre, hfr⟩ := he
    obtain ⟨r, hr⟩ : ∃ r, after = .finish r := by
      rcases hs with ⟨⟨f, ws, _, hfr', -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfr', -⟩ |
        ⟨⟨r, ⟨fs, ⟨_, hfr', -⟩ | ⟨_, hfr', -⟩⟩, -⟩, -⟩ |
        ⟨_, _, _, _, _, _, _, _, ⟨_, ⟨_, hfr', -⟩ | ⟨_, hfr', -⟩⟩, -⟩ <;> rw [hfr] at hfr' <;>
        simp at hfr'
      exact ⟨r, hfr'.2.1⟩
    subst hr
    have hnf : NoFresh s := by
      rcases hs with ⟨⟨f, ws, _, hfr', -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfr', -⟩ |
        ⟨⟨r, ⟨fs, ⟨_, -, hU⟩ | ⟨_, hfr', -⟩⟩, -⟩, -⟩ |
        ⟨_, _, _, _, _, _, _, _, ⟨_, ⟨_, hfr', -⟩ | ⟨_, hfr', -⟩⟩, -⟩
      all_goals first | exact hU.nf | (rw [hfr] at hfr'; simp at hfr')
    -- An unwinding to the end of the task comes from a `Fail` (`AllAbort`): then no
    -- body makes a scope, and the task is not a child of a scope.
    have haa : AllAbort env tys B := by
      rcases hs with ⟨⟨f, ws, _, hfr', -⟩, -⟩ | ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hfr', -⟩ |
        ⟨-, haa⟩ | ⟨_, _, _, _, _, _, _, _, ⟨_, ⟨_, hfr', -⟩ | ⟨_, hfr', -⟩⟩, -⟩
      all_goals first | exact haa | (rw [hfr] at hfr'; simp at hfr')
    exact safe_mono _ s _ _ (unwEnd_safe env s r pre hfr t ht (hsc.resolve_right fun h => h haa)
      hnb (stackInv_own hs).1
      (stackInv_own hs).2 hnf) fun _ _ h => Or.inr (.inl h)
  exact safe_mono _ s _ _ (stack_step env tys B ann hP s hs hl he t ht hcn hex hso
    (fun h0 hnf ha => hsl ⟨⟨h0, hnf⟩, ha⟩) hO) fun _ _ h => Or.inl h

end Weft.Safety
