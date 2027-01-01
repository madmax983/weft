/-
Track M, stage M10 part 3 (step 3f): a `join` of a task handle local.

The run of a `Join` terminator reads the handle `.task t` of the handle local. If task
`t` is done, the step moves the handle, marks the handle of the record of `t` as
consumed, takes its result `v`, and gives `v` to the destination local (`deliver`). If
task `t` is not done, the task blocks at the terminator (`block (.join t)`): the
terminator runs again when the task wakes.

A step at a `join` changes the record of another task, so it is not a step of
`stack_step`. The scheduler runs it (`RunN.lean`) with `join_step`.
-/
import Weft.Safety.Spawn

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The task records after a `join` of task `t` that is done: the handle is consumed and
the result is taken. -/
def joinT (a : Array Weft.Sem.Task) (t : Nat) : Array Weft.Sem.Task :=
  (a.modify t fun x => { x with handle := .consumed }).modify t fun x => { x with result := none }

/-- The record of the running task after it blocks at a `join` of task `t`. -/
def jwaitTask (t : Nat) (x : Weft.Sem.Task) : Weft.Sem.Task :=
  { x with st := .blocked, wait := some (.join t), suspended := true }

/-- The state after the running task blocks at a `join` of task `t`. -/
def jwaitState (s : State) (t : Nat) : State :=
  { s with tasks := s.tasks.modify s.cur (jwaitTask t), flow := .block }

theorem notFits_of_tsk {tys : Tys} {bd : Body} {l : LocalId} (h : tskOf tys bd l = true) :
    ∀ e, ¬ LocalFits tys bd l e := by
  intro e he
  cases e with
  | val k => simp only [LocalFits] at he; rw [kindOf_of_tsk h] at he; cases he
  | ref k => simp only [LocalFits] at he; rw [refKindOf_of_tsk h] at he; cases he
  | vref k => simp only [LocalFits] at he; rw [vrefOf_of_tsk h] at he; cases he
  | vec _ => exact he
  | sref _ => exact he

/-- The facts of a `join` of the fragment (`callFrag`). -/
theorem callFrag_join {tys : Tys} {bd : Body} {i : Cells} {task : Operand} {dest : Place}
    {n : BlockId} {u : Option BlockId} (h : callFrag tys bd i (.Join task dest n u) = true) :
    ∃ x d k, task = .Move ⟨x, #[]⟩ ∧ dest = ⟨d, #[]⟩ ∧ i.has x = true ∧ tskOf tys bd x = true ∧
      freeOf (targets tys bd) i x = true ∧ upvarL bd x = false ∧ kindOf tys bd d = some k ∧
      tskShape tys bd x = some k ∧ d ≠ x ∧ isEnvL bd d = false := by
  rcases task with ⟨⟨x, px⟩⟩ | ⟨⟨x, px⟩⟩ | _ <;> rcases dest with ⟨d, pd⟩ <;> simp [callFrag] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hpx, hx⟩, htx⟩, hfx⟩, hux⟩, hpd⟩, hks0⟩, hks⟩, hne⟩, hev⟩ := h
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hks0
  subst hpx; subst hpd
  rw [hk] at hks
  exact ⟨x, d, k, rfl, rfl, hx, htx, hfx, hux, hk, hks.symm, hne, hev⟩

/-- The run of a `join` of a task that is done, up to `joinDone`: the move of the handle
and the wait of the frame for the result. -/
theorem run_join_head (env : Env) (bd : Body) (s : State) (f : Frame) (fs : List SFrame)
    (x d : LocalId) (n : BlockId) (u : Option BlockId) (a : Addr) (t : Nat)
    (hfr : s.frames = .code f :: fs) (hpl : PlainLocal f x a)
    (hv : s.heap[a]? = some (some (.task t))) (hdn : ((s.tasks[t]?).map (·.st == .done)).getD true = true) :
    StateT.run (ExceptT.run (execTerm env bd (.Join (.Move ⟨x, #[]⟩) ⟨d, #[]⟩ n u))) s =
      StateT.run (ExceptT.run (joinDone env t f.henv))
        (withTop (storeCell s a .moved) { f with pending := some ⟨⟨d, #[]⟩, some n⟩ }) := by
  have hd : StateT.run (ExceptT.run (derefVal (.task t))) s = (.ok (.task t), s) := rfl
  have hi : StateT.run (ExceptT.run (isDone t)) s =
      (.ok (((s.tasks[t]?).map (·.st == .done)).getD true), s) := rfl
  have ht1 : TopIs (storeCell s a .moved) f := ⟨fs, hfr⟩
  unfold execTerm
  simp only [run_bind, run_pure, evalPlace, deepFuel_succ,
    run_evalPlace_local s f x a 99999 ⟨fs, hfr⟩ hpl, run_load s a _ hv, hd, hi, hdn, ↓reduceIte,
    run_store_cell s a _ _ hv]
  unfold await
  simp only [run_bind, run_top _ f ht1]
  rw [run_setTop _ f _ ht1]
  simp only [run_top _ _ (topIs_withTop _ f _ ht1)]

/-- `joinDone` of task `t` that is done: a fault if the handle is not live or the result
is taken; with a live handle and a value `v`, the result goes to the frame on top
(`deliver`) from the state with the handle consumed and the result taken. For a task that
failed or was cancelled (stage X4), `fail` runs from that state, and the scope of the task
is marked as propagated. -/
theorem joinDone_safe (env : Env) (t : Nat) (henv : HEnv) (X : State) (x : Weft.Sem.Task)
    (Q : Unit → State → Prop) (hx : X.tasks[t]? = some x)
    (hown : ∀ sid sc, x.scope = some sid → X.scopes[sid]? = some sc → sc.owner = X.cur)
    (Y : State) (hY : { X with tasks := joinT X.tasks t } = Y)
    (hd : ∀ v, x.result = some (.ok v) → Safe (deliver env v) Y Q)
    (hf : ((∃ m, x.result = some (.failed m)) ∨ x.result = some .cancelled) →
      ∀ m sc', ScopesUp X.cur X.scopes sc' → Safe (failWith env m henv) { Y with scopes := sc' } Q) :
    Safe (joinDone env t henv) X Q := by
  subst hY
  unfold joinDone taskOf setTask
  simp only [Safe, run_bind, run_get, hx, run_pure]
  by_cases hh : x.handle = .live
  · simp only [hh]
    have hl : (LinSt.live != LinSt.live) = false := rfl
    rcases hr : x.result with _ | ⟨v | m | _⟩
    · exact trivial
    · exact hd v hr
    · have h := hf (.inl ⟨m, hr⟩) m
      cases hs : x.scope with
      | none => exact h X.scopes (.refl _)
      | some sid => exact h _ (.modify X.scopes sid fun sc => hown sid sc hs)
    · have h := hf (.inr hr)
      cases hs : x.scope with
      | none => exact h _ X.scopes (.refl _)
      | some sid =>
        cases hsc : X.scopes[sid]? with
        | none =>
          have h' := h "task was cancelled" X.scopes (.refl _)
          simp only [hl, Bool.false_eq_true, ↓reduceIte, run_pure, run_bind,
            run_modify, run_get, hsc]
          exact h'
        | some sc =>
          have h' := h (sc.failure.getD "task was cancelled") _ (.prop X.scopes sid sc hsc (hown sid sc hs hsc))
          simp only [hl, Bool.false_eq_true, ↓reduceIte, run_pure, run_bind,
            run_modify, run_get, hsc]
          exact h'
  · have hb : (x.handle != LinSt.live) = true := by
      cases e : x.handle <;> first | rfl | exact absurd e hh
    simp only [hb, ↓reduceIte]
    exact trivial

/-- `await` and `deliver` from a state with frame `f` on top: the run of `deliver` from
the state where the frame waits. -/
theorem run_await_deliver (env : Env) (S : State) (f : Frame) (d : LocalId) (n : BlockId) (v : Val)
    (ht : TopIs S f) :
    StateT.run (ExceptT.run (await ⟨d, #[]⟩ (some n) >>= fun _ => deliver env v)) S =
      StateT.run (ExceptT.run (deliver env v)) (withTop S { f with pending := some ⟨⟨d, #[]⟩, some n⟩ }) := by
  unfold await
  simp only [run_bind, run_top S f ht]
  rw [run_setTop S f _ ht]

theorem withTop_tasks (S : State) (g : Frame) (T : Array Weft.Sem.Task) :
    withTop { S with tasks := T } g = { withTop S g with tasks := T } := by
  unfold withTop
  cases h : S.frames with
  | nil => simp [h]
  | cons w ws => cases w <;> simp [h]

theorem withTop_joinT (S : State) (g : Frame) (t : Nat) :
    { withTop S g with tasks := joinT (withTop S g).tasks t } =
      withTop { S with tasks := joinT S.tasks t } g := by
  unfold withTop
  cases h : S.frames with
  | nil => simp [h]
  | cons w ws => cases w <;> simp [h]

/-- The frames of the other tasks stay when each record keeps its frames. -/
theorem taskFrames_retask (X : State) (T : Array Weft.Sem.Task) (hsz : T.size = X.tasks.size)
    (hf : ∀ k : Nat, (T[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (X.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames)) :
    taskFrames { X with tasks := T } = taskFrames X := by
  unfold taskFrames otherTaskFrames
  have hh : heldFrames { X with tasks := T } = heldFrames X := rfl
  have ht : templFrames { X with tasks := T } = templFrames X := rfl
  rw [hh, ht]
  congr 2
  unfold stackFrames
  simp only [hsz]
  simp only [List.flatMap_def]
  congr 1
  refine List.map_congr_left fun i _ => ?_
  split
  · rfl
  · rw [hf i]

theorem joinT_size (a : Array Weft.Sem.Task) (t : Nat) : (joinT a t).size = a.size := by
  simp [joinT]

theorem joinT_get (a : Array Weft.Sem.Task) (t k : Nat) :
    (joinT a t)[k]? = (a[k]?).map fun x =>
      if t = k then { x with handle := .consumed, result := none } else x := by
  unfold joinT
  rw [Array.getElem?_modify, Array.getElem?_modify]
  split
  · cases a[k]? <;> rfl
  · cases a[k]? <;> rfl

theorem joinT_frames (a : Array Weft.Sem.Task) (t k : Nat) :
    ((joinT a t)[k]?).map (fun x : Weft.Sem.Task => x.frames) =
      (a[k]?).map (fun x : Weft.Sem.Task => x.frames) := by
  rw [joinT_get]; cases a[k]? <;> simp only [Option.map_none, Option.map_some] <;>
    split <;> rfl

theorem joinT_scope (a : Array Weft.Sem.Task) (t k : Nat) :
    ((joinT a t)[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape)) =
      (a[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape)) := by
  rw [joinT_get]; cases a[k]? <;> simp only [Option.map_none, Option.map_some] <;>
    split <;> rfl

/-- `FootP` from two states with the same task records, read with other task records
that keep the frames. -/
theorem footP_retask {f : Frame} {O : Addr → Prop} {X Y : State} (h : FootP f O X Y)
    (T : Array Weft.Sem.Task) (hX : taskFrames { X with tasks := T } = taskFrames X)
    (hY : taskFrames { Y with tasks := T } = taskFrames Y) :
    FootP f O { X with tasks := T } { Y with tasks := T } := by
  obtain ⟨h1, h2, h3, ⟨c1, c2, c3, c4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ⟨?_, c2, ⟨c3.1, c3.2.1, by rw [hX, hY]; exact c3.2.2⟩, c4⟩, ?_⟩
  · simp only [schedView, Prod.mk.injEq] at c1 ⊢
    exact ⟨trivial, c1.2⟩
  · intro n oa hn
    rcases h5 n oa hn with e | e
    · exact .inl e
    · refine .inr fun w hw => e w ?_
      have : ({ X with tasks := T } : State).frames.tail ++ parkFrames { X with tasks := T } =
          X.frames.tail ++ parkFrames X := by
        unfold parkFrames; rw [hX]; rfl
      rw [this] at hw; exact hw

/-- A `join` of a task that is not done, in a cancelled task, aborts the task (U4a). -/
theorem run_join_cancel (env : Env) (bd : Body) (s : State) (f : Frame) (fs : List SFrame)
    (x d : LocalId) (n : BlockId) (u : Option BlockId) (a : Addr) (t : Nat) (xr : Weft.Sem.Task)
    (hfr : s.frames = .code f :: fs) (hpl : PlainLocal f x a)
    (hv : s.heap[a]? = some (some (.task t))) (hxr : s.tasks[t]? = some xr) (hdn : xr.st ≠ .done)
    (pt : Weft.Sem.Task) (hpt : s.tasks[s.cur]? = some pt) (hcn : pt.cancel = true)
    (hc : AllCode s.frames) :
    StateT.run (ExceptT.run (execTerm env bd (.Join (.Move ⟨x, #[]⟩) ⟨d, #[]⟩ n u))) s =
      (.ok (), abortedState s .cancelled) := by
  have hd : StateT.run (ExceptT.run (derefVal (.task t))) s = (.ok (.task t), s) := rfl
  have hi : StateT.run (ExceptT.run (isDone t)) s =
      (.ok (((s.tasks[t]?).map (·.st == .done)).getD true), s) := rfl
  have hb : ((s.tasks[t]?).map (·.st == .done)).getD true = false := by
    rw [hxr]; simp only [Option.map_some, Option.getD_some]
    cases e : xr.st <;> first | rfl | exact absurd e hdn
  unfold execTerm
  simp only [run_bind, run_pure, evalPlace, deepFuel_succ,
    run_evalPlace_local s f x a 99999 ⟨fs, hfr⟩ hpl, run_load s a _ hv, hd, hi, hb,
    Bool.false_eq_true, ↓reduceIte, run_checkInterrupt_cancel s pt hpt hcn hc]

/-- The task records keep their frames and their scopes. -/
structure Retask (X : State) (T : Array Weft.Sem.Task) : Prop where
  size : T.size = X.tasks.size
  frames : ∀ k : Nat, (T[k]?).map (fun x : Weft.Sem.Task => x.frames) =
    (X.tasks[k]?).map (fun x : Weft.Sem.Task => x.frames)
  scope : ∀ k : Nat, (T[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape)) =
    (X.tasks[k]?).map (fun x : Weft.Sem.Task => (x.scope, x.shape))

theorem Retask.scopesKeep {X : State} {T : Array Weft.Sem.Task} (h : Retask X T) :
    ScopesKeep X { X with tasks := T } :=
  ⟨Nat.le_refl _, rfl, fun _ sc h => ⟨sc, h, rfl, rfl⟩, (TasksKeep.of_map (s' := { X with tasks := T })
    fun k => h.scope k).old⟩

theorem Retask.taskFrames {X : State} {T : Array Weft.Sem.Task} (h : Retask X T) :
    taskFrames { X with tasks := T } = taskFrames X :=
  taskFrames_retask X T h.size h.frames

theorem Retask.symm {X : State} {T : Array Weft.Sem.Task} (h : Retask X T) :
    Retask { X with tasks := T } X.tasks :=
  ⟨h.size.symm, fun k => (h.frames k).symm, fun k => (h.scope k).symm⟩

theorem retask_joinT (X : State) (t : Nat) : Retask X (joinT X.tasks t) :=
  ⟨joinT_size _ _, joinT_frames _ _, joinT_scope _ _⟩

/-- The frame invariant with other task records that keep their frames and scopes. -/
theorem FrameInv.retask {tys : Tys} {bd : Body} {X : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd X f c i) {T : Array Weft.Sem.Task} (hT : Retask X T) :
    FrameInv tys bd { X with tasks := T } f c i :=
  inv_keep h h.top (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) h.ksz rfl (fun _ _ _ _ _ => keeps_of_eq rfl)
    (own_eq h.own rfl rfl rfl rfl (linsUp_of_eq rfl) (contsSame_of_eq rfl hT.taskFrames))
    (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl)
    (Nat.le_refl _) hT.scopesKeep
    (hot := fun _ => othersHold_of_heap (fun b hb => hb.of_frames rfl hT.frames) (fun _ _ => rfl))

theorem At.retask {env : Env} {tys : Tys} {bd : Body} {ca ia : CellAnn} {X : State} {g : Frame}
    (h : At env tys bd ca ia X g) {T : Array Weft.Sem.Task} (hT : Retask X T) :
    At env tys bd ca ia { X with tasks := T } g := by
  obtain ⟨hb, hr, ⟨blk, c0, i0, h1, h2, h3, h4, h5, hinv⟩, ht, hgd⟩ := h
  exact ⟨hb, hr, ⟨blk, c0, i0, h1, h2, h3, h4, h5, hinv.retask hT⟩, ht, hgd⟩

/-- The facts of a step at a `join` of a task that is done (M10 part 3, step 3f): the
state `Q` of the frame after its step, with the stack invariant and the facts of a
step of the running task; the step then marks the handle of task `t` as consumed and
takes its result (`joinT`). -/
def Joined (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  ∃ (Q : State) (t : Nat) (x : Weft.Sem.Task), s' = { Q with tasks := joinT Q.tasks t } ∧
    ((StackInv0 env tys B ann Q ∧ CalmP s Q) ∧ OthersStep s Q) ∧ PreMoveS env tys Q ∧
    s.tasks[t]? = some x ∧ x.st = .done ∧ x.scope ≠ none ∧ s.cur < t

/-- The facts of a block at a `join` of a task that is not done (M10 part 3, step 3f). -/
def JWaited (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  ∃ (t : Nat) (x : Weft.Sem.Task), StackInv0 env tys B ann s ∧ NoFresh s ∧ PreMoveS env tys s ∧
    s' = jwaitState s t ∧ s.tasks[t]? = some x ∧ x.st ≠ .done ∧ s.cur < t ∧
    ∀ w ∈ s.frames, isUnwind w = false

/-- The facts of a `join` of a child task that failed or was cancelled (stage X4), relative
to the state where the `join` took the result: `fail` started the unwinding of the task, or
a clause of `Fail` runs with a fresh continuation. -/
def JFailed (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  ∃ (t : Nat) (x : Weft.Sem.Task), s.tasks[t]? = some x ∧ x.st = .done ∧ x.scope ≠ none ∧
    s.cur < t ∧ PreMoveS env tys s ∧
    ((FreshInv env tys B ann s' ∨ (UnwF env s' ∧ AllAbort env tys B)) ∧
      StillD { s with tasks := joinT s.tasks t } s') ∧
        OthersStep { s with tasks := joinT s.tasks t } s'

/-- A step at a `join` of the fragment: no UB, and the facts of `Joined`, `JWaited` or
`JFailed`. The result of a child task has the shape of its record (`ResFits`). -/
theorem join_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hj : AtJoin env s)
    (pt : Weft.Sem.Task) (hpt : s.tasks[s.cur]? = some pt)
    (hca : pt.cancel = true → AllAbort env tys B)
    (hso : ScopesOk env tys B s) (hO : Others s)
    (hrf : ∀ (t : Nat) (x : Weft.Sem.Task), s.cur < t → s.tasks[t]? = some x → ResFits env tys B x) :
    Safe (step env) s fun _ s' => Joined env tys B ann s s' ∨ JWaited env tys B ann s s' ∨
      (((UnwF env s' ∧ AllAbort env tys B) ∧ Still s s') ∧ OthersStep s s') ∨
      (((UnwT env tys B s' ∨ UnwTH env tys B ann s') ∧ StillD s s') ∧ OthersStep s s') ∨
      JFailed env tys B ann s s' := by
  have h0' := h0
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h0
  obtain ⟨f', ws', bd', blk, task, dest, n, u, hfr', hb', hblk, hst, hkd⟩ := hj
  rw [hfr] at hfr'
  have e1 := List.cons.inj hfr'
  injection e1.1 with e3
  subst e3; have e2 := e1.2; subst e2
  rw [hb] at hb'; cases hb'
  have hat0 := hat
  obtain ⟨-, hnr, ⟨blk', c0, i0, hblk', hc0, hi0, hcl, hle, hinv⟩, htys⟩ := hat
  rw [hblk] at hblk'; cases hblk'
  rw [hst] at hinv
  have hfrag := (frag_unique hP f.body bd hB hb).1
  have hbf := hfrag.blocks f.block blk c0 i0 hblk hc0 hi0 hcl
  have hcf : callFrag tys bd (i0.run (stmtsInit blk blk.stmts.size)) blk.term.kind = true := by
    rcases hbf.2.1 with h | h | h
    · rw [hkd] at h; cases h
    · exact h
    · rw [hkd] at h; simp [termFrag] at h
  rw [hkd] at hcf
  obtain ⟨x, d, k, rfl, rfl, hhx, htx, hfx, hux, hkdk, hks, hdx, hev⟩ := callFrag_join hcf
  obtain ⟨a, t, ha, hv⟩ := hinv.tsks.held x hhx htx
  obtain ⟨⟨⟨hct, xr, hxr, hxsc⟩, xr', sid, sc, hxr', hxs, hsc, how⟩, hsT⟩ :=
    hinv.tsks.res x a t htx ha hv
  rw [hxr] at hxr'; cases hxr'
  have hpl := plain_of_inv hinv ha
  have hpm' : f.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) :=
    entry_lite hP hB hb hblk hle fun _ _ _ _ _ _ _ _ _ _ hk' => by rw [hkd] at hk'; cases hk'
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte, hkd]
  by_cases hdn : xr.st = .done
  rotate_left
  · -- The task blocks.
    have hac : AllCode s.frames := by
      rw [hfr]
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact .inl ⟨f, rfl⟩
      · exact chain_code_nl hc (not_leaf_of_term hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT])) w hw
    unfold Safe
    cases hcn : pt.cancel
    · have hd' : StateT.run (ExceptT.run (derefVal (.task t))) s = (.ok (.task t), s) := rfl
      have hi : StateT.run (ExceptT.run (isDone t)) s =
          (.ok (((s.tasks[t]?).map (·.st == .done)).getD true), s) := rfl
      have hb' : ((s.tasks[t]?).map (·.st == .done)).getD true = false := by
        rw [hxr]; simp only [Option.map_some, Option.getD_some]
        cases e : xr.st <;> first | rfl | exact absurd e hdn
      unfold execTerm
      simp only [run_bind, run_pure, evalPlace, deepFuel_succ,
        run_evalPlace_local s f x a 99999 ⟨ws, hfr⟩ hpl, run_load s a _ hv, hd', hi, hb',
        Bool.false_eq_true, ↓reduceIte]
      have hci := safe_checkInterruptF s pt hpt hcn hac
      unfold Safe at hci
      revert hci
      generalize StateT.run (ExceptT.run checkInterrupt) s = r
      rcases r with ⟨e | b, s1⟩
      · cases e <;> simp
      rintro (⟨rfl, rfl, -⟩ | ⟨rfl, hL⟩)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        unfold block setTask
        simp only [run_bind, run_get, run_modify, run_pure]
        exact .inr (.inl ⟨t, xr, h0', hnf, preMoveS_top hfr hb hpm' (noGuard_term hblk hst), rfl, hxr, hdn, hct, hac.noU⟩)
      · simp only [↓reduceIte, run_pure]
        exact .inr (.inr (.inr (.inl (late_here hP hfr hB hb hnr hfo hc hd hnf hO hinv htys hso hL))))
    · rw [run_join_cancel env bd s f ws x d n u a t xr hfr hpl hv hxr hdn pt hpt hcn hac]
      exact .inr (.inr (.inl (abort_here hP (hca hcn) hfr hB hb hnr hfo hc hd hnf hO hinv .cancelled
        (chain_noU_of_term hc hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT])))))
  -- The task is done: the run up to `joinDone`.
  have hdn' : ((s.tasks[t]?).map (·.st == .done)).getD true = true := by
    rw [hxr]; simp only [Option.map_some, Option.getD_some, hdn]; rfl
  refine (safe_congr2 _ _ s _ _ (run_join_head env bd s f ws x d n u a t hfr hpl hv hdn')).mpr ?_
  -- The result of the task.
  have hsh : xr.shape = some k := by
    obtain ⟨xs, hxs', hxk⟩ := hsT
    rw [hxr] at hxs'; cases hxs'
    rw [hxk, hks]
  have hres : (xr.result = none ∨ ∃ v, xr.result = some (.ok v) ∧ ValOk k v) ∨
      (((∃ m, xr.result = some (.failed m)) ∨ xr.result = some .cancelled) ∧
        AllAbort env tys B ∧ ¬ NoScopes env B) := by
    rcases hrf t xr hct hxr with h | h | h | h
    · exact absurd h hxsc
    · exact .inl (.inl h)
    · exact .inl (.inr (h.1 k hsh))
    · exact .inr h
  let O : Addr → Prop := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a
  -- The move of the handle.
  obtain ⟨hinvK, hftK⟩ := kill_inv (O := O) hinv x hhx a ha hfx (.inl (notFits_of_tsk htx)) hux
  let S0 := storeCell s a .moved
  have hRT : Retask S0 (joinT S0.tasks t) := retask_joinT S0 t
  have hinvT := hinvK.retask hRT
  have hinvT' : FrameInv tys bd { S0 with tasks := joinT S0.tasks t } f
      (c0.run (stmtsOps bd blk blk.stmts.size))
      ((i0.run (stmtsInit blk blk.stmts.size)).run (blk.term.kind.initOps bd.ret)) := by
    rw [hkd]
    simpa [TermKind.initOps, Operand.initOps, Cells.run, Place.readOps, Cells.step] using hinvT
  have hug : UsesOnly blk.term.kind.useOps := by
    intro op ho
    rw [hkd] at ho
    simp [TermKind.useOps, Operand.useOps, Place.useOps] at ho
    rcases ho with rfl | rfl <;> exact ⟨_, rfl⟩
  have htl := dest_tail (O := O) env tys bd (ann f.body).1 (ann f.body).2
    { S0 with tasks := joinT S0.tasks t } f ws hfrag hb hnr htys blk c0 i0 hblk hc0 hi0 hcl d n hug
    (by rw [hkd]; simp [TermKind.useOps, Operand.useOps, Place.useOps]) hev
    (by rw [hkd]; simp [TermKind.normalSuccs]) (by rw [hkd]; simp [TermKind.edgeOps]) hfr hch
    (hfrag.udests _ _ hblk _ (by rw [hkd]; rfl)) hinvT' k hkdk
  refine joinDone_safe env t f.henv _ xr _ (by rw [tasks_withTop]; exact hxr)
    (fun sid1 sc1 h1 h2 => by
      rw [scopes_withTop] at h2; rw [cur_withTop]
      rw [hxs] at h1; cases h1
      cases hsc.symm.trans h2; exact how)
    (withTop { S0 with tasks := joinT S0.tasks t }
      { f with pending := some ⟨⟨d, #[]⟩, some n⟩ })
    (withTop_joinT _ _ _) ?_ ?_
  rotate_left
  · -- The task failed or was cancelled (stage X4).
    intro hr m sc' hup
    obtain ⟨haa, hns⟩ : AllAbort env tys B ∧ ¬ NoScopes env B := by
      rcases hres with (h | ⟨v, h, -⟩) | h
      · rcases hr with ⟨m, hr⟩ | hr <;> rw [h] at hr <;> cases hr
      · rcases hr with ⟨m, hr⟩ | hr <;> rw [h] at hr <;> cases hr
      · exact h.2
    have hR0 : Retask s (joinT s.tasks t) := retask_joinT s t
    let s1 : State := { s with tasks := joinT s.tasks t }
    have hpt1 : s1.tasks[s1.cur]? = some pt := by
      show (joinT s.tasks t)[s.cur]? = _
      rw [joinT_get, hpt]; simp [Nat.ne_of_gt hct]
    have hinv1 := hinv.retask hR0
    obtain ⟨f2, ws2, bd2, hfr2, -, hb2, -, -, hc2, hd2, hvw2, -⟩ :=
      stackInv0_congr (s' := s1) h0' rfl rfl rfl rfl rfl (contsSame_of_eq rfl hR0.taskFrames)
        (Nat.le_refl _) hR0.scopesKeep
        (.inl (by unfold RootOf; exact congrArg (·.bind lastBody) (hR0.frames s.cur))) (Nat.le_refl _)
        (hfh := fun _ hb => hb.of_frames rfl hR0.frames)
    have e4 : (SFrame.code f2 :: ws2) = .code f :: ws := hfr2.symm.trans hfr
    injection e4 with e5 e6; injection e5 with e5; subst e5; subst e6
    rw [hb] at hb2; cases hb2
    refine safe_mono _ _ _ _ (fail_live_moved hP (haa.tmOk hns) (s := s1) hfr hB hb hnr hfo hc2 hd2
      hvw2 (hnf.keep (contsSame_of_eq rfl hR0.taskFrames))
      (by unfold Others at hO ⊢; rw [hR0.taskFrames]; exact hO) hinv1
      (hP.erefAt hB hb hblk hc0 hi0 hcl (by rw [hkd]; rfl) (by rw [hkd]; rfl) (by rw [hkd]; rfl)) htys
      (chain_noU_of_term hc hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT])) pt hpt1
      x hhx a ha hfx (.inl (notFits_of_tsk htx)) hux (some ⟨⟨d, #[]⟩, some n⟩) m sc'
      (by rw [scopes_withTop, cur_withTop] at hup; exact hup)) ?_
    exact fun _ s' h => .inr (.inr (.inr (.inr ⟨t, xr, hxr, hdn, hxsc, hct, preMoveS_top hfr hb hpm' (noGuard_term hblk hst), h⟩)))
  intro v hv
  have hvk : ValOk k v := by
    rcases hres with (h | ⟨v', h1, h2⟩) | ⟨h, -⟩
    · rw [hv] at h; cases h
    · rw [hv] at h1; cases h1; exact h2
    · rcases h with ⟨m, h⟩ | h <;> rw [hv] at h <;> cases h
  refine (safe_congr2 _ _ _ _ _ (run_await_deliver env { S0 with tasks := joinT S0.tasks t } f d n v
    ⟨ws, hfr⟩)).mp ?_
  refine safe_mono _ _ _ _ (htl v hvk) ?_
  rintro _ S' ⟨⟨g, hatg, hgc, hgb, hgch, hmv⟩, hfp⟩
  left
  have hS'T : S'.tasks = joinT s.tasks t := by
    have e := hfp.2.2.2.1.1; simp only [schedView, Prod.mk.injEq] at e; exact e.1
  have hRS : Retask S' s.tasks :=
    ⟨by rw [hS'T, joinT_size], fun k => by rw [hS'T, joinT_frames],
      fun k => by rw [hS'T, joinT_scope]⟩
  let Q : State := { S' with tasks := s.tasks }
  have hatQ : At env tys bd (ann f.body).1 (ann f.body).2 Q g := hatg.retask hRS
  have hftQ : FootP f O S0 Q :=
    footP_retask hfp s.tasks hRT.symm.taskFrames hRS.taskFrames
  have hpar := stack_framePost env tys B ann s f ws bd hfr hB hb hat0 hch hc hd hvw hpm' hid hfo hO
    hfrag.entry Q (fun _ _ hgb hm => topKont_moved htk.1 hb hgb hm
      (notRegion_of_term htk hb hblk (by rw [hkd]; simp [RegionTerm])))
    (fun h => absurd (h blk hblk) (by omega)) ⟨⟨g, hatQ, fun l a' h => .inl ⟨l, by rw [← hgc]; exact h, fun h => hmv.2.2.2.2 ▸ h⟩, hgb, hgch, hmv⟩,
      footP_trans hftK hftQ⟩
  obtain ⟨xs, hxs⟩ := hatQ.pos.choose_spec.choose_spec.choose_spec.2.2.2.2.2.top
  have hpmQ : g.block ≠ bd.entry ∨ ∀ (j : Nat) (e : VTy), envFieldB tys bd j ≠ some (.vec e) := by
    rcases hmv.2.2.2.1 with ⟨e, -⟩ | ⟨blk2, hb2, hs2, -⟩
    · rw [e]; exact hpm'
    · exact .inl fun he => hfrag.entry _ _ hb2 (he ▸ hs2)
  refine ⟨Q, t, xr, ?_, hpar.1, preMoveS_top hxs (hgb ▸ hb) hpmQ
    (noGuard_moved hatQ hmv hblk hst), hxr, hdn, hxsc, hct⟩
  have e : ({ S' with tasks := joinT s.tasks t } : State) = S' := by rw [← hS'T]
  exact e.symm

end Weft.Safety
