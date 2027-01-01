/-
Track M, stage M10 part 3 (step 3d.3): a `spawn` of a closure with no capture.

The run of a `Spawn` terminator moves the function local, makes the first frame of the
closure body (one new cell: the result), pushes the record of the new task, puts it in
a run queue and in the children of the scope, drops the handle, and goes to the next
block. The `goto` changes only the frames and the flow, so the state after the step is
`spawnState env P G sid pt`, where `P` is the state of the parent after the move, the
allocation and the `goto` (`run_spawn`).
-/
import Weft.Safety.Run

namespace Weft.Safety

open Weft.Sem Weft.IR

/-- The simulation of a parent task with stack `fs` and record `pt` (`simOf`): the
simulation of the nearest `sim` mark, else the simulation of the record. -/
def pSim (fs : List SFrame) (pt : Weft.Sem.Task) : Option Nat :=
  match simIn fs with
  | some si => some si
  | none => pt.sim

theorem run_simOf (s : State) (pt : Weft.Sem.Task) (hpt : s.tasks[s.cur]? = some pt) :
    StateT.run (ExceptT.run (simOf s.cur)) s = (.ok (pSim s.frames pt), s) := by
  unfold simOf pSim
  simp only [run_bind, run_framesOf, stackOf_cur]
  cases simIn s.frames <;> simp only [run_bind, run_get, run_pure, hpt, Option.bind_some]

/-- The record of the new task of a `spawn` from the scope `sid`, with the first frame
`fr`, on the workers of the parent record `pt`, in the simulation `so` of the parent. -/
def spawnRec (env : Env) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (hd : LinSt := .live) : Weft.Sem.Task :=
  { frames := [.code fr], worker := pt.worker, simWorker := pt.simWorker, scope := some sid,
    sim := so, shape := (env.prog.bodies[fr.body]?).bind (retShape env.tys), handle := hd }

/-- A scope record with one more child `t`. -/
def addChild (t : Nat) (sc : ScopeRec) : ScopeRec := { sc with children := sc.children ++ [t] }

/-- A new child of a scope keeps `ScopesGrow` (stage C2). -/
theorem scopesGrow_addChild {s s' : State} {sid t : Nat}
    (h : s'.scopes = s.scopes.modify sid (addChild t)) : ScopesGrow s s' := by
  intro x sc hx
  by_cases e : sid = x
  · subst e
    exact ⟨addChild t sc, by rw [h, Array.getElem?_modify, hx]; simp, rfl,
      fun c hc => List.mem_append_left _ hc⟩
  · exact ⟨sc, by rw [h, Array.getElem?_modify, hx]; simp [e], rfl, fun _ hc => hc⟩

/-- The state after a `spawn`: the new task (number `P.tasks.size`) is in a run queue, it
is a child of the scope `sid`, and the task handles `ds` are dropped: `[P.tasks.size]` for a
`spawn` with no handle local, `[]` for a `spawn` that stores the handle in a local. -/
def spawnState (env : Env) (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (ds : List Nat) (hd : LinSt := .live) : State :=
  let E := enqState { P with tasks := P.tasks.push (spawnRec env fr sid pt so hd) } P.tasks.size
    (spawnRec env fr sid pt so hd)
  { E with scopes := E.scopes.modify sid (addChild P.tasks.size), droppedTasks := ds ++ E.droppedTasks }

/-- The state after a `goto` of the top frame `f` to block `b` (`goto_post`). -/
def gotoSt (env : Env) (s : State) (f : Frame) (b : BlockId) : State :=
  if (decide (b ≤ f.block) && !f.chain && decide (s.quantumUsed ≥ env.quantum)) = true then
    { withTop s { f with block := b, stmt := 0 } with flow := .preempt }
  else withTop s { f with block := b, stmt := 0 }

theorem run_goto (env : Env) (s : State) (f : Frame) (b : BlockId) (ht : TopIs s f)
    (hr : NoRegion env f.body) :
    StateT.run (ExceptT.run (goto env b)) s = (.ok (), gotoSt env s f b) := by
  obtain ⟨fs, hfs⟩ := ht
  unfold goto enterBlock enterAt gotoSt
  simp only [run_bind, run_top s f ⟨fs, hfs⟩, find_region_none env f f.block hr,
    find_region_none env f b hr, run_pure, setTop, run_modify, run_get]
  rw [hfs]
  by_cases hc : (decide (b ≤ f.block) && !f.chain && decide (s.quantumUsed ≥ env.quantum)) = true
  · simp only [hc, ↓reduceIte, run_modify, withTop, hfs]
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, run_pure, withTop, hfs]

/-- A `spawn` commutes with a change of the frames and of the flow: the new task is not
the running task, so `enqueue` does not read them. -/
theorem spawnState_fr {env : Env} {hd : LinSt} (Q : State) (G : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (ds : List Nat) (fs : List SFrame) (fl : Flow) (hc : Q.cur < Q.tasks.size) :
    spawnState env { Q with frames := fs, flow := fl } G sid pt so ds hd =
      { spawnState env Q G sid pt so ds hd with frames := fs, flow := fl } := by
  have hne : Q.tasks.size ≠ Q.cur := Nat.ne_of_gt hc
  obtain ⟨e1, e2, e3⟩ := enq_congrS (s := { Q with tasks := Q.tasks.push (spawnRec env G sid pt so hd) })
    (s' := { ({ Q with frames := fs, flow := fl } : State) with
      tasks := Q.tasks.push (spawnRec env G sid pt so hd) })
    (j := Q.tasks.size) (spawnRec env G sid pt so hd) (by simp [StackOf, hne]) rfl rfl
  unfold spawnState enqState
  rw [e1, e2, e3]

/-- `goto` commutes with the changes of a `spawn`: they do not read or write the frames
or the flow. -/
theorem gotoSt_spawn (env : Env) {hd : LinSt} (Q : State) (f : Frame) (b : BlockId) (G : Frame) (sid : Nat)
    (pt : Weft.Sem.Task) (so : Option Nat) (ds : List Nat) (hc : Q.cur < Q.tasks.size) :
    gotoSt env (spawnState env Q G sid pt so ds hd) f b = spawnState env (gotoSt env Q f b) G sid pt so ds hd := by
  have hfr : (spawnState env Q G sid pt so ds hd).frames = Q.frames := rfl
  have hw : withTop (spawnState env Q G sid pt so ds hd) { f with block := b, stmt := 0 } =
      spawnState env (withTop Q { f with block := b, stmt := 0 }) G sid pt so ds hd := by
    unfold withTop; rw [hfr]
    split
    · exact (spawnState_fr Q G sid pt so ds _ Q.flow hc).symm
    · rfl
  unfold gotoSt
  have hq : (spawnState env Q G sid pt so ds hd).quantumUsed = Q.quantumUsed := rfl
  rw [hq]
  split
  · rw [hw]
    have hc' : (withTop Q { f with block := b, stmt := 0 }).cur < (withTop Q { f with block := b, stmt := 0 }).tasks.size := by
      unfold withTop; split <;> exact hc
    have := (spawnState_fr (env := env) (hd := hd) (withTop Q { f with block := b, stmt := 0 }) G sid pt so ds
      (withTop Q { f with block := b, stmt := 0 }).frames .preempt hc').symm
    exact this
  · exact hw


/-! ## A virtual record of the new task (step 3f)

A task handle names the record of a child task (`ResT`). The proof of a `spawn` stores
the handle before the push of the record (`spawn_dest_comm`), so it reads the frame of
the parent in a virtual state with a record at the index of the new task (`pushT`): a
record with no frame, a child of the scope of the `spawn` (`vRec`). The facts that a
step of the parent gives to the scheduler (`CalmP`, `OthersStep`) do not read that
record (`calmP_of_pushT`, `othersStep_of_pushT`). -/

/-- The state `X` with one more task record `r` at the end. -/
def pushT (X : State) (r : Weft.Sem.Task) : State := { X with tasks := X.tasks.push r }

/-- The virtual record of the new task of a `spawn` from scope `sid`: no frame. -/
def vRec (sid : Nat) (sh : Option VTy) : Weft.Sem.Task := { frames := [], scope := some sid, shape := sh }

theorem taskFrames_pushT (X : State) (r : Weft.Sem.Task) (hr : r.frames = []) :
    taskFrames (pushT X r) = taskFrames X := by
  unfold taskFrames otherTaskFrames
  have hh : heldFrames (pushT X r) = heldFrames X := rfl
  have ht : templFrames (pushT X r) = templFrames X := rfl
  rw [hh, ht]
  congr 2
  unfold stackFrames pushT
  simp only [Array.size_push, List.range_succ, List.flatMap_append]
  have e : ((List.range X.tasks.size).flatMap fun i =>
      if i = X.cur then [] else flatU ((((X.tasks.push r)[i]?).map (·.frames)).getD [])) =
      (List.range X.tasks.size).flatMap fun i =>
        if i = X.cur then [] else flatU (((X.tasks[i]?).map (·.frames)).getD []) := by
    simp only [List.flatMap_def]
    congr 1
    refine List.map_congr_left fun i hi => ?_
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (List.mem_range.mp hi))]
  rw [e]
  simp [hr]

theorem isCell_pushT {X : State} {r : Weft.Sem.Task} (hr : r.frames = []) (a : Addr) :
    IsCell (pushT X r) a ↔ IsCell X a := by
  unfold IsCell parkFrames
  rw [taskFrames_pushT X r hr]; rfl

theorem others_pushT {X : State} {r : Weft.Sem.Task} (hr : r.frames = []) :
    Others (pushT X r) ↔ Others X := by
  unfold Others; rw [taskFrames_pushT X r hr]; rfl

theorem contsSame_pushT (X : State) {r : Weft.Sem.Task} (hr : r.frames = []) :
    ContsSame X (pushT X r) :=
  contsSame_of_eq rfl (taskFrames_pushT X r hr)

theorem tasksKeep_pushT (X : State) (r : Weft.Sem.Task) : TasksOld X (pushT X r) :=
  fun t x h => ⟨x, by simp only [pushT]; rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (lt_of_getElem? h))]; exact h, rfl, rfl⟩

theorem scopesKeep_pushT (X : State) (r : Weft.Sem.Task) : ScopesKeep X (pushT X r) :=
  ⟨Nat.le_refl _, rfl, fun _ sc h => ⟨sc, h, rfl, rfl⟩, tasksKeep_pushT X r⟩

theorem rootOf_pushT {X : State} (r : Weft.Sem.Task) (hc : X.cur < X.tasks.size) :
    RootOf (pushT X r) = RootOf X := by
  unfold RootOf pushT; simp only; rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt hc)]

theorem forkHeld_pushT {X : State} (r : Weft.Sem.Task) {b : Addr} (h : ForkHeld X b) :
    ForkHeld (pushT X r) b :=
  h.of_tasks rfl fun j x _ hx => ⟨x, by
    show (X.tasks.push r)[j]? = some x
    rw [Array.getElem?_push, ite_eq_right (Nat.ne_of_lt (lt_of_getElem? hx))]; exact hx, rfl⟩

theorem forkHeld_of_pushT {X : State} {r : Weft.Sem.Task} (hr : r.frames = []) {b : Addr}
    (h : ForkHeld (pushT X r) b) : ForkHeld X b := by
  obtain ⟨j, sid, x, hj, hx, hf, hsc, w, hw, l, hl⟩ := h
  change (X.tasks.push r)[j]? = some x at hx
  rw [Array.getElem?_push] at hx
  by_cases e : j = X.tasks.size
  · simp only [e, ↓reduceIte, Option.some.injEq] at hx; subst hx
    rw [hr] at hw; simp [flatU] at hw
  · simp only [e, ↓reduceIte] at hx
    exact ⟨j, sid, x, hj, hx, hf, hsc, w, hw, l, hl⟩

theorem FrameInv.pushT {tys : Tys} {bd : Body} {X : State} {f : Frame} {c i : Cells}
    (h : FrameInv tys bd X f c i) {r : Weft.Sem.Task} (hr : r.frames = []) :
    FrameInv tys bd (pushT X r) f c i :=
  inv_keep h h.top (fun _ _ _ => ⟨keeps_of_eq rfl, rfl⟩) h.ksz rfl (fun _ _ _ _ _ => keeps_of_eq rfl)
    (own_eq h.own rfl rfl rfl rfl (linsUp_of_eq rfl) (contsSame_pushT X hr))
    (fun _ hc => ⟨keeps_of_eq rfl, hc⟩) (fun _ _ _ => linKeepAt_of_eq rfl)
    (Nat.le_refl _) (scopesKeep_pushT X r)
    (hot := fun _ => othersHold_of_heap (fun _ hb => forkHeld_pushT r hb) (fun _ _ => rfl))

theorem StackInv0.pushT {env : Env} {tys : Tys} {B : BodyId → Prop}
    {ann : BodyId → CellAnn × CellAnn} {X : State} (h : StackInv0 env tys B ann X)
    {r : Weft.Sem.Task} (hr : r.frames = []) (hc : X.cur < X.tasks.size) :
    StackInv0 env tys B ann (pushT X r) :=
  stackInv0_congr h rfl rfl rfl rfl rfl (contsSame_pushT X hr) (Nat.le_refl _)
    (scopesKeep_pushT X r) (.inl (rootOf_pushT r hc)) (hfh := fun _ hb => forkHeld_pushT r hb)


theorem parkFrames_pushT (X : State) {r : Weft.Sem.Task} (hr : r.frames = []) :
    parkFrames (pushT X r) = parkFrames X := by
  unfold parkFrames; rw [taskFrames_pushT X r hr]; rfl

theorem schedView_pushT {s s' : State} (h : schedView s' = schedView s) (r : Weft.Sem.Task) :
    schedView (pushT s' r) = schedView (pushT s r) := by
  simp only [schedView, Prod.mk.injEq] at h ⊢
  obtain ⟨h1, h2⟩ := h
  exact ⟨by simp only [pushT, h1], h2⟩

theorem contsSame_pushT2 {s s' : State} (h : ContsSame s s') {r : Weft.Sem.Task}
    (hr : r.frames = []) : ContsSame (pushT s r) (pushT s' r) :=
  ⟨h.1, h.2.1, by rw [taskFrames_pushT _ _ hr, taskFrames_pushT _ _ hr]; exact h.2.2⟩

theorem foot_pushT {f : Frame} {O : Addr → Prop} {s s' : State} (h : Foot f O s s')
    {r : Weft.Sem.Task} (hr : r.frames = []) : Foot f O (pushT s r) (pushT s' r) := by
  obtain ⟨h1, h2, h3, ⟨c1, c2, c3, c4⟩, h5⟩ := h
  refine ⟨h1, h2, h3, ⟨schedView_pushT c1 r, c2, contsSame_pushT2 c3 hr, c4⟩, ?_⟩
  intro n oa hn
  rcases h5 n oa hn with e | e
  · exact .inl e
  · refine .inr fun w hw => e w ?_
    have : (pushT s r).frames.tail ++ parkFrames (pushT s r) = s.frames.tail ++ parkFrames s := by
      rw [parkFrames_pushT s hr]; rfl
    rw [this] at hw; exact hw

theorem gotoSt_pushT (env : Env) (Q : State) (f : Frame) (b : BlockId) (r : Weft.Sem.Task) :
    gotoSt env (pushT Q r) f b = pushT (gotoSt env Q f b) r := by
  unfold gotoSt pushT withTop
  split <;> split <;> simp_all

theorem calmP_of_pushT {s s' : State} {r : Weft.Sem.Task} (hr : r.frames = [])
    (h : CalmP (pushT s r) (pushT s' r)) (ht : s'.tasks = s.tasks) : CalmP s s' := by
  obtain ⟨c1, c2, c3, c4⟩ := h
  refine ⟨?_, c2, ⟨c3.1, c3.2.1, ?_⟩, c4⟩
  · simp only [schedView, pushT, Prod.mk.injEq] at c1 ⊢
    exact ⟨ht, c1.2⟩
  · have := c3.2.2
    rw [taskFrames_pushT _ _ hr, taskFrames_pushT _ _ hr] at this; exact this

theorem othersStep_of_pushT {s s' : State} {r : Weft.Sem.Task} (hr : r.frames = [])
    (h : OthersStep (pushT s r) (pushT s' r)) (ht : s'.tasks = s.tasks) : OthersStep s s' := by
  obtain ⟨h1, h2, ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩, h6⟩ := h
  exact ⟨fun w hw hw' => h1 w (by rw [taskFrames_pushT _ _ hr]; exact hw)
    (by rw [taskFrames_pushT _ _ hr]; exact hw'), h2,
    ⟨b1, b2, b3, b4, ⟨b5.1, b5.2.1, b5.2.2.1, (TasksKeep.of_eq ht).old⟩, b6,
      ⟨by simpa [pushT, templRs] using b7.1, b7.2⟩, b8⟩,
    h6⟩

/-- The first frame of the body of a closure with the capture cells `caps`, from state `s`
(as `mainState`: no argument, one new cell for the result). -/
def spawnFrame (b : BodyId) (cb : Body) (h : HEnv) (s : State) (caps : Array Addr := #[]) : Frame :=
  entryFrame b cb h (argCells cb [] s) caps

/-- The first frame of a new task depends only on the size of the heap. -/
theorem spawnFrame_size (b : BodyId) (cb : Body) (h : HEnv) {s s' : State} (caps : Array Addr)
    (e : s.heap.size = s'.heap.size) : spawnFrame b cb h s caps = spawnFrame b cb h s' caps := by
  simp [spawnFrame, entryFrame, argCells, e]

/-- The run of `valueFrame` for a closure that owns no cell: the first frame of its body
with the capture cells of the closure, and the cell of the result. -/
theorem run_valueFrame_clo (env : Env) (c : ClosureId) (cs : List Addr) (d : ClosureDecl) (h : HEnv)
    (cb : Body) (s : State) (hd : env.prog.closures[c]? = some d) (he : EntryOk env d.body cb)
    (hlen : (parsOf cb).length = 0) :
    StateT.run (ExceptT.run (valueFrame env (.closure c cs [] h) [])) s =
      (.ok (spawnFrame d.body cb h s cs.toArray), allocState (argCells cb [] s).2 .moved) := by
  unfold valueFrame enterAt
  have hdv : StateT.run (ExceptT.run (derefVal (.closure c cs [] h))) s =
      (.ok (.closure c cs [] h), s) := rfl
  simp only [run_bind, hdv, hd]
  rw [run_forIn_caps cs #[] [] _ (fun a _ acc s => by simp; rfl) s]
  dsimp only
  have e1 : (#[] : Array Addr) ++ cs.toArray = cs.toArray := by simp
  rw [e1, run_mkFrame' env d.body cb [] h _ _ he hlen]
  dsimp only
  rw [find_region_none env (entryFrame d.body cb h _ _) _ he.reg]
  simp only [run_pure]
  rfl

theorem argCells_nil (cb : Body) (s : State) :
    argCells cb [] s = (Array.replicate cb.locals.size none, s) := by
  simp [argCells]

/-- The state after `dropVal v` of a flat value or a task handle `v` (M10 part 3). -/
def dropTask (s : State) (v : Val) : State :=
  match v with
  | .task t => { s with droppedTasks := t :: s.droppedTasks }
  | _ => s

theorem storeCell_alloc (X : State) (a : Addr) (x v : Val) (ha : a < X.heap.size) :
    storeCell (allocState X v) a x = allocState (storeCell X a x) v := by
  simp only [storeCell, allocState, Array.set!_eq_setIfInBounds]
  congr 1
  apply Array.ext_getElem?
  intro j
  simp only [Array.getElem?_setIfInBounds, Array.getElem?_push, Array.size_push]
  by_cases hj : j = X.heap.size
  · subst hj
    have hne : a ≠ X.heap.size := Nat.ne_of_lt ha
    simp [hne]
  · simp only [hj, ↓reduceIte]
    by_cases e : a = j
    · subst e; simp [ha, Nat.lt_succ_of_lt ha]; exact fun h => absurd h hj
    · simp [e]; exact fun h => absurd h hj

/-- The drop of the old value and the store of the handle commute with the changes of a
`spawn`: they write only the heap at an old address and the dropped handles. -/
theorem spawn_dest_comm {env : Env} (Q0 : State) (G : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (a : Addr) (old x : Val) (ha : a < Q0.heap.size) :
    storeCell (dropTask (spawnState env (allocState Q0 .moved) G sid pt so []) old) a x =
      spawnState env (allocState (storeCell (dropTask Q0 old) a x) .moved) G sid pt so [] := by
  have hd : (dropTask Q0 old).heap.size = Q0.heap.size := by unfold dropTask; split <;> rfl
  rw [← storeCell_alloc _ _ _ _ (by rw [hd]; exact ha)]
  unfold dropTask
  split <;> rfl
/-- The run of `spawnTask` for a closure that owns no cell: the new task is number
`Q0.tasks.size`, in the simulation of the parent. -/
theorem run_spawnTask (env : Env) (Q0 : State) (sid : Nat) (c : ClosureId) (cs : List Addr) (h : HEnv)
    (d : ClosureDecl) (cb : Body) (pt : Weft.Sem.Task)
    (hd : env.prog.closures[c]? = some d) (he : EntryOk env d.body cb)
    (hlen : (parsOf cb).length = 0) (hpt : Q0.tasks[Q0.cur]? = some pt)
    (hk : SimTo Q0.sims.size (pSim Q0.frames pt)) :
    StateT.run (ExceptT.run (spawnTask env sid (.closure c cs [] h))) Q0 =
      (.ok Q0.tasks.size, spawnState env (allocState Q0 .moved) (spawnFrame d.body cb h Q0 cs.toArray)
        sid pt (pSim Q0.frames pt) []) := by
  unfold spawnTask
  simp only [run_bind]
  rw [run_valueFrame_clo env c cs d h cb _ hd he hlen]
  simp only [argCells_nil]
  have hpt' : (allocState Q0 .moved).tasks[(allocState Q0 .moved).cur]? = some pt := hpt
  simp only [run_get]
  rw [run_simOf _ pt hpt']
  unfold taskOf
  simp only [run_get, run_bind, hpt', run_pure, run_modify]
  have hcq := lt_of_getElem? hpt'
  have hts : Q0.tasks.size = (allocState Q0 .moved).tasks.size := rfl
  have hps : pSim (allocState Q0 .moved).frames pt = pSim Q0.frames pt := rfl
  have hks : SimTo (allocState Q0 .moved).sims.size (pSim Q0.frames pt) := hk
  rw [hts, hps]
  generalize pSim Q0.frames pt = so at hks
  generalize allocState Q0 .moved = Q at hcq hks
  generalize spawnFrame d.body cb h Q0 cs.toArray = G
  have hR : ({ Q with tasks := Q.tasks.push (spawnRec env G sid pt so) } : State).tasks[Q.tasks.size]? =
      some (spawnRec env G sid pt so) := by simp
  have hRs : simIn (StackOf { Q with tasks := Q.tasks.push (spawnRec env G sid pt so) } Q.tasks.size) =
      none := by
    unfold StackOf
    simp only [show Q.tasks.size ≠ Q.cur from Nat.ne_of_gt hcq, ↓reduceIte, Array.getElem?_push_size,
      Option.map_some, Option.getD_some, spawnRec]
    exact simIn_code deepFuel _ (fun w hw => by
      rw [List.mem_singleton.mp hw]; exact .inl ⟨G, rfl⟩) fun w hw => by
      rw [List.mem_singleton.mp hw]; intro _ _ e; cases e
  have e := run_enqueueS { Q with tasks := Q.tasks.push (spawnRec env G sid pt so) } Q.tasks.size
    (spawnRec env G sid pt so) hR fun si e => by
      unfold enqKey at e; rw [hRs] at e; exact hks si e
  unfold spawnRec at e
  rw [e]
  rfl

/-- The run of a `spawn` terminator of the first cut, up to the `goto`: the state is the
spawn state of the state after the move and the allocation. -/
theorem run_spawn (env : Env) (bd : Body) (s : State) (f : Frame) (site : SpawnId)
    (y x : LocalId) (n : BlockId) (ay ax : Addr) (sid : Nat) (c : ClosureId) (cs : List Addr) (h : HEnv)
    (d : ClosureDecl) (cb : Body) (pt : Weft.Sem.Task)
    (ht : TopIs s f) (hpy : PlainLocal f y ay) (hpx : PlainLocal f x ax)
    (hy : s.heap[ay]? = some (some (.scope sid)))
    (hx : s.heap[ax]? = some (some (.closure c cs [] h)))
    (hd : env.prog.closures[c]? = some d) (he : EntryOk env d.body cb)
    (hlen : (parsOf cb).length = 0) (hpt : s.tasks[s.cur]? = some pt)
    (hk : SimTo s.sims.size (pSim s.frames pt)) :
    StateT.run (ExceptT.run (execTerm env bd
      (.Spawn site (.Copy ⟨y, #[]⟩) (.Move ⟨x, #[]⟩) none n))) s =
    StateT.run (ExceptT.run (goto env n))
      (spawnState env (allocState (storeCell s ax .moved) .moved)
        (spawnFrame d.body cb h (storeCell s ax .moved) cs.toArray) sid pt (pSim s.frames pt)
        [(allocState (storeCell s ax .moved) .moved).tasks.size]) := by
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ, run_evalPlace_local s f y ay 99999 ht hpy,
    run_load s ay _ hy, run_derefVal_scope]
  rw [run_readOperand_move s f x ax _ ht hpx hx]
  dsimp only
  rw [run_spawnTask env (storeCell s ax .moved) sid c cs h d cb pt hd he hlen hpt hk]
  simp only [dropVal, deepFuel_succ]
  unfold dropVal.go
  simp only [run_modify]
  rfl

theorem dropTask_heap (s : State) (v : Val) : (dropTask s v).heap = s.heap := by
  unfold dropTask; split <;> rfl

theorem dropTask_tasks (s : State) (v : Val) : (dropTask s v).tasks = s.tasks := by
  unfold dropTask; split <;> rfl

theorem run_dropVal_ft (v : Val) (s : State) (h : Flat v ∨ ∃ t, v = .task t) :
    StateT.run (ExceptT.run (dropVal v)) s = (.ok (), dropTask s v) := by
  rcases h with h | ⟨t, rfl⟩
  · rw [run_dropVal_flat v s h]
    unfold dropTask
    split
    · simp [Flat, Data] at h
    · rfl
  · rw [run_dropVal_task]; rfl

/-- The run of a `spawn` terminator that stores the task handle in the whole local `l`, up
to the `goto`: as `run_spawn`, with the drop of the old value of `l` and the store of
the handle before the allocation (`spawn_dest_comm`). -/
theorem run_spawn_dest (env : Env) (bd : Body) (s : State) (f : Frame) (site : SpawnId)
    (y x l : LocalId) (n : BlockId) (ay ax al : Addr) (sid : Nat) (c : ClosureId) (cs : List Addr) (h : HEnv)
    (d : ClosureDecl) (cb : Body) (pt : Weft.Sem.Task) (old : Val)
    (ht : TopIs s f) (hpy : PlainLocal f y ay) (hpx : PlainLocal f x ax) (hpl : PlainLocal f l al)
    (hy : s.heap[ay]? = some (some (.scope sid)))
    (hx : s.heap[ax]? = some (some (.closure c cs [] h)))
    (hold : s.heap[al]? = some (some old)) (hne : al ≠ ax)
    (hof : Flat old ∨ ∃ t, old = .task t)
    (hd : env.prog.closures[c]? = some d) (he : EntryOk env d.body cb)
    (hlen : (parsOf cb).length = 0) (hpt : s.tasks[s.cur]? = some pt)
    (hk : SimTo s.sims.size (pSim s.frames pt)) :
    StateT.run (ExceptT.run (execTerm env bd
      (.Spawn site (.Copy ⟨y, #[]⟩) (.Move ⟨x, #[]⟩) (some ⟨l, #[]⟩) n))) s =
    StateT.run (ExceptT.run (goto env n))
      (spawnState env (allocState (storeCell (dropTask (storeCell s ax .moved) old) al
        (.task s.tasks.size)) .moved) (spawnFrame d.body cb h (storeCell s ax .moved) cs.toArray) sid pt
        (pSim s.frames pt) []) := by
  have hal : al < s.heap.size := lt_of_getElem? hold
  unfold execTerm
  simp only [run_bind, evalPlace, deepFuel_succ, run_evalPlace_local s f y ay 99999 ht hpy,
    run_load s ay _ hy, run_derefVal_scope]
  rw [run_readOperand_move s f x ax _ ht hpx hx]
  dsimp only
  rw [run_spawnTask env (storeCell s ax .moved) sid c cs h d cb pt hd he hlen hpt hk]
  dsimp only
  generalize hS1e : spawnState env (allocState (storeCell s ax .moved) .moved)
    (spawnFrame d.body cb h (storeCell s ax .moved) cs.toArray) sid pt
    (pSim (storeCell s ax .moved).frames pt) []
    = S1
  have htS : TopIs S1 f := by
    obtain ⟨fs, hfs⟩ := ht
    exact ⟨fs, by rw [← hS1e]; simp [spawnState, enqState, allocState, storeCell, hfs]⟩
  have hS : S1.heap[al]? = some (some old) := by
    rw [← hS1e]
    simp only [spawnState, enqState, allocState, storeCell, Array.set!_eq_setIfInBounds]
    rw [Array.getElem?_push]
    simp [Nat.ne_of_lt (by simpa using hal), Ne.symm hne, hold]
  have hS' : (dropTask S1 old).heap[al]? = some (some old) := by rw [dropTask_heap]; exact hS
  simp only [run_evalPlace_local S1 f l al 99999 htS hpl, run_load S1 al old hS,
    run_dropVal_ft old S1 hof, run_store_cell _ al old _ hS']
  subst hS1e
  rw [spawn_dest_comm _ _ _ _ _ _ _ _ (by simpa [storeCell] using hal)]
  rfl

/-! ## The store of the handle -/

/-! ## The new task -/

/-- The state before the `enqueue` of the new task. -/
def spawnPre (env : Env) (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (hd : LinSt := .live) : State :=
  { P with tasks := P.tasks.push (spawnRec env fr sid pt so hd) }

/-- The record of the new task in the state after the `spawn`: on the worker of
`enqueue`. -/
def spawnRecW (env : Env) (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (hd : LinSt := .live) : Weft.Sem.Task :=
  enqRec (spawnPre env P fr sid pt so hd) P.tasks.size (spawnRec env fr sid pt so hd) (spawnRec env fr sid pt so hd)

/-- The key of the `enqueue` of the new task is the simulation of the parent. -/
theorem spawn_key {env : Env} {hd : LinSt} (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (hc : P.cur < P.tasks.size) :
    enqKey (spawnPre env P fr sid pt so hd) P.tasks.size (spawnRec env fr sid pt so hd) = so := by
  have hs : simIn (StackOf (spawnPre env P fr sid pt so hd) P.tasks.size) = none := by
    unfold StackOf spawnPre
    simp only [show P.tasks.size ≠ P.cur from Nat.ne_of_gt hc, ↓reduceIte, Array.getElem?_push_size,
      Option.map_some, Option.getD_some, spawnRec]
    exact simIn_code deepFuel _ (fun w hw => by
      rw [List.mem_singleton.mp hw]; exact .inl ⟨fr, rfl⟩) fun w hw => by
      rw [List.mem_singleton.mp hw]; intro _ _ e; cases e
  unfold enqKey; rw [hs]; rfl

theorem spawnState_tasks {env : Env} {hd : LinSt} (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (ds : List Nat) (j : Nat) :
    (spawnState env P fr sid pt so ds hd).tasks[j]? =
      if j = P.tasks.size then some (spawnRecW env P fr sid pt so hd) else P.tasks[j]? := by
  show ((P.tasks.push (spawnRec env fr sid pt so hd)).modify P.tasks.size _)[j]? = _
  rw [Array.getElem?_modify]
  by_cases e : j = P.tasks.size
  · subst e; simp [spawnRecW, spawnPre]
  · simp only [Ne.symm e, ↓reduceIte, e]
    rw [Array.getElem?_push]
    simp [e]

theorem spawnState_size {env : Env} {hd : LinSt} (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (ds : List Nat) : (spawnState env P fr sid pt so ds hd).tasks.size = P.tasks.size + 1 := by
  simp [spawnState, enqState]

/-- The parts of the state that a `spawn` does not change, and its scopes. -/
theorem spawnState_eqs {env : Env} {hd : LinSt} (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (ds : List Nat) :
    let S := spawnState env P fr sid pt so ds hd
    S.heap = P.heap ∧ S.kept = P.kept ∧ S.capture = P.capture ∧ S.frames = P.frames ∧
      S.conts = P.conts ∧ S.lins = P.lins ∧ S.nextId = P.nextId ∧ S.cur = P.cur ∧
      S.timers = P.timers ∧ S.sims.size = P.sims.size ∧ S.expired = P.expired ∧ S.flow = P.flow ∧
      S.queues.size = P.queues.size ∧ S.scopes = P.scopes.modify sid (addChild P.tasks.size) := by
  have h1 := enqSims_size (spawnPre env P fr sid pt so hd) P.tasks.size (spawnRec env fr sid pt so hd)
  have h2 := enqS_qsize0 (spawnPre env P fr sid pt so hd) P.tasks.size (spawnRec env fr sid pt so hd)
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, h1, rfl, rfl, h2, rfl⟩

/-- The stacks after a `spawn`: the new task has its first frame, and each other task
has its stack. -/
theorem stackOf_spawn {env : Env} {hd : LinSt} (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (ds : List Nat) (hc : P.cur < P.tasks.size) (j : Nat) :
    StackOf (spawnState env P fr sid pt so ds hd) j =
      if j = P.tasks.size then [.code fr] else StackOf P j := by
  have hcur : (spawnState env P fr sid pt so ds hd).cur = P.cur := rfl
  have hfr : (spawnState env P fr sid pt so ds hd).frames = P.frames := rfl
  unfold StackOf
  rw [hcur, hfr, spawnState_tasks]
  by_cases e : j = P.tasks.size
  · subst e; simp [Nat.ne_of_gt hc, spawnRecW, spawnRec]
  · simp [e]

/-- The stack of the new task in its view is its first frame. -/
theorem spawn_view_frames {env : Env} {hd : LinSt} (P : State) (fr : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat)
    (ds : List Nat) (hc : P.cur < P.tasks.size) :
    (swState (spawnState env P fr sid pt so ds hd) P.tasks.size).frames = [.code fr] := by
  rw [swState_frames _ (show P.tasks.size ≠ (spawnState env P fr sid pt so ds hd).cur from Nat.ne_of_gt hc),
    spawnState_tasks]
  simp [spawnRecW, spawnRec]

/-- State `V` with no frame and the heap of `Q0`. -/
def heapOf (V Q0 : State) : State :=
  { V with frames := [], heap := Q0.heap, strong := Q0.strong, kept := Q0.kept, capture := Q0.capture }

/-- The new task of a `spawn` has the stack invariant in its view, and the state after
the `spawn` has the ownership invariant. `Q0` is the state after the move of the
function local (before the allocation), and `P` is the state of the parent after its
step: each cell of a frame of `P` is a cell of `Q0` (stage FK: the stack of `P` can have
any shape), and the heap has the cell of the result of the new frame. The view of the new
task is `mainState` of the view with no frame and the heap of `Q0` (`start_inv`). -/
theorem spawn_childG (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) {hd : LinSt} (Q0 P : State)
    (cb_id : BodyId) (cb : Body) (h : HEnv) (sid : Nat)
    (pt : Weft.Sem.Task) (so : Option Nat) (ds : List Nat)
    (hPQ : ∀ w ∈ flatU P.frames, ∀ (l : LocalId) (a : Addr), w.cellOf l = some a → IsCell Q0 a)
    (hown : OwnInv Q0) (hks : Q0.kept.size ≤ Q0.heap.size)
    (hPh : P.heap = Q0.heap.push (some .moved))
    (hPk : P.kept = Q0.kept.push false) (hPc : P.capture = Q0.capture.push false)
    (hPt : P.tasks = Q0.tasks) (hPcur : P.cur = Q0.cur) (hPconts : P.conts = Q0.conts)
    (hPl : P.lins = Q0.lins) (hcur : Q0.cur < Q0.tasks.size)
    (hB : B cb_id) (he : EntryOk env cb_id cb) (hlen : parsOf cb = [])
    (caps : Array Addr) (hcsz : caps.size = envSizeB tys cb)
    (hcap : ∀ (j : Nat) (hj : j < caps.size), Q0.capture.getD caps[j] false = true ∧
      ∃ e, envFieldB tys cb j = some (.val (.cap e)) ∧ ∃ v, Q0.heap[caps[j]]? = some (some v) ∧
        ValOk (.cap e) v)
    (htys : env.tys = tys) (hid : ∀ p ∈ h, p.2 < P.nextId)
    (hra : RetAll env tys B cb ∧ Inner env tys B cb_id) :
    StackInv0 env tys B ann (swState (spawnState env P (spawnFrame cb_id cb h Q0 caps) sid pt so ds hd) P.tasks.size) ∧
    PreMoveS env tys (swState (spawnState env P (spawnFrame cb_id cb h Q0 caps) sid pt so ds hd) P.tasks.size) ∧
    OwnInv (spawnState env P (spawnFrame cb_id cb h Q0 caps) sid pt so ds hd) := by
  let G := spawnFrame cb_id cb h Q0 caps
  let S' := spawnState env P G sid pt so ds hd
  let t := P.tasks.size
  let V := swState S' t
  have hPc' : P.cur < P.tasks.size := by rw [hPt, hPcur]; exact hcur
  have htc : t ≠ S'.cur := Nat.ne_of_gt hPc'
  have hVfr : V.frames = [.code G] := spawn_view_frames P G sid pt so ds hPc'
  let S0 : State := heapOf V Q0
  let M := mainState cb_id cb h S0 caps
  -- The tasks of the view.
  have hVt : ∀ j, V.tasks[j]? = if P.cur = j then (S'.tasks[j]?).map (fun x => { x with frames := P.frames })
      else S'.tasks[j]? := fun j => swTasks_get S' j
  -- The cells of `S0` are cells of `Q0`.
  have hc0 : ∀ a, IsCell S0 a → IsCell Q0 a := by
    rintro a (⟨w, hw, -⟩ | ⟨w, hw, l, hl⟩)
    · cases hw
    rcases List.mem_append.mp hw with hw | hw
    · exact isCell_of_cont_held (mem_cont_held_of (show S0.conts = Q0.conts from hPconts) (.inl hw)) hl
    rcases mem_taskFrames.mp hw with ⟨j, hj, x, hx, hwx⟩ | hwt | hwt
    rotate_left
    · refine .inr ⟨w, List.mem_append_right _ (mem_taskFrames.mpr (.inr (.inl ?_))), l, hl⟩
      rw [← templFrames_of_conts (show S0.conts = Q0.conts from hPconts)]; exact hwt
    · exact isCell_of_cont_held (mem_cont_held_of (show S0.conts = Q0.conts from hPconts) (.inr hwt)) hl
    rw [show S0.tasks = V.tasks from rfl, hVt] at hx
    by_cases ej : P.cur = j
    · subst ej
      rw [spawnState_tasks] at hx
      simp only [Nat.ne_of_lt hPc', ↓reduceIte] at hx
      obtain ⟨x0, -, rfl⟩ := Option.map_eq_some_iff.mp hx
      exact hPQ w hwx l a hl
    · simp only [ej, ↓reduceIte] at hx
      rw [spawnState_tasks] at hx
      have hjt : j ≠ P.tasks.size := hj
      simp only [hjt, ↓reduceIte] at hx
      rw [hPt] at hx
      exact .inr ⟨w, List.mem_append_right _ (mem_taskFrames.mpr (.inl ⟨j, by rw [← hPcur]; exact Ne.symm ej,
        x, hx, hwx⟩)), l, hl⟩
  have hown0 : OwnInv S0 :=
    own_cells hown rfl rfl rfl (fun a ha => .inl (hc0 a ha))
      (by show LinsUp Q0 P; apply linsUp_of_eq; rw [hPl])
      (Nat.le_of_eq (by rw [← hPconts]; rfl))
  have hlen0 : (parsOf cb).length = 0 := by rw [hlen]; rfl
  have hM := start_inv env tys cb_id cb h S0 he hks hlen0 hown0 caps
  have hGe : entryFrame cb_id cb h (argCells cb [] S0) caps = G := by
    show _ = spawnFrame cb_id cb h Q0 caps
    simp only [spawnFrame, argCells_nil]
    rfl
  rw [hGe] at hM
  have hMfr : M.frames = [.code G] := by
    show SFrame.code (entryFrame cb_id cb h (argCells cb [] S0) caps) :: _ = _
    rw [hGe]; simp only [argCells_nil]; rfl
  -- The frame invariant in the view of the new task.
  have hinv : FrameInv tys cb V G (entryC cb) (entryI cb) := by
    refine inv_move hM ⟨[], hVfr⟩ rfl rfl rfl ?_ ?_ ?_ (by rw [hVfr, hMfr]) ?_ ?_ rfl ?_
      (hfh := fun _ _ hb => hb.congr (by simp [mainState, argCells_nil, allocState, S0, heapOf])
        (by simp [mainState, argCells_nil, allocState, S0, heapOf])
        (.of_eq (by simp [mainState, argCells_nil, allocState, S0, heapOf])))
    · show P.heap = (allocState (argCells cb [] S0).2 .moved).heap
      rw [argCells_nil, hPh]; rfl
    · show P.kept = (allocState (argCells cb [] S0).2 .moved).kept
      rw [argCells_nil, hPk]; rfl
    · show P.capture = (allocState (argCells cb [] S0).2 .moved).capture
      rw [argCells_nil, hPc]; rfl
    · show V.lins = (allocState (argCells cb [] S0).2 .moved).lins
      rw [argCells_nil]; rfl
    · refine contsSame_of_eq ?_ ?_ ?_
      · show V.conts = (allocState (argCells cb [] S0).2 .moved).conts
        rw [argCells_nil]; rfl
      · show taskFrames V = taskFrames (allocState (argCells cb [] S0).2 .moved)
        rw [argCells_nil]; rfl
      · show V.cur = (allocState (argCells cb [] S0).2 .moved).cur
        rw [argCells_nil]; rfl
    · refine ScopesKeep.of_eqT ?_ ?_ (.of_eq ?_)
      · show V.scopes = (allocState (argCells cb [] S0).2 .moved).scopes
        rw [argCells_nil]; rfl
      · show V.cur = (allocState (argCells cb [] S0).2 .moved).cur
        rw [argCells_nil]; rfl
      · show V.tasks = (allocState (argCells cb [] S0).2 .moved).tasks
        rw [argCells_nil]; rfl
  have hSc : S'.cur < S'.tasks.size := by rw [spawnState_size]; exact Nat.lt_succ_of_lt hPc'
  -- The record of the new task has the shape of the result of its body (stage SR).
  have hshT : ShapeT (swState S' t) (swState S' t).cur (kindOf tys cb cb.ret) := by
    obtain ⟨k, hk⟩ := hra.1
    refine ⟨spawnRecW env P G sid pt so hd, ?_, ?_⟩
    · show (swTasks S')[t]? = _
      rw [swTasks_get, spawnState_tasks]
      simp only [Ne.symm htc, ↓reduceIte, t]
    · have hGb : G.body = cb_id := by simp [G, spawnFrame, entryFrame]
      simp only [spawnRecW, enqRec_shape, spawnRec, hGb, he.body, Option.bind_some, htys,
        retShape_of_kindOf hk, hk]
  -- The views of the new frame: the capture cells of the closure (stage SK). Each holds a
  -- capability, and no frame has it as a cell.
  have hVh : V.heap = Q0.heap.push (some .moved) := hPh
  have hVc : V.capture = Q0.capture.push false := hPc
  have hcapV : ∀ (j : Nat) (hj : j < caps.size), V.capture.getD caps[j] false = true ∧
      ∃ e, envFieldB tys cb j = some (.val (.cap e)) ∧ ∃ v, V.heap[caps[j]]? = some (some v) ∧
        ValOk (.cap e) v ∧ caps[j] < Q0.heap.size := by
    intro j hj
    obtain ⟨hc, e, he', v, hv, hvk⟩ := hcap j hj
    have hlt : caps[j] < Q0.heap.size := lt_of_getElem? hv
    have hlc : caps[j] < Q0.capture.size := by
      rcases Nat.lt_or_ge caps[j] Q0.capture.size with hn | hn
      · exact hn
      · rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_none hn] at hc
        cases hc
    refine ⟨?_, e, he', v, ?_, hvk, hlt⟩
    · rw [hVc, Array.getD_eq_getD_getElem?, Array.getElem?_push_lt hlc]
      rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hlc] at hc; exact hc
    · rw [hVh, Array.getElem?_push_lt hlt]
      rw [Array.getElem?_eq_getElem hlt] at hv; exact hv
  have hGc : ∀ (x : LocalId) (a : Addr), G.cells[x]? = some (some a) → a = Q0.heap.size := by
    intro x a ha
    simp [G, spawnFrame, entryFrame, argCells_nil, Array.getElem?_setIfInBounds,
      Array.getElem?_replicate] at ha
    split at ha
    · split at ha
      · cases ha; rfl
      · cases ha
    · split at ha <;> cases ha
  have hViews : ViewsOk tys cb V G [] := by
    refine views_entry hcsz (fun j hj => ?_) (fun a ha => ?_) (fun j hj k b ps hek hrf hb => ?_)
    · obtain ⟨-, e, he', v, hv, hvk, -⟩ := hcapV j hj
      exact ⟨.val (.cap e), he', v, hv, hvk⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem ha
      have hj' : j < caps.size := by simpa using hj
      obtain ⟨hc, -, -, -, -, -, hlt⟩ := hcapV j hj'
      refine ⟨fun x hx => ?_, .inr (by simpa using hc)⟩
      have h1 := hGc x _ hx
      have h2 : caps.toList[j] = caps[j] := Array.getElem_toList ..
      rw [h2] at h1
      rw [h1] at hlt
      exact Nat.lt_irrefl _ hlt
    · obtain ⟨-, e, he', -⟩ := hcapV j hj
      rw [he'] at hek; cases hek; cases hrf
  refine ⟨⟨G, [], cb, hVfr, hB, he.body, ?_, rfl,
    ⟨(fun x hx => by rw [rootOf_sw, hVfr] at hx; simp [lastBody] at hx; exact hx.symm),
      .inr ⟨cb, he.body, hra.1, hra.2, hshT⟩⟩,
    by rw [hVfr]; exact List.pairwise_singleton _ _,
    hViews, (.inr fun l c hl j hj e he => by
        have := envViews_caps _ _ _ _ hl
        subst this
        obtain ⟨-, e', he', -⟩ := hcap j hj
        rw [he'] at he; cases he), hid, rfl, topKont_of_ne (fun _ _ h => by simp at h)
          fun bd' hb' => by
            have e : env.prog.bodies[G.body]? = some cb := he.body
            rw [e] at hb'; cases hb'; exact he.kont⟩,
    preMoveS_top hVfr he.body (.inr fun j e h => by
      obtain ⟨-, e', he', -⟩ := hcap j (hcsz ▸ envFieldB_lt h)
      rw [he'] at h; cases h),
    own_cells hinv.own rfl rfl rfl (fun a ha => .inl (((isCell_sw htc hSc).mpr ha.toF).of_noUnwind
      (by rw [hVfr]; intro w hw; simp at hw; subst hw; rfl))) (linsUp_of_eq rfl)⟩
  exact at_entry env tys cb _ _ V G he.body he.reg htys (frag_unique hP cb_id cb hB he.body).1 rfl rfl
    he.entry (fun t ht => hP.envFree cb_id cb hB he.body _ t (.inl ht))
    (fun t ht => hP.envFree cb_id cb hB he.body _ t (.inr ht)) he.noUp hinv

/-- `spawn_childG` for a parent with a code frame on top. -/
theorem spawn_child (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) {hd : LinSt} (Q0 P : State)
    (f f2 : Frame) (fs : List SFrame) (cb_id : BodyId) (cb : Body) (h : HEnv) (sid : Nat)
    (pt : Weft.Sem.Task) (so : Option Nat) (ds : List Nat)
    (hQ0 : Q0.frames = .code f :: fs) (hP0 : P.frames = .code f2 :: fs)
    (hfsU : ∀ w ∈ fs, isUnwind w = false)
    (hcells : f2.cells = f.cells) (hown : OwnInv Q0) (hks : Q0.kept.size ≤ Q0.heap.size)
    (hPh : P.heap = Q0.heap.push (some .moved))
    (hPk : P.kept = Q0.kept.push false) (hPc : P.capture = Q0.capture.push false)
    (hPt : P.tasks = Q0.tasks) (hPcur : P.cur = Q0.cur) (hPconts : P.conts = Q0.conts)
    (hPl : P.lins = Q0.lins) (hcur : Q0.cur < Q0.tasks.size)
    (hB : B cb_id) (he : EntryOk env cb_id cb) (hlen : parsOf cb = [])
    (caps : Array Addr) (hcsz : caps.size = envSizeB tys cb)
    (hcap : ∀ (j : Nat) (hj : j < caps.size), Q0.capture.getD caps[j] false = true ∧
      ∃ e, envFieldB tys cb j = some (.val (.cap e)) ∧ ∃ v, Q0.heap[caps[j]]? = some (some v) ∧
        ValOk (.cap e) v)
    (htys : env.tys = tys) (hid : ∀ p ∈ h, p.2 < P.nextId)
    (hra : RetAll env tys B cb ∧ Inner env tys B cb_id) :
    StackInv0 env tys B ann (swState (spawnState env P (spawnFrame cb_id cb h Q0 caps) sid pt so ds hd) P.tasks.size) ∧
    PreMoveS env tys (swState (spawnState env P (spawnFrame cb_id cb h Q0 caps) sid pt so ds hd) P.tasks.size) ∧
    OwnInv (spawnState env P (spawnFrame cb_id cb h Q0 caps) sid pt so ds hd) :=
  spawn_childG env tys B ann hP Q0 P cb_id cb h sid pt so ds (fun w hw l a hl => by
      rw [hP0, flatU_of_noUnwind (fun w hw => by
        rcases List.mem_cons.mp hw with rfl | hw
        · rfl
        · exact hfsU w hw)] at hw
      rcases List.mem_cons.mp hw with rfl | hw
      · refine .inl ⟨.code f, by rw [hQ0]; exact List.mem_cons_self .., l, ?_⟩
        rw [cellOf_code] at hl ⊢; rw [← hcells]; exact hl
      · exact .inl ⟨w, by rw [hQ0]; exact List.mem_cons_of_mem _ hw, l, hl⟩)
    hown hks hPh hPk hPc hPt hPcur hPconts hPl hcur hB he hlen caps hcsz hcap htys hid hra

/-! ## The step of the parent -/

/-- A `spawn` of the fragment (`callFrag`): a copy of a whole scope capability local with a
value, a move of a whole function local with a value, and no handle local or a whole task
handle local that is not one of them and not an environment local. -/
theorem callFrag_spawn {tys : Tys} {bd : Body} {i : Cells} {site : SpawnId} {sc task : Operand}
    {dest : Option Place} {n : BlockId}
    (h : callFrag tys bd i (.Spawn site sc task dest n) = true) :
    ∃ y x, sc = .Copy ⟨y, #[]⟩ ∧ task = .Move ⟨x, #[]⟩ ∧ i.has y = true ∧
      scpOf tys bd y = true ∧ fnOf tys bd x = true ∧ i.has x = true ∧ x ≠ y ∧
      (dest = none ∨ ∃ l, dest = some ⟨l, #[]⟩ ∧ tskOf tys bd l = true ∧ l ≠ x ∧ l ≠ y ∧
        isEnvL bd l = false) := by
  rcases sc with ⟨⟨y, py⟩⟩ | ⟨⟨y, py⟩⟩ | _ <;> rcases task with ⟨⟨x, px⟩⟩ | ⟨⟨x, px⟩⟩ | _ <;>
    rcases dest with _ | ⟨l, pl⟩ <;> simp [callFrag] at h
  · obtain ⟨⟨⟨⟨⟨⟨hpy, hy⟩, hsy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩ := h
    subst hpy; subst hpx
    exact ⟨y, x, rfl, rfl, hy, hsy, hfx, hx, hne, .inl rfl⟩
  · obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hpy, hy⟩, hsy⟩, hpx⟩, hfx⟩, hx⟩, hne⟩, hpl⟩, htl⟩, hlx⟩, hly⟩, hel⟩ := h
    subst hpy; subst hpx; subst hpl
    exact ⟨y, x, rfl, rfl, hy, hsy, hfx, hx, hne, .inr ⟨l, rfl, htl, hlx, hly, hel⟩⟩

/-- The facts of a `spawn` step from `s` to `s'` (M10 part 3): the state `P` of the parent
after its step, with the stack invariant and the facts of a step of the running task; the
scope of the new task, owned by the running task; the new first frame `G`, whose cells
are new; the stack invariant of the new task in its view; and the ownership invariant of
`s'`. -/
def Spawned (env : Env) (tys : Tys) (B : BodyId → Prop) (ann : BodyId → CellAnn × CellAnn)
    (s s' : State) : Prop :=
  ∃ (P : State) (G : Frame) (sid : Nat) (pt : Weft.Sem.Task) (so : Option Nat) (ds : List Nat),
    s' = spawnState env P G sid pt so ds ∧ SimTo s.sims.size so ∧
    s.tasks[s.cur]? = some pt ∧
    ((StackInv0 env tys B ann (pushT P (vRec sid ((env.prog.bodies[G.body]?).bind (retShape env.tys)))) ∧
      CalmP s P) ∧ OthersStep s P) ∧
    PreMoveS env tys P ∧
    (∃ sc : ScopeRec, s.scopes[sid]? = some sc ∧ sc.owner = s.cur) ∧
    StackInv0 env tys B ann (swState s' P.tasks.size) ∧
    PreMoveS env tys (swState s' P.tasks.size) ∧ OwnInv s' ∧
    (∀ (l : LocalId) (a : Addr), G.cells[l]? = some (some a) → s.heap.size ≤ a ∧ a < P.heap.size) ∧
    (∀ a, IsCell P a → a < s.heap.size) ∧ ¬ NoScopes env B

/-- The capture cells of a closure value with `KeptOk` whose fields are all capabilities
(stage SK): each is a capture cell with a capability. A copy of a capability gets a capture
cell, so no capability field is a kept cell or a cell of a frame below. -/
theorem keptOk_capEnv {tys : Tys} {bd : Body} {s : State} {f : Frame} {i : Cells} {l : LocalId}
    {c : ClosureId} {cs os : List Addr} {h : HEnv}
    (hko : KeptOk tys bd f i (CapOk tys bd s f i l) (.closure c cs os h)) (hce : capEnv tys c = true) :
    ∀ (j : Nat) (hj : j < cs.length), s.capture.getD cs[j] false = true ∧
      ∃ e, envField tys c j = some (.val (.cap e)) ∧ ∃ v, s.heap[cs[j]]? = some (some v) ∧
        ValOk (.cap e) v := by
  intro j hj
  obtain ⟨hl, hk, -, -⟩ := hko
  obtain ⟨e, he⟩ := capEnv_at hce (hl ▸ hj)
  rcases hk j hj with ⟨-, -, -, -, -, -, -, hnc⟩ | ⟨-, hwc, e', he', -, -, hfv, -⟩ |
    ⟨-, e', -, -, he', -⟩ | ⟨e', he'⟩
  · rw [he] at hnc; cases hnc
  · rcases hwc with ⟨-, hnc⟩ | hcf
    · rw [he] at hnc; cases hnc
    · rw [he] at he'; cases he'
      exact ⟨hcf, e, he, hfv⟩
  · rw [he] at he'; cases he'
  · rw [he] at he'; cases he'

/-- A step at a `spawn` of the fragment: no UB, and the facts of `Spawned`. -/
theorem spawn_step (env : Env) (tys : Tys) (B : BodyId → Prop)
    (ann : BodyId → CellAnn × CellAnn) (hP : ProgFrag env tys B ann) (s : State)
    (h0 : StackInv0 env tys B ann s) (hnf : NoFresh s) (hsp : AtSpawn env s)
    (pt : Weft.Sem.Task) (hpt : s.tasks[s.cur]? = some pt) (hsim : SimTo s.sims.size pt.sim)
    (hO : Others s) :
    Safe (step env) s fun _ s' => Spawned env tys B ann s s' := by
  have h0' := h0
  have hk : SimTo s.sims.size (pSim s.frames pt) := by
    intro si e
    unfold pSim at e
    cases hs : simIn s.frames with
    | some x => rw [hs] at e; cases e; exact simIn_lt (stack_flat (.inl ⟨h0, hnf⟩)) (stackInv0_simB h0) hs
    | none => rw [hs] at e; exact hsim si e
  have hcs : s.cur < s.tasks.size := lt_of_getElem? hpt
  obtain ⟨f, ws, bd, hfr, hB, hb, hat, hch, hc, hd, hvw, hpm, hid, hfo, htk⟩ := h0
  obtain ⟨f', ws', bd', blk, site, sco, task, dest, n, hfr', hb', hblk, hst, hkd⟩ := hsp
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
  obtain ⟨y, x, rfl, rfl, hhy, hsy, hfx, hhx, hxy, hdest⟩ := callFrag_spawn hcf
  obtain ⟨hsrc, hfree, hux⟩ := hP.spawn f.body bd hB hb f.block blk c0 i0 hblk hc0 hi0 site y x dest n hkd
  obtain ⟨ay, sid, hay, hvy, sc, hsc, how⟩ := hinv.scps y hhy hsy
  obtain ⟨ax, v, hax, hvx, hfv, hko⟩ := hinv.fns x hhx hfx
  -- The value of the function local is a closure that owns no cell, whose capture cells
  -- are capture cells with capabilities (stage SK).
  obtain ⟨c, cs, cb_id, cb, d, hdc, hdb, hBc, he, hlen, hck, hz, hvz, hra, hdsh, hcl, hcsS, rfl⟩ :
      ∃ (c : ClosureId) (cs : List Addr) (cb_id : BodyId) (cb : Body) (d : ClosureDecl),
        env.prog.closures[c]? = some d ∧ d.body = cb_id ∧ B cb_id ∧
        EntryOk env cb_id cb ∧ parsOf cb = [] ∧ cb.kind = .Closure c ∧ capEnv tys c = true ∧
        vecEnv tys c = false ∧ (RetAll env tys B cb ∧ Inner env tys B cb_id) ∧
        (∀ l, dest = some ⟨l, #[]⟩ → tskShape tys bd l = kindOf tys cb cb.ret) ∧
        cs.length = envSize tys c ∧
        (∀ (j : Nat) (hj : j < cs.length), s.capture.getD cs[j] false = true ∧
          ∃ e, envField tys c j = some (.val (.cap e)) ∧ ∃ v, s.heap[cs[j]]? = some (some v) ∧
            ValOk (.cap e) v) ∧
        v = .closure c cs [] f.henv := by
    rcases hfv with ⟨fn, rfl, hm⟩ | ⟨c, cs, os, h', rfl, hm⟩
    · obtain ⟨c, _, _, e, -⟩ := hsrc _ hm
      cases e
    · obtain ⟨c', cb_id, cb, e, ⟨d, hd, hdb⟩, hBc, he, hlen, hck, hz, hvz, hra⟩ := hsrc _ hm
      cases e
      have hcsS := keptOk_capEnv hko hz
      obtain ⟨hl, -, hos, hhe⟩ := hko
      subst hhe
      obtain rfl := hos hvz
      exact ⟨c, cs, cb_id, cb, d, hd, hdb, hBc, he, hlen, hck, hz, hvz, ⟨hra.1, .root hB hb hblk (hkd ▸ .inr (.inr (.inl
        ⟨_, _, _, _, _, _, rfl, hm, d, hd, hdb⟩)))⟩, hra.2, hl, hcsS, rfl⟩
  subst hdb
  let O : Addr → Prop := fun b => ∃ a : Addr, IsCellS s a ∧ b ∈ bufsAt s.heap a
  have hpx := plain_of_inv hinv hax
  have hpy := plain_of_inv hinv hay
  have hnc := hnf.frames
  -- Each cell of the stack is an address of the heap.
  have hlt0 : ∀ a, IsCell s a → a < s.heap.size := by
    rintro a (⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩)
    · rw [hfr] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact addr_lt hinv ((cellOf_code f l a).mp hl)
      · exact chain_lt _ f.body hc w hw' l a hl
    · exact lt_park hnc hO hw hl
  -- The move of the function local.
  obtain ⟨hinvK, hftK⟩ := kill_inv (O := O) hinv x hhx ax hax hfree (.inl (notFits_of_fn hfx)) hux
  let Q0 := storeCell s ax .moved
  have hcode : AllCode s.frames := by
    rw [hfr]
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact .inl ⟨f, rfl⟩
    · exact chain_code_nl hc (not_leaf_of_term hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT])) w hw
  have hsn : n ∈ blk.term.kind.normalSuccs := by rw [hkd]; simp [TermKind.normalSuccs]
  -- A capture cell is not the cell of a local of `f`.
  have hncap : ∀ (l : LocalId) (b a : Addr), f.cells[l]? = some (some b) →
      s.capture.getD a false = true → b ≠ a := fun l b a hl hc e => by
    subst e; rw [hinv.own.capC _ (isCell_top hinv.top hl)] at hc; cases hc
  -- The state `Q1` before the allocation of the result cell of the new frame: the state
  -- after the move, and, for a handle local, after the drop of its old value and the
  -- store of the handle (`run_spawn_dest`).
  obtain ⟨Q1, ds, hinvK1, hftK1, hQ1h, hQ1fr, hQ1k, hQ1c, hQ1t, hQ1cur, hQ1co, hQ1l, hQ1n,
      hQ1s, hQ1cap, hrun⟩ : ∃ (Q1 : State) (ds : List Nat),
      FrameInv tys bd (pushT Q1 (vRec sid (kindOf tys cb cb.ret))) f (c0.run (bd.blockOps blk))
        ((i0.run (bd.initBlockOps blk)).run (blk.term.kind.edgeOps n)) ∧
      Foot f O s Q1 ∧ Q1.heap.size = s.heap.size ∧ Q1.frames = s.frames ∧ Q1.kept = s.kept ∧
      Q1.capture = s.capture ∧ Q1.tasks = s.tasks ∧ Q1.cur = s.cur ∧ Q1.conts = s.conts ∧
      Q1.lins = s.lins ∧ Q1.nextId = s.nextId ∧ Q1.scopes = s.scopes ∧
      (∀ a : Addr, s.capture.getD a false = true → Q1.heap[a]? = s.heap[a]?) ∧
      StateT.run (ExceptT.run (execTerm env bd blk.term.kind)) s =
        StateT.run (ExceptT.run (goto env n))
          (spawnState env (allocState Q1 .moved) (spawnFrame d.body cb f.henv Q1 cs.toArray) sid pt
            (pSim s.frames pt) ds) := by
    rcases hdest with rfl | ⟨l, rfl, htl, hlx, hly, hel⟩
    · refine ⟨Q0, [s.tasks.size], ?_, hftK, by simp [Q0, storeCell], rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, fun a ha => ?_, ?_⟩
      · rw [Body.blockOps, Body.initBlockOps, run_append, run_append, ← stmtsOps_all,
          ← stmtsInit_all, hkd]
        simpa [TermKind.useOps, TermKind.initOps, TermKind.edgeOps, Operand.initOps, Cells.run,
          Operand.useOps, Place.useOps, Place.readOps, Cells.step] using hinvK.pushT (r := vRec sid (kindOf tys cb cb.ret)) rfl
      · simp [Q0, storeCell, Array.set!_eq_setIfInBounds, hncap x ax a hax ha]
      · rw [hkd, run_spawn env bd s f site y x n ay ax sid c cs f.henv d cb pt ⟨ws, hfr⟩ hpy hpx hvy hvx
          hdc he (by rw [hlen]; rfl) hpt hk]
        rfl
    · -- The cell of the handle local: a cell of the cell state at the terminator.
      have hlt : f.block < bd.blocks.size := lt_of_getElem? hblk
      have hbe : bd.blocks[f.block] = blk := by
        have h' := hblk
        rw [Array.getElem?_eq_getElem hlt] at h'; exact Option.some.inj h'
      obtain ⟨-, hops, -, -⟩ := (hbe ▸ hfrag.cells.2.2 f.block hlt) c0 hc0
      rw [blockOpsE, opsOk_append, run_envOps, ← stmtsOps_all] at hops
      have hug : UsesOnly blk.term.kind.useOps := by
        intro op ho
        rw [hkd] at ho
        simp [TermKind.useOps, Operand.useOps, Place.useOps] at ho
        rcases ho with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
      have hcl : (c0.run (stmtsOps bd blk blk.stmts.size)).has l = true := by
        simp only [Bool.and_eq_true] at hops
        refine opsOk_uses bd _ _ (fun op ho => hug op (List.mem_filter.mp ho).1) hops.2 l
          (mem_envOps ?_ hel)
        rw [hkd]; simp [TermKind.useOps, Operand.useOps, Place.useOps]
      obtain ⟨al, hal⟩ := hinvK.cell l hcl
      obtain ⟨-, old, hold, -⟩ := hinvK.live l al hal
      have hof := hinvK.tsks.3 l al old htl hal hold
      have hne : al ≠ ax := fun e => hlx (hinv.distinct l x al hal (e ▸ hax))
      have hold0 : s.heap[al]? = some (some old) := by
        have := hold; simp only [storeCell, Array.set!_eq_setIfInBounds,
          Array.getElem?_setIfInBounds, Ne.symm hne, ↓reduceIte] at this
        exact this
      have hpl := plain_of_inv hinv hal
      obtain ⟨xd, hxd⟩ : ∃ xd, dropTask Q0 old = { Q0 with droppedTasks := xd } := by
        unfold dropTask; split
        · exact ⟨_, rfl⟩
        · exact ⟨Q0.droppedTasks, rfl⟩
      have hinvD := hinvK.dropped xd
      rw [← hxd] at hinvD
      have hisz : l < ((i0.run (stmtsInit blk blk.stmts.size)).run [.kill x]).size := by
        rw [← hinvD.fsz]; exact lt_of_getElem? hal
      have hres : ResTS (pushT (dropTask Q0 old) (vRec sid (kindOf tys cb cb.ret))) s.tasks.size
          (tskShape tys bd l) := by
        have hr : (pushT (dropTask Q0 old) (vRec sid (kindOf tys cb cb.ret))).tasks[s.tasks.size]? = some (vRec sid (kindOf tys cb cb.ret)) := by
          simp only [pushT, dropTask_tasks]; exact Array.getElem?_push_size
        refine ⟨⟨⟨by unfold dropTask; split <;> exact hcs, vRec sid (kindOf tys cb cb.ret), hr,
          by simp [vRec]⟩, vRec sid (kindOf tys cb cb.ret), sid, sc, hr, by simp [vRec], ?_, ?_⟩,
          vRec sid (kindOf tys cb cb.ret), hr, (hdsh l rfl).symm⟩
        · unfold dropTask; split <;> exact hsc
        · unfold dropTask; split <;> exact how.1
      have hinvS := store_tsk_inv (hinvD.pushT (r := vRec sid (kindOf tys cb cb.ret)) rfl) l al hal htl hcl s.tasks.size hisz
        hres
      rw [show storeCell (pushT (dropTask Q0 old) (vRec sid (kindOf tys cb cb.ret))) al (.task s.tasks.size) =
        pushT (storeCell (dropTask Q0 old) al (.task s.tasks.size)) (vRec sid (kindOf tys cb cb.ret)) from rfl] at hinvS
      have hdh : (dropTask Q0 old).heap = Q0.heap := dropTask_heap _ _
      refine ⟨storeCell (dropTask Q0 old) al (.task s.tasks.size), [], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_, ?_, ?_, fun a ha => ?_, ?_⟩
      · rw [Body.blockOps, Body.initBlockOps, run_append, run_append, ← stmtsOps_all,
          ← stmtsInit_all, hkd]
        simpa [TermKind.useOps, TermKind.initOps, TermKind.edgeOps, Operand.initOps, Cells.run,
          Operand.useOps, Place.useOps, Place.readOps, Place.writeOps, Cells.step] using hinvS
      · rw [hxd]
        exact foot_trans (foot_trans hftK ((foot_refl f Q0).dropped xd)) (foot_storeCell f _ l al _ hal
          (hl := hinv.notLent (hfrag.udests _ _ hblk _ (by rw [hkd]; rfl))))
      · rw [hxd]; simp [storeCell, Q0]
      all_goals try (rw [hxd]; rfl)
      · rw [hxd]
        simp [Q0, storeCell, Array.set!_eq_setIfInBounds, hncap x ax a hax ha, hncap l al a hal ha]
      rw [hkd, run_spawn_dest env bd s f site y x l n ay ax al sid c cs f.henv d cb pt old ⟨ws, hfr⟩ hpy
        hpx hpl hvy hvx hold0 hne hof hdc he (by rw [hlen]; rfl) hpt hk,
        spawnFrame_size d.body cb f.henv (s := storeCell s ax .moved)
          (s' := storeCell (dropTask Q0 old) al (.task s.tasks.size)) cs.toArray
          (by rw [storeCell_size, storeCell_size, hdh]; exact (storeCell_size s ax .moved).symm)]
  -- The allocation of the result cell of the new frame.
  have hcell1 : ∀ a, IsCell Q1 a → IsCell s a := by
    intro a ha
    unfold IsCell parkFrames contFrames taskFrames otherTaskFrames stackFrames heldFrames
      templFrames at *
    rw [hQ1fr, hQ1co, hQ1t, hQ1cur] at ha; exact ha
  let Q := allocState Q1 .moved
  have hinvQ := inv_alloc .moved hinvK1 fun a ha => by
    show a < Q1.heap.size
    rw [hQ1h]; exact hlt0 a (hcell1 a ((isCell_pushT rfl a).mp ha))
  have hftQ : Foot f O s Q := foot_trans hftK1 (foot_alloc f Q1 .moved)
  -- The run of the terminator.
  refine (safe_congr _ _ s _ (run_step_code env s f ws bd blk hfr hb hblk)).mpr ?_
  simp only [show ¬ f.stmt < blk.stmts.size by omega, ↓reduceDIte]
  unfold Safe
  rw [hrun]
  have htopQ : TopIs Q f := hinvQ.top
  have htopS : TopIs (spawnState env Q (spawnFrame d.body cb f.henv Q1 cs.toArray) sid pt (pSim s.frames pt) ds)
      f := by
    obtain ⟨fs, hfs⟩ := htopQ; exact ⟨fs, by simp [spawnState, enqState, hfs]⟩
  rw [run_goto env _ f n htopS hnr,
    gotoSt_spawn _ _ _ _ _ _ _ _ _ (by show Q1.cur < Q1.tasks.size; rw [hQ1cur, hQ1t]; exact hcs)]
  -- The goto of the parent.
  have hinvG := hinvQ
  have hga := goto_at (O := O) env tys bd (ann f.body).1 (ann f.body).2 (pushT Q (vRec sid (kindOf tys cb cb.ret))) f hfrag
    hb hnr htys blk c0 i0
    hblk hc0 hi0 n (List.mem_append_left _ hsn) (fun blk' h' => by
      obtain ⟨b', hb', hc'⟩ := hbf.2.2.1 n hsn
      rw [h'] at hb'; cases hb'; exact hc') hinvG
  unfold Safe at hga
  rw [run_goto env (pushT Q (vRec sid (kindOf tys cb cb.ret))) f n htopQ hnr, gotoSt_pushT] at hga
  simp only at hga ⊢
  obtain ⟨⟨g, hg, hn, hgb, hgc, hgm⟩, hfg⟩ := hga
  -- The parent in the virtual state with the record of the new task.
  have h0v := h0'.pushT (r := vRec sid (kindOf tys cb cb.ret)) rfl hcs
  obtain ⟨fv, wsv, bdv, hfrv, -, hbv, hatv, hchv, hcv, hdv, hvwv, -, hidv, hfov, -⟩ := id h0v
  change s.frames = _ at hfrv
  rw [hfr] at hfrv
  have e1v := List.cons.inj hfrv
  injection e1v.1 with e3v
  subst e3v; have e2v := e1v.2; subst e2v
  rw [hb] at hbv; cases hbv
  have hOe : (fun b => ∃ a : Addr, IsCellS (pushT s (vRec sid (kindOf tys cb cb.ret))) a ∧
      b ∈ bufsAt (pushT s (vRec sid (kindOf tys cb cb.ret))).heap a) = O :=
    funext fun b => rfl
  have hftP : FootP f O (pushT s (vRec sid (kindOf tys cb cb.ret))) (pushT (gotoSt env Q f n) (vRec sid (kindOf tys cb cb.ret))) :=
    footP_trans (foot_pushT hftQ rfl) hfg
  rw [← hOe] at hftP
  have hpar := stack_framePost env tys B ann (pushT s (vRec sid (kindOf tys cb cb.ret))) f ws bd hfr hB hb hatv hchv hcv hdv
    hvwv (entry_lite hP hB hb hblk hle fun _ _ _ _ _ _ _ _ _ _ hk' => by rw [hkd] at hk'; cases hk')
    hidv hfov ((others_pushT rfl).mpr hO) hfrag.entry (pushT (gotoSt env Q f n) (vRec sid (kindOf tys cb cb.ret)))
    (fun _ _ hgb hm => topKont_moved htk.1 hb hgb hm
      (notRegion_of_term htk hb hblk (by rw [hkd]; simp [RegionTerm])))
    (fun h => absurd (h blk hblk) (by omega))
    ⟨⟨g, hg, fun l a h => (hn l a h).imp id (Nat.le_trans hftQ.1), hgb, hgc, hgm⟩, hftP⟩
  have hPf : (gotoSt env Q f n).frames = .code { f with block := n, stmt := 0 } :: ws := by
    unfold gotoSt; split <;> simp [withTop, Q, allocState, hQ1fr, hfr]
  have hPQ : (gotoSt env Q f n).heap = Q.heap ∧ (gotoSt env Q f n).kept = Q.kept ∧
      (gotoSt env Q f n).capture = Q.capture ∧ (gotoSt env Q f n).tasks = Q.tasks ∧
      (gotoSt env Q f n).cur = Q.cur ∧ (gotoSt env Q f n).conts = Q.conts ∧
      (gotoSt env Q f n).lins = Q.lins ∧ (gotoSt env Q f n).nextId = Q.nextId ∧
      (gotoSt env Q f n).scopes = Q.scopes := by
    unfold gotoSt; split <;> simp [withTop, Q, allocState, hQ1fr, hfr]
  obtain ⟨ePh, ePk, ePc, ePt, ePcur, ePconts, ePl, ePn, ePs⟩ := hPQ
  have hcur : Q1.cur < Q1.tasks.size := by rw [hQ1cur, hQ1t]; exact lt_of_getElem? hpt
  have hcsz : cs.toArray.size = envSizeB tys cb := by simp [envSizeB, hck, hcl]
  have hcapQ : ∀ (j : Nat) (hj : j < cs.toArray.size), Q1.capture.getD cs.toArray[j] false = true ∧
      ∃ e, envFieldB tys cb j = some (.val (.cap e)) ∧ ∃ v, Q1.heap[cs.toArray[j]]? = some (some v) ∧
        ValOk (.cap e) v := by
    intro j hj
    have hj' : j < cs.length := by simpa using hj
    obtain ⟨hc, e, he', v, hv, hvk⟩ := hcsS j hj'
    have e1 : cs.toArray[j] = cs[j] := by simp
    rw [e1, hQ1c, hQ1cap _ hc]
    exact ⟨hc, e, by simp [envFieldB, hck, he'], v, hv, hvk⟩
  have hch' := spawn_child env tys B ann hP (hd := .live) Q1 (gotoSt env Q f n) f { f with block := n, stmt := 0 } ws
    d.body cb f.henv sid pt (pSim s.frames pt) ds (by rw [hQ1fr]; exact hfr) hPf
    (allCode_noU (chain_code_nl hc (not_leaf_of_term hb hblk (by rw [hkd]; simp [OnAbT, LeafT, RootT, SleepT])))) rfl (own_eq hinvK1.own rfl rfl rfl rfl (linsUp_of_eq rfl)
      (contsSame_of_eq rfl (taskFrames_pushT Q1 _ rfl).symm)) hinvK1.ksz ePh ePk ePc ePt ePcur ePconts ePl hcur
    hBc he hlen cs.toArray hcsz hcapQ htys (fun p hp => by
      rw [ePn, show Q.nextId = s.nextId from hQ1n]; exact hid p hp) hra
  have hn0 : n ≠ bd.entry := fun e => hfrag.entry f.block blk hblk (by
    rw [← e]; exact List.mem_append_left _ hsn)
  have htP : (gotoSt env Q f n).tasks = s.tasks := ePt.trans hQ1t
  have hshe : (env.prog.bodies[(spawnFrame d.body cb f.henv Q1 cs.toArray).body]?).bind
      (retShape env.tys) = kindOf tys cb cb.ret := by
    obtain ⟨k, hk⟩ := hra.1
    simp only [spawnFrame, entryFrame, he.body, Option.bind_some, htys, retShape_of_kindOf hk, hk]
  refine ⟨gotoSt env Q f n, spawnFrame d.body cb f.henv Q1 cs.toArray, sid, pt, pSim s.frames pt, ds, rfl, hk, hpt,
    ⟨⟨by rw [hshe]; exact hpar.1.1.1, calmP_of_pushT rfl hpar.1.1.2 htP⟩, othersStep_of_pushT rfl hpar.1.2 htP⟩,
    preMoveS_top hPf hb (.inl hn0), ⟨sc, hsc, how.1⟩, hch'.1, hch'.2.1, hch'.2.2, ?_, ?_, ?_⟩
  · intro l a ha
    have hQs : Q1.heap.size = s.heap.size := hQ1h
    have e : a = Q1.heap.size := by
      simp [spawnFrame, entryFrame, argCells_nil, Array.getElem?_setIfInBounds,
        Array.getElem?_replicate] at ha
      split at ha
      · split at ha
        · cases ha; rfl
        · cases ha
      · split at ha <;> cases ha
    rw [e, ePh, hQs]
    exact ⟨Nat.le_refl _, by rw [← hQ1h]; simp [Q, allocState]⟩
  · rintro a (⟨w, hw, l, hl⟩ | ⟨w, hw, l, hl⟩)
    · rw [hPf] at hw
      rcases List.mem_cons.mp hw with rfl | hw'
      · exact hlt0 a (.inl ⟨.code f, by rw [hfr]; exact List.mem_cons_self .., l, by
          rw [cellOf_code] at hl ⊢; exact hl⟩)
      · exact hlt0 a (.inl ⟨w, by rw [hfr]; exact List.mem_cons_of_mem _ hw', l, hl⟩)
    · exact hlt0 a (.inr ⟨w, by
        rcases List.mem_append.mp hw with hw | hw
        · exact List.mem_append_left _ (by
            rw [contFrames_of_conts (s := s) (ePconts.trans hQ1co) (ePcur.trans hQ1cur)] at hw
            exact hw)
        · exact List.mem_append_right _ (by
            rcases mem_taskFrames.mp hw with ⟨j, hj, x, hx, hwx⟩ | hwt | hwt
            · rw [ePt, show Q.tasks = s.tasks from hQ1t] at hx
              rw [ePcur, show Q.cur = s.cur from hQ1cur] at hj
              exact mem_taskFrames.mpr (.inl ⟨j, hj, x, hx, hwx⟩)
            · refine mem_taskFrames.mpr (.inr (.inl ?_))
              unfold templFrames at hwt ⊢
              rw [ePconts, show Q.conts = s.conts from hQ1co] at hwt; exact hwt
            · refine mem_taskFrames_held ?_
              rw [heldFrames_of (s := s) (ePconts.trans hQ1co) (ePcur.trans hQ1cur)] at hwt
              exact hwt), l, hl⟩)
  · intro haa
    exact (haa f.body bd hB hb).2.1 f.block blk _ _ _ _ _ hblk hkd

end Weft.Safety
